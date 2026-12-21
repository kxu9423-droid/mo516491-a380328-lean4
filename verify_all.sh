#!/usr/bin/env bash
set -euo pipefail

EXPECTED_MAIN_AXIOMS=83
EXPECTED_ARCHIVE_AXIOMS=28
EXPECTED_AUDIT_FILES=19
EXPECTED_AUDIT_AXIOMS=234

echo "=== 1. Building main proof chain (OeisA380328) ==="
lake build OeisA380328

echo "=== 2. Building archived exploratory library (Archive) ==="
lake build Archive

echo "=== 3. Running #print axioms checks (cache-safe via lake env lean) ==="
MAIN_OUT=$(lake env lean OeisA380328.lean 2>&1)
ARCH_OUT=$(lake env lean Archive.lean 2>&1)

echo "=== 4. Verifying standalone Audit/*.lean modules ==="
AUDIT_OUT=""
AUDIT_COUNT=0
for f in Audit/*.lean; do
  AUDIT_COUNT=$((AUDIT_COUNT + 1))
  echo "  Checking $f ..."
  FILE_OUT=$(lake env lean "$f" 2>&1)
  AUDIT_OUT+=$'\n'"--- FILE: $f ---"$'\n'"$FILE_OUT"
done

if [ "$AUDIT_COUNT" -ne "$EXPECTED_AUDIT_FILES" ]; then
  echo "FAIL [Audit]: expected $EXPECTED_AUDIT_FILES files, found $AUDIT_COUNT" >&2
  exit 1
fi

echo "=== 5. Auditing axioms and source files ==="
python3 - "$EXPECTED_MAIN_AXIOMS" "$EXPECTED_ARCHIVE_AXIOMS" "$EXPECTED_AUDIT_AXIOMS" "$MAIN_OUT" "$ARCH_OUT" "$AUDIT_OUT" <<'EOF'
import glob, re, sys

exp_main = int(sys.argv[1])
exp_arch = int(sys.argv[2])
exp_audit = int(sys.argv[3])
main_out = sys.argv[4]
arch_out = sys.argv[5]
audit_out = sys.argv[6]

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def audit_axioms(label, text, expected):
    pattern = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.S)
    matches = pattern.findall(text)
    if len(matches) != expected:
        print(f"FAIL [{label}]: expected {expected} #print axioms entries, got {len(matches)}", file=sys.stderr)
        sys.exit(1)
    for thm, ax_str in matches:
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        bad = axs - ALLOWED
        if bad:
            print(f"FAIL [{label}]: {thm} uses disallowed axioms: {sorted(bad)}", file=sys.stderr)
            sys.exit(1)
    if "warning:" in text:
        print(f"FAIL [{label}]: build emitted compiler warnings", file=sys.stderr)
        sys.exit(1)
    print(f"OK [{label}]: {len(matches)}/{expected} audited theorems, strictly standard axioms, 0 warnings.")

audit_axioms("OeisA380328", main_out, exp_main)
audit_axioms("Archive", arch_out, exp_arch)
audit_axioms("Audit", audit_out, exp_audit)

def strip_lean_comments(src):
    out, i, n, depth, in_str = [], 0, len(src), 0, False
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-": depth += 1; i += 2
            elif src[i:i+2] == "-/": depth -= 1; i += 2
            else:
                if src[i] == "\n": out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n: i += 2
            elif src[i] == '"': in_str = False; i += 1
            else:
                if src[i] == "\n": out.append("\n")
                i += 1
        else:
            if src[i:i+2] == "/-": depth = 1; i += 2
            elif src[i:i+2] == "--":
                while i < n and src[i] != "\n": i += 1
            elif src[i] == '"': in_str = True; i += 1
            else:
                out.append(src[i]); i += 1
    return "".join(out)

lean_files = sorted(
    glob.glob("*.lean")
    + glob.glob("OeisA380328/*.lean")
    + glob.glob("Archive/*.lean")
    + glob.glob("Audit/*.lean")
)
bad_kw = re.compile(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b')
bad_imp = re.compile(r'^import\s+(?!OeisA380328(?:\.|\b)|Archive(?:\.|\b))(\S+)', re.M)

hits, ext_imps = [], []
for f in lean_files:
    code = strip_lean_comments(open(f).read())
    for ln_no, line in enumerate(code.splitlines(), 1):
        for m in bad_kw.finditer(line):
            hits.append((f, ln_no, m.group(0), line.strip()))
    for m in bad_imp.finditer(code):
        ext_imps.append((f, m.group(1)))

if hits:
    print("FAIL: forbidden keywords in code:", hits, file=sys.stderr)
    sys.exit(1)
if ext_imps:
    print("FAIL: external imports detected:", ext_imps, file=sys.stderr)
    sys.exit(1)

print(f"OK [Source Audit]: {len(lean_files)} .lean files scanned, 0 forbidden keywords, 0 external imports.")
EOF
