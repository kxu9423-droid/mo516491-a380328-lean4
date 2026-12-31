# MathOverflow #516491 (OEIS A380328) — Pure Lean 4.36.0 Formalization (`v6.0`)

[Lean 4.36.0](https://www.google.com/search?q=https%3A%2F%2Fgithub.com%2Fleanprover%2Flean4)



A self-contained, zero-Mathlib **Lean 4.36.0** formalization and mathematical study of the two-block recurrence conjecture for $2$-dense squarefree numbers ([MathOverflow #516491](https://mathoverflow.net/questions/516491/conjecture-on-2-dense-squarefree-numbers-a380328), [OEIS A380328](https://oeis.org/A380328)).

## Verified Repository Metrics (`v6.0`)

> **Verification Discipline**: Official `leanprover/lean4:v4.36.0` · **0** Mathlib imports · **0** `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `partial` · **0** compiler warnings · Strictly standard axioms `{propext, Classical.choice, Quot.sound}`.

| Component | Files | Lines | Theorems | Scope | 
| ----- | ----- | ----- | ----- | ----- | 
| `OeisA380328/` (`v5` baseline) | 28 | 37,498 | 807 | Exact `↔` equivalence, density $2/3$ ($3\nmid 2n-1$), $\omega \le 3$ squarefree, Route 1 ($105p$) | 
| `Archive/` (`v5` baseline) | 11 | 11,399 | 168 | Archived Stepanov–Weil & Burgess exploratory branches | 
| `Audit/` (`v5` baseline) | 19 | 33,692 | 1,231 | All $\omega=1$ odd prime powers (`TaskR1`), Wall 3 (`TaskS1`, `TaskW1`) | 
| `Audit/TaskX1CoreBreakthroughs.lean` (**NEW**) | 1 | 2,091 | 54 | Core breakthrough lemmas (14 `#print axioms`) | 
| `Audit/TaskY1RightEndAndOneSided.lean` (**NEW**) | 1 | 2,613 | 85 | Right-end elementary bounds & no-$-1$ one-sided certificates (11 public `thm_*`) | 
| `Audit/TaskZ2Omega3PrimePowers.lean` (**NEW**) | 1 | 6,162 | 194 | **Unconditional, exponent-independent closure of ALL** $\omega(u)=3$ **odd prime-power products** | 
| `Audit/TaskZ3Omega4BranchA1A2.lean` (**NEW**) | 1 | 7,013 | 206 | $\omega(u)=4$ **Regime 1 (**$P>\sqrt{u}, P>1837$**) & Branches A1–A2 exponent-independent closure** | 
| **Total (`v6.0` Verified)** | **62** | **100,468** | **2,745** | **100% Pure Lean 4.36.0 — Over 100k Lines Machine-Verified** | 

## What's New in `v6.0` (Paper + Codebase Highlights)

All results in the accompanying preprint ([aiXiv:2612.07500v6](https://aixiv.online/abs/2612.07500)) are strictly stratified by verification tier:

### 1. Tier A — Newly Machine-Verified in Pure Lean 4.36.0 (+17,879 lines, +539 theorems)

* **Complete** $\omega(u) \le 3$ **Closure (Exponent-Independent)**: `TaskZ2Omega3PrimePowers.lean` unconditionally closes every odd three-prime-power product $u = p_1^{a_1} p_2^{a_2} p_3^{a_3}$ with zero exceptions.

* $\omega(u) = 4$ **Entry & Branches A1–A2**: `TaskZ3Omega4BranchA1A2.lean` eliminates all $\omega(u) = 4$ minimal dirty primes $P > \sqrt{u}$ ($P > 1837$) and closes Branches A1 and A2 exponent-independently.

* **Right-End & One-Sided Certificates**: `TaskX1CoreBreakthroughs.lean` and `TaskY1RightEndAndOneSided.lean` formalize the elementary dyadic band contractions and no-$-1$ one-sided certificates.

### 2. Tiers B–C — Audited Analytic & Structural Breakthroughs in `v6` Preprint

* **Global Exceptional Set** $E(X)$: Unconditionally $E(X) \le X \mathcal{L}(X)^{-(1/2-\varepsilon)}$ globally (Fejér Parseval + Bourgain 2005 + Pollack 2026 IMRN), strengthened to $E(X) \le X \mathcal{L}(X)^{-(1-\varepsilon)}$ across **99.974257%** ($22{,}303{,}544 / 22{,}309{,}287$) of odd moduli via no-$-1$ binary-shift carry transducers and a quadratic nonresidue upgrade mod $23$.

* **Power-Saving Upgrade of BLMV**: Upgrades BLMV's $(\ln_3 u)^{-1/200}$ coverage to true power-saving $M(H_r(u), u) \le u^{1-\eta}$ outside $X/\mathcal{L}(X)^{2/3-\varepsilon}$ ($r=2$) and $X/\mathcal{L}(X)^{4/5-\varepsilon}$ ($r=4$).

* **Breaking the** $q=29$ **Supercritical Barrier on Killer Family** $u_r^* = 2^{360r}-1$: A 562-state carry transducer $\mathcal{B}_5$ proves $29 \in H(u)$ unconditionally for all $u \ge 9$ (zero exceptions), closing **99.666%** ($298/299$) of $11\mid r, 7\nmid r$ (first uncovered $r = 3{,}289$) alongside a 3-stage domino $29 \Rightarrow 43,47 \Rightarrow 53$ and a proof that $\le 2$ auxiliary primes is impossible.

* **Three-Zone Anatomy**:

  * *Zone 1 (Left)*: Unconditional smooth-shift bounds ($P(u) \ge 43$ on 99.9992% of odd $u$; $P(u) \ge 151$ on 45.7%); primorial race ratio $R_{\mathrm{all}} \approx 1.15 > 1$ (GRH 2-stage ignition).

  * *Zone 2 (Middle)*: Prime Egyptian Fraction Diagonalization unconditionally closes $[(\ln u)^{200}, u\exp(-C_2(\ln u)^{2/3}(\ln\ln u)^{1/3})]$ for **all** odd $u$.

  * *Zone 3 (Right)*: Iterated $T$-Step Doubling Sieve closes all of Zone 3 for **natural density 1** of odd $u$; zero-Mathlib CRT-kernel direct product $\Delta_{\mathrm{CRT}}(u)$ kills all three zones on primorials $p_k \ge 1009$ under GRH.

* **Honest Obstructions & Refutations**: Documents the Archimedean coherent spike, $r > 4A+1$ additive large-sieve wall, CRT additive energy collapse on primorials, and algebraic breakdown of fixed-depth alternating graph expansion.

## Reproducing Full Verification

### Linux / macOS

```
./verify_all.sh

```

### Windows (PowerShell 5.1)

```
Get-ChildItem Audit\*.lean | ForEach-Object {
  elan run leanprover/lean4:v4.36.0 lean $_.FullName
  if ($LASTEXITCODE -ne 0) { throw "Failed: $($_.Name)" }
}

```

## Attribution & Citation

Problem posed by `user600777` on [MathOverflow #516491](https://mathoverflow.net/questions/516491/conjecture-on-2-dense-squarefree-numbers-a380328) (October 28, 2026). Preprint: Shen Xin, *Pure Lean 4 Formalization, Exceptional-Set Bounds, and Three-Zone Structural Progress on a Two-Block Recurrence Conjecture for 2-Dense Squarefree Numbers (v6)*, [aiXiv:2612.07500](https://aixiv.online/abs/2612.07500), January 2027.
