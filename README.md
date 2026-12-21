# Pure Lean 4 Formalization of Partial Unconditional Results for MathOverflow #516491 (OEIS A380328)

[![Verify Lean 4 Proofs](../../actions/workflows/ci.yml/badge.svg)](../../actions/workflows/ci.yml)

A self-contained **pure Lean 4.36.0** formalization (zero Mathlib, zero external imports, zero `sorry`, zero `native_decide`, zero warnings, strictly standard axioms `[propext, Classical.choice, Quot.sound]`) studying the conjecture on 2-dense squarefree numbers from [MathOverflow #516491](https://mathoverflow.net/questions/516491/conjecture-on-2-dense-squarefree-numbers-a380328) ([OEIS A380328](https://oeis.org/A380328)).

> **Scope & Status Note**: For the original MO #516491 conjecture, the number of prime factors $\omega(u)$ of the odd half-period $u = b(n)/2$ is not bounded a priori. The theorems proved here establish **unconditional results for specific infinite families**—namely **all odd prime powers $u = p^m$ ($\forall p \ge 3, \forall m \ge 1$, zero exceptions)** and all odd squarefree moduli with $\omega(u) \le 3$ (zero exceptions)—together with an exact `↔` equivalence reducing the divisibility property to `InCleanClosure u = (ℤ/uℤ)ˣ`, a **single-hypothesis reduction** for Route 1 ($u = 105p$, $\omega(u) = 4, \varphi(u)/u < 1/2$, $p > 420$) reducing full clean closure and divisibility unconditionally to the finite stabilizer cold-start base `HasColdStart105 p 130`, and **19 standalone formal audit modules** (`Audit/*.lean`) proving unconditional zero-exception prime-power closure, Wall 3 unconditional breakthroughs (full-kernel `HasColdStart105 p 130` closure, $d=12$ single-coset elimination for $u=105p$, 2-line killer-family extremal coset refutation, and subcritical zero-entropy closures), elementary, automaton, CRT mod-105 stabilizer-upgrade ($11, 13 \in H$ for $d \in \{1, 2\}$ and $17, 19 \in H$ for $d=1, p \equiv 3 \pmod 4$), and pigeonhole exclusions ($\omega \le 4, 5$ with $3 \nmid u$). Note that `InCleanClosure` ($C$) is strictly weaker than `IsStabilizer` ($H$), so non-full-kernel `HasColdStart105 p 130` ($[1, 130] \subseteq H$) for all $p > 420$ and the general case $\omega(u) \ge 4$ remain **open**.

---

## Quick Verification

```bash
# Build the main proof chain (OeisA380328)
lake build OeisA380328

# Run full verification: build OeisA380328 & Archive, verify all 19 standalone Audit/*.lean
# modules, assert all 83 + 28 + 234 = 345 #print axioms entries use only
# {propext, Classical.choice, Quot.sound}, and scan all 58 .lean files for forbidden
# keywords or external imports.
./verify_all.sh
```

To inspect the exact mathematical statements of the headline theorems without reading proof internals, see the standalone verification sheet [`OeisA380328/Statements.lean`](OeisA380328/Statements.lean).

---

## Repository Structure

The repository separates the **active main proof chain** (`OeisA380328`, default Lake target), **archived exploratory / superseded modules** (`Archive`, separate Lake library), and **standalone formal audit & frontier modules** (`Audit/*.lean`):

| Component | Files | Lines | `theorem`/`lemma` | Audited `#print axioms` | Role |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`OeisA380328`** (default) | 28 | 37,498 | 807 | **83** | Active main proof chain + `Statements.lean` |
| **`Archive`** (optional) | 11 | 11,399 | 168 | **28** | Archived exploratory / superseded branches |
| **`Audit`** (standalone) | 19 | 33,692 | 1,231 | **234** | Unconditional all-prime-powers, Wall 3 closures, elementary, automaton, CRT-upgrade, & frontier audit modules |
| **Total** | **58** | **82,589** | **2,206** | **345** | Zero Mathlib, 0 warnings, standard axioms only |

---

## Headline Verified Results (`OeisA380328`)

| Family / Result | Key Theorem(s) | Module | Scope |
| :--- | :--- | :--- | :--- |
| **Problem Definition & Reduction** | `T_spec`, `isB_properties_of_divisibility` | `OeisA380328/Basic.lean` | Connects closed-form `T` to minimal-`k` definition `IsT`; proves Divisibility Property implies even, squarefree, 2-dense |
| **Exact `↔` Equivalence** | `divisibility_iff_full_clean_closure`, `exists_counterexample_of_not_full_clean_closure` | `OeisA380328/ExactEquivalence.lean` | For any odd $u \ge 3$ with $3 \mid u$, the MO #516491 Divisibility Property at $q = 2u$ holds for all $n$ iff `InCleanClosure u = (ℤ/uℤ)ˣ` |
| **Prime Powers ($\omega(u) = 1$)** | `inCleanClosure_full_of_prime` .. `_pow_six`, `inCleanClosure_full_of_prime_pow_exp_bound` | `OeisA380328/ArbitraryPrimePowers.lean` | Unconditional for all odd primes $p$, all $m \le 6$, and all $(p, m)$ with $4 p^{m-1} \le 9 \cdot 2^{p-1}$ |
| **All Odd Semiprimes ($\omega(u) = 2$)** | `inCleanClosure_full_of_odd_semiprime`, `divisibility_of_odd_semiprime` | `OeisA380328/OddSemiprimeComplete.lean` | **Unconditional** for all odd primes $q, p \ge 3$ (zero exceptions) |
| **All Odd Three-Prime Squarefree ($\omega(u) = 3$)** | `inCleanClosure_full_of_three_prime`, `divisibility_of_three_prime` | `OeisA380328/ThreePrimeComplete.lean` | **Unconditional** for all odd primes $3 \le q_1 < q_2 < p$ (zero exceptions) |
| **Route 1 ($u = 105p$, $\varphi(u)/u < 1/2$): Unconditional Engines** | `exists_cop105_pair_window_15`, `exists_cop105_dyadic_lift_24`, `hasFourUStep105_unconditional`, `has18_5Step105_unconditional`, `inCleanClosure_contradict_of_multishift_105_18_5`, `inCleanClosure_105p_all_lt_p_of_le_353` | `OeisA380328/HundredFiveCascade.lean`, `HundredFiveStep.lean`, `HundredFiveMaster.lean` | CRT joint-density windows ($L = 15, 33$), zero-failure 2-adic lifting ($v_2 \le 3$), **unconditional** $4u$ ($B \ge 130$) and $(18/5)u$ ($B \ge 378$) cascade steps, and **unconditional** $(18/5)$ multi-shift pigeonhole contradiction ($5r^2 \le 18u, r \ge 379$) |
| **Route 1 ($u = 105p$, $p > 420$): Single-Hypothesis Master Theorems** | `inCleanClosure_full_of_105p_of_cold_start`, `divisibility_of_105p_of_cold_start` | `OeisA380328/HundredFiveMaster.lean` | Reduces full clean closure and the MO #516491 Divisibility Property for all primes $p > 420$ **solely** to the finite stabilizer cold-start base `HasColdStart105 p 130` |

---

## Standalone Formal Audit & Frontier Modules (`Audit/*.lean`)

Each file in `Audit/` is a zero-import, standalone pure Lean 4.36.0 module verified directly by `lake env lean`:

| Module (`Audit/*.lean`) | Audited `#print axioms` | Verified Mathematical Content |
| :--- | :---: | :--- |
| `TaskS1Wall3Unconditional.lean` | 18 | **Wall 3 unconditional breakthroughs**: (A) 5- & 6-candidate mod-105 full covering ($M(H) \le 3p-2 < 4u/140$ and $(5p-1)/2 < 4u/168$), closing full-kernel `HasColdStart105 p 130`; (B) zero-exception elimination of single-coset dirty solutions $D = d_0\langle 2\rangle$ for all $u = 105p$ ($p > 19$, incl. $q_0 \in K$); (C) 2-line killer-family extremal coset refutation $u - 8 = (2^m - 3)(2^m + 3)$ for all $u = 2^{2m}-1$ ($m \ge 3$) and $j=0$ redundancy; (D) pure-kernel HubGraph zero-entropy closures for `Q_{1,alt37}` (22 states, $D_{\text{cyc}}=\{1,3\}$) and subcritical $(13,17,19,23,53)$ (154 states, $D_{\text{cyc}}=\{1,3,15,63\}$) |
| `TaskR1AllPrimePowers.lean` | 6 | **Zero-exception unconditional full clean closure for ALL odd prime powers $u = p^m$ ($\forall p \ge 3$ prime, $\forall m \ge 1$)**: supersedes $m \le 6 \lor 4p^{m-1} \le 9\cdot 2^{p-1}$ via modular-inverse pigeonhole $(P-1)^2 \ge 3u$, inductive $2$-adic divisibility $2^n \mid r_1$, and unified shift knockout $jP + u = 2^B(P - q) < 2u$ |
| `TaskP2CRTStabilizerUpgrade.lean` | 10 | Unconditional CRT mod-105 stabilizer upgrades for $u = 105p$: $11, 13 \in H$ for both $d = \gcd(12, \operatorname{ord}_p(2)) = 1$ ($G_{\max}=28$) and $d = 2$ (paired cosets $G_{\max}=30$); $17, 19 \in H$ for $d = 1, p \equiv 3 \pmod 4$ (covering all Mersenne primes $p > 420$); full-kernel $[1, 83] \subseteq H$; and $\omega(u) \le 5, 3 \nmid u$ pigeonhole exclusion of $P \in [362, \sqrt{3u})$ |
| `TaskO1CoupledZeroEntropy.lean` | 7 | Pure kernel `rfl` zero-entropy closures for $Q_2 = (13, 17, 19, 23, 31)$ (zero-window, 22 isolated rational cycles $d \in \{1,3,15,63\}$, no dirty orbit for $u > 63$ or $\gcd(u,105)=1$ under $13 p_{\min} > 4u$), $Q_4 = (17, 19, 23, 29, 31)$ (`forbid_00` / $4 p_{\min} > u$, 20 isolated cycles $d \in \{1,3,15\}$), and automatic 6-prime $(13,17,19,23,29,31)$ closure |
| `O2UnconditionalClosures.lean` | 9 | Unconditional clean-closure cold-start $[1, 130] \subseteq C$ for $u = 105p$ ($p_{\min}(105p) \ge 131$, $p > 420$); unconditional pigeonhole exclusion of $P \in [94, \sqrt{3u})$ and $[108, \sqrt{3u})$ for $\omega(u) \le 4, 3 \nmid u$ |
| `CoupledAutomatonClosure.lean` | 12 | Exact coupled-automaton forward `outRank` closure for $G_3/G_5/G_7$ and $G_{11,13,17,19}$ (12,285 states), proving $105 \nmid u \implies p_{\min} \le 7 \lor 3 p_{\min} \le 4u$ and $u = 105p \implies p_{\min} \le 4u/11$ |
| `TaskJUnconditionalClosure.lean` | 21 | Unconditional elimination of $p_{\min} = 23$ when $3 \nmid u$ ($p_{\min} \ge 29$), Mersenne-23 impossibility for $u \ge 6486$, and forced divisors $373065 \mid u$ when $p_{\min} = 23$ |
| `TaskKUnconditionalClosure.lean` | 18 | Unconditional elimination of $p_{\min} \in \{11, 13, 17, 19\}$ ($u \ge 43691$), Type I/III forced-clean theorems, $p_{\min} < u/2$, balance identity for $|D_1|$, prime-power kernel collapse, Zone 2 single-coset reduction, and Gap B dyadic exclusion windows |
| `TaskHAndReefLockout.lean` | 12 | General reef external NQR lockout, 2-adic mod-$q$ coupling, and explicit verification for $q \in \{23, 47, 71\}$ |
| `GapBAutomatonExtension.lean` | 10 | Extended Gap B finite-state automaton closure across dyadic scales |
| `GapBAutomatonClosure.lean` | 10 | Core Gap B automaton exclusion framework |
| `GapABreakthroughCore.lean` | 9 | Bilinear mid-range annihilation and $p=23$ non-primorial contradiction |
| `GapADyadicKneserClosure.lean` | 14 | Dyadic Kneser / unique-factorization index bounds and Burgess reduction |
| `GapALeftEndClosure.lean` | 10 | Left-end Mersenne automaton analysis and obstruction bounds |
| `GlobalBootstrap.lean` | 15 | Global clean-closure bootstrap inequalities and density reductions |
| `MidscaleDoublingClosure.lean` | 13 | Midscale doubling closure, coset-min bounds, and smooth-subset injectivity |
| `RepunitVacuum.lean` | 7 | Repunit vacuum exclusion (no power-of-2 solutions for composite repunit $b+1$) |
| `AnalyticSkeletonAudit.lean` | 22 | Formal audit of analytic skeleton inequalities (4-shift smooth bounds, character-sum scaffolding) |
| `TrilinearKaratsubaCore.lean` | 9 | Pure-integer trilinear / Karatsuba exponential-sum core inequalities |

### Remaining Open Fronts for $\omega(u) \ge 4$
- **Route 1 ($u = 105p$, $p > 420$)**: Both the $4u$ and $(18/5)u$ stabilizer cascade steps and the $(18/5)$ multi-shift contradiction are **100% unconditional** in `OeisA380328/`, `Audit/O2UnconditionalClosures.lean` unconditionally proves $[1, 130] \subseteq C$, and `Audit/TaskP2CRTStabilizerUpgrade.lean` unconditionally upgrades $11, 13 \in H$ for $d \in \{1, 2\}$ and $17, 19 \in H$ for $d = 1, p \equiv 3 \pmod 4$. Upgrading the remaining cases ($d \in \{3, 4, 6, 12\}$ and $[89, 127] \subseteq H$) to full `HasColdStart105 p 130` — plus the 78 finite primes $11 \le p \le 420$ — remains open.
- **General $\omega(u) \ge 4$**: Full resolution for arbitrary odd squarefree $u$ with $\omega(u) \ge 4$ remains open.

---

## Archived Exploratory Library (`Archive`)

The 10 modules in `Archive/` (plus `Archive.lean`) are **not** imported by `OeisA380328` and do not lie on the main proof chain. They are preserved as verified pure Lean 4.36.0 artifacts from earlier research directions:
- **Stepanov–Weil & Burgess Fourth-Moment Branch** (`AnalyticBridge`, `SpectralCosetMixing`, `BurgessFourthMoment`, `StepanovPoly`, `StepanovWeil`, `BurgessWeilClosure`, `GeneralIndexBurgess`): self-contained pure Lean 4 proofs of Stepanov–Weil character-sum bounds and prime-index Burgess fourth-moment coset energy.
- **Early $u = 3p$ Specializations** (`SafePrimeSemiprimes`, `IndexThreeCollapse`, `ThreePrimeUnconditional`): earlier special-case and standalone 3-adic cascade resolutions of $u = 3p$, now subsumed by `OddSemiprimeComplete` and `ThreePrimeComplete`.

---

## Transparency, AI Disclosure & Attribution

- **Problem Source**: The conjecture and sequence A380328 originate from [MathOverflow #516491](https://mathoverflow.net/questions/516491/conjecture-on-2-dense-squarefree-numbers-a380328) and [OEIS A380328](https://oeis.org/A380328). No claim of priority is made for the problem formulation.
- **AI-Assisted Formalization**: This Lean 4 codebase was developed through human-directed mathematical exploration and AI-assisted formalization. While the Lean 4.36.0 kernel mechanically certifies every proof step against standard axioms (`propext`, `Classical.choice`, `Quot.sound`), human reviewers are encouraged to audit the definitions in `OeisA380328/Basic.lean` and the headline statements in `OeisA380328/Statements.lean` directly.
