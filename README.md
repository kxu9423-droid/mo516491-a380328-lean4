# Lean 4 Formalization & Partial Analysis of MathOverflow #516491 (OEIS A380328)

> **Prior Art & Non-Priority Notice / 非首创声明**
>
> **This repository does NOT claim priority or first-discovery rights (非首创声明).**
> - **OEIS A380328** (*2-dense squarefree numbers*) was submitted by **Frank M. Jackson** (Jan 21, 2025), building on foundational theory by **Éric Saias** (1997, *Entiers à diviseurs denses 1*, J. Number Theory 62(1)) and precise asymptotics proved by **Andreas Weingartner** (2019, *Math. Comp.* 88(318), [arXiv:1705.06349](https://arxiv.org/abs/1705.06349); OEIS update Jan 23, 2025): $N(x) = c x / \log x + O(x / (\log x)^2)$ and $a(n) = C n \log(n \log n) + O(n)$ (with $c \approx 0.06864$, $C = 1/c \approx 14.56$), along with parity observations by **Robert Israel** (Jan 23, 2025).
> - This repository is an **independent Lean 4 (`4.36.0`) formalization and partial analysis** of the $T(j,n)$ / $b(n)$ periodicity conjecture posed on [MathOverflow #516491](https://mathoverflow.net/questions/516491/conjecture-on-2-dense-squarefree-numbers-a380328) (asked Oct 28, 2026 by `user600777`), presented solely as a machine-checked formal verification study.
> - **AI Disclosure / AI 辅助声明**: The mathematical exploration and Lean 4 formalization in this repository were developed with AI assistance (Gemini 4 Neon, Carbon, and Hydrogen) and independently verified by the Lean 4.36.0 kernel (0 sorry, standard axioms only). / 本仓库的数学探索与 Lean 4 形式化由 AI（Gemini 4 Neon，以及 Carbon 与 Hydrogen）辅助完成，并已通过 Lean 4.36.0 内核与 CI 独立核验（零 sorry，仅依赖标准公理）。

---

## Problem Overview

Let $a(n)$ be [OEIS A380328](https://oeis.org/A380328) (2-dense squarefree numbers: squarefree positive integers whose sorted divisors $1 = d_1 < d_2 < \dots < d_r = m$ satisfy $d_{i+1} \le 2 d_i$).

For $j, n \ge 1$, MathOverflow #516491 defines:
- $T(j, n)$ as the smallest integer $k \ge 1$ such that

  $$\gcd\left(j + (2n - 1)\binom{k}{2}, (2n - 1)k\right) > 1.$$

- $b(n)$ as the smallest integer $q \ge 1$ such that

  $$T(j, n) = T(j + q, n) \quad \text{for all } 1 \le j \le q.$$

**MathOverflow #516491 Conjectures:**
1. $b(n) \in \text{A380328}$ for all $n \ge 1$.
2. $b(n) = 4n - 2$ if and only if $4n - 2 \in \text{A380328}$.
3. $b(n)$ equals the largest divisor $d \mid (4n - 2)$ with $d \in \text{A380328}$.

---

## Formalized Results (`OeisA380328.lean`)

Every theorem below (in `namespace OeisA380328`) is formally verified in pure Lean 4 (zero Mathlib dependencies, zero `sorry`, zero custom axioms, zero `native_decide`):

| Theorem (`OeisA380328.*`) | Formal Statement Summary | Status |
| :--- | :--- | :--- |
| `T_spec` | Proves `IsT j n (T j n)` for all $n \ge 1$: exact 4-value closed form $T(j,n) \in \{1, 2, 3, 4\}$ | Unconditional |
| `isB_two_of_not_dvd_three` | Proves `IsB n 2` whenever $n \ge 1$ and $3 \nmid (2n - 1)$ (2/3 of all $n \ge 1$) | Unconditional |
| `isValidPeriod_iff_coprime_of_dvd_three` | When $3 \mid (2n - 1)$, $q$ is a valid period iff $q \ge 1$ is even and $\gcd(j, 2n-1) > 1 \iff \gcd(j+q, 2n-1) > 1$ for all $1 \le j \le q$ | Unconditional |
| `isB_4n_sub_2_imp_sqfree` | If $b(n) = 4n - 2$, then $2n - 1$ (and hence $4n - 2$) is squarefree | Unconditional (Conjecture 2 `→`) |
| `isB_4n_sub_2_imp_2dense` | If $b(n) = 4n - 2$, every proper divisor $d \mid (2n - 1)$ has a prime $p \mid (2n - 1)$ with $p \nmid d$ and $p \le 4d$ | Unconditional (Conjecture 2 `→`) |
| `no_smallest_nondivisor_in_upper_half` | If $3 \mid (2n-1)$ and $q$ is a valid period, the smallest prime $p \mid (2n-1)$ with $p \nmid q$ cannot satisfy $q < p < 2q$ | Unconditional |
| `no_unique_nondivisor_prime` | If $3 \mid (2n-1)$ and $q$ is a valid period, there cannot be a unique prime $p \mid (2n-1)$ with $p \le 2q$ and $p \nmid q$ | Unconditional |
| `isB_properties_of_divisibility` | Under the hypothesis $\forall p \text{ prime}, p \mid (2n-1) \to p \le 2q \to p \mid q$ at $q = b(n)$, proves $q$ is even, squarefree, has only $2$ or factors of $2n-1$ as prime divisors, and satisfies the 2-density prime-gap condition on $q/2$ | Conditional |
| `six_dvd_of_isValidPeriod` | When $3 \mid (2n - 1)$, every valid period $q$ satisfies $6 \mid q$ | Unconditional |
| `thirty_dvd_of_isValidPeriod` | When $3 \mid (2n - 1)$ and $5 \mid (2n - 1)$, every valid period $q$ satisfies $30 \mid q$ | Unconditional |
| `no_smallest_nondivisor_in_dyadic_band` | For every $k \ge 1$, the smallest non-divisor prime $p \mid (2n - 1)$ cannot satisfy $q < 2^k p < q + p$ (e.g. $p \notin (q/2, q)$ for $k=1$) | Unconditional |
| `isB_exact_of_supported_on_three_and_prime` | Complete resolution whenever $\mathrm{supp}(2n - 1) = \{3, p\}$ ($p \ge 5$ prime): $b(n) = 6p$ if $p \le 11$, and $b(n) = 6$ if $p \ge 13$ | Unconditional (infinite family) |
| `isB_exact_of_supported_on_three_five_and_prime` | Complete resolution whenever $\mathrm{supp}(2n - 1) = \{3, 5, p\}$ ($p \ge 7$ prime): $b(n) = 30p$ if $p \le 59$, and $b(n) = 30$ if $p \ge 61$ | Unconditional (infinite family) |
| `affine_halving_clean` | When $3 \mid (2n - 1)$, $q$ is a valid period, and $2^k \le q$ ($k \ge 1$), proves $\gcd((3q + 2^k)/2, 2n - 1) = 1$ | Unconditional |
| `forty_two_dvd_of_isValidPeriod` | When $3 \mid (2n - 1)$ and $7 \mid (2n - 1)$, every valid period $q$ satisfies $42 \mid q$ | Unconditional |
| `two_hundred_ten_dvd_of_isValidPeriod` | When $3, 5, 7 \mid (2n - 1)$, every valid period $q$ satisfies $210 \mid q$ | Unconditional |
| `isB_exact_of_supported_on_three_five_seven_and_prime` | Complete resolution whenever $\mathrm{supp}(2n - 1) = \{3, 5, 7, p\}$ ($p \ge 11$ prime): $b(n) = 210p$ if $p \le 419$, and $b(n) = 210$ if $p \ge 421$ | Unconditional (infinite family) |
| `iterated_affine_halving_clean` | Universal iterated affine halving: for $c < 2^r$, $2^k \le q$, and $2^r \mid (cq + 2^k)$, both $(cq + 2^k)/2^r$ and $((c + 2^r)q + 2^k)/2^r$ are coprime to $2n - 1$ | Unconditional |
| `prime_dvd_of_le_pow_two_dvd` | 2-adic valuation obstruction: if $3 \mid (2n - 1)$, $q$ is a valid period, and $2^r \mid q$ ($r \ge 1$), every prime $p \mid (2n - 1)$ with $p \le 2^r$ divides $q$ | Unconditional |

*Scope note*: The general conjecture for arbitrary $3 \mid (2n - 1)$ remains open (in particular, for squarefree $q$ with $v_2(q) = 1$, $2^r \le 2$ does not yet reach $2q$); the file settles $3 \nmid (2n - 1)$ as well as infinite 2-, 3-, and 4-prime families ($\{3, p\}$, $\{3, 5, p\}$, and $\{3, 5, 7, p\}$), establishes forced divisibility by $6$, $30$, $42$, and $210$, iterated affine halving and 2-adic valuation obstructions, Conjecture 2's forward direction, and a conditional reduction.

---

## References & Prior Art

1. Frank M. Jackson, [OEIS A380328: 2-dense squarefree numbers](https://oeis.org/A380328) (2025).
2. Éric Saias, *Entiers à diviseurs denses 1*, J. Number Theory **62** (1997), 163–191.
3. Andreas Weingartner, *On the constant factor in several related asymptotic estimates*, Math. Comp. **88** (2019), 1883–1902 ([arXiv:1705.06349](https://arxiv.org/abs/1705.06349); OEIS A380328 comments updated Jan 23, 2025).
4. `user600777`, [MathOverflow #516491: Conjecture on 2-dense squarefree numbers (A380328)](https://mathoverflow.net/questions/516491/conjecture-on-2-dense-squarefree-numbers-a380328) (Oct 28, 2026).

---

## Axiom Audit

Running `lean OeisA380328.lean` (Lean `4.36.0`) exits with code `0`, zero warnings, and prints:

```text
'OeisA380328.T_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isB_two_of_not_dvd_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isValidPeriod_iff_coprime_of_dvd_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isB_4n_sub_2_imp_sqfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isB_4n_sub_2_imp_2dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.no_smallest_nondivisor_in_upper_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.no_unique_nondivisor_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isB_properties_of_divisibility' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.six_dvd_of_isValidPeriod' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.thirty_dvd_of_isValidPeriod' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.no_smallest_nondivisor_in_dyadic_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isB_exact_of_supported_on_three_and_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isB_exact_of_supported_on_three_five_and_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.affine_halving_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.forty_two_dvd_of_isValidPeriod' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.two_hundred_ten_dvd_of_isValidPeriod' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isB_exact_of_supported_on_three_five_seven_and_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OeisA380328.iterated_affine_halving_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.prime_dvd_of_le_pow_two_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Quick Verification

Install [Lean 4](https://lean-lang.org/lean4/doc/setup.html) via `elan`, then run:

```bash
lean OeisA380328.lean
```

Or run the CI audit script:

```bash
bash verify_all.sh
```
