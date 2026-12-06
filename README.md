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
| `prime_dvd_of_affine_cover` | Master affine-covering criterion: if every residue $a \in \{1,\dots,p-1\}$ is covered by $a + 2^k \equiv 0$ or $3a + 2^k \equiv 0 \pmod p$ ($2^k \le q$), then $p \mid q$ | Unconditional |
| `primorial_11_dvd` | Unconditional primorial divisibility $11\# = 2310 \mid q$ whenever $3, 5, 7, 11 \mid (2n - 1)$ | Unconditional |
| `primorial_13_dvd` | Unconditional primorial divisibility $13\# = 30030 \mid q$ whenever $3, \dots, 13 \mid (2n - 1)$ | Unconditional |
| `primorial_17_dvd` | Unconditional primorial divisibility $17\# = 510510 \mid q$ whenever $3, \dots, 17 \mid (2n - 1)$ | Unconditional |
| `primorial_19_dvd` | Unconditional primorial divisibility $19\# = 9699690 \mid q$ whenever $3, \dots, 19 \mid (2n - 1)$ | Unconditional |
| `isB_exact_of_forced_prefix_and_prime` | Generic forced-prefix + 1-prime resolution: if $P \mid q$ for all valid $q$ and $\mathrm{supp}(2n - 1) \subseteq \mathrm{supp}(P) \cup \{p\}$, then $b(n) = Pp$ ($p \le 2P$) or $b(n) = P$ ($p > 2P$) | Unconditional |
| `isValidPeriod_div_two_of_four_dvd` | 2-adic period halving: if $3 \mid (2n - 1)$ and $4 \mid q$ for valid $q$, then $q / 2$ is also a valid period | Unconditional |
| `four_not_dvd_isB` | For all $n \ge 1$, $4 \nmid b(n)$ and $b(n) \equiv 2 \pmod 4$ | Unconditional |
| `isValidPeriod_div_clean_odd` | Clean odd-divisor period compression: if $d \mid q$ is odd with $\gcd(d, 2n - 1) = 1$, then $q / d$ is also a valid period | Unconditional |
| `isB_prime_dvd_two_or_odd_part` | For all $n \ge 1$, every prime $p \mid b(n)$ satisfies $p = 2$ or $p \mid (2n - 1)$ | Unconditional |
| `half_period_coprime_periodic` | Global four-block half-period rigidity: writing $u = q/2$, $\gcd(x, 2n - 1) > 1 \iff \gcd(x + u, 2n - 1) > 1$ for all $1 \le x \le 3u$ | Unconditional |
| `no_smallest_nondivisor_above_three_eighths` | The smallest prime $p \mid (2n - 1)$ with $p \le 2q$ and $p \nmid q$ must satisfy $8p < 3q$ ($p < 3q/8$) | Unconditional |
| `at_least_four_nondivisor_primes` | If any prime $p \mid (2n - 1)$ with $p \le 2q$ does not divide $q$, there must exist at least 4 distinct such primes in $[1, 2q]$ | Unconditional |
| `divisibility_of_at_most_three_extra_primes` | For any forced divisor $Q_0 \mid q$, if $2n - 1$ has at most 3 prime factors outside $Q_0$, then every prime $p \mid (2n - 1)$ with $p \le 2q$ divides $q$ (resolving all 3 conjectures via `isB_properties_of_divisibility` + squarefree/divisibility structure) | Unconditional (3-prime extensions) |

*Scope note*: The general conjecture for arbitrary $3 \mid (2n - 1)$ with 4 or more unforced prime factors remains open; the file settles $3 \nmid (2n - 1)$, establishes unconditional $b(n) \equiv 2 \pmod 4$ and prime-support containment $p \mid b(n) \implies p = 2 \lor p \mid (2n - 1)$, proves primorial divisibility up to $19\# = 9699690 \mid q$, establishes the $p < 3q/8$ bound and the 4 non-divisor primes theorem, and resolves all extensions with at most 3 prime factors outside any forced prefix $Q_0 \mid q$.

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
'OeisA380328.prime_dvd_of_affine_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.primorial_11_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.primorial_13_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.primorial_17_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.primorial_19_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isB_exact_of_forced_prefix_and_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isValidPeriod_div_two_of_four_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.four_not_dvd_isB' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isValidPeriod_div_clean_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isB_prime_dvd_two_or_odd_part' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.half_period_coprime_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.no_smallest_nondivisor_above_three_eighths' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.at_least_four_nondivisor_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.divisibility_of_at_most_three_extra_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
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
