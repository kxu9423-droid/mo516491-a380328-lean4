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

## Formalized Results (`OeisA380328.lean` & `OeisA380328/*.lean`)

Organized as a modular pure-Lean 4 Lake project (`lakefile.toml`, `lean-toolchain`), all **96 verified declarations (Theorems 1–96)** below (in `namespace OeisA380328`) are formally verified in pure Lean 4 (zero Mathlib dependencies, zero `sorry`, zero custom axioms, zero `native_decide`):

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
| `isB_exact_of_supported_on_three_and_prime` | Complete resolution whenever $\text{supp}(2n - 1) = \{3, p\}$ ($p \ge 5$ prime): $b(n) = 6p$ if $p \le 11$, and $b(n) = 6$ if $p \ge 13$ | Unconditional (infinite family) |
| `isB_exact_of_supported_on_three_five_and_prime` | Complete resolution whenever $\text{supp}(2n - 1) = \{3, 5, p\}$ ($p \ge 7$ prime): $b(n) = 30p$ if $p \le 59$, and $b(n) = 30$ if $p \ge 61$ | Unconditional (infinite family) |
| `affine_halving_clean` | When $3 \mid (2n - 1)$, $q$ is a valid period, and $2^k \le q$ ($k \ge 1$), proves $\gcd((3q + 2^k)/2, 2n - 1) = 1$ | Unconditional |
| `forty_two_dvd_of_isValidPeriod` | When $3 \mid (2n - 1)$ and $7 \mid (2n - 1)$, every valid period $q$ satisfies $42 \mid q$ | Unconditional |
| `two_hundred_ten_dvd_of_isValidPeriod` | When $3, 5, 7 \mid (2n - 1)$, every valid period $q$ satisfies $210 \mid q$ | Unconditional |
| `isB_exact_of_supported_on_three_five_seven_and_prime` | Complete resolution whenever $\text{supp}(2n - 1) = \{3, 5, 7, p\}$ ($p \ge 11$ prime): $b(n) = 210p$ if $p \le 419$, and $b(n) = 210$ if $p \ge 421$ | Unconditional (infinite family) |
| `iterated_affine_halving_clean` | Universal iterated affine halving: for $c < 2^r$, $2^k \le q$, and $2^r \mid (cq + 2^k)$, both $(cq + 2^k)/2^r$ and $((c + 2^r)q + 2^k)/2^r$ are coprime to $2n - 1$ | Unconditional |
| `prime_dvd_of_le_pow_two_dvd` | 2-adic valuation obstruction: if $3 \mid (2n - 1)$, $q$ is a valid period, and $2^r \mid q$ ($r \ge 1$), every prime $p \mid (2n - 1)$ with $p \le 2^r$ divides $q$ | Unconditional |
| `prime_dvd_of_affine_cover` | Master affine-covering criterion: if every residue $a \in \{1,\dots,p-1\}$ is covered by $a + 2^k \equiv 0$ or $3a + 2^k \equiv 0 \pmod p$ ($2^k \le q$), then $p \mid q$ | Unconditional |
| `primorial_11_dvd` | Unconditional primorial divisibility $11\# = 2310 \mid q$ whenever $3, 5, 7, 11 \mid (2n - 1)$ | Unconditional |
| `primorial_13_dvd` | Unconditional primorial divisibility $13\# = 30030 \mid q$ whenever $3, \dots, 13 \mid (2n - 1)$ | Unconditional |
| `primorial_17_dvd` | Unconditional primorial divisibility $17\# = 510510 \mid q$ whenever $3, \dots, 17 \mid (2n - 1)$ | Unconditional |
| `primorial_19_dvd` | Unconditional primorial divisibility $19\# = 9699690 \mid q$ whenever $3, \dots, 19 \mid (2n - 1)$ | Unconditional |
| `isB_exact_of_forced_prefix_and_prime` | Generic forced-prefix + 1-prime resolution: if $P \mid q$ for all valid $q$ and $\text{supp}(2n - 1) \subseteq \text{supp}(P) \cup \{p\}$, then $b(n) = Pp$ ($p \le 2P$) or $b(n) = P$ ($p > 2P$) | Unconditional |
| `isValidPeriod_div_two_of_four_dvd` | 2-adic period halving: if $3 \mid (2n - 1)$ and $4 \mid q$ for valid $q$, then $q / 2$ is also a valid period | Unconditional |
| `four_not_dvd_isB` | For all $n \ge 1$, $4 \nmid b(n)$ and $b(n) \equiv 2 \pmod 4$ | Unconditional |
| `isValidPeriod_div_clean_odd` | Clean odd-divisor period compression: if $d \mid q$ is odd with $\gcd(d, 2n - 1) = 1$, then $q / d$ is also a valid period | Unconditional |
| `isB_prime_dvd_two_or_odd_part` | For all $n \ge 1$, every prime $p \mid b(n)$ satisfies $p = 2$ or $p \mid (2n - 1)$ | Unconditional |
| `half_period_coprime_periodic` | Global four-block half-period rigidity: writing $u = q/2$, $\gcd(x, 2n - 1) > 1 \iff \gcd(x + u, 2n - 1) > 1$ for all $1 \le x \le 3u$ | Unconditional |
| `no_smallest_nondivisor_above_three_eighths` | The smallest prime $p \mid (2n - 1)$ with $p \le 2q$ and $p \nmid q$ must satisfy $8p < 3q$ ($p < 3q/8$) | Unconditional |
| `at_least_four_nondivisor_primes` | If any prime $p \mid (2n - 1)$ with $p \le 2q$ does not divide $q$, there must exist at least 4 distinct such primes in $[1, 2q]$ | Unconditional |
| `divisibility_of_at_most_three_extra_primes` | For any forced divisor $Q_0 \mid q$, if $2n - 1$ has at most 3 prime factors outside $Q_0$, then every prime $p \mid (2n - 1)$ with $p \le 2q$ divides $q$ (resolving all 3 conjectures via `isB_properties_of_divisibility` + squarefree/divisibility structure) | Unconditional (3-prime extensions) |
| `pow_two_mod_u_clean` | Unbounded 4-block doubling orbit cleanliness: for every $k \ge 0$ and $c \le 3$, $\gcd((2^k \bmod u) + c u, 2n - 1) = 1$ ($u = q/2$) | Unconditional |
| `jacobsthal_run_of_nondivisor_prime` | Exact Jacobsthal-function reduction: any prime $p \mid (2n - 1)$ with $p \nmid q$ forces $g(M') > \lfloor 3u/p \rfloor$ for $M' = \text{rad}((2n - 1)/p)$ | Unconditional |
| `no_smallest_nondivisor_in_half_dyadic_band` | **Section 13**: Eliminates all half-period dyadic bands $(cu/2^k, cu/(2^k - 1))$ ($c \le 3$) for the smallest non-divisor prime $p$ ($u = q/2$) | Unconditional |
| `no_smallest_nondivisor_above_quarter` | **Section 13**: Tightens the upper bound on the smallest non-divisor prime from $3q/8$ to **$4p < q$** ($p < u/2$) | Unconditional |
| `shift_of_multiple_not_smooth_of_smallest` | **Section 13**: Vinogradov depth-1 smoothness obstruction: $((kp) \bmod u) + cu$ ($c \le 3$) must have a prime factor $\ge p$ not dividing $q$ | Unconditional |
| `pow_two_mul_mod_u_ge_smallest` | **Section 13**: Unbounded 2-adic orbit lower bound $(2^k p) \bmod u \ge p$ for all $k \in \mathbb{N}$ (Lyndon minimality of the binary expansion of $p/u$) | Unconditional |
| `no_smallest_nondivisor_in_third_to_half_of_four_dvd` | **Section 13**: Eliminates the half of $(u/3, u/2)$ where $4 \mid (p + u)$ for the smallest non-divisor prime $p$ | Unconditional |
| `jacobsthal_ap_upper_bound` | **Section 14**: Pure-integer Jacobsthal upper bound on arithmetic progressions $2^k \cdot N \le X \cdot \Phi$ proved from scratch via `List Nat` alternating divisor sums `altDivSum` and Bézout unique-root counting | Unconditional |
| `omega_totient_bound_of_nondivisor_prime` | **Section 14**: Combines Theorem 35 and Theorem 41 to prove $(\lfloor 4u/p \rfloor - \lfloor u/p \rfloor)\Phi(L) < 2^{|L|} N(L)$, giving an unconditional lower bound on $\omega(2n - 1)$ | Unconditional |
| `inCleanClosure_imp_clean` | **Section 15**: Defines the completely $M$-free inductive closure `InCleanClosure u` and proves every element in `InCleanClosure (q / 2)` is clean ($\gcd(a, 2n - 1) = 1$) | Unconditional |
| `divisibility_of_full_clean_closure` | **Section 15**: Proves that if `InCleanClosure (q / 2)` covers all of $(\mathbb{Z}/(q/2)\mathbb{Z})^\times$, then all 3 conjectures of MO #516491 follow unconditionally | Unconditional ($M$-free reduction) |
| `inCleanClosure_mul_of_le_eight` | **Section 15**: Breaks the $4u$ truncation barrier, proving all $s \le 8$ satisfy unbounded modular multiplication closure in `InCleanClosure u` | Unconditional |
| `isStabilizer_mul` / `isStabilizer_inv` | **Section 16**: Establishes via the pigeonhole principle that `IsStabilizer u` is a multiplicative subgroup of $(\mathbb{Z}/u\mathbb{Z})^\times$ | Unconditional |
| `isStabilizer_of_coset_bound` | **Section 16**: Master stabilizer bootstrap machine: coset-covering bound forces membership in `IsStabilizer u` | Unconditional |
| `isStabilizer_of_le_eight` | **Section 16**: All $s \le 8$ in `InCleanClosure u` enter `IsStabilizer u` | Unconditional |
| `inCleanClosure_escapes_of_witness` | **Section 16**: Purely constructive universal proper-subgroup escape theorem (`[propext, Quot.sound]` only) | Unconditional (constructive) |
| `inCleanClosure_ne_quadratic_kernel` | **Section 16**: $r^2 \le 4u$ quadratic subgroup annihilation theorem (breaks index-2 traps) | Unconditional |
| `isStabilizer_of_five_and_le_ten` | **Section 16**: Second-stage stabilizer cascade: $5 \in A$ boosts the stabilizer threshold to $s \le 10$ | Unconditional |
| `least_nonmem_subgroup_sq_le_four_mul_prime` | **Section 16**: Schur's elementary least non-element bound for any proper subgroup of $\mathbb{F}_p^\times$ | Unconditional |
| `inCleanClosure_ne_quadratic_kernel_of_prime` | **Section 16**: Unconditional annihilation of all quadratic subgroups for all primes $p \ge 5$ | Unconditional |
| `composite_schur_coprime_obstruction` | **Section 16**: Composite Schur coprime-shift obstruction for any proper subgroup of $(\mathbb{Z}/u\mathbb{Z})^\times$ | Unconditional |
| `inCleanClosure_ne_quadratic_kernel_of_prime_pow` | **Section 16**: Unconditional annihilation of all quadratic subgroups for all prime powers $p^k$ ($p \ge 5$) | Unconditional |
| `inCleanClosure_ne_quadratic_kernel_of_factor_jacobsthal` | **Section 16**: Grand fusion of Jacobsthal sieve + clean closure for composite quadratic subgroup annihilation | Unconditional |
| `inCleanClosure_full_of_prime` | **Section 16**: Purely constructive complete resolution of `InCleanClosure p` = $(\mathbb{Z}/p\mathbb{Z})^\times$ for **all primes $p$** using only Rule A ($c = 1$) (`[propext, Quot.sound]` only) | Unconditional (all primes) |
| `inCleanClosure_least_missing_shift_not_coprime` | **Section 16**: Universal non-subgroup composite shift obstruction for `InCleanClosure u` | Unconditional |
| `inCleanClosure_least_missing_is_prime` | **Section 16**: Purely constructive proof that the least missing unit in `InCleanClosure u` is prime (`[propext, Quot.sound]` only) | Unconditional (constructive) |
| `divisibility_of_prime_half_period` | **Section 16**: End-to-end divisibility resolution for prime half-periods $q/2 = p$ via clean closure | Unconditional (all primes) |
| `isStabilizer_universal_two_odd` | **Section 17**: Universal $\{2, t\}$ stabilizer bootstrap theorem for any odd $t \ge 3$ | Unconditional |
| `isStabilizer_of_three_and_le_twelve` | **Section 17**: Corollary: $3 \in A$ boosts the stabilizer threshold to $s \le 12$ | Unconditional |
| `isStabilizer_of_seven_and_le_nine` | **Section 17**: Corollary: $7 \in A$ boosts the stabilizer threshold to $s \le 9$ | Unconditional |
| `exists_mesh_stabilizer_compress` | **Section 17**: Purely constructive arbitrary-mesh stabilizer compression lemma (`[propext, Quot.sound]` only) | Unconditional (constructive) |
| `inCleanClosure_full_of_prime_sq` | **Section 18**: First infinite composite family — multi-block shift collisions ($c \in \{1,2,3\}$) prove $\mathrm{InCleanClosure}(p^2) = (\mathbb{Z}/p^2\mathbb{Z})^\times$ for **all odd primes $p \ge 3$** | Unconditional (all $p^2$) |
| `divisibility_of_prime_sq_half_period` | **Section 18**: End-to-end divisibility resolution for prime-square half-periods $q = 2p^2$ ($p \ge 3$) | Unconditional (all $p^2$) |
| `inCleanClosure_three_mul_prime_obstruction` | **Section 19**: Exact 2-adic shift injection & stabilizer $\{4,5,7\}$ sieve for $u = 3p$, eliminating $k \in \{1,3,5,7,9\}$ and locking any hypothetical counterexample to $p \ge 439{,}040,\; r \ge 40{,}320,\; k \ge 11$ odd, $13{,}440 \mid a_1$, $r^2 + 3r \ge 81p$ | Unconditional |
| `inCleanClosure_full_of_three_mul_prime_lt` | **Section 19**: Purely algebraic resolution (zero brute-force enumeration) of $\mathrm{InCleanClosure}(3p) = (\mathbb{Z}/3p\mathbb{Z})^\times$ for all primes $5 \le p < 439{,}040$ (36,000+ moduli) | Unconditional ($3p$, $p < 439{,}040$) |
| `divisibility_of_three_mul_prime_half_period_lt` | **Section 19**: End-to-end divisibility resolution for semiprime half-periods $q = 6p$ ($5 \le p < 439{,}040$) | Unconditional ($6p$, $p < 439{,}040$) |
| `inCleanClosure_of_le_eight_odd` | **Section 20**: Purely constructive universal small-element closure: all $1 \le a \le 8$ with $\gcd(a,u)=1$ belong to `InCleanClosure u` for every odd $u \ge 9$ (`[propext, Quot.sound]` only) | Unconditional (constructive) |
| `inCleanClosure_semiprime_two_adic_obstruction` | **Section 20**: General odd semiprime $u = q_0 p$ ($3 \le q_0 < p$) 2-adic obstruction: $9q_0^2 p \le r^2 + q_0 r$, odd $k \ge 1$, $3q_0 k - 1 \le 2^v$, $q_0 \cdot 2^v \mid a_1$ | Unconditional |
| `inCleanClosure_full_of_five_mul_prime_lt` | **Section 20**: Instantiation to $u = 5p$ via stabilizer $3$ sieve and $k \in \{1,3\}$ elimination: purely algebraic resolution for all primes $7 \le p < 28{,}416$ | Unconditional ($5p$, $p < 28{,}416$) |
| `inCleanClosure_ne_proper_subgroup_of_semiprime` / `inCleanClosure_ne_proper_subgroup_of_three_mul_prime` | **`SubgroupAndPrimeCube`**: Proper-subgroup annihilation for odd semiprimes $u = q_0 p$ and complete proper-subgroup annihilation for **all $u = 3p$ ($p \ge 5$)** | Unconditional |
| `inCleanClosure_full_of_prime_cube` / `divisibility_of_prime_cube_half_period` | **`SubgroupAndPrimeCube`**: Unconditional full clean-closure & half-period divisibility resolution for **all odd prime cubes $u = p^3$ ($p \ge 3$)** | Unconditional (all $p^3$) |
| `inCleanClosure_of_r_smooth` / `not_r_smooth_of_least_missing_shift` | **`SmoothClosure`**: Universal $r$-smooth multi-step closure engine and non-smoothness obstruction for shifts $r + cu$ ($c \in \{1,2,3\}$) | Unconditional |
| `inCleanClosure_three_mul_prime_smooth_cascade` / `inCleanClosure_full_of_three_mul_prime_lt_billion` | **`SmoothClosure`**: Billion-scale smooth cascade resolving $\mathrm{InCleanClosure}(3p) = (\mathbb{Z}/3p\mathbb{Z})^\times$ for all primes $5 \le p < 1{,}459{,}377{,}920$ | Unconditional ($3p$, $p < 1.459\times 10^9$) |
| `inCleanClosure_three_mul_prime_all_prime_powers_dvd` / `inCleanClosure_three_mul_prime_all_small_primes_dvd` | **`PrimePowerCascade`**: Universal asymptotic prime-power and small-prime divisibility laws for $u = 3p$ | Unconditional |
| `inCleanClosure_three_mul_prime_linear_lift_dvd` / `inCleanClosure_three_mul_prime_k_ge_241` | **`LinearLiftCascade`**: Linear-scale prime-power divisibility law and uniform elimination of all odd $k \le 239$ for $u = 3p$ ($k \ge 241$) | Unconditional |
| `inCleanClosure_prime_pow_obstruction` | **`HigherPrimePowers`**: General prime-power obstruction framework for $u = p^m$ | Unconditional |
| `inCleanClosure_full_of_prime_pow_four` / `divisibility_of_prime_pow_four_half_period` | **`HigherPrimePowers`**: Unconditional full clean-closure & half-period divisibility resolution for **all odd prime fourth powers $u = p^4$ ($p \ge 3$)** | Unconditional (all $p^4$) |
| `inCleanClosure_full_of_prime_pow_five` / `divisibility_of_prime_pow_five_half_period` | **`HigherPrimePowers`**: Unconditional full clean-closure & half-period divisibility resolution for **all odd prime fifth powers $u = p^5$ ($p \ge 3$)** | Unconditional (all $p^5$) |
| `inCleanClosure_full_of_prime_pow_exp_bound` / `divisibility_of_prime_pow_exp_bound_half_period` | **`ArbitraryPrimePowers`**: Universal all-exponent resolution for odd prime powers $u = p^m$ with $4 p^{m-1} \le 9 \cdot 2^{p-1}$ | Unconditional (exp bound) |
| `inCleanClosure_full_of_prime_pow_six` / `divisibility_of_prime_pow_six_half_period` | **`ArbitraryPrimePowers`**: Complete unconditional resolution for **all odd prime sixth powers $u = p^6$ ($p \ge 3$)** | Unconditional (all $p^6$) |
| `exists_counterexample_of_not_full_clean_closure` / `divisibility_iff_full_clean_closure` | **`ExactEquivalence`**: Explicit counterexample construction and exact iff equivalence: MO #516491 Divisibility Property at $q = 2u \iff$ full `InCleanClosure u` | Unconditional (exact iff) |

*Scope note*: The general conjecture for arbitrary composite $u = q/2$ with $3 \mid (2n - 1)$ and 4 or more unforced prime factors remains **open**. These **96 verified declarations (Theorems 1–96)** settle $3 \nmid (2n - 1)$, establish $b(n) \equiv 2 \pmod 4$ and $p \mid b(n) \implies p = 2 \lor p \mid (2n - 1)$, prove $[1, 4u]$ four-block half-period rigidity, prove primorial divisibility up to $19\# = 9699690 \mid q$, tighten the smallest non-divisor prime bound to $p < q/4$ ($p < u/2$) with Lyndon minimality $(2^k p)\bmod u \ge p$, prove at least 4 non-divisor primes and resolve all $\le 3$-prime extensions outside any forced prefix $Q_0 \mid q$, prove a pure-integer Jacobsthal sieve upper bound yielding an unconditional $\omega(2n - 1)$ lower bound, establish the exact iff equivalence between MO #516491 divisibility and `InCleanClosure (q / 2)`, unconditionally resolve **all odd prime powers $u = p^m$ for $m \in \{1, 2, 3, 4, 5, 6\}$** (and all $m$ satisfying $4p^{m-1} \le 9\cdot 2^{p-1}$), annihilate proper subgroups for all $u = 3p$, and algebraically resolve $u = 3p$ for all $5 \le p < 1{,}459{,}377{,}920$ (with $k \ge 241$ unconditionally) and $u = 5p$ for all $7 \le p < 28{,}416$.

---

## Open Frontier & Explored Obstructions

> **Machine-Checked vs. Open Frontier Notice**: Everything in the table above (Theorems 1–96) is unconditionally verified in Lean 4.36.0. The items below summarize **theoretical and experimental exploration boundaries** beyond the current Lean 4 formalization—the main MathOverflow #516491 conjecture for general composite $u = q/2$ with $\ge 4$ unforced prime factors remains **open**.

1. **Double Phase-Transition Phenomenon (Experimental, all odd $u \le 300$)**:
   - **First phase transition ($[1, 1.5u] \to [1, 2u]$)**: Non-subgroup truncated-closure traps drop from $145$ down to **$0$** across all odd $u \le 300$.
   - **Second phase transition ($[1, 3u] \to [1, 4u]$)**: The only surviving proper-subgroup traps of index $2$ ($u = 15, 165$) are completely eliminated once squares $r^2 \le 4u$ enter the window (for instance, $u = 15$ is trapped inside $\{1, 2, 4, 8\}$ on $[1, 3u] = [1, 45]$, and broken by $49 = 7^2$ on $[1, 4u] = [1, 60]$).

2. **Exact Boundary Counterexamples**:
   - **$u = 2^{360} - 1$**: Satisfies $19\# / 2 = 4849845 \mid u$ and Legendre symbol $\left(\frac{u}{23}\right) = +1$, yet produces **zero hits** in the $\langle 2 \rangle \bmod u$ orbit for $p = 23$ (i.e., $(2^k \bmod u) + cu \equiv 0 \pmod{23}$ never triggers across $c \le 3$), showing pure $2^k \bmod u$ orbits cannot unconditionally force $23 \mid q$.
   - **$u = 4095,\; p = 1759$**: Demonstrates that pure 2-adic shift orbits alone cannot completely eliminate the remaining interval $(3u/7, u/2)$.

3. **Jacobsthal Reduction Boundary & Frontier Analytic/Polynomial Tools**:
   - By `jacobsthal_run_of_nondivisor_prime` and `omega_totient_bound_of_nondivisor_prime`, any non-divisor prime $p \mid (2n - 1)$ forces $g(M') > \lfloor 3u/p \rfloor$ ($M' = \text{rad}((2n - 1)/p)$). Combining this with Kanold/Iwaniec upper bounds ($g(M') \ll (\omega(M') \log \omega(M'))^2$) closes the sparse regime $\omega(M') \ll \sqrt{u/p} / \log u$, leaving the intermediate regime $\sqrt{u/p}/\log u \ll \omega(M') < \pi(3u)$.
   - For the **proper-subgroup stage** of `InCleanClosure u`, polynomial-method bounds of Hanson–Petridis–Stepanov ([arXiv:2602.20919v2](https://arxiv.org/abs/2602.20919)) lower the escape threshold to $\sqrt{|G|} + 1$, complementing Pólya–Vinogradov least non-residue bounds ([arXiv:2404.08380v2](https://arxiv.org/abs/2404.08380)). While `InCleanClosure p` is now **completely resolved for all primes $p$** (Theorem 57) and quadratic subgroups are eliminated for primes, prime powers, and Jacobsthal-bounded composites (Theorems 50, 53, 55, 56), ruling out non-subgroup truncated closure and higher-index subgroup traps for general composite $u$ remains the key open bridge to a full unconditional proof via Theorem 44.

---

## References & Prior Art

1. Frank M. Jackson, [OEIS A380328: 2-dense squarefree numbers](https://oeis.org/A380328) (2025).
2. Éric Saias, *Entiers à diviseurs denses 1*, J. Number Theory **62** (1997), 163–191.
3. Andreas Weingartner, *On the constant factor in several related asymptotic estimates*, Math. Comp. **88** (2019), 1883–1902 ([arXiv:1705.06349](https://arxiv.org/abs/1705.06349); OEIS A380328 comments updated Jan 23, 2025).
4. `user600777`, [MathOverflow #516491: Conjecture on 2-dense squarefree numbers (A380328)](https://mathoverflow.net/questions/516491/conjecture-on-2-dense-squarefree-numbers-a380328) (Oct 28, 2026).

---

## Axiom Audit

Running `lake build` (Lean `4.36.0`) exits with code `0`, zero warnings, and prints:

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
'OeisA380328.pow_two_mod_u_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.jacobsthal_run_of_nondivisor_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.no_smallest_nondivisor_in_half_dyadic_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.no_smallest_nondivisor_above_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.shift_of_multiple_not_smooth_of_smallest' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.pow_two_mul_mod_u_ge_smallest' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.no_smallest_nondivisor_in_third_to_half_of_four_dvd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OeisA380328.jacobsthal_ap_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.omega_totient_bound_of_nondivisor_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_imp_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.divisibility_of_full_clean_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_mul_of_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isStabilizer_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isStabilizer_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isStabilizer_of_coset_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isStabilizer_of_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_escapes_of_witness' depends on axioms: [propext, Quot.sound]
'OeisA380328.inCleanClosure_ne_quadratic_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isStabilizer_of_five_and_le_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.least_nonmem_subgroup_sq_le_four_mul_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_ne_quadratic_kernel_of_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.composite_schur_coprime_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_ne_quadratic_kernel_of_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_ne_quadratic_kernel_of_factor_jacobsthal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OeisA380328.inCleanClosure_full_of_prime' depends on axioms: [propext, Quot.sound]
'OeisA380328.inCleanClosure_least_missing_shift_not_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_least_missing_is_prime' depends on axioms: [propext, Quot.sound]
'OeisA380328.divisibility_of_prime_half_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isStabilizer_universal_two_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isStabilizer_of_three_and_le_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.isStabilizer_of_seven_and_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.exists_mesh_stabilizer_compress' depends on axioms: [propext, Quot.sound]
'OeisA380328.inCleanClosure_full_of_prime_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.divisibility_of_prime_sq_half_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_three_mul_prime_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_full_of_three_mul_prime_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.divisibility_of_three_mul_prime_half_period_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_of_le_eight_odd' depends on axioms: [propext, Quot.sound]
'OeisA380328.inCleanClosure_semiprime_two_adic_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_full_of_five_mul_prime_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_ne_proper_subgroup_of_semiprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_ne_proper_subgroup_of_three_mul_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OeisA380328.inCleanClosure_full_of_prime_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.divisibility_of_prime_cube_half_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_of_r_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.not_r_smooth_of_least_missing_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_three_mul_prime_smooth_cascade' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_full_of_three_mul_prime_lt_billion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OeisA380328.inCleanClosure_three_mul_prime_all_prime_powers_dvd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OeisA380328.inCleanClosure_three_mul_prime_all_small_primes_dvd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OeisA380328.inCleanClosure_three_mul_prime_linear_lift_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_three_mul_prime_k_ge_241' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_prime_pow_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_full_of_prime_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.divisibility_of_prime_pow_four_half_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_full_of_prime_pow_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.divisibility_of_prime_pow_five_half_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_full_of_prime_pow_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.divisibility_of_prime_pow_exp_bound_half_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.inCleanClosure_full_of_prime_pow_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.divisibility_of_prime_pow_six_half_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.exists_counterexample_of_not_full_clean_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA380328.divisibility_iff_full_clean_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Quick Verification

Install [Lean 4](https://lean-lang.org/lean4/doc/setup.html) via `elan`, then run:

```bash
lake build
```

Or run the CI audit script:

```bash
bash verify_all.sh
```
