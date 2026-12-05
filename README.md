# Partial Resolution & Structural Theorems for MathOverflow #516491 (OEIS A380328) in Pure Lean 4

Zero-Mathlib, machine-checked Lean 4 (`4.36.0`) formalization of structural theorems and partial resolution results for [MathOverflow #516491](https://mathoverflow.net/questions/516491/conjecture-on-2-dense-squarefree-numbers-a380328) (*"Conjecture on 2-dense squarefree numbers (A380328)"*, asked October 28, 2026 by `user600777`; still open and unanswered as of December 2026).

---

## Problem Overview

Let $a(n)$ be [OEIS A380328](https://oeis.org/A380328) (2-dense squarefree numbers: squarefree positive integers whose sorted divisors $1 = d_1 < d_2 < \dots < d_r = m$ satisfy $d_{i+1} \le 2 d_i$).

For $j, n \ge 1$, define:
- $T(j, n)$ as the smallest integer $k \ge 1$ such that
  $$\gcd\!\left(j + (2n - 1)\binom{k}{2},\ (2n - 1)k\right) > 1.$$
- $b(n)$ as the smallest integer $q \ge 1$ such that
  $$T(j, n) = T(j + q, n) \quad \text{for all } 1 \le j \le q.$$

**MathOverflow #516491 Conjectures:**
1. $b(n) \in \text{A380328}$ for all $n \ge 1$.
2. $b(n) = 4n - 2$ if and only if $4n - 2 \in \text{A380328}$.
3. $b(n)$ equals the largest divisor $d \mid (4n - 2)$ with $d \in \text{A380328}$.

---

## Formalized Results (`OeisA380328.lean`)

Every theorem below is formally proved in pure Lean 4 (zero Mathlib dependencies, zero `sorry`, zero custom axioms, zero `native_decide`):

| Lean Theorem | Formal Statement Summary | Status |
| :--- | :--- | :--- |
| `OeisA380328.T_spec` | Proves `IsT j n (T j n)` for all $n \ge 1$: exact 4-value closed form $T(j,n) \in \{1, 2, 3, 4\}$ | Unconditional |
| `OeisA380328.isB_two_of_not_dvd_three` | Proves `IsB n 2` whenever $n \ge 1$ and $3 \nmid (2n - 1)$ (2/3 of all $n \ge 1$) | Unconditional |
| `OeisA380328.isValidPeriod_iff_coprime_of_dvd_three` | When $3 \mid (2n - 1)$, $q$ is a valid period iff $q \ge 1$ is even and $\gcd(j, 2n-1) > 1 \iff \gcd(j+q, 2n-1) > 1$ for all $1 \le j \le q$ | Unconditional |
| `OeisA380328.isB_4n_sub_2_imp_sqfree` | If $b(n) = 4n - 2$, then $2n - 1$ (and hence $4n - 2$) is squarefree | Unconditional (Conjecture 2 `→`) |
| `OeisA380328.isB_4n_sub_2_imp_2dense` | If $b(n) = 4n - 2$, every proper divisor $d \mid (2n - 1)$ has a prime $p \mid (2n - 1)$ with $p \nmid d$ and $p \le 4d$ | Unconditional (Conjecture 2 `→`) |
| `OeisA380328.no_smallest_nondivisor_in_upper_half` | If $3 \mid (2n-1)$ and $q$ is a valid period, the smallest prime $p \mid (2n-1)$ with $p \nmid q$ cannot satisfy $q < p < 2q$ | Unconditional |
| `OeisA380328.no_unique_nondivisor_prime` | If $3 \mid (2n-1)$ and $q$ is a valid period, there cannot be a unique prime $p \mid (2n-1)$ with $p \le 2q$ and $p \nmid q$ | Unconditional |
| `OeisA380328.isB_properties_of_divisibility` | Under the hypothesis $\forall p \text{ prime},\ p \mid (2n-1) \to p \le 2q \to p \mid q$ at $q = b(n)$, proves $q$ is even, squarefree, has only $2$ or factors of $2n-1$ as prime divisors, and satisfies the 2-density prime-gap condition on $q/2$ | Conditional |

*Scope note*: The full conjecture for all $n \ge 1$ with $3 \mid (2n - 1)$ remains open; the theorems above provide the unconditional $3 \nmid (2n - 1)$ solution, exact reduction, one direction of Conjecture 2, structural prime obstructions, and conditional factorization/2-density consequences.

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
