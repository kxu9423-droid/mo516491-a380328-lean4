import OeisA380328.Basic
import OeisA380328.PrimorialCascade
import OeisA380328.FourBlockJacobsthal
import OeisA380328.CleanClosure
import OeisA380328.StabilizerBootstrap
import OeisA380328.SemiprimeSieve
import OeisA380328.SubgroupAndPrimeCube
import OeisA380328.SmoothClosure
import OeisA380328.PrimePowerCascade
import OeisA380328.LinearLiftCascade
import OeisA380328.HigherPrimePowers
import OeisA380328.ArbitraryPrimePowers
import OeisA380328.ExactEquivalence

/-!
# OeisA380328.lean — Structural Theorems & Partial Resolution of MathOverflow #516491
## Conjecture on 2-Dense Squarefree Numbers (OEIS A380328)

Source problem (open, unanswered as of Dec 5, 2026):
  https://mathoverflow.net/questions/516491/conjecture-on-2-dense-squarefree-numbers-a380328
  https://oeis.org/A380328

### Problem Statement
For positive integers `j, n`, let:
- `T(j, n)` be the smallest integer `k ≥ 1` such that
    `gcd(j + (2*n - 1) * C(k, 2), (2*n - 1) * k) > 1`.
- `b(n)` be the smallest integer `q ≥ 1` such that
    `T(j, n) = T(j + q, n)` for all `1 ≤ j ≤ q`.

MathOverflow #516491 conjectures:
1. `b(n) ∈ A380328` (2-dense squarefree numbers) for all `n ≥ 1`.
2. `b(n) = 4*n - 2` iff `4*n - 2 ∈ A380328`.
3. `b(n)` equals the largest `d ∈ A380328` dividing `4*n - 2`.

### What Is Proved Here (Zero Mathlib, Zero `sorry`, Standard Axioms Only)
1. **`T_spec` & `T_closed_form`**: Exact 4-value closed form of `T(j, n) ∈ {1, 2, 3, 4}`
   for all `j ≥ 1, n ≥ 1`:
     - `T(j, n) = 1 ↔ gcd(j, 2n-1) > 1`
     - `T(j, n) = 2 ↔ gcd(j, 2n-1) = 1 ∧ j % 2 = 1`
     - `T(j, n) = 3 ↔ gcd(j, 2n-1) = 1 ∧ j % 2 = 0 ∧ 3 ∣ j`
     - `T(j, n) = 4 ↔ gcd(j, 2n-1) = 1 ∧ j % 2 = 0 ∧ ¬ (3 ∣ j)`
2. **`isB_two_of_not_dvd_three`**: Complete resolution of all 3 conjectures for every
   `n ≥ 1` with `3 ∤ (2n - 1)` (2/3 of all positive integers): `b(n) = 2`.
3. **`isValidPeriod_iff_coprime_of_dvd_three`**: Exact reduction for `3 ∣ (2n - 1)`:
   `q` is a valid period iff `q` is even and `gcd(j, 2n-1) > 1 ↔ gcd(j+q, 2n-1) > 1`
   for all `1 ≤ j ≤ q`.
4. **`isB_4n_sub_2_imp_sqfree` & `isB_4n_sub_2_imp_2dense`**: Unconditional proof of
   the forward direction of Conjecture 2 for ALL `n ≥ 1`:
     `b(n) = 4n - 2  →  (4n - 2) is squarefree AND 2-dense (∈ A380328)`.
5. **`no_smallest_nondivisor_in_upper_half` & `no_unique_nondivisor_prime`**:
   Unconditional prime obstructions showing that no prime `p ∣ (2n-1)` in `(q, 2q)`
   can be the smallest non-divisor of `q`, and no single prime `p ≤ 2q` can be the
   sole non-divisor of `q`.
6. **`isB_eq_of_divisibility_property`**: Exact conditional completion reducing all
   three conjectures of MathOverflow #516491 to the single Divisibility Property
   (`∀ p prime, p ∣ (2n-1) → p ≤ 2*q → p ∣ q`), verified computationally for all
   even `q ≤ 1000`.
-/

-- Full Axiom Audit for All 76 Verified Core Theorems
#print axioms OeisA380328.T_spec
#print axioms OeisA380328.isB_two_of_not_dvd_three
#print axioms OeisA380328.isValidPeriod_iff_coprime_of_dvd_three
#print axioms OeisA380328.isB_4n_sub_2_imp_sqfree
#print axioms OeisA380328.isB_4n_sub_2_imp_2dense
#print axioms OeisA380328.no_smallest_nondivisor_in_upper_half
#print axioms OeisA380328.no_unique_nondivisor_prime
#print axioms OeisA380328.isB_properties_of_divisibility
#print axioms OeisA380328.six_dvd_of_isValidPeriod
#print axioms OeisA380328.thirty_dvd_of_isValidPeriod
#print axioms OeisA380328.no_smallest_nondivisor_in_dyadic_band
#print axioms OeisA380328.isB_exact_of_supported_on_three_and_prime
#print axioms OeisA380328.isB_exact_of_supported_on_three_five_and_prime
#print axioms OeisA380328.affine_halving_clean
#print axioms OeisA380328.forty_two_dvd_of_isValidPeriod
#print axioms OeisA380328.two_hundred_ten_dvd_of_isValidPeriod
#print axioms OeisA380328.isB_exact_of_supported_on_three_five_seven_and_prime
#print axioms OeisA380328.iterated_affine_halving_clean
#print axioms OeisA380328.prime_dvd_of_le_pow_two_dvd
#print axioms OeisA380328.prime_dvd_of_affine_cover
#print axioms OeisA380328.primorial_11_dvd
#print axioms OeisA380328.primorial_13_dvd
#print axioms OeisA380328.primorial_17_dvd
#print axioms OeisA380328.primorial_19_dvd
#print axioms OeisA380328.isB_exact_of_forced_prefix_and_prime
#print axioms OeisA380328.isValidPeriod_div_two_of_four_dvd
#print axioms OeisA380328.four_not_dvd_isB
#print axioms OeisA380328.isValidPeriod_div_clean_odd
#print axioms OeisA380328.isB_prime_dvd_two_or_odd_part
#print axioms OeisA380328.half_period_coprime_periodic
#print axioms OeisA380328.no_smallest_nondivisor_above_three_eighths
#print axioms OeisA380328.at_least_four_nondivisor_primes
#print axioms OeisA380328.divisibility_of_at_most_three_extra_primes
#print axioms OeisA380328.pow_two_mod_u_clean
#print axioms OeisA380328.jacobsthal_run_of_nondivisor_prime
#print axioms OeisA380328.no_smallest_nondivisor_in_half_dyadic_band
#print axioms OeisA380328.no_smallest_nondivisor_above_quarter
#print axioms OeisA380328.shift_of_multiple_not_smooth_of_smallest
#print axioms OeisA380328.pow_two_mul_mod_u_ge_smallest
#print axioms OeisA380328.no_smallest_nondivisor_in_third_to_half_of_four_dvd
#print axioms OeisA380328.jacobsthal_ap_upper_bound
#print axioms OeisA380328.omega_totient_bound_of_nondivisor_prime
#print axioms OeisA380328.inCleanClosure_imp_clean
#print axioms OeisA380328.divisibility_of_full_clean_closure
#print axioms OeisA380328.inCleanClosure_mul_of_le_eight
#print axioms OeisA380328.isStabilizer_mul
#print axioms OeisA380328.isStabilizer_inv
#print axioms OeisA380328.isStabilizer_of_coset_bound
#print axioms OeisA380328.isStabilizer_of_le_eight
#print axioms OeisA380328.inCleanClosure_escapes_of_witness
#print axioms OeisA380328.inCleanClosure_ne_quadratic_kernel
#print axioms OeisA380328.isStabilizer_of_five_and_le_ten
#print axioms OeisA380328.least_nonmem_subgroup_sq_le_four_mul_prime
#print axioms OeisA380328.inCleanClosure_ne_quadratic_kernel_of_prime
#print axioms OeisA380328.composite_schur_coprime_obstruction
#print axioms OeisA380328.inCleanClosure_ne_quadratic_kernel_of_prime_pow
#print axioms OeisA380328.inCleanClosure_ne_quadratic_kernel_of_factor_jacobsthal
#print axioms OeisA380328.inCleanClosure_full_of_prime
#print axioms OeisA380328.inCleanClosure_least_missing_shift_not_coprime
#print axioms OeisA380328.inCleanClosure_least_missing_is_prime
#print axioms OeisA380328.divisibility_of_prime_half_period
#print axioms OeisA380328.isStabilizer_universal_two_odd
#print axioms OeisA380328.isStabilizer_of_three_and_le_twelve
#print axioms OeisA380328.isStabilizer_of_seven_and_le_nine
#print axioms OeisA380328.exists_mesh_stabilizer_compress
#print axioms OeisA380328.inCleanClosure_full_of_prime_sq
#print axioms OeisA380328.divisibility_of_prime_sq_half_period
#print axioms OeisA380328.inCleanClosure_three_mul_prime_obstruction
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime_lt
#print axioms OeisA380328.divisibility_of_three_mul_prime_half_period_lt
#print axioms OeisA380328.inCleanClosure_of_le_eight_odd
#print axioms OeisA380328.inCleanClosure_semiprime_two_adic_obstruction
#print axioms OeisA380328.inCleanClosure_full_of_five_mul_prime_lt
#print axioms OeisA380328.inCleanClosure_ne_proper_subgroup_of_semiprime
#print axioms OeisA380328.inCleanClosure_ne_proper_subgroup_of_three_mul_prime
#print axioms OeisA380328.inCleanClosure_full_of_prime_cube
#print axioms OeisA380328.divisibility_of_prime_cube_half_period
#print axioms OeisA380328.inCleanClosure_of_r_smooth
#print axioms OeisA380328.not_r_smooth_of_least_missing_shift
#print axioms OeisA380328.inCleanClosure_three_mul_prime_smooth_cascade
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime_lt_billion
#print axioms OeisA380328.inCleanClosure_three_mul_prime_all_prime_powers_dvd
#print axioms OeisA380328.inCleanClosure_three_mul_prime_all_small_primes_dvd
#print axioms OeisA380328.inCleanClosure_three_mul_prime_linear_lift_dvd
#print axioms OeisA380328.inCleanClosure_three_mul_prime_k_ge_241
#print axioms OeisA380328.inCleanClosure_prime_pow_obstruction
#print axioms OeisA380328.inCleanClosure_full_of_prime_pow_four
#print axioms OeisA380328.divisibility_of_prime_pow_four_half_period
#print axioms OeisA380328.inCleanClosure_full_of_prime_pow_five
#print axioms OeisA380328.divisibility_of_prime_pow_five_half_period
#print axioms OeisA380328.inCleanClosure_full_of_prime_pow_exp_bound
#print axioms OeisA380328.divisibility_of_prime_pow_exp_bound_half_period
#print axioms OeisA380328.inCleanClosure_full_of_prime_pow_six
#print axioms OeisA380328.divisibility_of_prime_pow_six_half_period
#print axioms OeisA380328.exists_counterexample_of_not_full_clean_closure
#print axioms OeisA380328.divisibility_iff_full_clean_closure
