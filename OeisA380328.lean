import OeisA380328.Basic
import OeisA380328.PrimorialCascade
import OeisA380328.FourBlockJacobsthal
import OeisA380328.CleanClosure
import OeisA380328.StabilizerBootstrap
import OeisA380328.SemiprimeSieve
import OeisA380328.SubgroupAndPrimeCube
import OeisA380328.SmoothClosure
import OeisA380328.HigherPrimePowers
import OeisA380328.ArbitraryPrimePowers
import OeisA380328.ExactEquivalence
import OeisA380328.UniversalCascade
import OeisA380328.GeneralSemiprimeUnconditional
import OeisA380328.OddSemiprimeComplete
import OeisA380328.TwoPrimeCascade
import OeisA380328.FifteenPrimeCascade
import OeisA380328.FifteenPrimeComplete
import OeisA380328.GeneralThreePrimeUnconditional
import OeisA380328.ThreePrimeNarrowCore
import OeisA380328.ThreePrimeCaseB
import OeisA380328.ThreePrimeComplete
import OeisA380328.HundredFiveCascade
import OeisA380328.HundredFiveConditional
import OeisA380328.HundredFiveStep
import OeisA380328.HundredFiveMaster
import OeisA380328.Statements

/-!
# OeisA380328.lean — Main Proof Chain for MathOverflow #516491 (OEIS A380328)

Pure Lean 4.36.0 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
This root library contains **only** the 25 active main-spine modules plus the human-auditable
statement sheet `OeisA380328.Statements`. Earlier exploratory and superseded modules (such as
the Stepanov–Weil / Burgess branches and the standalone `u = 3 * p` 3-adic cascade) live in the
separate `Archive` library (`Archive.lean`).

### Main Verified Results (83 Audited Main-Spine Theorems)
1. **Exact `↔` Equivalence**: `divisibility_iff_full_clean_closure` reduces the MO #516491
   Divisibility Property at period `q = 2 * u` (`3 ∣ u`, `u` odd) to `InCleanClosure u = (ℤ/uℤ)ˣ`.
2. **Prime Powers (`ω(u) = 1`)**: unconditional full closure for `p, p^2, ..., p^6` and all
   `(p, m)` with `4 * p^(m-1) ≤ 9 * 2^(p-1)` (`inCleanClosure_full_of_prime_pow_exp_bound`).
3. **All Odd Semiprimes (`ω(u) = 2`, zero exceptions)**: `inCleanClosure_full_of_odd_semiprime`
   and `divisibility_of_odd_semiprime`.
4. **All Odd Three-Prime Squarefree Moduli (`ω(u) = 3`, zero exceptions)**:
   `inCleanClosure_full_of_three_prime` and `divisibility_of_three_prime`.
5. **Route 1 (`u = 105 * p`, `φ(u)/u < 1/2`)**: CRT joint-density windows (`L = 15, 33`),
   zero-failure 2-adic lifting (`v2 ≤ 3`), unconditional `4u` and `(18/5)u` cascade steps
   (`hasFourUStep105_unconditional`, `has18_5Step105_unconditional`), unconditional `(18/5)`
   multi-shift pigeonhole contradiction (`inCleanClosure_contradict_of_multishift_105_18_5`),
   and single-hypothesis master theorems (`inCleanClosure_full_of_105p_of_cold_start`,
   `divisibility_of_105p_of_cold_start`) reducing all `p > 420` solely to `HasColdStart105 p 130`.
-/

-- Axiom Audit of the 83 Load-Bearing Main-Spine Theorems
#print axioms OeisA380328.T_spec
#print axioms OeisA380328.isB_two_of_not_dvd_three
#print axioms OeisA380328.isValidPeriod_iff_coprime_of_dvd_three
#print axioms OeisA380328.isB_4n_sub_2_imp_sqfree
#print axioms OeisA380328.isB_4n_sub_2_imp_2dense
#print axioms OeisA380328.isB_properties_of_divisibility
#print axioms OeisA380328.four_not_dvd_isB
#print axioms OeisA380328.isB_prime_dvd_two_or_odd_part
#print axioms OeisA380328.half_period_coprime_periodic
#print axioms OeisA380328.exists_counterexample_of_not_full_clean_closure
#print axioms OeisA380328.divisibility_iff_full_clean_closure
#print axioms OeisA380328.inCleanClosure_least_missing_is_prime
#print axioms OeisA380328.inCleanClosure_of_r_smooth
#print axioms OeisA380328.isStabilizer_mul
#print axioms OeisA380328.isStabilizer_inv
#print axioms OeisA380328.isStabilizer_of_le_eight
#print axioms OeisA380328.inCleanClosure_ne_proper_subgroup_of_three_mul_prime
#print axioms OeisA380328.inCleanClosure_full_of_prime
#print axioms OeisA380328.inCleanClosure_full_of_prime_sq
#print axioms OeisA380328.inCleanClosure_full_of_prime_cube
#print axioms OeisA380328.inCleanClosure_full_of_prime_pow_four
#print axioms OeisA380328.inCleanClosure_full_of_prime_pow_five
#print axioms OeisA380328.inCleanClosure_full_of_prime_pow_six
#print axioms OeisA380328.inCleanClosure_full_of_prime_pow_exp_bound
#print axioms OeisA380328.stabilizer_cascade_step_general
#print axioms OeisA380328.stabilizer_cascade_to_bound_general
#print axioms OeisA380328.inCleanClosure_full_of_cascade_and_r_bound
#print axioms OeisA380328.inCleanClosure_full_of_semiprime_of_r_bound
#print axioms OeisA380328.divisibility_of_semiprime_of_r_bound
#print axioms OeisA380328.inCleanClosure_semiprime_r_gt_eight
#print axioms OeisA380328.inCleanClosure_semiprime_r_gt_p
#print axioms OeisA380328.inCleanClosure_full_of_semiprime_of_four_mul_lt
#print axioms OeisA380328.divisibility_of_semiprime_of_four_mul_lt
#print axioms OeisA380328.inCleanClosure_semiprime_r_gt_p_all
#print axioms OeisA380328.inCleanClosure_semiprime_r_gt_four_q
#print axioms OeisA380328.inCleanClosure_full_of_odd_semiprime
#print axioms OeisA380328.divisibility_of_odd_semiprime
#print axioms OeisA380328.inCleanClosure_of_le_eight_any_odd
#print axioms OeisA380328.inCleanClosure_odd_r_gt_eight
#print axioms OeisA380328.stabilizer_cascade_step_two_primes
#print axioms OeisA380328.stabilizer_cascade_step_two_primes_four_u
#print axioms OeisA380328.stabilizer_cascade_step_fifteen_four_u
#print axioms OeisA380328.stabilizer_cascade_step_two_primes_27_8
#print axioms OeisA380328.stabilizer_cascade_to_bound_fifteen
#print axioms OeisA380328.inCleanClosure_full_of_fifteen_mul_prime
#print axioms OeisA380328.divisibility_of_fifteen_mul_prime
#print axioms OeisA380328.stabilizer_cascade_to_bound_two_primes
#print axioms OeisA380328.inCleanClosure_full_of_twentyone_mul_prime
#print axioms OeisA380328.divisibility_of_twentyone_mul_prime
#print axioms OeisA380328.inCleanClosure_full_of_three_prime_gt_four_mul
#print axioms OeisA380328.divisibility_of_three_prime_gt_four_mul
#print axioms OeisA380328.narrow_band_lower_half_contradict
#print axioms OeisA380328.solve_neg_M1_3u_three_primes_four
#print axioms OeisA380328.solve_neg_M1_3u_three_primes_27_8
#print axioms OeisA380328.stabilizer_cascade_step_three_primes_gen
#print axioms OeisA380328.stabilizer_cascade_step_three_primes_four
#print axioms OeisA380328.stabilizer_cascade_step_three_primes_27_8
#print axioms OeisA380328.stabilizer_cascade_to_bound_three_primes
#print axioms OeisA380328.inCleanClosure_full_of_three_prime_narrow
#print axioms OeisA380328.inCleanClosure_full_of_three_prime
#print axioms OeisA380328.divisibility_of_three_prime
#print axioms OeisA380328.exists_cop105_pair_window_15
#print axioms OeisA380328.countGoodPair105_ge_three_window_33
#print axioms OeisA380328.exists_cop105_dyadic_lift_24
#print axioms OeisA380328.exists_odd_cop105_four_u
#print axioms OeisA380328.exists_odd_cop105_27_8
#print axioms OeisA380328.countA_plus_countB_27_8_gt
#print axioms OeisA380328.inCleanClosure_contradict_of_multishift_105_small
#print axioms OeisA380328.inCleanClosure_contradict_of_multishift_105_27_8
#print axioms OeisA380328.inCleanClosure_105p_least_missing_trichotomy
#print axioms OeisA380328.inCleanClosure_105p_all_lt_p_of_le_353
#print axioms OeisA380328.solve_neg_M1_105_dyadic_small_d
#print axioms OeisA380328.stabilizer_cascade_to_bound_105
#print axioms OeisA380328.inCleanClosure_full_of_105p_conditional
#print axioms OeisA380328.divisibility_of_105p_conditional
#print axioms OeisA380328.solve_neg_M1_105_four_u
#print axioms OeisA380328.solve_neg_M1_105_18_5
#print axioms OeisA380328.stabilizer_cascade_step_105_gen
#print axioms OeisA380328.hasFourUStep105_unconditional
#print axioms OeisA380328.has18_5Step105_unconditional
#print axioms OeisA380328.inCleanClosure_contradict_of_multishift_105_18_5
#print axioms OeisA380328.inCleanClosure_full_of_105p_of_cold_start
#print axioms OeisA380328.divisibility_of_105p_of_cold_start
