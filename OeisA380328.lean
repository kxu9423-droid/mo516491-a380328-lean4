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
import OeisA380328.SafePrimeSemiprimes
import OeisA380328.IndexThreeCollapse
import OeisA380328.AnalyticBridge
import OeisA380328.SpectralCosetMixing
import OeisA380328.BurgessFourthMoment
import OeisA380328.StepanovPoly
import OeisA380328.StepanovWeil
import OeisA380328.BurgessWeilClosure
import OeisA380328.GeneralIndexBurgess
import OeisA380328.ThreePrimeUnconditional
import OeisA380328.UniversalCascade
import OeisA380328.GeneralSemiprimeUnconditional
import OeisA380328.OddSemiprimeComplete

/-!
# OeisA380328.lean — Pruned Core Formalization of MathOverflow #516491
## Conjecture on 2-Dense Squarefree Numbers (OEIS A380328)

Pure Lean 4.36.0 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
Only the genuinely load-bearing structural theorems and infinite-family resolutions are audited
below (superseded finite thresholds, early primorial stepping stones, and thin wrappers pruned).

### 1. Problem Reduction & Exact Equivalence (The Spine)
- `T_spec`, `isB_two_of_not_dvd_three`, `isValidPeriod_iff_coprime_of_dvd_three`
- `isB_4n_sub_2_imp_sqfree`, `isB_4n_sub_2_imp_2dense`, `isB_properties_of_divisibility`
- `four_not_dvd_isB`, `isB_prime_dvd_two_or_odd_part`, `half_period_coprime_periodic`
- `divisibility_iff_full_clean_closure` (**Exact `↔` Equivalence**: MO #516491 Divisibility Property
  at `q = 2 * u` holds iff `InCleanClosure u = (ℤ/uℤ)ˣ`, with explicit counterexample construction
  `exists_counterexample_of_not_full_clean_closure`).

### 2. Universal Engines on `InCleanClosure u`
- `inCleanClosure_least_missing_is_prime`
- `inCleanClosure_of_r_smooth` (every `r`-smooth `N ∈ [1, 4*u]` coprime to `u` lies in `InCleanClosure u`)
- `isStabilizer_mul`, `isStabilizer_inv`, `isStabilizer_of_le_eight`
- `inCleanClosure_ne_proper_subgroup_of_three_mul_prime` (annihilates all proper subgroups for ALL `u = 3*p`)

### 3. Unconditional Infinite Families Resolved to `∞`
- Prime powers `u = p, p^2, p^3, p^4, p^5, p^6` (`p ≥ 3` prime)
- Universal all-exponent prime-power theorem: ALL `(p, m)` with `4 * p^(m-1) ≤ 9 * 2^(p-1)`
  via self-contained Kummer–Legendre central binomial absorption (`inCleanClosure_full_of_prime_pow_exp_bound`)
- Semiprimes `u = 3 * p`: **100% UNCONDITIONAL COMPLETE RESOLUTION** for ALL odd primes `p ≥ 3`
  (`inCleanClosure_full_of_three_mul_prime` and `divisibility_of_three_mul_prime_half_period`) via the
  elementary Dirichlet–3-adic Stabilizer Cascade (`stabilizer_cascade_step`, `stabilizer_cascade_to_r`),
  plus earlier index-`≤ 2, 3`, safe-prime, and general prime-index Burgess–Stepanov–Weil milestones.
-/

-- Focused Axiom Audit of the 57 Load-Bearing Core Theorems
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
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime_of_large_stabilizer
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_safe_prime
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime_of_index_le_three
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime_of_small_coset_generator
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime_of_half_cosets_small
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime_of_klein_four
#print axioms OeisA380328.spectral_coset_mixing_mod_p
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime_of_spectral_mixing
#print axioms OeisA380328.burgess_prime_collision_bound
#print axioms OeisA380328.burgess_fourth_moment_coset_mixing
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime_of_burgess_fourth_moment
#print axioms OeisA380328.fp_homog_linear_nontrivial_sol
#print axioms OeisA380328.poly_hasse_root_multiplicity_bound
#print axioms OeisA380328.stepanov_auxiliary_poly_root_bound
#print axioms OeisA380328.stepanov_weil_power_residue_bound
#print axioms OeisA380328.stepanov_weil_hyperelliptic_bound
#print axioms OeisA380328.legendreInt_sum_zero
#print axioms OeisA380328.weil_quartic_legendre_sum_bound
#print axioms OeisA380328.burgess_fourth_moment_legendre_bound
#print axioms OeisA380328.burgess_fourth_moment_coset_energy_d2
#print axioms OeisA380328.stepanov_weil_general_index_bound
#print axioms OeisA380328.prime_index_orthogonality_identity
#print axioms OeisA380328.burgess_fourth_moment_coset_energy_prime_index
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime_of_prime_index_burgess
#print axioms OeisA380328.stabilizer_cascade_step
#print axioms OeisA380328.stabilizer_cascade_to_r
#print axioms OeisA380328.inCleanClosure_full_of_three_mul_prime
#print axioms OeisA380328.divisibility_of_three_mul_prime_half_period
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
