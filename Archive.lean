import Archive.SafePrimeSemiprimes
import Archive.IndexThreeCollapse
import Archive.AnalyticBridge
import Archive.SpectralCosetMixing
import Archive.BurgessFourthMoment
import Archive.StepanovPoly
import Archive.StepanovWeil
import Archive.BurgessWeilClosure
import Archive.GeneralIndexBurgess
import Archive.ThreePrimeUnconditional

/-!
# Archive.lean — Archived Exploratory & Superseded Modules (10 Modules, 28 Audited Theorems)

These 10 modules are **not** on the transitive dependency chain of the main unconditional results
in `OeisA380328` (`OddSemiprimeComplete`, `ThreePrimeComplete`, `HundredFiveCascade`).
They are preserved here as verified pure Lean 4.36.0 milestones from earlier research phases,
including the self-contained pure Lean 4 formalizations of Stepanov–Weil character-sum bounds,
Burgess fourth-moment coset energy, and the early `u = 3 * p` 3-adic stabilizer cascade.
-/

-- Axiom Audit of the 28 Archived Exploratory Theorems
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
