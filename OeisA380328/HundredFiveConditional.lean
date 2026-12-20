import OeisA380328.HundredFiveCascade
import OeisA380328.TwoPrimeCascade

/-!
# HundredFiveConditional.lean — Conditional Master Theorem Framework for `u = 105 * p`

This module assembles the end-to-end conditional proof framework for the first four-prime
sub-half-density family `u = 105 * p = 3 * 5 * 7 * p` (`φ(105)/105 = 16/35 < 1/2`), wiring
the 8 proved theorems of `HundredFiveCascade.lean` directly to `InCleanClosure` and the
MathOverflow #516491 Divisibility Property.

## Contents
1. **Unconditional Least-Missing-Unit Trichotomy** (`inCleanClosure_105p_least_missing_trichotomy`):
   For EVERY prime `p ≥ 11`, if `InCleanClosure (105 * p)` is not full, its least missing unit `r`
   is prime and satisfies EITHER `(r < p ∧ 355 ≤ p ∧ 355 ≤ r ∧ 27 * (105 * p) < 8 * r^2)` OR `p < r`.
   In particular, for every prime `11 ≤ p ≤ 353`, EVERY unit `< p` unconditionally lies in
   `InCleanClosure (105 * p)` (`inCleanClosure_105p_all_lt_p_of_le_353`).
2. **Dyadic-Lift Negative-Case Engine** (`solve_neg_M1_105_dyadic_small_d`):
   Wires `exists_cop105_dyadic_lift_24`, `exists_odd_cop105_four_u` (`B ≥ 33`), and
   `exists_odd_cop105_27_8` (`B ≥ 159`) directly into the stabilizer subgroup algebra for all
   `8 * B * d < 105 * p`.
3. **Conditional Stabilizer Cascade & Master Theorems** (`stabilizer_cascade_to_bound_105`,
   `inCleanClosure_full_of_105p_conditional`, `divisibility_of_105p_conditional`):
   Reduces unconditional full closure and the MO #516491 Divisibility Property for ALL primes
   `p > 420` to the clean modular plug-in interfaces `HasColdStart105`, `HasFourUStep105`,
   and `Has27_8Step105`.
-/

namespace OeisA380328

/-! ## Section 1: Elementary Helpers for `u = 105 * p` -/

private theorem odd_of_prime_ge3_105c {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases h0 : p % 2 = 0
  · exfalso
    have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.2 2 h2 with h1 | h2p <;> omega
  · omega

private theorem hundredFive_mul_prime_odd {p : Nat} (hp : IsPrime p) (hp11 : 11 ≤ p) :
    (105 * p) % 2 = 1 := by
  have hpo := odd_of_prime_ge3_105c hp (by omega)
  rw [Nat.mul_mod, hpo]

private theorem coprime_105p_of_lt_p_105c {p x : Nat} (hp : IsPrime p)
    (hx1 : 1 ≤ x) (hxp : x < p) (hx105 : Nat.gcd x 105 = 1) :
    Nat.gcd x (105 * p) = 1 := by
  have hxp_cop : Nat.gcd x p = 1 := by
    have hd : Nat.gcd x p ∣ p := Nat.gcd_dvd_right x p
    rcases hp.2 (Nat.gcd x p) hd with h1 | h2
    · exact h1
    · exfalso
      have hpx : p ∣ x := h2 ▸ Nat.gcd_dvd_left x p
      have := Nat.le_of_dvd (by omega) hpx
      omega
  rw [Nat.gcd_comm]
  exact Nat.Coprime.mul_left (Nat.coprime_comm.mp hx105) (Nat.coprime_comm.mp hxp_cop)

private theorem coprime_105_of_coprime_105p {p x : Nat} (hcop : Nat.gcd x (105 * p) = 1) :
    Nat.gcd x 105 = 1 := by
  have hd : Nat.gcd x 105 ∣ Nat.gcd x (105 * p) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left x 105)
      (Nat.dvd_trans (Nat.gcd_dvd_right x 105) (Nat.dvd_mul_right 105 p))
  rw [hcop] at hd
  have hpos : 1 ≤ Nat.gcd x 105 := Nat.pos_of_ne_zero (fun hz => by
    have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
  have := Nat.le_of_dvd (by omega) hd
  omega

private theorem mmod_l_105c (a b u : Nat) : ((a % u) * b) % u = (a * b) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mmod_r_105c (a b u : Nat) : (a * (b % u)) % u = (a * b) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem inCleanClosure_gcd_eq_one_105c {u a : Nat} (hu : 2 ≤ u) (ha : InCleanClosure u a) :
    Nat.gcd a u = 1 := by
  induction ha with
  | one => exact Nat.gcd_one_left u
  | @of_dvd b c d _ _ hdvd _ ih =>
    have hcop_b : Nat.gcd (b + c * u) u = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]; exact ih
    have hd_cop : Nat.gcd d u = 1 := by
      have hg : Nat.gcd d u ∣ Nat.gcd (b + c * u) u :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d u) hdvd) (Nat.gcd_dvd_right d u)
      rw [hcop_b] at hg
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg)
        (Nat.pos_of_ne_zero (fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega))
    rw [Nat.gcd_comm, Nat.gcd_rec] at hd_cop
    exact hd_cop
  | @of_mul x y _ _ _ _ ihx ihy =>
    have hxy : Nat.gcd (x * y) u = 1 := gcd_mul_eq_one (by omega) ihx ihy
    rw [Nat.gcd_comm, Nat.gcd_rec] at hxy
    exact hxy

private theorem not_inCleanClosure_of_stab_mul_105c {u g r : Nat}
    (hu : 2 ≤ u) (hg : IsStabilizer u g) (hr1 : 1 ≤ r) (hru : r < u)
    (hr_not : ¬ InCleanClosure u r) :
    ¬ InCleanClosure u ((g * r) % u) := by
  intro hin
  rcases isStabilizer_inv hu hg with ⟨ginv, hst_ginv, hginv_mod⟩
  have hgr_ne0 : (g * r) % u ≠ 0 := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru
  have hgr_lt : (g * r) % u < u := Nat.mod_lt _ (by omega)
  have hback_ne0 : (ginv * ((g * r) % u)) % u ≠ 0 :=
    coprime_mul_mod_ne_zero (by omega) hst_ginv.2.2.1 (by omega) hgr_lt
  have hback_in : InCleanClosure u ((ginv * ((g * r) % u)) % u) :=
    hst_ginv.2.2.2 ((g * r) % u) hin (by omega) hgr_lt hback_ne0
  have hback_eq : (ginv * ((g * r) % u)) % u = r := by
    rw [mmod_r_105c, ← Nat.mul_assoc, ← mmod_l_105c, hginv_mod, Nat.one_mul, Nat.mod_eq_of_lt hru]
  rw [hback_eq] at hback_in
  exact hr_not hback_in

private theorem exists_prime_factor_105c {n : Nat} (hn : 2 ≤ n) :
    ∃ q, IsPrime q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hpm : IsPrime m
    · exact ⟨m, hpm, Nat.dvd_refl m⟩
    · have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hno
        apply hpm
        refine ⟨hn, fun d hd => ?_⟩
        apply Classical.byContradiction
        intro hne
        exact hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun hm => hne (Or.inr hm)⟩
      rcases hex with ⟨d, hdm, hd1, hdm_ne⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun hz => by
        rcases hdm with ⟨k, hk⟩; rw [hz, Nat.zero_mul] at hk; omega)
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdm
      rcases ih d (by omega) (by omega) with ⟨q, hq, hqd⟩
      exact ⟨q, hq, Nat.dvd_trans hqd hdm⟩

private theorem least_missing_unit_105c {u : Nat} (hu : 3 ≤ u)
    (hnot : ¬ ∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a) :
    ∃ r, IsPrime r ∧ 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ ¬ InCleanClosure u r ∧
      (∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x) := by
  have hex : ∃ a, 1 ≤ a ∧ a < u ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a := by
    apply Classical.byContradiction
    intro hno
    apply hnot
    intro a ha1 hau hacop
    apply Classical.byContradiction
    intro hna
    exact hno ⟨a, ha1, hau, hacop, hna⟩
  have hmin_aux : ∀ n, (∃ a, a ≤ n ∧ 1 ≤ a ∧ a < u ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a) →
      ∃ r, 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ ¬ InCleanClosure u r ∧
        (∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x) := by
    intro n
    induction n with
    | zero =>
      rintro ⟨a, ha0, ha1, _⟩; omega
    | succ m ih =>
      rintro ⟨a, ham, ha1, hau, hacop, hna⟩
      by_cases hexm : ∃ b, b ≤ m ∧ 1 ≤ b ∧ b < u ∧ Nat.gcd b u = 1 ∧ ¬ InCleanClosure u b
      · exact ih hexm
      · refine ⟨a, ha1, hau, hacop, hna, fun x hx1 hxr hxcop => ?_⟩
        apply Classical.byContradiction
        intro hnx
        exact hexm ⟨x, by omega, hx1, by omega, hxcop, hnx⟩
  rcases hex with ⟨a0, ha1, hau, hacop, hna⟩
  rcases hmin_aux a0 ⟨a0, Nat.le_refl a0, ha1, hau, hacop, hna⟩ with
    ⟨r, hr1, hru, hrcop, hrnot, hrmin⟩
  have hr2 : 2 ≤ r := by
    by_cases h1 : r = 1
    · subst h1; exact absurd InCleanClosure.one hrnot
    · omega
  have hr_prime : IsPrime r := by
    refine ⟨hr2, fun d hd => ?_⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun hz => by
      rcases hd with ⟨k, hk⟩; rw [hz, Nat.zero_mul] at hk; omega)
    have hd_le : d ≤ r := Nat.le_of_dvd (by omega) hd
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdr : d = r
      · exact Or.inr hdr
      · exfalso
        rcases hd with ⟨e, he⟩
        have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at he; omega)
        have he_lt : e < r := by
          have : 2 * e ≤ d * e := Nat.mul_le_mul_right e (by omega)
          omega
        have hd_cop : Nat.gcd d u = 1 := by
          have hg : Nat.gcd d u ∣ Nat.gcd r u :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d u) ⟨e, he⟩) (Nat.gcd_dvd_right d u)
          rw [hrcop] at hg
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) (Nat.pos_of_ne_zero fun hz => by
            have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
        have he_cop : Nat.gcd e u = 1 := by
          have hg : Nat.gcd e u ∣ Nat.gcd r u :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left e u) ⟨d, by rw [Nat.mul_comm]; exact he⟩)
              (Nat.gcd_dvd_right e u)
          rw [hrcop] at hg
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) (Nat.pos_of_ne_zero fun hz => by
            have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
        have hdin := hrmin d hd_pos (by omega) hd_cop
        have hein := hrmin e he_pos he_lt he_cop
        have hmul_in : InCleanClosure u ((d * e) % u) :=
          InCleanClosure.of_mul hdin hein (by rw [← he]; omega) (by rw [← he, Nat.mod_eq_of_lt hru]; omega)
        rw [← he, Nat.mod_eq_of_lt hru] at hmul_in
        exact hrnot hmul_in
  exact ⟨r, hr_prime, hr1, hru, hrcop, hrnot, hrmin⟩

private theorem isStabilizer_pow_two_105c {u : Nat} (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1) :
    ∀ e, IsStabilizer u ((2 ^ e) % u) := by
  intro e
  induction e with
  | zero =>
    have h1 : (2 ^ 0) % u = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    refine ⟨by omega, by omega, Nat.gcd_one_left u, fun a ha _ hau _ => ?_⟩
    rw [Nat.one_mul, Nat.mod_eq_of_lt hau]
    exact ha
  | succ k ih =>
    have hst2 : IsStabilizer u 2 := isStabilizer_two hu3 hu_odd
    have hmul := isStabilizer_mul (by omega) ih hst2
    have heq : (((2 ^ k) % u) * 2) % u = (2 ^ (k + 1)) % u := by
      rw [mmod_l_105c, Nat.pow_succ]
    rwa [heq] at hmul

/-! ## Section 2: Unconditional Least-Missing-Unit Trichotomy for `u = 105 * p` -/

/-- **Theorem 131 (Unconditional Least-Missing-Unit Trichotomy for `u = 105 * p`)**:
For EVERY prime `p ≥ 11`, if `InCleanClosure (105 * p)` does not cover all of `(ℤ/105pℤ)ˣ`,
then its least missing unit `r` is a prime `11 ≤ r < 105 * p` coprime to `105 * p` satisfying:
- EITHER `r < p ∧ 355 ≤ p ∧ 355 ≤ r ∧ 27 * (105 * p) < 8 * (r * r)`,
- OR `p < r`.

In particular, the entire range `1 ≤ r ≤ min(p - 1, ⌊√(27/8 · 105p)⌋)` is unconditionally
eliminated by `HundredFiveCascade.lean` with zero cold-start hypothesis! -/
theorem inCleanClosure_105p_least_missing_trichotomy {p : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p)
    (hnot : ¬ ∀ a, 1 ≤ a → a < 105 * p → Nat.gcd a (105 * p) = 1 → InCleanClosure (105 * p) a) :
    ∃ r, IsPrime r ∧ 11 ≤ r ∧ r < 105 * p ∧ Nat.gcd r (105 * p) = 1 ∧
      ¬ InCleanClosure (105 * p) r ∧
      (∀ x, 1 ≤ x → x < r → Nat.gcd x (105 * p) = 1 → InCleanClosure (105 * p) x) ∧
      ((r < p ∧ 355 ≤ p ∧ 355 ≤ r ∧ 27 * (105 * p) < 8 * (r * r)) ∨ p < r) := by
  have hu_odd := hundredFive_mul_prime_odd hp hp11
  rcases least_missing_unit_105c (by omega : 3 ≤ 105 * p) hnot with
    ⟨r, hr_prime, hr1, hru, hrcop, hrnot, hrmin⟩
  have hr9 : 9 ≤ r := inCleanClosure_odd_r_gt_eight (by omega) hu_odd hr1 hrcop hrnot
  have hr11 : 11 ≤ r := by
    have h9 : r ≠ 9 := fun h => by subst h; have := hr_prime.2 3 ⟨3, rfl⟩; omega
    have h10 : r ≠ 10 := fun h => by subst h; have := hr_prime.2 2 ⟨5, rfl⟩; omega
    omega
  have hr_ne_p : r ≠ p := fun h => by
    rw [h] at hrcop
    have hd : p ∣ Nat.gcd p (105 * p) := Nat.dvd_gcd (Nat.dvd_refl p) (Nat.dvd_mul_left p 105)
    rw [hrcop] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hrcop105 : Nat.gcd r 105 = 1 := coprime_105_of_coprime_105p hrcop
  refine ⟨r, hr_prime, hr11, hru, hrcop, hrnot, hrmin, ?_⟩
  by_cases hrp : r < p
  · left
    by_cases hr66 : r ≤ 66
    · exfalso
      have hr2 : r * r < 105 * p := by
        have h1 : r * r ≤ 66 * r := Nat.mul_le_mul_right r hr66
        have h2 : 66 * r < 66 * p := Nat.mul_lt_mul_of_pos_left hrp (by omega)
        omega
      exact hrnot (inCleanClosure_contradict_of_multishift_105_small hp hr_prime hr11 (by omega)
        hrp hrcop105 hr2 hrmin)
    · have hr67 : 67 ≤ r := by omega
      by_cases h27 : 8 * (r * r) ≤ 27 * (105 * p)
      · exfalso
        exact hrnot (inCleanClosure_contradict_of_multishift_105_27_8 hp hr_prime hr67 hrp
          hrcop105 h27 hrmin)
      · have hgt : 27 * (105 * p) < 8 * (r * r) := by omega
        have hp355 : 355 ≤ p := by
          have h1 : 8 * (r * r) < 8 * (p * p) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hrp hrp) (by omega)
          have h2 : 2835 * p < 8 * (p * p) := by omega
          have h3 : 2835 * p < (8 * p) * p := by rw [Nat.mul_assoc]; exact h2
          have h4 : 2835 < 8 * p := Nat.lt_of_mul_lt_mul_right h3
          omega
        have hr355 : 355 ≤ r := by
          apply Classical.byContradiction
          intro hlt
          have hle : r ≤ 354 := by omega
          have hrr : r * r ≤ 354 * 354 := Nat.mul_le_mul hle hle
          have hp_mul : 27 * (105 * 355) ≤ 27 * (105 * p) :=
            Nat.mul_le_mul_left 27 (Nat.mul_le_mul_left 105 hp355)
          omega
        exact ⟨hrp, hp355, hr355, hgt⟩
  · right; omega

/-- **Theorem 132 (Unconditional Sub-`p` Coverage for All Primes `11 ≤ p ≤ 353`)**:
For EVERY prime `11 ≤ p ≤ 353`, EVERY unit `1 ≤ a < p` (`gcd(a, 105 * p) = 1`)
unconditionally lies in `InCleanClosure (105 * p)`. -/
theorem inCleanClosure_105p_all_lt_p_of_le_353 {p : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hp353 : p ≤ 353) :
    ∀ a, 1 ≤ a → a < p → Nat.gcd a (105 * p) = 1 → InCleanClosure (105 * p) a := by
  by_cases hall : ∀ a, 1 ≤ a → a < 105 * p → Nat.gcd a (105 * p) = 1 → InCleanClosure (105 * p) a
  · intro a ha1 hap hacop
    exact hall a ha1 (by omega) hacop
  · rcases inCleanClosure_105p_least_missing_trichotomy hp hp11 hall with
      ⟨r, _, _, _, _, _, hrmin, htri⟩
    have hpr : p < r := by
      rcases htri with ⟨_, hp355, _, _⟩ | hlt
      · omega
      · exact hlt
    intro a ha1 hap hacop
    exact hrmin a ha1 (by omega) hacop

/-! ## Section 3: Dyadic-Lift Negative-Case Engine (`8 * B * d < 105 * p`) -/

private theorem exists_mod_inv_coprime_105c {d w : Nat} (hw : 2 ≤ w) (hcop : Nat.gcd d w = 1) :
    ∃ x, x < w ∧ (x * d) % w = 1 := by
  rcases exists_eq_of_lt_bound w (fun k => (d ^ k) % w) (fun k _ => Nat.mod_lt _ (by omega)) with
    ⟨i, j, hij, _, heq⟩
  let m := j - i
  have hm1 : 1 ≤ m := by omega
  have hcop_pow : ∀ k, Nat.gcd (d ^ k) w = 1 := by
    intro k
    induction k with
    | zero => exact Nat.gcd_one_left w
    | succ t ih => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ih hcop
  have hpow_eq : (d ^ m) % w = 1 := by
    have h1 : (d ^ i * (d ^ m % w)) % w = (d ^ i * 1) % w := by
      rw [mmod_r_105c, ← Nat.pow_add, show i + m = j by omega, Nat.mul_one, heq]
    have hlt1 : (d ^ m) % w < w := Nat.mod_lt _ (by omega)
    have hlt2 : 1 < w := by omega
    by_cases hle : 1 ≤ (d ^ m) % w
    · have hdvd : w ∣ d ^ i * ((d ^ m) % w - 1) := by
        rw [Nat.mul_sub]
        have hge : d ^ i * 1 ≤ d ^ i * ((d ^ m) % w) := Nat.mul_le_mul_left _ hle
        have hdiv1 := Nat.div_add_mod (d ^ i * ((d ^ m) % w)) w
        have hdiv2 := Nat.div_add_mod (d ^ i * 1) w
        have hq : d ^ i * 1 / w ≤ d ^ i * ((d ^ m) % w) / w := Nat.div_le_div_right hge
        refine ⟨d ^ i * ((d ^ m) % w) / w - d ^ i * 1 / w, ?_⟩
        rw [Nat.mul_sub]
        have hq' : w * (d ^ i * 1 / w) ≤ w * (d ^ i * ((d ^ m) % w) / w) := Nat.mul_le_mul_left w hq
        omega
      have hdvd2 : w ∣ (d ^ m) % w - 1 := dvd_of_coprime_mul (hcop_pow i) hdvd
      by_cases hz : (d ^ m) % w - 1 = 0
      · omega
      · have := Nat.le_of_dvd (by omega) hdvd2; omega
    · exfalso
      have hz : (d ^ m) % w = 0 := by omega
      have hwd : w ∣ d ^ m := Nat.dvd_of_mod_eq_zero hz
      have hg : w ∣ Nat.gcd (d ^ m) w := Nat.dvd_gcd hwd (Nat.dvd_refl w)
      rw [hcop_pow m] at hg
      have := Nat.le_of_dvd (by omega) hg; omega
  refine ⟨(d ^ (m - 1)) % w, Nat.mod_lt _ (by omega), ?_⟩
  rw [mmod_l_105c, ← Nat.pow_succ, show (m - 1).succ = m by omega, hpow_eq]

/-- **Theorem 133 (Dyadic-Lift Negative-Case Solver for `8 * B * d < 105 * p`)**:
Directly wires `exists_cop105_dyadic_lift_24` into the stabilizer subgroup of `u = 105 * p`:
for any odd witness `w` (`gcd(w, 105) = 1`, `3 * w ≤ B < p`, `den * (B + 1) ≤ num * w`)
and any `(g0 * a) % u + d = u` with `gcd(d, w) = 1` and `8 * B * d < u`, produces a stabilizer
`g` with `den * (B + 1) * ((g * a) % u) ≤ num * u`. -/
theorem solve_neg_M1_105_dyadic_small_d {p B num den a w d g0 : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hBp : B < p)
    (hw2 : 2 ≤ w) (hw_odd : w % 2 = 1) (hw_cop105 : Nat.gcd w 105 = 1)
    (h3w : 3 * w ≤ B) (hw_bound : den * (B + 1) ≤ num * w)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hcop_dw : Nat.gcd d w = 1) (h8Bd : 8 * B * d < 105 * p)
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p) :
    ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p) := by
  let u := 105 * p
  have hu_odd : u % 2 = 1 := hundredFive_mul_prime_odd hp hp11
  have hu3 : 3 ≤ u := by omega
  have hwu : w < u := by omega
  have hw_cop_u : Nat.gcd w u = 1 := coprime_105p_of_lt_p_105c hp (by omega) (by omega) hw_cop105
  have hst_w : IsStabilizer u w := hstab w (by omega) (by omega) hw_cop_u
  rcases exists_mod_inv_coprime_105c hw2 hcop_dw with ⟨dinv, _, hdinv⟩
  let k0 := (u * dinv) % w
  have hk0_lt : k0 < w := Nat.mod_lt _ (by omega)
  have hk0_ne0 : k0 ≠ 0 := by
    intro h0
    have hwd : w ∣ u * dinv := Nat.dvd_of_mod_eq_zero h0
    have hdinv_cop : Nat.gcd dinv w = 1 := by
      have h1 : Nat.gcd dinv w ∣ (dinv * d) % w := by
        have hdvd1 : Nat.gcd dinv w ∣ dinv * d := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left dinv w) d
        have hdvd2 : Nat.gcd dinv w ∣ w := Nat.gcd_dvd_right dinv w
        have hdiv := Nat.div_add_mod (dinv * d) w
        rcases hdvd1 with ⟨q1, hq1⟩
        rcases hdvd2 with ⟨q2, hq2⟩
        refine ⟨q1 - q2 * ((dinv * d) / w), ?_⟩
        rw [Nat.mul_sub, ← Nat.mul_assoc]
        have hmul : Nat.gcd dinv w * q2 * ((dinv * d) / w) = w * ((dinv * d) / w) := by rw [← hq2]
        omega
      rw [hdinv] at h1
      have hpos : 1 ≤ Nat.gcd dinv w := Nat.pos_of_ne_zero (fun hz => by
        have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
      have := Nat.le_of_dvd (by omega) h1
      omega
    have hwu_dvd : w ∣ u := dvd_of_coprime_mul hdinv_cop (by rw [Nat.mul_comm]; exact hwd)
    have hg : w ∣ Nat.gcd w u := Nat.dvd_gcd (Nat.dvd_refl w) hwu_dvd
    rw [hw_cop_u] at hg
    have := Nat.le_of_dvd (by omega) hg
    omega
  rcases exists_cop105_dyadic_lift_24 w k0 hw_odd hw_cop105 hk0_lt with
    ⟨j, e, hj24, he3, h2e_dvd, hk'_cop105, hk'_lt⟩
  let K := k0 + j * w
  let k' := K / 2 ^ e
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
  have h2e_le8 : 2 ^ e ≤ 8 := by
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hK_eq : 2 ^ e * k' = K := Nat.mul_div_cancel' h2e_dvd
  have hK_pos : 1 ≤ K := by omega
  have hk'_pos : 1 ≤ k' :=
    Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at hK_eq; omega)
  have hk'_lt' : k' < 3 * w := hk'_lt
  have hk'_leB : k' ≤ B := by omega
  have hk'_cop_u : Nat.gcd k' u = 1 :=
    coprime_105p_of_lt_p_105c hp hk'_pos (by omega) hk'_cop105
  have hst_k' : IsStabilizer u k' := hstab k' hk'_pos hk'_leB hk'_cop_u
  have hst_2e : IsStabilizer u ((2 ^ e) % u) := isStabilizer_pow_two_105c hu3 hu_odd e
  have hK_lt_8B : K < 8 * B := by
    have h1 : K < 24 * w := by
      have : j * w ≤ 23 * w := Nat.mul_le_mul_right w (by omega)
      omega
    omega
  have hKd_lt_u : K * d < u := by
    have h1 : K * d < (8 * B) * d := Nat.mul_lt_mul_of_pos_right hK_lt_8B (by omega)
    omega
  have hKd_mod_w : (K * d) % w = u % w := by
    have h1 : (K * d) % w = (k0 * d) % w := by
      change ((k0 + j * w) * d) % w = (k0 * d) % w
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm w d, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    have h2 : (k0 * d) % w = u % w := by
      change (((u * dinv) % w) * d) % w = u % w
      rw [mmod_l_105c, Nat.mul_assoc, ← mmod_r_105c, hdinv, Nat.mul_one]
    rw [h1, h2]
  have hw_dvd : w ∣ u - K * d := by
    have hdiv1 := Nat.div_add_mod u w
    have hdiv2 := Nat.div_add_mod (K * d) w
    have hq_le : (K * d) / w ≤ u / w := Nat.div_le_div_right (by omega)
    have hq_mul : w * ((K * d) / w) ≤ w * (u / w) := Nat.mul_le_mul_left w hq_le
    refine ⟨u / w - (K * d) / w, ?_⟩
    rw [Nat.mul_sub]
    omega
  let y := (u - K * d) / w
  have hwy : w * y = u - K * d := Nat.mul_div_cancel' hw_dvd
  have hy_lt_u : y < u := by
    have : 2 * y ≤ w * y := Nat.mul_le_mul_right y hw2
    omega
  rcases isStabilizer_inv (by omega) hst_w with ⟨winv, hst_winv, hwinv_mod⟩
  let g2k := (((2 ^ e) % u) * k') % u
  have hst_g2k : IsStabilizer u g2k := isStabilizer_mul (by omega) hst_2e hst_k'
  have hg2k_eq : g2k = K % u := by
    change (((2 ^ e) % u) * k') % u = K % u
    rw [mmod_l_105c, hK_eq]
  let g := (((winv * g2k) % u) * g0) % u
  have hst_g : IsStabilizer u g :=
    isStabilizer_mul (by omega) (isStabilizer_mul (by omega) hst_winv hst_g2k) hst_g0
  have hga_eq : (g * a) % u = y := by
    have h1 : (g * a) % u = (winv * ((K * ((g0 * a) % u)) % u)) % u := by
      change (((((winv * g2k) % u) * g0) % u) * a) % u = _
      rw [mmod_l_105c, Nat.mul_assoc, mmod_l_105c, Nat.mul_assoc,
          ← mmod_r_105c winv (g2k * (g0 * a)), hg2k_eq, mmod_l_105c,
          ← mmod_r_105c K (g0 * a)]
    have h2 : (K * ((g0 * a) % u)) % u = u - K * d := by
      have hsub : K * ((g0 * a) % u) = (K - 1) * u + (u - K * d) := by
        have hKd : K * ((g0 * a) % u) + K * d = K * u := by
          rw [← Nat.mul_add, hx_neg]
        have hK1u : (K - 1) * u + u = K * u := by
          calc (K - 1) * u + u = (K - 1) * u + 1 * u := by rw [Nat.one_mul]
            _ = (K - 1 + 1) * u := (Nat.add_mul _ _ _).symm
            _ = K * u := by rw [Nat.sub_add_cancel hK_pos]
        omega
      have hKd_pos : 1 ≤ K * d := Nat.mul_pos hK_pos hd1
      rw [hsub, Nat.mul_comm (K - 1) u, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, ← hwy, ← Nat.mul_assoc, ← mmod_l_105c, hwinv_mod, Nat.one_mul, Nat.mod_eq_of_lt hy_lt_u]
  refine ⟨g, hst_g, ?_⟩
  rw [hga_eq]
  have hwy_le : w * y ≤ u := by omega
  have h1 : den * (B + 1) * y ≤ num * w * y := Nat.mul_le_mul_right y hw_bound
  have h2 : num * w * y = num * (w * y) := Nat.mul_assoc num w y
  have h3 : num * (w * y) ≤ num * u := Nat.mul_le_mul_left num hwy_le
  exact Nat.le_trans h1 (h2 ▸ h3)

/-- Convenience instantiation of `solve_neg_M1_105_dyadic_small_d` for `4 * u` (`B ≥ 33`). -/
theorem solve_neg_M1_105_four_u_small_d {p B a d g0 : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hB33 : 33 ≤ B) (hBp : B < p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d)
    (hstrip : ∀ w, 2 ≤ w → w ≤ B → Nat.gcd w 105 = 1 → Nat.gcd d w = 1)
    (h8Bd : 8 * B * d < 105 * p)
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p) :
    ∃ g, IsStabilizer (105 * p) g ∧ (B + 1) * ((g * a) % (105 * p)) ≤ 4 * (105 * p) := by
  rcases exists_odd_cop105_four_u hB33 with ⟨w, hw2, hw_odd, hw_cop105, hw4, h3w⟩
  rcases solve_neg_M1_105_dyadic_small_d (num := 4) (den := 1) hp hp11 hBp hw2 hw_odd hw_cop105
      h3w (by simpa using hw4) hstab hst_g0 hd1 (hstrip w hw2 (by omega) hw_cop105) h8Bd hx_neg
    with ⟨g, hsg, hgb⟩
  rw [Nat.one_mul] at hgb
  exact ⟨g, hsg, hgb⟩

/-- Convenience instantiation of `solve_neg_M1_105_dyadic_small_d` for `(27 / 8) * u` (`B ≥ 159`). -/
theorem solve_neg_M1_105_27_8_small_d {p B a d g0 : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hB159 : 159 ≤ B) (hBp : B < p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d)
    (hstrip : ∀ w, 2 ≤ w → w ≤ B → Nat.gcd w 105 = 1 → Nat.gcd d w = 1)
    (h8Bd : 8 * B * d < 105 * p)
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p) :
    ∃ g, IsStabilizer (105 * p) g ∧ 8 * (B + 1) * ((g * a) % (105 * p)) ≤ 27 * (105 * p) := by
  rcases exists_odd_cop105_27_8 hB159 with ⟨w, hw2, hw_odd, hw_cop105, hw27, h3w⟩
  exact solve_neg_M1_105_dyadic_small_d (num := 27) (den := 8) hp hp11 hBp hw2 hw_odd hw_cop105
    h3w hw27 hstab hst_g0 hd1 (hstrip w hw2 (by omega) hw_cop105) h8Bd hx_neg

/-! ## Section 4: Conditional Stabilizer Cascade & Master Theorems for `u = 105 * p` -/

/-- Cold-start stabilizer base up to `B0` for `u = 105 * p`.
(For `B0 = 33`, since `IsStabilizer (105 * p) 2` holds unconditionally and stabilizers form
a subgroup, this reduces to the 7 odd primes `{11, 13, 17, 19, 23, 29, 31}`.) -/
def HasColdStart105 (p B0 : Nat) : Prop :=
  ∀ s, 1 ≤ s → s ≤ B0 → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s

/-- Modular `4 * u` stabilizer cascade step interface for `u = 105 * p` (`B0 ≤ B < p`). -/
def HasFourUStep105 (p B0 : Nat) : Prop :=
  ∀ B, B0 ≤ B → B < p →
    (∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s) →
    ∀ a, 1 ≤ a → a < 105 * p → Nat.gcd a (105 * p) = 1 →
      ∃ g, IsStabilizer (105 * p) g ∧ (B + 1) * ((g * a) % (105 * p)) ≤ 4 * (105 * p)

/-- Modular `(27 / 8) * u` stabilizer cascade step interface for `u = 105 * p` (`B1 ≤ B < p`). -/
def Has27_8Step105 (p B1 : Nat) : Prop :=
  ∀ B, B1 ≤ B → B < p →
    (∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s) →
    ∀ a, 1 ≤ a → a < 105 * p → Nat.gcd a (105 * p) = 1 →
      ∃ g, IsStabilizer (105 * p) g ∧ 8 * (B + 1) * ((g * a) % (105 * p)) ≤ 27 * (105 * p)

/-- **Theorem 134 (Stabilizer Cascade Induction for `u = 105 * p`)**:
Given a cold-start base up to `B0` and the `4 * u` cascade step for `B0 ≤ B < p`,
any `B < p` where all units `≤ B` lie in `InCleanClosure (105 * p)` upgrades to
`IsStabilizer (105 * p) s` for all units `1 ≤ s ≤ B`. -/
theorem stabilizer_cascade_to_bound_105 {p B0 B : Nat}
    (_hp : IsPrime p) (hp11 : 11 ≤ p) (hBp : B < p)
    (hcold : HasColdStart105 p B0)
    (hstep4 : HasFourUStep105 p B0)
    (hclean : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → InCleanClosure (105 * p) s) :
    ∀ k, k ≤ B → ∀ s, 1 ≤ s → s ≤ k → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s := by
  intro k
  induction k with
  | zero => intro _ s hs1 hs0; omega
  | succ m ih =>
    intro hm1 s hs1 hs_le hscop
    by_cases hsB0 : s ≤ B0
    · exact hcold s hs1 hsB0 hscop
    · by_cases hsm : s ≤ m
      · exact ih (by omega) s hs1 hsm hscop
      · have hs_eq : s = m + 1 := by omega
        subst hs_eq
        have hstab_m : ∀ t, 1 ≤ t → t ≤ m → Nat.gcd t (105 * p) = 1 → IsStabilizer (105 * p) t :=
          ih (by omega)
        exact isStabilizer_of_coset_bound (by omega) (hclean (m + 1) hs1 hm1 hscop)
          hs1 (by omega) hscop (fun a ha ha1 hau =>
            hstep4 m (by omega) (by omega) hstab_m a ha1 hau
              (inCleanClosure_gcd_eq_one_105c (by omega) ha))

/-- **Theorem 135 (Conditional Master Theorem for `u = 105 * p`, Full Clean Closure)**:
For EVERY prime `p > 420` and any cold-start cutoff `B0 ≤ 420` (e.g. `B0 = 33`),
if `105 * p` satisfies `HasColdStart105 p B0`, `HasFourUStep105 p B0`, and `Has27_8Step105 p 354`,
then `InCleanClosure (105 * p)` covers ALL of `(ℤ / 105p ℤ)ˣ`. -/
theorem inCleanClosure_full_of_105p_conditional {p B0 : Nat}
    (hp : IsPrime p) (hp421 : 421 ≤ p) (hB0_le : B0 ≤ 420)
    (hcold : HasColdStart105 p B0)
    (hstep4 : HasFourUStep105 p B0)
    (hstep27 : Has27_8Step105 p 354) :
    ∀ a, 1 ≤ a → a < 105 * p → Nat.gcd a (105 * p) = 1 → InCleanClosure (105 * p) a := by
  by_cases hall : ∀ a, 1 ≤ a → a < 105 * p → Nat.gcd a (105 * p) = 1 → InCleanClosure (105 * p) a
  · exact hall
  · exfalso
    rcases inCleanClosure_105p_least_missing_trichotomy hp (by omega) hall with
      ⟨r, _, hr11, hru, hrcop, hrnot, hrmin, htri⟩
    rcases htri with ⟨hrp, _, hr355, h27_lt⟩ | hpr
    · -- Case 1: `355 ≤ r < p` and `27 * (105 * p) < 8 * r^2`
      have hstab_r : ∀ s, 1 ≤ s → s ≤ r - 1 → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s :=
        stabilizer_cascade_to_bound_105 hp (by omega) (by omega : r - 1 < p) hcold hstep4
          (fun s hs1 hsle hscop => hrmin s hs1 (by omega) hscop) (r - 1) (Nat.le_refl _)
      rcases hstep27 (r - 1) (by omega) (by omega) hstab_r r (by omega) hru hrcop with
        ⟨g, hst_g, hbound⟩
      have hr1_eq : r - 1 + 1 = r := by omega
      rw [hr1_eq] at hbound
      have hmul_lt : 8 * r * ((g * r) % (105 * p)) < 8 * r * r := by
        have h1 : 8 * r * r = 8 * (r * r) := Nat.mul_assoc 8 r r
        omega
      have hgr_lt_r : (g * r) % (105 * p) < r := Nat.lt_of_mul_lt_mul_left hmul_lt
      have hgr_ne0 : (g * r) % (105 * p) ≠ 0 :=
        coprime_mul_mod_ne_zero (by omega) hst_g.2.2.1 (by omega) hru
      have hgr_cop : Nat.gcd ((g * r) % (105 * p)) (105 * p) = 1 :=
        gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hst_g.2.2.1 hrcop)
      have hgr_in : InCleanClosure (105 * p) ((g * r) % (105 * p)) :=
        hrmin ((g * r) % (105 * p)) (by omega) hgr_lt_r hgr_cop
      exact not_inCleanClosure_of_stab_mul_105c (by omega) hst_g (by omega) hru hrnot hgr_in
    · -- Case 2: `p < r` (and `420 < p < r`, so all units `≤ 420` lie in `InCleanClosure (105 * p)`)
      have hstab_420 : ∀ s, 1 ≤ s → s ≤ 420 → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s :=
        stabilizer_cascade_to_bound_105 hp (by omega) (by omega : 420 < p) hcold hstep4
          (fun s hs1 hsle hscop => hrmin s hs1 (by omega) hscop) 420 (Nat.le_refl _)
      rcases hstep4 420 hB0_le (by omega) hstab_420 r (by omega) hru hrcop with
        ⟨g, hst_g, hbound⟩
      -- `421 * ((g * r) % (105 * p)) ≤ 4 * (105 * p) = 420 * p < 421 * p`, hence `(g * r) % u < p < r`!
      have hgr_lt_p : (g * r) % (105 * p) < p := by omega
      have hgr_ne0 : (g * r) % (105 * p) ≠ 0 :=
        coprime_mul_mod_ne_zero (by omega) hst_g.2.2.1 (by omega) hru
      have hgr_cop : Nat.gcd ((g * r) % (105 * p)) (105 * p) = 1 :=
        gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hst_g.2.2.1 hrcop)
      have hgr_in : InCleanClosure (105 * p) ((g * r) % (105 * p)) :=
        hrmin ((g * r) % (105 * p)) (by omega) (by omega) hgr_cop
      exact not_inCleanClosure_of_stab_mul_105c (by omega) hst_g (by omega) hru hrnot hgr_in

/-- **Theorem 136 (Conditional MO #516491 Divisibility Property for `u = 105 * p`, `p > 420`)**:
Directly connects `inCleanClosure_full_of_105p_conditional` to the original MathOverflow #516491
Divisibility Property for any valid period `q` with `q / 2 = 105 * p`. -/
theorem divisibility_of_105p_conditional (n q p B0 : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp421 : 421 ≤ p) (hB0_le : B0 ≤ 420)
    (hq_half : q / 2 = 105 * p)
    (hcold : HasColdStart105 p B0)
    (hstep4 : HasFourUStep105 p B0)
    (hstep27 : Has27_8Step105 p 354) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q := by
  apply divisibility_of_full_clean_closure n q hn h3 hv
  rw [hq_half]
  exact inCleanClosure_full_of_105p_conditional hp hp421 hB0_le hcold hstep4 hstep27

end OeisA380328
