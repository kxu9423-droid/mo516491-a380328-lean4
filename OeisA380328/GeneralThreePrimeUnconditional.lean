import OeisA380328.FifteenPrimeComplete

namespace OeisA380328

/-!
# GeneralThreePrimeUnconditional.lean — Unconditional Resolution of `u = q1 * q2 * p` (`p > 4 * q1 * q2`) & `u = 21 * p`

This module lifts the `u = 15 * p` proof architecture to arbitrary three-prime moduli `u = q1 * q2 * p`:

- **Theorem 119 (`stabilizer_cascade_to_bound_two_primes`)**: Base-free two-prime stabilizer cascade
  from `s ≤ 8` up to ANY `B < u` for ALL distinct odd primes `3 ≤ q1 < q2` with `(q1, q2) ≠ (3, 5)`.
- **Theorem 120 (`inCleanClosure_full_of_twentyone_mul_prime`)**: Complete unconditional resolution
  of `u = 21 * p` for ALL primes `p ≥ 11` (second infinite `ω(u) = 3` family).
- **Theorem 121 (`divisibility_of_twentyone_mul_prime`)**: End-to-end MO #516491 divisibility
  for ALL valid periods `q` with `q / 2 = 21 * p` (`p ≥ 11` prime).
- **Theorem 122 (`inCleanClosure_full_of_three_prime_gt_four_mul`)**: For EVERY pair of distinct
  odd primes `3 ≤ q1 < q2` and EVERY prime `p > 4 * q1 * q2`,
  `InCleanClosure (q1 * q2 * p) = (ℤ / (q1 * q2 * p)ℤ)ˣ` (ZERO finite exceptions!).
- **Theorem 123 (`divisibility_of_three_prime_gt_four_mul`)**: End-to-end MO #516491 divisibility
  for ALL valid periods `q` with `q / 2 = q1 * q2 * p`, `3 ≤ q1 < q2`, `4 * q1 * q2 < p`.

Zero `sorry`, zero `native_decide`, zero Mathlib, strictly standard axioms.
-/

/-! ## Section 1: Elementary helpers & modular inverse -/

private theorem odd_of_prime_ge3_g3 {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases h0 : p % 2 = 0
  · have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := hp.2 2 h2
    omega
  · omega

private theorem coprime_q1q2p_of_not_dvd {q1 q2 p x : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (h1 : x % q1 ≠ 0) (h2 : x % q2 ≠ 0) (h3 : ¬ p ∣ x) :
    Nat.gcd x (q1 * q2 * p) = 1 := by
  have hg1 : Nat.gcd x q1 = 1 := gcd_prime_eq_one_of_not_dvd hq1 (fun hd => h1 (Nat.mod_eq_zero_of_dvd hd))
  have hg2 : Nat.gcd x q2 = 1 := gcd_prime_eq_one_of_not_dvd hq2 (fun hd => h2 (Nat.mod_eq_zero_of_dvd hd))
  have hg3 : Nat.gcd x p = 1 := gcd_prime_eq_one_of_not_dvd hp h3
  have hx1 : 1 ≤ x := by
    by_cases hx0 : x = 0
    · subst hx0; simp at h1
    · omega
  have hx12 : Nat.gcd (q1 * q2) x = 1 :=
    gcd_mul_eq_one hx1
      (by rw [Nat.gcd_comm]; exact hg1) (by rw [Nat.gcd_comm]; exact hg2)
  have hx123 : Nat.gcd (q1 * q2 * p) x = 1 :=
    gcd_mul_eq_one hx1
      hx12 (by rw [Nat.gcd_comm]; exact hg3)
  rw [Nat.gcd_comm]
  exact hx123

private theorem coprime_q1q2p_of_lt_p {q1 q2 p x : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (hx1 : 1 ≤ x) (hxp : x < p) (h1 : x % q1 ≠ 0) (h2 : x % q2 ≠ 0) :
    Nat.gcd x (q1 * q2 * p) = 1 :=
  coprime_q1q2p_of_not_dvd hq1 hq2 hp h1 h2 (fun hd => by
    have := Nat.le_of_dvd hx1 hd; omega)

private theorem not_dvd_of_gcd_mul_left {a b x : Nat} (ha : 2 ≤ a) (h : Nat.gcd x (a * b) = 1) :
    x % a ≠ 0 := by
  intro h0
  have hax : a ∣ x := Nat.dvd_of_mod_eq_zero h0
  have hab : a ∣ a * b := Nat.dvd_mul_right a b
  have hag : a ∣ Nat.gcd x (a * b) := Nat.dvd_gcd hax hab
  rw [h] at hag
  have := Nat.le_of_dvd (by omega) hag
  omega

private theorem not_dvd_of_gcd_mul_right {a b x : Nat} (hb : 2 ≤ b) (h : Nat.gcd x (a * b) = 1) :
    x % b ≠ 0 := by
  rw [Nat.mul_comm] at h
  exact not_dvd_of_gcd_mul_left hb h

private theorem least_missing_unit_g3 {u : Nat} (hu : 3 ≤ u)
    (hnot : ¬ (∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a)) :
    ∃ r, IsPrime r ∧ 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ ¬ InCleanClosure u r ∧
      (∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x) := by
  have hex : ∃ a, 1 ≤ a ∧ a < u ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a := by
    by_cases hnone : ∀ a, ¬ (1 ≤ a ∧ a < u ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a)
    · exact absurd (fun a ha1 hau hcop => by
        by_cases hin : InCleanClosure u a
        · exact hin
        · exact absurd ⟨ha1, hau, hcop, hin⟩ (hnone a)) hnot
    · rcases Classical.not_forall.mp hnone with ⟨a, ha⟩
      exact ⟨a, Classical.not_not.mp ha⟩
  rcases hex with ⟨a0, ha0⟩
  have hmin_ex : ∃ r, 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ ¬ InCleanClosure u r ∧
      (∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x) := by
    induction a0 using Nat.strongRecOn with
    | ind n ih =>
      by_cases hmin : ∀ x, 1 ≤ x → x < n → Nat.gcd x u = 1 → InCleanClosure u x
      · exact ⟨n, ha0.1, ha0.2.1, ha0.2.2.1, ha0.2.2.2, hmin⟩
      · have hnot' : ∃ x, x < n ∧ 1 ≤ x ∧ x < u ∧ Nat.gcd x u = 1 ∧ ¬ InCleanClosure u x := by
          by_cases hno : ∀ x, ¬ (x < n ∧ 1 ≤ x ∧ x < u ∧ Nat.gcd x u = 1 ∧ ¬ InCleanClosure u x)
          · exfalso; apply hmin; intro x hx1 hxn hcop_x
            by_cases hin : InCleanClosure u x
            · exact hin
            · exact absurd ⟨hxn, hx1, by omega, hcop_x, hin⟩ (hno x)
          · rcases Classical.not_forall.mp hno with ⟨x, hx⟩
            exact ⟨x, Classical.not_not.mp hx⟩
        rcases hnot' with ⟨x, hxn, hx1, hxu, hcop_x, hx_not⟩
        exact ih x hxn ⟨hx1, hxu, hcop_x, hx_not⟩
  rcases hmin_ex with ⟨r, hr1, hru, hrcop, hrnot, hrmin⟩
  exact ⟨r, inCleanClosure_least_missing_is_prime hu hr1 hru hrcop hrnot hrmin,
    hr1, hru, hrcop, hrnot, hrmin⟩

private theorem not_inCleanClosure_of_stab_mul_g3 {u g r : Nat}
    (hu : 2 ≤ u) (hg : IsStabilizer u g) (hr1 : 1 ≤ r) (hru : r < u)
    (hr_not : ¬ InCleanClosure u r) :
    ¬ InCleanClosure u ((g * r) % u) := by
  intro hy
  rcases isStabilizer_inv hu hg with ⟨gi, hgi, hgi_g⟩
  have hy_ne0 : (g * r) % u ≠ 0 :=
    coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru
  have hy1 : 1 ≤ (g * r) % u := by omega
  have hyu : (g * r) % u < u := Nat.mod_lt _ (by omega)
  have hprod_ne0 : (gi * ((g * r) % u)) % u ≠ 0 :=
    coprime_mul_mod_ne_zero (by omega) hgi.2.2.1 hy1 hyu
  have hin := hgi.2.2.2 ((g * r) % u) hy hy1 hyu hprod_ne0
  have heq : (gi * ((g * r) % u)) % u = r := by
    calc (gi * ((g * r) % u)) % u
        = (gi * (g * r)) % u := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((gi * g) * r) % u := by rw [Nat.mul_assoc]
      _ = (((gi * g) % u) * (r % u)) % u := by rw [Nat.mul_mod]
      _ = (1 * r) % u := by rw [hgi_g, Nat.mod_eq_of_lt hru]
      _ = r := by rw [Nat.one_mul, Nat.mod_eq_of_lt hru]
  rw [heq] at hin
  exact hr_not hin

private theorem inCleanClosure_gcd_eq_one_g3 {u a : Nat} (hu : 2 ≤ u) (ha : InCleanClosure u a) :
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
    rw [Nat.gcd_comm] at hd_cop
    rw [Nat.gcd_rec] at hd_cop
    exact hd_cop
  | @of_mul x y _ _ _ _ ihx ihy =>
    have hxy : Nat.gcd (x * y) u = 1 := gcd_mul_eq_one (by omega) ihx ihy
    rw [Nat.gcd_comm] at hxy
    rw [Nat.gcd_rec] at hxy
    exact hxy

private theorem exists_mod_inv_coprime_g3 {w d : Nat} (hw : 2 ≤ w) (hcop : Nat.gcd d w = 1) :
    ∃ z, z < w ∧ (z * d) % w = 1 := by
  have hd_pos : 1 ≤ d := by
    by_cases h0 : d = 0
    · subst h0; simp at hcop; omega
    · omega
  rcases exists_eq_of_lt_bound w (fun k => (d ^ k) % w) (fun k _ => Nat.mod_lt _ (by omega)) with
    ⟨i, j, hij, _, heq⟩
  have hpow_cop : ∀ m, Nat.gcd (d ^ m) w = 1 := fun m => by
    induction m with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ih hcop
  have hpos : 1 ≤ d ^ (j - i) := Nat.one_le_pow _ _ hd_pos
  have hd_dvd : w ∣ d ^ i * (d ^ (j - i) - 1) := by
    have hmul : d ^ i * (d ^ (j - i) - 1) + d ^ i = d ^ j := by
      calc d ^ i * (d ^ (j - i) - 1) + d ^ i
          = d ^ i * (d ^ (j - i) - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = d ^ i * d ^ (j - i) := by rw [Nat.sub_add_cancel hpos]
        _ = d ^ (i + (j - i)) := by rw [← Nat.pow_add]
        _ = d ^ j := by rw [Nat.add_sub_of_le (by omega)]
    apply Nat.dvd_of_mod_eq_zero
    have h1 : (d ^ i * (d ^ (j - i) - 1) + d ^ i) % w = d ^ i % w := by rw [hmul, ← heq]
    rw [Nat.add_mod] at h1
    have ha : d ^ i * (d ^ (j - i) - 1) % w < w := Nat.mod_lt _ (by omega)
    have hb : d ^ i % w < w := Nat.mod_lt _ (by omega)
    by_cases hlt : d ^ i * (d ^ (j - i) - 1) % w + d ^ i % w < w
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega)] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
  have hd2 : w ∣ (d ^ (j - i) - 1) := dvd_of_coprime_mul (hpow_cop i) hd_dvd
  have hmod1 : d ^ (j - i) % w = 1 := by
    have h0 : (d ^ (j - i) - 1) % w = 0 := Nat.mod_eq_zero_of_dvd hd2
    have hsplit : d ^ (j - i) = (d ^ (j - i) - 1) + 1 := by omega
    rw [hsplit, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨(d ^ (j - i - 1)) % w, Nat.mod_lt _ (by omega), ?_⟩
  calc ((d ^ (j - i - 1) % w) * d) % w
      = (d ^ (j - i - 1) * d) % w := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = d ^ (j - i - 1 + 1) % w := by rw [Nat.pow_succ]
    _ = d ^ (j - i) % w := by rw [Nat.sub_add_cancel (by omega)]
    _ = 1 := hmod1

/-! ## Section 2: Base-Free Two-Prime Stabilizer Cascade (`stabilizer_cascade_to_bound_two_primes`) -/

private theorem custom_wk_from_w {u q1 q2 B w : Nat}
    (hw2 : 2 ≤ w) (hwB : w ≤ B) (hwq1 : w % q1 ≠ 0) (hwq2 : w % q2 ≠ 0)
    (hbound : 1 * (B + 1) ≤ 4 * w)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → Nat.gcd h u = 1)
    (hpick : ∀ k0, 1 ≤ k0 → k0 < w →
      ∃ k, 1 ≤ k ∧ k ≤ B ∧ k % q1 ≠ 0 ∧ k % q2 ≠ 0 ∧ k % w = k0) :
    ∀ d, 1 ≤ d → (∀ w', 2 ≤ w' → w' ≤ B → w' % q1 ≠ 0 → w' % q2 ≠ 0 → Nat.gcd d w' = 1) →
      ∃ w' k, 2 ≤ w' ∧ w' ≤ B ∧ w' % q1 ≠ 0 ∧ w' % q2 ≠ 0 ∧
        1 * (B + 1) ≤ 4 * w' ∧ 1 ≤ k ∧ k ≤ B ∧ k % q1 ≠ 0 ∧ k % q2 ≠ 0 ∧
        (k * d) % w' = u % w' := by
  intro d _ hcop_dw
  have hdw : Nat.gcd d w = 1 := hcop_dw w hw2 hwB hwq1 hwq2
  rcases exists_mod_inv_coprime_g3 hw2 hdw with ⟨dinv, _, hdinv⟩
  let k0 := (u * dinv) % w
  have hk0_lt : k0 < w := Nat.mod_lt _ (by omega)
  have hk0_pos : 1 ≤ k0 := by
    by_cases hz : k0 = 0
    · exfalso
      have hw_dvd_ud : w ∣ u * dinv := Nat.dvd_of_mod_eq_zero hz
      have hw_cop_u : Nat.gcd w u = 1 := hcop_lt w (by omega) hwB hwq1 hwq2
      have hw_dvd_dinv : w ∣ dinv := Nat.Coprime.dvd_of_dvd_mul_left hw_cop_u hw_dvd_ud
      have h0' : (dinv * d) % w = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hw_dvd_dinv (Nat.dvd_mul_right dinv d))
      omega
    · omega
  rcases hpick k0 hk0_pos hk0_lt with ⟨k, hk1, hkB, hkq1, hkq2, hkw⟩
  have hmod : (k * d) % w = u % w := by
    calc (k * d) % w
        = ((k % w) * (d % w)) % w := Nat.mul_mod k d w
      _ = (k0 * (d % w)) % w := by rw [hkw]
      _ = (((u * dinv) % w) * (d % w)) % w := rfl
      _ = ((u * dinv) * d) % w := (Nat.mul_mod (u * dinv) d w).symm
      _ = (u * (dinv * d)) % w := by rw [Nat.mul_assoc]
      _ = ((u % w) * ((dinv * d) % w)) % w := Nat.mul_mod u (dinv * d) w
      _ = ((u % w) * 1) % w := by rw [hdinv]
      _ = u % w := by rw [Nat.mul_one, Nat.mod_mod]
  exact ⟨w, k, hw2, hwB, hwq1, hwq2, hbound, hk1, hkB, hkq1, hkq2, hmod⟩

private theorem stabilizer_cascade_step_two_primes_small_prime {u q1 q2 B a : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq1_lt_q2 : q1 < q2)
    (hne_35 : ¬ (q1 = 3 ∧ q2 = 5))
    (hB_mem : B = 10 ∨ B = 12 ∨ B = 16 ∨ B = 18 ∨ B = 22 ∨ B = 28 ∨ B = 30)
    (hBu : B < u)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (ha1 : 1 ≤ a) (hau : a < u) (ha_cop : Nat.gcd a u = 1) :
    ∃ g, IsStabilizer u g ∧ (B + 1) * ((g * a) % u) ≤ 4 * u := by
  have hq1_odd : q1 % 2 = 1 := odd_of_prime_ge3_g3 hq1 hq1_3
  have hq2_odd : q2 % 2 = 1 := odd_of_prime_ge3_g3 hq2 (by omega)
  have h2_nd : ∀ q, IsPrime q → 3 ≤ q → ∀ k, (2 ^ k) % q ≠ 0 := by
    intro q hq hq3 k
    induction k with
    | zero => rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]; omega
    | succ m ih =>
      intro h0
      have hd : q ∣ 2 ^ m * 2 := by rw [← Nat.pow_succ]; exact Nat.dvd_of_mod_eq_zero h0
      have hcop2 : Nat.gcd q 2 = 1 := by
        rw [Nat.gcd_comm]
        exact gcd_prime_eq_one_of_not_dvd hq (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      have hd' : q ∣ 2 ^ m := Nat.Coprime.dvd_of_dvd_mul_right hcop2 hd
      exact ih (Nat.mod_eq_zero_of_dvd hd')
  have run_gen : ∀ hw_choice,
      ∃ g, IsStabilizer u g ∧ 1 * (B + 1) * ((g * a) % u) ≤ 4 * u :=
    fun hw_choice =>
      stabilizer_cascade_step_two_primes_gen (num := 4) (den := 1)
        hu_odd hu15 hq1 hq1_3 hq2 (by omega) (by omega)
        (by rcases hB_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        hBu (by omega) (by omega)
        (by rcases hB_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        (by rcases hB_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        hcop_lt hstab hw_choice ha1 hau ha_cop
  suffices h : ∃ g, IsStabilizer u g ∧ 1 * (B + 1) * ((g * a) % u) ≤ 4 * u by
    rcases h with ⟨g, hg, hb⟩
    rw [Nat.one_mul] at hb
    exact ⟨g, hg, hb⟩
  rcases hB_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- B = 10 (s = 11)
    by_cases hq1_3' : q1 = 3
    · subst hq1_3'
      by_cases hq2_7 : q2 = 7
      · subst hq2_7
        exact run_gen (Or.inr (Or.inr (custom_wk_from_w (w := 5) (by omega) (by omega) (by omega) (by omega) (by omega) hcop_lt (fun k0 hk01 hk05 => by
          have : k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨2, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨8, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩))))
      · have hq2_ge11 : 11 ≤ q2 := by
          have : q2 ≠ 4 ∧ q2 ≠ 5 ∧ q2 ≠ 6 ∧ q2 ≠ 8 ∧ q2 ≠ 9 ∧ q2 ≠ 10 := by
            refine ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩
            intro h; subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
          omega
        exact run_gen (Or.inr (Or.inr (custom_wk_from_w (w := 4) (by omega) (by omega) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by omega) hcop_lt (fun k0 hk01 hk04 => by
          have : k0 = 1 ∨ k0 = 2 ∨ k0 = 3 := by omega
          rcases this with rfl | rfl | rfl
          · exact ⟨1, by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩
          · exact ⟨2, by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩
          · exact ⟨7, by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩))))
    · have hq1_ge5 : 5 ≤ q1 := by omega
      exact run_gen (Or.inl ⟨3, by omega, by omega,
        by rw [Nat.mod_eq_of_lt (by omega)]; omega,
        by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega, by omega⟩)
  · -- B = 12 (s = 13): w = 4
    exact run_gen (Or.inl ⟨4, by omega, by omega,
      h2_nd q1 hq1 hq1_3 2, h2_nd q2 hq2 (by omega) 2, by omega, by omega⟩)
  · -- B = 16 (s = 17)
    by_cases h5 : q1 ≠ 5 ∧ q2 ≠ 5
    · have h5q1 : 5 % q1 ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
        have hq1_5 : q1 = 3 ∨ q1 = 5 := by omega
        rcases hq1_5 with rfl | rfl <;> omega
      have h5q2 : 5 % q2 ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
        omega
      exact run_gen (Or.inl ⟨5, by omega, by omega, h5q1, h5q2, by omega, by omega⟩)
    · have hq1_5 : q1 = 5 := by
        by_cases hq1_eq5 : q1 = 5
        · exact hq1_eq5
        · exfalso
          have hq2_eq5 : q2 = 5 := by omega
          have hq1_eq3 : q1 = 3 := by omega
          exact hne_35 ⟨hq1_eq3, hq2_eq5⟩
      subst hq1_5
      have hq2_ge7 : 7 ≤ q2 := by omega
      by_cases hq2_11 : q2 = 11
      · subst hq2_11
        exact run_gen (Or.inr (Or.inr (custom_wk_from_w (w := 7) (by omega) (by omega) (by omega) (by omega) (by omega) hcop_lt (fun k0 hk01 hk07 => by
          have : k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 ∨ k0 = 6 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨2, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨3, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨12, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨6, by omega, by omega, by omega, by omega, by omega⟩))))
      · have h11_q2 : 11 % q2 ≠ 0 := by
          intro h0
          have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
          have : q2 = 7 ∨ q2 = 9 ∨ q2 = 11 := by omega
          rcases this with rfl | rfl | rfl <;> omega
        exact run_gen (Or.inr (Or.inr (custom_wk_from_w (w := 6) (by omega) (by omega) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by omega) hcop_lt (fun k0 hk01 hk06 => by
          have : k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩
          · exact ⟨2, by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩
          · exact ⟨3, by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩
          · exact ⟨4, by omega, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩
          · exact ⟨11, by omega, by omega, by omega, h11_q2, by omega⟩))))
  · -- B = 18 (s = 19)
    by_cases hq1_3' : q1 = 3
    · subst hq1_3'
      have hq2_ge7 : 7 ≤ q2 := by omega
      exact run_gen (Or.inl ⟨5, by omega, by omega, by omega,
        by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega, by omega⟩)
    · have hq1_ge5 : 5 ≤ q1 := by omega
      have h6_nd : ∀ q, IsPrime q → 5 ≤ q → 6 % q ≠ 0 := by
        intro q hq hq5 h0
        have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
        have hqo := odd_of_prime_ge3_g3 hq (by omega)
        have hq5' : q = 5 := by omega
        subst hq5'
        omega
      exact run_gen (Or.inl ⟨6, by omega, by omega, h6_nd q1 hq1 hq1_ge5, h6_nd q2 hq2 (by omega), by omega, by omega⟩)
  · -- B = 22 (s = 23)
    by_cases hq1_3' : q1 = 3
    · subst hq1_3'
      by_cases hq2_7 : q2 = 7
      · subst hq2_7
        exact run_gen (Or.inr (Or.inr (custom_wk_from_w (w := 10) (by omega) (by omega) (by omega) (by omega) (by omega) hcop_lt (fun k0 hk01 hk10 => by
          have : k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 ∨ k0 = 6 ∨ k0 = 7 ∨ k0 = 8 ∨ k0 = 9 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨2, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨13, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨5, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨16, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨17, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨8, by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨19, by omega, by omega, by omega, by omega, by omega⟩))))
      · have hq2_ge11 : 11 ≤ q2 := by
          have : q2 ≠ 4 ∧ q2 ≠ 5 ∧ q2 ≠ 6 ∧ q2 ≠ 8 ∧ q2 ≠ 9 ∧ q2 ≠ 10 := by
            refine ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩
            intro h; subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
          omega
        exact run_gen (Or.inl ⟨7, by omega, by omega, by omega,
          by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega, by omega⟩)
    · have hq1_ge5 : 5 ≤ q1 := by omega
      have h6_nd : ∀ q, IsPrime q → 5 ≤ q → 6 % q ≠ 0 := by
        intro q hq hq5 h0
        have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
        have hqo := odd_of_prime_ge3_g3 hq (by omega)
        have hq5' : q = 5 := by omega
        subst hq5'
        omega
      exact run_gen (Or.inl ⟨6, by omega, by omega, h6_nd q1 hq1 hq1_ge5, h6_nd q2 hq2 (by omega), by omega, by omega⟩)
  · -- B = 28 (s = 29): w = 8
    exact run_gen (Or.inl ⟨8, by omega, by omega,
      h2_nd q1 hq1 hq1_3 3, h2_nd q2 hq2 (by omega) 3, by omega, by omega⟩)
  · -- B = 30 (s = 31): w = 8
    exact run_gen (Or.inl ⟨8, by omega, by omega,
      h2_nd q1 hq1 hq1_3 3, h2_nd q2 hq2 (by omega) 3, by omega, by omega⟩)

/-- **Theorem 119 (Base-Free General Two-Prime Stabilizer Cascade up to ANY `B < u`)**:
For ANY odd `u ≥ 15`, ANY distinct odd primes `3 ≤ q1 < q2` with `(q1, q2) ≠ (3, 5)`, and ANY `B < u`,
cascades `IsStabilizer u s` all the way from `s ≤ 8` up to `B`. -/
private theorem mem_small_primes_le_36 {k : Nat} (hk9 : 9 ≤ k) (hk36 : k ≤ 36)
    (h2 : k % 2 ≠ 0) (h3 : k % 3 ≠ 0) (h5 : k % 5 ≠ 0) :
    k = 11 ∨ k = 13 ∨ k = 17 ∨ k = 19 ∨ k = 23 ∨ k = 29 ∨ k = 31 := by
  have : ∀ n ∈ List.range 37, 9 ≤ n → n % 2 ≠ 0 → n % 3 ≠ 0 → n % 5 ≠ 0 →
      n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23 ∨ n = 29 ∨ n = 31 := by decide
  exact this k (List.mem_range.mpr (by omega)) hk9 h2 h3 h5

theorem stabilizer_cascade_to_bound_two_primes {u q1 q2 B : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq1_lt_q2 : q1 < q2)
    (hne_35 : ¬ (q1 = 3 ∧ q2 = 5))
    (hBu : B < u)
    (hclean : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → InCleanClosure u s)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → Nat.gcd h u = 1) :
    ∀ k, k ≤ B → ∀ s, 1 ≤ s → s ≤ k → Nat.gcd s u = 1 → IsStabilizer u s := by
  intro k
  induction k with
  | zero => intro _ s hs1 hs0; omega
  | succ m ih =>
    intro hm1 s hs1 hs_le hs_cop
    by_cases hs8 : s ≤ 8
    · exact isStabilizer_of_le_eight_odd (by omega) hu_odd hs1 hs8 hs_cop
    · by_cases hsm : s ≤ m
      · exact ih (by omega) s hs1 hsm hs_cop
      · have hs_eq : s = m + 1 := by omega
        subst hs_eq
        have hstab_m : ∀ t, 1 ≤ t → t ≤ m → Nat.gcd t u = 1 → IsStabilizer u t :=
          ih (by omega)
        have hcop_m : ∀ h, 1 ≤ h → h ≤ m → h % q1 ≠ 0 → h % q2 ≠ 0 → Nat.gcd h u = 1 :=
          fun h hh1 hhm h1 h2 => hcop_lt h hh1 (by omega) h1 h2
        by_cases hm36 : 36 ≤ m
        · exact isStabilizer_of_coset_bound (by omega) (hclean (m + 1) hs1 hm1 hs_cop)
            hs1 (by omega) hs_cop (fun a ha ha1 hau =>
              stabilizer_cascade_step_two_primes_four_u hu_odd hu15 hq1 hq1_3 hq2 (by omega) (by omega)
                hm36 (by omega) hcop_m hstab_m ha1 hau (inCleanClosure_gcd_eq_one_g3 (by omega) ha))
        · -- 9 ≤ m + 1 ≤ 36: either composite (free via isStabilizer_mul!) or one of 7 primes
          by_cases hcomp : ∃ d, 2 ≤ d ∧ d < m + 1 ∧ d ∣ (m + 1)
          · rcases hcomp with ⟨d, hd2, hdlt, hdvd⟩
            let e := (m + 1) / d
            have hde : d * e = m + 1 := Nat.mul_div_cancel' hdvd
            have he2 : 2 ≤ e := by
              by_cases he1 : e ≤ 1
              · have : d * e ≤ d * 1 := Nat.mul_le_mul_left d he1
                omega
              · omega
            have helt : e < m + 1 := by
              have : 2 * e ≤ d * e := Nat.mul_le_mul_right e hd2
              omega
            have hd_cop : Nat.gcd d u = 1 := by
              have hg : Nat.gcd d u ∣ Nat.gcd (m + 1) u :=
                Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d u) hdvd) (Nat.gcd_dvd_right d u)
              rw [hs_cop] at hg
              exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg)
                (Nat.pos_of_ne_zero (fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega))
            have he_cop : Nat.gcd e u = 1 := by
              have he_dvd : e ∣ m + 1 := ⟨d, by rw [Nat.mul_comm]; exact hde.symm⟩
              have hg : Nat.gcd e u ∣ Nat.gcd (m + 1) u :=
                Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left e u) he_dvd) (Nat.gcd_dvd_right e u)
              rw [hs_cop] at hg
              exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg)
                (Nat.pos_of_ne_zero (fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega))
            have hst_d : IsStabilizer u d := hstab_m d (by omega) (by omega) hd_cop
            have hst_e : IsStabilizer u e := hstab_m e (by omega) (by omega) he_cop
            have hst_mul := isStabilizer_mul (by omega) hst_d hst_e
            rw [hde, Nat.mod_eq_of_lt (by omega)] at hst_mul
            exact hst_mul
          · -- m + 1 ∈ [9, 36] has no proper divisor => m ∈ {10, 12, 16, 18, 22, 28, 30}
            have hm_mem : m = 10 ∨ m = 12 ∨ m = 16 ∨ m = 18 ∨ m = 22 ∨ m = 28 ∨ m = 30 := by
              have hnodiv : ∀ d, 2 ≤ d → d < m + 1 → (m + 1) % d ≠ 0 := fun d hd2 hdlt h0 =>
                hcomp ⟨d, hd2, hdlt, Nat.dvd_of_mod_eq_zero h0⟩
              have h2 := hnodiv 2 (by omega) (by omega)
              have h3 := hnodiv 3 (by omega) (by omega)
              have h5 := hnodiv 5 (by omega) (by omega)
              have hsp := mem_small_primes_le_36 (by omega) (by omega) h2 h3 h5
              omega
            exact isStabilizer_of_coset_bound (by omega) (hclean (m + 1) hs1 hm1 hs_cop)
              hs1 (by omega) hs_cop (fun a ha ha1 hau =>
                stabilizer_cascade_step_two_primes_small_prime hu_odd hu15 hq1 hq1_3 hq2 hq1_lt_q2 hne_35
                  hm_mem (by omega) hcop_m hstab_m ha1 hau (inCleanClosure_gcd_eq_one_g3 (by omega) ha))

/-! ## Section 3: Universal Two-Prime Inclusion-Exclusion & Multiplicative Pigeonhole -/

private def cop2List (q1 q2 n : Nat) : List Nat :=
  (List.range n).filterMap fun i =>
    let x := i + 1
    if x % q1 != 0 && x % q2 != 0 then some x else none

private def countCop2 (q1 q2 n : Nat) : Nat :=
  (cop2List q1 q2 n).length

private theorem countCop2_succ (q1 q2 n : Nat) :
    countCop2 q1 q2 (n + 1) =
      countCop2 q1 q2 n + (if (n + 1) % q1 != 0 && (n + 1) % q2 != 0 then 1 else 0) := by
  unfold countCop2 cop2List
  rw [List.range_succ, List.filterMap_append, List.length_append]
  by_cases h : ((n + 1) % q1 != 0 && (n + 1) % q2 != 0) = true
  · simp only [List.filterMap_cons, List.filterMap_nil, h, ↓reduceIte, List.length_cons, List.length_nil]
  · have hf : ((n + 1) % q1 != 0 && (n + 1) % q2 != 0) = false := Bool.eq_false_iff.mpr h
    simp only [List.filterMap_cons, List.filterMap_nil, hf, Bool.false_eq_true, ↓reduceIte, List.length_nil]

private theorem div_succ_eq (n q : Nat) (hq : 1 ≤ q) :
    (n + 1) / q = n / q + (if (n + 1) % q = 0 then 1 else 0) := by
  have h1 := Nat.div_add_mod n q
  have h2 := Nat.div_add_mod (n + 1) q
  have hr1 : n % q < q := Nat.mod_lt n (by omega)
  have hr2 : (n + 1) % q < q := Nat.mod_lt (n + 1) (by omega)
  by_cases h0 : (n + 1) % q = 0
  · simp only [h0, ↓reduceIte]
    have hmul : q * ((n + 1) / q) = q * (n / q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hnr : n % q = q - 1 := by
        by_cases hlt : n % q + 1 < q
        · have : (n + 1) % q = n % q + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
            · exact Nat.mod_eq_of_lt hlt
          omega
        · omega
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmul
  · simp only [h0, ↓reduceIte]
    have hmul : q * ((n + 1) / q) = q * (n / q) := by
      have hnr : n % q + 1 < q := by
        by_cases hlt : n % q + 1 < q
        · exact hlt
        · exfalso
          have hnr' : n % q = q - 1 := by omega
          have : (n + 1) % q = 0 := by
            have : n + 1 = q * (n / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            rw [this, Nat.mul_mod_right]
          exact h0 this
      have hrem : (n + 1) % q = n % q + 1 := by
        have : n + 1 = q * (n / q) + (n % q + 1) := by omega
        rw [this, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hnr]
      omega
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmul
    omega

private theorem countCop2_inclusion_exclusion {q1 q2 : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2) (n : Nat) :
    countCop2 q1 q2 n + n / q1 + n / q2 = n + n / (q1 * q2) := by
  have hq1_pos : 1 ≤ q1 := by have := hq1.1; omega
  have hq2_pos : 1 ≤ q2 := by have := hq2.1; omega
  have hq12_pos : 1 ≤ q1 * q2 := Nat.mul_pos hq1_pos hq2_pos
  have hcop12 : Nat.gcd q1 q2 = 1 := gcd_prime_eq_one_of_not_dvd hq2 (fun hd => by
    rcases hq1.2 q2 hd with h1 | h2
    · have := hq2.1; omega
    · exact hne h2.symm)
  induction n with
  | zero => simp [countCop2, cop2List]
  | succ m ih =>
    rw [countCop2_succ, div_succ_eq m q1 hq1_pos, div_succ_eq m q2 hq2_pos,
        div_succ_eq m (q1 * q2) hq12_pos]
    have hiff : (m + 1) % (q1 * q2) = 0 ↔ (m + 1) % q1 = 0 ∧ (m + 1) % q2 = 0 := by
      constructor
      · intro h0
        have hd := Nat.dvd_of_mod_eq_zero h0
        exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right q1 q2) hd),
               Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left q2 q1) hd)⟩
      · rintro ⟨h1, h2⟩
        have hd1 := Nat.dvd_of_mod_eq_zero h1
        have hd2 := Nat.dvd_of_mod_eq_zero h2
        rcases hd1 with ⟨k, hk⟩
        have hq2k : q2 ∣ k := by
          have hcop21 : Nat.gcd q2 q1 = 1 := by rw [Nat.gcd_comm]; exact hcop12
          rw [hk] at hd2
          exact Nat.Coprime.dvd_of_dvd_mul_left hcop21 hd2
        rcases hq2k with ⟨j, hj⟩
        have h12 : q1 * q2 ∣ m + 1 := ⟨j, by rw [hk, hj, Nat.mul_assoc]⟩
        exact Nat.mod_eq_zero_of_dvd h12
    by_cases h1 : (m + 1) % q1 = 0
    · by_cases h2 : (m + 1) % q2 = 0
      · have h12 : (m + 1) % (q1 * q2) = 0 := hiff.mpr ⟨h1, h2⟩
        simp only [h1, h2, h12, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        omega
      · have h12 : (m + 1) % (q1 * q2) ≠ 0 := fun h => h2 (hiff.mp h).2
        simp only [h1, h2, h12, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        omega
    · by_cases h2 : (m + 1) % q2 = 0
      · have h12 : (m + 1) % (q1 * q2) ≠ 0 := fun h => h1 (hiff.mp h).1
        simp only [h1, h2, h12, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        omega
      · have h12 : (m + 1) % (q1 * q2) ≠ 0 := fun h => h1 (hiff.mp h).1
        have hboth : ((m + 1) % q1 != 0 && (m + 1) % q2 != 0) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨h1, h2⟩
        simp only [h1, h2, h12, hboth, ↓reduceIte]
        omega

private theorem countCop2_lower_bound_seven {q1 q2 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1) (hq2 : IsPrime q2) (hq1_lt_q2 : q1 < q2)
    (hne_35 : ¬ (q1 = 3 ∧ q2 = 5)) (n : Nat) :
    4 * n ≤ 7 * countCop2 q1 q2 n + 6 := by
  have hie := countCop2_inclusion_exclusion hq1 hq2 (by omega) n
  have hq1_pos : 1 ≤ q1 := by omega
  have hq2_pos : 1 ≤ q2 := by omega
  have hq12_pos : 1 ≤ q1 * q2 := Nat.mul_pos hq1_pos hq2_pos
  have hd1 : q1 * (n / q1) ≤ n := Nat.mul_div_le n q1
  have hd2 : q2 * (n / q2) ≤ n := Nat.mul_div_le n q2
  have hd12 : n ≤ q1 * q2 * (n / (q1 * q2)) + (q1 * q2 - 1) := by
    have hdm := Nat.div_add_mod n (q1 * q2)
    have hlt := Nat.mod_lt n (by omega : 0 < q1 * q2)
    omega
  -- Multiply inclusion-exclusion by q1 * q2:
  have hmul : q1 * q2 * countCop2 q1 q2 n + q2 * (q1 * (n / q1)) + q1 * (q2 * (n / q2)) =
      q1 * q2 * n + q1 * q2 * (n / (q1 * q2)) := by
    have h1 : q1 * q2 * (countCop2 q1 q2 n + n / q1 + n / q2) =
        q1 * q2 * (n + n / (q1 * q2)) := congrArg (q1 * q2 * ·) hie
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h1
    have ha : q1 * q2 * (n / q1) = q2 * (q1 * (n / q1)) := by
      rw [Nat.mul_comm q1 q2, Nat.mul_assoc]
    have hb : q1 * q2 * (n / q2) = q1 * (q2 * (n / q2)) := by
      rw [Nat.mul_assoc]
    rw [ha, hb] at h1
    exact h1
  have hbound_q : (q1 - 1) * (q2 - 1) * n ≤ q1 * q2 * countCop2 q1 q2 n + (q1 * q2 - 1) := by
    have h2 : q2 * (q1 * (n / q1)) ≤ q2 * n := Nat.mul_le_mul_left q2 hd1
    have h3 : q1 * (q2 * (n / q2)) ≤ q1 * n := Nat.mul_le_mul_left q1 hd2
    have hexp : (q1 - 1) * (q2 - 1) + q1 + q2 = q1 * q2 + 1 := by
      have hq1e : q1 = (q1 - 1) + 1 := by omega
      have hq2e : q2 = (q2 - 1) + 1 := by omega
      calc (q1 - 1) * (q2 - 1) + q1 + q2
          = (q1 - 1) * (q2 - 1) + ((q1 - 1) + 1) + ((q2 - 1) + 1) := by rw [← hq1e, ← hq2e]
        _ = ((q1 - 1) + 1) * ((q2 - 1) + 1) + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        _ = q1 * q2 + 1 := by rw [← hq1e, ← hq2e]
    have hexp_n : (q1 - 1) * (q2 - 1) * n + q1 * n + q2 * n = q1 * q2 * n + n := by
      calc (q1 - 1) * (q2 - 1) * n + q1 * n + q2 * n
          = ((q1 - 1) * (q2 - 1) + q1 + q2) * n := by rw [Nat.add_mul, Nat.add_mul]
        _ = (q1 * q2 + 1) * n := by rw [hexp]
        _ = q1 * q2 * n + n := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hratio : 4 * (q1 * q2) ≤ 7 * ((q1 - 1) * (q2 - 1)) := by
    by_cases hq1_3' : q1 = 3
    · subst hq1_3'
      have hq2_ge7 : 7 ≤ q2 := by
        have hqo := odd_of_prime_ge3_g3 hq2 (by omega)
        omega
      have : (3 - 1) * (q2 - 1) = 2 * (q2 - 1) := rfl
      rw [this]; omega
    · have hq1_ge5 : 5 ≤ q1 := by
        have hqo := odd_of_prime_ge3_g3 hq1 hq1_3; omega
      have hq2_ge7 : 7 ≤ q2 := by
        have hqo := odd_of_prime_ge3_g3 hq2 (by omega); omega
      have hexp : (q1 - 1) * (q2 - 1) + q1 + q2 = q1 * q2 + 1 := by
        have hq1e : q1 = (q1 - 1) + 1 := by omega
        have hq2e : q2 = (q2 - 1) + 1 := by omega
        calc (q1 - 1) * (q2 - 1) + q1 + q2
            = (q1 - 1) * (q2 - 1) + ((q1 - 1) + 1) + ((q2 - 1) + 1) := by rw [← hq1e, ← hq2e]
          _ = ((q1 - 1) + 1) * ((q2 - 1) + 1) + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          _ = q1 * q2 + 1 := by rw [← hq1e, ← hq2e]
      have hsum : 7 * q1 + 7 * q2 ≤ 3 * (q1 * q2) := by
        have h1 : 5 * q2 ≤ q1 * q2 := Nat.mul_le_mul_right q2 hq1_ge5
        have h2 : 7 * q1 ≤ q1 * q2 := by rw [Nat.mul_comm 7 q1]; exact Nat.mul_le_mul_left q1 hq2_ge7
        have h3 : 7 * q2 ≤ 2 * (q1 * q2) := by omega
        omega
      omega
  have hmul7 : 4 * (q1 * q2) * n ≤ 7 * (q1 * q2 * countCop2 q1 q2 n + (q1 * q2 - 1)) := by
    calc 4 * (q1 * q2) * n
        ≤ 7 * ((q1 - 1) * (q2 - 1)) * n := Nat.mul_le_mul_right n hratio
      _ = 7 * ((q1 - 1) * (q2 - 1) * n) := by rw [Nat.mul_assoc]
      _ ≤ 7 * (q1 * q2 * countCop2 q1 q2 n + (q1 * q2 - 1)) := Nat.mul_le_mul_left 7 hbound_q
  have hq12_factor : q1 * q2 * (4 * n) < q1 * q2 * (7 * countCop2 q1 q2 n + 7) := by
    have h1 : q1 * q2 * (4 * n) = 4 * (q1 * q2) * n := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q1 * q2) 4]
    have h2 : q1 * q2 * (7 * countCop2 q1 q2 n + 7) =
        7 * (q1 * q2 * countCop2 q1 q2 n) + 7 * (q1 * q2) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (q1 * q2) 7, Nat.mul_assoc]
    rw [h1, h2]
    omega
  have hlt : 4 * n < 7 * countCop2 q1 q2 n + 7 :=
    Nat.lt_of_mul_lt_mul_left hq12_factor
  omega

private theorem countCop2_double_gt {q1 q2 r : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1) (hq2 : IsPrime q2) (hq1_lt_q2 : q1 < q2)
    (hne_35 : ¬ (q1 = 3 ∧ q2 = 5)) (hr11 : 11 ≤ r) :
    r - 1 < countCop2 q1 q2 (r - 1) + countCop2 q1 q2 (r - 1) := by
  by_cases hr14 : 14 ≤ r
  · have hb := countCop2_lower_bound_seven hq1 hq1_3 hq2 hq1_lt_q2 hne_35 (r - 1)
    omega
  · have hie := countCop2_inclusion_exclusion hq1 hq2 (by omega) (r - 1)
    have hq2_ge7 : 7 ≤ q2 := by
      have hqo1 := odd_of_prime_ge3_g3 hq1 hq1_3
      have hqo2 := odd_of_prime_ge3_g3 hq2 (by omega)
      omega
    have hd1 : (r - 1) / q1 ≤ (r - 1) / 3 := Nat.div_le_div_left hq1_3 (by omega)
    have hd2 : (r - 1) / q2 ≤ (r - 1) / 7 := Nat.div_le_div_left hq2_ge7 (by omega)
    have he0 : 0 ≤ (r - 1) / (q1 * q2) := Nat.zero_le _
    have hr_cases : r = 11 ∨ r = 12 ∨ r = 13 := by omega
    rcases hr_cases with rfl | rfl | rfl <;> omega

private theorem countCop2_eight_ninths_gt {q1 q2 r : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1) (hq2 : IsPrime q2) (hq1_lt_q2 : q1 < q2)
    (hne_35 : ¬ (q1 = 3 ∧ q2 = 5)) (hr23 : 23 ≤ r) :
    r - 1 < countCop2 q1 q2 ((8 * r) / 9) + countCop2 q1 q2 (r - 1) := by
  have hb1 := countCop2_lower_bound_seven hq1 hq1_3 hq2 hq1_lt_q2 hne_35 ((8 * r) / 9)
  have hb2 := countCop2_lower_bound_seven hq1 hq1_3 hq2 hq1_lt_q2 hne_35 (r - 1)
  omega

private theorem mem_cop2List_iff {q1 q2 n x : Nat} :
    x ∈ cop2List q1 q2 n ↔ 1 ≤ x ∧ x ≤ n ∧ x % q1 ≠ 0 ∧ x % q2 ≠ 0 := by
  unfold cop2List
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hsome⟩
    split at hsome
    · rename_i hc
      injection hsome with hx
      subst hx
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      exact ⟨by omega, by omega, hc.1, hc.2⟩
    · contradiction
  · rintro ⟨hx1, hxn, h1, h2⟩
    refine ⟨x - 1, by omega, ?_⟩
    have heq : x - 1 + 1 = x := by omega
    rw [heq]
    have hc : ((x % q1 != 0 && x % q2 != 0) = true) := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨h1, h2⟩
    simp [hc]

private theorem nodup_cop2List (q1 q2 n : Nat) : (cop2List q1 q2 n).Nodup := by
  induction n with
  | zero => simp [cop2List]
  | succ m ih =>
    unfold cop2List
    rw [List.range_succ, List.filterMap_append]
    by_cases h : ((m + 1) % q1 != 0 && (m + 1) % q2 != 0) = true
    · simp only [List.filterMap_cons, List.filterMap_nil, h, ↓reduceIte]
      rw [List.nodup_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      have hmem : a ∈ cop2List q1 q2 m := ha
      have ⟨_, ham, _, _⟩ := mem_cop2List_iff.mp hmem
      omega
    · have hf : ((m + 1) % q1 != 0 && (m + 1) % q2 != 0) = false := Bool.eq_false_iff.mpr h
      simp only [List.filterMap_cons, List.filterMap_nil, hf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ih

private theorem length_le_of_nodup_subset_g3 {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (by simp)
    have ht_sub : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun heq => hnd.1 (by rw [← heq]; exact hx))).mpr (hsub x (by simp [hx]))
    have ih := length_le_of_nodup_subset_g3 t (l2.erase a) hnd.2 ht_sub
    have hlen : (l2.erase a).length + 1 = l2.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem exists_mem_of_length_sum_gt_g3 {α : Type} [DecidableEq α]
    (l1 l2 U : List α) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hsub1 : ∀ x ∈ l1, x ∈ U) (hsub2 : ∀ x ∈ l2, x ∈ U)
    (hgt : U.length < l1.length + l2.length) :
    ∃ x, x ∈ l1 ∧ x ∈ l2 := by
  by_cases hex : ∃ x, x ∈ l1 ∧ x ∈ l2
  · exact hex
  · exfalso
    have hdisj : ∀ x ∈ l1, x ∉ l2 := fun x hx1 hx2 => hex ⟨x, hx1, hx2⟩
    have hnd12 : (l1 ++ l2).Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb heq => hdisj a ha (by rw [heq]; exact hb)⟩
    have hsub12 : ∀ x ∈ l1 ++ l2, x ∈ U := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hsub1 x h1
      · exact hsub2 x h2
    have hle := length_le_of_nodup_subset_g3 (l1 ++ l2) U hnd12 hsub12
    rw [List.length_append] at hle
    omega

private theorem exists_mod_inv_prime_g3 {r y : Nat} (hr : IsPrime r) (hy1 : 1 ≤ y) (hyr : y < r) :
    ∃ z, 1 ≤ z ∧ z < r ∧ (y * z) % r = 1 := by
  have hcop : Nat.gcd y r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun hd => by
    have := Nat.le_of_dvd hy1 hd; omega)
  rcases exists_mod_inv_coprime_g3 hr.1 hcop with ⟨z, hzr, hz1⟩
  rw [Nat.mul_comm] at hz1
  have hzp : 1 ≤ z := by
    by_cases h0 : z = 0
    · subst h0; simp at hz1
    · omega
  exact ⟨z, hzp, hzr, hz1⟩

private theorem pigeonhole_cop2_inv {u q1 q2 r lim : Nat}
    (hr : IsPrime r) (hr_cop : Nat.gcd r u = 1)
    (hlim : lim ≤ r - 1)
    (hcnt : r - 1 < countCop2 q1 q2 lim + countCop2 q1 q2 (r - 1)) :
    ∃ x y, 1 ≤ x ∧ x ≤ r - 1 ∧ x % q1 ≠ 0 ∧ x % q2 ≠ 0 ∧
           1 ≤ y ∧ y ≤ lim ∧ y % q1 ≠ 0 ∧ y % q2 ≠ 0 ∧
           r ∣ (x * y + u) := by
  have hr2 : 2 ≤ r := hr.1
  have hu_mod_ne0 : u % r ≠ 0 := by
    intro h0
    have hru_dvd : r ∣ u := Nat.dvd_of_mod_eq_zero h0
    have hrg : r ∣ Nat.gcd r u := Nat.dvd_gcd (Nat.dvd_refl r) hru_dvd
    rw [hr_cop] at hrg
    have := Nat.le_of_dvd (by omega) hrg
    omega
  let invMod (y : Nat) : Nat :=
    if h : 1 ≤ y ∧ y < r then
      let z := Classical.choose (exists_mod_inv_prime_g3 hr h.1 h.2)
      ((r - u % r) * z) % r
    else 0
  have hinv_spec : ∀ y, 1 ≤ y → y < r →
      1 ≤ invMod y ∧ invMod y < r ∧ r ∣ (invMod y * y + u) := by
    intro y hy1 hyr
    have hd : invMod y = ((r - u % r) * Classical.choose (exists_mod_inv_prime_g3 hr hy1 hyr)) % r := by
      simp only [invMod, hy1, hyr, and_self, ↓reduceDIte]
    rw [hd]
    have hz := Classical.choose_spec (exists_mod_inv_prime_g3 hr hy1 hyr)
    let z := Classical.choose (exists_mod_inv_prime_g3 hr hy1 hyr)
    have hz_spec : 1 ≤ z ∧ z < r ∧ (y * z) % r = 1 := hz
    have hlt : ((r - u % r) * z) % r < r := Nat.mod_lt _ (by omega)
    have hne0 : ((r - u % r) * z) % r ≠ 0 := by
      intro h0
      have hdvd : r ∣ (r - u % r) * z := Nat.dvd_of_mod_eq_zero h0
      have hcop_z : Nat.gcd z r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun h => by
        have := Nat.le_of_dvd hz_spec.1 h; omega)
      have hdvd' : r ∣ (r - u % r) := by
        rw [Nat.mul_comm] at hdvd
        exact dvd_of_coprime_mul hcop_z hdvd
      have hlt_u : u % r < r := Nat.mod_lt u (by omega)
      have hle := Nat.le_of_dvd (by omega) hdvd'
      omega
    have hmul_mod : (((r - u % r) * z) % r * y + u) % r = 0 := by
      have h1 : (((r - u % r) * z) % r * y) % r = ((r - u % r) * (y * z)) % r := by
        calc (((r - u % r) * z) % r * y) % r
            = (((r - u % r) * z) * y) % r := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((r - u % r) * (y * z)) % r := by rw [Nat.mul_assoc, Nat.mul_comm z y]
      have h2 : ((r - u % r) * (y * z)) % r = (r - u % r) % r := by
        rw [Nat.mul_mod, hz_spec.2.2, Nat.mul_one, Nat.mod_mod]
      have h3 : (((r - u % r) * z) % r * y + u) % r = ((r - u % r) % r + u % r) % r := by
        rw [Nat.add_mod, h1, h2]
      rw [h3]
      have hlt_u : u % r < r := Nat.mod_lt u (by omega)
      rw [Nat.mod_eq_of_lt (by omega : r - u % r < r)]
      have hsum : r - u % r + u % r = r := by omega
      rw [hsum, Nat.mod_self]
    change 1 ≤ ((r - u % r) * z) % r ∧ ((r - u % r) * z) % r < r ∧ r ∣ (((r - u % r) * z) % r * y + u)
    exact ⟨by omega, hlt, Nat.dvd_of_mod_eq_zero hmul_mod⟩
  have hinv_inj : ∀ y1 y2, 1 ≤ y1 → y1 < r → 1 ≤ y2 → y2 < r → invMod y1 = invMod y2 → y1 = y2 := by
    intro y1 y2 hy1 hy1r hy2 hy2r heq
    have hs1 := hinv_spec y1 hy1 hy1r
    have hs2 := hinv_spec y2 hy2 hy2r
    rw [heq] at hs1
    have hx := hs2.1
    have hxr := hs2.2.1
    have hcop_x : Nat.gcd (invMod y2) r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun h => by
      have := Nat.le_of_dvd hx h; omega)
    rcases hs1.2.2 with ⟨k1, hk1⟩
    rcases hs2.2.2 with ⟨k2, hk2⟩
    by_cases hle : y1 ≤ y2
    · have hd : r ∣ invMod y2 * (y2 - y1) := ⟨k2 - k1, by
        have h1 : invMod y2 * y2 - invMod y2 * y1 = r * k2 - r * k1 := by omega
        rw [Nat.mul_sub, Nat.mul_sub]
        exact h1⟩
      have hd' : r ∣ (y2 - y1) := dvd_of_coprime_mul hcop_x hd
      by_cases h0 : y2 - y1 = 0
      · omega
      · have := Nat.le_of_dvd (by omega) hd'; omega
    · have hd : r ∣ invMod y2 * (y1 - y2) := ⟨k1 - k2, by
        have h1 : invMod y2 * y1 - invMod y2 * y2 = r * k1 - r * k2 := by omega
        rw [Nat.mul_sub, Nat.mul_sub]
        exact h1⟩
      have hd' : r ∣ (y1 - y2) := dvd_of_coprime_mul hcop_x hd
      have := Nat.le_of_dvd (by omega) hd'; omega
  let l1 := (cop2List q1 q2 lim).map invMod
  let l2 := cop2List q1 q2 (r - 1)
  let U := (List.range (r - 1)).map (· + 1)
  have hnd_map : ∀ (l : List Nat), l.Nodup → (∀ y ∈ l, 1 ≤ y ∧ y < r) → (l.map invMod).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hnd hmem_src
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun y hy => hmem_src y (by simp [hy]))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
      have ha_b := hmem_src a (by simp)
      have hb_b := hmem_src b (by simp [hb])
      have heq := hinv_inj b a hb_b.1 hb_b.2 ha_b.1 ha_b.2 hba
      exact hnd.1 (by rw [← heq]; exact hb)
  have hnd1 : l1.Nodup := hnd_map (cop2List q1 q2 lim) (nodup_cop2List q1 q2 lim) (fun y hy => by
    have ⟨h1, h2, _, _⟩ := mem_cop2List_iff.mp hy
    exact ⟨h1, by omega⟩)
  have hsub1 : ∀ x ∈ l1, x ∈ U := fun x hx => by
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have ⟨hy1, hyl, _, _⟩ := mem_cop2List_iff.mp hy
    have hs := hinv_spec y hy1 (by omega)
    simp only [U, List.mem_map, List.mem_range]
    exact ⟨invMod y - 1, by omega, by omega⟩
  have hsub2 : ∀ x ∈ l2, x ∈ U := fun x hx => by
    have ⟨hx1, hxr, _, _⟩ := mem_cop2List_iff.mp hx
    simp only [U, List.mem_map, List.mem_range]
    exact ⟨x - 1, by omega, by omega⟩
  have hgt : U.length < l1.length + l2.length := by
    simp only [U, l1, l2, List.length_map, List.length_range]
    exact hcnt
  rcases exists_mem_of_length_sum_gt_g3 l1 l2 U hnd1 (nodup_cop2List q1 q2 (r - 1)) hsub1 hsub2 hgt with
    ⟨x, hx1, hx2⟩
  rcases List.mem_map.mp hx1 with ⟨y, hy, rfl⟩
  have ⟨hy1, hyl, hy1', hy2'⟩ := mem_cop2List_iff.mp hy
  have ⟨hx1', hxr', hx1'', hx2''⟩ := mem_cop2List_iff.mp hx2
  have hs := hinv_spec y hy1 (by omega)
  exact ⟨invMod y, y, hx1', hxr', hx1'', hx2'', hy1, hyl, hy1', hy2', hs.2.2⟩

private theorem inCleanClosure_contradict_of_pigeonhole_g3 {q1 q2 p r lim : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (hr : IsPrime r) (hrp : r < p)
    (hr_cop : Nat.gcd r (q1 * q2 * p) = 1)
    (hlim : lim ≤ r - 1)
    (hcnt : r - 1 < countCop2 q1 q2 lim + countCop2 q1 q2 (r - 1))
    (hprod : (r - 1) * lim < 3 * (q1 * q2 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (q1 * q2 * p) = 1 → InCleanClosure (q1 * q2 * p) x) :
    InCleanClosure (q1 * q2 * p) r := by
  let u := q1 * q2 * p
  have hu_ge : 3 ≤ u := by
    have h1 := hq1.1; have h2 := hq2.1; have h3 := hp.1
    have : 2 * 2 * 2 ≤ q1 * q2 * p := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    omega
  have hru : r < u := by
    have h1 := hq1.1; have h2 := hq2.1
    have : p ≤ q1 * q2 * p := by
      have : 1 * p ≤ (q1 * q2) * p := Nat.mul_le_mul_right p (Nat.mul_pos (by omega) (by omega))
      omega
    omega
  rcases pigeonhole_cop2_inv (u := u) hr hr_cop hlim hcnt with
    ⟨x, y, hx1, hxr, hx1', hx2', hy1, hyl, hy1', hy2', hdvd⟩
  have hx_cop : Nat.gcd x u = 1 := coprime_q1q2p_of_lt_p hq1 hq2 hp hx1 (by omega) hx1' hx2'
  have hy_cop : Nat.gcd y u = 1 := coprime_q1q2p_of_lt_p hq1 hq2 hp hy1 (by omega) hy1' hy2'
  have hx_in : InCleanClosure u x := hmin x hx1 (by omega) hx_cop
  have hy_in : InCleanClosure u y := hmin y hy1 (by omega) hy_cop
  have hxy_lt : x * y < 3 * u :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hxr hyl) hprod
  have hxy_ne0 : (x * y) % u ≠ 0 := by
    have hcop_xy := gcd_mul_eq_one (by omega : 1 ≤ u) hx_cop hy_cop
    intro h0
    have hud : u ∣ x * y := Nat.dvd_of_mod_eq_zero h0
    have hg : u ∣ Nat.gcd (x * y) u := Nat.dvd_gcd hud (Nat.dvd_refl _)
    rw [hcop_xy] at hg
    have := Nat.le_of_dvd (by omega) hg
    omega
  have hxy_in : InCleanClosure u ((x * y) % u) :=
    InCleanClosure.of_mul hx_in hy_in (by omega) hxy_ne0
  have hq_lt3 : (x * y) / u < 3 :=
    Nat.div_lt_of_lt_mul (by omega : x * y < u * 3)
  have hdiv_eq : (x * y) % u + ((x * y) / u + 1) * u = x * y + u := by
    have hdm : u * ((x * y) / u) + (x * y) % u = x * y := Nat.div_add_mod (x * y) u
    have hmul : ((x * y) / u + 1) * u = u * ((x * y) / u) + u := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hr_dvd' : r ∣ (x * y) % u + ((x * y) / u + 1) * u := by
    rw [hdiv_eq]; exact hdvd
  have hstep := InCleanClosure.of_dvd hxy_in (by omega : (x * y) / u + 1 ≤ 3) hr_dvd'
    (by rw [Nat.mod_eq_of_lt hru]; have := hr.1; omega)
  rwa [Nat.mod_eq_of_lt hru] at hstep

/-! ## Section 4: Core Analytic Engine for `p > 4 * q1 * q2` and `u > 2028` -/

private theorem inCleanClosure_full_of_three_prime_core {q1 q2 p : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq1_lt_q2 : q1 < q2)
    (hne_35 : ¬ (q1 = 3 ∧ q2 = 5))
    (hp : IsPrime p) (hp_gt : 4 * q1 * q2 < p)
    (hu_gt : 2028 < q1 * q2 * p) :
    ∀ a, 1 ≤ a → a < q1 * q2 * p → Nat.gcd a (q1 * q2 * p) = 1 → InCleanClosure (q1 * q2 * p) a := by
  let u := q1 * q2 * p
  have hu_odd : u % 2 = 1 := by
    have h1 := odd_of_prime_ge3_g3 hq1 hq1_3
    have h2 := odd_of_prime_ge3_g3 hq2 (by omega)
    have h3 := odd_of_prime_ge3_g3 hp (by
      have : 15 ≤ q1 * q2 := by
        have hq2_ge7 : 7 ≤ q2 := by omega
        have : 3 * 7 ≤ q1 * q2 := Nat.mul_le_mul hq1_3 hq2_ge7
        omega
      have h4 : 4 * 15 ≤ 4 * (q1 * q2) := Nat.mul_le_mul_left 4 this
      rw [← Nat.mul_assoc] at h4
      omega)
    change (q1 * q2 * p) % 2 = 1
    rw [Nat.mul_mod (q1 * q2) p, Nat.mul_mod q1 q2, h1, h2, h3]
  have hp_ge37 : 37 ≤ p := by
    have hq2_ge7 : 7 ≤ q2 := by
      have h1 := odd_of_prime_ge3_g3 hq1 hq1_3
      have h2 := odd_of_prime_ge3_g3 hq2 (by omega)
      omega
    have : 4 * 3 * 7 ≤ 4 * q1 * q2 := by
      have : 3 * 7 ≤ q1 * q2 := Nat.mul_le_mul hq1_3 hq2_ge7
      have h4 : 4 * (3 * 7) ≤ 4 * (q1 * q2) := Nat.mul_le_mul_left 4 this
      rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h4
      exact h4
    omega
  by_cases hall : ∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a
  · exact hall
  · exfalso
    rcases least_missing_unit_g3 (by omega : 3 ≤ u) hall with
      ⟨r, hr_prime, hr1, hru, hr_cop, hr_not, hr_min⟩
    have hr_gt8 : 9 ≤ r :=
      inCleanClosure_odd_r_gt_eight (by omega) hu_odd hr1 hr_cop hr_not
    have hr_ge11 : 11 ≤ r := by
      have h9 : r ≠ 9 := by intro h; subst h; have := hr_prime.2 3 ⟨3, rfl⟩; omega
      have h10 : r ≠ 10 := by intro h; subst h; have := hr_prime.2 2 ⟨5, rfl⟩; omega
      omega
    have hr_ne_p : r ≠ p := by
      intro h
      rw [h] at hr_cop
      have hpg : p ∣ Nat.gcd p u := Nat.dvd_gcd (Nat.dvd_refl p) (Nat.dvd_mul_left p (q1 * q2))
      rw [hr_cop] at hpg
      have := Nat.le_of_dvd (by omega) hpg
      omega
    by_cases hrp : r < p
    · -- Case 1: 11 ≤ r < p
      by_cases hr82 : r ≤ 82
      · -- Subcase 1a: 11 ≤ r ≤ 82 (prime => r ≤ 79), (r - 1)^2 ≤ 6084 < 3 * u
        have hr79 : r ≤ 79 := by
          have h80 : r ≠ 80 := by intro h; subst h; have := hr_prime.2 2 ⟨40, rfl⟩; omega
          have h81 : r ≠ 81 := by intro h; subst h; have := hr_prime.2 3 ⟨27, rfl⟩; omega
          have h82' : r ≠ 82 := by intro h; subst h; have := hr_prime.2 2 ⟨41, rfl⟩; omega
          omega
        have hprod : (r - 1) * (r - 1) < 3 * u := by
          have h1 : (r - 1) * (r - 1) ≤ 78 * 78 := Nat.mul_le_mul (by omega) (by omega)
          omega
        exact hr_not (inCleanClosure_contradict_of_pigeonhole_g3 hq1 hq2 hp hr_prime hrp hr_cop
          (Nat.le_refl _) (countCop2_double_gt hq1 hq1_3 hq2 hq1_lt_q2 hne_35 hr_ge11) hprod hr_min)
      · -- Subcase 1b: 83 ≤ r < p: cascade to B = r - 1 ≥ 82 ≥ 81, apply (27/8)*u, pigeonhole lim = (8*r)/9
        have hr83 : 83 ≤ r := by omega
        have hstab : ∀ s, 1 ≤ s → s ≤ r - 1 → Nat.gcd s u = 1 → IsStabilizer u s :=
          stabilizer_cascade_to_bound_two_primes hu_odd (by omega) hq1 hq1_3 hq2 hq1_lt_q2 hne_35 (by omega)
            (fun s hs1 hsle hcop => hr_min s hs1 (by omega) hcop)
            (fun h hh1 hhle h1 h2 => coprime_q1q2p_of_lt_p hq1 hq2 hp hh1 (by omega) h1 h2)
            (r - 1) (Nat.le_refl _)
        rcases stabilizer_cascade_step_two_primes_27_8 hu_odd (by omega)
            hq1 hq1_3 hq2 (by omega) (by omega)
            (by omega : 81 ≤ r - 1) (by omega)
            (fun h hh1 hhle h1 h2 => coprime_q1q2p_of_lt_p hq1 hq2 hp hh1 (by omega) h1 h2)
            hstab hr1 hru hr_cop with ⟨g, hg, hbound⟩
        have hy_not : ¬ InCleanClosure u ((g * r) % u) :=
          not_inCleanClosure_of_stab_mul_g3 (by omega) hg hr1 hru hr_not
        have hy_ge_r : r ≤ (g * r) % u := by
          by_cases hlt : (g * r) % u < r
          · exfalso
            have hy1 : 1 ≤ (g * r) % u := by
              have hne := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru; omega
            have hy_cop : Nat.gcd ((g * r) % u) u = 1 := by
              rw [← Nat.gcd_rec, Nat.gcd_comm]
              exact gcd_mul_eq_one (by omega) hg.2.2.1 hr_cop
            exact hy_not (hr_min _ hy1 hlt hy_cop)
          · omega
        have h8r2 : 8 * r * r ≤ 27 * u := by
          have hr_eq : r - 1 + 1 = r := by omega
          rw [hr_eq] at hbound
          exact Nat.le_trans (Nat.mul_le_mul_left (8 * r) hy_ge_r) hbound
        have hprod : (r - 1) * ((8 * r) / 9) < 3 * u := by
          have h1 : 9 * ((8 * r) / 9) ≤ 8 * r := Nat.mul_div_le (8 * r) 9
          have h2 : 9 * (r * ((8 * r) / 9)) ≤ 8 * r * r := by
            calc 9 * (r * ((8 * r) / 9))
                = r * (9 * ((8 * r) / 9)) := by rw [← Nat.mul_assoc, Nat.mul_comm 9 r, Nat.mul_assoc]
              _ ≤ r * (8 * r) := Nat.mul_le_mul_left r h1
              _ = 8 * r * r := by rw [← Nat.mul_assoc, Nat.mul_comm r 8]
          have h3 : r * ((8 * r) / 9) ≤ 3 * u := by omega
          have h4 : (r - 1) * ((8 * r) / 9) < r * ((8 * r) / 9) := by
            have hpos : 0 < (8 * r) / 9 := by omega
            have hsub : r * ((8 * r) / 9) = (r - 1) * ((8 * r) / 9) + (8 * r) / 9 := by
              calc r * ((8 * r) / 9) = (r - 1 + 1) * ((8 * r) / 9) := by rw [Nat.sub_add_cancel (by omega)]
                _ = (r - 1) * ((8 * r) / 9) + (8 * r) / 9 := by rw [Nat.add_mul, Nat.one_mul]
            omega
          omega
        exact hr_not (inCleanClosure_contradict_of_pigeonhole_g3 hq1 hq2 hp hr_prime hrp hr_cop
          (by omega : (8 * r) / 9 ≤ r - 1)
          (countCop2_eight_ninths_gt hq1 hq1_3 hq2 hq1_lt_q2 hne_35 (by omega)) hprod hr_min)
    · -- Case 2: r > p: cascade to B = p - 1 ≥ 36, apply 4*u cascade => y ≤ 4 * q1 * q2 < p < r!
      have hr_gt_p : p < r := by omega
      have hstab : ∀ s, 1 ≤ s → s ≤ p - 1 → Nat.gcd s u = 1 → IsStabilizer u s :=
        stabilizer_cascade_to_bound_two_primes hu_odd (by omega) hq1 hq1_3 hq2 hq1_lt_q2 hne_35 (by omega)
          (fun s hs1 hsle hcop => hr_min s hs1 (by omega) hcop)
          (fun h hh1 hhle h1 h2 => coprime_q1q2p_of_lt_p hq1 hq2 hp hh1 (by omega) h1 h2)
          (p - 1) (Nat.le_refl _)
      rcases stabilizer_cascade_step_two_primes_four_u hu_odd (by omega)
          hq1 hq1_3 hq2 (by omega) (by omega)
          (by omega : 36 ≤ p - 1) (by omega)
          (fun h hh1 hhle h1 h2 => coprime_q1q2p_of_lt_p hq1 hq2 hp hh1 (by omega) h1 h2)
          hstab hr1 hru hr_cop with ⟨g, hg, hbound⟩
      have hp_eq : p - 1 + 1 = p := by omega
      rw [hp_eq] at hbound
      have hy_le : (g * r) % u ≤ 4 * q1 * q2 := by
        have h1 : p * ((g * r) % u) ≤ p * (4 * q1 * q2) := by
          calc p * ((g * r) % u) ≤ 4 * (q1 * q2 * p) := hbound
            _ = p * (4 * q1 * q2) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc 4 q1 q2, Nat.mul_comm (4 * q1 * q2) p]
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hy_not := not_inCleanClosure_of_stab_mul_g3 (by omega) hg hr1 hru hr_not
      have hy1 : 1 ≤ (g * r) % u := by
        have hne := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru; omega
      have hy_cop : Nat.gcd ((g * r) % u) u = 1 := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact gcd_mul_eq_one (by omega) hg.2.2.1 hr_cop
      exact hy_not (hr_min _ hy1 (by omega) hy_cop)

/-! ## Section 5: Complete Unconditional Resolution of `u = 21 * p` (ALL Primes `p ≥ 11`) -/

private inductive CleanStep21 where
  | dvd (a c d : Nat)
  | mul (a b : Nat)

private def stepOk21 (u : Nat) (known : List Nat) : CleanStep21 → Option Nat
  | .dvd a c d =>
    if a ∈ known && c ≤ 3 && d > 0 && (a + c * u) % d == 0 && d % u != 0
    then some (d % u) else none
  | .mul a b =>
    if a ∈ known && b ∈ known && a * b ≤ 4 * u && (a * b) % u != 0
    then some ((a * b) % u) else none

private def evalCleanSteps21 (u : Nat) (known : List Nat) : List CleanStep21 → Option (List Nat)
  | [] => some known
  | s :: rest =>
    match stepOk21 u known s with
    | some x => evalCleanSteps21 u (x :: known) rest
    | none => none

private def checkAllUpTo21 (u lim : Nat) (known : List Nat) : Bool :=
  (List.range lim).all fun i =>
    let x := i + 1
    if Nat.gcd x u == 1 then x ∈ known else true

private def checkCert21 (p lim : Nat) (steps : List CleanStep21) : Bool :=
  match evalCleanSteps21 (21 * p) [1] steps with
  | some known => checkAllUpTo21 (21 * p) lim known
  | none => false

private theorem stepOk21_sound {u : Nat} {known : List Nat} {s : CleanStep21} {x : Nat}
    (hknown : ∀ a ∈ known, InCleanClosure u a)
    (hok : stepOk21 u known s = some x) :
    InCleanClosure u x := by
  cases s with
  | dvd a c d =>
    simp only [stepOk21] at hok
    split at hok
    · rename_i hc
      injection hok with hx
      subst hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact InCleanClosure.of_dvd (hknown a hc.1.1.1.1) hc.1.1.1.2
        (Nat.dvd_of_mod_eq_zero hc.1.2) hc.2
    · contradiction
  | mul a b =>
    simp only [stepOk21] at hok
    split at hok
    · rename_i hc
      injection hok with hx
      subst hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
      exact InCleanClosure.of_mul (hknown a hc.1.1.1) (hknown b hc.1.1.2) hc.1.2 hc.2
    · contradiction

private theorem evalCleanSteps21_sound {u : Nat} :
    ∀ (steps : List CleanStep21) (known res : List Nat),
      (∀ a ∈ known, InCleanClosure u a) →
      evalCleanSteps21 u known steps = some res →
      ∀ a ∈ res, InCleanClosure u a
  | [], known, res, hknown, heq => by
    simp only [evalCleanSteps21] at heq
    injection heq with h
    subst h
    exact hknown
  | s :: rest, known, res, hknown, heq => by
    simp only [evalCleanSteps21] at heq
    cases hst : stepOk21 u known s with
    | none => rw [hst] at heq; contradiction
    | some x =>
      rw [hst] at heq
      have hx := stepOk21_sound hknown hst
      refine evalCleanSteps21_sound rest (x :: known) res ?_ heq
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact hx
      · exact hknown a ht

private theorem checkCert21_sound {p lim : Nat} {steps : List CleanStep21}
    (hok : checkCert21 p lim steps = true) :
    ∀ a, 1 ≤ a → a ≤ lim → Nat.gcd a (21 * p) = 1 → InCleanClosure (21 * p) a := by
  unfold checkCert21 at hok
  cases hev : evalCleanSteps21 (21 * p) [1] steps with
  | none => rw [hev] at hok; contradiction
  | some known =>
    rw [hev] at hok
    have hknown : ∀ a ∈ known, InCleanClosure (21 * p) a :=
      evalCleanSteps21_sound steps [1] known (fun a ha => by
        simp only [List.mem_singleton] at ha; subst ha; exact InCleanClosure.one) hev
    intro a ha1 halim hcop
    unfold checkAllUpTo21 at hok
    rw [List.all_eq_true] at hok
    have hmem := hok (a - 1) (List.mem_range.mpr (by omega))
    have heq : a - 1 + 1 = a := by omega
    simp only [heq, hcop, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hmem
    exact hknown a hmem

private def smallPrimes21 : List Nat :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def isPrimeBool21 (n : Nat) : Bool :=
  n ≥ 2 && [2, 3, 5, 7].all (fun d => d == n || n % d != 0)

private theorem isPrimeBool21_of_isPrime {p : Nat} (hp : IsPrime p) : isPrimeBool21 p = true := by
  unfold isPrimeBool21
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨hp.1, fun d hd => ?_⟩
  by_cases h0 : p % d = 0
  · left
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := hp.2 d hdvd
    have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    omega
  · right; exact h0

private theorem mem_smallPrimes21_of_le_89 {p : Nat} (hp : IsPrime p) (h11 : 11 ≤ p) (h89 : p ≤ 89) :
    p ∈ smallPrimes21 := by
  have hfin : (List.range 90).all (fun n => !(decide (11 ≤ n) && isPrimeBool21 n) || decide (n ∈ smallPrimes21)) = true := by
    decide
  have hm := List.all_eq_true.mp hfin p (List.mem_range.mpr (by omega))
  have hpb := isPrimeBool21_of_isPrime hp
  simp only [h11, hpb, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
  exact hm

private def certTable21 : List (Nat × Nat × List CleanStep21) :=
[
  (11, 230, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 1 8, .mul 4 8, .dvd 32 3 5, .dvd 8 2 10, .dvd 32 2 13, .mul 2 8, .dvd 4 3 17, .dvd 32 2 19, .dvd 1 1 58, .dvd 58 2 20, .dvd 20 3 23, .dvd 32 3 25, .dvd 32 2 26, .dvd 1 1 29, .mul 17 29, .dvd 1 1 116, .dvd 116 2 34, .dvd 10 3 37, .dvd 32 2 38, .dvd 58 2 40, .dvd 4 3 41, .dvd 38 3 43, .mul 8 8, .mul 5 64, .dvd 89 3 46, .dvd 4 1 47, .mul 2 25, .dvd 58 2 52, .dvd 34 1 53, .dvd 64 1 59, .mul 29 29, .dvd 148 2 61, .dvd 17 1 62, .dvd 58 2 65, .mul 19 40, .mul 2 34, .mul 13 41, .mul 8 38, .dvd 148 2 305, .mul 2 38, .mul 5 17, .dvd 85 1 79, .mul 2 40, .mul 2 41, .mul 17 38, .dvd 184 1 83, .mul 19 41, .mul 17 19, .dvd 8 2 94, .mul 5 19, .mul 8 41, .mul 4 25, .mul 4 83, .mul 13 34, .dvd 211 3 113, .mul 5 113, .dvd 58 2 104, .mul 17 47, .mul 13 26, .mul 10 34, .mul 5 23, .mul 2 59, .dvd 148 2 122, .dvd 17 1 124, .mul 5 25, .mul 20 41, .mul 2 64, .dvd 58 2 130, .dvd 31 1 131, .dvd 74 2 134, .mul 4 34, .dvd 86 2 137, .dvd 2 3 139, .dvd 17 3 142, .dvd 32 3 145, .mul 13 29, .mul 10 38, .dvd 71 1 151, .mul 4 38, .dvd 82 3 155, .mul 25 34, .dvd 85 1 158, .mul 4 40, .mul 25 25, .mul 4 41, .mul 2 83, .mul 10 86, .mul 10 40, .mul 5 34, .mul 2 86, .mul 5 127, .mul 10 64, .mul 10 41, .dvd 31 3 181, .mul 4 104, .mul 2 94, .mul 5 38, .mul 17 52, .mul 4 106, .mul 16 41, .dvd 95 3 197, .mul 5 86, .mul 5 40, .mul 5 179, .mul 5 41, .mul 19 23, .mul 2 104, .mul 2 106, .mul 13 52, .mul 5 43, .mul 17 40, .mul 13 17, .mul 5 137, .dvd 211 3 226, .mul 5 184, .mul 5 92, .mul 5 46]),
  (13, 272, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 3 5, .mul 2 4, .dvd 1 3 10, .dvd 2 1 11, .mul 4 4, .dvd 16 1 17, .dvd 5 2 19, .dvd 1 3 20, .dvd 4 2 22, .dvd 1 3 164, .dvd 164 1 23, .mul 5 5, .dvd 5 2 29, .mul 4 20, .dvd 80 3 31, .dvd 1 3 205, .dvd 205 3 32, .mul 5 20, .dvd 100 2 34, .mul 10 31, .mul 2 164, .dvd 55 3 38, .mul 2 20, .dvd 1 3 41, .dvd 41 3 43, .mul 2 22, .dvd 55 3 46, .mul 5 205, .dvd 206 2 47, .mul 5 10, .dvd 1 3 82, .dvd 82 3 53, .mul 2 29, .mul 11 55, .dvd 16 3 167, .mul 2 167, .mul 2 31, .dvd 205 3 64, .mul 10 34, .mul 2 34, .dvd 164 2 71, .dvd 19 1 73, .mul 19 47, .mul 2 38, .dvd 50 3 79, .mul 11 82, .mul 5 17, .dvd 41 3 86, .mul 4 22, .mul 20 20, .mul 5 127, .mul 2 46, .dvd 206 2 94, .mul 5 19, .mul 5 23, .dvd 115 1 97, .mul 11 34, .dvd 5 3 103, .mul 2 53, .mul 10 38, .mul 29 32, .mul 4 164, .dvd 19 2 113, .mul 4 29, .mul 17 23, .dvd 206 2 188, .mul 5 188, .mul 4 167, .mul 4 31, .mul 5 25, .dvd 205 3 128, .mul 19 50, .mul 17 40, .mul 4 34, .dvd 1 1 137, .mul 5 137, .dvd 164 2 142, .mul 5 29, .dvd 19 1 146, .dvd 23 1 148, .dvd 25 1 149, .mul 8 53, .mul 4 38, .mul 5 31, .dvd 41 1 157, .mul 2 79, .mul 2 80, .dvd 53 1 163, .dvd 11 3 166, .mul 5 34, .dvd 41 3 172, .mul 31 32, .mul 8 22, .mul 11 41, .mul 25 29, .mul 10 20, .mul 5 200, .mul 4 46, .mul 17 43, .mul 10 46, .mul 5 38, .mul 16 29, .mul 22 46, .dvd 115 1 194, .mul 5 94, .mul 5 149, .mul 19 25, .mul 11 19, .dvd 25 3 211, .mul 4 53, .mul 19 40, .dvd 41 3 215, .dvd 53 3 218, .mul 2 110, .mul 16 31, .mul 19 55, .mul 5 100, .mul 25 31, .mul 5 46, .mul 8 29, .mul 11 46, .mul 4 127, .mul 5 211, .dvd 137 3 239, .mul 20 53, .mul 5 103, .mul 10 79, .mul 8 31, .mul 5 50, .dvd 185 3 251, .mul 11 23, .mul 2 127, .dvd 205 3 256, .mul 10 53, .mul 23 47, .dvd 233 3 263, .mul 5 53, .dvd 253 3 268, .mul 17 64, .mul 16 34, .mul 8 34]),
  (17, 84, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 2 5, .dvd 1 3 8, .mul 2 5, .dvd 1 2 11, .dvd 1 2 13, .dvd 1 3 16, .dvd 4 1 19, .mul 4 5, .mul 2 11, .dvd 1 3 67, .mul 11 67, .mul 5 5, .mul 2 13, .dvd 2 3 29, .mul 13 13, .dvd 169 3 31, .mul 2 16, .dvd 2 3 37, .dvd 8 2 38, .mul 5 8, .mul 11 16, .dvd 176 1 41, .dvd 4 3 43, .mul 4 11, .dvd 11 1 46, .dvd 10 3 47, .dvd 1 2 143, .dvd 143 1 50, .mul 4 13, .dvd 1 3 134, .dvd 134 2 53, .dvd 1 2 55, .dvd 40 2 58, .mul 2 143, .dvd 286 3 59, .dvd 1 2 65, .mul 13 65, .dvd 131 1 61, .dvd 169 3 62, .mul 4 16, .dvd 65 3 71, .mul 8 143, .dvd 13 1 74, .dvd 23 1 76, .mul 5 55, .dvd 275 1 79, .mul 5 16, .mul 2 41, .mul 8 55]),
  (19, 84, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 1 5, .dvd 1 1 8, .dvd 1 1 10, .dvd 2 3 11, .dvd 4 1 13, .dvd 1 1 16, .dvd 1 2 17, .dvd 1 1 20, .dvd 16 2 22, .dvd 1 1 80, .mul 2 80, .dvd 160 3 23, .dvd 1 1 25, .mul 17 25, .dvd 1 1 50, .dvd 50 3 29, .mul 8 16, .dvd 128 1 31, .mul 2 16, .mul 2 17, .dvd 8 1 37, .dvd 1 1 40, .mul 17 50, .dvd 52 1 41, .mul 8 17, .dvd 136 3 43, .mul 10 17, .dvd 170 2 44, .mul 2 23, .dvd 1 2 47, .mul 25 50, .mul 4 17, .dvd 68 3 55, .mul 4 47, .dvd 188 2 58, .dvd 160 3 59, .mul 16 17, .dvd 272 1 61, .mul 16 16, .dvd 256 2 62, .mul 4 16, .dvd 47 2 65, .mul 10 47, .dvd 71 2 79, .mul 16 79, .dvd 5 2 73, .dvd 16 2 74, .mul 2 41, .mul 16 80]),
  (23, 84, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 3 5, .mul 2 4, .dvd 1 3 10, .dvd 1 1 11, .dvd 11 1 13, .mul 4 4, .dvd 1 3 50, .mul 10 50, .dvd 11 1 19, .mul 2 10, .dvd 1 1 22, .dvd 1 3 25, .dvd 11 1 26, .dvd 1 3 29, .dvd 8 3 31, .dvd 29 1 32, .dvd 20 2 34, .mul 25 25, .dvd 142 3 37, .dvd 11 1 38, .mul 4 10, .dvd 50 1 41, .dvd 142 3 43, .dvd 1 1 44, .dvd 8 3 47, .dvd 22 2 52, .dvd 1 3 290, .mul 4 290, .dvd 194 3 53, .mul 5 11, .dvd 1 3 58, .mul 11 58, .dvd 155 2 59, .dvd 5 1 61, .mul 2 44, .dvd 88 2 62, .dvd 29 1 64, .mul 4 44, .dvd 176 3 65, .mul 11 50, .mul 11 29, .dvd 319 3 68, .dvd 142 2 554, .dvd 11 3 73, .mul 10 44, .dvd 440 2 74, .dvd 22 2 76, .mul 19 55, .mul 2 40, .mul 2 50, .dvd 100 2 82, .dvd 20 3 113, .dvd 113 2 83]),
  (29, 84, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 1 5, .mul 2 4, .dvd 1 1 10, .dvd 10 3 11, .dvd 2 1 13, .mul 4 4, .dvd 1 2 53, .mul 10 53, .dvd 530 1 17, .mul 5 53, .dvd 265 1 19, .mul 2 10, .dvd 1 1 305, .mul 5 305, .dvd 307 3 22, .dvd 1 2 23, .mul 5 5, .dvd 4 2 26, .dvd 2 3 31, .dvd 1 1 61, .dvd 61 3 32, .mul 4 10, .dvd 40 2 34, .dvd 20 1 37, .dvd 265 1 38, .dvd 305 3 41, .mul 5 23, .dvd 115 2 43, .mul 2 22, .mul 2 23, .dvd 2 1 47, .mul 5 10, .dvd 305 3 52, .mul 4 53, .dvd 212 2 55, .dvd 2 3 59, .mul 23 23, .dvd 529 3 62, .mul 2 32, .dvd 212 2 65, .dvd 530 1 67, .mul 2 34, .mul 17 40, .dvd 23 2 73, .dvd 23 3 74, .dvd 529 3 76, .dvd 23 1 79, .mul 2 40, .dvd 305 3 82, .dvd 55 1 83]),
  (31, 84, [.dvd 1 1 2, .dvd 1 1 4, .dvd 2 3 5, .mul 2 4, .dvd 8 2 10, .dvd 1 1 163, .dvd 163 1 11, .dvd 10 3 13, .mul 4 4, .dvd 2 3 17, .dvd 4 3 19, .mul 2 10, .dvd 163 1 22, .dvd 2 3 23, .mul 5 5, .dvd 23 3 26, .dvd 16 1 29, .mul 2 16, .mul 2 17, .dvd 163 1 37, .mul 2 19, .mul 4 10, .dvd 5 1 41, .dvd 1 1 326, .dvd 326 3 43, .dvd 326 2 44, .dvd 163 3 46, .dvd 8 2 262, .mul 2 262, .dvd 524 1 47, .mul 5 10, .mul 19 37, .dvd 326 3 53, .mul 5 11, .mul 2 29, .dvd 163 3 529, .dvd 529 1 59, .dvd 20 1 61, .mul 4 16, .dvd 16 3 179, .mul 4 179, .mul 37 37, .mul 4 17, .dvd 163 3 92, .mul 22 92, .dvd 529 3 73, .dvd 163 1 74, .mul 4 19, .dvd 4 3 103, .mul 5 103, .dvd 515 2 79, .mul 5 16, .dvd 163 1 407, .mul 5 407, .dvd 524 2 83]),
  (37, 84, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 2 5, .mul 2 4, .mul 2 5, .dvd 1 3 11, .mul 4 4, .dvd 16 1 13, .dvd 5 1 17, .dvd 2 1 19, .mul 4 5, .dvd 1 3 22, .dvd 5 1 23, .mul 5 5, .mul 5 11, .dvd 55 1 26, .dvd 1 1 389, .dvd 389 2 29, .dvd 25 3 31, .dvd 5 3 32, .dvd 5 1 34, .dvd 4 2 38, .dvd 389 3 40, .dvd 2 1 41, .dvd 1 3 212, .mul 2 212, .dvd 424 2 43, .dvd 1 3 44, .dvd 5 1 46, .dvd 22 1 47, .mul 2 25, .dvd 55 1 52, .dvd 1 3 53, .mul 2 29, .mul 5 53, .dvd 265 3 59, .dvd 16 1 61, .dvd 25 3 62, .dvd 1 2 311, .dvd 311 1 64, .mul 4 212, .dvd 71 2 65, .dvd 389 2 67, .dvd 389 3 68, .dvd 5 3 73, .dvd 25 3 76, .dvd 265 2 107, .mul 8 107, .dvd 389 3 80, .dvd 4 2 82, .dvd 53 1 83]),
  (41, 84, [.dvd 1 1 2, .dvd 1 3 4, .dvd 2 3 5, .dvd 1 3 8, .dvd 8 2 10, .dvd 2 3 11, .dvd 4 3 13, .mul 2 8, .dvd 1 3 17, .dvd 1 3 19, .dvd 17 3 20, .dvd 16 2 22, .dvd 16 3 23, .dvd 17 3 25, .dvd 17 3 26, .dvd 1 3 38, .dvd 38 1 29, .dvd 38 1 31, .mul 4 8, .dvd 1 3 34, .dvd 1 3 646, .dvd 646 2 37, .dvd 17 3 40, .dvd 1 3 152, .mul 8 152, .dvd 355 3 226, .mul 4 226, .dvd 19 1 44, .mul 17 17, .dvd 289 1 46, .dvd 2 3 47, .dvd 17 3 50, .dvd 17 3 52, .dvd 1 3 136, .mul 4 136, .dvd 544 3 53, .dvd 2 3 55, .dvd 1 3 76, .dvd 76 2 58, .dvd 544 3 59, .mul 19 76, .dvd 583 2 461, .mul 2 461, .dvd 76 2 62, .mul 8 8, .dvd 17 3 65, .dvd 355 2 67, .dvd 1 3 68, .mul 4 152, .dvd 608 2 466, .mul 2 466, .dvd 289 3 359, .mul 5 359, .dvd 646 2 74, .dvd 8 1 79, .dvd 19 1 80, .mul 19 19, .mul 5 361]),
  (43, 84, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 3 5, .dvd 1 1 8, .dvd 1 3 10, .dvd 1 2 13, .mul 10 13, .dvd 130 2 11, .mul 2 8, .dvd 130 3 17, .dvd 8 3 19, .mul 2 10, .dvd 130 2 22, .dvd 5 3 23, .mul 5 5, .mul 2 13, .dvd 1 2 139, .mul 2 139, .dvd 278 3 29, .dvd 1 3 271, .dvd 271 2 31, .mul 4 8, .dvd 1 3 542, .mul 2 542, .dvd 181 3 34, .mul 5 139, .dvd 695 3 37, .mul 5 13, .dvd 65 3 38, .mul 4 10, .dvd 40 1 41, .dvd 130 2 44, .dvd 5 3 46, .dvd 695 1 47, .mul 5 10, .mul 4 13, .mul 10 10, .dvd 100 3 53, .dvd 32 1 55, .dvd 25 1 58, .dvd 5 3 59, .dvd 695 2 61, .mul 2 31, .mul 8 8, .dvd 271 2 67, .mul 10 139, .dvd 487 3 68, .dvd 20 1 71, .dvd 65 3 73, .dvd 695 3 74, .mul 2 38, .mul 13 13, .dvd 169 2 79, .mul 8 10, .dvd 80 2 82, .dvd 10 1 83]),
  (47, 84, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 2 5, .mul 2 4, .mul 2 5, .dvd 1 1 26, .mul 5 26, .dvd 130 3 11, .dvd 1 1 13, .mul 4 4, .dvd 16 1 17, .dvd 1 1 19, .mul 4 5, .dvd 1 2 25, .dvd 25 1 22, .dvd 2 1 23, .dvd 1 1 52, .mul 5 52, .dvd 260 1 29, .dvd 5 1 31, .dvd 5 1 32, .mul 13 13, .dvd 169 1 34, .dvd 10 2 64, .mul 16 64, .dvd 1 1 38, .dvd 1 2 79, .mul 13 79, .mul 38 79, .dvd 2 1 43, .dvd 25 1 44, .dvd 4 2 46, .mul 2 25, .dvd 20 1 53, .mul 5 11, .mul 2 29, .dvd 16 1 59, .dvd 50 1 61, .dvd 5 1 62, .mul 5 13, .dvd 1 1 76, .mul 2 76, .dvd 152 1 67, .dvd 169 1 68, .mul 23 46, .mul 13 52, .dvd 676 2 530, .mul 2 530, .mul 32 64, .mul 26 79, .mul 25 26, .dvd 650 2 82, .mul 5 76, .dvd 380 2 214, .mul 5 214]),
  (53, 84, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 3 5, .mul 2 4, .dvd 1 3 10, .dvd 5 3 11, .dvd 2 3 13, .mul 4 4, .dvd 1 2 17, .dvd 5 3 19, .dvd 1 3 20, .dvd 5 3 22, .dvd 5 2 23, .mul 5 5, .dvd 5 1 26, .dvd 25 3 29, .mul 2 17, .dvd 34 1 31, .dvd 1 3 167, .dvd 167 1 32, .dvd 34 1 37, .dvd 5 3 38, .mul 2 20, .dvd 23 3 41, .dvd 5 1 43, .dvd 5 3 44, .mul 2 23, .dvd 25 3 116, .mul 10 116, .mul 5 10, .dvd 10 2 52, .dvd 1 2 131, .mul 2 131, .dvd 262 1 55, .dvd 25 3 58, .dvd 8 1 59, .dvd 16 3 61, .mul 4 17, .dvd 68 2 62, .dvd 167 1 64, .mul 5 13, .mul 5 131, .dvd 655 2 67, .dvd 68 2 74, .mul 16 74, .dvd 5 3 209, .mul 11 209, .dvd 5 3 76, .dvd 1 3 668, .mul 2 668, .dvd 223 2 79, .mul 4 20, .dvd 131 1 311, .mul 11 311, .mul 23 52]),
  (59, 84, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 1 5, .dvd 1 1 8, .dvd 1 1 10, .dvd 1 3 11, .dvd 1 3 13, .mul 2 8, .dvd 2 1 17, .dvd 1 1 40, .mul 13 40, .dvd 520 3 19, .dvd 1 1 20, .dvd 1 3 22, .dvd 1 3 26, .dvd 26 1 23, .mul 5 5, .dvd 8 1 29, .dvd 1 1 31, .mul 4 8, .dvd 4 2 34, .dvd 1 2 37, .mul 11 11, .dvd 121 3 38, .dvd 32 1 41, .dvd 8 1 43, .mul 2 22, .mul 2 26, .dvd 52 2 46, .dvd 13 2 47, .mul 5 10, .dvd 13 2 53, .mul 5 11, .dvd 16 2 58, .dvd 4 3 61, .dvd 1 1 62, .mul 8 8, .mul 5 13, .dvd 1 2 67, .dvd 121 1 68, .mul 26 40, .dvd 1040 3 71, .dvd 2 1 73, .mul 2 37, .mul 31 37, .dvd 1147 3 76, .dvd 25 1 79, .mul 2 40, .dvd 55 3 82, .mul 20 67, .dvd 101 3 83]),
  (61, 84, [.dvd 1 1 2, .dvd 1 3 4, .dvd 2 3 5, .mul 2 4, .dvd 8 2 10, .dvd 1 2 11, .dvd 1 3 31, .dvd 31 3 13, .mul 4 4, .dvd 11 1 17, .dvd 1 1 641, .dvd 641 3 19, .mul 2 10, .mul 2 11, .mul 4 11, .dvd 44 3 23, .dvd 1 2 233, .mul 4 233, .dvd 932 3 25, .dvd 31 3 26, .dvd 31 1 32, .mul 11 11, .mul 32 121, .dvd 11 1 34, .dvd 5 3 37, .dvd 641 3 38, .mul 4 10, .dvd 11 3 41, .dvd 233 2 43, .mul 2 23, .dvd 11 3 47, .mul 2 25, .mul 2 26, .dvd 44 1 53, .dvd 1 3 62, .dvd 62 3 55, .dvd 1 3 124, .mul 11 124, .mul 47 83, .dvd 641 3 59, .dvd 62 2 64, .dvd 233 2 65, .dvd 83 2 115, .mul 34 115, .dvd 11 1 68, .dvd 62 3 71, .dvd 26 3 73, .dvd 1 3 961, .dvd 961 2 271, .mul 5 271, .dvd 641 3 76, .dvd 62 1 79, .mul 5 16, .dvd 11 3 82]),
  (67, 84, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 2 5, .dvd 1 1 8, .mul 2 5, .dvd 1 1 11, .dvd 4 3 13, .dvd 1 1 16, .dvd 4 1 17, .dvd 1 1 128, .mul 4 128, .dvd 512 1 19, .mul 4 5, .dvd 1 1 22, .mul 5 128, .dvd 640 1 23, .mul 5 5, .dvd 20 2 26, .dvd 1 1 352, .mul 11 352, .dvd 1058 1 29, .dvd 1 1 88, .mul 11 88, .dvd 968 2 31, .dvd 1 1 32, .dvd 8 2 34, .mul 2 128, .dvd 256 3 37, .mul 8 128, .dvd 1024 2 38, .mul 5 8, .dvd 2 3 41, .mul 5 11, .dvd 55 1 43, .dvd 1 1 44, .dvd 11 3 46, .mul 11 44, .dvd 484 2 194, .mul 22 194, .dvd 1 1 176, .mul 11 176, .dvd 529 3 50, .dvd 1 2 563, .dvd 563 3 52, .dvd 19 3 53, .mul 2 29, .mul 5 88, .dvd 440 3 59, .dvd 968 2 61, .dvd 968 2 62, .dvd 1 1 64, .dvd 4 3 65, .mul 5 22, .dvd 110 2 68, .dvd 110 3 71, .mul 5 44, .dvd 220 2 74, .mul 20 74, .mul 2 38, .dvd 440 3 79, .mul 5 16, .dvd 220 2 82, .dvd 4 1 83]),
  (71, 84, [.dvd 1 1 2, .dvd 1 1 4, .dvd 2 3 5, .mul 2 4, .dvd 1 2 19, .mul 2 19, .dvd 38 2 10, .dvd 4 3 11, .dvd 4 1 13, .mul 4 4, .dvd 1 1 746, .dvd 746 3 17, .dvd 38 2 20, .mul 4 19, .dvd 76 2 22, .dvd 4 1 23, .dvd 2 3 25, .dvd 8 2 26, .dvd 1 2 157, .mul 4 157, .dvd 628 2 190, .mul 8 190, .dvd 22 3 31, .mul 2 157, .dvd 314 2 32, .mul 2 17, .dvd 4 3 37, .mul 2 20, .dvd 11 2 41, .dvd 157 2 43, .mul 2 22, .dvd 8 2 46, .dvd 746 2 233, .mul 13 233, .mul 2 25, .mul 2 26, .dvd 32 3 53, .dvd 1 1 373, .dvd 373 2 55, .mul 16 190, .dvd 314 2 412, .mul 11 412, .dvd 373 2 61, .dvd 59 1 62, .mul 2 32, .dvd 4 1 65, .dvd 16 3 67, .mul 4 17, .dvd 157 2 73, .mul 2 37, .mul 5 314, .mul 4 20, .dvd 4 3 121, .mul 13 121, .mul 2 43, .dvd 86 1 83]),
  (73, 84, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 3 5, .dvd 1 3 8, .dvd 1 3 10, .dvd 1 1 13, .dvd 1 3 40, .mul 13 40, .dvd 520 2 11, .mul 2 8, .dvd 8 3 17, .dvd 1 3 25, .dvd 25 1 19, .dvd 1 3 20, .dvd 520 2 22, .dvd 1 3 23, .dvd 1 1 26, .dvd 4 1 29, .mul 26 40, .dvd 1040 1 31, .mul 4 8, .dvd 25 3 34, .dvd 5 2 37, .dvd 25 1 38, .dvd 25 1 41, .dvd 2 3 43, .mul 5 13, .dvd 65 3 44, .dvd 1 3 46, .dvd 65 1 47, .dvd 1 3 50, .mul 2 26, .dvd 4 1 53, .dvd 1 3 184, .mul 4 184, .dvd 736 3 55, .dvd 8 2 58, .dvd 1 1 59, .dvd 1 3 1150, .mul 5 1150, .dvd 1151 1 61, .dvd 1 3 575, .dvd 575 1 62, .mul 8 8, .dvd 1 3 200, .mul 8 200, .dvd 25 3 68, .dvd 16 3 71, .mul 13 13, .dvd 169 1 74, .dvd 50 2 76, .mul 13 23, .dvd 299 3 79, .mul 2 40, .dvd 25 1 82, .dvd 5 2 83]),
  (79, 84, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 1 5, .mul 2 4, .dvd 1 1 10, .dvd 2 1 11, .dvd 2 3 13, .mul 4 4, .dvd 4 3 17, .dvd 1 3 19, .dvd 1 1 20, .dvd 4 2 22, .dvd 20 1 23, .mul 5 5, .dvd 5 1 26, .dvd 1 3 131, .mul 5 131, .dvd 655 2 29, .dvd 1 3 262, .dvd 262 3 31, .dvd 5 1 32, .mul 2 262, .dvd 524 2 34, .dvd 524 1 37, .dvd 1 3 38, .mul 2 20, .dvd 25 3 41, .mul 5 38, .dvd 190 1 43, .dvd 655 3 44, .dvd 40 2 46, .dvd 5 3 47, .mul 5 10, .dvd 5 1 52, .dvd 5 3 53, .dvd 1 1 83, .mul 19 83, .dvd 1577 2 55, .dvd 1577 3 58, .dvd 524 1 59, .dvd 25 3 61, .mul 20 262, .dvd 263 1 62, .dvd 5 1 64, .dvd 1 1 332, .mul 4 332, .dvd 1328 3 65, .dvd 16 1 67, .dvd 1 1 830, .dvd 830 2 68, .mul 20 20, .dvd 400 1 71, .dvd 20 1 73, .mul 4 262, .dvd 1048 2 74, .mul 2 38, .mul 4 20, .dvd 25 3 82]),
  (83, 84, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 3 5, .dvd 1 1 8, .dvd 1 3 10, .dvd 1 2 11, .dvd 1 1 16, .mul 8 16, .dvd 128 2 13, .dvd 8 1 17, .dvd 5 1 19, .mul 2 10, .mul 2 11, .dvd 5 1 23, .mul 5 5, .dvd 128 2 26, .dvd 20 3 29, .dvd 10 3 31, .mul 2 16, .dvd 16 2 34, .dvd 25 3 37, .dvd 5 1 38, .mul 4 10, .dvd 1 1 218, .mul 11 218, .dvd 655 2 41, .dvd 20 1 43, .mul 4 11, .dvd 5 1 46, .mul 11 16, .dvd 176 3 47, .mul 5 10, .dvd 1 2 317, .mul 10 317, .dvd 1427 3 52, .dvd 1 1 436, .dvd 436 2 53, .mul 5 11, .dvd 55 1 58, .dvd 22 3 59, .mul 2 317, .dvd 634 3 451, .mul 4 451, .dvd 55 1 62, .mul 4 16, .dvd 1 3 1046, .mul 2 1046, .dvd 349 2 65, .dvd 64 3 67, .dvd 25 1 68, .dvd 25 3 71, .mul 10 10, .dvd 100 3 73, .dvd 25 3 74, .dvd 5 1 76, .dvd 64 3 79, .mul 5 16, .dvd 40 2 82]),
  (89, 89, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 1 5, .dvd 1 3 8, .dvd 1 1 10, .dvd 1 1 11, .dvd 1 1 34, .mul 4 34, .dvd 136 2 13, .mul 2 8, .dvd 1 1 17, .dvd 5 2 19, .mul 2 10, .dvd 1 1 22, .dvd 5 3 23, .mul 5 5, .dvd 136 2 26, .dvd 16 1 29, .dvd 4 3 31, .mul 4 8, .dvd 17 3 37, .dvd 17 3 38, .mul 4 10, .dvd 10 3 41, .dvd 1 1 170, .mul 10 170, .dvd 1700 1 43, .mul 2 22, .dvd 5 3 46, .dvd 11 1 47, .mul 5 10, .dvd 1 1 85, .mul 5 85, .dvd 425 3 52, .dvd 11 3 53, .dvd 1 1 55, .dvd 32 2 58, .dvd 1 1 110, .mul 5 110, .dvd 550 1 59, .dvd 5 3 61, .dvd 425 1 62, .mul 8 8, .dvd 16 1 65, .mul 5 55, .dvd 275 1 67, .mul 2 34, .dvd 2 3 71, .mul 17 85, .dvd 1445 2 73, .dvd 17 3 74, .dvd 17 3 76, .dvd 2 3 79, .mul 8 10, .dvd 17 1 82, .mul 17 17, .dvd 289 1 83, .dvd 1445 3 86, .mul 4 22])
]

set_option maxRecDepth 4096 in
private theorem all_certs21_ok :
    certTable21.all (fun e => checkCert21 e.1 e.2.1 e.2.2) = true := by decide

private theorem all_primes21_covered :
    smallPrimes21.all (fun p =>
      certTable21.any (fun e =>
        e.1 == p && (if p < 17 then e.2.1 == 21 * p - 1 else 84 ≤ e.2.1 && p ≤ e.2.1))) = true := by
  decide

private theorem prime_three_g3 : IsPrime 3 :=
  ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨k, hk⟩
    have hpos : 1 ≤ d := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hk; omega)
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl <;> omega⟩

private theorem prime_seven_g3 : IsPrime 7 :=
  ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨k, hk⟩
    have hpos : 1 ≤ d := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hk; omega)
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

/-- **Theorem 120 (Unconditional Complete Resolution of `u = 21 * p` for ALL Primes `p ≥ 11`)**:
For every prime `p ≥ 11`, `InCleanClosure (21 * p) = (ℤ / (21 * p)ℤ)ˣ`. -/
theorem inCleanClosure_full_of_twentyone_mul_prime {p : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) :
    ∀ a, 1 ≤ a → a < 21 * p → Nat.gcd a (21 * p) = 1 → InCleanClosure (21 * p) a := by
  by_cases hp89 : p ≤ 89
  · have hmem := mem_smallPrimes21_of_le_89 hp hp11 hp89
    have hcov := List.all_eq_true.mp all_primes21_covered p hmem
    rcases List.any_eq_true.mp hcov with ⟨⟨p', lim, steps⟩, he_mem, he_cond⟩
    have hok : checkCert21 p' lim steps = true := List.all_eq_true.mp all_certs21_ok (p', lim, steps) he_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at he_cond
    rcases he_cond with ⟨rfl, hlim_cond⟩
    have hcert := checkCert21_sound hok
    by_cases hp17 : p' < 17
    · simp only [hp17, ↓reduceIte, beq_iff_eq] at hlim_cond
      have hlim_eq : lim = 21 * p' - 1 := hlim_cond
      subst hlim_eq
      intro a ha1 hau hcop
      exact hcert a ha1 (by omega) hcop
    · simp only [hp17, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hlim_cond
      rcases hlim_cond with ⟨h84, hplim⟩
      by_cases hall : ∀ a, 1 ≤ a → a < 21 * p' → Nat.gcd a (21 * p') = 1 → InCleanClosure (21 * p') a
      · exact hall
      · exfalso
        rcases least_missing_unit_g3 (by omega : 3 ≤ 21 * p') hall with
          ⟨r, _, hr1, hru, hr_cop, hr_not, hr_min⟩
        have hr_gt_lim : lim < r := by
          by_cases hle : r ≤ lim
          · exact absurd (hcert r hr1 hle hr_cop) hr_not
          · omega
        have hu_odd : (21 * p') % 2 = 1 := by
          have hpo := odd_of_prime_ge3_g3 hp (by omega); omega
        have hstab : ∀ s, 1 ≤ s → s ≤ p' - 1 → Nat.gcd s (21 * p') = 1 → IsStabilizer (21 * p') s :=
          stabilizer_cascade_to_bound_two_primes (q1 := 3) (q2 := 7) hu_odd (by omega)
            prime_three_g3 (by omega) prime_seven_g3 (by omega) (by omega) (by omega)
            (fun s hs1 hsle hcop => hr_min s hs1 (by omega) hcop)
            (fun h hh1 hhle h1 h2 => coprime_q1q2p_of_lt_p prime_three_g3 prime_seven_g3 hp hh1 (by omega) h1 h2)
            (p' - 1) (Nat.le_refl _)
        have hstep4 : ∃ g, IsStabilizer (21 * p') g ∧ p' * ((g * r) % (21 * p')) ≤ 4 * (21 * p') := by
          by_cases hp37 : 37 ≤ p'
          · rcases stabilizer_cascade_step_two_primes_four_u (q1 := 3) (q2 := 7) hu_odd (by omega)
                prime_three_g3 (by omega) prime_seven_g3 (by omega) (by omega)
                (by omega : 36 ≤ p' - 1) (by omega)
                (fun h hh1 hhle h1 h2 => coprime_q1q2p_of_lt_p prime_three_g3 prime_seven_g3 hp hh1 (by omega) h1 h2)
                hstab hr1 hru hr_cop with ⟨g, hg, hb⟩
            have hp_eq : p' - 1 + 1 = p' := by omega
            rw [hp_eq] at hb
            exact ⟨g, hg, hb⟩
          · have hpmem : p' - 1 = 10 ∨ p' - 1 = 12 ∨ p' - 1 = 16 ∨ p' - 1 = 18 ∨
                p' - 1 = 22 ∨ p' - 1 = 28 ∨ p' - 1 = 30 := by
              have hpo := odd_of_prime_ge3_g3 hp (by omega)
              have h3 : p' % 3 ≠ 0 := fun h0 => by have := hp.2 3 (Nat.dvd_of_mod_eq_zero h0); omega
              have h5 : p' % 5 ≠ 0 := fun h0 => by have := hp.2 5 (Nat.dvd_of_mod_eq_zero h0); omega
              have hsp := mem_small_primes_le_36 (by omega) (by omega) (by omega) h3 h5
              omega
            rcases stabilizer_cascade_step_two_primes_small_prime (q1 := 3) (q2 := 7) hu_odd (by omega)
                prime_three_g3 (by omega) prime_seven_g3 (by omega) (by omega)
                hpmem (by omega)
                (fun h hh1 hhle h1 h2 => coprime_q1q2p_of_lt_p prime_three_g3 prime_seven_g3 hp hh1 (by omega) h1 h2)
                hstab hr1 hru hr_cop with ⟨g, hg, hb⟩
            have hp_eq : p' - 1 + 1 = p' := by omega
            rw [hp_eq] at hb
            exact ⟨g, hg, hb⟩
        rcases hstep4 with ⟨g, hg, hbound⟩
        have hy_le84 : (g * r) % (21 * p') ≤ 84 := by
          have h1 : p' * ((g * r) % (21 * p')) ≤ p' * 84 := by
            calc p' * ((g * r) % (21 * p')) ≤ 4 * (21 * p') := hbound
              _ = p' * 84 := by omega
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        have hy_not := not_inCleanClosure_of_stab_mul_g3 (by omega) hg hr1 hru hr_not
        have hy1 : 1 ≤ (g * r) % (21 * p') := by
          have hne := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru; omega
        have hy_cop : Nat.gcd ((g * r) % (21 * p')) (21 * p') = 1 := by
          rw [← Nat.gcd_rec, Nat.gcd_comm]
          exact gcd_mul_eq_one (by omega) hg.2.2.1 hr_cop
        exact hy_not (hr_min _ hy1 (by omega) hy_cop)
  · have hp97 : 97 ≤ p := by
      have hpo := odd_of_prime_ge3_g3 hp (by omega)
      have h91 : p ≠ 91 := fun h => by subst h; have := hp.2 7 ⟨13, rfl⟩; omega
      have h93 : p ≠ 93 := fun h => by subst h; have := hp.2 3 ⟨31, rfl⟩; omega
      have h95 : p ≠ 95 := fun h => by subst h; have := hp.2 5 ⟨19, rfl⟩; omega
      omega
    exact inCleanClosure_full_of_three_prime_core (q1 := 3) (q2 := 7) (p := p)
      prime_three_g3 (by omega) prime_seven_g3 (by omega) (by omega)
      hp (by omega) (by omega)

/-- **Theorem 121 (End-to-End MO #516491 Divisibility for `u = 21 * p`)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q` with `q / 2 = 21 * p` (`p ≥ 11` prime),
and every prime `p' ∣ (2n - 1)` with `p' ≤ 2q`, we have `p' ∣ q`. -/
theorem divisibility_of_twentyone_mul_prime (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hq_half : q / 2 = 21 * p) :
    ∀ p', IsPrime p' → p' ∣ (2 * n - 1) → p' ≤ 2 * q → p' ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (by
    rw [hq_half]
    exact inCleanClosure_full_of_twentyone_mul_prime hp hp11)

/-! ## Section 6: General Three-Prime Unconditional Resolution (`p > 4 * q1 * q2`, ZERO exceptions!) -/

/-- **Theorem 122 (Unconditional Resolution of ALL Three-Prime Moduli `u = q1 * q2 * p` with `p > 4 * q1 * q2`)**:
For EVERY pair of distinct odd primes `3 ≤ q1 < q2` and EVERY prime `p > 4 * q1 * q2`,
`InCleanClosure (q1 * q2 * p) = (ℤ / (q1 * q2 * p)ℤ)ˣ`. -/
theorem inCleanClosure_full_of_three_prime_gt_four_mul {q1 q2 p : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq1_lt_q2 : q1 < q2)
    (hp : IsPrime p) (hp_gt : 4 * q1 * q2 < p) :
    ∀ a, 1 ≤ a → a < q1 * q2 * p → Nat.gcd a (q1 * q2 * p) = 1 → InCleanClosure (q1 * q2 * p) a := by
  by_cases h35 : q1 = 3 ∧ q2 = 5
  · rcases h35 with ⟨rfl, rfl⟩
    exact inCleanClosure_full_of_fifteen_mul_prime hp (by omega)
  · by_cases h37 : q1 = 3 ∧ q2 = 7
    · rcases h37 with ⟨rfl, rfl⟩
      exact inCleanClosure_full_of_twentyone_mul_prime hp (by omega)
    · have hq12_ge33 : 33 ≤ q1 * q2 := by
        have hq1_odd := odd_of_prime_ge3_g3 hq1 hq1_3
        have hq2_odd := odd_of_prime_ge3_g3 hq2 (by omega)
        by_cases hq1_3' : q1 = 3
        · subst hq1_3'
          have hq2_ge11 : 11 ≤ q2 := by
            have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
            omega
          omega
        · have hq1_ge5 : 5 ≤ q1 := by omega
          have hq2_ge7 : 7 ≤ q2 := by omega
          have : 5 * 7 ≤ q1 * q2 := Nat.mul_le_mul hq1_ge5 hq2_ge7
          omega
      have hu_gt : 2028 < q1 * q2 * p := by
        have hp_ge133 : 133 ≤ p := by
          have : 4 * 33 ≤ 4 * (q1 * q2) := Nat.mul_le_mul_left 4 hq12_ge33
          rw [← Nat.mul_assoc] at this
          omega
        have : 33 * 133 ≤ q1 * q2 * p := Nat.mul_le_mul hq12_ge33 hp_ge133
        omega
      exact inCleanClosure_full_of_three_prime_core hq1 hq1_3 hq2 hq1_lt_q2 h35 hp hp_gt hu_gt

/-- **Theorem 123 (End-to-End MO #516491 Divisibility for ALL Three-Prime Moduli with `p > 4 * q1 * q2`)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q` with `q / 2 = q1 * q2 * p`
(`3 ≤ q1 < q2` odd primes, `p > 4 * q1 * q2` prime), and every prime `p' ∣ (2n - 1)` with `p' ≤ 2q`,
we have `p' ∣ q`. -/
theorem divisibility_of_three_prime_gt_four_mul (n q q1 q2 p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq1_lt_q2 : q1 < q2)
    (hp : IsPrime p) (hp_gt : 4 * q1 * q2 < p) (hq_half : q / 2 = q1 * q2 * p) :
    ∀ p', IsPrime p' → p' ∣ (2 * n - 1) → p' ≤ 2 * q → p' ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (by
    rw [hq_half]
    exact inCleanClosure_full_of_three_prime_gt_four_mul hq1 hq1_3 hq2 hq1_lt_q2 hp hp_gt)

end OeisA380328
