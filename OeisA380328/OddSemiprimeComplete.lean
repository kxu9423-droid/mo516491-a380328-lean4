import OeisA380328.GeneralSemiprimeUnconditional
import OeisA380328.HigherPrimePowers

namespace OeisA380328

/-!
# OddSemiprimeComplete.lean — 100% Unconditional Complete Resolution of ALL Odd Semiprimes `u = q * p`

This module closes the remaining finite-aspect narrow band `q < p < 4 * q` and merges with
`inCleanClosure_full_of_prime_sq` (`q = p`) and `q ↔ p` symmetry to establish:

- **Theorem 107 (`inCleanClosure_semiprime_r_gt_p_all`)**: For ALL odd primes `3 ≤ q < p`,
  every prime `r ≤ p` coprime to `q * p` lies in `InCleanClosure (q * p)`.
- **Theorem 108 (`inCleanClosure_semiprime_r_gt_four_q`)**: For ALL odd primes `3 ≤ q < p`,
  every prime `r ≤ 4 * q` coprime to `q * p` lies in `InCleanClosure (q * p)`.
  (Key discovery: for `p < r ≤ 4 * q`, `p ∣ a1` is impossible by prime divisibility, and `q ∣ a1`
  forces `r = p + 2, a1 = 2 * q`, where the 2-adic shift `Y = (q + r) / 2` only fails for the
  unique prime triplet `(3, 5, 7)` already eliminated by `r > 8`.)
- **Theorem 109 (`inCleanClosure_full_of_odd_semiprime`)**: For ALL odd primes `q, p ≥ 3`
  (distinct or equal), `InCleanClosure (q * p) = (ℤ / (q * p)ℤ)ˣ`.
- **Theorem 110 (`divisibility_of_odd_semiprime`)**: End-to-end MO #516491 divisibility
  for ALL odd semiprime half-periods `q' / 2 = q * p` (`q, p ≥ 3` odd primes).

Zero `sorry`, zero `native_decide`, zero Mathlib, strictly standard axioms.
-/

private theorem odd_of_prime_ge3_c {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases h0 : p % 2 = 0
  · have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := hp.2 2 h2
    omega
  · omega

private theorem mmod_l_c (a b u : Nat) : ((a % u) * b) % u = (a * b) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mmod_r_c (a b u : Nat) : (a * (b % u)) % u = (a * b) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem gcd_mod_eq_one_c {a u : Nat} (h : Nat.gcd a u = 1) :
    Nat.gcd (a % u) u = 1 := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

private theorem coprime_mul_mod_ne_zero_c {u g a : Nat} (_hu : 2 ≤ u)
    (hg : Nat.gcd g u = 1) (ha1 : 1 ≤ a) (hau : a < u) :
    (g * a) % u ≠ 0 := by
  intro h0
  have hdvd : u ∣ g * a := Nat.dvd_of_mod_eq_zero h0
  have hg_sym : Nat.gcd u g = 1 := by rw [Nat.gcd_comm]; exact hg
  have hdu : u ∣ a := Nat.Coprime.dvd_of_dvd_mul_left hg_sym hdvd
  have hle := Nat.le_of_dvd ha1 hdu
  omega

private theorem pow_two_gcd_eq_one_c {q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) (v : Nat) :
    Nat.gcd (2 ^ v) q = 1 := by
  have hcop2q : Nat.gcd 2 q = 1 :=
    gcd_prime_eq_one_of_not_dvd hq (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
  induction v with
  | zero => simp
  | succ k ihk =>
    rw [Nat.pow_succ]
    exact gcd_mul_eq_one (by omega) ihk hcop2q

private theorem gcd_semiprime_lt_p_c {q p x : Nat} (hq : IsPrime q) (hp : IsPrime p)
    (hx1 : 1 ≤ x) (hxp : x < p) (hxq : x % q ≠ 0) : Nat.gcd x (q * p) = 1 := by
  have hcq : Nat.gcd x q = 1 := gcd_prime_eq_one_of_not_dvd hq (fun h => hxq (Nat.mod_eq_zero_of_dvd h))
  have hcp : Nat.gcd x p = 1 := gcd_prime_eq_one_of_not_dvd hp (fun h => by
    have := Nat.le_of_dvd hx1 h; omega)
  rw [Nat.gcd_comm] at hcq hcp ⊢
  exact gcd_mul_eq_one hx1 hcq hcp

private theorem gcd_semiprime_of_not_dvd {q p x : Nat} (hq : IsPrime q) (hp : IsPrime p)
    (hx1 : 1 ≤ x) (hxq : x % q ≠ 0) (hxp : x % p ≠ 0) : Nat.gcd x (q * p) = 1 := by
  have hcq : Nat.gcd x q = 1 := gcd_prime_eq_one_of_not_dvd hq (fun h => hxq (Nat.mod_eq_zero_of_dvd h))
  have hcp : Nat.gcd x p = 1 := gcd_prime_eq_one_of_not_dvd hp (fun h => hxp (Nat.mod_eq_zero_of_dvd h))
  rw [Nat.gcd_comm] at hcq hcp ⊢
  exact gcd_mul_eq_one hx1 hcq hcp

private theorem least_missing_unit_c {u : Nat} (hu : 3 ≤ u)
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

/-- Rule out `r ≤ 8` for ALL odd primes `3 ≤ q < p`. -/
private theorem inCleanClosure_semiprime_r_gt_eight_all {q p r : Nat}
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (hqp : q < p)
    (hr_prime : IsPrime r) (hru : r < q * p) (hr_cop : Nat.gcd r (q * p) = 1)
    (hnot_in : ¬ InCleanClosure (q * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (q * p) = 1 → InCleanClosure (q * p) x) :
    9 ≤ r := by
  let u := q * p
  have hp_odd : p % 2 = 1 := odd_of_prime_ge3_c hp (by omega)
  have hq_odd : q % 2 = 1 := odd_of_prime_ge3_c hq hq3
  have hp5 : 5 ≤ p := by omega
  have hu15 : 15 ≤ u := by
    have h1 : 3 * 5 ≤ q * p := Nat.mul_le_mul hq3 hp5
    omega
  have hu_odd : u % 2 = 1 := by
    change (q * p) % 2 = 1
    rw [Nat.mul_mod, hq_odd, hp_odd]
  have h1_in : InCleanClosure u 1 := InCleanClosure.one
  apply Classical.byContradiction
  intro hle8
  have hr_le8 : r ≤ 8 := by omega
  have hr_ge2 : 2 ≤ r := hr_prime.1
  have hr_cases : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    have h2 : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
    rcases h2 with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exfalso; rw [h] at hr_prime; exact absurd (hr_prime.2 2 (by decide)) (by omega)
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso; rw [h] at hr_prime; exact absurd (hr_prime.2 2 (by decide)) (by omega)
    · exact Or.inr (Or.inr (Or.inr h))
    · exfalso; rw [h] at hr_prime; exact absurd (hr_prime.2 2 (by decide)) (by omega)
  rcases hr_cases with rfl | rfl | rfl | rfl
  · -- `r = 2`
    have hmod2 : 2 % u = 2 := Nat.mod_eq_of_lt (by omega)
    have h2_dvd : 2 ∣ 1 + 1 * u := by omega
    have h := InCleanClosure.of_dvd (u := u) h1_in (by omega) h2_dvd (by rw [hmod2]; omega)
    rw [hmod2] at h; exact hnot_in h
  · -- `r = 3`
    have hq_ne3 : q ≠ 3 := by
      intro hq3'; subst hq3'
      have hg : 3 ∣ Nat.gcd 3 (3 * p) := Nat.dvd_gcd (Nat.dvd_refl 3) (Nat.dvd_mul_right 3 p)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    have hq_ge5 : 5 ≤ q := by omega
    have hp_ge7 : 7 ≤ p := by omega
    have hu_mod3 : u % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ u := Nat.dvd_of_mod_eq_zero h0
      have hg : 3 ∣ Nat.gcd 3 u := Nat.dvd_gcd (Nat.dvd_refl 3) hd
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    let a1 := 3 - u % 3
    have ha1_ge1 : 1 ≤ a1 := by omega
    have ha1_lt3 : a1 < 3 := by omega
    have ha1_in : InCleanClosure u a1 :=
      hmin a1 ha1_ge1 ha1_lt3 (gcd_semiprime_lt_p_c hq hp ha1_ge1 (by omega) (by rw [Nat.mod_eq_of_lt (by omega : a1 < q)]; omega))
    have h3_dvd : 3 ∣ a1 + 1 * u := by omega
    have hmod3 : 3 % u = 3 := Nat.mod_eq_of_lt (by omega)
    have h := InCleanClosure.of_dvd (u := u) ha1_in (by omega) h3_dvd (by rw [hmod3]; omega)
    rw [hmod3] at h; exact hnot_in h
  · -- `r = 5`
    have hq_ne5 : q ≠ 5 := by
      intro hq5; subst hq5
      have hg : 5 ∣ Nat.gcd 5 (5 * p) := Nat.dvd_gcd (Nat.dvd_refl 5) (Nat.dvd_mul_right 5 p)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    have hp_ne5 : p ≠ 5 := by
      intro hp5'; subst hp5'
      have hg : 5 ∣ Nat.gcd 5 (q * 5) := Nat.dvd_gcd (Nat.dvd_refl 5) (Nat.dvd_mul_left 5 q)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    have hp_gt5 : 5 < p := by omega
    have h2_in : InCleanClosure u 2 :=
      hmin 2 (by omega) (by omega) (gcd_semiprime_lt_p_c hq hp (by omega) (by omega) (by
        intro h0; have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0); omega))
    have h4_in : InCleanClosure u 4 := by
      have hmod4 : (2 * 2) % u = 4 := Nat.mod_eq_of_lt (by omega)
      have h := InCleanClosure.of_mul (u := u) h2_in h2_in (by omega) (by rw [hmod4]; omega)
      rwa [hmod4] at h
    have hu_mod5 : u % 5 ≠ 0 := by
      intro h0
      have hd : 5 ∣ u := Nat.dvd_of_mod_eq_zero h0
      have hg : 5 ∣ Nat.gcd 5 u := Nat.dvd_gcd (Nat.dvd_refl 5) hd
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    let a1 := 5 - u % 5
    have ha1_ge1 : 1 ≤ a1 := by omega
    have ha1_lt5 : a1 < 5 := by omega
    have h5_dvd : 5 ∣ a1 + 1 * u := by omega
    have hmod5 : 5 % u = 5 := Nat.mod_eq_of_lt (by omega)
    by_cases ha1_q : a1 % q ≠ 0
    · have ha1_in : InCleanClosure u a1 :=
        hmin a1 ha1_ge1 ha1_lt5 (gcd_semiprime_lt_p_c hq hp ha1_ge1 (by omega) ha1_q)
      have h := InCleanClosure.of_dvd (u := u) ha1_in (by omega) h5_dvd (by rw [hmod5]; omega)
      rw [hmod5] at h; exact hnot_in h
    · have ha1_q0 : a1 % q = 0 := by omega
      have hq_le_a1 : q ≤ a1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero ha1_q0)
      have hq3_eq : q = 3 := by omega
      have ha1_eq3 : a1 = 3 := by rw [hq3_eq] at ha1_q0; omega
      have h8_in : InCleanClosure u 8 := by
        have hmod8 : (2 * 4) % u = 8 := Nat.mod_eq_of_lt (by omega)
        have h := InCleanClosure.of_mul (u := u) h2_in h4_in (by omega) (by rw [hmod8]; omega)
        rwa [hmod8] at h
      have h5_dvd8 : 5 ∣ 8 + 1 * u := by omega
      have h := InCleanClosure.of_dvd (u := u) h8_in (by omega) h5_dvd8 (by rw [hmod5]; omega)
      rw [hmod5] at h; exact hnot_in h
  · -- `r = 7`
    have hq_ne7 : q ≠ 7 := by
      intro hq7; subst hq7
      have hg : 7 ∣ Nat.gcd 7 (7 * p) := Nat.dvd_gcd (Nat.dvd_refl 7) (Nat.dvd_mul_right 7 p)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    have hp_ne7 : p ≠ 7 := by
      intro hp7; subst hp7
      have hg : 7 ∣ Nat.gcd 7 (q * 7) := Nat.dvd_gcd (Nat.dvd_refl 7) (Nat.dvd_mul_left 7 q)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    by_cases hp5_eq : p = 5
    · -- Only `(q, p, r) = (3, 5, 7)`, so `u = 15` and `7 ∣ 4 + 3 * 15 = 49`
      have hq3_eq : q = 3 := by omega
      have hu_eq : u = 15 := by show q * p = 15; rw [hq3_eq, hp5_eq]
      have h2_in : InCleanClosure u 2 :=
        hmin 2 (by omega) (by omega) (gcd_semiprime_of_not_dvd hq hp (by omega) (by rw [Nat.mod_eq_of_lt (by omega : 2 < q)]; omega) (by rw [Nat.mod_eq_of_lt (by omega : 2 < p)]; omega))
      have h4_in : InCleanClosure u 4 := by
        have hmod4 : (2 * 2) % u = 4 := Nat.mod_eq_of_lt (by omega)
        have h := InCleanClosure.of_mul (u := u) h2_in h2_in (by omega) (by rw [hmod4]; omega)
        rwa [hmod4] at h
      have h7_dvd49 : 7 ∣ 4 + 3 * u := by rw [hu_eq]; decide
      have hmod7 : 7 % u = 7 := Nat.mod_eq_of_lt (by omega)
      have h := InCleanClosure.of_dvd (u := u) h4_in (by omega) h7_dvd49 (by rw [hmod7]; omega)
      rw [hmod7] at h; exact hnot_in h
    · have hp_gt7 : 7 < p := by omega
      have hu_mod7 : u % 7 ≠ 0 := by
        intro h0
        have hd : 7 ∣ u := Nat.dvd_of_mod_eq_zero h0
        have hg : 7 ∣ Nat.gcd 7 u := Nat.dvd_gcd (Nat.dvd_refl 7) hd
        rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
      let a1 := 7 - u % 7
      have ha1_ge1 : 1 ≤ a1 := by omega
      have ha1_lt7 : a1 < 7 := by omega
      have h7_dvd : 7 ∣ a1 + 1 * u := by omega
      have hmod7 : 7 % u = 7 := Nat.mod_eq_of_lt (by omega)
      by_cases ha1_q : a1 % q ≠ 0
      · have ha1_in : InCleanClosure u a1 :=
          hmin a1 ha1_ge1 ha1_lt7 (gcd_semiprime_lt_p_c hq hp ha1_ge1 (by omega) ha1_q)
        have h := InCleanClosure.of_dvd (u := u) ha1_in (by omega) h7_dvd (by rw [hmod7]; omega)
        rw [hmod7] at h; exact hnot_in h
      · have ha1_q0 : a1 % q = 0 := by omega
        have hq_le_a1 : q ≤ a1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero ha1_q0)
        have hq_le6 : q ≤ 6 := by omega
        rcases exists_pow_two_mul_odd a1 ha1_ge1 with ⟨v, t, ht_odd, ha1_eq⟩
        have hq_dvd_t : q ∣ t := by
          have hqd : q ∣ 2 ^ v * t := ha1_eq ▸ Nat.dvd_of_mod_eq_zero ha1_q0
          have hcop_q2 : Nat.gcd q (2 ^ v) = 1 := by
            rw [Nat.gcd_comm]; exact pow_two_gcd_eq_one_c hq hq3 v
          exact Nat.Coprime.dvd_of_dvd_mul_left hcop_q2 hqd
        have ht_ge_q : q ≤ t := Nat.le_of_dvd (by omega) hq_dvd_t
        have hv_le1 : v ≤ 1 := by
          by_cases hv2 : 2 ≤ v
          · have h4_le : 4 ≤ 2 ^ v := by
              have h1 : 2 ^ 2 ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv2
              simpa using h1
            have h12 : 4 * 3 ≤ 2 ^ v * t := Nat.mul_le_mul h4_le (by omega)
            omega
          · omega
        let Y := (t + 7) / 2
        have hY_eq : 2 * Y = t + 7 := by omega
        have hY_ge1 : 1 ≤ Y := by omega
        have hY_lt7 : Y < 7 := by
          have ht_le6 : t ≤ a1 := by
            have : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by omega)
            rw [ha1_eq]; exact Nat.le_mul_of_pos_left t this
          omega
        have hY_modq : Y % q ≠ 0 := by
          intro hYq0
          have hqY : q ∣ Y := Nat.dvd_of_mod_eq_zero hYq0
          have hq2Y : q ∣ 2 * Y := Nat.dvd_trans hqY (Nat.dvd_mul_left Y 2)
          have hq7 : q ∣ 7 := by
            have hsub : 2 * Y - t = 7 := by omega
            rw [← hsub]
            exact Nat.dvd_sub hq2Y hq_dvd_t
          have hg : q ∣ Nat.gcd 7 u := Nat.dvd_gcd hq7 (Nat.dvd_mul_right q p)
          rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
        have hY_in : InCleanClosure u Y :=
          hmin Y hY_ge1 hY_lt7 (gcd_semiprime_lt_p_c hq hp hY_ge1 (by omega) hY_modq)
        have h2_in : InCleanClosure u 2 :=
          hmin 2 (by omega) (by omega) (gcd_semiprime_lt_p_c hq hp (by omega) (by omega) (by
            intro h0; have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0); omega))
        have h4_in : InCleanClosure u 4 := by
          have hmod4 : (2 * 2) % u = 4 := Nat.mod_eq_of_lt (by omega)
          have h := InCleanClosure.of_mul (u := u) h2_in h2_in (by omega) (by rw [hmod4]; omega)
          rwa [hmod4] at h
        let X := a1 + 2 ^ v * 7
        have hX_eq : X = 2 ^ (v + 1) * Y := by
          have hX_def : X = a1 + 2 ^ v * 7 := rfl
          calc X = a1 + 2 ^ v * 7 := hX_def
            _ = 2 ^ v * t + 2 ^ v * 7 := by rw [ha1_eq]
            _ = 2 ^ v * (t + 7) := by rw [← Nat.mul_add]
            _ = 2 ^ v * (2 * Y) := by rw [hY_eq]
            _ = 2 ^ (v + 1) * Y := by rw [Nat.pow_succ, Nat.mul_assoc]
        have h2v_le2 : 2 ^ v ≤ 2 := by
          cases v with
          | zero => simp
          | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0; simp
        have hX_lt_u : X < u := by
          have h1 : 2 ^ v * 7 ≤ 2 * 7 := Nat.mul_le_mul_right 7 h2v_le2
          have h21 : 21 ≤ u := by
            have : 3 * 7 ≤ q * p := Nat.mul_le_mul hq3 (by omega)
            omega
          omega
        have hpow_in : InCleanClosure u (2 ^ (v + 1)) := by
          cases v with
          | zero => simpa using h2_in
          | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0; simpa using h4_in
        have hX_in : InCleanClosure u X := by
          rw [hX_eq]
          have hmodX : (2 ^ (v + 1) * Y) % u = 2 ^ (v + 1) * Y := Nat.mod_eq_of_lt (by rw [← hX_eq]; exact hX_lt_u)
          have h := InCleanClosure.of_mul (u := u) hpow_in hY_in (by omega) (by rw [hmodX]; omega)
          rwa [hmodX] at h
        have h7_dvd_X : 7 ∣ X + 1 * u := by
          have h1 : X + 1 * u = (a1 + 1 * u) + 2 ^ v * 7 := by omega
          rw [h1]
          exact Nat.dvd_add h7_dvd (Nat.dvd_mul_left 7 (2 ^ v))
        have h := InCleanClosure.of_dvd (u := u) hX_in (by omega) h7_dvd_X (by rw [hmod7]; omega)
        rw [hmod7] at h; exact hnot_in h

/-- **Theorem 107 (Unconditional `r > p` for ALL Odd Semiprimes `3 ≤ q < p`)**:
For ANY odd primes `3 ≤ q < p`, every prime `r ≤ p` coprime to `q * p` lies in
`InCleanClosure (q * p)`. -/
theorem inCleanClosure_semiprime_r_gt_p_all {q p : Nat}
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (hqp : q < p) :
    ∀ r, IsPrime r → 1 ≤ r → r ≤ p → Nat.gcd r (q * p) = 1 → InCleanClosure (q * p) r := by
  by_cases h4qp : 4 * q < p
  · intro r hr_prime hr1 hr_le_p hr_cop
    have h3p : 3 * p ≤ q * p := Nat.mul_le_mul_right p hq3
    exact inCleanClosure_full_of_semiprime_of_four_mul_lt hq hq3 hp h4qp r hr1 (by omega) hr_cop
  · let u := q * p
    have hp_ge5 : 5 ≤ p := by
      have hp_odd := odd_of_prime_ge3_c hp (by omega)
      omega
    have hu15 : 15 ≤ u := by
      have h1 : 3 * 5 ≤ q * p := Nat.mul_le_mul hq3 hp_ge5
      omega
    intro r hr_prime hr1 hr_le_p hr_cop
    by_cases hle : ∀ x, IsPrime x → 1 ≤ x → x ≤ p → Nat.gcd x u = 1 → InCleanClosure u x
    · exact hle r hr_prime hr1 hr_le_p hr_cop
    · have hex : ∃ x, IsPrime x ∧ 1 ≤ x ∧ x ≤ p ∧ Nat.gcd x u = 1 ∧ ¬ InCleanClosure u x := by
        by_cases hnone : ∀ x, ¬ (IsPrime x ∧ 1 ≤ x ∧ x ≤ p ∧ Nat.gcd x u = 1 ∧ ¬ InCleanClosure u x)
        · exact absurd (fun x hxp hx1 hxl hxc => by
            by_cases hin : InCleanClosure u x
            · exact hin
            · exact absurd ⟨hxp, hx1, hxl, hxc, hin⟩ (hnone x)) hle
        · rcases Classical.not_forall.mp hnone with ⟨x, hx⟩
          exact ⟨x, Classical.not_not.mp hx⟩
      rcases hex with ⟨r0, hr0_p, hr0_1, hr0_le_p, hr0_cop, hr0_not⟩
      have h3p : 3 * p ≤ q * p := Nat.mul_le_mul_right p hq3
      have hnot_all : ¬ (∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a) :=
        fun hall => hr0_not (hall r0 hr0_1 (by omega) hr0_cop)
      rcases least_missing_unit_c (by omega) hnot_all with
        ⟨r', hr'_prime, hr'_1, hr'_lt_u, hr'_cop, hr'_not, hr'_min⟩
      have hr'_le_p : r' ≤ p := by
        by_cases hle' : r' ≤ p
        · exact hle'
        · exact absurd (hr'_min r0 hr0_1 (by omega) hr0_cop) hr0_not
      have hr'_gt8 : 8 < r' :=
        inCleanClosure_semiprime_r_gt_eight_all hq hq3 hp hqp hr'_prime hr'_lt_u hr'_cop hr'_not hr'_min
      have hu_mod_r : u % r' ≠ 0 := by
        intro h0
        have hd : r' ∣ u := Nat.dvd_of_mod_eq_zero h0
        have hg : r' ∣ Nat.gcd r' u := Nat.dvd_gcd (Nat.dvd_refl r') hd
        rw [hr'_cop] at hg
        have := Nat.le_of_dvd (by omega) hg
        omega
      let a1 := r' - u % r'
      have ha1_ge1 : 1 ≤ a1 := by
        have hlt := Nat.mod_lt u (by omega : 0 < r')
        omega
      have ha1_lt_r : a1 < r' := by omega
      have hr_dvd_a1u : r' ∣ a1 + 1 * u := by
        have hd := Nat.div_add_mod u r'
        have h1 : r' ∣ u - u % r' := ⟨u / r', by omega⟩
        have h2 : a1 + 1 * u = (u - u % r') + r' := by omega
        rw [h2]
        exact Nat.dvd_add h1 (Nat.dvd_refl r')
      by_cases ha1_q : a1 % q ≠ 0
      · have ha1_in : InCleanClosure u a1 :=
          hr'_min a1 ha1_ge1 ha1_lt_r (gcd_semiprime_lt_p_c hq hp ha1_ge1 (by omega) ha1_q)
        have hmodr : r' % u = r' := Nat.mod_eq_of_lt hr'_lt_u
        have h := InCleanClosure.of_dvd (u := u) ha1_in (by omega) hr_dvd_a1u (by rw [hmodr]; omega)
        rw [hmodr] at h
        exact absurd h hr'_not
      · have ha1_q0 : a1 % q = 0 := by omega
        rcases exists_pow_two_mul_odd a1 ha1_ge1 with ⟨v, t, ht_odd, ha1_eq⟩
        have hq_dvd_t : q ∣ t := by
          have hqd : q ∣ 2 ^ v * t := ha1_eq ▸ Nat.dvd_of_mod_eq_zero ha1_q0
          have hcop_q2 : Nat.gcd q (2 ^ v) = 1 := by
            rw [Nat.gcd_comm]; exact pow_two_gcd_eq_one_c hq hq3 v
          exact Nat.Coprime.dvd_of_dvd_mul_left hcop_q2 hqd
        have ht_ge_q : q ≤ t := Nat.le_of_dvd (by omega) hq_dvd_t
        let Y := (t + r') / 2
        have hr'_odd : r' % 2 = 1 := odd_of_prime_ge3_c hr'_prime (by omega)
        have hY_eq : 2 * Y = t + r' := by omega
        have hY_ge1 : 1 ≤ Y := by omega
        have ht_le_a1 : t ≤ a1 := by
          have h1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by omega)
          rw [ha1_eq]; exact Nat.le_mul_of_pos_left t h1
        have hY_lt_r : Y < r' := by omega
        have hY_modq : Y % q ≠ 0 := by
          intro hYq0
          have hqY : q ∣ Y := Nat.dvd_of_mod_eq_zero hYq0
          have hq2Y : q ∣ 2 * Y := Nat.dvd_trans hqY (Nat.dvd_mul_left Y 2)
          have hq_r : q ∣ r' := by
            have hsub : 2 * Y - t = r' := by omega
            rw [← hsub]
            exact Nat.dvd_sub hq2Y hq_dvd_t
          have hg : q ∣ Nat.gcd r' u := Nat.dvd_gcd hq_r (Nat.dvd_mul_right q p)
          rw [hr'_cop] at hg
          have := Nat.le_of_dvd (by omega) hg
          omega
        have hY_in : InCleanClosure u Y :=
          hr'_min Y hY_ge1 hY_lt_r (gcd_semiprime_lt_p_c hq hp hY_ge1 (by omega) hY_modq)
        have hq2v_lt : q * 2 ^ v < r' := by
          have h1 : q * 2 ^ v ≤ t * 2 ^ v := Nat.mul_le_mul_right (2 ^ v) ht_ge_q
          have h2 : t * 2 ^ v = a1 := by rw [Nat.mul_comm]; exact ha1_eq.symm
          omega
        have hv_le1 : v ≤ 1 := by
          by_cases hv2 : 2 ≤ v
          · have h4 : 4 ≤ 2 ^ v := by
              have h1 : 2 ^ 2 ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv2
              simpa using h1
            have h4q : 4 * q ≤ q * 2 ^ v := by
              rw [Nat.mul_comm 4 q]; exact Nat.mul_le_mul_left q h4
            omega
          · omega
        have h2v_le2 : 2 ^ v ≤ 2 := by
          cases v with
          | zero => simp
          | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0; simp
        let X := a1 + 2 ^ v * r'
        have hX_lt_u : X < u := by
          have hXr : X < 3 * r' := by
            have h1 : 2 ^ v * r' ≤ 2 * r' := Nat.mul_le_mul_right r' h2v_le2
            omega
          omega
        have hX_eq : X = 2 ^ (v + 1) * Y := by
          have hX_def : X = a1 + 2 ^ v * r' := rfl
          calc X = a1 + 2 ^ v * r' := hX_def
            _ = 2 ^ v * t + 2 ^ v * r' := by rw [ha1_eq]
            _ = 2 ^ v * (t + r') := by rw [← Nat.mul_add]
            _ = 2 ^ v * (2 * Y) := by rw [hY_eq]
            _ = 2 ^ (v + 1) * Y := by rw [Nat.pow_succ, Nat.mul_assoc]
        have h2_in : InCleanClosure u 2 := hr'_min 2 (by omega) (by omega)
          (gcd_semiprime_lt_p_c hq hp (by omega) (by omega) (by
            intro h2q; have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2q); omega))
        have hpow_in : InCleanClosure u (2 ^ (v + 1)) := by
          cases v with
          | zero => simpa using h2_in
          | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0
            have hmod4 : (2 * 2) % u = 4 := Nat.mod_eq_of_lt (by omega)
            have h := InCleanClosure.of_mul (u := u) h2_in h2_in (by omega) (by rw [hmod4]; omega)
            rwa [hmod4] at h
        have hX_in : InCleanClosure u X := by
          rw [hX_eq]
          have hmodX : (2 ^ (v + 1) * Y) % u = 2 ^ (v + 1) * Y := Nat.mod_eq_of_lt (by rw [← hX_eq]; exact hX_lt_u)
          have h := InCleanClosure.of_mul (u := u) hpow_in hY_in (by omega) (by rw [hmodX]; omega)
          rwa [hmodX] at h
        have hr_dvd_Xu : r' ∣ X + 1 * u := by
          have h1 : X + 1 * u = (a1 + 1 * u) + 2 ^ v * r' := by omega
          rw [h1]
          exact Nat.dvd_add hr_dvd_a1u (Nat.dvd_mul_left r' (2 ^ v))
        have hmodr : r' % u = r' := Nat.mod_eq_of_lt hr'_lt_u
        have hmodXu : X % u = X := Nat.mod_eq_of_lt hX_lt_u
        have h := InCleanClosure.of_dvd (u := u) hX_in (by omega) hr_dvd_Xu (by rw [hmodr]; omega)
        rw [hmodr] at h
        exact absurd h hr'_not

/-- **Theorem 108 (Unconditional `r > 4 * q` for ALL Odd Semiprimes `3 ≤ q < p`)**:
For ANY odd primes `3 ≤ q < p`, every prime `r ≤ 4 * q` coprime to `q * p` lies in
`InCleanClosure (q * p)`. -/
theorem inCleanClosure_semiprime_r_gt_four_q {q p : Nat}
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (hqp : q < p) :
    ∀ r, IsPrime r → 1 ≤ r → r ≤ 4 * q → Nat.gcd r (q * p) = 1 → InCleanClosure (q * p) r := by
  let u := q * p
  have hp_ge5 : 5 ≤ p := by
    have hp_odd := odd_of_prime_ge3_c hp (by omega)
    omega
  have hu15 : 15 ≤ u := by
    have h1 : 3 * 5 ≤ q * p := Nat.mul_le_mul hq3 hp_ge5
    omega
  have h4q_lt_u : 4 * q < u := by
    have h2 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp_ge5
    rw [Nat.mul_comm p q] at h2
    omega
  intro r hr_prime hr1 hr_le_4q hr_cop
  by_cases hle : ∀ x, IsPrime x → 1 ≤ x → x ≤ 4 * q → Nat.gcd x u = 1 → InCleanClosure u x
  · exact hle r hr_prime hr1 hr_le_4q hr_cop
  · have hex : ∃ x, IsPrime x ∧ 1 ≤ x ∧ x ≤ 4 * q ∧ Nat.gcd x u = 1 ∧ ¬ InCleanClosure u x := by
      by_cases hnone : ∀ x, ¬ (IsPrime x ∧ 1 ≤ x ∧ x ≤ 4 * q ∧ Nat.gcd x u = 1 ∧ ¬ InCleanClosure u x)
      · exact absurd (fun x hxp hx1 hxl hxc => by
          by_cases hin : InCleanClosure u x
          · exact hin
          · exact absurd ⟨hxp, hx1, hxl, hxc, hin⟩ (hnone x)) hle
      · rcases Classical.not_forall.mp hnone with ⟨x, hx⟩
        exact ⟨x, Classical.not_not.mp hx⟩
    rcases hex with ⟨r0, hr0_p, hr0_1, hr0_le_4q, hr0_cop, hr0_not⟩
    have hnot_all : ¬ (∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a) :=
      fun hall => hr0_not (hall r0 hr0_1 (by omega) hr0_cop)
    rcases least_missing_unit_c (by omega) hnot_all with
      ⟨r', hr'_prime, hr'_1, hr'_lt_u, hr'_cop, hr'_not, hr'_min⟩
    have hr'_le_4q : r' ≤ 4 * q := by
      by_cases hle' : r' ≤ 4 * q
      · exact hle'
      · exact absurd (hr'_min r0 hr0_1 (by omega) hr0_cop) hr0_not
    by_cases hr'_le_p : r' ≤ p
    · exact absurd (inCleanClosure_semiprime_r_gt_p_all hq hq3 hp hqp r' hr'_prime hr'_1 hr'_le_p hr'_cop) hr'_not
    · have hp_lt_r : p < r' := by omega
      have hr'_gt8 : 8 < r' :=
        inCleanClosure_semiprime_r_gt_eight_all hq hq3 hp hqp hr'_prime hr'_lt_u hr'_cop hr'_not hr'_min
      have hu_mod_r : u % r' ≠ 0 := by
        intro h0
        have hd : r' ∣ u := Nat.dvd_of_mod_eq_zero h0
        have hg : r' ∣ Nat.gcd r' u := Nat.dvd_gcd (Nat.dvd_refl r') hd
        rw [hr'_cop] at hg
        have := Nat.le_of_dvd (by omega) hg
        omega
      let a1 := r' - u % r'
      have ha1_ge1 : 1 ≤ a1 := by
        have hlt := Nat.mod_lt u (by omega : 0 < r')
        omega
      have ha1_lt_r : a1 < r' := by omega
      have hr_dvd_a1u : r' ∣ a1 + 1 * u := by
        have hd := Nat.div_add_mod u r'
        have h1 : r' ∣ u - u % r' := ⟨u / r', by omega⟩
        have h2 : a1 + 1 * u = (u - u % r') + r' := by omega
        rw [h2]
        exact Nat.dvd_add h1 (Nat.dvd_refl r')
      -- Prove `p ∤ a1`
      have ha1_p : a1 % p ≠ 0 := by
        intro ha1_p0
        have hp_dvd_a1 : p ∣ a1 := Nat.dvd_of_mod_eq_zero ha1_p0
        rcases hp_dvd_a1 with ⟨c, hc_eq⟩
        have hc_ge1 : 1 ≤ c := by
          cases c with
          | zero => simp at hc_eq; omega
          | succ k => omega
        have hr_dvd_pqc : r' ∣ p * (q + c) := by
          have h1 : a1 + 1 * u = p * (q + c) := by
            rw [hc_eq]
            change p * c + 1 * (q * p) = p * (q + c)
            rw [Nat.one_mul, Nat.mul_comm q p, Nat.mul_add, Nat.add_comm]
          rw [← h1]
          exact hr_dvd_a1u
        have hcop_rp : Nat.gcd r' p = 1 := gcd_prime_eq_one_of_not_dvd hp (fun hd => by
          rcases hr'_prime.2 p hd with hp1 | hpr <;> omega)
        have hr_dvd_qc : r' ∣ q + c := Nat.Coprime.dvd_of_dvd_mul_left hcop_rp hr_dvd_pqc
        have hr_le_qc : r' ≤ q + c := Nat.le_of_dvd (by omega) hr_dvd_qc
        have hpc_lt_r : p * c < r' := by rw [← hc_eq]; exact ha1_lt_r
        have h4q_lt_4p : 4 * q < 4 * p := by omega
        cases c with
        | zero => omega
        | succ k =>
          cases k with
          | zero =>
            have hpc_eq : p * 1 = p := Nat.mul_one p
            omega
          | succ j =>
            have h2p : 2 * p ≤ p * (j + 1 + 1) := by
              rw [Nat.mul_comm 2 p]; exact Nat.mul_le_mul_left p (by omega)
            have hj_le1 : j ≤ 1 := by
              by_cases hj2 : 2 ≤ j
              · have h4p : 4 * p ≤ p * (j + 1 + 1) := by
                  rw [Nat.mul_comm 4 p]; exact Nat.mul_le_mul_left p (by omega)
                omega
              · omega
            omega
      by_cases ha1_q : a1 % q ≠ 0
      · have ha1_in : InCleanClosure u a1 :=
          hr'_min a1 ha1_ge1 ha1_lt_r (gcd_semiprime_of_not_dvd hq hp ha1_ge1 ha1_q ha1_p)
        have hmodr : r' % u = r' := Nat.mod_eq_of_lt hr'_lt_u
        have h := InCleanClosure.of_dvd (u := u) ha1_in (by omega) hr_dvd_a1u (by rw [hmodr]; omega)
        rw [hmodr] at h
        exact absurd h hr'_not
      · have ha1_q0 : a1 % q = 0 := by omega
        have hq_dvd_a1 : q ∣ a1 := Nat.dvd_of_mod_eq_zero ha1_q0
        rcases hq_dvd_a1 with ⟨c, hc_eq⟩
        have hc_ge1 : 1 ≤ c := by
          cases c with
          | zero => simp at hc_eq; omega
          | succ k => omega
        have hc_le3 : c ≤ 3 := by
          have hcq_lt : q * c < 4 * q := by rw [← hc_eq]; omega
          apply Classical.byContradiction
          intro hc4
          have h4q : 4 * q ≤ q * c := by
            rw [Nat.mul_comm 4 q]; exact Nat.mul_le_mul_left q (by omega)
          omega
        have hr_dvd_qpc : r' ∣ q * (p + c) := by
          have h1 : a1 + 1 * u = q * (p + c) := by
            rw [hc_eq]
            change q * c + 1 * (q * p) = q * (p + c)
            rw [Nat.one_mul, Nat.mul_add, Nat.add_comm]
          rw [← h1]
          exact hr_dvd_a1u
        have hcop_rq : Nat.gcd r' q = 1 := gcd_prime_eq_one_of_not_dvd hq (fun hd => by
          rcases hr'_prime.2 q hd with hq1 | hqr <;> omega)
        have hr_dvd_pc : r' ∣ p + c := Nat.Coprime.dvd_of_dvd_mul_left hcop_rq hr_dvd_qpc
        have hr_le_pc : r' ≤ p + c := Nat.le_of_dvd (by omega) hr_dvd_pc
        have hp_odd : p % 2 = 1 := odd_of_prime_ge3_c hp (by omega)
        have hr'_odd : r' % 2 = 1 := odd_of_prime_ge3_c hr'_prime (by omega)
        have hr'_eq_p2 : r' = p + 2 := by omega
        have hc_eq2 : c = 2 := by
          cases c with
          | zero => omega
          | succ k =>
            cases k with
            | zero =>
              rw [hr'_eq_p2] at hr_le_pc
              omega
            | succ j =>
              cases j with
              | zero => rfl
              | succ m =>
                have hc3 : m = 0 := by omega
                subst hc3
                rw [hr'_eq_p2] at hr_dvd_pc
                have h_sub : p + 2 ∣ (p + 3) - (p + 2) := Nat.dvd_sub hr_dvd_pc (Nat.dvd_refl (p + 2))
                simp at h_sub
        have ha1_eq2q : a1 = 2 * q := by
          rw [hc_eq, hc_eq2, Nat.mul_comm]
        let Y := (q + r') / 2
        have hq_odd : q % 2 = 1 := odd_of_prime_ge3_c hq hq3
        have hY_eq : 2 * Y = q + r' := by omega
        have hY_ge1 : 1 ≤ Y := by omega
        have hY_lt_r : Y < r' := by omega
        have hY_modq : Y % q ≠ 0 := by
          intro hYq0
          have hqY : q ∣ Y := Nat.dvd_of_mod_eq_zero hYq0
          have hq2Y : q ∣ 2 * Y := Nat.dvd_trans hqY (Nat.dvd_mul_left Y 2)
          have hqr : q ∣ r' := by
            have hsub : 2 * Y - q = r' := by omega
            rw [← hsub]
            exact Nat.dvd_sub hq2Y (Nat.dvd_refl q)
          have hg : q ∣ Nat.gcd r' u := Nat.dvd_gcd hqr (Nat.dvd_mul_right q p)
          rw [hr'_cop] at hg
          have := Nat.le_of_dvd (by omega) hg
          omega
        have hY_modp : Y % p ≠ 0 := by
          intro hYp0
          have hpY : p ∣ Y := Nat.dvd_of_mod_eq_zero hYp0
          have hY_le_p : Y ≤ p := by omega
          have hY_eq_p : Y = p := Nat.le_antisymm hY_le_p (Nat.le_of_dvd hY_ge1 hpY)
          have hq_mod3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
          rcases hq_mod3 with h0 | h1 | h2
          · have hq3_eq : q = 3 := by
              have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
              have := hq.2 3 hd
              omega
            omega
          · have hp3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
            have := hp.2 3 hp3
            omega
          · have hr3 : 3 ∣ r' := Nat.dvd_of_mod_eq_zero (by omega)
            have := hr'_prime.2 3 hr3
            omega
        have hY_in : InCleanClosure u Y :=
          hr'_min Y hY_ge1 hY_lt_r (gcd_semiprime_of_not_dvd hq hp hY_ge1 hY_modq hY_modp)
        have h2_in : InCleanClosure u 2 := hr'_min 2 (by omega) (by omega)
          (gcd_semiprime_of_not_dvd hq hp (by omega)
            (fun h2q => by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2q); omega)
            (fun h2p => by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2p); omega))
        have h4_in : InCleanClosure u 4 := by
          have hmod4 : (2 * 2) % u = 4 := Nat.mod_eq_of_lt (by omega)
          have h := InCleanClosure.of_mul (u := u) h2_in h2_in (by omega) (by rw [hmod4]; omega)
          rwa [hmod4] at h
        let X := a1 + 2 * r'
        have hX_eq : X = 4 * Y := by omega
        have hX_le_4u : X ≤ 4 * u := by
          have hX_le10q : X ≤ 10 * q := by omega
          have h4q5 : 4 * q * 5 ≤ 4 * q * p := Nat.mul_le_mul_left (4 * q) hp_ge5
          have h4u : 4 * q * p = 4 * u := Nat.mul_assoc 4 q p
          have h20q : 20 * q ≤ 4 * u := by omega
          omega
        have hX_cop : Nat.gcd X u = 1 := by
          rw [hX_eq]
          have hcop2q : Nat.gcd 2 q = 1 := gcd_prime_eq_one_of_not_dvd hq (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega)
          have hcop2p : Nat.gcd 2 p = 1 := gcd_prime_eq_one_of_not_dvd hp (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega)
          have hcop4q : Nat.gcd 4 q = 1 := gcd_mul_eq_one (by omega) hcop2q hcop2q
          have hcop4p : Nat.gcd 4 p = 1 := gcd_mul_eq_one (by omega) hcop2p hcop2p
          have hcop4u : Nat.gcd 4 u = 1 := by
            rw [Nat.gcd_comm] at hcop4q hcop4p ⊢
            exact gcd_mul_eq_one (by omega) hcop4q hcop4p
          have hcopYu : Nat.gcd Y u = 1 := gcd_semiprime_of_not_dvd hq hp hY_ge1 hY_modq hY_modp
          exact gcd_mul_eq_one (by omega) hcop4u hcopYu
        have hX_sm : IsSmooth r' X := by
          intro d hp_d hd
          rw [hX_eq] at hd
          have hd_cases : d ∣ 4 ∨ d ∣ Y := by
            by_cases hd4 : d ∣ 4
            · exact Or.inl hd4
            · have hcop_4d : Nat.gcd 4 d = 1 := gcd_prime_eq_one_of_not_dvd hp_d hd4
              rw [Nat.gcd_comm] at hcop_4d
              exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hcop_4d hd)
          rcases hd_cases with hd4 | hdY
          · have := Nat.le_of_dvd (by omega) hd4; omega
          · have := Nat.le_of_dvd hY_ge1 hdY; omega
        have hXmod_in : InCleanClosure u (X % u) :=
          inCleanClosure_of_r_smooth (by omega) hr'_lt_u hr'_min X (by omega) hX_le_4u hX_cop hX_sm
        have hXmod_ne0 : X % u ≠ 0 := by
          intro hX0
          have huX : u ∣ X := Nat.dvd_of_mod_eq_zero hX0
          have hqX : q ∣ X := Nat.dvd_trans (Nat.dvd_mul_right q p) huX
          have hq4Y : q ∣ 4 * Y := by rw [← hX_eq]; exact hqX
          have hcop_2q : Nat.gcd 2 q = 1 := gcd_prime_eq_one_of_not_dvd hq (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega)
          have hcop_4q : Nat.gcd 4 q = 1 := gcd_mul_eq_one (by omega) hcop_2q hcop_2q
          have hcop_q4 : Nat.gcd q 4 = 1 := by rw [Nat.gcd_comm]; exact hcop_4q
          have hqY : q ∣ Y := Nat.Coprime.dvd_of_dvd_mul_left hcop_q4 hq4Y
          exact hY_modq (Nat.mod_eq_zero_of_dvd hqY)
        have hXmod_lt : X % u < u := Nat.mod_lt X (by omega)
        have hr_dvd_Xu : r' ∣ X % u + (1 + X / u) * u := by
          have hdiv := Nat.div_add_mod X u
          have hXmod_ge1 : 1 ≤ X % u := Nat.pos_of_ne_zero hXmod_ne0
          have hsum : X % u + (1 + X / u) * u = X + 1 * u := by
            have h1 : (1 + X / u) * u = u + (X / u) * u := by rw [Nat.add_mul, Nat.one_mul]
            have h2 : (X / u) * u = u * (X / u) := Nat.mul_comm _ _
            omega
          rw [hsum]
          have h3 : X + 1 * u = (a1 + 1 * u) + 2 * r' := by omega
          rw [h3]
          exact Nat.dvd_add hr_dvd_a1u (Nat.dvd_mul_left r' 2)
        have hmodr : r' % u = r' := Nat.mod_eq_of_lt hr'_lt_u
        have hX_lt_2u : X < 2 * u := by
          have hX_lt10q : X < 10 * q := by omega
          have h5q : 5 * q ≤ q * p := by
            rw [Nat.mul_comm 5 q]; exact Nat.mul_le_mul_left q hp_ge5
          omega
        have hX_div_le : X / u ≤ 1 := by
          have h1 : X / u < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        have hc_le3_Xu : 1 + X / u ≤ 3 := by omega
        have h := InCleanClosure.of_dvd (u := u) hXmod_in hc_le3_Xu hr_dvd_Xu (by rw [hmodr]; omega)
        rw [hmodr] at h
        exact absurd h hr'_not

private theorem inCleanClosure_full_of_odd_semiprime_lt {q p : Nat}
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (hqp : q < p) :
    ∀ a, 1 ≤ a → a < q * p → Nat.gcd a (q * p) = 1 → InCleanClosure (q * p) a := by
  by_cases h4qp : 4 * q < p
  · exact inCleanClosure_full_of_semiprime_of_four_mul_lt hq hq3 hp h4qp
  · apply Classical.byContradiction
    intro hnot
    let u := q * p
    have hp_odd : p % 2 = 1 := odd_of_prime_ge3_c hp (by omega)
    have hq_odd : q % 2 = 1 := odd_of_prime_ge3_c hq hq3
    have hp5 : 5 ≤ p := by omega
    have hu15 : 15 ≤ u := by
      have h1 : 3 * 5 ≤ q * p := Nat.mul_le_mul hq3 hp5
      omega
    have hu_odd : u % 2 = 1 := by
      change (q * p) % 2 = 1
      rw [Nat.mul_mod, hq_odd, hp_odd]
    rcases least_missing_unit_c (by omega) hnot with
      ⟨r, hr_prime, hr1, hr_lt, hr_cop, hr_not, hr_min⟩
    have hr_gt_4q : 4 * q < r := by
      apply Classical.byContradiction
      intro hle
      have hr_le : r ≤ 4 * q := by omega
      exact hr_not (inCleanClosure_semiprime_r_gt_four_q hq hq3 hp hqp r hr_prime hr1 hr_le hr_cop)
    have hp_le_4q : p ≤ 4 * q := by omega
    have hr_gt12 : 12 < r := by omega
    have hp_sub1_lt_r : p - 1 < r := by omega
    have hbase : ∀ h, 1 ≤ h → h ≤ 8 → Nat.gcd h u = 1 → IsStabilizer u h := by
      intro h hh1 hh8 hcop_h
      exact isStabilizer_of_le_eight (by omega) hu_odd
        (hr_min h hh1 (by omega) hcop_h) hh1 (by omega) hh8 hcop_h
    have hcop_lt_p : ∀ h, 1 ≤ h → h ≤ p - 1 → h % q ≠ 0 → Nat.gcd h u = 1 :=
      fun h hh1 hh_le hhq => gcd_semiprime_lt_p_c hq hp hh1 (by omega) hhq
    have hBu_p1 : p - 1 < u := by
      have h1 : p - 1 < p := by omega
      have h2 : p ≤ q * p := Nat.le_mul_of_pos_left p (by omega)
      omega
    have hstab_p1 : ∀ s, 1 ≤ s → s ≤ p - 1 → Nat.gcd s u = 1 → IsStabilizer u s := by
      by_cases hp9 : 9 ≤ p
      · exact stabilizer_cascade_to_bound_general hu_odd (by omega) hq hq3 (by omega) (by omega) hBu_p1
          hbase (fun s hs1 hs_le hcop_s => hr_min s hs1 (by omega) hcop_s)
          hcop_lt_p (p - 1) (Nat.le_refl _)
      · intro s hs1 hs_le hcop_s
        exact hbase s hs1 (by omega) hcop_s
    rcases stabilizer_cascade_step_general hu_odd (by omega) hq hq3 (by omega) hBu_p1
        hcop_lt_p hstab_p1 hr1 hr_lt hr_cop with ⟨g, hst_g, hbound⟩
    let y := (g * r) % u
    have hpy_le : p * y ≤ 4 * u := by
      have h1 : (p - 1 + 1) * y ≤ 4 * u := hbound
      have h2 : p - 1 + 1 = p := by omega
      rw [h2] at h1
      exact h1
    have hy_le_4q : y ≤ 4 * q := by
      have hR : 4 * u = p * (4 * q) := by
        calc 4 * u = 4 * (q * p) := rfl
          _ = (4 * q) * p := (Nat.mul_assoc 4 q p).symm
          _ = p * (4 * q) := Nat.mul_comm _ _
      rw [hR] at hpy_le
      exact Nat.le_of_mul_le_mul_left hpy_le (by omega)
    have hy_ne0 : y ≠ 0 := coprime_mul_mod_ne_zero_c (by omega) hst_g.2.2.1 hr1 hr_lt
    have hy_ge1 : 1 ≤ y := Nat.pos_of_ne_zero hy_ne0
    have hy_cop : Nat.gcd y u = 1 :=
      gcd_mod_eq_one_c (gcd_mul_eq_one (by omega) hst_g.2.2.1 hr_cop)
    have hy_clean : InCleanClosure u y := hr_min y hy_ge1 (by omega) hy_cop
    rcases isStabilizer_inv (by omega) hst_g with ⟨ginv, hg_inv, hinv_mod⟩
    have hr_clean : InCleanClosure u r := by
      have hy_lt_u : y < u := by omega
      have hne0 : (ginv * y) % u ≠ 0 :=
        coprime_mul_mod_ne_zero_c (by omega) hg_inv.2.2.1 hy_ge1 hy_lt_u
      have h1 : InCleanClosure u ((ginv * y) % u) :=
        hg_inv.2.2.2 y hy_clean hy_ge1 hy_lt_u hne0
      have h2 : (ginv * y) % u = r := by
        change (ginv * ((g * r) % u)) % u = r
        rw [mmod_r_c, ← Nat.mul_assoc, ← mmod_l_c, hinv_mod, Nat.one_mul, Nat.mod_eq_of_lt hr_lt]
      rw [h2] at h1
      exact h1
    exact hr_not hr_clean

/-- **Theorem 109 (100% Unconditional Complete Resolution of ALL Odd Semiprimes `u = q * p`)**:
For ANY odd primes `q, p ≥ 3` (distinct or equal), `InCleanClosure (q * p) = (ℤ / (q * p)ℤ)ˣ`. -/
theorem inCleanClosure_full_of_odd_semiprime {q p : Nat}
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (hp3 : 3 ≤ p) :
    ∀ a, 1 ≤ a → a < q * p → Nat.gcd a (q * p) = 1 → InCleanClosure (q * p) a := by
  by_cases hlt : q < p
  · exact inCleanClosure_full_of_odd_semiprime_lt hq hq3 hp hlt
  · by_cases heq : q = p
    · subst heq
      have h := inCleanClosure_full_of_prime_sq hp (odd_of_prime_ge3_c hp hp3)
      rw [Nat.pow_succ, Nat.pow_one] at h
      exact h
    · have hgt : p < q := by omega
      intro a ha1 hau hcop
      rw [Nat.mul_comm] at hau hcop ⊢
      exact inCleanClosure_full_of_odd_semiprime_lt hp hp3 hq hgt a ha1 hau hcop

/-- **Theorem 110 (End-to-End MO #516491 Divisibility for ALL Odd Semiprime Half-Periods `q'/2 = q*p`)**:
Whenever `q'` is a valid period of `T(·, n)` (`3 ∣ 2n - 1`) with half-period `q' / 2 = q * p`
for ANY odd primes `q, p ≥ 3`, EVERY prime `r ∣ (2n - 1)` with `r ≤ 2 * q'` divides `q'`! -/
theorem divisibility_of_odd_semiprime (n q' q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q')
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (hp3 : 3 ≤ p) (hq_half : q' / 2 = q * p) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q' → r ∣ q' :=
  divisibility_of_full_clean_closure n q' hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_odd_semiprime hq hq3 hp hp3 a ha1 hau hcop)

end OeisA380328
