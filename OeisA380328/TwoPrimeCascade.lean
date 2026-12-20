import OeisA380328.UniversalCascade

namespace OeisA380328

/-!
# TwoPrimeCascade.lean — Universal Odd `r ≥ 9` Closure & Two-Prime Stabilizer Cascade (`ω(u) ≥ 3` Foundation)

This module lays the completely unconditional foundation for `ω(u) ≥ 3`:

1. **Theorem 111 (`inCleanClosure_of_le_eight_any_odd`, `inCleanClosure_odd_r_gt_eight`)**:
   For **EVERY** odd integer `u ≥ 9` (arbitrary `ω(u)`!), every unit `h ∈ {1, ..., 8}` coprime to `u`
   lies in `InCleanClosure u` (and hence in `IsStabilizer u`). In particular, any putative least
   missing prime `r` of `InCleanClosure u` satisfies `9 ≤ r`.

2. **Theorem 112 (`stabilizer_cascade_step_two_primes`)**:
   A completely unconditional, negation-free two-prime Dirichlet–`(q1, q2)`-adic stabilizer cascade step:
   for ANY odd `u ≥ 15`, ANY distinct odd primes `q1, q2 ≥ 3`, and ANY `8 ≤ B < u` such that every
   `1 ≤ h ≤ B` with `q1 ∤ h` and `q2 ∤ h` is coprime to `u` and lies in `IsStabilizer u`,
   for EVERY unit `a ∈ [1, u)`, there exists `g ∈ IsStabilizer u` with
   `(B + 1) * ((g * a) % u) ≤ 10 * u`.

Zero `sorry`, zero `native_decide`, zero Mathlib, strictly standard axioms.
-/

/-! ### Part 1: Universal `r ≥ 9` for ALL Odd `u ≥ 9` -/

private theorem inCleanClosure_two_of_odd {u : Nat} (hu : 9 ≤ u) (hu_odd : u % 2 = 1) :
    InCleanClosure u 2 := by
  have h2_dvd : 2 ∣ 1 + 1 * u := ⟨(1 + u) / 2, by omega⟩
  have hmod : 2 % u = 2 := Nat.mod_eq_of_lt (by omega)
  have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) h2_dvd (by rw [hmod]; omega)
  rw [hmod] at h
  exact h

private theorem inCleanClosure_three_of_odd {u : Nat} (hu : 9 ≤ u) (h3 : u % 3 ≠ 0) :
    InCleanClosure u 3 := by
  have hmod : 3 % u = 3 := Nat.mod_eq_of_lt (by omega)
  by_cases h1 : u % 3 = 2
  · have hdvd : 3 ∣ 1 + 1 * u := ⟨(1 + u) / 3, by omega⟩
    have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hdvd (by rw [hmod]; omega)
    rw [hmod] at h; exact h
  · have h2 : u % 3 = 1 := by omega
    have hdvd : 3 ∣ 1 + 2 * u := ⟨(1 + 2 * u) / 3, by omega⟩
    have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hdvd (by rw [hmod]; omega)
    rw [hmod] at h; exact h

private theorem inCleanClosure_four_of_odd {u : Nat} (hu : 9 ≤ u) (hu_odd : u % 2 = 1) :
    InCleanClosure u 4 := by
  have h2 := inCleanClosure_two_of_odd hu hu_odd
  have hmod : (2 * 2) % u = 4 := Nat.mod_eq_of_lt (by omega)
  have h := InCleanClosure.of_mul (u := u) h2 h2 (by omega) (by rw [hmod]; omega)
  rw [hmod] at h
  exact h

private theorem inCleanClosure_five_of_odd {u : Nat} (hu : 9 ≤ u) (hu_odd : u % 2 = 1)
    (h5 : u % 5 ≠ 0) :
    InCleanClosure u 5 := by
  have hmod : 5 % u = 5 := Nat.mod_eq_of_lt (by omega)
  have h4 := inCleanClosure_four_of_odd hu hu_odd
  by_cases hc4 : u % 5 = 4
  · have hdvd : 5 ∣ 1 + 1 * u := ⟨(1 + u) / 5, by omega⟩
    have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hdvd (by rw [hmod]; omega)
    rw [hmod] at h; exact h
  · by_cases hc2 : u % 5 = 2
    · have hdvd : 5 ∣ 1 + 2 * u := ⟨(1 + 2 * u) / 5, by omega⟩
      have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hdvd (by rw [hmod]; omega)
      rw [hmod] at h; exact h
    · by_cases hc3 : u % 5 = 3
      · have hdvd : 5 ∣ 1 + 3 * u := ⟨(1 + 3 * u) / 5, by omega⟩
        have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hdvd (by rw [hmod]; omega)
        rw [hmod] at h; exact h
      · have hc1 : u % 5 = 1 := by omega
        have hdvd : 5 ∣ 4 + 1 * u := ⟨(4 + u) / 5, by omega⟩
        have h := InCleanClosure.of_dvd (u := u) h4 (by omega) hdvd (by rw [hmod]; omega)
        rw [hmod] at h; exact h

private theorem inCleanClosure_seven_of_odd {u : Nat} (hu : 9 ≤ u) (hu_odd : u % 2 = 1)
    (h7 : u % 7 ≠ 0) :
    InCleanClosure u 7 := by
  have hmod : 7 % u = 7 := Nat.mod_eq_of_lt (by omega)
  have h2 := inCleanClosure_two_of_odd hu hu_odd
  have h4 := inCleanClosure_four_of_odd hu hu_odd
  by_cases hc6 : u % 7 = 6
  · have hdvd : 7 ∣ 1 + 1 * u := ⟨(1 + u) / 7, by omega⟩
    have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hdvd (by rw [hmod]; omega)
    rw [hmod] at h; exact h
  · by_cases hc3 : u % 7 = 3
    · have hdvd : 7 ∣ 1 + 2 * u := ⟨(1 + 2 * u) / 7, by omega⟩
      have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hdvd (by rw [hmod]; omega)
      rw [hmod] at h; exact h
    · by_cases hc2 : u % 7 = 2
      · have hdvd : 7 ∣ 1 + 3 * u := ⟨(1 + 3 * u) / 7, by omega⟩
        have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hdvd (by rw [hmod]; omega)
        rw [hmod] at h; exact h
      · by_cases hc5 : u % 7 = 5
        · have hdvd : 7 ∣ 2 + 1 * u := ⟨(2 + u) / 7, by omega⟩
          have h := InCleanClosure.of_dvd (u := u) h2 (by omega) hdvd (by rw [hmod]; omega)
          rw [hmod] at h; exact h
        · by_cases hc4 : u % 7 = 4
          · have hdvd : 7 ∣ 2 + 3 * u := ⟨(2 + 3 * u) / 7, by omega⟩
            have h := InCleanClosure.of_dvd (u := u) h2 (by omega) hdvd (by rw [hmod]; omega)
            rw [hmod] at h; exact h
          · have hc1 : u % 7 = 1 := by omega
            have hdvd : 7 ∣ 4 + 3 * u := ⟨(4 + 3 * u) / 7, by omega⟩
            have h := InCleanClosure.of_dvd (u := u) h4 (by omega) hdvd (by rw [hmod]; omega)
            rw [hmod] at h; exact h

/-- **Theorem 111 (Universal `r ≥ 9` Closure for ALL Odd `u ≥ 9`)**:
For **EVERY** odd integer `u ≥ 9` (regardless of `ω(u)`), every `1 ≤ h ≤ 8` with `gcd(h, u) = 1`
lies in `InCleanClosure u` (and hence in `IsStabilizer u`). Consequently, any putative least
missing prime `r` of `InCleanClosure u` satisfies `9 ≤ r`. -/
theorem inCleanClosure_of_le_eight_any_odd {u h : Nat} (hu : 9 ≤ u) (hu_odd : u % 2 = 1)
    (hh1 : 1 ≤ h) (hh8 : h ≤ 8) (hcop : Nat.gcd h u = 1) :
    InCleanClosure u h := by
  have h2 := inCleanClosure_two_of_odd hu hu_odd
  have h4 := inCleanClosure_four_of_odd hu hu_odd
  have hnot_dvd : ∀ p, 2 ≤ p → p ∣ h → u % p ≠ 0 := by
    intro p hp hph hup
    have hdu : p ∣ u := Nat.dvd_of_mod_eq_zero hup
    have hg : p ∣ Nat.gcd h u := Nat.dvd_gcd hph hdu
    rw [hcop] at hg
    have := Nat.le_of_dvd (by omega) hg
    omega
  have h8 : InCleanClosure u 8 := by
    have hmod : (2 * 4) % u = 8 := Nat.mod_eq_of_lt (by omega)
    have hm := InCleanClosure.of_mul (u := u) h2 h4 (by omega) (by rw [hmod]; omega)
    rw [hmod] at hm; exact hm
  match h with
  | 1 => exact InCleanClosure.one
  | 2 => exact h2
  | 3 => exact inCleanClosure_three_of_odd hu (hnot_dvd 3 (by omega) (Nat.dvd_refl 3))
  | 4 => exact h4
  | 5 => exact inCleanClosure_five_of_odd hu hu_odd (hnot_dvd 5 (by omega) (Nat.dvd_refl 5))
  | 6 =>
    have h3 := inCleanClosure_three_of_odd hu (hnot_dvd 3 (by omega) ⟨2, by omega⟩)
    have hmod : (2 * 3) % u = 6 := Nat.mod_eq_of_lt (by omega)
    have hm := InCleanClosure.of_mul (u := u) h2 h3 (by omega) (by rw [hmod]; omega)
    rw [hmod] at hm; exact hm
  | 7 => exact inCleanClosure_seven_of_odd hu hu_odd (hnot_dvd 7 (by omega) (Nat.dvd_refl 7))
  | 8 => exact h8
  | 0 => omega
  | _ + 9 => omega

theorem isStabilizer_of_le_eight_odd {u h : Nat} (hu : 9 ≤ u) (hu_odd : u % 2 = 1)
    (hh1 : 1 ≤ h) (hh8 : h ≤ 8) (hcop : Nat.gcd h u = 1) :
    IsStabilizer u h :=
  isStabilizer_of_le_eight (by omega) hu_odd
    (inCleanClosure_of_le_eight_any_odd hu hu_odd hh1 hh8 hcop) hh1 (by omega) hh8 hcop

theorem inCleanClosure_odd_r_gt_eight {u r : Nat} (hu : 9 ≤ u) (hu_odd : u % 2 = 1)
    (hr1 : 1 ≤ r) (hr_cop : Nat.gcd r u = 1) (hr_not : ¬ InCleanClosure u r) :
    9 ≤ r := by
  by_cases hle : r ≤ 8
  · exact absurd (inCleanClosure_of_le_eight_any_odd hu hu_odd hr1 hle hr_cop) hr_not
  · omega

/-! ### Part 2: Elementary Helpers for Two-Prime Cascade -/

private theorem mmod_l_t (a b m : Nat) : (a % m * b) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mmod_r_t (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_reassoc_mid_t (a b c : Nat) : a * b * c = (a * c) * b := by
  rw [Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_assoc]

private theorem dvd_mul_left_t {a b : Nat} (h : a ∣ b) (c : Nat) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_right b c)

private theorem dvd_of_dvd_mul_left_t {m a b : Nat} (hcop : Nat.gcd m a = 1) (hdvd : m ∣ a * b) :
    m ∣ b :=
  Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd

private theorem gcd_prime_of_mod_ne_zero_t {q a : Nat} (hq : IsPrime q) (h : a % q ≠ 0) :
    Nat.gcd a q = 1 :=
  gcd_prime_eq_one_of_not_dvd hq (fun hd => h (Nat.mod_eq_zero_of_dvd hd))

private theorem isStabilizer_pow_t {u g : Nat} (hu : 2 ≤ u) (hg : IsStabilizer u g) :
    ∀ m, IsStabilizer u (g ^ m % u) := by
  intro m
  induction m with
  | zero =>
    rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega, Nat.gcd_one_left u, fun x hx _ hxu _ => by
      rw [Nat.one_mul, Nat.mod_eq_of_lt hxu]; exact hx⟩
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (g ^ k) g, ← mmod_r_t]
    exact isStabilizer_mul hu hg ih

private theorem q_dvd_pow_q_t {q v : Nat} (hv : 1 ≤ v) : q ∣ q ^ v := by
  cases v with
  | zero => omega
  | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left q _

private theorem gcd_pow_eq_one_of_gcd_eq_one {a M : Nat} (hM : 1 ≤ M) (hcop : Nat.gcd a M = 1) :
    ∀ m, Nat.gcd (a ^ m) M = 1 := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_eq_one hM ih hcop

private theorem factor_two_primes {q1 q2 : Nat} (hq1 : 3 ≤ q1) (hq2 : 3 ≤ q2) :
    ∀ n, 1 ≤ n →
      ∃ v1 v2 h0, n = q1 ^ v1 * q2 ^ v2 * h0 ∧
        h0 % q1 ≠ 0 ∧ h0 % q2 ≠ 0 ∧ 1 ≤ h0 ∧ h0 ≤ n ∧ q1 ^ v1 * q2 ^ v2 ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    by_cases hq1_div : n % q1 = 0
    · have hd1 : q1 ∣ n := Nat.dvd_of_mod_eq_zero hq1_div
      have hdiv_pos : 1 ≤ n / q1 := by
        rcases hd1 with ⟨t, ht⟩
        have ht1 : 1 ≤ t := by
          by_cases ht0 : t = 0
          · subst ht0; simp at ht; omega
          · exact Nat.pos_of_ne_zero ht0
        have heq : n / q1 = t := by rw [ht, Nat.mul_comm, Nat.mul_div_cancel _ (by omega)]
        omega
      have hlt : n / q1 < n := Nat.div_lt_self (by omega) (by omega)
      rcases ih (n / q1) hlt hdiv_pos with ⟨v1, v2, h0, heq, hm1, hm2, hh01, hh0le, hMle⟩
      have hn_eq : n = q1 * (n / q1) := (Nat.mul_div_cancel' hd1).symm
      refine ⟨v1 + 1, v2, h0, ?_, hm1, hm2, hh01, ?_, ?_⟩
      · calc n = q1 * (n / q1) := hn_eq
          _ = q1 * (q1 ^ v1 * q2 ^ v2 * h0) := by rw [heq]
          _ = (q1 * (q1 ^ v1 * q2 ^ v2)) * h0 := by rw [← Nat.mul_assoc]
          _ = ((q1 * q1 ^ v1) * q2 ^ v2) * h0 := by rw [← Nat.mul_assoc]
          _ = q1 ^ (v1 + 1) * q2 ^ v2 * h0 := by rw [Nat.mul_comm q1 (q1 ^ v1), ← Nat.pow_succ]
      · have hle : n / q1 ≤ n := Nat.div_le_self n q1; omega
      · rw [Nat.pow_succ, Nat.mul_comm (q1 ^ v1) q1, Nat.mul_assoc]
        have hmul : q1 * (q1 ^ v1 * q2 ^ v2) ≤ q1 * (n / q1) := Nat.mul_le_mul_left q1 hMle
        omega
    · by_cases hq2_div : n % q2 = 0
      · have hd2 : q2 ∣ n := Nat.dvd_of_mod_eq_zero hq2_div
        have hdiv_pos : 1 ≤ n / q2 := by
          rcases hd2 with ⟨t, ht⟩
          have ht1 : 1 ≤ t := by
            by_cases ht0 : t = 0
            · subst ht0; simp at ht; omega
            · exact Nat.pos_of_ne_zero ht0
          have heq : n / q2 = t := by rw [ht, Nat.mul_comm, Nat.mul_div_cancel _ (by omega)]
          omega
        have hlt : n / q2 < n := Nat.div_lt_self (by omega) (by omega)
        rcases ih (n / q2) hlt hdiv_pos with ⟨v1, v2, h0, heq, hm1, hm2, hh01, hh0le, hMle⟩
        have hn_eq : n = q2 * (n / q2) := (Nat.mul_div_cancel' hd2).symm
        refine ⟨v1, v2 + 1, h0, ?_, hm1, hm2, hh01, ?_, ?_⟩
        · calc n = q2 * (n / q2) := hn_eq
            _ = q2 * (q1 ^ v1 * q2 ^ v2 * h0) := by rw [heq]
            _ = (q2 * (q1 ^ v1 * q2 ^ v2)) * h0 := by rw [← Nat.mul_assoc]
            _ = ((q1 ^ v1 * q2 ^ v2) * q2) * h0 := by rw [Nat.mul_comm q2 (q1 ^ v1 * q2 ^ v2)]
            _ = q1 ^ v1 * q2 ^ (v2 + 1) * h0 := by rw [Nat.mul_assoc (q1 ^ v1), ← Nat.pow_succ]
        · have hle : n / q2 ≤ n := Nat.div_le_self n q2; omega
        · have hmul : q2 * (q1 ^ v1 * q2 ^ v2) ≤ q2 * (n / q2) := Nat.mul_le_mul_left q2 hMle
          have heqM : q2 * (q1 ^ v1 * q2 ^ v2) = q1 ^ v1 * q2 ^ (v2 + 1) := by
            rw [Nat.mul_comm q2 (q1 ^ v1 * q2 ^ v2), Nat.mul_assoc, ← Nat.pow_succ]
          omega
      · refine ⟨0, 0, n, ?_, hq1_div, hq2_div, hn1, Nat.le_refl n, ?_⟩
        · simp
        · simp; exact hn1

private theorem strip_q_pos_t {q u B x : Nat} (hq3 : 3 ≤ q) :
    ∀ v c d, q ^ v * x = c * u + d → 1 ≤ d → B * d < u →
      ∃ v1 c1 d1, v1 ≤ v ∧ c1 ∣ c ∧ q ^ v1 * x = c1 * u + d1 ∧ 1 ≤ d1 ∧ B * d1 < u ∧
        (v1 = 0 ∨ c1 % q ≠ 0) := by
  intro v
  induction v with
  | zero =>
    intro c d heq hd1 hBd
    exact ⟨0, c, d, Nat.le_refl 0, Nat.dvd_refl c, heq, hd1, hBd, Or.inl rfl⟩
  | succ v ih =>
    intro c d heq hd1 hBd
    by_cases hcq : c % q = 0
    · have hpow : q ^ (v + 1) * x = q * (q ^ v * x) := by
        rw [Nat.pow_succ, Nat.mul_comm (q ^ v) q, Nat.mul_assoc]
      have hcdvd : q ∣ c := Nat.dvd_of_mod_eq_zero hcq
      have hc_eq : c = q * (c / q) := (Nat.mul_div_cancel' hcdvd).symm
      have hq_lhs : q ∣ q ^ (v + 1) * x := by rw [hpow]; exact Nat.dvd_mul_right q _
      have hq_cu : q ∣ c * u := dvd_mul_left_t hcdvd u
      have hd_sub : q ^ (v + 1) * x - c * u = d := by omega
      have hddvd : q ∣ d := hd_sub ▸ Nat.dvd_sub hq_lhs hq_cu
      have hd_eq : d = q * (d / q) := (Nat.mul_div_cancel' hddvd).symm
      have heq_mul : q * (q ^ v * x) = q * ((c / q) * u + d / q) := by
        calc q * (q ^ v * x) = q ^ (v + 1) * x := hpow.symm
          _ = c * u + d := heq
          _ = (q * (c / q)) * u + q * (d / q) := by rw [← hc_eq, ← hd_eq]
          _ = q * ((c / q) * u) + q * (d / q) := by rw [Nat.mul_assoc]
          _ = q * ((c / q) * u + d / q) := (Nat.mul_add _ _ _).symm
      have heq' : q ^ v * x = (c / q) * u + d / q :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) heq_mul
      have hd1' : 1 ≤ d / q := by
        by_cases h0 : d / q = 0
        · rw [h0] at hd_eq; simp at hd_eq; omega
        · exact Nat.pos_of_ne_zero h0
      have hBd' : B * (d / q) < u := by
        have hle : B * (d / q) ≤ B * d := Nat.mul_le_mul_left B (Nat.div_le_self d q)
        omega
      rcases ih (c / q) (d / q) heq' hd1' hBd' with ⟨v1, c1, d1, hv1, hc1_dvd, h1, h2, h3, h4⟩
      exact ⟨v1, c1, d1, by omega, Nat.dvd_trans hc1_dvd ⟨q, by rw [Nat.mul_comm]; exact hc_eq⟩,
        h1, h2, h3, h4⟩
    · exact ⟨v + 1, c, d, Nat.le_refl _, Nat.dvd_refl c, heq, hd1, hBd, Or.inr hcq⟩

private theorem strip_q_neg_t {q u B x : Nat} (hq3 : 3 ≤ q) :
    ∀ v c d, q ^ v * x + d = c * u → 1 ≤ d → B * d < u →
      ∃ v1 c1 d1, v1 ≤ v ∧ c1 ∣ c ∧ q ^ v1 * x + d1 = c1 * u ∧ 1 ≤ d1 ∧ B * d1 < u ∧
        (v1 = 0 ∨ c1 % q ≠ 0) := by
  intro v
  induction v with
  | zero =>
    intro c d heq hd1 hBd
    exact ⟨0, c, d, Nat.le_refl 0, Nat.dvd_refl c, heq, hd1, hBd, Or.inl rfl⟩
  | succ v ih =>
    intro c d heq hd1 hBd
    by_cases hcq : c % q = 0
    · have hpow : q ^ (v + 1) * x = q * (q ^ v * x) := by
        rw [Nat.pow_succ, Nat.mul_comm (q ^ v) q, Nat.mul_assoc]
      have hcdvd : q ∣ c := Nat.dvd_of_mod_eq_zero hcq
      have hc_eq : c = q * (c / q) := (Nat.mul_div_cancel' hcdvd).symm
      have hq_lhs : q ∣ q ^ (v + 1) * x := by rw [hpow]; exact Nat.dvd_mul_right q _
      have hq_cu : q ∣ c * u := dvd_mul_left_t hcdvd u
      have hd_sub : c * u - q ^ (v + 1) * x = d := by omega
      have hddvd : q ∣ d := hd_sub ▸ Nat.dvd_sub hq_cu hq_lhs
      have hd_eq : d = q * (d / q) := (Nat.mul_div_cancel' hddvd).symm
      have heq_mul : q * (q ^ v * x + d / q) = q * ((c / q) * u) := by
        calc q * (q ^ v * x + d / q) = q * (q ^ v * x) + q * (d / q) := Nat.mul_add _ _ _
          _ = q ^ (v + 1) * x + d := by rw [hpow, ← hd_eq]
          _ = c * u := heq
          _ = (q * (c / q)) * u := by rw [← hc_eq]
          _ = q * ((c / q) * u) := Nat.mul_assoc _ _ _
      have heq' : q ^ v * x + d / q = (c / q) * u :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) heq_mul
      have hd1' : 1 ≤ d / q := by
        by_cases h0 : d / q = 0
        · rw [h0] at hd_eq; simp at hd_eq; omega
        · exact Nat.pos_of_ne_zero h0
      have hBd' : B * (d / q) < u := by
        have hle : B * (d / q) ≤ B * d := Nat.mul_le_mul_left B (Nat.div_le_self d q)
        omega
      rcases ih (c / q) (d / q) heq' hd1' hBd' with ⟨v1, c1, d1, hv1, hc1_dvd, h1, h2, h3, h4⟩
      exact ⟨v1, c1, d1, by omega, Nat.dvd_trans hc1_dvd ⟨q, by rw [Nat.mul_comm]; exact hc_eq⟩,
        h1, h2, h3, h4⟩
    · exact ⟨v + 1, c, d, Nat.le_refl _, Nat.dvd_refl c, heq, hd1, hBd, Or.inr hcq⟩

private theorem mod_inv_coprime {M a : Nat} (hM : 2 ≤ M) (hcop : Nat.gcd a M = 1) :
    ∃ b, 1 ≤ b ∧ b < M ∧ Nat.gcd b M = 1 ∧ (b * a) % M = 1 := by
  have ha_pos : 1 ≤ a := by
    by_cases h0 : a = 0
    · subst h0; simp at hcop; omega
    · exact Nat.pos_of_ne_zero h0
  rcases exists_eq_of_lt_bound M (fun k => (a ^ k) % M) (fun k _ => Nat.mod_lt _ (by omega)) with
    ⟨i, j, hij, _, heq⟩
  let d := j - i
  have hd_pos : 1 ≤ d := by omega
  have hj_eq : i + d = j := by omega
  have hcop_pow : ∀ m, Nat.gcd (a ^ m) M = 1 := gcd_pow_eq_one_of_gcd_eq_one (by omega) hcop
  have hd_one : (a ^ d) % M = 1 := by
    have hpow_ge1 : 1 ≤ a ^ d := Nat.one_le_pow d a ha_pos
    have hprod : a ^ j = a ^ i * a ^ d := by rw [← hj_eq, Nat.pow_add]
    have hmod_diff : (a ^ i * (a ^ d - 1)) % M = 0 := by
      have h1 : (a ^ i * (a ^ d - 1) + a ^ i) % M = (a ^ i * a ^ d) % M := by
        have : a ^ i * (a ^ d - 1) + a ^ i = a ^ i * a ^ d := by
          calc a ^ i * (a ^ d - 1) + a ^ i = a ^ i * (a ^ d - 1) + a ^ i * 1 := by rw [Nat.mul_one]
            _ = a ^ i * ((a ^ d - 1) + 1) := (Nat.mul_add _ _ _).symm
            _ = a ^ i * a ^ d := by rw [Nat.sub_add_cancel hpow_ge1]
        rw [this]
      have h2 : (a ^ i * a ^ d) % M = (a ^ i) % M := by rw [← hprod, heq]
      have h3 : ((a ^ i * (a ^ d - 1)) % M + (a ^ i) % M) % M = (a ^ i) % M := by
        rw [← Nat.add_mod, h1, h2]
      have hlt1 : (a ^ i * (a ^ d - 1)) % M < M := Nat.mod_lt _ (by omega)
      have hlt2 : (a ^ i) % M < M := Nat.mod_lt _ (by omega)
      by_cases hsum : (a ^ i * (a ^ d - 1)) % M + (a ^ i) % M < M
      · rw [Nat.mod_eq_of_lt hsum] at h3; omega
      · have hsub_lt : (a ^ i * (a ^ d - 1)) % M + (a ^ i) % M - M < M := by omega
        have hsub_eq : (a ^ i * (a ^ d - 1)) % M + (a ^ i) % M =
            ((a ^ i * (a ^ d - 1)) % M + (a ^ i) % M - M) + 1 * M := by omega
        rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt] at h3
        omega
    have hM_dvd : M ∣ a ^ i * (a ^ d - 1) := Nat.dvd_of_mod_eq_zero hmod_diff
    have hM_dvd_sub : M ∣ a ^ d - 1 :=
      dvd_of_dvd_mul_left_t (by rw [Nat.gcd_comm]; exact hcop_pow i) hM_dvd
    rcases hM_dvd_sub with ⟨t, ht⟩
    have hpow_eq : a ^ d = 1 + t * M := by rw [Nat.mul_comm]; omega
    rw [hpow_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  let b := (a ^ (d - 1)) % M
  have hba : (b * a) % M = 1 := by
    have hpow : a ^ (d - 1) * a = a ^ d := by
      have : (d - 1) + 1 = d := by omega
      calc a ^ (d - 1) * a = a ^ ((d - 1) + 1) := (Nat.pow_succ a (d - 1)).symm
        _ = a ^ d := by rw [this]
    rw [mmod_l_t, hpow, hd_one]
  have hb_lt : b < M := Nat.mod_lt _ (by omega)
  have hb_pos : 1 ≤ b := by
    by_cases h0 : b = 0
    · rw [h0, Nat.zero_mul, Nat.zero_mod] at hba; omega
    · exact Nat.pos_of_ne_zero h0
  have hb_cop : Nat.gcd b M = 1 := by
    have h1 : Nat.gcd (b * a) M = 1 := by
      have hdiv := Nat.div_add_mod (b * a) M
      rw [hba] at hdiv
      have hgd : Nat.gcd (b * a) M ∣ 1 := by
        have hsub : b * a - M * (b * a / M) = 1 := by omega
        exact hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right M _))
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hgd) (Nat.pos_of_ne_zero (fun h0 => by
        have := Nat.gcd_eq_zero_iff.mp h0; omega))
    have hgd : Nat.gcd b M ∣ Nat.gcd (b * a) M :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left b M) (Nat.dvd_mul_right b a)) (Nat.gcd_dvd_right b M)
    rw [h1] at hgd
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hgd) (Nat.pos_of_ne_zero (fun h0 => by
      have := Nat.gcd_eq_zero_iff.mp h0; omega))
  exact ⟨b, hb_pos, hb_lt, hb_cop, hba⟩

private theorem gcd_prime_pow_eq_one_t {p q : Nat} (hq : IsPrime q) (hpq : p % q ≠ 0) :
    ∀ v, Nat.gcd (q ^ v) p = 1 := by
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hpq)
  have hc : Nat.gcd q p = 1 := by rw [Nat.gcd_comm]; exact gcd_prime_of_mod_ne_zero_t hq hpq
  exact gcd_pow_eq_one_of_gcd_eq_one hp_pos hc

private theorem pick_coprime_add_t {q1 q2 v1 v2 k0 : Nat} (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hM_gt1 : 1 < q1 ^ v1 * q2 ^ v2)
    (hk0_cop : Nat.gcd k0 (q1 ^ v1 * q2 ^ v2) = 1) :
    (k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0) ∨
    ((k0 + q1 ^ v1 * q2 ^ v2) % q1 ≠ 0 ∧ (k0 + q1 ^ v1 * q2 ^ v2) % q2 ≠ 0) := by
  let M := q1 ^ v1 * q2 ^ v2
  have hq1_dvd_M : 1 ≤ v1 → q1 ∣ M := fun hv1 =>
    Nat.dvd_trans (q_dvd_pow_q_t hv1) (Nat.dvd_mul_right _ _)
  have hq2_dvd_M : 1 ≤ v2 → q2 ∣ M := fun hv2 =>
    Nat.dvd_trans (q_dvd_pow_q_t hv2) (Nat.dvd_mul_left _ _)
  have hk0_q1_of_v1 : 1 ≤ v1 → k0 % q1 ≠ 0 := by
    intro hv1 h0
    have h1 : q1 ∣ k0 := Nat.dvd_of_mod_eq_zero h0
    have h2 : q1 ∣ M := hq1_dvd_M hv1
    have hg : q1 ∣ Nat.gcd k0 M := Nat.dvd_gcd h1 h2
    rw [hk0_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  have hk0_q2_of_v2 : 1 ≤ v2 → k0 % q2 ≠ 0 := by
    intro hv2 h0
    have h1 : q2 ∣ k0 := Nat.dvd_of_mod_eq_zero h0
    have h2 : q2 ∣ M := hq2_dvd_M hv2
    have hg : q2 ∣ Nat.gcd k0 M := Nat.dvd_gcd h1 h2
    rw [hk0_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  by_cases hok : k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0
  · exact Or.inl hok
  · right
    have hadd_q1 : (k0 + M) % q1 ≠ 0 := by
      intro h0
      have hd_add : q1 ∣ k0 + M := Nat.dvd_of_mod_eq_zero h0
      by_cases hv1 : 1 ≤ v1
      · have hdM : q1 ∣ M := hq1_dvd_M hv1
        have hdk0 : q1 ∣ k0 := by
          have heq : (k0 + M) - M = k0 := by omega
          exact heq ▸ Nat.dvd_sub hd_add hdM
        exact hk0_q1_of_v1 hv1 (Nat.mod_eq_zero_of_dvd hdk0)
      · have hv1_0 : v1 = 0 := by omega
        have hv2_pos : 1 ≤ v2 := by
          by_cases hv2_0 : v2 = 0
          · subst hv1_0; subst hv2_0; simp at hM_gt1
          · omega
        have hM_eq : M = q2 ^ v2 := by simp [M, hv1_0]
        have hq1_not_M : ¬ (q1 ∣ M) := by
          rw [hM_eq]
          intro hq1_dvd
          have hq1_mod_q2 : q1 % q2 ≠ 0 := by
            intro h0'
            have hd := Nat.dvd_of_mod_eq_zero h0'
            rcases hq1.2 q2 hd with h1' | heq' <;> omega
          have hcop_pow : Nat.gcd (q2 ^ v2) q1 = 1 := gcd_prime_pow_eq_one_t hq2 hq1_mod_q2 v2
          have hg : q1 ∣ Nat.gcd (q2 ^ v2) q1 := Nat.dvd_gcd hq1_dvd (Nat.dvd_refl q1)
          rw [hcop_pow] at hg; have := Nat.le_of_dvd (by omega) hg; omega
        have hk0_q1 : k0 % q1 = 0 := by
          have := hk0_q2_of_v2 hv2_pos
          by_cases h1q1 : k0 % q1 = 0
          · exact h1q1
          · exfalso; exact hok ⟨h1q1, this⟩
        have hq1_k0 : q1 ∣ k0 := Nat.dvd_of_mod_eq_zero hk0_q1
        have heq : (k0 + M) - k0 = M := by omega
        exact hq1_not_M (heq ▸ Nat.dvd_sub hd_add hq1_k0)
    have hadd_q2 : (k0 + M) % q2 ≠ 0 := by
      intro h0
      have hd_add : q2 ∣ k0 + M := Nat.dvd_of_mod_eq_zero h0
      by_cases hv2 : 1 ≤ v2
      · have hdM : q2 ∣ M := hq2_dvd_M hv2
        have hdk0 : q2 ∣ k0 := by
          have heq : (k0 + M) - M = k0 := by omega
          exact heq ▸ Nat.dvd_sub hd_add hdM
        exact hk0_q2_of_v2 hv2 (Nat.mod_eq_zero_of_dvd hdk0)
      · have hv2_0 : v2 = 0 := by omega
        have hv1_pos : 1 ≤ v1 := by
          by_cases hv1_0 : v1 = 0
          · subst hv1_0; subst hv2_0; simp at hM_gt1
          · omega
        have hM_eq : M = q1 ^ v1 := by simp [M, hv2_0]
        have hq2_not_M : ¬ (q2 ∣ M) := by
          rw [hM_eq]
          intro hq2_dvd
          have hq2_mod_q1 : q2 % q1 ≠ 0 := by
            intro h0'
            have hd := Nat.dvd_of_mod_eq_zero h0'
            rcases hq2.2 q1 hd with h1' | heq' <;> omega
          have hcop_pow : Nat.gcd (q1 ^ v1) q2 = 1 := gcd_prime_pow_eq_one_t hq1 hq2_mod_q1 v1
          have hg : q2 ∣ Nat.gcd (q1 ^ v1) q2 := Nat.dvd_gcd hq2_dvd (Nat.dvd_refl q2)
          rw [hcop_pow] at hg; have := Nat.le_of_dvd (by omega) hg; omega
        have hk0_q2 : k0 % q2 = 0 := by
          have := hk0_q1_of_v1 hv1_pos
          by_cases h1q2 : k0 % q2 = 0
          · exact h1q2
          · exfalso; exact hok ⟨this, h1q2⟩
        have hq2_k0 : q2 ∣ k0 := Nat.dvd_of_mod_eq_zero hk0_q2
        have heq : (k0 + M) - k0 = M := by omega
        exact hq2_not_M (heq ▸ Nat.dvd_sub hd_add hq2_k0)
    exact ⟨hadd_q1, hadd_q2⟩

private theorem pick_coprime_sub_t {q1 q2 v1 v2 k0 : Nat} (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hM_gt1 : 1 < q1 ^ v1 * q2 ^ v2) (hk0_ge : q1 ^ v1 * q2 ^ v2 < k0)
    (hk0_cop : Nat.gcd k0 (q1 ^ v1 * q2 ^ v2) = 1) :
    (k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0) ∨
    ((k0 - q1 ^ v1 * q2 ^ v2) % q1 ≠ 0 ∧ (k0 - q1 ^ v1 * q2 ^ v2) % q2 ≠ 0) := by
  let M := q1 ^ v1 * q2 ^ v2
  have hcop_sub : Nat.gcd (k0 - M) M = 1 := by
    have heq : (k0 - M) + M = k0 := by omega
    have hg1 : Nat.gcd (k0 - M) M ∣ k0 := by
      have hg1' := Nat.dvd_add (Nat.gcd_dvd_left (k0 - M) M) (Nat.gcd_dvd_right (k0 - M) M)
      rw [heq] at hg1'
      exact hg1'
    have hg2 : Nat.gcd (k0 - M) M ∣ Nat.gcd k0 M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right (k0 - M) M)
    rw [hk0_cop] at hg2
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun h0 => by
      have := Nat.gcd_eq_zero_iff.mp h0; omega))
  rcases pick_coprime_add_t hq1 hq1_3 hq2 hq2_3 hq_ne hM_gt1 hcop_sub with h1 | h2
  · exact Or.inr h1
  · have heq : (k0 - M) + M = k0 := by omega
    rw [heq] at h2
    exact Or.inl h2

private theorem pick_four_consec_coprime {q1 q2 k : Nat} (hq1 : 3 ≤ q1) (hq2 : 3 ≤ q2)
    (_hq_ne : q1 ≠ q2) (hk : 4 ≤ k) :
    ∃ j, j ≤ 3 ∧ (k - j) % q1 ≠ 0 ∧ (k - j) % q2 ≠ 0 := by
  have h_at_most_one : ∀ q, 4 ≤ q → ∀ j1 j2, j1 ≤ 3 → j2 ≤ 3 → j1 ≠ j2 →
      (k - j1) % q = 0 → (k - j2) % q ≠ 0 := by
    intro q hq j1 j2 hj1 hj2 hne h0 h0'
    have hd1 : q ∣ k - j1 := Nat.dvd_of_mod_eq_zero h0
    have hd2 : q ∣ k - j2 := Nat.dvd_of_mod_eq_zero h0'
    by_cases hlt : j1 < j2
    · have hsub : (k - j1) - (k - j2) = j2 - j1 := by omega
      have hd : q ∣ j2 - j1 := hsub ▸ Nat.dvd_sub hd1 hd2
      have := Nat.le_of_dvd (by omega) hd; omega
    · have hsub : (k - j2) - (k - j1) = j1 - j2 := by omega
      have hd : q ∣ j1 - j2 := hsub ▸ Nat.dvd_sub hd2 hd1
      have := Nat.le_of_dvd (by omega) hd; omega
  have h_at_most_two : ∀ q, 3 ≤ q → ¬ ((k - 0) % q = 0 ∧ (k - 1) % q = 0) ∧
      ¬ ((k - 1) % q = 0 ∧ (k - 2) % q = 0) ∧ ¬ ((k - 2) % q = 0 ∧ (k - 3) % q = 0) ∧
      ¬ ((k - 0) % q = 0 ∧ (k - 2) % q = 0) ∧ ¬ ((k - 1) % q = 0 ∧ (k - 3) % q = 0) := by
    intro q hq
    have hdiff : ∀ j1 j2, j1 < j2 → j2 ≤ 3 → j2 - j1 ≤ 2 →
        ¬ ((k - j1) % q = 0 ∧ (k - j2) % q = 0) := by
      intro j1 j2 hlt hj2 hgap ⟨h1, h2⟩
      have hd1 : q ∣ k - j1 := Nat.dvd_of_mod_eq_zero h1
      have hd2 : q ∣ k - j2 := Nat.dvd_of_mod_eq_zero h2
      have hsub : (k - j1) - (k - j2) = j2 - j1 := by omega
      have hd : q ∣ j2 - j1 := hsub ▸ Nat.dvd_sub hd1 hd2
      have := Nat.le_of_dvd (by omega) hd; omega
    exact ⟨hdiff 0 1 (by omega) (by omega) (by omega),
           hdiff 1 2 (by omega) (by omega) (by omega),
           hdiff 2 3 (by omega) (by omega) (by omega),
           hdiff 0 2 (by omega) (by omega) (by omega),
           hdiff 1 3 (by omega) (by omega) (by omega)⟩
  by_cases h0 : (k - 0) % q1 ≠ 0 ∧ (k - 0) % q2 ≠ 0
  · exact ⟨0, by omega, h0.1, h0.2⟩
  by_cases h1 : (k - 1) % q1 ≠ 0 ∧ (k - 1) % q2 ≠ 0
  · exact ⟨1, by omega, h1.1, h1.2⟩
  by_cases h2 : (k - 2) % q1 ≠ 0 ∧ (k - 2) % q2 ≠ 0
  · exact ⟨2, by omega, h2.1, h2.2⟩
  by_cases h3 : (k - 3) % q1 ≠ 0 ∧ (k - 3) % q2 ≠ 0
  · exact ⟨3, by omega, h3.1, h3.2⟩
  exfalso
  have hd0 : (k - 0) % q1 = 0 ∨ (k - 0) % q2 = 0 := by omega
  have hd1 : (k - 1) % q1 = 0 ∨ (k - 1) % q2 = 0 := by omega
  have hd2 : (k - 2) % q1 = 0 ∨ (k - 2) % q2 = 0 := by omega
  have hd3 : (k - 3) % q1 = 0 ∨ (k - 3) % q2 = 0 := by omega
  have hm1 := h_at_most_two q1 hq1
  have hm2 := h_at_most_two q2 hq2
  by_cases hq1_4 : 4 ≤ q1
  · rcases hd0 with a0 | b0 <;> rcases hd1 with a1 | b1 <;> rcases hd2 with a2 | b2 <;> rcases hd3 with a3 | b3
    all_goals
      first
      | exact h_at_most_one q1 hq1_4 0 1 (by omega) (by omega) (by omega) a0 a1
      | exact h_at_most_one q1 hq1_4 0 2 (by omega) (by omega) (by omega) a0 a2
      | exact h_at_most_one q1 hq1_4 0 3 (by omega) (by omega) (by omega) a0 a3
      | exact h_at_most_one q1 hq1_4 1 2 (by omega) (by omega) (by omega) a1 a2
      | exact h_at_most_one q1 hq1_4 1 3 (by omega) (by omega) (by omega) a1 a3
      | exact h_at_most_one q1 hq1_4 2 3 (by omega) (by omega) (by omega) a2 a3
      | exact hm2.1 ⟨b0, b1⟩
      | exact hm2.2.1 ⟨b1, b2⟩
      | exact hm2.2.2.1 ⟨b2, b3⟩
      | exact hm2.2.2.2.1 ⟨b0, b2⟩
      | exact hm2.2.2.2.2 ⟨b1, b3⟩
  · have hq2_4 : 4 ≤ q2 := by omega
    rcases hd0 with a0 | b0 <;> rcases hd1 with a1 | b1 <;> rcases hd2 with a2 | b2 <;> rcases hd3 with a3 | b3
    all_goals
      first
      | exact h_at_most_one q2 hq2_4 0 1 (by omega) (by omega) (by omega) b0 b1
      | exact h_at_most_one q2 hq2_4 0 2 (by omega) (by omega) (by omega) b0 b2
      | exact h_at_most_one q2 hq2_4 0 3 (by omega) (by omega) (by omega) b0 b3
      | exact h_at_most_one q2 hq2_4 1 2 (by omega) (by omega) (by omega) b1 b2
      | exact h_at_most_one q2 hq2_4 1 3 (by omega) (by omega) (by omega) b1 b3
      | exact h_at_most_one q2 hq2_4 2 3 (by omega) (by omega) (by omega) b2 b3
      | exact hm1.1 ⟨a0, a1⟩
      | exact hm1.2.1 ⟨a1, a2⟩
      | exact hm1.2.2.1 ⟨a2, a3⟩
      | exact hm1.2.2.2.1 ⟨a0, a2⟩
      | exact hm1.2.2.2.2 ⟨a1, a3⟩

private theorem dyadic_stretch_t {u Bp : Nat} (hBp : 1 ≤ Bp) :
    ∀ k d, k = u - Bp * d → 1 ≤ d → Bp * d < u →
      ∃ m, Bp * (2 ^ m * d) < u ∧ u ≤ 2 * Bp * (2 ^ m * d) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro d hk hd1 hBd
    by_cases hdone : u ≤ 2 * Bp * d
    · exact ⟨0, by simpa using hBd, by simpa using hdone⟩
    · have h2Bd_lt : Bp * (2 * d) < u := by
        have : Bp * (2 * d) = 2 * Bp * d := by
          rw [← Nat.mul_assoc, Nat.mul_comm Bp 2, Nat.mul_assoc]
        omega
      have hk_lt : u - Bp * (2 * d) < k := by
        have hpos : 1 ≤ Bp * d := Nat.mul_pos hBp hd1
        have : Bp * (2 * d) = 2 * (Bp * d) := by
          rw [← Nat.mul_assoc, Nat.mul_comm Bp 2, Nat.mul_assoc]
        omega
      rcases ih (u - Bp * (2 * d)) hk_lt (2 * d) rfl (by omega) h2Bd_lt with ⟨m, hm1, hm2⟩
      refine ⟨m + 1, ?_, ?_⟩
      · have : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by rw [Nat.pow_succ, Nat.mul_assoc]
        rw [this]; exact hm1
      · have : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by rw [Nat.pow_succ, Nat.mul_assoc]
        rw [this]; exact hm2

/-! ### Part 3: Modular Sub-Solvers for the Two-Prime Cascade -/

private theorem solve_neg_M1 {u q1 q2 B Bp a x0 c1 d1 g0 : Nat}
    (hu15 : 15 ≤ u) (hq1_3 : 3 ≤ q1) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hBp4 : 4 ≤ Bp) (h2Bp_le_B : 2 * Bp ≤ B) (hB1_le : B + 1 ≤ 2 * Bp + 2)
    (ha_cop : Nat.gcd a u = 1)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hst2 : IsStabilizer u 2)
    (hst_g0 : IsStabilizer u g0) (hx0_eq : x0 = (g0 * a) % u)
    (hx0_neg : x0 + d1 = c1 * u) (hd1_pos : 1 ≤ d1) (hBpd1 : Bp * d1 < u) :
    ∃ g, IsStabilizer u g ∧ (B + 1) * ((g * a) % u) ≤ 10 * u := by
  rcases dyadic_stretch_t (u := u) (Bp := Bp) (by omega) (u - Bp * d1) d1 rfl hd1_pos hBpd1 with
    ⟨m, hBpD_lt0, hu_le_2BpD0⟩
  let D := 2 ^ m * d1
  have hBpD_lt : Bp * D < u := hBpD_lt0
  have hu_le_2BpD : u ≤ 2 * Bp * D := hu_le_2BpD0
  have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
  let x' := (2 ^ m * x0) % u
  have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_t (by omega) hst2 m
  let C := 2 ^ m * c1 - (2 ^ m * x0) / u
  have hx'_neg : x' + D = C * u := by
    have h1 : 2 ^ m * x0 + D = (2 ^ m * c1) * u := by
      have h' := congrArg (2 ^ m * ·) hx0_neg
      rw [Nat.mul_add, ← Nat.mul_assoc] at h'
      exact h'
    have hdiv := Nat.div_add_mod (2 ^ m * x0) u
    have hdiv' : (2 ^ m * x0 / u) * u + x' = 2 ^ m * x0 := by
      rw [Nat.mul_comm u] at hdiv; exact hdiv
    have hle : 2 ^ m * x0 / u ≤ 2 ^ m * c1 := by
      by_cases hgt : 2 ^ m * c1 < 2 ^ m * x0 / u
      · have : (2 ^ m * c1 + 1) * u ≤ (2 ^ m * x0 / u) * u := Nat.mul_le_mul_right u (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · omega
    show x' + D = (2 ^ m * c1 - 2 ^ m * x0 / u) * u
    rw [Nat.sub_mul]; omega
  let kmax := u / D
  have hkmax_lo : kmax * D ≤ u := Nat.div_mul_le_self u D
  have hkmax_hi : u < (kmax + 1) * D := by
    have hdiv : kmax * D + u % D = u := by
      have h := Nat.div_add_mod u D
      rw [Nat.mul_comm D] at h; exact h
    have hmod := Nat.mod_lt u (by omega : 0 < D)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hkmax_ge_Bp : Bp ≤ kmax := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hkmax_le_2Bp : kmax ≤ 2 * Bp := by
    by_cases hgt : 2 * Bp < kmax
    · have h1 : (2 * Bp + 1) * D ≤ kmax * D := Nat.mul_le_mul_right D (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    · omega
  rcases pick_four_consec_coprime hq1_3 hq2_3 hq_ne (by omega : 4 ≤ kmax) with
    ⟨j, hj3, hkq1, hkq2⟩
  let k := kmax - j
  have hk1 : 1 ≤ k := by omega
  have hkB : k ≤ B := by omega
  have hst_k : IsStabilizer u k := hst_of_leB k hk1 hkB hkq1 hkq2
  let g := (k * ((2 ^ m % u) * g0 % u)) % u
  have hst_g : IsStabilizer u g :=
    isStabilizer_mul (by omega) hst_k (isStabilizer_mul (by omega) hst_2m hst_g0)
  have hga : (g * a) % u = (k * x') % u := by
    have hstep : (((2 ^ m % u) * g0) % u * a) % u = x' := by
      calc (((2 ^ m % u) * g0) % u * a) % u
          = (((2 ^ m % u) * g0) * a) % u := mmod_l_t _ _ _
        _ = ((2 ^ m % u) * (g0 * a)) % u := by rw [Nat.mul_assoc]
        _ = (2 ^ m * (g0 * a)) % u := mmod_l_t _ _ _
        _ = (2 ^ m * ((g0 * a) % u)) % u := (mmod_r_t _ _ _).symm
        _ = x' := by rw [← hx0_eq]
    calc (g * a) % u
        = ((k * ((2 ^ m % u) * g0 % u)) * a) % u := mmod_l_t _ _ _
      _ = (k * (((2 ^ m % u) * g0 % u) * a)) % u := by rw [Nat.mul_assoc]
      _ = (k * ((((2 ^ m % u) * g0 % u) * a) % u)) % u := (mmod_r_t _ _ _).symm
      _ = (k * x') % u := by rw [hstep]
  have hkD_le : k * D ≤ u := by
    have : k * D ≤ kmax * D := Nat.mul_le_mul_right D (by omega); omega
  have hkx'_eq : k * x' + k * D = (k * C) * u := by
    have h' := congrArg (k * ·) hx'_neg
    rw [Nat.mul_add, ← Nat.mul_assoc k C u] at h'
    exact h'
  have hkD_ne_u : k * D ≠ u := by
    intro heq_u
    have hu_dvd_kx' : u ∣ k * x' := by
      rw [heq_u] at hkx'_eq
      have hsub : (k * C) * u - u = k * x' := by omega
      exact hsub ▸ Nat.dvd_sub (Nat.dvd_mul_left u _) (Nat.dvd_refl u)
    have hga0 : (g * a) % u = 0 := by rw [hga]; exact Nat.mod_eq_zero_of_dvd hu_dvd_kx'
    have hu_dvd_ga : u ∣ g * a := Nat.dvd_of_mod_eq_zero hga0
    rw [Nat.mul_comm] at hu_dvd_ga
    have hu_dvd_g : u ∣ g := dvd_of_dvd_mul_left_t (by rw [Nat.gcd_comm]; exact ha_cop) hu_dvd_ga
    have := Nat.le_of_dvd hst_g.1 hu_dvd_g
    have := hst_g.2.1
    omega
  have hkD_lt : k * D < u := by omega
  have hkx'_mod : (k * x') % u = u - k * D := by
    have hkD_pos : 1 ≤ k * D := Nat.mul_pos hk1 hD_pos
    have hkC_pos : 1 ≤ k * C := by
      by_cases h0 : k * C = 0
      · rw [h0, Nat.zero_mul] at hkx'_eq; omega
      · exact Nat.pos_of_ne_zero h0
    have h2 : k * x' = (k * C - 1) * u + (u - k * D) := by
      have hsub_u : (k * C - 1) * u + u = (k * C) * u := by
        calc (k * C - 1) * u + u = (k * C - 1) * u + 1 * u := by rw [Nat.one_mul]
          _ = ((k * C - 1) + 1) * u := (Nat.add_mul _ _ _).symm
          _ = (k * C) * u := by rw [Nat.sub_add_cancel hkC_pos]
      rw [← hsub_u] at hkx'_eq
      omega
    rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨g, hst_g, ?_⟩
  rw [hga, hkx'_mod]
  have hgap : u - k * D < 4 * D := by
    have hle : (kmax - 3) * D ≤ k * D := Nat.mul_le_mul_right D (by omega)
    have hadd : (kmax - 3) * D + 4 * D = (kmax + 1) * D := by
      rw [← Nat.add_mul, show kmax - 3 + 4 = kmax + 1 by omega]
    omega
  have h1 : (B + 1) * (u - k * D) ≤ (2 * Bp + 2) * (4 * D) :=
    Nat.mul_le_mul hB1_le (by omega)
  have h2 : (2 * Bp + 2) * (4 * D) = 8 * (Bp * D) + 8 * D := by
    rw [Nat.add_mul]
    have hL : (2 * Bp) * (4 * D) = 8 * (Bp * D) := by
      calc (2 * Bp) * (4 * D) = 2 * (Bp * (4 * D)) := Nat.mul_assoc 2 Bp (4 * D)
        _ = 2 * (4 * (Bp * D)) := by rw [← Nat.mul_assoc Bp 4 D, Nat.mul_comm Bp 4, Nat.mul_assoc]
        _ = 8 * (Bp * D) := by rw [← Nat.mul_assoc]
    have hR : 2 * (4 * D) = 8 * D := by rw [← Nat.mul_assoc]
    omega
  have h4D : 4 * D ≤ Bp * D := Nat.mul_le_mul_right D hBp4
  omega

private theorem solve_pos_large_step {u B Bp M a x c1 d1 h0 hv : Nat}
    (hu15 : 15 ≤ u) (hBp4 : 4 ≤ Bp) (hB1_le : B + 1 ≤ 2 * Bp + 2)
    (hM_ge3 : 3 ≤ M) (hM_le_Bp : M ≤ Bp) (hM_big : Bp + 1 ≤ 2 * M)
    (hst_h0 : IsStabilizer u h0) (hx_eq : x = (h0 * a) % u)
    (heq1 : M * x = c1 * u + d1) (hBpd1 : Bp * d1 < u)
    (hhv_lt_2M : hv < 2 * M) (hhv_c1 : (hv * c1) % M = 1) (hst_hv : IsStabilizer u hv) :
    ∃ g, IsStabilizer u g ∧ (B + 1) * ((g * a) % u) ≤ 10 * u := by
  let g := (hv * h0) % u
  have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_hv hst_h0
  have hga : (g * a) % u = (hv * x) % u := by
    calc (g * a) % u = ((hv * h0) * a) % u := mmod_l_t _ _ _
      _ = (hv * (h0 * a)) % u := by rw [Nat.mul_assoc]
      _ = (hv * x) % u := by rw [← mmod_r_t, ← hx_eq]
  have hq_eq : hv * c1 = (hv * c1 / M) * M + 1 := by
    have h' := Nat.div_add_mod (hv * c1) M
    rw [hhv_c1, Nat.mul_comm M] at h'; omega
  have hmul_eq : M * (hv * x) = (hv * c1 / M) * M * u + (u + hv * d1) := by
    have h1' : hv * (M * x) = hv * (c1 * u + d1) := congrArg (hv * ·) heq1
    have hL : hv * (M * x) = M * (hv * x) := by
      rw [← Nat.mul_assoc, Nat.mul_comm hv M, Nat.mul_assoc]
    have hR : hv * (c1 * u + d1) = (hv * c1) * u + hv * d1 := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
    have hq_u : (hv * c1) * u = (hv * c1 / M) * M * u + u := by
      calc (hv * c1) * u = ((hv * c1 / M) * M + 1) * u := congrArg (· * u) hq_eq
        _ = (hv * c1 / M) * M * u + u := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hM_dvd : M ∣ (u + hv * d1) := by
    have h1' : M ∣ M * (hv * x) := Nat.dvd_mul_right M _
    have h2' : M ∣ (hv * c1 / M) * M * u := by
      rw [mul_reassoc_mid_t]; exact Nat.dvd_mul_left M _
    have hsub : M * (hv * x) - (hv * c1 / M) * M * u = u + hv * d1 := by omega
    exact hsub ▸ Nat.dvd_sub h1' h2'
  let y := (u + hv * d1) / M
  have hy : M * y = u + hv * d1 := Nat.mul_div_cancel' hM_dvd
  have hhvx_eq : hv * x = (hv * c1 / M) * u + y := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < M)
    rw [hmul_eq, Nat.mul_add, hy]
    have : M * ((hv * c1 / M) * u) = (hv * c1 / M) * M * u := by
      rw [← Nat.mul_assoc, Nat.mul_comm M (hv * c1 / M)]
    rw [this]
  have hhv_d1_lt : hv * d1 < 2 * u := by
    have h1' : hv * d1 ≤ (2 * Bp) * d1 := Nat.mul_le_mul_right d1 (by omega)
    rw [Nat.mul_assoc] at h1'; omega
  have hy_lt : y < u := by
    have h3M : 3 * u ≤ M * u := Nat.mul_le_mul_right u hM_ge3
    exact Nat.lt_of_mul_lt_mul_left (by omega : M * y < M * u)
  have hmod_y : (hv * x) % u = y := by
    rw [hhvx_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
  refine ⟨g, hst_g, ?_⟩
  rw [hga, hmod_y]
  have hbound : M * ((B + 1) * y) ≤ M * (10 * u) := by
    have hL : M * ((B + 1) * y) = (B + 1) * (M * y) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
    rw [hL, hy, Nat.mul_add]
    have hB1_4M : B + 1 ≤ 4 * M := by omega
    have hterm1 : (B + 1) * u ≤ 4 * M * u := Nat.mul_le_mul_right u hB1_4M
    have hterm2 : (B + 1) * (hv * d1) ≤ (2 * Bp + 2) * (2 * M * d1) :=
      Nat.mul_le_mul hB1_le (Nat.mul_le_mul_right d1 (by omega))
    have hrew : (2 * Bp + 2) * (2 * M * d1) = M * (4 * (Bp * d1) + 4 * d1) := by
      rw [Nat.add_mul, Nat.mul_add]
      have hA : (2 * Bp) * (2 * M * d1) = M * (4 * (Bp * d1)) := by
        calc (2 * Bp) * (2 * M * d1) = (2 * Bp * (2 * M)) * d1 := (Nat.mul_assoc _ _ _).symm
          _ = ((2 * Bp * 2) * M) * d1 := by rw [← Nat.mul_assoc (2 * Bp) 2 M]
          _ = (M * (4 * Bp)) * d1 := by rw [Nat.mul_comm (2 * Bp * 2) M, show 2 * Bp * 2 = 4 * Bp by omega]
          _ = M * ((4 * Bp) * d1) := Nat.mul_assoc M (4 * Bp) d1
          _ = M * (4 * (Bp * d1)) := by rw [Nat.mul_assoc 4 Bp d1]
      have hB : 2 * (2 * M * d1) = M * (4 * d1) := by
        calc 2 * (2 * M * d1) = (2 * (2 * M)) * d1 := (Nat.mul_assoc _ _ _).symm
          _ = (4 * M) * d1 := by rw [← Nat.mul_assoc]
          _ = (M * 4) * d1 := by rw [Nat.mul_comm 4 M]
          _ = M * (4 * d1) := Nat.mul_assoc M 4 d1
      omega
    have h4d : 4 * d1 ≤ Bp * d1 := Nat.mul_le_mul_right d1 hBp4
    have h5u : M * (4 * (Bp * d1) + 4 * d1) ≤ M * (5 * u) := Nat.mul_le_mul_left M (by omega)
    have h4Mu : 4 * M * u = M * (4 * u) := by rw [Nat.mul_comm 4 M, Nat.mul_assoc]
    have hsum : M * (4 * u) + M * (5 * u) = M * (9 * u) := by
      rw [← Nat.mul_add, show 4 * u + 5 * u = 9 * u by omega]
    have h9le10 : M * (9 * u) ≤ M * (10 * u) := Nat.mul_le_mul_left M (by omega)
    omega
  exact Nat.le_of_mul_le_mul_left hbound (by omega : 0 < M)

private theorem solve_pos_small_step {u B Bp M a x h0 m D x' c' kmin kv : Nat}
    (hu15 : 15 ≤ u) (hBp4 : 4 ≤ Bp) (hB1_le : B + 1 ≤ 2 * Bp + 2) (hM_ge3 : 3 ≤ M)
    (hst2 : IsStabilizer u 2) (hst_h0 : IsStabilizer u h0) (hx_eq : x = (h0 * a) % u)
    (hst_2m : IsStabilizer u (2 ^ m % u)) (hx'_eq : x' = (2 ^ m * x) % u)
    (hBpD_lt : Bp * D < u) (hMx'_eq : M * x' = c' * u + D)
    (hkmin_hi : u < 2 * kmin * D) (hkmin_lo : 2 * (kmin - 1) * D ≤ u)
    (hkv_ge : kmin ≤ kv) (hkv_le : kv ≤ kmin + 2 * M - 1)
    (hkv_c' : ((2 * kv) * c') % M = M - 1) (hst_kv : IsStabilizer u kv) :
    ∃ g, IsStabilizer u g ∧ (B + 1) * ((g * a) % u) ≤ 10 * u := by
  let h2 := 2 * kv
  have hst_h2 : IsStabilizer u (h2 % u) := isStabilizer_mul (by omega) hst2 hst_kv
  have hu_le_h2D : u ≤ h2 * D := by
    have : 2 * kmin * D ≤ h2 * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hkv_ge)
    omega
  have hh2c_eq : h2 * c' + 1 = ((h2 * c' + 1) / M) * M := by
    have hdiv := Nat.div_add_mod (h2 * c') M
    rw [hkv_c'] at hdiv
    have hdiv' : h2 * c' + 1 = M * (h2 * c' / M + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hmod0 : (h2 * c' + 1) % M = 0 := by rw [hdiv', Nat.mul_mod_right]
    have hdiv2 := Nat.div_add_mod (h2 * c' + 1) M
    rw [hmod0, Nat.mul_comm M] at hdiv2; omega
  have hmul_eq : M * (h2 * x') = ((h2 * c' + 1) / M) * M * u + (h2 * D - u) := by
    have h1' : h2 * (M * x') = h2 * (c' * u + D) := congrArg (h2 * ·) hMx'_eq
    have hL : h2 * (M * x') = M * (h2 * x') := by
      rw [← Nat.mul_assoc, Nat.mul_comm h2 M, Nat.mul_assoc]
    have hR : h2 * (c' * u + D) = (h2 * c') * u + h2 * D := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
    have h2' : (h2 * c') * u + h2 * D = (h2 * c' + 1) * u + (h2 * D - u) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hL, hR, h2', hh2c_eq] at h1'
    exact h1'
  have hM_dvd : M ∣ (h2 * D - u) := by
    have h1' : M ∣ M * (h2 * x') := Nat.dvd_mul_right M _
    have h2' : M ∣ ((h2 * c' + 1) / M) * M * u := by
      rw [mul_reassoc_mid_t]; exact Nat.dvd_mul_left M _
    have hsub : M * (h2 * x') - ((h2 * c' + 1) / M) * M * u = h2 * D - u := by omega
    exact hsub ▸ Nat.dvd_sub h1' h2'
  let y := (h2 * D - u) / M
  have hy : M * y = h2 * D - u := Nat.mul_div_cancel' hM_dvd
  have hh2x_eq : h2 * x' = ((h2 * c' + 1) / M) * u + y := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < M)
    rw [hmul_eq, Nat.mul_add, hy]
    have : M * (((h2 * c' + 1) / M) * u) = ((h2 * c' + 1) / M) * M * u := by
      rw [← Nat.mul_assoc, Nat.mul_comm M]
    rw [this]
  have hgap : h2 * D - u ≤ 4 * M * D := by
    have h1' : h2 * D ≤ 2 * (kmin + 2 * M - 1) * D :=
      Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hkv_le)
    have hkmin1 : 1 ≤ kmin := by
      by_cases h0 : kmin = 0
      · subst h0; simp at hkmin_hi
      · omega
    have hsplit : 2 * (kmin + 2 * M - 1) * D = 2 * (kmin - 1) * D + 4 * M * D := by
      have : kmin + 2 * M - 1 = (kmin - 1) + 2 * M := by omega
      rw [this, Nat.mul_add, Nat.add_mul, show 2 * (2 * M) = 4 * M by omega]
    omega
  have hgap_bound : (B + 1) * (M * y) ≤ M * (10 * u) := by
    rw [hy]
    have h1' : (B + 1) * (h2 * D - u) ≤ (2 * Bp + 2) * (4 * M * D) :=
      Nat.mul_le_mul hB1_le hgap
    have hrew : (2 * Bp + 2) * (4 * M * D) = M * (8 * (Bp * D) + 8 * D) := by
      rw [Nat.add_mul, Nat.mul_add]
      have hA : (2 * Bp) * (4 * M * D) = M * (8 * (Bp * D)) := by
        calc (2 * Bp) * (4 * M * D) = (2 * Bp * (4 * M)) * D := (Nat.mul_assoc _ _ _).symm
          _ = ((2 * Bp * 4) * M) * D := by rw [← Nat.mul_assoc (2 * Bp) 4 M]
          _ = (M * (8 * Bp)) * D := by rw [Nat.mul_comm (2 * Bp * 4) M, show 2 * Bp * 4 = 8 * Bp by omega]
          _ = M * ((8 * Bp) * D) := Nat.mul_assoc M (8 * Bp) D
          _ = M * (8 * (Bp * D)) := by rw [Nat.mul_assoc 8 Bp D]
      have hB : 2 * (4 * M * D) = M * (8 * D) := by
        calc 2 * (4 * M * D) = (2 * (4 * M)) * D := (Nat.mul_assoc _ _ _).symm
          _ = (8 * M) * D := by rw [← Nat.mul_assoc]
          _ = (M * 8) * D := by rw [Nat.mul_comm 8 M]
          _ = M * (8 * D) := Nat.mul_assoc M 8 D
      omega
    have h4D : 4 * D ≤ Bp * D := Nat.mul_le_mul_right D hBp4
    have h10u : M * (8 * (Bp * D) + 8 * D) ≤ M * (10 * u) := Nat.mul_le_mul_left M (by omega)
    omega
  have hy_lt : y < u := by
    have h4D : 4 * D ≤ Bp * D := Nat.mul_le_mul_right D hBp4
    have h3' : M * (4 * D) < M * u := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hrew : 4 * M * D = M * (4 * D) := by rw [Nat.mul_comm 4 M, Nat.mul_assoc]
    have hMy_lt : M * y < M * u := by omega
    exact Nat.lt_of_mul_lt_mul_left hMy_lt
  have hmod_y : (h2 * x') % u = y := by
    rw [hh2x_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
  let g := ((h2 % u) * ((2 ^ m % u) * h0 % u)) % u
  have hst_g : IsStabilizer u g :=
    isStabilizer_mul (by omega) hst_h2 (isStabilizer_mul (by omega) hst_2m hst_h0)
  have hga : (g * a) % u = (h2 * x') % u := by
    have hstep : (((2 ^ m % u) * h0) % u * a) % u = x' := by
      calc (((2 ^ m % u) * h0) % u * a) % u
          = (((2 ^ m % u) * h0) * a) % u := mmod_l_t _ _ _
        _ = ((2 ^ m % u) * (h0 * a)) % u := by rw [Nat.mul_assoc]
        _ = (2 ^ m * (h0 * a)) % u := mmod_l_t _ _ _
        _ = (2 ^ m * ((h0 * a) % u)) % u := (mmod_r_t _ _ _).symm
        _ = x' := by rw [← hx_eq, ← hx'_eq]
    calc (g * a) % u
        = (((h2 % u) * (((2 ^ m % u) * h0) % u)) * a) % u := mmod_l_t _ _ _
      _ = ((h2 % u) * ((((2 ^ m % u) * h0) % u) * a)) % u := by rw [Nat.mul_assoc]
      _ = ((h2 % u) * (((((2 ^ m % u) * h0) % u) * a) % u)) % u := (mmod_r_t _ _ _).symm
      _ = ((h2 % u) * x') % u := by rw [hstep]
      _ = (h2 * x') % u := mmod_l_t _ _ _
  refine ⟨g, hst_g, ?_⟩
  rw [hga, hmod_y]
  have h1' : M * ((B + 1) * y) ≤ M * (10 * u) := by
    have hL : M * ((B + 1) * y) = (B + 1) * (M * y) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
    rw [hL]; exact hgap_bound
  exact Nat.le_of_mul_le_mul_left h1' (by omega : 0 < M)

private theorem solve_neg_large_step {u q1 q2 B Bp M a x c1 d1 h0 hv : Nat}
    (hu15 : 15 ≤ u) (hq1_3 : 3 ≤ q1) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hBp4 : 4 ≤ Bp) (h2Bp_le_B : 2 * Bp ≤ B) (hB1_le : B + 1 ≤ 2 * Bp + 2)
    (ha_cop : Nat.gcd a u = 1)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hst2 : IsStabilizer u 2)
    (hM_ge3 : 3 ≤ M) (hM_le_Bp : M ≤ Bp) (hM_big : Bp < 4 * M)
    (hst_h0 : IsStabilizer u h0) (hx_eq : x = (h0 * a) % u)
    (heq1 : M * x + d1 = c1 * u) (hd1_pos : 1 ≤ d1) (hBpd1 : Bp * d1 < u)
    (hhv_lt_2M : hv < 2 * M) (hhv_c1 : (hv * c1) % M = 1) (hst_hv : IsStabilizer u hv) :
    ∃ g, IsStabilizer u g ∧ (B + 1) * ((g * a) % u) ≤ 10 * u := by
  let g := (hv * h0) % u
  have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_hv hst_h0
  have hga : (g * a) % u = (hv * x) % u := by
    calc (g * a) % u = ((hv * h0) * a) % u := mmod_l_t _ _ _
      _ = (hv * (h0 * a)) % u := by rw [Nat.mul_assoc]
      _ = (hv * x) % u := by rw [← mmod_r_t, ← hx_eq]
  have hq_eq : hv * c1 = (hv * c1 / M) * M + 1 := by
    have h' := Nat.div_add_mod (hv * c1) M
    rw [hhv_c1, Nat.mul_comm M] at h'; omega
  have hmul_eq : M * (hv * x) + hv * d1 = (hv * c1 / M) * M * u + u := by
    have h1' : hv * (M * x + d1) = hv * (c1 * u) := congrArg (hv * ·) heq1
    rw [Nat.mul_add] at h1'
    have hL : hv * (M * x) = M * (hv * x) := by
      rw [← Nat.mul_assoc, Nat.mul_comm hv M, Nat.mul_assoc]
    have hR : hv * (c1 * u) = (hv * c1) * u := (Nat.mul_assoc _ _ _).symm
    have hq_u : (hv * c1) * u = (hv * c1 / M) * M * u + u := by
      calc (hv * c1) * u = ((hv * c1 / M) * M + 1) * u := congrArg (· * u) hq_eq
        _ = (hv * c1 / M) * M * u + u := by rw [Nat.add_mul, Nat.one_mul]
    omega
  by_cases hlt_u : hv * d1 < u
  · have hM_dvd : M ∣ (u - hv * d1) := by
      have h1' : M ∣ M * (hv * x) := Nat.dvd_mul_right M _
      have h2' : M ∣ (hv * c1 / M) * M * u := by
        rw [mul_reassoc_mid_t]; exact Nat.dvd_mul_left M _
      have hsub : M * (hv * x) - (hv * c1 / M) * M * u = u - hv * d1 := by omega
      exact hsub ▸ Nat.dvd_sub h1' h2'
    let y := (u - hv * d1) / M
    have hy : M * y = u - hv * d1 := Nat.mul_div_cancel' hM_dvd
    have hhvx_eq : hv * x = (hv * c1 / M) * u + y := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < M)
      rw [Nat.mul_add, hy]
      have : M * ((hv * c1 / M) * u) = (hv * c1 / M) * M * u := by
        rw [← Nat.mul_assoc, Nat.mul_comm M]
      rw [this]; omega
    have hy_lt : y < u := by
      have h3M : 3 * u ≤ M * u := Nat.mul_le_mul_right u hM_ge3
      exact Nat.lt_of_mul_lt_mul_left (by omega : M * y < M * u)
    have hmod_y : (hv * x) % u = y := by
      rw [hhvx_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
    refine ⟨g, hst_g, ?_⟩
    rw [hga, hmod_y]
    have hbound : M * ((B + 1) * y) ≤ M * (10 * u) := by
      have hL : M * ((B + 1) * y) = (B + 1) * (M * y) := by
        rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
      rw [hL, hy]
      have hB1_8M : B + 1 ≤ 8 * M := by omega
      have h1' : (B + 1) * (u - hv * d1) ≤ (8 * M) * u := Nat.mul_le_mul hB1_8M (by omega)
      have h8 : (8 * M) * u = M * (8 * u) := by rw [Nat.mul_comm 8 M, Nat.mul_assoc]
      have h810 : M * (8 * u) ≤ M * (10 * u) := Nat.mul_le_mul_left M (by omega)
      omega
    exact Nat.le_of_mul_le_mul_left hbound (by omega : 0 < M)
  · have hne_u : hv * d1 ≠ u := by
      intro heq_u
      rw [heq_u] at hmul_eq
      have hM_dvd_eq : M * (hv * x) = (hv * c1 / M) * M * u := by omega
      have hhvx_eq : hv * x = (hv * c1 / M) * u := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < M)
        rw [hM_dvd_eq, mul_reassoc_mid_t, Nat.mul_comm _ M]
      have hga0 : (g * a) % u = 0 := by rw [hga, hhvx_eq, Nat.mul_mod_left]
      have hu_dvd_ga : u ∣ g * a := Nat.dvd_of_mod_eq_zero hga0
      rw [Nat.mul_comm] at hu_dvd_ga
      have hu_dvd_g : u ∣ g := dvd_of_dvd_mul_left_t (by rw [Nat.gcd_comm]; exact ha_cop) hu_dvd_ga
      have := Nat.le_of_dvd hst_g.1 hu_dvd_g
      have := hst_g.2.1
      omega
    have hu_lt : u < hv * d1 := by omega
    have hM_dvd : M ∣ (hv * d1 - u) := by
      have h1' : M ∣ M * (hv * x) := Nat.dvd_mul_right M _
      have h2' : M ∣ (hv * c1 / M) * M * u := by
        rw [mul_reassoc_mid_t]; exact Nat.dvd_mul_left M _
      have hsub : (hv * c1 / M) * M * u - M * (hv * x) = hv * d1 - u := by omega
      exact hsub ▸ Nat.dvd_sub h2' h1'
    let d2 := (hv * d1 - u) / M
    have hd2 : M * d2 = hv * d1 - u := Nat.mul_div_cancel' hM_dvd
    have hd2_pos : 1 ≤ d2 := by
      by_cases h0 : d2 = 0
      · rw [h0, Nat.mul_zero] at hd2; omega
      · exact Nat.pos_of_ne_zero h0
    have hd2_lt_d1 : d2 < d1 := by
      have hMd1_lt_u : M * d1 < u := by
        have : M * d1 ≤ Bp * d1 := Nat.mul_le_mul_right d1 hM_le_Bp; omega
      have h2Md1 : hv * d1 < (2 * M) * d1 := Nat.mul_lt_mul_of_pos_right hhv_lt_2M hd1_pos
      have h2eq : (2 * M) * d1 = 2 * (M * d1) := Nat.mul_assoc 2 M d1
      have : M * d2 < M * d1 := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hBpd2 : Bp * d2 < u := by
      have : Bp * d2 ≤ Bp * d1 := Nat.mul_le_mul_left Bp (by omega); omega
    have hhvx_neg : hv * x + d2 = (hv * c1 / M) * u := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < M)
      rw [Nat.mul_add, hd2]
      have : M * ((hv * c1 / M) * u) = (hv * c1 / M) * M * u := by
        rw [← Nat.mul_assoc, Nat.mul_comm M]
      rw [this]; omega
    let x0' := (g * a) % u
    have hx0'_eq : x0' = (hv * x) % u := hga
    have hx0'_neg : x0' + d2 = (hv * c1 / M - (hv * x) / u) * u := by
      have hdiv := Nat.div_add_mod (hv * x) u
      rw [← hx0'_eq, Nat.mul_comm u] at hdiv
      have hle : hv * x / u ≤ hv * c1 / M := by
        by_cases hgt : hv * c1 / M < hv * x / u
        · have : (hv * c1 / M + 1) * u ≤ (hv * x / u) * u := Nat.mul_le_mul_right u (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · omega
      rw [Nat.sub_mul]; omega
    exact solve_neg_M1 hu15 hq1_3 hq2_3 hq_ne hBp4 h2Bp_le_B hB1_le ha_cop hst_of_leB hst2
      hst_g rfl hx0'_neg hd2_pos hBpd2

private theorem solve_neg_small_step {u B Bp M a x h0 m D x' c' kmax kv : Nat}
    (hu15 : 15 ≤ u) (hBp4 : 4 ≤ Bp) (hB1_le : B + 1 ≤ 2 * Bp + 2) (hM_ge3 : 3 ≤ M)
    (hst2 : IsStabilizer u 2) (hst_h0 : IsStabilizer u h0) (hx_eq : x = (h0 * a) % u)
    (hst_2m : IsStabilizer u (2 ^ m % u)) (hx'_eq : x' = (2 ^ m * x) % u)
    (hBpD_lt : Bp * D < u) (hMx'_neg : M * x' + D = c' * u)
    (hkmax_lo : 2 * kmax * D ≤ u) (hkmax_hi : u < 2 * (kmax + 1) * D)
    (hkmax_ge_2M : 2 * M ≤ kmax)
    (hkv_le : kv ≤ kmax) (hkv_ge : kmax + 1 - 2 * M ≤ kv)
    (hkv_c' : ((2 * kv) * c') % M = 1) (hst_kv : IsStabilizer u kv) :
    ∃ g, IsStabilizer u g ∧ (B + 1) * ((g * a) % u) ≤ 10 * u := by
  let h2 := 2 * kv
  have hst_h2 : IsStabilizer u (h2 % u) := isStabilizer_mul (by omega) hst2 hst_kv
  have hh2D_le : h2 * D ≤ u := by
    have : h2 * D ≤ 2 * kmax * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hkv_le)
    omega
  have hh2c_eq : h2 * c' = (h2 * c' / M) * M + 1 := by
    have hdiv := Nat.div_add_mod (h2 * c') M
    rw [hkv_c', Nat.mul_comm M] at hdiv; omega
  have hmul_eq : M * (h2 * x') = (h2 * c' / M) * M * u + (u - h2 * D) := by
    have h1' : h2 * (M * x' + D) = h2 * (c' * u) := congrArg (h2 * ·) hMx'_neg
    rw [Nat.mul_add] at h1'
    have hL : h2 * (M * x') = M * (h2 * x') := by
      rw [← Nat.mul_assoc, Nat.mul_comm h2 M, Nat.mul_assoc]
    have hR : h2 * (c' * u) = (h2 * c') * u := (Nat.mul_assoc _ _ _).symm
    have hq_u : (h2 * c') * u = (h2 * c' / M) * M * u + u := by
      calc (h2 * c') * u = ((h2 * c' / M) * M + 1) * u := congrArg (· * u) hh2c_eq
        _ = (h2 * c' / M) * M * u + u := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hM_dvd : M ∣ (u - h2 * D) := by
    have h1' : M ∣ M * (h2 * x') := Nat.dvd_mul_right M _
    have h2' : M ∣ (h2 * c' / M) * M * u := by
      rw [mul_reassoc_mid_t]; exact Nat.dvd_mul_left M _
    have hsub : M * (h2 * x') - (h2 * c' / M) * M * u = u - h2 * D := by omega
    exact hsub ▸ Nat.dvd_sub h1' h2'
  let y := (u - h2 * D) / M
  have hy : M * y = u - h2 * D := Nat.mul_div_cancel' hM_dvd
  have hh2x_eq : h2 * x' = (h2 * c' / M) * u + y := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < M)
    rw [hmul_eq, Nat.mul_add, hy]
    have : M * ((h2 * c' / M) * u) = (h2 * c' / M) * M * u := by
      rw [← Nat.mul_assoc, Nat.mul_comm M]
    rw [this]
  have hgap : u - h2 * D ≤ 4 * M * D := by
    have h1' : 2 * (kmax + 1 - 2 * M) * D ≤ h2 * D :=
      Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hkv_ge)
    have hsplit : 2 * (kmax + 1 - 2 * M) * D + 4 * M * D = 2 * (kmax + 1) * D := by
      rw [show 4 * M * D = 2 * (2 * M) * D by rw [← Nat.mul_assoc 2 2 M], ← Nat.add_mul, ← Nat.mul_add]
      have : kmax + 1 - 2 * M + 2 * M = kmax + 1 := by omega
      rw [this]
    omega
  have hgap_bound : (B + 1) * (M * y) ≤ M * (10 * u) := by
    rw [hy]
    have h1' : (B + 1) * (u - h2 * D) ≤ (2 * Bp + 2) * (4 * M * D) :=
      Nat.mul_le_mul hB1_le hgap
    have hrew : (2 * Bp + 2) * (4 * M * D) = M * (8 * (Bp * D) + 8 * D) := by
      rw [Nat.add_mul, Nat.mul_add]
      have hA : (2 * Bp) * (4 * M * D) = M * (8 * (Bp * D)) := by
        calc (2 * Bp) * (4 * M * D) = (2 * Bp * (4 * M)) * D := (Nat.mul_assoc _ _ _).symm
          _ = ((2 * Bp * 4) * M) * D := by rw [← Nat.mul_assoc (2 * Bp) 4 M]
          _ = (M * (8 * Bp)) * D := by rw [Nat.mul_comm (2 * Bp * 4) M, show 2 * Bp * 4 = 8 * Bp by omega]
          _ = M * ((8 * Bp) * D) := Nat.mul_assoc M (8 * Bp) D
          _ = M * (8 * (Bp * D)) := by rw [Nat.mul_assoc 8 Bp D]
      have hB : 2 * (4 * M * D) = M * (8 * D) := by
        calc 2 * (4 * M * D) = (2 * (4 * M)) * D := (Nat.mul_assoc _ _ _).symm
          _ = (8 * M) * D := by rw [← Nat.mul_assoc]
          _ = (M * 8) * D := by rw [Nat.mul_comm 8 M]
          _ = M * (8 * D) := Nat.mul_assoc M 8 D
      omega
    have h4D : 4 * D ≤ Bp * D := Nat.mul_le_mul_right D hBp4
    have h10u : M * (8 * (Bp * D) + 8 * D) ≤ M * (10 * u) := Nat.mul_le_mul_left M (by omega)
    omega
  have hy_lt : y < u := by
    have h4D : 4 * D ≤ Bp * D := Nat.mul_le_mul_right D hBp4
    have h3' : M * (4 * D) < M * u := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hrew : 4 * M * D = M * (4 * D) := by rw [Nat.mul_comm 4 M, Nat.mul_assoc]
    have hMy_lt : M * y < M * u := by omega
    exact Nat.lt_of_mul_lt_mul_left hMy_lt
  have hmod_y : (h2 * x') % u = y := by
    rw [hh2x_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
  let g := ((h2 % u) * ((2 ^ m % u) * h0 % u)) % u
  have hst_g : IsStabilizer u g :=
    isStabilizer_mul (by omega) hst_h2 (isStabilizer_mul (by omega) hst_2m hst_h0)
  have hga : (g * a) % u = (h2 * x') % u := by
    have hstep : (((2 ^ m % u) * h0) % u * a) % u = x' := by
      calc (((2 ^ m % u) * h0) % u * a) % u
          = (((2 ^ m % u) * h0) * a) % u := mmod_l_t _ _ _
        _ = ((2 ^ m % u) * (h0 * a)) % u := by rw [Nat.mul_assoc]
        _ = (2 ^ m * (h0 * a)) % u := mmod_l_t _ _ _
        _ = (2 ^ m * ((h0 * a) % u)) % u := (mmod_r_t _ _ _).symm
        _ = x' := by rw [← hx_eq, ← hx'_eq]
    calc (g * a) % u
        = (((h2 % u) * (((2 ^ m % u) * h0) % u)) * a) % u := mmod_l_t _ _ _
      _ = ((h2 % u) * ((((2 ^ m % u) * h0) % u) * a)) % u := by rw [Nat.mul_assoc]
      _ = ((h2 % u) * (((((2 ^ m % u) * h0) % u) * a) % u)) % u := (mmod_r_t _ _ _).symm
      _ = ((h2 % u) * x') % u := by rw [hstep]
      _ = (h2 * x') % u := mmod_l_t _ _ _
  refine ⟨g, hst_g, ?_⟩
  rw [hga, hmod_y]
  have h1' : M * ((B + 1) * y) ≤ M * (10 * u) := by
    have hL : M * ((B + 1) * y) = (B + 1) * (M * y) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
    rw [hL]; exact hgap_bound
  exact Nat.le_of_mul_le_mul_left h1' (by omega : 0 < M)

/-! ### Part 4: Theorem 112 — Negation-Free Two-Prime Stabilizer Cascade Step -/

/-- **Theorem 112 (Unconditional Two-Prime Stabilizer Cascade Step)**:
For ANY odd `u ≥ 15`, ANY distinct odd primes `q1, q2 ≥ 3`, and ANY `8 ≤ B < u`:
if every `1 ≤ h ≤ B` with `q1 ∤ h` and `q2 ∤ h` is coprime to `u` and lies in `IsStabilizer u`,
then for EVERY unit `a ∈ [1, u)`, there exists `g ∈ IsStabilizer u` with
`(B + 1) * ((g * a) % u) ≤ 10 * u`. -/
theorem stabilizer_cascade_step_two_primes {u q1 q2 B a : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hB8 : 8 ≤ B) (hBu : B < u)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (_ha1 : 1 ≤ a) (_hau : a < u) (ha_cop : Nat.gcd a u = 1) :
    ∃ g, IsStabilizer u g ∧ (B + 1) * ((g * a) % u) ≤ 10 * u := by
  have hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h :=
    fun h hh1 hhB h1 h2 => hstab h hh1 hhB (hcop_lt h hh1 hhB h1 h2)
  have hst2 : IsStabilizer u 2 := by
    have h2q1 : 2 % q1 ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2q2 : 2 % q2 ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact hst_of_leB 2 (by omega) (by omega) h2q1 h2q2
  let Bp := B / 2
  have hBp4 : 4 ≤ Bp := by omega
  have h2Bp_le_B : 2 * Bp ≤ B := by omega
  have hB1_le : B + 1 ≤ 2 * Bp + 2 := by omega
  have hBp_lt_u : Bp < u := by omega
  -- Dirichlet Pigeonhole on `{0, ..., Bp}` with `Bp` bins
  let f : Nat → Nat := fun i => (Bp * ((i * a) % u)) / u
  have hf_lt : ∀ i, i ≤ Bp → f i < Bp := by
    intro i _
    have hmod_lt : (i * a) % u < u := Nat.mod_lt _ (by omega)
    have hmul_lt : Bp * ((i * a) % u) < Bp * u := Nat.mul_lt_mul_of_pos_left hmod_lt (by omega)
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hmul_lt
  rcases exists_eq_of_lt_bound Bp f hf_lt with ⟨i, j, hij, hjBp, heq_f⟩
  let h := j - i
  have hh1 : 1 ≤ h := by omega
  have hhBp : h ≤ Bp := by omega
  have hha_ne0 : (h * a) % u ≠ 0 := by
    intro h0
    have hdvd : u ∣ h * a := Nat.dvd_of_mod_eq_zero h0
    rw [Nat.mul_comm] at hdvd
    have hdu : u ∣ h := dvd_of_dvd_mul_left_t (by rw [Nat.gcd_comm]; exact ha_cop) hdvd
    have := Nat.le_of_dvd hh1 hdu
    omega
  have hdiff_close : Bp * ((h * a) % u) < u ∨ Bp * (u - (h * a) % u) < u := by
    let ri := (i * a) % u
    let rj := (j * a) % u
    have hri_lt : ri < u := Nat.mod_lt _ (by omega)
    have hrj_lt : rj < u := Nat.mod_lt _ (by omega)
    have hdiv_i := Nat.div_add_mod (Bp * ri) u
    have hdiv_j := Nat.div_add_mod (Bp * rj) u
    have hmod_i : (Bp * ri) % u < u := Nat.mod_lt _ (by omega)
    have hmod_j : (Bp * rj) % u < u := Nat.mod_lt _ (by omega)
    have hBp_diff_le : (Bp * ri ≤ Bp * rj ∧ Bp * rj - Bp * ri < u) ∨
        (Bp * rj ≤ Bp * ri ∧ Bp * ri - Bp * rj < u) := by
      have hq_eq : Bp * ri / u = Bp * rj / u := heq_f
      rw [hq_eq] at hdiv_i
      by_cases hle : (Bp * ri) % u ≤ (Bp * rj) % u
      · left; omega
      · right; omega
    have hha_eq : (h * a + i * a) % u = (j * a) % u := by
      rw [← Nat.add_mul, show h + i = j by omega]
    rcases hBp_diff_le with ⟨hle, hdiff⟩ | ⟨hle, hdiff⟩
    · have hri_le_rj : ri ≤ rj := Nat.le_of_mul_le_mul_left hle (by omega)
      have hha_val : (h * a) % u = rj - ri := by
        have h1 : ((h * a) % u + ri) % u = rj := by rw [← Nat.add_mod, hha_eq]
        have hlt_ha : (h * a) % u < u := Nat.mod_lt _ (by omega)
        by_cases hsum : (h * a) % u + ri < u
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have hsub_lt : (h * a) % u + ri - u < u := by omega
          have hsub_eq : (h * a) % u + ri = ((h * a) % u + ri - u) + 1 * u := by omega
          rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt] at h1; omega
      left; rw [hha_val, Nat.mul_sub]; exact hdiff
    · have hrj_le_ri : rj ≤ ri := Nat.le_of_mul_le_mul_left hle (by omega)
      have hha_val : u - (h * a) % u = ri - rj := by
        have h1 : ((h * a) % u + ri) % u = rj := by rw [← Nat.add_mod, hha_eq]
        have hlt_ha : (h * a) % u < u := Nat.mod_lt _ (by omega)
        have hpos_ha : 1 ≤ (h * a) % u := Nat.pos_of_ne_zero hha_ne0
        by_cases hsum : (h * a) % u + ri < u
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have hsub_lt : (h * a) % u + ri - u < u := by omega
          have hsub_eq : (h * a) % u + ri = ((h * a) % u + ri - u) + 1 * u := by omega
          rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt] at h1; omega
      right; rw [hha_val, Nat.mul_sub]; exact hdiff
  rcases factor_two_primes hq1_3 hq2_3 h hh1 with
    ⟨v1, v2, h0, hh_eq, hh0_q1, hh0_q2, hh01, hh0_le, hM0_le⟩
  have hst_h0 : IsStabilizer u h0 := hst_of_leB h0 hh01 (by omega) hh0_q1 hh0_q2
  let x := (h0 * a) % u
  have hx_lt : x < u := Nat.mod_lt _ (by omega)
  have hM0_x_mod : (q1 ^ v1 * q2 ^ v2 * x) % u = (h * a) % u := by
    change (q1 ^ v1 * q2 ^ v2 * ((h0 * a) % u)) % u = (h * a) % u
    rw [mmod_r_t, ← Nat.mul_assoc, ← hh_eq]
  have h_mk_cop : ∀ {v1' v2' c1 : Nat},
      (v1' = 0 ∨ c1 % q1 ≠ 0) → (v2' = 0 ∨ c1 % q2 ≠ 0) →
      Nat.gcd c1 (q1 ^ v1' * q2 ^ v2') = 1 := by
    intro v1' v2' c1 hc1 hc2
    by_cases hc0 : c1 = 0
    · subst hc0
      have hv1_0 : v1' = 0 := by rcases hc1 with rfl | hne; rfl; simp at hne
      have hv2_0 : v2' = 0 := by rcases hc2 with rfl | hne; rfl; simp at hne
      subst hv1_0; subst hv2_0; simp
    · have hc_pos : 1 ≤ c1 := Nat.pos_of_ne_zero hc0
      have hp1 : Nat.gcd (q1 ^ v1') c1 = 1 := by
        rcases hc1 with rfl | hne
        · simp
        · exact gcd_prime_pow_eq_one_t hq1 hne v1'
      have hp2 : Nat.gcd (q2 ^ v2') c1 = 1 := by
        rcases hc2 with rfl | hne
        · simp
        · exact gcd_prime_pow_eq_one_t hq2 hne v2'
      rw [Nat.gcd_comm]
      exact gcd_mul_eq_one hc_pos hp1 hp2
  have h_M_ge3 : ∀ {v1' v2' : Nat}, 1 < q1 ^ v1' * q2 ^ v2' → 3 ≤ q1 ^ v1' * q2 ^ v2' := by
    intro v1' v2' hgt
    by_cases hv1_0 : v1' = 0
    · subst hv1_0
      have hv2_pos : 1 ≤ v2' := by
        by_cases hv2_0 : v2' = 0
        · subst hv2_0; simp at hgt
        · omega
      have : q2 ^ 1 ≤ q2 ^ v2' := Nat.pow_le_pow_right (by omega) hv2_pos
      simp at this ⊢; omega
    · have hv1_pos : 1 ≤ v1' := by omega
      have h1p : q1 ^ 1 ≤ q1 ^ v1' := Nat.pow_le_pow_right (by omega) hv1_pos
      have h2p : 1 ≤ q2 ^ v2' := Nat.one_le_pow v2' q2 (by omega)
      have : q1 * 1 ≤ q1 ^ v1' * q2 ^ v2' := Nat.mul_le_mul (by simpa using h1p) h2p
      omega
  have h_two_cop : ∀ {v1' v2' : Nat}, Nat.gcd 2 (q1 ^ v1' * q2 ^ v2') = 1 := by
    intro v1' v2'
    have h2q1 : 2 % q1 ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2q2 : 2 % q2 ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [Nat.gcd_comm]
    exact gcd_mul_eq_one (by omega) (gcd_prime_pow_eq_one_t hq1 h2q1 v1')
      (gcd_prime_pow_eq_one_t hq2 h2q2 v2')
  rcases hdiff_close with hpos_case | hneg_case
  · -- POSITIVE SIGN BRANCH
    let d := (h * a) % u
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hha_ne0
    have heq_pos : q1 ^ v1 * (q2 ^ v2 * x) = (q1 ^ v1 * q2 ^ v2 * x / u) * u + d := by
      have hdiv := Nat.div_add_mod (q1 ^ v1 * q2 ^ v2 * x) u
      rw [hM0_x_mod, Nat.mul_comm u] at hdiv
      rw [← Nat.mul_assoc]; exact hdiv.symm
    rcases strip_q_pos_t hq1_3 v1 (q1 ^ v1 * q2 ^ v2 * x / u) d heq_pos hd1 hpos_case with
      ⟨v1', c_mid, d_mid, hv1'_le, _, heq_mid, hd_mid1, hBd_mid, hv1'_or⟩
    have heq_mid2 : q2 ^ v2 * (q1 ^ v1' * x) = c_mid * u + d_mid := by
      have : q2 ^ v2 * (q1 ^ v1' * x) = q1 ^ v1' * (q2 ^ v2 * x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (q2 ^ v2) (q1 ^ v1'), Nat.mul_assoc]
      rw [this]; exact heq_mid
    rcases strip_q_pos_t hq2_3 v2 c_mid d_mid heq_mid2 hd_mid1 hBd_mid with
      ⟨v2', c1, d1, hv2'_le, hc1_dvd, heq1', hd1_pos, hBpd1, hv2'_or⟩
    let M := q1 ^ v1' * q2 ^ v2'
    have heq1 : M * x = c1 * u + d1 := by
      have : M * x = q2 ^ v2' * (q1 ^ v1' * x) := by
        change (q1 ^ v1' * q2 ^ v2') * x = q2 ^ v2' * (q1 ^ v1' * x)
        rw [Nat.mul_comm (q1 ^ v1') (q2 ^ v2'), Nat.mul_assoc]
      rw [this]; exact heq1'
    have hv1'_or' : v1' = 0 ∨ c1 % q1 ≠ 0 := by
      rcases hv1'_or with rfl | hne
      · exact Or.inl rfl
      · right; intro h0'
        exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0') hc1_dvd))
    have hM_le_Bp : M ≤ Bp := by
      have h1 : q1 ^ v1' ≤ q1 ^ v1 := Nat.pow_le_pow_right (by omega) hv1'_le
      have h2 : q2 ^ v2' ≤ q2 ^ v2 := Nat.pow_le_pow_right (by omega) hv2'_le
      have h3 : q1 ^ v1' * q2 ^ v2' ≤ q1 ^ v1 * q2 ^ v2 := Nat.mul_le_mul h1 h2
      omega
    by_cases hM1 : M = 1
    · have hx_le : c1 * u + d1 = x := by rw [← heq1, hM1, Nat.one_mul]
      have hc1_0 : c1 = 0 := by
        by_cases hc0 : c1 = 0
        · exact hc0
        · have : 1 * u ≤ c1 * u := Nat.mul_le_mul_right u (Nat.pos_of_ne_zero hc0); omega
      have hx_eq_d1 : x = d1 := by rw [hc1_0, Nat.zero_mul, Nat.zero_add] at hx_le; exact hx_le.symm
      refine ⟨h0, hst_h0, ?_⟩
      change (B + 1) * x ≤ 10 * u
      rw [hx_eq_d1]
      have h1 : (B + 1) * d1 ≤ (2 * Bp + 2) * d1 := Nat.mul_le_mul_right d1 hB1_le
      have h2 : (2 * Bp + 2) * d1 = 2 * (Bp * d1) + 2 * d1 := by rw [Nat.add_mul, Nat.mul_assoc]
      have h4d : 4 * d1 ≤ Bp * d1 := Nat.mul_le_mul_right d1 hBp4
      omega
    · have hM_gt1 : 1 < M := by
        have hM_pos : 1 ≤ M :=
          Nat.mul_pos (Nat.one_le_pow v1' q1 (by omega)) (Nat.one_le_pow v2' q2 (by omega))
        omega
      have hM_ge3 : 3 ≤ M := h_M_ge3 hM_gt1
      have hc1_cop : Nat.gcd c1 M = 1 := h_mk_cop hv1'_or' hv2'_or
      by_cases hM_big : Bp + 1 ≤ 2 * M
      · rcases mod_inv_coprime (by omega : 2 ≤ M) hc1_cop with ⟨h1, hh1_pos, hh1_lt, hh1_cop, hh1c⟩
        rcases pick_coprime_add_t hq1 hq1_3 hq2 hq2_3 hq_ne hM_gt1 hh1_cop with
          ⟨h1q1, h1q2⟩ | ⟨haq1, haq2⟩
        · exact solve_pos_large_step hu15 hBp4 hB1_le hM_ge3 hM_le_Bp hM_big hst_h0 rfl heq1 hBpd1
            (by omega) hh1c (hst_of_leB h1 hh1_pos (by omega) h1q1 h1q2)
        · have hhv_c1 : ((h1 + M) * c1) % M = 1 := by
            rw [Nat.add_mul, Nat.mul_comm M c1, Nat.add_mul_mod_self_right, hh1c]
          exact solve_pos_large_step hu15 hBp4 hB1_le hM_ge3 hM_le_Bp hM_big hst_h0 rfl heq1 hBpd1
            (by omega) hhv_c1 (hst_of_leB (h1 + M) (by omega) (by omega) haq1 haq2)
      · have h2M_le_Bp : 2 * M ≤ Bp := by omega
        rcases dyadic_stretch_t (u := u) (Bp := Bp) (by omega) (u - Bp * d1) d1 rfl hd1_pos hBpd1 with
          ⟨m, hBpD_lt0, hu_le_2BpD0⟩
        let D := 2 ^ m * d1
        have hBpD_lt : Bp * D < u := hBpD_lt0
        have hu_le_2BpD : u ≤ 2 * Bp * D := hu_le_2BpD0
        have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
        let x' := (2 ^ m * x) % u
        have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_t (by omega) hst2 m
        let c' := 2 ^ m * c1 - M * ((2 ^ m * x) / u)
        have hM2mx : M * (2 ^ m * x) = (2 ^ m * c1) * u + D := by
          have h' := congrArg (2 ^ m * ·) heq1
          rw [Nat.mul_add] at h'
          have hL : 2 ^ m * (M * x) = M * (2 ^ m * x) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc]
          have hR : 2 ^ m * (c1 * u) = (2 ^ m * c1) * u := (Nat.mul_assoc _ _ _).symm
          rw [hL, hR] at h'; exact h'
        have hmul_div : M * (2 ^ m * x / u) * u + M * x' = M * (2 ^ m * x) := by
          have hdiv := Nat.div_add_mod (2 ^ m * x) u
          calc M * (2 ^ m * x / u) * u + M * x'
              = M * ((2 ^ m * x / u) * u) + M * x' := by rw [Nat.mul_assoc]
            _ = M * (u * (2 ^ m * x / u) + x') := by rw [Nat.mul_comm (2 ^ m * x / u) u, ← Nat.mul_add]
            _ = M * (2 ^ m * x) := by rw [hdiv]
        have hM_div_le : M * (2 ^ m * x / u) ≤ 2 ^ m * c1 := by
          by_cases hgt : 2 ^ m * c1 < M * (2 ^ m * x / u)
          · have hle1 : (2 ^ m * c1 + 1) * u ≤ M * (2 ^ m * x / u) * u :=
              Nat.mul_le_mul_right u (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hle1
            have hD_lt : D < u := by
              have : 1 * D ≤ Bp * D := Nat.mul_le_mul_right D (by omega); omega
            omega
          · omega
        have hMx'_eq : M * x' = c' * u + D := by
          have hM_div_le_u : M * (2 ^ m * x / u) * u ≤ (2 ^ m * c1) * u :=
            Nat.mul_le_mul_right u hM_div_le
          show M * x' = (2 ^ m * c1 - M * (2 ^ m * x / u)) * u + D
          rw [Nat.sub_mul]; omega
        have h2m_cop : Nat.gcd (2 ^ m) M = 1 :=
          gcd_pow_eq_one_of_gcd_eq_one (by omega) h_two_cop m
        have hc'_cop : Nat.gcd c' M = 1 := by
          have h2mc1 : Nat.gcd (2 ^ m * c1) M = 1 := gcd_mul_eq_one (by omega) h2m_cop hc1_cop
          have hadd : c' + M * ((2 ^ m * x) / u) = 2 ^ m * c1 := by omega
          have hg1 : Nat.gcd c' M ∣ 2 ^ m * c1 :=
            hadd ▸ Nat.dvd_add (Nat.gcd_dvd_left c' M) (Nat.dvd_trans (Nat.gcd_dvd_right c' M) (Nat.dvd_mul_right M _))
          have hg2 : Nat.gcd c' M ∣ Nat.gcd (2 ^ m * c1) M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right c' M)
          rw [h2mc1] at hg2
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun h0 => by
            have := Nat.gcd_eq_zero_iff.mp h0; omega))
        have h2c'_cop : Nat.gcd (2 * c') M = 1 := gcd_mul_eq_one (by omega) h_two_cop hc'_cop
        rcases mod_inv_coprime (by omega : 2 ≤ M) h2c'_cop with ⟨inv2c, hinv_pos, hinv_lt, _, hinv_mod⟩
        let target := M - inv2c
        have htarget_pos : 1 ≤ target := by omega
        have htarget_lt : target < M := by omega
        have htarget_mod : (target * (2 * c')) % M = M - 1 := by
          have hsum : (target * (2 * c') + inv2c * (2 * c')) % M = 0 := by
            rw [← Nat.add_mul, show target + inv2c = M by omega, Nat.mul_mod_right]
          have h1 : ((target * (2 * c')) % M + (inv2c * (2 * c')) % M) % M = 0 := by
            rw [← Nat.add_mod]; exact hsum
          rw [hinv_mod] at h1
          have hlt : (target * (2 * c')) % M < M := Nat.mod_lt _ (by omega)
          by_cases hltM : (target * (2 * c')) % M + 1 < M
          · rw [Nat.mod_eq_of_lt hltM] at h1; omega
          · omega
        let kmin := u / (2 * D) + 1
        have hkmin_hi : u < 2 * kmin * D := by
          have hdiv := Nat.div_add_mod u (2 * D)
          have hmod := Nat.mod_lt u (by omega : 0 < 2 * D)
          have hrew : 2 * kmin * D = (2 * D) * (u / (2 * D)) + 2 * D := by
            calc 2 * (u / (2 * D) + 1) * D = (2 * (u / (2 * D)) + 2) * D := by rw [Nat.mul_add, Nat.mul_one]
              _ = 2 * (u / (2 * D)) * D + 2 * D := Nat.add_mul _ _ _
              _ = (2 * D) * (u / (2 * D)) + 2 * D := by rw [mul_reassoc_mid_t 2 (u / (2 * D)) D]
          rw [hrew]; omega
        have hkmin1 : 1 ≤ kmin := Nat.succ_le_succ (Nat.zero_le _)
        have hkmin_lo : 2 * (kmin - 1) * D ≤ u := by
          have h1 := Nat.div_mul_le_self u (2 * D)
          have hrew : 2 * (kmin - 1) * D = (u / (2 * D)) * (2 * D) := by
            have : kmin - 1 = u / (2 * D) := Nat.add_sub_cancel (u / (2 * D)) 1
            rw [this, mul_reassoc_mid_t 2 (u / (2 * D)) D, Nat.mul_comm (2 * D)]
          rw [hrew]; exact h1
        have hkmin_le : kmin ≤ Bp + 1 := by
          have h1 : u / (2 * D) ≤ Bp := by
            by_cases hgt : Bp < u / (2 * D)
            · have hle : (2 * D) * (Bp + 1) ≤ (2 * D) * (u / (2 * D)) := Nat.mul_le_mul_left (2 * D) (by omega)
              have hdiv := Nat.div_mul_le_self u (2 * D)
              rw [Nat.mul_comm (u / (2 * D))] at hdiv
              have hrew : (2 * D) * (Bp + 1) = 2 * Bp * D + 2 * D := by
                rw [Nat.mul_add, Nat.mul_one, mul_reassoc_mid_t 2 D Bp]
              omega
            · omega
          omega
        let diff := (target + M - kmin % M) % M
        let k0 := kmin + diff
        have hdiff_lt : diff < M := Nat.mod_lt _ (by omega)
        have hk0_mod_M : k0 % M = target := by
          have hdiv := Nat.div_add_mod kmin M
          have hkm_lt : kmin % M < M := Nat.mod_lt _ (by omega)
          by_cases hle_km : kmin % M ≤ target
          · have hdiff_eq : diff = target - kmin % M := by
              have hlt : target - kmin % M < M := by omega
              have heq : target + M - kmin % M = (target - kmin % M) + 1 * M := by omega
              change (target + M - kmin % M) % M = target - kmin % M
              rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
            have hk_eq : k0 = target + (kmin / M) * M := by rw [Nat.mul_comm (kmin / M) M]; omega
            rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_lt]
          · have hdiff_eq : diff = target + M - kmin % M := Nat.mod_eq_of_lt (by omega)
            have hk_eq : k0 = target + (kmin / M + 1) * M := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (kmin / M) M]; omega
            rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_lt]
        have hk0_cop : Nat.gcd k0 M = 1 := by
          have ht_cop : Nat.gcd target M = 1 := by
            have h1 : Nat.gcd (target * (2 * c')) M = 1 := by
              have hdiv := Nat.div_add_mod (target * (2 * c')) M
              rw [htarget_mod] at hdiv
              have hsub : M * (target * (2 * c') / M + 1) - target * (2 * c') = 1 := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              have hgd : Nat.gcd (target * (2 * c')) M ∣ 1 :=
                hsub ▸ Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right M _))
                  (Nat.gcd_dvd_left _ _)
              exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hgd) (Nat.pos_of_ne_zero (fun h0 => by
                have := Nat.gcd_eq_zero_iff.mp h0; omega))
            have hgd : Nat.gcd target M ∣ Nat.gcd (target * (2 * c')) M :=
              Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left target M) (Nat.dvd_mul_right target _))
                (Nat.gcd_dvd_right target M)
            rw [h1] at hgd
            exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hgd) (Nat.pos_of_ne_zero (fun h0 => by
              have := Nat.gcd_eq_zero_iff.mp h0; omega))
          have hdiv := Nat.div_add_mod k0 M
          rw [hk0_mod_M] at hdiv
          have hsub : k0 - M * (k0 / M) = target := by omega
          have hg1 : Nat.gcd k0 M ∣ target :=
            hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_left k0 M) (Nat.dvd_trans (Nat.gcd_dvd_right k0 M) (Nat.dvd_mul_right M _))
          have hg2 : Nat.gcd k0 M ∣ Nat.gcd target M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right k0 M)
          rw [ht_cop] at hg2
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun h0 => by
            have := Nat.gcd_eq_zero_iff.mp h0; omega))
        rcases pick_coprime_add_t hq1 hq1_3 hq2 hq2_3 hq_ne hM_gt1 hk0_cop with
          ⟨hkq1, hkq2⟩ | ⟨haq1, haq2⟩
        · have h2kc' : ((2 * k0) * c') % M = M - 1 := by
            rw [Nat.mul_comm 2 k0, Nat.mul_assoc, ← mmod_l_t, hk0_mod_M, htarget_mod]
          exact solve_pos_small_step hu15 hBp4 hB1_le hM_ge3 hst2 hst_h0 rfl hst_2m rfl
            hBpD_lt hMx'_eq hkmin_hi hkmin_lo (by omega) (by omega) h2kc'
            (hst_of_leB k0 (by omega) (by omega) hkq1 hkq2)
        · have h2kc' : ((2 * (k0 + M)) * c') % M = M - 1 := by
            rw [Nat.mul_comm 2 (k0 + M), Nat.mul_assoc, ← mmod_l_t, Nat.add_mod_right, hk0_mod_M, htarget_mod]
          exact solve_pos_small_step hu15 hBp4 hB1_le hM_ge3 hst2 hst_h0 rfl hst_2m rfl
            hBpD_lt hMx'_eq hkmin_hi hkmin_lo (by omega) (by omega) h2kc'
            (hst_of_leB (k0 + M) (by omega) (by omega) haq1 haq2)
  · -- NEGATIVE SIGN BRANCH
    let d := u - (h * a) % u
    have hd1 : 1 ≤ d := by
      have : (h * a) % u < u := Nat.mod_lt _ (by omega); omega
    have heq_neg : q1 ^ v1 * (q2 ^ v2 * x) + d = (q1 ^ v1 * q2 ^ v2 * x / u + 1) * u := by
      have hdiv := Nat.div_add_mod (q1 ^ v1 * q2 ^ v2 * x) u
      have hlt : (h * a) % u < u := Nat.mod_lt _ (by omega)
      rw [hM0_x_mod, Nat.mul_comm u] at hdiv
      rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]; omega
    rcases strip_q_neg_t hq1_3 v1 (q1 ^ v1 * q2 ^ v2 * x / u + 1) d heq_neg hd1 hneg_case with
      ⟨v1', c_mid, d_mid, hv1'_le, _, heq_mid, hd_mid1, hBd_mid, hv1'_or⟩
    have heq_mid2 : q2 ^ v2 * (q1 ^ v1' * x) + d_mid = c_mid * u := by
      have : q2 ^ v2 * (q1 ^ v1' * x) = q1 ^ v1' * (q2 ^ v2 * x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (q2 ^ v2) (q1 ^ v1'), Nat.mul_assoc]
      rw [this]; exact heq_mid
    rcases strip_q_neg_t hq2_3 v2 c_mid d_mid heq_mid2 hd_mid1 hBd_mid with
      ⟨v2', c1, d1, hv2'_le, hc1_dvd, heq1', hd1_pos, hBpd1, hv2'_or⟩
    let M := q1 ^ v1' * q2 ^ v2'
    have heq1 : M * x + d1 = c1 * u := by
      have : M * x = q2 ^ v2' * (q1 ^ v1' * x) := by
        change (q1 ^ v1' * q2 ^ v2') * x = q2 ^ v2' * (q1 ^ v1' * x)
        rw [Nat.mul_comm (q1 ^ v1') (q2 ^ v2'), Nat.mul_assoc]
      rw [this]; exact heq1'
    have hv1'_or' : v1' = 0 ∨ c1 % q1 ≠ 0 := by
      rcases hv1'_or with rfl | hne
      · exact Or.inl rfl
      · right; intro h0'
        exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0') hc1_dvd))
    have hM_le_Bp : M ≤ Bp := by
      have h1 : q1 ^ v1' ≤ q1 ^ v1 := Nat.pow_le_pow_right (by omega) hv1'_le
      have h2 : q2 ^ v2' ≤ q2 ^ v2 := Nat.pow_le_pow_right (by omega) hv2'_le
      have h3 : q1 ^ v1' * q2 ^ v2' ≤ q1 ^ v1 * q2 ^ v2 := Nat.mul_le_mul h1 h2
      omega
    by_cases hM1 : M = 1
    · have hx_neg : x + d1 = c1 * u := by rw [hM1, Nat.one_mul] at heq1; exact heq1
      exact solve_neg_M1 hu15 hq1_3 hq2_3 hq_ne hBp4 h2Bp_le_B hB1_le ha_cop hst_of_leB hst2
        hst_h0 rfl hx_neg hd1_pos hBpd1
    · have hM_gt1 : 1 < M := by
        have hM_pos : 1 ≤ M :=
          Nat.mul_pos (Nat.one_le_pow v1' q1 (by omega)) (Nat.one_le_pow v2' q2 (by omega))
        omega
      have hM_ge3 : 3 ≤ M := h_M_ge3 hM_gt1
      have hc1_cop : Nat.gcd c1 M = 1 := h_mk_cop hv1'_or' hv2'_or
      by_cases hM_big : Bp < 4 * M
      · rcases mod_inv_coprime (by omega : 2 ≤ M) hc1_cop with ⟨h1, hh1_pos, hh1_lt, hh1_cop, hh1c⟩
        rcases pick_coprime_add_t hq1 hq1_3 hq2 hq2_3 hq_ne hM_gt1 hh1_cop with
          ⟨h1q1, h1q2⟩ | ⟨haq1, haq2⟩
        · exact solve_neg_large_step hu15 hq1_3 hq2_3 hq_ne hBp4 h2Bp_le_B hB1_le ha_cop hst_of_leB
            hst2 hM_ge3 hM_le_Bp hM_big hst_h0 rfl heq1 hd1_pos hBpd1 (by omega) hh1c
            (hst_of_leB h1 hh1_pos (by omega) h1q1 h1q2)
        · have hhv_c1 : ((h1 + M) * c1) % M = 1 := by
            rw [Nat.add_mul, Nat.mul_comm M c1, Nat.add_mul_mod_self_right, hh1c]
          exact solve_neg_large_step hu15 hq1_3 hq2_3 hq_ne hBp4 h2Bp_le_B hB1_le ha_cop hst_of_leB
            hst2 hM_ge3 hM_le_Bp hM_big hst_h0 rfl heq1 hd1_pos hBpd1 (by omega) hhv_c1
            (hst_of_leB (h1 + M) (by omega) (by omega) haq1 haq2)
      · have h4M_le_Bp : 4 * M ≤ Bp := by omega
        rcases dyadic_stretch_t (u := u) (Bp := Bp) (by omega) (u - Bp * d1) d1 rfl hd1_pos hBpd1 with
          ⟨m, hBpD_lt0, hu_le_2BpD0⟩
        let D := 2 ^ m * d1
        have hBpD_lt : Bp * D < u := hBpD_lt0
        have hu_le_2BpD : u ≤ 2 * Bp * D := hu_le_2BpD0
        have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
        let x' := (2 ^ m * x) % u
        have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_t (by omega) hst2 m
        let c' := 2 ^ m * c1 - M * ((2 ^ m * x) / u)
        have hM2mx : M * (2 ^ m * x) + D = (2 ^ m * c1) * u := by
          have h' := congrArg (2 ^ m * ·) heq1
          rw [Nat.mul_add] at h'
          have hL : 2 ^ m * (M * x) = M * (2 ^ m * x) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc]
          have hR : 2 ^ m * (c1 * u) = (2 ^ m * c1) * u := (Nat.mul_assoc _ _ _).symm
          rw [hL, hR] at h'; exact h'
        have hmul_div : M * (2 ^ m * x / u) * u + M * x' = M * (2 ^ m * x) := by
          have hdiv := Nat.div_add_mod (2 ^ m * x) u
          calc M * (2 ^ m * x / u) * u + M * x'
              = M * ((2 ^ m * x / u) * u) + M * x' := by rw [Nat.mul_assoc]
            _ = M * (u * (2 ^ m * x / u) + x') := by rw [Nat.mul_comm (2 ^ m * x / u) u, ← Nat.mul_add]
            _ = M * (2 ^ m * x) := by rw [hdiv]
        have hM_div_le : M * (2 ^ m * x / u) ≤ 2 ^ m * c1 := by
          by_cases hgt : 2 ^ m * c1 < M * (2 ^ m * x / u)
          · have : (2 ^ m * c1 + 1) * u ≤ M * (2 ^ m * x / u) * u := Nat.mul_le_mul_right u (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · omega
        have hMx'_neg : M * x' + D = c' * u := by
          show M * x' + D = (2 ^ m * c1 - M * (2 ^ m * x / u)) * u
          rw [Nat.sub_mul]; omega
        have h2m_cop : Nat.gcd (2 ^ m) M = 1 :=
          gcd_pow_eq_one_of_gcd_eq_one (by omega) h_two_cop m
        have hc'_cop : Nat.gcd c' M = 1 := by
          have h2mc1 : Nat.gcd (2 ^ m * c1) M = 1 := gcd_mul_eq_one (by omega) h2m_cop hc1_cop
          have hadd : c' + M * ((2 ^ m * x) / u) = 2 ^ m * c1 := by omega
          have hg1 : Nat.gcd c' M ∣ 2 ^ m * c1 :=
            hadd ▸ Nat.dvd_add (Nat.gcd_dvd_left c' M) (Nat.dvd_trans (Nat.gcd_dvd_right c' M) (Nat.dvd_mul_right M _))
          have hg2 : Nat.gcd c' M ∣ Nat.gcd (2 ^ m * c1) M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right c' M)
          rw [h2mc1] at hg2
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun h0 => by
            have := Nat.gcd_eq_zero_iff.mp h0; omega))
        have h2c'_cop : Nat.gcd (2 * c') M = 1 := gcd_mul_eq_one (by omega) h_two_cop hc'_cop
        rcases mod_inv_coprime (by omega : 2 ≤ M) h2c'_cop with ⟨target, htarget_pos, htarget_lt, htarget_cop, htarget_mod⟩
        let kmax := u / (2 * D)
        have hkmax_lo : 2 * kmax * D ≤ u := by
          have h1 := Nat.div_mul_le_self u (2 * D)
          rw [mul_reassoc_mid_t 2 kmax D, Nat.mul_comm (2 * D) kmax]; exact h1
        have hkmax_hi : u < 2 * (kmax + 1) * D := by
          have hdiv : (2 * D) * kmax + u % (2 * D) = u := Nat.div_add_mod u (2 * D)
          have hmod := Nat.mod_lt u (by omega : 0 < 2 * D)
          have hrew : 2 * (kmax + 1) * D = (2 * D) * kmax + 2 * D := by
            calc 2 * (kmax + 1) * D = (2 * kmax + 2) * D := by rw [Nat.mul_add, Nat.mul_one]
              _ = 2 * kmax * D + 2 * D := Nat.add_mul _ _ _
              _ = (2 * D) * kmax + 2 * D := by rw [mul_reassoc_mid_t 2 kmax D]
          rw [hrew]; omega
        have hkmax_ge_2M : 2 * M ≤ kmax := by
          have h1 : (2 * D) * (2 * M) ≤ u := by
            have h4MD : 4 * M * D ≤ Bp * D := Nat.mul_le_mul_right D h4M_le_Bp
            have hrew : (2 * D) * (2 * M) = 4 * M * D := by
              calc (2 * D) * (2 * M) = 2 * (D * (2 * M)) := Nat.mul_assoc 2 D (2 * M)
                _ = 2 * ((2 * M) * D) := by rw [Nat.mul_comm D (2 * M)]
                _ = (2 * (2 * M)) * D := (Nat.mul_assoc _ _ _).symm
                _ = 4 * M * D := by rw [← Nat.mul_assoc 2 2 M]
            omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h1)
        have hkmax_le_Bp : kmax ≤ Bp := by
          by_cases hgt : Bp < kmax
          · have : 2 * (Bp + 1) * D ≤ 2 * kmax * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at this; omega
          · omega
        let diff := (kmax % M + M - target) % M
        let k0 := kmax - diff
        have hdiff_lt : diff < M := Nat.mod_lt _ (by omega)
        have hk0_mod_M : k0 % M = target := by
          have hdiv := Nat.div_add_mod kmax M
          have hkm_lt : kmax % M < M := Nat.mod_lt _ (by omega)
          by_cases hge : target ≤ kmax % M
          · have hdiff_eq : diff = kmax % M - target := by
              have hlt : kmax % M - target < M := by omega
              have heq : kmax % M + M - target = (kmax % M - target) + 1 * M := by omega
              change (kmax % M + M - target) % M = kmax % M - target
              rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
            have hk_eq : k0 = target + (kmax / M) * M := by rw [Nat.mul_comm (kmax / M) M]; omega
            rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_lt]
          · have hdiff_eq : diff = kmax % M + M - target := Nat.mod_eq_of_lt (by omega)
            have hkmax_div_pos : 1 ≤ kmax / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            have hk_eq : k0 = target + (kmax / M - 1) * M := by
              have : (kmax / M - 1) * M + M = (kmax / M) * M := by
                calc (kmax / M - 1) * M + M = (kmax / M - 1) * M + 1 * M := by rw [Nat.one_mul]
                  _ = ((kmax / M - 1) + 1) * M := (Nat.add_mul _ _ _).symm
                  _ = (kmax / M) * M := by rw [Nat.sub_add_cancel hkmax_div_pos]
              rw [Nat.mul_comm (kmax / M) M] at this; omega
            rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_lt]
        have hk0_cop : Nat.gcd k0 M = 1 := by
          have hdiv := Nat.div_add_mod k0 M
          rw [hk0_mod_M] at hdiv
          have hsub : k0 - M * (k0 / M) = target := by omega
          have hg1 : Nat.gcd k0 M ∣ target :=
            hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_left k0 M) (Nat.dvd_trans (Nat.gcd_dvd_right k0 M) (Nat.dvd_mul_right M _))
          have hg2 : Nat.gcd k0 M ∣ Nat.gcd target M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right k0 M)
          rw [htarget_cop] at hg2
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun h0 => by
            have := Nat.gcd_eq_zero_iff.mp h0; omega))
        rcases pick_coprime_sub_t hq1 hq1_3 hq2 hq2_3 hq_ne hM_gt1 (by omega : M < k0) hk0_cop with
          ⟨hkq1, hkq2⟩ | ⟨hsq1, hsq2⟩
        · have h2kc' : ((2 * k0) * c') % M = 1 := by
            rw [Nat.mul_comm 2 k0, Nat.mul_assoc, ← mmod_l_t, hk0_mod_M, htarget_mod]
          exact solve_neg_small_step hu15 hBp4 hB1_le hM_ge3 hst2 hst_h0 rfl hst_2m rfl
            hBpD_lt hMx'_neg hkmax_lo hkmax_hi hkmax_ge_2M (by omega) (by omega) h2kc'
            (hst_of_leB k0 (by omega) (by omega) hkq1 hkq2)
        · have hksub_mod : (k0 - M) % M = target := by
            have heq : (k0 - M) + M = k0 := by omega
            have h1 : ((k0 - M) + M) % M = target := by rw [heq, hk0_mod_M]
            rw [Nat.add_mod_right] at h1; exact h1
          have h2kc' : ((2 * (k0 - M)) * c') % M = 1 := by
            rw [Nat.mul_comm 2 (k0 - M), Nat.mul_assoc, ← mmod_l_t, hksub_mod, htarget_mod]
          exact solve_neg_small_step hu15 hBp4 hB1_le hM_ge3 hst2 hst_h0 rfl hst_2m rfl
            hBpD_lt hMx'_neg hkmax_lo hkmax_hi hkmax_ge_2M (by omega) (by omega) h2kc'
            (hst_of_leB (k0 - M) (by omega) (by omega) hsq1 hsq2)

end OeisA380328
