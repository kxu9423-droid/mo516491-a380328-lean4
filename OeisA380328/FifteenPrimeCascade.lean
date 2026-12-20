import OeisA380328.TwoPrimeCascade

namespace OeisA380328

/-!
# FifteenPrimeCascade.lean — Zero-Cycle Two-Prime `4 * u` / `(27/8) * u` Stabilizer Cascade & Unconditional Resolution of `u = 15 * p`

This module upgrades the two-prime stabilizer cascade from `10 * u` to the sharp `4 * u` (and `(27/8) * u`)
threshold using a zero-cycle, zero-gap `w⁻¹ * k` Nuclear Lemma, and resolves the first infinite `ω(u) = 3`
family `u = 15 * p` unconditionally for ALL odd primes `p ≥ 7`:

1. **`stabilizer_cascade_step_two_primes_four_u`**: For ANY distinct odd primes `q1, q2 ≥ 3` and ANY
   `36 ≤ B < u`, `(B + 1) * ((g * a) % u) ≤ 4 * u`.
2. **`stabilizer_cascade_step_fifteen_four_u`**: For `q1 = 3, q2 = 5` and ANY `13 ≤ B < u`,
   `(B + 1) * ((g * a) % u) ≤ 4 * u`.
3. **`stabilizer_cascade_step_two_primes_27_8`**: For ANY distinct odd primes `q1, q2 ≥ 3` and ANY
   `81 ≤ B < u`, `8 * (B + 1) * ((g * a) % u) ≤ 27 * u`.
4. **`inCleanClosure_full_of_fifteen_mul_prime`** & **`divisibility_of_fifteen_mul_prime`**:
   Complete unconditional resolution of MO #516491 for ALL half-periods `q' / 2 = 15 * p` (`p ≥ 7` prime).

Zero `sorry`, zero `native_decide`, zero Mathlib, strictly standard axioms.
-/

/-! ### Section 1: Arithmetic, Coprimality & Stabilizer Utilities -/

private theorem mmod_l_f (a b m : Nat) : ((a % m) * b) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mmod_r_f (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_reassoc_mid_f (a b c : Nat) : a * b * c = (a * c) * b := by
  calc a * b * c = a * (b * c) := Nat.mul_assoc a b c
    _ = a * (c * b) := by rw [Nat.mul_comm b c]
    _ = (a * c) * b := (Nat.mul_assoc a c b).symm

private theorem gcd_mod_eq_one_f {a u : Nat} (h : Nat.gcd a u = 1) :
    Nat.gcd (a % u) u = 1 := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

private theorem dvd_of_dvd_mul_left_f {a b c : Nat} (hcop : Nat.gcd a b = 1)
    (hdvd : a ∣ b * c) : a ∣ c :=
  Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd

private theorem odd_of_prime_ge3_f {q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) : q % 2 = 1 := by
  by_cases h0 : q % 2 = 0
  · have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have := hq.2 2 h2
    omega
  · omega

private theorem coprime_mul_mod_ne_zero_f {u g a : Nat} (_hu : 2 ≤ u)
    (hg : Nat.gcd g u = 1) (ha1 : 1 ≤ a) (hau : a < u) :
    (g * a) % u ≠ 0 := by
  intro h0
  have hdvd : u ∣ g * a := Nat.dvd_of_mod_eq_zero h0
  have hg_sym : Nat.gcd u g = 1 := by rw [Nat.gcd_comm]; exact hg
  have hdu : u ∣ a := dvd_of_dvd_mul_left_f hg_sym hdvd
  have hle := Nat.le_of_dvd ha1 hdu
  omega

private theorem isStabilizer_pow_f {u g : Nat} (hu : 2 ≤ u)
    (hg : IsStabilizer u g) : ∀ m, IsStabilizer u (g ^ m % u)
  | 0 => by
    rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega, Nat.gcd_one_left u, fun a ha _ _ _ => by
      rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]; exact ha⟩
  | m + 1 => by
    have ih := isStabilizer_pow_f hu hg m
    have hmul := isStabilizer_mul hu ih hg
    have heq : ((g ^ m % u) * g) % u = g ^ (m + 1) % u := by
      rw [mmod_l_f, Nat.pow_succ]
    rwa [heq] at hmul

private theorem isStabilizer_mul_mod_f {u g h : Nat} (hu : 2 ≤ u)
    (hg : IsStabilizer u g) (hh : IsStabilizer u h) :
    IsStabilizer u ((g * h) % u) :=
  isStabilizer_mul hu hg hh

private theorem isStabilizer_of_half_f {u B q1 q2 n : Nat} (hu : 2 ≤ u) (_hBu : B < u)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hst2 : IsStabilizer u 2)
    (hn_pos : 1 ≤ n) (hn_even : n % 2 = 0) (hn_le : n ≤ 2 * B)
    (hnq1 : n % q1 ≠ 0) (hnq2 : n % q2 ≠ 0) :
    IsStabilizer u (n % u) := by
  have hhalf_pos : 1 ≤ n / 2 := by omega
  have hhalf_le : n / 2 ≤ B := by omega
  have hhalf_q1 : (n / 2) % q1 ≠ 0 := by
    intro h0
    have hd : q1 ∣ n / 2 := Nat.dvd_of_mod_eq_zero h0
    have hd2 : q1 ∣ 2 * (n / 2) := Nat.dvd_trans hd (Nat.dvd_mul_left (n / 2) 2)
    have heq : 2 * (n / 2) = n := by omega
    rw [heq] at hd2
    exact hnq1 (Nat.mod_eq_zero_of_dvd hd2)
  have hhalf_q2 : (n / 2) % q2 ≠ 0 := by
    intro h0
    have hd : q2 ∣ n / 2 := Nat.dvd_of_mod_eq_zero h0
    have hd2 : q2 ∣ 2 * (n / 2) := Nat.dvd_trans hd (Nat.dvd_mul_left (n / 2) 2)
    have heq : 2 * (n / 2) = n := by omega
    rw [heq] at hd2
    exact hnq2 (Nat.mod_eq_zero_of_dvd hd2)
  have hst_half : IsStabilizer u (n / 2) := hst_of_leB (n / 2) hhalf_pos hhalf_le hhalf_q1 hhalf_q2
  have hmul := isStabilizer_mul hu hst2 hst_half
  have heq : (2 * (n / 2)) % u = n % u := by congr 1; omega
  rwa [heq] at hmul

private theorem isStabilizer_of_leB_mod_f {u B q1 q2 n : Nat} (hBu : B < u)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hn1 : 1 ≤ n) (hnB : n ≤ B) (hnq1 : n % q1 ≠ 0) (hnq2 : n % q2 ≠ 0) :
    IsStabilizer u (n % u) := by
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hst_of_leB n hn1 hnB hnq1 hnq2

private theorem factor_two_primes_f {q1 q2 : Nat} (hq1_3 : 3 ≤ q1) (hq2_3 : 3 ≤ q2) :
    ∀ h, 1 ≤ h → ∃ v1 v2 h0, h = q1 ^ v1 * q2 ^ v2 * h0 ∧
      h0 % q1 ≠ 0 ∧ h0 % q2 ≠ 0 ∧ 1 ≤ h0 ∧ h0 ≤ h ∧ q1 ^ v1 * q2 ^ v2 ≤ h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    by_cases h1 : n % q1 = 0
    · have hlt : n / q1 < n := Nat.div_lt_self (by omega) (by omega)
      have hpos : 1 ≤ n / q1 := by
        have hdiv := Nat.div_add_mod n q1
        by_cases hz : n / q1 = 0
        · rw [hz, Nat.mul_zero] at hdiv; omega
        · exact Nat.pos_of_ne_zero hz
      rcases ih (n / q1) hlt hpos with ⟨v1, v2, h0, heq, hq1_0, hq2_0, hh01, hh0le, hMle⟩
      have hn_eq : n = q1 * (n / q1) := by
        have hdiv := Nat.div_add_mod n q1
        omega
      refine ⟨v1 + 1, v2, h0, ?_, hq1_0, hq2_0, hh01, by omega, ?_⟩
      · calc n = q1 * (n / q1) := hn_eq
          _ = q1 * (q1 ^ v1 * q2 ^ v2 * h0) := by rw [heq]
          _ = q1 * q1 ^ v1 * q2 ^ v2 * h0 := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          _ = q1 ^ (v1 + 1) * q2 ^ v2 * h0 := by
              rw [Nat.pow_succ, Nat.mul_comm (q1 ^ v1) q1]
      · have h1' : q1 * (q1 ^ v1 * q2 ^ v2) ≤ q1 * (n / q1) := Nat.mul_le_mul_left q1 hMle
        have hL : q1 ^ (v1 + 1) * q2 ^ v2 = q1 * (q1 ^ v1 * q2 ^ v2) := by
          rw [Nat.pow_succ, Nat.mul_comm (q1 ^ v1) q1, Nat.mul_assoc]
        omega
    · by_cases h2 : n % q2 = 0
      · have hlt : n / q2 < n := Nat.div_lt_self (by omega) (by omega)
        have hpos : 1 ≤ n / q2 := by
          have hdiv := Nat.div_add_mod n q2
          by_cases hz : n / q2 = 0
          · rw [hz, Nat.mul_zero] at hdiv; omega
          · exact Nat.pos_of_ne_zero hz
        rcases ih (n / q2) hlt hpos with ⟨v1, v2, h0, heq, hq1_0, hq2_0, hh01, hh0le, hMle⟩
        have hn_eq : n = q2 * (n / q2) := by
          have hdiv := Nat.div_add_mod n q2
          omega
        refine ⟨v1, v2 + 1, h0, ?_, hq1_0, hq2_0, hh01, by omega, ?_⟩
        · calc n = q2 * (n / q2) := hn_eq
            _ = q2 * (q1 ^ v1 * q2 ^ v2 * h0) := by rw [heq]
            _ = q2 * (q1 ^ v1 * q2 ^ v2) * h0 := (Nat.mul_assoc _ _ _).symm
            _ = (q1 ^ v1 * (q2 * q2 ^ v2)) * h0 := by
                rw [← Nat.mul_assoc q2 (q1 ^ v1), Nat.mul_comm q2 (q1 ^ v1), Nat.mul_assoc (q1 ^ v1) q2]
            _ = q1 ^ v1 * q2 ^ (v2 + 1) * h0 := by
                rw [Nat.pow_succ, Nat.mul_comm (q2 ^ v2) q2]
        · have h1' : q2 * (q1 ^ v1 * q2 ^ v2) ≤ q2 * (n / q2) := Nat.mul_le_mul_left q2 hMle
          have hL : q1 ^ v1 * q2 ^ (v2 + 1) = q2 * (q1 ^ v1 * q2 ^ v2) := by
            rw [Nat.pow_succ, Nat.mul_comm (q2 ^ v2) q2, ← Nat.mul_assoc,
                Nat.mul_comm (q1 ^ v1) q2, Nat.mul_assoc]
          omega
      · exact ⟨0, 0, n, by simp, h1, h2, hn1, Nat.le_refl n, by simpa using hn1⟩

private theorem dyadic_stretch_f {u B : Nat} (_hu : 2 ≤ u) (hB : 1 ≤ B) :
    ∀ k d, k = u - B * d → 1 ≤ d → B * d < u →
      ∃ m, B * (2 ^ m * d) < u ∧ u ≤ 2 * B * (2 ^ m * d) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro d hk hd1 hBd
    by_cases h2 : 2 * B * d < u
    · have hBd2 : B * (2 * d) < u := by
        have : B * (2 * d) = 2 * B * d := by
          rw [← Nat.mul_assoc, Nat.mul_comm B 2]
        omega
      have hlt : u - B * (2 * d) < n := by
        have h1 : B * d < B * (2 * d) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      rcases ih (u - B * (2 * d)) hlt (2 * d) rfl (by omega) hBd2 with ⟨m, h1, h2'⟩
      refine ⟨m + 1, ?_, ?_⟩
      · have heq : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        rw [heq]; exact h1
      · have heq : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        rw [heq]; exact h2'
    · exact ⟨0, by simpa using hBd, by simpa using (show u ≤ 2 * B * d by omega)⟩

private theorem mod_inv_coprime_f {M c : Nat} (hM : 2 ≤ M) (hcop : Nat.gcd c M = 1) :
    ∃ h, 1 ≤ h ∧ h < M ∧ Nat.gcd h M = 1 ∧ (h * c) % M = 1 := by
  rcases exists_mod_inv hM hcop with ⟨h0, hh0_lt, hh0_mul⟩
  have hh0_ne0 : h0 ≠ 0 := by
    intro h0z; subst h0z; simp at hh0_mul
  have hh0_cop : Nat.gcd h0 M = 1 := by
    have hdiv := Nat.div_add_mod (h0 * c) M
    rw [hh0_mul] at hdiv
    have hg1 : Nat.gcd h0 M ∣ h0 * c := Nat.dvd_trans (Nat.gcd_dvd_left h0 M) (Nat.dvd_mul_right h0 c)
    have hg2 : Nat.gcd h0 M ∣ M * (h0 * c / M) :=
      Nat.dvd_trans (Nat.gcd_dvd_right h0 M) (Nat.dvd_mul_right M _)
    have hg3 : Nat.gcd h0 M ∣ 1 := by
      have hsub : h0 * c - M * (h0 * c / M) = 1 := by omega
      exact hsub ▸ Nat.dvd_sub hg1 hg2
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg3) (Nat.pos_of_ne_zero (fun hz => by
      have := Nat.gcd_eq_zero_iff.mp hz; omega))
  exact ⟨h0, by omega, hh0_lt, hh0_cop, hh0_mul⟩

private theorem gcd_pow_eq_one_f {a b : Nat} (hb : 1 ≤ b) (hcop : Nat.gcd a b = 1) :
    ∀ k, Nat.gcd (a ^ k) b = 1
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ]
    exact gcd_mul_eq_one hb (gcd_pow_eq_one_f hb hcop k) hcop

private theorem two_coprime_prime_f {q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) :
    Nat.gcd 2 q = 1 :=
  gcd_prime_eq_one_of_not_dvd hq (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)

private theorem pick_coprime_add_f {q1 q2 v1 v2 h : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1) (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hM_gt1 : 1 < q1 ^ v1 * q2 ^ v2) (hcop : Nat.gcd h (q1 ^ v1 * q2 ^ v2) = 1) :
    (h % q1 ≠ 0 ∧ h % q2 ≠ 0) ∨
    ((h + q1 ^ v1 * q2 ^ v2) % q1 ≠ 0 ∧ (h + q1 ^ v1 * q2 ^ v2) % q2 ≠ 0) := by
  let M := q1 ^ v1 * q2 ^ v2
  have hv_or : 1 ≤ v1 ∨ 1 ≤ v2 := by
    by_cases hv1 : v1 = 0
    · by_cases hv2 : v2 = 0
      · subst hv1; subst hv2; simp at hM_gt1
      · right; omega
    · left; omega
  have hdvd_M_not_h : ∀ q, 2 ≤ q → q ∣ M → h % q ≠ 0 := by
    intro q hq2_le hqM h0
    have hqh : q ∣ h := Nat.dvd_of_mod_eq_zero h0
    have hg : q ∣ Nat.gcd h M := Nat.dvd_gcd hqh hqM
    rw [hcop] at hg
    have := Nat.le_of_dvd (by omega) hg
    omega
  have hnot_dvd_pow : ∀ q r k, IsPrime q → IsPrime r → q ≠ r → ¬ (q ∣ r ^ k) := by
    intro q r k hqp hrp hne
    induction k with
    | zero =>
      intro hd; simp at hd; have := hqp.1; omega
    | succ j ih =>
      rw [Nat.pow_succ]
      intro hd
      have hcop_qr : Nat.gcd q r = 1 := by
        rw [Nat.gcd_comm]
        exact gcd_prime_eq_one_of_not_dvd hqp (fun hqr => by
          have := hrp.2 q hqr
          rcases this with h1 | h2
          · have := hqp.1; omega
          · exact hne h2)
      have hcop_qr' : Nat.gcd q (r ^ j) = 1 := by
        rw [Nat.gcd_comm]
        exact gcd_pow_eq_one_f (by have := hqp.1; omega) (by rw [Nat.gcd_comm]; exact hcop_qr) j
      have hqr : q ∣ r := dvd_of_dvd_mul_left_f hcop_qr' hd
      have := hrp.2 q hqr
      rcases this with h1 | h2
      · have := hqp.1; omega
      · exact hne h2
  by_cases hboth : h % q1 ≠ 0 ∧ h % q2 ≠ 0
  · exact Or.inl hboth
  · right
    by_cases hv1 : 1 ≤ v1
    · have hq1_dvd_M : q1 ∣ M := by
        have h1 : q1 ∣ q1 ^ v1 := by
          cases v1 with
          | zero => omega
          | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left q1 _
        exact Nat.dvd_trans h1 (Nat.dvd_mul_right _ _)
      have hh_q1 : h % q1 ≠ 0 := hdvd_M_not_h q1 (by omega) hq1_dvd_M
      have hh_q2 : h % q2 = 0 := by
        by_cases h0 : h % q2 = 0
        · exact h0
        · exact absurd ⟨hh_q1, h0⟩ hboth
      have hv2_0 : v2 = 0 := by
        by_cases hv2 : 1 ≤ v2
        · have hq2_dvd_M : q2 ∣ M := by
            have h1 : q2 ∣ q2 ^ v2 := by
              cases v2 with
              | zero => omega
              | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left q2 _
            exact Nat.dvd_trans h1 (Nat.dvd_mul_left _ _)
          exact absurd hh_q2 (hdvd_M_not_h q2 (by omega) hq2_dvd_M)
        · omega
      have hM_q2 : ¬ (q2 ∣ M) := by
        show ¬ (q2 ∣ q1 ^ v1 * q2 ^ v2)
        rw [hv2_0, Nat.pow_zero, Nat.mul_one]
        exact hnot_dvd_pow q2 q1 v1 hq2 hq1 (Ne.symm hq_ne)
      constructor
      · intro h0
        have hd : q1 ∣ h + M := Nat.dvd_of_mod_eq_zero h0
        have hsub : h + M - M = h := by omega
        have hqh : q1 ∣ h := hsub ▸ Nat.dvd_sub hd hq1_dvd_M
        exact hh_q1 (Nat.mod_eq_zero_of_dvd hqh)
      · intro h0
        have hd : q2 ∣ h + M := Nat.dvd_of_mod_eq_zero h0
        have hqh : q2 ∣ h := Nat.dvd_of_mod_eq_zero hh_q2
        have hsub : h + M - h = M := by omega
        exact hM_q2 (hsub ▸ Nat.dvd_sub hd hqh)
    · have hv2 : 1 ≤ v2 := by omega
      have hq2_dvd_M : q2 ∣ M := by
        have h1 : q2 ∣ q2 ^ v2 := by
          cases v2 with
          | zero => omega
          | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left q2 _
        exact Nat.dvd_trans h1 (Nat.dvd_mul_left _ _)
      have hh_q2 : h % q2 ≠ 0 := hdvd_M_not_h q2 (by omega) hq2_dvd_M
      have hh_q1 : h % q1 = 0 := by
        by_cases h0 : h % q1 = 0
        · exact h0
        · exact absurd ⟨h0, hh_q2⟩ hboth
      have hv1_0 : v1 = 0 := by omega
      have hM_q1 : ¬ (q1 ∣ M) := by
        show ¬ (q1 ∣ q1 ^ v1 * q2 ^ v2)
        rw [hv1_0, Nat.pow_zero, Nat.one_mul]
        exact hnot_dvd_pow q1 q2 v2 hq1 hq2 hq_ne
      constructor
      · intro h0
        have hd : q1 ∣ h + M := Nat.dvd_of_mod_eq_zero h0
        have hqh : q1 ∣ h := Nat.dvd_of_mod_eq_zero hh_q1
        have hsub : h + M - h = M := by omega
        exact hM_q1 (hsub ▸ Nat.dvd_sub hd hqh)
      · intro h0
        have hd : q2 ∣ h + M := Nat.dvd_of_mod_eq_zero h0
        have hsub : h + M - M = h := by omega
        have hqh : q2 ∣ h := hsub ▸ Nat.dvd_sub hd hq2_dvd_M
        exact hh_q2 (Nat.mod_eq_zero_of_dvd hqh)

private theorem pick_coprime_sub_f {q1 q2 v1 v2 h : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1) (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hM_gt1 : 1 < q1 ^ v1 * q2 ^ v2) (hM_lt_h : q1 ^ v1 * q2 ^ v2 < h)
    (hcop : Nat.gcd h (q1 ^ v1 * q2 ^ v2) = 1) :
    (h % q1 ≠ 0 ∧ h % q2 ≠ 0) ∨
    ((h - q1 ^ v1 * q2 ^ v2) % q1 ≠ 0 ∧ (h - q1 ^ v1 * q2 ^ v2) % q2 ≠ 0) := by
  let M := q1 ^ v1 * q2 ^ v2
  have hsub_cop : Nat.gcd (h - M) M = 1 := by
    have hadd : (h - M) + M = h := by omega
    have hg1 : Nat.gcd (h - M) M ∣ h := by have hd := Nat.dvd_add (Nat.gcd_dvd_left (h - M) M) (Nat.gcd_dvd_right (h - M) M); rwa [hadd] at hd
    have hg2 : Nat.gcd (h - M) M ∣ Nat.gcd h M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right _ _)
    rw [hcop] at hg2
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun hz => by
      have := Nat.gcd_eq_zero_iff.mp hz; omega))
  rcases pick_coprime_add_f hq1 hq1_3 hq2 hq2_3 hq_ne hM_gt1 hsub_cop with h1 | h2
  · exact Or.inr h1
  · have hadd : (h - M) + M = h := by omega
    rw [hadd] at h2
    exact Or.inl h2

/-- Among `h0 + 2*M`, `h0 + 3*M`, `h0 + 4*M` (for `3 * M ≤ B`, `M = q1^v1 * q2^v2 > 1` odd,
`1 ≤ h0 < M`, `gcd(h0, M) = 1`), there is ALWAYS a stabilizer `h ∈ IsStabilizer u` with
`2 * M < h < 5 * M` and `h % M = h0`. -/
private theorem pick_stabilizer_2M_to_5M_f {u B q1 q2 v1 v2 h0 : Nat}
    (hu : 2 ≤ u) (hBu : B < u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1) (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hst2 : IsStabilizer u 2)
    (hM_gt1 : 1 < q1 ^ v1 * q2 ^ v2) (h3M_le_B : 3 * (q1 ^ v1 * q2 ^ v2) ≤ B)
    (hh0_pos : 1 ≤ h0) (hh0_lt : h0 < q1 ^ v1 * q2 ^ v2)
    (hh0_cop : Nat.gcd h0 (q1 ^ v1 * q2 ^ v2) = 1) :
    ∃ h, 2 * (q1 ^ v1 * q2 ^ v2) < h ∧ h < 5 * (q1 ^ v1 * q2 ^ v2) ∧
      h % (q1 ^ v1 * q2 ^ v2) = h0 ∧ IsStabilizer u (h % u) := by
  let M := q1 ^ v1 * q2 ^ v2
  have hM_odd : M % 2 = 1 := by
    have hq1_odd : q1 % 2 = 1 := odd_of_prime_ge3_f hq1 hq1_3
    have hq2_odd : q2 % 2 = 1 := odd_of_prime_ge3_f hq2 hq2_3
    have hpow_odd : ∀ q k, q % 2 = 1 → (q ^ k) % 2 = 1 := by
      intro q k hq
      induction k with
      | zero => simp
      | succ j ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hq]
    show (q1 ^ v1 * q2 ^ v2) % 2 = 1
    rw [Nat.mul_mod, hpow_odd q1 v1 hq1_odd, hpow_odd q2 v2 hq2_odd]
  have hcop_2M : Nat.gcd (h0 + 2 * M) M = 1 := by
    have hmod : (h0 + 2 * M) % M = h0 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh0_lt]
    rw [Nat.gcd_comm, Nat.gcd_rec, hmod]
    exact hh0_cop
  by_cases h2M_cop : (h0 + 2 * M) % q1 ≠ 0 ∧ (h0 + 2 * M) % q2 ≠ 0
  · refine ⟨h0 + 2 * M, by omega, by omega, ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh0_lt]
    · exact isStabilizer_of_leB_mod_f hBu hst_of_leB (by omega) (by omega) h2M_cop.1 h2M_cop.2
  · -- `h0 + 2*M` fails coprimality to one of `q1, q2`, so BOTH `h0 + 3*M` and `h0 + 4*M` are coprime to BOTH!
    rcases pick_coprime_add_f hq1 hq1_3 hq2 hq2_3 hq_ne hM_gt1 hcop_2M with h_imp | h3M_cop
    · exact absurd h_imp h2M_cop
    · have h3M_eq : h0 + 2 * M + M = h0 + 3 * M := by omega
      rw [h3M_eq] at h3M_cop
      by_cases h3_even : (h0 + 3 * M) % 2 = 0
      · refine ⟨h0 + 3 * M, by omega, by omega, ?_, ?_⟩
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh0_lt]
        · exact isStabilizer_of_half_f hu hBu hst_of_leB hst2 (by omega) h3_even (by omega)
            h3M_cop.1 h3M_cop.2
      · have h4_even : (h0 + 4 * M) % 2 = 0 := by omega
        -- Show `h0 + 4*M` is ALSO coprime to both `q1` and `q2`
        have h4M_cop : (h0 + 4 * M) % q1 ≠ 0 ∧ (h0 + 4 * M) % q2 ≠ 0 := by
          -- If `q | (h0 + 2*M)` and `q ∤ M` (odd prime `q ≥ 3`), then `q ∤ (h0 + 2*M) + 2*M`
          -- And if `q | M`, then `q ∤ h0`, so `q ∤ h0 + 4*M`.
          have hnot_dvd_of_dvd_M : ∀ q, 2 ≤ q → q ∣ M → (h0 + 2 * M) % q ≠ 0 ∧ (h0 + 4 * M) % q ≠ 0 := by
            intro q hq2_le hqM
            have hh0_q : h0 % q ≠ 0 := by
              intro h0z
              have hg : q ∣ Nat.gcd h0 M := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0z) hqM
              rw [hh0_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
            constructor
            · intro h0z
              have hsub : h0 + 2 * M - 2 * M = h0 := by omega
              exact hh0_q (Nat.mod_eq_zero_of_dvd (hsub ▸ Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h0z)
                (Nat.dvd_trans hqM (Nat.dvd_mul_left M 2))))
            · intro h0z
              have hsub : h0 + 4 * M - 4 * M = h0 := by omega
              exact hh0_q (Nat.mod_eq_zero_of_dvd (hsub ▸ Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h0z)
                (Nat.dvd_trans hqM (Nat.dvd_mul_left M 4))))
          have hnot_4M_of_dvd_2M : ∀ q, IsPrime q → 3 ≤ q → ¬ (q ∣ M) → q ∣ (h0 + 2 * M) →
              (h0 + 4 * M) % q ≠ 0 := by
            intro q hq hq3 hqM hq2M h4z
            have hq4 : q ∣ h0 + 4 * M := Nat.dvd_of_mod_eq_zero h4z
            have hsub : h0 + 4 * M - (h0 + 2 * M) = 2 * M := by omega
            have hq_2M : q ∣ 2 * M := hsub ▸ Nat.dvd_sub hq4 hq2M
            have hcop_q2 : Nat.gcd q 2 = 1 := by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq hq3
            exact hqM (dvd_of_dvd_mul_left_f hcop_q2 hq_2M)
          by_cases hv1 : 1 ≤ v1
          · have hq1M : q1 ∣ M := by
              cases v1 with
              | zero => omega
              | succ k =>
                exact Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left q1 _) (Nat.dvd_mul_right _ _)
            have h1 := hnot_dvd_of_dvd_M q1 (by omega) hq1M
            have hq2_2M : q2 ∣ h0 + 2 * M := by
              by_cases h0z : (h0 + 2 * M) % q2 = 0
              · exact Nat.dvd_of_mod_eq_zero h0z
              · exact absurd ⟨h1.1, h0z⟩ h2M_cop
            have hq2_not_M : ¬ (q2 ∣ M) := by
              intro hq2M
              exact (hnot_dvd_of_dvd_M q2 (by omega) hq2M).1 (Nat.mod_eq_zero_of_dvd hq2_2M)
            exact ⟨h1.2, hnot_4M_of_dvd_2M q2 hq2 hq2_3 hq2_not_M hq2_2M⟩
          · have hv2 : 1 ≤ v2 := by
              by_cases hz : v2 = 0
              · have hv10 : v1 = 0 := by omega
                subst hv10; subst hz; simp at hM_gt1
              · omega
            have hq2M : q2 ∣ M := by
              cases v2 with
              | zero => omega
              | succ k =>
                exact Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left q2 _) (Nat.dvd_mul_left _ _)
            have h2 := hnot_dvd_of_dvd_M q2 (by omega) hq2M
            have hq1_2M : q1 ∣ h0 + 2 * M := by
              by_cases h0z : (h0 + 2 * M) % q1 = 0
              · exact Nat.dvd_of_mod_eq_zero h0z
              · exact absurd ⟨h0z, h2.1⟩ h2M_cop
            have hq1_not_M : ¬ (q1 ∣ M) := by
              intro hq1M
              exact (hnot_dvd_of_dvd_M q1 (by omega) hq1M).1 (Nat.mod_eq_zero_of_dvd hq1_2M)
            exact ⟨hnot_4M_of_dvd_2M q1 hq1 hq1_3 hq1_not_M hq1_2M, h2.2⟩
        refine ⟨h0 + 4 * M, by omega, by omega, ?_, ?_⟩
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh0_lt]
        · exact isStabilizer_of_half_f hu hBu hst_of_leB hst2 (by omega) h4_even (by omega)
            h4M_cop.1 h4M_cop.2

/-! ### Section 2: Zero-Cycle `w⁻¹ * k` Nuclear Lemma (`solve_neg_M1_1u_gen` & `solve_neg_M1_3u_gen`) -/

/-- For ANY distinct odd primes `q1, q2 ≥ 3`, among `{k0, k0 + w, k0 + 2*w}` with `w` coprime to `q1, q2`,
at least one element is coprime to BOTH `q1` and `q2`. -/
private theorem pick_coprime_triple_f {q1 q2 k0 w : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1) (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2)
    (hw1 : w % q1 ≠ 0) (hw2 : w % q2 ≠ 0) :
    (k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0) ∨
    ((k0 + w) % q1 ≠ 0 ∧ (k0 + w) % q2 ≠ 0) ∨
    ((k0 + 2 * w) % q1 ≠ 0 ∧ (k0 + 2 * w) % q2 ≠ 0) := by
  have hstep : ∀ q, IsPrime q → 3 ≤ q → w % q ≠ 0 →
      ¬ (k0 % q = 0 ∧ (k0 + w) % q = 0) ∧
      ¬ (k0 % q = 0 ∧ (k0 + 2 * w) % q = 0) ∧
      ¬ ((k0 + w) % q = 0 ∧ (k0 + 2 * w) % q = 0) := by
    intro q hq hq3 hwq
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have hsub : k0 + w - k0 = w := by omega
      exact hwq (Nat.mod_eq_zero_of_dvd (hsub ▸ Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h1)))
    · rintro ⟨h1, h2⟩
      have hsub : k0 + 2 * w - k0 = 2 * w := by omega
      have hq2w : q ∣ 2 * w := hsub ▸ Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h1)
      have hcop : Nat.gcd q 2 = 1 := by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq hq3
      exact hwq (Nat.mod_eq_zero_of_dvd (dvd_of_dvd_mul_left_f hcop hq2w))
    · rintro ⟨h1, h2⟩
      have hsub : k0 + 2 * w - (k0 + w) = w := by omega
      exact hwq (Nat.mod_eq_zero_of_dvd (hsub ▸ Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h1)))
  have h1 := hstep q1 hq1 hq1_3 hw1
  have h2 := hstep q2 hq2 hq2_3 hw2
  by_cases a1 : k0 % q1 = 0
  · have b1 : (k0 + w) % q1 ≠ 0 := fun h => h1.1 ⟨a1, h⟩
    have c1 : (k0 + 2 * w) % q1 ≠ 0 := fun h => h1.2.1 ⟨a1, h⟩
    by_cases b2 : (k0 + w) % q2 = 0
    · exact Or.inr (Or.inr ⟨c1, fun h => h2.2.2 ⟨b2, h⟩⟩)
    · exact Or.inr (Or.inl ⟨b1, b2⟩)
  · by_cases a2 : k0 % q2 = 0
    · have b2 : (k0 + w) % q2 ≠ 0 := fun h => h2.1 ⟨a2, h⟩
      have c2 : (k0 + 2 * w) % q2 ≠ 0 := fun h => h2.2.1 ⟨a2, h⟩
      by_cases b1 : (k0 + w) % q1 = 0
      · exact Or.inr (Or.inr ⟨fun h => h1.2.2 ⟨b1, h⟩, c2⟩)
      · exact Or.inr (Or.inl ⟨b1, b2⟩)
    · exact Or.inl ⟨a1, a2⟩

/-- **Zero-Cycle `w⁻¹ * k` Nuclear Lemma (`B * d1 < u`)**:
Given `x0 + d1 = c1 * u` with `B * d1 < u` and a stabilizer witness `w` (either general `3 * w ≤ B`
with `den * (B + 1) ≤ num * w`, or the small-`B` `(3, 5)` witness `w = 8`), produces `g ∈ IsStabilizer u`
with `den * (B + 1) * ((g * a) % u) ≤ num * u`. -/
private theorem solve_neg_M1_1u_gen {u q1 q2 B num den a : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2)
    (hB8 : 8 ≤ B) (_hBu : B < u)
    (hden_pos : 1 ≤ den)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → Nat.gcd h u = 1)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hw_choice :
      (∃ w, 2 ≤ w ∧ w ≤ B ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 ∧
        den * (B + 1) ≤ num * w ∧ 3 * w ≤ B + 1) ∨
      (q1 = 3 ∧ q2 = 5 ∧ 10 ≤ B ∧ B ≤ 31 ∧ den = 1 ∧ 4 ≤ num) ∨
      (∀ d, 1 ≤ d → (∀ w, 2 ≤ w → w ≤ B → w % q1 ≠ 0 → w % q2 ≠ 0 → Nat.gcd d w = 1) →
        ∃ w k, 2 ≤ w ∧ w ≤ B ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 ∧
          den * (B + 1) ≤ num * w ∧ 1 ≤ k ∧ k ≤ B ∧ k % q1 ≠ 0 ∧ k % q2 ≠ 0 ∧
          (k * d) % w = u % w))
    : ∀ d1, 1 ≤ d1 → B * d1 < u →
      ∀ g0 c1, IsStabilizer u g0 → (g0 * a) % u + d1 = c1 * u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  intro d1
  induction d1 using Nat.strongRecOn with
  | ind d ih =>
    intro hd1 hBd g0 c1 hst_g0 hx_neg
    have hx_lt_u : (g0 * a) % u < u := Nat.mod_lt _ (by omega)
    have hc1_eq : c1 = 1 := by
      by_cases hc0 : c1 = 0
      · subst hc0; simp at hx_neg; omega
      · by_cases hc2 : 2 ≤ c1
        · have : 2 * u ≤ c1 * u := Nat.mul_le_mul_right u hc2
          have hd_lt_u : d < u := by
            have : 1 * d ≤ B * d := Nat.mul_le_mul_right d (by omega)
            omega
          omega
        · omega
    subst hc1_eq
    rw [Nat.one_mul] at hx_neg
    -- Step 1: Strip any divisor `w ∈ [2, B]` coprime to `q1, q2` from `d`
    by_cases hdiv_ex : ∃ w, 2 ≤ w ∧ w ≤ B ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 ∧ w ∣ d
    · rcases hdiv_ex with ⟨w, hw2, hwB, hwq1, hwq2, hwd⟩
      have hst_w : IsStabilizer u w := hst_of_leB w (by omega) hwB hwq1 hwq2
      rcases isStabilizer_inv (by omega) hst_w with ⟨winv, hst_winv, hwinv_mod⟩
      let d' := d / w
      have hd_eq : w * d' = d := Nat.mul_div_cancel' hwd
      have hd'_pos : 1 ≤ d' := by
        by_cases hz : d' = 0
        · rw [hz, Nat.mul_zero] at hd_eq; omega
        · exact Nat.pos_of_ne_zero hz
      have hd'_lt : d' < d := Nat.div_lt_self (by omega) (by omega)
      have hd_lt_u : d < u := by
        have : 1 * d ≤ B * d := Nat.mul_le_mul_right d (by omega)
        omega
      have hBd' : B * d' < u := by
        have : B * d' ≤ B * d := Nat.mul_le_mul_left B (by omega)
        omega
      let g1 := (winv * g0) % u
      have hst_g1 : IsStabilizer u g1 := isStabilizer_mul (by omega) hst_winv hst_g0
      have hg1a : (g1 * a) % u + d' = 1 * u := by
        have h1 : (g1 * a) % u = (winv * ((g0 * a) % u)) % u := by
          change (((winv * g0) % u) * a) % u = (winv * ((g0 * a) % u)) % u
          rw [mmod_l_f, Nat.mul_assoc, mmod_r_f]
        have hmul_w : (w * (u - d')) % u = (g0 * a) % u := by
          have hsub : w * (u - d') = (w - 1) * u + (u - d) := by
            have h1' : w * (u - d') + w * d' = w * u := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            have h2' : (w - 1) * u + u = w * u := by
              calc (w - 1) * u + u = (w - 1) * u + 1 * u := by rw [Nat.one_mul]
                _ = (w - 1 + 1) * u := (Nat.add_mul _ _ _).symm
                _ = w * u := by rw [Nat.sub_add_cancel (by omega)]
            omega
          rw [hsub, Nat.mul_comm (w - 1) u, Nat.mul_add_mod_self_left,
              Nat.mod_eq_of_lt (by omega)]
          omega
        have hval : (winv * ((g0 * a) % u)) % u = u - d' := by
          rw [← hmul_w, mmod_r_f, ← Nat.mul_assoc, ← mmod_l_f, hwinv_mod,
              Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
        rw [h1, hval, Nat.one_mul]; omega
      exact ih d' hd'_lt hd'_pos hBd' g1 1 hst_g1 hg1a
    · -- Step 2: No `w ∈ [2, B]` coprime to `q1, q2` divides `d`, so `gcd(d, w) = 1` for every such `w`!
      have hcop_dw : ∀ w, 2 ≤ w → w ≤ B → w % q1 ≠ 0 → w % q2 ≠ 0 → Nat.gcd d w = 1 := by
        intro w hw2 hwB hwq1 hwq2
        by_cases hg1 : Nat.gcd d w = 1
        · exact hg1
        · exfalso
          have hg_pos : 1 ≤ Nat.gcd d w := Nat.pos_of_ne_zero (fun hz => by
            have := Nat.gcd_eq_zero_iff.mp hz; omega)
          have hg_ge2 : 2 ≤ Nat.gcd d w := by omega
          have hg_leB : Nat.gcd d w ≤ B := Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d w)) hwB
          have hg_q1 : Nat.gcd d w % q1 ≠ 0 := by
            intro h0
            exact hwq1 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.gcd_dvd_right d w)))
          have hg_q2 : Nat.gcd d w % q2 ≠ 0 := by
            intro h0
            exact hwq2 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.gcd_dvd_right d w)))
          exact hdiv_ex ⟨Nat.gcd d w, hg_ge2, hg_leB, hg_q1, hg_q2, Nat.gcd_dvd_left d w⟩
      -- Helper to finish once we have `w` and `k` with `w ∣ (u - k * d)` and `k * d < u`
      have hfinish : ∀ w k, 2 ≤ w → w ≤ B → w % q1 ≠ 0 → w % q2 ≠ 0 →
          den * (B + 1) ≤ num * w →
          1 ≤ k → k ≤ B → k % q1 ≠ 0 → k % q2 ≠ 0 →
          (k * d) % w = u % w →
          ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
        intro w k hw2 hwB hwq1 hwq2 hbound hk1 hkB hkq1 hkq2 hmod_eq
        have hkd_lt_u : k * d < u := by
          have : k * d ≤ B * d := Nat.mul_le_mul_right d hkB
          omega
        have hw_dvd : w ∣ u - k * d := by
          have hdiv1 := Nat.div_add_mod u w
          have hdiv2 := Nat.div_add_mod (k * d) w
          have hsub : u - k * d = w * (u / w - (k * d) / w) := by
            rw [Nat.mul_sub]
            have hle : (k * d) / w ≤ u / w := Nat.div_le_div_right (by omega)
            have hle' : w * ((k * d) / w) ≤ w * (u / w) := Nat.mul_le_mul_left w hle
            omega
          exact ⟨u / w - (k * d) / w, hsub⟩
        let y := (u - k * d) / w
        have hwy : w * y = u - k * d := Nat.mul_div_cancel' hw_dvd
        have hst_w : IsStabilizer u w := hst_of_leB w (by omega) hwB hwq1 hwq2
        have hst_k : IsStabilizer u k := hst_of_leB k hk1 hkB hkq1 hkq2
        rcases isStabilizer_inv (by omega) hst_w with ⟨winv, hst_winv, hwinv_mod⟩
        let g := (((winv * k) % u) * g0) % u
        have hst_g : IsStabilizer u g :=
          isStabilizer_mul (by omega) (isStabilizer_mul (by omega) hst_winv hst_k) hst_g0
        have hga_eq : (g * a) % u = y := by
          have h1 : (g * a) % u = (winv * ((k * ((g0 * a) % u)) % u)) % u := by
            calc (g * a) % u = (((((winv * k) % u) * g0) % u) * a) % u := rfl
              _ = (((winv * k) % u) * g0 * a) % u := mmod_l_f _ _ _
              _ = (((winv * k) % u) * (g0 * a)) % u := by rw [Nat.mul_assoc]
              _ = (winv * k * (g0 * a)) % u := mmod_l_f _ _ _
              _ = (winv * (k * (g0 * a))) % u := by rw [Nat.mul_assoc]
              _ = (winv * ((k * (g0 * a)) % u)) % u := (mmod_r_f _ _ _).symm
              _ = (winv * ((k * ((g0 * a) % u)) % u)) % u := by rw [mmod_r_f k (g0 * a) u]
          have h2 : (k * ((g0 * a) % u)) % u = u - k * d := by
            have hsub : k * ((g0 * a) % u) = (k - 1) * u + (u - k * d) := by
              have hkd : k * ((g0 * a) % u) + k * d = k * u := by
                rw [← Nat.mul_add, hx_neg]
              have hk1u : (k - 1) * u + u = k * u := by
                calc (k - 1) * u + u = (k - 1) * u + 1 * u := by rw [Nat.one_mul]
                  _ = (k - 1 + 1) * u := (Nat.add_mul _ _ _).symm
                  _ = k * u := by rw [Nat.sub_add_cancel hk1]
              omega
            have hkd_pos : 1 ≤ k * d := Nat.mul_pos hk1 hd1
            rw [hsub, Nat.mul_comm (k - 1) u, Nat.mul_add_mod_self_left,
                Nat.mod_eq_of_lt (by omega)]
          have hy_lt_u : y < u := by
            have : y ≤ w * y := Nat.le_mul_of_pos_left y (by omega)
            have hkd_pos : 1 ≤ k * d := Nat.mul_pos hk1 hd1
            omega
          rw [h1, h2, ← hwy, ← Nat.mul_assoc, ← mmod_l_f, hwinv_mod,
              Nat.one_mul, Nat.mod_eq_of_lt hy_lt_u]
        refine ⟨g, hst_g, ?_⟩
        rw [hga_eq]
        have h1 : den * (B + 1) * y ≤ (num * w) * y := Nat.mul_le_mul_right y hbound
        have h2 : (num * w) * y = num * (w * y) := Nat.mul_assoc num w y
        have h3 : num * (w * y) ≤ num * u := Nat.mul_le_mul_left num (by omega)
        omega
      rcases hw_choice with ⟨w, hw2, hwB, hwq1, hwq2, hbound, h3w_le⟩ | ⟨hq1_3', hq2_5', hB10, hB31, hden1, hnum4⟩ | hcustom
      · have hcop_dw' : Nat.gcd d w = 1 := hcop_dw w hw2 hwB hwq1 hwq2
        rcases mod_inv_coprime_f hw2 hcop_dw' with ⟨dinv, _, _, _, hdinv⟩
        let k0 := (u * dinv) % w
        have hk0_lt : k0 < w := Nat.mod_lt _ (by omega)
        have hk0_pos : 1 ≤ k0 := by
          by_cases hz : k0 = 0
          · exfalso
            have hw_dvd_ud : w ∣ u * dinv := Nat.dvd_of_mod_eq_zero hz
            have hw_cop_u : Nat.gcd w u = 1 := hcop_lt w (by omega) hwB hwq1 hwq2
            have hw_dvd_dinv : w ∣ dinv := dvd_of_dvd_mul_left_f hw_cop_u hw_dvd_ud
            have h0' : (dinv * d) % w = 0 :=
              Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hw_dvd_dinv (Nat.dvd_mul_right dinv d))
            omega
          · omega
        have hk0_mod : (k0 * d) % w = u % w := by
          change (((u * dinv) % w) * d) % w = u % w
          rw [mmod_l_f, Nat.mul_assoc, ← mmod_r_f, hdinv, Nat.mul_one]
        rcases pick_coprime_triple_f hq1 hq1_3 hq2 hq2_3 hwq1 hwq2 (k0 := k0) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hfinish w k0 hw2 hwB hwq1 hwq2 hbound hk0_pos (by omega) h1 h2 hk0_mod
        · have hmod1 : ((k0 + w) * d) % w = u % w := by
            rw [Nat.add_mul, Nat.mul_comm w d, Nat.add_mul_mod_self_right, hk0_mod]
          exact hfinish w (k0 + w) hw2 hwB hwq1 hwq2 hbound (by omega) (by omega) h1 h2 hmod1
        · have hmod2 : ((k0 + 2 * w) * d) % w = u % w := by
            rw [Nat.add_mul, mul_reassoc_mid_f 2 w d, Nat.mul_comm (2 * d) w,
                Nat.mul_comm w (2 * d), Nat.add_mul_mod_self_right, hk0_mod]
          exact hfinish w (k0 + 2 * w) hw2 hwB hwq1 hwq2 hbound (by omega) (by omega) h1 h2 hmod2
      · -- Special `(q1, q2) = (3, 5)`, `10 ≤ B ≤ 31`: `B ≤ 15` uses `w = 4` (`k ∈ {1, 2, 7}`), `16 ≤ B ≤ 31` uses `w = 8`!
        subst hq1_3'; subst hq2_5'; subst hden1
        by_cases hB15 : B ≤ 15
        · have hcop_d4 : Nat.gcd d 4 = 1 := hcop_dw 4 (by omega) (by omega) (by omega) (by omega)
          rcases mod_inv_coprime_f (by omega : 2 ≤ 4) hcop_d4 with ⟨dinv, _, _, _, hdinv⟩
          let k0 := (u * dinv) % 4
          have hk0_lt : k0 < 4 := Nat.mod_lt _ (by omega)
          have hk0_pos : 1 ≤ k0 := by
            by_cases hz : k0 = 0
            · exfalso
              have h4_dvd_ud : 4 ∣ u * dinv := Nat.dvd_of_mod_eq_zero hz
              have h4_cop_u : Nat.gcd 4 u = 1 := hcop_lt 4 (by omega) (by omega) (by omega) (by omega)
              have h4_dvd_dinv : 4 ∣ dinv := dvd_of_dvd_mul_left_f h4_cop_u h4_dvd_ud
              have h0' : (dinv * d) % 4 = 0 :=
                Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h4_dvd_dinv (Nat.dvd_mul_right dinv d))
              omega
            · omega
          have hk0_mod : (k0 * d) % 4 = u % 4 := by
            change (((u * dinv) % 4) * d) % 4 = u % 4
            rw [mmod_l_f, Nat.mul_assoc, ← mmod_r_f, hdinv, Nat.mul_one]
          have hbound4 : 1 * (B + 1) ≤ num * 4 := by omega
          by_cases hk0_cop : k0 % 3 ≠ 0 ∧ k0 % 5 ≠ 0
          · exact hfinish 4 k0 (by omega) (by omega) (by omega) (by omega) hbound4
              hk0_pos (by omega) hk0_cop.1 hk0_cop.2 hk0_mod
          · have hk0_eq3 : k0 = 3 := by omega
            have hmod7 : ((k0 + 4) * d) % 4 = u % 4 := by
              rw [Nat.add_mul, Nat.mul_comm 4 d, Nat.add_mul_mod_self_right, hk0_mod]
            exact hfinish 4 (k0 + 4) (by omega) (by omega) (by omega) (by omega) hbound4
              (by omega) (by omega) (by omega) (by omega) hmod7
        ·
          have hcop_d8 : Nat.gcd d 8 = 1 := hcop_dw 8 (by omega) (by omega) (by omega) (by omega)
          rcases mod_inv_coprime_f (by omega : 2 ≤ 8) hcop_d8 with ⟨dinv, _, _, _, hdinv⟩
          let k0 := (u * dinv) % 8
          have hk0_mod : (k0 * d) % 8 = u % 8 := by
            change (((u * dinv) % 8) * d) % 8 = u % 8
            rw [mmod_l_f, Nat.mul_assoc, ← mmod_r_f, hdinv, Nat.mul_one]
          have hk0_odd : k0 % 2 = 1 := by
            by_cases he : k0 % 2 = 0
            · have h2 : 2 ∣ k0 * d := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_mul_right k0 d)
              have h8 : (k0 * d) % 2 = (u % 8) % 2 := by
                have := congrArg (· % 2) hk0_mod
                omega
              omega
            · omega
          have hk0_lt8 : k0 < 8 := Nat.mod_lt _ (by omega)
          have hbound8 : 1 * (B + 1) ≤ num * 8 := by omega
          by_cases hk0_cop : k0 % 3 ≠ 0 ∧ k0 % 5 ≠ 0
          · exact hfinish 8 k0 (by omega) (by omega) (by omega) (by omega) hbound8
              (by omega) (by omega) hk0_cop.1 hk0_cop.2 hk0_mod
          · -- `k0 ∈ {1, 3, 5, 7}` and not coprime to 15 => `k0 = 3` or `k0 = 5` => `k0 + 8 ∈ {11, 13}`!
            have hk0_35 : k0 = 3 ∨ k0 = 5 := by omega
            have hmod1 : ((k0 + 8) * d) % 8 = u % 8 := by
              rw [Nat.add_mul, Nat.mul_comm 8 d, Nat.add_mul_mod_self_right, hk0_mod]
            exact hfinish 8 (k0 + 8) (by omega) (by omega) (by omega) (by omega) hbound8
              (by omega) (by omega) (by omega) (by omega) hmod1
      · rcases hcustom d hd1 hcop_dw with ⟨w, k, hw2, hwB, hwq1, hwq2, hbound, hk1, hkB, hkq1, hkq2, hmod⟩
        exact hfinish w k hw2 hwB hwq1 hwq2 hbound hk1 hkB hkq1 hkq2 hmod

/-- **Zero-Cycle Unified Negative-Branch Solver (`(B + 1) * d1 ≤ 3 * u`)**:
For ANY target `(num, den)` with `3 * den < num`, resolves `(g0 * a) % u + d1 = c1 * u`
with `(B + 1) * d1 ≤ 3 * u` by pure strictly-decreasing strong induction on `d1`,
terminating in `solve_neg_M1_1u_gen` when `B * d < u`. Zero cycles! -/
private theorem solve_neg_M1_3u_gen {u q1 q2 B num den a : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2)
    (hB8 : 8 ≤ B) (hBu : B < u)
    (hden_pos : 1 ≤ den) (h3_lt : 3 * den < num)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → Nat.gcd h u = 1)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hst2 : IsStabilizer u 2)
    (hw_choice :
      (∃ w, 2 ≤ w ∧ w ≤ B ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 ∧
        den * (B + 1) ≤ num * w ∧ 3 * w ≤ B + 1) ∨
      (q1 = 3 ∧ q2 = 5 ∧ 10 ≤ B ∧ B ≤ 31 ∧ den = 1 ∧ 4 ≤ num) ∨
      (∀ d, 1 ≤ d → (∀ w, 2 ≤ w → w ≤ B → w % q1 ≠ 0 → w % q2 ≠ 0 → Nat.gcd d w = 1) →
        ∃ w k, 2 ≤ w ∧ w ≤ B ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 ∧
          den * (B + 1) ≤ num * w ∧ 1 ≤ k ∧ k ≤ B ∧ k % q1 ≠ 0 ∧ k % q2 ≠ 0 ∧
          (k * d) % w = u % w))
    : ∀ d1, 1 ≤ d1 → (B + 1) * d1 ≤ 3 * u →
      ∀ g0 c1, IsStabilizer u g0 → (g0 * a) % u + d1 = c1 * u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  intro d1
  induction d1 using Nat.strongRecOn with
  | ind d ih =>
    intro hd1 h3d g0 c1 hst_g0 hx_neg
    have hd_lt_u : d < u := by
      have : 9 * d ≤ (B + 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hx_lt_u : (g0 * a) % u < u := Nat.mod_lt _ (by omega)
    have hc1_eq : c1 = 1 := by
      by_cases hc0 : c1 = 0
      · subst hc0; simp at hx_neg; omega
      · by_cases hc2 : 2 ≤ c1
        · have : 2 * u ≤ c1 * u := Nat.mul_le_mul_right u hc2
          omega
        · omega
    subst hc1_eq
    rw [Nat.one_mul] at hx_neg
    -- If `d` is even, strip factor of 2 via `2⁻¹`
    by_cases hd_even : d % 2 = 0
    · rcases isStabilizer_inv (by omega) hst2 with ⟨inv2, hst_inv2, hinv2_mod⟩
      let d' := d / 2
      have hd'_pos : 1 ≤ d' := by omega
      have hd'_lt : d' < d := by omega
      have h3d' : (B + 1) * d' ≤ 3 * u := by
        have : (B + 1) * d' ≤ (B + 1) * d := Nat.mul_le_mul_left (B + 1) (by omega)
        omega
      let g1 := (inv2 * g0) % u
      have hst_g1 : IsStabilizer u g1 := isStabilizer_mul (by omega) hst_inv2 hst_g0
      have hg1a : (g1 * a) % u + d' = 1 * u := by
        have h1 : (g1 * a) % u = (inv2 * ((g0 * a) % u)) % u := by
          change (((inv2 * g0) % u) * a) % u = _
          rw [mmod_l_f, Nat.mul_assoc, mmod_r_f]
        have hmul2 : (2 * (u - d')) % u = (g0 * a) % u := by
          have heq : 2 * (u - d') = u + (u - d) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        have hval : (inv2 * ((g0 * a) % u)) % u = u - d' := by
          rw [← hmul2, mmod_r_f, ← Nat.mul_assoc, ← mmod_l_f, hinv2_mod,
              Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
        rw [h1, hval, Nat.one_mul]; omega
      exact ih d' hd'_lt hd'_pos h3d' g1 1 hst_g1 hg1a
    · -- Now `d` is odd! If `B * d < u`, finish via `solve_neg_M1_1u_gen`!
      by_cases hBd : B * d < u
      · exact solve_neg_M1_1u_gen hu_odd hu15 hq1 hq1_3 hq2 hq2_3 hB8 hBu hden_pos
          hcop_lt hst_of_leB hw_choice d hd1 hBd g0 1 hst_g0 (by rw [Nat.one_mul]; exact hx_neg)
      · -- `u ≤ B * d` and `(B + 1) * d ≤ 3 * u`
        have hd_odd : d % 2 = 1 := by omega
        let km := u / d
        have hkm_lo : km * d ≤ u := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le u d
        have hkm_hi : u < (km + 1) * d := by
          have hdiv : d * km + u % d = u := Nat.div_add_mod u d
          have hmod : u % d < d := Nat.mod_lt u (by omega : 0 < d)
          have hmul : (km + 1) * d = d * km + d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm km d]
          omega
        have hkm_ge3 : 3 ≤ km := by
          have h1 : 3 * d ≤ u := by
            have : 9 * d ≤ (B + 1) * d := Nat.mul_le_mul_right d (by omega)
            omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
        have hkm_leB : km ≤ B := by
          by_cases hgt : B < km
          · have : (B + 1) * d ≤ km * d := Nat.mul_le_mul_right d (by omega)
            have : u < (B + 1) * d := by
              have h1 : B * d < (B + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
              omega
            omega
          · omega
        -- Notice `km ≤ B - 1` or `km = B` (if `km = B`, `B * d ≤ u`, and `u ≤ B * d` => `u = B * d`!
        -- Actually `u = B * d` is impossible if `d ≥ 2` and `gcd(d, u) = 1`, wait: we didn't assume `gcd(d, u) = 1`,
        -- wait: `(g0 * a) % u + d = u`, and `gcd((g0 * a) % u, u) = 1`? Wait: if `d ∣ u` then `km * d = u`,
        -- let's just check `u % d = 0` separately or handle `k * d < u`!
        -- Wait: if `u = km * d`, then `(km * ((g0 * a) % u)) % u = 0`, which is impossible ONLY if `gcd(km, u) = 1`!
        -- Even simpler: if `k * d = u` with `k ≤ B` coprime to `q1, q2`, `k ∣ u` contradicts `hcop_lt k`!
        -- What if `k` is NOT coprime to `q1, q2` and `km * d = u`? Then `km - 1` has `(km - 1) * d < u`!)
        -- Helper: for any `k ∈ [1, B]` coprime to `q1, q2` with `k * d < u`:
        have hpos_of_k : ∀ k, 1 ≤ k → k ≤ B → k % q1 ≠ 0 → k % q2 ≠ 0 → k * d < u →
            ∃ g, IsStabilizer u g ∧ (g * a) % u = u - k * d := by
          intro k hk1 hkB hkq1 hkq2 hkd_lt
          have hst_k := hst_of_leB k hk1 hkB hkq1 hkq2
          refine ⟨(k * g0) % u, isStabilizer_mul (by omega) hst_k hst_g0, ?_⟩
          have h1 : (((k * g0) % u) * a) % u = (k * ((g0 * a) % u)) % u := by
            rw [mmod_l_f, Nat.mul_assoc, mmod_r_f]
          have hsub : k * ((g0 * a) % u) = (k - 1) * u + (u - k * d) := by
            have hkd : k * ((g0 * a) % u) + k * d = k * u := by
              rw [← Nat.mul_add, hx_neg]
            have hk1u : (k - 1) * u + u = k * u := by
              calc (k - 1) * u + u = (k - 1) * u + 1 * u := by rw [Nat.one_mul]
                _ = (k - 1 + 1) * u := (Nat.add_mul _ _ _).symm
                _ = k * u := by rw [Nat.sub_add_cancel hk1]
            omega
          have hkd_pos : 1 ≤ k * d := Nat.mul_pos hk1 hd1
          rw [h1, hsub, Nat.mul_comm (k - 1) u, Nat.mul_add_mod_self_left,
              Nat.mod_eq_of_lt (by omega)]
        -- Helper: for any `k ∈ [1, B]` coprime to `q1, q2` with `k * d < u` and `k` odd, halving via `2⁻¹`:
        have hpos_half_of_k : ∀ k, 1 ≤ k → k ≤ B → k % q1 ≠ 0 → k % q2 ≠ 0 → k * d < u →
            k % 2 = 1 →
            ∃ g, IsStabilizer u g ∧ (g * a) % u = (u - k * d) / 2 := by
          intro k hk1 hkB hkq1 hkq2 hkd_lt hk_odd
          rcases hpos_of_k k hk1 hkB hkq1 hkq2 hkd_lt with ⟨g1, hst_g1, hg1a⟩
          rcases isStabilizer_inv (by omega) hst2 with ⟨inv2, hst_inv2, hinv2_mod⟩
          have heven : (u - k * d) % 2 = 0 := by
            have hkd_odd : (k * d) % 2 = 1 := by rw [Nat.mul_mod, hk_odd, hd_odd]
            omega
          refine ⟨(inv2 * g1) % u, isStabilizer_mul (by omega) hst_inv2 hst_g1, ?_⟩
          have h1 : (((inv2 * g1) % u) * a) % u = (inv2 * ((g1 * a) % u)) % u := by
            rw [mmod_l_f, Nat.mul_assoc, mmod_r_f]
          let half := (u - k * d) / 2
          have hmul2 : u - k * d = 2 * half := by omega
          have hhalf_lt : half < u := by omega
          rw [h1, hg1a, hmul2, ← Nat.mul_assoc, ← mmod_l_f, hinv2_mod,
              Nat.one_mul, Nat.mod_eq_of_lt hhalf_lt]
          omega
        -- Helper: for any `k ∈ [1, B]` coprime to `q1, q2` with `u < k * d < 2 * u`, negative reduction `d_new = k * d - u`!
        have hneg_of_k : ∀ k, 1 ≤ k → k ≤ B → k % q1 ≠ 0 → k % q2 ≠ 0 →
            u < k * d → k * d < 2 * u →
            ∃ g1, IsStabilizer u g1 ∧ (g1 * a) % u + (k * d - u) = 1 * u := by
          intro k hk1 hkB hkq1 hkq2 hu_lt hkd_2u
          have hst_k := hst_of_leB k hk1 hkB hkq1 hkq2
          refine ⟨(k * g0) % u, isStabilizer_mul (by omega) hst_k hst_g0, ?_⟩
          have h1 : (((k * g0) % u) * a) % u = (k * ((g0 * a) % u)) % u := by
            rw [mmod_l_f, Nat.mul_assoc, mmod_r_f]
          have hk2 : 2 ≤ k := by
            by_cases hk1' : k = 1
            · subst hk1'; omega
            · omega
          have hsub : k * ((g0 * a) % u) = (k - 2) * u + (2 * u - k * d) := by
            have hkd : k * ((g0 * a) % u) + k * d = k * u := by
              rw [← Nat.mul_add, hx_neg]
            have hk2u : (k - 2) * u + 2 * u = k * u := by
              calc (k - 2) * u + 2 * u = (k - 2 + 2) * u := (Nat.add_mul _ _ _).symm
                _ = k * u := by rw [Nat.sub_add_cancel hk2]
            omega
          rw [h1, hsub, Nat.mul_comm (k - 2) u, Nat.mul_add_mod_self_left,
              Nat.mod_eq_of_lt (by omega), Nat.one_mul]
          omega
        -- Helper: if `k ≤ B` coprime to `q1, q2`, then `k * d ≠ u` (since `gcd(k, u) = 1`)
        have hkd_ne_u : ∀ k, 1 ≤ k → k ≤ B → k % q1 ≠ 0 → k % q2 ≠ 0 → k * d ≠ u := by
          intro k hk1 hkB hkq1 hkq2 heq
          have hk_dvd : k ∣ u := ⟨d, heq.symm⟩
          have hcop_k : Nat.gcd k u = 1 := hcop_lt k hk1 hkB hkq1 hkq2
          have hg : k ∣ Nat.gcd k u := Nat.dvd_gcd (Nat.dvd_refl k) hk_dvd
          rw [hcop_k] at hg
          have hk_le1 := Nat.le_of_dvd (by omega) hg
          have hk_eq1 : k = 1 := by omega
          subst hk_eq1; omega
        -- Bound: `3 * den < num` implies `den * (B + 1) * d ≤ num * u`!
        have h_den_d : den * (B + 1) * d ≤ num * u := by
          have h1 : den * ((B + 1) * d) ≤ den * (3 * u) := Nat.mul_le_mul_left den h3d
          have h2 : den * (3 * u) = (3 * den) * u := by
            rw [← Nat.mul_assoc, Nat.mul_comm den 3]
          have h3 : (3 * den) * u ≤ num * u := Nat.mul_le_mul_right u (by omega)
          rw [Nat.mul_assoc]
          omega
        -- Case 1: `km` is coprime to `q1, q2`
        by_cases hkm_cop : km % q1 ≠ 0 ∧ km % q2 ≠ 0
        · have hkm_lt : km * d < u := by
            have := hkd_ne_u km (by omega) hkm_leB hkm_cop.1 hkm_cop.2
            omega
          rcases hpos_of_k km (by omega) hkm_leB hkm_cop.1 hkm_cop.2 hkm_lt with ⟨g, hst_g, hga⟩
          refine ⟨g, hst_g, ?_⟩
          rw [hga]
          have hy_lt_d : u - km * d < d := by rw [Nat.add_mul, Nat.one_mul] at hkm_hi; omega
          have : den * (B + 1) * (u - km * d) ≤ den * (B + 1) * d :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        · -- Case 2: `km - 1` is coprime to `q1, q2`
          by_cases hkm1_cop : (km - 1) % q1 ≠ 0 ∧ (km - 1) % q2 ≠ 0
          · have hkm1_lt : (km - 1) * d < u := by
              have : (km - 1) * d + d = km * d := by
                calc (km - 1) * d + d = (km - 1) * d + 1 * d := by rw [Nat.one_mul]
                  _ = (km - 1 + 1) * d := (Nat.add_mul _ _ _).symm
                  _ = km * d := by rw [Nat.sub_add_cancel (by omega)]
              omega
            by_cases hkm1_odd : (km - 1) % 2 = 1
            · rcases hpos_half_of_k (km - 1) (by omega) (by omega) hkm1_cop.1 hkm1_cop.2
                hkm1_lt hkm1_odd with ⟨g, hst_g, hga⟩
              refine ⟨g, hst_g, ?_⟩
              rw [hga]
              have hy_le_d : (u - (km - 1) * d) / 2 ≤ d := by
                have h1 : (km - 1) * d + 2 * d = (km + 1) * d := by
                  calc (km - 1) * d + 2 * d = (km - 1 + 2) * d := (Nat.add_mul _ _ _).symm
                    _ = (km + 1) * d := by congr 1; omega
                omega
              have : den * (B + 1) * ((u - (km - 1) * d) / 2) ≤ den * (B + 1) * d :=
                Nat.mul_le_mul_left _ hy_le_d
              omega
            · -- `km - 1` is even
              rcases hpos_of_k (km - 1) (by omega) (by omega) hkm1_cop.1 hkm1_cop.2 hkm1_lt with
                ⟨g, hst_g, hga⟩
              by_cases hwin : den * (B + 1) * (u - (km - 1) * d) ≤ num * u
              · exact ⟨g, hst_g, by rw [hga]; exact hwin⟩
              · -- `num * u < den * (B + 1) * (u - (km - 1) * d)` => `d < u - (km - 1) * d`!
                have hd_lt_y : d < u - (km - 1) * d := by
                  by_cases hle : u - (km - 1) * d ≤ d
                  · have : den * (B + 1) * (u - (km - 1) * d) ≤ den * (B + 1) * d :=
                      Nat.mul_le_mul_left _ hle
                    omega
                  · omega
                -- Note `km + 1 ≤ B` because `B * d ≥ u` and `u - (km - 1) * d > d` implies `km * d < u`?
                -- Wait: `d < u - (km - 1) * d` means `km * d < u`, so `km < B` (since `B * d ≥ u`), so `km + 1 ≤ B`!
                have hkm_lt_B : km < B := by
                  have h1 : (km - 1) * d + d = km * d := by
                    calc (km - 1) * d + d = (km - 1) * d + 1 * d := by rw [Nat.one_mul]
                      _ = (km - 1 + 1) * d := (Nat.add_mul _ _ _).symm
                      _ = km * d := by rw [Nat.sub_add_cancel (by omega)]
                  have hkm_d_lt : km * d < u := by omega
                  by_cases hge : B ≤ km
                  · have : B * d ≤ km * d := Nat.mul_le_mul_right d hge
                    omega
                  · omega
                by_cases hkm_p1_cop : (km + 1) % q1 ≠ 0 ∧ (km + 1) % q2 ≠ 0
                · let d_new := (km + 1) * d - u
                  have hkm1_2d : (km - 1) * d + 2 * d = (km + 1) * d := by
                    calc (km - 1) * d + 2 * d = (km - 1 + 2) * d := (Nat.add_mul _ _ _).symm
                      _ = (km + 1) * d := by congr 1; omega
                  have hd_new_pos : 1 ≤ d_new := by omega
                  have hd_new_lt : d_new < d := by omega
                  have h3d_new : (B + 1) * d_new ≤ 3 * u := by
                    have : (B + 1) * d_new ≤ (B + 1) * d := Nat.mul_le_mul_left (B + 1) (by omega)
                    omega
                  have h2u : (km + 1) * d < 2 * u := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  rcases hneg_of_k (km + 1) (by omega) (by omega) hkm_p1_cop.1 hkm_p1_cop.2
                    hkm_hi h2u with ⟨g1, hst_g1, hg1⟩
                  exact ih d_new hd_new_lt hd_new_pos h3d_new g1 1 hst_g1 hg1
                · -- Both `km` and `km + 1` fail coprimality => `km + 2` IS coprime AND odd!
                  -- Wait: is `km + 2 ≤ B`? Check! If `km + 1 = B`, then `B * d = (km + 1) * d > u`.
                  -- Wait: `(km + 1) * d - u = 2 * d - (u - (km - 1) * d) < d`, and `km + 1 = B` means `B` is NOT coprime to `q1, q2`!
                  -- Wait: if `km + 1 = B`, then `km + 2 = B + 1 > B`!!
                  -- Let's check if `km + 1 = B` is even possible when `d < u - (km - 1) * d` and `km + 1` not coprime!
                  -- If `km + 1 = B`, then `B * d < u + d`, so `(B + 1) * d < u + 2 * d`, so `(B - 1) * d < u`!
                  -- Wait: `u < (km + 1) * d = B * d < (B + 1) * d` => `u / d = B - 1` => `(B + 1) * d = (km + 2) * d < u + 2 * d`!
                  -- Then `u - (km - 1) * d = u - (B - 2) * d < 2 * d`!
                  -- And `B * d < u + d`, so `(B + 1) * d < u + 2 * d` => `(B - 1) * d < u`!
                  -- So `(B + 1) * (2 * d) < 2 * u + 4 * d < 3 * u` (for `B ≥ 8`), SO `den * (B + 1) * (u - (km - 1) * d) < 3 * den * u < num * u`!!
                  -- CONTRADICTION WITH `hwin`!!
                  have hkm_p2_leB : km + 2 ≤ B := by
                    by_cases hge : B < km + 2
                    · exfalso
                      have hkm_eq : km + 1 = B := by omega
                      have hBd_lt : (B - 1) * d < u := by
                        have : (B - 1) * d = km * d := by congr 1; omega
                        have h1 : (km - 1) * d + d = km * d := by
                          calc (km - 1) * d + d = (km - 1) * d + 1 * d := by rw [Nat.one_mul]
                            _ = (km - 1 + 1) * d := (Nat.add_mul _ _ _).symm
                            _ = km * d := by rw [Nat.sub_add_cancel (by omega)]
                        omega
                      have h2d : (B + 1) * (2 * d) ≤ 3 * u := by
                        have h1 : (B - 1) * d ≤ u := by omega
                        have h2 : 3 * (B - 1) * d ≤ 3 * u := by
                          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 h1
                        have h3 : 2 * (B + 1) ≤ 3 * (B - 1) := by omega
                        have h4 : (2 * (B + 1)) * d ≤ (3 * (B - 1)) * d := Nat.mul_le_mul_right d h3
                        have hL : (B + 1) * (2 * d) = (2 * (B + 1)) * d := by
                          rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 2]
                        omega
                      have hy_lt_2d : u - (km - 1) * d < 2 * d := by
                        have h1 : (km - 1) * d + 2 * d = (km + 1) * d := by
                          calc (km - 1) * d + 2 * d = (km - 1 + 2) * d := (Nat.add_mul _ _ _).symm
                            _ = (km + 1) * d := by congr 1; omega
                        omega
                      have hwin' : den * (B + 1) * (u - (km - 1) * d) ≤ num * u := by
                        have h1 : den * (B + 1) * (u - (km - 1) * d) ≤ den * ((B + 1) * (2 * d)) := by
                          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left den (Nat.mul_le_mul_left (B + 1) (by omega))
                        have h2 : den * ((B + 1) * (2 * d)) ≤ den * (3 * u) := Nat.mul_le_mul_left den h2d
                        have h3 : den * (3 * u) = (3 * den) * u := by rw [← Nat.mul_assoc, Nat.mul_comm den 3]
                        have h4 : (3 * den) * u ≤ num * u := Nat.mul_le_mul_right u (by omega)
                        omega
                      exact hwin hwin'
                    · omega
                  have hkm_p2_cop : (km + 2) % q1 ≠ 0 ∧ (km + 2) % q2 ≠ 0 := by
                    rcases pick_coprime_triple_f hq1 hq1_3 hq2 hq2_3
                      (by rw [Nat.mod_eq_of_lt (by omega)]; omega : 1 % q1 ≠ 0)
                      (by rw [Nat.mod_eq_of_lt (by omega)]; omega : 1 % q2 ≠ 0) (k0 := km) with
                      h | h | h
                    · exact absurd h hkm_cop
                    · exact absurd h hkm_p1_cop
                    · exact h
                  -- `km + 2` is odd (since `km - 1` is even), so `(km + 2) * d - u` is EVEN!
                  have hkm_p2_odd : (km + 2) % 2 = 1 := by omega
                  have hkm2_gt_u : u < (km + 2) * d := by
                    have : (km + 1) * d ≤ (km + 2) * d := Nat.mul_le_mul_right d (by omega)
                    omega
                  have hkm2_lt_2u : (km + 2) * d < 2 * u := by
                    have : (km + 2) * d = (km + 1) * d + d := by
                      calc (km + 2) * d = ((km + 1) + 1) * d := by congr 1
                        _ = (km + 1) * d + 1 * d := Nat.add_mul _ _ _
                        _ = (km + 1) * d + d := by rw [Nat.one_mul]
                    have : (km + 1) * d = km * d + d := by rw [Nat.add_mul, Nat.one_mul]
                    have : 2 * d < u := by
                      have : 9 * d ≤ (B + 1) * d := Nat.mul_le_mul_right d (by omega)
                      omega
                    omega
                  rcases hneg_of_k (km + 2) (by omega) hkm_p2_leB hkm_p2_cop.1 hkm_p2_cop.2
                    hkm2_gt_u hkm2_lt_2u with ⟨g1, hst_g1, hg1⟩
                  -- Now strip factor of 2 via `2⁻¹`: `d_new = ((km + 2) * d - u) / 2 < d`!
                  have heven_diff : ((km + 2) * d - u) % 2 = 0 := by
                    have h1 : ((km + 2) * d) % 2 = 1 := by rw [Nat.mul_mod, hkm_p2_odd, hd_odd]
                    omega
                  let d_new := ((km + 2) * d - u) / 2
                  have hkm1_3d : (km - 1) * d + 3 * d = (km + 2) * d := by
                    calc (km - 1) * d + 3 * d = (km - 1 + 3) * d := (Nat.add_mul _ _ _).symm
                      _ = (km + 2) * d := by congr 1; omega
                  have hd_new_pos : 1 ≤ d_new := by omega
                  have hd_new_lt : d_new < d := by omega
                  have h3d_new : (B + 1) * d_new ≤ 3 * u := by
                    have : (B + 1) * d_new ≤ (B + 1) * d := Nat.mul_le_mul_left (B + 1) (by omega)
                    omega
                  rcases isStabilizer_inv (by omega) hst2 with ⟨inv2, hst_inv2, hinv2_mod⟩
                  let g2 := (inv2 * g1) % u
                  have hst_g2 : IsStabilizer u g2 := isStabilizer_mul (by omega) hst_inv2 hst_g1
                  have hg2a : (g2 * a) % u + d_new = 1 * u := by
                    have h1 : (g2 * a) % u = (inv2 * ((g1 * a) % u)) % u := by
                      change (((inv2 * g1) % u) * a) % u = _
                      rw [mmod_l_f, Nat.mul_assoc, mmod_r_f]
                    have hmul2 : (2 * (u - d_new)) % u = (g1 * a) % u := by
                      have hdiff_lt_u : (km + 2) * d - u < u := by omega
                      have heq : 2 * (u - d_new) = u + (u - ((km + 2) * d - u)) := by omega
                      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                      rw [Nat.one_mul] at hg1; omega
                    have hval : (inv2 * ((g1 * a) % u)) % u = u - d_new := by
                      rw [← hmul2, mmod_r_f, ← Nat.mul_assoc, ← mmod_l_f, hinv2_mod,
                          Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
                    rw [h1, hval, Nat.one_mul]; omega
                  exact ih d_new hd_new_lt hd_new_pos h3d_new g2 1 hst_g2 hg2a
          · -- Case 3: BOTH `km` and `km - 1` fail coprimality => BOTH `km - 2` and `km + 1` ARE coprime!
            have hkm2_cop : (km - 2) % q1 ≠ 0 ∧ (km - 2) % q2 ≠ 0 := by
              rcases pick_coprime_triple_f hq1 hq1_3 hq2 hq2_3
                (by rw [Nat.mod_eq_of_lt (by omega)]; omega : 1 % q1 ≠ 0)
                (by rw [Nat.mod_eq_of_lt (by omega)]; omega : 1 % q2 ≠ 0) (k0 := km - 2) with
                h | h | h
              · exact h
              · have heq : km - 2 + 1 = km - 1 := by omega
                rw [heq] at h; exact absurd h hkm1_cop
              · have heq : km - 2 + 2 * 1 = km := by omega
                rw [heq] at h; exact absurd h hkm_cop
            have hkm_p1_cop : (km + 1) % q1 ≠ 0 ∧ (km + 1) % q2 ≠ 0 := by
              rcases pick_coprime_triple_f hq1 hq1_3 hq2 hq2_3
                (by rw [Nat.mod_eq_of_lt (by omega)]; omega : 1 % q1 ≠ 0)
                (by rw [Nat.mod_eq_of_lt (by omega)]; omega : 1 % q2 ≠ 0) (k0 := km - 1) with
                h | h | h
              · exact absurd h hkm1_cop
              · have heq : km - 1 + 1 = km := by omega
                rw [heq] at h; exact absurd h hkm_cop
              · have heq : km - 1 + 2 * 1 = km + 1 := by omega
                rw [heq] at h; exact h
            have hkm2_lt : (km - 2) * d < u := by
              have : (km - 2) * d + 2 * d = km * d := by
                calc (km - 2) * d + 2 * d = (km - 2 + 2) * d := (Nat.add_mul _ _ _).symm
                  _ = km * d := by rw [Nat.sub_add_cancel (by omega)]
              omega
            by_cases hkm2_odd : (km - 2) % 2 = 1
            · rcases hpos_half_of_k (km - 2) (by omega) (by omega) hkm2_cop.1 hkm2_cop.2
                hkm2_lt hkm2_odd with ⟨g, hst_g, hga⟩
              by_cases hwin : den * (B + 1) * ((u - (km - 2) * d) / 2) ≤ num * u
              · exact ⟨g, hst_g, by rw [hga]; exact hwin⟩
              · -- `d < (u - (km - 2) * d) / 2` => `2 * d < u - (km - 2) * d` => `km * d < u`, so `km + 1 ≤ B`!
                have hd_lt_y : d < (u - (km - 2) * d) / 2 := by
                  by_cases hle : (u - (km - 2) * d) / 2 ≤ d
                  · have : den * (B + 1) * ((u - (km - 2) * d) / 2) ≤ den * (B + 1) * d :=
                      Nat.mul_le_mul_left _ hle
                    omega
                  · omega
                have hkm2_2d : (km - 2) * d + 2 * d = km * d := by
                  calc (km - 2) * d + 2 * d = (km - 2 + 2) * d := (Nat.add_mul _ _ _).symm
                    _ = km * d := by rw [Nat.sub_add_cancel (by omega)]
                have hkm2_3d : (km - 2) * d + 3 * d = (km + 1) * d := by
                  calc (km - 2) * d + 3 * d = (km - 2 + 3) * d := (Nat.add_mul _ _ _).symm
                    _ = (km + 1) * d := by congr 1; omega
                have hkm_lt_B : km < B := by
                  by_cases hge : B ≤ km
                  · have : B * d ≤ km * d := Nat.mul_le_mul_right d hge
                    omega
                  · omega
                let d_new := (km + 1) * d - u
                have hd_new_pos : 1 ≤ d_new := by omega
                have hd_new_lt : d_new < d := by omega
                have h3d_new : (B + 1) * d_new ≤ 3 * u := by
                  have : (B + 1) * d_new ≤ (B + 1) * d := Nat.mul_le_mul_left (B + 1) (by omega)
                  omega
                have h2u : (km + 1) * d < 2 * u := by
                  rw [Nat.add_mul, Nat.one_mul]; omega
                rcases hneg_of_k (km + 1) (by omega) (by omega) hkm_p1_cop.1 hkm_p1_cop.2
                  hkm_hi h2u with ⟨g1, hst_g1, hg1⟩
                exact ih d_new hd_new_lt hd_new_pos h3d_new g1 1 hst_g1 hg1
            · -- `km - 2` is even => `km + 1` is odd!
              -- Wait: check if `km = B` (so `km + 1 = B + 1 > B`)!
              -- If `km = B`, then `B * d ≤ u` AND `u ≤ B * d` => `u = B * d`!
              -- Wait: if `u = B * d`, then `u - (km - 2) * d = 2 * d`, so `km - 2` gives `y = 2 * d`!
              -- Since `(B + 1) * (2 * d) = 2 * (B + 1) * d = 2 * u + 2 * d < 3 * u` (for `B ≥ 8`),
              -- `km - 2` ALREADY WINS DIRECTLY!
              by_cases hkm_eqB : km = B
              · rcases hpos_of_k (km - 2) (by omega) (by omega) hkm2_cop.1 hkm2_cop.2 hkm2_lt with
                  ⟨g, hst_g, hga⟩
                refine ⟨g, hst_g, ?_⟩
                rw [hga]
                have hu_eq : u = B * d := by rw [hkm_eqB] at hkm_lo; omega
                have hy_eq : u - (km - 2) * d = 2 * d := by
                  have h1 : (km - 2) * d + 2 * d = km * d := by
                    calc (km - 2) * d + 2 * d = (km - 2 + 2) * d := (Nat.add_mul _ _ _).symm
                      _ = km * d := by rw [Nat.sub_add_cancel (by omega)]
                  have h2 : km * d = u := by rw [hkm_eqB]; omega
                  omega
                rw [hy_eq]
                have h2d : (B + 1) * (2 * d) ≤ 3 * u := by
                  have hL : (B + 1) * (2 * d) = 2 * (B * d) + 2 * d := by
                    calc (B + 1) * (2 * d) = B * (2 * d) + 1 * (2 * d) := Nat.add_mul B 1 (2 * d)
                      _ = 2 * (B * d) + 2 * d := by rw [Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
                  have h2d_le : 2 * d ≤ B * d := Nat.mul_le_mul_right d (by omega)
                  omega
                have h1 : den * ((B + 1) * (2 * d)) ≤ den * (3 * u) := Nat.mul_le_mul_left den h2d
                have h2 : den * (3 * u) = (3 * den) * u := by rw [← Nat.mul_assoc, Nat.mul_comm den 3]
                have h3 : (3 * den) * u ≤ num * u := Nat.mul_le_mul_right u (by omega)
                rw [Nat.mul_assoc]; omega
              · have hkm_p1_leB : km + 1 ≤ B := by omega
                have hkm_p1_odd : (km + 1) % 2 = 1 := by omega
                have h2u : (km + 1) * d < 2 * u := by
                  rw [Nat.add_mul, Nat.one_mul]; omega
                rcases hneg_of_k (km + 1) (by omega) hkm_p1_leB hkm_p1_cop.1 hkm_p1_cop.2
                  hkm_hi h2u with ⟨g1, hst_g1, hg1⟩
                have heven_diff : ((km + 1) * d - u) % 2 = 0 := by
                  have h1 : ((km + 1) * d) % 2 = 1 := by rw [Nat.mul_mod, hkm_p1_odd, hd_odd]
                  omega
                let d_new := ((km + 1) * d - u) / 2
                have hdiff_le_d : (km + 1) * d - u ≤ d := by
                  rw [Nat.add_mul, Nat.one_mul]; omega
                have hdiff_lt_d : (km + 1) * d - u < d := by omega
                have hd_new_pos : 1 ≤ d_new := by omega
                have hd_new_lt : d_new < d := by omega
                have h3d_new : (B + 1) * d_new ≤ 3 * u := by
                  have : (B + 1) * d_new ≤ (B + 1) * d := Nat.mul_le_mul_left (B + 1) (by omega)
                  omega
                rcases isStabilizer_inv (by omega) hst2 with ⟨inv2, hst_inv2, hinv2_mod⟩
                let g2 := (inv2 * g1) % u
                have hst_g2 : IsStabilizer u g2 := isStabilizer_mul (by omega) hst_inv2 hst_g1
                have hg2a : (g2 * a) % u + d_new = 1 * u := by
                  have h1 : (g2 * a) % u = (inv2 * ((g1 * a) % u)) % u := by
                    change (((inv2 * g1) % u) * a) % u = _
                    rw [mmod_l_f, Nat.mul_assoc, mmod_r_f]
                  have hmul2 : (2 * (u - d_new)) % u = (g1 * a) % u := by
                    have h2d : 2 * d_new = (km + 1) * d - u := by
                      show 2 * (((km + 1) * d - u) / 2) = (km + 1) * d - u
                      omega
                    have heq : 2 * (u - d_new) = u + (u - ((km + 1) * d - u)) := by omega
                    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                    rw [Nat.one_mul] at hg1; omega
                  have hval : (inv2 * ((g1 * a) % u)) % u = u - d_new := by
                    rw [← hmul2, mmod_r_f, ← Nat.mul_assoc, ← mmod_l_f, hinv2_mod,
                        Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
                  rw [h1, hval, Nat.one_mul]; omega
                exact ih d_new hd_new_lt hd_new_pos h3d_new g2 1 hst_g2 hg2a



/-! ### Section 3: Unified Two-Prime Cascade Step (`4 * u` & `(27 / 8) * u`) -/

private theorem coprime_complement_M_f {q1 q2 v1' v2' M h1 h_neg0 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hM_gt1 : 1 < M) (hM_eq : M = q1 ^ v1' * q2 ^ v2')
    (hh1_cop : Nat.gcd h1 M = 1) (hhn0_cop : Nat.gcd h_neg0 M = 1)
    (hsum : h_neg0 + h1 = M)
    (hhn0_fail : ¬ (h_neg0 % q1 ≠ 0 ∧ h_neg0 % q2 ≠ 0)) :
    h1 % q1 ≠ 0 ∧ h1 % q2 ≠ 0 := by
  have hdvd_M_not : ∀ {p k : Nat}, IsPrime p → 3 ≤ p → p ∣ M → Nat.gcd k M = 1 → k % p ≠ 0 := by
    intro p k hp hp3 hpM hkM h0
    have hpk : p ∣ k := Nat.dvd_of_mod_eq_zero h0
    have hpg : p ∣ Nat.gcd k M := Nat.dvd_gcd hpk hpM
    rw [hkM] at hpg
    have := Nat.le_of_dvd (by omega) hpg
    omega
  have hdvd_pow_pos : ∀ (p : Nat) {e : Nat}, 1 ≤ e → p ∣ p ^ e := by
    intro p e he
    cases e with
    | zero => omega
    | succ m => exact ⟨p ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hp_not_dvd_pow : ∀ {p r e : Nat}, IsPrime p → IsPrime r → p ≠ r → ¬ (p ∣ r ^ e) := by
    intro p r e hp hr hne
    induction e with
    | zero =>
      intro hd
      rw [Nat.pow_zero] at hd
      have := Nat.le_of_dvd (by omega) hd
      have := hp.1
      omega
    | succ m ih =>
      intro hd
      rw [Nat.pow_succ] at hd
      have hpr_not : ¬ (p ∣ r) := by
        intro hpr
        rcases hr.2 p hpr with h1 | hpeq
        · have := hp.1; omega
        · exact hne hpeq
      have hcop : Nat.gcd p r = 1 := by rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp hpr_not
      rw [Nat.mul_comm] at hd
      exact ih (dvd_of_dvd_mul_left_f hcop hd)
  have hnot_both0 : ¬ (v1' = 0 ∧ v2' = 0) := by
    rintro ⟨rfl, rfl⟩; simp at hM_eq; omega
  have h1_or_2 : 1 ≤ v1' ∨ 1 ≤ v2' := by omega
  rcases h1_or_2 with hv1 | hv2
  · have hq1_M : q1 ∣ M := by
      rw [hM_eq]
      exact Nat.dvd_trans (hdvd_pow_pos q1 hv1) (Nat.dvd_mul_right _ _)
    have hh1_q1 : h1 % q1 ≠ 0 := hdvd_M_not hq1 hq1_3 hq1_M hh1_cop
    have hhn0_q1 : h_neg0 % q1 ≠ 0 := hdvd_M_not hq1 hq1_3 hq1_M hhn0_cop
    have hhn0_q2 : h_neg0 % q2 = 0 := by
      by_cases h : h_neg0 % q2 = 0
      · exact h
      · exact absurd ⟨hhn0_q1, h⟩ hhn0_fail
    have hv2_0 : v2' = 0 := by
      by_cases hv2' : 1 ≤ v2'
      · have hq2_M : q2 ∣ M := by
          rw [hM_eq]
          exact Nat.dvd_trans (hdvd_pow_pos q2 hv2') (Nat.dvd_mul_left _ _)
        exact absurd hhn0_q2 (hdvd_M_not hq2 hq2_3 hq2_M hhn0_cop)
      · omega
    have hq2_nM : ¬ (q2 ∣ M) := by
      rw [hM_eq, hv2_0, Nat.pow_zero, Nat.mul_one]
      exact hp_not_dvd_pow hq2 hq1 (Ne.symm hq_ne)
    refine ⟨hh1_q1, ?_⟩
    intro hh1_q2
    exact hq2_nM (hsum ▸ Nat.dvd_add (Nat.dvd_of_mod_eq_zero hhn0_q2) (Nat.dvd_of_mod_eq_zero hh1_q2))
  · have hq2_M : q2 ∣ M := by
      rw [hM_eq]
      exact Nat.dvd_trans (hdvd_pow_pos q2 hv2) (Nat.dvd_mul_left _ _)
    have hh1_q2 : h1 % q2 ≠ 0 := hdvd_M_not hq2 hq2_3 hq2_M hh1_cop
    have hhn0_q2 : h_neg0 % q2 ≠ 0 := hdvd_M_not hq2 hq2_3 hq2_M hhn0_cop
    have hhn0_q1 : h_neg0 % q1 = 0 := by
      by_cases h : h_neg0 % q1 = 0
      · exact h
      · exact absurd ⟨h, hhn0_q2⟩ hhn0_fail
    have hv1_0 : v1' = 0 := by
      by_cases hv1' : 1 ≤ v1'
      · have hq1_M : q1 ∣ M := by
          rw [hM_eq]
          exact Nat.dvd_trans (hdvd_pow_pos q1 hv1') (Nat.dvd_mul_right _ _)
        exact absurd hhn0_q1 (hdvd_M_not hq1 hq1_3 hq1_M hhn0_cop)
      · omega
    have hq1_nM : ¬ (q1 ∣ M) := by
      rw [hM_eq, hv1_0, Nat.pow_zero, Nat.one_mul]
      exact hp_not_dvd_pow hq1 hq2 hq_ne
    refine ⟨?_, hh1_q2⟩
    intro hh1_q1
    exact hq1_nM (hsum ▸ Nat.dvd_add (Nat.dvd_of_mod_eq_zero hhn0_q1) (Nat.dvd_of_mod_eq_zero hh1_q1))

private theorem pos_step_pos_f {u a M g0 c0 d0 hv : Nat}
    (hu15 : 15 ≤ u) (hM2 : 2 ≤ M) (hst_g0 : IsStabilizer u g0)
    (heq : M * ((g0 * a) % u) = c0 * u + d0) (_hd0 : 1 ≤ d0)
    (hst_hv : IsStabilizer u (hv % u)) (hhc : (hv * c0) % M = 1) (hlt_Mu : u + hv * d0 < M * u) :
    ∃ g, IsStabilizer u g ∧ (g * a) % u = (u + hv * d0) / M := by
  have hdiv_hc : M * ((hv * c0) / M) + 1 = hv * c0 := by
    have := Nat.div_add_mod (hv * c0) M; rw [hhc] at this; exact this
  have hM_dvd : M ∣ u + hv * d0 := by
    have h1 : M * (hv * ((g0 * a) % u)) = (hv * c0) * u + hv * d0 := by
      calc M * (hv * ((g0 * a) % u)) = hv * (M * ((g0 * a) % u)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm M hv, Nat.mul_assoc]
        _ = hv * (c0 * u + d0) := by rw [heq]
        _ = hv * (c0 * u) + hv * d0 := Nat.mul_add _ _ _
        _ = (hv * c0) * u + hv * d0 := by rw [Nat.mul_assoc]
    have h2 : M * (hv * ((g0 * a) % u)) = M * (((hv * c0) / M) * u) + (u + hv * d0) := by
      calc M * (hv * ((g0 * a) % u)) = (hv * c0) * u + hv * d0 := h1
        _ = (M * ((hv * c0) / M) + 1) * u + hv * d0 := by rw [hdiv_hc]
        _ = M * (((hv * c0) / M) * u) + (u + hv * d0) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
    have hle : M * (((hv * c0) / M) * u) ≤ M * (hv * ((g0 * a) % u)) := by omega
    have hsub : u + hv * d0 = M * (hv * ((g0 * a) % u) - ((hv * c0) / M) * u) := by
      rw [Nat.mul_sub]; omega
    exact ⟨_, hsub⟩
  let y := (u + hv * d0) / M
  have hMy : M * y = u + hv * d0 := Nat.mul_div_cancel' hM_dvd
  have hy_lt_u : y < u := by
    by_cases hge : u ≤ y
    · have : M * u ≤ M * y := Nat.mul_le_mul_left M hge
      omega
    · omega
  have hhv_x : hv * ((g0 * a) % u) = ((hv * c0) / M) * u + y := by
    have h1 : M * (hv * ((g0 * a) % u)) = M * (((hv * c0) / M) * u + y) := by
      calc M * (hv * ((g0 * a) % u)) = (hv * c0) * u + hv * d0 := by
            calc M * (hv * ((g0 * a) % u)) = hv * (M * ((g0 * a) % u)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm M hv, Nat.mul_assoc]
              _ = hv * (c0 * u + d0) := by rw [heq]
              _ = (hv * c0) * u + hv * d0 := by rw [Nat.mul_add, Nat.mul_assoc]
        _ = (M * ((hv * c0) / M) + 1) * u + hv * d0 := by rw [hdiv_hc]
        _ = M * (((hv * c0) / M) * u) + (u + hv * d0) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
        _ = M * (((hv * c0) / M) * u) + M * y := by rw [hMy]
        _ = M * (((hv * c0) / M) * u + y) := (Nat.mul_add _ _ _).symm
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
  refine ⟨((hv % u) * g0) % u, isStabilizer_mul (by omega) hst_hv hst_g0, ?_⟩
  have h1 : ((((hv % u) * g0) % u) * a) % u = (hv * ((g0 * a) % u)) % u := by
    rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
  rw [h1, hhv_x, Nat.mul_comm ((hv * c0) / M) u, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hy_lt_u]

private theorem pos_step_neg_f {u a M g0 c0 d0 hv : Nat}
    (hu15 : 15 ≤ u) (hM2 : 2 ≤ M) (hst_g0 : IsStabilizer u g0)
    (heq : M * ((g0 * a) % u) = c0 * u + d0) (_hd0 : 1 ≤ d0)
    (hst_hv : IsStabilizer u (hv % u)) (hhc : (hv * c0) % M = M - 1) :
    (hv * d0 < u → ∃ g1, IsStabilizer u g1 ∧ (g1 * a) % u + (u - hv * d0) / M = 1 * u) ∧
    (u ≤ hv * d0 → hv * d0 - u < M * u → ∃ g, IsStabilizer u g ∧ (g * a) % u = (hv * d0 - u) / M) := by
  have hdiv_hc : M * ((hv * c0) / M + 1) = hv * c0 + 1 := by
    have := Nat.div_add_mod (hv * c0) M; rw [hhc] at this
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hM_mul : M * (hv * ((g0 * a) % u)) + u = M * (((hv * c0) / M + 1) * u) + hv * d0 := by
    calc M * (hv * ((g0 * a) % u)) + u
        = (hv * c0) * u + hv * d0 + u := by
          have : M * (hv * ((g0 * a) % u)) = (hv * c0) * u + hv * d0 := by
            calc M * (hv * ((g0 * a) % u)) = hv * (M * ((g0 * a) % u)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm M hv, Nat.mul_assoc]
              _ = hv * (c0 * u + d0) := by rw [heq]
              _ = (hv * c0) * u + hv * d0 := by rw [Nat.mul_add, Nat.mul_assoc]
          rw [this]
      _ = (hv * c0 + 1) * u + hv * d0 := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ = (M * ((hv * c0) / M + 1)) * u + hv * d0 := by rw [hdiv_hc]
      _ = M * (((hv * c0) / M + 1) * u) + hv * d0 := by rw [Nat.mul_assoc]
  constructor
  · intro hlt
    have hM_dvd : M ∣ u - hv * d0 := by
      have hsub : M * (((hv * c0) / M + 1) * u - hv * ((g0 * a) % u)) = u - hv * d0 := by
        rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    let dn := (u - hv * d0) / M
    have hMdn : M * dn = u - hv * d0 := Nat.mul_div_cancel' hM_dvd
    have hdn_lt_u : dn < u :=
      Nat.lt_of_lt_of_le (Nat.div_lt_self (by omega) (by omega)) (by omega)
    have hhv_x : hv * ((g0 * a) % u) + dn = ((hv * c0) / M + 1) * u := by
      have h1 : M * (hv * ((g0 * a) % u) + dn) = M * (((hv * c0) / M + 1) * u) := by
        rw [Nat.mul_add, hMdn]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
    refine ⟨((hv % u) * g0) % u, isStabilizer_mul (by omega) hst_hv hst_g0, ?_⟩
    have h1 : ((((hv % u) * g0) % u) * a) % u = (hv * ((g0 * a) % u)) % u := by
      rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
    have hsub : hv * ((g0 * a) % u) = ((hv * c0) / M) * u + (u - dn) := by
      rw [Nat.add_mul, Nat.one_mul] at hhv_x; omega
    have hdn_pos : 1 ≤ dn := by
      by_cases hz : dn = 0
      · rw [hz, Nat.mul_zero] at hMdn; omega
      · exact Nat.pos_of_ne_zero hz
    rw [h1, hsub, Nat.mul_comm ((hv * c0) / M) u, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (by omega), Nat.one_mul]
    omega
  · intro hge hlt_Mu
    have hM_dvd : M ∣ hv * d0 - u := by
      have hsub : M * (hv * ((g0 * a) % u) - ((hv * c0) / M + 1) * u) = hv * d0 - u := by
        rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    let y := (hv * d0 - u) / M
    have hMy : M * y = hv * d0 - u := Nat.mul_div_cancel' hM_dvd
    have hy_lt_u : y < u := by
      by_cases hge' : u ≤ y
      · have : M * u ≤ M * y := Nat.mul_le_mul_left M hge'
        omega
      · omega
    have hhv_x : hv * ((g0 * a) % u) = ((hv * c0) / M + 1) * u + y := by
      have h1 : M * (hv * ((g0 * a) % u)) = M * (((hv * c0) / M + 1) * u + y) := by
        rw [Nat.mul_add, hMy]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
    refine ⟨((hv % u) * g0) % u, isStabilizer_mul (by omega) hst_hv hst_g0, ?_⟩
    have h1 : ((((hv % u) * g0) % u) * a) % u = (hv * ((g0 * a) % u)) % u := by
      rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
    rw [h1, hhv_x, Nat.mul_comm ((hv * c0) / M + 1) u, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hy_lt_u]

private theorem neg_step_pos_f {u a M g0 c0 d0 hv : Nat}
    (hu15 : 15 ≤ u) (ha1 : 1 ≤ a) (hau : a < u)
    (hM2 : 2 ≤ M) (hst_g0 : IsStabilizer u g0)
    (heq : M * ((g0 * a) % u) + d0 = c0 * u) (_hd0 : 1 ≤ d0)
    (hst_hv : IsStabilizer u (hv % u)) (hhc : (hv * c0) % M = 1) :
    (hv * d0 < u → ∃ g, IsStabilizer u g ∧ (g * a) % u = (u - hv * d0) / M) ∧
    (u ≤ hv * d0 → hv * d0 - u < M * u →
      ∃ g1, IsStabilizer u g1 ∧ (g1 * a) % u + (hv * d0 - u) / M = 1 * u) := by
  have hdiv_hc : M * ((hv * c0) / M) + 1 = hv * c0 := by
    have := Nat.div_add_mod (hv * c0) M; rw [hhc] at this; exact this
  have hM_mul : M * (hv * ((g0 * a) % u)) + hv * d0 = M * (((hv * c0) / M) * u) + u := by
    calc M * (hv * ((g0 * a) % u)) + hv * d0
        = hv * (M * ((g0 * a) % u) + d0) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm M hv, Nat.mul_assoc]
      _ = (hv * c0) * u := by rw [heq, Nat.mul_assoc]
      _ = (M * ((hv * c0) / M) + 1) * u := by rw [hdiv_hc]
      _ = M * (((hv * c0) / M) * u) + u := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  constructor
  · intro hlt
    have hM_dvd : M ∣ u - hv * d0 := by
      have hsub : M * (hv * ((g0 * a) % u) - ((hv * c0) / M) * u) = u - hv * d0 := by
        rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    let y := (u - hv * d0) / M
    have hMy : M * y = u - hv * d0 := Nat.mul_div_cancel' hM_dvd
    have hy_lt_u : y < u :=
      Nat.lt_of_lt_of_le (Nat.div_lt_self (by omega) (by omega)) (by omega)
    have hhv_x : hv * ((g0 * a) % u) = ((hv * c0) / M) * u + y := by
      have h1 : M * (hv * ((g0 * a) % u)) = M * (((hv * c0) / M) * u + y) := by
        rw [Nat.mul_add, hMy]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
    refine ⟨((hv % u) * g0) % u, isStabilizer_mul (by omega) hst_hv hst_g0, ?_⟩
    have h1 : ((((hv % u) * g0) % u) * a) % u = (hv * ((g0 * a) % u)) % u := by
      rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
    rw [h1, hhv_x, Nat.mul_comm ((hv * c0) / M) u, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hy_lt_u]
  · intro hge hlt_Mu
    have hM_dvd : M ∣ hv * d0 - u := by
      have hsub : M * (((hv * c0) / M) * u - hv * ((g0 * a) % u)) = hv * d0 - u := by
        rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    let dn := (hv * d0 - u) / M
    have hMdn : M * dn = hv * d0 - u := Nat.mul_div_cancel' hM_dvd
    have hdn_lt_u : dn < u := by
      by_cases hge' : u ≤ dn
      · have : M * u ≤ M * dn := Nat.mul_le_mul_left M hge'
        omega
      · omega
    have hhv_x : hv * ((g0 * a) % u) + dn = ((hv * c0) / M) * u := by
      have h1 : M * (hv * ((g0 * a) % u) + dn) = M * (((hv * c0) / M) * u) := by
        rw [Nat.mul_add, hMdn]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
    have hdn_pos : 1 ≤ dn := by
      by_cases hz : dn = 0
      · rw [hz, Nat.mul_zero] at hMdn
        -- `hv * d0 = u` implies `M * (hv * x0) = M * ((hv * c0 / M) * u)`, so `u ∣ hv * x0`!
        have h0 : ((((hv % u) * g0) % u) * a) % u = 0 := by
          have h1 : ((((hv % u) * g0) % u) * a) % u = (hv * ((g0 * a) % u)) % u := by
            rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
          rw [h1, show hv * ((g0 * a) % u) = ((hv * c0) / M) * u by omega,
              Nat.mul_mod_left]
        have hst_all := isStabilizer_mul (by omega) hst_hv hst_g0
        exact absurd h0 (coprime_mul_mod_ne_zero_f (by omega) hst_all.2.2.1 ha1 hau)
      · exact Nat.pos_of_ne_zero hz
    have hq_pos : 1 ≤ (hv * c0) / M := by
      by_cases hz : (hv * c0) / M = 0
      · rw [hz, Nat.zero_mul] at hhv_x; omega
      · exact Nat.pos_of_ne_zero hz
    refine ⟨((hv % u) * g0) % u, isStabilizer_mul (by omega) hst_hv hst_g0, ?_⟩
    have h1 : ((((hv % u) * g0) % u) * a) % u = (hv * ((g0 * a) % u)) % u := by
      rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
    have hsub : hv * ((g0 * a) % u) = ((hv * c0) / M - 1) * u + (u - dn) := by
      have h2 : ((hv * c0) / M - 1) * u + u = ((hv * c0) / M) * u := by
        calc ((hv * c0) / M - 1) * u + u = ((hv * c0) / M - 1) * u + 1 * u := by rw [Nat.one_mul]
          _ = ((hv * c0) / M - 1 + 1) * u := (Nat.add_mul _ _ _).symm
          _ = ((hv * c0) / M) * u := by rw [Nat.sub_add_cancel hq_pos]
      omega
    rw [h1, hsub, Nat.mul_comm ((hv * c0) / M - 1) u, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (by omega), Nat.one_mul]
    omega

private theorem neg_step_neg_f {u a M g0 c0 d0 hv : Nat}
    (hu15 : 15 ≤ u) (hM2 : 2 ≤ M) (hst_g0 : IsStabilizer u g0)
    (heq : M * ((g0 * a) % u) + d0 = c0 * u) (_hd0 : 1 ≤ d0)
    (hst_hv : IsStabilizer u (hv % u)) (hhc : (hv * c0) % M = M - 1) (hlt_Mu : u + hv * d0 < M * u) :
    ∃ g1, IsStabilizer u g1 ∧ (g1 * a) % u + (u + hv * d0) / M = 1 * u := by
  have hdiv_hc : M * ((hv * c0) / M + 1) = hv * c0 + 1 := by
    have := Nat.div_add_mod (hv * c0) M; rw [hhc] at this
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hM_mul : M * (hv * ((g0 * a) % u)) + (u + hv * d0) = M * (((hv * c0) / M + 1) * u) := by
    calc M * (hv * ((g0 * a) % u)) + (u + hv * d0)
        = (M * (hv * ((g0 * a) % u)) + hv * d0) + u := by omega
      _ = hv * (M * ((g0 * a) % u) + d0) + u := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm M hv, Nat.mul_assoc]
      _ = (hv * c0 + 1) * u := by rw [heq, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
      _ = M * (((hv * c0) / M + 1) * u) := by rw [← hdiv_hc, Nat.mul_assoc]
  have hM_dvd : M ∣ u + hv * d0 := by
    have hsub : M * (((hv * c0) / M + 1) * u - hv * ((g0 * a) % u)) = u + hv * d0 := by
      rw [Nat.mul_sub]; omega
    exact ⟨_, hsub.symm⟩
  let dn := (u + hv * d0) / M
  have hMdn : M * dn = u + hv * d0 := Nat.mul_div_cancel' hM_dvd
  have hdn_lt_u : dn < u := by
    by_cases hge : u ≤ dn
    · have : M * u ≤ M * dn := Nat.mul_le_mul_left M hge
      omega
    · omega
  have hdn_pos : 1 ≤ dn := by
    by_cases hz : dn = 0
    · rw [hz, Nat.mul_zero] at hMdn; omega
    · exact Nat.pos_of_ne_zero hz
  have hhv_x : hv * ((g0 * a) % u) + dn = ((hv * c0) / M + 1) * u := by
    have h1 : M * (hv * ((g0 * a) % u) + dn) = M * (((hv * c0) / M + 1) * u) := by
      rw [Nat.mul_add, hMdn]; exact hM_mul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
  refine ⟨((hv % u) * g0) % u, isStabilizer_mul (by omega) hst_hv hst_g0, ?_⟩
  have h1 : ((((hv % u) * g0) % u) * a) % u = (hv * ((g0 * a) % u)) % u := by
    rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
  have hsub : hv * ((g0 * a) % u) = ((hv * c0) / M) * u + (u - dn) := by
    rw [Nat.add_mul, Nat.one_mul] at hhv_x; omega
  rw [h1, hsub, Nat.mul_comm ((hv * c0) / M) u, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (by omega), Nat.one_mul]
  omega


private theorem cascade_pos_large_f {u q1 q2 B num den a v1' v2' M h0 c1 d1 : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hB10 : 10 ≤ B) (hBu : B < u)
    (_hden_pos : 1 ≤ den) (_h3_lt : 3 * den < num)
    (_h83_bound : 8 * den * (B + 1) ≤ 3 * num * B)
    (h3B_bound : den * (3 * B + 1) ≤ num * B)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hst2 : IsStabilizer u 2)
    (hsolve3u : ∀ d1 g0 c1, 1 ≤ d1 → (B + 1) * d1 ≤ 3 * u →
      IsStabilizer u g0 → (g0 * a) % u + d1 = c1 * u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u)
    (h2uB_le : ∀ y, B * y ≤ 2 * u → den * (B + 1) * y ≤ num * u)
    (_h3u_le : ∀ y, (B + 1) * y ≤ 3 * u → den * (B + 1) * y ≤ num * u)
    (hM_def : M = q1 ^ v1' * q2 ^ v2')
    (hM_odd : M % 2 = 1) (hM_le_B : M ≤ B) (hM_gt1 : 1 < M) (hM_ge3 : 3 ≤ M)
    (hc1_cop : Nat.gcd c1 M = 1)
    (hst_h0 : IsStabilizer u h0) (hd1_pos : 1 ≤ d1) (hBd1 : B * d1 < u)
    (heq1 : M * ((h0 * a) % u) = c1 * u + d1)
    (h4M : B + 1 < 4 * M) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  let x := (h0 * a) % u
  have h_two_cop : ∀ _a _b : Nat, Nat.gcd 2 M = 1 := fun _ _ => by
    have h2 : Nat.gcd 2 M ∣ 2 := Nat.gcd_dvd_left 2 M
    have hM : Nat.gcd 2 M ∣ M := Nat.gcd_dvd_right 2 M
    have hle := Nat.le_of_dvd (by omega) h2
    have hpos : 1 ≤ Nat.gcd 2 M := Nat.pos_of_ne_zero (fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).1; omega)
    by_cases h2eq : Nat.gcd 2 M = 2
    · rw [h2eq] at hM; rcases hM with ⟨k, hk⟩; omega
    · omega
  by_cases h3M : B + 1 ≤ 3 * M
  · -- Subcase A: `3 * M ≥ B + 1` (so `u / M ≤ 3 * u / (B + 1)`)
    rcases mod_inv_coprime_f (by omega : 2 ≤ M) hc1_cop with ⟨h1, hh1_pos, hh1_lt, hh1_cop, hh1c⟩
    let h_neg0 := M - h1
    have hhn0_pos : 1 ≤ h_neg0 := by omega
    have hhn0_lt : h_neg0 < M := by omega
    have hhn0_cop : Nat.gcd h_neg0 M = 1 := by
      have hadd : h_neg0 + h1 = M := by omega
      have hg1 : Nat.gcd h_neg0 M ∣ h1 := by
        have hsub : M - h_neg0 = h1 := by omega
        exact hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_right h_neg0 M) (Nat.gcd_dvd_left h_neg0 M)
      have hg2 : Nat.gcd h_neg0 M ∣ Nat.gcd h1 M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right h_neg0 M)
      rw [hh1_cop] at hg2
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun hz => by
        have := Nat.gcd_eq_zero_iff.mp hz; omega))
    have hhn0_mod : (h_neg0 * c1) % M = M - 1 := by
      have hsum : h_neg0 * c1 + h1 * c1 = M * c1 := by rw [← Nat.add_mul]; congr 1; omega
      have hdiv := Nat.div_add_mod (h1 * c1) M
      rw [hh1c] at hdiv
      have hq_lt : (h1 * c1) / M < c1 := by
        by_cases hge : c1 ≤ (h1 * c1) / M
        · have : M * c1 ≤ M * ((h1 * c1) / M) := Nat.mul_le_mul_left M hge
          omega
        · omega
      have heq_neg : h_neg0 * c1 = (c1 - 1 - (h1 * c1) / M) * M + (M - 1) := by
        have h1' : (c1 - 1 - (h1 * c1) / M) * M + ((h1 * c1) / M) * M + M = c1 * M := by
          have hc1_pos : 1 ≤ c1 := by
            by_cases hz : c1 = 0
            · rw [hz, Nat.mul_zero, Nat.zero_mod] at hh1c; omega
            · omega
          calc (c1 - 1 - (h1 * c1) / M) * M + ((h1 * c1) / M) * M + M
              = (c1 - 1 - (h1 * c1) / M + (h1 * c1) / M) * M + 1 * M := by rw [← Nat.add_mul, Nat.one_mul]
            _ = (c1 - 1 + 1) * M := by rw [Nat.sub_add_cancel (by omega), ← Nat.add_mul]
            _ = c1 * M := by rw [Nat.sub_add_cancel hc1_pos]
        rw [Nat.mul_comm c1 M, Nat.mul_comm ((h1 * c1) / M) M] at h1'
        omega
      rw [heq_neg, Nat.mul_comm _ M, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    by_cases hhn0_cop12 : h_neg0 % q1 ≠ 0 ∧ h_neg0 % q2 ≠ 0
    · have hst_hn0 : IsStabilizer u (h_neg0 % u) :=
        isStabilizer_of_leB_mod_f hBu hst_of_leB hhn0_pos (by omega) hhn0_cop12.1 hhn0_cop12.2
      have hlt_u : h_neg0 * d1 < u := by
        have : h_neg0 * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 (by omega)
        omega
      rcases (pos_step_neg_f hu15 (by omega) hst_h0 heq1 hd1_pos hst_hn0 hhn0_mod).1 hlt_u with ⟨g1, hst_g1, hg1⟩
      have hdn_pos : 1 ≤ (u - h_neg0 * d1) / M := by
        by_cases hz : (u - h_neg0 * d1) / M = 0
        · rw [hz, Nat.add_zero, Nat.one_mul] at hg1
          have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
        · exact Nat.pos_of_ne_zero hz
      have h3dn : (B + 1) * ((u - h_neg0 * d1) / M) ≤ 3 * u := by
        have h1' : M * ((u - h_neg0 * d1) / M) ≤ u := Nat.le_trans (Nat.mul_div_le _ _) (by omega)
        have h2' : (B + 1) * ((u - h_neg0 * d1) / M) ≤ (3 * M) * ((u - h_neg0 * d1) / M) :=
          Nat.mul_le_mul_right _ h3M
        rw [Nat.mul_assoc] at h2'; omega
      exact hsolve3u _ g1 1 hdn_pos h3dn hst_g1 hg1
    · -- `h_neg0` fails coprimality to one of `q1, q2`
      by_cases h2M : B < 2 * M
      · -- `2 * M > B` => `h1 = M - h_neg0` IS coprime to BOTH `q1, q2`!
        have hh1_cop12 : h1 % q1 ≠ 0 ∧ h1 % q2 ≠ 0 :=
          coprime_complement_M_f hq1 hq1_3 hq2 hq2_3 hq_ne hM_gt1 hM_def
            hh1_cop hhn0_cop (by omega) hhn0_cop12
        have hst_h1 : IsStabilizer u (h1 % u) :=
          isStabilizer_of_leB_mod_f hBu hst_of_leB hh1_pos (by omega) hh1_cop12.1 hh1_cop12.2
        have hlt_Mu : u + h1 * d1 < M * u := by
          have : h1 * d1 < u := by
            have : h1 * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 (by omega)
            omega
          have : 3 * u ≤ M * u := Nat.mul_le_mul_right u hM_ge3
          omega
        rcases pos_step_pos_f hu15 (by omega) hst_h0 heq1 hd1_pos hst_h1 hh1c hlt_Mu with ⟨g, hst_g, hga⟩
        refine ⟨g, hst_g, ?_⟩
        rw [hga]
        -- `B * M * y ≤ B * (u + M * d1) < B * u + M * u` => `(B + 1) * y ≤ (2 + (B+1)/B) * u`
        have hMy : M * ((u + h1 * d1) / M) ≤ u + h1 * d1 := Nat.mul_div_le _ _
        have hBh1d : B * (h1 * d1) < M * u := by
          have h1' : B * (h1 * d1) = h1 * (B * d1) := by
            rw [← Nat.mul_assoc, Nat.mul_comm B h1, Nat.mul_assoc]
          have h2' : h1 * (B * d1) < h1 * u := Nat.mul_lt_mul_of_pos_left hBd1 hh1_pos
          have h3' : h1 * u ≤ M * u := Nat.mul_le_mul_right u (by omega)
          omega
        have hBM_y : B * M * ((u + h1 * d1) / M) ≤ (B + M) * u := by
          have h1' : B * (M * ((u + h1 * d1) / M)) ≤ B * (u + h1 * d1) := Nat.mul_le_mul_left B hMy
          rw [Nat.mul_add] at h1'
          rw [Nat.add_mul, Nat.mul_assoc]; omega
        -- Multiply by `2 * den * (B + 1)`: `2 * B * M * den * (B + 1) * y ≤ 2 * den * (B + 1) * (B + M) * u`
        -- Since `B + 1 ≤ 2 * M`, `B * (B + 1) * (den * (B + 1) * y) ≤ B * (2 * M) * ...`
        -- Even simpler: `2 * M ≥ B + 1` => `(B + 1) * B * y ≤ 2 * B * M * y ≤ 2 * (B + M) * u`!
        -- Wait: `M ≤ B` so `2 * (B + M) ≤ 4 * B` (that's `4 * u`, not `27/8 * u`!).
        -- For `27/8 * u`, use `B * M * y ≤ B * u + M * u`, so
        -- `M * (B * (B + 1) * y) = (B + 1) * (B * M * y) ≤ (B + 1) * B * u + (B + 1) * M * u`
        -- `≤ 2 * M * B * u + (B + 1) * M * u = M * (3 * B + 1) * u`!!
        -- Cancel `M > 0`: `B * (B + 1) * y ≤ (3 * B + 1) * u`!!
        -- Multiply by `den`: `B * (den * (B + 1) * y) ≤ den * (3 * B + 1) * u ≤ num * B * u = B * (num * u)`!!
        -- Cancel `B > 0`: `den * (B + 1) * y ≤ num * u`!!
        have hM_cancel : M * (B * ((B + 1) * ((u + h1 * d1) / M))) ≤ M * ((3 * B + 1) * u) := by
          have hL : M * (B * ((B + 1) * ((u + h1 * d1) / M))) =
              (B + 1) * (B * M * ((u + h1 * d1) / M)) := by
            calc M * (B * ((B + 1) * ((u + h1 * d1) / M)))
                = (B * M) * ((B + 1) * ((u + h1 * d1) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M B]
              _ = (B + 1) * (B * M * ((u + h1 * d1) / M)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (B * M) (B + 1), Nat.mul_assoc]
          have h1' : (B + 1) * (B * M * ((u + h1 * d1) / M)) ≤ (B + 1) * ((B + M) * u) :=
            Nat.mul_le_mul_left (B + 1) hBM_y
          have h2' : (B + 1) * ((B + M) * u) = ((B + 1) * B) * u + (B + 1) * M * u := by
            rw [Nat.add_mul B M u, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
          have h3' : (B + 1) * B ≤ 2 * M * B := Nat.mul_le_mul_right B (by omega)
          have h4' : ((B + 1) * B) * u ≤ (2 * M * B) * u := Nat.mul_le_mul_right u h3'
          have hR : M * ((3 * B + 1) * u) = (2 * M * B) * u + (B + 1) * M * u := by
            have : M * (3 * B + 1) = 2 * M * B + (B + 1) * M := by
              calc M * (3 * B + 1) = M * (2 * B + (B + 1)) := by congr 1; omega
                _ = M * (2 * B) + M * (B + 1) := Nat.mul_add _ _ _
                _ = 2 * M * B + (B + 1) * M := by
                    rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_comm M (B + 1)]
            rw [← Nat.mul_assoc, this, Nat.add_mul]
          omega
        have hB_y : B * ((B + 1) * ((u + h1 * d1) / M)) ≤ (3 * B + 1) * u :=
          Nat.le_of_mul_le_mul_left hM_cancel (by omega)
        have hB_cancel : B * (den * (B + 1) * ((u + h1 * d1) / M)) ≤ B * (num * u) := by
          have h1' : den * (B * ((B + 1) * ((u + h1 * d1) / M))) ≤ den * ((3 * B + 1) * u) :=
            Nat.mul_le_mul_left den hB_y
          have hL : B * (den * (B + 1) * ((u + h1 * d1) / M)) =
              den * (B * ((B + 1) * ((u + h1 * d1) / M))) := by
            calc B * (den * (B + 1) * ((u + h1 * d1) / M))
                = B * (den * ((B + 1) * ((u + h1 * d1) / M))) := by rw [Nat.mul_assoc]
              _ = den * (B * ((B + 1) * ((u + h1 * d1) / M))) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm B den, Nat.mul_assoc]
          have h2' : den * ((3 * B + 1) * u) ≤ (num * B) * u := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right u h3B_bound
          have hR : (num * B) * u = B * (num * u) := by
            rw [Nat.mul_comm num B, Nat.mul_assoc]
          omega
        exact Nat.le_of_mul_le_mul_left hB_cancel (by omega)
      · -- `2 * M ≤ B`: `h_neg0 + M < 2 * M ≤ B` is coprime to BOTH `q1, q2`!
        rcases (by rw [hM_def]; exact pick_coprime_add_f hq1 hq1_3 hq2 hq2_3 hq_ne (hM_def ▸ hM_gt1) (hM_def ▸ hhn0_cop) : (h_neg0 % q1 ≠ 0 ∧ h_neg0 % q2 ≠ 0) ∨ ((h_neg0 + M) % q1 ≠ 0 ∧ (h_neg0 + M) % q2 ≠ 0)) with h_imp | hh_add_cop
        · exact absurd h_imp hhn0_cop12
        · let hv := h_neg0 + M
          have hst_hv : IsStabilizer u (hv % u) :=
            isStabilizer_of_leB_mod_f hBu hst_of_leB (by omega) (by omega) hh_add_cop.1 hh_add_cop.2
          have hhv_mod : (hv * c1) % M = M - 1 := by
            show ((h_neg0 + M) * c1) % M = M - 1
            rw [Nat.add_mul, Nat.mul_comm M c1, Nat.add_mul_mod_self_right, hhn0_mod]
          by_cases hlt_u : hv * d1 < u
          · rcases (pos_step_neg_f hu15 (by omega) hst_h0 heq1 hd1_pos hst_hv hhv_mod).1 hlt_u with ⟨g1, hst_g1, hg1⟩
            have hdn_pos : 1 ≤ (u - hv * d1) / M := by
              by_cases hz : (u - hv * d1) / M = 0
              · rw [hz, Nat.add_zero, Nat.one_mul] at hg1
                have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
              · exact Nat.pos_of_ne_zero hz
            have h3dn : (B + 1) * ((u - hv * d1) / M) ≤ 3 * u := by
              have h1' : M * ((u - hv * d1) / M) ≤ u := Nat.le_trans (Nat.mul_div_le _ _) (by omega)
              have h2' : (B + 1) * ((u - hv * d1) / M) ≤ (3 * M) * ((u - hv * d1) / M) :=
                Nat.mul_le_mul_right _ h3M
              rw [Nat.mul_assoc] at h2'; omega
            exact hsolve3u _ g1 1 hdn_pos h3dn hst_g1 hg1
          · have hge_u : u ≤ hv * d1 := by omega
            have hhv_d1_lt : hv * d1 < 2 * u := by
              have : hv * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 (by omega)
              omega
            have hlt_Mu : hv * d1 - u < M * u := by
              have : 3 * u ≤ M * u := Nat.mul_le_mul_right u hM_ge3
              omega
            rcases (pos_step_neg_f hu15 (by omega) hst_h0 heq1 hd1_pos hst_hv hhv_mod).2 hge_u hlt_Mu with
              ⟨g, hst_g, hga⟩
            refine ⟨g, hst_g, ?_⟩
            rw [hga]
            -- `B * M * y ≤ B * (hv * d1) < 2 * M * u` => `B * y < 2 * u`!
            have hMy : M * ((hv * d1 - u) / M) ≤ hv * d1 :=
              Nat.le_trans (Nat.mul_div_le _ _) (by omega)
            have hM_By : M * (B * ((hv * d1 - u) / M)) ≤ M * (2 * u) := by
              have h1' : B * (M * ((hv * d1 - u) / M)) ≤ B * (hv * d1) := Nat.mul_le_mul_left B hMy
              have h2' : B * (hv * d1) = hv * (B * d1) := by
                rw [← Nat.mul_assoc, Nat.mul_comm B hv, Nat.mul_assoc]
              have h3' : hv * (B * d1) ≤ (2 * M) * u := Nat.mul_le_mul (by omega) (by omega)
              have hL : M * (B * ((hv * d1 - u) / M)) = B * (M * ((hv * d1 - u) / M)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm M B, Nat.mul_assoc]
              have hR : (2 * M) * u = M * (2 * u) := by
                rw [Nat.mul_comm 2 M, Nat.mul_assoc]
              omega
            exact h2uB_le _ (Nat.le_of_mul_le_mul_left hM_By (by omega))
  · -- Subcase B: `3 * M < B + 1 < 4 * M` (so `3 * M ≤ B`)!
    -- Dyadic stretch `d1` to `D = 2^m * d1` with `B * D < u ≤ 2 * B * D`!
    rcases dyadic_stretch_f (by omega) (by omega : 1 ≤ B) (u - B * d1) d1 rfl hd1_pos hBd1 with
      ⟨m, hBD_lt, hu_le_2BD⟩
    let D := 2 ^ m * d1
    change B * D < u at hBD_lt
    change u ≤ 2 * B * D at hu_le_2BD
    have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
    let g_s := ((2 ^ m % u) * h0) % u
    have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_f (by omega) hst2 m
    have hst_gs : IsStabilizer u g_s := isStabilizer_mul (by omega) hst_2m hst_h0
    let x' := (g_s * a) % u
    have hx'_eq : x' = (2 ^ m * x) % u := by
      change ((((2 ^ m % u) * h0) % u) * a) % u = (2 ^ m * ((h0 * a) % u)) % u
      rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
    let qx := (2 ^ m * x) / u
    let c' := 2 ^ m * c1 - M * qx
    have hM2mx : M * (2 ^ m * x) = (2 ^ m * c1) * u + D := by
      have h' := congrArg (2 ^ m * ·) heq1
      rw [Nat.mul_add] at h'
      have hL : 2 ^ m * (M * x) = M * (2 ^ m * x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc]
      have hR : 2 ^ m * (c1 * u) = (2 ^ m * c1) * u := (Nat.mul_assoc _ _ _).symm
      rw [hL, hR] at h'; exact h'
    have hmul_div : M * (qx * u) + M * x' = M * (2 ^ m * x) := by
      have hdiv := Nat.div_add_mod (2 ^ m * x) u
      rw [← hx'_eq] at hdiv
      calc M * (qx * u) + M * x' = M * (u * qx + x') := by rw [Nat.mul_comm qx u, ← Nat.mul_add]
        _ = M * (2 ^ m * x) := by rw [hdiv]
    have hM_qx_le : M * qx ≤ 2 ^ m * c1 := by
      by_cases hgt : 2 ^ m * c1 < M * qx
      · have : (2 ^ m * c1 + 1) * u ≤ (M * qx) * u := Nat.mul_le_mul_right u (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc M qx u] at this
        have hD_lt_u : D < u := by
          have : 1 * D ≤ B * D := Nat.mul_le_mul_right D (by omega)
          omega
        omega
      · omega
    have heq' : M * x' = c' * u + D := by
      show M * x' = (2 ^ m * c1 - M * qx) * u + D
      have hle : M * (qx * u) ≤ 2 ^ m * c1 * u := by
        rw [← Nat.mul_assoc M qx u]; exact Nat.mul_le_mul_right u hM_qx_le
      rw [Nat.sub_mul, Nat.mul_assoc M qx u]; omega
    have hc'_cop : Nat.gcd c' M = 1 := by
      have h2m_cop : Nat.gcd (2 ^ m) M = 1 := gcd_pow_eq_one_f (by omega) (h_two_cop v1' v2') m
      have h2mc1 : Nat.gcd (2 ^ m * c1) M = 1 := gcd_mul_eq_one (by omega) h2m_cop hc1_cop
      have hadd : c' + M * qx = 2 ^ m * c1 := by omega
      have hg1 : Nat.gcd c' M ∣ 2 ^ m * c1 :=
        hadd ▸ Nat.dvd_add (Nat.gcd_dvd_left c' M) (Nat.dvd_trans (Nat.gcd_dvd_right c' M) (Nat.dvd_mul_right M _))
      have hg2 : Nat.gcd c' M ∣ Nat.gcd (2 ^ m * c1) M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right c' M)
      rw [h2mc1] at hg2
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun hz => by
        have := Nat.gcd_eq_zero_iff.mp hz; omega))
    rcases mod_inv_coprime_f (by omega : 2 ≤ M) hc'_cop with ⟨h1, hh1_pos, hh1_lt, hh1_cop, hh1c⟩
    let h_neg0 := M - h1
    have hhn0_cop : Nat.gcd h_neg0 M = 1 := by
      have hg1 : Nat.gcd h_neg0 M ∣ h1 := by
        have hsub : M - h_neg0 = h1 := by omega
        exact hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_right h_neg0 M) (Nat.gcd_dvd_left h_neg0 M)
      have hg2 : Nat.gcd h_neg0 M ∣ Nat.gcd h1 M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right h_neg0 M)
      rw [hh1_cop] at hg2
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun hz => by
        have := Nat.gcd_eq_zero_iff.mp hz; omega))
    have hhn0_mod : (h_neg0 * c') % M = M - 1 := by
      have hsum : h_neg0 * c' + h1 * c' = M * c' := by rw [← Nat.add_mul]; congr 1; omega
      have hdiv := Nat.div_add_mod (h1 * c') M
      rw [hh1c] at hdiv
      have hq_lt : (h1 * c') / M < c' := by
        by_cases hge : c' ≤ (h1 * c') / M
        · have : M * c' ≤ M * ((h1 * c') / M) := Nat.mul_le_mul_left M hge
          omega
        · omega
      have hc'_pos : 1 ≤ c' := by
        by_cases hz : c' = 0
        · rw [hz, Nat.mul_zero, Nat.zero_mod] at hh1c; omega
        · omega
      have heq_neg : h_neg0 * c' = (c' - 1 - (h1 * c') / M) * M + (M - 1) := by
        have h1' : (c' - 1 - (h1 * c') / M) * M + ((h1 * c') / M) * M + M = c' * M := by
          calc (c' - 1 - (h1 * c') / M) * M + ((h1 * c') / M) * M + M
              = (c' - 1 - (h1 * c') / M + (h1 * c') / M) * M + 1 * M := by rw [← Nat.add_mul, Nat.one_mul]
            _ = (c' - 1 + 1) * M := by rw [Nat.sub_add_cancel (by omega), ← Nat.add_mul]
            _ = c' * M := by rw [Nat.sub_add_cancel hc'_pos]
        rw [Nat.mul_comm c' M, Nat.mul_comm ((h1 * c') / M) M] at h1'
        omega
      rw [heq_neg, Nat.mul_comm _ M, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rcases pick_stabilizer_2M_to_5M_f (by omega) hBu hq1 hq1_3 hq2 hq2_3 hq_ne
        hst_of_leB hst2 (hM_def ▸ hM_gt1) (hM_def ▸ (by omega : 3 * M ≤ B)) (by omega)
        (hM_def ▸ (by omega : h_neg0 < M)) (hM_def ▸ hhn0_cop) with
      ⟨hv, h2M_lt_hv, hhv_lt_5M, hhv_modM, hst_hv⟩
    rw [← hM_def] at h2M_lt_hv hhv_lt_5M hhv_modM
    have hhv_c' : (hv * c') % M = M - 1 := by
      rw [← mmod_l_f, hhv_modM, hhn0_mod]
    by_cases hlt_u : hv * D < u
    · rcases (pos_step_neg_f hu15 (by omega) hst_gs heq' hD_pos hst_hv hhv_c').1 hlt_u with ⟨g1, hst_g1, hg1⟩
      have hdn_pos : 1 ≤ (u - hv * D) / M := by
        by_cases hz : (u - hv * D) / M = 0
        · rw [hz, Nat.add_zero, Nat.one_mul] at hg1
          have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
        · exact Nat.pos_of_ne_zero hz
      -- `dn = (u - hv * D) / M` satisfies `(B + 1) * dn ≤ 3 * u`:
      -- `B * M * dn ≤ B * (u - 2 * M * D) = B * u - M * (2 * B * D) ≤ B * u - M * u`!
      -- Multiply by `(B + 1)`: `M * B * ((B + 1) * dn) ≤ (B + 1) * (B - M) * u`
      -- Wait: `4 * M > B + 1` => `(B + 1) * B - (B + 1) * M < 4 * M * B - (B + 1) * M = M * (3 * B - 1) < 3 * M * B`!
      have h3dn : (B + 1) * ((u - hv * D) / M) ≤ 3 * u := by
        have hMdn : M * ((u - hv * D) / M) ≤ u - hv * D := Nat.mul_div_le _ _
        have h2MD : 2 * M * D ≤ hv * D := Nat.mul_le_mul_right D (by omega)
        have hBM_dn : B * (M * ((u - hv * D) / M)) + M * u ≤ B * u := by
          have h1' : B * (M * ((u - hv * D) / M)) + B * (2 * M * D) ≤ B * u := by
            have := Nat.mul_le_mul_left B (show M * ((u - hv * D) / M) + 2 * M * D ≤ u by omega)
            rwa [Nat.mul_add] at this
          have h2' : B * (2 * M * D) = M * (2 * B * D) := by
            calc B * (2 * M * D) = B * (M * (2 * D)) := by congr 1; rw [Nat.mul_comm 2 M, Nat.mul_assoc]
              _ = M * (B * (2 * D)) := by rw [← Nat.mul_assoc, Nat.mul_comm B M, Nat.mul_assoc]
              _ = M * (2 * B * D) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm B 2]
          have h3' : M * u ≤ M * (2 * B * D) := Nat.mul_le_mul_left M hu_le_2BD
          omega
        have hBM_cancel : (M * B) * ((B + 1) * ((u - hv * D) / M)) ≤ (M * B) * (3 * u) := by
          have hL : (M * B) * ((B + 1) * ((u - hv * D) / M)) =
              (B + 1) * (B * (M * ((u - hv * D) / M))) := by
            calc (M * B) * ((B + 1) * ((u - hv * D) / M))
                = (B * M) * ((B + 1) * ((u - hv * D) / M)) := by rw [Nat.mul_comm M B]
              _ = (B + 1) * ((B * M) * ((u - hv * D) / M)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (B * M) (B + 1), Nat.mul_assoc]
              _ = (B + 1) * (B * (M * ((u - hv * D) / M))) := by rw [Nat.mul_assoc B M]
          have h1' : (B + 1) * (B * (M * ((u - hv * D) / M))) + (B + 1) * (M * u) ≤ (B + 1) * (B * u) := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (B + 1) hBM_dn
          have h2' : (B + 1) * (B * u) ≤ (4 * M) * (B * u) := Nat.mul_le_mul_right (B * u) (by omega)
          have h3' : (4 * M) * (B * u) = (M * B) * (3 * u) + B * (M * u) := by
            calc (4 * M) * (B * u) = (M * B) * (4 * u) := by
                  calc (4 * M) * (B * u) = (4 * M * B) * u := (Nat.mul_assoc (4 * M) B u).symm
                    _ = (M * B * 4) * u := by
                        congr 1
                        calc 4 * M * B = M * 4 * B := by rw [Nat.mul_comm 4 M]
                          _ = M * (4 * B) := Nat.mul_assoc M 4 B
                          _ = M * (B * 4) := by rw [Nat.mul_comm 4 B]
                          _ = M * B * 4 := (Nat.mul_assoc M B 4).symm
                    _ = (M * B) * (4 * u) := Nat.mul_assoc (M * B) 4 u
              _ = (M * B) * (3 * u + u) := by congr 1; omega
              _ = (M * B) * (3 * u) + B * (M * u) := by
                  rw [Nat.mul_add]
                  congr 1
                  rw [Nat.mul_comm M B, Nat.mul_assoc]
          have h4' : B * (M * u) ≤ (B + 1) * (M * u) := Nat.mul_le_mul_right (M * u) (by omega)
          omega
        exact Nat.le_of_mul_le_mul_left hBM_cancel (Nat.mul_pos (by omega) (by omega))
      exact hsolve3u _ g1 1 hdn_pos h3dn hst_g1 hg1
    · -- `hv * D ≥ u`: `y = (hv * D - u) / M` satisfies `B * y ≤ 2 * u`!
      have hge_u : u ≤ hv * D := by omega
      have hhvD_lt : hv * D < 2 * u := by
        have h1' : hv ≤ 5 * M := by omega
        have h2' : 5 * M ≤ 2 * B := by omega
        have h3' : hv * D ≤ (2 * B) * D := Nat.mul_le_mul_right D (by omega)
        rw [Nat.mul_assoc] at h3'; omega
      have hlt_Mu : hv * D - u < M * u := by
        have : 3 * u ≤ M * u := Nat.mul_le_mul_right u hM_ge3
        omega
      rcases (pos_step_neg_f hu15 (by omega) hst_gs heq' hD_pos hst_hv hhv_c').2 hge_u hlt_Mu with
        ⟨g, hst_g, hga⟩
      refine ⟨g, hst_g, ?_⟩
      rw [hga]
      -- `M * (B * y) ≤ B * (hv * D - u) < 5 * M * u - B * u ≤ 5 * M * u - 3 * M * u = 2 * M * u`!
      have hM_By : M * (B * ((hv * D - u) / M)) ≤ M * (2 * u) := by
        have hMy : M * ((hv * D - u) / M) ≤ hv * D - u := Nat.mul_div_le _ _
        have h1' : B * (M * ((hv * D - u) / M)) + B * u ≤ B * (hv * D) := by
          have := Nat.mul_le_mul_left B (show M * ((hv * D - u) / M) + u ≤ hv * D by omega)
          rwa [Nat.mul_add] at this
        have h2' : B * (hv * D) = hv * (B * D) := by
          rw [← Nat.mul_assoc, Nat.mul_comm B hv, Nat.mul_assoc]
        have h3' : hv * (B * D) ≤ (5 * M) * u := Nat.mul_le_mul (by omega) (by omega)
        have h4' : (3 * M) * u ≤ B * u := Nat.mul_le_mul_right u (by omega)
        have hL : M * (B * ((hv * D - u) / M)) = B * (M * ((hv * D - u) / M)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm M B, Nat.mul_assoc]
        have hR : M * (2 * u) + (3 * M) * u = (5 * M) * u := by
          rw [← Nat.mul_assoc, Nat.mul_comm M 2, ← Nat.add_mul]
          congr 1; omega
        omega
      exact h2uB_le _ (Nat.le_of_mul_le_mul_left hM_By (by omega))


private theorem cascade_pos_small_f {u q1 q2 B num den a v1' v2' M h0 c1 d1 : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hB10 : 10 ≤ B) (hBu : B < u)
    (_hden_pos : 1 ≤ den) (_h3_lt : 3 * den < num)
    (_h83_bound : 8 * den * (B + 1) ≤ 3 * num * B)
    (_h3B_bound : den * (3 * B + 1) ≤ num * B)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hst2 : IsStabilizer u 2)
    (hsolve3u : ∀ d1 g0 c1, 1 ≤ d1 → (B + 1) * d1 ≤ 3 * u →
      IsStabilizer u g0 → (g0 * a) % u + d1 = c1 * u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u)
    (h2uB_le : ∀ y, B * y ≤ 2 * u → den * (B + 1) * y ≤ num * u)
    (_h3u_le : ∀ y, (B + 1) * y ≤ 3 * u → den * (B + 1) * y ≤ num * u)
    (hM_def : M = q1 ^ v1' * q2 ^ v2')
    (hM_odd : M % 2 = 1) (hM_le_B : M ≤ B) (hM_gt1 : 1 < M) (_hM_ge3 : 3 ≤ M)
    (hc1_cop : Nat.gcd c1 M = 1)
    (hst_h0 : IsStabilizer u h0) (hd1_pos : 1 ≤ d1) (hBd1 : B * d1 < u)
    (heq1 : M * ((h0 * a) % u) = c1 * u + d1)
    (h4M : ¬ (B + 1 < 4 * M)) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  let x := (h0 * a) % u
  have h_two_cop : ∀ _a _b : Nat, Nat.gcd 2 M = 1 := fun _ _ => by
    have h2 : Nat.gcd 2 M ∣ 2 := Nat.gcd_dvd_left 2 M
    have hM : Nat.gcd 2 M ∣ M := Nat.gcd_dvd_right 2 M
    have hle := Nat.le_of_dvd (by omega) h2
    have hpos : 1 ≤ Nat.gcd 2 M := Nat.pos_of_ne_zero (fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).1; omega)
    by_cases h2eq : Nat.gcd 2 M = 2
    · rw [h2eq] at hM; rcases hM with ⟨k, hk⟩; omega
    · omega
  have h4M_le : 4 * M ≤ B + 1 := by omega
  rcases dyadic_stretch_f (by omega) (by omega : 1 ≤ B) (u - B * d1) d1 rfl hd1_pos hBd1 with
    ⟨m, hBD_lt, hu_le_2BD⟩
  let D := 2 ^ m * d1
  change B * D < u at hBD_lt
  change u ≤ 2 * B * D at hu_le_2BD
  have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
  let g_s := ((2 ^ m % u) * h0) % u
  have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_f (by omega) hst2 m
  have hst_gs : IsStabilizer u g_s := isStabilizer_mul (by omega) hst_2m hst_h0
  let x' := (g_s * a) % u
  have hx'_eq : x' = (2 ^ m * x) % u := by
    change ((((2 ^ m % u) * h0) % u) * a) % u = (2 ^ m * ((h0 * a) % u)) % u
    rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
  let qx := (2 ^ m * x) / u
  let c' := 2 ^ m * c1 - M * qx
  have hM2mx : M * (2 ^ m * x) = (2 ^ m * c1) * u + D := by
    have h' := congrArg (2 ^ m * ·) heq1
    rw [Nat.mul_add] at h'
    have hL : 2 ^ m * (M * x) = M * (2 ^ m * x) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc]
    have hR : 2 ^ m * (c1 * u) = (2 ^ m * c1) * u := (Nat.mul_assoc _ _ _).symm
    rw [hL, hR] at h'; exact h'
  have hmul_div : M * (qx * u) + M * x' = M * (2 ^ m * x) := by
    have hdiv := Nat.div_add_mod (2 ^ m * x) u
    rw [← hx'_eq] at hdiv
    calc M * (qx * u) + M * x' = M * (u * qx + x') := by rw [Nat.mul_comm qx u, ← Nat.mul_add]
      _ = M * (2 ^ m * x) := by rw [hdiv]
  have hM_qx_le : M * qx ≤ 2 ^ m * c1 := by
    by_cases hgt : 2 ^ m * c1 < M * qx
    · have : (2 ^ m * c1 + 1) * u ≤ (M * qx) * u := Nat.mul_le_mul_right u (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc M qx u] at this
      have hD_lt_u : D < u := by
        have : 1 * D ≤ B * D := Nat.mul_le_mul_right D (by omega)
        omega
      omega
    · omega
  have heq' : M * x' = c' * u + D := by
    show M * x' = (2 ^ m * c1 - M * qx) * u + D
    have hle : M * (qx * u) ≤ 2 ^ m * c1 * u := by
      rw [← Nat.mul_assoc M qx u]; exact Nat.mul_le_mul_right u hM_qx_le
    rw [Nat.sub_mul, Nat.mul_assoc M qx u]; omega
  have hc'_cop : Nat.gcd c' M = 1 := by
    have h2m_cop : Nat.gcd (2 ^ m) M = 1 := gcd_pow_eq_one_f (by omega) (h_two_cop v1' v2') m
    have h2mc1 : Nat.gcd (2 ^ m * c1) M = 1 := gcd_mul_eq_one (by omega) h2m_cop hc1_cop
    have hadd : c' + M * qx = 2 ^ m * c1 := by omega
    have hg1 : Nat.gcd c' M ∣ 2 ^ m * c1 :=
      hadd ▸ Nat.dvd_add (Nat.gcd_dvd_left c' M) (Nat.dvd_trans (Nat.gcd_dvd_right c' M) (Nat.dvd_mul_right M _))
    have hg2 : Nat.gcd c' M ∣ Nat.gcd (2 ^ m * c1) M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right c' M)
    rw [h2mc1] at hg2
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun hz => by
      have := Nat.gcd_eq_zero_iff.mp hz; omega))
  have h2c'_cop : Nat.gcd (2 * c') M = 1 := gcd_mul_eq_one (by omega) (h_two_cop v1' v2') hc'_cop
  rcases mod_inv_coprime_f (by omega : 2 ≤ M) h2c'_cop with ⟨t_pos, ht_pos, ht_lt, ht_cop, ht_mod⟩
  let target := M - t_pos
  have htarget_pos : 1 ≤ target := by omega
  have htarget_lt : target < M := by omega
  have htarget_cop : Nat.gcd target M = 1 := by
    have hg1 : Nat.gcd target M ∣ t_pos := by
      have hsub : M - target = t_pos := by omega
      exact hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_right target M) (Nat.gcd_dvd_left target M)
    have hg2 : Nat.gcd target M ∣ Nat.gcd t_pos M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right target M)
    rw [ht_cop] at hg2
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun hz => by
      have := Nat.gcd_eq_zero_iff.mp hz; omega))
  have htarget_mod : (target * (2 * c')) % M = M - 1 := by
    have hsum : target * (2 * c') + t_pos * (2 * c') = M * (2 * c') := by
      rw [← Nat.add_mul]; congr 1; omega
    have hdiv := Nat.div_add_mod (t_pos * (2 * c')) M
    rw [ht_mod] at hdiv
    have hq_lt : (t_pos * (2 * c')) / M < 2 * c' := by
      by_cases hge : 2 * c' ≤ (t_pos * (2 * c')) / M
      · have : M * (2 * c') ≤ M * ((t_pos * (2 * c')) / M) := Nat.mul_le_mul_left M hge
        omega
      · omega
    have h2c'_pos : 1 ≤ 2 * c' := by
      by_cases hz : 2 * c' = 0
      · rw [hz, Nat.mul_zero, Nat.zero_mod] at ht_mod; omega
      · omega
    have heq_neg : target * (2 * c') = (2 * c' - 1 - (t_pos * (2 * c')) / M) * M + (M - 1) := by
      have h1' : (2 * c' - 1 - (t_pos * (2 * c')) / M) * M + ((t_pos * (2 * c')) / M) * M + M = (2 * c') * M := by
        calc (2 * c' - 1 - (t_pos * (2 * c')) / M) * M + ((t_pos * (2 * c')) / M) * M + M
            = (2 * c' - 1 - (t_pos * (2 * c')) / M + (t_pos * (2 * c')) / M) * M + 1 * M := by
                rw [← Nat.add_mul, Nat.one_mul]
          _ = (2 * c' - 1 + 1) * M := by rw [Nat.sub_add_cancel (by omega), ← Nat.add_mul]
          _ = (2 * c') * M := by rw [Nat.sub_add_cancel h2c'_pos]
      rw [Nat.mul_comm (2 * c') M, Nat.mul_comm ((t_pos * (2 * c')) / M) M] at h1'
      omega
    rw [heq_neg, Nat.mul_comm _ M, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  let kmax := u / (2 * D)
  have hkmax_lo : 2 * kmax * D ≤ u := by
    have h1' := Nat.div_mul_le_self u (2 * D)
    rw [mul_reassoc_mid_f 2 kmax D, Nat.mul_comm (2 * D) kmax]; exact h1'
  have hkmax_hi : u < 2 * (kmax + 1) * D := by
    have hdiv : (2 * D) * kmax + u % (2 * D) = u := Nat.div_add_mod u (2 * D)
    have hmod := Nat.mod_lt u (by omega : 0 < 2 * D)
    have hrew : 2 * (kmax + 1) * D = (2 * D) * kmax + 2 * D := by
      calc 2 * (kmax + 1) * D = (2 * kmax + 2) * D := by rw [Nat.mul_add, Nat.mul_one]
        _ = 2 * kmax * D + 2 * D := Nat.add_mul _ _ _
        _ = (2 * D) * kmax + 2 * D := by rw [mul_reassoc_mid_f 2 kmax D]
    rw [hrew]; omega
  have hkmax_le_B : kmax ≤ B := by
    by_cases hgt : B < kmax
    · have : 2 * (B + 1) * D ≤ 2 * kmax * D :=
        Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at this; omega
    · omega
  have hkmax_ge_2M : 2 * M - 1 ≤ kmax := by
    -- `(2 * D) * (2 * M) = 4 * M * D ≤ (B + 1) * D`! Wait: `4 * M ≤ B + 1` and `B * D < u`!
    -- Check if `4 * M = B + 1`: `(B + 1) * D` might be `> u` (only `B * D < u`, so `2 * M` could be `kmax + 1`!).
    -- Wait: since `M` is ODD, `4 * M` is divisible by 4, and `4 * M * D` vs `u`:
    -- If `4 * M ≤ B`, then `4 * M * D ≤ B * D < u`, so `2 * M ≤ kmax`!
    -- What if `4 * M = B + 1`? Then `4 * M * D = B * D + D < u + D`! Since `2 * (kmax + 1) * D > u`,
    -- `kmax ≥ 2 * M - 1` ALWAYS! And since `M ≥ 3`, `2 * M - 1 ≥ M + 2 > M`!
    -- So `k0` can ALWAYS subtract `M` whenever `k0 > M`!
    have h1' : (2 * D) * (2 * M - 1) ≤ u := by
      have h4M_sub : 4 * M - 2 ≤ B := by omega
      have h2' : (4 * M - 2) * D ≤ B * D := Nat.mul_le_mul_right D h4M_sub
      have hL : (2 * D) * (2 * M - 1) = (4 * M - 2) * D := by
        calc (2 * D) * (2 * M - 1) = (2 * (2 * M - 1)) * D := by
              rw [Nat.mul_comm (2 * D), ← Nat.mul_assoc, Nat.mul_comm (2 * M - 1) 2]
          _ = (4 * M - 2) * D := by congr 1; omega
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h1')
  -- Wait: `hkmax_ge_2M` proved `2 * M - 1 ≤ kmax`, let's name it `hkmax_ge`!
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
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun hz => by
      have := Nat.gcd_eq_zero_iff.mp hz; omega))
  have h2k0D_lt_u : (2 * k0) * D < u := by
    have hle : 2 * k0 * D ≤ u := Nat.le_trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))) hkmax_lo
    by_cases heq_u : 2 * k0 * D = u
    · have : (2 * k0 * D) % 2 = 0 := by rw [Nat.mul_assoc, Nat.mul_mod_right]
      omega
    · omega
  by_cases hk0_cop12 : k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0
  · -- `k0` is coprime to `q1, q2`: `hv = 2 * k0` gives `dn = (u - 2 * k0 * D) / M < 2 * D < 2 * u / B < 3 * u / (B + 1)`!
    have hst_2k0 : IsStabilizer u ((2 * k0) % u) :=
      isStabilizer_of_half_f (by omega) hBu hst_of_leB hst2 (by omega) (by omega) (by omega)
        (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq1 hq1_3) (Nat.dvd_of_mod_eq_zero h0'); exact hk0_cop12.1 (Nat.mod_eq_zero_of_dvd hd))
        (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq2 hq2_3) (Nat.dvd_of_mod_eq_zero h0'); exact hk0_cop12.2 (Nat.mod_eq_zero_of_dvd hd))
    have h2k0_mod : ((2 * k0) * c') % M = M - 1 := by
      rw [Nat.mul_comm 2 k0, Nat.mul_assoc, ← mmod_l_f, hk0_mod_M, htarget_mod]
    rcases (pos_step_neg_f hu15 (by omega) hst_gs heq' hD_pos hst_2k0 h2k0_mod).1 h2k0D_lt_u with ⟨g1, hst_g1, hg1⟩
    have hdn_pos : 1 ≤ (u - 2 * k0 * D) / M := by
      by_cases hz : (u - 2 * k0 * D) / M = 0
      · rw [hz, Nat.add_zero, Nat.one_mul] at hg1
        have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
      · exact Nat.pos_of_ne_zero hz
    have hdn_lt_2D : (u - 2 * k0 * D) / M < 2 * D := by
      have h1' : u - 2 * k0 * D < 2 * M * D := by
        have : 2 * (kmax + 1) * D = 2 * k0 * D + 2 * (diff + 1) * D := by
          rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
        have : 2 * (diff + 1) * D ≤ 2 * M * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
        omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by show _ < (2 * D) * M; rw [Nat.mul_assoc 2 D M, Nat.mul_comm D M, ← Nat.mul_assoc 2 M D]; exact h1')
    have h3dn : (B + 1) * ((u - 2 * k0 * D) / M) ≤ 3 * u := by
      have h1' : (B + 1) * ((u - 2 * k0 * D) / M) ≤ (B + 1) * (2 * D) := Nat.mul_le_mul_left (B + 1) (by omega)
      have h2' : (B + 1) * (2 * D) = 2 * (B * D) + 2 * D := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
      have h3' : 2 * D ≤ B * D := Nat.mul_le_mul_right D (by omega)
      omega
    exact hsolve3u _ g1 1 hdn_pos h3dn hst_g1 hg1
  · -- `k0` fails coprimality to one of `q1, q2`
    by_cases hk_up_le : k0 + M ≤ B
    · -- `k_up = k0 + M ≤ B` is coprime to BOTH `q1, q2` => direct positive win `y = (2 * k_up * D - u) / M < 2 * D < 2 * u / B`!
      rcases (by rw [hM_def]; exact pick_coprime_add_f hq1 hq1_3 hq2 hq2_3 hq_ne (hM_def ▸ hM_gt1) (hM_def ▸ hk0_cop) : (k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0) ∨ ((k0 + M) % q1 ≠ 0 ∧ (k0 + M) % q2 ≠ 0)) with h_imp | hkup_cop
      · exact absurd h_imp hk0_cop12
      · let kup := k0 + M
        have hst_2kup : IsStabilizer u ((2 * kup) % u) :=
          isStabilizer_of_half_f (by omega) hBu hst_of_leB hst2 (by omega) (by omega) (by omega)
            (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq1 hq1_3) (Nat.dvd_of_mod_eq_zero h0'); exact hkup_cop.1 (Nat.mod_eq_zero_of_dvd hd))
            (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq2 hq2_3) (Nat.dvd_of_mod_eq_zero h0'); exact hkup_cop.2 (Nat.mod_eq_zero_of_dvd hd))
        have h2kup_mod : ((2 * kup) * c') % M = M - 1 := by
          have hk_mod : kup % M = target := by
            show (k0 + M) % M = target; rw [Nat.add_mod_right, hk0_mod_M]
          rw [Nat.mul_comm 2 kup, Nat.mul_assoc, ← mmod_l_f, hk_mod, htarget_mod]
        have hge_u : u ≤ (2 * kup) * D := by
          have : kmax + 1 ≤ kup := by omega
          have : 2 * (kmax + 1) * D ≤ 2 * kup * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 this)
          omega
        have hsub_lt : (2 * kup) * D - u < 2 * M * D := by
          have : 2 * kup * D = 2 * k0 * D + 2 * M * D := by
            rw [← Nat.add_mul, ← Nat.mul_add]
          have : 2 * k0 * D < u := h2k0D_lt_u
          omega
        have hlt_Mu : (2 * kup) * D - u < M * u := by
          have h2MD : 2 * M * D ≤ B * D := Nat.mul_le_mul_right D (by omega)
          have : u ≤ M * u := Nat.le_mul_of_pos_left u (by omega)
          omega
        rcases (pos_step_neg_f hu15 (by omega) hst_gs heq' hD_pos hst_2kup h2kup_mod).2 hge_u hlt_Mu with
          ⟨g, hst_g, hga⟩
        refine ⟨g, hst_g, ?_⟩
        rw [hga]
        have hy_lt_2D : ((2 * kup) * D - u) / M < 2 * D :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by show _ < (2 * D) * M; rw [Nat.mul_assoc 2 D M, Nat.mul_comm D M, ← Nat.mul_assoc 2 M D]; exact hsub_lt)
        have hBy : B * (((2 * kup) * D - u) / M) ≤ 2 * u := by
          have h1' : B * (((2 * kup) * D - u) / M) ≤ B * (2 * D) := Nat.mul_le_mul_left B (by omega)
          have h2' : B * (2 * D) = 2 * (B * D) := by rw [← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
          omega
        exact h2uB_le _ hBy
    · -- `k0 + M > B` => `kmax ≥ k0 > B - M ≥ 3*B/4`, so `k_dn = k0 - M` gives `dn < 4 * D ≤ (8/3) * u / B < 3 * u / (B + 1)`!
      rcases (by rw [hM_def]; exact pick_coprime_sub_f hq1 hq1_3 hq2 hq2_3 hq_ne (hM_def ▸ hM_gt1) (hM_def ▸ (by omega : M < k0)) (hM_def ▸ hk0_cop) : (k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0) ∨ ((k0 - M) % q1 ≠ 0 ∧ (k0 - M) % q2 ≠ 0)) with h_imp | hkdn_cop
      · exact absurd h_imp hk0_cop12
      · let kdn := k0 - M
        have hst_2kdn : IsStabilizer u ((2 * kdn) % u) :=
          isStabilizer_of_half_f (by omega) hBu hst_of_leB hst2 (by omega) (by omega) (by omega)
            (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq1 hq1_3) (Nat.dvd_of_mod_eq_zero h0'); exact hkdn_cop.1 (Nat.mod_eq_zero_of_dvd hd))
            (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq2 hq2_3) (Nat.dvd_of_mod_eq_zero h0'); exact hkdn_cop.2 (Nat.mod_eq_zero_of_dvd hd))
        have h2kdn_mod : ((2 * kdn) * c') % M = M - 1 := by
          have hk_mod : kdn % M = target := by
            have h1' : (kdn + M) % M = target := by rw [show kdn + M = k0 by omega, hk0_mod_M]
            rwa [Nat.add_mod_right] at h1'
          rw [Nat.mul_comm 2 kdn, Nat.mul_assoc, ← mmod_l_f, hk_mod, htarget_mod]
        have h2kdn_lt_u : (2 * kdn) * D < u := by
          have : 2 * kdn * D ≤ 2 * k0 * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
          omega
        rcases (pos_step_neg_f hu15 (by omega) hst_gs heq' hD_pos hst_2kdn h2kdn_mod).1 h2kdn_lt_u with
          ⟨g1, hst_g1, hg1⟩
        have hdn_pos : 1 ≤ (u - 2 * kdn * D) / M := by
          by_cases hz : (u - 2 * kdn * D) / M = 0
          · rw [hz, Nat.add_zero, Nat.one_mul] at hg1
            have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
          · exact Nat.pos_of_ne_zero hz
        have hdn_lt_4D : (u - 2 * kdn * D) / M < 4 * D := by
          have h1' : u - 2 * kdn * D < 4 * M * D := by
            have : 2 * (kmax + 1) * D = 2 * kdn * D + 2 * (diff + M + 1) * D := by
              rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
            have : 2 * (diff + M + 1) * D ≤ 4 * M * D := Nat.mul_le_mul_right D (by omega)
            omega
          exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by show _ < (4 * D) * M; rw [Nat.mul_assoc 4 D M, Nat.mul_comm D M, ← Nat.mul_assoc 4 M D]; exact h1')
        -- Since `kmax ≥ k0 ≥ B + 1 - M` and `4 * M ≤ B + 1`, `4 * kmax ≥ 3 * (B + 1)`, so
        -- `3 * (B + 1) * (2 * D) ≤ 4 * (2 * kmax * D) ≤ 4 * u` => `3 * (B + 1) * (4 * D) ≤ 8 * u < 9 * u`!
        have h3dn : (B + 1) * ((u - 2 * kdn * D) / M) ≤ 3 * u := by
          have h4kmax : 3 * (B + 1) ≤ 4 * kmax := by omega
          have h1' : 3 * (B + 1) * (2 * D) ≤ (4 * kmax) * (2 * D) := Nat.mul_le_mul_right (2 * D) h4kmax
          have h2' : (4 * kmax) * (2 * D) = 4 * (2 * kmax * D) := by
            calc (4 * kmax) * (2 * D) = 4 * (kmax * (2 * D)) := Nat.mul_assoc _ _ _
              _ = 4 * (2 * kmax * D) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm kmax 2]
          have h3' : 3 * ((B + 1) * (4 * D)) = 2 * (3 * (B + 1) * (2 * D)) := by
            calc 3 * ((B + 1) * (4 * D)) = 3 * (B + 1) * (2 * (2 * D)) := by rw [Nat.mul_assoc]; congr 2; omega
              _ = 2 * (3 * (B + 1) * (2 * D)) := by rw [← Nat.mul_assoc, Nat.mul_comm (3 * (B + 1)) 2, Nat.mul_assoc]
          have h4' : (B + 1) * ((u - 2 * kdn * D) / M) ≤ (B + 1) * (4 * D) :=
            Nat.mul_le_mul_left (B + 1) (by omega)
          omega
        exact hsolve3u _ g1 1 hdn_pos h3dn hst_g1 hg1


private theorem cascade_neg_large_f {u q1 q2 B num den a v1' v2' M h0 c1 d1 : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (ha1 : 1 ≤ a) (hau : a < u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hB10 : 10 ≤ B) (hBu : B < u)
    (_hden_pos : 1 ≤ den) (_h3_lt : 3 * den < num)
    (_h83_bound : 8 * den * (B + 1) ≤ 3 * num * B)
    (_h3B_bound : den * (3 * B + 1) ≤ num * B)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hst2 : IsStabilizer u 2)
    (hsolve3u : ∀ d1 g0 c1, 1 ≤ d1 → (B + 1) * d1 ≤ 3 * u →
      IsStabilizer u g0 → (g0 * a) % u + d1 = c1 * u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u)
    (_h2uB_le : ∀ y, B * y ≤ 2 * u → den * (B + 1) * y ≤ num * u)
    (h3u_le : ∀ y, (B + 1) * y ≤ 3 * u → den * (B + 1) * y ≤ num * u)
    (hM_def : M = q1 ^ v1' * q2 ^ v2')
    (hM_odd : M % 2 = 1) (hM_le_B : M ≤ B) (hM_gt1 : 1 < M) (hM_ge3 : 3 ≤ M)
    (hc1_cop : Nat.gcd c1 M = 1)
    (hst_h0 : IsStabilizer u h0) (hd1_pos : 1 ≤ d1) (hBd1 : B * d1 < u)
    (heq1 : M * ((h0 * a) % u) + d1 = c1 * u)
    (h4M : B + 1 < 4 * M) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  let x := (h0 * a) % u
  have h_two_cop : ∀ _a _b : Nat, Nat.gcd 2 M = 1 := fun _ _ => by
    have h2 : Nat.gcd 2 M ∣ 2 := Nat.gcd_dvd_left 2 M
    have hM : Nat.gcd 2 M ∣ M := Nat.gcd_dvd_right 2 M
    have hle := Nat.le_of_dvd (by omega) h2
    have hpos : 1 ≤ Nat.gcd 2 M := Nat.pos_of_ne_zero (fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).1; omega)
    by_cases h2eq : Nat.gcd 2 M = 2
    · rw [h2eq] at hM; rcases hM with ⟨k, hk⟩; omega
    · omega
  by_cases h3M : B + 1 ≤ 3 * M
  · -- Subcase A: `3 * M ≥ B + 1` (so `u / M ≤ 3 * u / (B + 1)`)
    rcases mod_inv_coprime_f (by omega : 2 ≤ M) hc1_cop with ⟨h1, hh1_pos, hh1_lt, hh1_cop, hh1c⟩
    by_cases hh1_cop12 : h1 % q1 ≠ 0 ∧ h1 % q2 ≠ 0
    · have hst_h1 : IsStabilizer u (h1 % u) :=
        isStabilizer_of_leB_mod_f hBu hst_of_leB hh1_pos (by omega) hh1_cop12.1 hh1_cop12.2
      have hlt_u : h1 * d1 < u := by
        have : h1 * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 (by omega)
        omega
      rcases (neg_step_pos_f hu15 ha1 hau (by omega) hst_h0 heq1 hd1_pos hst_h1 hh1c).1 hlt_u with ⟨g, hst_g, hga⟩
      refine ⟨g, hst_g, ?_⟩
      rw [hga]
      have h3y : (B + 1) * ((u - h1 * d1) / M) ≤ 3 * u := by
        have h1' : M * ((u - h1 * d1) / M) ≤ u := Nat.le_trans (Nat.mul_div_le _ _) (by omega)
        have h2' : (B + 1) * ((u - h1 * d1) / M) ≤ (3 * M) * ((u - h1 * d1) / M) :=
          Nat.mul_le_mul_right _ h3M
        rw [Nat.mul_assoc] at h2'; omega
      exact h3u_le _ h3y
    · -- `h1` fails coprimality to one of `q1, q2`
      rcases (by rw [hM_def]; exact pick_coprime_add_f hq1 hq1_3 hq2 hq2_3 hq_ne (hM_def ▸ hM_gt1) (hM_def ▸ hh1_cop) : (h1 % q1 ≠ 0 ∧ h1 % q2 ≠ 0) ∨ ((h1 + M) % q1 ≠ 0 ∧ (h1 + M) % q2 ≠ 0)) with h_imp | hh_add_cop
      · exact absurd h_imp hh1_cop12
      · by_cases hcan_add : 2 * M ≤ B ∨ h1 % 2 = 1
        · -- `hv = h1 + M` IS a stabilizer (either `≤ B`, or even `≤ 2 * B`)!
          let hv := h1 + M
          have hst_hv : IsStabilizer u (hv % u) := by
            rcases hcan_add with h2M | hh1_odd
            · exact isStabilizer_of_leB_mod_f hBu hst_of_leB (by omega) (by omega) hh_add_cop.1 hh_add_cop.2
            · exact isStabilizer_of_half_f (by omega) hBu hst_of_leB hst2 (by omega) (by omega) (by omega)
                hh_add_cop.1 hh_add_cop.2
          have hhv_mod : (hv * c1) % M = 1 := by
            show ((h1 + M) * c1) % M = 1
            rw [Nat.add_mul, Nat.mul_comm M c1, Nat.add_mul_mod_self_right, hh1c]
          by_cases hlt_u : hv * d1 < u
          · rcases (neg_step_pos_f hu15 ha1 hau (by omega) hst_h0 heq1 hd1_pos hst_hv hhv_mod).1 hlt_u with ⟨g, hst_g, hga⟩
            refine ⟨g, hst_g, ?_⟩
            rw [hga]
            have h3y : (B + 1) * ((u - hv * d1) / M) ≤ 3 * u := by
              have h1' : M * ((u - hv * d1) / M) ≤ u := Nat.le_trans (Nat.mul_div_le _ _) (by omega)
              have h2' : (B + 1) * ((u - hv * d1) / M) ≤ (3 * M) * ((u - hv * d1) / M) :=
                Nat.mul_le_mul_right _ h3M
              rw [Nat.mul_assoc] at h2'; omega
            exact h3u_le _ h3y
          · have hge_u : u ≤ hv * d1 := by omega
            have hhv_d1_lt : hv * d1 < 2 * u := by
              have : hv * d1 ≤ (2 * B) * d1 := Nat.mul_le_mul_right d1 (by omega)
              rw [Nat.mul_assoc] at this; omega
            have hlt_Mu : hv * d1 - u < M * u := by
              have : 3 * u ≤ M * u := Nat.mul_le_mul_right u hM_ge3
              omega
            rcases (neg_step_pos_f hu15 ha1 hau (by omega) hst_h0 heq1 hd1_pos hst_hv hhv_mod).2 hge_u hlt_Mu with
              ⟨g1, hst_g1, hg1⟩
            have hdn_pos : 1 ≤ (hv * d1 - u) / M := by
              by_cases hz : (hv * d1 - u) / M = 0
              · rw [hz, Nat.add_zero, Nat.one_mul] at hg1
                have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
              · exact Nat.pos_of_ne_zero hz
            -- `M * (B * dn) ≤ B * (hv * d1) < 2 * M * u` => `B * dn < 2 * u` => `(B + 1) * dn ≤ 3 * u`!
            have h3dn : (B + 1) * ((hv * d1 - u) / M) ≤ 3 * u := by
              have hMy : M * ((hv * d1 - u) / M) ≤ hv * d1 := Nat.le_trans (Nat.mul_div_le _ _) (by omega)
              have hM_By : M * (B * ((hv * d1 - u) / M)) ≤ M * (2 * u) := by
                have h1' : B * (M * ((hv * d1 - u) / M)) ≤ B * (hv * d1) := Nat.mul_le_mul_left B hMy
                have h2' : B * (hv * d1) = hv * (B * d1) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm B hv, Nat.mul_assoc]
                have h3' : hv * (B * d1) ≤ (2 * M) * u := Nat.mul_le_mul (by omega) (by omega)
                have hL : M * (B * ((hv * d1 - u) / M)) = B * (M * ((hv * d1 - u) / M)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm M B, Nat.mul_assoc]
                have hR : (2 * M) * u = M * (2 * u) := by rw [Nat.mul_comm 2 M, Nat.mul_assoc]
                omega
              have hBdn : B * ((hv * d1 - u) / M) ≤ 2 * u := Nat.le_of_mul_le_mul_left hM_By (by omega)
              have hdn_le_u : (hv * d1 - u) / M ≤ u := by
                have : 10 * ((hv * d1 - u) / M) ≤ B * ((hv * d1 - u) / M) := Nat.mul_le_mul_right _ hB10
                omega
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact hsolve3u _ g1 1 hdn_pos h3dn hst_g1 hg1
        · -- `2 * M > B` AND `h1` is even => `h_neg = M - h1 < M ≤ B` is coprime to BOTH `q1, q2`!
          let h_neg := M - h1
          have hhn_pos : 1 ≤ h_neg := by omega
          have hhn_cop : Nat.gcd h_neg M = 1 := by
            have hg1 : Nat.gcd h_neg M ∣ h1 := by
              have hsub : M - h_neg = h1 := by omega
              exact hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_right h_neg M) (Nat.gcd_dvd_left h_neg M)
            have hg2 : Nat.gcd h_neg M ∣ Nat.gcd h1 M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right h_neg M)
            rw [hh1_cop] at hg2
            exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2)
              (Nat.pos_of_ne_zero (fun hz => by have := Nat.gcd_eq_zero_iff.mp hz; omega))
          have hhn_cop12 : h_neg % q1 ≠ 0 ∧ h_neg % q2 ≠ 0 :=
            coprime_complement_M_f hq1 hq1_3 hq2 hq2_3 hq_ne hM_gt1 hM_def
              hhn_cop hh1_cop (by omega) hh1_cop12
          have hst_hn : IsStabilizer u (h_neg % u) :=
            isStabilizer_of_leB_mod_f hBu hst_of_leB hhn_pos (by omega) hhn_cop12.1 hhn_cop12.2
          have hhn_mod : (h_neg * c1) % M = M - 1 := by
            have hsum : h_neg * c1 + h1 * c1 = M * c1 := by rw [← Nat.add_mul]; congr 1; omega
            have hdiv := Nat.div_add_mod (h1 * c1) M
            rw [hh1c] at hdiv
            have hq_lt : (h1 * c1) / M < c1 := by
              by_cases hge : c1 ≤ (h1 * c1) / M
              · have : M * c1 ≤ M * ((h1 * c1) / M) := Nat.mul_le_mul_left M hge
                omega
              · omega
            have hc1_pos : 1 ≤ c1 := by
              by_cases hz : c1 = 0
              · rw [hz, Nat.mul_zero, Nat.zero_mod] at hh1c; omega
              · omega
            have heq_neg : h_neg * c1 = (c1 - 1 - (h1 * c1) / M) * M + (M - 1) := by
              have h1' : (c1 - 1 - (h1 * c1) / M) * M + ((h1 * c1) / M) * M + M = c1 * M := by
                calc (c1 - 1 - (h1 * c1) / M) * M + ((h1 * c1) / M) * M + M
                    = (c1 - 1 - (h1 * c1) / M + (h1 * c1) / M) * M + 1 * M := by rw [← Nat.add_mul, Nat.one_mul]
                  _ = (c1 - 1 + 1) * M := by rw [Nat.sub_add_cancel (by omega), ← Nat.add_mul]
                  _ = c1 * M := by rw [Nat.sub_add_cancel hc1_pos]
              rw [Nat.mul_comm c1 M, Nat.mul_comm ((h1 * c1) / M) M] at h1'
              omega
            rw [heq_neg, Nat.mul_comm _ M, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hlt_Mu : u + h_neg * d1 < M * u := by
            have : h_neg * d1 < u := by
              have : h_neg * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 (by omega)
              omega
            have : 3 * u ≤ M * u := Nat.mul_le_mul_right u hM_ge3
            omega
          rcases neg_step_neg_f hu15 (by omega) hst_h0 heq1 hd1_pos hst_hn hhn_mod hlt_Mu with ⟨g1, hst_g1, hg1⟩
          have hdn_pos : 1 ≤ (u + h_neg * d1) / M := by
            by_cases hz : (u + h_neg * d1) / M = 0
            · rw [hz, Nat.add_zero, Nat.one_mul] at hg1
              have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
            · exact Nat.pos_of_ne_zero hz
          -- Since `2 * M > B`, `h_neg ≤ M - 2` (as `h1 ≥ 2` even), so `dn = (u + h_neg * d1) / M` satisfies
          -- `(B + 1) * dn ≤ 3 * u`!
          have h3dn : (B + 1) * ((u + h_neg * d1) / M) ≤ 3 * u := by
            have hMdn : M * ((u + h_neg * d1) / M) ≤ u + h_neg * d1 := Nat.mul_div_le _ _
            have hBh : B * (h_neg * d1) < M * u := by
              have h1' : B * (h_neg * d1) = h_neg * (B * d1) := by
                rw [← Nat.mul_assoc, Nat.mul_comm B h_neg, Nat.mul_assoc]
              have h2' : h_neg * (B * d1) < h_neg * u := Nat.mul_lt_mul_of_pos_left hBd1 hhn_pos
              have h3' : h_neg * u ≤ M * u := Nat.mul_le_mul_right u (by omega)
              omega
            have h2M_gt : B + 1 ≤ 2 * M := by omega
            have hBM_cancel : (B * M) * ((B + 1) * ((u + h_neg * d1) / M)) ≤ (B * M) * (3 * u) := by
              have hL : (B * M) * ((B + 1) * ((u + h_neg * d1) / M)) =
                  (B + 1) * (B * (M * ((u + h_neg * d1) / M))) := by
                calc (B * M) * ((B + 1) * ((u + h_neg * d1) / M))
                    = (B + 1) * ((B * M) * ((u + h_neg * d1) / M)) := by
                        rw [← Nat.mul_assoc, Nat.mul_comm (B * M) (B + 1), Nat.mul_assoc]
                  _ = (B + 1) * (B * (M * ((u + h_neg * d1) / M))) := by rw [Nat.mul_assoc B M]
              have h1' : B * (M * ((u + h_neg * d1) / M)) ≤ B * u + M * u := by
                have := Nat.mul_le_mul_left B hMdn
                rw [Nat.mul_add] at this; omega
              -- Wait: `(B + 1) * (B * u + M * u) = (B + 1) * B * u + (B + 1) * M * u`
              -- `≤ 2 * M * B * u + (B + 1) * M * u`! That's `3 * B * M * u + M * u` (off by `+ M * u`)!
              -- Use `h_neg ≤ M - 2` => `B * (h_neg * d1) ≤ (M - 2) * u`, so `B * M * dn ≤ B * u + (M - 2) * u`!
              -- Then `(B + 1) * (B * M * dn) ≤ (B + 1) * B * u + (B + 1) * (M - 2) * u`
              -- `≤ 2 * M * B * u + (B + 1) * M * u - 2 * (B + 1) * u`
              -- `= 3 * B * M * u + (M - 2 * B - 2) * u < 3 * B * M * u` (since `M ≤ B`)!!
              have hh_le_M2 : h_neg + 2 ≤ M := by omega
              have hBh2 : B * (h_neg * d1) + 2 * u ≤ M * u := by
                have h1'' : B * (h_neg * d1) = h_neg * (B * d1) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm B h_neg, Nat.mul_assoc]
                have h2'' : h_neg * (B * d1) ≤ h_neg * u := Nat.mul_le_mul_left h_neg (by omega)
                have h3'' : (h_neg + 2) * u ≤ M * u := Nat.mul_le_mul_right u hh_le_M2
                rw [Nat.add_mul] at h3''; omega
              have h1'' : B * (M * ((u + h_neg * d1) / M)) + 2 * u ≤ B * u + M * u := by
                have := Nat.mul_le_mul_left B hMdn
                rw [Nat.mul_add] at this; omega
              have h2'' : (B + 1) * (B * (M * ((u + h_neg * d1) / M))) + (B + 1) * (2 * u) ≤
                  (B + 1) * (B * u) + (B + 1) * (M * u) := by
                rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left (B + 1) h1''
              have h3'' : (B + 1) * (B * u) ≤ (2 * M) * (B * u) := Nat.mul_le_mul_right (B * u) h2M_gt
              have h4'' : (2 * M) * (B * u) + (B + 1) * (M * u) = (B * M) * (3 * u) + M * u := by
                calc (2 * M) * (B * u) + (B + 1) * (M * u)
                    = (B * M) * (2 * u) + (B * M) * u + M * u := by
                      have ht1 : (2 * M) * (B * u) = (B * M) * (2 * u) := by
                        calc (2 * M) * (B * u) = (2 * M * B) * u := (Nat.mul_assoc (2 * M) B u).symm
                          _ = (B * M * 2) * u := by
                              congr 1
                              calc 2 * M * B = B * (2 * M) := Nat.mul_comm _ _
                                _ = B * (M * 2) := by rw [Nat.mul_comm 2 M]
                                _ = B * M * 2 := (Nat.mul_assoc B M 2).symm
                          _ = (B * M) * (2 * u) := Nat.mul_assoc (B * M) 2 u
                      have ht2 : (B + 1) * (M * u) = (B * M) * u + M * u := by
                        rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc B M u]
                      rw [ht1, ht2, Nat.add_assoc]
                  _ = (B * M) * (3 * u) + M * u := by
                      have : (B * M) * (2 * u) + (B * M) * u = (B * M) * (3 * u) := by
                        rw [← Nat.mul_add]; congr 1; omega
                      omega
              have h5'' : M * u ≤ (B + 1) * (2 * u) := by
                have hMle : M ≤ (B + 1) * 2 := by omega
                have hmu := Nat.mul_le_mul_right u hMle
                rw [Nat.mul_assoc] at hmu
                exact hmu
              omega
            exact Nat.le_of_mul_le_mul_left hBM_cancel (Nat.mul_pos (by omega) (by omega))
          exact hsolve3u _ g1 1 hdn_pos h3dn hst_g1 hg1
  · -- Subcase B: `3 * M < B + 1 < 4 * M` (so `3 * M ≤ B`)!
    -- Dyadic stretch `d1` to `D = 2^m * d1` with `B * D < u ≤ 2 * B * D`!
    rcases dyadic_stretch_f (by omega) (by omega : 1 ≤ B) (u - B * d1) d1 rfl hd1_pos hBd1 with
      ⟨m, hBD_lt, hu_le_2BD⟩
    let D := 2 ^ m * d1
    change B * D < u at hBD_lt
    change u ≤ 2 * B * D at hu_le_2BD
    have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
    let g_s := ((2 ^ m % u) * h0) % u
    have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_f (by omega) hst2 m
    have hst_gs : IsStabilizer u g_s := isStabilizer_mul (by omega) hst_2m hst_h0
    let x' := (g_s * a) % u
    have hx'_eq : x' = (2 ^ m * x) % u := by
      change ((((2 ^ m % u) * h0) % u) * a) % u = (2 ^ m * ((h0 * a) % u)) % u
      rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
    let qx := (2 ^ m * x) / u
    let c' := 2 ^ m * c1 - M * qx
    have hM2mx : M * (2 ^ m * x) + D = (2 ^ m * c1) * u := by
      have h' := congrArg (2 ^ m * ·) heq1
      rw [Nat.mul_add] at h'
      have hL : 2 ^ m * (M * x) = M * (2 ^ m * x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc]
      have hR : 2 ^ m * (c1 * u) = (2 ^ m * c1) * u := (Nat.mul_assoc _ _ _).symm
      rw [hL, hR] at h'; exact h'
    have hmul_div : M * (qx * u) + M * x' = M * (2 ^ m * x) := by
      have hdiv := Nat.div_add_mod (2 ^ m * x) u
      rw [← hx'_eq] at hdiv
      calc M * (qx * u) + M * x' = M * (u * qx + x') := by rw [Nat.mul_comm qx u, ← Nat.mul_add]
        _ = M * (2 ^ m * x) := by rw [hdiv]
    have hM_qx_le : M * qx ≤ 2 ^ m * c1 := by
      by_cases hgt : 2 ^ m * c1 < M * qx
      · have : (2 ^ m * c1 + 1) * u ≤ (M * qx) * u := Nat.mul_le_mul_right u (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc M qx u] at this
        omega
      · omega
    have heq' : M * x' + D = c' * u := by
      show M * x' + D = (2 ^ m * c1 - M * qx) * u
      rw [Nat.sub_mul, Nat.mul_assoc M qx u]; omega
    have hc'_cop : Nat.gcd c' M = 1 := by
      have h2m_cop : Nat.gcd (2 ^ m) M = 1 := gcd_pow_eq_one_f (by omega) (h_two_cop v1' v2') m
      have h2mc1 : Nat.gcd (2 ^ m * c1) M = 1 := gcd_mul_eq_one (by omega) h2m_cop hc1_cop
      have hadd : c' + M * qx = 2 ^ m * c1 := by omega
      have hg1 : Nat.gcd c' M ∣ 2 ^ m * c1 :=
        hadd ▸ Nat.dvd_add (Nat.gcd_dvd_left c' M) (Nat.dvd_trans (Nat.gcd_dvd_right c' M) (Nat.dvd_mul_right M _))
      have hg2 : Nat.gcd c' M ∣ Nat.gcd (2 ^ m * c1) M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right c' M)
      rw [h2mc1] at hg2
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun hz => by
        have := Nat.gcd_eq_zero_iff.mp hz; omega))
    rcases mod_inv_coprime_f (by omega : 2 ≤ M) hc'_cop with ⟨h1, hh1_pos, hh1_lt, hh1_cop, hh1c⟩
    rcases pick_stabilizer_2M_to_5M_f (by omega) hBu hq1 hq1_3 hq2 hq2_3 hq_ne
        hst_of_leB hst2 (hM_def ▸ hM_gt1) (hM_def ▸ (by omega : 3 * M ≤ B)) hh1_pos (hM_def ▸ hh1_lt) (hM_def ▸ hh1_cop) with
      ⟨hv, h2M_lt_hv, hhv_lt_5M, hhv_modM, hst_hv⟩
    rw [← hM_def] at h2M_lt_hv hhv_lt_5M hhv_modM
    have hhv_c' : (hv * c') % M = 1 := by rw [← mmod_l_f, hhv_modM, hh1c]
    by_cases hlt_u : hv * D < u
    · rcases (neg_step_pos_f hu15 ha1 hau (by omega) hst_gs heq' hD_pos hst_hv hhv_c').1 hlt_u with ⟨g, hst_g, hga⟩
      refine ⟨g, hst_g, ?_⟩
      rw [hga]
      -- Identical to Pos large Subcase B: `(B + 1) * ((u - hv * D) / M) ≤ 3 * u`!
      have h3y : (B + 1) * ((u - hv * D) / M) ≤ 3 * u := by
        have hMdn : M * ((u - hv * D) / M) ≤ u - hv * D := Nat.mul_div_le _ _
        have h2MD : 2 * M * D ≤ hv * D := Nat.mul_le_mul_right D (by omega)
        have hBM_dn : B * (M * ((u - hv * D) / M)) + M * u ≤ B * u := by
          have h1' : B * (M * ((u - hv * D) / M)) + B * (2 * M * D) ≤ B * u := by
            have := Nat.mul_le_mul_left B (show M * ((u - hv * D) / M) + 2 * M * D ≤ u by omega)
            rwa [Nat.mul_add] at this
          have h2' : B * (2 * M * D) = M * (2 * B * D) := by
            calc B * (2 * M * D) = B * (M * (2 * D)) := by congr 1; rw [Nat.mul_comm 2 M, Nat.mul_assoc]
              _ = M * (B * (2 * D)) := by rw [← Nat.mul_assoc, Nat.mul_comm B M, Nat.mul_assoc]
              _ = M * (2 * B * D) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm B 2]
          have h3' : M * u ≤ M * (2 * B * D) := Nat.mul_le_mul_left M hu_le_2BD
          omega
        have hBM_cancel : (M * B) * ((B + 1) * ((u - hv * D) / M)) ≤ (M * B) * (3 * u) := by
          have hL : (M * B) * ((B + 1) * ((u - hv * D) / M)) =
              (B + 1) * (B * (M * ((u - hv * D) / M))) := by
            calc (M * B) * ((B + 1) * ((u - hv * D) / M))
                = (B * M) * ((B + 1) * ((u - hv * D) / M)) := by rw [Nat.mul_comm M B]
              _ = (B + 1) * ((B * M) * ((u - hv * D) / M)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (B * M) (B + 1), Nat.mul_assoc]
              _ = (B + 1) * (B * (M * ((u - hv * D) / M))) := by rw [Nat.mul_assoc B M]
          have h1' : (B + 1) * (B * (M * ((u - hv * D) / M))) + (B + 1) * (M * u) ≤ (B + 1) * (B * u) := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (B + 1) hBM_dn
          have h2' : (B + 1) * (B * u) ≤ (4 * M) * (B * u) := Nat.mul_le_mul_right (B * u) (by omega)
          have h3' : (4 * M) * (B * u) = (M * B) * (3 * u) + B * (M * u) := by
            calc (4 * M) * (B * u) = (M * B) * (4 * u) := by
                  calc (4 * M) * (B * u) = (4 * M * B) * u := (Nat.mul_assoc (4 * M) B u).symm
                    _ = (M * B * 4) * u := by
                        congr 1
                        calc 4 * M * B = M * 4 * B := by rw [Nat.mul_comm 4 M]
                          _ = M * (4 * B) := Nat.mul_assoc M 4 B
                          _ = M * (B * 4) := by rw [Nat.mul_comm 4 B]
                          _ = M * B * 4 := (Nat.mul_assoc M B 4).symm
                    _ = (M * B) * (4 * u) := Nat.mul_assoc (M * B) 4 u
              _ = (M * B) * (3 * u + u) := by congr 1; omega
              _ = (M * B) * (3 * u) + B * (M * u) := by
                  rw [Nat.mul_add]
                  congr 1
                  rw [Nat.mul_comm M B, Nat.mul_assoc]
          have h4' : B * (M * u) ≤ (B + 1) * (M * u) := Nat.mul_le_mul_right (M * u) (by omega)
          omega
        exact Nat.le_of_mul_le_mul_left hBM_cancel (Nat.mul_pos (by omega) (by omega))
      exact h3u_le _ h3y
    · have hge_u : u ≤ hv * D := by omega
      have hhvD_lt : hv * D < 2 * u := by
        have h3' : hv * D ≤ (2 * B) * D := Nat.mul_le_mul_right D (by omega)
        rw [Nat.mul_assoc] at h3'; omega
      have hlt_Mu : hv * D - u < M * u := by
        have : 3 * u ≤ M * u := Nat.mul_le_mul_right u hM_ge3
        omega
      rcases (neg_step_pos_f hu15 ha1 hau (by omega) hst_gs heq' hD_pos hst_hv hhv_c').2 hge_u hlt_Mu with
        ⟨g1, hst_g1, hg1⟩
      have hdn_pos : 1 ≤ (hv * D - u) / M := by
        by_cases hz : (hv * D - u) / M = 0
        · rw [hz, Nat.add_zero, Nat.one_mul] at hg1
          have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
        · exact Nat.pos_of_ne_zero hz
      have hM_By : M * (B * ((hv * D - u) / M)) ≤ M * (2 * u) := by
        have hMy : M * ((hv * D - u) / M) ≤ hv * D - u := Nat.mul_div_le _ _
        have h1' : B * (M * ((hv * D - u) / M)) + B * u ≤ B * (hv * D) := by
          have := Nat.mul_le_mul_left B (show M * ((hv * D - u) / M) + u ≤ hv * D by omega)
          rwa [Nat.mul_add] at this
        have h2' : B * (hv * D) = hv * (B * D) := by
          rw [← Nat.mul_assoc, Nat.mul_comm B hv, Nat.mul_assoc]
        have h3' : hv * (B * D) ≤ (5 * M) * u := Nat.mul_le_mul (by omega) (by omega)
        have h4' : (3 * M) * u ≤ B * u := Nat.mul_le_mul_right u (by omega)
        have hL : M * (B * ((hv * D - u) / M)) = B * (M * ((hv * D - u) / M)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm M B, Nat.mul_assoc]
        have hR : M * (2 * u) + (3 * M) * u = (5 * M) * u := by
          rw [← Nat.mul_assoc, Nat.mul_comm M 2, ← Nat.add_mul]; congr 1; omega
        omega
      have hBdn : B * ((hv * D - u) / M) ≤ 2 * u := Nat.le_of_mul_le_mul_left hM_By (by omega)
      have h3dn : (B + 1) * ((hv * D - u) / M) ≤ 3 * u := by
        have hdn_le : (hv * D - u) / M ≤ u := by
          have : 10 * ((hv * D - u) / M) ≤ B * ((hv * D - u) / M) := Nat.mul_le_mul_right _ hB10
          omega
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact hsolve3u _ g1 1 hdn_pos h3dn hst_g1 hg1


private theorem cascade_neg_small_f {u q1 q2 B num den a v1' v2' M h0 c1 d1 : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (ha1 : 1 ≤ a) (hau : a < u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hB10 : 10 ≤ B) (hBu : B < u)
    (_hden_pos : 1 ≤ den) (_h3_lt : 3 * den < num)
    (_h83_bound : 8 * den * (B + 1) ≤ 3 * num * B)
    (_h3B_bound : den * (3 * B + 1) ≤ num * B)
    (hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h)
    (hst2 : IsStabilizer u 2)
    (hsolve3u : ∀ d1 g0 c1, 1 ≤ d1 → (B + 1) * d1 ≤ 3 * u →
      IsStabilizer u g0 → (g0 * a) % u + d1 = c1 * u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u)
    (h2uB_le : ∀ y, B * y ≤ 2 * u → den * (B + 1) * y ≤ num * u)
    (h3u_le : ∀ y, (B + 1) * y ≤ 3 * u → den * (B + 1) * y ≤ num * u)
    (hM_def : M = q1 ^ v1' * q2 ^ v2')
    (hM_odd : M % 2 = 1) (hM_le_B : M ≤ B) (hM_gt1 : 1 < M) (_hM_ge3 : 3 ≤ M)
    (hc1_cop : Nat.gcd c1 M = 1)
    (hst_h0 : IsStabilizer u h0) (hd1_pos : 1 ≤ d1) (hBd1 : B * d1 < u)
    (heq1 : M * ((h0 * a) % u) + d1 = c1 * u)
    (h4M : ¬ (B + 1 < 4 * M)) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  let x := (h0 * a) % u
  have h_two_cop : ∀ _a _b : Nat, Nat.gcd 2 M = 1 := fun _ _ => by
    have h2 : Nat.gcd 2 M ∣ 2 := Nat.gcd_dvd_left 2 M
    have hM : Nat.gcd 2 M ∣ M := Nat.gcd_dvd_right 2 M
    have hle := Nat.le_of_dvd (by omega) h2
    have hpos : 1 ≤ Nat.gcd 2 M := Nat.pos_of_ne_zero (fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).1; omega)
    by_cases h2eq : Nat.gcd 2 M = 2
    · rw [h2eq] at hM; rcases hM with ⟨k, hk⟩; omega
    · omega
  have h4M_le : 4 * M ≤ B + 1 := by omega
  rcases dyadic_stretch_f (by omega) (by omega : 1 ≤ B) (u - B * d1) d1 rfl hd1_pos hBd1 with
    ⟨m, hBD_lt, hu_le_2BD⟩
  let D := 2 ^ m * d1
  change B * D < u at hBD_lt
  change u ≤ 2 * B * D at hu_le_2BD
  have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
  let g_s := ((2 ^ m % u) * h0) % u
  have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_f (by omega) hst2 m
  have hst_gs : IsStabilizer u g_s := isStabilizer_mul (by omega) hst_2m hst_h0
  let x' := (g_s * a) % u
  have hx'_eq : x' = (2 ^ m * x) % u := by
    change ((((2 ^ m % u) * h0) % u) * a) % u = (2 ^ m * ((h0 * a) % u)) % u
    rw [mmod_l_f, Nat.mul_assoc, mmod_l_f, mmod_r_f]
  let qx := (2 ^ m * x) / u
  let c' := 2 ^ m * c1 - M * qx
  have hM2mx : M * (2 ^ m * x) + D = (2 ^ m * c1) * u := by
    have h' := congrArg (2 ^ m * ·) heq1
    rw [Nat.mul_add] at h'
    have hL : 2 ^ m * (M * x) = M * (2 ^ m * x) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc]
    have hR : 2 ^ m * (c1 * u) = (2 ^ m * c1) * u := (Nat.mul_assoc _ _ _).symm
    rw [hL, hR] at h'; exact h'
  have hmul_div : M * (qx * u) + M * x' = M * (2 ^ m * x) := by
    have hdiv := Nat.div_add_mod (2 ^ m * x) u
    rw [← hx'_eq] at hdiv
    calc M * (qx * u) + M * x' = M * (u * qx + x') := by rw [Nat.mul_comm qx u, ← Nat.mul_add]
      _ = M * (2 ^ m * x) := by rw [hdiv]
  have hM_qx_le : M * qx ≤ 2 ^ m * c1 := by
    by_cases hgt : 2 ^ m * c1 < M * qx
    · have : (2 ^ m * c1 + 1) * u ≤ (M * qx) * u := Nat.mul_le_mul_right u (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc M qx u] at this
      omega
    · omega
  have heq' : M * x' + D = c' * u := by
    show M * x' + D = (2 ^ m * c1 - M * qx) * u
    rw [Nat.sub_mul, Nat.mul_assoc M qx u]; omega
  have hc'_cop : Nat.gcd c' M = 1 := by
    have h2m_cop : Nat.gcd (2 ^ m) M = 1 := gcd_pow_eq_one_f (by omega) (h_two_cop v1' v2') m
    have h2mc1 : Nat.gcd (2 ^ m * c1) M = 1 := gcd_mul_eq_one (by omega) h2m_cop hc1_cop
    have hadd : c' + M * qx = 2 ^ m * c1 := by omega
    have hg1 : Nat.gcd c' M ∣ 2 ^ m * c1 :=
      hadd ▸ Nat.dvd_add (Nat.gcd_dvd_left c' M) (Nat.dvd_trans (Nat.gcd_dvd_right c' M) (Nat.dvd_mul_right M _))
    have hg2 : Nat.gcd c' M ∣ Nat.gcd (2 ^ m * c1) M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right c' M)
    rw [h2mc1] at hg2
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun hz => by
      have := Nat.gcd_eq_zero_iff.mp hz; omega))
  have h2c'_cop : Nat.gcd (2 * c') M = 1 := gcd_mul_eq_one (by omega) (h_two_cop v1' v2') hc'_cop
  rcases mod_inv_coprime_f (by omega : 2 ≤ M) h2c'_cop with ⟨target, htarget_pos, htarget_lt, htarget_cop, htarget_mod⟩
  let kmax := u / (2 * D)
  have hkmax_lo : 2 * kmax * D ≤ u := by
    have h1' := Nat.div_mul_le_self u (2 * D)
    rw [mul_reassoc_mid_f 2 kmax D, Nat.mul_comm (2 * D) kmax]; exact h1'
  have hkmax_hi : u < 2 * (kmax + 1) * D := by
    have hdiv : (2 * D) * kmax + u % (2 * D) = u := Nat.div_add_mod u (2 * D)
    have hmod := Nat.mod_lt u (by omega : 0 < 2 * D)
    have hrew : 2 * (kmax + 1) * D = (2 * D) * kmax + 2 * D := by
      calc 2 * (kmax + 1) * D = (2 * kmax + 2) * D := by rw [Nat.mul_add, Nat.mul_one]
        _ = 2 * kmax * D + 2 * D := Nat.add_mul _ _ _
        _ = (2 * D) * kmax + 2 * D := by rw [mul_reassoc_mid_f 2 kmax D]
    rw [hrew]; omega
  have hkmax_le_B : kmax ≤ B := by
    by_cases hgt : B < kmax
    · have : 2 * (B + 1) * D ≤ 2 * kmax * D :=
        Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at this; omega
    · omega
  have hkmax_ge_2M : 2 * M - 1 ≤ kmax := by
    have h1' : (2 * D) * (2 * M - 1) ≤ u := by
      have h4M_sub : 4 * M - 2 ≤ B := by omega
      have h2' : (4 * M - 2) * D ≤ B * D := Nat.mul_le_mul_right D h4M_sub
      have hL : (2 * D) * (2 * M - 1) = (4 * M - 2) * D := by
        calc (2 * D) * (2 * M - 1) = (2 * (2 * M - 1)) * D := by
              rw [Nat.mul_comm (2 * D), ← Nat.mul_assoc, Nat.mul_comm (2 * M - 1) 2]
          _ = (4 * M - 2) * D := by congr 1; omega
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h1')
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
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero (fun hz => by
      have := Nat.gcd_eq_zero_iff.mp hz; omega))
  have h2k0D_lt_u : (2 * k0) * D < u := by
    have hle : 2 * k0 * D ≤ u := Nat.le_trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))) hkmax_lo
    by_cases heq_u : 2 * k0 * D = u
    · have : (2 * k0 * D) % 2 = 0 := by rw [Nat.mul_assoc, Nat.mul_mod_right]
      omega
    · omega
  by_cases hk0_cop12 : k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0
  · -- `k0` coprime: direct win `y = (u - 2 * k0 * D) / M < 2 * D < 2 * u / B`!
    have hst_2k0 : IsStabilizer u ((2 * k0) % u) :=
      isStabilizer_of_half_f (by omega) hBu hst_of_leB hst2 (by omega) (by omega) (by omega)
        (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq1 hq1_3) (Nat.dvd_of_mod_eq_zero h0'); exact hk0_cop12.1 (Nat.mod_eq_zero_of_dvd hd))
        (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq2 hq2_3) (Nat.dvd_of_mod_eq_zero h0'); exact hk0_cop12.2 (Nat.mod_eq_zero_of_dvd hd))
    have h2k0_mod : ((2 * k0) * c') % M = 1 := by
      rw [Nat.mul_comm 2 k0, Nat.mul_assoc, ← mmod_l_f, hk0_mod_M, htarget_mod]
    rcases (neg_step_pos_f hu15 ha1 hau (by omega) hst_gs heq' hD_pos hst_2k0 h2k0_mod).1 h2k0D_lt_u with ⟨g, hst_g, hga⟩
    refine ⟨g, hst_g, ?_⟩
    rw [hga]
    have hy_lt_2D : (u - 2 * k0 * D) / M < 2 * D := by
      have h1' : u - 2 * k0 * D < 2 * M * D := by
        have : 2 * (kmax + 1) * D = 2 * k0 * D + 2 * (diff + 1) * D := by
          rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
        have : 2 * (diff + 1) * D ≤ 2 * M * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
        omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by show _ < (2 * D) * M; rw [Nat.mul_assoc 2 D M, Nat.mul_comm D M, ← Nat.mul_assoc 2 M D]; exact h1')
    have hBy : B * ((u - 2 * k0 * D) / M) ≤ 2 * u := by
      have h1' : B * ((u - 2 * k0 * D) / M) ≤ B * (2 * D) := Nat.mul_le_mul_left B (by omega)
      have h2' : B * (2 * D) = 2 * (B * D) := by rw [← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
      omega
    exact h2uB_le _ hBy
  · by_cases hk_up_le : k0 + M ≤ B
    · -- `k_up = k0 + M ≤ B` is coprime => negative reduction `dn = (2 * k_up * D - u) / M < 2 * D < 3 * u / (B + 1)`!
      rcases (by rw [hM_def]; exact pick_coprime_add_f hq1 hq1_3 hq2 hq2_3 hq_ne (hM_def ▸ hM_gt1) (hM_def ▸ hk0_cop) : (k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0) ∨ ((k0 + M) % q1 ≠ 0 ∧ (k0 + M) % q2 ≠ 0)) with h_imp | hkup_cop
      · exact absurd h_imp hk0_cop12
      · let kup := k0 + M
        have hst_2kup : IsStabilizer u ((2 * kup) % u) :=
          isStabilizer_of_half_f (by omega) hBu hst_of_leB hst2 (by omega) (by omega) (by omega)
            (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq1 hq1_3) (Nat.dvd_of_mod_eq_zero h0'); exact hkup_cop.1 (Nat.mod_eq_zero_of_dvd hd))
            (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq2 hq2_3) (Nat.dvd_of_mod_eq_zero h0'); exact hkup_cop.2 (Nat.mod_eq_zero_of_dvd hd))
        have h2kup_mod : ((2 * kup) * c') % M = 1 := by
          have hk_mod : kup % M = target := by
            show (k0 + M) % M = target; rw [Nat.add_mod_right, hk0_mod_M]
          rw [Nat.mul_comm 2 kup, Nat.mul_assoc, ← mmod_l_f, hk_mod, htarget_mod]
        have hge_u : u ≤ (2 * kup) * D := by
          have : kmax + 1 ≤ kup := by omega
          have : 2 * (kmax + 1) * D ≤ 2 * kup * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 this)
          omega
        have hsub_lt : (2 * kup) * D - u < 2 * M * D := by
          have : 2 * kup * D = 2 * k0 * D + 2 * M * D := by rw [← Nat.add_mul, ← Nat.mul_add]
          omega
        have hlt_Mu : (2 * kup) * D - u < M * u := by
          have h2MD : 2 * M * D ≤ B * D := Nat.mul_le_mul_right D (by omega)
          have : u ≤ M * u := Nat.le_mul_of_pos_left u (by omega)
          omega
        rcases (neg_step_pos_f hu15 ha1 hau (by omega) hst_gs heq' hD_pos hst_2kup h2kup_mod).2 hge_u hlt_Mu with
          ⟨g1, hst_g1, hg1⟩
        have hdn_pos : 1 ≤ ((2 * kup) * D - u) / M := by
          by_cases hz : ((2 * kup) * D - u) / M = 0
          · rw [hz, Nat.add_zero, Nat.one_mul] at hg1
            have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
          · exact Nat.pos_of_ne_zero hz
        have hdn_lt_2D : ((2 * kup) * D - u) / M < 2 * D :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by show _ < (2 * D) * M; rw [Nat.mul_assoc 2 D M, Nat.mul_comm D M, ← Nat.mul_assoc 2 M D]; exact hsub_lt)
        have h3dn : (B + 1) * (((2 * kup) * D - u) / M) ≤ 3 * u := by
          have h1' : (B + 1) * (((2 * kup) * D - u) / M) ≤ (B + 1) * (2 * D) := Nat.mul_le_mul_left (B + 1) (by omega)
          have h2' : (B + 1) * (2 * D) = 2 * (B * D) + 2 * D := by
            rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
          have h3' : 2 * D ≤ B * D := Nat.mul_le_mul_right D (by omega)
          omega
        exact hsolve3u _ g1 1 hdn_pos h3dn hst_g1 hg1
    · -- `k0 + M > B` => `k_dn = k0 - M` gives direct win `y < 4 * D ≤ (8/3) * u / B < 3 * u / (B + 1)`!
      rcases (by rw [hM_def]; exact pick_coprime_sub_f hq1 hq1_3 hq2 hq2_3 hq_ne (hM_def ▸ hM_gt1) (hM_def ▸ (by omega : M < k0)) (hM_def ▸ hk0_cop) : (k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0) ∨ ((k0 - M) % q1 ≠ 0 ∧ (k0 - M) % q2 ≠ 0)) with h_imp | hkdn_cop
      · exact absurd h_imp hk0_cop12
      · let kdn := k0 - M
        have hst_2kdn : IsStabilizer u ((2 * kdn) % u) :=
          isStabilizer_of_half_f (by omega) hBu hst_of_leB hst2 (by omega) (by omega) (by omega)
            (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq1 hq1_3) (Nat.dvd_of_mod_eq_zero h0'); exact hkdn_cop.1 (Nat.mod_eq_zero_of_dvd hd))
            (by intro h0'; have hd := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq2 hq2_3) (Nat.dvd_of_mod_eq_zero h0'); exact hkdn_cop.2 (Nat.mod_eq_zero_of_dvd hd))
        have h2kdn_mod : ((2 * kdn) * c') % M = 1 := by
          have hk_mod : kdn % M = target := by
            have h1' : (kdn + M) % M = target := by rw [show kdn + M = k0 by omega, hk0_mod_M]
            rwa [Nat.add_mod_right] at h1'
          rw [Nat.mul_comm 2 kdn, Nat.mul_assoc, ← mmod_l_f, hk_mod, htarget_mod]
        have h2kdn_lt_u : (2 * kdn) * D < u := by
          have : 2 * kdn * D ≤ 2 * k0 * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
          omega
        rcases (neg_step_pos_f hu15 ha1 hau (by omega) hst_gs heq' hD_pos hst_2kdn h2kdn_mod).1 h2kdn_lt_u with ⟨g, hst_g, hga⟩
        refine ⟨g, hst_g, ?_⟩
        rw [hga]
        have hy_lt_4D : (u - 2 * kdn * D) / M < 4 * D := by
          have h1' : u - 2 * kdn * D < 4 * M * D := by
            have : 2 * (kmax + 1) * D = 2 * kdn * D + 2 * (diff + M + 1) * D := by
              rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
            have : 2 * (diff + M + 1) * D ≤ 4 * M * D := Nat.mul_le_mul_right D (by omega)
            omega
          exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by show _ < (4 * D) * M; rw [Nat.mul_assoc 4 D M, Nat.mul_comm D M, ← Nat.mul_assoc 4 M D]; exact h1')
        have h3y : (B + 1) * ((u - 2 * kdn * D) / M) ≤ 3 * u := by
          have h4kmax : 3 * (B + 1) ≤ 4 * kmax := by omega
          have h1' : 3 * (B + 1) * (2 * D) ≤ (4 * kmax) * (2 * D) := Nat.mul_le_mul_right (2 * D) h4kmax
          have h2' : (4 * kmax) * (2 * D) = 4 * (2 * kmax * D) := by
            calc (4 * kmax) * (2 * D) = 4 * (kmax * (2 * D)) := Nat.mul_assoc _ _ _
              _ = 4 * (2 * kmax * D) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm kmax 2]
          have h3' : 3 * ((B + 1) * (4 * D)) = 2 * (3 * (B + 1) * (2 * D)) := by
            calc 3 * ((B + 1) * (4 * D)) = 3 * (B + 1) * (2 * (2 * D)) := by rw [Nat.mul_assoc]; congr 2; omega
              _ = 2 * (3 * (B + 1) * (2 * D)) := by rw [← Nat.mul_assoc, Nat.mul_comm (3 * (B + 1)) 2, Nat.mul_assoc]
          have h4' : (B + 1) * ((u - 2 * kdn * D) / M) ≤ (B + 1) * (4 * D) :=
            Nat.mul_le_mul_left (B + 1) (by omega)
          omega
        exact h3u_le _ h3y


/-- Unified two-prime stabilizer cascade step parameterized by target `(num, den)` with `3 * den < num`. -/
theorem stabilizer_cascade_step_two_primes_gen {u q1 q2 B num den a : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hB10 : 10 ≤ B) (hBu : B < u)
    (hden_pos : 1 ≤ den) (h3_lt : 3 * den < num)
    (h83_bound : 8 * den * (B + 1) ≤ 3 * num * B)
    (h3B_bound : den * (3 * B + 1) ≤ num * B)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hw_choice :
      (∃ w, 2 ≤ w ∧ w ≤ B ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 ∧
        den * (B + 1) ≤ num * w ∧ 3 * w ≤ B + 1) ∨
      (q1 = 3 ∧ q2 = 5 ∧ 10 ≤ B ∧ B ≤ 31 ∧ den = 1 ∧ 4 ≤ num) ∨
      (∀ d, 1 ≤ d → (∀ w, 2 ≤ w → w ≤ B → w % q1 ≠ 0 → w % q2 ≠ 0 → Nat.gcd d w = 1) →
        ∃ w k, 2 ≤ w ∧ w ≤ B ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 ∧
          den * (B + 1) ≤ num * w ∧ 1 ≤ k ∧ k ≤ B ∧ k % q1 ≠ 0 ∧ k % q2 ≠ 0 ∧
          (k * d) % w = u % w))
    (ha1 : 1 ≤ a) (hau : a < u) (ha_cop : Nat.gcd a u = 1) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  have hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → IsStabilizer u h :=
    fun h hh1 hhB h1 h2 => hstab h hh1 hhB (hcop_lt h hh1 hhB h1 h2)
  have hst2 : IsStabilizer u 2 := by
    have h2q1 : 2 % q1 ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2q2 : 2 % q2 ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact hst_of_leB 2 (by omega) (by omega) h2q1 h2q2
  have hB8 : 8 ≤ B := by omega
  -- Helper: invoke `solve_neg_M1_3u_gen`
  have hsolve3u : ∀ d1 g0 c1, 1 ≤ d1 → (B + 1) * d1 ≤ 3 * u →
      IsStabilizer u g0 → (g0 * a) % u + d1 = c1 * u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u :=
    fun d1 g0 c1 hd1 h3d hst_g0 hx =>
      solve_neg_M1_3u_gen hu_odd hu15 hq1 hq1_3 hq2 hq2_3 hB8 hBu hden_pos h3_lt
        hcop_lt hst_of_leB hst2 hw_choice d1 hd1 h3d g0 c1 hst_g0 hx
  -- Helper: `2 * u / B ≤ (num / den) * u / (B + 1)`
  have h2uB_le : ∀ y, B * y ≤ 2 * u → den * (B + 1) * y ≤ num * u := by
    intro y hBy
    have h1 : 8 * den * (B + 1) * y ≤ 3 * num * B * y := Nat.mul_le_mul_right y h83_bound
    have h2 : 3 * num * B * y = 3 * num * (B * y) := Nat.mul_assoc _ _ _
    have h3 : 3 * num * (B * y) ≤ 3 * num * (2 * u) := Nat.mul_le_mul_left (3 * num) hBy
    have h4 : 3 * num * (2 * u) = 6 * (num * u) := by
      calc 3 * num * (2 * u) = 3 * (num * (2 * u)) := Nat.mul_assoc _ _ _
        _ = 3 * (2 * (num * u)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm num 2, Nat.mul_assoc]
        _ = 6 * (num * u) := by rw [← Nat.mul_assoc]
    have h5 : 8 * (den * (B + 1) * y) = 8 * den * (B + 1) * y := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  have h3u_le : ∀ y, (B + 1) * y ≤ 3 * u → den * (B + 1) * y ≤ num * u := by
    intro y h3y
    have h1 : den * ((B + 1) * y) ≤ den * (3 * u) := Nat.mul_le_mul_left den h3y
    have h2 : den * (3 * u) = (3 * den) * u := by rw [← Nat.mul_assoc, Nat.mul_comm den 3]
    have h3 : (3 * den) * u ≤ num * u := Nat.mul_le_mul_right u (by omega)
    rw [Nat.mul_assoc]; omega
  -- Step 1: Dirichlet Pigeonhole on `{0, ..., B}` with `B` bins
  let f : Nat → Nat := fun i => (B * ((i * a) % u)) / u
  have hf_lt : ∀ i, i ≤ B → f i < B := by
    intro i _
    have hmod_lt : (i * a) % u < u := Nat.mod_lt _ (by omega)
    have hmul_lt : B * ((i * a) % u) < B * u := Nat.mul_lt_mul_of_pos_left hmod_lt (by omega)
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hmul_lt
  rcases exists_eq_of_lt_bound B f hf_lt with ⟨i, j, hij, hjB, heq_f⟩
  let h := j - i
  have hh1 : 1 ≤ h := by omega
  have hhB : h ≤ B := by omega
  have hha_ne0 : (h * a) % u ≠ 0 := by
    intro h0
    have hdvd : u ∣ h * a := Nat.dvd_of_mod_eq_zero h0
    rw [Nat.mul_comm] at hdvd
    have hdu : u ∣ h := dvd_of_dvd_mul_left_f (by rw [Nat.gcd_comm]; exact ha_cop) hdvd
    have := Nat.le_of_dvd hh1 hdu
    omega
  have hdiff_close : B * ((h * a) % u) < u ∨ B * (u - (h * a) % u) < u := by
    let ri := (i * a) % u
    let rj := (j * a) % u
    have hri_lt : ri < u := Nat.mod_lt _ (by omega)
    have hrj_lt : rj < u := Nat.mod_lt _ (by omega)
    have hdiv_i := Nat.div_add_mod (B * ri) u
    have hdiv_j := Nat.div_add_mod (B * rj) u
    have hmod_i : (B * ri) % u < u := Nat.mod_lt _ (by omega)
    have hmod_j : (B * rj) % u < u := Nat.mod_lt _ (by omega)
    have hB_diff_le : (B * ri ≤ B * rj ∧ B * rj - B * ri < u) ∨
        (B * rj ≤ B * ri ∧ B * ri - B * rj < u) := by
      have hq_eq : B * ri / u = B * rj / u := heq_f
      rw [hq_eq] at hdiv_i
      by_cases hle : (B * ri) % u ≤ (B * rj) % u
      · left; omega
      · right; omega
    have hha_eq : (h * a + i * a) % u = (j * a) % u := by
      rw [← Nat.add_mul, show h + i = j by omega]
    rcases hB_diff_le with ⟨hle, hdiff⟩ | ⟨hle, hdiff⟩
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
  -- Step 2: Factor `h = q1^v1 * q2^v2 * h0`
  rcases factor_two_primes_f hq1_3 hq2_3 h hh1 with
    ⟨v1, v2, h0, hh_eq, hh0_q1, hh0_q2, hh01, hh0_le, hM0_le⟩
  have hst_h0 : IsStabilizer u h0 := hst_of_leB h0 hh01 (by omega) hh0_q1 hh0_q2
  let x := (h0 * a) % u
  have hx_lt_u : x < u := Nat.mod_lt _ (by omega)
  -- Helper: extract common prime factors `(q1, q2)` from `M0 = q1^v1 * q2^v2` and `c0`
  have h_reduce_q : ∀ (q : Nat), 3 ≤ q → ∀ (v c0 : Nat),
      ∃ v' c', v' ≤ v ∧ c0 = q ^ (v - v') * c' ∧ (v' = 0 ∨ c' % q ≠ 0) := by
    intro q hq3 v
    induction v with
    | zero => intro c0; exact ⟨0, c0, Nat.le_refl 0, by simp, Or.inl rfl⟩
    | succ k ih =>
      intro c0
      by_cases hdiv : c0 % q = 0
      · rcases ih (c0 / q) with ⟨v', c', hv'le, hc0q, hor⟩
        refine ⟨v', c', by omega, ?_, hor⟩
        have hc0_eq : c0 = q * (c0 / q) := by have := Nat.div_add_mod c0 q; omega
        have hsub : k + 1 - v' = (k - v') + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm (q ^ (k - v')) q, Nat.mul_assoc, ← hc0q, ← hc0_eq]
      · exact ⟨k + 1, c0, Nat.le_refl _, by simp, Or.inr hdiv⟩
  -- Helper: coprimality of `c` and `M = q1^v1' * q2^v2'`
  have h_mk_cop : ∀ {v1' v2' c : Nat},
      (v1' = 0 ∨ c % q1 ≠ 0) → (v2' = 0 ∨ c % q2 ≠ 0) → Nat.gcd c (q1 ^ v1' * q2 ^ v2') = 1 := by
    intro v1' v2' c hv1 hv2
    have h1 : Nat.gcd (q1 ^ v1') c = 1 := by
      rcases hv1 with rfl | hq1c
      · simp
      · have hc_pos : 1 ≤ c := by
          by_cases h0 : c = 0
          · rw [h0, Nat.zero_mod] at hq1c; exact absurd rfl hq1c
          · omega
        exact gcd_pow_eq_one_f hc_pos
          (by rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hq1 (fun hd => hq1c (Nat.mod_eq_zero_of_dvd hd))) v1'
    have h2 : Nat.gcd (q2 ^ v2') c = 1 := by
      rcases hv2 with rfl | hq2c
      · simp
      · have hc_pos : 1 ≤ c := by
          by_cases h0 : c = 0
          · rw [h0, Nat.zero_mod] at hq2c; exact absurd rfl hq2c
          · omega
        exact gcd_pow_eq_one_f hc_pos
          (by rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hq2 (fun hd => hq2c (Nat.mod_eq_zero_of_dvd hd))) v2'
    rw [Nat.gcd_comm]
    by_cases hc0 : c = 0
    · subst hc0
      rcases hv1 with rfl | hq1c
      · rcases hv2 with rfl | hq2c
        · simp
        · rw [Nat.zero_mod] at hq2c; exact absurd rfl hq2c
      · rw [Nat.zero_mod] at hq1c; exact absurd rfl hq1c
    · exact gcd_mul_eq_one (by omega) h1 h2
  have h_two_cop : ∀ v1' v2', Nat.gcd 2 (q1 ^ v1' * q2 ^ v2') = 1 := by
    intro v1' v2'
    have h1 := gcd_pow_eq_one_f (by omega : 1 ≤ 2) (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq1 hq1_3) v1'
    have h2 := gcd_pow_eq_one_f (by omega : 1 ≤ 2) (by rw [Nat.gcd_comm]; exact two_coprime_prime_f hq2 hq2_3) v2'
    rw [Nat.gcd_comm]; exact gcd_mul_eq_one (by omega) h1 h2
  have h_M_ge3 : ∀ {v1' v2'}, 1 < q1 ^ v1' * q2 ^ v2' → 3 ≤ q1 ^ v1' * q2 ^ v2' := by
    intro v1' v2' hgt
    by_cases hv1 : v1' = 0
    · subst hv1; simp at hgt ⊢
      cases v2' with
      | zero => simp at hgt
      | succ k =>
        have : q2 ^ 1 ≤ q2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        simp at this; omega
    · have h1 : q1 ^ 1 ≤ q1 ^ v1' := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ q2 ^ v2' := Nat.one_le_pow v2' q2 (by omega)
      simp at h1
      have h3 : q1 * 1 ≤ q1 ^ v1' * q2 ^ v2' := Nat.mul_le_mul h1 h2
      omega
  have h_M_odd : ∀ v1' v2', (q1 ^ v1' * q2 ^ v2') % 2 = 1 := by
    intro v1' v2'
    have hpow_odd : ∀ q k, q % 2 = 1 → (q ^ k) % 2 = 1 := by
      intro q k hq; induction k with | zero => simp | succ j ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hq]
    rw [Nat.mul_mod, hpow_odd q1 v1' (odd_of_prime_ge3_f hq1 hq1_3),
        hpow_odd q2 v2' (odd_of_prime_ge3_f hq2 hq2_3)]
  -- Helper: from `M * z = c * u + r` (`r < u`) and `hv * c ≡ ±1 (mod M)`, compute `(hv * z) % u`!
  rcases hdiff_close with hpos_dir | hneg_dir
  · -- ========================================================================
    -- POSITIVE BRANCH: `B * ((h * a) % u) < u`
    -- ========================================================================
    let d0 := (h * a) % u
    have hd0_pos : 1 ≤ d0 := Nat.pos_of_ne_zero hha_ne0
    have hBd0 : B * d0 < u := hpos_dir
    have hM0x_mod : ((q1 ^ v1 * q2 ^ v2) * x) % u = d0 := by
      change ((q1 ^ v1 * q2 ^ v2) * ((h0 * a) % u)) % u = (h * a) % u
      rw [mmod_r_f, ← Nat.mul_assoc, ← hh_eq]
    let c0 := ((q1 ^ v1 * q2 ^ v2) * x) / u
    have heq0 : (q1 ^ v1 * q2 ^ v2) * x = c0 * u + d0 := by
      have hdiv := Nat.div_add_mod ((q1 ^ v1 * q2 ^ v2) * x) u
      rw [hM0x_mod, Nat.mul_comm u c0] at hdiv; exact hdiv.symm
    -- Reduce common powers of `q1` and `q2` from `(q1^v1 * q2^v2, c0)`
    rcases h_reduce_q q1 hq1_3 v1 c0 with ⟨v1', c_mid, hv1'_le, hc0_mid, hv1'_or⟩
    rcases h_reduce_q q2 hq2_3 v2 c_mid with ⟨v2', c1, hv2'_le, hcmid_c1, hv2'_or⟩
    let M := q1 ^ v1' * q2 ^ v2'
    let G := q1 ^ (v1 - v1') * q2 ^ (v2 - v2')
    have hG_pos : 1 ≤ G := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    have hM0_eq : q1 ^ v1 * q2 ^ v2 = G * M := by
      have h1 : q1 ^ v1 = q1 ^ (v1 - v1') * q1 ^ v1' := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hv1'_le]
      have h2 : q2 ^ v2 = q2 ^ (v2 - v2') * q2 ^ v2' := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hv2'_le]
      calc q1 ^ v1 * q2 ^ v2 = (q1 ^ (v1 - v1') * q1 ^ v1') * (q2 ^ (v2 - v2') * q2 ^ v2') := by rw [h1, h2]
        _ = (q1 ^ (v1 - v1') * q2 ^ (v2 - v2')) * (q1 ^ v1' * q2 ^ v2') := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (q1 ^ v1'), Nat.mul_comm (q1 ^ v1') (q2 ^ (v2 - v2')),
                Nat.mul_assoc (q2 ^ (v2 - v2')), ← Nat.mul_assoc]
    have hc0_eq : c0 = G * c1 := by
      calc c0 = q1 ^ (v1 - v1') * c_mid := hc0_mid
        _ = q1 ^ (v1 - v1') * (q2 ^ (v2 - v2') * c1) := by rw [hcmid_c1]
        _ = G * c1 := (Nat.mul_assoc _ _ _).symm
    have hG_dvd_d0 : G ∣ d0 := by
      have h1 : G * (M * x) = G * (c1 * u) + d0 := by
        rw [← Nat.mul_assoc, ← hM0_eq, heq0, hc0_eq, Nat.mul_assoc]
      have hsub : G * (M * x - c1 * u) = d0 := by rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    let d1 := d0 / G
    have hd0_eq : G * d1 = d0 := Nat.mul_div_cancel' hG_dvd_d0
    have hd1_pos : 1 ≤ d1 := by
      by_cases hz : d1 = 0
      · rw [hz, Nat.mul_zero] at hd0_eq; omega
      · exact Nat.pos_of_ne_zero hz
    have hBd1 : B * d1 < u := by
      have : d1 ≤ d0 := by rw [← hd0_eq]; exact Nat.le_mul_of_pos_left d1 hG_pos
      have : B * d1 ≤ B * d0 := Nat.mul_le_mul_left B this
      omega
    have heq1 : M * x = c1 * u + d1 := by
      have h1 : G * (M * x) = G * (c1 * u + d1) := by
        rw [Nat.mul_add, hd0_eq, ← Nat.mul_assoc, ← hM0_eq, heq0, hc0_eq, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < G) h1
    have hv1'_or' : v1' = 0 ∨ c1 % q1 ≠ 0 := by
      rcases hv1'_or with h0 | hne
      · exact Or.inl h0
      · right; intro h0'
        have hc1_dvd : c1 ∣ c_mid := ⟨q2 ^ (v2 - v2'), by rw [Nat.mul_comm]; exact hcmid_c1⟩
        exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0') hc1_dvd))
    have hM_le_B : M ≤ B := by
      have h1 : q1 ^ v1' ≤ q1 ^ v1 := Nat.pow_le_pow_right (by omega) hv1'_le
      have h2 : q2 ^ v2' ≤ q2 ^ v2 := Nat.pow_le_pow_right (by omega) hv2'_le
      have h3 : q1 ^ v1' * q2 ^ v2' ≤ q1 ^ v1 * q2 ^ v2 := Nat.mul_le_mul h1 h2
      omega
    by_cases hM1 : M = 1
    · -- `M = 1` Pos: `x = c1 * u + d1` => `x = d1` (direct win!)
      have hc1_0 : c1 = 0 := by
        by_cases hc : 1 ≤ c1
        · have : 1 * u ≤ c1 * u := Nat.mul_le_mul_right u hc
          rw [hM1, Nat.one_mul] at heq1; omega
        · omega
      have hx_eq_d1 : (h0 * a) % u = d1 := by
        show x = d1
        rw [hM1, hc1_0, Nat.one_mul, Nat.zero_mul, Nat.zero_add] at heq1; exact heq1
      refine ⟨h0, hst_h0, ?_⟩
      rw [hx_eq_d1]
      exact h2uB_le d1 (by omega)
    · have hM_gt1 : 1 < M := by
        have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
        omega
      have hM_ge3 : 3 ≤ M := h_M_ge3 hM_gt1
      have hc1_cop : Nat.gcd c1 M = 1 := h_mk_cop hv1'_or' hv2'_or
      by_cases h4M : B + 1 < 4 * M
      · exact cascade_pos_large_f hu_odd hu15 hq1 hq1_3 hq2 hq2_3 hq_ne hB10 hBu hden_pos h3_lt
          h83_bound h3B_bound hst_of_leB hst2 hsolve3u h2uB_le h3u_le rfl (h_M_odd v1' v2') hM_le_B hM_gt1
          hM_ge3 hc1_cop hst_h0 hd1_pos hBd1 heq1 h4M
      · exact cascade_pos_small_f hu_odd hu15 hq1 hq1_3 hq2 hq2_3 hq_ne hB10 hBu hden_pos h3_lt
          h83_bound h3B_bound hst_of_leB hst2 hsolve3u h2uB_le h3u_le rfl (h_M_odd v1' v2') hM_le_B hM_gt1
          hM_ge3 hc1_cop hst_h0 hd1_pos hBd1 heq1 h4M
  · -- ========================================================================
    -- NEGATIVE BRANCH: `B * (u - (h * a) % u) < u`
    -- ========================================================================
    let d0 := u - (h * a) % u
    have hha_lt : (h * a) % u < u := Nat.mod_lt _ (by omega)
    have hd0_pos : 1 ≤ d0 := by omega
    have hBd0 : B * d0 < u := hneg_dir
    have hM0x_mod : ((q1 ^ v1 * q2 ^ v2) * x) % u = (h * a) % u := by
      change ((q1 ^ v1 * q2 ^ v2) * ((h0 * a) % u)) % u = (h * a) % u
      rw [mmod_r_f, ← Nat.mul_assoc, ← hh_eq]
    let c0 := ((q1 ^ v1 * q2 ^ v2) * x) / u + 1
    have heq0 : (q1 ^ v1 * q2 ^ v2) * x + d0 = c0 * u := by
      have hdiv := Nat.div_add_mod ((q1 ^ v1 * q2 ^ v2) * x) u
      rw [hM0x_mod] at hdiv
      show (q1 ^ v1 * q2 ^ v2) * x + (u - (h * a) % u) = (((q1 ^ v1 * q2 ^ v2) * x) / u + 1) * u
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ u]; omega
    rcases h_reduce_q q1 hq1_3 v1 c0 with ⟨v1', c_mid, hv1'_le, hc0_mid, hv1'_or⟩
    rcases h_reduce_q q2 hq2_3 v2 c_mid with ⟨v2', c1, hv2'_le, hcmid_c1, hv2'_or⟩
    let M := q1 ^ v1' * q2 ^ v2'
    let G := q1 ^ (v1 - v1') * q2 ^ (v2 - v2')
    have hG_pos : 1 ≤ G := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    have hM0_eq : q1 ^ v1 * q2 ^ v2 = G * M := by
      have h1 : q1 ^ v1 = q1 ^ (v1 - v1') * q1 ^ v1' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv1'_le]
      have h2 : q2 ^ v2 = q2 ^ (v2 - v2') * q2 ^ v2' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv2'_le]
      calc q1 ^ v1 * q2 ^ v2 = (q1 ^ (v1 - v1') * q1 ^ v1') * (q2 ^ (v2 - v2') * q2 ^ v2') := by rw [h1, h2]
        _ = (q1 ^ (v1 - v1') * q2 ^ (v2 - v2')) * (q1 ^ v1' * q2 ^ v2') := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (q1 ^ v1'), Nat.mul_comm (q1 ^ v1') (q2 ^ (v2 - v2')),
                Nat.mul_assoc (q2 ^ (v2 - v2')), ← Nat.mul_assoc]
    have hc0_eq : c0 = G * c1 := by
      calc c0 = q1 ^ (v1 - v1') * c_mid := hc0_mid
        _ = q1 ^ (v1 - v1') * (q2 ^ (v2 - v2') * c1) := by rw [hcmid_c1]
        _ = G * c1 := (Nat.mul_assoc _ _ _).symm
    have hG_dvd_d0 : G ∣ d0 := by
      have h1 : G * (M * x) + d0 = G * (c1 * u) := by
        rw [← Nat.mul_assoc, ← hM0_eq, heq0, hc0_eq, Nat.mul_assoc]
      have hsub : G * (c1 * u - M * x) = d0 := by rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    let d1 := d0 / G
    have hd0_eq : G * d1 = d0 := Nat.mul_div_cancel' hG_dvd_d0
    have hd1_pos : 1 ≤ d1 := by
      by_cases hz : d1 = 0
      · rw [hz, Nat.mul_zero] at hd0_eq; omega
      · exact Nat.pos_of_ne_zero hz
    have hBd1 : B * d1 < u := by
      have : d1 ≤ d0 := by rw [← hd0_eq]; exact Nat.le_mul_of_pos_left d1 hG_pos
      have : B * d1 ≤ B * d0 := Nat.mul_le_mul_left B this
      omega
    have heq1 : M * x + d1 = c1 * u := by
      have h1 : G * (M * x + d1) = G * (c1 * u) := by
        rw [Nat.mul_add, hd0_eq, ← Nat.mul_assoc, ← hM0_eq, heq0, hc0_eq, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < G) h1
    have hv1'_or' : v1' = 0 ∨ c1 % q1 ≠ 0 := by
      rcases hv1'_or with h0 | hne
      · exact Or.inl h0
      · right; intro h0'
        have hc1_dvd : c1 ∣ c_mid := ⟨q2 ^ (v2 - v2'), by rw [Nat.mul_comm]; exact hcmid_c1⟩
        exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0') hc1_dvd))
    have hM_le_B : M ≤ B := by
      have h1 : q1 ^ v1' ≤ q1 ^ v1 := Nat.pow_le_pow_right (by omega) hv1'_le
      have h2 : q2 ^ v2' ≤ q2 ^ v2 := Nat.pow_le_pow_right (by omega) hv2'_le
      have h3 : q1 ^ v1' * q2 ^ v2' ≤ q1 ^ v1 * q2 ^ v2 := Nat.mul_le_mul h1 h2
      omega
    by_cases hM1 : M = 1
    · -- `M = 1` Neg: `x + d1 = c1 * u` with `B * d1 < u` => `solve_neg_M1_1u_gen`!
      rw [hM1, Nat.one_mul] at heq1
      exact solve_neg_M1_1u_gen hu_odd hu15 hq1 hq1_3 hq2 hq2_3 hB8 hBu hden_pos
        hcop_lt hst_of_leB hw_choice d1 hd1_pos hBd1 h0 c1 hst_h0 heq1
    · have hM_gt1 : 1 < M := by
        have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
        omega
      have hM_ge3 : 3 ≤ M := h_M_ge3 hM_gt1
      have hc1_cop : Nat.gcd c1 M = 1 := h_mk_cop hv1'_or' hv2'_or
      by_cases h4M : B + 1 < 4 * M
      · exact cascade_neg_large_f hu_odd hu15 ha1 hau hq1 hq1_3 hq2 hq2_3 hq_ne hB10 hBu hden_pos
          h3_lt h83_bound h3B_bound hst_of_leB hst2 hsolve3u h2uB_le h3u_le rfl (h_M_odd v1' v2') hM_le_B
          hM_gt1 hM_ge3 hc1_cop hst_h0 hd1_pos hBd1 heq1 h4M
      · exact cascade_neg_small_f hu_odd hu15 ha1 hau hq1 hq1_3 hq2 hq2_3 hq_ne hB10 hBu hden_pos
          h3_lt h83_bound h3B_bound hst_of_leB hst2 hsolve3u h2uB_le h3u_le rfl (h_M_odd v1' v2') hM_le_B
          hM_gt1 hM_ge3 hc1_cop hst_h0 hd1_pos hBd1 heq1 h4M

/-- **Theorem 113 (General Two-Prime Sharp `4 * u` Stabilizer Cascade Step)**:
For ANY odd `u ≥ 15`, ANY distinct odd primes `q1, q2 ≥ 3`, and ANY `36 ≤ B < u`,
`(B + 1) * ((g * a) % u) ≤ 4 * u`. -/
theorem stabilizer_cascade_step_two_primes_four_u {u q1 q2 B a : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hB36 : 36 ≤ B) (hBu : B < u)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (ha1 : 1 ≤ a) (hau : a < u) (ha_cop : Nat.gcd a u = 1) :
    ∃ g, IsStabilizer u g ∧ (B + 1) * ((g * a) % u) ≤ 4 * u := by
  have hw : ∃ w, 2 ≤ w ∧ w ≤ B ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 ∧ 1 * (B + 1) ≤ 4 * w ∧ 3 * w ≤ B + 1 := by
    let lo := (B + 4) / 4
    rcases pick_coprime_triple_f hq1 hq1_3 hq2 hq2_3
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega : 1 % q1 ≠ 0)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega : 1 % q2 ≠ 0) (k0 := lo) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lo, by omega, by omega, h1, h2, by omega, by omega⟩
    · exact ⟨lo + 1, by omega, by omega, h1, h2, by omega, by omega⟩
    · exact ⟨lo + 2, by omega, by omega, h1, h2, by omega, by omega⟩
  simpa using stabilizer_cascade_step_two_primes_gen hu_odd hu15 hq1 hq1_3 hq2 hq2_3 hq_ne
    (by omega) hBu (by omega) (by omega) (by omega) (by omega) hcop_lt hstab (Or.inl hw) ha1 hau ha_cop

/-- **Theorem 114 (`(q1, q2) = (3, 5)` Sharp `4 * u` Stabilizer Cascade Step for ALL `B ≥ 13`)**:
For ANY odd `u ≥ 15` and ANY `13 ≤ B < u` with `q1 = 3, q2 = 5`,
`(B + 1) * ((g * a) % u) ≤ 4 * u`. -/
theorem stabilizer_cascade_step_fifteen_four_u {u B a : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hB10 : 10 ≤ B) (hBu : B < u)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % 3 ≠ 0 → h % 5 ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (ha1 : 1 ≤ a) (hau : a < u) (ha_cop : Nat.gcd a u = 1) :
    ∃ g, IsStabilizer u g ∧ (B + 1) * ((g * a) % u) ≤ 4 * u := by
  have h3p : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨k, hk⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hk; omega)
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl <;> omega⟩
  have h5p : IsPrime 5 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨k, hk⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hk; omega)
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega⟩
  by_cases hB36 : 36 ≤ B
  · exact stabilizer_cascade_step_two_primes_four_u hu_odd hu15 h3p (by omega) h5p (by omega) (by omega)
      hB36 hBu hcop_lt hstab ha1 hau ha_cop
  · by_cases hB31 : B ≤ 31
    · simpa using stabilizer_cascade_step_two_primes_gen (q1 := 3) (q2 := 5) (num := 4) (den := 1)
        hu_odd hu15 h3p (by omega) h5p (by omega) (by omega)
        hB10 hBu (by omega) (by omega) (by omega) (by omega) hcop_lt hstab
        (Or.inr (Or.inl ⟨rfl, rfl, hB10, hB31, rfl, by omega⟩)) ha1 hau ha_cop
    · -- `32 ≤ B ≤ 35`: `w = 11` works since `B + 1 ≤ 36 ≤ 44 = 4 * 11` and `3 * 11 = 33 ≤ B + 1`!
      have hw : ∃ w, 2 ≤ w ∧ w ≤ B ∧ w % 3 ≠ 0 ∧ w % 5 ≠ 0 ∧ 1 * (B + 1) ≤ 4 * w ∧ 3 * w ≤ B + 1 :=
        ⟨11, by omega, by omega, by omega, by omega, by omega, by omega⟩
      simpa using stabilizer_cascade_step_two_primes_gen (q1 := 3) (q2 := 5) (num := 4) (den := 1)
        hu_odd hu15 h3p (by omega) h5p (by omega) (by omega)
        hB10 hBu (by omega) (by omega) (by omega) (by omega) hcop_lt hstab
        (Or.inl hw) ha1 hau ha_cop

/-- **Theorem 115 (General Two-Prime Sub-`3.4 * u` Stabilizer Cascade Step for ALL `B ≥ 81`)**:
For ANY odd `u ≥ 82`, ANY distinct odd primes `q1, q2 ≥ 3`, and ANY `81 ≤ B < u`,
`8 * (B + 1) * ((g * a) % u) ≤ 27 * u`. -/
theorem stabilizer_cascade_step_two_primes_27_8 {u q1 q2 B a : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (hq2_3 : 3 ≤ q2) (hq_ne : q1 ≠ q2)
    (hB81 : 81 ≤ B) (hBu : B < u)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (ha1 : 1 ≤ a) (hau : a < u) (ha_cop : Nat.gcd a u = 1) :
    ∃ g, IsStabilizer u g ∧ 8 * (B + 1) * ((g * a) % u) ≤ 27 * u := by
  have hw : ∃ w, 2 ≤ w ∧ w ≤ B ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 ∧ 8 * (B + 1) ≤ 27 * w ∧ 3 * w ≤ B + 1 := by
    let lo := (8 * (B + 1) + 26) / 27
    rcases pick_coprime_triple_f hq1 hq1_3 hq2 hq2_3
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega : 1 % q1 ≠ 0)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega : 1 % q2 ≠ 0) (k0 := lo) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lo, by omega, by omega, h1, h2, by omega, by omega⟩
    · exact ⟨lo + 1, by omega, by omega, h1, h2, by omega, by omega⟩
    · exact ⟨lo + 2, by omega, by omega, h1, h2, by omega, by omega⟩
  exact stabilizer_cascade_step_two_primes_gen (num := 27) (den := 8)
    hu_odd hu15 hq1 hq1_3 hq2 hq2_3 hq_ne
    (by omega) hBu (by omega) (by omega) (by omega) (by omega) hcop_lt hstab (Or.inl hw) ha1 hau ha_cop

private theorem inCleanClosure_gcd_eq_one_f {u a : Nat} (hu : 2 ≤ u) (ha : InCleanClosure u a) :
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

/-- **Theorem 116 (Base-Free `(3, 5)` Full Stabilizer Cascade up to ANY `B < u`)**:
Cascades `IsStabilizer u s` all the way from `s ≤ 8` (`isStabilizer_of_le_eight_odd`) up to ANY `B < u`
for any odd `u ≥ 15` divisible by `15` (so `9, 10` are non-units and `s ≥ 11` uses `B = s - 1 ≥ 10`). -/
theorem stabilizer_cascade_to_bound_fifteen {u B : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u) (h15_dvd : 15 ∣ u)
    (hBu : B < u)
    (hclean : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → InCleanClosure u s)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % 3 ≠ 0 → h % 5 ≠ 0 → Nat.gcd h u = 1) :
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
        have hm_ge10 : 10 ≤ m := by
          have h3u : 3 ∣ u := Nat.dvd_trans ⟨5, rfl⟩ h15_dvd
          have h5u : 5 ∣ u := Nat.dvd_trans ⟨3, rfl⟩ h15_dvd
          by_cases hm8 : m = 8
          · exfalso
            have h3g : 3 ∣ Nat.gcd (m + 1) u := Nat.dvd_gcd ⟨3, by omega⟩ h3u
            rw [hs_cop] at h3g; have := Nat.le_of_dvd (by omega) h3g; omega
          · by_cases hm9 : m = 9
            · exfalso
              have h5g : 5 ∣ Nat.gcd (m + 1) u := Nat.dvd_gcd ⟨2, by omega⟩ h5u
              rw [hs_cop] at h5g; have := Nat.le_of_dvd (by omega) h5g; omega
            · omega
        have hstab_m : ∀ t, 1 ≤ t → t ≤ m → Nat.gcd t u = 1 → IsStabilizer u t :=
          ih (by omega)
        have hcop_m : ∀ h, 1 ≤ h → h ≤ m → h % 3 ≠ 0 → h % 5 ≠ 0 → Nat.gcd h u = 1 :=
          fun h hh1 hhm h3 h5 => hcop_lt h hh1 (by omega) h3 h5
        exact isStabilizer_of_coset_bound (by omega) (hclean (m + 1) hs1 hm1 hs_cop)
          hs1 (by omega) hs_cop (fun a ha ha1 hau =>
            stabilizer_cascade_step_fifteen_four_u hu_odd hu15 hm_ge10 (by omega)
              hcop_m hstab_m ha1 hau (inCleanClosure_gcd_eq_one_f (by omega) ha))

end OeisA380328
