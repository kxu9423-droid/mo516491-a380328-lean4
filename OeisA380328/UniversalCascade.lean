import OeisA380328.ExactEquivalence
import OeisA380328.CleanClosure

namespace OeisA380328

/-!
## Section 38: Universal Stabilizer Cascade Engine (Arbitrary Odd `u` & General Semiprimes `q * p`)

This module abstracts the Dirichlet–3-adic Stabilizer Cascade from `u = 3 * p` into a
**parameterized universal engine** valid for **any** odd modulus `u ≥ 15` and **any** odd prime `q ≥ 3`:

1. **`stabilizer_cascade_step_general`**: For any odd `u ≥ 15`, any odd prime `q ≥ 3`, and any
   threshold `4 ≤ B < u` such that every `1 ≤ h ≤ B` with `q ∤ h` is coprime to `u` and lies in
   `IsStabilizer u`: for **every** unit `a ∈ [1, u)`, there exists `g ∈ IsStabilizer u` with
   `(B + 1) * ((g * a) % u) ≤ 4 * u`.
2. **`stabilizer_cascade_to_bound_general`**: Inducts `B` from `B₀ ≥ 4` up to any `R < u` via
   `isStabilizer_of_coset_bound`, proving `IsStabilizer u s` for all coprime `1 ≤ s ≤ R`.
3. **`inCleanClosure_full_of_cascade_and_r_bound`**: Universal reduction theorem for arbitrary
   odd `u ≥ 15` — if the least missing prime `r` satisfies `9 ≤ r`, `q` is the only possible
   prime factor of `u` below `r`, and `4 * u < r^2` (`r > 2√u`), then `InCleanClosure u = (ℤ/uℤ)ˣ`.
4. **`inCleanClosure_full_of_semiprime_of_r_bound` & `divisibility_of_semiprime_of_r_bound`**:
   Direct instantiation to **all** odd semiprimes `u = q * p` (`3 ≤ q < p`), reducing the full
   MO #516491 Divisibility Property at half-period `q * p` purely to the sieve bound `r > 2√(qp)`
   (with `9 ≤ r ≤ p`).
-/

/-! ### Part 1: Elementary `q`-adic & Modular Arithmetic Helpers -/

private theorem mmod_l_u (a b m : Nat) : (a % m * b) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mmod_r_u (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem gcd_mod_eq_one_u {a u : Nat} (h : Nat.gcd a u = 1) :
    Nat.gcd (a % u) u = 1 := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

private theorem dvd_mul_left_u {a b : Nat} (h : a ∣ b) (c : Nat) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_right b c)

private theorem dvd_of_dvd_mul_left_u {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c :=
  Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd

private theorem isStabilizer_one_u {u : Nat} (hu : 2 ≤ u) : IsStabilizer u 1 :=
  ⟨by omega, by omega, Nat.gcd_one_left u, fun x hx _ hxu _ => by
    rw [Nat.one_mul, Nat.mod_eq_of_lt hxu]; exact hx⟩

private theorem inCleanClosure_gcd_eq_one_u {u a : Nat} (hu : 2 ≤ u) (ha : InCleanClosure u a) :
    Nat.gcd a u = 1 := by
  induction ha with
  | one => exact Nat.gcd_one_left u
  | @of_dvd a0 c0 d0 _ _ hdvd _ ih =>
    have hcop_shift : Nat.gcd (a0 + c0 * u) u = 1 := by
      rw [Nat.gcd_add_mul_right_left]
      exact ih
    have hd_cop : Nat.gcd d0 u = 1 := by
      have hg1 : Nat.gcd d0 u ∣ d0 := Nat.gcd_dvd_left d0 u
      have hg2 : Nat.gcd d0 u ∣ u := Nat.gcd_dvd_right d0 u
      have hg3 : Nat.gcd d0 u ∣ (a0 + c0 * u) := Nat.dvd_trans hg1 hdvd
      have hg4 : Nat.gcd d0 u ∣ Nat.gcd (a0 + c0 * u) u := Nat.dvd_gcd hg3 hg2
      rw [hcop_shift] at hg4
      have hpos : 0 < Nat.gcd d0 u := Nat.gcd_pos_of_pos_right d0 (by omega)
      have hle : Nat.gcd d0 u ≤ 1 := Nat.le_of_dvd (by omega) hg4
      omega
    exact gcd_mod_eq_one_u hd_cop
  | @of_mul a0 b0 _ _ _ _ iha ihb =>
    exact gcd_mod_eq_one_u (gcd_mul_eq_one (by omega) iha ihb)

private theorem gcd_prime_of_mod_ne_zero {q a : Nat} (hq : IsPrime q) (ha : a % q ≠ 0) :
    Nat.gcd a q = 1 := by
  apply gcd_prime_eq_one_of_not_dvd hq
  intro hdvd
  exact ha (Nat.mod_eq_zero_of_dvd hdvd)

private theorem mul_mod_q_ne_zero {q a b : Nat} (hq : IsPrime q) (ha : a % q ≠ 0) (hb : b % q ≠ 0) :
    (a * b) % q ≠ 0 := by
  have hca : Nat.gcd a q = 1 := gcd_prime_of_mod_ne_zero hq ha
  have hcb : Nat.gcd b q = 1 := gcd_prime_of_mod_ne_zero hq hb
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at ha)
  have hq_pos : 1 ≤ q := by have := hq.1; omega
  have hcab : Nat.gcd (a * b) q = 1 := gcd_mul_eq_one hq_pos hca hcb
  intro h0
  have hqd : q ∣ a * b := Nat.dvd_of_mod_eq_zero h0
  have hg : q ∣ Nat.gcd (a * b) q := Nat.dvd_gcd hqd (Nat.dvd_refl q)
  rw [hcab] at hg
  have := Nat.le_of_dvd (by omega) hg
  have hq2 := hq.1
  omega

private theorem pow_two_mod_q_ne_zero {q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) (m : Nat) :
    (2 ^ m) % q ≠ 0 := by
  have h2q : 2 % q ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  induction m with
  | zero =>
    simp
    omega
  | succ k ihk =>
    rw [Nat.pow_succ]
    exact mul_mod_q_ne_zero hq ihk h2q

private theorem pow_q_pos {q : Nat} (hq3 : 3 ≤ q) (v : Nat) : 1 ≤ q ^ v :=
  Nat.one_le_pow v q (by omega)

private theorem q_dvd_pow_q {q v : Nat} (hv : 1 ≤ v) : q ∣ q ^ v := by
  have hv' : v = (v - 1) + 1 := by omega
  rw [hv', Nat.pow_succ]
  exact Nat.dvd_mul_left q (q ^ (v - 1))

private theorem pow_q_ge_q {q v : Nat} (hq3 : 3 ≤ q) (hv : 1 ≤ v) : q ≤ q ^ v := by
  have hv' : v = (v - 1) + 1 := by omega
  rw [hv', Nat.pow_succ]
  have h1 : 1 ≤ q ^ (v - 1) := pow_q_pos hq3 (v - 1)
  have h2 : 1 * q ≤ q ^ (v - 1) * q := Nat.mul_le_mul_right q h1
  simpa using h2

private theorem factor_pow_q {q : Nat} (hq3 : 3 ≤ q) : ∀ h, 1 ≤ h →
    ∃ v h0, h = q ^ v * h0 ∧ h0 % q ≠ 0 ∧ 1 ≤ h0 ∧ h0 ≤ h ∧ q ^ v ≤ h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    by_cases hq_div : n % q = 0
    · have hndvd : q ∣ n := Nat.dvd_of_mod_eq_zero hq_div
      have hdiv_pos : 1 ≤ n / q := by
        rcases hndvd with ⟨t, ht⟩
        have ht1 : 1 ≤ t := by
          by_cases ht0 : t = 0
          · subst ht0; simp at ht; omega
          · exact Nat.pos_of_ne_zero ht0
        have heq : n / q = t := by
          rw [ht, Nat.mul_comm, Nat.mul_div_cancel _ (by omega)]
        omega
      have hlt : n / q < n := Nat.div_lt_self (by omega) (by omega)
      rcases ih (n / q) hlt hdiv_pos with ⟨v, h0, heq, hmod, hh01, hh0le, hpqle⟩
      have hn_eq : n = q * (n / q) := (Nat.mul_div_cancel' hndvd).symm
      refine ⟨v + 1, h0, ?_, hmod, hh01, ?_, ?_⟩
      · calc n = q * (n / q) := hn_eq
          _ = q * (q ^ v * h0) := by rw [heq]
          _ = (q * q ^ v) * h0 := (Nat.mul_assoc _ _ _).symm
          _ = q ^ (v + 1) * h0 := by rw [Nat.pow_succ, Nat.mul_comm (q ^ v) q]
      · have hle : n / q ≤ n := Nat.div_le_self n q
        omega
      · rw [Nat.pow_succ, Nat.mul_comm]
        have hmul : q * q ^ v ≤ q * (n / q) := Nat.mul_le_mul_left q hpqle
        omega
    · refine ⟨0, n, ?_, hq_div, hn1, Nat.le_refl n, by simp; exact hn1⟩
      simp

private theorem strip_q_pos {q u B x : Nat} (hq3 : 3 ≤ q) :
    ∀ v c d, q ^ v * x = c * u + d → 1 ≤ d → B * d < u →
      ∃ v1 c1 d1, v1 ≤ v ∧ q ^ v1 * x = c1 * u + d1 ∧ 1 ≤ d1 ∧ B * d1 < u ∧
        (v1 = 0 ∨ c1 % q ≠ 0) := by
  intro v
  induction v with
  | zero =>
    intro c d heq hd1 hBd
    exact ⟨0, c, d, Nat.le_refl 0, heq, hd1, hBd, Or.inl rfl⟩
  | succ v ih =>
    intro c d heq hd1 hBd
    by_cases hcq : c % q = 0
    · have hpow : q ^ (v + 1) * x = q * (q ^ v * x) := by
        rw [Nat.pow_succ, Nat.mul_comm (q ^ v) q, Nat.mul_assoc]
      have hcdvd : q ∣ c := Nat.dvd_of_mod_eq_zero hcq
      have hc_eq : c = q * (c / q) := (Nat.mul_div_cancel' hcdvd).symm
      have hq_lhs : q ∣ q ^ (v + 1) * x := by
        rw [hpow]; exact Nat.dvd_mul_right q _
      have hq_cu : q ∣ c * u := dvd_mul_left_u hcdvd u
      have hd_sub : q ^ (v + 1) * x - c * u = d := by omega
      have hddvd : q ∣ d := hd_sub ▸ Nat.dvd_sub hq_lhs hq_cu
      have hd_eq : d = q * (d / q) := (Nat.mul_div_cancel' hddvd).symm
      have heq_mul : q * (q ^ v * x) = q * ((c / q) * u + d / q) := by
        calc q * (q ^ v * x) = q ^ (v + 1) * x := hpow.symm
          _ = c * u + d := heq
          _ = (q * (c / q)) * u + q * (d / q) := by rw [← hc_eq, ← hd_eq]
          _ = q * ((c / q) * u) + q * (d / q) := by rw [Nat.mul_assoc]
          _ = q * ((c / q) * u + d / q) := (Nat.mul_add _ _ _).symm
      have heq' : q ^ v * x = (c / q) * u + (d / q) :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) heq_mul
      have hd1' : 1 ≤ d / q := by
        by_cases h0 : d / q = 0
        · rw [h0] at hd_eq; simp at hd_eq; omega
        · exact Nat.pos_of_ne_zero h0
      have hBd' : B * (d / q) < u := by
        have hle : B * (d / q) ≤ B * d := Nat.mul_le_mul_left B (Nat.div_le_self d q)
        omega
      rcases ih (c / q) (d / q) heq' hd1' hBd' with ⟨v1, c1, d1, hv1, h1, h2, h3, h4⟩
      exact ⟨v1, c1, d1, by omega, h1, h2, h3, h4⟩
    · exact ⟨v + 1, c, d, Nat.le_refl _, heq, hd1, hBd, Or.inr hcq⟩

private theorem strip_q_neg {q u B x : Nat} (hq3 : 3 ≤ q) :
    ∀ v c d, q ^ v * x + d = c * u → 1 ≤ d → B * d < u →
      ∃ v1 c1 d1, v1 ≤ v ∧ q ^ v1 * x + d1 = c1 * u ∧ 1 ≤ d1 ∧ B * d1 < u ∧
        (v1 = 0 ∨ c1 % q ≠ 0) := by
  intro v
  induction v with
  | zero =>
    intro c d heq hd1 hBd
    exact ⟨0, c, d, Nat.le_refl 0, heq, hd1, hBd, Or.inl rfl⟩
  | succ v ih =>
    intro c d heq hd1 hBd
    by_cases hcq : c % q = 0
    · have hpow : q ^ (v + 1) * x = q * (q ^ v * x) := by
        rw [Nat.pow_succ, Nat.mul_comm (q ^ v) q, Nat.mul_assoc]
      have hcdvd : q ∣ c := Nat.dvd_of_mod_eq_zero hcq
      have hc_eq : c = q * (c / q) := (Nat.mul_div_cancel' hcdvd).symm
      have hq_lhs : q ∣ q ^ (v + 1) * x := by
        rw [hpow]; exact Nat.dvd_mul_right q _
      have hq_cu : q ∣ c * u := dvd_mul_left_u hcdvd u
      have hd_sub : c * u - q ^ (v + 1) * x = d := by omega
      have hddvd : q ∣ d := hd_sub ▸ Nat.dvd_sub hq_cu hq_lhs
      have hd_eq : d = q * (d / q) := (Nat.mul_div_cancel' hddvd).symm
      have heq_mul : q * (q ^ v * x + d / q) = q * ((c / q) * u) := by
        calc q * (q ^ v * x + d / q) = q * (q ^ v * x) + q * (d / q) := Nat.mul_add _ _ _
          _ = q ^ (v + 1) * x + d := by rw [hpow, ← hd_eq]
          _ = c * u := heq
          _ = (q * (c / q)) * u := by rw [← hc_eq]
          _ = q * ((c / q) * u) := Nat.mul_assoc _ _ _
      have heq' : q ^ v * x + (d / q) = (c / q) * u :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) heq_mul
      have hd1' : 1 ≤ d / q := by
        by_cases h0 : d / q = 0
        · rw [h0] at hd_eq; simp at hd_eq; omega
        · exact Nat.pos_of_ne_zero h0
      have hBd' : B * (d / q) < u := by
        have hle : B * (d / q) ≤ B * d := Nat.mul_le_mul_left B (Nat.div_le_self d q)
        omega
      rcases ih (c / q) (d / q) heq' hd1' hBd' with ⟨v1, c1, d1, hv1, h1, h2, h3, h4⟩
      exact ⟨v1, c1, d1, by omega, h1, h2, h3, h4⟩
    · exact ⟨v + 1, c, d, Nat.le_refl _, heq, hd1, hBd, Or.inr hcq⟩

private theorem gcd_pow_q_eq_one {q a : Nat} (hq : IsPrime q) (haq : a % q ≠ 0) :
    ∀ v, Nat.gcd a (q ^ v) = 1 := by
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at haq)
  have hcq : Nat.gcd a q = 1 := gcd_prime_of_mod_ne_zero hq haq
  intro v
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.pow_succ, Nat.gcd_comm]
    exact gcd_mul_eq_one ha_pos (by rw [Nat.gcd_comm]; exact ih) (by rw [Nat.gcd_comm]; exact hcq)

private theorem mod_inv_pow_q {q v a : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q)
    (hv : 1 ≤ v) (haq : a % q ≠ 0) :
    ∃ b, 1 ≤ b ∧ b < q ^ v ∧ b % q ≠ 0 ∧ (b * a) % (q ^ v) = 1 := by
  let M := q ^ v
  have hMq : q ≤ M := pow_q_ge_q hq3 hv
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at haq)
  have hcop : Nat.gcd a M = 1 := gcd_pow_q_eq_one hq haq v
  rcases exists_eq_of_lt_bound M (fun k => (a ^ k) % M) (fun k _ => Nat.mod_lt _ (by omega)) with
    ⟨i, j, hij, _, heq⟩
  let d := j - i
  have hd_pos : 1 ≤ d := by omega
  have hj_eq : i + d = j := by omega
  have hcop_pow : ∀ m, Nat.gcd (a ^ m) M = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.pow_succ]
      exact gcd_mul_eq_one (by omega) ihm hcop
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
      have h3 : (a ^ i * (a ^ d - 1) + a ^ i) % M = (a ^ i) % M := by rw [h1, h2]
      have h4 : ((a ^ i * (a ^ d - 1)) % M + (a ^ i) % M) % M = (a ^ i) % M := by
        rw [← Nat.add_mod]; exact h3
      have hlt1 : (a ^ i * (a ^ d - 1)) % M < M := Nat.mod_lt _ (by omega)
      have hlt2 : (a ^ i) % M < M := Nat.mod_lt _ (by omega)
      by_cases hsum : (a ^ i * (a ^ d - 1)) % M + (a ^ i) % M < M
      · rw [Nat.mod_eq_of_lt hsum] at h4; omega
      · have hmod_sub : ((a ^ i * (a ^ d - 1)) % M + (a ^ i) % M) % M =
            (a ^ i * (a ^ d - 1)) % M + (a ^ i) % M - M := by
          have hlt3 : (a ^ i * (a ^ d - 1)) % M + (a ^ i) % M - M < M := by omega
          have hadd : (a ^ i * (a ^ d - 1)) % M + (a ^ i) % M =
              ((a ^ i * (a ^ d - 1)) % M + (a ^ i) % M - M) + 1 * M := by omega
          calc ((a ^ i * (a ^ d - 1)) % M + (a ^ i) % M) % M
              = (((a ^ i * (a ^ d - 1)) % M + (a ^ i) % M - M) + 1 * M) % M := by rw [← hadd]
            _ = ((a ^ i * (a ^ d - 1)) % M + (a ^ i) % M - M) % M := Nat.add_mul_mod_self_right _ _ _
            _ = (a ^ i * (a ^ d - 1)) % M + (a ^ i) % M - M := Nat.mod_eq_of_lt hlt3
        rw [hmod_sub] at h4; omega
    have hdvd_prod : M ∣ a ^ i * (a ^ d - 1) := Nat.dvd_of_mod_eq_zero hmod_diff
    have hdvd_sub : M ∣ a ^ d - 1 :=
      dvd_of_dvd_mul_left_u (by rw [Nat.gcd_comm]; exact hcop_pow i) hdvd_prod
    rcases hdvd_sub with ⟨k, hk⟩
    have hpow_eq : a ^ d = 1 + k * M := by rw [Nat.mul_comm] at hk; omega
    rw [hpow_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < M)]
  let b := (a ^ (d - 1)) % M
  have hba : (b * a) % M = 1 := by
    rw [mmod_l_u]
    have : a ^ (d - 1) * a = a ^ d := by
      have hd' : (d - 1) + 1 = d := by omega
      calc a ^ (d - 1) * a = a ^ ((d - 1) + 1) := (Nat.pow_succ _ _).symm
        _ = a ^ d := by rw [hd']
    rw [this, hd_one]
  have hb_lt : b < M := Nat.mod_lt _ (by omega)
  have hb_ne0 : b ≠ 0 := by
    intro h0; rw [h0] at hba; simp at hba
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb_ne0
  have hb_modq : b % q ≠ 0 := by
    intro hb0
    have hqb : q ∣ b := Nat.dvd_of_mod_eq_zero hb0
    have hqba : q ∣ b * a := dvd_mul_left_u hqb a
    have hqM : q ∣ M := q_dvd_pow_q hv
    have hq1 : q ∣ 1 := by
      have hdiv := Nat.div_add_mod (b * a) M
      rw [hba] at hdiv
      have hsub : b * a - M * (b * a / M) = 1 := by omega
      exact hsub ▸ Nat.dvd_sub hqba (dvd_mul_left_u hqM _)
    have := Nat.le_of_dvd (by omega) hq1
    omega
  exact ⟨b, hb_pos, hb_lt, hb_modq, hba⟩

private theorem mod_neg_inv_pow_q {q v a : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q)
    (hv : 1 ≤ v) (haq : a % q ≠ 0) :
    ∃ b, 1 ≤ b ∧ b < q ^ v ∧ b % q ≠ 0 ∧ (b * a) % (q ^ v) = q ^ v - 1 := by
  let M := q ^ v
  have hMq : q ≤ M := pow_q_ge_q hq3 hv
  rcases mod_inv_pow_q hq hq3 hv haq with ⟨b0, hb01, hb0M, _, hba⟩
  let b := M - b0
  have hb1 : 1 ≤ b := by omega
  have hbM : b < M := by omega
  have hba_neg : (b * a) % M = M - 1 := by
    have hadd : b * a + b0 * a = M * a := by
      rw [← Nat.add_mul]
      have : b + b0 = M := by omega
      rw [this]
    have hmod_sum : ((b * a) % M + (b0 * a) % M) % M = 0 := by
      rw [← Nat.add_mod, hadd, Nat.mul_comm, Nat.mul_mod_left]
    rw [hba] at hmod_sum
    have hlt : (b * a) % M < M := Nat.mod_lt _ (by omega)
    by_cases h0 : (b * a) % M = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < M)] at hmod_sum
      omega
    · have hge1 : 1 ≤ (b * a) % M := Nat.pos_of_ne_zero h0
      by_cases hlt' : (b * a) % M + 1 < M
      · rw [Nat.mod_eq_of_lt hlt'] at hmod_sum; omega
      · have hle_M : (b * a) % M + 1 ≤ M := by omega
        omega
  have hbq : b % q ≠ 0 := by
    intro hb0_mod
    have hqb : q ∣ b := Nat.dvd_of_mod_eq_zero hb0_mod
    have hqba : q ∣ b * a := dvd_mul_left_u hqb a
    have hqM : q ∣ M := q_dvd_pow_q hv
    have hqM1 : q ∣ M - 1 := by
      have hdiv := Nat.div_add_mod (b * a) M
      rw [hba_neg] at hdiv
      have hsub : b * a - M * (b * a / M) = M - 1 := by omega
      exact hsub ▸ Nat.dvd_sub hqba (dvd_mul_left_u hqM _)
    have hq1 : q ∣ 1 := by
      have hsub : M - (M - 1) = 1 := by omega
      exact hsub ▸ Nat.dvd_sub hqM hqM1
    have := Nat.le_of_dvd (by omega) hq1
    omega
  exact ⟨b, hb1, hbM, hbq, hba_neg⟩

private theorem isStabilizer_pow_u {u a : Nat} (hu : 2 ≤ u) (ha : IsStabilizer u a) :
    ∀ m, IsStabilizer u (a ^ m % u) := by
  intro m
  induction m with
  | zero =>
    simp
    rw [Nat.mod_eq_of_lt (by omega : 1 < u)]
    exact isStabilizer_one_u hu
  | succ k ihk =>
    rw [Nat.pow_succ, ← mmod_l_u]
    exact isStabilizer_mul hu ihk ha

private theorem dyadic_stretch_u {u B : Nat} (hB : 1 ≤ B) :
    ∀ gap d, gap = u - B * d → 1 ≤ d → B * d < u →
      ∃ m, B * (2 ^ m * d) < u ∧ u ≤ 2 * B * (2 ^ m * d) := by
  intro gap
  induction gap using Nat.strongRecOn with
  | ind g ih =>
    intro d hgap hd1 hBd
    by_cases hbig : u ≤ 2 * B * d
    · exact ⟨0, by simpa using hBd, by simpa using hbig⟩
    · have h2Bd_lt : B * (2 * d) < u := by
        have : B * (2 * d) = 2 * B * d := by
          rw [← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
        omega
      have hgap_lt : u - B * (2 * d) < g := by
        have h1 : B * d < B * (2 * d) := by
          have : B * (2 * d) = 2 * (B * d) := by
            rw [← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
          have : 1 ≤ B * d := Nat.mul_pos hB hd1
          omega
        omega
      rcases ih (u - B * (2 * d)) hgap_lt (2 * d) rfl (by omega) h2Bd_lt with ⟨m, hm1, hm2⟩
      refine ⟨m + 1, ?_, ?_⟩
      · have heq : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        rw [heq]; exact hm1
      · have heq : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        rw [heq]; exact hm2

private theorem mul_reassoc_mid_u (a b c : Nat) : a * b * c = (a * c) * b := by
  calc a * b * c = a * (b * c) := Nat.mul_assoc a b c
    _ = a * (c * b) := by rw [Nat.mul_comm b c]
    _ = (a * c) * b := (Nat.mul_assoc a c b).symm

private theorem coprime_mul_mod_ne_zero_u {u g a : Nat} (_hu : 2 ≤ u)
    (hg : Nat.gcd g u = 1) (ha1 : 1 ≤ a) (hau : a < u) :
    (g * a) % u ≠ 0 := by
  intro h0
  have hdvd : u ∣ g * a := Nat.dvd_of_mod_eq_zero h0
  have hdu : u ∣ a := dvd_of_dvd_mul_left_u (by rw [Nat.gcd_comm]; exact hg) hdvd
  have hle := Nat.le_of_dvd ha1 hdu
  omega

private theorem mod_q_ne_zero_pred {q k : Nat} (hq3 : 3 ≤ q) (hk2 : 2 ≤ k) (hkq : k % q = 0) :
    (k - 1) % q ≠ 0 := by
  intro hpred
  have h1 : q ∣ k := Nat.dvd_of_mod_eq_zero hkq
  have h2 : q ∣ k - 1 := Nat.dvd_of_mod_eq_zero hpred
  have hsub : k - (k - 1) = 1 := by omega
  have hq1 : q ∣ 1 := hsub ▸ Nat.dvd_sub h1 h2
  have := Nat.le_of_dvd (by omega) hq1
  omega

/-! ### Part 2: Universal Cascade Step (`stabilizer_cascade_step_general`) -/

/-- **Theorem 99 (Universal Dirichlet–`q`-adic Stabilizer Cascade Step)**:
For ANY odd `u ≥ 15`, ANY odd prime `q ≥ 3`, and ANY threshold `4 ≤ B < u` such that every
`1 ≤ h ≤ B` with `q ∤ h` is coprime to `u` and lies in `IsStabilizer u`:
for EVERY unit `a ∈ [1, u)`, there exists `g ∈ IsStabilizer u` with
`(B + 1) * ((g * a) % u) ≤ 4 * u`. -/
theorem stabilizer_cascade_step_general {u q B a : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq : IsPrime q) (hq3 : 3 ≤ q)
    (hB4 : 4 ≤ B) (hBu : B < u)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ h, 1 ≤ h → h ≤ B → Nat.gcd h u = 1 → IsStabilizer u h)
    (_ha1 : 1 ≤ a) (_hau : a < u) (ha_cop : Nat.gcd a u = 1) :
    ∃ g, IsStabilizer u g ∧ (B + 1) * ((g * a) % u) ≤ 4 * u := by
  have hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % q ≠ 0 → IsStabilizer u h := fun h h1 hle hq_ne =>
    hstab h h1 hle (hcop_lt h h1 hle hq_ne)
  have h2_mod_q : 2 % q ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hst2 : IsStabilizer u 2 := hst_of_leB 2 (by omega) (by omega) h2_mod_q
  have hst4 : IsStabilizer u 4 := by
    have h4eq : (2 * 2) % u = 4 := Nat.mod_eq_of_lt (by omega)
    rw [← h4eq]
    exact isStabilizer_mul (by omega) hst2 hst2
  -- Step 1: Dirichlet pigeonhole on `i ↦ (B * ((i * a) % u)) / u` for `i ∈ {0, …, B}`
  let f : Nat → Nat := fun i => (B * ((i * a) % u)) / u
  have hf_lt : ∀ i, i ≤ B → f i < B := by
    intro i _
    have hmod_lt : (i * a) % u < u := Nat.mod_lt _ (by omega)
    have hmul_lt : B * ((i * a) % u) < u * B := by
      rw [Nat.mul_comm u B]; exact Nat.mul_lt_mul_of_pos_left hmod_lt (by omega)
    exact Nat.div_lt_of_lt_mul hmul_lt
  rcases exists_eq_of_lt_bound B f hf_lt with ⟨i, j, hij, hjB, heq_f⟩
  let h := j - i
  have hh1 : 1 ≤ h := by omega
  have hhB : h ≤ B := by omega
  have hha_ne0 : (h * a) % u ≠ 0 := by
    intro h0
    have hdvd : u ∣ h * a := Nat.dvd_of_mod_eq_zero h0
    rw [Nat.mul_comm] at hdvd
    have hdu : u ∣ h := dvd_of_dvd_mul_left_u (by rw [Nat.gcd_comm]; exact ha_cop) hdvd
    have hle := Nat.le_of_dvd hh1 hdu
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
    have hfi_eq : f i = (B * ri) / u := rfl
    have hfj_eq : f j = (B * rj) / u := rfl
    have hB_diff_le : (B * ri ≤ B * rj ∧ B * rj - B * ri < u) ∨
        (B * rj ≤ B * ri ∧ B * ri - B * rj < u) := by
      have hdiv_eq : u * (B * ri / u) + (B * ri) % u = u * (B * rj / u) + (B * rj) % u →
          B * ri = u * (B * ri / u) + (B * ri) % u := fun _ => hdiv_i.symm
      have hq_eq : B * ri / u = B * rj / u := heq_f
      have hri_eq : B * ri = u * (B * ri / u) + (B * ri) % u := hdiv_i.symm
      have hrj_eq : B * rj = u * (B * rj / u) + (B * rj) % u := hdiv_j.symm
      rw [hq_eq] at hri_eq
      by_cases hle : B * ri ≤ B * rj
      · left; refine ⟨hle, ?_⟩; omega
      · right; refine ⟨by omega, ?_⟩; omega
    have hji_eq : h + i = j := by omega
    by_cases hle_r : ri ≤ rj
    · left
      have hmod_h : (h * a) % u = rj - ri := by
        have hadd : (h * a) % u + ri = rj := by
          have heq_sum : (h * a + i * a) % u = rj := by
            rw [← Nat.add_mul, hji_eq]
          have hha_lt : (h * a) % u < u := Nat.mod_lt (h * a) (by omega : 0 < u)
          have hlt_sum : (h * a) % u + ri < 2 * u := by omega
          have hmod_add : ((h * a) % u + ri) % u = rj := by
            rw [← Nat.add_mod]; exact heq_sum
          by_cases hlt_u : (h * a) % u + ri < u
          · rw [Nat.mod_eq_of_lt hlt_u] at hmod_add; exact hmod_add
          · have hsub_lt : (h * a) % u + ri - u < u := Nat.sub_lt_left_of_lt_add (by omega) (by omega)
            have hadd_u : (h * a) % u + ri = ((h * a) % u + ri - u) + 1 * u := by omega
            rw [hadd_u, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt] at hmod_add
            omega
        omega
      rw [hmod_h, Nat.mul_sub_left_distrib]
      have : B * ri ≤ B * rj := Nat.mul_le_mul_left B hle_r
      rcases hB_diff_le with ⟨_, hlt⟩ | ⟨hle2, _⟩
      · exact hlt
      · have : B * ri = B * rj := by omega
        omega
    · right
      have hlt_r : rj < ri := by omega
      have hmod_h : u - (h * a) % u = ri - rj := by
        have hadd : (h * a) % u + ri = rj + u := by
          have heq_sum : (h * a + i * a) % u = rj := by
            rw [← Nat.add_mul, hji_eq]
          have hmod_add : ((h * a) % u + ri) % u = rj := by
            rw [← Nat.add_mod]; exact heq_sum
          have hha_lt : (h * a) % u < u := Nat.mod_lt (h * a) (by omega : 0 < u)
          have hlt_sum : (h * a) % u + ri < 2 * u := by omega
          by_cases hlt_u : (h * a) % u + ri < u
          · rw [Nat.mod_eq_of_lt hlt_u] at hmod_add; omega
          · have hsub_lt : (h * a) % u + ri - u < u := Nat.sub_lt_left_of_lt_add (by omega) (by omega)
            have hadd_u : (h * a) % u + ri = ((h * a) % u + ri - u) + 1 * u := by omega
            have hmod_sub : ((h * a) % u + ri) % u = (h * a) % u + ri - u := by
              calc ((h * a) % u + ri) % u
                  = (((h * a) % u + ri - u) + 1 * u) % u := by rw [← hadd_u]
                _ = ((h * a) % u + ri - u) % u := Nat.add_mul_mod_self_right _ _ _
                _ = (h * a) % u + ri - u := Nat.mod_eq_of_lt hsub_lt
            rw [hmod_sub] at hmod_add; omega
        omega
      rw [hmod_h, Nat.mul_sub_left_distrib]
      have : B * rj ≤ B * ri := Nat.mul_le_mul_left B (by omega)
      rcases hB_diff_le with ⟨hle2, _⟩ | ⟨_, hlt⟩
      · have : B * ri = B * rj := by omega
        omega
      · exact hlt
  -- Step 2: Factor `h = q^v * h0` with `q ∤ h0`, so `IsStabilizer u h0`
  rcases factor_pow_q hq3 h hh1 with ⟨v, h0, hh_eq, hh0_modq, hh01, hh0le, hpqle⟩
  have hst_h0 : IsStabilizer u h0 := hst_of_leB h0 hh01 (by omega) hh0_modq
  let x := (h0 * a) % u
  have hx_lt : x < u := Nat.mod_lt _ (by omega)
  have hx_ne0 : x ≠ 0 := coprime_mul_mod_ne_zero_u (by omega) hst_h0.2.2.1 _ha1 _hau
  have hqv_x_mod : (q ^ v * x) % u = (h * a) % u := by
    change (q ^ v * ((h0 * a) % u)) % u = (h * a) % u
    rw [mmod_r_u, ← Nat.mul_assoc, ← hh_eq]
  rcases hdiff_close with hpos_case | hneg_case
  · -- ========================================================================
    -- POSITIVE SIGN BRANCH: `(h * a) % u = d` with `1 ≤ d` and `B * d < u`
    -- ========================================================================
    let d := (h * a) % u
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hha_ne0
    have hBd : B * d < u := hpos_case
    have heq_pos : q ^ v * x = (q ^ v * x / u) * u + d := by
      have hdiv := Nat.div_add_mod (q ^ v * x) u
      rw [hqv_x_mod, Nat.mul_comm u] at hdiv
      exact hdiv.symm
    rcases strip_q_pos hq3 v (q ^ v * x / u) d heq_pos hd1 hBd with
      ⟨v1, c1, d1, hv1_le, heq1, hd1_pos, hBd1, hv1_or⟩
    let M := q ^ v1
    have hM_le_B : M ≤ B := by
      have h1 : q ^ v1 ≤ q ^ v := Nat.pow_le_pow_right (by omega) hv1_le
      omega
    by_cases hv1_0 : v1 = 0
    · -- Step 3a (+): `v1 = 0` (`x = d1`), `h0` itself works!
      have hM1 : q ^ v1 = 1 := by simp [hv1_0]
      have hx_le : c1 * u + d1 = x := by rw [← heq1, hM1, Nat.one_mul]
      have hc1_0 : c1 = 0 := by
        by_cases hc0 : c1 = 0
        · exact hc0
        · have : 1 * u ≤ c1 * u := Nat.mul_le_mul_right u (Nat.pos_of_ne_zero hc0)
          omega
      have hx_eq : x = d1 := by rw [hc1_0, Nat.zero_mul, Nat.zero_add] at hx_le; exact hx_le.symm
      refine ⟨h0, hst_h0, ?_⟩
      change (B + 1) * x ≤ 4 * u
      rw [hx_eq, Nat.add_mul, Nat.one_mul]
      have hd1_lt_u : d1 < u := by
        have : 1 * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 (by omega)
        omega
      omega
    · -- `v1 ≥ 1`
      have hv1_pos : 1 ≤ v1 := Nat.pos_of_ne_zero hv1_0
      have hc1_modq : c1 % q ≠ 0 := by
        rcases hv1_or with h0 | hc; exact absurd h0 hv1_0; exact hc
      have hMq : q ≤ M := pow_q_ge_q hq3 hv1_pos
      by_cases hM_big : B + 1 ≤ 2 * M
      · -- Step 3b (+): Large `M` (`2 * M ≥ B + 1`)
        rcases mod_inv_pow_q hq hq3 hv1_pos hc1_modq with ⟨h1, hh1_pos, hh1_lt_M, hh1_modq, hh1c⟩
        have hst_h1 : IsStabilizer u h1 := hst_of_leB h1 hh1_pos (by omega) hh1_modq
        let g := (h1 * h0) % u
        have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_h1 hst_h0
        have hga : (g * a) % u = (h1 * x) % u := by
          change (((h1 * h0) % u) * a) % u = (h1 * ((h0 * a) % u)) % u
          rw [mmod_l_u, mmod_r_u, Nat.mul_assoc]
        have hq_eq : h1 * c1 = (h1 * c1 / M) * M + 1 := by
          have h := Nat.div_add_mod (h1 * c1) M
          rw [hh1c, Nat.mul_comm M] at h; omega
        have hmul_eq : M * (h1 * x) = (h1 * c1 / M) * M * u + (u + h1 * d1) := by
          have h1' : h1 * (M * x) = h1 * (c1 * u + d1) := congrArg (h1 * ·) heq1
          have hL : h1 * (M * x) = M * (h1 * x) := by
            rw [← Nat.mul_assoc, Nat.mul_comm h1 M, Nat.mul_assoc]
          have hR : h1 * (c1 * u + d1) = (h1 * c1) * u + h1 * d1 := by
            rw [Nat.mul_add, Nat.mul_assoc]
          rw [hL, hR, hq_eq, Nat.add_mul, Nat.one_mul] at h1'
          omega
        have hM_dvd : M ∣ (u + h1 * d1) := by
          have h1' : M ∣ M * (h1 * x) := Nat.dvd_mul_right M _
          have h2' : M ∣ (h1 * c1 / M) * M * u := by
            rw [Nat.mul_comm (h1 * c1 / M) M, Nat.mul_assoc]
            exact Nat.dvd_mul_right M _
          have hsub : M * (h1 * x) - (h1 * c1 / M) * M * u = u + h1 * d1 := by omega
          exact hsub ▸ Nat.dvd_sub h1' h2'
        rcases hM_dvd with ⟨y, hy⟩
        have hh1x_eq : h1 * x = (h1 * c1 / M) * u + y := by
          have hL : M * (h1 * x) = M * ((h1 * c1 / M) * u + y) := by
            rw [Nat.mul_add, ← hy, hmul_eq]
            have : M * ((h1 * c1 / M) * u) = (h1 * c1 / M) * M * u := by
              rw [← Nat.mul_assoc, Nat.mul_comm M (h1 * c1 / M)]
            rw [this]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hL
        have hh1d1_lt : h1 * d1 < u := by
          have hle1 : h1 * d1 ≤ M * d1 := Nat.mul_le_mul_right d1 (by omega)
          have hle2 : M * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 hM_le_B
          omega
        have hy_lt : y < u := by
          have hMy : M * y < 2 * u := by rw [← hy]; omega
          have h2u : 2 * u < M * u := Nat.mul_lt_mul_of_pos_right (by omega : 2 < M) (by omega)
          exact Nat.lt_of_mul_lt_mul_left (by omega : M * y < M * u)
        have hmod_y : (h1 * x) % u = y := by
          rw [hh1x_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
        refine ⟨g, hst_g, ?_⟩
        rw [hga, hmod_y]
        have h1' : (B + 1) * y ≤ (2 * M) * y := Nat.mul_le_mul_right y hM_big
        have h2' : (2 * M) * y = 2 * (M * y) := Nat.mul_assoc 2 M y
        rw [← hy] at h2'
        omega
      · -- Step 4 (+): Small `M` (`2 * M ≤ B`)
        have h2M_le_B : 2 * M ≤ B := by omega
        rcases dyadic_stretch_u (u := u) (B := B) (by omega) (u - B * d1) d1 rfl hd1_pos hBd1 with
          ⟨m, hBD_lt', hu_le_2BD'⟩
        let D := 2 ^ m * d1
        have hBD_lt : B * D < u := hBD_lt'
        have hu_le_2BD : u ≤ 2 * B * D := hu_le_2BD'
        have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
        have hD_lt_u : D < u := by
          have : 1 * D ≤ B * D := Nat.mul_le_mul_right D (by omega)
          omega
        let x' := (2 ^ m * x) % u
        have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_u (by omega) hst2 m
        have hMx'_eq : ∃ c', M * x' = c' * u + D ∧ c' % q ≠ 0 := by
          have hdiv_2mx := Nat.div_add_mod (2 ^ m * x) u
          have h1 : M * (2 ^ m * x) = (2 ^ m * c1) * u + D := by
            have := congrArg (2 ^ m * ·) heq1
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc,
                ← Nat.mul_assoc (2 ^ m) c1 u] at this
            exact this
          have h2 : M * (2 ^ m * x) = (M * (2 ^ m * x / u)) * u + M * x' := by
            calc M * (2 ^ m * x) = M * (u * (2 ^ m * x / u) + x') := by rw [hdiv_2mx]
              _ = M * (u * (2 ^ m * x / u)) + M * x' := Nat.mul_add _ _ _
              _ = (M * (2 ^ m * x / u)) * u + M * x' := by
                rw [← Nat.mul_assoc, Nat.mul_comm M u, Nat.mul_assoc, Nat.mul_comm u]
          have hle_c : M * (2 ^ m * x / u) ≤ 2 ^ m * c1 := by
            by_cases hgt : 2 ^ m * c1 < M * (2 ^ m * x / u)
            · have : (2 ^ m * c1 + 1) * u ≤ M * (2 ^ m * x / u) * u :=
                Nat.mul_le_mul_right u (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
            · omega
          let c' := 2 ^ m * c1 - M * (2 ^ m * x / u)
          have hc'_eq : M * x' = c' * u + D := by
            have hadd : c' * u + (M * (2 ^ m * x / u)) * u = (2 ^ m * c1) * u := by
              rw [← Nat.add_mul, show c' + M * (2 ^ m * x / u) = 2 ^ m * c1 by omega]
            omega
          have hc'_modq : c' % q ≠ 0 := by
            have hprod_modq : (2 ^ m * c1) % q ≠ 0 :=
              mul_mod_q_ne_zero hq (pow_two_mod_q_ne_zero hq hq3 m) hc1_modq
            have hqM : q ∣ M := q_dvd_pow_q hv1_pos
            have hqdvd_term : q ∣ M * (2 ^ m * x / u) := dvd_mul_left_u hqM _
            intro hc0
            have hqc' : q ∣ c' := Nat.dvd_of_mod_eq_zero hc0
            have hsum_eq : c' + M * (2 ^ m * x / u) = 2 ^ m * c1 := by omega
            have hq_prod : q ∣ 2 ^ m * c1 := hsum_eq ▸ Nat.dvd_add hqc' hqdvd_term
            exact hprod_modq (Nat.mod_eq_zero_of_dvd hq_prod)
          exact ⟨c', hc'_eq, hc'_modq⟩
        rcases hMx'_eq with ⟨c', hMx'_eq, hc'_modq⟩
        have hexists_h2 : ∃ h2, IsStabilizer u (h2 % u) ∧ (h2 * c') % M = M - 1 ∧
            u ≤ h2 * D ∧ (B + 1) * (h2 * D - u) ≤ 4 * M * u := by
          by_cases hBD1_le : (B + 1) * D ≤ u
          · -- `h2 = 4 * k`
            have h4_modq : 4 % q ≠ 0 := by
              have h22 : (2 * 2) % q ≠ 0 := mul_mod_q_ne_zero hq h2_mod_q h2_mod_q
              simpa using h22
            have h4c_modq : (4 * c') % q ≠ 0 := mul_mod_q_ne_zero hq h4_modq hc'_modq
            rcases mod_neg_inv_pow_q hq hq3 hv1_pos h4c_modq with ⟨inv4c, _, _, hinv4c_modq, hinv4c⟩
            let target := inv4c
            let kmin := (u + 4 * D - 1) / (4 * D)
            let diff := (target + M - kmin % M) % M
            let k := kmin + diff
            have hkmin_lo : u ≤ 4 * kmin * D := by
              have h1 := Nat.div_add_mod (u + 4 * D - 1) (4 * D)
              have h2 : (u + 4 * D - 1) % (4 * D) < 4 * D := Nat.mod_lt _ (by omega)
              have h3 : 4 * kmin * D = (4 * D) * kmin := mul_reassoc_mid_u 4 kmin D
              rw [← h3] at h1
              omega
            have hkmin_pos : 1 ≤ kmin := by
              by_cases hk0 : kmin = 0
              · rw [hk0] at hkmin_lo; simp at hkmin_lo; omega
              · exact Nat.pos_of_ne_zero hk0
            have hkmin_hi : 4 * (kmin - 1) * D < u := by
              have h1 : (4 * D) * kmin + (u + 4 * D - 1) % (4 * D) = u + 4 * D - 1 :=
                Nat.div_add_mod (u + 4 * D - 1) (4 * D)
              have h3 : 4 * kmin * D = (4 * D) * kmin := mul_reassoc_mid_u 4 kmin D
              have h4 : 4 * (kmin - 1) * D + 4 * D = 4 * kmin * D := by
                have hk1 : (kmin - 1) + 1 = kmin := by omega
                calc 4 * (kmin - 1) * D + 4 * D
                    = (4 * (kmin - 1) + 4) * D := (Nat.add_mul _ _ _).symm
                  _ = 4 * ((kmin - 1) + 1) * D := by rw [show 4 * (kmin - 1) + 4 = 4 * ((kmin - 1) + 1) by omega]
                  _ = 4 * kmin * D := by rw [hk1]
              omega
            have hdiff_lt : diff < M := Nat.mod_lt _ (by omega)
            have hk_le_B : k ≤ B := by
              by_cases hBeven : B % 2 = 0
              · have h1 : 4 * (B / 2) * D = 2 * B * D := by
                  have : 4 * (B / 2) = 2 * B := by omega
                  rw [this]
                have h2 : u + 4 * D - 1 < (B / 2 + 1) * (4 * D) := by
                  have hmul : (B / 2 + 1) * (4 * D) = 4 * (B / 2) * D + 4 * D := by
                    rw [Nat.add_mul, Nat.one_mul]
                    rw [Nat.mul_comm (B / 2) (4 * D), ← mul_reassoc_mid_u 4 (B / 2) D]
                  omega
                have hkmin_le : kmin ≤ B / 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm _ (4 * D)] at h2; exact h2) |> Nat.le_of_lt_succ
                have hM_half : M ≤ B / 2 := by omega
                have hdiff_le : diff ≤ M - 1 := by omega
                omega
              · have h1 : 4 * ((B + 1) / 2) * D = 2 * (B + 1) * D := by
                  have : 4 * ((B + 1) / 2) = 2 * (B + 1) := by omega
                  rw [this]
                have h2 : u + 4 * D - 1 < ((B + 1) / 2 + 1) * (4 * D) := by
                  have hmul : ((B + 1) / 2 + 1) * (4 * D) = 4 * ((B + 1) / 2) * D + 4 * D := by
                    rw [Nat.add_mul, Nat.one_mul]
                    rw [Nat.mul_comm ((B + 1) / 2) (4 * D), ← mul_reassoc_mid_u 4 ((B + 1) / 2) D]
                  have : 2 * B * D ≤ 2 * (B + 1) * D :=
                    Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
                  omega
                have hkmin_le : kmin ≤ (B + 1) / 2 :=
                  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm _ (4 * D)] at h2; exact h2) |> Nat.le_of_lt_succ
                have hM_half : M ≤ B / 2 := by omega
                have hdiff_le : diff ≤ M - 1 := by omega
                omega
            have hk_mod_M : k % M = target := by
              have hdiv := Nat.div_add_mod kmin M
              have hkm_lt : kmin % M < M := Nat.mod_lt _ (by omega)
              have htarget_ltM : target < M := by omega
              by_cases hle_km : kmin % M ≤ target
              · have hdiff_eq : diff = target - kmin % M := by
                  have hlt : target - kmin % M < M := by omega
                  have heq : target + M - kmin % M = (target - kmin % M) + 1 * M := by omega
                  change (target + M - kmin % M) % M = target - kmin % M
                  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
                have hk_eq : k = target + (kmin / M) * M := by
                  rw [Nat.mul_comm (kmin / M) M]; omega
                rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_ltM]
              · have hdiff_eq : diff = target + M - kmin % M := by
                  have hlt : target + M - kmin % M < M := by omega
                  exact Nat.mod_eq_of_lt hlt
                have hk_eq : k = target + (kmin / M + 1) * M := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (kmin / M) M]; omega
                rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_ltM]
            have hk_modq : k % q ≠ 0 := by
              intro hkq
              have hqd : q ∣ k := Nat.dvd_of_mod_eq_zero hkq
              have hqM : q ∣ M := q_dvd_pow_q hv1_pos
              have hqt : q ∣ target := by
                have hdiv := Nat.div_add_mod k M
                rw [hk_mod_M] at hdiv
                have hsub : k - M * (k / M) = target := by omega
                exact hsub ▸ Nat.dvd_sub hqd (dvd_mul_left_u hqM _)
              exact hinv4c_modq (Nat.mod_eq_zero_of_dvd hqt)
            have hst_k : IsStabilizer u k := hst_of_leB k (by omega) hk_le_B hk_modq
            have hst_4k : IsStabilizer u ((4 * k) % u) := by
              rw [← mmod_l_u]
              exact isStabilizer_mul (by omega) (by rw [Nat.mod_eq_of_lt (by omega : 4 < u)]; exact hst4) hst_k
            have h4kc : ((4 * k) * c') % M = M - 1 := by
              have hassoc : (4 * k) * c' = k * (4 * c') := by
                rw [Nat.mul_comm 4 k, Nat.mul_assoc]
              rw [hassoc, ← mmod_l_u, hk_mod_M, hinv4c]
            have hu_le_4kD : u ≤ (4 * k) * D := by
              have hle : 4 * kmin * D ≤ (4 * k) * D :=
                Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 (by omega))
              omega
            have h4kD_gap : (4 * k) * D - u ≤ 4 * M * D := by
              have hle1 : (4 * k) * D ≤ 4 * (kmin + M - 1) * D :=
                Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 (by omega))
              have hsplit : 4 * (kmin + M - 1) * D = 4 * (kmin - 1) * D + 4 * M * D := by
                have : kmin + M - 1 = (kmin - 1) + M := by omega
                rw [this, Nat.mul_add, Nat.add_mul]
              omega
            refine ⟨4 * k, hst_4k, h4kc, hu_le_4kD, ?_⟩
            have h1 : (B + 1) * ((4 * k) * D - u) ≤ (B + 1) * (4 * M * D) :=
              Nat.mul_le_mul_left (B + 1) h4kD_gap
            have h2 : (B + 1) * (4 * M * D) = 4 * M * ((B + 1) * D) := by
              calc (B + 1) * (4 * M * D) = ((B + 1) * (4 * M)) * D := (Nat.mul_assoc _ _ _).symm
                _ = ((4 * M) * (B + 1)) * D := by rw [Nat.mul_comm (B + 1) (4 * M)]
                _ = 4 * M * ((B + 1) * D) := Nat.mul_assoc (4 * M) (B + 1) D
            have h3 : 4 * M * ((B + 1) * D) ≤ 4 * M * u := Nat.mul_le_mul_left (4 * M) hBD1_le
            omega
          · -- `h2 = 2 * k` (`u < (B + 1) * D`)
            have h2c_modq : (2 * c') % q ≠ 0 := mul_mod_q_ne_zero hq h2_mod_q hc'_modq
            rcases mod_neg_inv_pow_q hq hq3 hv1_pos h2c_modq with ⟨inv2c, _, _, hinv2c_modq, hinv2c⟩
            let target := inv2c
            let kmin := (u + 2 * D - 1) / (2 * D)
            let diff := (target + M - kmin % M) % M
            let k := kmin + diff
            have hkmin_lo : u ≤ 2 * kmin * D := by
              have h1 : (2 * D) * kmin + (u + 2 * D - 1) % (2 * D) = u + 2 * D - 1 :=
                Nat.div_add_mod (u + 2 * D - 1) (2 * D)
              have h2 : (u + 2 * D - 1) % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
              have h3 : 2 * kmin * D = (2 * D) * kmin := mul_reassoc_mid_u 2 kmin D
              omega
            have hkmin_pos : 1 ≤ kmin := by
              by_cases hk0 : kmin = 0
              · rw [hk0] at hkmin_lo; simp at hkmin_lo; omega
              · exact Nat.pos_of_ne_zero hk0
            have hkmin_hi : 2 * (kmin - 1) * D < u := by
              have h1 : (2 * D) * kmin + (u + 2 * D - 1) % (2 * D) = u + 2 * D - 1 :=
                Nat.div_add_mod (u + 2 * D - 1) (2 * D)
              have h3 : 2 * kmin * D = (2 * D) * kmin := mul_reassoc_mid_u 2 kmin D
              have h4 : 2 * (kmin - 1) * D + 2 * D = 2 * kmin * D := by
                have hk1 : (kmin - 1) + 1 = kmin := by omega
                calc 2 * (kmin - 1) * D + 2 * D
                    = (2 * (kmin - 1) + 2) * D := (Nat.add_mul _ _ _).symm
                  _ = 2 * ((kmin - 1) + 1) * D := by rw [show 2 * (kmin - 1) + 2 = 2 * ((kmin - 1) + 1) by omega]
                  _ = 2 * kmin * D := by rw [hk1]
              omega
            have hdiff_lt : diff < M := Nat.mod_lt _ (by omega)
            have hk_le_B : k ≤ B := by
              have h1 : u < (B + 1) * D := by omega
              by_cases hBodd : B % 2 = 1
              · have heq : 2 * ((B + 1) / 2) * D = (B + 1) * D := by
                  have : 2 * ((B + 1) / 2) = B + 1 := by omega
                  rw [this]
                have h2 : u + 2 * D - 1 < ((B + 1) / 2 + 1) * (2 * D) := by
                  have hmul : ((B + 1) / 2 + 1) * (2 * D) = 2 * ((B + 1) / 2) * D + 2 * D := by
                    rw [Nat.add_mul, Nat.one_mul]
                    rw [Nat.mul_comm ((B + 1) / 2) (2 * D), ← mul_reassoc_mid_u 2 ((B + 1) / 2) D]
                  omega
                have hkmin_le : kmin ≤ (B + 1) / 2 :=
                  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm _ (2 * D)] at h2; exact h2) |> Nat.le_of_lt_succ
                have hM_half : M ≤ B / 2 := by omega
                have hdiff_le : diff ≤ M - 1 := by omega
                omega
              · have heq : 2 * (B / 2 + 1) * D = (B + 2) * D := by
                  have : 2 * (B / 2 + 1) = B + 2 := by omega
                  rw [this]
                have h2 : u + 2 * D - 1 < (B / 2 + 1 + 1) * (2 * D) := by
                  have hmul : (B / 2 + 1 + 1) * (2 * D) = 2 * (B / 2 + 1) * D + 2 * D := by
                    rw [Nat.add_mul, Nat.one_mul]
                    rw [Nat.mul_comm (B / 2 + 1) (2 * D), ← mul_reassoc_mid_u 2 (B / 2 + 1) D]
                  have : (B + 1) * D ≤ (B + 2) * D := Nat.mul_le_mul_right D (by omega)
                  omega
                have hkmin_le : kmin ≤ B / 2 + 1 :=
                  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm _ (2 * D)] at h2; exact h2) |> Nat.le_of_lt_succ
                omega
            have hk_mod_M : k % M = target := by
              have hdiv := Nat.div_add_mod kmin M
              have hkm_lt : kmin % M < M := Nat.mod_lt _ (by omega)
              have htarget_ltM : target < M := by omega
              by_cases hle_km : kmin % M ≤ target
              · have hdiff_eq : diff = target - kmin % M := by
                  have hlt : target - kmin % M < M := by omega
                  have heq : target + M - kmin % M = (target - kmin % M) + 1 * M := by omega
                  change (target + M - kmin % M) % M = target - kmin % M
                  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
                have hk_eq : k = target + (kmin / M) * M := by
                  rw [Nat.mul_comm (kmin / M) M]; omega
                rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_ltM]
              · have hdiff_eq : diff = target + M - kmin % M := by
                  have hlt : target + M - kmin % M < M := by omega
                  exact Nat.mod_eq_of_lt hlt
                have hk_eq : k = target + (kmin / M + 1) * M := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (kmin / M) M]; omega
                rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_ltM]
            have hk_modq : k % q ≠ 0 := by
              intro hkq
              have hqd : q ∣ k := Nat.dvd_of_mod_eq_zero hkq
              have hqM : q ∣ M := q_dvd_pow_q hv1_pos
              have hqt : q ∣ target := by
                have hdiv := Nat.div_add_mod k M
                rw [hk_mod_M] at hdiv
                have hsub : k - M * (k / M) = target := by omega
                exact hsub ▸ Nat.dvd_sub hqd (dvd_mul_left_u hqM _)
              exact hinv2c_modq (Nat.mod_eq_zero_of_dvd hqt)
            have hst_k : IsStabilizer u k := hst_of_leB k (by omega) hk_le_B hk_modq
            have hst_2k : IsStabilizer u ((2 * k) % u) := by
              rw [← mmod_l_u]
              exact isStabilizer_mul (by omega) (by rw [Nat.mod_eq_of_lt (by omega : 2 < u)]; exact hst2) hst_k
            have h2kc : ((2 * k) * c') % M = M - 1 := by
              have hassoc : (2 * k) * c' = k * (2 * c') := by
                rw [Nat.mul_comm 2 k, Nat.mul_assoc]
              rw [hassoc, ← mmod_l_u, hk_mod_M, hinv2c]
            have hu_le_2kD : u ≤ (2 * k) * D := by
              have hle : 2 * kmin * D ≤ (2 * k) * D :=
                Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
              omega
            have h2kD_gap : (2 * k) * D - u ≤ 2 * M * D := by
              have hle1 : (2 * k) * D ≤ 2 * (kmin + M - 1) * D :=
                Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
              have hsplit : 2 * (kmin + M - 1) * D = 2 * (kmin - 1) * D + 2 * M * D := by
                have : kmin + M - 1 = (kmin - 1) + M := by omega
                rw [this, Nat.mul_add, Nat.add_mul]
              omega
            refine ⟨2 * k, hst_2k, h2kc, hu_le_2kD, ?_⟩
            have h1 : (B + 1) * ((2 * k) * D - u) ≤ (B + 1) * (2 * M * D) :=
              Nat.mul_le_mul_left (B + 1) h2kD_gap
            have h2 : (B + 1) * (2 * M * D) = 2 * M * ((B + 1) * D) := by
              calc (B + 1) * (2 * M * D) = ((B + 1) * (2 * M)) * D := (Nat.mul_assoc _ _ _).symm
                _ = ((2 * M) * (B + 1)) * D := by rw [Nat.mul_comm (B + 1) (2 * M)]
                _ = 2 * M * ((B + 1) * D) := Nat.mul_assoc (2 * M) (B + 1) D
            have h3 : 2 * M * ((B + 1) * D) ≤ 2 * M * (2 * B * D) := by
              have hle : (B + 1) * D ≤ 2 * B * D :=
                Nat.mul_le_mul_right D (by omega)
              exact Nat.mul_le_mul_left (2 * M) hle
            have h4 : 2 * M * (2 * B * D) = 4 * M * (B * D) := by
              calc 2 * M * (2 * B * D) = 2 * M * ((2 * B) * D) := rfl
                _ = (2 * M * (2 * B)) * D := (Nat.mul_assoc _ _ _).symm
                _ = ((2 * M * 2) * B) * D := by rw [Nat.mul_assoc (2 * M) 2 B]
                _ = ((4 * M) * B) * D := by rw [show 2 * M * 2 = 4 * M by omega]
                _ = 4 * M * (B * D) := Nat.mul_assoc (4 * M) B D
            have h5 : 4 * M * (B * D) ≤ 4 * M * u :=
              Nat.mul_le_mul_left (4 * M) (by omega)
            omega
        rcases hexists_h2 with ⟨h2, hst_h2, hh2c, hu_le_h2D, hgap_bound⟩
        have hh2c_eq : h2 * c' + 1 = ((h2 * c' + 1) / M) * M := by
          have hdiv := Nat.div_add_mod (h2 * c') M
          rw [hh2c] at hdiv
          have hadd : M * (h2 * c' / M) + M = M * (h2 * c' / M + 1) := by rw [Nat.mul_add, Nat.mul_one]
          have hdiv' : h2 * c' + 1 = M * (h2 * c' / M + 1) := by omega
          have hmod0 : (h2 * c' + 1) % M = 0 := by
            rw [hdiv', Nat.mul_mod_right]
          have hdiv2 := Nat.div_add_mod (h2 * c' + 1) M
          rw [hmod0, Nat.mul_comm M] at hdiv2
          omega
        have hmul_eq : M * (h2 * x') = ((h2 * c' + 1) / M) * M * u + (h2 * D - u) := by
          have h1 : h2 * (M * x') = h2 * (c' * u + D) := congrArg (h2 * ·) hMx'_eq
          have hL : h2 * (M * x') = M * (h2 * x') := by
            rw [← Nat.mul_assoc, Nat.mul_comm h2 M, Nat.mul_assoc]
          have hR : h2 * (c' * u + D) = (h2 * c') * u + h2 * D := by
            rw [Nat.mul_add, Nat.mul_assoc]
          have h2' : (h2 * c') * u + h2 * D = (h2 * c' + 1) * u + (h2 * D - u) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hL, hR, h2', hh2c_eq] at h1
          exact h1
        have hM_dvd : M ∣ (h2 * D - u) := by
          have h1 : M ∣ M * (h2 * x') := Nat.dvd_mul_right M _
          have h2' : M ∣ ((h2 * c' + 1) / M) * M * u := by
            rw [Nat.mul_comm ((h2 * c' + 1) / M) M, Nat.mul_assoc]
            exact Nat.dvd_mul_right M _
          have hsub : M * (h2 * x') - ((h2 * c' + 1) / M) * M * u = h2 * D - u := by omega
          exact hsub ▸ Nat.dvd_sub h1 h2'
        rcases hM_dvd with ⟨y, hy⟩
        have hh2x_eq : h2 * x' = ((h2 * c' + 1) / M) * u + y := by
          have hL : M * (h2 * x') = M * (((h2 * c' + 1) / M) * u + y) := by
            rw [Nat.mul_add, ← hy, hmul_eq]
            have : M * (((h2 * c' + 1) / M) * u) = ((h2 * c' + 1) / M) * M * u := by
              rw [← Nat.mul_assoc, Nat.mul_comm M ((h2 * c' + 1) / M)]
            rw [this]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hL
        have hy_lt : y < u := by
          have hMy_le : M * y ≤ 4 * M * u / (B + 1) := by
            rw [← hy]
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hgap_bound)
          have h4Mu : 4 * M * u < (B + 1) * (M * u) := by
            have hlt : 4 < B + 1 := by omega
            have hmul : 4 * (M * u) < (B + 1) * (M * u) :=
              Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos (by omega) (by omega))
            have hassoc : 4 * (M * u) = 4 * M * u := (Nat.mul_assoc 4 M u).symm
            omega
          have hMy_lt : (B + 1) * (M * y) < (B + 1) * (M * u) := by
            have h1 : (B + 1) * (M * y) ≤ 4 * M * u := by rw [← hy]; exact hgap_bound
            omega
          have hMy_lt' : M * y < M * u := Nat.lt_of_mul_lt_mul_left hMy_lt
          exact Nat.lt_of_mul_lt_mul_left hMy_lt'
        have hmod_y : (h2 * x') % u = y := by
          rw [hh2x_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
        let g := ((h2 % u) * ((2 ^ m % u) * h0 % u)) % u
        have hst_g : IsStabilizer u g :=
          isStabilizer_mul (by omega) hst_h2 (isStabilizer_mul (by omega) hst_2m hst_h0)
        have hga : (g * a) % u = (h2 * x') % u := by
          have hstepA : (((2 ^ m % u) * h0) % u * a) % u = (2 ^ m * ((h0 * a) % u)) % u := by
            calc (((2 ^ m % u) * h0) % u * a) % u
                = ((2 ^ m % u * h0) * a) % u := mmod_l_u _ _ _
              _ = ((2 ^ m % u) * (h0 * a)) % u := by rw [Nat.mul_assoc]
              _ = (2 ^ m * (h0 * a)) % u := mmod_l_u _ _ _
              _ = (2 ^ m * ((h0 * a) % u)) % u := (mmod_r_u _ _ _).symm
          calc (g * a) % u
              = (((h2 % u) * (((2 ^ m % u) * h0) % u)) * a) % u := mmod_l_u _ _ _
            _ = ((h2 % u) * ((((2 ^ m % u) * h0) % u) * a)) % u := by rw [Nat.mul_assoc]
            _ = ((h2 % u) * (((((2 ^ m % u) * h0) % u) * a) % u)) % u := (mmod_r_u _ _ _).symm
            _ = ((h2 % u) * ((2 ^ m * ((h0 * a) % u)) % u)) % u := by rw [hstepA]
            _ = (h2 * x') % u := mmod_l_u _ _ _
        refine ⟨g, hst_g, ?_⟩
        rw [hga, hmod_y]
        have h1 : M * ((B + 1) * y) ≤ M * (4 * u) := by
          have hL : M * ((B + 1) * y) = (B + 1) * (M * y) := by
            rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
          have hR : M * (4 * u) = 4 * M * u := by
            rw [← Nat.mul_assoc, Nat.mul_comm M 4, Nat.mul_assoc]
          rw [hL, hR, ← hy]; exact hgap_bound
        exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < M)
  · -- ========================================================================
    -- NEGATIVE SIGN BRANCH: `(h * a) % u = u - d` with `1 ≤ d` and `B * d < u`
    -- ========================================================================
    let d := u - (h * a) % u
    have hd_lt_u : d < u := by omega
    have hd1 : 1 ≤ d := by
      have : (h * a) % u < u := Nat.mod_lt _ (by omega)
      omega
    have hBd : B * d < u := hneg_case
    have heq_neg : q ^ v * x + d = (q ^ v * x / u + 1) * u := by
      have hdiv := Nat.div_add_mod (q ^ v * x) u
      have hlt : (h * a) % u < u := Nat.mod_lt _ (by omega)
      rw [hqv_x_mod, Nat.mul_comm u] at hdiv
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rcases strip_q_neg hq3 v (q ^ v * x / u + 1) d heq_neg hd1 hBd with
      ⟨v1, c1, d1, hv1_le, heq1, hd1_pos, hBd1, hv1_or⟩
    let M := q ^ v1
    have hM_le_B : M ≤ B := by
      have h1 : q ^ v1 ≤ q ^ v := Nat.pow_le_pow_right (by omega) hv1_le
      omega
    by_cases hv1_0 : v1 = 0
    · -- `v1 = 0`: `M = 1`, `x + d1 = c1 * u`, dyadic stretch `d1` to `D`
      have hM1 : q ^ v1 = 1 := by simp [hv1_0]
      have hx_neg : x + d1 = c1 * u := by rw [hM1, Nat.one_mul] at heq1; exact heq1
      rcases dyadic_stretch_u (u := u) (B := B) (by omega) (u - B * d1) d1 rfl hd1_pos hBd1 with
        ⟨m, hBD_lt', hu_le_2BD'⟩
      let D := 2 ^ m * d1
      have hBD_lt : B * D < u := hBD_lt'
      have hu_le_2BD : u ≤ 2 * B * D := hu_le_2BD'
      have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
      let x' := (2 ^ m * x) % u
      have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_u (by omega) hst2 m
      have hx'_neg : x' + D = (2 ^ m * c1 - (2 ^ m * x) / u) * u := by
        have h1 : 2 ^ m * x + D = (2 ^ m * c1) * u := by
          have := congrArg (2 ^ m * ·) hx_neg
          rw [Nat.mul_add, ← Nat.mul_assoc] at this
          exact this
        have hdiv := Nat.div_add_mod (2 ^ m * x) u
        have hdiv' : u * (2 ^ m * x / u) + x' = 2 ^ m * x := hdiv
        have hle : 2 ^ m * x / u ≤ 2 ^ m * c1 := by
          by_cases hgt : 2 ^ m * c1 < 2 ^ m * x / u
          · have : (2 ^ m * c1 + 1) * u ≤ (2 ^ m * x / u) * u :=
              Nat.mul_le_mul_right u (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            rw [Nat.mul_comm u] at hdiv'
            omega
          · omega
        rw [Nat.sub_mul]
        have hmul_u : (2 ^ m * x / u) * u + x' = 2 ^ m * x := by
          rw [Nat.mul_comm u] at hdiv'; exact hdiv'
        omega
      have hx'_mod_neg : ∀ k, 1 ≤ k → k * D ≤ u → ((k * x') % u) = u - k * D ∨ k * D = u := by
        intro k hk1 hkD
        by_cases heq_u : k * D = u
        · exact Or.inr heq_u
        · left
          have hlt_u : k * D < u := by omega
          let C := 2 ^ m * c1 - (2 ^ m * x) / u
          have h1 : k * x' + k * D = (k * C) * u := by
            have h' := congrArg (k * ·) hx'_neg
            rw [Nat.mul_add, ← Nat.mul_assoc] at h'
            simpa [C, D, Nat.mul_assoc] using h'
          have hkD_pos : 1 ≤ k * D := Nat.mul_pos hk1 hD_pos
          have hkC_pos : 1 ≤ k * C := by
            by_cases h0 : k * C = 0
            · rw [h0, Nat.zero_mul] at h1; omega
            · exact Nat.pos_of_ne_zero h0
          have h2 : k * x' = (k * C - 1) * u + (u - k * D) := by
            have hsub_u : (k * C - 1) * u + u = (k * C) * u := by
              calc (k * C - 1) * u + u = (k * C - 1) * u + 1 * u := by rw [Nat.one_mul]
                _ = ((k * C - 1) + 1) * u := (Nat.add_mul _ _ _).symm
                _ = (k * C) * u := by rw [Nat.sub_add_cancel hkC_pos]
            rw [← hsub_u] at h1
            omega
          have hlt_sub : u - k * D < u := by omega
          rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_sub]
      have hexists_h2 : ∃ h2, IsStabilizer u h2 ∧ h2 * D < u ∧ (B + 1) * (u - h2 * D) ≤ 4 * u := by
        by_cases hBD1_le : (B + 1) * D ≤ u
        · -- `h2 = 2 * k` with `k ∈ {kmax - 1, kmax}` avoiding `q ∣ k`
          let kmax := u / (2 * D)
          have hkmax_lo : 2 * kmax * D ≤ u := by
            have hdiv_le := Nat.div_mul_le_self u (2 * D)
            rw [mul_reassoc_mid_u 2 kmax D, Nat.mul_comm (2 * D) kmax]
            exact hdiv_le
          have hkmax_hi : u < 2 * (kmax + 1) * D := by
            have h1 : (2 * D) * kmax + u % (2 * D) = u := Nat.div_add_mod u (2 * D)
            have h2 : u % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
            have h3 : 2 * (kmax + 1) * D = (2 * D) * kmax + 2 * D := by
              calc 2 * (kmax + 1) * D = (2 * kmax + 2) * D := by rw [Nat.mul_add, Nat.mul_one]
                _ = 2 * kmax * D + 2 * D := Nat.add_mul _ _ _
                _ = (2 * D) * kmax + 2 * D := by rw [mul_reassoc_mid_u 2 kmax D]
            rw [h3]
            omega
          have hkmax_ge2 : 2 ≤ kmax := by
            have h4D_le : 4 * D ≤ B * D := Nat.mul_le_mul_right D hB4
            have h4D_lt_u : 2 * (2 * D) ≤ u := by omega
            have hdiv_ge : 2 ≤ u / (2 * D) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            exact hdiv_ge
          have hkmax_le_B : kmax ≤ B := by
            by_cases hgt : B < kmax
            · have : (B + 1) * (2 * D) ≤ 2 * kmax * D := by
                have h1 : (B + 1) * (2 * D) = 2 * (B + 1) * D := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 2, Nat.mul_assoc]
                have h2 : 2 * (B + 1) * D ≤ 2 * kmax * D :=
                  Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
                omega
              have : 2 * B * D < (B + 1) * (2 * D) := by
                have h1 : (B + 1) * (2 * D) = 2 * B * D + 2 * D := by
                  rw [Nat.add_mul, Nat.one_mul]
                  congr 1; rw [← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
                omega
              omega
            · omega
          let k := if kmax % q = 0 then kmax - 1 else kmax
          have hk1 : 1 ≤ k := by simp only [k]; split <;> omega
          have hkB : k ≤ B := by simp only [k]; split <;> omega
          have hkq : k % q ≠ 0 := by
            simp only [k]
            split
            · next hq0 => exact mod_q_ne_zero_pred hq3 hkmax_ge2 hq0
            · next hq0 => exact hq0
          have hst_k : IsStabilizer u k := hst_of_leB k hk1 hkB hkq
          have hst_2k : IsStabilizer u (2 * k) := by
            have h2k_lt : 2 * k < u := by
              have hle : 2 * k * D ≤ u := by
                have h1 : 2 * k * D ≤ 2 * kmax * D :=
                  Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by simp only [k]; split <;> omega))
                omega
              have h1' : 2 * k ≤ 2 * k * D := Nat.le_mul_of_pos_right (2 * k) hD_pos
              have hne : 2 * k * D ≠ u := by
                intro heq
                have hdu : u ∣ 2 * k * D := heq ▸ Nat.dvd_refl u
                have hcop2k : Nat.gcd (2 * k) u = 1 :=
                  gcd_mul_eq_one (by omega) hst2.2.2.1 hst_k.2.2.1
                have hdD : u ∣ D := dvd_of_dvd_mul_left_u (by rw [Nat.gcd_comm]; exact hcop2k) hdu
                have hleD := Nat.le_of_dvd hD_pos hdD
                have h1 : 1 * D < B * D := Nat.mul_lt_mul_of_pos_right (by omega : 1 < B) hD_pos
                omega
              omega
            rw [← Nat.mod_eq_of_lt h2k_lt]
            exact isStabilizer_mul (by omega) hst2 hst_k
          have h2kD_lt : 2 * k * D < u := by
            have hle : 2 * k * D ≤ 2 * kmax * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by simp only [k]; split <;> omega))
            have hne : 2 * k * D ≠ u := by
              intro heq
              have hdu : u ∣ 2 * k * D := heq ▸ Nat.dvd_refl u
              have hcop2k : Nat.gcd (2 * k) u = 1 :=
                gcd_mul_eq_one (by omega) hst2.2.2.1 hst_k.2.2.1
              have hdD : u ∣ D := dvd_of_dvd_mul_left_u (by rw [Nat.gcd_comm]; exact hcop2k) hdu
              have hleD := Nat.le_of_dvd hD_pos hdD
              have h1 : 1 * D < B * D := Nat.mul_lt_mul_of_pos_right (by omega : 1 < B) hD_pos
              omega
            omega
          have hgap : u - 2 * k * D ≤ 4 * D := by
            have hk_ge : kmax - 1 ≤ k := by simp only [k]; split <;> omega
            have h1 : 2 * (kmax - 1) * D ≤ 2 * k * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hk_ge)
            have h2 : 2 * (kmax - 1) * D + 4 * D = 2 * (kmax + 1) * D := by
              have : (kmax - 1) + 2 = kmax + 1 := by omega
              calc 2 * (kmax - 1) * D + 4 * D = (2 * (kmax - 1) + 4) * D := (Nat.add_mul _ _ _).symm
                _ = 2 * ((kmax - 1) + 2) * D := by rw [show 2 * (kmax - 1) + 4 = 2 * ((kmax - 1) + 2) by omega]
                _ = 2 * (kmax + 1) * D := by rw [this]
            omega
          refine ⟨2 * k, hst_2k, h2kD_lt, ?_⟩
          have h1 : (B + 1) * (u - 2 * k * D) ≤ (B + 1) * (4 * D) :=
            Nat.mul_le_mul_left (B + 1) hgap
          have h2 : (B + 1) * (4 * D) = 4 * ((B + 1) * D) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 4, Nat.mul_assoc]
          omega
        · -- `h2 ∈ {B - 1, B}` avoiding `q ∣ h2`
          let h2 := if B % q = 0 then B - 1 else B
          have hh2_ge1 : 1 ≤ h2 := by simp only [h2]; split <;> omega
          have hh2_le_B : h2 ≤ B := by simp only [h2]; split <;> omega
          have hh2_modq : h2 % q ≠ 0 := by
            simp only [h2]
            split
            · next hq0 => exact mod_q_ne_zero_pred hq3 (by omega) hq0
            · next hq0 => exact hq0
          have hst_h2 : IsStabilizer u h2 := hst_of_leB h2 hh2_ge1 hh2_le_B hh2_modq
          have hh2D_lt : h2 * D < u := by
            have : h2 * D ≤ B * D := Nat.mul_le_mul_right D hh2_le_B
            omega
          have hgap : u - h2 * D ≤ 2 * D := by
            have hle : (B - 1) * D ≤ h2 * D :=
              Nat.mul_le_mul_right D (by simp only [h2]; split <;> omega)
            have h2' : (B - 1) * D + 2 * D = (B + 1) * D := by
              have : (B - 1) + 2 = B + 1 := by omega
              rw [← Nat.add_mul, this]
            omega
          refine ⟨h2, hst_h2, hh2D_lt, ?_⟩
          have h1 : (B + 1) * (u - h2 * D) ≤ (B + 1) * (2 * D) :=
            Nat.mul_le_mul_left (B + 1) hgap
          have h2' : (B + 1) * (2 * D) = 2 * ((B + 1) * D) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 2, Nat.mul_assoc]
          have h3 : 2 * ((B + 1) * D) ≤ 4 * (B * D) := by
            have : (B + 1) * D ≤ 2 * (B * D) := by
              have hmul : (B + 1) * D = B * D + D := by rw [Nat.add_mul, Nat.one_mul]
              have hle : D ≤ B * D := Nat.le_mul_of_pos_left D (by omega)
              omega
            omega
          omega
      rcases hexists_h2 with ⟨h2, hst_h2, hh2D_lt, hbound_h2⟩
      have hmod_h2 : (h2 * x') % u = u - h2 * D := by
        rcases hx'_mod_neg h2 hst_h2.1 (by omega) with h | h
        · exact h
        · omega
      let g := (h2 * ((2 ^ m % u) * h0 % u)) % u
      have hst_g : IsStabilizer u g :=
        isStabilizer_mul (by omega) hst_h2 (isStabilizer_mul (by omega) hst_2m hst_h0)
      have hga : (g * a) % u = (h2 * x') % u := by
        have hstepA : (((2 ^ m % u) * h0) % u * a) % u = (2 ^ m * ((h0 * a) % u)) % u := by
          calc (((2 ^ m % u) * h0) % u * a) % u
              = ((2 ^ m % u * h0) * a) % u := mmod_l_u _ _ _
            _ = ((2 ^ m % u) * (h0 * a)) % u := by rw [Nat.mul_assoc]
            _ = (2 ^ m * (h0 * a)) % u := mmod_l_u _ _ _
            _ = (2 ^ m * ((h0 * a) % u)) % u := (mmod_r_u _ _ _).symm
        calc (g * a) % u
            = ((h2 * (((2 ^ m % u) * h0) % u)) * a) % u := mmod_l_u _ _ _
          _ = (h2 * ((((2 ^ m % u) * h0) % u) * a)) % u := by rw [Nat.mul_assoc]
          _ = (h2 * (((((2 ^ m % u) * h0) % u) * a) % u)) % u := (mmod_r_u _ _ _).symm
          _ = (h2 * x') % u := by rw [hstepA]
      refine ⟨g, hst_g, ?_⟩
      rw [hga, hmod_h2]
      exact hbound_h2
    · -- `v1 ≥ 1` in NEGATIVE SIGN BRANCH
      have hv1_pos : 1 ≤ v1 := Nat.pos_of_ne_zero hv1_0
      have hc1_modq : c1 % q ≠ 0 := by
        rcases hv1_or with h0 | hc; exact absurd h0 hv1_0; exact hc
      have hMq : q ≤ M := pow_q_ge_q hq3 hv1_pos
      have hM_pos : 1 ≤ M := pow_q_pos hq3 v1
      by_cases hM_big : B + 1 ≤ 2 * M
      · -- Step 3b (-): Large `M` (`2 * M ≥ B + 1`)
        rcases mod_inv_pow_q hq hq3 hv1_pos hc1_modq with ⟨h1, hh1_pos, hh1_lt_M, hh1_modq, hh1c⟩
        have hst_h1 : IsStabilizer u h1 := hst_of_leB h1 hh1_pos (by omega) hh1_modq
        let g := (h1 * h0) % u
        have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_h1 hst_h0
        have hga : (g * a) % u = (h1 * x) % u := by
          change (((h1 * h0) % u) * a) % u = (h1 * ((h0 * a) % u)) % u
          rw [mmod_l_u, mmod_r_u, Nat.mul_assoc]
        have hh1d1_lt : h1 * d1 < u := by
          have h1' : h1 * d1 ≤ M * d1 := Nat.mul_le_mul_right d1 (by omega)
          have h2' : M * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 hM_le_B
          omega
        have hq_eq : h1 * c1 = (h1 * c1 / M) * M + 1 := by
          have h := Nat.div_add_mod (h1 * c1) M
          rw [hh1c, Nat.mul_comm M] at h; omega
        have hmul_eq : M * (h1 * x) = (h1 * c1 / M) * M * u + (u - h1 * d1) := by
          have h1' : h1 * (M * x + d1) = h1 * (c1 * u) := congrArg (h1 * ·) heq1
          have hL : h1 * (M * x + d1) = M * (h1 * x) + h1 * d1 := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm h1 M, Nat.mul_assoc]
          have hR : h1 * (c1 * u) = (h1 * c1) * u := (Nat.mul_assoc _ _ _).symm
          rw [hL, hR, hq_eq, Nat.add_mul, Nat.one_mul] at h1'
          omega
        have hM_dvd : M ∣ (u - h1 * d1) := by
          have h1' : M ∣ M * (h1 * x) := Nat.dvd_mul_right M _
          have h2' : M ∣ (h1 * c1 / M) * M * u := by
            rw [Nat.mul_comm (h1 * c1 / M) M, Nat.mul_assoc]
            exact Nat.dvd_mul_right M _
          have hsub : M * (h1 * x) - (h1 * c1 / M) * M * u = u - h1 * d1 := by omega
          exact hsub ▸ Nat.dvd_sub h1' h2'
        rcases hM_dvd with ⟨y, hy⟩
        have hh1x_eq : h1 * x = (h1 * c1 / M) * u + y := by
          have hL : M * (h1 * x) = M * ((h1 * c1 / M) * u + y) := by
            rw [Nat.mul_add, ← hy, hmul_eq]
            have : M * ((h1 * c1 / M) * u) = (h1 * c1 / M) * M * u := by
              rw [← Nat.mul_assoc, Nat.mul_comm M (h1 * c1 / M)]
            rw [this]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hL
        have hy_lt : y < u := by
          have hMy_lt_u : M * y < u := by
            have hpos : 1 ≤ h1 * d1 := Nat.mul_pos hh1_pos hd1_pos
            rw [← hy]; omega
          have hu_le : u ≤ M * u := Nat.le_mul_of_pos_left u hM_pos
          exact Nat.lt_of_mul_lt_mul_left (by omega : M * y < M * u)
        have hmod_y : (h1 * x) % u = y := by
          rw [hh1x_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
        refine ⟨g, hst_g, ?_⟩
        rw [hga, hmod_y]
        have h1' : (B + 1) * y ≤ (2 * M) * y := Nat.mul_le_mul_right y hM_big
        have h2' : (2 * M) * y = 2 * (M * y) := Nat.mul_assoc 2 M y
        rw [← hy] at h2'
        omega
      · -- Step 4 (-): Small `M` (`2 * M ≤ B`), `v1 ≥ 1` — single closed form `h2 = 2 * k`
        have h2M_le_B : 2 * M ≤ B := by omega
        rcases dyadic_stretch_u (u := u) (B := B) (by omega) (u - B * d1) d1 rfl hd1_pos hBd1 with
          ⟨m, hBD_lt', hu_le_2BD'⟩
        let D := 2 ^ m * d1
        have hBD_lt : B * D < u := hBD_lt'
        have hu_le_2BD : u ≤ 2 * B * D := hu_le_2BD'
        have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
        let x' := (2 ^ m * x) % u
        have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_u (by omega) hst2 m
        have hMx'_eq : ∃ c', M * x' + D = c' * u ∧ c' % q ≠ 0 := by
          have hdiv_2mx := Nat.div_add_mod (2 ^ m * x) u
          have h1 : M * (2 ^ m * x) + D = (2 ^ m * c1) * u := by
            have := congrArg (2 ^ m * ·) heq1
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc,
                ← Nat.mul_assoc (2 ^ m) c1 u] at this
            exact this
          have h2 : M * (2 ^ m * x) = (M * (2 ^ m * x / u)) * u + M * x' := by
            calc M * (2 ^ m * x) = M * (u * (2 ^ m * x / u) + x') := by rw [hdiv_2mx]
              _ = M * (u * (2 ^ m * x / u)) + M * x' := Nat.mul_add _ _ _
              _ = (M * (2 ^ m * x / u)) * u + M * x' := by
                rw [← Nat.mul_assoc, Nat.mul_comm M u, Nat.mul_assoc, Nat.mul_comm u]
          have hle_c : M * (2 ^ m * x / u) ≤ 2 ^ m * c1 := by
            by_cases hgt : 2 ^ m * c1 < M * (2 ^ m * x / u)
            · have : (2 ^ m * c1) * u < (M * (2 ^ m * x / u)) * u :=
                Nat.mul_lt_mul_of_pos_right hgt (by omega)
              omega
            · omega
          let c' := 2 ^ m * c1 - M * (2 ^ m * x / u)
          have hc'_eq : M * x' + D = c' * u := by
            have hadd : c' * u + (M * (2 ^ m * x / u)) * u = (2 ^ m * c1) * u := by
              rw [← Nat.add_mul, show c' + M * (2 ^ m * x / u) = 2 ^ m * c1 by omega]
            omega
          have hc'_modq : c' % q ≠ 0 := by
            have hprod_modq : (2 ^ m * c1) % q ≠ 0 :=
              mul_mod_q_ne_zero hq (pow_two_mod_q_ne_zero hq hq3 m) hc1_modq
            have hqM : q ∣ M := q_dvd_pow_q hv1_pos
            have hqdvd_term : q ∣ M * (2 ^ m * x / u) := dvd_mul_left_u hqM _
            intro hc0
            have hqc' : q ∣ c' := Nat.dvd_of_mod_eq_zero hc0
            have hsum_eq : c' + M * (2 ^ m * x / u) = 2 ^ m * c1 := by omega
            have hq_prod : q ∣ 2 ^ m * c1 := hsum_eq ▸ Nat.dvd_add hqc' hqdvd_term
            exact hprod_modq (Nat.mod_eq_zero_of_dvd hq_prod)
          exact ⟨c', hc'_eq, hc'_modq⟩
        rcases hMx'_eq with ⟨c', hMx'_eq, hc'_modq⟩
        have h2c_modq : (2 * c') % q ≠ 0 := mul_mod_q_ne_zero hq h2_mod_q hc'_modq
        rcases mod_inv_pow_q hq hq3 hv1_pos h2c_modq with ⟨target, _, htarget_ltM, htarget_modq, htarget_inv⟩
        let kmax := (u - 1) / (2 * D)
        let diff := (kmax % M + M - target) % M
        let k := kmax - diff
        have hkmax_lo : 2 * kmax * D < u := by
          have h1 : (2 * D) * kmax + (u - 1) % (2 * D) = u - 1 := Nat.div_add_mod (u - 1) (2 * D)
          have h3 : 2 * kmax * D = (2 * D) * kmax := mul_reassoc_mid_u 2 kmax D
          omega
        have hkmax_hi : u ≤ 2 * (kmax + 1) * D := by
          have h1 : (2 * D) * kmax + (u - 1) % (2 * D) = u - 1 := Nat.div_add_mod (u - 1) (2 * D)
          have h2 : (u - 1) % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
          have h3 : 2 * (kmax + 1) * D = (2 * D) * kmax + 2 * D := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, mul_reassoc_mid_u 2 kmax D]
          omega
        have hkmax_ge_M : M ≤ kmax := by
          by_cases hlt : kmax < M
          · have h1 : 2 * (kmax + 1) * D ≤ 2 * M * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
            have h2 : 2 * M * D ≤ B * D := Nat.mul_le_mul_right D h2M_le_B
            omega
          · omega
        have hkmax_le_B : kmax ≤ B := by
          by_cases hgt : B < kmax
          · have h1 : 2 * B * D ≤ 2 * kmax * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
            omega
          · omega
        have hdiff_lt : diff < M := Nat.mod_lt _ (by omega)
        have hk_ge1 : 1 ≤ k := by omega
        have hk_le_B : k ≤ B := by omega
        have hk_modM : k % M = target := by
          have hdiv : M * (kmax / M) + kmax % M = kmax := Nat.div_add_mod kmax M
          have hlt : kmax % M < M := Nat.mod_lt _ (by omega)
          by_cases hge : target ≤ kmax % M
          · have hdiff_eq : diff = kmax % M - target := by
              have h1 : kmax % M + M - target = (kmax % M - target) + 1 * M := by omega
              show (kmax % M + M - target) % M = kmax % M - target
              rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hk_eq : k = target + (kmax / M) * M := by
              rw [Nat.mul_comm (kmax / M) M]; omega
            rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_ltM]
          · have hdiff_eq : diff = kmax % M + M - target :=
              Nat.mod_eq_of_lt (by omega)
            have hq_pos : 1 ≤ kmax / M := by
              by_cases h0 : kmax / M = 0
              · rw [h0] at hdiv; simp at hdiv; omega
              · exact Nat.pos_of_ne_zero h0
            have hk_eq : k = target + (kmax / M - 1) * M := by
              have hsub : (kmax / M - 1) * M + M = M * (kmax / M) := by
                have : (kmax / M - 1) + 1 = kmax / M := by omega
                calc (kmax / M - 1) * M + M = (kmax / M - 1) * M + 1 * M := by rw [Nat.one_mul]
                  _ = ((kmax / M - 1) + 1) * M := (Nat.add_mul _ _ _).symm
                  _ = (kmax / M) * M := by rw [this]
                  _ = M * (kmax / M) := Nat.mul_comm _ _
              omega
            rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_ltM]
        have h2kc : (2 * k * c') % M = 1 := by
          calc (2 * k * c') % M = (k * (2 * c')) % M := by
                rw [Nat.mul_comm 2 k, Nat.mul_assoc]
            _ = (k % M * (2 * c')) % M := (mmod_l_u _ _ _).symm
            _ = (target * (2 * c')) % M := by rw [hk_modM]
            _ = 1 := htarget_inv
        have hk_modq : k % q ≠ 0 := by
          intro hkq
          have hqd : q ∣ k := Nat.dvd_of_mod_eq_zero hkq
          have hqM : q ∣ M := q_dvd_pow_q hv1_pos
          have hqt : q ∣ target := by
            have hdiv := Nat.div_add_mod k M
            rw [hk_modM] at hdiv
            have hsub : k - M * (k / M) = target := by omega
            exact hsub ▸ Nat.dvd_sub hqd (dvd_mul_left_u hqM _)
          exact htarget_modq (Nat.mod_eq_zero_of_dvd hqt)
        have hst_k : IsStabilizer u k := hst_of_leB k hk_ge1 hk_le_B hk_modq
        have hst_2k : IsStabilizer u ((2 * k) % u) := isStabilizer_mul (by omega) hst2 hst_k
        let h2 := 2 * k
        have hh2D_lt : h2 * D < u := by
          have : h2 * D ≤ 2 * kmax * D :=
            Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega : k ≤ kmax))
          omega
        have hgap : u - h2 * D ≤ 2 * M * D := by
          have hk_ge : kmax + 1 ≤ k + M := by omega
          have h1 : 2 * (kmax + 1) * D ≤ 2 * (k + M) * D :=
            Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hk_ge)
          have h2' : 2 * (k + M) * D = h2 * D + 2 * M * D := by
            show 2 * (k + M) * D = 2 * k * D + 2 * M * D
            rw [Nat.mul_add, Nat.add_mul]
          omega
        let g1 := ((2 ^ m % u) * h0) % u
        have hst_g1 : IsStabilizer u g1 := isStabilizer_mul (by omega) hst_2m hst_h0
        let g := ((h2 % u) * g1) % u
        have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_2k hst_g1
        have hga : (g * a) % u = (h2 * x') % u := by
          have hstepA : (((2 ^ m % u) * h0) % u * a) % u = (2 ^ m * ((h0 * a) % u)) % u := by
            calc (((2 ^ m % u) * h0) % u * a) % u
                = ((2 ^ m % u * h0) * a) % u := mmod_l_u _ _ _
              _ = ((2 ^ m % u) * (h0 * a)) % u := by rw [Nat.mul_assoc]
              _ = (2 ^ m * (h0 * a)) % u := mmod_l_u _ _ _
              _ = (2 ^ m * ((h0 * a) % u)) % u := (mmod_r_u _ _ _).symm
          calc (g * a) % u
              = ((h2 % u * g1) * a) % u := mmod_l_u _ _ _
            _ = ((h2 % u) * (g1 * a)) % u := by rw [Nat.mul_assoc]
            _ = ((h2 % u) * ((g1 * a) % u)) % u := (mmod_r_u _ _ _).symm
            _ = ((h2 % u) * ((2 ^ m * ((h0 * a) % u)) % u)) % u := by rw [hstepA]
            _ = (h2 * x') % u := mmod_l_u _ _ _
        have hq_eq : h2 * c' = (h2 * c' / M) * M + 1 := by
          have h := Nat.div_add_mod (h2 * c') M
          rw [h2kc, Nat.mul_comm M] at h; omega
        have hmul_eq : M * (h2 * x') = (h2 * c' / M) * M * u + (u - h2 * D) := by
          have h1' : h2 * (M * x' + D) = h2 * (c' * u) := congrArg (h2 * ·) hMx'_eq
          have hL : h2 * (M * x' + D) = M * (h2 * x') + h2 * D := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm h2 M, Nat.mul_assoc]
          have hR : h2 * (c' * u) = (h2 * c') * u := (Nat.mul_assoc _ _ _).symm
          rw [hL, hR, hq_eq, Nat.add_mul, Nat.one_mul] at h1'
          omega
        have hM_dvd : M ∣ (u - h2 * D) := by
          have h1' : M ∣ M * (h2 * x') := Nat.dvd_mul_right M _
          have h2' : M ∣ (h2 * c' / M) * M * u := by
            rw [Nat.mul_comm (h2 * c' / M) M, Nat.mul_assoc]
            exact Nat.dvd_mul_right M _
          have hsub : M * (h2 * x') - (h2 * c' / M) * M * u = u - h2 * D := by omega
          exact hsub ▸ Nat.dvd_sub h1' h2'
        rcases hM_dvd with ⟨y, hy⟩
        have hh2x'_eq : h2 * x' = (h2 * c' / M) * u + y := by
          have hL : M * (h2 * x') = M * ((h2 * c' / M) * u + y) := by
            rw [Nat.mul_add, ← hy, hmul_eq]
            have : M * ((h2 * c' / M) * u) = (h2 * c' / M) * M * u := by
              rw [← Nat.mul_assoc, Nat.mul_comm M (h2 * c' / M)]
            rw [this]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hL
        have hy_lt : y < u := by
          have hMy_lt_u : M * y < u := by
            have hpos : 1 ≤ h2 * D := Nat.mul_pos (by omega : 1 ≤ h2) hD_pos
            rw [← hy]; omega
          have hu_le : u ≤ M * u := Nat.le_mul_of_pos_left u hM_pos
          exact Nat.lt_of_mul_lt_mul_left (by omega : M * y < M * u)
        have hmod_y : (h2 * x') % u = y := by
          rw [hh2x'_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
        refine ⟨g, hst_g, ?_⟩
        rw [hga, hmod_y]
        have h1' : M * ((B + 1) * y) ≤ M * (4 * u) := by
          have hL : M * ((B + 1) * y) = (B + 1) * (M * y) := by
            rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
          have h2' : (B + 1) * (2 * M * D) = 2 * M * ((B + 1) * D) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) (2 * M), Nat.mul_assoc]
          have h3' : (B + 1) * D ≤ 2 * (B * D) := by
            have hmul : (B + 1) * D = B * D + D := by rw [Nat.add_mul, Nat.one_mul]
            have hle : D ≤ B * D := Nat.le_mul_of_pos_left D (by omega)
            omega
          have h4' : 2 * M * (2 * (B * D)) = 4 * M * (B * D) := by
            calc 2 * M * (2 * (B * D)) = (2 * M * 2) * (B * D) := (Nat.mul_assoc _ _ _).symm
              _ = (4 * M) * (B * D) := by rw [show 2 * M * 2 = 4 * M by omega]
          have h5' : 4 * M * (B * D) ≤ M * (4 * u) := by
            have hR : M * (4 * u) = 4 * M * u := by
              rw [← Nat.mul_assoc, Nat.mul_comm M 4, Nat.mul_assoc]
            rw [hR]
            exact Nat.mul_le_mul_left (4 * M) (by omega)
          have h6' : (B + 1) * (M * y) ≤ (B + 1) * (2 * M * D) := by
            rw [← hy]; exact Nat.mul_le_mul_left (B + 1) hgap
          have h7' : 2 * M * ((B + 1) * D) ≤ 2 * M * (2 * (B * D)) :=
            Nat.mul_le_mul_left (2 * M) h3'
          omega
        exact Nat.le_of_mul_le_mul_left h1' (by omega : 0 < M)

/-! ### Part 3: Full Cascade Bootstrap & Universal Reduction Theorems -/

/-- **Theorem 100 (Universal Stabilizer Cascade Bootstrap)**:
For ANY odd `u ≥ 15`, ANY odd prime `q ≥ 3`, and ANY `B₀ ≥ 4`, `R < u`:
if every `1 ≤ h ≤ B₀` coprime to `u` lies in `IsStabilizer u`, every `1 ≤ s ≤ R` coprime to `u`
lies in `InCleanClosure u`, and every `1 ≤ h ≤ R` with `q ∤ h` is coprime to `u`, then
**every** unit `1 ≤ s ≤ R` lies in `IsStabilizer u`. -/
theorem stabilizer_cascade_to_bound_general {u q B0 R : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq : IsPrime q) (hq3 : 3 ≤ q)
    (hB0_4 : 4 ≤ B0) (_hB0_R : B0 ≤ R) (hRu : R < u)
    (hbase : ∀ h, 1 ≤ h → h ≤ B0 → Nat.gcd h u = 1 → IsStabilizer u h)
    (hclean : ∀ s, 1 ≤ s → s ≤ R → Nat.gcd s u = 1 → InCleanClosure u s)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ R → h % q ≠ 0 → Nat.gcd h u = 1) :
    ∀ B, B ≤ R → ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s := by
  intro B
  induction B with
  | zero =>
    intro _ s hs1 hs0 _
    omega
  | succ B ih =>
    intro hBR s hs1 hs_le hcop_s
    by_cases hB_lt : B < B0
    · exact hbase s hs1 (by omega) hcop_s
    · have hB_ge : B0 ≤ B := by omega
      have hB4 : 4 ≤ B := by omega
      have hBu : B < u := by omega
      have hstab_B : ∀ h, 1 ≤ h → h ≤ B → Nat.gcd h u = 1 → IsStabilizer u h :=
        ih (by omega)
      by_cases hs_le_B : s ≤ B
      · exact hstab_B s hs1 hs_le_B hcop_s
      · have hs_eq : s = B + 1 := by omega
        subst hs_eq
        refine isStabilizer_of_coset_bound (by omega) (hclean (B + 1) hs1 hBR hcop_s)
          hs1 (by omega) hcop_s ?_
        intro a _ ha1 hau
        exact stabilizer_cascade_step_general hu_odd hu15 hq hq3 hB4 hBu
          (fun h h1 hle hqn => hcop_lt h h1 (by omega) hqn)
          hstab_B ha1 hau (inCleanClosure_gcd_eq_one_u (by omega) ‹InCleanClosure u a›)

/-- **Theorem 101 (Universal Odd-`u` Cascade–Sieve Reduction)**:
For ANY odd `u ≥ 15` and ANY odd prime `q ≥ 3`:
if `¬ FullCleanClosure u` has least missing prime `r` satisfying:
1. `9 ≤ r`,
2. every `1 ≤ h < r` with `q ∤ h` is coprime to `u` (i.e. `q` is the only possible prime factor
   of `u` strictly below `r`), and
3. `4 * u < r * r` (`r > 2√u`),
then `False`! (Equivalently, `r ≤ 2√u` or another prime factor of `u` lies below `r`.) -/
theorem inCleanClosure_full_of_cascade_and_r_bound {u q : Nat}
    (hu_odd : u % 2 = 1) (hu15 : 15 ≤ u)
    (hq : IsPrime q) (hq3 : 3 ≤ q)
    (hfull : ∀ r, IsPrime r → r < u → Nat.gcd r u = 1 → ¬ InCleanClosure u r →
      (∀ s, 1 ≤ s → s < r → Nat.gcd s u = 1 → InCleanClosure u s) →
      9 ≤ r ∧ (∀ h, 1 ≤ h → h < r → h % q ≠ 0 → Nat.gcd h u = 1) ∧ 4 * u < r * r) :
    ∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a := by
  by_cases hall : ∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a
  · exact hall
  · exfalso
    have hex_miss : ∃ r, 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ ¬ InCleanClosure u r ∧
        (∀ s, 1 ≤ s → s < r → Nat.gcd s u = 1 → InCleanClosure u s) := by
      have hex : ∃ a, 1 ≤ a ∧ a < u ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a := by
        by_cases hnone : ∀ a, ¬ (1 ≤ a ∧ a < u ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a)
        · exact absurd (fun a ha1 hau hcop => by
            by_cases hin : InCleanClosure u a
            · exact hin
            · exact absurd ⟨ha1, hau, hcop, hin⟩ (hnone a)) hall
        · rcases Classical.not_forall.mp hnone with ⟨a, ha⟩
          exact ⟨a, Classical.not_not.mp ha⟩
      rcases hex with ⟨a0, ha0⟩
      induction a0 using Nat.strongRecOn with
      | ind n ih =>
        by_cases hmin : ∀ s, 1 ≤ s → s < n → Nat.gcd s u = 1 → InCleanClosure u s
        · exact ⟨n, ha0.1, ha0.2.1, ha0.2.2.1, ha0.2.2.2, hmin⟩
        · have hnot : ∃ s, s < n ∧ 1 ≤ s ∧ s < u ∧ Nat.gcd s u = 1 ∧ ¬ InCleanClosure u s := by
            by_cases hno : ∀ s, ¬ (s < n ∧ 1 ≤ s ∧ s < u ∧ Nat.gcd s u = 1 ∧ ¬ InCleanClosure u s)
            · exfalso; apply hmin; intro s hs1 hsn hcop_s
              by_cases hin : InCleanClosure u s
              · exact hin
              · exact absurd ⟨hsn, hs1, by omega, hcop_s, hin⟩ (hno s)
            · rcases Classical.not_forall.mp hno with ⟨s, hs⟩
              exact ⟨s, Classical.not_not.mp hs⟩
          rcases hnot with ⟨s, hsn, hs1, hsu, hcop_s, hs_not⟩
          exact ih s hsn ⟨hs1, hsu, hcop_s, hs_not⟩
    rcases hex_miss with ⟨r, hr1, hr_lt, hr_cop, hr_not, hr_min⟩
    have hr_prime : IsPrime r :=
      inCleanClosure_least_missing_is_prime (by omega) hr1 hr_lt hr_cop hr_not hr_min
    rcases hfull r hr_prime hr_lt hr_cop hr_not hr_min with ⟨hr9, hcop_lt, h4u_lt_rr⟩
    have hbase : ∀ h, 1 ≤ h → h ≤ 8 → Nat.gcd h u = 1 → IsStabilizer u h := by
      intro h hh1 hh8 hcop_h
      exact isStabilizer_of_le_eight (by omega) hu_odd
        (hr_min h hh1 (by omega) hcop_h) hh1 (by omega) hh8 hcop_h
    have hstab_r1 : ∀ s, 1 ≤ s → s ≤ r - 1 → Nat.gcd s u = 1 → IsStabilizer u s :=
      stabilizer_cascade_to_bound_general hu_odd hu15 hq hq3 (by omega) (by omega) (by omega)
        hbase (fun s hs1 hs_le hcop_s => hr_min s hs1 (by omega) hcop_s)
        (fun h hh1 hh_le hqn => hcop_lt h hh1 (by omega) hqn)
        (r - 1) (Nat.le_refl _)
    have hB4 : 4 ≤ r - 1 := by omega
    have hBu : r - 1 < u := by omega
    rcases stabilizer_cascade_step_general hu_odd hu15 hq hq3 hB4 hBu
        (fun h hh1 hh_le hqn => hcop_lt h hh1 (by omega) hqn)
        hstab_r1 (by omega) hr_lt hr_cop with ⟨g, hst_g, hbound⟩
    let y := (g * r) % u
    have hy_le : r * y ≤ 4 * u := by
      have : (r - 1 + 1) * y ≤ 4 * u := hbound
      have heq : r - 1 + 1 = r := by omega
      rw [heq] at this
      exact this
    have hy_ne0 : y ≠ 0 := coprime_mul_mod_ne_zero_u (by omega) hst_g.2.2.1 (by omega) hr_lt
    have hy_ge1 : 1 ≤ y := Nat.pos_of_ne_zero hy_ne0
    have hy_cop : Nat.gcd y u = 1 :=
      gcd_mod_eq_one_u (gcd_mul_eq_one (by omega) hst_g.2.2.1 hr_cop)
    have hy_lt_r : y < r := by
      by_cases hge : r ≤ y
      · have h1 : r * r ≤ r * y := Nat.mul_le_mul_left r hge
        omega
      · omega
    have hy_clean : InCleanClosure u y := hr_min y hy_ge1 hy_lt_r hy_cop
    rcases isStabilizer_inv (by omega) hst_g with ⟨ginv, hg_inv, hinv_mod⟩
    have hr_clean : InCleanClosure u r := by
      have hy_lt_u : y < u := by omega
      have hne0 : (ginv * y) % u ≠ 0 :=
        coprime_mul_mod_ne_zero_u (by omega) hg_inv.2.2.1 hy_ge1 hy_lt_u
      have h1 : InCleanClosure u ((ginv * y) % u) :=
        hg_inv.2.2.2 y hy_clean hy_ge1 hy_lt_u hne0
      have h2 : (ginv * y) % u = r := by
        change (ginv * ((g * r) % u)) % u = r
        rw [mmod_r_u, ← Nat.mul_assoc, ← mmod_l_u, hinv_mod, Nat.one_mul, Nat.mod_eq_of_lt hr_lt]
      rw [h2] at h1
      exact h1
    exact hr_not hr_clean

/-! ### Part 4: General Semiprime Instantiation (`u = q * p`, `3 ≤ q < p`) -/

private theorem gcd_semiprime_of_lt {q p h : Nat} (hq : IsPrime q) (hp : IsPrime p)
    (hh1 : 1 ≤ h) (hhp : h < p) (hhq : h % q ≠ 0) :
    Nat.gcd h (q * p) = 1 := by
  have hcq : Nat.gcd h q = 1 := gcd_prime_of_mod_ne_zero hq hhq
  have hcp : Nat.gcd h p = 1 := by
    apply gcd_prime_eq_one_of_not_dvd hp
    intro hdvd
    have hle := Nat.le_of_dvd hh1 hdvd
    omega
  rw [Nat.gcd_comm]
  exact gcd_mul_eq_one hh1 (by rw [Nat.gcd_comm]; exact hcq) (by rw [Nat.gcd_comm]; exact hcp)

/-- **Theorem 102 (Universal Semiprime Sieve-to-Closure Reduction)**:
For ANY odd primes `3 ≤ q < p`: if any putative least missing prime `r` of `InCleanClosure (q * p)`
satisfies `9 ≤ r ≤ p` and `4 * (q * p) < r * r` (`r > 2√(qp)`), then
`InCleanClosure (q * p) = (ℤ / qpℤ)ˣ`. -/
theorem inCleanClosure_full_of_semiprime_of_r_bound {q p : Nat}
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (hqp : q < p)
    (h_sieve : ∀ r, IsPrime r → r < q * p → Nat.gcd r (q * p) = 1 → ¬ InCleanClosure (q * p) r →
      (∀ s, 1 ≤ s → s < r → Nat.gcd s (q * p) = 1 → InCleanClosure (q * p) s) →
      9 ≤ r ∧ r ≤ p ∧ 4 * (q * p) < r * r) :
    ∀ a, 1 ≤ a → a < q * p → Nat.gcd a (q * p) = 1 → InCleanClosure (q * p) a := by
  have hq_odd : q % 2 = 1 := by
    by_cases h2 : q % 2 = 0
    · have hd2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero h2
      have := hq.2 2 hd2
      omega
    · omega
  have hp_odd : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · have hd2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
      have := hp.2 2 hd2
      omega
    · omega
  have hu_odd : (q * p) % 2 = 1 := by
    rw [Nat.mul_mod, hq_odd, hp_odd]
  have hu15 : 15 ≤ q * p := by
    have hp5 : 5 ≤ p := by omega
    have h1 : 3 * 5 ≤ q * 5 := Nat.mul_le_mul_right 5 hq3
    have h2 : q * 5 ≤ q * p := Nat.mul_le_mul_left q hp5
    omega
  refine inCleanClosure_full_of_cascade_and_r_bound hu_odd hu15 hq hq3 ?_
  intro r hr_prime hr_lt hr_cop hr_not hr_min
  rcases h_sieve r hr_prime hr_lt hr_cop hr_not hr_min with ⟨hr9, hr_le_p, h4u⟩
  refine ⟨hr9, ?_, h4u⟩
  intro h hh1 hh_lt_r hhq
  exact gcd_semiprime_of_lt hq hp hh1 (by omega) hhq

/-- **Theorem 103 (Universal Semiprime Half-Period Divisibility Reduction)**:
For ANY odd primes `3 ≤ q < p`, under the same sieve bound `9 ≤ r ≤ p` and `4 * (q * p) < r^2`,
the full MO #516491 Divisibility Property holds at half-period `q' / 2 = q * p`. -/
theorem divisibility_of_semiprime_of_r_bound (n q' q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q')
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (hqp : q < p) (hq_half : q' / 2 = q * p)
    (h_sieve : ∀ r, IsPrime r → r < q * p → Nat.gcd r (q * p) = 1 → ¬ InCleanClosure (q * p) r →
      (∀ s, 1 ≤ s → s < r → Nat.gcd s (q * p) = 1 → InCleanClosure (q * p) s) →
      9 ≤ r ∧ r ≤ p ∧ 4 * (q * p) < r * r) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q' → r ∣ q' :=
  divisibility_of_full_clean_closure n q' hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_semiprime_of_r_bound hq hq3 hp hqp h_sieve a ha1 hau hcop)

end OeisA380328
