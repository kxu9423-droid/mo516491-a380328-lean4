import OeisA380328.HundredFiveConditional

/-!
# HundredFiveStep.lean — Unconditional Cascade Steps & Single-Hypothesis Master Theorems for `u = 105 * p`

This module proves unconditionally:
1. `hasFourUStep105_unconditional`: `HasFourUStep105 p 130` for EVERY prime `p ≥ 131`.
2. `has18_5Step105_unconditional`: `Has18_5Step105 p 378` for EVERY prime `p ≥ 379`.
3. `inCleanClosure_contradict_of_multishift_105_18_5`: the upgraded `5 * r^2 ≤ 18 * (105 * p)`
   multi-shift pigeonhole contradiction for EVERY prime `355 ≤ r < p` (`gcd(r, 105) = 1`).
4. **Single-Hypothesis Master Theorems** (`inCleanClosure_full_of_105p_of_cold_start` and
   `divisibility_of_105p_of_cold_start`): for EVERY prime `p > 420`, full clean closure and the
   MathOverflow #516491 Divisibility Property for `u = 105 * p` follow unconditionally from the
   SINGLE finite cold-start base `HasColdStart105 p 130`.
-/

namespace OeisA380328

/-! ## Section 1: Elementary Helpers, `exists_cop105_dyadic_lift_9`, and Zone 0 (`3 * B * d < u`) -/

private def cop105s (n : Nat) : Bool :=
  (n % 3 != 0) && (n % 5 != 0) && (n % 7 != 0)

private theorem cop105s_iff (n : Nat) : cop105s n = true ↔ Nat.gcd n 105 = 1 := by
  unfold cop105s
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨h3, h5⟩, h7⟩
    have hcop3 : Nat.gcd n 3 = 1 := by
      have h : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases h with h | h <;> (rw [Nat.gcd_comm, Nat.gcd_rec, h]; decide)
    have hcop5 : Nat.gcd n 5 = 1 := by
      have h : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases h with h | h | h | h <;> (rw [Nat.gcd_comm, Nat.gcd_rec, h]; decide)
    have hcop7 : Nat.gcd n 7 = 1 := by
      have h : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
      rcases h with h | h | h | h | h | h <;> (rw [Nat.gcd_comm, Nat.gcd_rec, h]; decide)
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hcop3 hcop5) hcop7
  · intro h105
    have hnot : ∀ q, q ∣ 105 → 2 ≤ q → n % q ≠ 0 := by
      intro q hq hq2 h0
      have hd : q ∣ Nat.gcd n 105 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) hq
      rw [h105] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    exact ⟨⟨hnot 3 ⟨35, rfl⟩ (by omega), hnot 5 ⟨21, rfl⟩ (by omega)⟩, hnot 7 ⟨15, rfl⟩ (by omega)⟩

private theorem cop105s_mod (n : Nat) : cop105s (n % 105) = cop105s n := by
  unfold cop105s
  have h3 : n % 105 % 3 = n % 3 := Nat.mod_mod_of_dvd n ⟨35, rfl⟩
  have h5 : n % 105 % 5 = n % 5 := Nat.mod_mod_of_dvd n ⟨21, rfl⟩
  have h7 : n % 105 % 7 = n % 7 := Nat.mod_mod_of_dvd n ⟨15, rfl⟩
  rw [h3, h5, h7]

private theorem gcd_mod_eq_one_iff {a m : Nat} :
    Nat.gcd (a % m) m = 1 ↔ Nat.gcd a m = 1 := by
  have h : Nat.gcd m a = Nat.gcd (a % m) m := Nat.gcd_rec m a
  rw [Nat.gcd_comm a m, h]

private theorem mod_eq_of_add_mod_eq {a b c m : Nat} (hm : 1 ≤ m)
    (h : (a + c) % m = (b + c) % m) : a % m = b % m := by
  rw [Nat.add_mod a c, Nat.add_mod b c] at h
  have ha : a % m < m := Nat.mod_lt a (by omega)
  have hb : b % m < m := Nat.mod_lt b (by omega)
  have hc : c % m < m := Nat.mod_lt c (by omega)
  have hsub : ∀ x, x < 2 * m → m ≤ x → x % m = x - m := by
    intro x hx1 hx2
    rw [Nat.mod_eq_sub_mod hx2, Nat.mod_eq_of_lt (by omega)]
  by_cases h1 : a % m + c % m < m <;> by_cases h2 : b % m + c % m < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · have h2' := hsub (b % m + c % m) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt h1, h2'] at h; omega
  · have h1' := hsub (a % m + c % m) (by omega) (by omega)
    rw [h1', Nat.mod_eq_of_lt h2] at h; omega
  · have h1' := hsub (a % m + c % m) (by omega) (by omega)
    have h2' := hsub (b % m + c % m) (by omega) (by omega)
    rw [h1', h2'] at h; omega

private theorem odd_of_prime_ge3_105s {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases h0 : p % 2 = 0
  · exfalso; rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  · omega

private theorem hundredFive_mul_prime_odd_s {p : Nat} (hp : IsPrime p) (hp11 : 11 ≤ p) :
    (105 * p) % 2 = 1 := by
  have hpo := odd_of_prime_ge3_105s hp (by omega)
  rw [Nat.mul_mod, hpo]

private theorem coprime_105p_of_lt_p_105s {p x : Nat} (hp : IsPrime p)
    (hx1 : 1 ≤ x) (hxp : x < p) (hx105 : Nat.gcd x 105 = 1) :
    Nat.gcd x (105 * p) = 1 := by
  have hxp_cop : Nat.gcd x p = 1 := by
    rcases hp.2 (Nat.gcd x p) (Nat.gcd_dvd_right x p) with h1 | h2
    · exact h1
    · exfalso; have := Nat.le_of_dvd (by omega) (h2 ▸ Nat.gcd_dvd_left x p); omega
  rw [Nat.gcd_comm]
  exact Nat.Coprime.mul_left (Nat.coprime_comm.mp hx105) (Nat.coprime_comm.mp hxp_cop)

private theorem mmod_l_105s (a b u : Nat) : ((a % u) * b) % u = (a * b) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mmod_r_105s (a b u : Nat) : (a * (b % u)) % u = (a * b) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem isStabilizer_pow_two_105s {u : Nat} (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1) :
    ∀ e, IsStabilizer u ((2 ^ e) % u) := by
  intro e
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, Nat.gcd_one_left u, fun a ha _ hau _ => ?_⟩
    rw [Nat.one_mul, Nat.mod_eq_of_lt hau]; exact ha
  | succ k ih =>
    have hmul := isStabilizer_mul (by omega) ih (isStabilizer_two hu3 hu_odd)
    have heq : (((2 ^ k) % u) * 2) % u = (2 ^ (k + 1)) % u := by rw [mmod_l_105s, Nat.pow_succ]
    rwa [heq] at hmul

private theorem isStabilizer_of_div_pow_two_105s {p B K e : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hBp : B < p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hK_pos : 1 ≤ K) (h2e : 2 ^ e ∣ K) (hs_le : K / 2 ^ e ≤ B) (hK_cop : Nat.gcd K 105 = 1) :
    IsStabilizer (105 * p) (K % (105 * p)) := by
  let u := 105 * p
  have hu3 : 3 ≤ u := by omega
  have hu_odd : u % 2 = 1 := hundredFive_mul_prime_odd_s hp hp11
  let s := K / 2 ^ e
  have hKe : 2 ^ e * s = K := Nat.mul_div_cancel' h2e
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hKe; omega
  have hs_cop105 : Nat.gcd s 105 = 1 := by
    have hd : Nat.gcd s 105 ∣ Nat.gcd K 105 :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left s 105) ⟨2 ^ e, by rw [Nat.mul_comm, hKe]⟩)
        (Nat.gcd_dvd_right s 105)
    rw [hK_cop] at hd
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hd)
      (Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
  have hst_s : IsStabilizer u s :=
    hstab s hs_pos hs_le (coprime_105p_of_lt_p_105s hp hs_pos (by omega) hs_cop105)
  have hst_2e : IsStabilizer u ((2 ^ e) % u) := isStabilizer_pow_two_105s hu3 hu_odd e
  have hmul := isStabilizer_mul (by omega) hst_2e hst_s
  have heq : (((2 ^ e) % u) * s) % u = K % u := by rw [mmod_l_105s, hKe]
  rwa [heq] at hmul

private theorem exists_mod_inv_coprime_105s {d w : Nat} (hw : 2 ≤ w) (hcop : Nat.gcd d w = 1) :
    ∃ x, x < w ∧ (x * d) % w = 1 := by
  rcases exists_eq_of_lt_bound w (fun k => (d ^ k) % w) (fun k _ => Nat.mod_lt _ (by omega)) with
    ⟨i, j, hij, _, heq⟩
  let m := j - i
  have hm1 : 1 ≤ m := by omega
  have hcop_pow : ∀ k, Nat.gcd (d ^ k) w = 1 := by
    intro k; induction k with
    | zero => exact Nat.gcd_one_left w
    | succ t ih => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ih hcop
  have hpow_eq : (d ^ m) % w = 1 := by
    have h1 : (d ^ i * (d ^ m % w)) % w = (d ^ i * 1) % w := by
      rw [mmod_r_105s, ← Nat.pow_add, show i + m = j by omega, Nat.mul_one, heq]
    have hlt1 : (d ^ m) % w < w := Nat.mod_lt _ (by omega)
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
      have hwd : w ∣ d ^ m := Nat.dvd_of_mod_eq_zero (by omega)
      have hg : w ∣ Nat.gcd (d ^ m) w := Nat.dvd_gcd hwd (Nat.dvd_refl w)
      rw [hcop_pow m] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  refine ⟨(d ^ (m - 1)) % w, Nat.mod_lt _ (by omega), ?_⟩
  rw [mmod_l_105s, ← Nat.pow_succ, show (m - 1).succ = m by omega, hpow_eq]

private theorem exists_mod_inv_105s {w : Nat} (hw : Nat.gcd w 105 = 1) :
    ∃ winv, winv < 105 ∧ (w * winv) % 105 = 1 := by
  have hdec : (List.range 105).all (fun r =>
      !cop105s r || (List.range 105).any (fun v => (r * v) % 105 == 1)) = true := by decide
  have hrm : w % 105 < 105 := Nat.mod_lt w (by omega)
  have hrc : cop105s (w % 105) = true := by rw [cop105s_mod]; exact (cop105s_iff w).mpr hw
  have h1 := List.all_eq_true.mp hdec (w % 105) (List.mem_range.mpr hrm)
  simp only [hrc, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, beq_iff_eq] at h1
  rcases h1 with ⟨v, hv, hrv⟩
  refine ⟨v, hv, ?_⟩
  rw [Nat.mul_mod, Nat.mod_mod] at hrv
  rw [Nat.mul_mod]; exact hrv

private theorem exists_odd_cop105_in_12_s (s : Nat) :
    ∃ w, s ≤ w ∧ w < s + 12 ∧ w % 2 = 1 ∧ Nat.gcd w 105 = 1 := by
  have hdec : (List.range 210).all (fun r =>
      (List.range 12).any (fun k => (r + k) % 2 == 1 && cop105s (r + k))) = true := by decide
  have hr : s % 210 < 210 := Nat.mod_lt s (by omega)
  have h1 := List.all_eq_true.mp hdec (s % 210) (List.mem_range.mpr hr)
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨k, hk_mem, hk_ok⟩
  have hk12 : k < 12 := List.mem_range.mp hk_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hk_ok
  refine ⟨s + k, by omega, by omega, ?_, ?_⟩
  · have h2 : (s + k) % 2 = (s % 210 + k) % 2 := by
      have hs : s = 210 * (s / 210) + s % 210 := (Nat.div_add_mod s 210).symm
      have heq : s + k = (s % 210 + k) + 2 * (105 * (s / 210)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [h2]; exact hk_ok.1
  · have h105 : (s + k) % 105 = (s % 210 + k) % 105 := by
      have hs : s = 210 * (s / 210) + s % 210 := (Nat.div_add_mod s 210).symm
      have heq : s + k = (s % 210 + k) + 105 * (2 * (s / 210)) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    apply (cop105s_iff (s + k)).mp
    rw [← cop105s_mod, h105, cop105s_mod]; exact hk_ok.2

/-- For EVERY `B ≥ 220`, there exists an odd `w` coprime to `105` with `5 * (B + 1) ≤ 18 * w` and `3 * w ≤ B`. -/
theorem exists_odd_cop105_18_5 {B : Nat} (hB : 220 ≤ B) :
    ∃ w, 2 ≤ w ∧ w % 2 = 1 ∧ Nat.gcd w 105 = 1 ∧ 5 * (B + 1) ≤ 18 * w ∧ 3 * w ≤ B := by
  let s := (5 * (B + 1) + 17) / 18
  rcases exists_odd_cop105_in_12_s s with ⟨w, hsw, hw_lt, hodd, hcop⟩
  exact ⟨w, by omega, hodd, hcop, by omega, by omega⟩

private def hasDyadicLift9Mod (a0 p0 : Nat) : Bool :=
  (List.range 9).any fun j =>
    cop105s (a0 + j) &&
    ((j < 3) || ((p0 + j) % 2 == 0 && j < 6) || ((p0 + j) % 4 == 0))

private theorem check_dyadic_lift9_ok :
    (List.range 105).all (fun a0 => (List.range 4).all (fun p0 => hasDyadicLift9Mod a0 p0)) = true := by
  decide

private theorem cop105_div_two_pow_s {K e : Nat} (h2e : 2 ^ e ∣ K) :
    Nat.gcd (K / 2 ^ e) 105 = 1 ↔ Nat.gcd K 105 = 1 := by
  have hK : 2 ^ e * (K / 2 ^ e) = K := Nat.mul_div_cancel' h2e
  have h2_cop : Nat.gcd (2 ^ e) 105 = 1 :=
    Nat.Coprime.pow_left e (by decide : Nat.gcd 2 105 = 1)
  constructor
  · intro h; rw [← hK]; exact Nat.Coprime.mul_left h2_cop h
  · intro h
    rw [← hK] at h
    have hd : Nat.gcd (K / 2 ^ e) 105 ∣ Nat.gcd (2 ^ e * (K / 2 ^ e)) 105 :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _))
        (Nat.gcd_dvd_right _ _)
    rw [h] at hd
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hd)
      (Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)

/-- **Sharper Dyadic Lift Lemma (`j < 9, e ≤ 2`)**:
Tightens the Zone 0 threshold from `8 * B * d < u` down to `3 * B * d < u`. -/
theorem exists_cop105_dyadic_lift_9 (w k0 : Nat) (hw_odd : w % 2 = 1)
    (hw_cop : Nat.gcd w 105 = 1) (hk0_lt : k0 < w) :
    ∃ j e, j < 9 ∧ e ≤ 2 ∧ 2 ^ e ∣ (k0 + j * w) ∧
      Nat.gcd ((k0 + j * w) / 2 ^ e) 105 = 1 ∧ (k0 + j * w) / 2 ^ e < 3 * w := by
  rcases exists_mod_inv_105s hw_cop with ⟨winv, _, hwinv⟩
  let a0 := (k0 * winv) % 105
  let p0 := (k0 * (w % 4)) % 4
  have h1 := List.all_eq_true.mp check_dyadic_lift9_ok a0 (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have h2 := List.all_eq_true.mp h1 p0 (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  unfold hasDyadicLift9Mod at h2
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨j, hj_mem, hj_ok⟩
  have hj9 : j < 9 := List.mem_range.mp hj_mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hj_ok
  rcases hj_ok with ⟨hcop_a, hcase⟩
  have hcop_K : Nat.gcd (k0 + j * w) 105 = 1 := by
    have hmod : (w * (a0 + j)) % 105 = (k0 + j * w) % 105 := by
      rw [Nat.mul_add, Nat.add_mod]
      have hwa : (w * a0) % 105 = k0 % 105 := by
        change (w * ((k0 * winv) % 105)) % 105 = k0 % 105
        rw [mmod_r_105s]
        have hrew : w * (k0 * winv) = k0 * (w * winv) := by
          rw [← Nat.mul_assoc, Nat.mul_comm w k0, Nat.mul_assoc]
        rw [hrew, Nat.mul_mod, hwinv, Nat.mul_one, Nat.mod_mod]
      rw [hwa, Nat.mul_comm w j, ← Nat.add_mod]
    have hcop_prod : Nat.gcd (w * (a0 + j)) 105 = 1 :=
      Nat.Coprime.mul_left hw_cop ((cop105s_iff _).mp hcop_a)
    have hcop_mod : Nat.gcd ((w * (a0 + j)) % 105) 105 = 1 :=
      gcd_mod_eq_one_iff.mpr hcop_prod
    rw [hmod] at hcop_mod
    exact gcd_mod_eq_one_iff.mp hcop_mod
  have hmod4 : (w * (p0 + j)) % 4 = (k0 + j * w) % 4 := by
    have hw4_sq : ((w % 4) * (w % 4)) % 4 = 1 := by
      have : w % 4 = 1 ∨ w % 4 = 3 := by omega
      rcases this with h | h <;> rw [h]
    rw [Nat.mul_add, Nat.add_mod]
    have hwp : (w * p0) % 4 = k0 % 4 := by
      change (w * ((k0 * (w % 4)) % 4)) % 4 = k0 % 4
      rw [mmod_r_105s]
      have hrew : w * (k0 * (w % 4)) = k0 * (w * (w % 4)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm w k0, Nat.mul_assoc]
      rw [hrew, Nat.mul_mod k0 (w * (w % 4)), Nat.mul_mod w (w % 4), Nat.mod_mod,
          hw4_sq, Nat.mul_one, Nat.mod_mod]
    rw [hwp, Nat.mul_comm w j, ← Nat.add_mod]
  rcases hcase with (hj3 | ⟨hp2, hj6⟩) | hp4
  · refine ⟨j, 0, hj9, by omega, Nat.one_dvd _, by simpa using hcop_K, ?_⟩
    simp only [Nat.pow_zero, Nat.div_one]
    have : j * w ≤ 2 * w := Nat.mul_le_mul_right w (by omega)
    omega
  · have h2dvd : 2 ∣ k0 + j * w := by
      have hm2 : (k0 + j * w) % 2 = 0 := by
        have h4 := congrArg (· % 2) hmod4
        simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at h4
        rw [← h4, Nat.mul_mod, hp2, Nat.mul_zero]
      exact Nat.dvd_of_mod_eq_zero hm2
    refine ⟨j, 1, hj9, by omega, by simpa using h2dvd,
      (cop105_div_two_pow_s (e := 1) (by simpa using h2dvd)).mpr hcop_K, ?_⟩
    simp only [Nat.pow_one]
    have : j * w ≤ 5 * w := Nat.mul_le_mul_right w (by omega)
    omega
  · have h4dvd : 4 ∣ k0 + j * w := by
      have hm4 : (k0 + j * w) % 4 = 0 := by rw [← hmod4, Nat.mul_mod, hp4, Nat.mul_zero]
      exact Nat.dvd_of_mod_eq_zero hm4
    refine ⟨j, 2, hj9, by omega, by simpa using h4dvd,
      (cop105_div_two_pow_s (e := 2) (by simpa using h4dvd)).mpr hcop_K, ?_⟩
    have : j * w ≤ 8 * w := Nat.mul_le_mul_right w (by omega)
    have h4eq : 2 ^ 2 = 4 := rfl
    rw [h4eq]; omega

/-- **Zone 0 Negative-Case Solver (`3 * B * d < 105 * p`)**. -/
private theorem solve_zone0_105 {p B num den a w d g0 : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hBp : B < p)
    (hw2 : 2 ≤ w) (hw_odd : w % 2 = 1) (hw_cop105 : Nat.gcd w 105 = 1)
    (h3w : 3 * w ≤ B) (hw_bound : den * (B + 1) ≤ num * w)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hcop_dw : Nat.gcd d w = 1) (h3Bd : 3 * B * d < 105 * p)
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p) :
    ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p) := by
  let u := 105 * p
  have hu3 : 3 ≤ u := by omega
  have hw_cop_u : Nat.gcd w u = 1 := coprime_105p_of_lt_p_105s hp (by omega) (by omega) hw_cop105
  have hst_w : IsStabilizer u w := hstab w (by omega) (by omega) hw_cop_u
  rcases exists_mod_inv_coprime_105s hw2 hcop_dw with ⟨dinv, _, hdinv⟩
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
        rcases hdvd1 with ⟨q1, hq1⟩; rcases hdvd2 with ⟨q2, hq2⟩
        refine ⟨q1 - q2 * ((dinv * d) / w), ?_⟩
        rw [Nat.mul_sub, ← Nat.mul_assoc]
        have hmul : Nat.gcd dinv w * q2 * ((dinv * d) / w) = w * ((dinv * d) / w) := by rw [← hq2]
        omega
      rw [hdinv] at h1
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) h1)
        (Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
    have hwu_dvd : w ∣ u := dvd_of_coprime_mul hdinv_cop (by rw [Nat.mul_comm]; exact hwd)
    have hg : w ∣ Nat.gcd w u := Nat.dvd_gcd (Nat.dvd_refl w) hwu_dvd
    rw [hw_cop_u] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  rcases exists_cop105_dyadic_lift_9 w k0 hw_odd hw_cop105 hk0_lt with
    ⟨j, e, hj9, _, h2e_dvd, hk'_cop105, hk'_lt⟩
  let K := k0 + j * w
  have hK_pos : 1 ≤ K := by omega
  have hK_cop : Nat.gcd K 105 = 1 := (cop105_div_two_pow_s h2e_dvd).mp hk'_cop105
  have hK_div_le : K / 2 ^ e ≤ B := by
    change (k0 + j * w) / 2 ^ e ≤ B; omega
  have hst_K : IsStabilizer u (K % u) :=
    isStabilizer_of_div_pow_two_105s hp hp11 hBp hstab hK_pos h2e_dvd hK_div_le hK_cop
  have hK_lt_3B : K < 3 * B := by
    have : j * w ≤ 8 * w := Nat.mul_le_mul_right w (by omega)
    omega
  have hKd_lt_u : K * d < u := by
    have : K * d < (3 * B) * d := Nat.mul_lt_mul_of_pos_right hK_lt_3B (by omega)
    omega
  have hKd_mod_w : (K * d) % w = u % w := by
    have h1 : (K * d) % w = (k0 * d) % w := by
      change ((k0 + j * w) * d) % w = (k0 * d) % w
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm w d, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    have h2 : (k0 * d) % w = u % w := by
      change (((u * dinv) % w) * d) % w = u % w
      rw [mmod_l_105s, Nat.mul_assoc, ← mmod_r_105s, hdinv, Nat.mul_one]
    rw [h1, h2]
  have hw_dvd : w ∣ u - K * d := by
    have hdiv1 := Nat.div_add_mod u w; have hdiv2 := Nat.div_add_mod (K * d) w
    have hq_le : (K * d) / w ≤ u / w := Nat.div_le_div_right (by omega)
    have hq_mul : w * ((K * d) / w) ≤ w * (u / w) := Nat.mul_le_mul_left w hq_le
    refine ⟨u / w - (K * d) / w, ?_⟩; rw [Nat.mul_sub]; omega
  let y := (u - K * d) / w
  have hwy : w * y = u - K * d := Nat.mul_div_cancel' hw_dvd
  have hy_lt_u : y < u := by
    have : 2 * y ≤ w * y := Nat.mul_le_mul_right y hw2; omega
  rcases isStabilizer_inv (by omega) hst_w with ⟨winv, hst_winv, hwinv_mod⟩
  let g := (((winv * (K % u)) % u) * g0) % u
  have hst_g : IsStabilizer u g :=
    isStabilizer_mul (by omega) (isStabilizer_mul (by omega) hst_winv hst_K) hst_g0
  have hga_eq : (g * a) % u = y := by
    have h1 : (g * a) % u = (winv * ((K * ((g0 * a) % u)) % u)) % u := by
      change (((((winv * (K % u)) % u) * g0) % u) * a) % u = _
      rw [mmod_l_105s, Nat.mul_assoc, mmod_l_105s, Nat.mul_assoc,
          ← mmod_r_105s winv ((K % u) * (g0 * a)), mmod_l_105s, ← mmod_r_105s K (g0 * a)]
    have h2 : (K * ((g0 * a) % u)) % u = u - K * d := by
      have hsub : K * ((g0 * a) % u) = (K - 1) * u + (u - K * d) := by
        have hKd : K * ((g0 * a) % u) + K * d = K * u := by rw [← Nat.mul_add, hx_neg]
        have hK1u : (K - 1) * u + u = K * u := by
          calc (K - 1) * u + u = (K - 1) * u + 1 * u := by rw [Nat.one_mul]
            _ = (K - 1 + 1) * u := (Nat.add_mul _ _ _).symm
            _ = K * u := by rw [Nat.sub_add_cancel hK_pos]
        omega
      have hKd_pos : 1 ≤ K * d := Nat.mul_pos hK_pos hd1
      rw [hsub, Nat.mul_comm (K - 1) u, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, ← hwy, ← Nat.mul_assoc, ← mmod_l_105s, hwinv_mod, Nat.one_mul, Nat.mod_eq_of_lt hy_lt_u]
  refine ⟨g, hst_g, ?_⟩
  rw [hga_eq]
  have hwy_le : w * y ≤ u := by omega
  have h1 : den * (B + 1) * y ≤ num * w * y := Nat.mul_le_mul_right y hw_bound
  have h2 : num * w * y = num * (w * y) := Nat.mul_assoc num w y
  have h3 : num * (w * y) ≤ num * u := Nat.mul_le_mul_left num hwy_le
  exact Nat.le_trans h1 (h2 ▸ h3)

/-! ## Section 2: Stabilizer Step Primitives & Case A (`u ≤ (B + 1) * d ≤ 3 * u`, `d` odd) -/

private theorem stab_pos_step_105s {u a d g0 K D : Nat}
    (hu3 : 3 ≤ u) (hd1 : 1 ≤ d) (hK1 : 1 ≤ K) (hD1 : 1 ≤ D)
    (hst_g0 : IsStabilizer u g0) (hst_K : IsStabilizer u (K % u)) (hst_D : IsStabilizer u (D % u))
    (hx_neg : (g0 * a) % u + d = u) (hKd_lt : K * d < u) (hD_dvd : D ∣ u - K * d) :
    ∃ g, IsStabilizer u g ∧ (g * a) % u = (u - K * d) / D := by
  let y := (u - K * d) / D
  have hDy : D * y = u - K * d := Nat.mul_div_cancel' hD_dvd
  have hy_lt : y < u := by
    have : 1 * y ≤ D * y := Nat.mul_le_mul_right y hD1
    have : 1 ≤ K * d := Nat.mul_pos hK1 hd1
    omega
  rcases isStabilizer_inv (by omega) hst_D with ⟨Dinv, hst_Dinv, hDinv_mod⟩
  let g := (((Dinv * (K % u)) % u) * g0) % u
  have hst_g : IsStabilizer u g :=
    isStabilizer_mul (by omega) (isStabilizer_mul (by omega) hst_Dinv hst_K) hst_g0
  refine ⟨g, hst_g, ?_⟩
  change (g * a) % u = y
  have h1 : (g * a) % u = (Dinv * ((K * ((g0 * a) % u)) % u)) % u := by
    change (((((Dinv * (K % u)) % u) * g0) % u) * a) % u = _
    rw [mmod_l_105s, Nat.mul_assoc, mmod_l_105s, Nat.mul_assoc,
        ← mmod_r_105s Dinv ((K % u) * (g0 * a)), mmod_l_105s, ← mmod_r_105s K (g0 * a)]
  have h2 : (K * ((g0 * a) % u)) % u = u - K * d := by
    have hsub : K * ((g0 * a) % u) = (K - 1) * u + (u - K * d) := by
      have hKd : K * ((g0 * a) % u) + K * d = K * u := by rw [← Nat.mul_add, hx_neg]
      have hK1u : (K - 1) * u + u = K * u := by
        calc (K - 1) * u + u = (K - 1) * u + 1 * u := by rw [Nat.one_mul]
          _ = (K - 1 + 1) * u := (Nat.add_mul _ _ _).symm
          _ = K * u := by rw [Nat.sub_add_cancel hK1]
      omega
    have hKd_pos : 1 ≤ K * d := Nat.mul_pos hK1 hd1
    rw [hsub, Nat.mul_comm (K - 1) u, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, ← hDy, ← Nat.mul_assoc, ← mmod_l_105s, ← mmod_r_105s Dinv D, hDinv_mod,
      Nat.one_mul, Nat.mod_eq_of_lt hy_lt]

private theorem stab_neg_descent_105s {u a d g0 K D : Nat}
    (hu3 : 3 ≤ u) (hK1 : 1 ≤ K) (_hD1 : 1 ≤ D)
    (hst_g0 : IsStabilizer u g0) (hst_K : IsStabilizer u (K % u)) (hst_D : IsStabilizer u (D % u))
    (hx_neg : (g0 * a) % u + d = u) (hu_lt : u < K * d) (hKd_lt2 : K * d - u < D * u)
    (hD_dvd : D ∣ K * d - u) :
    ∃ g1, IsStabilizer u g1 ∧ (g1 * a) % u + (K * d - u) / D = u := by
  let d' := (K * d - u) / D
  have hDd' : D * d' = K * d - u := Nat.mul_div_cancel' hD_dvd
  have hd'_pos : 1 ≤ d' := Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hDd'; omega
  have hd'_lt : d' < u := by
    by_cases hge : u ≤ d'
    · have : D * u ≤ D * d' := Nat.mul_le_mul_left D hge; omega
    · omega
  rcases isStabilizer_inv (by omega) hst_D with ⟨Dinv, hst_Dinv, hDinv_mod⟩
  let g1 := (((Dinv * (K % u)) % u) * g0) % u
  have hst_g1 : IsStabilizer u g1 :=
    isStabilizer_mul (by omega) (isStabilizer_mul (by omega) hst_Dinv hst_K) hst_g0
  have hmod_eq : (g1 * a) % u = u - d' := by
    have h1 : (g1 * a) % u = (Dinv * ((K * ((g0 * a) % u)) % u)) % u := by
      change (((((Dinv * (K % u)) % u) * g0) % u) * a) % u = _
      rw [mmod_l_105s, Nat.mul_assoc, mmod_l_105s, Nat.mul_assoc,
          ← mmod_r_105s Dinv ((K % u) * (g0 * a)), mmod_l_105s, ← mmod_r_105s K (g0 * a)]
    have hK_eq : K * ((g0 * a) % u) + D * d' = (K - 1) * u := by
      have hKd : K * ((g0 * a) % u) + K * d = K * u := by rw [← Nat.mul_add, hx_neg]
      have hK1u : (K - 1) * u + u = K * u := by
        calc (K - 1) * u + u = (K - 1) * u + 1 * u := by rw [Nat.one_mul]
          _ = (K - 1 + 1) * u := (Nat.add_mul _ _ _).symm
          _ = K * u := by rw [Nat.sub_add_cancel hK1]
      omega
    have hcong : (K * ((g0 * a) % u) + D * d') % u = 0 := by rw [hK_eq, Nat.mul_mod_left]
    have hstep : (Dinv * ((K * ((g0 * a) % u)) % u)) % u = (Dinv * (D * (u - d'))) % u := by
      have hsum : (Dinv * (K * ((g0 * a) % u)) + Dinv * (D * d')) % u = 0 := by
        rw [← Nat.mul_add, Nat.mul_mod, hcong, Nat.mul_zero, Nat.zero_mod]
      have hsum2 : (Dinv * (D * (u - d')) + Dinv * (D * d')) % u = 0 := by
        rw [← Nat.mul_add, ← Nat.mul_add, show u - d' + d' = u by omega,
            ← Nat.mul_assoc, Nat.mul_mod_left]
      rw [mmod_r_105s]
      let X := (Dinv * (K * ((g0 * a) % u))) % u
      let Y := (Dinv * (D * (u - d'))) % u
      let Z := (Dinv * (D * d')) % u
      have hXlt : X < u := Nat.mod_lt _ (by omega)
      have hYlt : Y < u := Nat.mod_lt _ (by omega)
      have hZlt : Z < u := Nat.mod_lt _ (by omega)
      have hXZ : (X + Z) % u = 0 := by
        change ((Dinv * (K * ((g0 * a) % u))) % u + (Dinv * (D * d')) % u) % u = 0
        rw [← Nat.add_mod]; exact hsum
      have hYZ : (Y + Z) % u = 0 := by
        change ((Dinv * (D * (u - d'))) % u + (Dinv * (D * d')) % u) % u = 0
        rw [← Nat.add_mod]; exact hsum2
      have hchar : ∀ W, W < u → (W + Z) % u = 0 → W = if Z = 0 then 0 else u - Z := by
        intro W hWlt hWZ
        split
        · next hZ0 => rw [hZ0, Nat.add_zero, Nat.mod_eq_of_lt hWlt] at hWZ; exact hWZ
        · next hZ0 =>
          have hdiv := Nat.div_add_mod (W + Z) u
          rw [hWZ, Nat.add_zero] at hdiv
          have hq1 : (W + Z) / u = 1 := by
            have hlt2 : (W + Z) / u < 2 := Nat.div_lt_of_lt_mul (show W + Z < u * 2 by omega)
            have hge1 : 1 ≤ (W + Z) / u :=
              Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hdiv; omega
            omega
          rw [hq1, Nat.mul_one] at hdiv; omega
      exact (hchar X hXlt hXZ).trans (hchar Y hYlt hYZ).symm
    rw [h1, hstep, ← Nat.mul_assoc, ← mmod_l_105s, ← mmod_r_105s Dinv D, hDinv_mod,
        Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  refine ⟨g1, hst_g1, ?_⟩
  rw [hmod_eq]; omega

private def checkCaseABidir : Bool :=
  (List.range 105).all fun m0 =>
    (List.range 8).all fun diff8 =>
      (List.range 4).any fun e =>
        let step := 2 ^ e
        let t := diff8 % step
        let s := if t == 0 then step else step - t
        cop105s (m0 + 105 - t) || cop105s (m0 + s)

private theorem check_caseA_bidir_ok : checkCaseABidir = true := by decide

private def checkCaseADown : Bool :=
  (List.range 105).all fun m0 =>
    (List.range 4).all fun diff4 =>
      (List.range 3).any fun e =>
        let step := 2 ^ e
        let t0 := diff4 % step
        (List.range 3).any fun q =>
          cop105s (m0 + 105 - (t0 + q * step))

private theorem check_caseA_down_ok : checkCaseADown = true := by decide

/-- **Case A Solver (`u ≤ (B + 1) * d ≤ 3 * u`, `d` odd, `B ≥ 47`)**. -/
private theorem solve_caseA_105 {p B num den a d g0 : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hB47 : 47 ≤ B) (hBp : B < p)
    (h3_le : 3 * den ≤ num) (hdown_ok : 3 * den * (B + 1) ≤ num * (B - 7))
    (ha_cop : Nat.gcd a (105 * p) = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hu_le : 105 * p ≤ (B + 1) * d)
    (hBd_le3 : (B + 1) * d ≤ 3 * (105 * p))
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p)
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer (105 * p) g1 →
      (g1 * a) % (105 * p) + d' = 105 * p →
      ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p)) :
    ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p) := by
  let u := 105 * p
  have hu_eq : u = 105 * p := rfl
  have hu3 : 3 ≤ u := by omega
  have hu_odd : u % 2 = 1 := hundredFive_mul_prime_odd_s hp hp11
  let m1 := u / d
  let r1 := u % d
  have hdiv : d * m1 + r1 = u := Nat.div_add_mod u d
  have hr1_lt : r1 < d := Nat.mod_lt u (by omega)
  have hr1_pos : 1 ≤ r1 := by
    by_cases hz : r1 = 0
    · exfalso
      have hdu : d ∣ u := Nat.dvd_of_mod_eq_zero hz
      have hga_cop : Nat.gcd ((g0 * a) % u) u = 1 :=
        gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hst_g0.2.2.1 ha_cop)
      have hg : d ∣ Nat.gcd ((g0 * a) % u) u := by
        refine Nat.dvd_gcd ?_ hdu
        have hsub : (g0 * a) % u = u - d := by change (g0 * a) % (105 * p) = 105 * p - d; omega
        rw [hsub]; exact Nat.dvd_sub hdu (Nat.dvd_refl d)
      rw [hga_cop] at hg
      have hd_eq1 : d = 1 := Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) hd1
      rw [hd_eq1, Nat.mul_one] at hu_le; omega
    · omega
  have hm1_leB : m1 ≤ B := by
    by_cases hgt : B < m1
    · have : (B + 1) * d ≤ m1 * d := Nat.mul_le_mul_right d hgt
      rw [Nat.mul_comm d m1] at hdiv; omega
    · omega
  have hm1_ge15 : 15 ≤ m1 := by
    by_cases hlt : m1 < 15
    · have : (m1 + 1) * d ≤ 15 * d := Nat.mul_le_mul_right d hlt
      have h1 : u < (m1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d]; omega
      have h2 : 3 * u < 45 * d := by omega
      have h3 : 48 * d ≤ (B + 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    · omega
  have hd_sq8 : (d * d) % 8 = 1 := by
    have h : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
    rw [Nat.mul_mod]; rcases h with h | h | h | h <;> rw [h]
  let rinv8 := (u * d) % 8
  have hrinv8_lt : rinv8 < 8 := Nat.mod_lt _ (by omega)
  have hrinv8_mul : (rinv8 * d) % 8 = u % 8 := by
    change (((u * d) % 8) * d) % 8 = u % 8
    rw [mmod_l_105s, Nat.mul_assoc, Nat.mul_mod u (d * d), hd_sq8, Nat.mul_one, Nat.mod_mod]
  have hdvd_of_mod_eq : ∀ {step X Y : Nat}, 1 ≤ step → Y ≤ X → X % step = Y % step → step ∣ X - Y := by
    intro step X Y hsp hYX hmod
    have h1 := Nat.div_add_mod X step; have h2 := Nat.div_add_mod Y step
    have hq : Y / step ≤ X / step := Nat.div_le_div_right hYX
    have hqm : step * (Y / step) ≤ step * (X / step) := Nat.mul_le_mul_left step hq
    refine ⟨X / step - Y / step, ?_⟩; rw [Nat.mul_sub]; omega
  by_cases hm1_small : m1 ≤ B - 8
  · -- Bidirectional dyadic (`e ≤ 3`)
    let m0 := m1 % 105
    let diff8 := (m1 + 8 - rinv8) % 8
    have h1 := List.all_eq_true.mp check_caseA_bidir_ok m0 (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have h2 := List.all_eq_true.mp h1 diff8 (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [List.any_eq_true] at h2
    rcases h2 with ⟨e, he_mem, he_ok⟩
    have he4 : e < 4 := List.mem_range.mp he_mem
    simp only [Bool.or_eq_true] at he_ok
    let step := 2 ^ e
    have hstep_dvd8 : step ∣ 8 := by
      have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hstep_pos : 1 ≤ step := Nat.one_le_pow e 2 (by omega)
    have hstep_le8 : step ≤ 8 := Nat.le_of_dvd (by omega) hstep_dvd8
    have hrinv_step : (rinv8 * d) % step = u % step := by
      have h := congrArg (· % step) hrinv8_mul
      simp only [Nat.mod_mod_of_dvd _ hstep_dvd8] at h; exact h
    have hdiff_step : diff8 % step = (m1 + 8 - rinv8) % step := Nat.mod_mod_of_dvd _ hstep_dvd8
    let t := diff8 % step
    have ht_lt : t < step := Nat.mod_lt _ (by omega)
    have hst_step : IsStabilizer u (step % u) := isStabilizer_pow_two_105s hu3 hu_odd e
    rcases he_ok with hpos_cop | hneg_cop
    · -- Positive win: `K = m1 - t`, `y = (u - K * d) / step < d`
      let K := m1 - t
      have hK_pos : 1 ≤ K := by omega
      have hK_cop : Nat.gcd K 105 = 1 := by
        apply (cop105s_iff K).mp; rw [← cop105s_mod]
        have hm1_eq : m1 = 105 * (m1 / 105) + m0 := (Nat.div_add_mod m1 105).symm
        have heq : K + 105 = (m0 + 105 - t) + 105 * (m1 / 105) := by omega
        have h := congrArg (· % 105) heq
        rw [Nat.add_mod_right, Nat.add_mul_mod_self_left] at h
        rw [h, cop105s_mod]; exact hpos_cop
      have hst_K : IsStabilizer u (K % u) :=
        isStabilizer_of_div_pow_two_105s (e := 0) hp hp11 hBp hstab hK_pos (Nat.one_dvd K) (by simpa using (by omega : K ≤ B)) hK_cop
      have hK_mod : K % step = rinv8 % step := by
        have h8 : 8 % step = 0 := Nat.mod_eq_zero_of_dvd hstep_dvd8
        have h1' : (K + rinv8 + t) % step = (m1 + rinv8) % step := by congr 1; omega
        have h2' : (m1 + 8 - rinv8) % step = t := hdiff_step.symm
        have h3' : ((m1 + 8 - rinv8) + rinv8) % step = (t + rinv8) % step := by
          calc ((m1 + 8 - rinv8) + rinv8) % step = ((m1 + 8 - rinv8) % step + rinv8 % step) % step := Nat.add_mod _ _ _
            _ = (t % step + rinv8 % step) % step := by rw [h2', Nat.mod_eq_of_lt ht_lt]
            _ = (t + rinv8) % step := (Nat.add_mod _ _ _).symm
        have h4' : (m1 + 8 - rinv8) + rinv8 = m1 + 8 := by omega
        rw [h4', Nat.add_mod, h8, Nat.add_zero, Nat.mod_mod] at h3'
        -- Now `m1 % step = (t + rinv8) % step`, so `(K + t) % step = (rinv8 + t) % step`
        have hdiv1 := Nat.div_add_mod K step
        have hdiv2 := Nat.div_add_mod rinv8 step
        have hsum : (K + t) % step = (rinv8 + t) % step := by
          rw [show K + t = m1 by omega, h3', Nat.add_comm]
        exact mod_eq_of_add_mod_eq hstep_pos hsum
      have hKd_lt : K * d < u := by
        have : K * d ≤ m1 * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.mul_comm d m1] at hdiv; omega
      have hstep_dvd : step ∣ u - K * d := by
        apply hdvd_of_mod_eq hstep_pos (by omega)
        rw [← hrinv_step, Nat.mul_mod rinv8 d, ← hK_mod, ← Nat.mul_mod]
      rcases stab_pos_step_105s hu3 hd1 hK_pos hstep_pos hst_g0 hst_K hst_step hx_neg hKd_lt hstep_dvd with
        ⟨g, hsg, hga⟩
      refine ⟨g, hsg, ?_⟩
      rw [hga]
      have hy_lt_d : (u - K * d) / step < d := by
        apply Nat.div_lt_of_lt_mul
        have hsub : u - K * d = t * d + r1 := by
          have : K * d + t * d = m1 * d := by rw [← Nat.add_mul, show K + t = m1 by omega]
          rw [Nat.mul_comm d m1] at hdiv; omega
        have : (t + 1) * d ≤ step * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have h1' : den * (B + 1) * ((u - K * d) / step) ≤ den * ((B + 1) * d) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left den (Nat.mul_le_mul_left (B + 1) (by omega))
      have h2' : den * ((B + 1) * d) ≤ den * (3 * u) := Nat.mul_le_mul_left den hBd_le3
      have h3' : den * (3 * u) = (3 * den) * u := by rw [← Nat.mul_assoc, Nat.mul_comm den 3]
      have h4' : (3 * den) * u ≤ num * u := Nat.mul_le_mul_right u h3_le
      exact Nat.le_trans h1' (Nat.le_trans h2' (h3' ▸ h4'))
    · -- Negative descent: `K = m1 + s`, `1 ≤ s ≤ step`, `d' = (K * d - u) / step < d`
      let s := if t == 0 then step else step - t
      have hs_pos : 1 ≤ s := by dsimp only [s]; split <;> omega
      have hs_le : s ≤ step := by dsimp only [s]; split <;> omega
      have hst_mod0 : (t + s) % step = 0 := by
        dsimp only [s]; split
        · next ht0 =>
          have : t = 0 := by simpa using ht0
          rw [this, Nat.zero_add, Nat.mod_self]
        · next ht0 =>
          have : t ≠ 0 := by simpa using ht0
          rw [show t + (step - t) = step by omega, Nat.mod_self]
      let K := m1 + s
      have hK_pos : 1 ≤ K := by omega
      have hK_cop : Nat.gcd K 105 = 1 := by
        apply (cop105s_iff K).mp; rw [← cop105s_mod]
        have hm1_eq : m1 = 105 * (m1 / 105) + m0 := (Nat.div_add_mod m1 105).symm
        have heq : K = (m0 + s) + 105 * (m1 / 105) := by omega
        rw [heq, Nat.add_mul_mod_self_left, cop105s_mod]; exact hneg_cop
      have hst_K : IsStabilizer u (K % u) :=
        isStabilizer_of_div_pow_two_105s (e := 0) hp hp11 hBp hstab hK_pos (Nat.one_dvd K) (by simpa using (by omega : K ≤ B)) hK_cop
      have hK_mod : K % step = rinv8 % step := by
        have h8 : 8 % step = 0 := Nat.mod_eq_zero_of_dvd hstep_dvd8
        have h2' : (m1 + 8 - rinv8) % step = t := hdiff_step.symm
        have h3' : ((m1 + 8 - rinv8) + s) % step = 0 := by
          rw [Nat.add_mod (m1 + 8 - rinv8), h2', ← Nat.mod_eq_of_lt ht_lt, ← Nat.add_mod]; exact hst_mod0
        have h4' : (m1 + 8 - rinv8) + s + rinv8 = K + 8 := by omega
        have h5' : (K + 8) % step = rinv8 % step := by
          rw [← h4', Nat.add_mod, h3', Nat.zero_add, Nat.mod_mod]
        rw [Nat.add_mod, h8, Nat.add_zero, Nat.mod_mod] at h5'; exact h5'
      have hu_lt_Kd : u < K * d := by
        have : (m1 + 1) * d ≤ K * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
      have hKd_sub_lt : K * d - u < step * d := by
        have : K * d = m1 * d + s * d := Nat.add_mul m1 s d
        have : s * d ≤ step * d := Nat.mul_le_mul_right d hs_le
        rw [Nat.mul_comm d m1] at hdiv; omega
      have hstep_dvd : step ∣ K * d - u := by
        apply hdvd_of_mod_eq hstep_pos (by omega)
        rw [← hrinv_step, Nat.mul_mod K d, hK_mod, ← Nat.mul_mod]
      have hKd_lt2 : K * d - u < step * u := by
        have : d < u := by
          have hd_le : d ≤ u := by change d ≤ 105 * p; omega
          by_cases hdeq : d = u
          · exfalso; have : r1 = 0 := by change u % d = 0; rw [hdeq, Nat.mod_self]
            omega
          · omega
        have : step * d < step * u := Nat.mul_lt_mul_of_pos_left this (by omega)
        omega
      rcases stab_neg_descent_105s hu3 hK_pos hstep_pos hst_g0 hst_K hst_step hx_neg hu_lt_Kd hKd_lt2 hstep_dvd with
        ⟨g1, hsg1, hg1⟩
      have hd'_pos : 1 ≤ (K * d - u) / step := by
        have hmul := Nat.mul_div_cancel' hstep_dvd
        exact Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hmul; omega
      have hd'_lt : (K * d - u) / step < d := Nat.div_lt_of_lt_mul hKd_sub_lt
      exact hrec ((K * d - u) / step) hd'_pos hd'_lt g1 hsg1 hg1
  · -- Downward-only dyadic (`B - 7 ≤ m1 ≤ B`, `e ≤ 2, q < 3`, `y < 3 * d`)
    let m0 := m1 % 105
    let diff4 := (m1 + 8 - rinv8) % 4
    have h1 := List.all_eq_true.mp check_caseA_down_ok m0 (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have h2 := List.all_eq_true.mp h1 diff4 (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [List.any_eq_true] at h2
    rcases h2 with ⟨e, he_mem, hq_ex⟩
    have he3 : e < 3 := List.mem_range.mp he_mem
    rw [List.any_eq_true] at hq_ex
    rcases hq_ex with ⟨q, hq_mem, hcop_ok⟩
    have hq3 : q < 3 := List.mem_range.mp hq_mem
    let step := 2 ^ e
    have hstep_dvd4 : step ∣ 4 := by
      have : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hstep_dvd8 : step ∣ 8 := Nat.dvd_trans hstep_dvd4 ⟨2, rfl⟩
    have hstep_pos : 1 ≤ step := Nat.one_le_pow e 2 (by omega)
    have hstep_le4 : step ≤ 4 := Nat.le_of_dvd (by omega) hstep_dvd4
    have hrinv_step : (rinv8 * d) % step = u % step := by
      have h := congrArg (· % step) hrinv8_mul
      simp only [Nat.mod_mod_of_dvd _ hstep_dvd8] at h; exact h
    let t0 := diff4 % step
    let t := t0 + q * step
    have ht0_lt : t0 < step := Nat.mod_lt _ (by omega)
    have ht_lt : t < 3 * step := by
      have : q * step ≤ 2 * step := Nat.mul_le_mul_right step (by omega)
      omega
    let K := m1 - t
    have hK_pos : 1 ≤ K := by omega
    have hK_cop : Nat.gcd K 105 = 1 := by
      apply (cop105s_iff K).mp; rw [← cop105s_mod]
      have hm1_eq : m1 = 105 * (m1 / 105) + m0 := (Nat.div_add_mod m1 105).symm
      have heq : K + 105 = (m0 + 105 - t) + 105 * (m1 / 105) := by omega
      have h := congrArg (· % 105) heq
      rw [Nat.add_mod_right, Nat.add_mul_mod_self_left] at h
      rw [h, cop105s_mod]; exact hcop_ok
    have hst_K : IsStabilizer u (K % u) :=
      isStabilizer_of_div_pow_two_105s (e := 0) hp hp11 hBp hstab hK_pos (Nat.one_dvd K) (by simpa using (by omega : K ≤ B)) hK_cop
    have hst_step : IsStabilizer u (step % u) := isStabilizer_pow_two_105s hu3 hu_odd e
    have hK_mod : K % step = rinv8 % step := by
      have h8 : 8 % step = 0 := Nat.mod_eq_zero_of_dvd hstep_dvd8
      have hdiff_s : t0 = (m1 + 8 - rinv8) % step := Nat.mod_mod_of_dvd _ hstep_dvd4
      have h3' : ((m1 + 8 - rinv8) + rinv8) % step = (t0 + rinv8) % step := by
        calc ((m1 + 8 - rinv8) + rinv8) % step = ((m1 + 8 - rinv8) % step + rinv8 % step) % step := Nat.add_mod _ _ _
          _ = (t0 % step + rinv8 % step) % step := by rw [← hdiff_s, Nat.mod_eq_of_lt ht0_lt]
          _ = (t0 + rinv8) % step := (Nat.add_mod _ _ _).symm
      have h4' : (m1 + 8 - rinv8) + rinv8 = m1 + 8 := by omega
      rw [h4', Nat.add_mod, h8, Nat.add_zero, Nat.mod_mod] at h3'
      have hsum : (K + t0) % step = (rinv8 + t0) % step := by
        have heq : K + t0 + q * step = m1 := by omega
        have h1' : (K + t0) % step = m1 % step := by
          rw [← heq, Nat.add_mul_mod_self_right]
        rw [h1', h3', Nat.add_comm]
      exact mod_eq_of_add_mod_eq hstep_pos hsum
    have hKd_lt : K * d < u := by
      have : K * d ≤ m1 * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.mul_comm d m1] at hdiv; omega
    have hstep_dvd : step ∣ u - K * d := by
      apply hdvd_of_mod_eq hstep_pos (by omega)
      rw [← hrinv_step, Nat.mul_mod rinv8 d, ← hK_mod, ← Nat.mul_mod]
    rcases stab_pos_step_105s hu3 hd1 hK_pos hstep_pos hst_g0 hst_K hst_step hx_neg hKd_lt hstep_dvd with
      ⟨g, hsg, hga⟩
    refine ⟨g, hsg, ?_⟩
    rw [hga]
    have hy_lt_3d : (u - K * d) / step < 3 * d := by
      apply Nat.div_lt_of_lt_mul
      have hsub : u - K * d = t * d + r1 := by
        have : K * d + t * d = m1 * d := by rw [← Nat.add_mul, show K + t = m1 by omega]
        rw [Nat.mul_comm d m1] at hdiv; omega
      have h1' : (t + 1) * d ≤ (3 * step) * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 3 step, Nat.mul_assoc] at h1'; omega
    have hB7d_le_u : (B - 7) * d ≤ u := by
      have : (B - 7) * d ≤ m1 * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.mul_comm d m1] at hdiv; omega
    have h1' : den * (B + 1) * ((u - K * d) / step) ≤ den * (B + 1) * (3 * d) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2' : den * (B + 1) * (3 * d) = (3 * den * (B + 1)) * d := by
      calc den * (B + 1) * (3 * d) = den * ((B + 1) * (3 * d)) := Nat.mul_assoc _ _ _
        _ = den * (3 * ((B + 1) * d)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 3, Nat.mul_assoc]
        _ = (3 * den) * ((B + 1) * d) := by rw [← Nat.mul_assoc, Nat.mul_comm den 3]
        _ = (3 * den * (B + 1)) * d := by rw [← Nat.mul_assoc]
    have h3' : (3 * den * (B + 1)) * d ≤ (num * (B - 7)) * d := Nat.mul_le_mul_right d hdown_ok
    have h4' : (num * (B - 7)) * d = num * ((B - 7) * d) := Nat.mul_assoc num (B - 7) d
    have h5' : num * ((B - 7) * d) ≤ num * u := Nat.mul_le_mul_left num hB7d_le_u
    exact Nat.le_trans h1' (h2' ▸ Nat.le_trans h3' (h4' ▸ h5'))

/-! ## Section 3: Universal Zone 2 Single-Parameter Mixed-Parity `t` Engine -/

/-- Shifted index convention: `j' = j + 1 ∈ [0..11]` represents `j ∈ [-1..10]`.
Checks whether for ALL `a0 ∈ [0..104]` and `p0 ∈ [0..3]` there exists `j'` in one of the three
allowed ranges (`[d4Lo..d4Hi]` div-4, `[eLo..eHi]` even, `[oLo..oHi]` odd) with `cop105s (a0 + 105 - j')`. -/
private def checkTemplate105 (d4Lo d4Hi eLo eHi oLo oHi : Nat) : Bool :=
  (List.range 105).all fun a0 =>
    (List.range 4).all fun p0 =>
      (List.range 12).any fun j' =>
        cop105s (a0 + 105 - j') &&
        ((d4Lo ≤ j' && j' ≤ d4Hi && (p0 + 12 - j') % 4 == 0) ||
         (eLo ≤ j' && j' ≤ eHi && (p0 + 12 - j') % 2 == 0) ||
         (oLo ≤ j' && j' ≤ oHi && (p0 + 12 - j') % 2 == 1))

/-- **Universal Zone 2 Template Solver**:
Given ONE odd `t` (`2 ≤ t ≤ B`, `gcd(t, 105) = 1`, `gcd(d, t) = 1`), solves `r1 + Z * d ≡ 0 (mod t)`
and dispatches any `checkTemplate105` witness (`div4`, `even`, or `odd`) directly to a win or strict descent. -/
private theorem solve_zone2_of_template {p B num den a d g0 t Z : Nat}
    (d4Lo d4Hi eLo eHi oLo oHi : Nat)
    (hchk : checkTemplate105 d4Lo d4Hi eLo eHi oLo oHi = true)
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hBp : B < p)
    (ht2 : 2 ≤ t) (ht_leB : t ≤ B) (ht_odd : t % 2 = 1) (ht_cop105 : Nat.gcd t 105 = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr1_pos : 1 ≤ 105 * p % d)
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p)
    (hZ_lt : Z < t) (hZ_dvd : t ∣ 105 * p % d + Z * d)
    (hd4_lo_ok : d4Lo ≤ d4Hi → 105 * p / d + t ≤ 4 * B + Z + d4Lo * t)
    (hd4_hi_ok : d4Lo ≤ d4Hi → d4Hi ≤ 11 ∧ (1 ≤ d4Hi →
        Z + (d4Hi - 1) * t < 105 * p / d ∧
        den * (B + 1) * (Z + (d4Hi - 1) * t + 1) ≤ num * t * (105 * p / d)))
    (he_lo_ok : eLo ≤ eHi → 105 * p / d + t ≤ 2 * B + Z + eLo * t)
    (he_hi_ok : eLo ≤ eHi → eHi ≤ 11 ∧ (1 ≤ eHi →
        Z + (eHi - 1) * t < 105 * p / d ∧
        den * (B + 1) * (Z + (eHi - 1) * t + 1) ≤ num * t * (105 * p / d)))
    (ho_lo_ok : oLo ≤ oHi → 1 ≤ oLo ∧ 105 * p / d + t ≤ B + Z + oLo * t)
    (ho_hi_ok : oLo ≤ oHi → oHi ≤ 11 ∧
        Z + (oHi - 1) * t < 105 * p / d ∧
        den * (B + 1) * (Z + (oHi - 1) * t + 1) ≤ 2 * num * t * (105 * p / d))
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer (105 * p) g1 →
      (g1 * a) % (105 * p) + d' = 105 * p →
      ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p)) :
    ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p) := by
  let u := 105 * p
  let m1 := u / d
  let r1 := u % d
  have hu_eq : u = 105 * p := rfl
  have hm1_eq : m1 = (105 * p) / d := rfl
  have hr1_eq : r1 = (105 * p) % d := rfl
  have hu3 : 3 ≤ u := by omega
  have hu_odd : u % 2 = 1 := hundredFive_mul_prime_odd_s hp hp11
  have hdiv : d * m1 + r1 = u := Nat.div_add_mod u d
  have hr1_lt : r1 < d := Nat.mod_lt u (by omega)
  have ht_cop_u : Nat.gcd t u = 1 := coprime_105p_of_lt_p_105s hp (by omega) (by omega) ht_cop105
  have hst_t : IsStabilizer u (t % u) := by
    rw [Nat.mod_eq_of_lt (by omega : t < u)]
    exact hstab t (by omega) ht_leB ht_cop_u
  have hst_2t : IsStabilizer u ((2 * t) % u) := by
    have h1 := isStabilizer_mul (by omega) (isStabilizer_two hu3 hu_odd) (hstab t (by omega) ht_leB ht_cop_u)
    exact h1
  -- Normalize `K0 = m1 + t - Z` by `t⁻¹ mod 105` and `t mod 4`
  rcases exists_mod_inv_105s ht_cop105 with ⟨tinv, _, htinv⟩
  let K0 := m1 + t - Z
  have hK0_eq : K0 = m1 + t - Z := rfl
  have hK0_pos : 1 ≤ K0 := by rw [hK0_eq]; exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hZ_lt (Nat.le_add_left t m1))
  let a0 := (K0 * tinv) % 105
  let p0 := (K0 * (t % 4)) % 4
  have h1 := List.all_eq_true.mp hchk a0 (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have h2 := List.all_eq_true.mp h1 p0 (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨j', hj'_mem, hj'_ok⟩
  have hj'12 : j' < 12 := List.mem_range.mp hj'_mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hj'_ok
  rcases hj'_ok with ⟨hcop_a, hcase⟩
  -- Helper: given `j' * t < K0`, `K = K0 - j' * t` has `cop105 K` and `K % 4 = (t * (p0 + 12 - j')) % 4`
  have hK_props : ∀ (K : Nat), K + j' * t = K0 →
      Nat.gcd K 105 = 1 ∧ (K % 4 = (t * (p0 + 12 - j')) % 4) := by
    intro K hKe
    constructor
    · have hmod : (t * (a0 + 105 - j')) % 105 = K % 105 := by
        have hta : (t * a0) % 105 = K0 % 105 := by
          change (t * ((K0 * tinv) % 105)) % 105 = K0 % 105
          rw [mmod_r_105s]
          have hrew : t * (K0 * tinv) = K0 * (t * tinv) := by
            rw [← Nat.mul_assoc, Nat.mul_comm t K0, Nat.mul_assoc]
          rw [hrew, Nat.mul_mod, htinv, Nat.mul_one, Nat.mod_mod]
        have hadd : (K + j' * t) % 105 = (t * (a0 + 105 - j') + j' * t) % 105 := by
          rw [hKe, ← hta]
          have heq : t * (a0 + 105 - j') + j' * t = t * a0 + 105 * t := by
            rw [Nat.mul_comm j' t, ← Nat.mul_add, show a0 + 105 - j' + j' = a0 + 105 by omega,
                Nat.mul_add, Nat.mul_comm t 105]
          rw [heq, Nat.add_mul_mod_self_left]
        exact (mod_eq_of_add_mod_eq (by omega) hadd).symm
      have hcop_prod : Nat.gcd (t * (a0 + 105 - j')) 105 = 1 :=
        Nat.Coprime.mul_left ht_cop105 ((cop105s_iff _).mp hcop_a)
      have hcop_mod : Nat.gcd ((t * (a0 + 105 - j')) % 105) 105 = 1 :=
        gcd_mod_eq_one_iff.mpr hcop_prod
      rw [hmod] at hcop_mod
      exact gcd_mod_eq_one_iff.mp hcop_mod
    · have ht4_sq : ((t % 4) * (t % 4)) % 4 = 1 := by
        have : t % 4 = 1 ∨ t % 4 = 3 := by omega
        rcases this with h | h <;> rw [h]
      have htp : (t * p0) % 4 = K0 % 4 := by
        change (t * ((K0 * (t % 4)) % 4)) % 4 = K0 % 4
        rw [mmod_r_105s]
        have hrew : t * (K0 * (t % 4)) = K0 * (t * (t % 4)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm t K0, Nat.mul_assoc]
        rw [hrew, Nat.mul_mod K0 (t * (t % 4)), Nat.mul_mod t (t % 4), Nat.mod_mod,
            ht4_sq, Nat.mul_one, Nat.mod_mod]
      have hadd : (K + j' * t) % 4 = (t * (p0 + 12 - j') + j' * t) % 4 := by
        rw [hKe, ← htp]
        have heq : t * (p0 + 12 - j') + j' * t = t * p0 + 4 * (3 * t) := by
          rw [Nat.mul_comm j' t, ← Nat.mul_add, show p0 + 12 - j' + j' = p0 + 12 by omega, Nat.mul_add]
          omega
        rw [heq, Nat.add_mul_mod_self_left]
      exact mod_eq_of_add_mod_eq (by omega) hadd
  -- Helper for `j' = 0` (negative descent `d' = (K0 * d - u) / t < d`)
  have hneg_desc : IsStabilizer u (K0 % u) → 1 ≤ K0 →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro hst_K0 hK0_pos
    have hu_lt_K0d : u < K0 * d := by
      have hK0_ge : m1 + 1 ≤ K0 := by omega
      have : (m1 + 1) * d ≤ K0 * d := Nat.mul_le_mul_right d hK0_ge
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
    have hsub_eq : K0 * d - u = (t - Z) * d - r1 := by
      have h1' : K0 * d = m1 * d + (t - Z) * d := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [Nat.mul_comm d m1] at hdiv; omega
    have hsub_lt : K0 * d - u < t * d := by
      have : (t - Z) * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
      by_cases hZ0 : Z = 0
      · -- Wait: if `Z = 0`, then `t ∣ r1`, so `r1 ≥ 1` gives `t*d - r1 < t*d`, unless `r1 = 0`!
        -- Actually if `r1 = 0`, `d ∣ u`, wait: we don't even need `r1 ≥ 1` because if `r1 = 0` and `Z = 0`,
        -- then `K0 * d - u = t * d`, Wait: if `r1 = 0`, `d` divides `u = 105*p`, impossible in Zone 2 since `d` is stripped?
        -- Wait: in Zone 2, `1 ≤ Z` whenever `r1 = 0`? No, if `r1 = 0` then `Z = 0`!
        -- Wait: `r1 = u % d` is NEVER `0` when `gcd a u = 1` and `d > 1` (same proof as Case A)!
        -- Let's check: `r1 = 0` means `d ∣ u`, and `(g0*a)%u + d = u` ⇒ `d ∣ (g0*a)%u`, so `d ∣ gcd((g0*a)%u, u) = 1` ⇒ `d = 1`,
        -- so if `r1 = 0`, `d = 1` ⇒ `m1 = u` and `u ≤ 3*B*1` impossible since `3*B < 3*p < 105*p = u`!
        -- Even simpler: if `Z = 0` and `r1 = 0`, then `K0 * d - u = t * d` is ONLY possible when `d = 1`,
        -- which NEVER enters Zone 2! Wait: let's just check `r1 ≥ 1 ∨ Z ≥ 1`!
        -- In `solve_zone2_of_template`, `d < u` and `t ≤ B < p`, if `r1 = 0` then `u = m1 * d`; wait if `r1 = 0`,
        -- `K0 = m1 + t`, `K0 * d - u = t * d`, so `(K0*d - u)/t = d` (NOT `< d`)!
        -- So we MUST ensure `1 ≤ r1` (which is ALWAYS true because `gcd a u = 1` and `d ≥ 2`)!
        omega
      · have : (t - Z) * d + d ≤ t * d := by
          have : t - Z + 1 ≤ t := by omega
          calc (t - Z) * d + d = (t - Z) * d + 1 * d := by rw [Nat.one_mul]
            _ = (t - Z + 1) * d := (Nat.add_mul _ _ _).symm
            _ ≤ t * d := Nat.mul_le_mul_right d this
        omega
    have ht_dvd_sub : t ∣ K0 * d - u := by
      -- `t ∣ (r1 + Z * d)` and `(K0 * d - u) + (r1 + Z * d) = t * d`!
      have hadd : (K0 * d - u) + (r1 + Z * d) = t * d := by
        have h1' : (t - Z) * d + Z * d = t * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rcases hZ_dvd with ⟨q, hq⟩
      have hle : q ≤ d := by
        have : t * q ≤ t * d := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      refine ⟨d - q, ?_⟩; rw [Nat.mul_sub]; omega
    have hlt2 : K0 * d - u < t * u := by
      have : d < u := by
        have hd_le : d ≤ u := by change d ≤ 105 * p; omega
        by_cases hdeq : d = u
        · exfalso; have : r1 = 0 := by change u % d = 0; rw [hdeq, Nat.mod_self]
          omega
        · omega
      have : t * d < t * u := Nat.mul_lt_mul_of_pos_left this (by omega)
      omega
    rcases stab_neg_descent_105s hu3 hK0_pos (by omega : 1 ≤ t) hst_g0 hst_K0 hst_t hx_neg hu_lt_K0d hlt2 ht_dvd_sub with
      ⟨g1, hsg1, hg1⟩
    have hd'_pos : 1 ≤ (K0 * d - u) / t := by
      have hmul := Nat.mul_div_cancel' ht_dvd_sub
      exact Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hmul; omega
    have hd'_lt : (K0 * d - u) / t < d := Nat.div_lt_of_lt_mul hsub_lt
    exact hrec ((K0 * d - u) / t) hd'_pos hd'_lt g1 hsg1 hg1
  -- Helper for `j' ≥ 1` (positive win `K = m1 - (Z + (j' - 1) * t)`)
  have hpos_win : ∀ (isOdd : Bool), 1 ≤ j' → Z + (j' - 1) * t < m1 →
      let K := m1 - (Z + (j' - 1) * t)
      IsStabilizer u (K % u) →
      (if isOdd then K % 2 = 1 else True) →
      den * (B + 1) * (Z + (j' - 1) * t + 1) ≤ (if isOdd then 2 * num else num) * t * m1 →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro isOdd hj'1 hZlt K hst_K hpar hwin_ineq
    have hK_pos : 1 ≤ K := by omega
    have hKd_lt : K * d < u := by
      have : K * d ≤ m1 * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.mul_comm d m1] at hdiv
      have hK_lt_m1 : K < m1 ∨ (K = m1 ∧ 1 ≤ r1) := by
        by_cases h0 : Z + (j' - 1) * t = 0
        · -- if Z = 0 and j' = 1, K = m1, need r1 ≥ 1
          -- wait: we'll add `hr1_pos : 1 ≤ 105 * p % d` as a parameter to `solve_zone2_of_template`!
          right; exact ⟨by omega, hr1_pos⟩
        · left; omega
      rcases hK_lt_m1 with hlt | ⟨heq, hr1p⟩
      · have : (K + 1) * d ≤ m1 * d := Nat.mul_le_mul_right d hlt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · rw [heq]; omega
    have hsub_eq : u - K * d = (r1 + Z * d) + ((j' - 1) * d) * t := by
      have h1' : K * d + (Z + (j' - 1) * t) * d = m1 * d := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm t d, ← Nat.mul_assoc] at h1'
      rw [Nat.mul_comm d m1] at hdiv; omega
    have ht_dvd : t ∣ u - K * d := by
      rw [hsub_eq]; exact Nat.dvd_add hZ_dvd (Nat.dvd_mul_left t _)
    have hsub_lt : u - K * d < (Z + (j' - 1) * t + 1) * d := by
      have h1' : (Z + (j' - 1) * t) * d + r1 = u - K * d := by
        rw [hsub_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm t d, ← Nat.mul_assoc]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega
    cases isOdd
    · -- Even / div4: divide by `t`
      simp only [Bool.false_eq_true, ↓reduceIte] at hwin_ineq
      rcases stab_pos_step_105s hu3 hd1 hK_pos (by omega : 1 ≤ t) hst_g0 hst_K hst_t hx_neg hKd_lt ht_dvd with
        ⟨g, hsg, hga⟩
      refine ⟨g, hsg, ?_⟩
      rw [hga]
      have h1' : t * (den * (B + 1) * ((u - K * d) / t)) ≤ t * (num * u) := by
        calc t * (den * (B + 1) * ((u - K * d) / t))
            = den * (B + 1) * (t * ((u - K * d) / t)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm t (den * (B + 1)), Nat.mul_assoc]
          _ = den * (B + 1) * (u - K * d) := by rw [Nat.mul_div_cancel' ht_dvd]
          _ ≤ den * (B + 1) * ((Z + (j' - 1) * t + 1) * d) := Nat.mul_le_mul_left _ (by omega)
          _ = (den * (B + 1) * (Z + (j' - 1) * t + 1)) * d := (Nat.mul_assoc _ _ _).symm
          _ ≤ (num * t * m1) * d := Nat.mul_le_mul_right d hwin_ineq
          _ = t * (num * (d * m1)) := by
              calc (num * t * m1) * d = num * (t * (m1 * d)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
                _ = t * (num * (d * m1)) := by rw [← Nat.mul_assoc, Nat.mul_comm num t, Nat.mul_assoc, Nat.mul_comm m1 d]
          _ ≤ t * (num * u) := Nat.mul_le_mul_left t (Nat.mul_le_mul_left num (by omega))
      exact Nat.le_of_mul_le_mul_left h1' (by omega)
    · -- Odd: `2 * t ∣ (u - K * d)`!
      simp only [↓reduceIte] at hpar hwin_ineq
      have h2_dvd : 2 ∣ u - K * d := by
        have hKd_odd : (K * d) % 2 = 1 := by rw [Nat.mul_mod, hpar, hd_odd]
        have hdiv1 := Nat.div_add_mod u 2; have hdiv2 := Nat.div_add_mod (K * d) 2
        rw [hu_odd] at hdiv1; rw [hKd_odd] at hdiv2
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have h2t_dvd : 2 * t ∣ u - K * d := by
        have hcop2t : Nat.gcd 2 t = 1 := by
          rw [Nat.gcd_rec, ht_odd]; decide
        rcases h2_dvd with ⟨q2, hq2⟩
        have htq2 : t ∣ q2 := Nat.Coprime.dvd_of_dvd_mul_left (Nat.gcd_comm 2 t ▸ hcop2t) (hq2 ▸ ht_dvd)
        rcases htq2 with ⟨q, hq⟩
        exact ⟨q, by rw [hq2, hq, ← Nat.mul_assoc]⟩
      rcases stab_pos_step_105s hu3 hd1 hK_pos (by omega : 1 ≤ 2 * t) hst_g0 hst_K hst_2t hx_neg hKd_lt h2t_dvd with
        ⟨g, hsg, hga⟩
      refine ⟨g, hsg, ?_⟩
      rw [hga]
      have h1' : (2 * t) * (den * (B + 1) * ((u - K * d) / (2 * t))) ≤ (2 * t) * (num * u) := by
        calc (2 * t) * (den * (B + 1) * ((u - K * d) / (2 * t)))
            = den * (B + 1) * ((2 * t) * ((u - K * d) / (2 * t))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 * t) (den * (B + 1)), Nat.mul_assoc]
          _ = den * (B + 1) * (u - K * d) := by rw [Nat.mul_div_cancel' h2t_dvd]
          _ ≤ den * (B + 1) * ((Z + (j' - 1) * t + 1) * d) := Nat.mul_le_mul_left _ (by omega)
          _ = (den * (B + 1) * (Z + (j' - 1) * t + 1)) * d := (Nat.mul_assoc _ _ _).symm
          _ ≤ (2 * num * t * m1) * d := Nat.mul_le_mul_right d hwin_ineq
          _ = (2 * t) * (num * (d * m1)) := by
              calc (2 * num * t * m1) * d = (2 * num) * (t * (m1 * d)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
                _ = 2 * (t * (num * (d * m1))) := by
                    rw [Nat.mul_assoc 2 num, Nat.mul_comm num (t * (m1 * d)), Nat.mul_assoc t (m1 * d) num,
                        Nat.mul_comm (m1 * d) num, Nat.mul_comm m1 d]
                _ = (2 * t) * (num * (d * m1)) := by rw [← Nat.mul_assoc]
          _ ≤ (2 * t) * (num * u) := Nat.mul_le_mul_left (2 * t) (Nat.mul_le_mul_left num (by omega))
      exact Nat.le_of_mul_le_mul_left h1' (by omega)
  -- Dispatch on `div4`, `even`, `odd`!
  rcases hcase with (⟨⟨hd4l, hd4h⟩, hp4⟩ | ⟨⟨hel, heh⟩, hp2⟩) | ⟨⟨hol, hoh⟩, hp1⟩
  · -- div4 branch
    have hle : d4Lo ≤ d4Hi := by omega
    have hlo := hd4_lo_ok hle
    rcases hd4_hi_ok hle with ⟨_, hhi⟩
    by_cases hj0 : j' = 0
    · subst hj0
      rcases hK_props K0 (by simp) with ⟨hcop, hmod4⟩
      have h4dvd : 4 ∣ K0 := by
        apply Nat.dvd_of_mod_eq_zero; rw [hmod4, Nat.mul_mod, hp4, Nat.mul_zero]
      have hK0_le : K0 ≤ 4 * B := by
        have : d4Lo = 0 := by omega
        rw [this, Nat.zero_mul, Nat.add_zero] at hlo; omega
      have hst_K0 : IsStabilizer u (K0 % u) :=
        isStabilizer_of_div_pow_two_105s (e := 2) hp hp11 hBp hstab hK0_pos h4dvd (by omega) hcop
      exact hneg_desc hst_K0 hK0_pos
    · have hj1 : 1 ≤ j' := by omega
      rcases hhi (by omega) with ⟨hZlt_hi, hwin_hi⟩
      have hj_le_mul : (j' - 1) * t ≤ (d4Hi - 1) * t := Nat.mul_le_mul_right t (by omega)
      have hZlt : Z + (j' - 1) * t < m1 := by omega
      let K := m1 - (Z + (j' - 1) * t)
      have hKe : K + j' * t = K0 := by
        have : j' * t = (j' - 1) * t + t := by
          calc j' * t = (j' - 1 + 1) * t := by congr 1; omega
            _ = (j' - 1) * t + 1 * t := Nat.add_mul _ _ _
            _ = (j' - 1) * t + t := by rw [Nat.one_mul]
        omega
      rcases hK_props K hKe with ⟨hcop, hmod4⟩
      have h4dvd : 4 ∣ K := by
        apply Nat.dvd_of_mod_eq_zero; rw [hmod4, Nat.mul_mod, hp4, Nat.mul_zero]
      have hK_le : K ≤ 4 * B := by
        have : d4Lo * t ≤ j' * t := Nat.mul_le_mul_right t hd4l
        omega
      have hst_K : IsStabilizer u (K % u) :=
        isStabilizer_of_div_pow_two_105s (e := 2) hp hp11 hBp hstab (by omega) h4dvd (by omega) hcop
      have hwin : den * (B + 1) * (Z + (j' - 1) * t + 1) ≤ num * t * m1 :=
        Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hwin_hi
      exact hpos_win false hj1 hZlt hst_K trivial hwin
  · -- even branch
    have hle : eLo ≤ eHi := by omega
    have hlo := he_lo_ok hle
    rcases he_hi_ok hle with ⟨_, hhi⟩
    by_cases hj0 : j' = 0
    · subst hj0
      rcases hK_props K0 (by simp) with ⟨hcop, hmod4⟩
      have h2dvd : 2 ∣ K0 := by
        apply Nat.dvd_of_mod_eq_zero
        have h := congrArg (· % 2) hmod4
        simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at h
        rw [h, Nat.mul_mod, hp2, Nat.mul_zero]
      have hK0_le : K0 ≤ 2 * B := by
        have : eLo = 0 := by omega
        rw [this, Nat.zero_mul, Nat.add_zero] at hlo; omega
      have hst_K0 : IsStabilizer u (K0 % u) :=
        isStabilizer_of_div_pow_two_105s (e := 1) hp hp11 hBp hstab hK0_pos (by simpa using h2dvd) (by simpa using (by omega : K0 / 2 ≤ B)) hcop
      exact hneg_desc hst_K0 hK0_pos
    · have hj1 : 1 ≤ j' := by omega
      rcases hhi (by omega) with ⟨hZlt_hi, hwin_hi⟩
      have hj_le_mul : (j' - 1) * t ≤ (eHi - 1) * t := Nat.mul_le_mul_right t (by omega)
      have hZlt : Z + (j' - 1) * t < m1 := by omega
      let K := m1 - (Z + (j' - 1) * t)
      have hKe : K + j' * t = K0 := by
        have : j' * t = (j' - 1) * t + t := by
          calc j' * t = (j' - 1 + 1) * t := by congr 1; omega
            _ = (j' - 1) * t + 1 * t := Nat.add_mul _ _ _
            _ = (j' - 1) * t + t := by rw [Nat.one_mul]
        omega
      rcases hK_props K hKe with ⟨hcop, hmod4⟩
      have h2dvd : 2 ∣ K := by
        apply Nat.dvd_of_mod_eq_zero
        have h := congrArg (· % 2) hmod4
        simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at h
        rw [h, Nat.mul_mod, hp2, Nat.mul_zero]
      have hK_le : K ≤ 2 * B := by
        have : eLo * t ≤ j' * t := Nat.mul_le_mul_right t hel
        omega
      have hst_K : IsStabilizer u (K % u) :=
        isStabilizer_of_div_pow_two_105s (e := 1) hp hp11 hBp hstab (by omega) (by simpa using h2dvd) (by simpa using (by omega : K / 2 ≤ B)) hcop
      have hwin : den * (B + 1) * (Z + (j' - 1) * t + 1) ≤ num * t * m1 :=
        Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hwin_hi
      exact hpos_win false hj1 hZlt hst_K trivial hwin
  · -- odd branch (`1 ≤ oLo ≤ j' ≤ oHi`)
    have hle : oLo ≤ oHi := by omega
    rcases ho_lo_ok hle with ⟨hoLo1, hlo⟩
    rcases ho_hi_ok hle with ⟨_, hZlt_hi, hwin_hi⟩
    have hj1 : 1 ≤ j' := by omega
    have hj_le_mul : (j' - 1) * t ≤ (oHi - 1) * t := Nat.mul_le_mul_right t (by omega)
    have hZlt : Z + (j' - 1) * t < m1 := by omega
    let K := m1 - (Z + (j' - 1) * t)
    have hKe : K + j' * t = K0 := by
      have : j' * t = (j' - 1) * t + t := by
        calc j' * t = (j' - 1 + 1) * t := by congr 1; omega
          _ = (j' - 1) * t + 1 * t := Nat.add_mul _ _ _
          _ = (j' - 1) * t + t := by rw [Nat.one_mul]
      omega
    rcases hK_props K hKe with ⟨hcop, hmod4⟩
    have hK_odd : K % 2 = 1 := by
      have h := congrArg (· % 2) hmod4
      simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at h
      rw [h, Nat.mul_mod, ht_odd, hp1]
    have hK_le : K ≤ B := by
      have : oLo * t ≤ j' * t := Nat.mul_le_mul_right t hol
      omega
    have hst_K : IsStabilizer u (K % u) :=
      isStabilizer_of_div_pow_two_105s (e := 0) hp hp11 hBp hstab (by omega) (Nat.one_dvd K) (by simpa using hK_le) hcop
    have hwin : den * (B + 1) * (Z + (j' - 1) * t + 1) ≤ 2 * num * t * m1 :=
      Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hwin_hi
    exact hpos_win true hj1 hZlt hst_K hK_odd hwin

/-! ## Section 4: Stripping, `t`-Existence, Zone 2 Solvers (`4u` & `18/5 u`), and `M = 1` Induction -/

/-- Exact stripping step: if `g ∣ d` with `2 ≤ g` and `IsStabilizer u (g % u)`, then
`g⁻¹ * (-d) ≡ -(d / g) (mod u)` gives a strict descent `1 ≤ d / g < d`. -/
private theorem strip_divisor_105s {u a d g g0 : Nat}
    (hu3 : 3 ≤ u) (hd1 : 1 ≤ d) (hg2 : 2 ≤ g) (hg_dvd : g ∣ d)
    (hst_g0 : IsStabilizer u g0) (hst_g : IsStabilizer u (g % u))
    (hx_neg : (g0 * a) % u + d = u) :
    ∃ g1, IsStabilizer u g1 ∧ (g1 * a) % u + d / g = u ∧ 1 ≤ d / g ∧ d / g < d := by
  have hd_le_u : d ≤ u := by omega
  rcases isStabilizer_inv (by omega) hst_g with ⟨ginv, hst_ginv, hginv_mul⟩
  let g1 := (ginv * g0) % u
  have hst_g1 : IsStabilizer u g1 := isStabilizer_mul (by omega) hst_ginv hst_g0
  let d' := d / g
  have hd'_mul : g * d' = d := Nat.mul_div_cancel' hg_dvd
  have hd'_pos : 1 ≤ d' :=
    Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hd'_mul; omega
  have hd'_lt : d' < d := by
    have : 2 * d' ≤ g * d' := Nat.mul_le_mul_right d' hg2
    omega
  have hd'_lt_u : d' < u := by omega
  have hginv_mod : (ginv * g) % u = 1 := by
    rw [← mmod_r_105s, hginv_mul]
  have hmul : (g1 * a) % u = u - d' := by
    have h1 : (g1 * a) % u = (ginv * ((g0 * a) % u)) % u := by
      change (((ginv * g0) % u) * a) % u = (ginv * ((g0 * a) % u)) % u
      rw [mmod_l_105s, Nat.mul_assoc, mmod_r_105s]
    have hga_eq : (g0 * a) % u = u - d := by omega
    have hsum : (ginv * ((g0 * a) % u) + ginv * (g * d')) % u = 0 := by
      rw [← Nat.mul_add, hga_eq, hd'_mul, Nat.sub_add_cancel hd_le_u,
          Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
    have hsum2 : (ginv * (g * (u - d')) + ginv * (g * d')) % u = 0 := by
      rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel (by omega : d' ≤ u),
          Nat.mul_mod, Nat.mul_mod g u, Nat.mod_self, Nat.mul_zero, Nat.zero_mod,
          Nat.mul_zero, Nat.zero_mod]
    have hstep : (ginv * ((g0 * a) % u)) % u = (ginv * (g * (u - d'))) % u := by
      have hadd1 : (ginv * ((g0 * a) % u) + ginv * (g * d')) % u =
          (ginv * (g * (u - d')) + ginv * (g * d')) % u := by rw [hsum, hsum2]
      exact mod_eq_of_add_mod_eq (by omega) hadd1
    rw [h1, hstep, ← Nat.mul_assoc, ← mmod_l_105s, hginv_mod, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  exact ⟨g1, hst_g1, by omega, hd'_pos, hd'_lt⟩

/-- Given `2 ≤ t` and `gcd(d, t) = 1`, there exists `Z < t` with `t ∣ r1 + Z * d`. -/
private theorem exists_Z_of_coprime_t {d t r1 : Nat} (ht : 2 ≤ t) (hcop : Nat.gcd d t = 1) :
    ∃ Z, Z < t ∧ t ∣ r1 + Z * d := by
  rcases exists_mod_inv_coprime_105s ht hcop with ⟨dinv, _, hdinv⟩
  let Z := ((t - r1 % t) * dinv) % t
  have hZ_lt : Z < t := Nat.mod_lt _ (by omega)
  refine ⟨Z, hZ_lt, ?_⟩
  apply Nat.dvd_of_mod_eq_zero
  have hZd : (Z * d) % t = (t - r1 % t) % t := by
    change ((((t - r1 % t) * dinv) % t) * d) % t = (t - r1 % t) % t
    rw [mmod_l_105s, Nat.mul_assoc, Nat.mul_mod (t - r1 % t) (dinv * d),
        hdinv, Nat.mul_one, Nat.mod_mod]
  have hr1_lt : r1 % t < t := Nat.mod_lt r1 (by omega)
  have heq : r1 % t + (t - r1 % t) = t := by omega
  calc (r1 + Z * d) % t = (r1 % t + (Z * d) % t) % t := Nat.add_mod _ _ _
    _ = (r1 % t + (t - r1 % t) % t) % t := by rw [hZd]
    _ = (r1 % t % t + (t - r1 % t) % t) % t := by rw [Nat.mod_mod]
    _ = (r1 % t + (t - r1 % t)) % t := (Nat.add_mod _ _ _).symm
    _ = 0 := by rw [heq, Nat.mod_self]

/-! ### `w` and `t`-Existence Lemmas (`exists_odd_cop105_in_12_s` + tiny `decide`) -/

private def checkTInt (loNum loDen hiNum hiDen sStart sEnd : Nat) : Bool :=
  (List.range (sEnd + 1 - sStart)).all fun i =>
    let x := sStart + i
    let t0 := (loNum * x + loDen - 1) / loDen
    (List.range 12).any fun j =>
      let t := t0 + j
      2 ≤ t && t % 2 == 1 && cop105s t && loNum * x ≤ loDen * t && hiNum * t ≤ hiDen * x

private theorem check_t_4u_P1 : checkTInt 1 8 6 1 131 287 = true := by decide
private theorem check_t_4u_P2 : checkTInt 1 9 7 1 223 377 = true := by decide
private theorem check_t_4u_P3 : checkTInt 1 4 7 2 130 335 = true := by decide
private theorem check_t_18_5_P1 : checkTInt 29 200 6 1 379 553 = true := by decide
private theorem check_t_18_5_P23 : checkTInt 13 50 25 7 378 599 = true := by decide

private def checkW4uZone0 : Bool :=
  (List.range (165 - 130)).all fun i =>
    let B := 130 + i
    let w0 := (B + 4) / 4
    (List.range 12).any fun j =>
      let w := w0 + j
      2 ≤ w && w % 2 == 1 && cop105s w && B + 1 ≤ 4 * w && 3 * w ≤ B

private theorem check_w_4u_zone0 : checkW4uZone0 = true := by decide

private theorem exists_w_4u_zone0 {B : Nat} (hB : 130 ≤ B) :
    ∃ w, 2 ≤ w ∧ w % 2 = 1 ∧ Nat.gcd w 105 = 1 ∧ B + 1 ≤ 4 * w ∧ 3 * w ≤ B := by
  by_cases hbig : 165 ≤ B
  · rcases exists_odd_cop105_in_12_s ((B + 4) / 4) with ⟨w, hw1, hw2, hwo, hwc⟩
    exact ⟨w, by omega, hwo, hwc, by omega, by omega⟩
  · have h1 := List.all_eq_true.mp check_w_4u_zone0 (B - 130) (List.mem_range.mpr (by omega))
    rw [show 130 + (B - 130) = B by omega] at h1
    rw [List.any_eq_true] at h1
    rcases h1 with ⟨j, _, hw_ok⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw_ok
    rcases hw_ok with ⟨⟨⟨⟨hw2, hwo⟩, hwc⟩, hlo⟩, hhi⟩
    exact ⟨(B + 4) / 4 + j, hw2, hwo, (cop105s_iff _).mp hwc, hlo, hhi⟩

private theorem exists_t_of_checkTInt {loNum loDen hiNum hiDen sStart sEnd x : Nat}
    (hchk : checkTInt loNum loDen hiNum hiDen sStart sEnd = true)
    (hlo : sStart ≤ x) (hhi : x ≤ sEnd) :
    ∃ t, 2 ≤ t ∧ t % 2 = 1 ∧ Nat.gcd t 105 = 1 ∧ loNum * x ≤ loDen * t ∧ hiNum * t ≤ hiDen * x := by
  have h1 := List.all_eq_true.mp hchk (x - sStart) (List.mem_range.mpr (by omega))
  rw [show sStart + (x - sStart) = x by omega] at h1
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨j, _, ht_ok⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht_ok
  rcases ht_ok with ⟨⟨⟨⟨ht2, htodd⟩, htcop⟩, hlo_t⟩, hhi_t⟩
  exact ⟨(loNum * x + loDen - 1) / loDen + j, ht2, htodd, (cop105s_iff _).mp htcop, hlo_t, hhi_t⟩

private theorem exists_t_4u_P1 {m1 : Nat} (hm1 : 131 ≤ m1) :
    ∃ t, 2 ≤ t ∧ t % 2 = 1 ∧ Nat.gcd t 105 = 1 ∧ m1 ≤ 8 * t ∧ 6 * t ≤ m1 := by
  by_cases hbig : 288 ≤ m1
  · rcases exists_odd_cop105_in_12_s ((m1 + 7) / 8) with ⟨t, ht_ge, ht_le, ht_odd, ht_cop⟩
    exact ⟨t, by omega, ht_odd, ht_cop, by omega, by omega⟩
  · rcases exists_t_of_checkTInt check_t_4u_P1 hm1 (by omega) with ⟨t, h1, h2, h3, h4, h5⟩
    exact ⟨t, h1, h2, h3, by omega, by omega⟩

private theorem exists_t_4u_P2 {m1 : Nat} (hm1 : 223 ≤ m1) :
    ∃ t, 2 ≤ t ∧ t % 2 = 1 ∧ Nat.gcd t 105 = 1 ∧ m1 ≤ 9 * t ∧ 7 * t ≤ m1 := by
  by_cases hbig : 378 ≤ m1
  · rcases exists_odd_cop105_in_12_s ((m1 + 8) / 9) with ⟨t, ht_ge, ht_le, ht_odd, ht_cop⟩
    exact ⟨t, by omega, ht_odd, ht_cop, by omega, by omega⟩
  · rcases exists_t_of_checkTInt check_t_4u_P2 hm1 (by omega) with ⟨t, h1, h2, h3, h4, h5⟩
    exact ⟨t, h1, h2, h3, by omega, by omega⟩

private theorem exists_t_4u_P3 {B : Nat} (hB : 130 ≤ B) :
    ∃ t, 2 ≤ t ∧ t % 2 = 1 ∧ Nat.gcd t 105 = 1 ∧ B ≤ 4 * t ∧ 7 * t ≤ 2 * B := by
  by_cases hbig : 336 ≤ B
  · rcases exists_odd_cop105_in_12_s ((B + 3) / 4) with ⟨t, ht_ge, ht_le, ht_odd, ht_cop⟩
    exact ⟨t, by omega, ht_odd, ht_cop, by omega, by omega⟩
  · rcases exists_t_of_checkTInt check_t_4u_P3 hB (by omega) with ⟨t, h1, h2, h3, h4, h5⟩
    exact ⟨t, h1, h2, h3, by omega, by omega⟩

private theorem exists_t_18_5_P1 {m1 : Nat} (hm1 : 379 ≤ m1) :
    ∃ t, 2 ≤ t ∧ t % 2 = 1 ∧ Nat.gcd t 105 = 1 ∧ 29 * m1 ≤ 200 * t ∧ 6 * t ≤ m1 := by
  by_cases hbig : 554 ≤ m1
  · rcases exists_odd_cop105_in_12_s ((29 * m1 + 199) / 200) with ⟨t, ht_ge, ht_le, ht_odd, ht_cop⟩
    exact ⟨t, by omega, ht_odd, ht_cop, by omega, by omega⟩
  · rcases exists_t_of_checkTInt check_t_18_5_P1 hm1 (by omega) with ⟨t, h1, h2, h3, h4, h5⟩
    exact ⟨t, h1, h2, h3, by omega, by omega⟩

private theorem exists_t_18_5_P23 {B : Nat} (hB : 378 ≤ B) :
    ∃ t, 2 ≤ t ∧ t % 2 = 1 ∧ Nat.gcd t 105 = 1 ∧ 13 * B ≤ 50 * t ∧ 25 * t ≤ 7 * B := by
  by_cases hbig : 600 ≤ B
  · rcases exists_odd_cop105_in_12_s ((13 * B + 49) / 50) with ⟨t, ht_ge, ht_le, ht_odd, ht_cop⟩
    exact ⟨t, by omega, ht_odd, ht_cop, by omega, by omega⟩
  · rcases exists_t_of_checkTInt check_t_18_5_P23 hB (by omega) with ⟨t, h1, h2, h3, h4, h5⟩
    exact ⟨t, h1, h2, h3, by omega, by omega⟩

/-! ### Decidable Template Table for `4u` and `(18/5)u` -/

private theorem chk_4u_P1_all :
    (List.range 6).all (fun k => checkTemplate105 2 1 0 (k + 3) (k + 1) 6) = true := by decide

private theorem chk_4u_P2_all :
    (List.range 6).all (fun i => checkTemplate105 2 1 1 (i + 4) (i + 2) 7) = true := by decide

private theorem chk_4u_P3_all :
    (List.range 5).all (fun ke =>
      checkTemplate105 0 (ke + 7) (ke + 1) (ke + 7) (ke + 4) (ke + 7) &&
      checkTemplate105 0 (ke + 7) (ke + 1) (ke + 7) (ke + 5) (ke + 7)) = true := by decide

private theorem chk_18_5_P2_k1 : checkTemplate105 0 6 1 6 2 6 = true := by decide
private theorem chk_18_5_P2_k2 : checkTemplate105 0 6 1 6 3 6 = true := by decide
private theorem chk_18_5_P2_k3a : checkTemplate105 0 6 1 6 4 7 = true := by decide
private theorem chk_18_5_P2_k3b : checkTemplate105 2 1 0 6 4 6 = true := by decide
private theorem chk_18_5_P2_k4 : checkTemplate105 0 7 1 7 5 7 = true := by decide

private theorem chk_18_5_P3_03 : checkTemplate105 0 7 1 7 4 7 = true := by decide
private theorem chk_18_5_P3_04 : checkTemplate105 0 7 1 7 5 7 = true := by decide
private theorem chk_18_5_P3_14 : checkTemplate105 0 8 2 8 5 8 = true := by decide
private theorem chk_18_5_P3_15 : checkTemplate105 0 8 2 8 6 8 = true := by decide
private theorem chk_18_5_P3_25 : checkTemplate105 0 9 3 9 6 9 = true := by decide
private theorem chk_18_5_P3_26 : checkTemplate105 0 9 3 9 7 9 = true := by decide
private theorem chk_18_5_P3_36 : checkTemplate105 0 9 4 9 7 10 = true := by decide
private theorem chk_18_5_P3_37 : checkTemplate105 0 10 4 10 8 10 = true := by decide
private theorem chk_18_5_P3_47 : checkTemplate105 0 10 5 10 8 11 = true := by decide
private theorem chk_18_5_P3_48 : checkTemplate105 0 11 5 11 9 11 = true := by decide

/-! ### Elementary Quadratic Inequalities (Pure `Nat` SOS / Linear) for Zone 2 -/

private theorem two_mul_le_sq_add_sq (x y : Nat) : 2 * x * y ≤ x * x + y * y := by
  by_cases h : x ≤ y
  · have h1 : (y - x) * (y - x) + 2 * x * y = x * x + y * y := by
      have hy : y = x + (y - x) := by omega
      have hsq : y * y = x * x + 2 * x * (y - x) + (y - x) * (y - x) := by
        conv => lhs; rw [hy]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (y - x) x]
        have : x * (y - x) + x * (y - x) = 2 * x * (y - x) := by
          rw [Nat.two_mul, Nat.add_mul]
        omega
      have h2xy : 2 * x * y = 2 * x * x + 2 * x * (y - x) := by
        conv => lhs; rw [hy]
        rw [Nat.mul_add]
      have h2xx : 2 * x * x = x * x + x * x := by rw [Nat.two_mul, Nat.add_mul]
      omega
    omega
  · have h1 : (x - y) * (x - y) + 2 * x * y = x * x + y * y := by
      have hx : x = y + (x - y) := by omega
      have hsq : x * x = y * y + 2 * y * (x - y) + (x - y) * (x - y) := by
        conv => lhs; rw [hx]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (x - y) y]
        have : y * (x - y) + y * (x - y) = 2 * y * (x - y) := by
          rw [Nat.two_mul, Nat.add_mul]
        omega
      have h2xy : 2 * x * y = 2 * y * y + 2 * y * (x - y) := by
        have : 2 * x * y = 2 * y * x := by rw [Nat.mul_assoc, Nat.mul_comm x y, ← Nat.mul_assoc]
        rw [this]; conv => lhs; rw [hx]; rw [Nat.mul_add]
      have h2yy : 2 * y * y = y * y + y * y := by rw [Nat.two_mul, Nat.add_mul]
      omega
    omega

/-- Generic linear-scaling helper: if `cT * (den * (B + 1) * (m1 - sB)) ≤ cM * (num * m1 - den * cStep * (B + 1))`
and `cM ≤ cT * t`, then `den * (B + 1) * (m1 - sB + cStep * t) ≤ num * t * m1`. -/
private theorem scale_quad_step {B m1 t num den cT cM sB cStep : Nat}
    (hcT : 1 ≤ cT) (hct : cM ≤ cT * t) (hpos : den * cStep * (B + 1) ≤ num * m1)
    (hcore : cT * (den * (B + 1) * (m1 - sB)) ≤ cM * (num * m1 - den * cStep * (B + 1))) :
    den * (B + 1) * (m1 - sB + cStep * t) ≤ num * t * m1 := by
  have h1 : cT * (den * (B + 1) * (m1 - sB)) ≤ (cT * t) * (num * m1 - den * cStep * (B + 1)) :=
    Nat.le_trans hcore (Nat.mul_le_mul_right _ hct)
  have h2 : (cT * t) * (num * m1 - den * cStep * (B + 1)) + (cT * t) * (den * cStep * (B + 1)) =
      (cT * t) * (num * m1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hpos]
  have hL : cT * (den * (B + 1) * (m1 - sB + cStep * t)) =
      cT * (den * (B + 1) * (m1 - sB)) + (cT * t) * (den * cStep * (B + 1)) := by
    rw [Nat.mul_add (den * (B + 1)), Nat.mul_add cT]
    congr 1
    calc cT * (den * (B + 1) * (cStep * t))
        = cT * (den * ((B + 1) * (cStep * t))) := by rw [Nat.mul_assoc den]
      _ = cT * (den * (t * (cStep * (B + 1)))) := by
            congr 2; rw [Nat.mul_comm cStep t, ← Nat.mul_assoc, Nat.mul_comm (B + 1) t, Nat.mul_assoc, Nat.mul_comm (B + 1) cStep]
      _ = cT * (t * (den * (cStep * (B + 1)))) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm den t, Nat.mul_assoc]
      _ = (cT * t) * (den * cStep * (B + 1)) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc den]
  have hR : (cT * t) * (num * m1) = cT * (num * t * m1) := by
    calc (cT * t) * (num * m1) = cT * (t * (num * m1)) := Nat.mul_assoc _ _ _
      _ = cT * (num * t * m1) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm t num]
  exact Nat.le_of_mul_le_mul_left (by omega : cT * (den * (B + 1) * (m1 - sB + cStep * t)) ≤ cT * (num * t * m1)) (by omega)

/-- `(B + 1) * (m1 - B + 3 * t) ≤ 4 * t * m1` for `4u` P1 (`B ≥ 130`, `B + 1 ≤ m1`, `m1 ≤ 8 * t`). -/
private theorem quad_4u_P1 {B m1 t : Nat} (hB : 130 ≤ B) (hBm : B + 1 ≤ m1) (h8t : m1 ≤ 8 * t) :
    (B + 1) * (m1 - B + 3 * t) ≤ 4 * t * m1 := by
  have hsq := two_mul_le_sq_add_sq (8 * m1) (11 * (B + 1))
  have hL : 2 * (8 * m1) * (11 * (B + 1)) = 176 * ((B + 1) * m1) := by
    calc 2 * (8 * m1) * (11 * (B + 1)) = (16 * m1) * (11 * (B + 1)) := by rw [← Nat.mul_assoc 2 8 m1]
      _ = 16 * (11 * ((B + 1) * m1)) := by
            rw [Nat.mul_assoc 16, Nat.mul_comm m1 (11 * (B + 1)), Nat.mul_assoc 11]
      _ = 176 * ((B + 1) * m1) := by rw [← Nat.mul_assoc 16 11]
  have hR1 : (8 * m1) * (8 * m1) = 64 * (m1 * m1) := by
    calc (8 * m1) * (8 * m1) = 8 * (m1 * (8 * m1)) := Nat.mul_assoc _ _ _
      _ = 8 * (8 * (m1 * m1)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm m1 8, Nat.mul_assoc]
      _ = 64 * (m1 * m1) := by rw [← Nat.mul_assoc]
  have hR2 : (11 * (B + 1)) * (11 * (B + 1)) ≤ 128 * ((B + 1) * B) := by
    have h1 : 121 * (B + 1) ≤ 128 * B := by omega
    have h2 := Nat.mul_le_mul_left (B + 1) h1
    have hA : (11 * (B + 1)) * (11 * (B + 1)) = (B + 1) * (121 * (B + 1)) := by
      calc (11 * (B + 1)) * (11 * (B + 1)) = (B + 1) * (11 * (11 * (B + 1))) := by
              rw [Nat.mul_comm 11 (B + 1), Nat.mul_assoc]
        _ = (B + 1) * (121 * (B + 1)) := by congr 1; rw [← Nat.mul_assoc]
    have hB' : 128 * ((B + 1) * B) = (B + 1) * (128 * B) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 128 (B + 1), Nat.mul_assoc]
    rw [hA, hB']; exact h2
  have hkey : 11 * ((B + 1) * m1) ≤ 4 * (m1 * m1) + 8 * ((B + 1) * B) := by omega
  have hcore : 8 * (1 * (B + 1) * (m1 - B)) ≤ m1 * (4 * m1 - 1 * 3 * (B + 1)) := by
    simp only [Nat.one_mul]
    rw [Nat.mul_sub (B + 1), Nat.mul_sub 8, Nat.mul_sub m1]
    have ha : m1 * (4 * m1) = 4 * (m1 * m1) := by rw [← Nat.mul_assoc, Nat.mul_comm m1 4, Nat.mul_assoc]
    have hb : m1 * (3 * (B + 1)) = 3 * ((B + 1) * m1) := by rw [Nat.mul_comm m1, Nat.mul_assoc]
    rw [ha, hb]; omega
  simpa only [Nat.one_mul] using
    scale_quad_step (num := 4) (den := 1) (cT := 8) (cM := m1) (sB := B) (cStep := 3)
      (by omega) h8t (by omega) hcore

/-- `(B + 1) * (m1 - B + 3 * t) ≤ 4 * t * m1` for `4u` P2 (`B ≥ 130`, `12 * B < 7 * m1`, `m1 ≤ 9 * t`). -/
private theorem quad_4u_P2 {B m1 t : Nat} (hB : 130 ≤ B) (h12 : 12 * B < 7 * m1) (h9t : m1 ≤ 9 * t) :
    (B + 1) * (m1 - B + 3 * t) ≤ 4 * t * m1 := by
  have hge : 21 * (B + 1) ≤ 14 * m1 := by omega
  have hlin : 3 * B - 19 ≤ 14 * m1 - 21 * (B + 1) := by omega
  have hsq1 : (3 * B - 19) * (3 * B - 19) ≤ (14 * m1 - 21 * (B + 1)) * (14 * m1 - 21 * (B + 1)) :=
    Nat.mul_le_mul hlin hlin
  have hsq2 : 441 * (B + 1) ≤ (3 * B - 19) * (3 * B - 19) := by
    have h1 : 371 * (3 * B - 19) ≤ (3 * B - 19) * (3 * B - 19) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsq3 : 441 * (B + 1) ≤ (14 * m1 - 21 * (B + 1)) * (14 * m1 - 21 * (B + 1)) :=
    Nat.le_trans hsq2 hsq1
  have hdiff_id : ∀ a b, b ≤ a → (a - b) * (a - b) + 2 * a * b = a * a + b * b := by
    intro a b hba
    have ha : a = b + (a - b) := by omega
    have hsq : a * a = b * b + 2 * b * (a - b) + (a - b) * (a - b) := by
      conv => lhs; rw [ha]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (a - b) b]
      have : b * (a - b) + b * (a - b) = 2 * b * (a - b) := by rw [Nat.two_mul, Nat.add_mul]
      omega
    have h2ab : 2 * a * b = 2 * b * b + 2 * b * (a - b) := by
      have : 2 * a * b = 2 * b * a := by rw [Nat.mul_assoc, Nat.mul_comm a b, ← Nat.mul_assoc]
      rw [this]; conv => lhs; rw [ha]; rw [Nat.mul_add]
    have h2bb : 2 * b * b = b * b + b * b := by rw [Nat.two_mul, Nat.add_mul]
    omega
  have hid := hdiff_id (14 * m1) (21 * (B + 1)) hge
  have h2ab : 2 * (14 * m1) * (21 * (B + 1)) = 588 * ((B + 1) * m1) := by
    calc 2 * (14 * m1) * (21 * (B + 1)) = (28 * m1) * (21 * (B + 1)) := by rw [← Nat.mul_assoc 2 14 m1]
      _ = 28 * (21 * ((B + 1) * m1)) := by
            rw [Nat.mul_assoc 28, Nat.mul_comm m1 (21 * (B + 1)), Nat.mul_assoc 21]
      _ = 588 * ((B + 1) * m1) := by rw [← Nat.mul_assoc 28 21]
  have ha2 : (14 * m1) * (14 * m1) = 196 * (m1 * m1) := by
    calc (14 * m1) * (14 * m1) = 14 * (m1 * (14 * m1)) := Nat.mul_assoc _ _ _
      _ = 14 * (14 * (m1 * m1)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm m1 14, Nat.mul_assoc]
      _ = 196 * (m1 * m1) := by rw [← Nat.mul_assoc]
  have hb2 : (21 * (B + 1)) * (21 * (B + 1)) = 441 * ((B + 1) * B) + 441 * (B + 1) := by
    calc (21 * (B + 1)) * (21 * (B + 1)) = 21 * (21 * ((B + 1) * (B + 1))) := by
            rw [Nat.mul_assoc 21 (B + 1), Nat.mul_comm (B + 1) (21 * (B + 1)), Nat.mul_assoc 21]
      _ = 441 * ((B + 1) * (B + 1)) := by rw [← Nat.mul_assoc 21 21]
      _ = 441 * ((B + 1) * B) + 441 * (B + 1) := by rw [Nat.mul_add (B + 1), Nat.mul_one, Nat.mul_add]
  have hkey : 12 * ((B + 1) * m1) ≤ 4 * (m1 * m1) + 9 * ((B + 1) * B) := by omega
  have hcore : 9 * (1 * (B + 1) * (m1 - B)) ≤ m1 * (4 * m1 - 1 * 3 * (B + 1)) := by
    simp only [Nat.one_mul]
    rw [Nat.mul_sub (B + 1), Nat.mul_sub 9, Nat.mul_sub m1]
    have ha : m1 * (4 * m1) = 4 * (m1 * m1) := by rw [← Nat.mul_assoc, Nat.mul_comm m1 4, Nat.mul_assoc]
    have hb : m1 * (3 * (B + 1)) = 3 * ((B + 1) * m1) := by rw [Nat.mul_comm m1, Nat.mul_assoc]
    rw [ha, hb]; omega
  simpa only [Nat.one_mul] using
    scale_quad_step (num := 4) (den := 1) (cT := 9) (cM := m1) (sB := B) (cStep := 3)
      (by omega) h9t (by omega) hcore

/-- `(B + 1) * (m1 - 2 * B + 7 * t) ≤ 4 * t * m1` for `4u` P3 (`B ≥ 130`, `2*B < m1 ≤ 3*B`, `B ≤ 4*t`). -/
private theorem quad_4u_P3 {B m1 t : Nat} (hB : 130 ≤ B) (hlo : 2 * B < m1) (hhi : m1 ≤ 3 * B) (h4t : B ≤ 4 * t) :
    (B + 1) * (m1 - 2 * B + 7 * t) ≤ 4 * t * m1 := by
  have hcore : 4 * (1 * (B + 1) * (m1 - 2 * B)) ≤ B * (4 * m1 - 1 * 7 * (B + 1)) := by
    simp only [Nat.one_mul]
    have hBB : 11 * B ≤ B * B := Nat.mul_le_mul_right B (by omega)
    have h4m : 4 * m1 ≤ 12 * B := by omega
    have hLHS : 4 * ((B + 1) * (m1 - 2 * B)) + 8 * ((B + 1) * B) = 4 * ((B + 1) * m1) := by
      have : 8 * ((B + 1) * B) = 4 * ((B + 1) * (2 * B)) := by
        rw [Nat.mul_comm 2 B, ← Nat.mul_assoc (B + 1) B 2, Nat.mul_comm ((B + 1) * B) 2, ← Nat.mul_assoc 4 2]
      rw [this, ← Nat.mul_add 4, ← Nat.mul_add (B + 1), Nat.sub_add_cancel (by omega)]
    have hRHS : B * (4 * m1 - 7 * (B + 1)) + 7 * ((B + 1) * B) = 4 * (B * m1) := by
      have : 7 * ((B + 1) * B) = B * (7 * (B + 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm _ B]
      rw [this, ← Nat.mul_add, Nat.sub_add_cancel (by omega), ← Nat.mul_assoc, Nat.mul_comm B 4, Nat.mul_assoc]
    have h4Bm : 4 * ((B + 1) * m1) = 4 * (B * m1) + 4 * m1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have h8BB : 8 * ((B + 1) * B) = 7 * ((B + 1) * B) + B * B + B := by
      have h1 : (B + 1) * B = B * B + B := by rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  simpa only [Nat.one_mul] using
    scale_quad_step (num := 4) (den := 1) (cT := 4) (cM := B) (sB := 2 * B) (cStep := 7)
      (by omega) h4t (by omega) hcore

/-- `5 * (B + 1) * (m1 - B + 3 * t) ≤ 18 * t * m1` for `18/5 u` P1 (`B ≥ 378`, `B + 1 ≤ m1`, `29*m1 ≤ 200*t`). -/
private theorem quad_18_5_P1 {B m1 t : Nat} (hB : 378 ≤ B) (hBm : B + 1 ≤ m1) (h200t : 29 * m1 ≤ 200 * t) :
    5 * (B + 1) * (m1 - B + 3 * t) ≤ 18 * t * m1 := by
  have hsq := two_mul_le_sq_add_sq (1044 * m1) (1435 * (B + 1))
  have hc1 : 2 * 1044 * 1435 = 2996280 := by decide
  have hc2 : 1044 * 1044 = 1089936 := by decide
  have hc3 : 1435 * 1435 = 2059225 := by decide
  have hL : 2 * (1044 * m1) * (1435 * (B + 1)) = 2996280 * ((B + 1) * m1) := by
    calc 2 * (1044 * m1) * (1435 * (B + 1))
        = (2 * 1044) * (m1 * (1435 * (B + 1))) := by rw [← Nat.mul_assoc 2 1044, Nat.mul_assoc]
      _ = (2 * 1044) * (1435 * ((B + 1) * m1)) := congrArg ((2 * 1044) * ·) (by rw [Nat.mul_comm m1, Nat.mul_assoc])
      _ = (2 * 1044 * 1435) * ((B + 1) * m1) := by rw [← Nat.mul_assoc]
      _ = 2996280 * ((B + 1) * m1) := by rw [hc1]
  have hR1 : (1044 * m1) * (1044 * m1) = 1089936 * (m1 * m1) := by
    calc (1044 * m1) * (1044 * m1) = 1044 * (m1 * (1044 * m1)) := Nat.mul_assoc _ _ _
      _ = 1044 * (1044 * (m1 * m1)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm m1 1044, Nat.mul_assoc]
      _ = (1044 * 1044) * (m1 * m1) := by rw [← Nat.mul_assoc]
      _ = 1089936 * (m1 * m1) := by rw [hc2]
  have hR2 : (1435 * (B + 1)) * (1435 * (B + 1)) ≤ 2088000 * ((B + 1) * B) := by
    have h1 : 2059225 * (B + 1) ≤ 2088000 * B := by omega
    have h2 := Nat.mul_le_mul_left (B + 1) h1
    have hA : (1435 * (B + 1)) * (1435 * (B + 1)) = (B + 1) * (2059225 * (B + 1)) := by
      calc (1435 * (B + 1)) * (1435 * (B + 1)) = (B + 1) * (1435 * (1435 * (B + 1))) := by
              rw [Nat.mul_comm 1435 (B + 1), Nat.mul_assoc]
        _ = (B + 1) * ((1435 * 1435) * (B + 1)) := congrArg ((B + 1) * ·) (Nat.mul_assoc 1435 1435 (B + 1)).symm
        _ = (B + 1) * (2059225 * (B + 1)) := by rw [hc3]
    have hB' : 2088000 * ((B + 1) * B) = (B + 1) * (2088000 * B) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2088000 (B + 1), Nat.mul_assoc]
    rw [hA, hB']; exact h2
  have hkey : 1435 * ((B + 1) * m1) ≤ 522 * (m1 * m1) + 1000 * ((B + 1) * B) := by omega
  have hcore : 200 * (5 * (B + 1) * (m1 - B)) ≤ (29 * m1) * (18 * m1 - 5 * 3 * (B + 1)) := by
    have hLHS : 200 * (5 * (B + 1) * (m1 - B)) = 1000 * ((B + 1) * m1) - 1000 * ((B + 1) * B) := by
      rw [Nat.mul_assoc 5 (B + 1), ← Nat.mul_assoc 200 5, Nat.mul_sub (B + 1), Nat.mul_sub 1000]
    have hRHS : (29 * m1) * (18 * m1 - 5 * 3 * (B + 1)) = 522 * (m1 * m1) - 435 * ((B + 1) * m1) := by
      rw [Nat.mul_sub]
      have ha : (29 * m1) * (18 * m1) = 522 * (m1 * m1) := by
        calc (29 * m1) * (18 * m1) = 29 * (m1 * (18 * m1)) := Nat.mul_assoc _ _ _
          _ = 29 * (18 * (m1 * m1)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm m1 18, Nat.mul_assoc]
          _ = 522 * (m1 * m1) := by rw [← Nat.mul_assoc]
      have hb : (29 * m1) * (5 * 3 * (B + 1)) = 435 * ((B + 1) * m1) := by
        calc (29 * m1) * (15 * (B + 1)) = 29 * (m1 * (15 * (B + 1))) := Nat.mul_assoc _ _ _
          _ = 29 * (15 * ((B + 1) * m1)) := by congr 1; rw [Nat.mul_comm m1, Nat.mul_assoc]
          _ = 435 * ((B + 1) * m1) := by rw [← Nat.mul_assoc]
      rw [ha, hb]
    rw [hLHS, hRHS]; omega
  exact scale_quad_step (num := 18) (den := 5) (cT := 200) (cM := 29 * m1) (sB := B) (cStep := 3)
    (by omega) h200t (by omega) hcore

/-- `5 * (B + 1) * (m1 - B + 3 * t) ≤ 18 * t * m1` for `18/5 u` P2/P3 (`B ≥ 378`, `B + 1 ≤ m1 ≤ 3 * B`, `13*B ≤ 50*t`). -/
private theorem quad_18_5_ko3 {B m1 t : Nat} (hB : 378 ≤ B) (hBm : B + 1 ≤ m1) (hm3B : m1 ≤ 3 * B)
    (h50t : 13 * B ≤ 50 * t) :
    5 * (B + 1) * (m1 - B + 3 * t) ≤ 18 * t * m1 := by
  have hcore : 50 * (5 * (B + 1) * (m1 - B)) ≤ (13 * B) * (18 * m1 - 5 * 3 * (B + 1)) := by
    have hstep1 : (16 * B + 250) * m1 ≤ (16 * B + 250) * (3 * B) := Nat.mul_le_mul_left _ hm3B
    have hBB : 695 * B ≤ 7 * (B * B) := by
      have h1 : 100 * B ≤ B * B := Nat.mul_le_mul_right B (by omega)
      have h2 : 7 * (100 * B) ≤ 7 * (B * B) := Nat.mul_le_mul_left 7 h1
      omega
    have hstep2 : (16 * B + 250) * (3 * B) ≤ 55 * (B * B) + 55 * B := by
      have hmul : (16 * B + 250) * (3 * B) = 48 * (B * B) + 750 * B := by
        rw [Nat.add_mul]
        have ha : (16 * B) * (3 * B) = 48 * (B * B) := by
          calc (16 * B) * (3 * B) = 16 * (B * (3 * B)) := Nat.mul_assoc _ _ _
            _ = 16 * (3 * (B * B)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm B 3, Nat.mul_assoc]
            _ = 48 * (B * B) := by rw [← Nat.mul_assoc]
        have hb : 250 * (3 * B) = 750 * B := by rw [← Nat.mul_assoc]
        rw [ha, hb]
      omega
    have hkey : 16 * (B * m1) + 250 * m1 ≤ 55 * (B * B) + 55 * B := by
      have h0 : (16 * B + 250) * m1 = 16 * (B * m1) + 250 * m1 := by rw [Nat.add_mul, Nat.mul_assoc]
      rw [← h0]; exact Nat.le_trans hstep1 hstep2
    have hLHS : 50 * (5 * (B + 1) * (m1 - B)) = 250 * (B * m1) + 250 * m1 - (250 * (B * B) + 250 * B) := by
      rw [Nat.mul_assoc 5 (B + 1), ← Nat.mul_assoc 50 5, Nat.mul_sub (B + 1), Nat.mul_sub 250]
      have h1 : 250 * ((B + 1) * m1) = 250 * (B * m1) + 250 * m1 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      have h2 : 250 * ((B + 1) * B) = 250 * (B * B) + 250 * B := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      rw [h1, h2]
    have hRHS : (13 * B) * (18 * m1 - 5 * 3 * (B + 1)) = 234 * (B * m1) - (195 * (B * B) + 195 * B) := by
      rw [Nat.mul_sub]
      have ha : (13 * B) * (18 * m1) = 234 * (B * m1) := by
        calc (13 * B) * (18 * m1) = 13 * (B * (18 * m1)) := Nat.mul_assoc _ _ _
          _ = 13 * (18 * (B * m1)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm B 18, Nat.mul_assoc]
          _ = 234 * (B * m1) := by rw [← Nat.mul_assoc]
      have hb : (13 * B) * (5 * 3 * (B + 1)) = 195 * (B * B) + 195 * B := by
        calc (13 * B) * (15 * (B + 1)) = 13 * (B * (15 * (B + 1))) := Nat.mul_assoc _ _ _
          _ = 13 * (15 * (B * (B + 1))) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm B 15, Nat.mul_assoc]
          _ = 195 * (B * B + B) := by rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
          _ = 195 * (B * B) + 195 * B := by rw [Nat.mul_add]
      rw [ha, hb]
    rw [hLHS, hRHS]; omega
  exact scale_quad_step (num := 18) (den := 5) (cT := 50) (cM := 13 * B) (sB := B) (cStep := 3)
    (by omega) h50t (by omega) hcore

/-- `5 * (B + 1) * (m1 - 2 * B + 7 * t) ≤ 18 * t * m1` for `18/5 u` P3 (`B ≥ 378`, `2*B < m1`, `25*m1 ≤ 67*B`, `13*B ≤ 50*t`). -/
private theorem quad_18_5_P3_low {B m1 t : Nat} (hB : 378 ≤ B) (hlo : 2 * B < m1) (hhi : 25 * m1 ≤ 67 * B)
    (h50t : 13 * B ≤ 50 * t) :
    5 * (B + 1) * (m1 - 2 * B + 7 * t) ≤ 18 * t * m1 := by
  have hcore : 50 * (5 * (B + 1) * (m1 - 2 * B)) ≤ (13 * B) * (18 * m1 - 5 * 7 * (B + 1)) := by
    have hstep1 : (16 * B + 250) * (25 * m1) ≤ (16 * B + 250) * (67 * B) :=
      Nat.mul_le_mul_left _ hhi
    have hBB : 15625 * B ≤ 53 * (B * B) := by
      have h1 : 300 * B ≤ B * B := Nat.mul_le_mul_right B (by omega)
      have h2 : 53 * (300 * B) ≤ 53 * (B * B) := Nat.mul_le_mul_left 53 h1
      omega
    have hstep2 : (16 * B + 250) * (67 * B) ≤ 1125 * (B * B) + 1125 * B := by
      have hmul : (16 * B + 250) * (67 * B) = 1072 * (B * B) + 16750 * B := by
        rw [Nat.add_mul]
        have ha : (16 * B) * (67 * B) = 1072 * (B * B) := by
          calc (16 * B) * (67 * B) = 16 * (B * (67 * B)) := Nat.mul_assoc _ _ _
            _ = 16 * (67 * (B * B)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm B 67, Nat.mul_assoc]
            _ = 1072 * (B * B) := by rw [← Nat.mul_assoc]
        have hb : 250 * (67 * B) = 16750 * B := by rw [← Nat.mul_assoc]
        rw [ha, hb]
      omega
    have h25 : 25 * (16 * (B * m1) + 250 * m1) ≤ 1125 * (B * B) + 1125 * B := by
      have h0 : 25 * (16 * (B * m1) + 250 * m1) = (16 * B + 250) * (25 * m1) := by
        calc 25 * (16 * (B * m1) + 250 * m1) = 25 * ((16 * B + 250) * m1) := by rw [Nat.add_mul, Nat.mul_assoc]
          _ = (16 * B + 250) * (25 * m1) := by rw [Nat.mul_comm 25, Nat.mul_assoc, Nat.mul_comm m1 25]
      rw [h0]; exact Nat.le_trans hstep1 hstep2
    have hkey : 16 * (B * m1) + 250 * m1 ≤ 45 * (B * B) + 45 * B := by omega
    have hLHS : 50 * (5 * (B + 1) * (m1 - 2 * B)) = 250 * (B * m1) + 250 * m1 - (500 * (B * B) + 500 * B) := by
      rw [Nat.mul_assoc 5 (B + 1), ← Nat.mul_assoc 50 5, Nat.mul_sub (B + 1), Nat.mul_sub 250]
      have h1 : 250 * ((B + 1) * m1) = 250 * (B * m1) + 250 * m1 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      have h2 : 250 * ((B + 1) * (2 * B)) = 500 * (B * B) + 500 * B := by
        calc 250 * ((B + 1) * (2 * B)) = 250 * (2 * ((B + 1) * B)) := by
                congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 2, Nat.mul_assoc]
          _ = 500 * (B * B + B) := by rw [← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
          _ = 500 * (B * B) + 500 * B := by rw [Nat.mul_add]
      rw [h1, h2]
    have hRHS : (13 * B) * (18 * m1 - 5 * 7 * (B + 1)) = 234 * (B * m1) - (455 * (B * B) + 455 * B) := by
      rw [Nat.mul_sub]
      have ha : (13 * B) * (18 * m1) = 234 * (B * m1) := by
        calc (13 * B) * (18 * m1) = 13 * (B * (18 * m1)) := Nat.mul_assoc _ _ _
          _ = 13 * (18 * (B * m1)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm B 18, Nat.mul_assoc]
          _ = 234 * (B * m1) := by rw [← Nat.mul_assoc]
      have hb : (13 * B) * (5 * 7 * (B + 1)) = 455 * (B * B) + 455 * B := by
        calc (13 * B) * (35 * (B + 1)) = 13 * (B * (35 * (B + 1))) := Nat.mul_assoc _ _ _
          _ = 13 * (35 * (B * (B + 1))) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm B 35, Nat.mul_assoc]
          _ = 455 * (B * B + B) := by rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
          _ = 455 * (B * B) + 455 * B := by rw [Nat.mul_add]
      rw [ha, hb]
    rw [hLHS, hRHS]; omega
  exact scale_quad_step (num := 18) (den := 5) (cT := 50) (cM := 13 * B) (sB := 2 * B) (cStep := 7)
    (by omega) h50t (by omega) hcore

/-! ### Helper: Either Strip `gcd(d, t) > 1` or Obtain `Z < t` with `t ∣ r1 + Z * d` -/

private theorem strip_or_coprime {p B num den a d g0 t : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hBp : B < p)
    (ht2 : 2 ≤ t) (ht_leB : t ≤ B) (ht_cop105 : Nat.gcd t 105 = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hx_neg : (g0 * a) % (105 * p) + d = 105 * p)
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer (105 * p) g1 →
      (g1 * a) % (105 * p) + d' = 105 * p →
      ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p)) :
    (∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p)) ∨
    Nat.gcd d t = 1 := by
  by_cases hcop : Nat.gcd d t = 1
  · exact Or.inr hcop
  · left
    let g := Nat.gcd d t
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left t (by omega)
    have hg2 : 2 ≤ g := by omega
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d t
    have hg_dvd_t : g ∣ t := Nat.gcd_dvd_right d t
    have hg_leB : g ≤ B := Nat.le_trans (Nat.le_of_dvd (by omega) hg_dvd_t) ht_leB
    have hg_cop105 : Nat.gcd g 105 = 1 := by
      have hdvd : Nat.gcd g 105 ∣ Nat.gcd t 105 :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left g 105) hg_dvd_t) (Nat.gcd_dvd_right g 105)
      rw [ht_cop105] at hdvd; exact Nat.eq_one_of_dvd_one hdvd
    have hg_cop_u : Nat.gcd g (105 * p) = 1 :=
      coprime_105p_of_lt_p_105s hp (by omega) (by omega) hg_cop105
    have hst_g : IsStabilizer (105 * p) (g % (105 * p)) := by
      rw [Nat.mod_eq_of_lt (by omega : g < 105 * p)]
      exact hstab g (by omega) hg_leB hg_cop_u
    rcases strip_divisor_105s (by omega) hd1 hg2 hg_dvd_d hst_g0 hst_g hx_neg with
      ⟨g1, hsg1, hg1, hd'1, hd'lt⟩
    exact hrec (d / g) hd'1 hd'lt g1 hsg1 hg1

private theorem strip_or_exists_Z {p B num den a d g0 t : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hBp : B < p)
    (ht2 : 2 ≤ t) (ht_leB : t ≤ B) (ht_cop105 : Nat.gcd t 105 = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hx_neg : (g0 * a) % (105 * p) + d = 105 * p)
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer (105 * p) g1 →
      (g1 * a) % (105 * p) + d' = 105 * p →
      ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p)) :
    (∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p)) ∨
    (∃ Z, Z < t ∧ t ∣ (105 * p) % d + Z * d) := by
  rcases strip_or_coprime hp hp11 hBp ht2 ht_leB ht_cop105 hstab hst_g0 hd1 hx_neg hrec with h | hcop
  · exact Or.inl h
  · exact Or.inr (exists_Z_of_coprime_t ht2 hcop)

/-! ### Zone 2 Solver for `4 * u` (`B ≥ 130`, `num = 4, den = 1`) -/

private theorem solve_zone2_105_four_u {p B a d g0 : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hB130 : 130 ≤ B) (hBp : B < p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr1_pos : 1 ≤ (105 * p) % d)
    (hBd_lt : (B + 1) * d < 105 * p) (hu_le3Bd : 105 * p ≤ 3 * B * d)
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p)
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer (105 * p) g1 →
      (g1 * a) % (105 * p) + d' = 105 * p →
      ∃ g, IsStabilizer (105 * p) g ∧ 1 * (B + 1) * ((g * a) % (105 * p)) ≤ 4 * (105 * p)) :
    ∃ g, IsStabilizer (105 * p) g ∧ 1 * (B + 1) * ((g * a) % (105 * p)) ≤ 4 * (105 * p) := by
  let u := 105 * p
  let m1 := u / d
  let r1 := u % d
  have hu_eq : u = 105 * p := rfl
  have hm1_eq : m1 = (105 * p) / d := rfl
  have hdiv : d * m1 + r1 = u := Nat.div_add_mod u d
  have hr1_lt : r1 < d := Nat.mod_lt u (by omega)
  have hm1_ge : B + 1 ≤ m1 := by
    by_cases h : m1 < B + 1
    · have : (m1 + 1) * d ≤ (B + 1) * d := Nat.mul_le_mul_right d h
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
    · omega
  have hm1_le3B : m1 ≤ 3 * B := by
    by_cases h : 3 * B < m1
    · have : (3 * B + 1) * d ≤ m1 * d := Nat.mul_le_mul_right d h
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
    · omega
  by_cases hP1 : 7 * m1 ≤ 12 * B
  · rcases exists_t_4u_P1 (by omega : 131 ≤ m1) with ⟨t, ht2, ht_odd, ht_cop, h8t, h6t⟩
    have ht_leB : t ≤ B := by omega
    rcases strip_or_exists_Z hp hp11 hBp ht2 ht_leB ht_cop hstab hst_g0 hd1 hx_neg hrec with
      hwin | ⟨Z, hZ_lt, hZ_dvd⟩
    · exact hwin
    · have hrun : ∀ k, k < 6 → m1 ≤ B + Z + k * t → (1 ≤ k → B + Z + (k - 1) * t < m1) →
          ∃ g, IsStabilizer (105 * p) g ∧ 1 * (B + 1) * ((g * a) % (105 * p)) ≤ 4 * (105 * p) := by
        intro k hk6 hkle hkgt
        have hchk : checkTemplate105 2 1 0 (k + 3) (k + 1) 6 = true :=
          List.all_eq_true.mp chk_4u_P1_all k (List.mem_range.mpr hk6)
        refine solve_zone2_of_template 2 1 0 (k + 3) (k + 1) 6 hchk hp hp11 hBp ht2 ht_leB ht_odd ht_cop
          hstab hst_g0 hd1 hd_odd hr1_pos hx_neg hZ_lt hZ_dvd ?_ ?_ ?_ ?_ ?_ ?_ hrec
        · intro h; omega
        · intro h; omega
        · intro _; rw [← hm1_eq, Nat.zero_mul, Nat.add_zero]; omega
        · intro _; refine ⟨by omega, fun _ => ?_⟩
          rw [← hm1_eq, show k + 3 - 1 = k + 2 by omega]
          by_cases hk0 : k = 0
          · subst hk0; simp only [Nat.zero_add]
            refine ⟨by omega, ?_⟩
            have h1' : 1 * (B + 1) * (Z + 2 * t + 1) ≤ (B + 1) * (3 * t) := by
              rw [Nat.one_mul]; exact Nat.mul_le_mul_left _ (by omega)
            have h2' : (B + 1) * (3 * t) ≤ m1 * (3 * t) := Nat.mul_le_mul_right _ (by omega)
            have h3' : m1 * (3 * t) ≤ 4 * t * m1 := by
              have : m1 * (3 * t) = 3 * (t * m1) := by rw [Nat.mul_comm, Nat.mul_assoc]
              have : 3 * (t * m1) ≤ 4 * (t * m1) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.mul_assoc 4 t m1]; omega
            exact Nat.le_trans h1' (Nat.le_trans h2' h3')
          · have hprev := hkgt (by omega)
            have hZbound : Z + (k + 2) * t + 1 ≤ m1 - B + 3 * t := by
              have : (k + 2) * t = (k - 1) * t + 3 * t := by
                rw [← Nat.add_mul]; congr 1; omega
              omega
            refine ⟨by omega, ?_⟩
            rw [Nat.one_mul]
            exact Nat.le_trans (Nat.mul_le_mul_left _ hZbound) (quad_4u_P1 hB130 hm1_ge h8t)
        · intro _; rw [← hm1_eq]; refine ⟨by omega, ?_⟩
          have : (k + 1) * t = k * t + t := by rw [Nat.add_mul, Nat.one_mul]
          omega
        · intro _; rw [← hm1_eq]; refine ⟨by omega, by omega, ?_⟩
          have h1' : 1 * (B + 1) * (Z + (6 - 1) * t + 1) ≤ (B + 1) * (6 * t) := by
            rw [Nat.one_mul]; exact Nat.mul_le_mul_left _ (by omega)
          have h2' : (B + 1) * (6 * t) ≤ m1 * (6 * t) := Nat.mul_le_mul_right _ (by omega)
          have h3' : m1 * (6 * t) ≤ 2 * 4 * t * m1 := by
            have : m1 * (6 * t) = 6 * (t * m1) := by rw [Nat.mul_comm, Nat.mul_assoc]
            have : 2 * 4 * t * m1 = 8 * (t * m1) := by rw [Nat.mul_assoc 8 t m1]
            have : 6 * (t * m1) ≤ 8 * (t * m1) := Nat.mul_le_mul_right _ (by omega)
            omega
          exact Nat.le_trans h1' (Nat.le_trans h2' h3')
      by_cases h0 : m1 ≤ B + Z + 0 * t
      · exact hrun 0 (by omega) h0 (by omega)
      · by_cases h1 : m1 ≤ B + Z + 1 * t
        · exact hrun 1 (by omega) h1 (by omega)
        · by_cases h2 : m1 ≤ B + Z + 2 * t
          · exact hrun 2 (by omega) h2 (by omega)
          · by_cases h3 : m1 ≤ B + Z + 3 * t
            · exact hrun 3 (by omega) h3 (by omega)
            · by_cases h4 : m1 ≤ B + Z + 4 * t
              · exact hrun 4 (by omega) h4 (by omega)
              · exact hrun 5 (by omega) (by omega) (by omega)
  · by_cases hP2 : m1 ≤ 2 * B
    · rcases exists_t_4u_P2 (by omega : 223 ≤ m1) with ⟨t, ht2, ht_odd, ht_cop, h9t, h7t⟩
      have ht_leB : t ≤ B := by omega
      rcases strip_or_exists_Z hp hp11 hBp ht2 ht_leB ht_cop hstab hst_g0 hd1 hx_neg hrec with
        hwin | ⟨Z, hZ_lt, hZ_dvd⟩
      · exact hwin
      · have hrun : ∀ k, 1 ≤ k → k ≤ 6 → m1 ≤ B + Z + k * t → B + Z + (k - 1) * t < m1 →
            ∃ g, IsStabilizer (105 * p) g ∧ 1 * (B + 1) * ((g * a) % (105 * p)) ≤ 4 * (105 * p) := by
          intro k hk1 hk6 hkle hkgt
          have hchk : checkTemplate105 2 1 1 (k + 3) (k + 1) 7 = true := by
            have h := List.all_eq_true.mp chk_4u_P2_all (k - 1) (List.mem_range.mpr (by omega))
            rwa [show k - 1 + 4 = k + 3 by omega, show k - 1 + 2 = k + 1 by omega] at h
          refine solve_zone2_of_template 2 1 1 (k + 3) (k + 1) 7 hchk hp hp11 hBp ht2 ht_leB ht_odd ht_cop
            hstab hst_g0 hd1 hd_odd hr1_pos hx_neg hZ_lt hZ_dvd ?_ ?_ ?_ ?_ ?_ ?_ hrec
          · intro h; omega
          · intro h; omega
          · intro _; rw [← hm1_eq, Nat.one_mul]; omega
          · intro _; refine ⟨by omega, fun _ => ?_⟩
            rw [← hm1_eq, show k + 3 - 1 = k + 2 by omega]
            have hZbound : Z + (k + 2) * t + 1 ≤ m1 - B + 3 * t := by
              have : (k + 2) * t = (k - 1) * t + 3 * t := by
                rw [← Nat.add_mul]; congr 1; omega
              omega
            refine ⟨by omega, ?_⟩
            rw [Nat.one_mul]
            exact Nat.le_trans (Nat.mul_le_mul_left _ hZbound) (quad_4u_P2 hB130 (by omega) h9t)
          · intro _; rw [← hm1_eq]; refine ⟨by omega, ?_⟩
            have : (k + 1) * t = k * t + t := by rw [Nat.add_mul, Nat.one_mul]
            omega
          · intro _; rw [← hm1_eq]; refine ⟨by omega, by omega, ?_⟩
            have h1' : 1 * (B + 1) * (Z + (7 - 1) * t + 1) ≤ (B + 1) * (7 * t) := by
              rw [Nat.one_mul]; exact Nat.mul_le_mul_left _ (by omega)
            have h2' : (B + 1) * (7 * t) ≤ m1 * (7 * t) := Nat.mul_le_mul_right _ (by omega)
            have h3' : m1 * (7 * t) ≤ 2 * 4 * t * m1 := by
              have : m1 * (7 * t) = 7 * (t * m1) := by rw [Nat.mul_comm, Nat.mul_assoc]
              have : 2 * 4 * t * m1 = 8 * (t * m1) := by rw [Nat.mul_assoc 8 t m1]
              have : 7 * (t * m1) ≤ 8 * (t * m1) := Nat.mul_le_mul_right _ (by omega)
              omega
            exact Nat.le_trans h1' (Nat.le_trans h2' h3')
        by_cases h1 : m1 ≤ B + Z + 1 * t
        · exact hrun 1 (by omega) (by omega) h1 (by omega)
        · by_cases h2 : m1 ≤ B + Z + 2 * t
          · exact hrun 2 (by omega) (by omega) h2 (by omega)
          · by_cases h3 : m1 ≤ B + Z + 3 * t
            · exact hrun 3 (by omega) (by omega) h3 (by omega)
            · by_cases h4 : m1 ≤ B + Z + 4 * t
              · exact hrun 4 (by omega) (by omega) h4 (by omega)
              · by_cases h5 : m1 ≤ B + Z + 5 * t
                · exact hrun 5 (by omega) (by omega) h5 (by omega)
                · exact hrun 6 (by omega) (by omega) (by omega) (by omega)
    · rcases exists_t_4u_P3 hB130 with ⟨t, ht2, ht_odd, ht_cop, h4t, h7t⟩
      have ht_leB : t ≤ B := by omega
      rcases strip_or_exists_Z hp hp11 hBp ht2 ht_leB ht_cop hstab hst_g0 hd1 hx_neg hrec with
        hwin | ⟨Z, hZ_lt, hZ_dvd⟩
      · exact hwin
      · have hrun : ∀ ke ko, ke < 5 → (ko = ke + 3 ∨ ko = ke + 4) →
            m1 ≤ 2 * B + Z + ke * t → (1 ≤ ke → 2 * B + Z + (ke - 1) * t < m1) →
            m1 ≤ B + Z + ko * t →
            ∃ g, IsStabilizer (105 * p) g ∧ 1 * (B + 1) * ((g * a) % (105 * p)) ≤ 4 * (105 * p) := by
          intro ke ko hke5 hko hkele hkegt hkole
          have hchk : checkTemplate105 0 (ke + 7) (ke + 1) (ke + 7) (ko + 1) (ke + 7) = true := by
            have h := List.all_eq_true.mp chk_4u_P3_all ke (List.mem_range.mpr hke5)
            simp only [Bool.and_eq_true] at h
            rcases hko with rfl | rfl
            · exact h.1
            · exact h.2
          have hbound_hi : Z + (ke + 6) * t < m1 ∧ 1 * (B + 1) * (Z + (ke + 6) * t + 1) ≤ 4 * t * m1 := by
            by_cases hke0 : ke = 0
            · subst hke0; simp only [Nat.zero_add]
              refine ⟨by omega, ?_⟩
              have h1' : 1 * (B + 1) * (Z + 6 * t + 1) ≤ (B + 1) * (7 * t) := by
                rw [Nat.one_mul]; exact Nat.mul_le_mul_left _ (by omega)
              have h2' : (B + 1) * (7 * t) ≤ 4 * t * m1 := by
                have hA : 7 * (B + 1) ≤ 4 * m1 := by omega
                have hB' := Nat.mul_le_mul_right t hA
                have hL : (B + 1) * (7 * t) = (7 * (B + 1)) * t := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 7]
                have hR : 4 * t * m1 = (4 * m1) * t := by rw [Nat.mul_assoc, Nat.mul_comm t m1, ← Nat.mul_assoc]
                rw [hL, hR]; exact hB'
              exact Nat.le_trans h1' h2'
            · have hprev := hkegt (by omega)
              have hZbound : Z + (ke + 6) * t + 1 ≤ m1 - 2 * B + 7 * t := by
                have : (ke + 6) * t = (ke - 1) * t + 7 * t := by
                  rw [← Nat.add_mul]; congr 1; omega
                omega
              refine ⟨by omega, ?_⟩
              rw [Nat.one_mul]
              exact Nat.le_trans (Nat.mul_le_mul_left _ hZbound) (quad_4u_P3 hB130 (by omega) hm1_le3B h4t)
          refine solve_zone2_of_template 0 (ke + 7) (ke + 1) (ke + 7) (ko + 1) (ke + 7) hchk hp hp11 hBp
            ht2 ht_leB ht_odd ht_cop hstab hst_g0 hd1 hd_odd hr1_pos hx_neg hZ_lt hZ_dvd ?_ ?_ ?_ ?_ ?_ ?_ hrec
          · intro _; rw [← hm1_eq, Nat.zero_mul, Nat.add_zero]; omega
          · intro _; refine ⟨by omega, fun _ => ?_⟩
            rw [← hm1_eq, show ke + 7 - 1 = ke + 6 by omega]; exact hbound_hi
          · intro _; rw [← hm1_eq]
            have : (ke + 1) * t = ke * t + t := by rw [Nat.add_mul, Nat.one_mul]
            omega
          · intro _; refine ⟨by omega, fun _ => ?_⟩
            rw [← hm1_eq, show ke + 7 - 1 = ke + 6 by omega]; exact hbound_hi
          · intro _; rw [← hm1_eq]; refine ⟨by omega, ?_⟩
            have : (ko + 1) * t = ko * t + t := by rw [Nat.add_mul, Nat.one_mul]
            omega
          · intro _; rw [← hm1_eq, show ke + 7 - 1 = ke + 6 by omega]
            refine ⟨by omega, hbound_hi.1, ?_⟩
            have : 4 * t * m1 ≤ 2 * 4 * t * m1 := Nat.mul_le_mul_right m1 (Nat.mul_le_mul_right t (by omega))
            exact Nat.le_trans hbound_hi.2 this
        have hpick : ∀ ke, ke < 5 → m1 ≤ 2 * B + Z + ke * t → (1 ≤ ke → 2 * B + Z + (ke - 1) * t < m1) →
            ∃ g, IsStabilizer (105 * p) g ∧ 1 * (B + 1) * ((g * a) % (105 * p)) ≤ 4 * (105 * p) := by
          intro ke hke5 hkele hkegt
          by_cases hko3 : m1 ≤ B + Z + (ke + 3) * t
          · exact hrun ke (ke + 3) hke5 (Or.inl rfl) hkele hkegt hko3
          · have hko4 : m1 ≤ B + Z + (ke + 4) * t := by
              have : (ke + 4) * t = ke * t + 4 * t := Nat.add_mul ke 4 t
              omega
            exact hrun ke (ke + 4) hke5 (Or.inr rfl) hkele hkegt hko4
        by_cases h0 : m1 ≤ 2 * B + Z + 0 * t
        · exact hpick 0 (by omega) h0 (by omega)
        · by_cases h1 : m1 ≤ 2 * B + Z + 1 * t
          · exact hpick 1 (by omega) h1 (by omega)
          · by_cases h2 : m1 ≤ 2 * B + Z + 2 * t
            · exact hpick 2 (by omega) h2 (by omega)
            · by_cases h3 : m1 ≤ 2 * B + Z + 3 * t
              · exact hpick 3 (by omega) h3 (by omega)
              · exact hpick 4 (by omega) (by omega) (by omega)

/-! ### Zone 2 Solver for `(18 / 5) * u` (`B ≥ 378`, `num = 18, den = 5`) -/

private theorem solve_zone2_105_18_5 {p B a d g0 : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hB378 : 378 ≤ B) (hBp : B < p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr1_pos : 1 ≤ (105 * p) % d)
    (hBd_lt : (B + 1) * d < 105 * p) (hu_le3Bd : 105 * p ≤ 3 * B * d)
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p)
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer (105 * p) g1 →
      (g1 * a) % (105 * p) + d' = 105 * p →
      ∃ g, IsStabilizer (105 * p) g ∧ 5 * (B + 1) * ((g * a) % (105 * p)) ≤ 18 * (105 * p)) :
    ∃ g, IsStabilizer (105 * p) g ∧ 5 * (B + 1) * ((g * a) % (105 * p)) ≤ 18 * (105 * p) := by
  let u := 105 * p
  let m1 := u / d
  let r1 := u % d
  have hu_eq : u = 105 * p := rfl
  have hm1_eq : m1 = (105 * p) / d := rfl
  have hdiv : d * m1 + r1 = u := Nat.div_add_mod u d
  have hr1_lt : r1 < d := Nat.mod_lt u (by omega)
  have hm1_ge : B + 1 ≤ m1 := by
    by_cases h : m1 < B + 1
    · have : (m1 + 1) * d ≤ (B + 1) * d := Nat.mul_le_mul_right d h
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
    · omega
  have hm1_le3B : m1 ≤ 3 * B := by
    by_cases h : 3 * B < m1
    · have : (3 * B + 1) * d ≤ m1 * d := Nat.mul_le_mul_right d h
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
    · omega
  by_cases hP1 : 7 * m1 ≤ 12 * B
  · rcases exists_t_18_5_P1 (by omega : 379 ≤ m1) with ⟨t, ht2, ht_odd, ht_cop, h200t, h6t⟩
    have ht_leB : t ≤ B := by omega
    rcases strip_or_exists_Z hp hp11 hBp ht2 ht_leB ht_cop hstab hst_g0 hd1 hx_neg hrec with
      hwin | ⟨Z, hZ_lt, hZ_dvd⟩
    · exact hwin
    · have hrun : ∀ k, k < 6 → m1 ≤ B + Z + k * t → (1 ≤ k → B + Z + (k - 1) * t < m1) →
          ∃ g, IsStabilizer (105 * p) g ∧ 5 * (B + 1) * ((g * a) % (105 * p)) ≤ 18 * (105 * p) := by
        intro k hk6 hkle hkgt
        have hchk : checkTemplate105 2 1 0 (k + 3) (k + 1) 6 = true :=
          List.all_eq_true.mp chk_4u_P1_all k (List.mem_range.mpr hk6)
        refine solve_zone2_of_template 2 1 0 (k + 3) (k + 1) 6 hchk hp hp11 hBp ht2 ht_leB ht_odd ht_cop
          hstab hst_g0 hd1 hd_odd hr1_pos hx_neg hZ_lt hZ_dvd ?_ ?_ ?_ ?_ ?_ ?_ hrec
        · intro h; omega
        · intro h; omega
        · intro _; rw [← hm1_eq, Nat.zero_mul, Nat.add_zero]; omega
        · intro _; refine ⟨by omega, fun _ => ?_⟩
          rw [← hm1_eq, show k + 3 - 1 = k + 2 by omega]
          by_cases hk0 : k = 0
          · subst hk0; simp only [Nat.zero_add]
            refine ⟨by omega, ?_⟩
            have h1' : 5 * (B + 1) * (Z + 2 * t + 1) ≤ 5 * (B + 1) * (3 * t) :=
              Nat.mul_le_mul_left _ (by omega)
            have h2' : 5 * (B + 1) * (3 * t) ≤ 18 * t * m1 := by
              have hA : 15 * (B + 1) ≤ 18 * m1 := by omega
              have hB' := Nat.mul_le_mul_right t hA
              have hL : 5 * (B + 1) * (3 * t) = (15 * (B + 1)) * t := by
                calc 5 * (B + 1) * (3 * t) = 5 * ((B + 1) * (3 * t)) := Nat.mul_assoc _ _ _
                  _ = 5 * (3 * (B + 1) * t) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 3]
                  _ = (15 * (B + 1)) * t := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
              have hR : 18 * t * m1 = (18 * m1) * t := by rw [Nat.mul_assoc, Nat.mul_comm t m1, ← Nat.mul_assoc]
              rw [hL, hR]; exact hB'
            exact Nat.le_trans h1' h2'
          · have hprev := hkgt (by omega)
            have hZbound : Z + (k + 2) * t + 1 ≤ m1 - B + 3 * t := by
              have : (k + 2) * t = (k - 1) * t + 3 * t := by
                rw [← Nat.add_mul]; congr 1; omega
              omega
            refine ⟨by omega, ?_⟩
            exact Nat.le_trans (Nat.mul_le_mul_left _ hZbound) (quad_18_5_P1 hB378 hm1_ge h200t)
        · intro _; rw [← hm1_eq]; refine ⟨by omega, ?_⟩
          have : (k + 1) * t = k * t + t := by rw [Nat.add_mul, Nat.one_mul]
          omega
        · intro _; rw [← hm1_eq]; refine ⟨by omega, by omega, ?_⟩
          have h1' : 5 * (B + 1) * (Z + (6 - 1) * t + 1) ≤ 5 * (B + 1) * (6 * t) :=
            Nat.mul_le_mul_left _ (by omega)
          have h2' : 5 * (B + 1) * (6 * t) ≤ 2 * 18 * t * m1 := by
            have hA : 30 * (B + 1) ≤ 36 * m1 := by omega
            have hB' := Nat.mul_le_mul_right t hA
            have hL : 5 * (B + 1) * (6 * t) = (30 * (B + 1)) * t := by
              calc 5 * (B + 1) * (6 * t) = 5 * ((B + 1) * (6 * t)) := Nat.mul_assoc _ _ _
                _ = 5 * (6 * (B + 1) * t) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 6]
                _ = (30 * (B + 1)) * t := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
            have hR : 2 * 18 * t * m1 = (36 * m1) * t := by rw [Nat.mul_assoc 36 t m1, Nat.mul_comm t m1, ← Nat.mul_assoc]
            rw [hL, hR]; exact hB'
          exact Nat.le_trans h1' h2'
      by_cases h0 : m1 ≤ B + Z + 0 * t
      · exact hrun 0 (by omega) h0 (by omega)
      · by_cases h1 : m1 ≤ B + Z + 1 * t
        · exact hrun 1 (by omega) h1 (by omega)
        · by_cases h2 : m1 ≤ B + Z + 2 * t
          · exact hrun 2 (by omega) h2 (by omega)
          · by_cases h3 : m1 ≤ B + Z + 3 * t
            · exact hrun 3 (by omega) h3 (by omega)
            · by_cases h4 : m1 ≤ B + Z + 4 * t
              · exact hrun 4 (by omega) h4 (by omega)
              · exact hrun 5 (by omega) (by omega) (by omega)
  · rcases exists_t_18_5_P23 hB378 with ⟨t, ht2, ht_odd, ht_cop, h50t, h25t⟩
    have ht_leB : t ≤ B := by omega
    rcases strip_or_exists_Z hp hp11 hBp ht2 ht_leB ht_cop hstab hst_g0 hd1 hx_neg hrec with
      hwin | ⟨Z, hZ_lt, hZ_dvd⟩
    · exact hwin
    · have hmul_t : ∀ cA cB, cA * (B + 1) ≤ cB * m1 →
          5 * (B + 1) * (cA / 5 * t) ≤ cB * t * m1 := by
        intro cA cB hAB
        have h1 : 5 * (B + 1) * (cA / 5 * t) ≤ (cA * (B + 1)) * t := by
          have : 5 * (cA / 5) ≤ cA := Nat.mul_div_le cA 5
          have hL : 5 * (B + 1) * (cA / 5 * t) = ((5 * (cA / 5)) * (B + 1)) * t := by
            calc 5 * (B + 1) * (cA / 5 * t) = 5 * ((B + 1) * (cA / 5 * t)) := Nat.mul_assoc _ _ _
              _ = 5 * ((cA / 5) * (B + 1) * t) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) (cA / 5)]
              _ = ((5 * (cA / 5)) * (B + 1)) * t := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          rw [hL]; exact Nat.mul_le_mul_right t (Nat.mul_le_mul_right (B + 1) this)
        have hR : cB * t * m1 = (cB * m1) * t := by rw [Nat.mul_assoc, Nat.mul_comm t m1, ← Nat.mul_assoc]
        rw [hR]; exact Nat.le_trans h1 (Nat.mul_le_mul_right t hAB)
      by_cases hP2 : m1 ≤ 2 * B
      · have h6t_win : 5 * (B + 1) * (Z + 5 * t + 1) ≤ 18 * t * m1 :=
          Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 5 * t + 1 ≤ 6 * t by omega))
            (hmul_t 30 18 (by omega))
        have h7t_odd : 5 * (B + 1) * (Z + 6 * t + 1) ≤ 2 * 18 * t * m1 :=
          Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 6 * t + 1 ≤ 7 * t by omega))
            (hmul_t 35 36 (by omega))
        by_cases hk1 : m1 ≤ B + Z + 1 * t
        · refine solve_zone2_of_template 0 6 1 6 2 6 chk_18_5_P2_k1 hp hp11 hBp ht2 ht_leB ht_odd ht_cop
            hstab hst_g0 hd1 hd_odd hr1_pos hx_neg hZ_lt hZ_dvd ?_ ?_ ?_ ?_ ?_ ?_ hrec
          · intro _; rw [← hm1_eq]; omega
          · intro _; rw [← hm1_eq]; exact ⟨by omega, fun _ => ⟨by omega, h6t_win⟩⟩
          · intro _; rw [← hm1_eq]; omega
          · intro _; rw [← hm1_eq]; exact ⟨by omega, fun _ => ⟨by omega, h6t_win⟩⟩
          · intro _; rw [← hm1_eq]; exact ⟨by omega, by omega⟩
          · intro _; rw [← hm1_eq]; exact ⟨by omega, by omega, Nat.le_trans h6t_win (Nat.mul_le_mul_right m1 (Nat.mul_le_mul_right t (by omega)))⟩
        · by_cases hk2 : m1 ≤ B + Z + 2 * t
          · refine solve_zone2_of_template 0 6 1 6 3 6 chk_18_5_P2_k2 hp hp11 hBp ht2 ht_leB ht_odd ht_cop
              hstab hst_g0 hd1 hd_odd hr1_pos hx_neg hZ_lt hZ_dvd ?_ ?_ ?_ ?_ ?_ ?_ hrec
            · intro _; rw [← hm1_eq]; omega
            · intro _; rw [← hm1_eq]; exact ⟨by omega, fun _ => ⟨by omega, h6t_win⟩⟩
            · intro _; rw [← hm1_eq]; omega
            · intro _; rw [← hm1_eq]; exact ⟨by omega, fun _ => ⟨by omega, h6t_win⟩⟩
            · intro _; rw [← hm1_eq]; exact ⟨by omega, by omega⟩
            · intro _; rw [← hm1_eq]; exact ⟨by omega, by omega, Nat.le_trans h6t_win (Nat.mul_le_mul_right m1 (Nat.mul_le_mul_right t (by omega)))⟩
          · by_cases hk3 : m1 ≤ B + Z + 3 * t
            · by_cases hZ6 : Z + 6 * t < m1
              · refine solve_zone2_of_template 0 6 1 6 4 7 chk_18_5_P2_k3a hp hp11 hBp ht2 ht_leB ht_odd ht_cop
                  hstab hst_g0 hd1 hd_odd hr1_pos hx_neg hZ_lt hZ_dvd ?_ ?_ ?_ ?_ ?_ ?_ hrec
                · intro _; rw [← hm1_eq]; omega
                · intro _; rw [← hm1_eq]; exact ⟨by omega, fun _ => ⟨by omega, h6t_win⟩⟩
                · intro _; rw [← hm1_eq]; omega
                · intro _; rw [← hm1_eq]; exact ⟨by omega, fun _ => ⟨by omega, h6t_win⟩⟩
                · intro _; rw [← hm1_eq]; exact ⟨by omega, by omega⟩
                · intro _; rw [← hm1_eq]; exact ⟨by omega, hZ6, h7t_odd⟩
              · refine solve_zone2_of_template 2 1 0 6 4 6 chk_18_5_P2_k3b hp hp11 hBp ht2 ht_leB ht_odd ht_cop
                  hstab hst_g0 hd1 hd_odd hr1_pos hx_neg hZ_lt hZ_dvd ?_ ?_ ?_ ?_ ?_ ?_ hrec
                · intro h; omega
                · intro h; omega
                · intro _; rw [← hm1_eq]; omega
                · intro _; rw [← hm1_eq]; exact ⟨by omega, fun _ => ⟨by omega, h6t_win⟩⟩
                · intro _; rw [← hm1_eq]; exact ⟨by omega, by omega⟩
                · intro _; rw [← hm1_eq]; exact ⟨by omega, by omega, Nat.le_trans h6t_win (Nat.mul_le_mul_right m1 (Nat.mul_le_mul_right t (by omega)))⟩
            · have hk4_win : 5 * (B + 1) * (Z + 6 * t + 1) ≤ 18 * t * m1 :=
                Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 6 * t + 1 ≤ m1 - B + 3 * t by omega))
                  (quad_18_5_ko3 hB378 hm1_ge hm1_le3B h50t)
              refine solve_zone2_of_template 0 7 1 7 5 7 chk_18_5_P2_k4 hp hp11 hBp ht2 ht_leB ht_odd ht_cop
                hstab hst_g0 hd1 hd_odd hr1_pos hx_neg hZ_lt hZ_dvd ?_ ?_ ?_ ?_ ?_ ?_ hrec
              · intro _; rw [← hm1_eq]; omega
              · intro _; rw [← hm1_eq]; exact ⟨by omega, fun _ => ⟨by omega, hk4_win⟩⟩
              · intro _; rw [← hm1_eq]; omega
              · intro _; rw [← hm1_eq]; exact ⟨by omega, fun _ => ⟨by omega, hk4_win⟩⟩
              · intro _; rw [← hm1_eq]; exact ⟨by omega, by omega⟩
              · intro _; rw [← hm1_eq]; exact ⟨by omega, by omega, Nat.le_trans hk4_win (Nat.mul_le_mul_right m1 (Nat.mul_le_mul_right t (by omega)))⟩
      · have hodd_11t : ∀ j, j ≤ 10 → 5 * (B + 1) * (Z + j * t + 1) ≤ 2 * 18 * t * m1 := by
          intro j hj
          have h1 : Z + j * t + 1 ≤ 11 * t := by
            have : j * t ≤ 10 * t := Nat.mul_le_mul_right t hj; omega
          exact Nat.le_trans (Nat.mul_le_mul_left _ h1) (hmul_t 55 36 (by omega))
        have hrunP3 : ∀ ke ko eHi oHi,
            checkTemplate105 0 eHi (ke + 1) eHi (ko + 1) oHi = true →
            1 ≤ eHi → eHi ≤ 11 → 1 ≤ oHi → oHi ≤ 11 →
            m1 ≤ 2 * B + Z + ke * t → m1 ≤ B + Z + ko * t →
            Z + (eHi - 1) * t < m1 → Z + (oHi - 1) * t < m1 →
            5 * (B + 1) * (Z + (eHi - 1) * t + 1) ≤ 18 * t * m1 →
            ∃ g, IsStabilizer (105 * p) g ∧ 5 * (B + 1) * ((g * a) % (105 * p)) ≤ 18 * (105 * p) := by
          intro ke ko eHi oHi hchk he1 he11 ho1 ho11 hkele hkole hZlt_e hZlt_o hwin_e
          refine solve_zone2_of_template 0 eHi (ke + 1) eHi (ko + 1) oHi hchk hp hp11 hBp ht2 ht_leB ht_odd ht_cop
            hstab hst_g0 hd1 hd_odd hr1_pos hx_neg hZ_lt hZ_dvd ?_ ?_ ?_ ?_ ?_ ?_ hrec
          · intro _; rw [← hm1_eq, Nat.zero_mul, Nat.add_zero]; omega
          · intro _; rw [← hm1_eq]; exact ⟨he11, fun _ => ⟨hZlt_e, hwin_e⟩⟩
          · intro _; rw [← hm1_eq]
            have : (ke + 1) * t = ke * t + t := by rw [Nat.add_mul, Nat.one_mul]
            omega
          · intro _; rw [← hm1_eq]; exact ⟨he11, fun _ => ⟨hZlt_e, hwin_e⟩⟩
          · intro _; rw [← hm1_eq]; refine ⟨by omega, ?_⟩
            have : (ko + 1) * t = ko * t + t := by rw [Nat.add_mul, Nat.one_mul]
            omega
          · intro _; rw [← hm1_eq]; exact ⟨ho11, hZlt_o, hodd_11t (oHi - 1) (by omega)⟩
        by_cases hke0 : m1 ≤ 2 * B + Z
        · have h7t_win : 5 * (B + 1) * (Z + 6 * t + 1) ≤ 18 * t * m1 :=
            Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 6 * t + 1 ≤ 7 * t by omega))
              (hmul_t 35 18 (by omega))
          by_cases hko3 : m1 ≤ B + Z + 3 * t
          · exact hrunP3 0 3 7 7 chk_18_5_P3_03 (by omega) (by omega) (by omega) (by omega)
              (by omega) hko3 (by omega) (by omega) h7t_win
          · exact hrunP3 0 4 7 7 chk_18_5_P3_04 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) h7t_win
        · by_cases hke1 : m1 ≤ 2 * B + Z + 1 * t
          · by_cases hko4 : m1 ≤ B + Z + 4 * t
            · exact hrunP3 1 4 8 8 chk_18_5_P3_14 (by omega) (by omega) (by omega) (by omega)
                hke1 hko4 (by omega) (by omega)
                (Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 7 * t + 1 ≤ m1 - 2 * B + 7 * t by omega))
                  (quad_18_5_P3_low hB378 (by omega) (by omega) h50t))
            · exact hrunP3 1 5 8 8 chk_18_5_P3_15 (by omega) (by omega) (by omega) (by omega)
                hke1 (by omega) (by omega) (by omega)
                (Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 7 * t + 1 ≤ m1 - B + 3 * t by omega))
                  (quad_18_5_ko3 hB378 hm1_ge hm1_le3B h50t))
          · by_cases hke2 : m1 ≤ 2 * B + Z + 2 * t
            · by_cases hko5 : m1 ≤ B + Z + 5 * t
              · exact hrunP3 2 5 9 9 chk_18_5_P3_25 (by omega) (by omega) (by omega) (by omega)
                  hke2 hko5 (by omega) (by omega)
                  (Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 8 * t + 1 ≤ m1 - 2 * B + 7 * t by omega))
                    (quad_18_5_P3_low hB378 (by omega) (by omega) h50t))
              · exact hrunP3 2 6 9 9 chk_18_5_P3_26 (by omega) (by omega) (by omega) (by omega)
                  hke2 (by omega) (by omega) (by omega)
                  (Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 8 * t + 1 ≤ m1 - B + 3 * t by omega))
                    (quad_18_5_ko3 hB378 hm1_ge hm1_le3B h50t))
            · by_cases hke3 : m1 ≤ 2 * B + Z + 3 * t
              · by_cases hko6 : m1 ≤ B + Z + 6 * t
                · exact hrunP3 3 6 9 10 chk_18_5_P3_36 (by omega) (by omega) (by omega) (by omega)
                    hke3 hko6 (by omega) (by omega)
                    (Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 8 * t + 1 ≤ m1 - B + 3 * t by omega))
                      (quad_18_5_ko3 hB378 hm1_ge hm1_le3B h50t))
                · exact hrunP3 3 7 10 10 chk_18_5_P3_37 (by omega) (by omega) (by omega) (by omega)
                    hke3 (by omega) (by omega) (by omega)
                    (Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 9 * t + 1 ≤ m1 - B + 3 * t by omega))
                      (quad_18_5_ko3 hB378 hm1_ge hm1_le3B h50t))
              · by_cases hko7 : m1 ≤ B + Z + 7 * t
                · exact hrunP3 4 7 10 11 chk_18_5_P3_47 (by omega) (by omega) (by omega) (by omega)
                    (by omega) hko7 (by omega) (by omega)
                    (Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 9 * t + 1 ≤ m1 - B + 3 * t by omega))
                      (quad_18_5_ko3 hB378 hm1_ge hm1_le3B h50t))
                · exact hrunP3 4 8 11 11 chk_18_5_P3_48 (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) (by omega) (by omega)
                    (Nat.le_trans (Nat.mul_le_mul_left _ (show Z + 10 * t + 1 ≤ m1 - B + 3 * t by omega))
                      (quad_18_5_ko3 hB378 hm1_ge hm1_le3B h50t))

/-! ### Complete `M = 1` Strong Induction (`4u` for `B ≥ 130` and `(18/5)u` for `B ≥ 378`) -/

private theorem solve_neg_M1_105_general {p B num den a : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hB47 : 47 ≤ B) (hBp : B < p)
    (h3_le : 3 * den ≤ num) (hdown_ok : 3 * den * (B + 1) ≤ num * (B - 7))
    (ha_cop : Nat.gcd a (105 * p) = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hzone0 : ∀ d g0, IsStabilizer (105 * p) g0 → 1 ≤ d → d % 2 = 1 → 3 * B * d < 105 * p →
      (g0 * a) % (105 * p) + d = 105 * p →
      (∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer (105 * p) g1 →
        (g1 * a) % (105 * p) + d' = 105 * p →
        ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p)) →
      ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p))
    (hzone2 : ∀ d g0, IsStabilizer (105 * p) g0 → 1 ≤ d → d % 2 = 1 → 1 ≤ (105 * p) % d →
      (B + 1) * d < 105 * p → 105 * p ≤ 3 * B * d →
      (g0 * a) % (105 * p) + d = 105 * p →
      (∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer (105 * p) g1 →
        (g1 * a) % (105 * p) + d' = 105 * p →
        ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p)) →
      ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p))
    (d g0 : Nat) (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hBd_le3 : (B + 1) * d ≤ 3 * (105 * p))
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p) :
    ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p) := by
  let P : Nat → Prop := fun d =>
    1 ≤ d → (B + 1) * d ≤ 3 * (105 * p) →
    ∀ g0, IsStabilizer (105 * p) g0 → (g0 * a) % (105 * p) + d = 105 * p →
    ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p)
  have hstrong : ∀ N d, d ≤ N → P d := by
    intro N
    induction N with
    | zero => intro d hd hd1; omega
    | succ N ih =>
      intro d hd hd1 hBd g0 hst_g0 hx_neg
      have hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer (105 * p) g1 →
          (g1 * a) % (105 * p) + d' = 105 * p →
          ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p) := by
        intro d' hd'1 hd'lt g1 hsg1 hg1
        have hBd' : (B + 1) * d' ≤ 3 * (105 * p) :=
          Nat.le_trans (Nat.mul_le_mul_left (B + 1) (by omega)) hBd
        exact ih d' (by omega) hd'1 hBd' g1 hsg1 hg1
      by_cases hd_even : d % 2 = 0
      · have hst2 : IsStabilizer (105 * p) (2 % (105 * p)) := by
          rw [Nat.mod_eq_of_lt (by omega : 2 < 105 * p)]
          exact isStabilizer_two (by omega) (hundredFive_mul_prime_odd_s hp hp11)
        rcases strip_divisor_105s (by omega) hd1 (by omega) (Nat.dvd_of_mod_eq_zero hd_even)
          hst_g0 hst2 hx_neg with ⟨g1, hsg1, hg1, hd'1, hd'lt⟩
        exact hrec (d / 2) hd'1 hd'lt g1 hsg1 hg1
      · have hd_odd : d % 2 = 1 := by omega
        by_cases hZ0 : 3 * B * d < 105 * p
        · exact hzone0 d g0 hst_g0 hd1 hd_odd hZ0 hx_neg hrec
        · by_cases hZ2 : (B + 1) * d < 105 * p
          · have hr1_pos : 1 ≤ (105 * p) % d := by
              by_cases hz : (105 * p) % d = 0
              · exfalso
                have hdu : d ∣ 105 * p := Nat.dvd_of_mod_eq_zero hz
                have hga_cop : Nat.gcd ((g0 * a) % (105 * p)) (105 * p) = 1 :=
                  gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hst_g0.2.2.1 ha_cop)
                have hg : d ∣ Nat.gcd ((g0 * a) % (105 * p)) (105 * p) := by
                  refine Nat.dvd_gcd ?_ hdu
                  have hsub : (g0 * a) % (105 * p) = 105 * p - d := by omega
                  rw [hsub]; exact Nat.dvd_sub hdu (Nat.dvd_refl d)
                rw [hga_cop] at hg
                have hd_eq1 : d = 1 := Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) hd1
                rw [hd_eq1, Nat.mul_one] at hZ0; omega
              · omega
            exact hzone2 d g0 hst_g0 hd1 hd_odd hr1_pos hZ2 (by omega) hx_neg hrec
          · exact solve_caseA_105 hp hp11 hB47 hBp h3_le hdown_ok ha_cop hstab hst_g0 hd1 hd_odd
              (by omega) hBd hx_neg hrec
  exact hstrong d d (Nat.le_refl d) hd1 hBd_le3 g0 hst_g0 hx_neg

/-- Complete `M = 1` solver for `4 * u` (`B ≥ 130`, `B < p`). -/
theorem solve_neg_M1_105_four_u {p B a d g0 : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hB130 : 130 ≤ B) (hBp : B < p)
    (ha_cop : Nat.gcd a (105 * p) = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hBd_le3 : (B + 1) * d ≤ 3 * (105 * p))
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p) :
    ∃ g, IsStabilizer (105 * p) g ∧ (B + 1) * ((g * a) % (105 * p)) ≤ 4 * (105 * p) := by
  have h := solve_neg_M1_105_general (num := 4) (den := 1) hp hp11 (by omega) hBp (by omega) (by omega)
    ha_cop hstab
    (fun d g0 hsg hd1 _hd_odd hZ0 hx hrec => by
      rcases exists_w_4u_zone0 hB130 with ⟨w, hw2, hwo, hwc, hlo, h3w⟩
      rcases strip_or_coprime hp hp11 hBp hw2 (by omega) hwc hstab hsg hd1 hx hrec with hwin | hcop
      · exact hwin
      · exact solve_zone0_105 hp hp11 hBp hw2 hwo hwc h3w (by omega) hstab hsg hd1 hcop hZ0 hx)
    (fun d g0 hsg hd1 hd_odd hr1 hZ2 hle hx hrec =>
      solve_zone2_105_four_u hp hp11 hB130 hBp hstab hsg hd1 hd_odd hr1 hZ2 hle hx hrec)
    d g0 hst_g0 hd1 hBd_le3 hx_neg
  rcases h with ⟨g, hsg, hg⟩
  exact ⟨g, hsg, by simpa only [Nat.one_mul] using hg⟩

/-- Complete `M = 1` solver for `(18 / 5) * u` (`B ≥ 378`, `B < p`). -/
theorem solve_neg_M1_105_18_5 {p B a d g0 : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p) (hB378 : 378 ≤ B) (hBp : B < p)
    (ha_cop : Nat.gcd a (105 * p) = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hst_g0 : IsStabilizer (105 * p) g0)
    (hd1 : 1 ≤ d) (hBd_le3 : (B + 1) * d ≤ 3 * (105 * p))
    (hx_neg : (g0 * a) % (105 * p) + d = 105 * p) :
    ∃ g, IsStabilizer (105 * p) g ∧ 5 * (B + 1) * ((g * a) % (105 * p)) ≤ 18 * (105 * p) :=
  solve_neg_M1_105_general (num := 18) (den := 5) hp hp11 (by omega) hBp (by omega) (by omega)
    ha_cop hstab
    (fun d g0 hsg hd1 _hd_odd hZ0 hx hrec => by
      rcases exists_odd_cop105_18_5 (by omega : 220 ≤ B) with ⟨w, hw2, hwo, hwc, hlo, h3w⟩
      rcases strip_or_coprime hp hp11 hBp hw2 (by omega) hwc hstab hsg hd1 hx hrec with hwin | hcop
      · exact hwin
      · exact solve_zone0_105 hp hp11 hBp hw2 hwo hwc h3w hlo hstab hsg hd1 hcop hZ0 hx)
    (fun d g0 hsg hd1 hd_odd hr1 hZ2 hle hx hrec =>
      solve_zone2_105_18_5 hp hp11 hB378 hBp hstab hsg hd1 hd_odd hr1 hZ2 hle hx hrec)
    d g0 hst_g0 hd1 hBd_le3 hx_neg

end OeisA380328
