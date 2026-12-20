import OeisA380328.GeneralThreePrimeUnconditional

/-!
# FourPrimeStep.lean — General 3-Prime Stabilizer Cascade Engine for All Non-105 Four-Prime Moduli

This module proves unconditionally for ANY odd modulus `u`, ANY three odd primes
`3 ≤ q1 < q2 < q3` with `(q1, q2, q3) ≠ (3, 5, 7)`, and ANY bound `B` such that all
integers `1 ≤ h ≤ B` coprime to `q1 * q2 * q3` are coprime to `u` (in particular,
`u = q1 * q2 * q3 * p` with `B < p`):
1. `stabilizer_cascade_step_3p_18_5`: the `(18 / 5) * u` stabilizer cascade step for ALL `B ≥ 626`.
2. `stabilizer_cascade_step_3p_four_u`: the `4 * u` stabilizer cascade step for ALL `B ≥ 12`
   (`B + 1` prime, `q3 < B + 1`).
3. `stabilizer_cascade_to_bound_four_prime_lt_p`: unconditional stabilizer cascade from `s = 1`
   up to ANY `B < p` for every four-prime modulus `u = q1 * q2 * q3 * p` with `(q1, q2, q3) ≠ (3, 5, 7)`.
-/

namespace OeisA380328

/-! ## Section 1: Elementary Helpers, 5-Odd Window, Dyadic Lift, and Universal Non-105 Templates -/

private theorem odd_of_prime_ge3_4p {q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) : q % 2 = 1 := by
  by_cases h0 : q % 2 = 0
  · exfalso; rcases hq.2 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  · omega

private theorem mmod_l_4p (a b u : Nat) : ((a % u) * b) % u = (a * b) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mmod_r_4p (a b u : Nat) : (a * (b % u)) % u = (a * b) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem gcd_prime_eq_one_of_mod_ne_zero_4p {n q : Nat} (hq : IsPrime q) (h : n % q ≠ 0) :
    Nat.gcd n q = 1 := by
  rcases hq.2 (Nat.gcd n q) (Nat.gcd_dvd_right n q) with h1 | h2
  · exact h1
  · exfalso; rw [← h2] at h; exact h (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left n q))

private theorem mod_ne_zero_of_gcd_eq_one_4p {n q : Nat} (hq2 : 2 ≤ q) (h : Nat.gcd n q = 1) :
    n % q ≠ 0 := by
  intro h0
  have hd : q ∣ Nat.gcd n q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_refl q)
  rw [h] at hd; have := Nat.le_of_dvd (by omega) hd; omega

private theorem isStabilizer_pow_two_4p {u : Nat} (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1) :
    ∀ e, IsStabilizer u ((2 ^ e) % u) := by
  intro e
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, Nat.gcd_one_left u, fun a ha _ hau _ => ?_⟩
    rw [Nat.one_mul, Nat.mod_eq_of_lt hau]; exact ha
  | succ k ih =>
    have hmul := isStabilizer_mul (by omega) ih (isStabilizer_two hu3 hu_odd)
    have heq : (((2 ^ k) % u) * 2) % u = (2 ^ (k + 1)) % u := by rw [mmod_l_4p, Nat.pow_succ]
    rwa [heq] at hmul

private theorem isStabilizer_of_div_pow_two_4p {u q1 q2 q3 B K e : Nat}
    (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → h % q3 ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hK_pos : 1 ≤ K) (h2e : 2 ^ e ∣ K) (hs_le : K / 2 ^ e ≤ B)
    (hK1 : K % q1 ≠ 0) (hK2 : K % q2 ≠ 0) (hK3 : K % q3 ≠ 0) :
    IsStabilizer u (K % u) := by
  let s := K / 2 ^ e
  have hKe : 2 ^ e * s = K := Nat.mul_div_cancel' h2e
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hKe; omega
  have hnd : ∀ q, K % q ≠ 0 → s % q ≠ 0 := by
    intro q hKq hsq
    rcases Nat.dvd_of_mod_eq_zero hsq with ⟨m, hm⟩
    have : q ∣ K := ⟨2 ^ e * m, by rw [← hKe, hm]; rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ e) q, Nat.mul_assoc]⟩
    exact hKq (Nat.mod_eq_zero_of_dvd this)
  have hs_cop : Nat.gcd s u = 1 := hcop_lt s hs_pos hs_le (hnd q1 hK1) (hnd q2 hK2) (hnd q3 hK3)
  have hst_s : IsStabilizer u s := hstab s hs_pos hs_le hs_cop
  have hst_2e : IsStabilizer u ((2 ^ e) % u) := isStabilizer_pow_two_4p hu3 hu_odd e
  have hmul := isStabilizer_mul (by omega) hst_2e hst_s
  have heq : (((2 ^ e) % u) * s) % u = K % u := by rw [mmod_l_4p, hKe]
  rwa [heq] at hmul

private theorem exists_mod_inv_coprime_4p {d w : Nat} (hw : 2 ≤ w) (hcop : Nat.gcd d w = 1) :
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
      rw [mmod_r_4p, ← Nat.pow_add, show i + m = j by omega, Nat.mul_one, heq]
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
  rw [mmod_l_4p, ← Nat.pow_succ, show (m - 1).succ = m by omega, hpow_eq]

private theorem not_both_mod_zero_add_mul_4p {q K t i j : Nat}
    (hq : IsPrime q) (htq : t % q ≠ 0) (hij : i < j) (hdiff : (j - i) % q ≠ 0)
    (hi : (K + i * t) % q = 0) (hj : (K + j * t) % q = 0) : False := by
  have hdvd : q ∣ (j - i) * t := by
    have h1 : q ∣ K + i * t := Nat.dvd_of_mod_eq_zero hi
    have h2 : q ∣ K + j * t := Nat.dvd_of_mod_eq_zero hj
    have hsub : (K + j * t) - (K + i * t) = (j - i) * t := by
      have : i * t ≤ j * t := Nat.mul_le_mul_right t (by omega)
      rw [Nat.sub_mul]; omega
    rw [← hsub]; exact Nat.dvd_sub h2 h1
  have ht_cop : Nat.gcd t q = 1 := gcd_prime_eq_one_of_mod_ne_zero_4p hq htq
  rw [Nat.mul_comm] at hdvd
  have hq_diff : q ∣ j - i := dvd_of_coprime_mul ht_cop hdvd
  exact hdiff (Nat.mod_eq_zero_of_dvd hq_diff)

private theorem not_both_mod_zero_sub_mul_4p {q K t i j : Nat}
    (hq : IsPrime q) (htq : t % q ≠ 0) (hij : i < j) (hjt : j * t ≤ K) (hdiff : (j - i) % q ≠ 0)
    (hi : (K - i * t) % q = 0) (hj : (K - j * t) % q = 0) : False := by
  have hit : i * t ≤ j * t := Nat.mul_le_mul_right t (by omega)
  have hdvd : q ∣ (j - i) * t := by
    have h1 : q ∣ K - i * t := Nat.dvd_of_mod_eq_zero hi
    have h2 : q ∣ K - j * t := Nat.dvd_of_mod_eq_zero hj
    have hsub : (K - i * t) - (K - j * t) = (j - i) * t := by
      rw [Nat.sub_mul]; omega
    rw [← hsub]; exact Nat.dvd_sub h1 h2
  have ht_cop : Nat.gcd t q = 1 := gcd_prime_eq_one_of_mod_ne_zero_4p hq htq
  rw [Nat.mul_comm] at hdvd
  have hq_diff : q ∣ j - i := dvd_of_coprime_mul ht_cop hdvd
  exact hdiff (Nat.mod_eq_zero_of_dvd hq_diff)

/-- Among ANY 5 consecutive odd numbers `a, a+2, a+4, a+6, a+8`, at least one is coprime to
    ANY three distinct odd primes `3 ≤ q1 < q2 < q3`. -/
private theorem exists_odd_cop3_in_10 {q1 q2 q3 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3) (s : Nat) :
    ∃ w, s ≤ w ∧ w < s + 10 ∧ w % 2 = 1 ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 ∧ w % q3 ≠ 0 := by
  have hq1o := odd_of_prime_ge3_4p hq1 hq1_3
  have hq2o := odd_of_prime_ge3_4p hq2 (by omega)
  have hq3o := odd_of_prime_ge3_4p hq3 (by omega)
  have hq2_5 : 5 ≤ q2 := by omega
  have hq3_7 : 7 ≤ q3 := by omega
  let a := if s % 2 = 1 then s else s + 1
  have ha_odd : a % 2 = 1 := by dsimp [a]; split <;> omega
  have ha_ge : s ≤ a := by dsimp [a]; split <;> omega
  have ha_le : a ≤ s + 1 := by dsimp [a]; split <;> omega
  -- Count bad elements among i ∈ {0, 1, 2, 3, 4} for a + 2 * i:
  -- q1 ≥ 3 hits ≤ 2; q2 ≥ 5 hits ≤ 1; q3 ≥ 7 hits ≤ 1; total ≤ 4 < 5!
  have h2nd : ∀ q, IsPrime q → 3 ≤ q → 2 % q ≠ 0 := by
    intro q _ hq3' ; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h_atmost1 : ∀ q, IsPrime q → 5 ≤ q →
      ∀ i j, i < j → j < 5 → (a + i * 2) % q = 0 → (a + j * 2) % q = 0 → False := by
    intro q hq hq5 i j hij hj5 hi hj
    exact not_both_mod_zero_add_mul_4p hq (h2nd q hq (by omega)) hij
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega) hi hj
  have h_q1_atmost2 : ∀ i j k, i < j → j < k → k < 5 →
      (a + i * 2) % q1 = 0 → (a + j * 2) % q1 = 0 → (a + k * 2) % q1 = 0 → False := by
    intro i j k hij hjk hk5 hi hj hk
    by_cases hq1_5 : 5 ≤ q1
    · exact h_atmost1 q1 hq1 hq1_5 i j hij (by omega) hi hj
    · have hq1_eq3 : q1 = 3 := by omega
      subst hq1_eq3
      -- Among {0,1,2,3,4}, no 3 elements are congruent mod 3!
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl
        · omega
        · omega
        · omega
      · have : j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl <;> omega
      · omega
  -- Check each i ∈ {0,1,2,3,4}: if all 5 are bad, pigeonhole gives contradiction!
  apply Classical.byContradiction; intro hall
  have hbad : ∀ i, i < 5 → (a + i * 2) % q1 = 0 ∨ (a + i * 2) % q2 = 0 ∨ (a + i * 2) % q3 = 0 := by
    intro i hi
    by_cases h1 : (a + i * 2) % q1 = 0
    · exact Or.inl h1
    · by_cases h2 : (a + i * 2) % q2 = 0
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : (a + i * 2) % q3 = 0
        · exact Or.inr (Or.inr h3)
        · exact False.elim (hall ⟨a + i * 2, by omega, by omega, by omega, h1, h2, h3⟩)
  rcases hbad 0 (by omega) with h0 | h0 | h0 <;>
  rcases hbad 1 (by omega) with h1 | h1 | h1 <;>
  rcases hbad 2 (by omega) with h2 | h2 | h2 <;>
  rcases hbad 3 (by omega) with h3 | h3 | h3 <;>
  rcases hbad 4 (by omega) with h4 | h4 | h4 <;>
  first
  | exact h_atmost1 q2 hq2 hq2_5 0 1 (by omega) (by omega) h0 h1
  | exact h_atmost1 q2 hq2 hq2_5 0 2 (by omega) (by omega) h0 h2
  | exact h_atmost1 q2 hq2 hq2_5 0 3 (by omega) (by omega) h0 h3
  | exact h_atmost1 q2 hq2 hq2_5 0 4 (by omega) (by omega) h0 h4
  | exact h_atmost1 q2 hq2 hq2_5 1 2 (by omega) (by omega) h1 h2
  | exact h_atmost1 q2 hq2 hq2_5 1 3 (by omega) (by omega) h1 h3
  | exact h_atmost1 q2 hq2 hq2_5 1 4 (by omega) (by omega) h1 h4
  | exact h_atmost1 q2 hq2 hq2_5 2 3 (by omega) (by omega) h2 h3
  | exact h_atmost1 q2 hq2 hq2_5 2 4 (by omega) (by omega) h2 h4
  | exact h_atmost1 q2 hq2 hq2_5 3 4 (by omega) (by omega) h3 h4
  | exact h_atmost1 q3 hq3 (by omega) 0 1 (by omega) (by omega) h0 h1
  | exact h_atmost1 q3 hq3 (by omega) 0 2 (by omega) (by omega) h0 h2
  | exact h_atmost1 q3 hq3 (by omega) 0 3 (by omega) (by omega) h0 h3
  | exact h_atmost1 q3 hq3 (by omega) 0 4 (by omega) (by omega) h0 h4
  | exact h_atmost1 q3 hq3 (by omega) 1 2 (by omega) (by omega) h1 h2
  | exact h_atmost1 q3 hq3 (by omega) 1 3 (by omega) (by omega) h1 h3
  | exact h_atmost1 q3 hq3 (by omega) 1 4 (by omega) (by omega) h1 h4
  | exact h_atmost1 q3 hq3 (by omega) 2 3 (by omega) (by omega) h2 h3
  | exact h_atmost1 q3 hq3 (by omega) 2 4 (by omega) (by omega) h2 h4
  | exact h_atmost1 q3 hq3 (by omega) 3 4 (by omega) (by omega) h3 h4
  | exact h_q1_atmost2 0 1 2 (by omega) (by omega) (by omega) h0 h1 h2
  | exact h_q1_atmost2 0 1 3 (by omega) (by omega) (by omega) h0 h1 h3
  | exact h_q1_atmost2 0 1 4 (by omega) (by omega) (by omega) h0 h1 h4
  | exact h_q1_atmost2 0 2 3 (by omega) (by omega) (by omega) h0 h2 h3
  | exact h_q1_atmost2 0 2 4 (by omega) (by omega) (by omega) h0 h2 h4
  | exact h_q1_atmost2 0 3 4 (by omega) (by omega) (by omega) h0 h3 h4
  | exact h_q1_atmost2 1 2 3 (by omega) (by omega) (by omega) h1 h2 h3
  | exact h_q1_atmost2 1 2 4 (by omega) (by omega) (by omega) h1 h2 h4
  | exact h_q1_atmost2 1 3 4 (by omega) (by omega) (by omega) h1 h3 h4
  | exact h_q1_atmost2 2 3 4 (by omega) (by omega) (by omega) h2 h3 h4

/-- Universal 86-iteration decidable check proving that a subset `S ⊆ [0..10]` contains
    at least one `j` with `(K0 - j * t)` coprime to `q1 * q2 * q3` for ALL non-105
    odd prime triples `3 ≤ q1 < q2 < q3`. -/
private def checkSubsetNon105 (S : List Nat) : Bool :=
  (4 ≤ S.length) &&
  S.all (fun j => j ≤ 10) &&
  (List.range 15).all (fun r => 2 ≤ (S.filter fun j => (r + 15 - j) % 3 != 0 && (r + 15 - j) % 5 != 0).length) &&
  (List.range 21).all (fun r => 2 ≤ (S.filter fun j => (r + 21 - j) % 3 != 0 && (r + 21 - j) % 7 != 0).length) &&
  (List.range 35).all (fun r => 2 ≤ (S.filter fun j => (r + 35 - j) % 5 != 0 && (r + 35 - j) % 7 != 0).length) &&
  (List.range 3).all (fun r => 3 ≤ (S.filter fun j => (r + 12 - j) % 3 != 0).length) &&
  (List.range 5).all (fun r => 3 ≤ (S.filter fun j => (r + 15 - j) % 5 != 0).length) &&
  (List.range 7).all (fun r => 3 ≤ (S.filter fun j => (r + 14 - j) % 7 != 0).length)

private def templateSubset (d4Lo d4Hi eLo eHi oLo oHi p0 : Nat) : List Nat :=
  (List.range 11).filter fun j' =>
    (d4Lo ≤ j' && j' ≤ d4Hi && (p0 + 12 - j') % 4 == 0) ||
    (eLo ≤ j' && j' ≤ eHi && (p0 + 12 - j') % 2 == 0) ||
    (oLo ≤ j' && j' ≤ oHi && (p0 + 12 - j') % 2 == 1)

private def checkTemplateNon105 (d4Lo d4Hi eLo eHi oLo oHi : Nat) : Bool :=
  (List.range 4).all fun p0 => checkSubsetNon105 (templateSubset d4Lo d4Hi eLo eHi oLo oHi p0)

private theorem exists_distinct_of_length_ge2 {α : Type} :
    ∀ (l : List α), 2 ≤ l.length → l.Nodup → ∃ x y, x ∈ l ∧ y ∈ l ∧ x ≠ y
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | x :: y :: _, _, hnd => by
    have hxy : x ≠ y := fun h => by subst h; exact (List.nodup_cons.mp hnd).1 (by simp)
    exact ⟨x, y, by simp, by simp, hxy⟩

private theorem exists_distinct3_of_length_ge3 {α : Type} :
    ∀ (l : List α), 3 ≤ l.length → l.Nodup → ∃ x y z, x ∈ l ∧ y ∈ l ∧ z ∈ l ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | [_, _], h, _ => by simp at h
  | x :: y :: z :: _, _, hnd => by
    have h1 := List.nodup_cons.mp hnd
    have h2 := List.nodup_cons.mp h1.2
    refine ⟨x, y, z, by simp, by simp, by simp, ?_, ?_, ?_⟩
    · intro h; subst h; exact h1.1 (by simp)
    · intro h; subst h; exact h1.1 (by simp)
    · intro h; subst h; exact h2.1 (by simp)

private theorem exists_distinct4_of_length_ge4 {α : Type} :
    ∀ (l : List α), 4 ≤ l.length → l.Nodup →
      ∃ a b c d, a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ d ∈ l ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | [_, _], h, _ => by simp at h
  | [_, _, _], h, _ => by simp at h
  | a :: b :: c :: d :: _, _, hnd => by
    have h1 := List.nodup_cons.mp hnd
    have h2 := List.nodup_cons.mp h1.2
    have h3 := List.nodup_cons.mp h2.2
    refine ⟨a, b, c, d, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; subst h; exact h1.1 (by simp)
    · intro h; subst h; exact h1.1 (by simp)
    · intro h; subst h; exact h1.1 (by simp)
    · intro h; subst h; exact h2.1 (by simp)
    · intro h; subst h; exact h2.1 (by simp)
    · intro h; subst h; exact h3.1 (by simp)

private theorem sub_mul_mod_eq_of_inv_4p {K0 t q r j M : Nat}
    (hq : IsPrime q) (htq : t % q ≠ 0) (hjM : j ≤ M) (hjt : j * t ≤ K0) (hMq : q ∣ M)
    (hr_eq : (r * t) % q = K0 % q) :
    (K0 - j * t) % q = 0 ↔ (r + M - j) % q = 0 := by
  have hq_pos : 1 ≤ q := by have := hq.1; omega
  have hmul_mod : ((r + M - j) * t) % q = (K0 - j * t) % q := by
    have h1 : (r + M - j) * t + j * t = r * t + M * t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : j ≤ r + M), Nat.add_mul]
    have h2 : (K0 - j * t) + j * t = K0 := Nat.sub_add_cancel hjt
    have hM0 : (M * t) % q = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hMq (Nat.dvd_mul_right M t))
    have h3 : ((r + M - j) * t + j * t) % q = (K0 - j * t + j * t) % q := by
      rw [h1, h2, Nat.add_mod, hM0, Nat.add_zero, Nat.mod_mod, hr_eq]
    have hmod_cancel : ∀ a b c, (a + c) % q = (b + c) % q → a % q = b % q := by
      intro a b c hab
      rw [Nat.add_mod a c, Nat.add_mod b c] at hab
      have ha : a % q < q := Nat.mod_lt a hq_pos
      have hb : b % q < q := Nat.mod_lt b hq_pos
      have hc : c % q < q := Nat.mod_lt c hq_pos
      have hsub : ∀ x, x < 2 * q → q ≤ x → x % q = x - q := fun x hx1 hx2 => by
        rw [Nat.mod_eq_sub_mod hx2, Nat.mod_eq_of_lt (by omega)]
      by_cases hlt1 : a % q + c % q < q <;> by_cases hlt2 : b % q + c % q < q
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hab; omega
      · have h2' := hsub (b % q + c % q) (by omega) (by omega)
        rw [Nat.mod_eq_of_lt hlt1, h2'] at hab; omega
      · have h1' := hsub (a % q + c % q) (by omega) (by omega)
        rw [h1', Nat.mod_eq_of_lt hlt2] at hab; omega
      · have h1' := hsub (a % q + c % q) (by omega) (by omega)
        have h2' := hsub (b % q + c % q) (by omega) (by omega)
        rw [h1', h2'] at hab; omega
    exact hmod_cancel _ _ _ h3
  constructor
  · intro h0
    rw [h0] at hmul_mod
    have hdvd : q ∣ (r + M - j) * t := Nat.dvd_of_mod_eq_zero hmul_mod
    have ht_cop : Nat.gcd t q = 1 := gcd_prime_eq_one_of_mod_ne_zero_4p hq htq
    rw [Nat.mul_comm] at hdvd
    exact Nat.mod_eq_zero_of_dvd (dvd_of_coprime_mul ht_cop hdvd)
  · intro h0
    rw [← hmul_mod, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]

/-- **Universal Non-105 Subset Soundness**:
If `S ⊆ [0..10]` (`S.Nodup`) passes `checkSubsetNon105 S = true`, then for EVERY non-105
odd prime triple `3 ≤ q1 < q2 < q3`, EVERY `t` coprime to `q1 * q2 * q3`, and EVERY `K0 ≥ 10 * t`,
there exists `j ∈ S` with `(K0 - j * t)` coprime to `q1 * q2 * q3`. -/
private theorem exists_cop3_of_checkSubsetNon105 {q1 q2 q3 K0 t : Nat} {S : List Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (ht1 : t % q1 ≠ 0) (ht2 : t % q2 ≠ 0) (ht3 : t % q3 ≠ 0)
    (hK0 : 10 * t ≤ K0)
    (hnd : S.Nodup) (hchk : checkSubsetNon105 S = true) :
    ∃ j, j ∈ S ∧ (K0 - j * t) % q1 ≠ 0 ∧ (K0 - j * t) % q2 ≠ 0 ∧ (K0 - j * t) % q3 ≠ 0 := by
  unfold checkSubsetNon105 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hlen4, hle10⟩, h15⟩, h21⟩, h35⟩, h3⟩, h5⟩, h7⟩
  have hS_le10 : ∀ j, j ∈ S → j ≤ 10 := fun j hj => decide_eq_true_eq.mp (List.all_eq_true.mp hle10 j hj)
  have hq1o := odd_of_prime_ge3_4p hq1 hq1_3
  have hq2o := odd_of_prime_ge3_4p hq2 (by omega)
  have hq3o := odd_of_prime_ge3_4p hq3 (by omega)
  -- Since (q1, q2, q3) ≠ (3, 5, 7) and q1 < q2 < q3 are odd primes, q3 ≥ 11!
  have hq3_11 : 11 ≤ q3 := by
    have h9 : q3 ≠ 9 := fun h => by subst h; have := hq3.2 3 ⟨3, rfl⟩; omega
    have h9' : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
    omega
  -- Any prime q ≥ 11 kills at most 1 element of S (since all j ∈ S satisfy j ≤ 10 < q)!
  have h_ge11_atmost1 : ∀ q, IsPrime q → 11 ≤ q → t % q ≠ 0 →
      ∀ x y, x ∈ S → y ∈ S → x ≠ y → (K0 - x * t) % q = 0 → (K0 - y * t) % q = 0 → False := by
    intro q hq hq11 htq x y hx hy hne hkx hky
    have hx10 := hS_le10 x hx; have hy10 := hS_le10 y hy
    by_cases hlt : x < y
    · exact not_both_mod_zero_sub_mul_4p hq htq hlt (Nat.le_trans (Nat.mul_le_mul_right t hy10) hK0)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega) hkx hky
    · exact not_both_mod_zero_sub_mul_4p hq htq (by omega) (Nat.le_trans (Nat.mul_le_mul_right t hx10) hK0)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega) hky hkx
  -- Helper: given r mod P with (r * t) % q = K0 % q, filter S by (r + P - j) % q ≠ 0
  have h_inv_single : ∀ q, IsPrime q → 2 ≤ q → t % q ≠ 0 → ∃ r, r < q ∧ (r * t) % q = K0 % q := by
    intro q hq hq2' htq
    rcases exists_mod_inv_coprime_4p hq2' (gcd_prime_eq_one_of_mod_ne_zero_4p hq htq) with ⟨tinv, _, htinv⟩
    refine ⟨(K0 * tinv) % q, Nat.mod_lt _ (by omega), ?_⟩
    rw [mmod_l_4p, Nat.mul_assoc, Nat.mul_mod K0 (tinv * t), htinv, Nat.mul_one, Nat.mod_mod]
  have h_inv_pair : ∀ p1 p2, IsPrime p1 → IsPrime p2 → 2 ≤ p1 → 2 ≤ p2 → p1 ≠ p2 →
      t % p1 ≠ 0 → t % p2 ≠ 0 →
      ∃ r, r < p1 * p2 ∧ (r * t) % p1 = K0 % p1 ∧ (r * t) % p2 = K0 % p2 := by
    intro p1 p2 hp1 hp2 hp1_2 hp2_2 hne ht1' ht2'
    have hcop1 : Nat.gcd t p1 = 1 := gcd_prime_eq_one_of_mod_ne_zero_4p hp1 ht1'
    have hcop2 : Nat.gcd t p2 = 1 := gcd_prime_eq_one_of_mod_ne_zero_4p hp2 ht2'
    have hcop_t : Nat.gcd t (p1 * p2) = 1 := Nat.Coprime.mul_right hcop1 hcop2
    have hp12 : 4 ≤ p1 * p2 := Nat.mul_le_mul hp1_2 hp2_2
    rcases exists_mod_inv_coprime_4p (by omega : 2 ≤ p1 * p2) hcop_t with ⟨tinv, _, htinv⟩
    refine ⟨(K0 * tinv) % (p1 * p2), Nat.mod_lt _ (by omega), ?_, ?_⟩
    · have h1 : (tinv * t) % p1 = 1 := by
        have hm := Nat.mod_mod_of_dvd (tinv * t) (Nat.dvd_mul_right p1 p2)
        rw [htinv, Nat.mod_eq_of_lt (by omega)] at hm; exact hm.symm
      have hmod1 : ((K0 * tinv) % (p1 * p2)) % p1 = (K0 * tinv) % p1 :=
        Nat.mod_mod_of_dvd (K0 * tinv) (Nat.dvd_mul_right p1 p2)
      rw [Nat.mul_mod, hmod1, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod K0 (tinv * t), h1, Nat.mul_one, Nat.mod_mod]
    · have h2 : (tinv * t) % p2 = 1 := by
        have hm := Nat.mod_mod_of_dvd (tinv * t) (Nat.dvd_mul_left p2 p1)
        rw [htinv, Nat.mod_eq_of_lt (by omega)] at hm; exact hm.symm
      have hmod2 : ((K0 * tinv) % (p1 * p2)) % p2 = (K0 * tinv) % p2 :=
        Nat.mod_mod_of_dvd (K0 * tinv) (Nat.dvd_mul_left p2 p1)
      rw [Nat.mul_mod, hmod2, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod K0 (tinv * t), h2, Nat.mul_one, Nat.mod_mod]
  -- Case split on (q1, q2) ∈ {(3,5), (3,7), (5,7)} vs q2 ≥ 11!
  by_cases hq2_11 : 11 ≤ q2
  · by_cases hq1_11 : 11 ≤ q1
    · -- All three primes ≥ 11: pick 4 distinct elements of S; each kills ≤ 1!
      rcases exists_distinct4_of_length_ge4 S hlen4 hnd with ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩
      apply Classical.byContradiction; intro hall
      have hbad : ∀ x, x ∈ S → (K0 - x * t) % q1 = 0 ∨ (K0 - x * t) % q2 = 0 ∨ (K0 - x * t) % q3 = 0 := by
        intro x hx
        by_cases h1 : (K0 - x * t) % q1 = 0
        · exact Or.inl h1
        · by_cases h2 : (K0 - x * t) % q2 = 0
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : (K0 - x * t) % q3 = 0
            · exact Or.inr (Or.inr h3)
            · exact False.elim (hall ⟨x, hx, h1, h2, h3⟩)
      rcases hbad a ha with ha' | ha' | ha' <;>
      rcases hbad b hb with hb' | hb' | hb' <;>
      rcases hbad c hc with hc' | hc' | hc' <;>
      rcases hbad d hd with hd' | hd' | hd' <;>
      first
      | exact h_ge11_atmost1 q1 hq1 hq1_11 ht1 _ _ ha hb hab ha' hb'
      | exact h_ge11_atmost1 q1 hq1 hq1_11 ht1 _ _ ha hc hac ha' hc'
      | exact h_ge11_atmost1 q1 hq1 hq1_11 ht1 _ _ ha hd had ha' hd'
      | exact h_ge11_atmost1 q1 hq1 hq1_11 ht1 _ _ hb hc hbc hb' hc'
      | exact h_ge11_atmost1 q1 hq1 hq1_11 ht1 _ _ hb hd hbd hb' hd'
      | exact h_ge11_atmost1 q1 hq1 hq1_11 ht1 _ _ hc hd hcd hc' hd'
      | exact h_ge11_atmost1 q2 hq2 hq2_11 ht2 _ _ ha hb hab ha' hb'
      | exact h_ge11_atmost1 q2 hq2 hq2_11 ht2 _ _ ha hc hac ha' hc'
      | exact h_ge11_atmost1 q2 hq2 hq2_11 ht2 _ _ ha hd had ha' hd'
      | exact h_ge11_atmost1 q2 hq2 hq2_11 ht2 _ _ hb hc hbc hb' hc'
      | exact h_ge11_atmost1 q2 hq2 hq2_11 ht2 _ _ hb hd hbd hb' hd'
      | exact h_ge11_atmost1 q2 hq2 hq2_11 ht2 _ _ hc hd hcd hc' hd'
      | exact h_ge11_atmost1 q3 hq3 hq3_11 ht3 _ _ ha hb hab ha' hb'
      | exact h_ge11_atmost1 q3 hq3 hq3_11 ht3 _ _ ha hc hac ha' hc'
      | exact h_ge11_atmost1 q3 hq3 hq3_11 ht3 _ _ ha hd had ha' hd'
      | exact h_ge11_atmost1 q3 hq3 hq3_11 ht3 _ _ hb hc hbc hb' hc'
      | exact h_ge11_atmost1 q3 hq3 hq3_11 ht3 _ _ hb hd hbd hb' hd'
      | exact h_ge11_atmost1 q3 hq3 hq3_11 ht3 _ _ hc hd hcd hc' hd'
    · -- q1 ∈ {3, 5, 7}, q2 ≥ 11, q3 ≥ 11: ≥ 3 elements of S survive q1; q2, q3 kill ≤ 1 each!
      have hq1_small : q1 = 3 ∨ q1 = 5 ∨ q1 = 7 := by
        have h9 : q1 ≠ 9 := fun h => by subst h; have := hq1.2 3 ⟨3, rfl⟩; omega
        omega
      have h_surv3 : ∀ M, q1 ∣ M → 10 ≤ M →
          (∀ r, r < q1 → 3 ≤ (S.filter fun j => (r + M - j) % q1 != 0).length) →
          ∃ j, j ∈ S ∧ (K0 - j * t) % q1 ≠ 0 ∧ (K0 - j * t) % q2 ≠ 0 ∧ (K0 - j * t) % q3 ≠ 0 := by
        intro M hMq hM10 hlen3
        rcases h_inv_single q1 hq1 (by omega) ht1 with ⟨r, hr_lt, hr_eq⟩
        let L := S.filter fun j => (r + M - j) % q1 != 0
        have hL_nd : L.Nodup := hnd.filter _
        rcases exists_distinct3_of_length_ge3 L (hlen3 r hr_lt) hL_nd with ⟨a, b, c, haL, hbL, hcL, hab, hac, hbc⟩
        have hmem_ok : ∀ x, x ∈ L → x ∈ S ∧ (K0 - x * t) % q1 ≠ 0 := by
          intro x hxL
          rcases List.mem_filter.mp hxL with ⟨hxS, hxf⟩
          refine ⟨hxS, ?_⟩
          have hx10 := hS_le10 x hxS
          intro h0
          have := (sub_mul_mod_eq_of_inv_4p hq1 ht1 (by omega) (Nat.le_trans (Nat.mul_le_mul_right t hx10) hK0) hMq hr_eq).mp h0
          simp [this] at hxf
        rcases hmem_ok a haL with ⟨haS, ha1⟩
        rcases hmem_ok b hbL with ⟨hbS, hb1⟩
        rcases hmem_ok c hcL with ⟨hcS, hc1⟩
        apply Classical.byContradiction; intro hall
        have hbad : ∀ x, x ∈ S → (K0 - x * t) % q1 ≠ 0 → (K0 - x * t) % q2 = 0 ∨ (K0 - x * t) % q3 = 0 := by
          intro x hx h1
          by_cases h2 : (K0 - x * t) % q2 = 0
          · exact Or.inl h2
          · by_cases h3 : (K0 - x * t) % q3 = 0
            · exact Or.inr h3
            · exact False.elim (hall ⟨x, hx, h1, h2, h3⟩)
        rcases hbad a haS ha1 with ha' | ha' <;>
        rcases hbad b hbS hb1 with hb' | hb' <;>
        rcases hbad c hcS hc1 with hc' | hc' <;>
        first
        | exact h_ge11_atmost1 q2 hq2 hq2_11 ht2 _ _ haS hbS hab ha' hb'
        | exact h_ge11_atmost1 q2 hq2 hq2_11 ht2 _ _ haS hcS hac ha' hc'
        | exact h_ge11_atmost1 q2 hq2 hq2_11 ht2 _ _ hbS hcS hbc hb' hc'
        | exact h_ge11_atmost1 q3 hq3 hq3_11 ht3 _ _ haS hbS hab ha' hb'
        | exact h_ge11_atmost1 q3 hq3 hq3_11 ht3 _ _ haS hcS hac ha' hc'
        | exact h_ge11_atmost1 q3 hq3 hq3_11 ht3 _ _ hbS hcS hbc hb' hc'
      rcases hq1_small with rfl | rfl | rfl
      · exact h_surv3 12 ⟨4, rfl⟩ (by omega) (fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp h3 r (List.mem_range.mpr hr)))
      · exact h_surv3 15 ⟨3, rfl⟩ (by omega) (fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp h5 r (List.mem_range.mpr hr)))
      · exact h_surv3 14 ⟨2, rfl⟩ (by omega) (fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp h7 r (List.mem_range.mpr hr)))
  · -- q2 < 11, so (q1, q2) ∈ {(3, 5), (3, 7), (5, 7)} and q3 ≥ 11!
    have hpair_small : (q1 = 3 ∧ q2 = 5) ∨ (q1 = 3 ∧ q2 = 7) ∨ (q1 = 5 ∧ q2 = 7) := by
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
    have h_surv2 : (∀ r, r < q1 * q2 →
        2 ≤ (S.filter fun j => (r + q1 * q2 - j) % q1 != 0 && (r + q1 * q2 - j) % q2 != 0).length) →
        10 ≤ q1 * q2 →
        ∃ j, j ∈ S ∧ (K0 - j * t) % q1 ≠ 0 ∧ (K0 - j * t) % q2 ≠ 0 ∧ (K0 - j * t) % q3 ≠ 0 := by
      intro hlen2 hM10
      rcases h_inv_pair q1 q2 hq1 hq2 (by omega) (by omega) (by omega) ht1 ht2 with ⟨r, hr_lt, hr1, hr2⟩
      let L := S.filter fun j => (r + q1 * q2 - j) % q1 != 0 && (r + q1 * q2 - j) % q2 != 0
      have hL_nd : L.Nodup := hnd.filter _
      rcases exists_distinct_of_length_ge2 L (hlen2 r hr_lt) hL_nd with ⟨a, b, haL, hbL, hab⟩
      have hmem_ok : ∀ x, x ∈ L → x ∈ S ∧ (K0 - x * t) % q1 ≠ 0 ∧ (K0 - x * t) % q2 ≠ 0 := by
        intro x hxL
        rcases List.mem_filter.mp hxL with ⟨hxS, hxf⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hxf
        have hx10 := hS_le10 x hxS
        refine ⟨hxS, ?_, ?_⟩
        · intro h0
          exact hxf.1 ((sub_mul_mod_eq_of_inv_4p hq1 ht1 (by omega) (Nat.le_trans (Nat.mul_le_mul_right t hx10) hK0) (Nat.dvd_mul_right q1 q2) hr1).mp h0)
        · intro h0
          exact hxf.2 ((sub_mul_mod_eq_of_inv_4p hq2 ht2 (by omega) (Nat.le_trans (Nat.mul_le_mul_right t hx10) hK0) (Nat.dvd_mul_left q2 q1) hr2).mp h0)
      rcases hmem_ok a haL with ⟨haS, ha1, ha2⟩
      rcases hmem_ok b hbL with ⟨hbS, hb1, hb2⟩
      by_cases ha3 : (K0 - a * t) % q3 = 0
      · by_cases hb3 : (K0 - b * t) % q3 = 0
        · exfalso; exact h_ge11_atmost1 q3 hq3 hq3_11 ht3 a b haS hbS hab ha3 hb3
        · exact ⟨b, hbS, hb1, hb2, hb3⟩
      · exact ⟨a, haS, ha1, ha2, ha3⟩
    rcases hpair_small with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h_surv2 (fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp h15 r (List.mem_range.mpr hr))) (by omega)
    · exact h_surv2 (fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp h21 r (List.mem_range.mpr hr))) (by omega)
    · exact h_surv2 (fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp h35 r (List.mem_range.mpr hr))) (by omega)


private theorem check_dyadic_odd_ok : checkSubsetNon105 [8, 7, 6, 5, 3] = true := by decide
private theorem check_dyadic_even2_ok : checkSubsetNon105 [8, 7, 6, 4, 2] = true := by decide
private theorem check_dyadic_even0_ok : checkSubsetNon105 [8, 7, 6, 4, 0] = true := by decide

/-- **Universal Non-105 3-Prime Dyadic Lift (`j < 9, e ≤ 2`)**:
Holds for EVERY non-105 triple of distinct odd primes `3 ≤ q1 < q2 < q3`. -/
private theorem exists_cop3_dyadic_lift_9 {q1 q2 q3 w k0 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (hw_odd : w % 2 = 1) (hw1 : w % q1 ≠ 0) (hw2 : w % q2 ≠ 0) (hw3 : w % q3 ≠ 0)
    (hk0_lt : k0 < w) :
    ∃ j e, j < 9 ∧ e ≤ 2 ∧ 2 ^ e ∣ (k0 + j * w) ∧
      (k0 + j * w) % q1 ≠ 0 ∧ (k0 + j * w) % q2 ≠ 0 ∧ (k0 + j * w) % q3 ≠ 0 ∧
      (k0 + j * w) / 2 ^ e < 3 * w := by
  let K0 := k0 + 8 * w
  have hK0_ge : 10 * w ≤ K0 + 2 * w := by omega
  have hsub_eq : ∀ s, s ≤ 8 → k0 + 10 * w - (s + 2) * w = k0 + (8 - s) * w := by
    intro s hs
    have h1 : (s + 2) * w = s * w + 2 * w := Nat.add_mul s 2 w
    have h2 : (8 - s) * w + s * w = 8 * w := by rw [← Nat.add_mul, Nat.sub_add_cancel hs]
    have h3 : 10 * w = 8 * w + 2 * w := by omega
    omega
  -- Better: use K0 = k0 + 10 * w and subsets shifted by +2? No, s ≤ 8 works with K0 = k0 + 8*w directly
  -- if we shift K0 := k0 + 10*w and pick j' = 10 - j ∈ [2..10]!
  -- Wait: [8, 7, 6, 5, 3] has j = 8 - j' ∈ {0, 1, 2, 3, 5}; with K0 = k0 + 8*w, we only need 8*w ≤ K0,
  -- OR shift by +2: K0' = k0 + 10*w, then K0' - (j' + 2) * w = k0 + (8 - j') * w!
  -- Actually checkSubsetNon105 on [10, 9, 8, 7, 5], [10, 9, 8, 6, 4], [10, 9, 8, 6, 2] uses K0' = k0 + 10*w ≥ 10*w!
  have h_odd : checkSubsetNon105 [10, 9, 8, 7, 5] = true := by decide
  have h_e2 : checkSubsetNon105 [10, 9, 8, 6, 4] = true := by decide
  have h_e0 : checkSubsetNon105 [10, 9, 8, 6, 2] = true := by decide
  have hshift : ∀ s, 2 ≤ s → s ≤ 10 → k0 + 10 * w - s * w = k0 + (10 - s) * w := by
    intro s _ hs
    have : (10 - s) * w + s * w = 10 * w := by rw [← Nat.add_mul, Nat.sub_add_cancel hs]
    omega
  by_cases hodd : k0 % 2 = 1
  · rcases exists_cop3_of_checkSubsetNon105 hq1 hq1_3 hq2 h12 hq3 h23 hne105 hw1 hw2 hw3
        (by omega : 10 * w ≤ k0 + 10 * w) (by decide) h_odd with ⟨s, hs_mem, h1, h2, h3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
    rcases hs_mem with rfl | rfl | rfl | rfl | rfl
    · rw [hshift 10 (by omega) (by omega)] at h1 h2 h3; exact ⟨0, 0, by omega, by omega, by simp, h1, h2, h3, by omega⟩
    · rw [hshift 9 (by omega) (by omega)] at h1 h2 h3; exact ⟨1, 0, by omega, by omega, by simp, h1, h2, h3, by omega⟩
    · rw [hshift 8 (by omega) (by omega)] at h1 h2 h3; exact ⟨2, 0, by omega, by omega, by simp, h1, h2, h3, by omega⟩
    · rw [hshift 7 (by omega) (by omega)] at h1 h2 h3
      exact ⟨3, 1, by omega, by omega, Nat.dvd_of_mod_eq_zero (by omega), h1, h2, h3, by omega⟩
    · rw [hshift 5 (by omega) (by omega)] at h1 h2 h3
      exact ⟨5, 1, by omega, by omega, Nat.dvd_of_mod_eq_zero (by omega), h1, h2, h3, by omega⟩
  · by_cases h4 : k0 % 4 = 0
    · rcases exists_cop3_of_checkSubsetNon105 hq1 hq1_3 hq2 h12 hq3 h23 hne105 hw1 hw2 hw3
          (by omega : 10 * w ≤ k0 + 10 * w) (by decide) h_e0 with ⟨s, hs_mem, h1, h2, h3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · rw [hshift 10 (by omega) (by omega)] at h1 h2 h3; exact ⟨0, 0, by omega, by omega, by simp, h1, h2, h3, by omega⟩
      · rw [hshift 9 (by omega) (by omega)] at h1 h2 h3; exact ⟨1, 0, by omega, by omega, by simp, h1, h2, h3, by omega⟩
      · rw [hshift 8 (by omega) (by omega)] at h1 h2 h3; exact ⟨2, 0, by omega, by omega, by simp, h1, h2, h3, by omega⟩
      · rw [hshift 6 (by omega) (by omega)] at h1 h2 h3
        exact ⟨4, 1, by omega, by omega, Nat.dvd_of_mod_eq_zero (by omega), h1, h2, h3, by omega⟩
      · rw [hshift 2 (by omega) (by omega)] at h1 h2 h3
        exact ⟨8, 2, by omega, by omega, Nat.dvd_of_mod_eq_zero (by omega), h1, h2, h3, by omega⟩
    · rcases exists_cop3_of_checkSubsetNon105 hq1 hq1_3 hq2 h12 hq3 h23 hne105 hw1 hw2 hw3
          (by omega : 10 * w ≤ k0 + 10 * w) (by decide) h_e2 with ⟨s, hs_mem, h1, h2, h3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · rw [hshift 10 (by omega) (by omega)] at h1 h2 h3; exact ⟨0, 0, by omega, by omega, by simp, h1, h2, h3, by omega⟩
      · rw [hshift 9 (by omega) (by omega)] at h1 h2 h3; exact ⟨1, 0, by omega, by omega, by simp, h1, h2, h3, by omega⟩
      · rw [hshift 8 (by omega) (by omega)] at h1 h2 h3; exact ⟨2, 0, by omega, by omega, by simp, h1, h2, h3, by omega⟩
      · rw [hshift 6 (by omega) (by omega)] at h1 h2 h3
        exact ⟨4, 1, by omega, by omega, Nat.dvd_of_mod_eq_zero (by omega), h1, h2, h3, by omega⟩
      · rw [hshift 4 (by omega) (by omega)] at h1 h2 h3
        have hpar : (k0 + 6 * w) % 4 = 0 := by
          have : w % 4 = 1 ∨ w % 4 = 3 := by omega
          rcases this with hw4 | hw4 <;> omega
        exact ⟨6, 2, by omega, by omega, Nat.dvd_of_mod_eq_zero hpar, h1, h2, h3, by omega⟩


/-! ## Section 2: Zone 0, Case A (`B ≥ 31`), and Universal Zone 2 Single-Parameter `t` Engine -/

private theorem exists_cop3_of_checkSubsetNon105_any {q1 q2 q3 K0 t : Nat} {S : List Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (ht1 : t % q1 ≠ 0) (ht2 : t % q2 ≠ 0) (ht3 : t % q3 ≠ 0)
    (hS_lt : ∀ j, j ∈ S → j * t ≤ K0)
    (hnd : S.Nodup) (hchk : checkSubsetNon105 S = true) :
    ∃ j, j ∈ S ∧ (K0 - j * t) % q1 ≠ 0 ∧ (K0 - j * t) % q2 ≠ 0 ∧ (K0 - j * t) % q3 ≠ 0 := by
  let P := q1 * q2 * q3
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  let K0' := K0 + 10 * P * t
  have hK0'_ge : 10 * t ≤ K0' := by
    have : 10 * t ≤ 10 * P * t := by
      have h1 : 10 ≤ 10 * P := Nat.le_mul_of_pos_right 10 hP1
      exact Nat.mul_le_mul_right t h1
    omega
  rcases exists_cop3_of_checkSubsetNon105 hq1 hq1_3 hq2 h12 hq3 h23 hne105 ht1 ht2 ht3
      hK0'_ge hnd hchk with ⟨j, hjS, h1, h2, h3⟩
  have hjt : j * t ≤ K0 := hS_lt j hjS
  have hmod_eq : ∀ q, q ∣ P → (K0' - j * t) % q = (K0 - j * t) % q := by
    intro q ⟨m, hm⟩
    have hrew : K0' - j * t = (K0 - j * t) + q * (10 * m * t) := by
      have h1' : 10 * P * t = q * (10 * m * t) := by
        rw [hm]; rw [← Nat.mul_assoc, Nat.mul_comm 10 q, Nat.mul_assoc, Nat.mul_assoc]
        rw [← Nat.mul_assoc 10 m t]
      omega
    rw [hrew, Nat.add_mul_mod_self_left]
  refine ⟨j, hjS, ?_, ?_, ?_⟩
  · rw [← hmod_eq q1 (Nat.dvd_trans (Nat.dvd_mul_right q1 q2) (Nat.dvd_mul_right (q1 * q2) q3))]; exact h1
  · rw [← hmod_eq q2 (Nat.dvd_trans (Nat.dvd_mul_left q2 q1) (Nat.dvd_mul_right (q1 * q2) q3))]; exact h2
  · rw [← hmod_eq q3 (Nat.dvd_mul_left q3 (q1 * q2))]; exact h3

private theorem mod_eq_of_add_mod_eq_4p {a b c m : Nat} (hm : 1 ≤ m)
    (h : (a + c) % m = (b + c) % m) : a % m = b % m := by
  rw [Nat.add_mod a c, Nat.add_mod b c] at h
  have ha : a % m < m := Nat.mod_lt a hm
  have hb : b % m < m := Nat.mod_lt b hm
  have hc : c % m < m := Nat.mod_lt c hm
  have hsub : ∀ x, x < 2 * m → m ≤ x → x % m = x - m := fun x hx1 hx2 => by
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

private theorem stab_pos_step_4p {u a d g0 K D : Nat}
    (hu3 : 3 ≤ u) (hd1 : 1 ≤ d) (hK1 : 1 ≤ K) (hD1 : 1 ≤ D)
    (hst_g0 : IsStabilizer u g0) (hst_K : IsStabilizer u (K % u)) (hst_D : IsStabilizer u (D % u))
    (hx_neg : (g0 * a) % u + d = u)
    (hKd_lt : K * d < u) (hD_dvd : D ∣ u - K * d) :
    ∃ g, IsStabilizer u g ∧ (g * a) % u = (u - K * d) / D := by
  let y := (u - K * d) / D
  have hDy : D * y = u - K * d := Nat.mul_div_cancel' hD_dvd
  have hKd_pos : 1 ≤ K * d := Nat.mul_pos hK1 hd1
  have hy_lt_u : y < u := by
    have : 1 * y ≤ D * y := Nat.mul_le_mul_right y hD1
    omega
  rcases isStabilizer_inv (by omega) hst_D with ⟨Dinv, hst_Dinv, hDinv_mod⟩
  let g := (((Dinv * (K % u)) % u) * g0) % u
  have hst_g : IsStabilizer u g :=
    isStabilizer_mul (by omega) (isStabilizer_mul (by omega) hst_Dinv hst_K) hst_g0
  refine ⟨g, hst_g, ?_⟩
  have h1 : (g * a) % u = (Dinv * ((K * ((g0 * a) % u)) % u)) % u := by
    change (((((Dinv * (K % u)) % u) * g0) % u) * a) % u = _
    rw [mmod_l_4p, Nat.mul_assoc, mmod_l_4p, Nat.mul_assoc,
        ← mmod_r_4p Dinv ((K % u) * (g0 * a)), mmod_l_4p, ← mmod_r_4p K (g0 * a)]
  have h2 : (K * ((g0 * a) % u)) % u = u - K * d := by
    have hsub : K * ((g0 * a) % u) = (K - 1) * u + (u - K * d) := by
      have hKd : K * ((g0 * a) % u) + K * d = K * u := by rw [← Nat.mul_add, hx_neg]
      have hK1u : (K - 1) * u + u = K * u := by
        calc (K - 1) * u + u = (K - 1) * u + 1 * u := by rw [Nat.one_mul]
          _ = (K - 1 + 1) * u := (Nat.add_mul _ _ _).symm
          _ = K * u := by rw [Nat.sub_add_cancel hK1]
      omega
    rw [hsub, Nat.mul_comm (K - 1) u, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hDinv_D : (Dinv * D) % u = 1 := by rw [← mmod_r_4p, hDinv_mod]
  change (g * a) % u = y
  rw [h1, h2, ← hDy, ← Nat.mul_assoc, ← mmod_l_4p, hDinv_D, Nat.one_mul, Nat.mod_eq_of_lt hy_lt_u]

private theorem stab_pos_step_c_4p {u a d g0 c K D : Nat}
    (hu3 : 3 ≤ u) (_hd1 : 1 ≤ d) (_hc1 : 1 ≤ c) (_hK1 : 1 ≤ K) (_hD1 : 1 ≤ D)
    (hst_g0 : IsStabilizer u g0) (hst_K : IsStabilizer u (K % u)) (hst_D : IsStabilizer u (D % u))
    (hx_neg : (g0 * a) % u + d = u)
    (hKd_lt : K * d < c * u) (hdiff_lt : c * u - K * d < D * u) (hD_dvd : D ∣ c * u - K * d) :
    ∃ g, IsStabilizer u g ∧ (g * a) % u = (c * u - K * d) / D := by
  let y := (c * u - K * d) / D
  have hDy : D * y = c * u - K * d := Nat.mul_div_cancel' hD_dvd
  have hy_lt_u : y < u := by
    by_cases hge : u ≤ y
    · have : D * u ≤ D * y := Nat.mul_le_mul_left D hge; omega
    · omega
  rcases isStabilizer_inv (by omega) hst_D with ⟨Dinv, hst_Dinv, hDinv_mod⟩
  let g := (((Dinv * (K % u)) % u) * g0) % u
  have hst_g : IsStabilizer u g :=
    isStabilizer_mul (by omega) (isStabilizer_mul (by omega) hst_Dinv hst_K) hst_g0
  refine ⟨g, hst_g, ?_⟩
  have h1 : (g * a) % u = (Dinv * ((K * ((g0 * a) % u)) % u)) % u := by
    change (((((Dinv * (K % u)) % u) * g0) % u) * a) % u = _
    rw [mmod_l_4p, Nat.mul_assoc, mmod_l_4p, Nat.mul_assoc,
        ← mmod_r_4p Dinv ((K % u) * (g0 * a)), mmod_l_4p, ← mmod_r_4p K (g0 * a)]
  have h2 : (K * ((g0 * a) % u)) % u = (D * y) % u := by
    have hKd : K * ((g0 * a) % u) + K * d = K * u := by rw [← Nat.mul_add, hx_neg]
    have hadd : K * ((g0 * a) % u) + c * u = K * u + D * y := by omega
    have hmod : (K * ((g0 * a) % u) + c * u) % u = (K * u + D * y) % u := by rw [hadd]
    rw [Nat.add_mul_mod_self_right, Nat.mul_comm K u, Nat.mul_add_mod_self_left] at hmod
    exact hmod
  have hDinv_D : (Dinv * D) % u = 1 := by rw [← mmod_r_4p, hDinv_mod]
  rw [h1, h2, mmod_r_4p, ← Nat.mul_assoc, ← mmod_l_4p, hDinv_D, Nat.one_mul, Nat.mod_eq_of_lt hy_lt_u]

private theorem stab_neg_descent_c_4p {u a d g0 c K D : Nat}
    (hu3 : 3 ≤ u) (_hc1 : 1 ≤ c) (_hK1 : 1 ≤ K) (_hD1 : 1 ≤ D)
    (hst_g0 : IsStabilizer u g0) (hst_K : IsStabilizer u (K % u)) (hst_D : IsStabilizer u (D % u))
    (hx_neg : (g0 * a) % u + d = u)
    (hu_lt : c * u < K * d) (hlt : K * d - c * u < D * u) (hD_dvd : D ∣ K * d - c * u) :
    ∃ g, IsStabilizer u g ∧ (g * a) % u + (K * d - c * u) / D = u := by
  let d' := (K * d - c * u) / D
  have hDd' : D * d' = K * d - c * u := Nat.mul_div_cancel' hD_dvd
  have hd'_pos : 1 ≤ d' := Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hDd'; omega
  have hd'_lt_u : d' < u := by
    by_cases hge : u ≤ d'
    · have : D * u ≤ D * d' := Nat.mul_le_mul_left D hge; omega
    · omega
  rcases isStabilizer_inv (by omega) hst_D with ⟨Dinv, hst_Dinv, hDinv_mod⟩
  let g := (((Dinv * (K % u)) % u) * g0) % u
  have hst_g : IsStabilizer u g :=
    isStabilizer_mul (by omega) (isStabilizer_mul (by omega) hst_Dinv hst_K) hst_g0
  have hga_eq : (g * a) % u = u - d' := by
    have h1 : (g * a) % u = (Dinv * ((K * ((g0 * a) % u)) % u)) % u := by
      change (((((Dinv * (K % u)) % u) * g0) % u) * a) % u = _
      rw [mmod_l_4p, Nat.mul_assoc, mmod_l_4p, Nat.mul_assoc,
          ← mmod_r_4p Dinv ((K % u) * (g0 * a)), mmod_l_4p, ← mmod_r_4p K (g0 * a)]
    have h2 : (K * ((g0 * a) % u) + D * d') % u = 0 := by
      have hKd : K * ((g0 * a) % u) + K * d = K * u := by rw [← Nat.mul_add, hx_neg]
      have hsum : K * ((g0 * a) % u) + D * d' + c * u = K * u := by omega
      have hKu : K * u = (K - c) * u + c * u := by
        have hcK : c ≤ K := by
          by_cases hgt : K < c
          · have : K * d < c * u := by
              have h1' : K * d ≤ K * u := Nat.mul_le_mul_left K (by omega)
              have h2' : K * u < c * u := Nat.mul_lt_mul_of_pos_right hgt (by omega)
              omega
            omega
          · omega
        rw [← Nat.add_mul, Nat.sub_add_cancel hcK]
      have hsum2 : K * ((g0 * a) % u) + D * d' = (K - c) * u := by omega
      rw [hsum2, Nat.mul_mod_left]
    have h3 : (D * (u - d')) % u = (K * ((g0 * a) % u)) % u := by
      have hsum : (D * (u - d') + D * d') % u = (K * ((g0 * a) % u) + D * d') % u := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : d' ≤ u), Nat.mul_mod_left, h2]
      exact mod_eq_of_add_mod_eq_4p (by omega) hsum
    have hDinv_D : (Dinv * D) % u = 1 := by rw [← mmod_r_4p, hDinv_mod]
    rw [h1, ← h3, mmod_r_4p, ← Nat.mul_assoc, ← mmod_l_4p, hDinv_D, Nat.one_mul,
        Nat.mod_eq_of_lt (by omega : u - d' < u)]
  exact ⟨g, hst_g, by rw [hga_eq]; omega⟩

private theorem stab_neg_descent_4p {u a d g0 K D : Nat}
    (hu3 : 3 ≤ u) (hK1 : 1 ≤ K) (hD1 : 1 ≤ D)
    (hst_g0 : IsStabilizer u g0) (hst_K : IsStabilizer u (K % u)) (hst_D : IsStabilizer u (D % u))
    (hx_neg : (g0 * a) % u + d = u)
    (hu_lt : u < K * d) (hlt : K * d - u < D * u) (hD_dvd : D ∣ K * d - u) :
    ∃ g, IsStabilizer u g ∧ (g * a) % u + (K * d - u) / D = u := by
  have h1 := stab_neg_descent_c_4p (c := 1) hu3 (by omega) hK1 hD1 hst_g0 hst_K hst_D hx_neg
    (by simpa using hu_lt) (by simpa using hlt) (by simpa using hD_dvd)
  simpa using h1

/-- **Zone 0 Negative-Case Solver (`3 * B * d < u`) for General Non-105 3-Prime Moduli**. -/
private theorem solve_zone0_3p {u q1 q2 q3 B num den a w d g0 : Nat}
    (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → h % q3 ≠ 0 → Nat.gcd h u = 1)
    (hw2 : 2 ≤ w) (hw_odd : w % 2 = 1) (hw1 : w % q1 ≠ 0) (hw2' : w % q2 ≠ 0) (hw3 : w % q3 ≠ 0)
    (h3w : 3 * w ≤ B) (hw_bound : den * (B + 1) ≤ num * w)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hst_g0 : IsStabilizer u g0)
    (hd1 : 1 ≤ d) (hcop_dw : Nat.gcd d w = 1) (h3Bd : 3 * B * d < u)
    (hx_neg : (g0 * a) % u + d = u) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  have hw_cop_u : Nat.gcd w u = 1 := hcop_lt w (by omega) (by omega) hw1 hw2' hw3
  have hst_w : IsStabilizer u w := hstab w (by omega) (by omega) hw_cop_u
  rcases exists_mod_inv_coprime_4p hw2 hcop_dw with ⟨dinv, _, hdinv⟩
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
        rcases hdvd1 with ⟨c1, hc1⟩; rcases hdvd2 with ⟨c2, hc2⟩
        refine ⟨c1 - c2 * ((dinv * d) / w), ?_⟩
        rw [Nat.mul_sub, ← Nat.mul_assoc]
        have hmul : Nat.gcd dinv w * c2 * ((dinv * d) / w) = w * ((dinv * d) / w) := by rw [← hc2]
        omega
      rw [hdinv] at h1
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) h1)
        (Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
    have hwu_dvd : w ∣ u := dvd_of_coprime_mul hdinv_cop (by rw [Nat.mul_comm]; exact hwd)
    have hg : w ∣ Nat.gcd w u := Nat.dvd_gcd (Nat.dvd_refl w) hwu_dvd
    rw [hw_cop_u] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  rcases exists_cop3_dyadic_lift_9 hq1 hq1_3 hq2 h12 hq3 h23 hne105 hw_odd hw1 hw2' hw3 hk0_lt with
    ⟨j, e, hj9, _, h2e_dvd, hK1, hK2, hK3, hk'_lt⟩
  let K := k0 + j * w
  have hK_pos : 1 ≤ K := by omega
  have hK_div_le : K / 2 ^ e ≤ B := by change (k0 + j * w) / 2 ^ e ≤ B; omega
  have hst_K : IsStabilizer u (K % u) :=
    isStabilizer_of_div_pow_two_4p hu3 hu_odd hcop_lt hstab hK_pos h2e_dvd hK_div_le hK1 hK2 hK3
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
      rw [mmod_l_4p, Nat.mul_assoc, ← mmod_r_4p, hdinv, Nat.mul_one]
    rw [h1, h2]
  have hw_dvd : w ∣ u - K * d := by
    have hdiv1 := Nat.div_add_mod u w; have hdiv2 := Nat.div_add_mod (K * d) w
    have hq_le : (K * d) / w ≤ u / w := Nat.div_le_div_right (by omega)
    have hq_mul : w * ((K * d) / w) ≤ w * (u / w) := Nat.mul_le_mul_left w hq_le
    refine ⟨u / w - (K * d) / w, ?_⟩; rw [Nat.mul_sub]; omega
  have hst_w_mod : IsStabilizer u (w % u) := by
    have hw_lt_u : w < u := by
      have : 3 * B * 1 ≤ 3 * B * d := Nat.mul_le_mul_left (3 * B) hd1
      omega
    rwa [Nat.mod_eq_of_lt hw_lt_u]
  rcases stab_pos_step_4p hu3 hd1 hK_pos (by omega) hst_g0 hst_K hst_w_mod hx_neg hKd_lt_u hw_dvd with
    ⟨g, hst_g, hga_eq⟩
  refine ⟨g, hst_g, ?_⟩
  rw [hga_eq]
  have hwy_le : w * ((u - K * d) / w) ≤ u := by rw [Nat.mul_div_cancel' hw_dvd]; omega
  have h1 : den * (B + 1) * ((u - K * d) / w) ≤ num * w * ((u - K * d) / w) :=
    Nat.mul_le_mul_right _ hw_bound
  have h2 : num * w * ((u - K * d) / w) = num * (w * ((u - K * d) / w)) := Nat.mul_assoc num w _
  have h3 : num * (w * ((u - K * d) / w)) ≤ num * u := Nat.mul_le_mul_left num hwy_le
  exact Nat.le_trans h1 (h2 ▸ h3)

/-! ### Case A (`u ≤ (B + 1) * d ≤ 3 * u`, `B ≥ 31`) -/

private def caseABidirShifts (diff : Nat) : List Nat :=
  match diff % 8 with
  | 0 => [0, 4, 6, 7, 8]
  | 1 => [0, 4, 6, 7, 8]
  | 2 => [0, 4, 5, 6, 8]
  | 3 => [0, 4, 5, 6, 8]
  | 4 => [0, 2, 3, 4, 8]
  | 5 => [0, 2, 3, 4, 8]
  | 6 => [0, 1, 2, 4, 8]
  | _ => [0, 1, 2, 4, 8]

-- Each shift s in caseABidirShifts diff corresponds to K = (m1 + top(diff)) - s,
-- where top(diff) = 8 - diff%8 (for diff=0: top=8; diff=1: top=7; ...; diff=7: top=1)!
-- Let's verify:
--   diff=0 (top=8): 8 - {0,4,6,7,8} = {8, 4, 2, 1, 0} -> m1+{8,4,2,1,0} (up e=3,2,1,0 and down e=0)
--   diff=1 (top=7): 7 - {0,4,6,7,8} = {7, 3, 1, 0, -1} -> m1+{7,3,1,0,-1} (up e=3,2,1,0 and down e=0,1)
--   diff=2 (top=6): 6 - {0,4,5,6,8} = {6, 2, 1, 0, -2} -> m1+{6,2,1,0,-2} (up e=3,2,0 and down e=0,1,2)
--   diff=3 (top=5): 5 - {0,4,5,6,8} = {5, 1, 0, -1, -3} -> m1+{5,1,0,-1,-3} (up e=3,1,0 and down e=0,1,2)
--   diff=4 (top=4): 4 - {0,2,3,4,8} = {4, 2, 1, 0, -4} -> m1+{4,2,1,0,-4} (up e=3,2,1,0 and down e=0,2,3)
--   diff=5 (top=3): 3 - {0,2,3,4,8} = {3, 1, 0, -1, -5} -> m1+{3,1,0,-1,-5} (up e=3,1,0 and down e=0,1,3)
--   diff=6 (top=2): 2 - {0,1,2,4,8} = {2, 1, 0, -2, -6} -> m1+{2,1,0,-2,-6} (up e=2,0 and down e=0,1,2,3)
--   diff=7 (top=1): 1 - {0,1,2,4,8} = {1, 0, -1, -3, -7} -> m1+{1,0,-1,-3,-7} (up e=0 and down e=0,1,2,3)
private theorem check_caseA_bidir_non105 :
    (List.range 8).all (fun d => checkSubsetNon105 (caseABidirShifts d)) = true := by decide

private def caseADownShifts (diff : Nat) : List Nat :=
  (List.range 9).filter fun j => j ≤ 2 || (j ≤ 5 && j % 2 == diff % 2) || (j % 4 == diff % 4)

private theorem check_caseA_down_non105 :
    (List.range 4).all (fun d => checkSubsetNon105 (caseADownShifts d)) = true := by decide

private theorem solve_caseA_3p {u q1 q2 q3 B num den a d g0 : Nat}
    (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (hB31 : 31 ≤ B) (hBu : B + 1 < u)
    (h3_le : 3 * den ≤ num) (hdown_ok : 3 * den * (B + 1) ≤ num * (B - 7))
    (ha_cop : Nat.gcd a u = 1)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → h % q3 ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hst_g0 : IsStabilizer u g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hu_le : u ≤ (B + 1) * d) (hBd_le3 : (B + 1) * d ≤ 3 * u)
    (hx_neg : (g0 * a) % u + d = u)
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer u g1 → (g1 * a) % u + d' = u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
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
        have hsub : (g0 * a) % u = u - d := by omega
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
  have hm1_ge10 : 10 ≤ m1 := by
    by_cases hlt : m1 < 10
    · have : (m1 + 1) * d ≤ 10 * d := Nat.mul_le_mul_right d hlt
      have h1 : u < (m1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d]; omega
      have h2 : 3 * u < 30 * d := by omega
      have h3 : 32 * d ≤ (B + 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    · omega
  have hd_sq8 : (d * d) % 8 = 1 := by
    have h : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
    rw [Nat.mul_mod]; rcases h with h | h | h | h <;> rw [h]
  let rinv8 := (u * d) % 8
  have hrinv8_lt : rinv8 < 8 := Nat.mod_lt _ (by omega)
  have hrinv8_mul : (rinv8 * d) % 8 = u % 8 := by
    change (((u * d) % 8) * d) % 8 = u % 8
    rw [mmod_l_4p, Nat.mul_assoc, Nat.mul_mod u (d * d), hd_sq8, Nat.mul_one, Nat.mod_mod]
  have hdvd_of_mod_eq : ∀ {step X Y : Nat}, 1 ≤ step → Y ≤ X → X % step = Y % step → step ∣ X - Y := by
    intro step X Y hsp hYX hmod
    have h1 := Nat.div_add_mod X step; have h2 := Nat.div_add_mod Y step
    have hq : Y / step ≤ X / step := Nat.div_le_div_right hYX
    have hqm : step * (Y / step) ≤ step * (X / step) := Nat.mul_le_mul_left step hq
    refine ⟨X / step - Y / step, ?_⟩; rw [Nat.mul_sub]; omega
  -- Helper: positive win from K ≤ m1 with K ∈ [1, B] coprime to q1*q2*q3 and 2^e ∣ u - K*d
  have hwin_down : ∀ K e, 1 ≤ K → K ≤ B → K ≤ m1 →
      K % q1 ≠ 0 → K % q2 ≠ 0 → K % q3 ≠ 0 →
      2 ^ e ∣ u - K * d → den * (B + 1) * (u - K * d) ≤ num * 2 ^ e * u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro K e hK1 hKB hKm hK1' hK2' hK3' h2e hbound
    have hst_K : IsStabilizer u (K % u) := by
      rw [Nat.mod_eq_of_lt (by omega : K < u)]
      exact hstab K hK1 hKB (hcop_lt K hK1 hKB hK1' hK2' hK3')
    have hKd_lt : K * d < u := by
      have : K * d ≤ m1 * d := Nat.mul_le_mul_right d hKm
      rw [Nat.mul_comm d m1] at hdiv; omega
    have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    rcases stab_pos_step_4p hu3 hd1 hK1 h2e_pos hst_g0 hst_K (isStabilizer_pow_two_4p hu3 hu_odd e)
        hx_neg hKd_lt h2e with ⟨g, hst_g, hga_eq⟩
    refine ⟨g, hst_g, ?_⟩
    rw [hga_eq]
    have hmul : 2 ^ e * (den * (B + 1) * ((u - K * d) / 2 ^ e)) ≤ 2 ^ e * (num * u) := by
      have hrew1 : 2 ^ e * (den * (B + 1) * ((u - K * d) / 2 ^ e)) = den * (B + 1) * (u - K * d) := by
        rw [Nat.mul_left_comm (2 ^ e) (den * (B + 1)), Nat.mul_div_cancel' h2e]
      have hrew2 : 2 ^ e * (num * u) = num * 2 ^ e * u := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ e) num]
      rw [hrew1, hrew2]; exact hbound
    exact Nat.le_of_mul_le_mul_left hmul h2e_pos
  -- Helper: strict descent from K > m1 with K ∈ [1, B] coprime to q1*q2*q3, 2^e ∣ K*d - u, K*d - u < 2^e * d
  have hwin_up : ∀ K e, 1 ≤ K → K ≤ B → m1 < K →
      K % q1 ≠ 0 → K % q2 ≠ 0 → K % q3 ≠ 0 →
      2 ^ e ∣ K * d - u → K * d - u < 2 ^ e * d →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro K e hK1 hKB hKm hK1' hK2' hK3' h2e hlt_d
    have hst_K : IsStabilizer u (K % u) := by
      rw [Nat.mod_eq_of_lt (by omega : K < u)]
      exact hstab K hK1 hKB (hcop_lt K hK1 hKB hK1' hK2' hK3')
    have hu_lt : u < K * d := by
      have : (m1 + 1) * d ≤ K * d := Nat.mul_le_mul_right d hKm
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
    have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hlt_u : K * d - u < 2 ^ e * u := by
      have hd_lt_u : d < u := by
        have : 10 * d ≤ m1 * d := Nat.mul_le_mul_right d hm1_ge10
        rw [Nat.mul_comm d m1] at hdiv; omega
      exact Nat.lt_trans hlt_d (Nat.mul_lt_mul_of_pos_left hd_lt_u h2e_pos)
    rcases stab_neg_descent_4p hu3 hK1 h2e_pos hst_g0 hst_K (isStabilizer_pow_two_4p hu3 hu_odd e)
        hx_neg hu_lt hlt_u h2e with ⟨g1, hst_g1, hg1⟩
    have hd'_pos : 1 ≤ (K * d - u) / 2 ^ e := by
      have hmul := Nat.mul_div_cancel' h2e
      exact Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hmul; omega
    have hd'_lt : (K * d - u) / 2 ^ e < d := by
      have hmul := Nat.mul_div_cancel' h2e
      by_cases hge : d ≤ (K * d - u) / 2 ^ e
      · have : 2 ^ e * d ≤ 2 ^ e * ((K * d - u) / 2 ^ e) := Nat.mul_le_mul_left (2 ^ e) hge
        omega
      · omega
    exact hrec ((K * d - u) / 2 ^ e) hd'_pos hd'_lt g1 hst_g1 hg1
  have h1d_win : ∀ K e, 1 ≤ K → K ≤ B → K ≤ m1 →
      K % q1 ≠ 0 → K % q2 ≠ 0 → K % q3 ≠ 0 →
      2 ^ e ∣ u - K * d → u - K * d < 2 ^ e * d →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro K e hK1 hKB hKm hK1' hK2' hK3' h2e hlt
    apply hwin_down K e hK1 hKB hKm hK1' hK2' hK3' h2e
    have h1 : den * (B + 1) * (u - K * d) ≤ den * (B + 1) * (2 ^ e * d) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : den * (B + 1) * (2 ^ e * d) = 2 ^ e * (den * ((B + 1) * d)) := by
      rw [Nat.mul_left_comm (den * (B + 1)) (2 ^ e) d, Nat.mul_assoc den (B + 1) d]
    have h3 : den * ((B + 1) * d) ≤ den * (3 * u) := Nat.mul_le_mul_left den hBd_le3
    have h4 : den * (3 * u) ≤ num * u := by
      have : den * (3 * u) = (3 * den) * u := by rw [← Nat.mul_assoc, Nat.mul_comm den 3]
      rw [this]; exact Nat.mul_le_mul_right u h3_le
    have h5 : 2 ^ e * (num * u) = num * 2 ^ e * u := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ e) num]
    exact Nat.le_trans h1 (h2 ▸ Nat.le_trans (Nat.mul_le_mul_left (2 ^ e) (Nat.le_trans h3 h4)) (by rw [h5]; exact Nat.le_refl _))
  -- Helper: check 2^e | (K * d - u) or (u - K * d) from K % 2^e = rinv8 % 2^e
  have hmod_step : ∀ e K, e ≤ 3 → K % (2 ^ e) = rinv8 % (2 ^ e) → (K * d) % (2 ^ e) = u % (2 ^ e) := by
    intro e K he hKmod
    have h2e_dvd8 : 2 ^ e ∣ 8 := by
      have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have h1 : (K * d) % (2 ^ e) = (rinv8 * d) % (2 ^ e) := by
      rw [Nat.mul_mod K d, hKmod, ← Nat.mul_mod]
    have h2 : (rinv8 * d) % (2 ^ e) = u % (2 ^ e) := by
      rw [← Nat.mod_mod_of_dvd (rinv8 * d) h2e_dvd8, hrinv8_mul, Nat.mod_mod_of_dvd u h2e_dvd8]
    rw [h1, h2]
  by_cases hm1_small : m1 ≤ B - 8
  · -- Bidirectional dyadic (`e ≤ 3`): K = (m1 + top) - s for s ∈ caseABidirShifts diff
    let diff := (m1 + 8 - rinv8) % 8
    have hdiff_lt : diff < 8 := Nat.mod_lt _ (by omega)
    let top := 8 - diff
    let K0 := m1 + top
    have hchk := List.all_eq_true.mp check_caseA_bidir_non105 diff (List.mem_range.mpr hdiff_lt)
    have hnd : (caseABidirShifts diff).Nodup := by
      have : diff = 0 ∨ diff = 1 ∨ diff = 2 ∨ diff = 3 ∨ diff = 4 ∨ diff = 5 ∨ diff = 6 ∨ diff = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> (unfold caseABidirShifts; rw [h]; decide)
    have hS_lt : ∀ s, s ∈ caseABidirShifts diff → s * 1 ≤ K0 := by
      intro s hs
      have hle : s ≤ 8 := by
        have : diff = 0 ∨ diff = 1 ∨ diff = 2 ∨ diff = 3 ∨ diff = 4 ∨ diff = 5 ∨ diff = 6 ∨ diff = 7 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> (unfold caseABidirShifts at hs; rw [h] at hs; simp at hs; omega)
      omega
    rcases exists_cop3_of_checkSubsetNon105_any hq1 hq1_3 hq2 h12 hq3 h23 hne105
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        hS_lt hnd hchk with ⟨s, hs_mem, hK1', hK2', hK3'⟩
    rw [Nat.mul_one] at hK1' hK2' hK3'
    let K := K0 - s
    -- Helper: dispatch K = m1 - j (down, e) or K = m1 + j (up, e)
    have hgo_down : ∀ j e, e ≤ 3 → j < 2 ^ e → K = m1 - j → (m1 - j) % (2 ^ e) = rinv8 % (2 ^ e) →
        ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
      intro j e he hj hKeq hmod
      have h2e_le8 : 2 ^ e ≤ 8 := by
        have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      have hKd_le : K * d ≤ u := by
        have : K * d ≤ m1 * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.mul_comm d m1] at hdiv; omega
      have h2e : 2 ^ e ∣ u - K * d :=
        hdvd_of_mod_eq Nat.one_le_two_pow hKd_le (hmod_step e K he (by rw [hKeq]; exact hmod)).symm
      have hlt : u - K * d < 2 ^ e * d := by
        have h1 : u - K * d = r1 + j * d := by
          have : (m1 - j) * d + j * d = m1 * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          rw [hKeq]; rw [Nat.mul_comm d m1] at hdiv; omega
        have h2 : (j + 1) * d ≤ 2 ^ e * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      exact h1d_win K e (by omega) (by omega) (by omega) hK1' hK2' hK3' h2e hlt
    have hgo_up : ∀ j e, e ≤ 3 → 1 ≤ j → j ≤ 2 ^ e → K = m1 + j → (m1 + j) % (2 ^ e) = rinv8 % (2 ^ e) →
        ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
      intro j e he hj1 hjle hKeq hmod
      have h2e_le8 : 2 ^ e ≤ 8 := by
        have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      have hu_le' : u ≤ K * d := by
        have : (m1 + 1) * d ≤ K * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
      have h2e : 2 ^ e ∣ K * d - u :=
        hdvd_of_mod_eq Nat.one_le_two_pow hu_le' (hmod_step e K he (by rw [hKeq]; exact hmod))
      have hlt : K * d - u < 2 ^ e * d := by
        have h1 : K * d - u = j * d - r1 := by
          have : (m1 + j) * d = m1 * d + j * d := Nat.add_mul m1 j d
          rw [hKeq]; rw [Nat.mul_comm d m1] at hdiv; omega
        have h2 : j * d ≤ 2 ^ e * d := Nat.mul_le_mul_right d hjle
        have hjd_pos : 1 ≤ j * d := Nat.mul_pos hj1 hd1
        omega
      exact hwin_up K e (by rw [hKeq]; omega) (by rw [hKeq]; omega) (by rw [hKeq]; omega) hK1' hK2' hK3' h2e hlt
    have hm1_mod8 : m1 % 8 = (rinv8 + diff) % 8 := by
      have : (m1 + 8 - rinv8) % 8 = diff := rfl
      omega
    have hdiff_cases : diff = 0 ∨ diff = 1 ∨ diff = 2 ∨ diff = 3 ∨ diff = 4 ∨ diff = 5 ∨ diff = 6 ∨ diff = 7 := by omega
    rcases hdiff_cases with hd0 | hd0 | hd0 | hd0 | hd0 | hd0 | hd0 | hd0
    · unfold caseABidirShifts at hs_mem; rw [hd0] at hs_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact hgo_up 8 3 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 4 2 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 2 1 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 1 0 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 0 0 (by omega) (by decide) (by omega) (by omega)
    · unfold caseABidirShifts at hs_mem; rw [hd0] at hs_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact hgo_up 7 3 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 3 2 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 1 1 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 0 0 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 1 1 (by omega) (by decide) (by omega) (by omega)
    · unfold caseABidirShifts at hs_mem; rw [hd0] at hs_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact hgo_up 6 3 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 2 2 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 1 0 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 0 0 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 2 2 (by omega) (by decide) (by omega) (by omega)
    · unfold caseABidirShifts at hs_mem; rw [hd0] at hs_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact hgo_up 5 3 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 1 2 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 0 0 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 1 1 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 3 2 (by omega) (by decide) (by omega) (by omega)
    · unfold caseABidirShifts at hs_mem; rw [hd0] at hs_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact hgo_up 4 3 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 2 1 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 1 0 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 0 0 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 4 3 (by omega) (by decide) (by omega) (by omega)
    · unfold caseABidirShifts at hs_mem; rw [hd0] at hs_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact hgo_up 3 3 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 1 1 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 0 0 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 1 1 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 5 3 (by omega) (by decide) (by omega) (by omega)
    · unfold caseABidirShifts at hs_mem; rw [hd0] at hs_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact hgo_up 2 3 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_up 1 0 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 0 0 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 2 2 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 6 3 (by omega) (by decide) (by omega) (by omega)
    · unfold caseABidirShifts at hs_mem; rw [hd0] at hs_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl | rfl | rfl
      · exact hgo_up 1 3 (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 0 0 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 1 1 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 3 2 (by omega) (by decide) (by omega) (by omega)
      · exact hgo_down 7 3 (by omega) (by decide) (by omega) (by omega)
  · -- Down-only (`m1 > B - 8`): `j ∈ caseADownShifts diff4` gives `r_pos < 3 * d`!
    have hm1_ge : B - 7 ≤ m1 := by omega
    let diff4 := (m1 + 4 - rinv8 % 4) % 4
    have hdiff4_lt : diff4 < 4 := Nat.mod_lt _ (by omega)
    have hchk := List.all_eq_true.mp check_caseA_down_non105 diff4 (List.mem_range.mpr hdiff4_lt)
    have hnd : (caseADownShifts diff4).Nodup := (List.nodup_range (n := 9)).filter _
    have hS_lt : ∀ j, j ∈ caseADownShifts diff4 → j * 1 ≤ m1 := by
      intro j hj
      have hj9 : j < 9 := List.mem_range.mp (List.mem_filter.mp hj).1
      omega
    rcases exists_cop3_of_checkSubsetNon105_any hq1 hq1_3 hq2 h12 hq3 h23 hne105
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        hS_lt hnd hchk with ⟨j, hj_mem, hK1', hK2', hK3'⟩
    rw [Nat.mul_one] at hK1' hK2' hK3'
    have hj_filt := List.mem_filter.mp hj_mem
    have hj9 : j < 9 := List.mem_range.mp hj_filt.1
    have hj_cond := hj_filt.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj_cond
    let K := m1 - j
    have hKd_le : K * d ≤ u := by
      have : K * d ≤ m1 * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.mul_comm d m1] at hdiv; omega
    have hsub_eq : u - K * d = r1 + j * d := by
      change u - (m1 - j) * d = r1 + j * d
      have : (m1 - j) * d + j * d = m1 * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_comm d m1] at hdiv; omega
    -- Win bound: for any e with u - K*d ≤ 3 * 2^e * d, since (B - 7)*d ≤ m1*d ≤ u and 3*den*(B+1) ≤ num*(B-7),
    -- den*(B+1)*(u - K*d) ≤ den*(B+1)*(3 * 2^e * d) = 2^e * (3*den*(B+1)) * d ≤ 2^e * num * (B-7) * d ≤ num * 2^e * u!
    have h3d_win : ∀ e, 2 ^ e ∣ u - K * d → u - K * d ≤ 3 * 2 ^ e * d →
        ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
      intro e h2e hle3
      apply hwin_down K e (by omega) (by omega) (by omega) hK1' hK2' hK3' h2e
      have h1 : den * (B + 1) * (u - K * d) ≤ den * (B + 1) * (3 * 2 ^ e * d) :=
        Nat.mul_le_mul_left _ hle3
      have h2 : den * (B + 1) * (3 * 2 ^ e * d) = 2 ^ e * (3 * den * (B + 1) * d) := by
        calc den * (B + 1) * (3 * 2 ^ e * d)
            = den * (B + 1) * (2 ^ e * (3 * d)) := by rw [Nat.mul_comm 3 (2 ^ e), Nat.mul_assoc (2 ^ e) 3 d]
          _ = 2 ^ e * (den * (B + 1) * (3 * d)) := by rw [Nat.mul_left_comm]
          _ = 2 ^ e * (3 * den * (B + 1) * d) := by
              congr 1
              calc den * (B + 1) * (3 * d) = (den * (B + 1) * 3) * d := (Nat.mul_assoc _ _ _).symm
                _ = (3 * (den * (B + 1))) * d := by rw [Nat.mul_comm (den * (B + 1)) 3]
                _ = 3 * den * (B + 1) * d := by rw [Nat.mul_assoc 3 den (B + 1)]
      have h3 : 3 * den * (B + 1) * d ≤ num * (B - 7) * d := Nat.mul_le_mul_right d hdown_ok
      have h4 : (B - 7) * d ≤ u := by
        have : (B - 7) * d ≤ m1 * d := Nat.mul_le_mul_right d hm1_ge
        rw [Nat.mul_comm d m1] at hdiv; omega
      have h5 : num * (B - 7) * d ≤ num * u := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left num h4
      have h6 : 2 ^ e * (num * u) = num * 2 ^ e * u := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ e) num]
      exact Nat.le_trans h1 (h2 ▸ Nat.le_trans (Nat.mul_le_mul_left (2 ^ e) (Nat.le_trans h3 h5)) (by rw [h6]; exact Nat.le_refl _))
    rcases hj_cond with (hj2 | ⟨hj5, hj2m⟩) | hj4m
    · apply h3d_win 0 (by simp)
      have : (j + 1) * d ≤ 3 * 1 * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have hKmod2 : K % 2 = rinv8 % 2 := by omega
      have h2_dvd : 2 ^ 1 ∣ u - K * d :=
        hdvd_of_mod_eq (by decide) hKd_le (hmod_step 1 K (by omega) hKmod2).symm
      apply h3d_win 1 h2_dvd
      have : (j + 1) * d ≤ 3 * 2 ^ 1 * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have hKmod4 : K % 4 = rinv8 % 4 := by omega
      have h4_dvd : 2 ^ 2 ∣ u - K * d :=
        hdvd_of_mod_eq (by decide) hKd_le (hmod_step 2 K (by omega) hKmod4).symm
      apply h3d_win 2 h4_dvd
      have : (j + 1) * d ≤ 3 * 2 ^ 2 * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega

/-! ### Universal Zone 2 Single-Parameter Mixed-Parity `t` Engine (All Non-105 3-Prime Moduli) -/

private theorem solve_zone2_3p_of_template {u q1 q2 q3 B num den a d g0 t Z : Nat}
    (d4Lo d4Hi eLo eHi oLo oHi : Nat)
    (hchk : checkTemplateNon105 d4Lo d4Hi eLo eHi oLo oHi = true)
    (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → h % q3 ≠ 0 → Nat.gcd h u = 1)
    (ht2 : 2 ≤ t) (ht_leB : t ≤ B) (ht_odd : t % 2 = 1)
    (ht1 : t % q1 ≠ 0) (ht2' : t % q2 ≠ 0) (ht3 : t % q3 ≠ 0)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hst_g0 : IsStabilizer u g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr1_pos : 1 ≤ u % d) (hBu : B < u)
    (hx_neg : (g0 * a) % u + d = u)
    (hZ_lt : Z < t) (hZ_dvd : t ∣ u % d + Z * d)
    (hd4_lo_ok : d4Lo ≤ d4Hi → u / d + t ≤ 4 * B + Z + d4Lo * t)
    (hd4_hi_ok : d4Lo ≤ d4Hi → d4Hi ≤ 10 ∧ (1 ≤ d4Hi →
        Z + (d4Hi - 1) * t < u / d ∧
        den * (B + 1) * (Z + (d4Hi - 1) * t + 1) ≤ num * t * (u / d)))
    (he_lo_ok : eLo ≤ eHi → u / d + t ≤ 2 * B + Z + eLo * t)
    (he_hi_ok : eLo ≤ eHi → eHi ≤ 10 ∧ (1 ≤ eHi →
        Z + (eHi - 1) * t < u / d ∧
        den * (B + 1) * (Z + (eHi - 1) * t + 1) ≤ num * t * (u / d)))
    (ho_lo_ok : oLo ≤ oHi → 1 ≤ oLo ∧ u / d + t ≤ B + Z + oLo * t)
    (ho_hi_ok : oLo ≤ oHi → oHi ≤ 10 ∧
        Z + (oHi - 1) * t < u / d ∧
        den * (B + 1) * (Z + (oHi - 1) * t + 1) ≤ 2 * num * t * (u / d))
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer u g1 → (g1 * a) % u + d' = u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  let m1 := u / d
  let r1 := u % d
  have hdiv : d * m1 + r1 = u := Nat.div_add_mod u d
  have hr1_lt : r1 < d := Nat.mod_lt u (by omega)
  have ht_cop_u : Nat.gcd t u = 1 := hcop_lt t (by omega) ht_leB ht1 ht2' ht3
  have hst_t : IsStabilizer u (t % u) := by
    rw [Nat.mod_eq_of_lt (by omega : t < u)]
    exact hstab t (by omega) ht_leB ht_cop_u
  have hst_2t : IsStabilizer u ((2 * t) % u) :=
    isStabilizer_mul (by omega) (isStabilizer_two hu3 hu_odd) (hstab t (by omega) ht_leB ht_cop_u)
  let K0 := m1 + t - Z
  have hK0_pos : 1 ≤ K0 := by change 1 ≤ m1 + t - Z; have _ := Nat.zero_le m1; omega
  let p0 := (K0 * (t % 4)) % 4
  have hp0_lt : p0 < 4 := Nat.mod_lt _ (by omega)
  let S := templateSubset d4Lo d4Hi eLo eHi oLo oHi p0
  have hS_chk : checkSubsetNon105 S = true :=
    List.all_eq_true.mp hchk p0 (List.mem_range.mpr hp0_lt)
  have hS_nd : S.Nodup := (List.nodup_range (n := 11)).filter _
  have hS_lt : ∀ j', j' ∈ S → j' * t ≤ K0 := by
    intro j' hj'
    have hf := (List.mem_filter.mp hj').2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    rcases hf with (⟨⟨hlo, hhi⟩, _⟩ | ⟨⟨hlo, hhi⟩, _⟩) | ⟨⟨hlo, hhi⟩, _⟩
    · by_cases hj0 : j' = 0
      · rw [hj0, Nat.zero_mul]; omega
      · have hhi' := (hd4_hi_ok (by omega)).2 (by omega)
        have h1 : (j' - 1) * t ≤ (d4Hi - 1) * t := Nat.mul_le_mul_right t (by omega)
        have h2 : j' * t = (j' - 1) * t + t := by
          calc j' * t = (j' - 1 + 1) * t := by rw [Nat.sub_add_cancel (by omega)]
            _ = (j' - 1) * t + t := by rw [Nat.add_mul, Nat.one_mul]
        omega
    · by_cases hj0 : j' = 0
      · rw [hj0, Nat.zero_mul]; omega
      · have hhi' := (he_hi_ok (by omega)).2 (by omega)
        have h1 : (j' - 1) * t ≤ (eHi - 1) * t := Nat.mul_le_mul_right t (by omega)
        have h2 : j' * t = (j' - 1) * t + t := by
          calc j' * t = (j' - 1 + 1) * t := by rw [Nat.sub_add_cancel (by omega)]
            _ = (j' - 1) * t + t := by rw [Nat.add_mul, Nat.one_mul]
        omega
    · have hlo' := (ho_lo_ok (by omega)).1
      have hhi' := (ho_hi_ok (by omega)).2.1
      have h1 : (j' - 1) * t ≤ (oHi - 1) * t := Nat.mul_le_mul_right t (by omega)
      have h2 : j' * t = (j' - 1) * t + t := by
        calc j' * t = (j' - 1 + 1) * t := by rw [Nat.sub_add_cancel (by omega)]
          _ = (j' - 1) * t + t := by rw [Nat.add_mul, Nat.one_mul]
      omega
  rcases exists_cop3_of_checkSubsetNon105_any hq1 hq1_3 hq2 h12 hq3 h23 hne105 ht1 ht2' ht3
      hS_lt hS_nd hS_chk with ⟨j', hj'_mem, hK1, hK2, hK3⟩
  let K := K0 - j' * t
  have hj'_lt11 : j' < 11 := List.mem_range.mp (List.mem_filter.mp hj'_mem).1
  have hcase := (List.mem_filter.mp hj'_mem).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcase
  have hK_mod4 : K % 4 = (t * (p0 + 12 - j')) % 4 := by
    have ht4_sq : ((t % 4) * (t % 4)) % 4 = 1 := by
      have : t % 4 = 1 ∨ t % 4 = 3 := by omega
      rcases this with h | h <;> rw [h]
    have htp : (t * p0) % 4 = K0 % 4 := by
      change (t * ((K0 * (t % 4)) % 4)) % 4 = K0 % 4
      rw [mmod_r_4p]
      have hrew : t * (K0 * (t % 4)) = K0 * (t * (t % 4)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm t K0, Nat.mul_assoc]
      rw [hrew, Nat.mul_mod K0 (t * (t % 4)), Nat.mul_mod t (t % 4), Nat.mod_mod,
          ht4_sq, Nat.mul_one, Nat.mod_mod]
    have hKe : K + j' * t = K0 := Nat.sub_add_cancel (hS_lt j' hj'_mem)
    have hadd : (K + j' * t) % 4 = (t * (p0 + 12 - j') + j' * t) % 4 := by
      rw [hKe, ← htp]
      have heq : t * (p0 + 12 - j') + j' * t = t * p0 + 4 * (3 * t) := by
        rw [Nat.mul_comm j' t, ← Nat.mul_add, show p0 + 12 - j' + j' = p0 + 12 by omega, Nat.mul_add]
        omega
      rw [heq, Nat.add_mul_mod_self_left]
    exact mod_eq_of_add_mod_eq_4p (by omega) hadd
  -- Helper for j' = 0 (strict descent d' = (K0 * d - u) / t < d)
  have hneg_desc : IsStabilizer u (K0 % u) →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro hst_K0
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
      omega
    have ht_dvd_sub : t ∣ K0 * d - u := by
      have hadd : (K0 * d - u) + (r1 + Z * d) = t * d := by
        have h1' : (t - Z) * d + Z * d = t * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rcases hZ_dvd with ⟨q, hq⟩
      have hle : q ≤ d := Nat.le_of_mul_le_mul_left (by omega : t * q ≤ t * d) (by omega)
      refine ⟨d - q, ?_⟩; rw [Nat.mul_sub]; omega
    have hlt2 : K0 * d - u < t * u := by
      have hd_lt_u : d < u := by
        by_cases hge : u ≤ d
        · exfalso
          have hdeq : d = u := by omega
          have : r1 = 0 := by change u % d = 0; rw [hdeq, Nat.mod_self]
          omega
        · omega
      exact Nat.lt_trans hsub_lt (Nat.mul_lt_mul_of_pos_left hd_lt_u (by omega))
    rcases stab_neg_descent_4p hu3 hK0_pos (by omega : 1 ≤ t) hst_g0 hst_K0 hst_t hx_neg hu_lt_K0d hlt2 ht_dvd_sub with
      ⟨g1, hsg1, hg1⟩
    have hd'_pos : 1 ≤ (K0 * d - u) / t := by
      have hmul := Nat.mul_div_cancel' ht_dvd_sub
      exact Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hmul; omega
    have hd'_lt : (K0 * d - u) / t < d := by
      have hmul := Nat.mul_div_cancel' ht_dvd_sub
      by_cases hge : d ≤ (K0 * d - u) / t
      · have : t * d ≤ t * ((K0 * d - u) / t) := Nat.mul_le_mul_left t hge; omega
      · omega
    exact hrec ((K0 * d - u) / t) hd'_pos hd'_lt g1 hsg1 hg1
  -- Helper for j' ≥ 1 positive win (divisor D = t or D = 2*t)
  have hpos_win : ∀ (hi : Nat) (use2 : Bool), 1 ≤ j' → j' ≤ hi →
      Z + (hi - 1) * t < m1 →
      den * (B + 1) * (Z + (hi - 1) * t + 1) ≤ (if use2 then 2 else 1) * num * t * m1 →
      (use2 = true → K % 2 = 1) →
      IsStabilizer u (K % u) →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro hi use2 hj1 hjhi hZhi hbound hoddK hst_K
    have hj_sub : Z + (j' - 1) * t < m1 := by
      have : (j' - 1) * t ≤ (hi - 1) * t := Nat.mul_le_mul_right t (by omega)
      omega
    have hK_eq_sub : K = m1 - (Z + (j' - 1) * t) := by
      have h1 : j' * t = t + (j' - 1) * t := by
        calc j' * t = (1 + (j' - 1)) * t := by congr 1; omega
          _ = t + (j' - 1) * t := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hK_pos : 1 ≤ K := by omega
    have hKd_lt : K * d < u := by
      have : K * d ≤ m1 * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.mul_comm d m1] at hdiv; omega
    have hsub_eq : u - K * d = r1 + (Z + (j' - 1) * t) * d := by
      have h1 : K * d + (Z + (j' - 1) * t) * d = m1 * d := by
        rw [← Nat.add_mul, hK_eq_sub, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_comm d m1] at hdiv; omega
    have ht_dvd_sub : t ∣ u - K * d := by
      rw [hsub_eq, Nat.add_mul, ← Nat.add_assoc]
      refine Nat.dvd_add hZ_dvd ?_
      rw [Nat.mul_assoc, Nat.mul_comm t d, ← Nat.mul_assoc]
      exact Nat.dvd_mul_left t ((j' - 1) * d)
    have hsub_lt : u - K * d < (Z + (hi - 1) * t + 1) * d := by
      have h1 : (Z + (j' - 1) * t) * d ≤ (Z + (hi - 1) * t) * d :=
        Nat.mul_le_mul_right d (Nat.add_le_add_left (Nat.mul_le_mul_right t (by omega)) Z)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hm1d_le : m1 * d ≤ u := by rw [Nat.mul_comm d m1] at hdiv; omega
    cases use2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul] at hbound
      rcases stab_pos_step_4p hu3 hd1 hK_pos (by omega : 1 ≤ t) hst_g0 hst_K hst_t hx_neg hKd_lt ht_dvd_sub with
        ⟨g, hsg, hga_eq⟩
      refine ⟨g, hsg, ?_⟩
      rw [hga_eq]
      have hmul : t * (den * (B + 1) * ((u - K * d) / t)) ≤ t * (num * u) := by
        have hrew1 : t * (den * (B + 1) * ((u - K * d) / t)) = den * (B + 1) * (u - K * d) := by
          rw [Nat.mul_left_comm t (den * (B + 1)), Nat.mul_div_cancel' ht_dvd_sub]
        have h1 : den * (B + 1) * (u - K * d) ≤ den * (B + 1) * ((Z + (hi - 1) * t + 1) * d) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : den * (B + 1) * ((Z + (hi - 1) * t + 1) * d) = den * (B + 1) * (Z + (hi - 1) * t + 1) * d :=
          (Nat.mul_assoc _ _ _).symm
        have h3 : den * (B + 1) * (Z + (hi - 1) * t + 1) * d ≤ num * t * m1 * d :=
          Nat.mul_le_mul_right d hbound
        have h4 : num * t * m1 * d ≤ t * (num * u) := by
          calc num * t * m1 * d = t * (num * (m1 * d)) := by
                rw [Nat.mul_comm num t, Nat.mul_assoc t num m1, Nat.mul_assoc t (num * m1) d, Nat.mul_assoc num m1 d]
            _ ≤ t * (num * u) := Nat.mul_le_mul_left t (Nat.mul_le_mul_left num hm1d_le)
        rw [hrew1]; exact Nat.le_trans h1 (h2 ▸ Nat.le_trans h3 h4)
      exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < t)
    | true =>
      simp only [↓reduceIte] at hbound
      have hK_odd : K % 2 = 1 := hoddK rfl
      have h2_dvd_sub : 2 ∣ u - K * d := by
        have hKd_odd : (K * d) % 2 = 1 := by rw [Nat.mul_mod, hK_odd, hd_odd]
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have h2t_dvd : 2 * t ∣ u - K * d := by
        have hcop2t : Nat.gcd 2 t = 1 := by
          rw [Nat.gcd_rec, ht_odd]; decide
        rcases h2_dvd_sub with ⟨q2, hq2⟩
        have ht_dvd_q2 : t ∣ q2 := dvd_of_coprime_mul hcop2t (by rw [← hq2]; exact ht_dvd_sub)
        rcases ht_dvd_q2 with ⟨q3, hq3⟩
        exact ⟨q3, by rw [hq2, hq3, Nat.mul_assoc]⟩
      rcases stab_pos_step_4p hu3 hd1 hK_pos (by omega : 1 ≤ 2 * t) hst_g0 hst_K hst_2t hx_neg hKd_lt h2t_dvd with
        ⟨g, hsg, hga_eq⟩
      refine ⟨g, hsg, ?_⟩
      rw [hga_eq]
      have hmul : (2 * t) * (den * (B + 1) * ((u - K * d) / (2 * t))) ≤ (2 * t) * (num * u) := by
        have hrew1 : (2 * t) * (den * (B + 1) * ((u - K * d) / (2 * t))) = den * (B + 1) * (u - K * d) := by
          rw [Nat.mul_left_comm (2 * t) (den * (B + 1)), Nat.mul_div_cancel' h2t_dvd]
        have h1 : den * (B + 1) * (u - K * d) ≤ den * (B + 1) * ((Z + (hi - 1) * t + 1) * d) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : den * (B + 1) * ((Z + (hi - 1) * t + 1) * d) = den * (B + 1) * (Z + (hi - 1) * t + 1) * d :=
          (Nat.mul_assoc _ _ _).symm
        have h3 : den * (B + 1) * (Z + (hi - 1) * t + 1) * d ≤ 2 * num * t * m1 * d :=
          Nat.mul_le_mul_right d hbound
        have h4 : 2 * num * t * m1 * d ≤ (2 * t) * (num * u) := by
          calc 2 * num * t * m1 * d = (2 * t) * (num * (m1 * d)) := by
                rw [Nat.mul_assoc 2 num t, Nat.mul_comm num t, ← Nat.mul_assoc 2 t num,
                    Nat.mul_assoc (2 * t) num m1, Nat.mul_assoc (2 * t) (num * m1) d, Nat.mul_assoc num m1 d]
            _ ≤ (2 * t) * (num * u) := Nat.mul_le_mul_left (2 * t) (Nat.mul_le_mul_left num hm1d_le)
        rw [hrew1]; exact Nat.le_trans h1 (h2 ▸ Nat.le_trans h3 h4)
      exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 2 * t)
  -- Dispatch on the three template branches: div4, even, odd!
  rcases hcase with (⟨⟨hlo, hhi⟩, hmod4⟩ | ⟨⟨hlo, hhi⟩, hmod2⟩) | ⟨⟨hlo, hhi⟩, hmod2⟩
  · -- div4 branch
    have hK_div4 : 2 ^ 2 ∣ K := by
      have : K % 4 = 0 := by rw [hK_mod4, Nat.mul_mod, hmod4, Nat.mul_zero, Nat.zero_mod]
      exact Nat.dvd_of_mod_eq_zero this
    have hK_le4B : K ≤ 4 * B := by
      have h1 := hd4_lo_ok (by omega)
      have h2 : d4Lo * t ≤ j' * t := Nat.mul_le_mul_right t hlo
      omega
    by_cases hj0 : j' = 0
    · subst hj0
      have hK_eq : K = K0 := by simp [K]
      rw [hK_eq] at hK_div4 hK_le4B
      simp only [Nat.zero_mul, Nat.sub_zero] at hK1 hK2 hK3
      exact hneg_desc (isStabilizer_of_div_pow_two_4p hu3 hu_odd hcop_lt hstab hK0_pos hK_div4 (by omega) hK1 hK2 hK3)
    · have hhi' := (hd4_hi_ok (by omega)).2 (by omega)
      have hK_pos : 1 ≤ K := by
        have h1 : (j' - 1) * t ≤ (d4Hi - 1) * t := Nat.mul_le_mul_right t (by omega)
        have h2 : j' * t = t + (j' - 1) * t := by
          calc j' * t = (1 + (j' - 1)) * t := by congr 1; omega
            _ = t + (j' - 1) * t := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hst_K := isStabilizer_of_div_pow_two_4p hu3 hu_odd hcop_lt hstab hK_pos hK_div4 (by omega) hK1 hK2 hK3
      exact hpos_win d4Hi false (by omega) hhi hhi'.1 (by simpa using hhi'.2) (fun h => by simp at h) hst_K
  · -- even branch
    have hK_div2 : 2 ^ 1 ∣ K := by
      have : K % 2 = 0 := by
        have h42 : ∀ n, n % 4 % 2 = n % 2 := fun n => by omega
        rw [← h42 K, hK_mod4, h42, Nat.mul_mod, hmod2, Nat.mul_zero, Nat.zero_mod]
      exact Nat.dvd_of_mod_eq_zero this
    have hK_le2B : K ≤ 2 * B := by
      have h1 := he_lo_ok (by omega)
      have h2 : eLo * t ≤ j' * t := Nat.mul_le_mul_right t hlo
      omega
    by_cases hj0 : j' = 0
    · subst hj0
      have hK_eq : K = K0 := by simp [K]
      rw [hK_eq] at hK_div2 hK_le2B
      simp only [Nat.zero_mul, Nat.sub_zero] at hK1 hK2 hK3
      exact hneg_desc (isStabilizer_of_div_pow_two_4p hu3 hu_odd hcop_lt hstab hK0_pos hK_div2 (by omega) hK1 hK2 hK3)
    · have hhi' := (he_hi_ok (by omega)).2 (by omega)
      have hK_pos : 1 ≤ K := by
        have h1 : (j' - 1) * t ≤ (eHi - 1) * t := Nat.mul_le_mul_right t (by omega)
        have h2 : j' * t = t + (j' - 1) * t := by
          calc j' * t = (1 + (j' - 1)) * t := by congr 1; omega
            _ = t + (j' - 1) * t := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hst_K := isStabilizer_of_div_pow_two_4p hu3 hu_odd hcop_lt hstab hK_pos hK_div2 (by omega) hK1 hK2 hK3
      exact hpos_win eHi false (by omega) hhi hhi'.1 (by simpa using hhi'.2) (fun h => by simp at h) hst_K
  · -- odd branch (`1 ≤ oLo ≤ j' ≤ oHi`)
    have hlo' := ho_lo_ok (by omega)
    have hhi' := ho_hi_ok (by omega)
    have hK_leB : K ≤ B := by
      have h2 : oLo * t ≤ j' * t := Nat.mul_le_mul_right t hlo
      omega
    have hK_pos : 1 ≤ K := by
      have h1 : (j' - 1) * t ≤ (oHi - 1) * t := Nat.mul_le_mul_right t (by omega)
      have h2 : j' * t = t + (j' - 1) * t := by
        calc j' * t = (1 + (j' - 1)) * t := by congr 1; omega
          _ = t + (j' - 1) * t := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hK_odd : K % 2 = 1 := by
      have h42 : ∀ n, n % 4 % 2 = n % 2 := fun n => by omega
      rw [← h42 K, hK_mod4, h42, Nat.mul_mod, ht_odd, hmod2]
    have hst_K : IsStabilizer u (K % u) := by
      rw [Nat.mod_eq_of_lt (by omega : K < u)]
      exact hstab K hK_pos hK_leB (hcop_lt K hK_pos hK_leB hK1 hK2 hK3)
    exact hpos_win oHi true (by omega) hhi hhi'.2.1 (by simpa using hhi'.2.2) (fun _ => hK_odd) hst_K


/-! ## Section 3: Large-`B` Negative-Case Solvers (`18/5` for `B ≥ 626`, `4u` for `B ≥ 280`) -/

private theorem two_mul_le_sq_add_sq_4p (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · let d := b - a
    have h1 : b = a + d := (Nat.add_sub_cancel' h).symm
    have h2 : a * a + b * b = 2 * (a * a) + 2 * (a * d) + d * d := by
      calc a * a + b * b = a * a + (a + d) * (a + d) := by rw [h1]
        _ = a * a + (a * a + a * d + (d * a + d * d)) := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        _ = 2 * (a * a) + 2 * (a * d) + d * d := by rw [Nat.mul_comm d a]; omega
    have h3 : 2 * a * b = 2 * (a * a) + 2 * (a * d) := by
      calc 2 * a * b = 2 * a * (a + d) := by rw [h1]
        _ = 2 * a * a + 2 * a * d := Nat.mul_add _ _ _
        _ = 2 * (a * a) + 2 * (a * d) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  · let d := a - b
    have h1 : a = b + d := (Nat.add_sub_cancel' (by omega : b ≤ a)).symm
    have h2 : a * a + b * b = 2 * (b * b) + 2 * (b * d) + d * d := by
      calc a * a + b * b = (b + d) * (b + d) + b * b := by rw [h1]
        _ = (b * b + b * d + (d * b + d * d)) + b * b := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        _ = 2 * (b * b) + 2 * (b * d) + d * d := by rw [Nat.mul_comm d b]; omega
    have h3 : 2 * a * b = 2 * (b * b) + 2 * (b * d) := by
      calc 2 * a * b = 2 * ((b + d) * b) := by rw [h1, Nat.mul_assoc]
        _ = 2 * (b * b + d * b) := by rw [Nat.add_mul]
        _ = 2 * (b * b) + 2 * (b * d) := by rw [Nat.mul_add, Nat.mul_comm d b]
    omega

private theorem check_tpl_0_3_1_6     : checkTemplateNon105 2 1 0 3 1 6 = true := by decide
private theorem check_tpl_0_4_2_6     : checkTemplateNon105 2 1 0 4 2 6 = true := by decide
private theorem check_tpl_0_5_3_6     : checkTemplateNon105 2 1 0 5 3 6 = true := by decide
private theorem check_tpl_0_6_4_6     : checkTemplateNon105 2 1 0 6 4 6 = true := by decide
private theorem check_tpl_1_6_4_7     : checkTemplateNon105 2 1 1 6 4 7 = true := by decide
private theorem check_tpl_1_7_5_7     : checkTemplateNon105 2 1 1 7 5 7 = true := by decide
private theorem check_tpl_07_27_58    : checkTemplateNon105 0 7 2 7 5 8 = true := by decide
private theorem check_tpl_08_28_68    : checkTemplateNon105 0 8 2 8 6 8 = true := by decide
private theorem check_tpl_08_38_68    : checkTemplateNon105 0 8 3 8 6 8 = true := by decide
private theorem check_tpl_09_39_79    : checkTemplateNon105 0 9 3 9 7 9 = true := by decide
private theorem check_tpl_09_49_79    : checkTemplateNon105 0 9 4 9 7 9 = true := by decide
private theorem check_tpl_010_510_810 : checkTemplateNon105 0 10 5 10 8 10 = true := by decide

private theorem odd_bound_of_ratio_4p {B num den t m1 Z oHi : Nat}
    (hZ : Z < t) (h1 : 1 ≤ oHi)
    (hr : oHi * den * (B + 1) ≤ 2 * num * m1) :
    den * (B + 1) * (Z + (oHi - 1) * t + 1) ≤ 2 * num * t * m1 := by
  have hle : Z + (oHi - 1) * t + 1 ≤ oHi * t := by
    have : oHi * t = (oHi - 1) * t + t := by
      calc oHi * t = (oHi - 1 + 1) * t := by rw [Nat.sub_add_cancel h1]
        _ = (oHi - 1) * t + t := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hstep1 : den * (B + 1) * (Z + (oHi - 1) * t + 1) ≤ den * (B + 1) * (oHi * t) :=
    Nat.mul_le_mul_left _ hle
  have hrew1 : den * (B + 1) * (oHi * t) = oHi * den * (B + 1) * t := by
    calc den * (B + 1) * (oHi * t) = den * (B + 1) * oHi * t := (Nat.mul_assoc _ oHi t).symm
      _ = oHi * (den * (B + 1)) * t := by rw [Nat.mul_comm (den * (B + 1)) oHi]
      _ = oHi * den * (B + 1) * t := by rw [Nat.mul_assoc oHi den (B + 1)]
  have hstep2 : oHi * den * (B + 1) * t ≤ 2 * num * m1 * t := Nat.mul_le_mul_right t hr
  have hrew2 : 2 * num * m1 * t = 2 * num * t * m1 := by
    rw [Nat.mul_assoc (2 * num) m1 t, Nat.mul_comm m1 t, ← Nat.mul_assoc (2 * num) t m1]
  exact Nat.le_trans hstep1 (hrew1 ▸ hrew2 ▸ hstep2)

private theorem exists_Z_for_t_4p {u d t : Nat} (ht2 : 2 ≤ t) (hcop_dt : Nat.gcd d t = 1) :
    ∃ Z, Z < t ∧ t ∣ u % d + Z * d := by
  rcases exists_mod_inv_coprime_4p ht2 hcop_dt with ⟨dinv, _, hdinv⟩
  let r1 := u % d
  let Z := ((t - r1 % t) * dinv) % t
  refine ⟨Z, Nat.mod_lt _ (by omega), ?_⟩
  apply Nat.dvd_of_mod_eq_zero
  have hZd : (Z * d) % t = (t - r1 % t) % t := by
    change ((((t - r1 % t) * dinv) % t) * d) % t = _
    rw [mmod_l_4p, Nat.mul_assoc, ← mmod_r_4p, hdinv, Nat.mul_one]
  rw [Nat.add_mod, hZd]
  have h1 : r1 % t + (t - r1 % t) = t := Nat.add_sub_cancel' (Nat.le_of_lt (Nat.mod_lt r1 (by omega)))
  have h2 : ((r1 % t) % t + (t - r1 % t) % t) % t = 0 := by
    rw [← Nat.add_mod, h1, Nat.mod_self]
  rw [Nat.mod_mod] at h2
  exact h2

/-- Unified Zone 2 dispatcher for P1a (`B + 1 ≤ m1`, `6 * t ≤ m1`, `m1 + t ≤ 2 * B`, `m1 ≤ B + 3 * t`). -/
private theorem solve_zone2_3p_P1a {u q1 q2 q3 B num den a d g0 t Z : Nat}
    (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → h % q3 ≠ 0 → Nat.gcd h u = 1)
    (ht2 : 2 ≤ t) (ht_leB : t ≤ B) (ht_odd : t % 2 = 1)
    (ht1 : t % q1 ≠ 0) (ht2' : t % q2 ≠ 0) (ht3 : t % q3 ≠ 0)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hst_g0 : IsStabilizer u g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr1_pos : 1 ≤ u % d) (hBu : B < u)
    (hx_neg : (g0 * a) % u + d = u)
    (hZ_lt : Z < t) (hZ_dvd : t ∣ u % d + Z * d)
    (hm1_lo : B + 1 ≤ u / d) (h6t : 6 * t ≤ u / d)
    (h2B : u / d + t ≤ 2 * B) (h3t : u / d ≤ B + 3 * t)
    (h3den : 3 * den ≤ num)
    (hquad : den * (B + 1) * (u / d - B + 3 * t) ≤ num * t * (u / d))
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer u g1 → (g1 * a) % u + d' = u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  let m1 := u / d
  have ho6 : den * (B + 1) * (Z + 5 * t + 1) ≤ 2 * num * t * m1 :=
    odd_bound_of_ratio_4p hZ_lt (by omega)
      (Nat.mul_le_mul (by omega : 6 * den ≤ 2 * num) hm1_lo)
  have hq_use : ∀ hi, m1 > B + Z + (hi - 4) * t → 4 ≤ hi →
      den * (B + 1) * (Z + (hi - 1) * t + 1) ≤ num * t * m1 := by
    intro hi hgt h4
    have hle : Z + (hi - 1) * t + 1 ≤ m1 - B + 3 * t := by
      have : (hi - 1) * t = (hi - 4) * t + 3 * t := by rw [← Nat.add_mul]; congr 1; omega
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hquad
  by_cases h0 : m1 ≤ B + Z
  · apply solve_zone2_3p_of_template 2 1 0 3 1 6 check_tpl_0_3_1_6
      hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
      hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
      (by omega) (by omega) (by intro _; omega)
      (by intro _; refine ⟨by omega, fun _ => ⟨by omega, ?_⟩⟩
          have h1 : den * (B + 1) * (Z + 2 * t + 1) ≤ den * (B + 1) * (3 * t) := Nat.mul_le_mul_left _ (by omega)
          have h2 : den * (B + 1) * (3 * t) = (3 * den) * (B + 1) * t := by
            calc den * (B + 1) * (3 * t) = den * (B + 1) * 3 * t := (Nat.mul_assoc _ 3 t).symm
              _ = 3 * (den * (B + 1)) * t := by rw [Nat.mul_comm (den * (B + 1)) 3]
              _ = (3 * den) * (B + 1) * t := by rw [Nat.mul_assoc 3 den (B + 1)]
          have h3 : (3 * den) * (B + 1) * t ≤ num * m1 * t := Nat.mul_le_mul_right t (Nat.mul_le_mul h3den hm1_lo)
          have h4 : num * m1 * t = num * t * m1 := by rw [Nat.mul_assoc, Nat.mul_comm m1 t, ← Nat.mul_assoc]
          exact Nat.le_trans h1 (h2 ▸ h4 ▸ h3))
      (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho6⟩) hrec
  · by_cases h1 : m1 ≤ B + Z + t
    · apply solve_zone2_3p_of_template 2 1 0 4 2 6 check_tpl_0_4_2_6
        hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
        hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
        (by omega) (by omega) (by intro _; omega)
        (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 4 (by omega) (by omega)⟩⟩)
        (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho6⟩) hrec
    · by_cases h2 : m1 ≤ B + Z + 2 * t
      · apply solve_zone2_3p_of_template 2 1 0 5 3 6 check_tpl_0_5_3_6
          hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
          hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
          (by omega) (by omega) (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 5 (by omega) (by omega)⟩⟩)
          (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho6⟩) hrec
      · apply solve_zone2_3p_of_template 2 1 0 6 4 6 check_tpl_0_6_4_6
          hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
          hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
          (by omega) (by omega) (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 6 (by omega) (by omega)⟩⟩)
          (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho6⟩) hrec

/-- Unified Zone 2 dispatcher for P1b (`1.5 * B < m1 ≤ 2 * B`, `7 * t ≤ m1`, `m1 ≤ B + 5 * t`). -/
private theorem solve_zone2_3p_P1b {u q1 q2 q3 B num den a d g0 t Z : Nat}
    (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → h % q3 ≠ 0 → Nat.gcd h u = 1)
    (ht2 : 2 ≤ t) (ht_leB : t ≤ B) (ht_odd : t % 2 = 1)
    (ht1 : t % q1 ≠ 0) (ht2' : t % q2 ≠ 0) (ht3 : t % q3 ≠ 0)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hst_g0 : IsStabilizer u g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr1_pos : 1 ≤ u % d) (hBu : B < u)
    (hx_neg : (g0 * a) % u + d = u)
    (hZ_lt : Z < t) (hZ_dvd : t ∣ u % d + Z * d)
    (hm1_lo : 3 * B < 2 * (u / d)) (hm1_hi : u / d ≤ 2 * B)
    (h7t : 7 * t ≤ u / d) (h5t : u / d ≤ B + 5 * t)
    (ho6_ok : 6 * den * (B + 1) ≤ 2 * num * (u / d))
    (ho7_ok : 7 * den * (B + 1) ≤ 2 * num * (u / d))
    (ho8_ok : 8 * den * (B + 1) ≤ 2 * num * (u / d))
    (hquad : den * (B + 1) * (u / d - B + 3 * t) ≤ num * t * (u / d))
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer u g1 → (g1 * a) % u + d' = u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  let m1 := u / d
  have ho6 : den * (B + 1) * (Z + 5 * t + 1) ≤ 2 * num * t * m1 := odd_bound_of_ratio_4p hZ_lt (by omega) ho6_ok
  have ho7 : den * (B + 1) * (Z + 6 * t + 1) ≤ 2 * num * t * m1 := odd_bound_of_ratio_4p hZ_lt (by omega) ho7_ok
  have ho8 : den * (B + 1) * (Z + 7 * t + 1) ≤ 2 * num * t * m1 := odd_bound_of_ratio_4p hZ_lt (by omega) ho8_ok
  have hq_use : ∀ hi, m1 > B + Z + (hi - 4) * t → 4 ≤ hi →
      den * (B + 1) * (Z + (hi - 1) * t + 1) ≤ num * t * m1 := by
    intro hi hgt h4
    have hle : Z + (hi - 1) * t + 1 ≤ m1 - B + 3 * t := by
      have : (hi - 1) * t = (hi - 4) * t + 3 * t := by rw [← Nat.add_mul]; congr 1; omega
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hquad
  by_cases h2 : m1 ≤ B + Z + 2 * t
  · apply solve_zone2_3p_of_template 2 1 0 5 3 6 check_tpl_0_5_3_6
      hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
      hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
      (by omega) (by omega) (by intro _; omega)
      (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 5 (by omega) (by omega)⟩⟩)
      (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho6⟩) hrec
  · by_cases h3 : m1 ≤ B + Z + 3 * t
    · apply solve_zone2_3p_of_template 2 1 1 6 4 7 check_tpl_1_6_4_7
        hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
        hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
        (by omega) (by omega) (by intro _; omega)
        (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 6 (by omega) (by omega)⟩⟩)
        (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho7⟩) hrec
    · by_cases h4 : m1 ≤ B + Z + 4 * t
      · apply solve_zone2_3p_of_template 2 1 1 7 5 7 check_tpl_1_7_5_7
          hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
          hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
          (by omega) (by omega) (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 7 (by omega) (by omega)⟩⟩)
          (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho7⟩) hrec
      · apply solve_zone2_3p_of_template 0 8 2 8 6 8 check_tpl_08_28_68
          hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
          hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
          (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 8 (by omega) (by omega)⟩⟩)
          (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 8 (by omega) (by omega)⟩⟩)
          (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho8⟩) hrec

/-- Unified Zone 2 dispatcher for P2 (`2 * B < m1 ≤ 26 * B / 10`, `7 * t ≤ 2 * B`, `m1 ≤ B + 6 * t`). -/
private theorem solve_zone2_3p_P2 {u q1 q2 q3 B num den a d g0 t Z : Nat}
    (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → h % q3 ≠ 0 → Nat.gcd h u = 1)
    (ht2 : 2 ≤ t) (ht_leB : t ≤ B) (ht_odd : t % 2 = 1)
    (ht1 : t % q1 ≠ 0) (ht2' : t % q2 ≠ 0) (ht3 : t % q3 ≠ 0)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hst_g0 : IsStabilizer u g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr1_pos : 1 ≤ u % d) (hBu : B < u)
    (hx_neg : (g0 * a) % u + d = u)
    (hZ_lt : Z < t) (hZ_dvd : t ∣ u % d + Z * d)
    (hm1_lo : 2 * B < u / d) (hm1_hi : 10 * (u / d) ≤ 26 * B)
    (h7t : 7 * t ≤ 2 * B) (h6t : u / d ≤ B + 6 * t)
    (ho9_ok : 9 * den * (B + 1) ≤ 2 * num * (u / d))
    (hquad : den * (B + 1) * (u / d - B + 3 * t) ≤ num * t * (u / d))
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer u g1 → (g1 * a) % u + d' = u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  let m1 := u / d
  have ho7 : den * (B + 1) * (Z + 6 * t + 1) ≤ 2 * num * t * m1 :=
    odd_bound_of_ratio_4p (oHi := 7) hZ_lt (by omega)
      (Nat.le_trans (Nat.mul_le_mul_right (B + 1) (Nat.mul_le_mul_right den (by omega))) ho9_ok)
  have ho8 : den * (B + 1) * (Z + 7 * t + 1) ≤ 2 * num * t * m1 :=
    odd_bound_of_ratio_4p (oHi := 8) hZ_lt (by omega)
      (Nat.le_trans (Nat.mul_le_mul_right (B + 1) (Nat.mul_le_mul_right den (by omega))) ho9_ok)
  have ho9 : den * (B + 1) * (Z + 8 * t + 1) ≤ 2 * num * t * m1 := odd_bound_of_ratio_4p hZ_lt (by omega) ho9_ok
  have hq_use : ∀ hi, m1 > B + Z + (hi - 4) * t → 4 ≤ hi →
      den * (B + 1) * (Z + (hi - 1) * t + 1) ≤ num * t * m1 := by
    intro hi hgt h4
    have hle : Z + (hi - 1) * t + 1 ≤ m1 - B + 3 * t := by
      have : (hi - 1) * t = (hi - 4) * t + 3 * t := by rw [← Nat.add_mul]; congr 1; omega
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hquad
  if h3 : m1 ≤ B + Z + 3 * t then
    exact solve_zone2_3p_of_template 2 1 1 6 4 7 check_tpl_1_6_4_7
      hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
      hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
      (by omega) (by omega) (by intro _; omega)
      (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 6 (by omega) (by omega)⟩⟩)
      (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho7⟩) hrec
  else
  by_cases h4 : m1 ≤ B + Z + 4 * t
  · by_cases hZ7 : Z + 7 * t < m1
    · apply solve_zone2_3p_of_template 0 7 2 7 5 8 check_tpl_07_27_58
        hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
        hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
        (by intro _; omega)
        (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 7 (by omega) (by omega)⟩⟩)
        (by intro _; omega)
        (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 7 (by omega) (by omega)⟩⟩)
        (by intro _; omega) (by intro _; exact ⟨by omega, hZ7, ho8⟩) hrec
    · apply solve_zone2_3p_of_template 2 1 1 7 5 7 check_tpl_1_7_5_7
        hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
        hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
        (by omega) (by omega) (by intro _; omega)
        (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 7 (by omega) (by omega)⟩⟩)
        (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho7⟩) hrec
  · by_cases h5 : m1 ≤ B + Z + 5 * t
    · by_cases he2 : m1 ≤ 2 * B + Z + t
      · apply solve_zone2_3p_of_template 0 8 2 8 6 8 check_tpl_08_28_68
          hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
          hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
          (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 8 (by omega) (by omega)⟩⟩)
          (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 8 (by omega) (by omega)⟩⟩)
          (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho8⟩) hrec
      · apply solve_zone2_3p_of_template 0 8 3 8 6 8 check_tpl_08_38_68
          hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
          hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
          (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 8 (by omega) (by omega)⟩⟩)
          (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 8 (by omega) (by omega)⟩⟩)
          (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho8⟩) hrec
    · by_cases he3 : m1 ≤ 2 * B + Z + 2 * t
      · apply solve_zone2_3p_of_template 0 9 3 9 7 9 check_tpl_09_39_79
          hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
          hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
          (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 9 (by omega) (by omega)⟩⟩)
          (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 9 (by omega) (by omega)⟩⟩)
          (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho9⟩) hrec
      · apply solve_zone2_3p_of_template 0 9 4 9 7 9 check_tpl_09_49_79
          hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
          hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
          (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 9 (by omega) (by omega)⟩⟩)
          (by intro _; omega)
          (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 9 (by omega) (by omega)⟩⟩)
          (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho9⟩) hrec

/-- Unified Zone 2 dispatcher for P3 (`26 * B / 10 < m1 ≤ 3 * B`, `8 * t ≤ m1`, `m1 ≤ B + 7 * t`). -/
private theorem solve_zone2_3p_P3 {u q1 q2 q3 B num den a d g0 t Z : Nat}
    (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → h % q3 ≠ 0 → Nat.gcd h u = 1)
    (ht2 : 2 ≤ t) (ht_leB : t ≤ B) (ht_odd : t % 2 = 1)
    (ht1 : t % q1 ≠ 0) (ht2' : t % q2 ≠ 0) (ht3 : t % q3 ≠ 0)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hst_g0 : IsStabilizer u g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr1_pos : 1 ≤ u % d) (hBu : B < u)
    (hx_neg : (g0 * a) % u + d = u)
    (hZ_lt : Z < t) (hZ_dvd : t ∣ u % d + Z * d)
    (hm1_lo : 5 * B < 2 * (u / d)) (hm1_hi : u / d ≤ 3 * B)
    (h8t : 8 * t ≤ u / d) (h3t : 3 * t ≤ B) (h7t : u / d ≤ B + 7 * t)
    (ho10_ok : 10 * den * (B + 1) ≤ 2 * num * (u / d))
    (hquad : den * (B + 1) * (u / d - B + 3 * t) ≤ num * t * (u / d))
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer u g1 → (g1 * a) % u + d' = u →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  let m1 := u / d
  have ho8 : den * (B + 1) * (Z + 7 * t + 1) ≤ 2 * num * t * m1 :=
    odd_bound_of_ratio_4p (oHi := 8) hZ_lt (by omega)
      (Nat.le_trans (Nat.mul_le_mul_right (B + 1) (Nat.mul_le_mul_right den (by omega))) ho10_ok)
  have ho9 : den * (B + 1) * (Z + 8 * t + 1) ≤ 2 * num * t * m1 :=
    odd_bound_of_ratio_4p (oHi := 9) hZ_lt (by omega)
      (Nat.le_trans (Nat.mul_le_mul_right (B + 1) (Nat.mul_le_mul_right den (by omega))) ho10_ok)
  have ho10 : den * (B + 1) * (Z + 9 * t + 1) ≤ 2 * num * t * m1 := odd_bound_of_ratio_4p hZ_lt (by omega) ho10_ok
  have hq_use : ∀ hi, m1 > B + Z + (hi - 4) * t → 4 ≤ hi →
      den * (B + 1) * (Z + (hi - 1) * t + 1) ≤ num * t * m1 := by
    intro hi hgt h4
    have hle : Z + (hi - 1) * t + 1 ≤ m1 - B + 3 * t := by
      have : (hi - 1) * t = (hi - 4) * t + 3 * t := by rw [← Nat.add_mul]; congr 1; omega
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hquad
  if h4 : m1 ≤ B + Z + 4 * t then
    exact solve_zone2_3p_of_template 0 7 2 7 5 8 check_tpl_07_27_58
      hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
      hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
      (by intro _; omega)
      (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 7 (by omega) (by omega)⟩⟩)
      (by intro _; omega)
      (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 7 (by omega) (by omega)⟩⟩)
      (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho8⟩) hrec
  else
  by_cases h5 : m1 ≤ B + Z + 5 * t
  · apply solve_zone2_3p_of_template 0 8 3 8 6 8 check_tpl_08_38_68
      hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
      hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
      (by intro _; omega)
      (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 8 (by omega) (by omega)⟩⟩)
      (by intro _; omega)
      (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 8 (by omega) (by omega)⟩⟩)
      (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho8⟩) hrec
  · by_cases h6 : m1 ≤ B + Z + 6 * t
    · apply solve_zone2_3p_of_template 0 9 4 9 7 9 check_tpl_09_49_79
        hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
        hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
        (by intro _; omega)
        (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 9 (by omega) (by omega)⟩⟩)
        (by intro _; omega)
        (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 9 (by omega) (by omega)⟩⟩)
        (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho9⟩) hrec
    · apply solve_zone2_3p_of_template 0 10 5 10 8 10 check_tpl_010_510_810
        hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt ht2 ht_leB ht_odd ht1 ht2' ht3
        hstab hst_g0 hd1 hd_odd hr1_pos hBu hx_neg hZ_lt hZ_dvd
        (by intro _; omega)
        (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 10 (by omega) (by omega)⟩⟩)
        (by intro _; omega)
        (by intro _; exact ⟨by omega, fun _ => ⟨by omega, hq_use 10 (by omega) (by omega)⟩⟩)
        (by intro _; omega) (by intro _; exact ⟨by omega, by omega, ho10⟩) hrec

/-- Complete negative-case solver for `18/5` (`5 * (B + 1) * x ≤ 18 * u`) for ALL `B ≥ 626`. -/
private theorem solve_neg_M1_3p_18_5 {u q1 q2 q3 B a d g0 : Nat}
    (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (hB626 : 626 ≤ B) (h3Bu : 3 * B < u)
    (ha_cop : Nat.gcd a u = 1)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → h % q3 ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hst_g0 : IsStabilizer u g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hd_le3 : (B + 1) * d ≤ 3 * u)
    (hcop_ds : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → Nat.gcd d s = 1)
    (hx_neg : (g0 * a) % u + d = u)
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer u g1 → (g1 * a) % u + d' = u →
      ∃ g, IsStabilizer u g ∧ 5 * (B + 1) * ((g * a) % u) ≤ 18 * u) :
    ∃ g, IsStabilizer u g ∧ 5 * (B + 1) * ((g * a) % u) ≤ 18 * u := by
  by_cases hA : u ≤ (B + 1) * d
  · exact solve_caseA_3p hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 (by omega) (by omega)
      (by omega) (by omega) ha_cop hcop_lt hstab hst_g0 hd1 hd_odd hA hd_le3 hx_neg hrec
  · by_cases hZ0 : 3 * B * d < u
    · let lo := (5 * (B + 1) + 17) / 18
      rcases exists_odd_cop3_in_10 hq1 hq1_3 hq2 h12 hq3 h23 lo with
        ⟨w, hw_lo, hw_hi, hw_odd, hw1, hw2, hw3⟩
      have hw_cop : Nat.gcd w u = 1 := hcop_lt w (by omega) (by omega) hw1 hw2 hw3
      exact solve_zone0_3p hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt
        (by omega) hw_odd hw1 hw2 hw3 (by omega) (by omega) hstab hst_g0 hd1
        (hcop_ds w (by omega) (by omega) hw_cop) hZ0 hx_neg
    · let m1 := u / d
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
            have hsub : (g0 * a) % u = u - d := by omega
            rw [hsub]; exact Nat.dvd_sub hdu (Nat.dvd_refl d)
          rw [hga_cop] at hg
          have hd_eq1 : d = 1 := Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) hd1
          rw [hd_eq1, Nat.mul_one] at hZ0; omega
        · omega
      have hm1_lo : B + 1 ≤ m1 := by
        by_cases hlt : m1 < B + 1
        · have : (m1 + 1) * d ≤ (B + 1) * d := Nat.mul_le_mul_right d hlt
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
        · omega
      have hm1_hi : m1 ≤ 3 * B := by
        by_cases hgt : 3 * B < m1
        · have : (3 * B + 1) * d ≤ m1 * d := Nat.mul_le_mul_right d hgt
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
        · omega
      by_cases hP1a : 10 * m1 ≤ 17 * B
      · let lo := (29 * m1 + 199) / 200
        rcases exists_odd_cop3_in_10 hq1 hq1_3 hq2 h12 hq3 h23 lo with
          ⟨t, ht_lo, ht_hi, ht_odd, ht1, ht2', ht3⟩
        have ht_cop : Nat.gcd t u = 1 := hcop_lt t (by omega) (by omega) ht1 ht2' ht3
        rcases exists_Z_for_t_4p (by omega) (hcop_ds t (by omega) (by omega) ht_cop) with ⟨Z, hZ_lt, hZ_dvd⟩
        have hquad : 5 * (B + 1) * (m1 - B + 3 * t) ≤ 18 * t * m1 := by
          have ht200 : 29 * m1 ≤ 200 * t := by omega
          have hsq := two_mul_le_sq_add_sq_4p (1044 * m1) (1435 * (B + 1))
          have hcore : 1000 * (B + 1) * (m1 - B) ≤ 29 * m1 * (18 * m1 - 15 * (B + 1)) := by
            have h1 : 2088 * (1000 * (B + 1) * (m1 - B)) ≤ 2088 * (29 * m1 * (18 * m1 - 15 * (B + 1))) := by
              have hA1 : 2088 * (29 * m1 * (18 * m1 - 15 * (B + 1))) =
                  (1044 * m1) * (1044 * m1) - 908280 * (B + 1) * m1 := by
                have hge : 15 * (B + 1) ≤ 18 * m1 := by omega
                rw [Nat.mul_sub, Nat.mul_sub]
                have h1a : 2088 * (29 * m1 * (18 * m1)) = (1044 * m1) * (1044 * m1) := by
                  calc 2088 * (29 * m1 * (18 * m1)) = 1089936 * (m1 * m1) := by
                        rw [Nat.mul_assoc 29 m1 (18 * m1), Nat.mul_left_comm m1 18 m1,
                            ← Nat.mul_assoc 29 18 (m1 * m1), ← Nat.mul_assoc]
                    _ = (1044 * m1) * (1044 * m1) := by
                        rw [Nat.mul_assoc 1044 m1 (1044 * m1), Nat.mul_left_comm m1 1044 m1,
                            ← Nat.mul_assoc 1044 1044 (m1 * m1)]
                have h1b : 2088 * (29 * m1 * (15 * (B + 1))) = 908280 * (B + 1) * m1 := by
                  calc 2088 * (29 * m1 * (15 * (B + 1))) = 2088 * (29 * 15 * ((B + 1) * m1)) := by
                        congr 1
                        rw [Nat.mul_assoc 29 m1 (15 * (B + 1)), Nat.mul_left_comm m1 15 (B + 1),
                            Nat.mul_comm m1 (B + 1), ← Nat.mul_assoc 29 15 ((B + 1) * m1)]
                    _ = 908280 * (B + 1) * m1 := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
                rw [h1a, h1b]
              have hA2 : 2088 * (1000 * (B + 1) * (m1 - B)) =
                  2088000 * (B + 1) * m1 - 2088000 * (B + 1) * B := by
                rw [Nat.mul_sub, Nat.mul_sub, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
              have hA3 : 2 * (1044 * m1) * (1435 * (B + 1)) = 2996280 * (B + 1) * m1 := by
                rw [← Nat.mul_assoc 2 1044 m1, ← Nat.mul_assoc (2 * 1044 * m1) 1435 (B + 1),
                    Nat.mul_right_comm (2 * 1044) m1 1435, Nat.mul_right_comm (2 * 1044 * 1435) m1 (B + 1)]
              have hA4 : (1435 * (B + 1)) * (1435 * (B + 1)) ≤ 2088000 * (B + 1) * B := by
                have hsqB : (1435 * (B + 1)) * (1435 * (B + 1)) = 2059225 * ((B + 1) * (B + 1)) := by
                  rw [Nat.mul_assoc 1435 (B + 1) (1435 * (B + 1)), Nat.mul_left_comm (B + 1) 1435 (B + 1),
                      ← Nat.mul_assoc 1435 1435 ((B + 1) * (B + 1))]
                have hB2 : 2088000 * (B + 1) * B = (B + 1) * (2088000 * B) := by
                  rw [Nat.mul_comm 2088000 (B + 1), Nat.mul_assoc]
                have hB1 : 2059225 * ((B + 1) * (B + 1)) = (B + 1) * (2059225 * (B + 1)) := by
                  rw [Nat.mul_left_comm]
                rw [hsqB, hB1, hB2]; exact Nat.mul_le_mul_left (B + 1) (by omega)
              have hge1 : 2088000 * (B + 1) * B ≤ 2088000 * (B + 1) * m1 :=
                Nat.mul_le_mul_left _ (by omega)
              have hge2 : 908280 * (B + 1) * m1 ≤ (1044 * m1) * (1044 * m1) := by
                have h := Nat.mul_le_mul_right m1 (Nat.mul_le_mul (by decide : 908280 ≤ 1089936) hm1_lo)
                have hsq1 : 1089936 * m1 * m1 = (1044 * m1) * (1044 * m1) := by
                  rw [Nat.mul_assoc 1089936 m1 m1, Nat.mul_assoc 1044 m1 (1044 * m1),
                      Nat.mul_left_comm m1 1044 m1, ← Nat.mul_assoc 1044 1044]
                rwa [hsq1] at h
              have hsum : 2088000 * (B + 1) * m1 + 908280 * (B + 1) * m1 = 2996280 * (B + 1) * m1 := by
                rw [← Nat.add_mul, ← Nat.add_mul]
              rw [hA1, hA2]; rw [hA3] at hsq; omega
            exact Nat.le_of_mul_le_mul_left h1 (by omega)
          have h200 : 200 * (5 * (B + 1) * (m1 - B + 3 * t)) ≤ 200 * (18 * t * m1) := by
            have hL : 200 * (5 * (B + 1) * (m1 - B + 3 * t)) =
                1000 * (B + 1) * (m1 - B) + 15 * (B + 1) * (200 * t) := by
              rw [Nat.mul_add (5 * (B + 1)) (m1 - B) (3 * t), Nat.mul_add]
              congr 1
              · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
              · calc 200 * (5 * (B + 1) * (3 * t)) = 200 * (15 * (B + 1) * t) := by
                      congr 1; rw [Nat.mul_assoc 5 (B + 1) (3 * t), Nat.mul_left_comm (B + 1) 3 t,
                          ← Nat.mul_assoc 5 3 ((B + 1) * t), ← Nat.mul_assoc]
                  _ = 15 * (B + 1) * (200 * t) := by
                      rw [Nat.mul_left_comm 200 (15 * (B + 1)) t]
            have hR : 200 * (18 * t * m1) = 18 * m1 * (200 * t) := by
              calc 200 * (18 * t * m1) = 200 * (18 * m1 * t) := by
                    congr 1; rw [Nat.mul_assoc 18 t m1, Nat.mul_comm t m1, ← Nat.mul_assoc]
                _ = 18 * m1 * (200 * t) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
            have hstep : 29 * m1 * (18 * m1 - 15 * (B + 1)) ≤ (18 * m1 - 15 * (B + 1)) * (200 * t) := by
              rw [Nat.mul_comm (29 * m1)]; exact Nat.mul_le_mul_left _ ht200
            have hsub : (18 * m1 - 15 * (B + 1)) * (200 * t) + 15 * (B + 1) * (200 * t) = 18 * m1 * (200 * t) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            rw [hL, hR]; omega
          exact Nat.le_of_mul_le_mul_left h200 (by omega)
        exact solve_zone2_3p_P1a hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt
          (by omega) (by omega) ht_odd ht1 ht2' ht3 hstab hst_g0 hd1 hd_odd hr1_pos (by omega)
          hx_neg hZ_lt hZ_dvd hm1_lo (by omega) (by omega) (by omega) (by omega) hquad hrec
      · by_cases hP1b : m1 ≤ 2 * B
        · let lo := (2 * m1 + 14) / 15
          rcases exists_odd_cop3_in_10 hq1 hq1_3 hq2 h12 hq3 h23 lo with
            ⟨t, ht_lo, ht_hi, ht_odd, ht1, ht2', ht3⟩
          have ht_cop : Nat.gcd t u = 1 := hcop_lt t (by omega) (by omega) ht1 ht2' ht3
          rcases exists_Z_for_t_4p (by omega) (hcop_ds t (by omega) (by omega) ht_cop) with ⟨Z, hZ_lt, hZ_dvd⟩
          have hquad : 5 * (B + 1) * (m1 - B + 3 * t) ≤ 18 * t * m1 := by
            have ht15 : 2 * m1 ≤ 15 * t := by omega
            have hcore : 75 * (B + 1) * (m1 - B) ≤ 2 * m1 * (18 * m1 - 15 * (B + 1)) := by
              -- Write 10 * m1 = 17 * B + k with k ≥ 1
              let k := 10 * m1 - 17 * B
              have hk : 10 * m1 = 17 * B + k := (Nat.add_sub_cancel' (by omega)).symm
              have h100 : 100 * (75 * (B + 1) * (m1 - B)) ≤ 100 * (2 * m1 * (18 * m1 - 15 * (B + 1))) := by
                have hL : 100 * (75 * (B + 1) * (m1 - B)) = 750 * (B + 1) * (7 * B + k) := by
                  have h1 : 10 * (m1 - B) = 7 * B + k := by omega
                  calc 100 * (75 * (B + 1) * (m1 - B)) = 7500 * (B + 1) * (m1 - B) := by
                        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
                    _ = 750 * (B + 1) * (10 * (m1 - B)) := by
                        rw [Nat.mul_left_comm (750 * (B + 1)) 10 (m1 - B), ← Nat.mul_assoc 10 (750 * (B + 1)), ← Nat.mul_assoc 10 750 (B + 1)]
                    _ = 750 * (B + 1) * (7 * B + k) := by rw [h1]
                have hR : 100 * (2 * m1 * (18 * m1 - 15 * (B + 1))) =
                    36 * ((17 * B + k) * (17 * B + k)) - 300 * (B + 1) * (17 * B + k) := by
                  rw [Nat.mul_sub, Nat.mul_sub]
                  congr 1
                  · calc 100 * (2 * m1 * (18 * m1)) = 36 * ((10 * m1) * (10 * m1)) := by
                          rw [Nat.mul_assoc 2 m1 (18 * m1), Nat.mul_left_comm m1 18 m1,
                              ← Nat.mul_assoc 2 18 (m1 * m1), ← Nat.mul_assoc 100 36,
                              Nat.mul_assoc 10 m1 (10 * m1), Nat.mul_left_comm m1 10 m1,
                              ← Nat.mul_assoc 10 10 (m1 * m1), ← Nat.mul_assoc 36 100]
                      _ = 36 * ((17 * B + k) * (17 * B + k)) := by rw [hk]
                  · calc 100 * (2 * m1 * (15 * (B + 1))) = 300 * (B + 1) * (10 * m1) := by
                          rw [Nat.mul_assoc 2 m1 (15 * (B + 1)), Nat.mul_left_comm m1 15 (B + 1),
                              ← Nat.mul_assoc 2 15, ← Nat.mul_assoc 100 30,
                              Nat.mul_assoc 300 (B + 1) (10 * m1), Nat.mul_left_comm (B + 1) 10 m1,
                              ← Nat.mul_assoc 300 10, Nat.mul_comm (B + 1) m1, Nat.mul_comm m1 (B + 1)]
                      _ = 300 * (B + 1) * (17 * B + k) := by rw [hk]
                -- Expand both in B^2, B*k, k^2:
                -- RHS + 300*(B+1)*(17*B+k) = 36*(289*B^2 + 34*B*k + k^2) = 10404*B^2 + 1224*B*k + 36*k^2
                -- LHS + 300*(B+1)*(17*B+k) = (B+1)*(750*(7*B+k) + 300*(17*B+k)) = (B+1)*(10350*B + 1050*k)
                --   = 10350*B^2 + 1050*B*k + 10350*B + 1050*k
                -- Diff = 54*B^2 + 174*B*k + 36*k^2 - 10350*B - 1050*k ≥ 0 for B ≥ 192 (here B ≥ 626)!
                have hexp1 : 36 * ((17 * B + k) * (17 * B + k)) =
                    10404 * (B * B) + 1224 * (B * k) + 36 * (k * k) := by
                  rw [Nat.add_mul (17 * B) k, Nat.mul_add (17 * B), Nat.mul_add k]
                  have h1 : 17 * B * (17 * B) = 289 * (B * B) := by
                    rw [Nat.mul_assoc 17 B (17 * B), Nat.mul_left_comm B 17 B, ← Nat.mul_assoc 17 17]
                  have h2 : 17 * B * k = 17 * (B * k) := Nat.mul_assoc 17 B k
                  have h3 : k * (17 * B) = 17 * (B * k) := by rw [Nat.mul_comm k (17 * B), Nat.mul_assoc]
                  rw [h1, h2, h3, Nat.mul_add 36, Nat.mul_add 36, Nat.mul_add 36, ← Nat.mul_assoc 36 289, ← Nat.mul_assoc 36 17]
                  omega
                have hexp2 : 750 * (B + 1) * (7 * B + k) + 300 * (B + 1) * (17 * B + k) =
                    10350 * (B * B) + 1050 * (B * k) + 10350 * B + 1050 * k := by
                  have hadd : 750 * (B + 1) * (7 * B + k) + 300 * (B + 1) * (17 * B + k) =
                      (B + 1) * (10350 * B + 1050 * k) := by
                    rw [Nat.mul_comm 750 (B + 1), Nat.mul_assoc (B + 1) 750,
                        Nat.mul_comm 300 (B + 1), Nat.mul_assoc (B + 1) 300, ← Nat.mul_add]
                    congr 1; rw [Nat.mul_add 750, Nat.mul_add 300, ← Nat.mul_assoc, ← Nat.mul_assoc]; omega
                  rw [hadd, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm B 10350 B, Nat.mul_left_comm B 1050 k]
                  omega
                have h54B : 10350 * B ≤ 54 * (B * B) := by
                  have : 10350 * B ≤ (54 * B) * B := Nat.mul_le_mul_right B (by omega)
                  rwa [Nat.mul_assoc] at this
                have h174 : 1050 * k ≤ 174 * (B * k) := by
                  have : 1050 * k ≤ (174 * B) * k := Nat.mul_le_mul_right k (by omega)
                  rwa [Nat.mul_assoc] at this
                rw [hL, hR]; omega
              exact Nat.le_of_mul_le_mul_left h100 (by omega)
            have h15 : 15 * (5 * (B + 1) * (m1 - B + 3 * t)) ≤ 15 * (18 * t * m1) := by
              have hL : 15 * (5 * (B + 1) * (m1 - B + 3 * t)) =
                  75 * (B + 1) * (m1 - B) + 15 * (B + 1) * (15 * t) := by
                rw [Nat.mul_add (5 * (B + 1)) (m1 - B) (3 * t), Nat.mul_add]
                congr 1
                · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
                · calc 15 * (5 * (B + 1) * (3 * t)) = 15 * (15 * (B + 1) * t) := by
                        congr 1; rw [Nat.mul_assoc 5 (B + 1) (3 * t), Nat.mul_left_comm (B + 1) 3 t,
                            ← Nat.mul_assoc 5 3, ← Nat.mul_assoc]
                    _ = 15 * (B + 1) * (15 * t) := by
                        rw [Nat.mul_left_comm 15 (15 * (B + 1)) t]
              have hR : 15 * (18 * t * m1) = 18 * m1 * (15 * t) := by
                calc 15 * (18 * t * m1) = 15 * (18 * m1 * t) := by
                      congr 1; rw [Nat.mul_assoc 18 t m1, Nat.mul_comm t m1, ← Nat.mul_assoc]
                  _ = 18 * m1 * (15 * t) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
              have hstep : 2 * m1 * (18 * m1 - 15 * (B + 1)) ≤ (18 * m1 - 15 * (B + 1)) * (15 * t) := by
                rw [Nat.mul_comm (2 * m1)]; exact Nat.mul_le_mul_left _ ht15
              have hsub : (18 * m1 - 15 * (B + 1)) * (15 * t) + 15 * (B + 1) * (15 * t) = 18 * m1 * (15 * t) := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              rw [hL, hR]; omega
            exact Nat.le_of_mul_le_mul_left h15 (by omega)
          exact solve_zone2_3p_P1b hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt
            (by omega) (by omega) ht_odd ht1 ht2' ht3 hstab hst_g0 hd1 hd_odd hr1_pos (by omega)
            hx_neg hZ_lt hZ_dvd (by omega) hP1b (by omega) (by omega) (by omega) (by omega) (by omega) hquad hrec
        · by_cases hP2 : 20 * m1 ≤ 51 * B
          · let lo := (13 * B + 49) / 50
            rcases exists_odd_cop3_in_10 hq1 hq1_3 hq2 h12 hq3 h23 lo with
              ⟨t, ht_lo, ht_hi, ht_odd, ht1, ht2', ht3⟩
            have ht_cop : Nat.gcd t u = 1 := hcop_lt t (by omega) (by omega) ht1 ht2' ht3
            rcases exists_Z_for_t_4p (by omega) (hcop_ds t (by omega) (by omega) ht_cop) with ⟨Z, hZ_lt, hZ_dvd⟩
            have hquad : 5 * (B + 1) * (m1 - B + 3 * t) ≤ 18 * t * m1 := by
              have ht50 : 13 * B ≤ 50 * t := by omega
              have hcore : 250 * (B + 1) * (m1 - B) ≤ 13 * B * (18 * m1 - 15 * (B + 1)) := by
                let k := m1 - 2 * B
                have hk : m1 = 2 * B + k := (Nat.add_sub_cancel' (by omega)).symm
                have hL : 250 * (B + 1) * (m1 - B) = 250 * (B * B) + 250 * (B * k) + 250 * B + 250 * k := by
                  have h1 : m1 - B = B + k := by omega
                  rw [h1, Nat.mul_add (250 * (B + 1)) B k, Nat.mul_add 250 B 1, Nat.mul_one,
                      Nat.add_mul (250 * B) 250 B, Nat.add_mul (250 * B) 250 k,
                      Nat.mul_assoc 250 B B, Nat.mul_assoc 250 B k]; omega
                have hR : 13 * B * (18 * m1 - 15 * (B + 1)) = 273 * (B * B) + 234 * (B * k) - 195 * B := by
                  have h1 : 18 * m1 - 15 * (B + 1) = 21 * B + 18 * k - 15 := by omega
                  rw [h1, Nat.mul_sub, Nat.mul_add]
                  have ha : 13 * B * (21 * B) = 273 * (B * B) := by
                    rw [Nat.mul_assoc 13 B (21 * B), Nat.mul_left_comm B 21 B, ← Nat.mul_assoc 13 21]
                  have hb : 13 * B * (18 * k) = 234 * (B * k) := by
                    rw [Nat.mul_assoc 13 B (18 * k), Nat.mul_left_comm B 18 k, ← Nat.mul_assoc 13 18]
                  have hc : 13 * B * 15 = 195 * B := by rw [Nat.mul_right_comm]
                  rw [ha, hb, hc]
                have h16k : 16 * (B * k) ≤ 10 * (B * B) := by
                  have : 16 * k ≤ 10 * B := by omega
                  have := Nat.mul_le_mul_left B this
                  rwa [Nat.mul_left_comm B 16 k, Nat.mul_left_comm B 10 B] at this
                have hrem : 445 * B + 250 * k ≤ 13 * (B * B) := by
                  have : 445 * B + 250 * k ≤ 600 * B := by omega
                  have hB2 : 600 * B ≤ (13 * B) * B := Nat.mul_le_mul_right B (by omega)
                  rw [Nat.mul_assoc] at hB2; omega
                rw [hL, hR]; omega
              have h50 : 50 * (5 * (B + 1) * (m1 - B + 3 * t)) ≤ 50 * (18 * t * m1) := by
                have hL : 50 * (5 * (B + 1) * (m1 - B + 3 * t)) =
                    250 * (B + 1) * (m1 - B) + 15 * (B + 1) * (50 * t) := by
                  rw [Nat.mul_add (5 * (B + 1)) (m1 - B) (3 * t), Nat.mul_add]
                  congr 1
                  · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
                  · calc 50 * (5 * (B + 1) * (3 * t)) = 50 * (15 * (B + 1) * t) := by
                          congr 1; rw [Nat.mul_assoc 5 (B + 1) (3 * t), Nat.mul_left_comm (B + 1) 3 t,
                              ← Nat.mul_assoc 5 3, ← Nat.mul_assoc]
                      _ = 15 * (B + 1) * (50 * t) := by
                          rw [Nat.mul_left_comm 50 (15 * (B + 1)) t]
                have hR : 50 * (18 * t * m1) = 18 * m1 * (50 * t) := by
                  calc 50 * (18 * t * m1) = 50 * (18 * m1 * t) := by
                        congr 1; rw [Nat.mul_assoc 18 t m1, Nat.mul_comm t m1, ← Nat.mul_assoc]
                    _ = 18 * m1 * (50 * t) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
                have hstep : 13 * B * (18 * m1 - 15 * (B + 1)) ≤ (18 * m1 - 15 * (B + 1)) * (50 * t) := by
                  rw [Nat.mul_comm (13 * B)]; exact Nat.mul_le_mul_left _ ht50
                have hsub : (18 * m1 - 15 * (B + 1)) * (50 * t) + 15 * (B + 1) * (50 * t) = 18 * m1 * (50 * t) := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
                rw [hL, hR]; omega
              exact Nat.le_of_mul_le_mul_left h50 (by omega)
            exact solve_zone2_3p_P2 hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt
              (by omega) (by omega) ht_odd ht1 ht2' ht3 hstab hst_g0 hd1 hd_odd hr1_pos (by omega)
              hx_neg hZ_lt hZ_dvd (by omega) (by omega) (by omega) (by omega) (by omega) hquad hrec
          · -- P3: 26 * B < 10 * m1 ≤ 30 * B
            let lo := (3 * B + 9) / 10
            rcases exists_odd_cop3_in_10 hq1 hq1_3 hq2 h12 hq3 h23 lo with
              ⟨t, ht_lo, ht_hi, ht_odd, ht1, ht2', ht3⟩
            have ht_cop : Nat.gcd t u = 1 := hcop_lt t (by omega) (by omega) ht1 ht2' ht3
            rcases exists_Z_for_t_4p (by omega) (hcop_ds t (by omega) (by omega) ht_cop) with ⟨Z, hZ_lt, hZ_dvd⟩
            have hquad : 5 * (B + 1) * (m1 - B + 3 * t) ≤ 18 * t * m1 := by
              have ht10 : 3 * B ≤ 10 * t := by omega
              have hcore : 50 * (B + 1) * (m1 - B) ≤ 3 * B * (18 * m1 - 15 * (B + 1)) := by
                have hL : 50 * (B + 1) * (m1 - B) + 50 * (B * B) + 50 * B = 50 * (B * m1) + 50 * m1 := by
                  -- via Nat.mul_add / sub_add_cancel:
                  have h1 : 50 * (B + 1) * (m1 - B) + 50 * (B + 1) * B = 50 * (B + 1) * m1 := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
                  have h2 : 50 * (B + 1) * B = 50 * (B * B) + 50 * B := by
                    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
                  have h3 : 50 * (B + 1) * m1 = 50 * (B * m1) + 50 * m1 := by
                    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
                  omega
                have hR : 3 * B * (18 * m1 - 15 * (B + 1)) + 45 * (B * B) + 45 * B = 54 * (B * m1) := by
                  have h1 : 3 * B * (18 * m1 - 15 * (B + 1)) + 3 * B * (15 * (B + 1)) = 3 * B * (18 * m1) := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
                  have h2 : 3 * B * (15 * (B + 1)) = 45 * (B * B) + 45 * B := by
                    rw [Nat.mul_assoc 3 B (15 * (B + 1)), Nat.mul_left_comm B 15 (B + 1), ← Nat.mul_assoc 3 15,
                        Nat.mul_add B B 1, Nat.mul_one, Nat.mul_add]
                  have h3 : 3 * B * (18 * m1) = 54 * (B * m1) := by
                    rw [Nat.mul_assoc 3 B (18 * m1), Nat.mul_left_comm B 18 m1, ← Nat.mul_assoc 3 18]
                  omega
                have h50m1 : 50 * m1 ≤ 4 * (B * m1) := by
                  have : 50 * m1 ≤ (4 * B) * m1 := Nat.mul_le_mul_right m1 (by omega)
                  rwa [Nat.mul_assoc] at this
                omega
              have h10 : 10 * (5 * (B + 1) * (m1 - B + 3 * t)) ≤ 10 * (18 * t * m1) := by
                have hL : 10 * (5 * (B + 1) * (m1 - B + 3 * t)) =
                    50 * (B + 1) * (m1 - B) + 15 * (B + 1) * (10 * t) := by
                  rw [Nat.mul_add (5 * (B + 1)) (m1 - B) (3 * t), Nat.mul_add]
                  congr 1
                  · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
                  · calc 10 * (5 * (B + 1) * (3 * t)) = 10 * (15 * (B + 1) * t) := by
                          congr 1; rw [Nat.mul_assoc 5 (B + 1) (3 * t), Nat.mul_left_comm (B + 1) 3 t,
                              ← Nat.mul_assoc 5 3, ← Nat.mul_assoc]
                      _ = 15 * (B + 1) * (10 * t) := by
                          rw [Nat.mul_left_comm 10 (15 * (B + 1)) t]
                have hR : 10 * (18 * t * m1) = 18 * m1 * (10 * t) := by
                  calc 10 * (18 * t * m1) = 10 * (18 * m1 * t) := by
                        congr 1; rw [Nat.mul_assoc 18 t m1, Nat.mul_comm t m1, ← Nat.mul_assoc]
                    _ = 18 * m1 * (10 * t) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
                have hstep : 3 * B * (18 * m1 - 15 * (B + 1)) ≤ (18 * m1 - 15 * (B + 1)) * (10 * t) := by
                  rw [Nat.mul_comm (3 * B)]; exact Nat.mul_le_mul_left _ ht10
                have hsub : (18 * m1 - 15 * (B + 1)) * (10 * t) + 15 * (B + 1) * (10 * t) = 18 * m1 * (10 * t) := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
                rw [hL, hR]; omega
              exact Nat.le_of_mul_le_mul_left h10 (by omega)
            exact solve_zone2_3p_P3 hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt
              (by omega) (by omega) ht_odd ht1 ht2' ht3 hstab hst_g0 hd1 hd_odd hr1_pos (by omega)
              hx_neg hZ_lt hZ_dvd (by omega) hm1_hi (by omega) (by omega) (by omega) (by omega) hquad hrec

/-- Complete negative-case solver for `4u` (`(B + 1) * x ≤ 4 * u`) for ALL `B ≥ 370`. -/
private theorem solve_neg_M1_3p_four_u_large {u q1 q2 q3 B a d g0 : Nat}
    (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hq3 : IsPrime q3) (h23 : q2 < q3)
    (hne105 : ¬ (q1 = 3 ∧ q2 = 5 ∧ q3 = 7))
    (hB370 : 370 ≤ B) (h3Bu : 3 * B < u)
    (ha_cop : Nat.gcd a u = 1)
    (hcop_lt : ∀ h, 1 ≤ h → h ≤ B → h % q1 ≠ 0 → h % q2 ≠ 0 → h % q3 ≠ 0 → Nat.gcd h u = 1)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → IsStabilizer u s)
    (hst_g0 : IsStabilizer u g0)
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hd_le3 : (B + 1) * d ≤ 3 * u)
    (hcop_ds : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s u = 1 → Nat.gcd d s = 1)
    (hx_neg : (g0 * a) % u + d = u)
    (hrec : ∀ d', 1 ≤ d' → d' < d → ∀ g1, IsStabilizer u g1 → (g1 * a) % u + d' = u →
      ∃ g, IsStabilizer u g ∧ 1 * (B + 1) * ((g * a) % u) ≤ 4 * u) :
    ∃ g, IsStabilizer u g ∧ 1 * (B + 1) * ((g * a) % u) ≤ 4 * u := by
  by_cases hA : u ≤ (B + 1) * d
  · exact solve_caseA_3p hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 (by omega) (by omega)
      (by omega) (by omega) ha_cop hcop_lt hstab hst_g0 hd1 hd_odd hA hd_le3 hx_neg hrec
  · by_cases hZ0 : 3 * B * d < u
    · let lo := (B + 1 + 3) / 4
      rcases exists_odd_cop3_in_10 hq1 hq1_3 hq2 h12 hq3 h23 lo with
        ⟨w, hw_lo, hw_hi, hw_odd, hw1, hw2, hw3⟩
      have hw_cop : Nat.gcd w u = 1 := hcop_lt w (by omega) (by omega) hw1 hw2 hw3
      exact solve_zone0_3p hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt
        (by omega) hw_odd hw1 hw2 hw3 (by omega) (by omega) hstab hst_g0 hd1
        (hcop_ds w (by omega) (by omega) hw_cop) hZ0 hx_neg
    · let m1 := u / d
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
            have hsub : (g0 * a) % u = u - d := by omega
            rw [hsub]; exact Nat.dvd_sub hdu (Nat.dvd_refl d)
          rw [hga_cop] at hg
          have hd_eq1 : d = 1 := Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) hd1
          rw [hd_eq1, Nat.mul_one] at hZ0; omega
        · omega
      have hm1_lo : B + 1 ≤ m1 := by
        by_cases hlt : m1 < B + 1
        · have : (m1 + 1) * d ≤ (B + 1) * d := Nat.mul_le_mul_right d hlt
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
        · omega
      have hm1_hi : m1 ≤ 3 * B := by
        by_cases hgt : 3 * B < m1
        · have : (3 * B + 1) * d ≤ m1 * d := Nat.mul_le_mul_right d hgt
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m1 d] at this; omega
        · omega
      by_cases hP1a : 10 * m1 ≤ 16 * B
      · let lo := (m1 + 7) / 8
        rcases exists_odd_cop3_in_10 hq1 hq1_3 hq2 h12 hq3 h23 lo with
          ⟨t, ht_lo, ht_hi, ht_odd, ht1, ht2', ht3⟩
        have ht_cop : Nat.gcd t u = 1 := hcop_lt t (by omega) (by omega) ht1 ht2' ht3
        rcases exists_Z_for_t_4p (by omega) (hcop_ds t (by omega) (by omega) ht_cop) with ⟨Z, hZ_lt, hZ_dvd⟩
        have hquad : 1 * (B + 1) * (m1 - B + 3 * t) ≤ 4 * t * m1 := by
          have ht8 : m1 ≤ 8 * t := by omega
          have hsq := two_mul_le_sq_add_sq_4p (8 * m1) (11 * (B + 1))
          have hcore : 8 * (B + 1) * (m1 - B) ≤ m1 * (4 * m1 - 3 * (B + 1)) := by
            have h16 : 16 * (8 * (B + 1) * (m1 - B)) ≤ 16 * (m1 * (4 * m1 - 3 * (B + 1))) := by
              have hA1 : 16 * (m1 * (4 * m1 - 3 * (B + 1))) = (8 * m1) * (8 * m1) - 48 * (B + 1) * m1 := by
                rw [Nat.mul_sub, Nat.mul_sub]
                congr 1
                · calc 16 * (m1 * (4 * m1)) = 64 * (m1 * m1) := by
                        rw [Nat.mul_left_comm m1 4 m1, ← Nat.mul_assoc]
                    _ = (8 * m1) * (8 * m1) := by
                        rw [Nat.mul_assoc 8 m1 (8 * m1), Nat.mul_left_comm m1 8 m1, ← Nat.mul_assoc 8 8]
                · rw [Nat.mul_left_comm m1 3 (B + 1), Nat.mul_comm m1 (B + 1), ← Nat.mul_assoc, ← Nat.mul_assoc]
              have hA2 : 16 * (8 * (B + 1) * (m1 - B)) = 128 * (B + 1) * m1 - 128 * (B + 1) * B := by
                rw [Nat.mul_sub, Nat.mul_sub, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
              have hA3 : 2 * (8 * m1) * (11 * (B + 1)) = 176 * (B + 1) * m1 := by
                rw [← Nat.mul_assoc 2 8 m1, ← Nat.mul_assoc (2 * 8 * m1) 11 (B + 1),
                    Nat.mul_right_comm (2 * 8) m1 11, Nat.mul_right_comm (2 * 8 * 11) m1 (B + 1)]
              have hA4 : (11 * (B + 1)) * (11 * (B + 1)) ≤ 128 * (B + 1) * B := by
                have h1 : (11 * (B + 1)) * (11 * (B + 1)) = (B + 1) * (121 * (B + 1)) := by
                  rw [Nat.mul_assoc 11 (B + 1) (11 * (B + 1)), Nat.mul_left_comm (B + 1) 11 (B + 1),
                      ← Nat.mul_assoc 11 11, Nat.mul_left_comm]
                have h2 : 128 * (B + 1) * B = (B + 1) * (128 * B) := by rw [Nat.mul_comm 128 (B + 1), Nat.mul_assoc]
                rw [h1, h2]; exact Nat.mul_le_mul_left (B + 1) (by omega)
              have hge1 : 128 * (B + 1) * B ≤ 128 * (B + 1) * m1 :=
                Nat.mul_le_mul_left _ (by omega)
              have hge2 : 48 * (B + 1) * m1 ≤ (8 * m1) * (8 * m1) := by
                have h := Nat.mul_le_mul_right m1 (Nat.mul_le_mul (by decide : 48 ≤ 64) hm1_lo)
                have hsq1 : 64 * m1 * m1 = (8 * m1) * (8 * m1) := by
                  rw [Nat.mul_assoc 64 m1 m1, Nat.mul_assoc 8 m1 (8 * m1),
                      Nat.mul_left_comm m1 8 m1, ← Nat.mul_assoc 8 8]
                rwa [hsq1] at h
              have hsum : 128 * (B + 1) * m1 + 48 * (B + 1) * m1 = 176 * (B + 1) * m1 := by
                rw [← Nat.add_mul, ← Nat.add_mul]
              rw [hA1, hA2]; rw [hA3] at hsq; omega
            exact Nat.le_of_mul_le_mul_left h16 (by omega)
          have h8 : 8 * (1 * (B + 1) * (m1 - B + 3 * t)) ≤ 8 * (4 * t * m1) := by
            have hL : 8 * (1 * (B + 1) * (m1 - B + 3 * t)) =
                8 * (B + 1) * (m1 - B) + 3 * (B + 1) * (8 * t) := by
              rw [Nat.one_mul, Nat.mul_add (B + 1) (m1 - B) (3 * t), Nat.mul_add]
              congr 1
              · rw [← Nat.mul_assoc]
              · rw [Nat.mul_left_comm (B + 1) 3 t, Nat.mul_left_comm 8 3 ((B + 1) * t), Nat.mul_left_comm 8 (B + 1) t, ← Nat.mul_assoc 3 (B + 1)]
            have hR : 8 * (4 * t * m1) = 4 * m1 * (8 * t) := by
              calc 8 * (4 * t * m1) = 8 * (4 * m1 * t) := by
                    congr 1; rw [Nat.mul_assoc 4 t m1, Nat.mul_comm t m1, ← Nat.mul_assoc]
                _ = 4 * m1 * (8 * t) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
            have hstep : m1 * (4 * m1 - 3 * (B + 1)) ≤ (4 * m1 - 3 * (B + 1)) * (8 * t) := by
              rw [Nat.mul_comm m1]; exact Nat.mul_le_mul_left _ ht8
            have hsub : (4 * m1 - 3 * (B + 1)) * (8 * t) + 3 * (B + 1) * (8 * t) = 4 * m1 * (8 * t) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            rw [hL, hR]; omega
          exact Nat.le_of_mul_le_mul_left h8 (by omega)
        exact solve_zone2_3p_P1a hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt
          (by omega) (by omega) ht_odd ht1 ht2' ht3 hstab hst_g0 hd1 hd_odd hr1_pos (by omega)
          hx_neg hZ_lt hZ_dvd hm1_lo (by omega) (by omega) (by omega) (by omega) hquad hrec
      · by_cases hP1b : m1 ≤ 2 * B
        · let lo := (m1 + 8) / 9
          rcases exists_odd_cop3_in_10 hq1 hq1_3 hq2 h12 hq3 h23 lo with
            ⟨t, ht_lo, ht_hi, ht_odd, ht1, ht2', ht3⟩
          have ht_cop : Nat.gcd t u = 1 := hcop_lt t (by omega) (by omega) ht1 ht2' ht3
          rcases exists_Z_for_t_4p (by omega) (hcop_ds t (by omega) (by omega) ht_cop) with ⟨Z, hZ_lt, hZ_dvd⟩
          have hquad : 1 * (B + 1) * (m1 - B + 3 * t) ≤ 4 * t * m1 := by
            have ht9 : m1 ≤ 9 * t := by omega
            have hcore : 9 * (B + 1) * (m1 - B) ≤ m1 * (4 * m1 - 3 * (B + 1)) := by
              let k := 5 * m1 - 8 * B
              have hk : 5 * m1 = 8 * B + k := (Nat.add_sub_cancel' (by omega)).symm
              have h25 : 25 * (9 * (B + 1) * (m1 - B)) ≤ 25 * (m1 * (4 * m1 - 3 * (B + 1))) := by
                have hL : 25 * (9 * (B + 1) * (m1 - B)) = 45 * (B + 1) * (3 * B + k) := by
                  have h1 : 5 * (m1 - B) = 3 * B + k := by omega
                  calc 25 * (9 * (B + 1) * (m1 - B)) = 225 * (B + 1) * (m1 - B) := by
                        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
                    _ = 45 * (B + 1) * (5 * (m1 - B)) := by
                        rw [Nat.mul_left_comm (45 * (B + 1)) 5 (m1 - B), ← Nat.mul_assoc 5 (45 * (B + 1)), ← Nat.mul_assoc 5 45 (B + 1)]
                    _ = 45 * (B + 1) * (3 * B + k) := by rw [h1]
                have hR : 25 * (m1 * (4 * m1 - 3 * (B + 1))) =
                    4 * ((8 * B + k) * (8 * B + k)) - 15 * (B + 1) * (8 * B + k) := by
                  rw [Nat.mul_sub, Nat.mul_sub]
                  congr 1
                  · calc 25 * (m1 * (4 * m1)) = 4 * ((5 * m1) * (5 * m1)) := by
                          rw [Nat.mul_left_comm m1 4 m1, ← Nat.mul_assoc 25 4,
                              Nat.mul_assoc 5 m1 (5 * m1), Nat.mul_left_comm m1 5 m1, ← Nat.mul_assoc 5 5, ← Nat.mul_assoc 4 25]
                      _ = 4 * ((8 * B + k) * (8 * B + k)) := by rw [hk]
                  · calc 25 * (m1 * (3 * (B + 1))) = 15 * (B + 1) * (5 * m1) := by
                          rw [Nat.mul_left_comm m1 3 (B + 1), ← Nat.mul_assoc 25 3,
                              Nat.mul_assoc 15 (B + 1) (5 * m1), Nat.mul_left_comm (B + 1) 5 m1,
                              ← Nat.mul_assoc 15 5, Nat.mul_comm (B + 1) m1, Nat.mul_comm m1 (B + 1)]
                      _ = 15 * (B + 1) * (8 * B + k) := by rw [hk]
                -- 4*(64*B^2 + 16*B*k + k^2) = 256*B^2 + 64*B*k + 4*k^2
                -- (B+1)*(45*(3*B+k) + 15*(8*B+k)) = (B+1)*(255*B + 60*k) = 255*B^2 + 60*B*k + 255*B + 60*k
                -- Diff = B^2 + 4*B*k + 4*k^2 - 255*B - 60*k ≥ 0 for B ≥ 255 (here B ≥ 280)!
                have hexp1 : 4 * ((8 * B + k) * (8 * B + k)) = 256 * (B * B) + 64 * (B * k) + 4 * (k * k) := by
                  rw [Nat.add_mul (8 * B) k, Nat.mul_add (8 * B), Nat.mul_add k]
                  have h1 : 8 * B * (8 * B) = 64 * (B * B) := by
                    rw [Nat.mul_assoc 8 B (8 * B), Nat.mul_left_comm B 8 B, ← Nat.mul_assoc 8 8]
                  have h2 : 8 * B * k = 8 * (B * k) := Nat.mul_assoc 8 B k
                  have h3 : k * (8 * B) = 8 * (B * k) := by rw [Nat.mul_comm k (8 * B), Nat.mul_assoc]
                  rw [h1, h2, h3, Nat.mul_add 4, Nat.mul_add 4, Nat.mul_add 4, ← Nat.mul_assoc 4 64, ← Nat.mul_assoc 4 8]
                  omega
                have hexp2 : 45 * (B + 1) * (3 * B + k) + 15 * (B + 1) * (8 * B + k) =
                    255 * (B * B) + 60 * (B * k) + 255 * B + 60 * k := by
                  have hadd : 45 * (B + 1) * (3 * B + k) + 15 * (B + 1) * (8 * B + k) =
                      (B + 1) * (255 * B + 60 * k) := by
                    rw [Nat.mul_comm 45 (B + 1), Nat.mul_assoc (B + 1) 45,
                        Nat.mul_comm 15 (B + 1), Nat.mul_assoc (B + 1) 15, ← Nat.mul_add]
                    congr 1; rw [Nat.mul_add 45, Nat.mul_add 15, ← Nat.mul_assoc, ← Nat.mul_assoc]; omega
                  rw [hadd, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm B 255 B, Nat.mul_left_comm B 60 k]
                  omega
                have hB2 : 255 * B ≤ B * B := Nat.mul_le_mul_right B (by omega)
                have hBk : 60 * k ≤ 4 * (B * k) := by
                  have : 60 * k ≤ (4 * B) * k := Nat.mul_le_mul_right k (by omega)
                  rwa [Nat.mul_assoc] at this
                rw [hL, hR]; omega
              exact Nat.le_of_mul_le_mul_left h25 (by omega)
            have h9 : 9 * (1 * (B + 1) * (m1 - B + 3 * t)) ≤ 9 * (4 * t * m1) := by
              have hL : 9 * (1 * (B + 1) * (m1 - B + 3 * t)) =
                  9 * (B + 1) * (m1 - B) + 3 * (B + 1) * (9 * t) := by
                rw [Nat.one_mul, Nat.mul_add (B + 1) (m1 - B) (3 * t), Nat.mul_add]
                congr 1
                · rw [← Nat.mul_assoc]
                · rw [Nat.mul_left_comm (B + 1) 3 t, Nat.mul_left_comm 9 3 ((B + 1) * t), Nat.mul_left_comm 9 (B + 1) t, ← Nat.mul_assoc 3 (B + 1)]
              have hR : 9 * (4 * t * m1) = 4 * m1 * (9 * t) := by
                calc 9 * (4 * t * m1) = 9 * (4 * m1 * t) := by
                      congr 1; rw [Nat.mul_assoc 4 t m1, Nat.mul_comm t m1, ← Nat.mul_assoc]
                  _ = 4 * m1 * (9 * t) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
              have hstep : m1 * (4 * m1 - 3 * (B + 1)) ≤ (4 * m1 - 3 * (B + 1)) * (9 * t) := by
                rw [Nat.mul_comm m1]; exact Nat.mul_le_mul_left _ ht9
              have hsub : (4 * m1 - 3 * (B + 1)) * (9 * t) + 3 * (B + 1) * (9 * t) = 4 * m1 * (9 * t) := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              rw [hL, hR]; omega
            exact Nat.le_of_mul_le_mul_left h9 (by omega)
          exact solve_zone2_3p_P1b hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt
            (by omega) (by omega) ht_odd ht1 ht2' ht3 hstab hst_g0 hd1 hd_odd hr1_pos (by omega)
            hx_neg hZ_lt hZ_dvd (by omega) hP1b (by omega) (by omega) (by omega) (by omega) (by omega) hquad hrec
        · by_cases hP2 : 2 * m1 ≤ 5 * B
          · let lo := (B + 3) / 4
            rcases exists_odd_cop3_in_10 hq1 hq1_3 hq2 h12 hq3 h23 lo with
              ⟨t, ht_lo, ht_hi, ht_odd, ht1, ht2', ht3⟩
            have ht_cop : Nat.gcd t u = 1 := hcop_lt t (by omega) (by omega) ht1 ht2' ht3
            rcases exists_Z_for_t_4p (by omega) (hcop_ds t (by omega) (by omega) ht_cop) with ⟨Z, hZ_lt, hZ_dvd⟩
            have hquad : 1 * (B + 1) * (m1 - B + 3 * t) ≤ 4 * t * m1 := by
              have ht4 : B ≤ 4 * t := by omega
              have hcore : 4 * (B + 1) * (m1 - B) ≤ B * (4 * m1 - 3 * (B + 1)) := by
                have hL : 4 * (B + 1) * (m1 - B) + 4 * (B * B) + 4 * B = 4 * (B * m1) + 4 * m1 := by
                  have h1 : 4 * (B + 1) * (m1 - B) + 4 * (B + 1) * B = 4 * (B + 1) * m1 := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
                  have h2 : 4 * (B + 1) * B = 4 * (B * B) + 4 * B := by
                    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
                  have h3 : 4 * (B + 1) * m1 = 4 * (B * m1) + 4 * m1 := by
                    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
                  omega
                have hR : B * (4 * m1 - 3 * (B + 1)) + 3 * (B * B) + 3 * B = 4 * (B * m1) := by
                  have h1 : B * (4 * m1 - 3 * (B + 1)) + B * (3 * (B + 1)) = B * (4 * m1) := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
                  have h2 : B * (3 * (B + 1)) = 3 * (B * B) + 3 * B := by
                    rw [Nat.mul_left_comm B 3 (B + 1), Nat.mul_add B B 1, Nat.mul_one, Nat.mul_add]
                  have h3 : B * (4 * m1) = 4 * (B * m1) := Nat.mul_left_comm B 4 m1
                  omega
                have h4m1 : 4 * m1 ≤ B * B := by
                  have : 4 * m1 ≤ 12 * B := by omega
                  have hB2 : 12 * B ≤ B * B := Nat.mul_le_mul_right B (by omega)
                  omega
                omega
              have h4 : 4 * (1 * (B + 1) * (m1 - B + 3 * t)) ≤ 4 * (4 * t * m1) := by
                have hL : 4 * (1 * (B + 1) * (m1 - B + 3 * t)) =
                    4 * (B + 1) * (m1 - B) + 3 * (B + 1) * (4 * t) := by
                  rw [Nat.one_mul, Nat.mul_add (B + 1) (m1 - B) (3 * t), Nat.mul_add]
                  congr 1
                  · rw [← Nat.mul_assoc]
                  · rw [Nat.mul_left_comm (B + 1) 3 t, Nat.mul_left_comm 4 3 ((B + 1) * t), Nat.mul_left_comm 4 (B + 1) t, ← Nat.mul_assoc 3 (B + 1)]
                have hR : 4 * (4 * t * m1) = 4 * m1 * (4 * t) := by
                  calc 4 * (4 * t * m1) = 4 * (4 * m1 * t) := by
                        congr 1; rw [Nat.mul_assoc 4 t m1, Nat.mul_comm t m1, ← Nat.mul_assoc]
                    _ = 4 * m1 * (4 * t) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
                have hstep : B * (4 * m1 - 3 * (B + 1)) ≤ (4 * m1 - 3 * (B + 1)) * (4 * t) := by
                  rw [Nat.mul_comm B]; exact Nat.mul_le_mul_left _ ht4
                have hsub : (4 * m1 - 3 * (B + 1)) * (4 * t) + 3 * (B + 1) * (4 * t) = 4 * m1 * (4 * t) := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
                rw [hL, hR]; omega
              exact Nat.le_of_mul_le_mul_left h4 (by omega)
            exact solve_zone2_3p_P2 hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt
              (by omega) (by omega) ht_odd ht1 ht2' ht3 hstab hst_g0 hd1 hd_odd hr1_pos (by omega)
              hx_neg hZ_lt hZ_dvd (by omega) (by omega) (by omega) (by omega) (by omega) hquad hrec
          · -- P3: 5 * B < 2 * m1 ≤ 6 * B
            let lo := (2 * B + 6) / 7
            rcases exists_odd_cop3_in_10 hq1 hq1_3 hq2 h12 hq3 h23 lo with
              ⟨t, ht_lo, ht_hi, ht_odd, ht1, ht2', ht3⟩
            have ht_cop : Nat.gcd t u = 1 := hcop_lt t (by omega) (by omega) ht1 ht2' ht3
            rcases exists_Z_for_t_4p (by omega) (hcop_ds t (by omega) (by omega) ht_cop) with ⟨Z, hZ_lt, hZ_dvd⟩
            have hquad : 1 * (B + 1) * (m1 - B + 3 * t) ≤ 4 * t * m1 := by
              have ht7 : 2 * B ≤ 7 * t := by omega
              have hcore : 7 * (B + 1) * (m1 - B) ≤ 2 * B * (4 * m1 - 3 * (B + 1)) := by
                have hL : 7 * (B + 1) * (m1 - B) + 7 * (B * B) + 7 * B = 7 * (B * m1) + 7 * m1 := by
                  have h1 : 7 * (B + 1) * (m1 - B) + 7 * (B + 1) * B = 7 * (B + 1) * m1 := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
                  have h2 : 7 * (B + 1) * B = 7 * (B * B) + 7 * B := by
                    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
                  have h3 : 7 * (B + 1) * m1 = 7 * (B * m1) + 7 * m1 := by
                    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
                  omega
                have hR : 2 * B * (4 * m1 - 3 * (B + 1)) + 6 * (B * B) + 6 * B = 8 * (B * m1) := by
                  have h1 : 2 * B * (4 * m1 - 3 * (B + 1)) + 2 * B * (3 * (B + 1)) = 2 * B * (4 * m1) := by
                    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
                  have h2 : 2 * B * (3 * (B + 1)) = 6 * (B * B) + 6 * B := by
                    rw [Nat.mul_assoc 2 B (3 * (B + 1)), Nat.mul_left_comm B 3 (B + 1), ← Nat.mul_assoc 2 3,
                        Nat.mul_add B B 1, Nat.mul_one, Nat.mul_add]
                  have h3 : 2 * B * (4 * m1) = 8 * (B * m1) := by
                    rw [Nat.mul_assoc 2 B (4 * m1), Nat.mul_left_comm B 4 m1, ← Nat.mul_assoc 2 4]
                  omega
                have h7m1 : 7 * m1 ≤ B * m1 := Nat.mul_le_mul_right m1 (by omega)
                omega
              have h7 : 7 * (1 * (B + 1) * (m1 - B + 3 * t)) ≤ 7 * (4 * t * m1) := by
                have hL : 7 * (1 * (B + 1) * (m1 - B + 3 * t)) =
                    7 * (B + 1) * (m1 - B) + 3 * (B + 1) * (7 * t) := by
                  rw [Nat.one_mul, Nat.mul_add (B + 1) (m1 - B) (3 * t), Nat.mul_add]
                  congr 1
                  · rw [← Nat.mul_assoc]
                  · rw [Nat.mul_left_comm (B + 1) 3 t, Nat.mul_left_comm 7 3 ((B + 1) * t), Nat.mul_left_comm 7 (B + 1) t, ← Nat.mul_assoc 3 (B + 1)]
                have hR : 7 * (4 * t * m1) = 4 * m1 * (7 * t) := by
                  rw [Nat.mul_assoc 4 t m1, Nat.mul_comm t m1, ← Nat.mul_assoc 4 m1 t,
                      Nat.mul_left_comm 7 (4 * m1) t]
                have hstep : 2 * B * (4 * m1 - 3 * (B + 1)) ≤ (4 * m1 - 3 * (B + 1)) * (7 * t) := by
                  rw [Nat.mul_comm (2 * B)]; exact Nat.mul_le_mul_left _ ht7
                have hsub : (4 * m1 - 3 * (B + 1)) * (7 * t) + 3 * (B + 1) * (7 * t) = 4 * m1 * (7 * t) := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
                rw [hL, hR]; omega
              exact Nat.le_of_mul_le_mul_left h7 (by omega)
            exact solve_zone2_3p_P3 hu3 hu_odd hq1 hq1_3 hq2 h12 hq3 h23 hne105 hcop_lt
              (by omega) (by omega) ht_odd ht1 ht2' ht3 hstab hst_g0 hd1 hd_odd hr1_pos (by omega)
              hx_neg hZ_lt hZ_dvd (by omega) hm1_hi (by omega) (by omega) (by omega) (by omega) hquad hrec

end OeisA380328
