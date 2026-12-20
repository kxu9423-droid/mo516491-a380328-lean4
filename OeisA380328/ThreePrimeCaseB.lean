import OeisA380328.ThreePrimeNarrowCore

namespace OeisA380328

/-! ## Section 2C: Case B (`(B + 1) * d < u`, `d` stripped) & Section 2D (`27 / 8`) -/

private def primesLt270 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]
private def primesLt154 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]
private def primesLt242 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]

set_option maxRecDepth 2000 in
private theorem isPrime_mem_primesLt270 {n : Nat} (h3 : 3 ≤ n) (h270 : n < 270) (hp : IsPrime n) :
    n ∈ primesLt270 := by
  have hchk : ∀ i ∈ List.range 267,
      let x := 3 + i
      (decide (x ∈ primesLt270)) ||
      ((List.range x).any fun d => 2 ≤ d && d < x && x % d == 0) := by
    decide
  have hmem : n - 3 ∈ List.range 267 := List.mem_range.mpr (by omega)
  have hr := hchk (n - 3) hmem
  have heq : 3 + (n - 3) = n := by omega
  dsimp only at hr; rw [heq] at hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
  rcases hr with hin | hcomp
  · exact hin
  · exfalso
    rw [List.any_eq_true] at hcomp
    rcases hcomp with ⟨d, _, hd⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
    rcases hp.2 d (Nat.dvd_of_mod_eq_zero hd.2) with h1 | h2 <;> omega

private theorem isPrime_mem_primesLt154 {n : Nat} (h3 : 3 ≤ n) (h154 : n < 154) (hp : IsPrime n) :
    n ∈ primesLt154 := by
  have hmem := isPrime_mem_primesLt270 h3 (by omega) hp
  have hsub : ∀ x ∈ primesLt270, x < 154 → x ∈ primesLt154 := by decide
  exact hsub n hmem h154

private theorem isPrime_mem_primesLt242 {n : Nat} (h3 : 3 ≤ n) (h242 : n < 242) (hp : IsPrime n) :
    n ∈ primesLt242 := by
  have hmem := isPrime_mem_primesLt270 h3 (by omega) hp
  have hsub : ∀ x ∈ primesLt270, x < 242 → x ∈ primesLt242 := by decide
  exact hsub n hmem h242

/-- Given 5 consecutive odds `a, a+2, a+4, a+6, a+8`, at least one is coprime to `q1 * q2 * p`. -/
theorem pick_coprime_five_odds_t3 {q1 q2 p a : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7)) :
    ∃ j, j < 5 ∧ (a + 2 * j) % q1 ≠ 0 ∧ (a + 2 * j) % q2 ≠ 0 ∧ (a + 2 * j) % p ≠ 0 := by
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  have hpo := odd_of_prime_ge3_t3 hp (by omega)
  have hq2_7 : 7 ≤ q2 := by
    by_cases h5 : 5 ≤ q1
    · omega
    · have h3 : q1 = 3 := by omega
      subst h3
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
  have hp_11 : 11 ≤ p := by
    have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
    omega
  have hnb : ∀ q, IsPrime q → q % 2 = 1 → ∀ j1 j2, j1 < j2 → j2 - j1 < q →
      (a + 2 * j1) % q = 0 → (a + 2 * j2) % q = 0 → False := by
    intro q hq hqo j1 j2 hlt hdiff h1 h2
    apply not_both_mod_zero_of_not_dvd (q := q) (a := a + 2 * j1) (b := a + 2 * j2) (by omega) _ h1 h2
    intro hd
    have hsub : (a + 2 * j2) - (a + 2 * j1) = 2 * (j2 - j1) := by omega
    rw [hsub] at hd
    have hcop2 : Nat.Coprime q 2 := by
      rcases hq.2 _ (Nat.gcd_dvd_left q 2) with ha | hb
      · exact ha
      · exfalso; have hd2 := Nat.gcd_dvd_right q 2; rw [hb] at hd2
        have := Nat.le_of_dvd (by omega) hd2; have := hq.1; omega
    have hdj := Nat.Coprime.dvd_of_dvd_mul_left hcop2 hd
    have := Nat.le_of_dvd (by omega) hdj; omega
  have hpick3 : ∀ j1 j2 j3, j1 < j2 → j2 < j3 → j3 < 5 →
      (a + 2 * j1) % q1 ≠ 0 → (a + 2 * j2) % q1 ≠ 0 → (a + 2 * j3) % q1 ≠ 0 →
      ∃ j, j < 5 ∧ (a + 2 * j) % q1 ≠ 0 ∧ (a + 2 * j) % q2 ≠ 0 ∧ (a + 2 * j) % p ≠ 0 := by
    intro j1 j2 j3 h12' h23' hj3 c1 c2 c3
    by_cases h1q2 : (a + 2 * j1) % q2 = 0
    · have h2q2 : (a + 2 * j2) % q2 ≠ 0 := fun h => hnb q2 hq2 hq2o j1 j2 h12' (by omega) h1q2 h
      have h3q2 : (a + 2 * j3) % q2 ≠ 0 := fun h => hnb q2 hq2 hq2o j1 j3 (by omega) (by omega) h1q2 h
      by_cases h2p : (a + 2 * j2) % p = 0
      · have h3p : (a + 2 * j3) % p ≠ 0 := fun h => hnb p hp hpo j2 j3 h23' (by omega) h2p h
        exact ⟨j3, hj3, c3, h3q2, h3p⟩
      · exact ⟨j2, by omega, c2, h2q2, h2p⟩
    · by_cases h1p : (a + 2 * j1) % p = 0
      · have h2p : (a + 2 * j2) % p ≠ 0 := fun h => hnb p hp hpo j1 j2 h12' (by omega) h1p h
        have h3p : (a + 2 * j3) % p ≠ 0 := fun h => hnb p hp hpo j1 j3 (by omega) (by omega) h1p h
        by_cases h2q2 : (a + 2 * j2) % q2 = 0
        · have h3q2 : (a + 2 * j3) % q2 ≠ 0 := fun h => hnb q2 hq2 hq2o j2 j3 h23' (by omega) h2q2 h
          exact ⟨j3, hj3, c3, h3q2, h3p⟩
        · exact ⟨j2, by omega, c2, h2q2, h2p⟩
      · exact ⟨j1, by omega, c1, h1q2, h1p⟩
  by_cases h0 : (a + 2 * 0) % q1 = 0
  · have h1 : (a + 2 * 1) % q1 ≠ 0 := fun h => hnb q1 hq1 hq1o 0 1 (by omega) (by omega) h0 h
    have h2 : (a + 2 * 2) % q1 ≠ 0 := fun h => hnb q1 hq1 hq1o 0 2 (by omega) (by omega) h0 h
    by_cases h3 : (a + 2 * 3) % q1 = 0
    · have h4 : (a + 2 * 4) % q1 ≠ 0 := fun h => hnb q1 hq1 hq1o 3 4 (by omega) (by omega) h3 h
      exact hpick3 1 2 4 (by omega) (by omega) (by omega) h1 h2 h4
    · exact hpick3 1 2 3 (by omega) (by omega) (by omega) h1 h2 h3
  · by_cases h1 : (a + 2 * 1) % q1 = 0
    · have h2 : (a + 2 * 2) % q1 ≠ 0 := fun h => hnb q1 hq1 hq1o 1 2 (by omega) (by omega) h1 h
      have h3 : (a + 2 * 3) % q1 ≠ 0 := fun h => hnb q1 hq1 hq1o 1 3 (by omega) (by omega) h1 h
      exact hpick3 0 2 3 (by omega) (by omega) (by omega) h0 h2 h3
    · by_cases h2 : (a + 2 * 2) % q1 = 0
      · have h3 : (a + 2 * 3) % q1 ≠ 0 := fun h => hnb q1 hq1 hq1o 2 3 (by omega) (by omega) h2 h
        exact hpick3 0 1 3 (by omega) (by omega) (by omega) h0 h1 h3
      · exact hpick3 0 1 2 (by omega) (by omega) (by omega) h0 h1 h2

/-! ### Case B Small `B` (`B < B_min(q1)`) -/

private def smallBExcs : List (Nat × Nat × Nat × Nat) :=
  [(5, 7, 11, 16), (5, 7, 13, 16), (5, 11, 13, 16), (5, 11, 17, 18),
   (3, 11, 19, 28), (5, 7, 23, 28), (5, 7, 23, 30), (5, 11, 17, 36),
   (5, 11, 23, 36), (3, 11, 13, 40), (3, 11, 37, 40), (3, 13, 41, 46)]

private def hasPSafeInRange (q1 q2 p B : Nat) : Bool :=
  let lo := (B + 4) / 4
  let hi := (B + 1) / 3
  ((List.range (hi + 1 - lo)).map (· + lo)).any (fun w => isPSafe q1 q2 p w)

private def checkSmallB_q1_3 : Bool :=
  primesLt154.all fun Bp1 =>
    if Bp1 < 13 then true
    else
      let B := Bp1 - 1
      primesLt154.all fun q2 =>
        if q2 < 11 || q2 ≥ Bp1 || Bp1 > 12 * q2 then true
        else
          primesLt154.all fun p =>
            if p ≤ q2 || p ≥ Bp1 then true
            else
              decide ((3, q2, p, B) ∈ smallBExcs) || hasPSafeInRange 3 q2 p B

private def checkSmallB_q1_ge5 : Bool :=
  primesLt154.all fun Bp1 =>
    if Bp1 < 13 || Bp1 > 140 then true
    else
      let B := Bp1 - 1
      primesLt154.all fun q1 =>
        let Bmin := if q1 == 5 then 140 else if q1 == 7 then 20 else 28
        if q1 < 5 || B ≥ Bmin || q1 ≥ Bp1 then true
        else
          primesLt154.all fun q2 =>
            if q2 ≤ q1 || q2 ≥ Bp1 || Bp1 > 4 * q1 * q2 then true
            else
              primesLt154.all fun p =>
                if p ≤ q2 || p ≥ Bp1 then true
                else
                  decide ((q1, q2, p, B) ∈ smallBExcs) || hasPSafeInRange q1 q2 p B

private def isStrippedD (q1 q2 p B d : Nat) : Bool :=
  d % 2 == 1 && d % q1 != 0 && d % q2 != 0 && d % p != 0 &&
  ((List.range (B - 1)).map (· + 2)).all fun s =>
    if s % q1 != 0 && s % q2 != 0 && s % p != 0 then d % s != 0 else true

private def checkSmallBExcs : Bool :=
  smallBExcs.all fun (q1, q2, p, B) =>
    let u := q1 * q2 * p
    let lo := (B + 4) / 4
    let dMax := (u - 1) / (B + 1)
    ((List.range dMax).map (· + 1)).all fun d =>
      if !isStrippedD q1 q2 p B d then true
      else
        ((List.range (B + 1 - lo)).map (· + lo)).any fun w =>
          w % q1 != 0 && w % q2 != 0 && w % p != 0 &&
          ((List.range B).map (· + 1)).any fun k =>
            k % q1 != 0 && k % q2 != 0 && k % p != 0 &&
            k * d < u && (k * d) % w == u % w

set_option maxHeartbeats 1600000 in
private theorem checkSmallB_q1_3_ok : checkSmallB_q1_3 = true := by decide

set_option maxHeartbeats 1600000 in
private theorem checkSmallB_q1_ge5_ok : checkSmallB_q1_ge5 = true := by decide

set_option maxHeartbeats 800000 in
private theorem checkSmallBExcs_ok : checkSmallBExcs = true := by decide

private theorem dvd_sub_of_mod_eq_t3 {u a w : Nat} (hw : 1 ≤ w) (hlt : a < u) (hmod : a % w = u % w) :
    w ∣ (u - a) := by
  have h1 := Nat.div_add_mod u w
  have h2 := Nat.div_add_mod a w
  have hq : a / w ≤ u / w := by
    by_cases hgt : u / w < a / w
    · have := Nat.mul_le_mul_left w hgt; rw [Nat.mul_succ] at this; omega
    · omega
  refine ⟨u / w - a / w, ?_⟩
  rw [Nat.mul_sub_left_distrib]; omega

private theorem coprime_d_w_of_stripped_t3 {q1 q2 p B d w : Nat}
    (_hq1 : IsPrime q1) (_hq2 : IsPrime q2) (_hp : IsPrime p)
    (hstrip : ∀ s, 2 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → ¬ (s ∣ d))
    (hw1 : 1 ≤ w) (hwB : w ≤ B) (hw_cop : Nat.gcd w (q1 * q2 * p) = 1) :
    Nat.gcd d w = 1 := by
  by_cases h1 : Nat.gcd d w = 1
  · exact h1
  · exfalso
    have hg_pos : 1 ≤ Nat.gcd d w := Nat.pos_of_ne_zero fun h0 => by
      have := Nat.gcd_eq_zero_iff.mp h0; omega
    have hg2 : 2 ≤ Nat.gcd d w := by omega
    have hg_dvd_w : Nat.gcd d w ∣ w := Nat.gcd_dvd_right d w
    have hg_le_B : Nat.gcd d w ≤ B := Nat.le_trans (Nat.le_of_dvd (by omega) hg_dvd_w) hwB
    have hg_cop : Nat.gcd (Nat.gcd d w) (q1 * q2 * p) = 1 := by
      have hdvd : Nat.gcd (Nat.gcd d w) (q1 * q2 * p) ∣ Nat.gcd w (q1 * q2 * p) :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hg_dvd_w) (Nat.gcd_dvd_right _ _)
      rw [hw_cop] at hdvd
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_ne_zero fun h0 => by
        have := Nat.gcd_eq_zero_iff.mp h0; omega)
    exact hstrip (Nat.gcd d w) hg2 hg_le_B hg_cop (Nat.gcd_dvd_left d w)

private theorem solve_caseB_smallB_t3 {q1 q2 p B a d g0 c1 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hu3 : 3 ≤ q1 * q2 * p)
    (hB12 : 12 ≤ B) (hBp : IsPrime (B + 1)) (hp_lt_Bp1 : p < B + 1) (hBp1_le : B + 1 ≤ 4 * q1 * q2)
    (hB_small : B < (if q1 = 3 then 154 else if q1 = 5 then 140 else if q1 = 7 then 20 else 28))
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hd_cop : Nat.gcd d (q1 * q2 * p) = 1)
    (hstrip : ∀ s, 2 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → ¬ (s ∣ d))
    (hBd_lt : (B + 1) * d < q1 * q2 * p) :
    ∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p) := by
  have hBpo := odd_of_prime_ge3_t3 hBp (by omega)
  have hB_lt153 : B + 1 < 154 := by
    by_cases h3 : q1 = 3
    · subst h3; simp at hB_small; omega
    · by_cases h5 : q1 = 5
      · subst h5; simp at hB_small; omega
      · by_cases h7 : q1 = 7
        · subst h7; simp at hB_small; omega
        · simp [h3, h5, h7] at hB_small; omega
  have hBp1_mem : B + 1 ∈ primesLt154 := isPrime_mem_primesLt154 (by omega) hB_lt153 hBp
  have hq1_mem : q1 ∈ primesLt154 := isPrime_mem_primesLt154 hq1_3 (by omega) hq1
  have hq2_mem : q2 ∈ primesLt154 := isPrime_mem_primesLt154 (by omega) (by omega) hq2
  have hp_mem : p ∈ primesLt154 := isPrime_mem_primesLt154 (by omega) (by omega) hp
  have hor : (q1, q2, p, B) ∈ smallBExcs ∨ hasPSafeInRange q1 q2 p B = true := by
    by_cases h3 : q1 = 3
    · subst h3
      have hq2_11 : 11 ≤ q2 := by
        have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
        have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
        omega
      have hc1 := List.all_eq_true.mp checkSmallB_q1_3_ok (B + 1) hBp1_mem
      rw [ite_eq_right (fun h => absurd h (by omega))] at hc1
      have hc2 := List.all_eq_true.mp hc1 q2 hq2_mem
      rw [ite_eq_right (fun h => absurd h (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))] at hc2
      have hc3 := List.all_eq_true.mp hc2 p hp_mem
      rw [ite_eq_right (fun h => absurd h (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))] at hc3
      have hc4 : (decide ((3, q2, p, B) ∈ smallBExcs) || hasPSafeInRange 3 q2 p B) = true := by
        simpa [show B + 1 - 1 = B by omega] using hc3
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc4
      exact hc4
    · have hq1_5 : 5 ≤ q1 := by have := odd_of_prime_ge3_t3 hq1 hq1_3; omega
      have hBp1_140 : B + 1 ≤ 140 := by
        by_cases h5 : q1 = 5
        · subst h5; simp at hB_small; omega
        · by_cases h7 : q1 = 7
          · subst h7; simp at hB_small; omega
          · simp [h3, h5, h7] at hB_small; omega
      have hc1 := List.all_eq_true.mp checkSmallB_q1_ge5_ok (B + 1) hBp1_mem
      rw [ite_eq_right (fun h => absurd h (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))] at hc1
      have hc2 := List.all_eq_true.mp hc1 q1 hq1_mem
      have hBmin_cond : ¬ ((q1 < 5 || B + 1 - 1 ≥ (if q1 == 5 then 140 else if q1 == 7 then 20 else 28) || q1 ≥ B + 1) = true) := by
        by_cases h5 : q1 = 5
        · subst h5; simp at hB_small ⊢; omega
        · by_cases h7 : q1 = 7
          · subst h7; simp at hB_small ⊢; omega
          · simp [h3, h5, h7] at hB_small ⊢; omega
      rw [ite_eq_right (fun h => absurd h hBmin_cond)] at hc2
      have hc3 := List.all_eq_true.mp hc2 q2 hq2_mem
      rw [ite_eq_right (fun h => absurd h (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))] at hc3
      have hc4 := List.all_eq_true.mp hc3 p hp_mem
      rw [ite_eq_right (fun h => absurd h (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))] at hc4
      have hc5 : (decide ((q1, q2, p, B) ∈ smallBExcs) || hasPSafeInRange q1 q2 p B) = true := by
        simpa [show B + 1 - 1 = B by omega] using hc4
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc5
      exact hc5
  rcases hor with hexc | hpsafe
  · have hchk := List.all_eq_true.mp checkSmallBExcs_ok (q1, q2, p, B) hexc
    dsimp only at hchk
    have hd_le_max : d ≤ (q1 * q2 * p - 1) / (B + 1) := by
      have : d * (B + 1) ≤ q1 * q2 * p - 1 := by rw [Nat.mul_comm]; omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    have hd_mem : d ∈ (List.range ((q1 * q2 * p - 1) / (B + 1))).map (· + 1) := by
      rw [List.mem_map]; exact ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
    have hd_ok := List.all_eq_true.mp hchk d hd_mem
    have hstr_true : isStrippedD q1 q2 p B d = true := by
      unfold isStrippedD
      have hdc := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mp hd_cop
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
      refine ⟨⟨⟨⟨hd_odd, hdc.1⟩, hdc.2.1⟩, hdc.2.2⟩, ?_⟩
      rw [List.all_eq_true]
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      split
      · rename_i hsc
        simp only [bne_iff_ne, ne_eq] at hsc ⊢
        intro hmod0
        have hcop_s : Nat.gcd (i + 2) (q1 * q2 * p) = 1 :=
          (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hsc.1.1, hsc.1.2, hsc.2⟩
        exact hstrip (i + 2) (by omega) (by omega) hcop_s (Nat.dvd_of_mod_eq_zero hmod0)
      · rfl
    simp only [hstr_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd_ok
    rw [List.any_eq_true] at hd_ok
    rcases hd_ok with ⟨w, hw_mem, hw_ok⟩
    rw [List.mem_map] at hw_mem
    rcases hw_mem with ⟨iw, hiw, rfl⟩
    rw [List.mem_range] at hiw
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw_ok
    rcases hw_ok with ⟨⟨⟨hw1, hw2'⟩, hwp⟩, hk_ex⟩
    rw [List.any_eq_true] at hk_ex
    rcases hk_ex with ⟨k, hk_mem, hk_ok⟩
    rw [List.mem_map] at hk_mem
    rcases hk_mem with ⟨ik, hik, rfl⟩
    rw [List.mem_range] at hik
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at hk_ok
    rcases hk_ok with ⟨⟨⟨⟨hk1, hk2'⟩, hkp⟩, hkd_lt⟩, hmod_eq⟩
    have hw_cop : Nat.gcd (iw + (B + 4) / 4) (q1 * q2 * p) = 1 :=
      (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hw1, hw2', hwp⟩
    have hk_cop : Nat.gcd (ik + 1) (q1 * q2 * p) = 1 :=
      (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hk1, hk2', hkp⟩
    have hst_w : IsStabilizer (q1 * q2 * p) (iw + (B + 4) / 4) := hstab _ (by omega) (by omega) hw_cop
    have hst_k : IsStabilizer (q1 * q2 * p) (ik + 1) := hstab _ (by omega) (by omega) hk_cop
    have hdvd : (iw + (B + 4) / 4) ∣ (q1 * q2 * p - (ik + 1) * d) :=
      dvd_sub_of_mod_eq_t3 (by omega) hkd_lt hmod_eq
    have hbound : 1 * (B + 1) * ((q1 * q2 * p - (ik + 1) * d) / (iw + (B + 4) / 4)) ≤ 4 * (q1 * q2 * p) := by
      rw [Nat.one_mul]
      have hy_le : (iw + (B + 4) / 4) * ((q1 * q2 * p - (ik + 1) * d) / (iw + (B + 4) / 4)) ≤ q1 * q2 * p := by
        have := Nat.mul_div_le (q1 * q2 * p - (ik + 1) * d) (iw + (B + 4) / 4); omega
      have hmul : (iw + (B + 4) / 4) * ((B + 1) * ((q1 * q2 * p - (ik + 1) * d) / (iw + (B + 4) / 4))) ≤
          (iw + (B + 4) / 4) * (4 * (q1 * q2 * p)) := by
        calc (iw + (B + 4) / 4) * ((B + 1) * ((q1 * q2 * p - (ik + 1) * d) / (iw + (B + 4) / 4)))
            = (B + 1) * ((iw + (B + 4) / 4) * ((q1 * q2 * p - (ik + 1) * d) / (iw + (B + 4) / 4))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (iw + (B + 4) / 4) (B + 1), Nat.mul_assoc]
          _ ≤ (4 * (iw + (B + 4) / 4)) * (q1 * q2 * p) := Nat.mul_le_mul (by omega) hy_le
          _ = (iw + (B + 4) / 4) * (4 * (q1 * q2 * p)) := by rw [Nat.mul_comm 4, Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    rcases neg_pos_win_t3 hu3 hd1 (by omega) hst_g0 hst_k hst_w hx hkd_lt hdvd hbound with ⟨g, hsg, hgb⟩
    rw [Nat.one_mul] at hgb
    exact ⟨g, hsg, hgb⟩
  · unfold hasPSafeInRange at hpsafe
    rw [List.any_eq_true] at hpsafe
    rcases hpsafe with ⟨w, hw_mem, hsafe⟩
    rw [List.mem_map] at hw_mem
    rcases hw_mem with ⟨iw, hiw, rfl⟩
    rw [List.mem_range] at hiw
    have hw_cop : Nat.gcd (iw + (B + 4) / 4) (q1 * q2 * p) = 1 := by
      unfold isPSafe at hsafe
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hsafe
      exact (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hsafe.1.1.1, hsafe.1.1.2, hsafe.1.2⟩
    have hcop_dw := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega) hw_cop
    rcases p_safe_w_win_t3 (num := 4) (den := 1) hq1 hq1_3 hq2 h12 hp hu3 hstab hst_g0 hx
        (by omega) (by omega) (by omega) hBd_lt hcop_dw (by omega) hsafe with ⟨g, hsg, hgb⟩
    rw [Nat.one_mul] at hgb
    exact ⟨g, hsg, hgb⟩

/-! ### Case B Zone 1 (`B ≥ B_min(q1)`, `2 * (B + 1) * d < u`) -/

private def checkZone1Small : Bool :=
  primesLt270.all fun Bp1 =>
    if Bp1 < 21 then true
    else
      let B := Bp1 - 1
      let lo := (B + 4) / 4
      let hi7 := (2 * Bp1) / 7
      let odds := ((List.range (hi7 + 1 - lo)).map (· + lo)).filter (fun w => w % 2 == 1)
      primesLt270.all fun q1 =>
        let Bmin := if q1 == 3 then 156 else if q1 == 5 then 140 else if q1 == 7 then 20 else 28
        if B < Bmin || q1 ≥ Bp1 then true
        else
          primesLt270.all fun q2 =>
            if q2 ≤ q1 || q2 ≥ Bp1 || (q1 == 3 && (q2 == 5 || q2 == 7)) || Bp1 > 4 * q1 * q2 then true
            else
              let rem := odds.filter (fun w => w % q1 != 0 && w % q2 != 0)
              if rem.length ≥ 2 then true
              else
                primesLt270.all fun p =>
                  if p ≤ q2 || p ≥ Bp1 then true
                  else
                    rem.any (fun w => w % p != 0) || hasPSafeInRange q1 q2 p B

set_option maxHeartbeats 1600000 in
private theorem checkZone1Small_ok : checkZone1Small = true := by decide

private theorem exists_coprime_p_of_two_distinct_t3 {p : Nat} (_hp : IsPrime p)
    {xs : List Nat} (hnd : xs.Nodup) (hlen : 2 ≤ xs.length)
    (hdiam : ∀ a ∈ xs, ∀ b ∈ xs, a < b → b - a < p) :
    ∃ w ∈ xs, w % p ≠ 0 := by
  match xs with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: rest =>
    have hab : a ≠ b := by
      rw [List.nodup_cons] at hnd
      intro h; subst h; exact hnd.1 (List.mem_cons_self)
    by_cases ha : a % p = 0
    · refine ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self), fun hb => ?_⟩
      by_cases hlt : a < b
      · apply not_both_mod_zero_of_not_dvd hlt _ ha hb
        intro hd; have := Nat.le_of_dvd (by omega) hd
        have := hdiam a (List.mem_cons_self) b (List.mem_cons_of_mem _ (List.mem_cons_self)) hlt; omega
      · apply not_both_mod_zero_of_not_dvd (by omega : b < a) _ hb ha
        intro hd; have := Nat.le_of_dvd (by omega) hd
        have := hdiam b (List.mem_cons_of_mem _ (List.mem_cons_self)) a (List.mem_cons_self) (by omega); omega
    · exact ⟨a, List.mem_cons_self, ha⟩

private theorem nodup_map_add_range_t3 (n lo : Nat) : ((List.range n).map (· + lo)).Nodup := by
  have hinj : ∀ a b, a + lo = b + lo → a = b := fun a b h => by omega
  have hnd : ∀ (l : List Nat), l.Nodup → (l.map (· + lo)).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x t ih =>
      intro h
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih h.2⟩
      rw [List.mem_map] at hm
      rcases hm with ⟨y, hy, heq⟩
      exact h.1 (hinj y x heq ▸ hy)
  exact hnd (List.range n) List.nodup_range

private theorem nodup_filter_t3 {α : Type} {p : α → Bool} {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
    · exact ih h.2

private theorem solve_caseB_zone1_t3 {q1 q2 p B a d g0 c1 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hBp : IsPrime (B + 1)) (hp_lt_Bp1 : p < B + 1) (hBp1_le : B + 1 ≤ 4 * q1 * q2)
    (hB_ge_min : (if q1 = 3 then 156 else if q1 = 5 then 140 else if q1 = 7 then 20 else 28) ≤ B)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (_hd1 : 1 ≤ d) (hstrip : ∀ s, 2 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → ¬ (s ∣ d))
    (h2Bd_lt : 2 * (B + 1) * d < q1 * q2 * p) :
    ∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p) := by
  have hB20 : 20 ≤ B := by
    by_cases h3 : q1 = 3
    · subst h3; simp at hB_ge_min; omega
    · by_cases h5 : q1 = 5
      · subst h5; simp at hB_ge_min; omega
      · by_cases h7 : q1 = 7
        · subst h7; simp at hB_ge_min; omega
        · simp [h3, h5, h7] at hB_ge_min; omega
  have hwin_odd : ∀ w, (B + 4) / 4 ≤ w → 7 * w ≤ 2 * (B + 1) → w % 2 = 1 →
      w % q1 ≠ 0 → w % q2 ≠ 0 → w % p ≠ 0 →
      ∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p) := by
    intro w hlo hhi hodd h1 h2 h3
    have hw_cop : Nat.gcd w (q1 * q2 * p) = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨h1, h2, h3⟩
    have hcop_dw := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega) hw_cop
    have h7wd : 7 * w * d ≤ q1 * q2 * p := by
      have : 7 * w * d ≤ 2 * (B + 1) * d := Nat.mul_le_mul_right d hhi
      omega
    rcases odd_w_five_stabs_win_t3 (num := 4) (den := 1) hq1 hq1_3 hq2 h12 hp h23 hne35 hne37
        hu_odd hu3 hstab hst_g0 hx (by omega) (by omega) hodd h1 h2 h3 hhi h7wd hcop_dw (by omega)
      with ⟨g, hsg, hgb⟩
    rw [Nat.one_mul] at hgb
    exact ⟨g, hsg, hgb⟩
  by_cases hB269 : 269 ≤ B
  · let a := if ((B + 4) / 4) % 2 = 1 then (B + 4) / 4 else (B + 4) / 4 + 1
    have ha_odd : a % 2 = 1 := by dsimp only [a]; split <;> omega
    have ha_lo : (B + 4) / 4 ≤ a := by dsimp only [a]; split <;> omega
    have ha_hi : 7 * (a + 8) ≤ 2 * (B + 1) := by dsimp only [a]; split <;> omega
    rcases pick_coprime_five_odds_t3 (a := a) hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 with ⟨j, hj5, h1, h2, h3⟩
    exact hwin_odd (a + 2 * j) (by omega) (by omega) (by omega) h1 h2 h3
  · have hBp1_mem : B + 1 ∈ primesLt270 := isPrime_mem_primesLt270 (by omega) (by omega) hBp
    have hq1_mem : q1 ∈ primesLt270 := isPrime_mem_primesLt270 hq1_3 (by omega) hq1
    have hq2_mem : q2 ∈ primesLt270 := isPrime_mem_primesLt270 (by omega) (by omega) hq2
    have hp_mem : p ∈ primesLt270 := isPrime_mem_primesLt270 (by omega) (by omega) hp
    have hc1 := List.all_eq_true.mp checkZone1Small_ok (B + 1) hBp1_mem
    rw [ite_eq_right (fun h => absurd h (by omega))] at hc1
    have hc2 := List.all_eq_true.mp hc1 q1 hq1_mem
    have hBmin_cond : ¬ ((B + 1 - 1 < (if q1 == 3 then 156 else if q1 == 5 then 140 else if q1 == 7 then 20 else 28) || q1 ≥ B + 1) = true) := by
      by_cases h3 : q1 = 3
      · subst h3; simp at hB_ge_min ⊢; omega
      · by_cases h5 : q1 = 5
        · subst h5; simp at hB_ge_min ⊢; omega
        · by_cases h7 : q1 = 7
          · subst h7; simp at hB_ge_min ⊢; omega
          · simp [h3, h5, h7] at hB_ge_min ⊢; omega
    rw [ite_eq_right (fun h => absurd h hBmin_cond)] at hc2
    have hc3 := List.all_eq_true.mp hc2 q2 hq2_mem
    have hq2_cond : ¬ ((q2 ≤ q1 || q2 ≥ B + 1 || (q1 == 3 && (q2 == 5 || q2 == 7)) || B + 1 > 4 * q1 * q2) = true) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      intro h; rcases h with ((h | h) | ⟨h1, h2 | h2⟩) | h <;> first | omega | exact hne35 ⟨h1, h2⟩ | exact hne37 ⟨h1, h2⟩
    rw [ite_eq_right (fun h => absurd h hq2_cond)] at hc3
    have hc4 := hc3
    let lo := (B + 4) / 4
    let hi7 := (2 * (B + 1)) / 7
    let odds := ((List.range (hi7 + 1 - lo)).map (· + lo)).filter (fun w => w % 2 == 1)
    let rem := odds.filter (fun w => w % q1 != 0 && w % q2 != 0)
    have hmem_rem : ∀ w ∈ rem, lo ≤ w ∧ 7 * w ≤ 2 * (B + 1) ∧ w % 2 = 1 ∧ w % q1 ≠ 0 ∧ w % q2 ≠ 0 := by
      intro w hw
      rw [List.mem_filter] at hw
      rcases hw with ⟨hwo, hwq⟩
      rw [List.mem_filter] at hwo
      rcases hwo with ⟨hwm, hwodd⟩
      rw [List.mem_map] at hwm
      rcases hwm with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hwq hwodd
      exact ⟨by omega, by omega, hwodd, hwq.1, hwq.2⟩
    by_cases hlen2 : 2 ≤ rem.length
    · have hnd : rem.Nodup := nodup_filter_t3 (nodup_filter_t3 (nodup_map_add_range_t3 _ _))
      have hp11 : 11 ≤ p := by
        have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
        have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
        have hpo := odd_of_prime_ge3_t3 hp (by omega)
        have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
        omega
      have hdiam : ∀ a ∈ rem, ∀ b ∈ rem, a < b → b - a < p := by
        intro a ha b hb _
        have ha' := hmem_rem a ha; have hb' := hmem_rem b hb; omega
      rcases exists_coprime_p_of_two_distinct_t3 hp hnd hlen2 hdiam with ⟨w, hw_mem, hwp⟩
      rcases hmem_rem w hw_mem with ⟨hlo, hhi, hodd, h1, h2⟩
      exact hwin_odd w hlo hhi hodd h1 h2 hwp
    · have hBsub : B + 1 - 1 = B := by omega
      rw [hBsub] at hc4
      change (if rem.length ≥ 2 then true else primesLt270.all fun p =>
        if p ≤ q2 || p ≥ B + 1 then true else rem.any (fun w => w % p != 0) || hasPSafeInRange q1 q2 p B) = true at hc4
      rw [ite_eq_right (fun h => absurd h (by omega))] at hc4
      have hc5 := List.all_eq_true.mp hc4 p hp_mem
      rw [ite_eq_right (fun h => absurd h (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))] at hc5
      have hc6 : (rem.any (fun w => w % p != 0) || hasPSafeInRange q1 q2 p B) = true := hc5
      simp only [Bool.or_eq_true] at hc6
      rcases hc6 with hrem_p | hpsafe
      · rw [List.any_eq_true] at hrem_p
        rcases hrem_p with ⟨w, hw_mem, hwp⟩
        simp only [bne_iff_ne, ne_eq] at hwp
        rcases hmem_rem w hw_mem with ⟨hlo, hhi, hodd, h1, h2⟩
        exact hwin_odd w hlo hhi hodd h1 h2 hwp
      · unfold hasPSafeInRange at hpsafe
        rw [List.any_eq_true] at hpsafe
        rcases hpsafe with ⟨w, hw_mem, hsafe⟩
        rw [List.mem_map] at hw_mem
        rcases hw_mem with ⟨iw, hiw, rfl⟩
        rw [List.mem_range] at hiw
        have hw_cop : Nat.gcd (iw + (B + 4) / 4) (q1 * q2 * p) = 1 := by
          unfold isPSafe at hsafe
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hsafe
          exact (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hsafe.1.1.1, hsafe.1.1.2, hsafe.1.2⟩
        have hcop_dw := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega) hw_cop
        have hBd_lt : (B + 1) * d < q1 * q2 * p := by
          have : 2 * ((B + 1) * d) = 2 * (B + 1) * d := (Nat.mul_assoc 2 (B + 1) d).symm
          omega
        rcases p_safe_w_win_t3 (num := 4) (den := 1) hq1 hq1_3 hq2 h12 hp hu3 hstab hst_g0 hx
            (by omega) (by omega) (by omega) (by omega) hcop_dw (by omega) hsafe with ⟨g, hsg, hgb⟩
        rw [Nat.one_mul] at hgb
        exact ⟨g, hsg, hgb⟩

/-! ### Case B Half 3b-II (`3 * (B + 1) * d < 2 * u ≤ 4 * (B + 1) * d`) & Half 3b-I (`2 * u ≤ 3 * (B + 1) * d`) -/

/-- Existence of `Z < L` with `(r2 + 2 * Z * d) % L = 0` when `Nat.gcd (2 * d) L = 1`. -/
private theorem exists_Z_mod_eq_t3 {r2 d L : Nat} (hL : 2 ≤ L) (hcop : Nat.gcd (2 * d) L = 1) :
    ∃ Z, Z < L ∧ (r2 + 2 * Z * d) % L = 0 := by
  have hcop_d : Nat.gcd (2 * d) L = 1 := hcop
  -- Use mod_inv_coprime_t3 via exists_k0_mod_eq_t3 style: find inv of (2*d) mod L
  have hinv_ex : ∃ inv, 1 ≤ inv ∧ inv < L ∧ (inv * (2 * d)) % L = 1 := by
    have hinj : ∀ a b, a < L → b < L → (a * (2 * d)) % L = (b * (2 * d)) % L → a = b := by
      intro a b ha hb heq
      have hcop' : Nat.Coprime L (2 * d) := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop_d
      by_cases hlt : a < b
      · exfalso
        have hd : L ∣ (b - a) * (2 * d) := by
          have h1 := Nat.div_add_mod (b * (2 * d)) L
          have h2 := Nat.div_add_mod (a * (2 * d)) L
          have hmul : a * (2 * d) ≤ b * (2 * d) := Nat.mul_le_mul_right _ (by omega)
          have hq : (a * (2 * d)) / L ≤ (b * (2 * d)) / L := by
            by_cases hgt : (b * (2 * d)) / L < (a * (2 * d)) / L
            · have := Nat.mul_le_mul_left L hgt; rw [Nat.mul_succ] at this; omega
            · omega
          refine ⟨(b * (2 * d)) / L - (a * (2 * d)) / L, ?_⟩
          rw [Nat.sub_mul, Nat.mul_sub_left_distrib]; omega
        have := Nat.le_of_dvd (by omega) (Nat.Coprime.dvd_of_dvd_mul_right hcop' hd); omega
      · by_cases hgt : b < a
        · exfalso
          have hd : L ∣ (a - b) * (2 * d) := by
            have h1 := Nat.div_add_mod (a * (2 * d)) L
            have h2 := Nat.div_add_mod (b * (2 * d)) L
            have hmul : b * (2 * d) ≤ a * (2 * d) := Nat.mul_le_mul_right _ (by omega)
            have hq : (b * (2 * d)) / L ≤ (a * (2 * d)) / L := by
              by_cases hgt' : (a * (2 * d)) / L < (b * (2 * d)) / L
              · have := Nat.mul_le_mul_left L hgt'; rw [Nat.mul_succ] at this; omega
              · omega
            refine ⟨(a * (2 * d)) / L - (b * (2 * d)) / L, ?_⟩
            rw [Nat.sub_mul, Nat.mul_sub_left_distrib]; omega
          have := Nat.le_of_dvd (by omega) (Nat.Coprime.dvd_of_dvd_mul_right hcop' hd); omega
        · omega
    let xs := (List.range L).map (fun i => (i * (2 * d)) % L)
    have hnd : xs.Nodup := by
      have hrec : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < L) → (l.map (fun i => (i * (2 * d)) % L)).Nodup := by
        intro l
        induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons x t ih =>
          intro h hlt
          rw [List.nodup_cons] at h
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih h.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))⟩
          rw [List.mem_map] at hm
          rcases hm with ⟨y, hy, heq⟩
          have := hinj y x (hlt y (List.mem_cons_of_mem _ hy)) (hlt x (List.mem_cons_self)) heq
          exact h.1 (this ▸ hy)
      exact hrec (List.range L) List.nodup_range (fun x hx => List.mem_range.mp hx)
    have hsub : ∀ v ∈ xs, v ∈ List.range L := by
      intro v hv; rw [List.mem_map] at hv; rcases hv with ⟨i, _, rfl⟩
      exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
    have h1_mem : 1 ∈ xs := by
      apply Classical.byContradiction
      intro hnot
      have hsub' : ∀ v ∈ xs, v ∈ (List.range L).erase 1 := fun v hv =>
        (List.mem_erase_of_ne (fun heq => by subst heq; exact hnot hv)).mpr (hsub v hv)
      have hlen_le : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
        intro A
        induction A with
        | nil => intro _ _ _; simp
        | cons x t ih =>
          intro B hA hAB
          rw [List.nodup_cons] at hA
          have hxB : x ∈ B := hAB x (List.mem_cons_self)
          have hsub_t : ∀ y ∈ t, y ∈ B.erase x := fun y hy =>
            (List.mem_erase_of_ne (fun heq => hA.1 (by rw [← heq]; exact hy))).mpr (hAB y (List.mem_cons_of_mem _ hy))
          have hih := ih (B.erase x) hA.2 hsub_t
          have her := List.length_erase_of_mem hxB
          have hpos : 0 < B.length := List.length_pos_of_mem hxB
          simp only [List.length_cons]; omega
      have hle := hlen_le xs ((List.range L).erase 1) hnd hsub'
      have her := List.length_erase_of_mem (List.mem_range.mpr (by omega : 1 < L))
      have hxs : xs.length = L := by simp [xs]
      have hrg : (List.range L).length = L := List.length_range
      omega
    rw [List.mem_map] at h1_mem
    rcases h1_mem with ⟨i, hi, heq⟩
    rw [List.mem_range] at hi
    have hi1 : 1 ≤ i := by
      by_cases h0 : i = 0
      · rw [h0, Nat.zero_mul, Nat.zero_mod] at heq; omega
      · omega
    exact ⟨i, hi1, hi, heq⟩
  rcases hinv_ex with ⟨inv, _, _, hinv⟩
  let r' := (L - r2 % L) % L
  let Z := (r' * inv) % L
  refine ⟨Z, Nat.mod_lt _ (by omega), ?_⟩
  have h1 : (2 * Z * d) % L = r' % L := by
    have heq : 2 * Z * d = Z * (2 * d) := by rw [Nat.mul_comm 2 Z, Nat.mul_assoc]
    rw [heq]
    change (((r' * inv) % L) * (2 * d)) % L = r' % L
    rw [mod_mul_eq, Nat.mul_assoc, ← mul_mod_eq, hinv, Nat.mul_one]
  rw [Nat.add_mod, h1]
  have hr2_lt : r2 % L < L := Nat.mod_lt _ (by omega)
  by_cases h0 : r2 % L = 0
  · simp [r', h0]
  · have hr' : r' = L - r2 % L := Nat.mod_eq_of_lt (by omega)
    have hr'm : r' % L = L - r2 % L := by rw [hr']; exact Nat.mod_eq_of_lt (by omega)
    rw [hr'm, Nat.add_sub_cancel' (by omega), Nat.mod_self]

/-- Helper for 3b-II & 3b-I positive win: `k = 2 * (m0 - off)`, `w = t`. -/
private theorem caseB_3b_pos_win_t3 {q1 q2 p B a d g0 c1 t off : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hd1 : 1 ≤ d) (ht1 : 1 ≤ t) (htB : t ≤ B)
    (ht_cop : Nat.gcd t (q1 * q2 * p) = 1)
    (hoff_lt : off < (q1 * q2 * p) / (2 * d))
    (hm_le_B : (q1 * q2 * p) / (2 * d) - off ≤ B)
    (hm1 : ((q1 * q2 * p) / (2 * d) - off) % q1 ≠ 0)
    (hm2 : ((q1 * q2 * p) / (2 * d) - off) % q2 ≠ 0)
    (hmp : ((q1 * q2 * p) / (2 * d) - off) % p ≠ 0)
    (hdvd_r : ((q1 * q2 * p) % (2 * d) + 2 * off * d) % t = 0)
    (hbd : (B + 1) * (2 * (off + 1) * d) ≤ 4 * t * (q1 * q2 * p)) :
    ∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p) := by
  let u := q1 * q2 * p
  let m0 := u / (2 * d)
  let r2 := u % (2 * d)
  have hdm : 2 * d * m0 + r2 = u := Nat.div_add_mod u (2 * d)
  have hr2_lt : r2 < 2 * d := Nat.mod_lt u (by omega)
  have hr2_pos : 1 ≤ r2 := by
    by_cases h0 : r2 = 0
    · exfalso
      have hev : u % 2 = 0 := by
        have h1 : u = 2 * (d * m0) := by rw [← hdm, h0, Nat.add_zero, Nat.mul_assoc]
        rw [h1]; exact Nat.mul_mod_right 2 (d * m0)
      change (q1 * q2 * p) % 2 = 0 at hev; omega
    · omega
  let m := m0 - off
  have hm_pos : 1 ≤ m := by dsimp only [m, m0, u]; omega
  have hm_cop : Nat.gcd m u = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hm1, hm2, hmp⟩
  have hst_m : IsStabilizer u m := hstab m hm_pos hm_le_B hm_cop
  have hst2 : IsStabilizer u 2 := isStabilizer_two hu3 hu_odd
  have hkd_lt : (2 * m) * d < u := by
    have h1 : (2 * m) * d = 2 * d * m := by rw [Nat.mul_assoc, Nat.mul_comm m d, ← Nat.mul_assoc]
    have h2 : 2 * d * m ≤ 2 * d * m0 := Nat.mul_le_mul_left (2 * d) (by omega)
    omega
  have h2m_lt_u : 2 * m < u := by
    have h1 : (2 * m) * 1 ≤ (2 * m) * d := Nat.mul_le_mul_left (2 * m) hd1
    rw [Nat.mul_one] at h1; exact Nat.lt_of_le_of_lt h1 hkd_lt
  have hst_k : IsStabilizer u (2 * m) := isStabilizer_mul_lt_t3 (by omega) hst2 hst_m h2m_lt_u
  have hst_t : IsStabilizer u t := hstab t ht1 htB ht_cop
  have hsub_eq : u - (2 * m) * d = r2 + 2 * off * d := by
    have h1 : (2 * m) * d + 2 * off * d = 2 * d * m0 := by
      have ha : (2 * m) * d = 2 * d * m := by rw [Nat.mul_assoc, Nat.mul_comm m d, ← Nat.mul_assoc]
      have hb : 2 * off * d = 2 * d * off := by rw [Nat.mul_assoc, Nat.mul_comm off d, ← Nat.mul_assoc]
      rw [ha, hb, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega
  have hdvd_t : t ∣ (u - (2 * m) * d) := by rw [hsub_eq]; exact Nat.dvd_of_mod_eq_zero hdvd_r
  have hbound : 1 * (B + 1) * ((u - (2 * m) * d) / t) ≤ 4 * u := by
    rw [Nat.one_mul]
    have hle1 : u - (2 * m) * d ≤ 2 * (off + 1) * d := by
      rw [hsub_eq, Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
    have hmul : t * ((B + 1) * ((u - (2 * m) * d) / t)) ≤ t * (4 * u) := by
      have h1 : t * ((u - (2 * m) * d) / t) = u - (2 * m) * d := Nat.mul_div_cancel' hdvd_t
      calc t * ((B + 1) * ((u - (2 * m) * d) / t))
          = (B + 1) * (t * ((u - (2 * m) * d) / t)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm t (B + 1), Nat.mul_assoc]
        _ = (B + 1) * (u - (2 * m) * d) := by rw [h1]
        _ ≤ (B + 1) * (2 * (off + 1) * d) := Nat.mul_le_mul_left (B + 1) hle1
        _ ≤ 4 * t * u := hbd
        _ = t * (4 * u) := by rw [Nat.mul_comm 4 t, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hmul ht1
  rcases neg_pos_win_t3 hu3 hd1 ht1 hst_g0 hst_k hst_t hx hkd_lt hdvd_t hbound with ⟨g, hsg, hgb⟩
  rw [Nat.one_mul] at hgb
  exact ⟨g, hsg, hgb⟩

/-- Helper for 3b-I negative descent: `k = 2 * (m0 + s)`, `w = t`, `2 * s ≤ t`. -/
private theorem caseB_3b_neg_desc_t3 {q1 q2 p B a d g0 c1 t s : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hstab : ∀ s', 1 ≤ s' → s' ≤ B → Nat.gcd s' (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s')
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hd1 : 1 ≤ d) (ht1 : 1 ≤ t) (htB : t ≤ B)
    (ht_cop : Nat.gcd t (q1 * q2 * p) = 1)
    (hs1 : 1 ≤ s) (h2s_le_t : 2 * s ≤ t)
    (hm_le_B : (q1 * q2 * p) / (2 * d) + s ≤ B)
    (h2B_lt_u : 2 * B < q1 * q2 * p)
    (hm1 : ((q1 * q2 * p) / (2 * d) + s) % q1 ≠ 0)
    (hm2 : ((q1 * q2 * p) / (2 * d) + s) % q2 ≠ 0)
    (hmp : ((q1 * q2 * p) / (2 * d) + s) % p ≠ 0)
    (hdvd_r : t ∣ (2 * s * d - (q1 * q2 * p) % (2 * d))) :
    ∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧
      (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p) := by
  let u := q1 * q2 * p
  let m0 := u / (2 * d)
  let r2 := u % (2 * d)
  have hdm : 2 * d * m0 + r2 = u := Nat.div_add_mod u (2 * d)
  have hr2_lt : r2 < 2 * d := Nat.mod_lt u (by omega)
  have hr2_pos : 1 ≤ r2 := by
    by_cases h0 : r2 = 0
    · exfalso
      have hev : u % 2 = 0 := by
        have h1 : u = 2 * (d * m0) := by rw [← hdm, h0, Nat.add_zero, Nat.mul_assoc]
        rw [h1]; exact Nat.mul_mod_right 2 (d * m0)
      change (q1 * q2 * p) % 2 = 0 at hev; omega
    · omega
  let m := m0 + s
  have hm_cop : Nat.gcd m u = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hm1, hm2, hmp⟩
  have hst_m : IsStabilizer u m := hstab m (Nat.le_trans hs1 (Nat.le_add_left s m0)) hm_le_B hm_cop
  have hst2 : IsStabilizer u 2 := isStabilizer_two hu3 hu_odd
  have hst_k : IsStabilizer u (2 * m) := isStabilizer_mul_lt_t3 (by dsimp only [u]; omega) hst2 hst_m (by dsimp only [m, m0, u]; omega)
  have hst_t : IsStabilizer u t := hstab t ht1 htB ht_cop
  have hkd_eq : (2 * m) * d = 2 * d * m0 + 2 * s * d := by
    have h1 : (2 * (m0 + s)) * d = 2 * d * (m0 + s) := by rw [Nat.mul_assoc, Nat.mul_comm (m0 + s) d, ← Nat.mul_assoc]
    have h2 : 2 * s * d = 2 * d * s := by rw [Nat.mul_assoc, Nat.mul_comm s d, ← Nat.mul_assoc]
    rw [h1, Nat.mul_add, h2]
  have h2sd_gt : r2 < 2 * s * d := by
    have : 2 * 1 * d ≤ 2 * s * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hs1)
    omega
  have hkd_gt : u < (2 * m) * d := by omega
  have hsub_eq : (2 * m) * d - u = 2 * s * d - r2 := by omega
  have hdvd_t : t ∣ ((2 * m) * d - u) := by rw [hsub_eq]; exact hdvd_r
  have hdesc : ((2 * m) * d - u) / t < d := by
    have hlt : (2 * m) * d - u < t * d := by
      rw [hsub_eq]
      have : (2 * s) * d ≤ t * d := Nat.mul_le_mul_right d h2s_le_t
      omega
    exact Nat.div_lt_of_lt_mul hlt
  exact neg_desc_step_t3 hu3 hd1 ht1 hst_g0 hst_k hst_t hx hkd_gt hdvd_t hdesc

private def make3bIISet (T : List Nat) (Z : Nat) : List Nat :=
  (List.range 24).filter fun off =>
    T.any fun t => off < 3 * t && off % t == Z % t

private def check3bII_q1_3 : Bool :=
  (List.range 35).all fun Z =>
    let S := make3bIISet [1, 5, 7] Z
    (List.range 3).all fun r1 =>
      hasSmoothTripleT3 11 (S.filter (fun off => (r1 + 300 - off) % 3 != 0))

private def check3bII_q1_5 : Bool :=
  (List.range 21).all fun Z =>
    let S := make3bIISet [1, 3, 7] Z
    (List.range 5).all fun r1 =>
      hasSmoothTripleT3 11 (S.filter (fun off => (r1 + 500 - off) % 5 != 0))

private def check3bII_q1_ge7 : Bool :=
  (List.range 15).all fun Z =>
    hasSmoothQuadT3 7 (make3bIISet [1, 3, 5] Z)

private theorem check3bII_q1_3_ok : check3bII_q1_3 = true := by decide
private theorem check3bII_q1_5_ok : check3bII_q1_5 = true := by decide
private theorem check3bII_q1_ge7_ok : check3bII_q1_ge7 = true := by decide

private theorem coprime_of_dvd_L_t3 {d u L : Nat}
    (hcop_2d : Nat.gcd (2 * d) L = 1) (_hd_cop : Nat.gcd d u = 1) :
    Nat.gcd (2 * d) L = 1 := hcop_2d

private theorem gcd_two_mul_of_odd_t3 {d L : Nat} (hL_odd : L % 2 = 1) (hcop : Nat.gcd d L = 1) :
    Nat.gcd (2 * d) L = 1 := by
  have h1 : Nat.Coprime 2 L := by
    rw [Nat.Coprime]
    have hle : Nat.gcd 2 L ≤ 2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left 2 L)
    have hpos : 1 ≤ Nat.gcd 2 L := Nat.pos_of_ne_zero fun h0 => by have := Nat.gcd_eq_zero_iff.mp h0; omega
    by_cases h2 : Nat.gcd 2 L = 2
    · exfalso; have hd := Nat.gcd_dvd_right 2 L; rw [h2] at hd; rcases hd with ⟨k, hk⟩; omega
    · omega
  exact Nat.Coprime.mul_left h1 hcop

private theorem solve_caseB_3bII_t3 {q1 q2 p B a d g0 c1 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hBp1_le : B + 1 ≤ 4 * q1 * q2)
    (hB_ge_min : (if q1 = 3 then 156 else if q1 = 5 then 140 else if q1 = 7 then 20 else 28) ≤ B)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hd1 : 1 ≤ d) (hstrip : ∀ s, 2 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → ¬ (s ∣ d))
    (h3Bd_lt : 3 * (B + 1) * d < 2 * (q1 * q2 * p))
    (h2u_le : 2 * (q1 * q2 * p) ≤ 4 * (B + 1) * d) :
    ∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p) := by
  have hdm : 2 * d * ((q1 * q2 * p) / (2 * d)) + (q1 * q2 * p) % (2 * d) = q1 * q2 * p :=
    Nat.div_add_mod (q1 * q2 * p) (2 * d)
  have hr2_lt : (q1 * q2 * p) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
  have hm0_le_B : (q1 * q2 * p) / (2 * d) ≤ B := by
    have : 2 * d * ((q1 * q2 * p) / (2 * d)) < 2 * d * (B + 1) := by
      have h1 : 2 * d * (B + 1) = 2 * (B + 1) * d := by rw [Nat.mul_assoc, Nat.mul_comm d (B + 1), ← Nat.mul_assoc]
      have h2 : 2 * (q1 * q2 * p) ≤ 2 * (2 * (B + 1) * d) := by
        rw [← Nat.mul_assoc 2 (2 * (B + 1)) d, ← Nat.mul_assoc 2 2 (B + 1)]; exact h2u_le
      have hpos : 1 ≤ (q1 * q2 * p) % (2 * d) := by
        by_cases h0 : (q1 * q2 * p) % (2 * d) = 0
        · exfalso
          have heq : q1 * q2 * p = 2 * (d * ((q1 * q2 * p) / (2 * d))) := by
            conv => lhs; rw [← hdm]
            rw [h0, Nat.add_zero, Nat.mul_assoc]
          have hev : (q1 * q2 * p) % 2 = 0 := by rw [heq]; exact Nat.mul_mod_right 2 _
          omega
        · omega
      omega
    have := Nat.lt_of_mul_lt_mul_left this; omega
  have h4m0_ge : 3 * (B + 1) ≤ 4 * ((q1 * q2 * p) / (2 * d)) + 3 := by
    have hu_lt : q1 * q2 * p < 2 * d * ((q1 * q2 * p) / (2 * d) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hmul : 3 * (B + 1) * d < 4 * ((q1 * q2 * p) / (2 * d) + 1) * d := by
      have heq : 4 * ((q1 * q2 * p) / (2 * d) + 1) * d = 2 * (2 * d * ((q1 * q2 * p) / (2 * d) + 1)) := by
        rw [Nat.mul_assoc, Nat.mul_comm ((q1 * q2 * p) / (2 * d) + 1) d, ← Nat.mul_assoc]
        rw [← Nat.mul_assoc 2 (2 * d), show 2 * (2 * d) = 4 * d by omega]
      omega
    have := Nat.lt_of_mul_lt_mul_right hmul; omega
  have hwin_off : ∀ T : List Nat, ∀ L Z off, (∀ t ∈ T, t ∣ L ∧ 1 ≤ t ∧ t ≤ B ∧ Nat.gcd t (q1 * q2 * p) = 1) →
      ((q1 * q2 * p) % (2 * d) + 2 * Z * d) % L = 0 →
      off ∈ make3bIISet T Z → off < (q1 * q2 * p) / (2 * d) →
      ((q1 * q2 * p) / (2 * d) - off) % q1 ≠ 0 →
      ((q1 * q2 * p) / (2 * d) - off) % q2 ≠ 0 →
      ((q1 * q2 * p) / (2 * d) - off) % p ≠ 0 →
      ∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p) := by
    intro T L Z off hT hZ hoff hoff_lt h1 h2 h3
    unfold make3bIISet at hoff
    rw [List.mem_filter] at hoff
    rw [List.any_eq_true] at hoff
    rcases hoff.2 with ⟨t, ht_mem, ht_ok⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht_ok
    rcases hT t ht_mem with ⟨htL, ht1, htB, ht_cop⟩
    have hdvd_t : ((q1 * q2 * p) % (2 * d) + 2 * off * d) % t = 0 := by
      have hZt : ((q1 * q2 * p) % (2 * d) + 2 * Z * d) % t = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans htL (Nat.dvd_of_mod_eq_zero hZ))
      have hmod1 : (2 * off * d) % t = (2 * Z * d) % t := by
        rw [Nat.mul_mod (2 * off) d, Nat.mul_mod 2 off, ht_ok.2, ← Nat.mul_mod 2 Z, ← Nat.mul_mod (2 * Z) d]
      rw [Nat.add_mod, hmod1, ← Nat.add_mod]; exact hZt
    have hbd : (B + 1) * (2 * (off + 1) * d) ≤ 4 * t * (q1 * q2 * p) := by
      have h1' : 2 * (off + 1) ≤ 6 * t := by omega
      have h2' : (B + 1) * (2 * (off + 1) * d) ≤ (B + 1) * (6 * t * d) :=
        Nat.mul_le_mul_left (B + 1) (Nat.mul_le_mul_right d h1')
      have h3' : (B + 1) * (6 * t * d) = 2 * t * (3 * (B + 1) * d) := by
        have h6 : 6 * t * d = (2 * t) * (3 * d) := by
          calc 6 * t * d = (2 * 3) * t * d := rfl
            _ = 2 * (3 * t) * d := by rw [Nat.mul_assoc 2 3 t]
            _ = 2 * (t * 3) * d := by rw [Nat.mul_comm 3 t]
            _ = (2 * t) * (3 * d) := by rw [← Nat.mul_assoc 2 t 3, Nat.mul_assoc (2 * t) 3 d]
        calc (B + 1) * (6 * t * d) = (B + 1) * ((2 * t) * (3 * d)) := by rw [h6]
          _ = (2 * t) * ((B + 1) * (3 * d)) := by rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) (2 * t), Nat.mul_assoc]
          _ = 2 * t * (3 * (B + 1) * d) := by
              congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 3]
      have h4' : 2 * t * (3 * (B + 1) * d) ≤ 2 * t * (2 * (q1 * q2 * p)) := Nat.mul_le_mul_left (2 * t) (by omega)
      have h5' : 2 * t * (2 * (q1 * q2 * p)) = 4 * t * (q1 * q2 * p) := by
        rw [← Nat.mul_assoc, Nat.mul_assoc 2 t 2, Nat.mul_comm t 2, ← Nat.mul_assoc 2 2 t]
      omega
    exact caseB_3b_pos_win_t3 hq1 hq2 hp hu_odd hu3 hstab hst_g0 hx hd1 ht1 htB ht_cop
      hoff_lt (by omega) h1 h2 h3 hdvd_t hbd
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  have hmod_ne0_sm : ∀ q lo n, IsPrime q → lo ≤ q → isSmoothT3 lo n = true → n % q ≠ 0 := by
    intro q lo n hq hlo hsm h0
    exact not_dvd_of_isSmoothT3 hq hlo hsm (Nat.dvd_of_mod_eq_zero h0)
  by_cases h3 : q1 = 3
  · subst h3
    have hB156 : 156 ≤ B := by simp at hB_ge_min; exact hB_ge_min
    have hq2_13 : 13 ≤ q2 := by
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      have h11 : q2 ≠ 11 := fun h => by subst h; omega
      omega
    have hL_cop_u : Nat.gcd 35 (3 * q2 * p) = 1 :=
      (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨by omega,
        hmod_ne0_sm q2 11 35 hq2 (by omega) (by decide),
        hmod_ne0_sm p 11 35 hp (by omega) (by decide)⟩
    have hcop_2dL : Nat.gcd (2 * d) 35 = 1 :=
      gcd_two_mul_of_odd_t3 (by omega) (coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega) hL_cop_u)
    rcases exists_Z_mod_eq_t3 (r2 := (3 * q2 * p) % (2 * d)) (d := d) (L := 35) (by omega) hcop_2dL with ⟨Z, hZ35, hZmod⟩
    have hT : ∀ t ∈ [1, 5, 7], t ∣ 35 ∧ 1 ≤ t ∧ t ≤ B ∧ Nat.gcd t (3 * q2 * p) = 1 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨⟨35, rfl⟩, by omega, by omega, Nat.gcd_one_left _⟩
      · exact ⟨⟨7, rfl⟩, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
          ⟨by omega, hmod_ne0_sm q2 11 5 hq2 (by omega) (by decide), hmod_ne0_sm p 11 5 hp (by omega) (by decide)⟩⟩
      · exact ⟨⟨5, rfl⟩, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
          ⟨by omega, hmod_ne0_sm q2 11 7 hq2 (by omega) (by decide), hmod_ne0_sm p 11 7 hp (by omega) (by decide)⟩⟩
    have hchkZ := List.all_eq_true.mp check3bII_q1_3_ok Z (List.mem_range.mpr hZ35)
    have hr1_mem : ((3 * q2 * p) / (2 * d)) % 3 ∈ List.range 3 := List.mem_range.mpr (Nat.mod_lt _ (by omega))
    have ht := List.all_eq_true.mp hchkZ _ hr1_mem
    rcases hasSmoothTripleT3_spec ht with ⟨a1, b1, c1', ha, hb, hc, hab, hbc, s1, s2, s3⟩
    rw [List.mem_filter] at ha hb hc
    simp only [bne_iff_ne, ne_eq] at ha hb hc
    have ha_lt : a1 < 24 := List.mem_range.mp (List.mem_filter.mp ha.1).1
    have hb_lt : b1 < 24 := List.mem_range.mp (List.mem_filter.mp hb.1).1
    have hc_lt : c1' < 24 := List.mem_range.mp (List.mem_filter.mp hc.1).1
    have hm0_ge : 117 ≤ (3 * q2 * p) / (2 * d) := by omega
    have hsub1 : ((3 * q2 * p) / (2 * d) - b1) - ((3 * q2 * p) / (2 * d) - c1') = c1' - b1 := by omega
    have hsub2 : ((3 * q2 * p) / (2 * d) - a1) - ((3 * q2 * p) / (2 * d) - b1) = b1 - a1 := by omega
    have hsub3 : ((3 * q2 * p) / (2 * d) - a1) - ((3 * q2 * p) / (2 * d) - c1') = c1' - a1 := by omega
    have hm_mod3 : ∀ off, off < 24 → (((3 * q2 * p) / (2 * d)) % 3 + 300 - off) % 3 ≠ 0 →
        ((3 * q2 * p) / (2 * d) - off) % 3 ≠ 0 := by
      intro off hoff hne h0; apply hne
      have hdm3 := Nat.div_add_mod ((3 * q2 * p) / (2 * d)) 3
      omega
    rcases exists_coprime_of_smooth_triple (q1 := 3) (q2 := q2) (p := p) (lo := 11)
        (a := (3 * q2 * p) / (2 * d) - c1') (b := (3 * q2 * p) / (2 * d) - b1) (c := (3 * q2 * p) / (2 * d) - a1)
        hq2 hp (by omega) (by omega) (by omega) (by omega)
        (hm_mod3 c1' hc_lt hc.2) (hm_mod3 b1 hb_lt hb.2) (hm_mod3 a1 ha_lt ha.2)
        (by rw [hsub1]; exact s2) (by rw [hsub2]; exact s1) (by rw [hsub3]; exact s3) with h | h | h
    · exact hwin_off [1, 5, 7] 35 Z c1' hT hZmod hc.1 (by omega) h.1 h.2.1 h.2.2
    · exact hwin_off [1, 5, 7] 35 Z b1 hT hZmod hb.1 (by omega) h.1 h.2.1 h.2.2
    · exact hwin_off [1, 5, 7] 35 Z a1 hT hZmod ha.1 (by omega) h.1 h.2.1 h.2.2
  · by_cases h5 : q1 = 5
    · subst h5
      have hB140 : 140 ≤ B := by simp at hB_ge_min; exact hB_ge_min
      have hq2_11 : 11 ≤ q2 := by
        have h7 : q2 ≠ 7 := fun h => by subst h; omega
        have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
        omega
      have hL_cop_u : Nat.gcd 21 (5 * q2 * p) = 1 :=
        (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨by omega,
          hmod_ne0_sm q2 11 21 hq2 (by omega) (by decide),
          hmod_ne0_sm p 11 21 hp (by omega) (by decide)⟩
      have hcop_2dL : Nat.gcd (2 * d) 21 = 1 :=
        gcd_two_mul_of_odd_t3 (by omega) (coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega) hL_cop_u)
      rcases exists_Z_mod_eq_t3 (r2 := (5 * q2 * p) % (2 * d)) (d := d) (L := 21) (by omega) hcop_2dL with ⟨Z, hZ21, hZmod⟩
      have hT : ∀ t ∈ [1, 3, 7], t ∣ 21 ∧ 1 ≤ t ∧ t ≤ B ∧ Nat.gcd t (5 * q2 * p) = 1 := by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact ⟨⟨21, rfl⟩, by omega, by omega, Nat.gcd_one_left _⟩
        · exact ⟨⟨7, rfl⟩, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
            ⟨by omega, hmod_ne0_sm q2 11 3 hq2 (by omega) (by decide), hmod_ne0_sm p 11 3 hp (by omega) (by decide)⟩⟩
        · exact ⟨⟨3, rfl⟩, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
            ⟨by omega, hmod_ne0_sm q2 11 7 hq2 (by omega) (by decide), hmod_ne0_sm p 11 7 hp (by omega) (by decide)⟩⟩
      have hchkZ := List.all_eq_true.mp check3bII_q1_5_ok Z (List.mem_range.mpr hZ21)
      have hr1_mem : ((5 * q2 * p) / (2 * d)) % 5 ∈ List.range 5 := List.mem_range.mpr (Nat.mod_lt _ (by omega))
      have ht := List.all_eq_true.mp hchkZ _ hr1_mem
      rcases hasSmoothTripleT3_spec ht with ⟨a1, b1, c1', ha, hb, hc, hab, hbc, s1, s2, s3⟩
      rw [List.mem_filter] at ha hb hc
      simp only [bne_iff_ne, ne_eq] at ha hb hc
      have ha_lt : a1 < 24 := List.mem_range.mp (List.mem_filter.mp ha.1).1
      have hb_lt : b1 < 24 := List.mem_range.mp (List.mem_filter.mp hb.1).1
      have hc_lt : c1' < 24 := List.mem_range.mp (List.mem_filter.mp hc.1).1
      have hm0_ge : 105 ≤ (5 * q2 * p) / (2 * d) := by omega
      have hsub1 : ((5 * q2 * p) / (2 * d) - b1) - ((5 * q2 * p) / (2 * d) - c1') = c1' - b1 := by omega
      have hsub2 : ((5 * q2 * p) / (2 * d) - a1) - ((5 * q2 * p) / (2 * d) - b1) = b1 - a1 := by omega
      have hsub3 : ((5 * q2 * p) / (2 * d) - a1) - ((5 * q2 * p) / (2 * d) - c1') = c1' - a1 := by omega
      have hm_mod5 : ∀ off, off < 24 → (((5 * q2 * p) / (2 * d)) % 5 + 500 - off) % 5 ≠ 0 →
          ((5 * q2 * p) / (2 * d) - off) % 5 ≠ 0 := by
        intro off hoff hne h0; apply hne
        have hdm5 := Nat.div_add_mod ((5 * q2 * p) / (2 * d)) 5
        omega
      rcases exists_coprime_of_smooth_triple (q1 := 5) (q2 := q2) (p := p) (lo := 11)
          (a := (5 * q2 * p) / (2 * d) - c1') (b := (5 * q2 * p) / (2 * d) - b1) (c := (5 * q2 * p) / (2 * d) - a1)
          hq2 hp hq2_11 (by omega) (by omega) (by omega)
          (hm_mod5 c1' hc_lt hc.2) (hm_mod5 b1 hb_lt hb.2) (hm_mod5 a1 ha_lt ha.2)
          (by rw [hsub1]; exact s2) (by rw [hsub2]; exact s1) (by rw [hsub3]; exact s3) with h | h | h
      · exact hwin_off [1, 3, 7] 21 Z c1' hT hZmod hc.1 (by omega) h.1 h.2.1 h.2.2
      · exact hwin_off [1, 3, 7] 21 Z b1 hT hZmod hb.1 (by omega) h.1 h.2.1 h.2.2
      · exact hwin_off [1, 3, 7] 21 Z a1 hT hZmod ha.1 (by omega) h.1 h.2.1 h.2.2
    · have hq1_7 : 7 ≤ q1 := by omega
      have hB20 : 20 ≤ B := by
        by_cases h7 : q1 = 7
        · subst h7; simp at hB_ge_min; omega
        · simp [h3, h5, h7] at hB_ge_min; omega
      have hL_cop_u : Nat.gcd 15 (q1 * q2 * p) = 1 :=
        (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨
          hmod_ne0_sm q1 7 15 hq1 hq1_7 (by decide),
          hmod_ne0_sm q2 7 15 hq2 (by omega) (by decide),
          hmod_ne0_sm p 7 15 hp (by omega) (by decide)⟩
      have hcop_2dL : Nat.gcd (2 * d) 15 = 1 :=
        gcd_two_mul_of_odd_t3 (by omega) (coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega) hL_cop_u)
      rcases exists_Z_mod_eq_t3 (r2 := (q1 * q2 * p) % (2 * d)) (d := d) (L := 15) (by omega) hcop_2dL with ⟨Z, hZ15, hZmod⟩
      have hT : ∀ t ∈ [1, 3, 5], t ∣ 15 ∧ 1 ≤ t ∧ t ≤ B ∧ Nat.gcd t (q1 * q2 * p) = 1 := by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact ⟨⟨15, rfl⟩, by omega, by omega, Nat.gcd_one_left _⟩
        · exact ⟨⟨5, rfl⟩, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
            ⟨hmod_ne0_sm q1 7 3 hq1 hq1_7 (by decide), hmod_ne0_sm q2 7 3 hq2 (by omega) (by decide), hmod_ne0_sm p 7 3 hp (by omega) (by decide)⟩⟩
        · exact ⟨⟨3, rfl⟩, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
            ⟨hmod_ne0_sm q1 7 5 hq1 hq1_7 (by decide), hmod_ne0_sm q2 7 5 hq2 (by omega) (by decide), hmod_ne0_sm p 7 5 hp (by omega) (by decide)⟩⟩
      have hchkZ := List.all_eq_true.mp check3bII_q1_ge7_ok Z (List.mem_range.mpr hZ15)
      rcases hasSmoothQuadT3_spec hchkZ with ⟨a1, b1, c1', d1, ha, hb, hc, hd', hab, hbc, hcd, sab, sac, sad, sbc, sbd, scd⟩
      have hoff_lt15 : ∀ off ∈ make3bIISet [1, 3, 5] Z, off < 15 := by
        intro off hoff
        unfold make3bIISet at hoff
        rw [List.mem_filter] at hoff
        rw [List.any_eq_true] at hoff
        rcases hoff.2 with ⟨t, ht_mem, ht_ok⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at ht_mem ht_ok
        rcases ht_mem with rfl | rfl | rfl <;> omega
      have ha15 := hoff_lt15 a1 ha; have hb15 := hoff_lt15 b1 hb
      have hc15 := hoff_lt15 c1' hc; have hd15 := hoff_lt15 d1 hd'
      have hm0_ge15 : 15 ≤ (q1 * q2 * p) / (2 * d) := by omega
      have hs1 : ((q1 * q2 * p) / (2 * d) - c1') - ((q1 * q2 * p) / (2 * d) - d1) = d1 - c1' := by omega
      have hs2 : ((q1 * q2 * p) / (2 * d) - b1) - ((q1 * q2 * p) / (2 * d) - d1) = d1 - b1 := by omega
      have hs3 : ((q1 * q2 * p) / (2 * d) - a1) - ((q1 * q2 * p) / (2 * d) - d1) = d1 - a1 := by omega
      have hs4 : ((q1 * q2 * p) / (2 * d) - b1) - ((q1 * q2 * p) / (2 * d) - c1') = c1' - b1 := by omega
      have hs5 : ((q1 * q2 * p) / (2 * d) - a1) - ((q1 * q2 * p) / (2 * d) - c1') = c1' - a1 := by omega
      have hs6 : ((q1 * q2 * p) / (2 * d) - a1) - ((q1 * q2 * p) / (2 * d) - b1) = b1 - a1 := by omega
      rcases exists_coprime_of_smooth_quad (lo := 7)
          (a := (q1 * q2 * p) / (2 * d) - d1) (b := (q1 * q2 * p) / (2 * d) - c1')
          (c := (q1 * q2 * p) / (2 * d) - b1) (d := (q1 * q2 * p) / (2 * d) - a1)
          hq1 hq2 hp hq1_7 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hs1]; exact scd) (by rw [hs2]; exact sbd) (by rw [hs3]; exact sad)
          (by rw [hs4]; exact sbc) (by rw [hs5]; exact sac) (by rw [hs6]; exact sab) with h | h | h | h
      · exact hwin_off [1, 3, 5] 15 Z d1 hT hZmod hd' (by omega) h.1 h.2.1 h.2.2
      · exact hwin_off [1, 3, 5] 15 Z c1' hT hZmod hc (by omega) h.1 h.2.1 h.2.2
      · exact hwin_off [1, 3, 5] 15 Z b1 hT hZmod hb (by omega) h.1 h.2.1 h.2.2
      · exact hwin_off [1, 3, 5] 15 Z a1 hT hZmod ha (by omega) h.1 h.2.1 h.2.2

/-- Half 3b-I candidate membership: `idx ∈ [0, 120]` represents `m = m0 + idx - 80`. -/
private def is3bIIdx (Ts Tl : List Nat) (extra55 : Bool) (Z idx : Nat) : Bool :=
  (Ts.any fun t =>
    let rt := Z % t
    idx == 80 - rt || idx == 80 - (rt + t) || (2 * rt ≥ t && idx == 80 + (t - rt))) ||
  (Tl.any fun t =>
    let rt := Z % t
    idx == 80 - rt || (2 * rt ≥ t && idx == 80 + (t - rt))) ||
  (extra55 && (let rt := Z % 55; rt + 55 < 77 && idx == 80 - (rt + 55)))

private def make3bISet (Ts Tl : List Nat) (extra55 : Bool) (Z : Nat) : List Nat :=
  (List.range 120).filter (fun idx => is3bIIdx Ts Tl extra55 Z idx)

private def check3bI_q1_ge11 : Bool :=
  (List.range 105).all fun Z =>
    hasSmoothQuadT3 11 (make3bISet [1, 3, 5, 7] [] false Z)

private def check3bI_q1_7 : Bool :=
  (List.range 45).all fun Z =>
    let S := make3bISet [1, 3, 5] [9] false Z
    (List.range 7).all fun r1 =>
      hasSmoothTripleT3 11 (S.filter (fun idx => (r1 + idx) % 7 != 0))

private def check3bI_q1_5 : Bool :=
  (List.range 63).all fun Z =>
    let S := make3bISet [1, 3, 7, 9, 21] [] false Z
    (List.range 5).all fun r1 =>
      hasSmoothTripleT3 11 (S.filter (fun idx => (r1 + idx) % 5 != 0))

private def check3bI_q1_3 : Bool :=
  (List.range 385).all fun Z =>
    let S := make3bISet [1, 5, 7, 11] [35, 55, 77] true Z
    (List.range 3).all fun r1 =>
      hasSmoothTripleT3 13 (S.filter (fun idx => (r1 + idx) % 3 != 0))

set_option maxHeartbeats 800000 in
private theorem check3bI_q1_ge11_ok : check3bI_q1_ge11 = true := by decide
set_option maxHeartbeats 800000 in
private theorem check3bI_q1_7_ok : check3bI_q1_7 = true := by decide
set_option maxHeartbeats 800000 in
private theorem check3bI_q1_5_ok : check3bI_q1_5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
private theorem check3bI_q1_3_ok : check3bI_q1_3 = true := by decide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
private theorem check3bI_ge4_ok :
    (List.range 385).all (fun Z => (make3bISet [1, 5, 7, 11] [35, 55, 77] true Z).all (fun idx => decide (4 ≤ idx))) = true := by decide
set_option maxHeartbeats 400000 in
private theorem check3bI_ge38_ok :
    (List.range 63).all (fun Z => (make3bISet [1, 3, 7, 9, 21] [] false Z).all (fun idx => decide (38 ≤ idx))) = true := by decide
set_option maxHeartbeats 400000 in
private theorem check3bI_ge71_ok :
    (List.range 45).all (fun Z => (make3bISet [1, 3, 5] [9] false Z).all (fun idx => decide (71 ≤ idx))) = true := by decide
set_option maxHeartbeats 400000 in
private theorem check3bI_ge67_ok :
    (List.range 105).all (fun Z => (make3bISet [1, 3, 5, 7] [] false Z).all (fun idx => decide (67 ≤ idx))) = true := by decide

private theorem dvd_sub_of_add_mod_zero_t3 {{r2 d t rt : Nat}}
    (_ht1 : 1 ≤ t) (hrt_lt : rt < t) (h2sd_gt : r2 < 2 * (t - rt) * d)
    (hadd0 : (r2 + 2 * rt * d) % t = 0) :
    t ∣ (2 * (t - rt) * d - r2) := by
  have hsum : (2 * (t - rt) * d - r2) + (r2 + 2 * rt * d) = (2 * d) * t := by
    have h1 : 2 * (t - rt) * d + 2 * rt * d = (2 * d) * t := by
      have ha : 2 * (t - rt) * d = 2 * d * (t - rt) := by rw [Nat.mul_assoc, Nat.mul_comm (t - rt) d, ← Nat.mul_assoc]
      have hb : 2 * rt * d = 2 * d * rt := by rw [Nat.mul_assoc, Nat.mul_comm rt d, ← Nat.mul_assoc]
      rw [ha, hb, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega
  have hmod0 : (2 * (t - rt) * d - r2) % t = 0 := by
    have h1 : ((2 * (t - rt) * d - r2) + (r2 + 2 * rt * d)) % t = 0 := by rw [hsum, Nat.mul_mod_left]
    rw [Nat.add_mod, hadd0, Nat.add_zero, Nat.mod_mod] at h1
    exact h1
  exact Nat.dvd_of_mod_eq_zero hmod0

private theorem solve_caseB_3bI_t3 {{q1 q2 p B a d g0 c1 : Nat}}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (_hBp : IsPrime (B + 1)) (hBp1_le : B + 1 ≤ 4 * q1 * q2)
    (hB_ge_min : (if q1 = 3 then 156 else if q1 = 5 then 140 else if q1 = 7 then 20 else 28) ≤ B)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hd1 : 1 ≤ d) (hstrip : ∀ s, 2 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → ¬ (s ∣ d))
    (hBd_lt : (B + 1) * d < q1 * q2 * p)
    (h2u_le : 2 * (q1 * q2 * p) ≤ 3 * (B + 1) * d) :
    (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
    (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧
      (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
  have hdm : 2 * d * ((q1 * q2 * p) / (2 * d)) + (q1 * q2 * p) % (2 * d) = q1 * q2 * p :=
    Nat.div_add_mod (q1 * q2 * p) (2 * d)
  have hr2_lt : (q1 * q2 * p) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
  have hr2_pos : 1 ≤ (q1 * q2 * p) % (2 * d) := by
    by_cases h0 : (q1 * q2 * p) % (2 * d) = 0
    · exfalso
      have h1 : q1 * q2 * p = 2 * (d * ((q1 * q2 * p) / (2 * d))) := by
        conv => lhs; rw [← hdm]
        rw [h0, Nat.add_zero, Nat.mul_assoc]
      have hev : (q1 * q2 * p) % 2 = 0 := by rw [h1]; exact Nat.mul_mod_right 2 _
      omega
    · omega
  have h2m0_ge : B + 1 ≤ 2 * ((q1 * q2 * p) / (2 * d)) + 1 := by
    have hu_lt : q1 * q2 * p < 2 * d * ((q1 * q2 * p) / (2 * d) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hmul : (B + 1) * d < (2 * ((q1 * q2 * p) / (2 * d) + 1)) * d := by
      have : (2 * ((q1 * q2 * p) / (2 * d) + 1)) * d = 2 * d * ((q1 * q2 * p) / (2 * d) + 1) := by
        rw [Nat.mul_assoc, Nat.mul_comm ((q1 * q2 * p) / (2 * d) + 1) d, ← Nat.mul_assoc]
      omega
    have := Nat.lt_of_mul_lt_mul_right hmul; omega
  have h4m0_le : 4 * ((q1 * q2 * p) / (2 * d)) ≤ 3 * (B + 1) := by
    have hmul : 4 * ((q1 * q2 * p) / (2 * d)) * d ≤ 3 * (B + 1) * d := by
      have : 4 * ((q1 * q2 * p) / (2 * d)) * d = 2 * (2 * d * ((q1 * q2 * p) / (2 * d))) := by
        rw [Nat.mul_assoc, Nat.mul_comm ((q1 * q2 * p) / (2 * d)) d, ← Nat.mul_assoc]
        rw [← Nat.mul_assoc 2 (2 * d), show 2 * (2 * d) = 4 * d by omega]
      omega
    exact Nat.le_of_mul_le_mul_right hmul hd1
  have h2B_lt_u : 2 * B < q1 * q2 * p := by
    have hq1_3' := hq1_3
    have : 2 * (B + 1) ≤ 8 * q1 * q2 := by
      have h1 := Nat.mul_le_mul_left 2 hBp1_le
      rw [← Nat.mul_assoc 2 (4 * q1) q2, ← Nat.mul_assoc 2 4 q1] at h1; exact h1
    have hp11 : 11 ≤ p := by
      have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
      have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
      have hpo := odd_of_prime_ge3_t3 hp (by omega)
      have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
      by_cases h5 : 5 ≤ q1
      · omega
      · have h3' : q1 = 3 := by omega
        subst h3'; simp at hB_ge_min; omega
    have : 8 * q1 * q2 < q1 * q2 * p := by
      have : q1 * q2 * 8 < q1 * q2 * p := Nat.mul_lt_mul_of_pos_left (by omega) (by have := hq2.1; exact Nat.mul_pos (by omega) (by omega))
      rw [Nat.mul_comm (q1 * q2) 8, ← Nat.mul_assoc] at this; exact this
    omega
  have hwin_idx : ∀ (Ts Tl : List Nat) (extra55 : Bool) (L Z idx : Nat),
      (∀ t ∈ Ts, t ∣ L ∧ 1 ≤ t ∧ t ≤ B ∧ t ≤ 40 ∧ 2 * t ≤ (q1 * q2 * p) / (2 * d) ∧ t / 2 + (q1 * q2 * p) / (2 * d) ≤ B ∧ Nat.gcd t (q1 * q2 * p) = 1) →
      (∀ t ∈ Tl, t ∣ L ∧ 1 ≤ t ∧ t ≤ B ∧ t ≤ 80 ∧ t ≤ (q1 * q2 * p) / (2 * d) ∧ t / 2 + (q1 * q2 * p) / (2 * d) ≤ B ∧ Nat.gcd t (q1 * q2 * p) = 1) →
      (extra55 = true → 55 ∣ L ∧ 55 ≤ B ∧ 77 ≤ (q1 * q2 * p) / (2 * d) ∧ Nat.gcd 55 (q1 * q2 * p) = 1) →
      ((q1 * q2 * p) % (2 * d) + 2 * Z * d) % L = 0 →
      is3bIIdx Ts Tl extra55 Z idx = true →
      ((q1 * q2 * p) / (2 * d) + idx - 80) % q1 ≠ 0 →
      ((q1 * q2 * p) / (2 * d) + idx - 80) % q2 ≠ 0 →
      ((q1 * q2 * p) / (2 * d) + idx - 80) % p ≠ 0 →
      (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
      (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧ (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
    intro Ts Tl extra55 L Z idx hTs hTl hex hZ hidx h1 h2 h3
    have hpos_of_t : ∀ t off, t ∣ L → 1 ≤ t → t ≤ B → Nat.gcd t (q1 * q2 * p) = 1 →
        off < 2 * t → off < (q1 * q2 * p) / (2 * d) → off % t = Z % t →
        idx = 80 - off → off ≤ 80 →
        (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
        (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧ (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
      intro t off htL ht1 htB ht_cop hoff_2t hoff_m0 hoff_mod hidx_eq hoff80
      have heq_m : (q1 * q2 * p) / (2 * d) + idx - 80 = (q1 * q2 * p) / (2 * d) - off := by omega
      rw [heq_m] at h1 h2 h3
      have hdvd_t : ((q1 * q2 * p) % (2 * d) + 2 * off * d) % t = 0 := by
        have hZt : ((q1 * q2 * p) % (2 * d) + 2 * Z * d) % t = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans htL (Nat.dvd_of_mod_eq_zero hZ))
        have hmod1 : (2 * off * d) % t = (2 * Z * d) % t := by
          rw [Nat.mul_mod (2 * off) d, Nat.mul_mod 2 off, hoff_mod, ← Nat.mul_mod 2 Z, ← Nat.mul_mod (2 * Z) d]
        rw [Nat.add_mod, hmod1, ← Nat.add_mod]; exact hZt
      have hbd : (B + 1) * (2 * (off + 1) * d) ≤ 4 * t * (q1 * q2 * p) := by
        have h1' : (B + 1) * (2 * (off + 1) * d) = 2 * (off + 1) * ((B + 1) * d) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) (2 * (off + 1)), Nat.mul_assoc]
        have h2' : 2 * (off + 1) * ((B + 1) * d) ≤ (4 * t) * (q1 * q2 * p) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      exact Or.inl (caseB_3b_pos_win_t3 hq1 hq2 hp hu_odd hu3 hstab hst_g0 hx hd1 ht1 htB ht_cop
        hoff_m0 (by omega) h1 h2 h3 hdvd_t hbd)
    have hneg_of_t : ∀ t, t ∣ L → 1 ≤ t → t ≤ B → Nat.gcd t (q1 * q2 * p) = 1 →
        t / 2 + (q1 * q2 * p) / (2 * d) ≤ B → 2 * (Z % t) ≥ t → idx = 80 + (t - Z % t) →
        (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
        (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧ (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
      intro t htL ht1 htB ht_cop hm_B h2rt hidx_eq
      have hrt_lt : Z % t < t := Nat.mod_lt Z (by omega)
      let s := t - Z % t
      have hs1 : 1 ≤ s := by omega
      have h2s : 2 * s ≤ t := by omega
      have heq_m : (q1 * q2 * p) / (2 * d) + idx - 80 = (q1 * q2 * p) / (2 * d) + s := by omega
      rw [heq_m] at h1 h2 h3
      have hZt : ((q1 * q2 * p) % (2 * d) + 2 * (Z % t) * d) % t = 0 := by
        have h1' : ((q1 * q2 * p) % (2 * d) + 2 * Z * d) % t = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans htL (Nat.dvd_of_mod_eq_zero hZ))
        have hmod1 : (2 * (Z % t) * d) % t = (2 * Z * d) % t := by
          rw [Nat.mul_mod (2 * (Z % t)) d, Nat.mul_mod 2 (Z % t), Nat.mod_mod, ← Nat.mul_mod 2 Z, ← Nat.mul_mod (2 * Z) d]
        rw [Nat.add_mod, hmod1, ← Nat.add_mod]; exact h1'
      have h2sd_gt : (q1 * q2 * p) % (2 * d) < 2 * s * d := by
        have : 2 * 1 * d ≤ 2 * s * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hs1)
        omega
      have hdvd_r := dvd_sub_of_add_mod_zero_t3 ht1 hrt_lt h2sd_gt hZt
      exact Or.inr (caseB_3b_neg_desc_t3 hq1 hq2 hp hu_odd hu3 hstab hst_g0 hx hd1 ht1 htB ht_cop
        hs1 h2s (by omega) h2B_lt_u h1 h2 h3 hdvd_r)
    unfold is3bIIdx at hidx
    simp only [Bool.or_eq_true] at hidx
    rcases hidx with (hts | htl) | hex55
    · rw [List.any_eq_true] at hts
      rcases hts with ⟨t, ht_mem, ht_ok⟩
      rcases hTs t ht_mem with ⟨htL, ht1, htB, ht40, h2t_m0, ht_half, ht_cop⟩
      have hrt_lt : Z % t < t := Nat.mod_lt Z (by omega)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht_ok
      rcases ht_ok with (h0 | h1') | ⟨h2rt, hneg⟩
      · exact hpos_of_t t (Z % t) htL ht1 htB ht_cop (by omega) (by omega) (Nat.mod_mod _ _) h0 (by omega)
      · exact hpos_of_t t (Z % t + t) htL ht1 htB ht_cop (by omega) (by omega) (by rw [Nat.add_mod_right, Nat.mod_mod]) h1' (by omega)
      · exact hneg_of_t t htL ht1 htB ht_cop ht_half h2rt hneg
    · rw [List.any_eq_true] at htl
      rcases htl with ⟨t, ht_mem, ht_ok⟩
      rcases hTl t ht_mem with ⟨htL, ht1, htB, ht80, ht_m0, ht_half, ht_cop⟩
      have hrt_lt : Z % t < t := Nat.mod_lt Z (by omega)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht_ok
      rcases ht_ok with h0 | ⟨h2rt, hneg⟩
      · exact hpos_of_t t (Z % t) htL ht1 htB ht_cop (by omega) (by omega) (Nat.mod_mod _ _) h0 (by omega)
      · exact hneg_of_t t htL ht1 htB ht_cop ht_half h2rt hneg
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hex55
      rcases hex55 with ⟨hext, hlt77, hidx_eq⟩
      rcases hex hext with ⟨h55L, h55B, h77m0, h55cop⟩
      exact hpos_of_t 55 (Z % 55 + 55) h55L (by omega) h55B h55cop (by omega) (by omega)
        (by rw [Nat.add_mod_right, Nat.mod_mod]) hidx_eq (by omega)
  have hmod_ne0_sm : ∀ q lo n, IsPrime q → lo ≤ q → isSmoothT3 lo n = true → n % q ≠ 0 := by
    intro q lo n hq hlo hsm h0
    exact not_dvd_of_isSmoothT3 hq hlo hsm (Nat.dvd_of_mod_eq_zero h0)
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  by_cases h3 : q1 = 3
  · subst h3
    have hB156 : 156 ≤ B := by simp at hB_ge_min; exact hB_ge_min
    have hq2_13 : 13 ≤ q2 := by
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      have h11 : q2 ≠ 11 := fun h => by subst h; omega
      omega
    have hcop_d5 : Nat.gcd d 5 = 1 := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega)
      ((coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨by omega, hmod_ne0_sm q2 13 5 hq2 hq2_13 (by decide), hmod_ne0_sm p 13 5 hp (by omega) (by decide)⟩)
    have hcop_d7 : Nat.gcd d 7 = 1 := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega)
      ((coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨by omega, hmod_ne0_sm q2 13 7 hq2 hq2_13 (by decide), hmod_ne0_sm p 13 7 hp (by omega) (by decide)⟩)
    have hcop_d11 : Nat.gcd d 11 = 1 := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega)
      ((coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨by omega, hmod_ne0_sm q2 13 11 hq2 hq2_13 (by decide), hmod_ne0_sm p 13 11 hp (by omega) (by decide)⟩)
    have hcop_2dL : Nat.gcd (2 * d) 385 = 1 :=
      gcd_two_mul_of_odd_t3 (by omega) (Nat.Coprime.mul_right hcop_d5 (Nat.Coprime.mul_right hcop_d7 hcop_d11))
    rcases exists_Z_mod_eq_t3 (r2 := (3 * q2 * p) % (2 * d)) (d := d) (L := 385) (by omega) hcop_2dL with ⟨Z, hZ385, hZmod⟩
    have hm0_ge78 : 78 ≤ (3 * q2 * p) / (2 * d) := by omega
    have hTs : ∀ t ∈ [1, 5, 7, 11], t ∣ 385 ∧ 1 ≤ t ∧ t ≤ B ∧ t ≤ 40 ∧ 2 * t ≤ (3 * q2 * p) / (2 * d) ∧
        t / 2 + (3 * q2 * p) / (2 * d) ≤ B ∧ Nat.gcd t (3 * q2 * p) = 1 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨⟨385, rfl⟩, by omega, by omega, by omega, by omega, by omega, Nat.gcd_one_left _⟩
      · exact ⟨⟨77, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
          ⟨by omega, hmod_ne0_sm q2 13 5 hq2 hq2_13 (by decide), hmod_ne0_sm p 13 5 hp (by omega) (by decide)⟩⟩
      · exact ⟨⟨55, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
          ⟨by omega, hmod_ne0_sm q2 13 7 hq2 hq2_13 (by decide), hmod_ne0_sm p 13 7 hp (by omega) (by decide)⟩⟩
      · exact ⟨⟨35, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
          ⟨by omega, hmod_ne0_sm q2 13 11 hq2 hq2_13 (by decide), hmod_ne0_sm p 13 11 hp (by omega) (by decide)⟩⟩
    have hTl : ∀ t ∈ [35, 55, 77], t ∣ 385 ∧ 1 ≤ t ∧ t ≤ B ∧ t ≤ 80 ∧ t ≤ (3 * q2 * p) / (2 * d) ∧
        t / 2 + (3 * q2 * p) / (2 * d) ≤ B ∧ Nat.gcd t (3 * q2 * p) = 1 := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨⟨11, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
          ⟨by omega, hmod_ne0_sm q2 13 35 hq2 hq2_13 (by decide), hmod_ne0_sm p 13 35 hp (by omega) (by decide)⟩⟩
      · exact ⟨⟨7, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
          ⟨by omega, hmod_ne0_sm q2 13 55 hq2 hq2_13 (by decide), hmod_ne0_sm p 13 55 hp (by omega) (by decide)⟩⟩
      · exact ⟨⟨5, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
          ⟨by omega, hmod_ne0_sm q2 13 77 hq2 hq2_13 (by decide), hmod_ne0_sm p 13 77 hp (by omega) (by decide)⟩⟩
    have hex : true = true → 55 ∣ 385 ∧ 55 ≤ B ∧ 77 ≤ (3 * q2 * p) / (2 * d) ∧ Nat.gcd 55 (3 * q2 * p) = 1 := fun _ =>
      ⟨⟨7, rfl⟩, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
        ⟨by omega, hmod_ne0_sm q2 13 55 hq2 hq2_13 (by decide), hmod_ne0_sm p 13 55 hp (by omega) (by decide)⟩⟩
    have hchkZ := List.all_eq_true.mp check3bI_q1_3_ok Z (List.mem_range.mpr hZ385)
    have hr1_mem : (((3 * q2 * p) / (2 * d) + 220) % 3) ∈ List.range 3 := List.mem_range.mpr (Nat.mod_lt _ (by omega))
    have ht := List.all_eq_true.mp hchkZ _ hr1_mem
    rcases hasSmoothTripleT3_spec ht with ⟨a1, b1, c1', ha, hb, hc, hab, hbc, s1, s2, s3⟩
    rw [List.mem_filter] at ha hb hc
    simp only [bne_iff_ne, ne_eq] at ha hb hc
    have hge4_all := List.all_eq_true.mp check3bI_ge4_ok Z (List.mem_range.mpr hZ385)
    have ha4 : 4 ≤ a1 := decide_eq_true_eq.mp (List.all_eq_true.mp hge4_all a1 ha.1)
    have hb4 : 4 ≤ b1 := decide_eq_true_eq.mp (List.all_eq_true.mp hge4_all b1 hb.1)
    have hc4 : 4 ≤ c1' := decide_eq_true_eq.mp (List.all_eq_true.mp hge4_all c1' hc.1)
    have ha_v := (List.mem_filter.mp ha.1).2; have hb_v := (List.mem_filter.mp hb.1).2; have hc_v := (List.mem_filter.mp hc.1).2
    have hm_mod3 : ∀ idx, 4 ≤ idx → ((((3 * q2 * p) / (2 * d) + 220) % 3) + idx) % 3 ≠ 0 →
        ((3 * q2 * p) / (2 * d) + idx - 80) % 3 ≠ 0 := by
      intro idx h4 hne h0; apply hne
      have hdm3 := Nat.div_add_mod ((3 * q2 * p) / (2 * d) + 220) 3
      omega
    have hs1 : ((3 * q2 * p) / (2 * d) + b1 - 80) - ((3 * q2 * p) / (2 * d) + a1 - 80) = b1 - a1 := by omega
    have hs2 : ((3 * q2 * p) / (2 * d) + c1' - 80) - ((3 * q2 * p) / (2 * d) + b1 - 80) = c1' - b1 := by omega
    have hs3 : ((3 * q2 * p) / (2 * d) + c1' - 80) - ((3 * q2 * p) / (2 * d) + a1 - 80) = c1' - a1 := by omega
    rcases exists_coprime_of_smooth_triple (q1 := 3) (q2 := q2) (p := p) (lo := 13)
        (a := (3 * q2 * p) / (2 * d) + a1 - 80) (b := (3 * q2 * p) / (2 * d) + b1 - 80) (c := (3 * q2 * p) / (2 * d) + c1' - 80)
        hq2 hp hq2_13 (by omega) (by omega) (by omega)
        (hm_mod3 a1 ha4 ha.2) (hm_mod3 b1 hb4 hb.2) (hm_mod3 c1' hc4 hc.2)
        (by rw [hs1]; exact s1) (by rw [hs2]; exact s2) (by rw [hs3]; exact s3) with h | h | h
    · exact hwin_idx [1, 5, 7, 11] [35, 55, 77] true 385 Z a1 hTs hTl hex hZmod ha_v h.1 h.2.1 h.2.2
    · exact hwin_idx [1, 5, 7, 11] [35, 55, 77] true 385 Z b1 hTs hTl hex hZmod hb_v h.1 h.2.1 h.2.2
    · exact hwin_idx [1, 5, 7, 11] [35, 55, 77] true 385 Z c1' hTs hTl hex hZmod hc_v h.1 h.2.1 h.2.2
  · by_cases h5 : q1 = 5
    · subst h5
      have hB140 : 140 ≤ B := by simp at hB_ge_min; exact hB_ge_min
      have hq2_11 : 11 ≤ q2 := by
        have h7 : q2 ≠ 7 := fun h => by subst h; omega
        have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
        omega
      have hL_cop_u : Nat.gcd 63 (5 * q2 * p) = 1 :=
        (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨by omega,
          hmod_ne0_sm q2 11 63 hq2 hq2_11 (by decide),
          hmod_ne0_sm p 11 63 hp (by omega) (by decide)⟩
      have hcop_2dL : Nat.gcd (2 * d) 63 = 1 :=
        gcd_two_mul_of_odd_t3 (by omega) (coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega) hL_cop_u)
      rcases exists_Z_mod_eq_t3 (r2 := (5 * q2 * p) % (2 * d)) (d := d) (L := 63) (by omega) hcop_2dL with ⟨Z, hZ63, hZmod⟩
      have hm0_ge70 : 70 ≤ (5 * q2 * p) / (2 * d) := by omega
      have hTs : ∀ t ∈ [1, 3, 7, 9, 21], t ∣ 63 ∧ 1 ≤ t ∧ t ≤ B ∧ t ≤ 40 ∧ 2 * t ≤ (5 * q2 * p) / (2 * d) ∧
          t / 2 + (5 * q2 * p) / (2 * d) ≤ B ∧ Nat.gcd t (5 * q2 * p) = 1 := by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨63, rfl⟩, by omega, by omega, by omega, by omega, by omega, Nat.gcd_one_left _⟩
        · exact ⟨⟨21, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
            ⟨by omega, hmod_ne0_sm q2 11 3 hq2 hq2_11 (by decide), hmod_ne0_sm p 11 3 hp (by omega) (by decide)⟩⟩
        · exact ⟨⟨9, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
            ⟨by omega, hmod_ne0_sm q2 11 7 hq2 hq2_11 (by decide), hmod_ne0_sm p 11 7 hp (by omega) (by decide)⟩⟩
        · exact ⟨⟨7, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
            ⟨by omega, hmod_ne0_sm q2 11 9 hq2 hq2_11 (by decide), hmod_ne0_sm p 11 9 hp (by omega) (by decide)⟩⟩
        · exact ⟨⟨3, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
            ⟨by omega, hmod_ne0_sm q2 11 21 hq2 hq2_11 (by decide), hmod_ne0_sm p 11 21 hp (by omega) (by decide)⟩⟩
      have hchkZ := List.all_eq_true.mp check3bI_q1_5_ok Z (List.mem_range.mpr hZ63)
      have hr1_mem : (((5 * q2 * p) / (2 * d) + 220) % 5) ∈ List.range 5 := List.mem_range.mpr (Nat.mod_lt _ (by omega))
      have ht := List.all_eq_true.mp hchkZ _ hr1_mem
      rcases hasSmoothTripleT3_spec ht with ⟨a1, b1, c1', ha, hb, hc, hab, hbc, s1, s2, s3⟩
      rw [List.mem_filter] at ha hb hc
      simp only [bne_iff_ne, ne_eq] at ha hb hc
      have hge38_all := List.all_eq_true.mp check3bI_ge38_ok Z (List.mem_range.mpr hZ63)
      have ha38 : 38 ≤ a1 := decide_eq_true_eq.mp (List.all_eq_true.mp hge38_all a1 ha.1)
      have hb38 : 38 ≤ b1 := decide_eq_true_eq.mp (List.all_eq_true.mp hge38_all b1 hb.1)
      have hc38 : 38 ≤ c1' := decide_eq_true_eq.mp (List.all_eq_true.mp hge38_all c1' hc.1)
      have ha_v := (List.mem_filter.mp ha.1).2; have hb_v := (List.mem_filter.mp hb.1).2; have hc_v := (List.mem_filter.mp hc.1).2
      have hm_mod5 : ∀ idx, 38 ≤ idx → ((((5 * q2 * p) / (2 * d) + 220) % 5) + idx) % 5 ≠ 0 →
          ((5 * q2 * p) / (2 * d) + idx - 80) % 5 ≠ 0 := by
        intro idx h38 hne h0; apply hne
        have hdm5 := Nat.div_add_mod ((5 * q2 * p) / (2 * d) + 220) 5
        omega
      have hs1 : ((5 * q2 * p) / (2 * d) + b1 - 80) - ((5 * q2 * p) / (2 * d) + a1 - 80) = b1 - a1 := by omega
      have hs2 : ((5 * q2 * p) / (2 * d) + c1' - 80) - ((5 * q2 * p) / (2 * d) + b1 - 80) = c1' - b1 := by omega
      have hs3 : ((5 * q2 * p) / (2 * d) + c1' - 80) - ((5 * q2 * p) / (2 * d) + a1 - 80) = c1' - a1 := by omega
      rcases exists_coprime_of_smooth_triple (q1 := 5) (q2 := q2) (p := p) (lo := 11)
          (a := (5 * q2 * p) / (2 * d) + a1 - 80) (b := (5 * q2 * p) / (2 * d) + b1 - 80) (c := (5 * q2 * p) / (2 * d) + c1' - 80)
          hq2 hp hq2_11 (by omega) (by omega) (by omega)
          (hm_mod5 a1 ha38 ha.2) (hm_mod5 b1 hb38 hb.2) (hm_mod5 c1' hc38 hc.2)
          (by rw [hs1]; exact s1) (by rw [hs2]; exact s2) (by rw [hs3]; exact s3) with h | h | h
      · exact hwin_idx [1, 3, 7, 9, 21] [] false 63 Z a1 hTs (by simp) (by simp) hZmod ha_v h.1 h.2.1 h.2.2
      · exact hwin_idx [1, 3, 7, 9, 21] [] false 63 Z b1 hTs (by simp) (by simp) hZmod hb_v h.1 h.2.1 h.2.2
      · exact hwin_idx [1, 3, 7, 9, 21] [] false 63 Z c1' hTs (by simp) (by simp) hZmod hc_v h.1 h.2.1 h.2.2
    · by_cases h7 : q1 = 7
      · subst h7
        have hB20 : 20 ≤ B := by simp at hB_ge_min; exact hB_ge_min
        have hq2_11 : 11 ≤ q2 := by
          have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
          omega
        have hcop_d5 : Nat.gcd d 5 = 1 := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega)
          ((coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨by omega, hmod_ne0_sm q2 11 5 hq2 hq2_11 (by decide), hmod_ne0_sm p 11 5 hp (by omega) (by decide)⟩)
        have hcop_d9 : Nat.gcd d 9 = 1 := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega)
          ((coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨by omega, hmod_ne0_sm q2 11 9 hq2 hq2_11 (by decide), hmod_ne0_sm p 11 9 hp (by omega) (by decide)⟩)
        have hcop_2dL : Nat.gcd (2 * d) 45 = 1 :=
          gcd_two_mul_of_odd_t3 (by omega) (Nat.Coprime.mul_right hcop_d5 hcop_d9)
        rcases exists_Z_mod_eq_t3 (r2 := (7 * q2 * p) % (2 * d)) (d := d) (L := 45) (by omega) hcop_2dL with ⟨Z, hZ45, hZmod⟩
        have hm0_ge10 : 10 ≤ (7 * q2 * p) / (2 * d) := by omega
        have hTs : ∀ t ∈ [1, 3, 5], t ∣ 45 ∧ 1 ≤ t ∧ t ≤ B ∧ t ≤ 40 ∧ 2 * t ≤ (7 * q2 * p) / (2 * d) ∧
            t / 2 + (7 * q2 * p) / (2 * d) ≤ B ∧ Nat.gcd t (7 * q2 * p) = 1 := by
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨⟨45, rfl⟩, by omega, by omega, by omega, by omega, by omega, Nat.gcd_one_left _⟩
          · exact ⟨⟨15, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
              ⟨by omega, hmod_ne0_sm q2 11 3 hq2 hq2_11 (by decide), hmod_ne0_sm p 11 3 hp (by omega) (by decide)⟩⟩
          · exact ⟨⟨9, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
              ⟨by omega, hmod_ne0_sm q2 11 5 hq2 hq2_11 (by decide), hmod_ne0_sm p 11 5 hp (by omega) (by decide)⟩⟩
        have hTl : ∀ t ∈ [9], t ∣ 45 ∧ 1 ≤ t ∧ t ≤ B ∧ t ≤ 80 ∧ t ≤ (7 * q2 * p) / (2 * d) ∧
            t / 2 + (7 * q2 * p) / (2 * d) ≤ B ∧ Nat.gcd t (7 * q2 * p) = 1 := by
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst ht
          exact ⟨⟨5, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
            ⟨by omega, hmod_ne0_sm q2 11 9 hq2 hq2_11 (by decide), hmod_ne0_sm p 11 9 hp (by omega) (by decide)⟩⟩
        have hchkZ := List.all_eq_true.mp check3bI_q1_7_ok Z (List.mem_range.mpr hZ45)
        have hr1_mem : (((7 * q2 * p) / (2 * d) + 270) % 7) ∈ List.range 7 := List.mem_range.mpr (Nat.mod_lt _ (by omega))
        have ht := List.all_eq_true.mp hchkZ _ hr1_mem
        rcases hasSmoothTripleT3_spec ht with ⟨a1, b1, c1', ha, hb, hc, hab, hbc, s1, s2, s3⟩
        rw [List.mem_filter] at ha hb hc
        simp only [bne_iff_ne, ne_eq] at ha hb hc
        have hge71_all := List.all_eq_true.mp check3bI_ge71_ok Z (List.mem_range.mpr hZ45)
        have ha71 : 71 ≤ a1 := decide_eq_true_eq.mp (List.all_eq_true.mp hge71_all a1 ha.1)
        have hb71 : 71 ≤ b1 := decide_eq_true_eq.mp (List.all_eq_true.mp hge71_all b1 hb.1)
        have hc71 : 71 ≤ c1' := decide_eq_true_eq.mp (List.all_eq_true.mp hge71_all c1' hc.1)
        have ha_v := (List.mem_filter.mp ha.1).2; have hb_v := (List.mem_filter.mp hb.1).2; have hc_v := (List.mem_filter.mp hc.1).2
        have hm_mod7 : ∀ idx, 71 ≤ idx → ((((7 * q2 * p) / (2 * d) + 270) % 7) + idx) % 7 ≠ 0 →
            ((7 * q2 * p) / (2 * d) + idx - 80) % 7 ≠ 0 := by
          intro idx h71 hne h0; apply hne
          have hdm7 := Nat.div_add_mod ((7 * q2 * p) / (2 * d) + 270) 7
          omega
        have hs1 : ((7 * q2 * p) / (2 * d) + b1 - 80) - ((7 * q2 * p) / (2 * d) + a1 - 80) = b1 - a1 := by omega
        have hs2 : ((7 * q2 * p) / (2 * d) + c1' - 80) - ((7 * q2 * p) / (2 * d) + b1 - 80) = c1' - b1 := by omega
        have hs3 : ((7 * q2 * p) / (2 * d) + c1' - 80) - ((7 * q2 * p) / (2 * d) + a1 - 80) = c1' - a1 := by omega
        rcases exists_coprime_of_smooth_triple (q1 := 7) (q2 := q2) (p := p) (lo := 11)
            (a := (7 * q2 * p) / (2 * d) + a1 - 80) (b := (7 * q2 * p) / (2 * d) + b1 - 80) (c := (7 * q2 * p) / (2 * d) + c1' - 80)
            hq2 hp hq2_11 (by omega) (by omega) (by omega)
            (hm_mod7 a1 ha71 ha.2) (hm_mod7 b1 hb71 hb.2) (hm_mod7 c1' hc71 hc.2)
            (by rw [hs1]; exact s1) (by rw [hs2]; exact s2) (by rw [hs3]; exact s3) with h | h | h
        · exact hwin_idx [1, 3, 5] [9] false 45 Z a1 hTs hTl (by simp) hZmod ha_v h.1 h.2.1 h.2.2
        · exact hwin_idx [1, 3, 5] [9] false 45 Z b1 hTs hTl (by simp) hZmod hb_v h.1 h.2.1 h.2.2
        · exact hwin_idx [1, 3, 5] [9] false 45 Z c1' hTs hTl (by simp) hZmod hc_v h.1 h.2.1 h.2.2
      · have hq1_11 : 11 ≤ q1 := by
          have h9 : q1 ≠ 9 := fun h => by subst h; have := hq1.2 3 ⟨3, rfl⟩; omega
          omega
        have hB28 : 28 ≤ B := by simp [h3, h5, h7] at hB_ge_min; exact hB_ge_min
        have hcop_d3 : Nat.gcd d 3 = 1 := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega)
          ((coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hmod_ne0_sm q1 11 3 hq1 hq1_11 (by decide), hmod_ne0_sm q2 11 3 hq2 (by omega) (by decide), hmod_ne0_sm p 11 3 hp (by omega) (by decide)⟩)
        have hcop_d5 : Nat.gcd d 5 = 1 := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega)
          ((coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hmod_ne0_sm q1 11 5 hq1 hq1_11 (by decide), hmod_ne0_sm q2 11 5 hq2 (by omega) (by decide), hmod_ne0_sm p 11 5 hp (by omega) (by decide)⟩)
        have hcop_d7 : Nat.gcd d 7 = 1 := coprime_d_w_of_stripped_t3 hq1 hq2 hp hstrip (by omega) (by omega)
          ((coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hmod_ne0_sm q1 11 7 hq1 hq1_11 (by decide), hmod_ne0_sm q2 11 7 hq2 (by omega) (by decide), hmod_ne0_sm p 11 7 hp (by omega) (by decide)⟩)
        have hcop_2dL : Nat.gcd (2 * d) 105 = 1 :=
          gcd_two_mul_of_odd_t3 (by omega) (Nat.Coprime.mul_right hcop_d3 (Nat.Coprime.mul_right hcop_d5 hcop_d7))
        rcases exists_Z_mod_eq_t3 (r2 := (q1 * q2 * p) % (2 * d)) (d := d) (L := 105) (by omega) hcop_2dL with ⟨Z, hZ105, hZmod⟩
        have hm0_ge14 : 14 ≤ (q1 * q2 * p) / (2 * d) := by omega
        have hTs : ∀ t ∈ [1, 3, 5, 7], t ∣ 105 ∧ 1 ≤ t ∧ t ≤ B ∧ t ≤ 40 ∧ 2 * t ≤ (q1 * q2 * p) / (2 * d) ∧
            t / 2 + (q1 * q2 * p) / (2 * d) ≤ B ∧ Nat.gcd t (q1 * q2 * p) = 1 := by
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact ⟨⟨105, rfl⟩, by omega, by omega, by omega, by omega, by omega, Nat.gcd_one_left _⟩
          · exact ⟨⟨35, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
              ⟨hmod_ne0_sm q1 11 3 hq1 hq1_11 (by decide), hmod_ne0_sm q2 11 3 hq2 (by omega) (by decide), hmod_ne0_sm p 11 3 hp (by omega) (by decide)⟩⟩
          · exact ⟨⟨21, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
              ⟨hmod_ne0_sm q1 11 5 hq1 hq1_11 (by decide), hmod_ne0_sm q2 11 5 hq2 (by omega) (by decide), hmod_ne0_sm p 11 5 hp (by omega) (by decide)⟩⟩
          · exact ⟨⟨15, rfl⟩, by omega, by omega, by omega, by omega, by omega, (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr
              ⟨hmod_ne0_sm q1 11 7 hq1 hq1_11 (by decide), hmod_ne0_sm q2 11 7 hq2 (by omega) (by decide), hmod_ne0_sm p 11 7 hp (by omega) (by decide)⟩⟩
        have hchkZ := List.all_eq_true.mp check3bI_q1_ge11_ok Z (List.mem_range.mpr hZ105)
        rcases hasSmoothQuadT3_spec hchkZ with ⟨a1, b1, c1', d1, ha, hb, hc, hd', hab, hbc, hcd, sab, sac, sad, sbc, sbd, scd⟩
        have hge67_all := List.all_eq_true.mp check3bI_ge67_ok Z (List.mem_range.mpr hZ105)
        have ha67 : 67 ≤ a1 := decide_eq_true_eq.mp (List.all_eq_true.mp hge67_all a1 ha)
        have hb67 : 67 ≤ b1 := decide_eq_true_eq.mp (List.all_eq_true.mp hge67_all b1 hb)
        have hc67 : 67 ≤ c1' := decide_eq_true_eq.mp (List.all_eq_true.mp hge67_all c1' hc)
        have hd67 : 67 ≤ d1 := decide_eq_true_eq.mp (List.all_eq_true.mp hge67_all d1 hd')
        have ha_v := (List.mem_filter.mp ha).2; have hb_v := (List.mem_filter.mp hb).2
        have hc_v := (List.mem_filter.mp hc).2; have hd_v := (List.mem_filter.mp hd').2
        have hs1 : ((q1 * q2 * p) / (2 * d) + b1 - 80) - ((q1 * q2 * p) / (2 * d) + a1 - 80) = b1 - a1 := by omega
        have hs2 : ((q1 * q2 * p) / (2 * d) + c1' - 80) - ((q1 * q2 * p) / (2 * d) + a1 - 80) = c1' - a1 := by omega
        have hs3 : ((q1 * q2 * p) / (2 * d) + d1 - 80) - ((q1 * q2 * p) / (2 * d) + a1 - 80) = d1 - a1 := by omega
        have hs4 : ((q1 * q2 * p) / (2 * d) + c1' - 80) - ((q1 * q2 * p) / (2 * d) + b1 - 80) = c1' - b1 := by omega
        have hs5 : ((q1 * q2 * p) / (2 * d) + d1 - 80) - ((q1 * q2 * p) / (2 * d) + b1 - 80) = d1 - b1 := by omega
        have hs6 : ((q1 * q2 * p) / (2 * d) + d1 - 80) - ((q1 * q2 * p) / (2 * d) + c1' - 80) = d1 - c1' := by omega
        rcases exists_coprime_of_smooth_quad (lo := 11)
            (a := (q1 * q2 * p) / (2 * d) + a1 - 80) (b := (q1 * q2 * p) / (2 * d) + b1 - 80)
            (c := (q1 * q2 * p) / (2 * d) + c1' - 80) (d := (q1 * q2 * p) / (2 * d) + d1 - 80)
            hq1 hq2 hp hq1_11 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rw [hs1]; exact sab) (by rw [hs2]; exact sac) (by rw [hs3]; exact sad)
            (by rw [hs4]; exact sbc) (by rw [hs5]; exact sbd) (by rw [hs6]; exact scd) with h | h | h | h
        · exact hwin_idx [1, 3, 5, 7] [] false 105 Z a1 hTs (by simp) (by simp) hZmod ha_v h.1 h.2.1 h.2.2
        · exact hwin_idx [1, 3, 5, 7] [] false 105 Z b1 hTs (by simp) (by simp) hZmod hb_v h.1 h.2.1 h.2.2
        · exact hwin_idx [1, 3, 5, 7] [] false 105 Z c1' hTs (by simp) (by simp) hZmod hc_v h.1 h.2.1 h.2.2
        · exact hwin_idx [1, 3, 5, 7] [] false 105 Z d1 hTs (by simp) (by simp) hZmod hd_v h.1 h.2.1 h.2.2

/-- **Complete 3-Prime Negative-Branch `4 * u` Solver** (`B + 1` prime, `p < B + 1 ≤ 4 * q1 * q2`). -/
theorem solve_neg_M1_3u_three_primes_four {q1 q2 p B a : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hB12 : 12 ≤ B) (hBp : IsPrime (B + 1)) (hp_lt_Bp1 : p < B + 1) (hBp1_le : B + 1 ≤ 4 * q1 * q2)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (ha_cop : Nat.gcd a (q1 * q2 * p) = 1) :
    ∀ d g0 c1, 1 ≤ d → (B + 1) * d ≤ 3 * (q1 * q2 * p) →
      IsStabilizer (q1 * q2 * p) g0 → (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p) →
      ∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p) := by
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  have hpo := odd_of_prime_ge3_t3 hp (by omega)
  have hu_odd : (q1 * q2 * p) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod q1 q2, hq1o, hq2o, hpo]
  have hu3 : 3 ≤ q1 * q2 * p := by
    have : 3 * 5 * 7 ≤ q1 * q2 * p := Nat.mul_le_mul (Nat.mul_le_mul hq1_3 (by omega)) (by omega)
    omega
  have hB_lt_u : B + 1 < q1 * q2 * p := by
    have hp5 : 5 ≤ p := by omega
    have : q1 * q2 * 4 < q1 * q2 * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
    rw [Nat.mul_comm (q1 * q2) 4, ← Nat.mul_assoc] at this; omega
  have hmain : ∀ n d g0 c1, d ≤ n → 1 ≤ d → (B + 1) * d ≤ 3 * (q1 * q2 * p) →
      IsStabilizer (q1 * q2 * p) g0 → (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p) →
      ∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p) := by
    intro n
    induction n with
    | zero => intro d _ _ _ hle hd1; omega
    | succ m ih =>
      intro d g0 c1 hle hd1 hBd_le hst_g0 hx
      -- First verify gcd(d, u) = 1 from (g0 * a) % u + d = c1 * u
      have hd_cop : Nat.gcd d (q1 * q2 * p) = 1 := by
        have hga_cop : Nat.gcd ((g0 * a) % (q1 * q2 * p)) (q1 * q2 * p) = 1 := by
          have h1 : Nat.gcd (g0 * a) (q1 * q2 * p) = 1 := gcd_mul_eq_one_t3 hst_g0.2.2.1 ha_cop
          rw [Nat.gcd_comm, Nat.gcd_rec] at h1; exact h1
        have hg_dvd : Nat.gcd d (q1 * q2 * p) ∣ (g0 * a) % (q1 * q2 * p) := by
          have h1 : Nat.gcd d (q1 * q2 * p) ∣ d := Nat.gcd_dvd_left _ _
          have h2 : Nat.gcd d (q1 * q2 * p) ∣ c1 * (q1 * q2 * p) :=
            Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ c1)
          rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
          refine ⟨k2 - k1, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega
        have hg_le : Nat.gcd d (q1 * q2 * p) ∣ Nat.gcd ((g0 * a) % (q1 * q2 * p)) (q1 * q2 * p) :=
          Nat.dvd_gcd hg_dvd (Nat.gcd_dvd_right _ _)
        rw [hga_cop] at hg_le
        exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg_le) (Nat.pos_of_ne_zero fun h0 => by
          have := Nat.gcd_eq_zero_iff.mp h0; omega)
      -- Strip factor 2 if d is even
      by_cases hd_even : d % 2 = 0
      · have hst2 : IsStabilizer (q1 * q2 * p) 2 := isStabilizer_two hu3 hu_odd
        rcases neg_strip_factor_t3 hu3 hd1 (by omega) hst_g0 hst2 hx (Nat.dvd_of_mod_eq_zero hd_even)
          with ⟨d', g', c', hd'1, hd'lt, hst_g', hx'⟩
        have hBd' : (B + 1) * d' ≤ 3 * (q1 * q2 * p) :=
          Nat.le_trans (Nat.mul_le_mul_left (B + 1) (by omega)) hBd_le
        exact ih d' g' c' (by omega) hd'1 hBd' hst_g' hx'
      · have hd_odd : d % 2 = 1 := by omega
        -- Strip any stabilizer divisor s in [2, B]
        by_cases hdiv : ∃ s, 2 ≤ s ∧ s ≤ B ∧ Nat.gcd s (q1 * q2 * p) = 1 ∧ s ∣ d
        · rcases hdiv with ⟨s, hs2, hsB, hscop, hsdvd⟩
          have hst_s := hstab s (by omega) hsB hscop
          rcases neg_strip_factor_t3 hu3 hd1 hs2 hst_g0 hst_s hx hsdvd with ⟨d', g', c', hd'1, hd'lt, hst_g', hx'⟩
          have hBd' : (B + 1) * d' ≤ 3 * (q1 * q2 * p) :=
            Nat.le_trans (Nat.mul_le_mul_left (B + 1) (by omega)) hBd_le
          exact ih d' g' c' (by omega) hd'1 hBd' hst_g' hx'
        · have hstrip : ∀ s, 2 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → ¬ (s ∣ d) :=
            fun s h1 h2 h3 h4 => hdiv ⟨s, h1, h2, h3, h4⟩
          -- Case A vs Case B
          by_cases hCaseA : q1 * q2 * p ≤ (B + 1) * d
          · have hd_ge2 : 2 ≤ d := by
              by_cases h1 : d = 1
              · rw [h1, Nat.mul_one] at hCaseA; omega
              · omega
            have hr0_pos : 1 ≤ (q1 * q2 * p) % d := by
              by_cases h0 : (q1 * q2 * p) % d = 0
              · exfalso
                have hdvd : d ∣ q1 * q2 * p := Nat.dvd_of_mod_eq_zero h0
                have hg : d ∣ Nat.gcd d (q1 * q2 * p) := Nat.dvd_gcd (Nat.dvd_refl d) hdvd
                rw [hd_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
              · omega
            rcases solve_caseA_t3 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hu_odd hu3 hB12 hBp hB_lt_u
                hstab hst_g0 hx hd1 hd_odd hr0_pos hCaseA hBd_le with hwin | ⟨d', g', c', hd'1, hd'lt, hst_g', hx'⟩
            · exact hwin
            · have hBd' : (B + 1) * d' ≤ 3 * (q1 * q2 * p) :=
                Nat.le_trans (Nat.mul_le_mul_left (B + 1) (by omega)) hBd_le
              exact ih d' g' c' (by omega) hd'1 hBd' hst_g' hx'
          · have hBd_lt : (B + 1) * d < q1 * q2 * p := by omega
            -- Case B: Small B vs Large B
            by_cases hSmallB : B < (if q1 = 3 then 154 else if q1 = 5 then 140 else if q1 = 7 then 20 else 28)
            · exact solve_caseB_smallB_t3 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hu3 hB12 hBp hp_lt_Bp1
                hBp1_le hSmallB hstab hst_g0 hx hd1 hd_odd hd_cop hstrip hBd_lt
            · have hB_ge_min : (if q1 = 3 then 156 else if q1 = 5 then 140 else if q1 = 7 then 20 else 28) ≤ B := by
                by_cases h3 : q1 = 3
                · subst h3; simp at hSmallB ⊢
                  have h154 : B ≠ 154 := fun h => by subst h; have := hBp.2 5 ⟨31, rfl⟩; omega
                  have h155 : B ≠ 155 := fun h => by subst h; have := hBp.2 2 ⟨78, rfl⟩; omega
                  omega
                · by_cases h5 : q1 = 5
                  · subst h5; simp at hSmallB ⊢; exact hSmallB
                  · by_cases h7 : q1 = 7
                    · subst h7; simp at hSmallB ⊢; exact hSmallB
                    · simp [h3, h5, h7] at hSmallB ⊢; exact hSmallB
              by_cases hZ1 : 2 * (B + 1) * d < q1 * q2 * p
              · exact solve_caseB_zone1_t3 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hu_odd hu3
                  hBp hp_lt_Bp1 hBp1_le hB_ge_min hstab hst_g0 hx hd1 hstrip hZ1
              · by_cases h3bII : 3 * (B + 1) * d < 2 * (q1 * q2 * p)
                · have h4Bd : 2 * (q1 * q2 * p) ≤ 4 * (B + 1) * d := by
                    have h1 := Nat.mul_le_mul_left 2 (show q1 * q2 * p ≤ 2 * (B + 1) * d by omega)
                    rw [← Nat.mul_assoc 2 (2 * (B + 1)) d, ← Nat.mul_assoc 2 2 (B + 1)] at h1; exact h1
                  exact solve_caseB_3bII_t3 hq1 hq1_3 hq2 h12 hp h23 hu_odd hu3 hBp1_le hB_ge_min
                    hstab hst_g0 hx hd1 hstrip h3bII h4Bd
                · rcases solve_caseB_3bI_t3 hq1 hq1_3 hq2 h12 hp h23 hu_odd hu3 hBp hBp1_le hB_ge_min
                      hstab hst_g0 hx hd1 hstrip hBd_lt (by omega) with hwin | ⟨d', g', c', hd'1, hd'lt, hst_g', hx'⟩
                  · exact hwin
                  · have hBd' : (B + 1) * d' ≤ 3 * (q1 * q2 * p) :=
                      Nat.le_trans (Nat.mul_le_mul_left (B + 1) (by omega)) hBd_le
                    exact ih d' g' c' (by omega) hd'1 hBd' hst_g' hx'
  intro d g0 c1 hd1 hBd_le hst_g0 hx
  exact hmain d d g0 c1 (Nat.le_refl d) hd1 hBd_le hst_g0 hx

/-! ## Section 2D: 3-Prime Negative-Branch `(27 / 8) * u` Solver (`d = 1`) -/

/-- For `d = 1`, a single odd `w` coprime to `u` with `3 * w ≤ B + 1`, `9 * w < u`,
    and `8 * (B + 1) ≤ 27 * w` gives a positive `(27 / 8) * u` win. -/
private theorem odd_w_five_stabs_d1_t3 {q1 q2 p B a g0 c1 w : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + 1 = c1 * (q1 * q2 * p))
    (hw2 : 2 ≤ w) (hwB : w ≤ B) (hw_odd : w % 2 = 1)
    (hw1 : w % q1 ≠ 0) (hw2' : w % q2 ≠ 0) (hwp : w % p ≠ 0)
    (h3w : 3 * w ≤ B + 1) (h9w : 9 * w ≤ q1 * q2 * p)
    (h8B : 8 * (B + 1) ≤ 27 * w) :
    ∃ g, IsStabilizer (q1 * q2 * p) g ∧ 8 * (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 27 * (q1 * q2 * p) := by
  let u := q1 * q2 * p
  have hw_cop : Nat.gcd w u = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hw1, hw2', hwp⟩
  have hst_w : IsStabilizer u w := hstab w (by omega) hwB hw_cop
  have hst2 : IsStabilizer u 2 := isStabilizer_two hu3 hu_odd
  have hst4 : IsStabilizer u 4 := by
    have := isStabilizer_pow_two_t3 hu3 hu_odd 2 (by omega)
    simpa using this
  let k0 := u % w
  have hk0_lt : k0 < w := Nat.mod_lt u (by omega)
  have hk0_1 : 1 ≤ k0 := by
    by_cases h0 : k0 = 0
    · exfalso
      have hd : w ∣ u := Nat.dvd_of_mod_eq_zero h0
      have hg : w ∣ Nat.gcd w u := Nat.dvd_gcd (Nat.dvd_refl w) hd
      rw [hw_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    · omega
  have hwin_j : ∀ j, j < 9 → (j ≤ 2 ∨ (j ≤ 5 ∧ (k0 + j * w) % 2 = 0) ∨ (k0 + j * w) % 4 = 0) →
      (k0 + j * w) % q1 ≠ 0 → (k0 + j * w) % q2 ≠ 0 → (k0 + j * w) % p ≠ 0 →
      ∃ g, IsStabilizer u g ∧ 8 * (B + 1) * ((g * a) % u) ≤ 27 * u := by
    intro j hj hpar h1 h2 h3
    let k := k0 + j * w
    have hk_lt_u : k < u := by
      have : j * w ≤ 8 * w := Nat.mul_le_mul_right w (by omega)
      omega
    have hk_cop : Nat.gcd k u = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨h1, h2, h3⟩
    have hst_k : IsStabilizer u k := by
      rcases hpar with hj2 | ⟨hj5, hev2⟩ | hev4
      · have hkB : k ≤ B := by
          have : j * w ≤ 2 * w := Nat.mul_le_mul_right w hj2
          omega
        exact hstab k (by omega) hkB hk_cop
      · let m := k / 2
        have h2m : 2 * m = k := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev2)
        have hmB : m ≤ B := by
          have : j * w ≤ 5 * w := Nat.mul_le_mul_right w hj5
          omega
        have hm_cop : Nat.gcd m u = 1 := by
          have hdvd : m ∣ k := ⟨2, by omega⟩
          have hg : Nat.gcd m u ∣ Nat.gcd k u := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left m u) hdvd) (Nat.gcd_dvd_right m u)
          rw [hk_cop] at hg
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) (Nat.pos_of_ne_zero fun hz => by
            have := Nat.gcd_eq_zero_iff.mp hz; omega)
        rw [← h2m]
        exact isStabilizer_mul_lt_t3 (by omega) hst2 (hstab m (by omega) hmB hm_cop) (by omega)
      · let m := k / 4
        have h4m : 4 * m = k := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev4)
        have hmB : m ≤ B := by
          have : j * w ≤ 8 * w := Nat.mul_le_mul_right w (by omega)
          omega
        have hm_cop : Nat.gcd m u = 1 := by
          have hdvd : m ∣ k := ⟨4, by omega⟩
          have hg : Nat.gcd m u ∣ Nat.gcd k u := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left m u) hdvd) (Nat.gcd_dvd_right m u)
          rw [hk_cop] at hg
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) (Nat.pos_of_ne_zero fun hz => by
            have := Nat.gcd_eq_zero_iff.mp hz; omega)
        rw [← h4m]
        exact isStabilizer_mul_lt_t3 (by omega) hst4 (hstab m (by omega) hmB hm_cop) (by omega)
    have hkd_lt : k * 1 < u := by rw [Nat.mul_one]; exact hk_lt_u
    have hdvd_w : w ∣ (u - k * 1) := by
      rw [Nat.mul_one]
      apply dvd_sub_of_mod_eq_t3 (by omega) hk_lt_u
      change (u % w + j * w) % w = u % w
      rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hbound : 8 * (B + 1) * ((u - k * 1) / w) ≤ 27 * u := by
      have hy_le : w * ((u - k * 1) / w) ≤ u := by
        have := Nat.mul_div_le (u - k * 1) w; omega
      have hmul : w * (8 * (B + 1) * ((u - k * 1) / w)) ≤ w * (27 * u) := by
        calc w * (8 * (B + 1) * ((u - k * 1) / w))
            = (8 * (B + 1)) * (w * ((u - k * 1) / w)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm w (8 * (B + 1)), Nat.mul_assoc]
          _ ≤ (27 * w) * u := Nat.mul_le_mul h8B hy_le
          _ = w * (27 * u) := by rw [Nat.mul_comm 27 w, Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    exact neg_pos_win_t3 hu3 (by omega) (by omega) hst_g0 hst_k hst_w hx hkd_lt hdvd_w hbound
  have hnot_both : ∀ q, IsPrime q → w % q ≠ 0 → ∀ j1 j2, j1 < j2 → j2 - j1 < q →
      (k0 + j1 * w) % q = 0 → (k0 + j2 * w) % q = 0 → False := by
    intro q hq hwq j1 j2 hlt hdiff h1 h2
    have hnd : ¬ (q ∣ (k0 + j2 * w) - (k0 + j1 * w)) := by
      intro hd
      have heq : (k0 + j2 * w) - (k0 + j1 * w) = (j2 - j1) * w := by
        rw [Nat.sub_mul]
        have : j1 * w ≤ j2 * w := Nat.mul_le_mul_right w (by omega)
        omega
      rw [heq] at hd
      have hcop_qw : Nat.Coprime q w := by
        rcases hq.2 _ (Nat.gcd_dvd_left q w) with ha | hb
        · exact ha
        · exfalso; have hd2 := Nat.gcd_dvd_right q w; rw [hb] at hd2
          exact hwq (Nat.mod_eq_zero_of_dvd hd2)
      have hdj := Nat.Coprime.dvd_of_dvd_mul_right hcop_qw hd
      have := Nat.le_of_dvd (by omega) hdj; omega
    have hlt2 : k0 + j1 * w < k0 + j2 * w := by
      have : j1 * w < j2 * w := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      omega
    exact not_both_mod_zero_of_not_dvd hlt2 hnd h1 h2
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  have hpo := odd_of_prime_ge3_t3 hp (by omega)
  have hq2_7 : 7 ≤ q2 := by
    by_cases h5 : 5 ≤ q1
    · omega
    · have h3 : q1 = 3 := by omega
      subst h3
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
  have hp_11 : 11 ≤ p := by
    have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
    omega
  have hpick3 : ∀ a1 a2 a3, a1 < a2 → a2 < a3 → a3 < 9 → a3 - a1 < q2 →
      (a1 ≤ 2 ∨ (a1 ≤ 5 ∧ (k0 + a1 * w) % 2 = 0) ∨ (k0 + a1 * w) % 4 = 0) →
      (a2 ≤ 2 ∨ (a2 ≤ 5 ∧ (k0 + a2 * w) % 2 = 0) ∨ (k0 + a2 * w) % 4 = 0) →
      (a3 ≤ 2 ∨ (a3 ≤ 5 ∧ (k0 + a3 * w) % 2 = 0) ∨ (k0 + a3 * w) % 4 = 0) →
      (k0 + a1 * w) % q1 ≠ 0 → (k0 + a2 * w) % q1 ≠ 0 → (k0 + a3 * w) % q1 ≠ 0 →
      ∃ g, IsStabilizer u g ∧ 8 * (B + 1) * ((g * a) % u) ≤ 27 * u := by
    intro a1 a2 a3 h12' h23' ha3 hdiam p1 p2 p3 c1' c2' c3'
    by_cases h1q2 : (k0 + a1 * w) % q2 = 0
    · have h2q2 : (k0 + a2 * w) % q2 ≠ 0 := fun h => hnot_both q2 hq2 hw2' a1 a2 h12' (by omega) h1q2 h
      have h3q2 : (k0 + a3 * w) % q2 ≠ 0 := fun h => hnot_both q2 hq2 hw2' a1 a3 (by omega) hdiam h1q2 h
      by_cases h2p : (k0 + a2 * w) % p = 0
      · have h3p : (k0 + a3 * w) % p ≠ 0 := fun h => hnot_both p hp hwp a2 a3 h23' (by omega) h2p h
        exact hwin_j a3 ha3 p3 c3' h3q2 h3p
      · exact hwin_j a2 (by omega) p2 c2' h2q2 h2p
    · by_cases h1p : (k0 + a1 * w) % p = 0
      · have h2p : (k0 + a2 * w) % p ≠ 0 := fun h => hnot_both p hp hwp a1 a2 h12' (by omega) h1p h
        have h3p : (k0 + a3 * w) % p ≠ 0 := fun h => hnot_both p hp hwp a1 a3 (by omega) (by omega) h1p h
        by_cases h2q2 : (k0 + a2 * w) % q2 = 0
        · have h3q2 : (k0 + a3 * w) % q2 ≠ 0 := fun h => hnot_both q2 hq2 hw2' a2 a3 h23' (by omega) h2q2 h
          exact hwin_j a3 ha3 p3 c3' h3q2 h3p
        · exact hwin_j a2 (by omega) p2 c2' h2q2 h2p
      · exact hwin_j a1 (by omega) p1 c1' h1q2 h1p
  by_cases hk0_odd : k0 % 2 = 1
  · have hp0 : 0 ≤ 2 ∨ (0 ≤ 5 ∧ (k0 + 0 * w) % 2 = 0) ∨ (k0 + 0 * w) % 4 = 0 := Or.inl (by omega)
    have hp1 : 1 ≤ 2 ∨ (1 ≤ 5 ∧ (k0 + 1 * w) % 2 = 0) ∨ (k0 + 1 * w) % 4 = 0 := Or.inl (by omega)
    have hp2 : 2 ≤ 2 ∨ (2 ≤ 5 ∧ (k0 + 2 * w) % 2 = 0) ∨ (k0 + 2 * w) % 4 = 0 := Or.inl (by omega)
    have hp3 : 3 ≤ 2 ∨ (3 ≤ 5 ∧ (k0 + 3 * w) % 2 = 0) ∨ (k0 + 3 * w) % 4 = 0 := Or.inr (Or.inl ⟨by omega, by omega⟩)
    have hp5 : 5 ≤ 2 ∨ (5 ≤ 5 ∧ (k0 + 5 * w) % 2 = 0) ∨ (k0 + 5 * w) % 4 = 0 := Or.inr (Or.inl ⟨by omega, by omega⟩)
    by_cases h0 : (k0 + 0 * w) % q1 = 0
    · have h1 : (k0 + 1 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 0 1 (by omega) (by omega) h0 h
      have h2 : (k0 + 2 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 0 2 (by omega) (by omega) h0 h
      by_cases h3 : (k0 + 3 * w) % q1 = 0
      · have h5 : (k0 + 5 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 3 5 (by omega) (by omega) h3 h
        exact hpick3 1 2 5 (by omega) (by omega) (by omega) (by omega) hp1 hp2 hp5 h1 h2 h5
      · exact hpick3 1 2 3 (by omega) (by omega) (by omega) (by omega) hp1 hp2 hp3 h1 h2 h3
    · by_cases h1 : (k0 + 1 * w) % q1 = 0
      · have h2 : (k0 + 2 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 1 2 (by omega) (by omega) h1 h
        have h3 : (k0 + 3 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 1 3 (by omega) (by omega) h1 h
        exact hpick3 0 2 3 (by omega) (by omega) (by omega) (by omega) hp0 hp2 hp3 h0 h2 h3
      · by_cases h2 : (k0 + 2 * w) % q1 = 0
        · have h3 : (k0 + 3 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 2 3 (by omega) (by omega) h2 h
          exact hpick3 0 1 3 (by omega) (by omega) (by omega) (by omega) hp0 hp1 hp3 h0 h1 h3
        · exact hpick3 0 1 2 (by omega) (by omega) (by omega) (by omega) hp0 hp1 hp2 h0 h1 h2
  · have hk0_even : k0 % 2 = 0 := by omega
    have hp0 : 0 ≤ 2 ∨ (0 ≤ 5 ∧ (k0 + 0 * w) % 2 = 0) ∨ (k0 + 0 * w) % 4 = 0 := Or.inl (by omega)
    have hp1 : 1 ≤ 2 ∨ (1 ≤ 5 ∧ (k0 + 1 * w) % 2 = 0) ∨ (k0 + 1 * w) % 4 = 0 := Or.inl (by omega)
    have hp2 : 2 ≤ 2 ∨ (2 ≤ 5 ∧ (k0 + 2 * w) % 2 = 0) ∨ (k0 + 2 * w) % 4 = 0 := Or.inl (by omega)
    have hp4 : 4 ≤ 2 ∨ (4 ≤ 5 ∧ (k0 + 4 * w) % 2 = 0) ∨ (k0 + 4 * w) % 4 = 0 := Or.inr (Or.inl ⟨by omega, by omega⟩)
    -- If k0 % 4 == 2, then (k0 + 6 * w) % 4 == 0; if k0 % 4 == 0, then (k0 + 8 * w) % 4 == 0!
    -- Notice: for q1 >= 5, only 4 elements {0, 1, 2, 4} suffice since at most 1 is div by q1!
    -- For q1 == 3, q2 >= 11, so diameter <= 8 < 11 <= q2!
    by_cases hq1_ge5 : 5 ≤ q1
    · by_cases h0 : (k0 + 0 * w) % q1 = 0
      · have h1 : (k0 + 1 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 0 1 (by omega) (by omega) h0 h
        have h2 : (k0 + 2 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 0 2 (by omega) (by omega) h0 h
        have h4 : (k0 + 4 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 0 4 (by omega) (by omega) h0 h
        exact hpick3 1 2 4 (by omega) (by omega) (by omega) (by omega) hp1 hp2 hp4 h1 h2 h4
      · by_cases h1 : (k0 + 1 * w) % q1 = 0
        · have h2 : (k0 + 2 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 1 2 (by omega) (by omega) h1 h
          have h4 : (k0 + 4 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 1 4 (by omega) (by omega) h1 h
          exact hpick3 0 2 4 (by omega) (by omega) (by omega) (by omega) hp0 hp2 hp4 h0 h2 h4
        · by_cases h2 : (k0 + 2 * w) % q1 = 0
          · have h4 : (k0 + 4 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 2 4 (by omega) (by omega) h2 h
            exact hpick3 0 1 4 (by omega) (by omega) (by omega) (by omega) hp0 hp1 hp4 h0 h1 h4
          · exact hpick3 0 1 2 (by omega) (by omega) (by omega) (by omega) hp0 hp1 hp2 h0 h1 h2
    · have hq1_3' : q1 = 3 := by omega
      subst hq1_3'
      have hq2_11 : 11 ≤ q2 := by
        have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
        omega
      by_cases hk0_4 : k0 % 4 = 2
      · have hp6 : 6 ≤ 2 ∨ (6 ≤ 5 ∧ (k0 + 6 * w) % 2 = 0) ∨ (k0 + 6 * w) % 4 = 0 := Or.inr (Or.inr (by omega))
        by_cases h0 : (k0 + 0 * w) % 3 = 0
        · have h1 : (k0 + 1 * w) % 3 ≠ 0 := fun h => hnot_both 3 hq1 hw1 0 1 (by omega) (by omega) h0 h
          have h2 : (k0 + 2 * w) % 3 ≠ 0 := fun h => hnot_both 3 hq1 hw1 0 2 (by omega) (by omega) h0 h
          have h4 : (k0 + 4 * w) % 3 ≠ 0 := fun h => hnot_both 3 hq1 hw1 1 4 (by omega) (by omega) (by omega) h
          -- Wait: if (k0 + 0*w)%3 == 0, then (k0 + 4*w)%3 != 0 directly since 4 % 3 == 1!
          have h4' : (k0 + 4 * w) % 3 ≠ 0 := by
            intro h; apply hnot_both 3 hq1 hw1 0 1 (by omega) (by omega) h0
            have : (k0 + 4 * w) % 3 = (k0 + 1 * w) % 3 := by omega
            omega
          exact hpick3 1 2 4 (by omega) (by omega) (by omega) (by omega) hp1 hp2 hp4 h1 h2 h4'
        · by_cases h1 : (k0 + 1 * w) % 3 = 0
          · have h2 : (k0 + 2 * w) % 3 ≠ 0 := fun h => hnot_both 3 hq1 hw1 1 2 (by omega) (by omega) h1 h
            have h6 : (k0 + 6 * w) % 3 ≠ 0 := by
              intro h; apply hnot_both 3 hq1 hw1 0 1 (by omega) (by omega) _ h1
              have : (k0 + 6 * w) % 3 = (k0 + 0 * w) % 3 := by omega
              omega
            exact hpick3 0 2 6 (by omega) (by omega) (by omega) (by omega) hp0 hp2 hp6 h0 h2 h6
          · by_cases h2 : (k0 + 2 * w) % 3 = 0
            · have h4 : (k0 + 4 * w) % 3 ≠ 0 := fun h => hnot_both 3 hq1 hw1 2 4 (by omega) (by omega) h2 h
              exact hpick3 0 1 4 (by omega) (by omega) (by omega) (by omega) hp0 hp1 hp4 h0 h1 h4
            · exact hpick3 0 1 2 (by omega) (by omega) (by omega) (by omega) hp0 hp1 hp2 h0 h1 h2
      · have hk0_0 : k0 % 4 = 0 := by omega
        have hp8 : 8 ≤ 2 ∨ (8 ≤ 5 ∧ (k0 + 8 * w) % 2 = 0) ∨ (k0 + 8 * w) % 4 = 0 := Or.inr (Or.inr (by omega))
        by_cases h0 : (k0 + 0 * w) % 3 = 0
        · have h1 : (k0 + 1 * w) % 3 ≠ 0 := fun h => hnot_both 3 hq1 hw1 0 1 (by omega) (by omega) h0 h
          have h2 : (k0 + 2 * w) % 3 ≠ 0 := fun h => hnot_both 3 hq1 hw1 0 2 (by omega) (by omega) h0 h
          have h4' : (k0 + 4 * w) % 3 ≠ 0 := by
            intro h; apply hnot_both 3 hq1 hw1 0 1 (by omega) (by omega) h0
            have : (k0 + 4 * w) % 3 = (k0 + 1 * w) % 3 := by omega
            omega
          exact hpick3 1 2 4 (by omega) (by omega) (by omega) (by omega) hp1 hp2 hp4 h1 h2 h4'
        · by_cases h1 : (k0 + 1 * w) % 3 = 0
          · have h2 : (k0 + 2 * w) % 3 ≠ 0 := fun h => hnot_both 3 hq1 hw1 1 2 (by omega) (by omega) h1 h
            have h8 : (k0 + 8 * w) % 3 ≠ 0 := by
              intro h; apply hnot_both 3 hq1 hw1 1 2 (by omega) (by omega) h1
              have : (k0 + 8 * w) % 3 = (k0 + 2 * w) % 3 := by omega
              omega
            exact hpick3 0 2 8 (by omega) (by omega) (by omega) (by omega) hp0 hp2 hp8 h0 h2 h8
          · by_cases h2 : (k0 + 2 * w) % 3 = 0
            · have h4 : (k0 + 4 * w) % 3 ≠ 0 := fun h => hnot_both 3 hq1 hw1 2 4 (by omega) (by omega) h2 h
              exact hpick3 0 1 4 (by omega) (by omega) (by omega) (by omega) hp0 hp1 hp4 h0 h1 h4
            · exact hpick3 0 1 2 (by omega) (by omega) (by omega) (by omega) hp0 hp1 hp2 h0 h1 h2

private def check27_8_Small : Bool :=
  primesLt242.all fun Bp1 =>
    if Bp1 < 37 then true
    else
      let B := Bp1 - 1
      let lo := (8 * Bp1 + 26) / 27
      let hi := Bp1 / 3
      let odds := ((List.range (hi + 1 - lo)).map (· + lo)).filter (fun w => w % 2 == 1)
      let uMax := (8 * Bp1 * Bp1 - 1) / 27
      primesLt242.all fun q1 =>
        if q1 * q1 * q1 ≥ uMax || q1 ≥ Bp1 then true
        else
          primesLt242.all fun q2 =>
            if q2 ≤ q1 || q1 * q2 * q2 ≥ uMax || q2 ≥ Bp1 || (q1 == 3 && (q2 == 5 || q2 == 7)) then true
            else
              primesLt242.all fun p =>
                let u := q1 * q2 * p
                if p ≤ q2 || p ≥ Bp1 || u > uMax then true
                else
                  (odds.any (fun w => w % q1 != 0 && w % q2 != 0 && w % p != 0 && 9 * w ≤ u)) ||
                  (((List.range (B + 1 - lo)).map (· + lo)).any fun w =>
                    w % q1 != 0 && w % q2 != 0 && w % p != 0 &&
                    (u % w) % q1 != 0 && (u % w) % q2 != 0 && (u % w) % p != 0)

set_option maxHeartbeats 1600000 in
private theorem check27_8_Small_ok : check27_8_Small = true := by decide

set_option maxRecDepth 2000 in
/-- **Complete 3-Prime Negative-Branch `(27 / 8) * u` Solver** (`B ≥ 36`, `B + 1` prime, `27 * u < 8 * (B + 1)^2`). -/
theorem solve_neg_M1_3u_three_primes_27_8 {q1 q2 p B a : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hB36 : 36 ≤ B) (hBp : IsPrime (B + 1)) (hp_lt_Bp1 : p < B + 1) (hBp1_le : B + 1 ≤ 4 * q1 * q2)
    (h27u : 27 * (q1 * q2 * p) < 8 * ((B + 1) * (B + 1)))
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (ha_cop : Nat.gcd a (q1 * q2 * p) = 1) :
    ∀ d g0 c1, 1 ≤ d → (B + 1) * d ≤ 3 * (q1 * q2 * p) →
      IsStabilizer (q1 * q2 * p) g0 → (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p) →
      ∃ g, IsStabilizer (q1 * q2 * p) g ∧ 8 * (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 27 * (q1 * q2 * p) := by
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  have hpo := odd_of_prime_ge3_t3 hp (by omega)
  have hu_odd : (q1 * q2 * p) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod q1 q2, hq1o, hq2o, hpo]
  have hu3 : 3 ≤ q1 * q2 * p := by
    have : 3 * 5 * 7 ≤ q1 * q2 * p := Nat.mul_le_mul (Nat.mul_le_mul hq1_3 (by omega)) (by omega)
    omega
  have hd_lt_Bp1 : ∀ d, (B + 1) * d ≤ 3 * (q1 * q2 * p) → d ≤ B := by
    intro d hBd
    have : 9 * ((B + 1) * d) < 8 * ((B + 1) * (B + 1)) := by omega
    have hlt : (B + 1) * d < (B + 1) * (B + 1) := by omega
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  have hmain : ∀ n d g0 c1, d ≤ n → 1 ≤ d → (B + 1) * d ≤ 3 * (q1 * q2 * p) →
      IsStabilizer (q1 * q2 * p) g0 → (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p) →
      ∃ g, IsStabilizer (q1 * q2 * p) g ∧ 8 * (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 27 * (q1 * q2 * p) := by
    intro n
    induction n with
    | zero => intro d _ _ _ hle hd1; omega
    | succ m ih =>
      intro d g0 c1 hle hd1 hBd_le hst_g0 hx
      have hd_cop : Nat.gcd d (q1 * q2 * p) = 1 := by
        have hga_cop : Nat.gcd ((g0 * a) % (q1 * q2 * p)) (q1 * q2 * p) = 1 := by
          have h1 : Nat.gcd (g0 * a) (q1 * q2 * p) = 1 := gcd_mul_eq_one_t3 hst_g0.2.2.1 ha_cop
          rw [Nat.gcd_comm, Nat.gcd_rec] at h1; exact h1
        have hg_dvd : Nat.gcd d (q1 * q2 * p) ∣ (g0 * a) % (q1 * q2 * p) := by
          have h1 : Nat.gcd d (q1 * q2 * p) ∣ d := Nat.gcd_dvd_left _ _
          have h2 : Nat.gcd d (q1 * q2 * p) ∣ c1 * (q1 * q2 * p) :=
            Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ c1)
          rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
          refine ⟨k2 - k1, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega
        have hg_le : Nat.gcd d (q1 * q2 * p) ∣ Nat.gcd ((g0 * a) % (q1 * q2 * p)) (q1 * q2 * p) :=
          Nat.dvd_gcd hg_dvd (Nat.gcd_dvd_right _ _)
        rw [hga_cop] at hg_le
        exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg_le) (Nat.pos_of_ne_zero fun h0 => by
          have := Nat.gcd_eq_zero_iff.mp h0; omega)
      by_cases hd_ge2 : 2 ≤ d
      · have hdB := hd_lt_Bp1 d hBd_le
        have hst_d := hstab d hd1 hdB hd_cop
        rcases neg_strip_factor_t3 hu3 hd1 hd_ge2 hst_g0 hst_d hx (Nat.dvd_refl d)
          with ⟨d', g', c', hd'1, hd'lt, hst_g', hx'⟩
        have hBd' : (B + 1) * d' ≤ 3 * (q1 * q2 * p) :=
          Nat.le_trans (Nat.mul_le_mul_left (B + 1) (by omega)) hBd_le
        exact ih d' g' c' (by omega) hd'1 hBd' hst_g' hx'
      · have hd_eq1 : d = 1 := by omega
        subst hd_eq1
        by_cases hB241 : 241 ≤ B
        · let lo := (8 * (B + 1) + 26) / 27
          let a0 := if lo % 2 = 1 then lo else lo + 1
          have ha0_odd : a0 % 2 = 1 := by dsimp only [a0]; split <;> omega
          have ha0_lo : lo ≤ a0 := by dsimp only [a0]; split <;> omega
          have ha0_hi : 3 * (a0 + 8) ≤ B + 1 := by
            by_cases hB278 : 278 ≤ B
            · dsimp only [a0, lo]; split <;> omega
            · have hchk : (List.range 279).all (fun Bp1 =>
                  if Bp1 < 242 || Bp1 % 2 == 0 || Bp1 % 3 == 0 || Bp1 % 5 == 0 || Bp1 % 7 == 0 || Bp1 % 11 == 0 || Bp1 % 13 == 0 then true
                  else
                    let lo' := (8 * Bp1 + 26) / 27
                    let a0' := if lo' % 2 = 1 then lo' else lo' + 1
                    decide (3 * (a0' + 8) ≤ Bp1)) = true := by decide
              have hBp1_odd := odd_of_prime_ge3_t3 hBp (by omega)
              have hmod3 : (B + 1) % 3 ≠ 0 := fun h0 => by have := hBp.2 3 (Nat.dvd_of_mod_eq_zero h0); omega
              have hmod5 : (B + 1) % 5 ≠ 0 := fun h0 => by have := hBp.2 5 (Nat.dvd_of_mod_eq_zero h0); omega
              have hmod7 : (B + 1) % 7 ≠ 0 := fun h0 => by have := hBp.2 7 (Nat.dvd_of_mod_eq_zero h0); omega
              have hmod11 : (B + 1) % 11 ≠ 0 := fun h0 => by have := hBp.2 11 (Nat.dvd_of_mod_eq_zero h0); omega
              have hmod13 : (B + 1) % 13 ≠ 0 := fun h0 => by have := hBp.2 13 (Nat.dvd_of_mod_eq_zero h0); omega
              have hc := List.all_eq_true.mp hchk (B + 1) (List.mem_range.mpr (by omega))
              rw [ite_eq_right (fun h => absurd h (by simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]; omega))] at hc
              exact decide_eq_true_eq.mp hc
          rcases pick_coprime_five_odds_t3 (a := a0) hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 with ⟨j, hj5, h1, h2, h3⟩
          have h9w : 9 * (a0 + 2 * j) ≤ q1 * q2 * p := by
            have h3w : 3 * (a0 + 2 * j) ≤ B + 1 := by omega
            have h12q : 9 * (a0 + 2 * j) ≤ 12 * q1 * q2 := by
              have h1 := Nat.mul_le_mul_left 3 (Nat.le_trans h3w hBp1_le)
              rw [← Nat.mul_assoc 3 (4 * q1) q2, ← Nat.mul_assoc 3 4 q1] at h1
              change 3 * (3 * (a0 + 2 * j)) ≤ 12 * q1 * q2 at h1; omega
            have hp13 : 13 ≤ p := by
              by_cases h11 : p = 11
              · subst h11
                exfalso
                have hq2_le7 : q2 ≤ 7 := by
                  have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
                  omega
                have hq1_le5 : q1 ≤ 5 := by omega
                have hmul35 : q1 * q2 ≤ 5 * 7 := Nat.mul_le_mul hq1_le5 hq2_le7
                have h4mul : 4 * (q1 * q2) ≤ 4 * 35 := Nat.mul_le_mul_left 4 hmul35
                rw [← Nat.mul_assoc] at h4mul
                omega
              · have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
                omega
            have h13 : q1 * q2 * 12 ≤ q1 * q2 * p := Nat.mul_le_mul_left (q1 * q2) (by omega)
            rw [Nat.mul_comm (q1 * q2) 12, ← Nat.mul_assoc] at h13; omega
          exact odd_w_five_stabs_d1_t3 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hu_odd hu3 hstab hst_g0 hx
            (by omega) (by omega) (by omega) h1 h2 h3 (by omega) h9w (by omega)
        · have hBp1_mem : B + 1 ∈ primesLt242 := isPrime_mem_primesLt242 (by omega) (by omega) hBp
          have hq1_mem : q1 ∈ primesLt242 := isPrime_mem_primesLt242 hq1_3 (by omega) hq1
          have hq2_mem : q2 ∈ primesLt242 := isPrime_mem_primesLt242 (by omega) (by omega) hq2
          have hp_mem : p ∈ primesLt242 := isPrime_mem_primesLt242 (by omega) (by omega) hp
          have hu_le_max : q1 * q2 * p ≤ (8 * (B + 1) * (B + 1) - 1) / 27 := by
            have h1 : 27 * (q1 * q2 * p) ≤ 8 * (B + 1) * (B + 1) - 1 := by
              rw [Nat.mul_assoc 8 (B + 1) (B + 1)]; omega
            rw [Nat.mul_comm 27] at h1
            exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
          have hq1_cube : q1 * q1 * q1 < (8 * (B + 1) * (B + 1) - 1) / 27 := by
            have : q1 * q1 * q1 < q1 * q2 * p :=
              Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h12 (by omega)) (by omega))
                (Nat.mul_le_mul_left (q1 * q2) (by omega))
            omega
          have hq12_sq : q1 * q2 * q2 < (8 * (B + 1) * (B + 1) - 1) / 27 := by
            have : q1 * q2 * q2 < q1 * q2 * p := Nat.mul_lt_mul_of_pos_left h23 (Nat.mul_pos (by omega) (by omega))
            omega
          have hc1 := List.all_eq_true.mp check27_8_Small_ok (B + 1) hBp1_mem
          rw [ite_eq_right (fun h => absurd h (by omega))] at hc1
          have hc2 := List.all_eq_true.mp hc1 q1 hq1_mem
          rw [ite_eq_right (fun h => absurd h (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))] at hc2
          have hc3 := List.all_eq_true.mp hc2 q2 hq2_mem
          have hq2_cond : ¬ ((q2 ≤ q1 || q1 * q2 * q2 ≥ (8 * (B + 1) * (B + 1) - 1) / 27 || q2 ≥ B + 1 || (q1 == 3 && (q2 == 5 || q2 == 7))) = true) := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            intro h; rcases h with ((h | h) | h) | ⟨h1, h2 | h2⟩ <;> first | omega | exact hne35 ⟨h1, h2⟩ | exact hne37 ⟨h1, h2⟩
          rw [ite_eq_right (fun h => absurd h hq2_cond)] at hc3
          have hc4 := List.all_eq_true.mp hc3 p hp_mem
          rw [ite_eq_right (fun h => absurd h (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))] at hc4
          have hc5 := hc4
          simp only [Bool.or_eq_true] at hc5
          rcases hc5 with hodd | hdir
          · rw [List.any_eq_true] at hodd
            rcases hodd with ⟨w, hw_mem, hw_ok⟩
            rw [List.mem_filter] at hw_mem
            rcases hw_mem with ⟨hwm, hw_odd⟩
            rw [List.mem_map] at hwm
            rcases hwm with ⟨iw, hiw, rfl⟩
            rw [List.mem_range] at hiw
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hw_odd hw_ok
            exact odd_w_five_stabs_d1_t3 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hu_odd hu3 hstab hst_g0 hx
              (by omega) (by omega) hw_odd hw_ok.1.1.1 hw_ok.1.1.2 hw_ok.1.2 (by omega) hw_ok.2 (by omega)
          · rw [List.any_eq_true] at hdir
            rcases hdir with ⟨w, hw_mem, hw_ok⟩
            rw [List.mem_map] at hw_mem
            rcases hw_mem with ⟨iw, hiw, rfl⟩
            rw [List.mem_range] at hiw
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw_ok
            rcases hw_ok with ⟨⟨⟨⟨⟨hw1, hw2'⟩, hwp⟩, hk1⟩, hk2⟩, hkp⟩
            let wv := iw + (8 * (B + 1) + 26) / 27
            let k := (q1 * q2 * p) % wv
            have hw_cop : Nat.gcd wv (q1 * q2 * p) = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hw1, hw2', hwp⟩
            have hk_cop : Nat.gcd k (q1 * q2 * p) = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hk1, hk2, hkp⟩
            have hk_pos : 1 ≤ k := by
              by_cases h0 : k = 0
              · exfalso; have hd : wv ∣ q1 * q2 * p := Nat.dvd_of_mod_eq_zero h0
                have hg : wv ∣ Nat.gcd wv (q1 * q2 * p) := Nat.dvd_gcd (Nat.dvd_refl _) hd
                rw [hw_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
              · omega
            have hk_lt_w : k < wv := Nat.mod_lt _ (by omega)
            have hst_w : IsStabilizer (q1 * q2 * p) wv := hstab wv (by omega) (by omega) hw_cop
            have hst_k : IsStabilizer (q1 * q2 * p) k := hstab k hk_pos (by omega) hk_cop
            have hkd_lt : k * 1 < q1 * q2 * p := by
              rw [Nat.mul_one]
              have : B + 1 < q1 * q2 * p := by
                have hp5 : 5 ≤ p := by omega
                have : q1 * q2 * 4 < q1 * q2 * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
                rw [Nat.mul_comm (q1 * q2) 4, ← Nat.mul_assoc] at this; omega
              omega
            have hdvd_w : wv ∣ (q1 * q2 * p - k * 1) := by
              rw [Nat.mul_one]
              exact dvd_sub_of_mod_eq_t3 (by omega) (by omega) (Nat.mod_mod _ _)
            have hbound : 8 * (B + 1) * ((q1 * q2 * p - k * 1) / wv) ≤ 27 * (q1 * q2 * p) := by
              have hy_le : wv * ((q1 * q2 * p - k * 1) / wv) ≤ q1 * q2 * p := by
                have := Nat.mul_div_le (q1 * q2 * p - k * 1) wv; omega
              have hmul : wv * (8 * (B + 1) * ((q1 * q2 * p - k * 1) / wv)) ≤ wv * (27 * (q1 * q2 * p)) := by
                calc wv * (8 * (B + 1) * ((q1 * q2 * p - k * 1) / wv))
                    = (8 * (B + 1)) * (wv * ((q1 * q2 * p - k * 1) / wv)) := by
                      rw [← Nat.mul_assoc, Nat.mul_comm wv (8 * (B + 1)), Nat.mul_assoc]
                  _ ≤ (27 * wv) * (q1 * q2 * p) := Nat.mul_le_mul (by omega) hy_le
                  _ = wv * (27 * (q1 * q2 * p)) := by rw [Nat.mul_comm 27 wv, Nat.mul_assoc]
              exact Nat.le_of_mul_le_mul_left hmul (by omega)
            exact neg_pos_win_t3 hu3 (by omega) (by omega) hst_g0 hst_k hst_w hx hkd_lt hdvd_w hbound
  intro d g0 c1 hd1 hBd_le hst_g0 hx
  exact hmain d d g0 c1 (Nat.le_refl d) hd1 hBd_le hst_g0 hx

end OeisA380328
