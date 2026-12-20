import OeisA380328.GeneralThreePrimeUnconditional
import OeisA380328.PrimorialCascade

namespace OeisA380328

/-!
# HundredFiveCascade.lean — Route 1 Formalization for `u = 105 * p` (`φ(u)/u < 1/2`)

Pure Lean 4.36.0 (zero Mathlib, zero `sorry`, zero `native_decide`, strictly standard axioms):

1. **CRT Joint-Density Window Theorems for `d = 105`** (`φ(105)/105 = 48/105 < 1/2`, yet
   `(3-2)(5-2)(7-2) = 15` simultaneous solutions per `105`):
   - `exists_cop105_pair_window_15`: any window of length `15` contains `≥ 1` simultaneous solution
     to `gcd(k, 105) = 1 ∧ gcd(c * k + b, 105) = 1` (for any `gcd(c, 105) = 1`).
   - `countGoodPair105_ge_three_window_33`: any window of length `33` contains `≥ 3` simultaneous
     solutions (surviving at most `2` hits by a prime `p ≥ 33`).

2. **Zero-Failure `2`-adic Lifting Lemma for `d = 105` (`3 * w ≤ B`, `v2 ≤ 3`)**:
   - `exists_cop105_dyadic_lift_24`: for every odd `w` coprime to `105` and every `k0 < w`, there
     exists `j < 24` and `e ≤ 3` with `2 ^ e ∣ (k0 + j * w)`, `gcd((k0 + j * w) / 2 ^ e, 105) = 1`,
     and `(k0 + j * w) / 2 ^ e < 3 * w`.
   - `exists_odd_cop105_four_u` (`B ≥ 33`) & `exists_odd_cop105_27_8` (`B ≥ 159`).

3. **Multi-Shift Pigeonhole (`c ∈ {1, 2, 3}`) Density & Contradiction Engine for `d = 105`**:
   - Proves `|A_α| + |B_{123}| > r - 1` unconditionally for ALL primes `11 ≤ r ≤ 210` (`r^2 < u`, `α = 1`)
     and ALL primes `r ≥ 67` (`8 * r^2 ≤ 27 * u`, `α = 7/8`, asymptotic density `971/945 = 1.0275 > 1`),
     eliminating the `2 * φ(105)/105 = 32/35 < 1` barrier.
   - `inCleanClosure_contradict_of_multishift_105_small` (`11 ≤ r ≤ 210`, `r < p`, `r^2 < u`)
   - `inCleanClosure_contradict_of_multishift_105_27_8` (`67 ≤ r < p`, `8 * r^2 ≤ 27 * u`)
-/

/-! ### Section 1: Fast Kernel `allBelow` Utility & Mod-105 Primitives -/

private def allBelowAux (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => if f n then allBelowAux f n else false

private theorem allBelowAux_spec (f : Nat → Bool) :
    ∀ n, allBelowAux f n = true → ∀ x, x < n → f x = true := by
  intro n
  induction n with
  | zero => intro _ x hx; omega
  | succ m ih =>
    intro h x hx
    unfold allBelowAux at h
    by_cases hfm : f m = true
    · rw [hfm] at h; simp only [↓reduceIte] at h
      by_cases hxm : x = m
      · subst hxm; exact hfm
      · exact ih h x (by omega)
    · have hff : f m = false := by cases hval : f m <;> simp_all
      rw [hff] at h; simp at h

private def allRangeAux (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => if f (lo + n) then allRangeAux f lo n else false

private theorem allRangeAux_spec (f : Nat → Bool) (lo : Nat) :
    ∀ n, allRangeAux f lo n = true → ∀ x, lo ≤ x → x < lo + n → f x = true := by
  intro n
  induction n with
  | zero => intro _ x h1 h2; omega
  | succ m ih =>
    intro h x h1 h2
    unfold allRangeAux at h
    by_cases hfm : f (lo + m) = true
    · rw [hfm] at h; simp only [↓reduceIte] at h
      by_cases hxm : x = lo + m
      · subst hxm; exact hfm
      · exact ih h x h1 (by omega)
    · have hff : f (lo + m) = false := by cases hval : f (lo + m) <;> simp_all
      rw [hff] at h; simp at h

private def cop105 (n : Nat) : Bool :=
  n % 3 != 0 && n % 5 != 0 && n % 7 != 0

private theorem cop105_mod_105 (n : Nat) : cop105 (n % 105) = cop105 n := by
  unfold cop105
  have h3 : (n % 105) % 3 = n % 3 := Nat.mod_mod_of_dvd n ⟨35, rfl⟩
  have h5 : (n % 105) % 5 = n % 5 := Nat.mod_mod_of_dvd n ⟨21, rfl⟩
  have h7 : (n % 105) % 7 = n % 7 := Nat.mod_mod_of_dvd n ⟨15, rfl⟩
  rw [h3, h5, h7]

private theorem cop105_add_105 (n : Nat) : cop105 (n + 105) = cop105 n := by
  rw [← cop105_mod_105 (n + 105), Nat.add_mod_right, cop105_mod_105]

set_option maxRecDepth 200000 in
private theorem check_cop105_gcd :
    allBelowAux (fun x => cop105 x == (Nat.gcd x 105 == 1)) 105 = true := rfl

theorem cop105_eq_true_iff (n : Nat) :
    cop105 n = true ↔ Nat.gcd n 105 = 1 := by
  have hmod : Nat.gcd n 105 = Nat.gcd (n % 105) 105 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rw [hmod, ← cop105_mod_105 n]
  have h := allBelowAux_spec _ 105 check_cop105_gcd (n % 105) (Nat.mod_lt n (by omega))
  simp only [beq_iff_eq] at h
  rw [h]
  simp

private theorem cop105_mul_coprime {c x : Nat} (hc : Nat.gcd c 105 = 1) :
    cop105 (c * x) = cop105 x := by
  cases hx : cop105 x
  · cases hcx : cop105 (c * x)
    · rfl
    · exfalso
      have h1 : Nat.gcd (c * x) 105 = 1 := (cop105_eq_true_iff _).mp hcx
      have h2 : Nat.gcd x 105 ∣ Nat.gcd (c * x) 105 := by
        apply Nat.dvd_gcd
        · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _)
        · exact Nat.gcd_dvd_right _ _
      rw [h1] at h2
      have hx1 : Nat.gcd x 105 = 1 :=
        Nat.le_antisymm (Nat.le_of_dvd (by omega) h2)
          (Nat.pos_of_ne_zero (fun hz => by have := Nat.gcd_eq_zero_iff.mp hz; omega))
      have : cop105 x = true := (cop105_eq_true_iff x).mpr hx1
      rw [hx] at this; cases this
  · have hx1 : Nat.gcd x 105 = 1 := (cop105_eq_true_iff x).mp hx
    exact (cop105_eq_true_iff (c * x)).mpr (gcd_mul_eq_one (by omega : 1 ≤ 105) hc hx1)

/-! ### Section 2: Sharp CRT Joint-Density Window Theorems (`L = 15` and `L = 33`) -/

def countGoodPair105 (c b s L : Nat) : Nat :=
  (List.range L).foldl (fun acc j =>
    if cop105 (s + j) && cop105 (c * (s + j) + b) then acc + 1 else acc) 0

-- Symmetry reduction: multiplying by c⁻¹ mod 105 eliminates `c` completely (48x speedup!)
private theorem countGoodPair105_reduce_c {c b s L : Nat} (hc : Nat.gcd c 105 = 1) :
    ∃ d, d < 105 ∧ countGoodPair105 c b s L = countGoodPair105 1 d (s % 105) L := by
  rcases exists_mod_inv (by omega : 2 ≤ 105) hc with ⟨cinv, hcinv_lt, hcinv_mul⟩
  have hcinv_cop : Nat.gcd cinv 105 = 1 := by
    have h1 : Nat.gcd cinv 105 ∣ cinv * c := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _)
    have h2 : Nat.gcd cinv 105 ∣ 105 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd cinv 105 ∣ (cinv * c) % 105 := by
      have hdm : 105 * ((cinv * c) / 105) + (cinv * c) % 105 = cinv * c := Nat.div_add_mod _ _
      exact (Nat.dvd_add_right (Nat.dvd_trans h2 (Nat.dvd_mul_right _ _))).mp (by rwa [hdm])
    rw [hcinv_mul] at h3
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) h3)
      (Nat.pos_of_ne_zero (fun hz => by have := Nat.gcd_eq_zero_iff.mp hz; omega))
  let d := (cinv * b) % 105
  refine ⟨d, Nat.mod_lt _ (by omega), ?_⟩
  unfold countGoodPair105
  have hstep : ∀ j,
      (cop105 (s + j) && cop105 (c * (s + j) + b)) =
      (cop105 (s % 105 + j) && cop105 (1 * (s % 105 + j) + d)) := by
    intro j
    have h1 : cop105 (s + j) = cop105 (s % 105 + j) := by
      rw [← cop105_mod_105 (s + j), ← cop105_mod_105 (s % 105 + j)]
      congr 1; simp only [Nat.add_mod, Nat.mod_mod]
    have h2 : cop105 (c * (s + j) + b) = cop105 (1 * (s % 105 + j) + d) := by
      rw [← cop105_mul_coprime hcinv_cop]
      rw [← cop105_mod_105 (cinv * (c * (s + j) + b)), ← cop105_mod_105 (1 * (s % 105 + j) + d)]
      congr 1
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.one_mul]
      calc (cinv * c * (s + j) + cinv * b) % 105
          = ((cinv * c) % 105 * ((s + j) % 105) % 105 + (cinv * b) % 105) % 105 := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (1 * ((s + j) % 105) % 105 + d) % 105 := by rw [hcinv_mul]
        _ = (s % 105 + j + d) % 105 := by
            simp only [Nat.one_mul, Nat.add_mod, Nat.mod_mod]
    rw [h1, h2]
  have hfold : ∀ (xs : List Nat) (a : Nat),
      xs.foldl (fun acc j => if cop105 (s + j) && cop105 (c * (s + j) + b) then acc + 1 else acc) a =
      xs.foldl (fun acc j => if cop105 (s % 105 + j) && cop105 (1 * (s % 105 + j) + d) then acc + 1 else acc) a := by
    intro xs
    induction xs with
    | nil => intro a; rfl
    | cons x rest ih =>
      intro a
      simp only [List.foldl_cons, hstep x]
      exact ih _
  exact hfold (List.range L) 0

private theorem exists_of_countGoodPair105_pos {c b s L : Nat}
    (h : 0 < countGoodPair105 c b s L) :
    ∃ j, j < L ∧ cop105 (s + j) = true ∧ cop105 (c * (s + j) + b) = true := by
  have hgen : ∀ (xs : List Nat) (a : Nat),
      a < xs.foldl (fun acc j => if cop105 (s + j) && cop105 (c * (s + j) + b) then acc + 1 else acc) a →
      ∃ j ∈ xs, cop105 (s + j) = true ∧ cop105 (c * (s + j) + b) = true := by
    intro xs
    induction xs with
    | nil => intro a ha; simp at ha
    | cons x rest ih =>
      intro a ha
      simp only [List.foldl_cons] at ha
      by_cases hx : (cop105 (s + x) && cop105 (c * (s + x) + b)) = true
      · rw [Bool.and_eq_true] at hx
        exact ⟨x, List.mem_cons_self, hx.1, hx.2⟩
      · have hxf : (cop105 (s + x) && cop105 (c * (s + x) + b)) = false := by
          cases hval : (cop105 (s + x) && cop105 (c * (s + x) + b)) <;> simp_all
        rw [hxf] at ha
        simp only [Bool.false_eq_true, ↓reduceIte] at ha
        rcases ih a ha with ⟨j, hmem, h1, h2⟩
        exact ⟨j, List.mem_cons_of_mem x hmem, h1, h2⟩
  rcases hgen (List.range L) 0 h with ⟨j, hmem, h1, h2⟩
  exact ⟨j, List.mem_range.mp hmem, h1, h2⟩

private def countGoodAt1 (d k : Nat) : Nat :=
  if cop105 k && cop105 (k + d) then 1 else 0

private def countGoodRange1 (d s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countGoodRange1 d s n + countGoodAt1 d (s + n)

private theorem countGoodRange1_eq (d s L : Nat) :
    countGoodRange1 d s L = countGoodPair105 1 d s L := by
  induction L with
  | zero => rfl
  | succ m ih =>
    unfold countGoodRange1 countGoodPair105
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih]
    unfold countGoodPair105 countGoodAt1
    simp only [Nat.one_mul]
    split <;> omega

private def slidingMinOkGo1 (d L minCnt s cur : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if cur < minCnt then false
    else slidingMinOkGo1 d L minCnt (s + 1) (cur + countGoodAt1 d (s + L) - countGoodAt1 d s) rem

private def slidingMinOk1 (d L minCnt : Nat) : Bool :=
  slidingMinOkGo1 d L minCnt 0 (countGoodRange1 d 0 L) 105

private theorem slidingMinOk1_step (d L s : Nat) :
    countGoodRange1 d (s + 1) L =
    countGoodRange1 d s L + countGoodAt1 d (s + L) - countGoodAt1 d s := by
  have h1 : ∀ n, countGoodRange1 d s (n + 1) = countGoodAt1 d s + countGoodRange1 d (s + 1) n := by
    intro n
    induction n with
    | zero => simp [countGoodRange1]
    | succ m ih =>
      unfold countGoodRange1
      rw [ih]
      have harg : s + (m + 1) = (s + 1) + m := by omega
      rw [harg]; omega
  have h2 := h1 L
  have h3 : countGoodRange1 d s (L + 1) = countGoodRange1 d s L + countGoodAt1 d (s + L) := rfl
  omega

private theorem slidingMinOk1_spec (d L minCnt : Nat)
    (h : slidingMinOk1 d L minCnt = true) :
    ∀ s, s < 105 → minCnt ≤ countGoodRange1 d s L := by
  unfold slidingMinOk1 at h
  have hgo : ∀ rem s,
      slidingMinOkGo1 d L minCnt s (countGoodRange1 d s L) rem = true →
      ∀ j, j < rem → minCnt ≤ countGoodRange1 d (s + j) L := by
    intro rem
    induction rem with
    | zero => intro s _ j hj; omega
    | succ m ih =>
      intro s hcur j hj
      unfold slidingMinOkGo1 at hcur
      by_cases hlt : countGoodRange1 d s L < minCnt
      · simp [hlt] at hcur
      · simp [hlt] at hcur
        rw [← slidingMinOk1_step d L s] at hcur
        by_cases hj0 : j = 0
        · subst hj0; simpa using Nat.le_of_not_lt hlt
        · have hrec := ih (s + 1) hcur (j - 1) (by omega)
          have heq : s + 1 + (j - 1) = s + j := by omega
          rwa [heq] at hrec
  intro s hs
  have := hgo 105 0 h s hs
  simpa using this

set_option maxRecDepth 200000 in
private theorem check_window_15_ok :
    allBelowAux (fun d => slidingMinOk1 d 15 1) 105 = true := rfl

set_option maxRecDepth 200000 in
private theorem check_window_33_ok :
    allBelowAux (fun d => slidingMinOk1 d 33 3) 105 = true := rfl

/-- **Theorem 125 (Sharp CRT Window `L = 15` for `d = 105`)**:
For ANY slope `c` coprime to `105`, ANY shift `b`, and ANY starting point `s`,
among `s, s + 1, ..., s + 14`, there is ALWAYS at least one `k` satisfying BOTH
`gcd(k, 105) = 1` AND `gcd(c * k + b, 105) = 1`. -/
theorem exists_cop105_pair_window_15 (c b s : Nat) (hc : Nat.gcd c 105 = 1) :
    ∃ j, j < 15 ∧ Nat.gcd (s + j) 105 = 1 ∧ Nat.gcd (c * (s + j) + b) 105 = 1 := by
  rcases countGoodPair105_reduce_c (b := b) (s := s) (L := 15) hc with ⟨d, hd, hred⟩
  have h1 := allBelowAux_spec _ 105 check_window_15_ok d hd
  have h2 := slidingMinOk1_spec d 15 1 h1 (s % 105) (Nat.mod_lt s (by omega))
  rw [countGoodRange1_eq, ← hred] at h2
  rcases exists_of_countGoodPair105_pos (by omega : 0 < countGoodPair105 c b s 15) with ⟨j, hj, hp1, hp2⟩
  exact ⟨j, hj, (cop105_eq_true_iff _).mp hp1, (cop105_eq_true_iff _).mp hp2⟩

/-- **Theorem 126 (Sharp CRT Window `L = 33` with `≥ 3` Hits for `d = 105`)**:
For ANY slope `c` coprime to `105`, ANY shift `b`, and ANY starting point `s`,
among `s, ..., s + 32`, there are ALWAYS at least `3` values of `k` satisfying BOTH
`gcd(k, 105) = 1` AND `gcd(c * k + b, 105) = 1`. -/
theorem countGoodPair105_ge_three_window_33 (c b s : Nat) (hc : Nat.gcd c 105 = 1) :
    3 ≤ countGoodPair105 c b s 33 := by
  rcases countGoodPair105_reduce_c (b := b) (s := s) (L := 33) hc with ⟨d, hd, hred⟩
  have h1 := allBelowAux_spec _ 105 check_window_33_ok d hd
  have h2 := slidingMinOk1_spec d 33 3 h1 (s % 105) (Nat.mod_lt s (by omega))
  rw [countGoodRange1_eq, ← hred] at h2
  exact h2

/-! ### Section 3: Zero-Failure `2`-adic Lifting (`3 * w ≤ B`, `v2 ≤ 3`) & Odd `w` Existence -/

-- Symmetry reduction: dividing by w mod 105 and mod 8 eliminates w completely (840 tuples total!)
private def hasDyadicLiftUnit (t105 t8 : Nat) : Bool :=
  (List.range 24).any (fun j =>
    cop105 (t105 + j) &&
    let r8 := (t8 + j) % 8
    (r8 == 0) ||
    (r8 % 4 == 0 && j + 1 ≤ 12) ||
    (r8 % 2 == 0 && j + 1 ≤ 6) ||
    (j + 1 ≤ 3))

set_option maxRecDepth 200000 in
private theorem check_dyadic_lift_105_ok :
    allBelowAux (fun t105 => allBelowAux (fun t8 => hasDyadicLiftUnit t105 t8) 8) 105 = true := rfl

/-- **Theorem 127 (Zero-Failure `2`-adic Stabilizer Lifting for `d = 105`)**:
For EVERY odd `w` coprime to `105` and EVERY `k0 < w`, there exists `j < 24` and `e ≤ 3`
such that `2 ^ e ∣ (k0 + j * w)`, `gcd((k0 + j * w) / 2 ^ e, 105) = 1`, and
`(k0 + j * w) / 2 ^ e < 3 * w`. -/
theorem exists_cop105_dyadic_lift_24 (w k0 : Nat) (hw_odd : w % 2 = 1)
    (hw_cop : Nat.gcd w 105 = 1) (hk0_lt : k0 < w) :
    ∃ j e, j < 24 ∧ e ≤ 3 ∧ 2 ^ e ∣ (k0 + j * w) ∧
      Nat.gcd ((k0 + j * w) / 2 ^ e) 105 = 1 ∧
      (k0 + j * w) / 2 ^ e < 3 * w := by
  -- Invert w mod 105 and mod 8
  rcases exists_mod_inv (by omega : 2 ≤ 105) hw_cop with ⟨winv105, _, hwinv105⟩
  have hw_cop8 : Nat.gcd w 8 = 1 := by
    have hmod : Nat.gcd w 8 = Nat.gcd (w % 8) 8 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hmod]
    have hrem : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by omega
    rcases hrem with h | h | h | h <;> rw [h] <;> rfl
  rcases exists_mod_inv (by omega : 2 ≤ 8) hw_cop8 with ⟨winv8, _, hwinv8⟩
  let t105 := (winv105 * k0) % 105
  let t8 := (winv8 * k0) % 8
  have h1 := allBelowAux_spec _ 105 check_dyadic_lift_105_ok t105 (Nat.mod_lt _ (by omega))
  have htrue := allBelowAux_spec _ 8 h1 t8 (Nat.mod_lt _ (by omega))
  unfold hasDyadicLiftUnit at htrue
  rw [List.any_eq_true] at htrue
  rcases htrue with ⟨j, hj_mem, hj_ok⟩
  have hj24 : j < 24 := List.mem_range.mp hj_mem
  rw [Bool.and_eq_true] at hj_ok
  rcases hj_ok with ⟨hcop_t, hr8_ok⟩
  have hcop_full : Nat.gcd (k0 + j * w) 105 = 1 := by
    rw [← cop105_eq_true_iff, ← cop105_mod_105]
    have hmod105 : (k0 + j * w) % 105 = (w * (t105 + j)) % 105 := by
      rw [Nat.mul_add]
      calc (k0 + j * w) % 105
          = (1 * (k0 % 105) % 105 + (w * j) % 105) % 105 := by
            rw [Nat.one_mul, Nat.mul_comm j w]; simp only [Nat.add_mod, Nat.mod_mod]
        _ = ((winv105 * w) % 105 * (k0 % 105) % 105 + (w * j) % 105) % 105 := by rw [hwinv105]
        _ = ((w * ((winv105 * k0) % 105)) % 105 + (w * j) % 105) % 105 := by
            congr 1; congr 1
            calc (winv105 * w) % 105 * (k0 % 105) % 105
                = (winv105 * w * k0) % 105 := by simp only [Nat.mul_mod, Nat.mod_mod]
              _ = (w * (winv105 * k0)) % 105 := by rw [Nat.mul_comm winv105 w, Nat.mul_assoc]
              _ = (w * ((winv105 * k0) % 105)) % 105 := by simp only [Nat.mul_mod, Nat.mod_mod]
        _ = (w * t105 + w * j) % 105 := by simp only [t105, Nat.add_mod, Nat.mod_mod]
    rw [hmod105, cop105_mod_105, cop105_mul_coprime hw_cop]
    exact hcop_t
  have hmod8 : (k0 + j * w) % 8 = (w * (t8 + j)) % 8 := by
    rw [Nat.mul_add]
    calc (k0 + j * w) % 8
        = (1 * (k0 % 8) % 8 + (w * j) % 8) % 8 := by
          rw [Nat.one_mul, Nat.mul_comm j w]; simp only [Nat.add_mod, Nat.mod_mod]
      _ = ((winv8 * w) % 8 * (k0 % 8) % 8 + (w * j) % 8) % 8 := by rw [hwinv8]
      _ = ((w * ((winv8 * k0) % 8)) % 8 + (w * j) % 8) % 8 := by
          congr 1; congr 1
          calc (winv8 * w) % 8 * (k0 % 8) % 8
              = (winv8 * w * k0) % 8 := by simp only [Nat.mul_mod, Nat.mod_mod]
            _ = (w * (winv8 * k0)) % 8 := by rw [Nat.mul_comm winv8 w, Nat.mul_assoc]
            _ = (w * ((winv8 * k0) % 8)) % 8 := by simp only [Nat.mul_mod, Nat.mod_mod]
      _ = (w * t8 + w * j) % 8 := by simp only [t8, Nat.add_mod, Nat.mod_mod]
  have hlt_jw : k0 + j * w < (j + 1) * w := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hcop_div : ∀ e, 2 ^ e ∣ (k0 + j * w) → Nat.gcd ((k0 + j * w) / 2 ^ e) 105 = 1 := by
    intro e hdvd
    have hmul : 2 ^ e * ((k0 + j * w) / 2 ^ e) = k0 + j * w := Nat.mul_div_cancel' hdvd
    have hg : Nat.gcd ((k0 + j * w) / 2 ^ e) 105 ∣ Nat.gcd (k0 + j * w) 105 := by
      apply Nat.dvd_gcd
      · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) ⟨2 ^ e, by rw [Nat.mul_comm ((k0 + j * w) / 2 ^ e) (2 ^ e), hmul]⟩
      · exact Nat.gcd_dvd_right _ _
    rw [hcop_full] at hg
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) (Nat.pos_of_ne_zero (fun hz => by
      have := Nat.gcd_eq_zero_iff.mp hz; omega))
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr8_ok
  rcases hr8_ok with ((h0 | ⟨h4, hj12⟩) | ⟨h2', hj6⟩) | hj3
  · have h8dvd : 2 ^ 3 ∣ (k0 + j * w) := by
      have : (k0 + j * w) % 8 = 0 := by rw [hmod8, Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
      exact Nat.dvd_of_mod_eq_zero this
    refine ⟨j, 3, hj24, by omega, h8dvd, hcop_div 3 h8dvd, ?_⟩
    have hle : (j + 1) * w ≤ 24 * w := Nat.mul_le_mul_right w (by omega)
    have hdiv : 8 * ((k0 + j * w) / 8) = k0 + j * w := Nat.mul_div_cancel' h8dvd
    change (k0 + j * w) / 8 < 3 * w
    omega
  · have h4dvd : 2 ^ 2 ∣ (k0 + j * w) := by
      have h4' : (t8 + j) % 4 = 0 := by
        have h4_eq : (t8 + j) % 8 % 4 = (t8 + j) % 4 := Nat.mod_mod_of_dvd (t8 + j) ⟨2, rfl⟩; omega
      have : (k0 + j * w) % 4 = 0 := by
        have h1' : ((k0 + j * w) % 8) % 4 = (k0 + j * w) % 4 := Nat.mod_mod_of_dvd _ ⟨2, rfl⟩
        have h2' : (w * (t8 + j)) % 8 % 4 = (w * (t8 + j)) % 4 := Nat.mod_mod_of_dvd _ ⟨2, rfl⟩
        rw [← h1', hmod8, h2', Nat.mul_mod, h4', Nat.mul_zero, Nat.zero_mod]
      exact Nat.dvd_of_mod_eq_zero this
    refine ⟨j, 2, hj24, by omega, h4dvd, hcop_div 2 h4dvd, ?_⟩
    have hle : (j + 1) * w ≤ 12 * w := Nat.mul_le_mul_right w (by omega)
    have hdiv : 4 * ((k0 + j * w) / 4) = k0 + j * w := Nat.mul_div_cancel' h4dvd
    change (k0 + j * w) / 4 < 3 * w
    omega
  · have h2dvd : 2 ^ 1 ∣ (k0 + j * w) := by
      have h2'' : (t8 + j) % 2 = 0 := by
        have h2_eq : (t8 + j) % 8 % 2 = (t8 + j) % 2 := Nat.mod_mod_of_dvd (t8 + j) ⟨4, rfl⟩; omega
      have : (k0 + j * w) % 2 = 0 := by
        have h1' : ((k0 + j * w) % 8) % 2 = (k0 + j * w) % 2 := Nat.mod_mod_of_dvd _ ⟨4, rfl⟩
        have h2''' : (w * (t8 + j)) % 8 % 2 = (w * (t8 + j)) % 2 := Nat.mod_mod_of_dvd _ ⟨4, rfl⟩
        rw [← h1', hmod8, h2''', Nat.mul_mod, h2'', Nat.mul_zero, Nat.zero_mod]
      exact Nat.dvd_of_mod_eq_zero this
    refine ⟨j, 1, hj24, by omega, h2dvd, hcop_div 1 h2dvd, ?_⟩
    have hle : (j + 1) * w ≤ 6 * w := Nat.mul_le_mul_right w (by omega)
    have hdiv : 2 * ((k0 + j * w) / 2) = k0 + j * w := Nat.mul_div_cancel' h2dvd
    change (k0 + j * w) / 2 < 3 * w
    omega
  · refine ⟨j, 0, hj24, by omega, by simp, by simpa using hcop_full, ?_⟩
    have hle : (j + 1) * w ≤ 3 * w := Nat.mul_le_mul_right w (by omega)
    simpa using Nat.lt_of_lt_of_le hlt_jw hle

private def hasOddCop105In12 (s : Nat) : Bool :=
  (List.range 12).any (fun j => (s + j) % 2 == 1 && cop105 (s + j))

set_option maxRecDepth 200000 in
private theorem check_odd_cop105_in_12_ok :
    allBelowAux hasOddCop105In12 210 = true := rfl

private theorem exists_odd_cop105_in_12 (s : Nat) :
    ∃ w, s ≤ w ∧ w < s + 12 ∧ w % 2 = 1 ∧ Nat.gcd w 105 = 1 := by
  have h := allBelowAux_spec _ 210 check_odd_cop105_in_12_ok (s % 210) (Nat.mod_lt s (by omega))
  unfold hasOddCop105In12 at h
  rw [List.any_eq_true] at h
  rcases h with ⟨j, hj_mem, hj_ok⟩
  have hj12 : j < 12 := List.mem_range.mp hj_mem
  rw [Bool.and_eq_true, beq_iff_eq] at hj_ok
  rcases hj_ok with ⟨hodd_m, hcop_m⟩
  refine ⟨s + j, by omega, by omega, ?_, ?_⟩
  · have h2 : (s % 210 + j) % 2 = (s + j) % 2 := by
      have hs : (s % 210) % 2 = s % 2 := Nat.mod_mod_of_dvd s ⟨105, rfl⟩
      rw [Nat.add_mod, hs, ← Nat.add_mod]
    rw [← h2]; exact hodd_m
  · rw [← cop105_eq_true_iff, ← cop105_mod_105]
    have h105 : (s + j) % 105 = (s % 210 + j) % 105 := by
      have hs : (s % 210) % 105 = s % 105 := Nat.mod_mod_of_dvd s ⟨2, rfl⟩
      rw [Nat.add_mod, ← hs, ← Nat.add_mod]
    rw [h105, cop105_mod_105]
    exact hcop_m

private def hasOddCop105FourU (B : Nat) : Bool :=
  if B < 33 then true
  else (List.range B).any (fun w => w % 2 == 1 && cop105 w && B + 1 ≤ 4 * w && 3 * w ≤ B)

set_option maxRecDepth 200000 in
private theorem check_odd_cop105_four_u_small :
    allBelowAux hasOddCop105FourU 150 = true := rfl

/-- For EVERY `B ≥ 33`, there exists an odd `w` coprime to `105` with `B + 1 ≤ 4 * w` and `3 * w ≤ B`. -/
theorem exists_odd_cop105_four_u {B : Nat} (hB : 33 ≤ B) :
    ∃ w, 2 ≤ w ∧ w % 2 = 1 ∧ Nat.gcd w 105 = 1 ∧ B + 1 ≤ 4 * w ∧ 3 * w ≤ B := by
  by_cases hlt : B < 150
  · have h := allBelowAux_spec _ 150 check_odd_cop105_four_u_small B hlt
    unfold hasOddCop105FourU at h
    have hge : ¬ (B < 33) := by omega
    simp only [hge, ↓reduceIte] at h
    rw [List.any_eq_true] at h
    rcases h with ⟨w, _, hw⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨⟨hodd, hcop⟩, h4⟩, h3⟩
    exact ⟨w, by omega, hodd, (cop105_eq_true_iff w).mp hcop, h4, h3⟩
  · let s := (B + 4) / 4
    rcases exists_odd_cop105_in_12 s with ⟨w, hsw, hw_lt, hodd, hcop⟩
    exact ⟨w, by omega, hodd, hcop, by omega, by omega⟩

private def hasOddCop105_27_8 (B : Nat) : Bool :=
  if B < 159 then true
  else (List.range B).any (fun w => w % 2 == 1 && cop105 w && 8 * (B + 1) ≤ 27 * w && 3 * w ≤ B)

set_option maxRecDepth 200000 in
private theorem check_odd_cop105_27_8_small :
    allBelowAux hasOddCop105_27_8 360 = true := rfl

/-- For EVERY `B ≥ 159`, there exists an odd `w` coprime to `105` with `8 * (B + 1) ≤ 27 * w` and `3 * w ≤ B`. -/
theorem exists_odd_cop105_27_8 {B : Nat} (hB : 159 ≤ B) :
    ∃ w, 2 ≤ w ∧ w % 2 = 1 ∧ Nat.gcd w 105 = 1 ∧ 8 * (B + 1) ≤ 27 * w ∧ 3 * w ≤ B := by
  by_cases hlt : B < 360
  · have h := allBelowAux_spec _ 360 check_odd_cop105_27_8_small B hlt
    unfold hasOddCop105_27_8 at h
    have hge : ¬ (B < 159) := by omega
    simp only [hge, ↓reduceIte] at h
    rw [List.any_eq_true] at h
    rcases h with ⟨w, _, hw⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨⟨hodd, hcop⟩, h27⟩, h3⟩
    exact ⟨w, by omega, hodd, (cop105_eq_true_iff w).mp hcop, h27, h3⟩
  · let s := (8 * (B + 1) + 26) / 27
    rcases exists_odd_cop105_in_12 s with ⟨w, hsw, hw_lt, hodd, hcop⟩
    exact ⟨w, by omega, hodd, hcop, by omega, by omega⟩

/-! ### Section 4: O(210) Single-Pass Periodic Deficit Engine (`c ∈ {1, 2, 3}`) -/

private def countPred105 (P : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countPred105 P lo n + (if P (lo + n) then 1 else 0)

private theorem countPred105_add (P : Nat → Bool) (lo len1 len2 : Nat) :
    countPred105 P lo (len1 + len2) = countPred105 P lo len1 + countPred105 P (lo + len1) len2 := by
  induction len2 with
  | zero => simp [countPred105]
  | succ m ih =>
    rw [Nat.add_succ]
    change countPred105 P lo (len1 + m) + (if P (lo + (len1 + m)) then 1 else 0) =
      countPred105 P lo len1 + (countPred105 P (lo + len1) m + (if P (lo + len1 + m) then 1 else 0))
    rw [ih, Nat.add_assoc lo len1 m]
    omega

private theorem countPred105_mono_pred {P Q : Nat → Bool} (lo len : Nat)
    (himp : ∀ x, lo ≤ x → x < lo + len → P x = true → Q x = true) :
    countPred105 P lo len ≤ countPred105 Q lo len := by
  induction len with
  | zero => simp [countPred105]
  | succ m ih =>
    unfold countPred105
    have hih := ih (fun x hx1 hx2 => himp x hx1 (by omega))
    by_cases hp : P (lo + m) = true
    · have hq := himp (lo + m) (by omega) (by omega) hp
      simp [hp, hq]; omega
    · have hpf : P (lo + m) = false := by cases hval : P (lo + m) <;> simp_all
      simp [hpf]; split <;> omega

private theorem countPred105_periodic_full (P : Nat → Bool)
    (hper : ∀ n, P (n + 105) = P n) (s : Nat) :
    countPred105 P s 105 = countPred105 P 0 105 := by
  induction s with
  | zero => rfl
  | succ m ih =>
    have h1 : countPred105 P m (1 + 105) = countPred105 P m 1 + countPred105 P (m + 1) 105 :=
      countPred105_add P m 1 105
    have h2 : countPred105 P m (105 + 1) = countPred105 P m 105 + countPred105 P (m + 105) 1 :=
      countPred105_add P m 105 1
    have h106 : 1 + 105 = 105 + 1 := rfl
    rw [h106] at h1
    have hbase : countPred105 P (m + 105) 1 = countPred105 P m 1 := by
      simp only [countPred105, Nat.add_zero, hper]
    omega

private theorem countPred105_periodic_bound (P : Nat → Bool) (c_min err : Nat)
    (hper : ∀ n, P (n + 105) = P n)
    (hfull : c_min ≤ countPred105 P 0 105)
    (hrem : ∀ s l, s < 105 → l < 105 → c_min * l ≤ 105 * countPred105 P s l + err)
    (lo len : Nat) :
    c_min * len ≤ 105 * countPred105 P lo len + err := by
  have hshift : ∀ a l, countPred105 P (a + 105) l = countPred105 P a l := by
    intro a l
    induction l with
    | zero => rfl
    | succ m ih =>
      unfold countPred105
      rw [ih]
      have harg : a + 105 + m = (a + m) + 105 := by omega
      rw [harg, hper]
  have hmod_lo : ∀ a l, countPred105 P a l = countPred105 P (a % 105) l := by
    intro a l
    have hq_shift : ∀ q r, countPred105 P (r + 105 * q) l = countPred105 P r l := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q' ih =>
        intro r
        have : r + 105 * (q' + 1) = (r + 105 * q') + 105 := by omega
        rw [this, hshift, ih]
    have hdiv : a % 105 + 105 * (a / 105) = a := by omega
    have hres := hq_shift (a / 105) (a % 105)
    rwa [hdiv] at hres
  have hq : ∀ q a, q * c_min ≤ countPred105 P a (105 * q) := by
    intro q
    induction q with
    | zero => intro a; simp [countPred105]
    | succ q' ih =>
      intro a
      have h1 : 105 * (q' + 1) = 105 * q' + 105 := by omega
      rw [h1, countPred105_add]
      have h2 := ih a
      have h3 : c_min ≤ countPred105 P (a + 105 * q') 105 := by
        rw [countPred105_periodic_full P hper]; exact hfull
      have : (q' + 1) * c_min = q' * c_min + c_min := by rw [Nat.add_mul, Nat.one_mul]
      omega
  have hdecomp : 105 * (len / 105) + len % 105 = len := by omega
  have hcnt_eq : countPred105 P lo len =
      countPred105 P lo (105 * (len / 105)) + countPred105 P (lo + 105 * (len / 105)) (len % 105) := by
    rw [← countPred105_add, hdecomp]
  have hmul_eq : c_min * len = c_min * (105 * (len / 105)) + c_min * (len % 105) := by
    rw [← Nat.mul_add, hdecomp]
  rw [hmul_eq, hcnt_eq, Nat.mul_add]
  have hA := hq (len / 105) lo
  have hB : c_min * (len % 105) ≤ 105 * countPred105 P (lo + 105 * (len / 105)) (len % 105) + err := by
    rw [hmod_lo]; exact hrem _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hA' : c_min * (105 * (len / 105)) ≤ 105 * countPred105 P lo (105 * (len / 105)) := by
    have heq : c_min * (105 * (len / 105)) = 105 * ((len / 105) * c_min) := by
      rw [← Nat.mul_assoc, Nat.mul_comm c_min 105, Nat.mul_assoc, Nat.mul_comm (len / 105) c_min]
    rw [heq]; exact Nat.mul_le_mul_left 105 hA
  omega

-- Single-pass O(210) deficit checker: tracks running maximum of `25000 + 105 * cnt - c_min * k`!
private def prefVal (P : Nat → Bool) (c_min k : Nat) : Nat :=
  25000 + 105 * countPred105 P 0 k - c_min * k

private def checkDeficitFastGo (P : Nat → Bool) (c_min err k cnt maxV : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let v := 25000 + 105 * cnt - c_min * k
    let okFull := if k == 105 then decide (c_min ≤ cnt) else true
    let okDrop := decide (maxV ≤ v + err)
    if okFull && okDrop then
      let newMax := if v > maxV then v else maxV
      checkDeficitFastGo P c_min err (k + 1) (cnt + if P k then 1 else 0) newMax rem
    else false

private def checkDeficitFast (P : Nat → Bool) (c_min err : Nat) : Bool :=
  checkDeficitFastGo P c_min err 0 0 25000 210

private theorem checkDeficitFast_spec (P : Nat → Bool) (c_min err : Nat)
    (hc_le : c_min ≤ 105)
    (h : checkDeficitFast P c_min err = true) :
    c_min ≤ countPred105 P 0 105 ∧
    (∀ s l, s < 105 → l < 105 → c_min * l ≤ 105 * countPred105 P s l + err) := by
  have hgo : ∀ rem k maxV,
      (∀ i, i < k → prefVal P c_min i ≤ maxV) →
      checkDeficitFastGo P c_min err k (countPred105 P 0 k) maxV rem = true →
      (k ≤ 105 → 105 < k + rem → c_min ≤ countPred105 P 0 105) ∧
      (∀ i j, i ≤ j → k ≤ j → j < k + rem → prefVal P c_min i ≤ prefVal P c_min j + err) := by
    intro rem
    induction rem with
    | zero =>
      intro k maxV _ _
      exact ⟨fun _ hlt => by omega, fun _ _ _ _ hlt => by omega⟩
    | succ m ih =>
      intro k maxV hmax hok
      unfold checkDeficitFastGo at hok
      have hv_eq : 25000 + 105 * countPred105 P 0 k - c_min * k = prefVal P c_min k := rfl
      rw [hv_eq] at hok
      by_cases hcond : ((if k == 105 then decide (c_min ≤ countPred105 P 0 k) else true) &&
          decide (maxV ≤ prefVal P c_min k + err)) = true
      · simp only [hcond, ↓reduceIte] at hok
        rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hokFull, hokDrop⟩
        have hstep : countPred105 P 0 k + (if P k = true then 1 else 0) = countPred105 P 0 (k + 1) := by
          change countPred105 P 0 k + (if P k = true then 1 else 0) = countPred105 P 0 k + (if P (0 + k) = true then 1 else 0)
          simp
        rw [hstep] at hok
        let newMax := if prefVal P c_min k > maxV then prefVal P c_min k else maxV
        have hnewMax : ∀ i, i < k + 1 → prefVal P c_min i ≤ newMax := by
          intro i hi
          by_cases hik : i = k
          · subst hik; simp only [newMax]; split <;> omega
          · have := hmax i (by omega); simp only [newMax]; split <;> omega
        rcases ih (k + 1) newMax hnewMax hok with ⟨hfull_rec, hdrop_rec⟩
        refine ⟨?_, ?_⟩
        · intro hk105 h105lt
          by_cases hkeq : k = 105
          · subst hkeq; simp at hokFull; exact hokFull
          · exact hfull_rec (by omega) (by omega)
        · intro i j hij hkj hjlt
          by_cases hjeq : j = k
          · subst hjeq
            by_cases hij_eq : i = j
            · subst hij_eq; omega
            · have := hmax i (by omega); omega
          · exact hdrop_rec i j hij (by omega) (by omega)
      · have hcf : ((if k == 105 then decide (c_min ≤ countPred105 P 0 k) else true) &&
            decide (maxV ≤ prefVal P c_min k + err)) = false := by
          cases hval : ((if k == 105 then decide (c_min ≤ countPred105 P 0 k) else true) &&
            decide (maxV ≤ prefVal P c_min k + err)) <;> simp_all
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hok
  unfold checkDeficitFast at h
  have h0 : (0 : Nat) = countPred105 P 0 0 := rfl
  rw [h0] at h
  rcases hgo 210 0 25000 (fun i hi => by omega) h with ⟨hfull, hdrop⟩
  refine ⟨hfull (by omega) (by omega), ?_⟩
  intro s l hs hl
  have hdj := hdrop s (s + l) (by omega) (by omega) (by omega)
  unfold prefVal at hdj
  have hadd : countPred105 P 0 (s + l) = countPred105 P 0 s + countPred105 P s l := by
    have := countPred105_add P 0 s l; simpa using this
  rw [hadd] at hdj
  have hmul_s : c_min * s ≤ 25000 := by
    have : c_min * s ≤ 105 * 105 := Nat.mul_le_mul hc_le (by omega)
    omega
  have hmul_sl : c_min * (s + l) ≤ 25000 := by
    have : c_min * (s + l) ≤ 105 * 210 := Nat.mul_le_mul hc_le (by omega)
    omega
  rw [Nat.mul_add c_min s l, Nat.mul_add 105] at hdj
  rw [Nat.mul_add c_min s l] at hmul_sl
  omega

private def predC12 (rm b : Nat) : Bool :=
  cop105 b || cop105 (2 * b + (105 - rm % 105))

private def predC13 (rm b : Nat) : Bool :=
  cop105 b || cop105 (3 * b + (105 - rm % 105))

private def predC123 (rm b : Nat) : Bool :=
  cop105 b || cop105 (2 * b + (105 - rm % 105)) || cop105 (3 * b + (210 - 2 * (rm % 105)))

private theorem predC12_add_105 (rm b : Nat) : predC12 rm (b + 105) = predC12 rm b := by
  unfold predC12
  rw [cop105_add_105]
  have h2 : 2 * (b + 105) + (105 - rm % 105) = (2 * b + (105 - rm % 105)) + 105 + 105 := by omega
  rw [h2, cop105_add_105, cop105_add_105]

private theorem predC13_add_105 (rm b : Nat) : predC13 rm (b + 105) = predC13 rm b := by
  unfold predC13
  rw [cop105_add_105]
  have h3 : 3 * (b + 105) + (105 - rm % 105) = (3 * b + (105 - rm % 105)) + 105 + 105 + 105 := by omega
  rw [h3, cop105_add_105, cop105_add_105, cop105_add_105]

private theorem predC123_add_105 (rm b : Nat) : predC123 rm (b + 105) = predC123 rm b := by
  unfold predC123
  rw [cop105_add_105]
  have h2 : 2 * (b + 105) + (105 - rm % 105) = (2 * b + (105 - rm % 105)) + 105 + 105 := by omega
  have h3 : 3 * (b + 105) + (210 - 2 * (rm % 105)) = (3 * b + (210 - 2 * (rm % 105))) + 105 + 105 + 105 := by omega
  rw [h2, h3, cop105_add_105, cop105_add_105, cop105_add_105, cop105_add_105, cop105_add_105]

set_option maxRecDepth 200000 in
private theorem check_def_c1 : checkDeficitFast cop105 48 270 = true := rfl

set_option maxRecDepth 200000 in
private theorem check_def_c12 :
    allBelowAux (fun rm => if !cop105 rm then true else checkDeficitFast (predC12 rm) 81 498) 105 = true := rfl

set_option maxRecDepth 200000 in
private theorem check_def_c13 :
    allBelowAux (fun rm => if !cop105 rm then true else checkDeficitFast (predC13 rm) 90 405) 105 = true := rfl

set_option maxRecDepth 200000 in
private theorem check_def_c123 :
    allBelowAux (fun rm => if !cop105 rm then true else checkDeficitFast (predC123 rm) 101 348) 105 = true := rfl

/-! ### Section 5: Multi-Shift Pigeonhole (`c ∈ {1, 2, 3}`) Contradiction Engine for `u = 105 * p` -/

private def isGoodB_small (r b : Nat) : Bool :=
  cop105 b ||
  (r < 2 * b && cop105 (2 * b - r)) ||
  (r < 3 * b && 3 * b < 2 * r && cop105 (3 * b - r)) ||
  (2 * r < 3 * b && cop105 (3 * b - 2 * r))

private def isGoodB_27_8 (r b : Nat) : Bool :=
  cop105 b ||
  (r < 2 * b && 6 * b ≤ 5 * r && cop105 (2 * b - r)) ||
  (r < 3 * b && 9 * b ≤ 4 * r && cop105 (3 * b - r)) ||
  (2 * r < 3 * b && 9 * b ≤ 7 * r && cop105 (3 * b - 2 * r))

private def countPred105Acc (P : Nat → Bool) (lo : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => countPred105Acc P lo n (acc + if P (lo + n) then 1 else 0)

private theorem countPred105Acc_eq (P : Nat → Bool) (lo : Nat) :
    ∀ n acc, countPred105Acc P lo n acc = acc + countPred105 P lo n := by
  intro n
  induction n with
  | zero => intro acc; simp [countPred105Acc, countPred105]
  | succ m ih =>
    intro acc
    unfold countPred105Acc countPred105
    rw [ih]
    omega

private def checkSmallMultishift (r : Nat) : Bool :=
  if r < 11 || !cop105 r then true
  else
    let cA := countPred105Acc cop105 1 (r - 1) 0
    let cB := countPred105Acc (isGoodB_small r) 1 (r - 1) 0
    decide (r - 1 < cA + cB)

set_option maxRecDepth 200000 in
private theorem check_small_multishift_ok :
    allBelowAux checkSmallMultishift 211 = true := rfl

private theorem countA_plus_countB_small_gt {r : Nat}
    (hr11 : 11 ≤ r) (hr210 : r ≤ 210) (hrcop : Nat.gcd r 105 = 1) :
    r - 1 < countPred105 cop105 1 (r - 1) + countPred105 (isGoodB_small r) 1 (r - 1) := by
  have h := allBelowAux_spec _ 211 check_small_multishift_ok r (by omega)
  unfold checkSmallMultishift at h
  have hrc : cop105 r = true := (cop105_eq_true_iff r).mpr hrcop
  have hlt : decide (r < 11) = false := by simp; omega
  rw [hlt, hrc] at h
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
  rw [countPred105Acc_eq, countPred105Acc_eq] at h
  omega

private def check27_8Multishift (r : Nat) : Bool :=
  if r < 67 || !cop105 r || r == 92 || r == 121 then true
  else
    let cA := countPred105Acc cop105 1 ((7 * r) / 8) 0
    let cB := countPred105Acc (isGoodB_27_8 r) 1 (r - 1) 0
    decide (r - 1 < cA + cB)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
private theorem check_27_8_multishift_part1 :
    allRangeAux check27_8Multishift 67 333 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
private theorem check_27_8_multishift_part2 :
    allRangeAux check27_8Multishift 400 350 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
private theorem check_27_8_multishift_part3 :
    allRangeAux check27_8Multishift 750 330 = true := rfl

private theorem cop105_sub_eq_add_comp {r x : Nat} (h : r < x) :
    cop105 (x - r) = cop105 (x + (105 - r % 105)) := by
  rw [← cop105_mod_105 (x - r), ← cop105_mod_105 (x + (105 - r % 105))]
  congr 1
  have hrm : r % 105 < 105 := Nat.mod_lt r (by omega)
  have hdiv : r = 105 * (r / 105) + r % 105 := by omega
  have heq : (x - r) + 105 * (r / 105 + 1) = x + (105 - r % 105) := by omega
  rw [← heq, Nat.add_mul_mod_self_left]

private theorem cop105_sub_two_eq_add_comp {r x : Nat} (h : 2 * r < x) :
    cop105 (x - 2 * r) = cop105 (x + (210 - 2 * (r % 105))) := by
  rw [← cop105_mod_105 (x - 2 * r), ← cop105_mod_105 (x + (210 - 2 * (r % 105)))]
  congr 1
  have hrm : r % 105 < 105 := Nat.mod_lt r (by omega)
  have hdiv : r = 105 * (r / 105) + r % 105 := by omega
  have heq : (x - 2 * r) + 105 * (2 * (r / 105) + 2) = x + (210 - 2 * (r % 105)) := by omega
  rw [← heq, Nat.add_mul_mod_self_left]

/-- **Theorem 128 (Unconditional Multi-Shift Density `|A_{7/8}| + |B_{27/8}| > r - 1` for `d = 105`)**:
For EVERY prime `r ≥ 67` coprime to `105`, the multi-shift pigeonhole (`c ∈ {1, 2, 3}`)
beats the `2 * φ(105)/105 = 32/35 < 1` barrier with asymptotic density `971/945 > 1`. -/
theorem countA_plus_countB_27_8_gt {r : Nat}
    (hr : IsPrime r) (hr67 : 67 ≤ r) (hrcop : Nat.gcd r 105 = 1) :
    r - 1 < countPred105 cop105 1 ((7 * r) / 8) + countPred105 (isGoodB_27_8 r) 1 (r - 1) := by
  have hrc : cop105 r = true := (cop105_eq_true_iff r).mpr hrcop
  have hne92 : r ≠ 92 := by
    intro h; subst h
    have h2 := hr.2 2 ⟨46, rfl⟩
    omega
  have hne121 : r ≠ 121 := by
    intro h; subst h
    have h11 := hr.2 11 ⟨11, rfl⟩
    omega
  by_cases hlt1080 : r < 1080
  · have hok : check27_8Multishift r = true := by
      by_cases h1 : r < 400
      · exact allRangeAux_spec _ 67 333 check_27_8_multishift_part1 r hr67 (by omega)
      · by_cases h2 : r < 750
        · exact allRangeAux_spec _ 400 350 check_27_8_multishift_part2 r (by omega) (by omega)
        · exact allRangeAux_spec _ 750 330 check_27_8_multishift_part3 r (by omega) (by omega)
    unfold check27_8Multishift at hok
    have hge : decide (r < 67) = false := by simp; omega
    have hb92 : (r == 92) = false := by simp [hne92]
    have hb121 : (r == 121) = false := by simp [hne121]
    rw [hge, hrc, hb92, hb121] at hok
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    rw [countPred105Acc_eq, countPred105Acc_eq] at hok
    omega
  · -- Analytic 7-subinterval periodic deficit proof for ALL r ≥ 1080!
    have hrm_lt : r % 105 < 105 := Nat.mod_lt r (by omega)
    have hrm_cop : cop105 (r % 105) = true := by rw [cop105_mod_105]; exact hrc
    have hc1 := checkDeficitFast_spec cop105 48 270 (by omega) check_def_c1
    have hc12_raw := allBelowAux_spec _ 105 check_def_c12 (r % 105) hrm_lt
    simp only [hrm_cop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc12_raw
    have hc12 := checkDeficitFast_spec (predC12 (r % 105)) 81 498 (by omega) hc12_raw
    have hc13_raw := allBelowAux_spec _ 105 check_def_c13 (r % 105) hrm_lt
    simp only [hrm_cop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc13_raw
    have hc13 := checkDeficitFast_spec (predC13 (r % 105)) 90 405 (by omega) hc13_raw
    have hc123_raw := allBelowAux_spec _ 105 check_def_c123 (r % 105) hrm_lt
    simp only [hrm_cop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc123_raw
    have hc123 := checkDeficitFast_spec (predC123 (r % 105)) 101 348 (by omega) hc123_raw
    -- Bound on A
    let limA := (7 * r) / 8
    have hA : 48 * limA ≤ 105 * countPred105 cop105 1 limA + 270 :=
      countPred105_periodic_bound cop105 48 270 cop105_add_105 hc1.1 hc1.2 1 limA
    -- Partition [1, r - 1] into 7 subintervals
    let k1 := r / 3
    let k2 := (4 * r) / 9
    let k3 := r / 2
    let k4 := (2 * r) / 3
    let k5 := (7 * r) / 9
    let k6 := (5 * r) / 6
    let B := isGoodB_27_8 r
    have hsplit : countPred105 B 1 (r - 1) =
        countPred105 B 1 k1 +
        countPred105 B (1 + k1) (k2 - k1) +
        countPred105 B (1 + k2) (k3 - k2) +
        countPred105 B (1 + k3) (k4 - k3) +
        countPred105 B (1 + k4) (k5 - k4) +
        countPred105 B (1 + k5) (k6 - k5) +
        countPred105 B (1 + k6) (r - 1 - k6) := by
      have s1 : countPred105 B 1 k2 = countPred105 B 1 k1 + countPred105 B (1 + k1) (k2 - k1) := by
        have e : k1 + (k2 - k1) = k2 := by omega
        rw [← countPred105_add, e]
      have s2 : countPred105 B 1 k3 = countPred105 B 1 k2 + countPred105 B (1 + k2) (k3 - k2) := by
        have e : k2 + (k3 - k2) = k3 := by omega
        rw [← countPred105_add, e]
      have s3 : countPred105 B 1 k4 = countPred105 B 1 k3 + countPred105 B (1 + k3) (k4 - k3) := by
        have e : k3 + (k4 - k3) = k4 := by omega
        rw [← countPred105_add, e]
      have s4 : countPred105 B 1 k5 = countPred105 B 1 k4 + countPred105 B (1 + k4) (k5 - k4) := by
        have e : k4 + (k5 - k4) = k5 := by omega
        rw [← countPred105_add, e]
      have s5 : countPred105 B 1 k6 = countPred105 B 1 k5 + countPred105 B (1 + k5) (k6 - k5) := by
        have e : k5 + (k6 - k5) = k6 := by omega
        rw [← countPred105_add, e]
      have s6 : countPred105 B 1 (r - 1) = countPred105 B 1 k6 + countPred105 B (1 + k6) (r - 1 - k6) := by
        have e : k6 + (r - 1 - k6) = r - 1 := by omega
        rw [← countPred105_add, e]
      omega
    -- Subinterval monotonicity into B
    have hB1 : countPred105 cop105 1 k1 ≤ countPred105 B 1 k1 :=
      countPred105_mono_pred 1 k1 (fun b _ _ hb => by unfold B isGoodB_27_8; simp [hb])
    have hB2 : countPred105 (predC13 (r % 105)) (1 + k1) (k2 - k1) ≤ countPred105 B (1 + k1) (k2 - k1) := by
      apply countPred105_mono_pred
      intro b hb1 hb2 hp
      unfold predC13 at hp
      rw [Nat.mod_mod] at hp
      unfold B isGoodB_27_8
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
      rcases hp with hc | hc3
      · exact Or.inl (Or.inl (Or.inl hc))
      · refine Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩)
        rw [cop105_sub_eq_add_comp (by omega : r < 3 * b)]; exact hc3
    have hB3 : countPred105 cop105 (1 + k2) (k3 - k2) ≤ countPred105 B (1 + k2) (k3 - k2) :=
      countPred105_mono_pred _ _ (fun b _ _ hb => by unfold B isGoodB_27_8; simp [hb])
    have hB4 : countPred105 (predC12 (r % 105)) (1 + k3) (k4 - k3) ≤ countPred105 B (1 + k3) (k4 - k3) := by
      apply countPred105_mono_pred
      intro b hb1 hb2 hp
      unfold predC12 at hp
      rw [Nat.mod_mod] at hp
      unfold B isGoodB_27_8
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
      rcases hp with hc | hc2
      · exact Or.inl (Or.inl (Or.inl hc))
      · refine Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩))
        rw [cop105_sub_eq_add_comp (by omega : r < 2 * b)]; exact hc2
    have hB5 : countPred105 (predC123 (r % 105)) (1 + k4) (k5 - k4) ≤ countPred105 B (1 + k4) (k5 - k4) := by
      apply countPred105_mono_pred
      intro b hb1 hb2 hp
      unfold predC123 at hp
      rw [Nat.mod_mod] at hp
      unfold B isGoodB_27_8
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
      rcases hp with (hc | hc2) | hc3
      · exact Or.inl (Or.inl (Or.inl hc))
      · refine Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩))
        rw [cop105_sub_eq_add_comp (by omega : r < 2 * b)]; exact hc2
      · refine Or.inr ⟨⟨by omega, by omega⟩, ?_⟩
        rw [cop105_sub_two_eq_add_comp (by omega : 2 * r < 3 * b)]; exact hc3
    have hB6 : countPred105 (predC12 (r % 105)) (1 + k5) (k6 - k5) ≤ countPred105 B (1 + k5) (k6 - k5) := by
      apply countPred105_mono_pred
      intro b hb1 hb2 hp
      unfold predC12 at hp
      rw [Nat.mod_mod] at hp
      unfold B isGoodB_27_8
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
      rcases hp with hc | hc2
      · exact Or.inl (Or.inl (Or.inl hc))
      · refine Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩))
        rw [cop105_sub_eq_add_comp (by omega : r < 2 * b)]; exact hc2
    have hB7 : countPred105 cop105 (1 + k6) (r - 1 - k6) ≤ countPred105 B (1 + k6) (r - 1 - k6) :=
      countPred105_mono_pred _ _ (fun b _ _ hb => by unfold B isGoodB_27_8; simp [hb])
    -- Periodic bounds on all 7 subintervals
    have p1 := countPred105_periodic_bound cop105 48 270 cop105_add_105 hc1.1 hc1.2 1 k1
    have p2 := countPred105_periodic_bound (predC13 (r % 105)) 90 405 (predC13_add_105 _) hc13.1 hc13.2 (1 + k1) (k2 - k1)
    have p3 := countPred105_periodic_bound cop105 48 270 cop105_add_105 hc1.1 hc1.2 (1 + k2) (k3 - k2)
    have p4 := countPred105_periodic_bound (predC12 (r % 105)) 81 498 (predC12_add_105 _) hc12.1 hc12.2 (1 + k3) (k4 - k3)
    have p5 := countPred105_periodic_bound (predC123 (r % 105)) 101 348 (predC123_add_105 _) hc123.1 hc123.2 (1 + k4) (k5 - k4)
    have p6 := countPred105_periodic_bound (predC12 (r % 105)) 81 498 (predC12_add_105 _) hc12.1 hc12.2 (1 + k5) (k6 - k5)
    have p7 := countPred105_periodic_bound cop105 48 270 cop105_add_105 hc1.1 hc1.2 (1 + k6) (r - 1 - k6)
    have hsum : 48 * limA + 48 * k1 + 90 * (k2 - k1) + 48 * (k3 - k2) + 81 * (k4 - k3) +
        101 * (k5 - k4) + 81 * (k6 - k5) + 48 * (r - 1 - k6) ≤
        105 * (countPred105 cop105 1 limA + countPred105 B 1 (r - 1)) + 2829 := by
      have hB_tot : 48 * k1 + 90 * (k2 - k1) + 48 * (k3 - k2) + 81 * (k4 - k3) +
          101 * (k5 - k4) + 81 * (k6 - k5) + 48 * (r - 1 - k6) ≤
          105 * countPred105 B 1 (r - 1) + 2559 := by
        rw [hsplit]
        have q1 : 48 * k1 ≤ 105 * countPred105 B 1 k1 + 270 := by omega
        have q2 : 90 * (k2 - k1) ≤ 105 * countPred105 B (1 + k1) (k2 - k1) + 405 := by omega
        have q3 : 48 * (k3 - k2) ≤ 105 * countPred105 B (1 + k2) (k3 - k2) + 270 := by omega
        have q4 : 81 * (k4 - k3) ≤ 105 * countPred105 B (1 + k3) (k4 - k3) + 498 := by omega
        have q5 : 101 * (k5 - k4) ≤ 105 * countPred105 B (1 + k4) (k5 - k4) + 348 := by omega
        have q6 : 81 * (k6 - k5) ≤ 105 * countPred105 B (1 + k5) (k6 - k5) + 498 := by omega
        have q7 : 48 * (r - 1 - k6) ≤ 105 * countPred105 B (1 + k6) (r - 1 - k6) + 270 := by omega
        omega
      omega
    have hlin : 105 * (r - 1) + 2829 < 48 * limA + 48 * k1 + 90 * (k2 - k1) + 48 * (k3 - k2) +
        81 * (k4 - k3) + 101 * (k5 - k4) + 81 * (k6 - k5) + 48 * (r - 1 - k6) := by
      have hk1 : 3 * k1 ≤ r ∧ r < 3 * (k1 + 1) := by omega
      have hk2 : 9 * k2 ≤ 4 * r ∧ 4 * r < 9 * (k2 + 1) := by omega
      have hk3 : 2 * k3 ≤ r ∧ r < 2 * (k3 + 1) := by omega
      have hk4 : 3 * k4 ≤ 2 * r ∧ 2 * r < 3 * (k4 + 1) := by omega
      have hk5 : 9 * k5 ≤ 7 * r ∧ 7 * r < 9 * (k5 + 1) := by omega
      have hk6 : 6 * k6 ≤ 5 * r ∧ 5 * r < 6 * (k6 + 1) := by omega
      have hlim : 8 * limA ≤ 7 * r ∧ 7 * r < 8 * (limA + 1) := by omega
      omega
    change r - 1 < countPred105 cop105 1 limA + countPred105 B 1 (r - 1)
    omega

/-! ### Section 5b: Modular-Inverse Pigeonhole & `InCleanClosure` Contradiction Theorems -/

private def predList105 (P : Nat → Bool) (n : Nat) : List Nat :=
  ((List.range n).map (· + 1)).filter P

private theorem predList105_length (P : Nat → Bool) (n : Nat) :
    (predList105 P n).length = countPred105 P 1 n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold predList105 countPred105
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.filter_append, List.length_append]
    unfold predList105 at ih
    rw [ih]
    have hm : 1 + m = m + 1 := by omega
    rw [hm]
    by_cases hp : P (m + 1) = true
    · simp [hp]
    · have hpf : P (m + 1) = false := by cases hval : P (m + 1) <;> simp_all
      simp [hpf]

private theorem nodup_filter_105 (P : Nat → Bool) :
    ∀ (l : List Nat), l.Nodup → (l.filter P).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases hp : P a = true
    · simp only [hp, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩
    · have hpf : P a = false := by cases hval : P a <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2

private theorem nodup_predList105 (P : Nat → Bool) (n : Nat) : (predList105 P n).Nodup := by
  unfold predList105
  apply nodup_filter_105
  have hmap : ∀ (l : List Nat), l.Nodup → (l.map (· + 1)).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
      have heq : b = a := by omega
      exact hnd.1 (heq ▸ hb)
  exact hmap (List.range n) List.nodup_range

private theorem mem_predList105_iff {P : Nat → Bool} {n x : Nat} :
    x ∈ predList105 P n ↔ 1 ≤ x ∧ x ≤ n ∧ P x = true := by
  unfold predList105
  simp only [List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hP⟩; exact ⟨by omega, by omega, hP⟩
  · rintro ⟨h1, h2, hP⟩; exact ⟨⟨x - 1, by omega, by omega⟩, hP⟩

private theorem exists_mem_of_length_sum_gt_105 (l1 l2 U : List Nat)
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hsub1 : ∀ x ∈ l1, x ∈ U) (hsub2 : ∀ x ∈ l2, x ∈ U)
    (hgt : U.length < l1.length + l2.length) :
    ∃ x, x ∈ l1 ∧ x ∈ l2 := by
  apply Classical.byContradiction
  intro hnone
  have hdisj : ∀ x ∈ l1, x ∉ l2 := fun x hx1 hx2 => hnone ⟨x, hx1, hx2⟩
  have hnd : (l1 ++ l2).Nodup := by
    rw [List.nodup_append]
    exact ⟨h1, h2, fun x hx1 y hy2 heq => hdisj x hx1 (heq ▸ hy2)⟩
  have hsub : ∀ x ∈ l1 ++ l2, x ∈ U := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hsub1 x h
    · exact hsub2 x h
  have hle : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro B _ _; simp
    | cons a t ih =>
      intro B hndA hsubA
      rw [List.nodup_cons] at hndA
      have haB : a ∈ B := hsubA a (by simp)
      have hlen_er : (B.erase a).length + 1 = B.length := by
        have := List.length_erase_of_mem haB
        have hpos : 0 < B.length := List.length_pos_of_mem haB
        omega
      have hsub_t : ∀ x ∈ t, x ∈ B.erase a := fun x hxt => by
        have hne : x ≠ a := fun heq => hndA.1 (heq ▸ hxt)
        exact List.mem_erase_of_ne hne |>.mpr (hsubA x (by simp [hxt]))
      have hrec := ih (B.erase a) hndA.2 hsub_t
      simp; omega
  have hbound := hle (l1 ++ l2) U hnd hsub
  rw [List.length_append] at hbound
  omega

private theorem exists_mod_inv_prime_105 {r y : Nat}
    (hr : IsPrime r) (hy1 : 1 ≤ y) (hyr : y < r) :
    ∃ z, 1 ≤ z ∧ z < r ∧ (y * z) % r = 1 := by
  have hcop : Nat.gcd y r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun h => by
    have := Nat.le_of_dvd hy1 h; omega)
  rcases exists_mod_inv hr.1 hcop with ⟨z, hzr, hz1⟩
  rw [Nat.mul_comm] at hz1
  have hzp : 1 ≤ z := by
    by_cases h0 : z = 0
    · subst h0; simp at hz1
    · omega
  exact ⟨z, hzp, hzr, hz1⟩

private theorem pigeonhole_pred_inv_105 {u r limA : Nat} {PA PB : Nat → Bool}
    (hr : IsPrime r) (hr_cop : Nat.gcd r u = 1)
    (hlimA : limA ≤ r - 1)
    (hcnt : r - 1 < countPred105 PA 1 limA + countPred105 PB 1 (r - 1)) :
    ∃ a b, 1 ≤ a ∧ a ≤ limA ∧ PA a = true ∧
           1 ≤ b ∧ b ≤ r - 1 ∧ PB b = true ∧
           r ∣ (a * b + u) := by
  have hr2 : 2 ≤ r := hr.1
  have hu_mod_ne0 : u % r ≠ 0 := by
    intro h0
    have hrg : r ∣ Nat.gcd r u := Nat.dvd_gcd (Nat.dvd_refl r) (Nat.dvd_of_mod_eq_zero h0)
    rw [hr_cop] at hrg
    have := Nat.le_of_dvd (by omega) hrg; omega
  let invMod (b : Nat) : Nat :=
    if h : 1 ≤ b ∧ b < r then
      let z := Classical.choose (exists_mod_inv_prime_105 hr h.1 h.2)
      ((r - u % r) * z) % r
    else 0
  have hinv_spec : ∀ b, 1 ≤ b → b < r →
      1 ≤ invMod b ∧ invMod b < r ∧ r ∣ (invMod b * b + u) := by
    intro b hb1 hbr
    have hd : invMod b = ((r - u % r) * Classical.choose (exists_mod_inv_prime_105 hr hb1 hbr)) % r := by
      simp only [invMod, hb1, hbr, and_self, ↓reduceDIte]
    rw [hd]
    have hz := Classical.choose_spec (exists_mod_inv_prime_105 hr hb1 hbr)
    let z := Classical.choose (exists_mod_inv_prime_105 hr hb1 hbr)
    have hz_spec : 1 ≤ z ∧ z < r ∧ (b * z) % r = 1 := hz
    have hlt : ((r - u % r) * z) % r < r := Nat.mod_lt _ (by omega)
    have hne0 : ((r - u % r) * z) % r ≠ 0 := by
      intro h0
      have hdvd : r ∣ (r - u % r) * z := Nat.dvd_of_mod_eq_zero h0
      have hcop_z : Nat.gcd z r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun h => by
        have := Nat.le_of_dvd hz_spec.1 h; omega)
      have hdvd' : r ∣ (r - u % r) := by
        rw [Nat.mul_comm] at hdvd; exact dvd_of_coprime_mul hcop_z hdvd
      have hlt_u : u % r < r := Nat.mod_lt u (by omega)
      have := Nat.le_of_dvd (by omega) hdvd'; omega
    have hmul_mod : (((r - u % r) * z) % r * b + u) % r = 0 := by
      have h1 : (((r - u % r) * z) % r * b) % r = ((r - u % r) * (b * z)) % r := by
        calc (((r - u % r) * z) % r * b) % r
            = (((r - u % r) * z) * b) % r := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((r - u % r) * (b * z)) % r := by rw [Nat.mul_assoc, Nat.mul_comm z b]
      have h2 : ((r - u % r) * (b * z)) % r = (r - u % r) % r := by
        rw [Nat.mul_mod, hz_spec.2.2, Nat.mul_one, Nat.mod_mod]
      have h3 : (((r - u % r) * z) % r * b + u) % r = ((r - u % r) % r + u % r) % r := by
        rw [Nat.add_mod, h1, h2]
      rw [h3]
      have hlt_u : u % r < r := Nat.mod_lt u (by omega)
      rw [Nat.mod_eq_of_lt (by omega : r - u % r < r)]
      have hsum : r - u % r + u % r = r := by omega
      rw [hsum, Nat.mod_self]
    change 1 ≤ ((r - u % r) * z) % r ∧ ((r - u % r) * z) % r < r ∧ r ∣ (((r - u % r) * z) % r * b + u)
    exact ⟨by omega, hlt, Nat.dvd_of_mod_eq_zero hmul_mod⟩
  have hinv_inj : ∀ b1 b2, 1 ≤ b1 → b1 < r → 1 ≤ b2 → b2 < r → invMod b1 = invMod b2 → b1 = b2 := by
    intro b1 b2 hb1 hb1r hb2 hb2r heq
    have hs1 := hinv_spec b1 hb1 hb1r
    have hs2 := hinv_spec b2 hb2 hb2r
    rw [heq] at hs1
    have hcop_x : Nat.gcd (invMod b2) r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun h => by
      have := Nat.le_of_dvd hs2.1 h; omega)
    rcases hs1.2.2 with ⟨k1, hk1⟩
    rcases hs2.2.2 with ⟨k2, hk2⟩
    by_cases hle : b1 ≤ b2
    · have hd : r ∣ invMod b2 * (b2 - b1) := ⟨k2 - k1, by
        have h1 : invMod b2 * b2 - invMod b2 * b1 = r * k2 - r * k1 := by omega
        rw [Nat.mul_sub, Nat.mul_sub]; exact h1⟩
      have hd' : r ∣ (b2 - b1) := dvd_of_coprime_mul hcop_x hd
      by_cases h0 : b2 - b1 = 0
      · omega
      · have := Nat.le_of_dvd (by omega) hd'; omega
    · have hd : r ∣ invMod b2 * (b1 - b2) := ⟨k1 - k2, by
        have h1 : invMod b2 * b1 - invMod b2 * b2 = r * k1 - r * k2 := by omega
        rw [Nat.mul_sub, Nat.mul_sub]; exact h1⟩
      have hd' : r ∣ (b1 - b2) := dvd_of_coprime_mul hcop_x hd
      have := Nat.le_of_dvd (by omega) hd'; omega
  let l1 := predList105 PA limA
  let l2 := (predList105 PB (r - 1)).map invMod
  let U := (List.range (r - 1)).map (· + 1)
  have hnd_map : ∀ (l : List Nat), l.Nodup → (∀ b ∈ l, 1 ≤ b ∧ b < r) → (l.map invMod).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hnd hmem_src
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun b hb => hmem_src b (by simp [hb]))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
      have ha_b := hmem_src a (by simp)
      have hb_b := hmem_src b (by simp [hb])
      have heq := hinv_inj b a hb_b.1 hb_b.2 ha_b.1 ha_b.2 hba
      exact hnd.1 (by rw [← heq]; exact hb)
  have hnd2 : l2.Nodup := hnd_map (predList105 PB (r - 1)) (nodup_predList105 PB (r - 1)) (fun b hb => by
    have ⟨h1, h2, _⟩ := mem_predList105_iff.mp hb; exact ⟨h1, by omega⟩)
  have hsub1 : ∀ x ∈ l1, x ∈ U := fun x hx => by
    have ⟨hx1, hxl, _⟩ := mem_predList105_iff.mp hx
    simp only [U, List.mem_map, List.mem_range]; exact ⟨x - 1, by omega, by omega⟩
  have hsub2 : ∀ x ∈ l2, x ∈ U := fun x hx => by
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    have ⟨hb1, hbr, _⟩ := mem_predList105_iff.mp hb
    have hs := hinv_spec b hb1 (by omega)
    simp only [U, List.mem_map, List.mem_range]; exact ⟨invMod b - 1, by omega, by omega⟩
  have hgt : U.length < l1.length + l2.length := by
    simp only [U, l1, l2, List.length_map, List.length_range, predList105_length]
    exact hcnt
  rcases exists_mem_of_length_sum_gt_105 l1 l2 U (nodup_predList105 PA limA) hnd2 hsub1 hsub2 hgt with
    ⟨a, ha1, ha2⟩
  rcases List.mem_map.mp ha2 with ⟨b, hb, rfl⟩
  have ⟨ha1', hal, hPa⟩ := mem_predList105_iff.mp ha1
  have ⟨hb1', hbr, hPb⟩ := mem_predList105_iff.mp hb
  have hs := hinv_spec b hb1' (by omega)
  exact ⟨invMod b, b, ha1', hal, hPa, hb1', hbr, hPb, hs.2.2⟩

private theorem coprime_105p_of_lt_p {p x : Nat} (hp : IsPrime p)
    (hx1 : 1 ≤ x) (hxp : x < p) (hcop105 : Nat.gcd x 105 = 1) :
    Nat.gcd x (105 * p) = 1 := by
  have hxp_cop : Nat.gcd x p = 1 := gcd_prime_eq_one_of_not_dvd hp (fun h => by
    have := Nat.le_of_dvd hx1 h; omega)
  rw [Nat.gcd_comm]
  have h1 : Nat.gcd 105 x = 1 := by rw [Nat.gcd_comm]; exact hcop105
  have h2 : Nat.gcd p x = 1 := by rw [Nat.gcd_comm]; exact hxp_cop
  exact gcd_mul_eq_one hx1 h1 h2

private theorem inCleanClosure_of_multishift_witness {p r a y : Nat} (c : Nat)
    (hp : IsPrime p) (hr : IsPrime r) (hrp : r < p)
    (ha1 : 1 ≤ a) (har : a < r) (ha105 : Nat.gcd a 105 = 1)
    (hy1 : 1 ≤ y) (hyr : y < r) (hy105 : Nat.gcd y 105 = 1)
    (hc1 : 1 ≤ c) (hc3 : c ≤ 3)
    (hprod : a * y < (4 - c) * (105 * p))
    (hdvd : r ∣ a * y + c * (105 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (105 * p) = 1 → InCleanClosure (105 * p) x) :
    InCleanClosure (105 * p) r := by
  let u := 105 * p
  have hu_ge : 3 ≤ u := by have := hp.1; omega
  have hru : r < u := by omega
  have ha_cop : Nat.gcd a u = 1 := coprime_105p_of_lt_p hp ha1 (by omega) ha105
  have hy_cop : Nat.gcd y u = 1 := coprime_105p_of_lt_p hp hy1 (by omega) hy105
  have ha_in : InCleanClosure u a := hmin a ha1 har ha_cop
  have hy_in : InCleanClosure u y := hmin y hy1 hyr hy_cop
  have hay_ne0 : (a * y) % u ≠ 0 := by
    have hcop_ay := gcd_mul_eq_one (by omega : 1 ≤ u) ha_cop hy_cop
    intro h0
    have hg : u ∣ Nat.gcd (a * y) u := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_refl _)
    rw [hcop_ay] at hg
    have := Nat.le_of_dvd (by omega) hg; omega
  have h4u : a * y < 4 * u := Nat.lt_of_lt_of_le hprod (Nat.mul_le_mul_right u (by omega))
  have hay_in : InCleanClosure u ((a * y) % u) :=
    InCleanClosure.of_mul ha_in hy_in (Nat.le_of_lt h4u) hay_ne0
  have hprod' : a * y < u * (4 - c) := by rw [Nat.mul_comm u (4 - c)]; exact hprod
  have hq_lt : (a * y) / u < 4 - c := Nat.div_lt_of_lt_mul hprod'
  have hdiv_eq : (a * y) % u + ((a * y) / u + c) * u = a * y + c * u := by
    have hdm : u * ((a * y) / u) + (a * y) % u = a * y := Nat.div_add_mod (a * y) u
    have hmul : ((a * y) / u + c) * u = u * ((a * y) / u) + c * u := by
      rw [Nat.add_mul, Nat.mul_comm ((a * y) / u) u]
    omega
  have hr_dvd' : r ∣ (a * y) % u + ((a * y) / u + c) * u := by
    rw [hdiv_eq]; exact hdvd
  have hstep := InCleanClosure.of_dvd hay_in (by omega : (a * y) / u + c ≤ 3) hr_dvd'
    (by rw [Nat.mod_eq_of_lt hru]; have := hr.1; omega)
  rwa [Nat.mod_eq_of_lt hru] at hstep

private theorem dvd_shift_sub {r a b u : Nat} (c q : Nat)
    (hdvd : r ∣ a * b + u) (hle : q * r ≤ c * b) :
    r ∣ a * (c * b - q * r) + c * u := by
  rcases hdvd with ⟨k, hk⟩
  have hle' : a * (q * r) ≤ a * (c * b) := Nat.mul_le_mul_left a hle
  have heq : a * (c * b - q * r) + c * u + a * (q * r) = c * (a * b + u) := by
    rw [Nat.mul_sub]
    have h1 : a * (c * b) - a * (q * r) + c * u + a * (q * r) = a * (c * b) + c * u := by omega
    rw [h1, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a c, Nat.mul_assoc]
  have hmul : r * (c * k) = c * (a * b + u) := by
    rw [hk, ← Nat.mul_assoc, Nat.mul_comm r c, Nat.mul_assoc]
  have hmul2 : r * (a * q) = a * (q * r) := by
    rw [← Nat.mul_assoc, Nat.mul_comm r a, Nat.mul_assoc, Nat.mul_comm r q]
  refine ⟨c * k - a * q, ?_⟩
  rw [Nat.mul_sub r (c * k) (a * q), hmul, hmul2]
  omega

/-- **Theorem 129 (Multi-Shift Pigeonhole Contradiction for `u = 105 * p`, Small Range `r^2 < u`)**:
If `11 ≤ r ≤ 210` is a prime with `r < p`, `gcd(r, 105) = 1`, `r^2 < 105 * p`, and every smaller
unit `< r` is in `InCleanClosure (105 * p)`, then `r ∈ InCleanClosure (105 * p)`. -/
theorem inCleanClosure_contradict_of_multishift_105_small {p r : Nat}
    (hp : IsPrime p) (hr : IsPrime r) (hr11 : 11 ≤ r) (hr210 : r ≤ 210)
    (hrp : r < p) (hrcop : Nat.gcd r 105 = 1) (hr2 : r * r < 105 * p)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (105 * p) = 1 → InCleanClosure (105 * p) x) :
    InCleanClosure (105 * p) r := by
  have hrcop_u : Nat.gcd r (105 * p) = 1 := coprime_105p_of_lt_p hp (by omega) hrp hrcop
  have hcnt := countA_plus_countB_small_gt hr11 hr210 hrcop
  rcases pigeonhole_pred_inv_105 hr hrcop_u (Nat.le_refl (r - 1)) hcnt with
    ⟨a, b, ha1, har, hPa, hb1, hbr, hPb, hdvd⟩
  have ha105 : Nat.gcd a 105 = 1 := (cop105_eq_true_iff a).mp hPa
  unfold isGoodB_small at hPb
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hPb
  have hlt_u : ∀ y, y < r → a * y < 105 * p := fun y hy =>
    Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt (by omega : a < r) hy) hr2
  rcases hPb with ((h1 | ⟨h2lt, h2c⟩) | ⟨⟨h3lt, h3gt⟩, h3c⟩) | ⟨h4lt, h4c⟩
  · exact inCleanClosure_of_multishift_witness 1 hp hr hrp ha1 (by omega) ha105
      hb1 (by omega) ((cop105_eq_true_iff b).mp h1) (by omega) (by omega)
      (by have := hlt_u b (by omega); omega) (by simpa using hdvd) hmin
  · exact inCleanClosure_of_multishift_witness 2 hp hr hrp ha1 (by omega) ha105
      (by omega : 1 ≤ 2 * b - r) (by omega : 2 * b - r < r) ((cop105_eq_true_iff _).mp h2c)
      (by omega) (by omega)
      (by have := hlt_u (2 * b - r) (by omega); omega)
      (by simpa using dvd_shift_sub 2 1 hdvd (by omega)) hmin
  · exact inCleanClosure_of_multishift_witness 3 hp hr hrp ha1 (by omega) ha105
      (by omega : 1 ≤ 3 * b - r) (by omega : 3 * b - r < r) ((cop105_eq_true_iff _).mp h3c)
      (by omega) (by omega)
      (by have := hlt_u (3 * b - r) (by omega); omega)
      (by simpa using dvd_shift_sub 3 1 hdvd (by omega)) hmin
  · exact inCleanClosure_of_multishift_witness 3 hp hr hrp ha1 (by omega) ha105
      (by omega : 1 ≤ 3 * b - 2 * r) (by omega : 3 * b - 2 * r < r) ((cop105_eq_true_iff _).mp h4c)
      (by omega) (by omega)
      (by have := hlt_u (3 * b - 2 * r) (by omega); omega)
      (by simpa using dvd_shift_sub 3 2 hdvd (by omega)) hmin

/-- **Theorem 130 (Multi-Shift Pigeonhole Contradiction for `u = 105 * p`, `8 * r^2 ≤ 27 * u`)**:
For EVERY prime `r ≥ 67` with `r < p`, `gcd(r, 105) = 1`, `8 * r^2 ≤ 27 * (105 * p)`,
and every smaller unit `< r` in `InCleanClosure (105 * p)`, we have `r ∈ InCleanClosure (105 * p)`. -/
theorem inCleanClosure_contradict_of_multishift_105_27_8 {p r : Nat}
    (hp : IsPrime p) (hr : IsPrime r) (hr67 : 67 ≤ r)
    (hrp : r < p) (hrcop : Nat.gcd r 105 = 1) (hr2 : 8 * (r * r) ≤ 27 * (105 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (105 * p) = 1 → InCleanClosure (105 * p) x) :
    InCleanClosure (105 * p) r := by
  have hrcop_u : Nat.gcd r (105 * p) = 1 := coprime_105p_of_lt_p hp (by omega) hrp hrcop
  have hcnt := countA_plus_countB_27_8_gt hr hr67 hrcop
  have hlimA : (7 * r) / 8 ≤ r - 1 := by omega
  rcases pigeonhole_pred_inv_105 hr hrcop_u hlimA hcnt with
    ⟨a, b, ha1, halim, hPa, hb1, hbr, hPb, hdvd⟩
  have ha105 : Nat.gcd a 105 = 1 := (cop105_eq_true_iff a).mp hPa
  have ha8 : 8 * a ≤ 7 * r := by omega
  have hu_pos : 0 < 105 * p := by have := hp.1; omega
  unfold isGoodB_27_8 at hPb
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hPb
  rcases hPb with ((h1 | ⟨⟨h2lt, h2le⟩, h2c⟩) | ⟨⟨h3lt, h3le⟩, h3c⟩) | ⟨⟨h4lt, h4le⟩, h4c⟩
  · -- c = 1: y = b < r, a * y < 3 * u
    have hprod : a * b < 3 * (105 * p) := by
      have h1' : (8 * a) * (8 * b) < (7 * r) * (8 * r) :=
        Nat.mul_lt_mul_of_le_of_lt ha8 (by omega : 8 * b < 8 * r) (by omega)
      have h2' : 64 * (a * b) = (8 * a) * (8 * b) := by
        calc 64 * (a * b) = (8 * 8) * (a * b) := rfl
          _ = 8 * (8 * (a * b)) := Nat.mul_assoc 8 8 (a * b)
          _ = 8 * (a * (8 * b)) := by rw [← Nat.mul_assoc 8 a b, Nat.mul_comm 8 a, Nat.mul_assoc]
          _ = (8 * a) * (8 * b) := by rw [← Nat.mul_assoc]
      have h3' : (7 * r) * (8 * r) = 7 * (8 * (r * r)) := by
        calc (7 * r) * (8 * r) = 7 * (r * (8 * r)) := by rw [Nat.mul_assoc]
          _ = 7 * (8 * (r * r)) := by rw [← Nat.mul_assoc r 8 r, Nat.mul_comm r 8, Nat.mul_assoc]
      omega
    exact inCleanClosure_of_multishift_witness 1 hp hr hrp ha1 (by omega) ha105
      hb1 (by omega) ((cop105_eq_true_iff b).mp h1) (by omega) (by omega)
      (by simpa using hprod) (by simpa using hdvd) hmin
  · -- c = 2: y = 2*b - r, 3*y ≤ 2*r, a * y < 2 * u
    let y := 2 * b - r
    have h3y : 3 * y ≤ 2 * r := by omega
    have hprod : a * y < 2 * (105 * p) := by
      have h1' : (8 * a) * (3 * y) ≤ (7 * r) * (2 * r) := Nat.mul_le_mul ha8 h3y
      have h2' : 24 * (a * y) = (8 * a) * (3 * y) := by
        calc 24 * (a * y) = (8 * 3) * (a * y) := rfl
          _ = 8 * (3 * (a * y)) := Nat.mul_assoc 8 3 (a * y)
          _ = 8 * (a * (3 * y)) := by rw [← Nat.mul_assoc 3 a y, Nat.mul_comm 3 a, Nat.mul_assoc]
          _ = (8 * a) * (3 * y) := by rw [← Nat.mul_assoc]
      have h3' : 4 * ((7 * r) * (2 * r)) = 7 * (8 * (r * r)) := by
        have : (7 * r) * (2 * r) = 14 * (r * r) := by
          calc (7 * r) * (2 * r) = 7 * (r * (2 * r)) := by rw [Nat.mul_assoc]
            _ = 7 * (2 * (r * r)) := by rw [← Nat.mul_assoc r 2 r, Nat.mul_comm r 2, Nat.mul_assoc]
            _ = 14 * (r * r) := by rw [← Nat.mul_assoc]
        omega
      omega
    exact inCleanClosure_of_multishift_witness 2 hp hr hrp ha1 (by omega) ha105
      (by omega : 1 ≤ y) (by omega : y < r) ((cop105_eq_true_iff y).mp h2c)
      (by omega) (by omega)
      (by simpa using hprod)
      (by simpa using dvd_shift_sub 2 1 hdvd (by omega)) hmin
  · -- c = 3: y = 3*b - r, 3*y ≤ r, a * y < u
    let y := 3 * b - r
    have h3y : 3 * y ≤ r := by omega
    have hprod : a * y < 105 * p := by
      have h1' : (8 * a) * (3 * y) ≤ (7 * r) * r := Nat.mul_le_mul ha8 h3y
      have h2' : 24 * (a * y) = (8 * a) * (3 * y) := by
        calc 24 * (a * y) = (8 * 3) * (a * y) := rfl
          _ = 8 * (3 * (a * y)) := Nat.mul_assoc 8 3 (a * y)
          _ = 8 * (a * (3 * y)) := by rw [← Nat.mul_assoc 3 a y, Nat.mul_comm 3 a, Nat.mul_assoc]
          _ = (8 * a) * (3 * y) := by rw [← Nat.mul_assoc]
      have h3' : 8 * ((7 * r) * r) = 7 * (8 * (r * r)) := by
        rw [Nat.mul_assoc 7 r r]; omega
      omega
    exact inCleanClosure_of_multishift_witness 3 hp hr hrp ha1 (by omega) ha105
      (by omega : 1 ≤ y) (by omega : y < r) ((cop105_eq_true_iff y).mp h3c)
      (by omega) (by omega)
      (by simpa using hprod)
      (by simpa using dvd_shift_sub 3 1 hdvd (by omega)) hmin
  · -- c = 3: y = 3*b - 2*r, 3*y ≤ r, a * y < u
    let y := 3 * b - 2 * r
    have h3y : 3 * y ≤ r := by omega
    have hprod : a * y < 105 * p := by
      have h1' : (8 * a) * (3 * y) ≤ (7 * r) * r := Nat.mul_le_mul ha8 h3y
      have h2' : 24 * (a * y) = (8 * a) * (3 * y) := by
        calc 24 * (a * y) = (8 * 3) * (a * y) := rfl
          _ = 8 * (3 * (a * y)) := Nat.mul_assoc 8 3 (a * y)
          _ = 8 * (a * (3 * y)) := by rw [← Nat.mul_assoc 3 a y, Nat.mul_comm 3 a, Nat.mul_assoc]
          _ = (8 * a) * (3 * y) := by rw [← Nat.mul_assoc]
      have h3' : 8 * ((7 * r) * r) = 7 * (8 * (r * r)) := by
        rw [Nat.mul_assoc 7 r r]; omega
      omega
    exact inCleanClosure_of_multishift_witness 3 hp hr hrp ha1 (by omega) ha105
      (by omega : 1 ≤ y) (by omega : y < r) ((cop105_eq_true_iff y).mp h4c)
      (by omega) (by omega)
      (by simpa using hprod)
      (by simpa using dvd_shift_sub 3 2 hdvd (by omega)) hmin


end OeisA380328
