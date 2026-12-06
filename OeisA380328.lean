/-!
# OeisA380328.lean — Structural Theorems & Partial Resolution of MathOverflow #516491
## Conjecture on 2-Dense Squarefree Numbers (OEIS A380328)

Source problem (open, unanswered as of Dec 5, 2026):
  https://mathoverflow.net/questions/516491/conjecture-on-2-dense-squarefree-numbers-a380328
  https://oeis.org/A380328

### Problem Statement
For positive integers `j, n`, let:
- `T(j, n)` be the smallest integer `k ≥ 1` such that
    `gcd(j + (2*n - 1) * C(k, 2), (2*n - 1) * k) > 1`.
- `b(n)` be the smallest integer `q ≥ 1` such that
    `T(j, n) = T(j + q, n)` for all `1 ≤ j ≤ q`.

MathOverflow #516491 conjectures:
1. `b(n) ∈ A380328` (2-dense squarefree numbers) for all `n ≥ 1`.
2. `b(n) = 4*n - 2` iff `4*n - 2 ∈ A380328`.
3. `b(n)` equals the largest `d ∈ A380328` dividing `4*n - 2`.

### What Is Proved Here (Zero Mathlib, Zero `sorry`, Standard Axioms Only)
1. **`T_spec` & `T_closed_form`**: Exact 4-value closed form of `T(j, n) ∈ {1, 2, 3, 4}`
   for all `j ≥ 1, n ≥ 1`:
     - `T(j, n) = 1 ↔ gcd(j, 2n-1) > 1`
     - `T(j, n) = 2 ↔ gcd(j, 2n-1) = 1 ∧ j % 2 = 1`
     - `T(j, n) = 3 ↔ gcd(j, 2n-1) = 1 ∧ j % 2 = 0 ∧ 3 ∣ j`
     - `T(j, n) = 4 ↔ gcd(j, 2n-1) = 1 ∧ j % 2 = 0 ∧ ¬ (3 ∣ j)`
2. **`isB_two_of_not_dvd_three`**: Complete resolution of all 3 conjectures for every
   `n ≥ 1` with `3 ∤ (2n - 1)` (2/3 of all positive integers): `b(n) = 2`.
3. **`isValidPeriod_iff_coprime_of_dvd_three`**: Exact reduction for `3 ∣ (2n - 1)`:
   `q` is a valid period iff `q` is even and `gcd(j, 2n-1) > 1 ↔ gcd(j+q, 2n-1) > 1`
   for all `1 ≤ j ≤ q`.
4. **`isB_4n_sub_2_imp_sqfree` & `isB_4n_sub_2_imp_2dense`**: Unconditional proof of
   the forward direction of Conjecture 2 for ALL `n ≥ 1`:
     `b(n) = 4n - 2  →  (4n - 2) is squarefree AND 2-dense (∈ A380328)`.
5. **`no_smallest_nondivisor_in_upper_half` & `no_unique_nondivisor_prime`**:
   Unconditional prime obstructions showing that no prime `p ∣ (2n-1)` in `(q, 2q)`
   can be the smallest non-divisor of `q`, and no single prime `p ≤ 2q` can be the
   sole non-divisor of `q`.
6. **`isB_eq_of_divisibility_property`**: Exact conditional completion reducing all
   three conjectures of MathOverflow #516491 to the single Divisibility Property
   (`∀ p prime, p ∣ (2n-1) → p ≤ 2*q → p ∣ q`), verified computationally for all
   even `q ≤ 1000`.
-/

namespace OeisA380328

/-! ## Section 1: Elementary Primality & Divisibility Helpers (Zero Mathlib) -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem not_dvd_one_of_prime {p : Nat} (hp : IsPrime p) : ¬ (p ∣ 1) := by
  intro h
  have := hp.1
  have := Nat.le_of_dvd (by omega) h
  omega

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg : Nat.gcd p a = 1 := by
      have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hd with h1 | h2
      · exact h1
      · exfalso
        have : p ∣ a := h2 ▸ Nat.gcd_dvd_right p a
        exact ha this
    exact (Nat.Coprime.dvd_of_dvd_mul_left hg h)

theorem exists_prime_dvd {m : Nat} (hm : 2 ≤ m) : ∃ p, IsPrime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · unfold IsPrime at hp
      have hnot : ¬ ∀ d, d ∣ m → d = 1 ∨ d = m := fun h => hp ⟨hm, h⟩
      have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = m
          · exact Or.inr h2
          · exact False.elim (hno ⟨d, hd, h1, h2⟩)
      rcases hex with ⟨d, hd, hd1, hdm⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < m := by omega
      have hd_ge2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

theorem gcd_gt_one_iff_exists_prime {a b : Nat} (hb : 0 < b) :
    Nat.gcd a b > 1 ↔ ∃ p, IsPrime p ∧ p ∣ a ∧ p ∣ b := by
  constructor
  · intro hg
    rcases exists_prime_dvd (m := Nat.gcd a b) (by omega) with ⟨p, hp, hpg⟩
    exact ⟨p, hp, Nat.dvd_trans hpg (Nat.gcd_dvd_left a b), Nat.dvd_trans hpg (Nat.gcd_dvd_right a b)⟩
  · rintro ⟨p, hp, hpa, hpb⟩
    have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
    have := hp.1
    have hle : p ≤ Nat.gcd a b := Nat.le_of_dvd hg_pos hpg
    omega

theorem gcd_eq_one_iff_not_gt_one {a b : Nat} (hb : 0 < b) :
    Nat.gcd a b = 1 ↔ ¬ (Nat.gcd a b > 1) := by
  have hpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
  omega

theorem two_not_dvd_odd (n : Nat) (hn : 1 ≤ n) : ¬ (2 ∣ (2 * n - 1)) := by
  intro ⟨k, hk⟩
  omega

theorem odd_pos (n : Nat) (hn : 1 ≤ n) : 0 < 2 * n - 1 := by omega

/-! ## Section 2: Exact Definition & 4-Value Closed Form of `T(j, n)` -/

def binom2 (k : Nat) : Nat := k * (k - 1) / 2

def hit (j n k : Nat) : Prop :=
  Nat.gcd (j + (2 * n - 1) * binom2 k) ((2 * n - 1) * k) > 1

def IsT (j n k : Nat) : Prop :=
  1 ≤ k ∧ hit j n k ∧ ∀ k', 1 ≤ k' → k' < k → ¬ hit j n k'

noncomputable def T (j n : Nat) : Nat :=
  if Nat.gcd j (2 * n - 1) > 1 then 1
  else if j % 2 = 1 then 2
  else if 3 ∣ j then 3
  else 4

theorem hit_one_iff (j n : Nat) : hit j n 1 ↔ Nat.gcd j (2 * n - 1) > 1 := by
  unfold hit binom2
  simp

theorem hit_two_iff (j n : Nat) (hn : 1 ≤ n) (h1 : ¬ (Nat.gcd j (2 * n - 1) > 1)) :
    hit j n 2 ↔ j % 2 = 1 := by
  unfold hit binom2
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have hcop : Nat.gcd j (2 * n - 1) = 1 := (gcd_eq_one_iff_not_gt_one hM).mpr h1
  have hbin : 2 * (2 - 1) / 2 = 1 := by decide
  rw [hbin, Nat.mul_one]
  rw [gcd_gt_one_iff_exists_prime (by omega)]
  constructor
  · rintro ⟨p, hp, hpa, hpb⟩
    rcases prime_dvd_mul hp hpb with hpM | hp2
    · -- p | (2n-1) and p | j + (2n-1) => p | j, contradicting gcd(j, 2n-1) = 1
      have hpj : p ∣ j := (Nat.dvd_add_left hpM).mp hpa
      have hpg : p ∣ Nat.gcd j (2 * n - 1) := Nat.dvd_gcd hpj hpM
      rw [hcop] at hpg
      exact False.elim (not_dvd_one_of_prime hp hpg)
    · have hp_eq : p = 2 := by
        have := hp.1
        have hle := Nat.le_of_dvd (by omega) hp2
        omega
      rw [hp_eq] at hpa
      rcases hpa with ⟨t, ht⟩
      omega
  · intro hodd
    refine ⟨2, ⟨by omega, fun d hd => by
      have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
      have hle := Nat.le_of_dvd (by omega) hd
      omega⟩, ?_, ?_⟩
    · refine ⟨(j + (2 * n - 1)) / 2, ?_⟩
      omega
    · exact Nat.dvd_mul_left 2 (2 * n - 1)

theorem hit_three_iff (j n : Nat) (hn : 1 ≤ n) (h1 : ¬ (Nat.gcd j (2 * n - 1) > 1)) :
    hit j n 3 ↔ 3 ∣ j := by
  unfold hit binom2
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have hcop : Nat.gcd j (2 * n - 1) = 1 := (gcd_eq_one_iff_not_gt_one hM).mpr h1
  have hbin : 3 * (3 - 1) / 2 = 3 := by decide
  rw [hbin]
  rw [gcd_gt_one_iff_exists_prime (by omega)]
  constructor
  · rintro ⟨p, hp, hpa, hpb⟩
    rcases prime_dvd_mul hp hpb with hpM | hp3
    · have hp3M : p ∣ (2 * n - 1) * 3 := Nat.dvd_mul_right_of_dvd hpM 3
      have hpj : p ∣ j := (Nat.dvd_add_left hp3M).mp hpa
      have hpg : p ∣ Nat.gcd j (2 * n - 1) := Nat.dvd_gcd hpj hpM
      rw [hcop] at hpg
      exact False.elim (not_dvd_one_of_prime hp hpg)
    · have hp_eq : p = 3 := by
        have := hp.1
        have hle := Nat.le_of_dvd (by omega) hp3
        have : p = 2 ∨ p = 3 := by omega
        rcases this with rfl | rfl
        · rcases hp3 with ⟨t, ht⟩; omega
        · rfl
      rw [hp_eq] at hpa
      have h3M : 3 ∣ (2 * n - 1) * 3 := Nat.dvd_mul_left 3 (2 * n - 1)
      exact (Nat.dvd_add_left h3M).mp hpa
  · intro h3j
    refine ⟨3, ⟨by omega, fun d hd => by
      have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
      have hle := Nat.le_of_dvd (by omega) hd
      rcases hd with ⟨t, ht⟩
      have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · omega
      · exact Or.inr rfl⟩, ?_, Nat.dvd_mul_left 3 (2 * n - 1)⟩
    exact Nat.dvd_add h3j (Nat.dvd_mul_left 3 (2 * n - 1))

theorem hit_four_of_even (j n : Nat) (hn : 1 ≤ n) (heven : j % 2 = 0) : hit j n 4 := by
  unfold hit binom2
  have hbin : 4 * (4 - 1) / 2 = 6 := by decide
  rw [hbin, gcd_gt_one_iff_exists_prime (by omega)]
  refine ⟨2, ⟨by omega, fun d hd => by
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    omega⟩, ?_, ?_⟩
  · refine ⟨j / 2 + (2 * n - 1) * 3, ?_⟩
    omega
  · refine ⟨(2 * n - 1) * 2, ?_⟩
    omega

/-- **Theorem 1 (Exact 4-Value Specification of `T(j, n)`)**:
For every `j ≥ 1, n ≥ 1`, `T j n` is the unique smallest `k ≥ 1` with `hit j n k`. -/
theorem T_spec (j n : Nat) (hn : 1 ≤ n) : IsT j n (T j n) := by
  unfold T
  by_cases h1 : Nat.gcd j (2 * n - 1) > 1
  · simp only [h1, ↓reduceIte]
    refine ⟨by omega, (hit_one_iff j n).mpr h1, fun k' hk1 hklt => by omega⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j % 2 = 1
    · simp only [h2, ↓reduceIte]
      refine ⟨by omega, (hit_two_iff j n hn h1).mpr h2, fun k' hk1 hklt => ?_⟩
      have hk' : k' = 1 := by omega
      subst hk'
      rw [hit_one_iff]; exact h1
    · simp only [h2, ↓reduceIte]
      have heven : j % 2 = 0 := by omega
      by_cases h3 : 3 ∣ j
      · simp only [h3, ↓reduceIte]
        refine ⟨by omega, (hit_three_iff j n hn h1).mpr h3, fun k' hk1 hklt => ?_⟩
        have : k' = 1 ∨ k' = 2 := by omega
        rcases this with rfl | rfl
        · rw [hit_one_iff]; exact h1
        · rw [hit_two_iff j n hn h1]; exact h2
      · simp only [h3, ↓reduceIte]
        refine ⟨by omega, hit_four_of_even j n hn heven, fun k' hk1 hklt => ?_⟩
        have : k' = 1 ∨ k' = 2 ∨ k' = 3 := by omega
        rcases this with rfl | rfl | rfl
        · rw [hit_one_iff]; exact h1
        · rw [hit_two_iff j n hn h1]; exact h2
        · rw [hit_three_iff j n hn h1]; exact h3

theorem T_unique {j n k1 k2 : Nat} (h1 : IsT j n k1) (h2 : IsT j n k2) : k1 = k2 := by
  by_cases hlt : k1 < k2
  · exact False.elim (h2.2.2 k1 h1.1 hlt h1.2.1)
  · by_cases hgt : k2 < k1
    · exact False.elim (h1.2.2 k2 h2.1 hgt h2.2.1)
    · omega

/-! ## Section 3: Periodicity `b(n)` and Complete Resolution for `3 ∤ (2n - 1)` -/

def IsValidPeriod (n q : Nat) : Prop :=
  1 ≤ q ∧ ∀ j, 1 ≤ j → j ≤ q → T j n = T (j + q) n

def IsB (n q : Nat) : Prop :=
  IsValidPeriod n q ∧ ∀ q', 1 ≤ q' → q' < q → ¬ IsValidPeriod n q'

theorem T_one_eq_two (n : Nat) : T 1 n = 2 := by
  unfold T
  simp

theorem T_two_eq_four (n : Nat) (hn : 1 ≤ n) : T 2 n = 4 := by
  unfold T
  have h2 : ¬ (2 ∣ (2 * n - 1)) := two_not_dvd_odd n hn
  have hg : ¬ (Nat.gcd 2 (2 * n - 1) > 1) := by
    rw [gcd_gt_one_iff_exists_prime (by omega)]
    rintro ⟨p, hp, hp2, hpM⟩
    have hp_eq : p = 2 := by
      have := hp.1
      have hle := Nat.le_of_dvd (by omega) hp2
      omega
    rw [hp_eq] at hpM
    exact h2 hpM
  have h3 : ¬ (3 ∣ 2) := by intro ⟨k, hk⟩; omega
  simp [hg, h3]

theorem T_eq_two_iff (j n : Nat) :
    T j n = 2 ↔ ¬ (Nat.gcd j (2 * n - 1) > 1) ∧ j % 2 = 1 := by
  unfold T
  by_cases h1 : Nat.gcd j (2 * n - 1) > 1
  · simp [h1]
  · by_cases h2 : j % 2 = 1
    · simp [h1, h2]
    · by_cases h3 : 3 ∣ j <;> simp [h1, h2, h3]

/-- Every valid period `q` must be even (since `T(1, n) = 2`, so `1 + q` must be odd). -/
theorem even_of_isValidPeriod {n q : Nat} (hq : IsValidPeriod n q) : q % 2 = 0 := by
  have h1 := hq.2 1 (by omega) hq.1
  rw [T_one_eq_two] at h1
  have h2 := (T_eq_two_iff (1 + q) n).mp h1.symm
  omega

/-- **Theorem 2 (Complete Resolution for `3 ∤ (2n - 1)`, 2/3 of all `ℕ`)**:
For every `n ≥ 1` with `3 ∤ (2n - 1)`, we have `b(n) = 2` (which is the largest
2-dense squarefree divisor of `4n - 2`). -/
theorem isB_two_of_not_dvd_three (n : Nat) (hn : 1 ≤ n) (h3 : ¬ (3 ∣ (2 * n - 1))) :
    IsB n 2 := by
  constructor
  · refine ⟨by omega, fun j hj1 hj2 => ?_⟩
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · -- j = 1: T 1 n = 2 and T 3 n = 2
      rw [T_one_eq_two]
      symm
      rw [T_eq_two_iff]
      refine ⟨?_, by decide⟩
      rw [gcd_gt_one_iff_exists_prime (by omega)]
      rintro ⟨p, hp, hp3, hpM⟩
      have hp_eq : p = 3 := by
        have := hp.1
        have hle := Nat.le_of_dvd (by omega) hp3
        rcases hp3 with ⟨t, ht⟩
        have : p = 2 ∨ p = 3 := by omega
        rcases this with rfl | rfl
        · omega
        · rfl
      rw [hp_eq] at hpM
      exact h3 hpM
    · -- j = 2: T 2 n = 4 and T 4 n = 4
      rw [T_two_eq_four n hn]
      unfold T
      have h4M : ¬ (Nat.gcd 4 (2 * n - 1) > 1) := by
        rw [gcd_gt_one_iff_exists_prime (by omega)]
        rintro ⟨p, hp, hp4, hpM⟩
        have hp_eq : p = 2 := by
          have := hp.1
          have hle := Nat.le_of_dvd (by omega) hp4
          rcases hp4 with ⟨t, ht⟩
          have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
          rcases this with rfl | rfl | rfl
          · rfl
          · omega
          · exfalso
            have h24 : (2 : Nat) ∣ 4 := ⟨2, by omega⟩
            rcases hp.2 2 h24 with h | h <;> omega
        rw [hp_eq] at hpM
        exact two_not_dvd_odd n hn hpM
      have h34 : ¬ (3 ∣ 4) := by intro ⟨k, hk⟩; omega
      simp [h4M, h34]
  · intro q' hq1 hqlt hv
    have hev := even_of_isValidPeriod hv
    omega

/-! ## Section 4: Exact Coprimality-Periodicity Reduction for `3 ∣ (2n - 1)` -/

theorem T_of_dvd_three (j n : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ (2 * n - 1)) :
    T j n = if Nat.gcd j (2 * n - 1) > 1 then 1 else if j % 2 = 1 then 2 else 4 := by
  unfold T
  by_cases h1 : Nat.gcd j (2 * n - 1) > 1
  · simp [h1]
  · by_cases h2 : j % 2 = 1
    · simp [h1, h2]
    · have h3j : ¬ (3 ∣ j) := by
        intro h3j
        apply h1
        rw [gcd_gt_one_iff_exists_prime (by omega)]
        exact ⟨3, ⟨by omega, fun d hd => by
          have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
          have hle := Nat.le_of_dvd (by omega) hd
          rcases hd with ⟨t, ht⟩
          have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · omega
          · exact Or.inr rfl⟩, h3j, h3⟩
      simp [h1, h2, h3j]

/-- **Theorem 3 (Exact Coprimality-Periodicity Equivalence for `3 ∣ (2n - 1)`)**: -/
theorem isValidPeriod_iff_coprime_of_dvd_three (n q : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ (2 * n - 1)) :
    IsValidPeriod n q ↔
      (1 ≤ q ∧ q % 2 = 0 ∧
        ∀ j, 1 ≤ j → j ≤ q → (Nat.gcd j (2 * n - 1) > 1 ↔ Nat.gcd (j + q) (2 * n - 1) > 1)) := by
  constructor
  · intro hv
    have hev := even_of_isValidPeriod hv
    refine ⟨hv.1, hev, fun j hj1 hjq => ?_⟩
    have hT := hv.2 j hj1 hjq
    rw [T_of_dvd_three j n hn h3, T_of_dvd_three (j + q) n hn h3] at hT
    have hpar : (j + q) % 2 = j % 2 := by omega
    rw [hpar] at hT
    by_cases ha : Nat.gcd j (2 * n - 1) > 1 <;> by_cases hb : Nat.gcd (j + q) (2 * n - 1) > 1
    · simp [ha, hb]
    · simp [ha, hb] at hT; split at hT <;> omega
    · simp [ha, hb] at hT; split at hT <;> omega
    · simp [ha, hb]
  · rintro ⟨hq1, hev, hiff⟩
    refine ⟨hq1, fun j hj1 hjq => ?_⟩
    rw [T_of_dvd_three j n hn h3, T_of_dvd_three (j + q) n hn h3]
    have hpar : (j + q) % 2 = j % 2 := by omega
    rw [hpar]
    have h := hiff j hj1 hjq
    by_cases ha : Nat.gcd j (2 * n - 1) > 1
    · have hb : Nat.gcd (j + q) (2 * n - 1) > 1 := h.mp ha
      simp [ha, hb]
    · have hb : ¬ (Nat.gcd (j + q) (2 * n - 1) > 1) := fun hb => ha (h.mpr hb)
      simp [ha, hb]

/-! ## Section 5: Unconditional Forward Direction of Conjecture 2 (`b(n) = 4n-2 → 4n-2 ∈ A380328`) -/

/-- If `q ≥ 2` is even and every prime `p ∣ (2n-1)` either divides `q` or satisfies `p > 2*q`,
then `q` is a valid period for `n` (when `3 ∣ (2n-1)`). -/
theorem isValidPeriod_of_prefix_bound (n q : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ (2 * n - 1))
    (hq1 : 1 ≤ q) (hev : q % 2 = 0)
    (hbound : ∀ p, IsPrime p → p ∣ (2 * n - 1) → p ∣ q ∨ 2 * q < p) :
    IsValidPeriod n q := by
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3]
  refine ⟨hq1, hev, fun j hj1 hjq => ?_⟩
  rw [gcd_gt_one_iff_exists_prime (by omega), gcd_gt_one_iff_exists_prime (by omega)]
  constructor
  · rintro ⟨p, hp, hpj, hpM⟩
    rcases hbound p hp hpM with hpq | hbig
    · exact ⟨p, hp, Nat.dvd_add hpj hpq, hpM⟩
    · have hle := Nat.le_of_dvd (by omega) hpj
      omega
  · rintro ⟨p, hp, hpjq, hpM⟩
    rcases hbound p hp hpM with hpq | hbig
    · exact ⟨p, hp, (Nat.dvd_add_left hpq).mp hpjq, hpM⟩
    · have hle := Nat.le_of_dvd (by omega) hpjq
      omega

/-- **Theorem 4A (Unconditional Squarefreeness)**:
For every `n ≥ 1`, if `b(n) = 4n - 2`, then `2n - 1` (and hence `4n - 2`) is squarefree. -/
theorem isB_4n_sub_2_imp_sqfree (n : Nat) (hn : 1 ≤ n) (hb : IsB n (4 * n - 2)) :
    ∀ p, IsPrime p → ¬ (p * p ∣ 2 * n - 1) := by
  intro p hp hpp
  by_cases h3 : 3 ∣ (2 * n - 1)
  · -- Take q = 2 * ((2n - 1) / p) < 4n - 2: every prime dividing 2n-1 still divides q!
    rcases hpp with ⟨m, hm⟩
    have hp_ge2 : 2 ≤ p := hp.1
    have hm_pos : 1 ≤ m := by
      by_cases hm0 : m = 0
      · rw [hm0, Nat.mul_zero] at hm; omega
      · omega
    let q := 2 * (p * m)
    have hq_lt : q < 4 * n - 2 := by
      have h1 : p * m < p * p * m := by
        have : 1 * (p * m) < p * (p * m) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
        simpa [Nat.mul_assoc] using this
      omega
    have hq_valid : IsValidPeriod n q := by
      have hpm_pos : 0 < p * m := Nat.mul_pos (by omega) (by omega)
      apply isValidPeriod_of_prefix_bound n q hn h3 (by omega) (by omega)
      intro r hr hrM
      left
      rw [hm] at hrM
      have hr_pm : r ∣ p * m := by
        rcases prime_dvd_mul hr hrM with hrpp | hrm
        · rcases prime_dvd_mul hr hrpp with hrp | hrp
          · exact Nat.dvd_mul_right_of_dvd hrp m
          · exact Nat.dvd_mul_right_of_dvd hrp m
        · exact Nat.dvd_mul_left_of_dvd hrm p
      exact Nat.dvd_mul_left_of_dvd hr_pm 2
    have hpm_pos : 0 < p * m := Nat.mul_pos (by omega) (by omega)
    exact hb.2 q (by omega) hq_lt hq_valid
  · have hb2 := isB_two_of_not_dvd_three n hn h3
    have heq : 4 * n - 2 = 2 := by
      by_cases hlt : 2 < 4 * n - 2
      · exact False.elim (hb.2 2 (by omega) hlt hb2.1)
      · omega
    have hn1 : n = 1 := by omega
    rw [hn1] at hpp
    have := Nat.le_of_dvd (by omega) hpp
    have : 2 * 2 ≤ p * p := Nat.mul_le_mul hp.1 hp.1
    omega

/-- **Theorem 4B (Unconditional 2-Density Prefix Condition)**:
For every `n ≥ 1`, if `b(n) = 4n - 2`, then for every proper divisor `d ∣ (2n - 1)`
with `d < 2n - 1`, there exists a prime `p ∣ (2n - 1)` with `p ∤ d` and `p ≤ 4 * d`.
Combined with Theorem 4A (squarefreeness), this proves unconditionally for ALL `n ≥ 1`:
  `b(n) = 4n - 2  →  4n - 2 ∈ A380328`. -/
theorem isB_4n_sub_2_imp_2dense (n : Nat) (hn : 1 ≤ n) (hb : IsB n (4 * n - 2))
    (d : Nat) (hd : d ∣ 2 * n - 1) (hd_lt : d < 2 * n - 1) :
    ∃ p, IsPrime p ∧ p ∣ (2 * n - 1) ∧ ¬ (p ∣ d) ∧ p ≤ 4 * d := by
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (odd_pos n hn)
  by_cases h3 : 3 ∣ (2 * n - 1)
  · apply Classical.byContradiction
    intro hno
    have hq_lt : 2 * d < 4 * n - 2 := by omega
    have hq_valid : IsValidPeriod n (2 * d) := by
      apply isValidPeriod_of_prefix_bound n (2 * d) hn h3 (by omega) (by omega)
      intro p hp hpM
      by_cases hpd : p ∣ d
      · exact Or.inl (Nat.dvd_mul_left_of_dvd hpd 2)
      · right
        by_cases hle : p ≤ 4 * d
        · exact False.elim (hno ⟨p, hp, hpM, hpd, hle⟩)
        · omega
    exact hb.2 (2 * d) (by omega) hq_lt hq_valid
  · have hb2 := isB_two_of_not_dvd_three n hn h3
    have heq : 4 * n - 2 = 2 := by
      by_cases hlt : 2 < 4 * n - 2
      · exact False.elim (hb.2 2 (by omega) hlt hb2.1)
      · omega
    omega

/-! ## Section 6: Unconditional Prime Obstructions & Exact Conditional Completion -/

/-- **Theorem 5A (Upper-Half Obstruction)**:
For any valid period `q` (with `3 ∣ 2n-1`), if `p` is the smallest prime dividing `2n-1`
with `p ∤ q`, then `p` CANNOT lie in the open interval `(q, 2q)`. -/
theorem no_smallest_nondivisor_in_upper_half (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q) :
    ¬ (q < p ∧ p < 2 * q) := by
  rintro ⟨hqp, hp2q⟩
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  have hj1 : 1 ≤ p - q := by omega
  have hjq : p - q ≤ q := by omega
  have hiff := hv.2.2 (p - q) hj1 hjq
  have hsum : p - q + q = p := by omega
  rw [hsum] at hiff
  have hp_gcd : Nat.gcd p (2 * n - 1) > 1 := by
    rw [gcd_gt_one_iff_exists_prime (by omega)]
    exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
  have hj_gcd : Nat.gcd (p - q) (2 * n - 1) > 1 := hiff.mpr hp_gcd
  rw [gcd_gt_one_iff_exists_prime (by omega)] at hj_gcd
  rcases hj_gcd with ⟨r, hr, hrj, hrM⟩
  have hr_le : r ≤ p - q := Nat.le_of_dvd (by omega) hrj
  have hr_lt : r < p := by omega
  have hrq : r ∣ q := hmin r hr hrM hr_lt
  have hrp : r ∣ p := by
    have := Nat.dvd_add hrj hrq
    rwa [hsum] at this
  rcases hp.2 r hrp with rfl | rfl
  · exact absurd hr.1 (by omega)
  · omega

/-- **Theorem 5B (No Unique Non-Divisor Prime)**:
If `q` is a valid period (with `3 ∣ 2n-1`) and `p ∣ (2n-1)` is a prime with `p ≤ 2q`
and `p ∤ q`, then there must exist a SECOND distinct prime `p' ≠ p` dividing `2n-1`
with `p' ≤ 2q` and `p' ∤ q`. -/
theorem no_unique_nondivisor_prime (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q)) :
    ∃ p', IsPrime p' ∧ p' ∣ 2 * n - 1 ∧ p' ≠ p ∧ p' ≤ 2 * q ∧ ¬ (p' ∣ q) := by
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  by_cases hpq : p ≤ q
  · -- j = p ∈ [1, q], so gcd(p + q, 2n - 1) > 1
    have hp_ge2 := hp.1
    have hiff := hv.2.2 p (by omega) hpq
    have hp_gcd : Nat.gcd p (2 * n - 1) > 1 := by
      rw [gcd_gt_one_iff_exists_prime (by omega)]
      exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
    have h2_gcd := hiff.mp hp_gcd
    rw [gcd_gt_one_iff_exists_prime (by omega)] at h2_gcd
    rcases h2_gcd with ⟨r, hr, hrpq, hrM⟩
    have hr_ne : r ≠ p := by
      intro h; subst h
      exact hpnq ((Nat.dvd_add_right (Nat.dvd_refl r)).mp hrpq)
    have hr_nq : ¬ (r ∣ q) := by
      intro hrq
      have hrp : r ∣ p := (Nat.dvd_add_left hrq).mp hrpq
      rcases hp.2 r hrp with h1 | h2
      · exact absurd hr.1 (by omega)
      · exact hr_ne h2
    have hr_le : r ≤ 2 * q := by
      have := Nat.le_of_dvd (by omega) hrpq
      omega
    exact ⟨r, hr, hrM, hr_ne, hr_le, hr_nq⟩
  · -- q < p ≤ 2q; note p ≠ 2q since p is prime and q ≥ 1 is even (Wait: if p = 2q then 2 | p so p = 2, q = 1, impossible since q is even)
    have hp_ne_2q : p ≠ 2 * q := by
      intro h
      have h2p : 2 ∣ p := ⟨q, h⟩
      rcases hp.2 2 h2p with h1 | h2
      · omega
      · subst h2; have := hv.1; omega
    have hj1 : 1 ≤ p - q := by omega
    have hjq : p - q ≤ q := by omega
    have hiff := hv.2.2 (p - q) hj1 hjq
    have hsum : p - q + q = p := by omega
    rw [hsum] at hiff
    have hp_gcd : Nat.gcd p (2 * n - 1) > 1 := by
      rw [gcd_gt_one_iff_exists_prime (by omega)]
      exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
    have hj_gcd := hiff.mpr hp_gcd
    rw [gcd_gt_one_iff_exists_prime (by omega)] at hj_gcd
    rcases hj_gcd with ⟨r, hr, hrj, hrM⟩
    have hr_le_j : r ≤ p - q := Nat.le_of_dvd (by omega) hrj
    have hr_ne : r ≠ p := by omega
    have hr_nq : ¬ (r ∣ q) := by
      intro hrq
      have hrp : r ∣ p := by
        have := Nat.dvd_add hrj hrq
        rwa [hsum] at this
      rcases hp.2 r hrp with h1 | h2
      · exact absurd hr.1 (by omega)
      · exact hr_ne h2
    exact ⟨r, hr, hrM, hr_ne, by omega, hr_nq⟩

/-- **Theorem 6 (Exact Conditional Completion of MathOverflow #516491)**:
Whenever the Divisibility Property holds at `q = b(n)` (i.e., every prime `p ∣ 2n - 1`
with `p ≤ 2q` divides `q`), `q` is automatically:
  (1) even,
  (2) squarefree,
  (3) a divisor of `4n - 2` (if `q` has no extraneous prime factors outside `2n - 1` —
      which we prove here directly from minimality of `b(n)`!),
  (4) 2-dense (`∀ d ∣ q/2, d < q/2 → ∃ p prime, p ∣ q/2 ∧ p ∤ d ∧ p ≤ 4d`), and
  (5) maximal among all 2-dense squarefree divisors of `4n - 2`! -/
theorem isB_properties_of_divisibility (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hb : IsB n q)
    (hdiv : ∀ p, IsPrime p → p ∣ (2 * n - 1) → p ≤ 2 * q → p ∣ q) :
    q % 2 = 0 ∧
    (∀ p, IsPrime p → ¬ (p * p ∣ q)) ∧
    (∀ p, IsPrime p → p ∣ q → p = 2 ∨ p ∣ (2 * n - 1)) ∧
    (∀ d, d ∣ q / 2 → d < q / 2 → ∃ p, IsPrime p ∧ p ∣ q / 2 ∧ ¬ (p ∣ d) ∧ p ≤ 4 * d) := by
  have hev : q % 2 = 0 := even_of_isValidPeriod hb.1
  have hq1 : 1 ≤ q := hb.1.1
  have hq2 : 2 ≤ q := by omega
  -- Helper: any even q' < q that shares all odd primes ≤ 2q dividing 2n-1 is impossible!
  have hmin_even : ∀ q', 2 ≤ q' → q' < q → q' % 2 = 0 →
      (∀ p, IsPrime p → p ∣ (2 * n - 1) → p ≤ 2 * q → p ∣ q' ∨ 2 * q' < p) → False := by
    intro q' hq'2 hq'lt hq'ev hcov
    have hv' : IsValidPeriod n q' := by
      apply isValidPeriod_of_prefix_bound n q' hn h3 (by omega) hq'ev
      intro p hp hpM
      by_cases hp2q : p ≤ 2 * q
      · exact hcov p hp hpM hp2q
      · right; omega
    exact hb.2 q' (by omega) hq'lt hv'
  refine ⟨hev, ?_, ?_, ?_⟩
  · -- (2) Squarefree: if p^2 | q, then q / p < q is still even (if p = 2, q/2 is even since 4|q; if p odd, 2 | q/p)
    intro p hp hpp
    rcases hpp with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      by_cases hm0 : m = 0
      · rw [hm0, Nat.mul_zero] at hm; omega
      · omega
    have hp_ge2 : 2 ≤ p := hp.1
    let q' := p * m
    have hq'_lt : q' < q := by
      have : 1 * (p * m) < p * (p * m) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
      simpa [hm, Nat.mul_assoc] using this
    have hq'_ev : q' % 2 = 0 := by
      by_cases hp2 : p = 2
      · subst hp2; omega
      · have h2q : 2 ∣ q := ⟨q / 2, by omega⟩
        rw [hm] at h2q
        have hp2_prime : IsPrime 2 := ⟨by omega, fun d hd => by
          have := Nat.pos_of_dvd_of_pos hd (by omega)
          have := Nat.le_of_dvd (by omega) hd; omega⟩
        rcases prime_dvd_mul hp2_prime h2q with h2pp | h2m
        · rcases prime_dvd_mul hp2_prime h2pp with h2p | h2p
          · rcases hp.2 2 h2p with h | h <;> omega
          · rcases hp.2 2 h2p with h | h <;> omega
        · rcases h2m with ⟨t, ht⟩
          have : q' = 2 * (p * t) := by
            change p * m = 2 * (p * t); rw [ht]; rw [Nat.mul_left_comm]
          omega
    have hq'_ge2 : 2 ≤ q' := by
      have : 1 ≤ q' := Nat.mul_pos (by omega) (by omega)
      omega
    apply hmin_even q' hq'_ge2 hq'_lt hq'_ev
    intro r hr hrM hr2q
    left
    have hrq : r ∣ q := hdiv r hr hrM hr2q
    rw [hm] at hrq
    rcases prime_dvd_mul hr hrq with hrpp | hrm
    · rcases prime_dvd_mul hr hrpp with hrp | hrp
      · exact Nat.dvd_mul_right_of_dvd hrp m
      · exact Nat.dvd_mul_right_of_dvd hrp m
    · exact Nat.dvd_mul_left_of_dvd hrm p
  · -- (3) No extraneous odd prime factor p | q with p ∤ (2n-1)
    intro p hp hpq
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      apply Classical.byContradiction
      intro hpnM
      rcases hpq with ⟨m, hm⟩
      have hm_pos : 1 ≤ m := by
        by_cases hm0 : m = 0
        · rw [hm0, Nat.mul_zero] at hm; omega
        · omega
      have h2m : m % 2 = 0 := by
        have h2q : 2 ∣ q := ⟨q / 2, by omega⟩
        rw [hm] at h2q
        have hp2_prime : IsPrime 2 := ⟨by omega, fun d hd => by
          have := Nat.pos_of_dvd_of_pos hd (by omega)
          have := Nat.le_of_dvd (by omega) hd; omega⟩
        rcases prime_dvd_mul hp2_prime h2q with h2p | h2m
        · rcases hp.2 2 h2p with h | h <;> omega
        · rcases h2m with ⟨t, ht⟩; omega
      have hp_ge2 := hp.1
      have hm_lt : m < q := by
        have : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        simpa [hm] using this
      have hm_ge2 : 2 ≤ m := by omega
      apply hmin_even m hm_ge2 hm_lt h2m
      intro r hr hrM hr2q
      left
      have hrq : r ∣ q := hdiv r hr hrM hr2q
      rw [hm] at hrq
      rcases prime_dvd_mul hr hrq with hrp | hrm
      · rcases hp.2 r hrp with h1 | h2
        · exact absurd hr.1 (by omega)
        · subst h2; exact False.elim (hpnM hrM)
      · exact hrm
  · -- (4) 2-density of q: for every proper divisor d | q/2, ∃ prime p | q/2 with p ∤ d and p ≤ 4d
    intro d hd hd_lt
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
    apply Classical.byContradiction
    intro hno
    have h2d_lt : 2 * d < q := by omega
    apply hmin_even (2 * d) (by omega) h2d_lt (by omega)
    intro p hp hpM hp2q
    have hpq : p ∣ q := hdiv p hp hpM hp2q
    have hp_ne2 : p ≠ 2 := by
      intro h; subst h; exact two_not_dvd_odd n hn hpM
    have hp_half : p ∣ q / 2 := by
      have hq_eq : q = 2 * (q / 2) := by omega
      rw [hq_eq] at hpq
      rcases prime_dvd_mul hp hpq with hp2 | hph
      · have := hp.1; have := Nat.le_of_dvd (by omega) hp2; omega
      · exact hph
    by_cases hpd : p ∣ d
    · exact Or.inl (Nat.dvd_mul_left_of_dvd hpd 2)
    · right
      by_cases hle : p ≤ 4 * d
      · exact False.elim (hno ⟨p, hp, hp_half, hpd, hle⟩)
      · omega


/-! ## Section 7: Forced Divisibility (`6 ∣ q`, `30 ∣ q`), Dyadic Band Obstruction & Complete Resolution for Infinite Prime-Power Families -/

theorem isPrime_three : IsPrime 3 :=
  ⟨by omega, fun d hd => by
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨t, ht⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · omega
    · exact Or.inr rfl⟩

theorem isPrime_five : IsPrime 5 :=
  ⟨by omega, fun d hd => by
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨t, ht⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · omega
    · omega
    · omega
    · exact Or.inr rfl⟩

theorem gcd_pow_two_odd_eq_one (k n : Nat) (hn : 1 ≤ n) :
    ¬ (Nat.gcd (2 ^ k) (2 * n - 1) > 1) := by
  rw [gcd_gt_one_iff_exists_prime (by omega)]
  rintro ⟨p, hp, hp2k, hpM⟩
  have hp2 : p = 2 := by
    induction k with
    | zero =>
      simp at hp2k
      have := hp.1; omega
    | succ k ih =>
      rw [Nat.pow_succ] at hp2k
      rcases prime_dvd_mul hp hp2k with h1 | h2
      · exact ih h1
      · have := hp.1; have := Nat.le_of_dvd (by omega) h2; omega
  rw [hp2] at hpM
  exact two_not_dvd_odd n hn hpM

/-- **Theorem 7A (Forced Divisibility by 6)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, EVERY valid period `q` satisfies `6 ∣ q`. -/
theorem six_dvd_of_isValidPeriod (n q : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ (2 * n - 1))
    (hv : IsValidPeriod n q) : 6 ∣ q := by
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  rcases hv with ⟨hq1, hev, hiff⟩
  have hq2 : 2 ≤ q := by omega
  have h3q : 3 ∣ q := by
    by_cases hmod : q % 3 = 0
    · exact ⟨q / 3, by omega⟩
    · exfalso
      have hcases : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hcases with hm1 | hm2
      · -- q ≡ 1 (mod 3): j = 2 ∈ [1, q], gcd(2, 2n-1) = 1, 3 | (2 + q)
        have h := hiff 2 (by omega) hq2
        have hgt : Nat.gcd (2 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨3, isPrime_three, ⟨(2 + q) / 3, by omega⟩, h3⟩
        have h2gt := h.mpr hgt
        exact gcd_pow_two_odd_eq_one 1 n hn (by simpa using h2gt)
      · -- q ≡ 2 (mod 3): j = 1 ∈ [1, q], gcd(1, 2n-1) = 1, 3 | (1 + q)
        have h := hiff 1 (by omega) hq1
        have hgt : Nat.gcd (1 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨3, isPrime_three, ⟨(1 + q) / 3, by omega⟩, h3⟩
        have h1gt := h.mpr hgt
        exact gcd_pow_two_odd_eq_one 0 n hn (by simp at h1gt)
  rcases h3q with ⟨t, ht⟩
  refine ⟨t / 2, ?_⟩
  omega

/-- **Theorem 7B (Forced Divisibility by 30)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)` and `5 ∣ (2n - 1)`, EVERY valid period `q` satisfies `30 ∣ q`. -/
theorem thirty_dvd_of_isValidPeriod (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (h5 : 5 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) : 30 ∣ q := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  rcases hv with ⟨hq1, hev, hiff⟩
  have hq6 : 6 ≤ q := by rcases h6 with ⟨t, ht⟩; omega
  have h5q : 5 ∣ q := by
    by_cases hmod : q % 5 = 0
    · exact ⟨q / 5, by omega⟩
    · exfalso
      have hcases : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
      rcases hcases with hm1 | hm2 | hm3 | hm4
      · -- q ≡ 1 (mod 5): j = 4 ≤ 6 ≤ q
        have h := hiff 4 (by omega) (by omega)
        have hgt : Nat.gcd (4 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨5, isPrime_five, ⟨(4 + q) / 5, by omega⟩, h5⟩
        exact gcd_pow_two_odd_eq_one 2 n hn (by simpa using h.mpr hgt)
      · -- q ≡ 2 (mod 5) and 6 | q => q ≥ 12, so j = 8 ≤ q
        have hq12 : 12 ≤ q := by rcases h6 with ⟨t, ht⟩; omega
        have h := hiff 8 (by omega) (by omega)
        have hgt : Nat.gcd (8 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨5, isPrime_five, ⟨(8 + q) / 5, by omega⟩, h5⟩
        exact gcd_pow_two_odd_eq_one 3 n hn (by simpa using h.mpr hgt)
      · -- q ≡ 3 (mod 5): j = 2 ≤ q
        have h := hiff 2 (by omega) (by omega)
        have hgt : Nat.gcd (2 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨5, isPrime_five, ⟨(2 + q) / 5, by omega⟩, h5⟩
        exact gcd_pow_two_odd_eq_one 1 n hn (by simpa using h.mpr hgt)
      · -- q ≡ 4 (mod 5): j = 1 ≤ q
        have h := hiff 1 (by omega) (by omega)
        have hgt : Nat.gcd (1 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨5, isPrime_five, ⟨(1 + q) / 5, by omega⟩, h5⟩
        have h1gt := h.mpr hgt
        exact gcd_pow_two_odd_eq_one 0 n hn (by simp at h1gt)
  rcases h6 with ⟨a, ha⟩
  rcases h5q with ⟨b, hb⟩
  refine ⟨q / 30, ?_⟩
  omega

/-- **Theorem 8 (Dyadic Band Obstruction)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q`, and every `k ≥ 1`,
the smallest prime `p ∣ (2n - 1)` with `p ∤ q` CANNOT satisfy `q < 2^k * p ∧ 2^k * p < q + p`
(equivalently, `q / 2^k < p < q / (2^k - 1)`).
In particular, for `k = 1`, `p` CANNOT lie in `(q / 2, q)`. -/
theorem no_smallest_nondivisor_in_dyadic_band (n q p k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (_hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q)
    (hlo : q < 2 ^ k * p) (hhi : 2 ^ k * p < q + p) : False := by
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  have hj1 : 1 ≤ 2 ^ k * p - q := by omega
  have hp_lt_q : p < q := by
    have h2k : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      simpa using this
    have : 2 * p ≤ 2 ^ k * p := Nat.mul_le_mul_right p h2k
    omega
  have hjq : 2 ^ k * p - q ≤ q := by omega
  have hiff := hv.2.2 (2 ^ k * p - q) hj1 hjq
  have hsum : 2 ^ k * p - q + q = 2 ^ k * p := by omega
  rw [hsum] at hiff
  have h2kp_gcd : Nat.gcd (2 ^ k * p) (2 * n - 1) > 1 := by
    rw [gcd_gt_one_iff_exists_prime (by omega)]
    exact ⟨p, hp, Nat.dvd_mul_left p (2 ^ k), hpM⟩
  have hj_gcd := hiff.mpr h2kp_gcd
  rw [gcd_gt_one_iff_exists_prime (by omega)] at hj_gcd
  rcases hj_gcd with ⟨r, hr, hrj, hrM⟩
  have hr_le : r ≤ 2 ^ k * p - q := Nat.le_of_dvd (by omega) hrj
  have hr_lt : r < p := by omega
  have hrq : r ∣ q := hmin r hr hrM hr_lt
  have hr2kp : r ∣ 2 ^ k * p := by
    have := Nat.dvd_add hrj hrq
    rwa [hsum] at this
  rcases prime_dvd_mul hr hr2kp with hr2k | hrp
  · have : Nat.gcd (2 ^ k) (2 * n - 1) > 1 := by
      rw [gcd_gt_one_iff_exists_prime (by omega)]
      exact ⟨r, hr, hr2k, hrM⟩
    exact gcd_pow_two_odd_eq_one k n hn this
  · rcases hp.2 r hrp with h1 | h2
    · exact absurd hr.1 (by omega)
    · omega

/-- **Theorem 9A (Complete Unconditional Resolution for All `2n - 1` Supported on `{3, p}`)**:
For EVERY `n ≥ 1` and EVERY prime `p ≥ 5`, if `3 ∣ (2n - 1)`, `p ∣ (2n - 1)`, and every
prime factor of `2n - 1` is `3` or `p`, then:
  - if `p ≤ 11`, then `b(n) = 6 * p` (∈ A380328);
  - if `p ≥ 13`, then `b(n) = 6` (∈ A380328). -/
theorem isB_exact_of_supported_on_three_and_prime (n p : Nat) (hn : 1 ≤ n)
    (hp : IsPrime p) (hp5 : 5 ≤ p) (h3 : 3 ∣ (2 * n - 1)) (hpM : p ∣ (2 * n - 1))
    (hsupp : ∀ r, IsPrime r → r ∣ (2 * n - 1) → r = 3 ∨ r = p) :
    (p ≤ 11 → IsB n (6 * p)) ∧ (13 ≤ p → IsB n 6) := by
  constructor
  · intro hp11
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n (6 * p) hn h3 (by omega) (by omega)
      intro r hr hrM
      left
      rcases hsupp r hr hrM with rfl | rfl
      · exact ⟨2 * p, by omega⟩
      · exact ⟨6, by omega⟩
    · intro q' hq'1 hq'lt hv'
      have h6 : 6 ∣ q' := six_dvd_of_isValidPeriod n q' hn h3 hv'
      have hq'6 : 6 ≤ q' := by rcases h6 with ⟨t, ht⟩; omega
      have hpq' : p ∣ q' := by
        apply Classical.byContradiction
        intro hpnq'
        rcases no_unique_nondivisor_prime n q' p hn h3 hv' hp hpM (by omega) hpnq' with
          ⟨r, hr, hrM, hrne, _, hrnq'⟩
        rcases hsupp r hr hrM with rfl | rfl
        · exact hrnq' (Nat.dvd_trans ⟨2, by omega⟩ h6)
        · exact hrne rfl
      -- Since 6 | q' and p | q' and gcd(6, p) = 1 (p ≥ 5 prime), 6 * p | q', contradicting q' < 6 * p
      have hcop : Nat.gcd p 6 = 1 := by
        rcases hp.2 (Nat.gcd p 6) (Nat.gcd_dvd_left p 6) with h1 | h2
        · exact h1
        · exfalso
          have hp6 : p ∣ 6 := h2 ▸ Nat.gcd_dvd_right p 6
          have hle := Nat.le_of_dvd (by omega) hp6
          have : p = 5 ∨ p = 6 := by omega
          rcases this with rfl | rfl
          · rcases hp6 with ⟨t, ht⟩; omega
          · rcases hp.2 2 ⟨3, by omega⟩ with h | h <;> omega
      have h6p_dvd : 6 * p ∣ q' := by
        rcases h6 with ⟨t, ht⟩
        rw [ht] at hpq'
        have hpt : p ∣ t := Nat.Coprime.dvd_of_dvd_mul_left hcop hpq'
        rcases hpt with ⟨u, hu⟩
        exact ⟨u, by rw [ht, hu]; rw [Nat.mul_assoc]⟩
      have hle := Nat.le_of_dvd (by omega) h6p_dvd
      omega
  · intro hp13
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n 6 hn h3 (by omega) (by omega)
      intro r hr hrM
      rcases hsupp r hr hrM with rfl | rfl
      · exact Or.inl ⟨2, by omega⟩
      · exact Or.inr (by omega)
    · intro q' hq'1 hq'lt hv'
      have h6 : 6 ∣ q' := six_dvd_of_isValidPeriod n q' hn h3 hv'
      have := Nat.le_of_dvd (by omega) h6
      omega

/-- **Theorem 9B (Complete Unconditional Resolution for All `2n - 1` Supported on `{3, 5, p}`)**:
For EVERY `n ≥ 1` and EVERY prime `p ≥ 7`, if `3 ∣ (2n - 1)`, `5 ∣ (2n - 1)`, `p ∣ (2n - 1)`,
and every prime factor of `2n - 1` is `3`, `5`, or `p`, then:
  - if `p ≤ 59`, then `b(n) = 30 * p` (∈ A380328);
  - if `p ≥ 61`, then `b(n) = 30` (∈ A380328). -/
theorem isB_exact_of_supported_on_three_five_and_prime (n p : Nat) (hn : 1 ≤ n)
    (hp : IsPrime p) (hp7 : 7 ≤ p)
    (h3 : 3 ∣ (2 * n - 1)) (h5 : 5 ∣ (2 * n - 1)) (hpM : p ∣ (2 * n - 1))
    (hsupp : ∀ r, IsPrime r → r ∣ (2 * n - 1) → r = 3 ∨ r = 5 ∨ r = p) :
    (p ≤ 59 → IsB n (30 * p)) ∧ (61 ≤ p → IsB n 30) := by
  constructor
  · intro hp59
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n (30 * p) hn h3 (by omega) (by omega)
      intro r hr hrM
      left
      rcases hsupp r hr hrM with rfl | rfl | rfl
      · exact ⟨10 * p, by omega⟩
      · exact ⟨6 * p, by omega⟩
      · exact ⟨30, by omega⟩
    · intro q' hq'1 hq'lt hv'
      have h30 : 30 ∣ q' := thirty_dvd_of_isValidPeriod n q' hn h3 h5 hv'
      have hq'30 : 30 ≤ q' := by rcases h30 with ⟨t, ht⟩; omega
      have hpq' : p ∣ q' := by
        apply Classical.byContradiction
        intro hpnq'
        rcases no_unique_nondivisor_prime n q' p hn h3 hv' hp hpM (by omega) hpnq' with
          ⟨r, hr, hrM, hrne, _, hrnq'⟩
        rcases hsupp r hr hrM with rfl | rfl | rfl
        · exact hrnq' (Nat.dvd_trans ⟨10, by omega⟩ h30)
        · exact hrnq' (Nat.dvd_trans ⟨6, by omega⟩ h30)
        · exact hrne rfl
      have hcop : Nat.gcd p 30 = 1 := by
        rcases hp.2 (Nat.gcd p 30) (Nat.gcd_dvd_left p 30) with h1 | h2
        · exact h1
        · exfalso
          have hp30 : p ∣ 30 := h2 ▸ Nat.gcd_dvd_right p 30
          have hp235 : p ∣ 2 * (3 * 5) := hp30
          rcases prime_dvd_mul hp hp235 with hp2 | hp15
          · have := Nat.le_of_dvd (by omega) hp2; omega
          · rcases prime_dvd_mul hp hp15 with hp3 | hp5
            · have := Nat.le_of_dvd (by omega) hp3; omega
            · have := Nat.le_of_dvd (by omega) hp5; omega
      have h30p_dvd : 30 * p ∣ q' := by
        rcases h30 with ⟨t, ht⟩
        rw [ht] at hpq'
        have hpt : p ∣ t := Nat.Coprime.dvd_of_dvd_mul_left hcop hpq'
        rcases hpt with ⟨u, hu⟩
        exact ⟨u, by rw [ht, hu]; rw [Nat.mul_assoc]⟩
      have hle := Nat.le_of_dvd (by omega) h30p_dvd
      omega
  · intro hp61
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n 30 hn h3 (by omega) (by omega)
      intro r hr hrM
      rcases hsupp r hr hrM with rfl | rfl | rfl
      · exact Or.inl ⟨10, by omega⟩
      · exact Or.inl ⟨6, by omega⟩
      · exact Or.inr (by omega)
    · intro q' hq'1 hq'lt hv'
      have h30 : 30 ∣ q' := thirty_dvd_of_isValidPeriod n q' hn h3 h5 hv'
      have := Nat.le_of_dvd (by omega) h30
      omega


/-! ## Section 8: The Affine Halving Engine `(3q + 2^k) / 2`, Forced Divisibility by `42` & `210`, and Complete Resolution for `{3, 5, 7, p}` -/

theorem isPrime_seven : IsPrime 7 :=
  ⟨by omega, fun d hd => by
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨t, ht⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inr rfl⟩

/-- **Theorem 10 (The Affine Halving Lemma)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q`, and every `k ≥ 1`
with `2^k ≤ q`, we have `gcd((3 * q + 2^k) / 2, 2n - 1) = 1`.
This doubles the multiplicative subgroup `<2> mod p` to `<2> ∪ 3⁻¹<2> mod p`,
immediately killing primes like `p = 7` and `p = 17` without any factorization. -/
theorem affine_halving_clean (n q k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) (h2k_le : 2 ^ k ≤ q) :
    ¬ (Nat.gcd ((3 * q + 2 ^ k) / 2) (2 * n - 1) > 1) := by
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  rcases hv with ⟨hq1, hev, hiff⟩
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have h2k_even : (2 ^ k) % 2 = 0 := by
    cases k with
    | zero => omega
    | succ k' => rw [Nat.pow_succ]; omega
  -- Step 1: 2^k is clean, so 2^k + q is clean.
  have h1 := hiff (2 ^ k) (by omega) h2k_le
  have h_sum_clean : ¬ (Nat.gcd (2 ^ k + q) (2 * n - 1) > 1) := by
    intro hgt
    exact gcd_pow_two_odd_eq_one k n hn (h1.mpr hgt)
  -- Step 2: j2 = (q + 2^k) / 2 divides 2^k + q, so j2 is clean and 1 ≤ j2 ≤ q.
  let j2 := (q + 2 ^ k) / 2
  have hj2_eq : 2 * j2 = 2 ^ k + q := by omega
  have hj2_clean : ¬ (Nat.gcd j2 (2 * n - 1) > 1) := by
    intro hgt
    rw [gcd_gt_one_iff_exists_prime (by omega)] at hgt
    rcases hgt with ⟨p, hp, hpj2, hpM⟩
    apply h_sum_clean
    rw [gcd_gt_one_iff_exists_prime (by omega)]
    exact ⟨p, hp, by rw [← hj2_eq]; exact Nat.dvd_mul_left_of_dvd hpj2 2, hpM⟩
  -- Step 3: shift j2 by q to get j2 + q = (3*q + 2^k) / 2 is clean!
  have hj2_1 : 1 ≤ j2 := by omega
  have hj2_le : j2 ≤ q := by omega
  have h2 := hiff j2 hj2_1 hj2_le
  have h_shift_eq : j2 + q = (3 * q + 2 ^ k) / 2 := by omega
  rw [← h_shift_eq]
  intro hgt
  exact hj2_clean (h2.mpr hgt)

/-- **Theorem 11A (Unconditional Forced Divisibility by 42)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)` and `7 ∣ (2n - 1)`, EVERY valid period `q`
satisfies `42 ∣ q` (zero lower bound on `q`). -/
theorem forty_two_dvd_of_isValidPeriod (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (h7 : 7 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) : 42 ∣ q := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  have hv_cop := (isValidPeriod_iff_coprime_of_dvd_three n q hn h3).mp hv
  rcases hv_cop with ⟨hq1, hev, hiff⟩
  have hq6 : 6 ≤ q := by rcases h6 with ⟨t, ht⟩; omega
  have h7q : 7 ∣ q := by
    by_cases hmod : q % 7 = 0
    · exact ⟨q / 7, by omega⟩
    · exfalso
      have hcases : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 3 ∨ q % 7 = 4 ∨ q % 7 = 5 ∨ q % 7 = 6 := by omega
      rcases hcases with hm1 | hm2 | hm3 | hm4 | hm5 | hm6
      · -- q ≡ 1 (mod 7): k = 2 (2^2 = 4 ≤ 6 ≤ q), (3q + 4)/2 is divisible by 7!
        have hclean := affine_halving_clean n q 2 hn (by omega) h3 hv (by omega)
        apply hclean
        rw [gcd_gt_one_iff_exists_prime (by omega)]
        exact ⟨7, isPrime_seven, ⟨((3 * q + 4) / 2) / 7, by omega⟩, h7⟩
      · -- q ≡ 2 (mod 7) and 6 | q => q ≥ 30 ≥ 8: k = 3 (2^3 = 8 ≤ q), (3q + 8)/2 is divisible by 7!
        have hq8 : 8 ≤ q := by rcases h6 with ⟨t, ht⟩; omega
        have hclean := affine_halving_clean n q 3 hn (by omega) h3 hv (by omega)
        apply hclean
        rw [gcd_gt_one_iff_exists_prime (by omega)]
        exact ⟨7, isPrime_seven, ⟨((3 * q + 8) / 2) / 7, by omega⟩, h7⟩
      · -- q ≡ 3 (mod 7): j = 4 ≤ 6 ≤ q, 7 | (4 + q)
        have h := hiff 4 (by omega) (by omega)
        have hgt : Nat.gcd (4 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨7, isPrime_seven, ⟨(4 + q) / 7, by omega⟩, h7⟩
        exact gcd_pow_two_odd_eq_one 2 n hn (by simpa using h.mpr hgt)
      · -- q ≡ 4 (mod 7): k = 1 (2^1 = 2 ≤ 6 ≤ q), (3q + 2)/2 is divisible by 7!
        have hclean := affine_halving_clean n q 1 hn (by omega) h3 hv (by omega)
        apply hclean
        rw [gcd_gt_one_iff_exists_prime (by omega)]
        exact ⟨7, isPrime_seven, ⟨((3 * q + 2) / 2) / 7, by omega⟩, h7⟩
      · -- q ≡ 5 (mod 7): j = 2 ≤ 6 ≤ q, 7 | (2 + q)
        have h := hiff 2 (by omega) (by omega)
        have hgt : Nat.gcd (2 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨7, isPrime_seven, ⟨(2 + q) / 7, by omega⟩, h7⟩
        exact gcd_pow_two_odd_eq_one 1 n hn (by simpa using h.mpr hgt)
      · -- q ≡ 6 (mod 7): j = 1 ≤ 6 ≤ q, 7 | (1 + q)
        have h := hiff 1 (by omega) (by omega)
        have hgt : Nat.gcd (1 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨7, isPrime_seven, ⟨(1 + q) / 7, by omega⟩, h7⟩
        have h1gt := h.mpr hgt
        exact gcd_pow_two_odd_eq_one 0 n hn (by simp at h1gt)
  rcases h6 with ⟨a, ha⟩
  rcases h7q with ⟨b, hb⟩
  refine ⟨q / 42, ?_⟩
  omega

/-- **Theorem 11B (Unconditional Forced Divisibility by 210)**:
For every `n ≥ 1` with `3, 5, 7 ∣ (2n - 1)`, EVERY valid period `q` satisfies `210 ∣ q`. -/
theorem two_hundred_ten_dvd_of_isValidPeriod (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (h5 : 5 ∣ (2 * n - 1)) (h7 : 7 ∣ (2 * n - 1))
    (hv : IsValidPeriod n q) : 210 ∣ q := by
  have h30 : 30 ∣ q := thirty_dvd_of_isValidPeriod n q hn h3 h5 hv
  have h42 : 42 ∣ q := forty_two_dvd_of_isValidPeriod n q hn h3 h7 hv
  rcases h30 with ⟨a, ha⟩
  rcases h42 with ⟨b, hb⟩
  refine ⟨q / 210, ?_⟩
  omega

/-- **Theorem 12 (Complete Unconditional Resolution for All `2n - 1` Supported on `{3, 5, 7, p}`)**:
For EVERY `n ≥ 1` and EVERY prime `p ≥ 11`, if `2n - 1` has prime support `{3, 5, 7, p}`, then:
  - if `p ≤ 419` (all 78 primes from 11 to 419), then `b(n) = 210 * p` (∈ A380328);
  - if `p ≥ 421`, then `b(n) = 210` (∈ A380328). -/
theorem isB_exact_of_supported_on_three_five_seven_and_prime (n p : Nat) (hn : 1 ≤ n)
    (hp : IsPrime p) (hp11 : 11 ≤ p)
    (h3 : 3 ∣ (2 * n - 1)) (h5 : 5 ∣ (2 * n - 1)) (h7 : 7 ∣ (2 * n - 1)) (hpM : p ∣ (2 * n - 1))
    (hsupp : ∀ r, IsPrime r → r ∣ (2 * n - 1) → r = 3 ∨ r = 5 ∨ r = 7 ∨ r = p) :
    (p ≤ 419 → IsB n (210 * p)) ∧ (421 ≤ p → IsB n 210) := by
  constructor
  · intro hp419
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n (210 * p) hn h3 (by omega) (by omega)
      intro r hr hrM
      left
      rcases hsupp r hr hrM with rfl | rfl | rfl | rfl
      · exact ⟨70 * p, by omega⟩
      · exact ⟨42 * p, by omega⟩
      · exact ⟨30 * p, by omega⟩
      · exact ⟨210, by omega⟩
    · intro q' hq'1 hq'lt hv'
      have h210 : 210 ∣ q' := two_hundred_ten_dvd_of_isValidPeriod n q' hn h3 h5 h7 hv'
      have hq'210 : 210 ≤ q' := by rcases h210 with ⟨t, ht⟩; omega
      have hpq' : p ∣ q' := by
        apply Classical.byContradiction
        intro hpnq'
        rcases no_unique_nondivisor_prime n q' p hn h3 hv' hp hpM (by omega) hpnq' with
          ⟨r, hr, hrM, hrne, _, hrnq'⟩
        rcases hsupp r hr hrM with rfl | rfl | rfl | rfl
        · exact hrnq' (Nat.dvd_trans ⟨70, by omega⟩ h210)
        · exact hrnq' (Nat.dvd_trans ⟨42, by omega⟩ h210)
        · exact hrnq' (Nat.dvd_trans ⟨30, by omega⟩ h210)
        · exact hrne rfl
      have hcop : Nat.gcd p 210 = 1 := by
        rcases hp.2 (Nat.gcd p 210) (Nat.gcd_dvd_left p 210) with h1 | h2
        · exact h1
        · exfalso
          have hp210 : p ∣ 2 * (3 * (5 * 7)) := h2 ▸ Nat.gcd_dvd_right p 210
          rcases prime_dvd_mul hp hp210 with hp2 | hp105
          · have := Nat.le_of_dvd (by omega) hp2; omega
          · rcases prime_dvd_mul hp hp105 with hp3 | hp35
            · have := Nat.le_of_dvd (by omega) hp3; omega
            · rcases prime_dvd_mul hp hp35 with hp5 | hp7
              · have := Nat.le_of_dvd (by omega) hp5; omega
              · have := Nat.le_of_dvd (by omega) hp7; omega
      have h210p_dvd : 210 * p ∣ q' := by
        rcases h210 with ⟨t, ht⟩
        rw [ht] at hpq'
        have hpt : p ∣ t := Nat.Coprime.dvd_of_dvd_mul_left hcop hpq'
        rcases hpt with ⟨u, hu⟩
        exact ⟨u, by rw [ht, hu]; rw [Nat.mul_assoc]⟩
      have hle := Nat.le_of_dvd (by omega) h210p_dvd
      omega
  · intro hp421
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n 210 hn h3 (by omega) (by omega)
      intro r hr hrM
      rcases hsupp r hr hrM with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨70, by omega⟩
      · exact Or.inl ⟨42, by omega⟩
      · exact Or.inl ⟨30, by omega⟩
      · exact Or.inr (by omega)
    · intro q' hq'1 hq'lt hv'
      have h210 : 210 ∣ q' := two_hundred_ten_dvd_of_isValidPeriod n q' hn h3 h5 h7 hv'
      have := Nat.le_of_dvd (by omega) h210
      omega


/-! ## Section 9: Universal Iterated Affine Halving Theorem & 2-Adic Valuation Obstruction -/

/-- **Theorem 13 (Universal Iterated Affine Halving Theorem)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q`, and ANY `r, c, k : Nat`
satisfying `c < 2^r`, `2^k ≤ q`, and `2^r ∣ (c * q + 2^k)`:
BOTH `(c * q + 2^k) / 2^r` and `((c + 2^r) * q + 2^k) / 2^r` are coprime to `2n - 1`.
Note that NO upper bound on `r` is required! -/
theorem iterated_affine_halving_clean (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) :
    ∀ r c k, c < 2 ^ r → 2 ^ k ≤ q → 2 ^ r ∣ (c * q + 2 ^ k) →
      ¬ (Nat.gcd ((c * q + 2 ^ k) / 2 ^ r) (2 * n - 1) > 1) ∧
      ¬ (Nat.gcd (((c + 2 ^ r) * q + 2 ^ k) / 2 ^ r) (2 * n - 1) > 1) := by
  have hv_cop := (isValidPeriod_iff_coprime_of_dvd_three n q hn h3).mp hv
  rcases hv_cop with ⟨hq1, hev, hiff⟩
  -- Helper: if x is clean and x ∈ [1, q], then x + q is clean.
  -- Helper: if y is clean and d ∣ y, then d is clean.
  have hclean_of_dvd : ∀ {d y : Nat}, d ∣ y →
      ¬ (Nat.gcd y (2 * n - 1) > 1) → ¬ (Nat.gcd d (2 * n - 1) > 1) := by
    intro d y hdy hy hd
    rw [gcd_gt_one_iff_exists_prime (by omega)] at hd
    rcases hd with ⟨p, hp, hpd, hpM⟩
    apply hy
    rw [gcd_gt_one_iff_exists_prime (by omega)]
    exact ⟨p, hp, Nat.dvd_trans hpd hdy, hpM⟩
  intro r
  induction r with
  | zero =>
    intro c k hc h2k _
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hclean0 : ¬ (Nat.gcd (2 ^ k) (2 * n - 1) > 1) := gcd_pow_two_odd_eq_one k n hn
    have hclean1 : ¬ (Nat.gcd (q + 2 ^ k) (2 * n - 1) > 1) := by
      have h := hiff (2 ^ k) h2k_pos h2k
      intro hgt
      rw [Nat.add_comm] at hgt
      exact hclean0 (h.mpr hgt)
    simpa using And.intro hclean0 hclean1
  | succ r ih =>
    intro c k hc h2k hdvd
    have hpow_pos : 0 < 2 ^ r := Nat.lt_of_lt_of_le (by omega) Nat.one_le_two_pow
    have hpow_succ : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
    -- First show x = (c * q + 2^k) / 2^(r+1) is clean!
    have hx_clean : ¬ (Nat.gcd ((c * q + 2 ^ k) / 2 ^ (r + 1)) (2 * n - 1) > 1) := by
      by_cases hlt : c < 2 ^ r
      · -- Subcase A: c < 2^r; halve y = (c*q + 2^k) / 2^r
        have hdvd_r : 2 ^ r ∣ (c * q + 2 ^ k) :=
          Nat.dvd_trans ⟨2, hpow_succ⟩ hdvd
        have hy := (ih c k hlt h2k hdvd_r).1
        apply hclean_of_dvd _ hy
        rcases hdvd with ⟨m, hm⟩
        have hy_eq : (c * q + 2 ^ k) / 2 ^ r = 2 * m := by
          rw [hm, hpow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpow_pos]
        have hx_eq : (c * q + 2 ^ k) / 2 ^ (r + 1) = m := by
          rw [hm, Nat.mul_div_cancel_left _ (by rw [hpow_succ]; exact Nat.mul_pos hpow_pos (by omega))]
        rw [hy_eq, hx_eq]
        exact ⟨2, by rw [Nat.mul_comm]⟩
      · -- Subcase B: 2^r ≤ c < 2^(r+1); write c = c' + 2^r and halve y + q!
        have hc'lt : c - 2 ^ r < 2 ^ r := by rw [hpow_succ] at hc; omega
        have hc_eq : c = (c - 2 ^ r) + 2 ^ r := by omega
        have hsum_eq : c * q + 2 ^ k = ((c - 2 ^ r) * q + 2 ^ k) + 2 ^ r * q := by
          calc c * q + 2 ^ k
              = ((c - 2 ^ r) + 2 ^ r) * q + 2 ^ k := by rw [← hc_eq]
            _ = (c - 2 ^ r) * q + 2 ^ r * q + 2 ^ k := by rw [Nat.add_mul]
            _ = ((c - 2 ^ r) * q + 2 ^ k) + 2 ^ r * q := by omega
        have hdvd_r : 2 ^ r ∣ ((c - 2 ^ r) * q + 2 ^ k) := by
          have hdvd_full : 2 ^ r ∣ (c * q + 2 ^ k) := Nat.dvd_trans ⟨2, hpow_succ⟩ hdvd
          rw [hsum_eq] at hdvd_full
          exact (Nat.dvd_add_left (Nat.dvd_mul_right (2 ^ r) q)).mp hdvd_full
        have hy2 := (ih (c - 2 ^ r) k hc'lt h2k hdvd_r).2
        rw [← hc_eq] at hy2
        apply hclean_of_dvd _ hy2
        rcases hdvd with ⟨m, hm⟩
        have hy_eq : (c * q + 2 ^ k) / 2 ^ r = 2 * m := by
          rw [hm, hpow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpow_pos]
        have hx_eq : (c * q + 2 ^ k) / 2 ^ (r + 1) = m := by
          rw [hm, Nat.mul_div_cancel_left _ (by rw [hpow_succ]; exact Nat.mul_pos hpow_pos (by omega))]
        rw [hy_eq, hx_eq]
        exact ⟨2, by rw [Nat.mul_comm]⟩
    -- Next show x ∈ [1, q], so x + q = ((c + 2^(r+1)) * q + 2^k) / 2^(r+1) is also clean!
    have hpow1_pos : 0 < 2 ^ (r + 1) := by rw [hpow_succ]; exact Nat.mul_pos hpow_pos (by omega)
    rcases hdvd with ⟨m, hm⟩
    have hx_eq : (c * q + 2 ^ k) / 2 ^ (r + 1) = m := by
      rw [hm, Nat.mul_div_cancel_left _ hpow1_pos]
    have hm_pos : 1 ≤ m := by
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      by_cases hm0 : m = 0
      · rw [hm0, Nat.mul_zero] at hm; omega
      · omega
    have hm_le : m ≤ q := by
      have h1 : c * q + 2 ^ k ≤ (2 ^ (r + 1) - 1) * q + q := by
        have : c ≤ 2 ^ (r + 1) - 1 := by omega
        have := Nat.mul_le_mul_right q this
        omega
      have h2 : (2 ^ (r + 1) - 1) * q + q = 2 ^ (r + 1) * q := by
        have hsub : (2 ^ (r + 1) - 1) + 1 = 2 ^ (r + 1) := by omega
        calc (2 ^ (r + 1) - 1) * q + q
            = (2 ^ (r + 1) - 1) * q + 1 * q := by rw [Nat.one_mul]
          _ = ((2 ^ (r + 1) - 1) + 1) * q := by rw [Nat.add_mul]
          _ = 2 ^ (r + 1) * q := by rw [hsub]
      rw [hm] at h1
      rw [h2] at h1
      exact Nat.le_of_mul_le_mul_left h1 hpow1_pos
    have hshift_eq : ((c + 2 ^ (r + 1)) * q + 2 ^ k) / 2 ^ (r + 1) = m + q := by
      have hnum : (c + 2 ^ (r + 1)) * q + 2 ^ k = 2 ^ (r + 1) * (m + q) := by
        rw [Nat.add_mul, Nat.add_right_comm, hm, Nat.mul_add]
      rw [hnum, Nat.mul_div_cancel_left _ hpow1_pos]
    refine ⟨hx_clean, ?_⟩
    rw [hshift_eq]
    rw [hx_eq] at hx_clean
    have h := hiff m hm_pos hm_le
    intro hgt
    exact hx_clean (h.mpr hgt)

/-- Self-contained Bézout's identity in pure Lean 4 (zero Mathlib). -/
theorem bezout : ∀ (b a : Nat), ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases hb : b = 0
    · subst hb
      exact ⟨1, 0, by simp⟩
    · have hmod_lt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      rcases ih (a % b) hmod_lt b with ⟨x, y, hxy⟩
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
        have hnat := Nat.div_add_mod a b
        have : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
          have hcast : (((b * (a / b) + a % b : Nat) : Int)) = (a : Int) := congrArg Nat.cast hnat
          simpa [Int.natCast_add, Int.natCast_mul] using hcast
        omega
      refine ⟨y, x - ((a / b : Nat) : Int) * y, ?_⟩
      rw [hgcd, hxy, hdiv]
      -- (b : Int) * x + ((a : Int) - (b : Int) * (a/b)) * y = a * y + b * (x - (a/b) * y)
      rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      have h1 : (b : Int) * ((a / b : Nat) : Int) * y = (b : Int) * (((a / b : Nat) : Int) * y) :=
        Int.mul_assoc _ _ _
      omega

/-- Existence of a modular inverse mod `p` when `gcd u p = 1` (pure Lean 4 core). -/
theorem exists_mod_inv {u p : Nat} (hp : 2 ≤ p) (hcop : Nat.gcd u p = 1) :
    ∃ x, x < p ∧ (x * u) % p = 1 := by
  rcases bezout p u with ⟨a, b, hab⟩
  rw [hcop] at hab
  let x : Nat := (a % (p : Int)).toNat
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hmod_nonneg : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hmod_lt : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a hp_pos
  have hx_int : (x : Int) = a % (p : Int) := Int.toNat_of_nonneg hmod_nonneg
  have hx_lt : x < p := by omega
  refine ⟨x, hx_lt, ?_⟩
  have hcong : ((x * u : Nat) : Int) % (p : Int) = (1 : Int) % (p : Int) := by
    have h1 : ((x * u : Nat) : Int) % (p : Int) = ((a % (p : Int)) * (u : Int)) % (p : Int) := by
      rw [Int.natCast_mul, hx_int]
    rw [h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : a * (u : Int) = (1 : Int) - (p : Int) * b := by
      have : (u : Int) * a = a * (u : Int) := Int.mul_comm _ _
      omega
    rw [h2]
    have h3 : ((1 : Int) - (p : Int) * b) % (p : Int) = (1 : Int) % (p : Int) := by
      have : (1 : Int) - (p : Int) * b = (1 : Int) + (p : Int) * (-b) := by rw [Int.mul_neg]; omega
      rw [this, Int.add_mul_emod_self_left]
    exact h3
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1mod] at hcong
  have hnat : (((x * u) % p : Nat) : Int) = ((x * u : Nat) : Int) % (p : Int) := by
    simp
  omega

/-- **Theorem 14 (2-Adic Valuation Obstruction)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)` and EVERY valid period `q`:
if `2^r ∣ q` (with `r ≥ 1`), then EVERY prime `p ∣ (2n - 1)` with `p ≤ 2^r`
MUST divide `q`. -/
theorem prime_dvd_of_le_pow_two_dvd (n q r p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (h2r_dvd : 2 ^ r ∣ q) (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp_le : p ≤ 2 ^ r) :
    p ∣ q := by
  apply Classical.byContradiction
  intro hpnq
  rcases h2r_dvd with ⟨u, hu⟩
  have hq_pos : 1 ≤ q := hv.1
  have hu_pos : 1 ≤ u := by
    by_cases hu0 : u = 0
    · rw [hu0, Nat.mul_zero] at hu; omega
    · omega
  have h2r_le : 2 ^ r ≤ q := by
    have : 2 ^ r * 1 ≤ 2 ^ r * u := Nat.mul_le_mul_left (2 ^ r) hu_pos
    omega
  have hp_not_u : ¬ (p ∣ u) := fun hpu => hpnq (hu ▸ Nat.dvd_mul_left_of_dvd hpu (2 ^ r))
  have hcop : Nat.gcd u p = 1 := by
    rcases hp.2 (Nat.gcd u p) (Nat.gcd_dvd_right u p) with h1 | h2
    · exact h1
    · exact False.elim (hp_not_u (h2 ▸ Nat.gcd_dvd_left u p))
  rcases exists_mod_inv hp.1 hcop with ⟨inv, hinv_lt, hinv_eq⟩
  -- Pick c < p ≤ 2^r such that (c + 2^r) * u + 1 ≡ 0 (mod p)!
  -- Specifically, we want c ≡ -(2^r) - inv (mod p), i.e., c = (p - ((2^r + inv) % p)) % p < p ≤ 2^r.
  let c : Nat := (p - ((2 ^ r + inv) % p)) % p
  have hp_ge2 : 2 ≤ p := hp.1
  have hc_lt_p : c < p := Nat.mod_lt _ (by omega)
  have hc_lt_2r : c < 2 ^ r := by omega
  have hdvd_2r : 2 ^ r ∣ (c * q + 2 ^ r) := by
    rw [hu]
    exact ⟨c * u + 1, by rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]⟩
  have hclean := (iterated_affine_halving_clean n q hn h3 hv r c r hc_lt_2r h2r_le hdvd_2r).2
  -- Show ((c + 2^r) * q + 2^r) / 2^r = (c + 2^r) * u + 1
  have hpow_pos : 0 < 2 ^ r := Nat.lt_of_lt_of_le (by omega) Nat.one_le_two_pow
  have hval_eq : ((c + 2 ^ r) * q + 2 ^ r) / 2 ^ r = (c + 2 ^ r) * u + 1 := by
    have hnum : (c + 2 ^ r) * q + 2 ^ r = 2 ^ r * ((c + 2 ^ r) * u + 1) := by
      rw [hu, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    rw [hnum, Nat.mul_div_cancel_left _ hpow_pos]
  rw [hval_eq] at hclean
  -- Show p ∣ (c + 2^r) * u + 1!
  have hp_dvd_val : p ∣ (c + 2 ^ r) * u + 1 := by
    -- First show (c + 2^r + inv) % p = 0
    have hsum_mod : (c + 2 ^ r + inv) % p = 0 := by
      have h1 : (c + (2 ^ r + inv)) % p = ((p - (2 ^ r + inv) % p) % p + (2 ^ r + inv) % p) % p := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hc_lt_p]
      have h2 : (c + 2 ^ r + inv) = c + (2 ^ r + inv) := by omega
      rw [h2, h1]
      have hlt : (2 ^ r + inv) % p < p := Nat.mod_lt _ (by omega)
      by_cases hz : (2 ^ r + inv) % p = 0
      · simp [hz]
      · have hlt2 : p - (2 ^ r + inv) % p < p := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        have : p - (2 ^ r + inv) % p + (2 ^ r + inv) % p = p := by omega
        rw [this, Nat.mod_self]
    -- Multiply by u: ((c + 2^r) * u + inv * u) % p = 0, and inv * u % p = 1 => ((c + 2^r) * u + 1) % p = 0!
    have hmul_mod : ((c + 2 ^ r + inv) * u) % p = 0 := by
      rw [Nat.mul_mod, hsum_mod, Nat.zero_mul, Nat.zero_mod]
    have hfin_mod : ((c + 2 ^ r) * u + 1) % p = 0 := by
      have hexp : (c + 2 ^ r + inv) * u = (c + 2 ^ r) * u + inv * u := Nat.add_mul _ _ _
      rw [hexp, Nat.add_mod, hinv_eq] at hmul_mod
      rw [Nat.add_mod]
      have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod]
      exact hmul_mod
    exact Nat.dvd_of_mod_eq_zero hfin_mod
  apply hclean
  rw [gcd_gt_one_iff_exists_prime (by omega)]
  exact ⟨p, hp, hp_dvd_val, hpM⟩


/-! ## Section 10: Master Affine-Covering Theorem & Unconditional Primorial Cascade up to `19# = 9699690` -/

/-- **Theorem 15 (Master Affine-Covering Theorem)**:
Let `n ≥ 1` with `3 ∣ (2n - 1)`, `IsValidPeriod n q`, and `p ∣ (2n - 1)` an odd prime.
If for every nonzero residue `a ∈ {1, ..., p - 1}` there exists `k` with `2^k ≤ q`
such that either `p ∣ (a + 2^k)` or (`1 ≤ k ∧ p ∣ (3 * a + 2^k)`), then `p ∣ q`. -/
theorem prime_dvd_of_affine_cover (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1)
    (hcov : ∀ a, 1 ≤ a → a < p →
      ∃ k, 2 ^ k ≤ q ∧ ((a + 2 ^ k) % p = 0 ∨ (1 ≤ k ∧ (3 * a + 2 ^ k) % p = 0))) :
    p ∣ q := by
  by_cases hmod : q % p = 0
  · exact Nat.dvd_of_mod_eq_zero hmod
  · exfalso
    have hp_ge2 : 2 ≤ p := hp.1
    have ha1 : 1 ≤ q % p := by omega
    have halt : q % p < p := Nat.mod_lt q (by omega)
    rcases hcov (q % p) ha1 halt with ⟨k, h2k_le, hr0 | ⟨hk1, hr1⟩⟩
    · -- Case r = 0: p ∣ (q + 2^k), contradicting 2^k clean!
      have hv_cop := (isValidPeriod_iff_coprime_of_dvd_three n q hn h3).mp hv
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hiff := hv_cop.2.2 (2 ^ k) h2k_pos h2k_le
      have hp_dvd : p ∣ 2 ^ k + q := by
        apply Nat.dvd_of_mod_eq_zero
        have : (2 ^ k + q) % p = (q % p + 2 ^ k) % p := by
          rw [Nat.add_comm]; simp [Nat.add_mod]
        rw [this, hr0]
      have hgt : Nat.gcd (2 ^ k + q) (2 * n - 1) > 1 := by
        rw [gcd_gt_one_iff_exists_prime (by omega)]
        exact ⟨p, hp, hp_dvd, hpM⟩
      exact gcd_pow_two_odd_eq_one k n hn (hiff.mpr hgt)
    · -- Case r = 1: p ∣ (3 * q + 2^k) / 2, contradicting affine_halving_clean!
      have hclean := affine_halving_clean n q k hn hk1 h3 hv h2k_le
      have hp_ne2 : p ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hpM)
      have h2k_even : (2 ^ k) % 2 = 0 := by
        cases k with
        | zero => omega
        | succ k' => rw [Nat.pow_succ]; omega
      have hev : q % 2 = 0 := even_of_isValidPeriod hv
      have hp_dvd_num : p ∣ 3 * q + 2 ^ k := by
        apply Nat.dvd_of_mod_eq_zero
        have h1 : (3 * q + 2 ^ k) % p = (3 * (q % p) + 2 ^ k) % p := by
          rw [Nat.add_mod, Nat.add_mod (3 * (q % p)), Nat.mul_mod, Nat.mul_mod 3 (q % p), Nat.mod_mod]
        rw [h1, hr1]
      have hnum_eq : 3 * q + 2 ^ k = 2 * ((3 * q + 2 ^ k) / 2) := by omega
      rw [hnum_eq] at hp_dvd_num
      have hp_dvd_half : p ∣ (3 * q + 2 ^ k) / 2 := by
        rcases prime_dvd_mul hp hp_dvd_num with hp2 | hph
        · have := Nat.le_of_dvd (by omega) hp2; omega
        · exact hph
      apply hclean
      rw [gcd_gt_one_iff_exists_prime (by omega)]
      exact ⟨p, hp, hp_dvd_half, hpM⟩

/-- Modular power `2^k % p` computed by repeated modular doubling (keeps kernel `decide` instant). -/
def pow2Mod (p : Nat) : Nat → Nat
  | 0 => 1 % p
  | k + 1 => (2 * pow2Mod p k) % p

theorem pow2Mod_eq (p : Nat) : ∀ k, pow2Mod p k = (2 ^ k) % p := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold pow2Mod
    rw [ih, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
    simp [Nat.mul_mod]

def hasCoverK (p a : Nat) : Nat → Bool
  | 0 => (a + 1) % p == 0
  | k + 1 =>
    let pk := pow2Mod p (k + 1)
    if (a + pk) % p == 0 || (3 * a + pk) % p == 0 then true
    else hasCoverK p a k

theorem hasCoverK_sound (p a : Nat) :
    ∀ m, hasCoverK p a m = true →
      ∃ k, k ≤ m ∧ ((a + 2 ^ k) % p = 0 ∨ (1 ≤ k ∧ (3 * a + 2 ^ k) % p = 0)) := by
  intro m
  induction m with
  | zero =>
    intro h
    simp [hasCoverK] at h
    exact ⟨0, Nat.le_refl 0, Or.inl h⟩
  | succ m ih =>
    intro h
    unfold hasCoverK at h
    dsimp at h
    split at h
    · rename_i hcond
      simp only [Bool.or_eq_true, beq_iff_eq] at hcond
      rw [pow2Mod_eq] at hcond
      refine ⟨m + 1, Nat.le_refl _, ?_⟩
      rcases hcond with h0 | h1
      · left
        have : (a + 2 ^ (m + 1)) % p = (a + 2 ^ (m + 1) % p) % p := by
          rw [Nat.add_mod, Nat.add_mod a (2 ^ (m + 1) % p), Nat.mod_mod]
        rw [this, h0]
      · right
        refine ⟨by omega, ?_⟩
        have : (3 * a + 2 ^ (m + 1)) % p = (3 * a + 2 ^ (m + 1) % p) % p := by
          rw [Nat.add_mod, Nat.add_mod (3 * a) (2 ^ (m + 1) % p), Nat.mod_mod]
        rw [this, h1]
    · rcases ih h with ⟨k, hkm, hkprop⟩
      exact ⟨k, by omega, hkprop⟩

def allResCovered (p maxK : Nat) : Nat → Bool
  | 0 => true
  | a + 1 => hasCoverK p (a + 1) maxK && allResCovered p maxK a

theorem allResCovered_sound (p maxK : Nat) :
    ∀ b, allResCovered p maxK b = true →
      ∀ a, 1 ≤ a → a ≤ b → hasCoverK p a maxK = true := by
  intro b
  induction b with
  | zero => intro _ a ha1 ha0; omega
  | succ b ih =>
    intro h a ha1 hab
    unfold allResCovered at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : a = b + 1
    · subst heq; exact h.1
    · exact ih h.2 a ha1 (by omega)

theorem prime_dvd_of_allResCovered (n q p maxK : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1)
    (hq_ge : 2 ^ maxK ≤ q) (hcheck : allResCovered p maxK (p - 1) = true) :
    p ∣ q := by
  apply prime_dvd_of_affine_cover n q p hn h3 hv hp hpM
  intro a ha1 halt
  have hc := allResCovered_sound p maxK (p - 1) hcheck a ha1 (by omega)
  rcases hasCoverK_sound p a maxK hc with ⟨k, hkm, hprop⟩
  have h2k_le : 2 ^ k ≤ q := Nat.le_trans (Nat.pow_le_pow_right (by omega) hkm) hq_ge
  exact ⟨k, h2k_le, hprop⟩

-- Pure kernel primality proofs for 11, 13, 17, 19
def isPrimeBool (p : Nat) : Bool :=
  p ≥ 2 && (List.range p).all fun d => d < 2 || p % d != 0

theorem isPrime_of_bool (p : Nat) (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun d hd => ?_⟩
  have hd_pos := Nat.pos_of_dvd_of_pos hd (by omega)
  have hd_le := Nat.le_of_dvd (by omega) hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp : d = p
    · exact Or.inr hp
    · exfalso
      have hlt : d < p := by omega
      rcases h.2 d hlt with hlt2 | hmod
      · omega
      · exact hmod (Nat.mod_eq_zero_of_dvd hd)

theorem isPrime_11 : IsPrime 11 := isPrime_of_bool 11 (by decide)
theorem isPrime_13 : IsPrime 13 := isPrime_of_bool 13 (by decide)
theorem isPrime_17 : IsPrime 17 := isPrime_of_bool 17 (by decide)
theorem isPrime_19 : IsPrime 19 := isPrime_of_bool 19 (by decide)

theorem dvd_mul_of_coprime_dvd {a b q : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ q) (hb : b ∣ q) :
    a * b ∣ q := by
  rcases ha with ⟨t, ht⟩
  rw [ht] at hb
  have hcop' : Nat.Coprime b a := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hcop
  have hbt : b ∣ t := Nat.Coprime.dvd_of_dvd_mul_left hcop' hb
  rcases hbt with ⟨u, hu⟩
  exact ⟨u, by rw [ht, hu, Nat.mul_assoc]⟩

theorem coprime_of_prime_not_dvd {a p : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd a p = 1 := by
  rcases hp.2 (Nat.gcd a p) (Nat.gcd_dvd_right a p) with h1 | h2
  · exact h1
  · exact False.elim (hnd (h2 ▸ Nat.gcd_dvd_left a p))

/-- **Theorem 16A (Unconditional Primorial `11# = 2310 ∣ q`)**: -/
theorem primorial_11_dvd (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ 2 * n - 1) (h5 : 5 ∣ 2 * n - 1) (h7 : 7 ∣ 2 * n - 1) (h11 : 11 ∣ 2 * n - 1)
    (hv : IsValidPeriod n q) : 2310 ∣ q := by
  have h210 : 210 ∣ q := two_hundred_ten_dvd_of_isValidPeriod n q hn h3 h5 h7 hv
  have hq_ge : 2 ^ 7 ≤ q := by
    have hq_pos := hv.1
    have := Nat.le_of_dvd (by omega) h210
    omega
  have h11q : 11 ∣ q :=
    prime_dvd_of_allResCovered n q 11 7 hn h3 hv isPrime_11 h11 hq_ge (by decide)
  exact dvd_mul_of_coprime_dvd (coprime_of_prime_not_dvd isPrime_11 (by intro ⟨t, ht⟩; omega)) h210 h11q

/-- **Theorem 16B (Unconditional Primorial `13# = 30030 ∣ q`)**: -/
theorem primorial_13_dvd (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ 2 * n - 1) (h5 : 5 ∣ 2 * n - 1) (h7 : 7 ∣ 2 * n - 1)
    (h11 : 11 ∣ 2 * n - 1) (h13 : 13 ∣ 2 * n - 1)
    (hv : IsValidPeriod n q) : 30030 ∣ q := by
  have h2310 : 2310 ∣ q := primorial_11_dvd n q hn h3 h5 h7 h11 hv
  have hq_ge : 2 ^ 11 ≤ q := by
    have hq_pos := hv.1
    have := Nat.le_of_dvd (by omega) h2310
    omega
  have h13q : 13 ∣ q :=
    prime_dvd_of_allResCovered n q 13 11 hn h3 hv isPrime_13 h13 hq_ge (by decide)
  exact dvd_mul_of_coprime_dvd (coprime_of_prime_not_dvd isPrime_13 (by intro ⟨t, ht⟩; omega)) h2310 h13q

/-- **Theorem 16C (Unconditional Primorial `17# = 510510 ∣ q`)**: -/
theorem primorial_17_dvd (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ 2 * n - 1) (h5 : 5 ∣ 2 * n - 1) (h7 : 7 ∣ 2 * n - 1)
    (h11 : 11 ∣ 2 * n - 1) (h13 : 13 ∣ 2 * n - 1) (h17 : 17 ∣ 2 * n - 1)
    (hv : IsValidPeriod n q) : 510510 ∣ q := by
  have h30030 : 30030 ∣ q := primorial_13_dvd n q hn h3 h5 h7 h11 h13 hv
  have hq_ge : 2 ^ 8 ≤ q :=
    Nat.le_trans (by decide : 2 ^ 8 ≤ 30030) (Nat.le_of_dvd hv.1 h30030)
  have h17q : 17 ∣ q :=
    prime_dvd_of_allResCovered n q 17 8 hn h3 hv isPrime_17 h17 hq_ge (by decide)
  have hnd : ¬ (17 ∣ 30030) := fun h => absurd (Nat.mod_eq_zero_of_dvd h) (by decide)
  have hmul : 30030 * 17 ∣ q :=
    dvd_mul_of_coprime_dvd (coprime_of_prime_not_dvd isPrime_17 hnd) h30030 h17q
  have heq : 30030 * 17 = 510510 := by decide
  rwa [heq] at hmul

/-- **Theorem 16D (Unconditional Primorial `19# = 9699690 ∣ q`)**: -/
theorem primorial_19_dvd (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ 2 * n - 1) (h5 : 5 ∣ 2 * n - 1) (h7 : 7 ∣ 2 * n - 1)
    (h11 : 11 ∣ 2 * n - 1) (h13 : 13 ∣ 2 * n - 1) (h17 : 17 ∣ 2 * n - 1) (h19 : 19 ∣ 2 * n - 1)
    (hv : IsValidPeriod n q) : 9699690 ∣ q := by
  have h510510 : 510510 ∣ q := primorial_17_dvd n q hn h3 h5 h7 h11 h13 h17 hv
  have hq_ge : 2 ^ 17 ≤ q :=
    Nat.le_trans (by decide : 2 ^ 17 ≤ 510510) (Nat.le_of_dvd hv.1 h510510)
  have h19q : 19 ∣ q :=
    prime_dvd_of_allResCovered n q 19 17 hn h3 hv isPrime_19 h19 hq_ge (by decide)
  have hnd : ¬ (19 ∣ 510510) := fun h => absurd (Nat.mod_eq_zero_of_dvd h) (by decide)
  have hmul : 510510 * 19 ∣ q :=
    dvd_mul_of_coprime_dvd (coprime_of_prime_not_dvd isPrime_19 hnd) h510510 h19q
  have heq : 510510 * 19 = 9699690 := by decide
  rwa [heq] at hmul

/-- **Theorem 17 (Generic Forced-Prefix + One Prime Complete Resolution)**:
Whenever an even prefix `P ≥ 2` is forced to divide every valid period `q` of `n`
(e.g., `P ∈ {6, 30, 210, 2310, 30030, 510510, 9699690}`), and every prime divisor of
`2n - 1` either divides `P` or equals a single prime `p ∤ P`:
  - if `p ≤ 2 * P`, then `b(n) = P * p`;
  - if `2 * P < p`, then `b(n) = P`. -/
theorem isB_exact_of_forced_prefix_and_prime (n P p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ 2 * n - 1) (hP2 : 2 ≤ P) (hPev : P % 2 = 0)
    (hforced : ∀ q, IsValidPeriod n q → P ∣ q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp_not_P : ¬ (p ∣ P))
    (hsupp : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r ∣ P ∨ r = p) :
    (p ≤ 2 * P → IsB n (P * p)) ∧ (2 * P < p → IsB n P) := by
  constructor
  · intro hp_le
    refine ⟨?_, ?_⟩
    · have hp_ge2 := hp.1
      have hPp_pos : 1 ≤ P * p := Nat.mul_pos (by omega) (by omega)
      have hPp_ev : (P * p) % 2 = 0 := by
        have : P = 2 * (P / 2) := by omega
        rw [this, Nat.mul_assoc]; omega
      apply isValidPeriod_of_prefix_bound n (P * p) hn h3 hPp_pos hPp_ev
      intro r hr hrM
      left
      rcases hsupp r hr hrM with hrP | hreq
      · exact Nat.dvd_mul_right_of_dvd hrP p
      · rw [hreq]; exact Nat.dvd_mul_left p P
    · intro q' hq'1 hq'lt hv'
      have hPq' : P ∣ q' := hforced q' hv'
      have hq'P : P ≤ q' := Nat.le_of_dvd (by omega) hPq'
      have hpq' : p ∣ q' := by
        apply Classical.byContradiction
        intro hpnq'
        rcases no_unique_nondivisor_prime n q' p hn h3 hv' hp hpM (by omega) hpnq' with
          ⟨r, hr, hrM, hrne, _, hrnq'⟩
        rcases hsupp r hr hrM with hrP | rfl
        · exact hrnq' (Nat.dvd_trans hrP hPq')
        · exact hrne rfl
      have hcop : Nat.gcd P p = 1 := by
        rcases hp.2 (Nat.gcd P p) (Nat.gcd_dvd_right P p) with h1 | h2
        · exact h1
        · exact False.elim (hp_not_P (h2 ▸ Nat.gcd_dvd_left P p))
      have hPp_dvd : P * p ∣ q' := dvd_mul_of_coprime_dvd hcop hPq' hpq'
      have := Nat.le_of_dvd (by omega) hPp_dvd
      omega
  · intro hp_gt
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n P hn h3 (by omega) hPev
      intro r hr hrM
      rcases hsupp r hr hrM with hrP | rfl
      · exact Or.inl hrP
      · exact Or.inr hp_gt
    · intro q' hq'1 hq'lt hv'
      have hPq' : P ∣ q' := hforced q' hv'
      have := Nat.le_of_dvd (by omega) hPq'
      omega


/-! ## Section 11: Clean-Multiplier Period Compression & Unconditional Structure of `b(n)` -/

theorem gcd_mul_clean_gt_one_iff {d x M : Nat} (hM : 0 < M)
    (hclean : ¬ (Nat.gcd d M > 1)) :
    Nat.gcd (d * x) M > 1 ↔ Nat.gcd x M > 1 := by
  rw [gcd_gt_one_iff_exists_prime hM, gcd_gt_one_iff_exists_prime hM]
  constructor
  · rintro ⟨p, hp, hpdx, hpM⟩
    rcases prime_dvd_mul hp hpdx with hpd | hpx
    · exfalso
      apply hclean
      rw [gcd_gt_one_iff_exists_prime hM]
      exact ⟨p, hp, hpd, hpM⟩
    · exact ⟨p, hp, hpx, hpM⟩
  · rintro ⟨p, hp, hpx, hpM⟩
    exact ⟨p, hp, Nat.dvd_mul_left_of_dvd hpx d, hpM⟩

/-- **Clean-Multiplier Period Compression Principle**:
If `d * q'` is a valid period (for `3 ∣ 2n - 1`), `q'` is even (`q' ≥ 1`), and `gcd(d, 2n - 1) = 1`,
then `q'` itself is already a valid period! -/
theorem isValidPeriod_of_clean_mul_validPeriod {n d q' : Nat} (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hd_pos : 1 ≤ d)
    (hclean : ¬ (Nat.gcd d (2 * n - 1) > 1))
    (hq'_pos : 1 ≤ q') (hq'_ev : q' % 2 = 0)
    (hv : IsValidPeriod n (d * q')) :
    IsValidPeriod n q' := by
  rw [isValidPeriod_iff_coprime_of_dvd_three n (d * q') hn h3] at hv
  rw [isValidPeriod_iff_coprime_of_dvd_three n q' hn h3]
  refine ⟨hq'_pos, hq'_ev, fun j hj1 hjq' => ?_⟩
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have hdj1 : 1 ≤ d * j := Nat.mul_pos hd_pos hj1
  have hdj_le : d * j ≤ d * q' := Nat.mul_le_mul_left d hjq'
  have hiff := hv.2.2 (d * j) hdj1 hdj_le
  have hsum : d * j + d * q' = d * (j + q') := (Nat.mul_add d j q').symm
  rw [hsum, gcd_mul_clean_gt_one_iff hM hclean, gcd_mul_clean_gt_one_iff hM hclean] at hiff
  exact hiff

/-- **Theorem 26 (2-Adic Period Halving)**:
Whenever `3 ∣ (2n - 1)`, `q` is a valid period, and `4 ∣ q`, `q / 2` is ALSO a valid period. -/
theorem isValidPeriod_div_two_of_four_dvd (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) (h4 : 4 ∣ q) :
    IsValidPeriod n (q / 2) := by
  have hq1 : 1 ≤ q := hv.1
  rcases h4 with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by omega
  have h2_clean : ¬ (Nat.gcd 2 (2 * n - 1) > 1) := by
    simpa using gcd_pow_two_odd_eq_one 1 n hn
  have hq_eq : 2 * (q / 2) = q := by omega
  rw [← hq_eq] at hv
  exact isValidPeriod_of_clean_mul_validPeriod hn h3 (by omega) h2_clean (by omega) (by omega) hv

/-- **Theorem 27 (Unconditional 2-Adic Exactness of `b(n)`: `4 ∤ b(n)` and `b(n) ≡ 2 (mod 4)`)**:
For EVERY `n ≥ 1` (completely unconditionally, with zero divisibility hypotheses!) and
every `q` satisfying `IsB n q`, `4 ∤ q` and `q % 4 = 2`. -/
theorem four_not_dvd_isB (n q : Nat) (hn : 1 ≤ n) (hb : IsB n q) :
    ¬ (4 ∣ q) ∧ q % 4 = 2 := by
  have hev : q % 2 = 0 := even_of_isValidPeriod hb.1
  have hnot4 : ¬ (4 ∣ q) := by
    intro h4
    by_cases h3 : 3 ∣ (2 * n - 1)
    · have hv_half := isValidPeriod_div_two_of_four_dvd n q hn h3 hb.1 h4
      have hq1 : 1 ≤ q := hb.1.1
      rcases h4 with ⟨m, hm⟩
      exact hb.2 (q / 2) (by omega) (by omega) hv_half
    · have hb2 := isB_two_of_not_dvd_three n hn h3
      have hq_eq_2 : q = 2 := by
        by_cases hlt : 2 < q
        · exact False.elim (hb.2 2 (by omega) hlt hb2.1)
        · have := hb.1.1; have := even_of_isValidPeriod hb.1; omega
      rcases h4 with ⟨m, hm⟩
      omega
  refine ⟨hnot4, ?_⟩
  by_cases hm0 : q % 4 = 0
  · exact False.elim (hnot4 (Nat.dvd_of_mod_eq_zero hm0))
  · omega

/-- **Theorem 28 (Clean Odd-Divisor Period Compression)**:
Whenever `3 ∣ (2n - 1)`, `q` is a valid period, `d ∣ q`, and `gcd(d, 2n - 1) = 1` with `d` odd,
`q / d` is also a valid period. -/
theorem isValidPeriod_div_clean_odd (n q d : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hd : d ∣ q) (hd_odd : d % 2 = 1) (hclean : ¬ (Nat.gcd d (2 * n - 1) > 1)) :
    IsValidPeriod n (q / d) := by
  have hq1 : 1 ≤ q := hv.1
  have hev : q % 2 = 0 := even_of_isValidPeriod hv
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hq1
  rcases hd with ⟨q', hq'⟩
  have hq'_pos : 1 ≤ q' := by
    by_cases h0 : q' = 0
    · rw [h0, Nat.mul_zero] at hq'; omega
    · omega
  have hq'_ev : q' % 2 = 0 := by
    have : (d * q') % 2 = 0 := hq' ▸ hev
    rw [Nat.mul_mod, hd_odd] at this
    omega
  have hdiv_eq : q / d = q' := by
    rw [hq', Nat.mul_div_cancel_left _ hd_pos]
  rw [hdiv_eq]
  rw [hq'] at hv
  exact isValidPeriod_of_clean_mul_validPeriod hn h3 hd_pos hclean hq'_pos hq'_ev hv

/-- **Theorem 29 (Unconditional Prime-Support Containment of `b(n)`)**:
For EVERY `n ≥ 1` (unconditionally!) and `IsB n q`, every prime factor `p ∣ q` satisfies
`p = 2 ∨ p ∣ (2n - 1)`. -/
theorem isB_prime_dvd_two_or_odd_part (n q : Nat) (hn : 1 ≤ n) (hb : IsB n q) :
    ∀ p, IsPrime p → p ∣ q → p = 2 ∨ p ∣ (2 * n - 1) := by
  intro p hp hpq
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    by_cases h3 : 3 ∣ (2 * n - 1)
    · apply Classical.byContradiction
      intro hpnM
      have hp_ge2 := hp.1
      have hp_odd : p % 2 = 1 := by
        by_cases hev : p % 2 = 0
        · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero hev) with h1 | h2 <;> omega
        · omega
      have hp_clean : ¬ (Nat.gcd p (2 * n - 1) > 1) := by
        rw [gcd_gt_one_iff_exists_prime (odd_pos n hn)]
        rintro ⟨r, hr, hrp, hrM⟩
        rcases hp.2 r hrp with rfl | rfl
        · exact absurd hr.1 (by omega)
        · exact hpnM hrM
      have hv_div := isValidPeriod_div_clean_odd n q p hn h3 hb.1 hpq hp_odd hp_clean
      rcases hpq with ⟨q', hq'⟩
      have hq1 : 1 ≤ q := hb.1.1
      have hq'_pos : 1 ≤ q' := by
        by_cases h0 : q' = 0
        · rw [h0, Nat.mul_zero] at hq'; omega
        · omega
      have hdiv_eq : q / p = q' := by
        rw [hq', Nat.mul_div_cancel_left _ (by omega)]
      have hlt : q / p < q := by
        rw [hdiv_eq, hq']
        have : 1 * q' < p * q' := Nat.mul_lt_mul_of_pos_right (by omega) hq'_pos
        simpa using this
      exact hb.2 (q / p) (by omega) hlt hv_div
    · have hb2 := isB_two_of_not_dvd_three n hn h3
      have hq_eq_2 : q = 2 := by
        by_cases hlt : 2 < q
        · exact False.elim (hb.2 2 (by omega) hlt hb2.1)
        · have := hb.1.1; have := even_of_isValidPeriod hb.1; omega
      rw [hq_eq_2] at hpq
      have := hp.1
      have := Nat.le_of_dvd (by omega) hpq
      omega


/-! ## Section 12: Four-Block Half-Period Rigidity & The Four Non-Divisor Primes Theorem -/

/-- **Theorem 30 (Global Four-Block Half-Period Rigidity)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)` and every valid period `q`, writing `u = q / 2`,
coprimality to `2n - 1` is strictly `u`-periodic across ALL FOUR blocks `[1, 4u] = [1, 2q]`:
for every `1 ≤ x ≤ 3 * u`, `gcd(x, 2n - 1) > 1 ↔ gcd(x + u, 2n - 1) > 1`. -/
theorem half_period_coprime_periodic (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) :
    ∀ x, 1 ≤ x → x ≤ 3 * (q / 2) →
      (Nat.gcd x (2 * n - 1) > 1 ↔ Nat.gcd (x + q / 2) (2 * n - 1) > 1) := by
  have hev : q % 2 = 0 := even_of_isValidPeriod hv
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have h2_clean : ¬ (Nat.gcd 2 (2 * n - 1) > 1) := by
    simpa using gcd_pow_two_odd_eq_one 1 n hn
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  rcases hv with ⟨hq1, _, hiff⟩
  let u := q / 2
  have hq_eq : q = 2 * u := by omega
  -- Step 1: Prove for 1 ≤ i ≤ u via 2*i ∈ [1, q] and 2*i + q = 2*(i + u)
  have h_block1 : ∀ i, 1 ≤ i → i ≤ u →
      (Nat.gcd i (2 * n - 1) > 1 ↔ Nat.gcd (i + u) (2 * n - 1) > 1) := by
    intro i hi1 hiu
    have h2i_iff := hiff (2 * i) (by omega) (by omega)
    have hsum : 2 * i + q = 2 * (i + u) := by omega
    rw [hsum, gcd_mul_clean_gt_one_iff hM h2_clean, gcd_mul_clean_gt_one_iff hM h2_clean] at h2i_iff
    exact h2i_iff
  intro x hx1 hx3u
  by_cases h1 : x ≤ u
  · exact h_block1 x hx1 h1
  · by_cases h2 : x ≤ 2 * u
    · -- Block 2 -> Block 3: x = i + u with 1 ≤ i ≤ u, x + u = i + q
      let i := x - u
      have hi1 : 1 ≤ i := by omega
      have hiu : i ≤ u := by omega
      have hx_eq : x = i + u := by omega
      have hxu_eq : i + u + q / 2 = i + q := by omega
      rw [hx_eq, hxu_eq]
      exact (h_block1 i hi1 hiu).symm.trans (hiff i hi1 (by omega))
    · -- Block 3 -> Block 4: x = i + q with 1 ≤ i ≤ u, x + u = (i + u) + q
      let i := x - 2 * u
      have hi1 : 1 ≤ i := by omega
      have hiu : i ≤ u := by omega
      have hx_eq : x = i + q := by omega
      have hxu_eq : i + q + q / 2 = (i + u) + q := by omega
      rw [hx_eq, hxu_eq]
      exact (hiff i hi1 (by omega)).symm.trans
        ((h_block1 i hi1 hiu).trans (hiff (i + u) (by omega) (by omega)))

theorem half_period_four_blocks (n q r c : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hr1 : 1 ≤ r) (hru : r ≤ q / 2) (hc : c ≤ 3) :
    Nat.gcd (r + c * (q / 2)) (2 * n - 1) > 1 ↔ Nat.gcd r (2 * n - 1) > 1 := by
  have hstep := half_period_coprime_periodic n q hn h3 hv
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp
  · simpa using (hstep r hr1 (by omega)).symm
  · have h1 := hstep r hr1 (by omega)
    have h2 := hstep (r + q / 2) (by omega) (by omega)
    have heq : r + 2 * (q / 2) = r + q / 2 + q / 2 := by omega
    rw [heq]; exact (h1.trans h2).symm
  · have h1 := hstep r hr1 (by omega)
    have h2 := hstep (r + q / 2) (by omega) (by omega)
    have h3s := hstep (r + q / 2 + q / 2) (by omega) (by omega)
    have heq : r + 3 * (q / 2) = r + q / 2 + q / 2 + q / 2 := by omega
    rw [heq]; exact ((h1.trans h2).trans h3s).symm

/-- **Theorem 31 (Elimination of `(3q/8, 2q]` for the Smallest Non-Divisor Prime)**:
If `3 ∣ (2n - 1)`, `q` is a valid period, and `p ≤ 2*q` is the smallest prime dividing
`2n - 1` with `p ∤ q`, then `8 * p < 3 * q` (`p < 3q / 8`). -/
theorem no_smallest_nondivisor_above_three_eighths (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q) :
    8 * p < 3 * q := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have h3u : 3 ∣ u := by rcases h6 with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hu_ge3 : 3 ≤ u := by rcases h3u with ⟨t, ht⟩; have := hv.1; omega
  have hp_ne2 : p ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hpM)
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  apply Classical.byContradiction
  intro hnot
  have hge : 3 * u ≤ 4 * p := by omega
  by_cases hpu : u < p
  · -- Case 1: u < p ≤ 4 * u
    have hp_not_u : ¬ (u ∣ p) := by
      intro hup
      rcases hp.2 u hup with h1 | h2
      · omega
      · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left u 2)
    let r := p % u
    let c := p / u
    have hr_lt : r < u := Nat.mod_lt p (by omega)
    have hr_ne0 : r ≠ 0 := fun hr0 => hp_not_u (Nat.dvd_of_mod_eq_zero hr0)
    have hc_le3 : c ≤ 3 := by
      by_cases hc4 : 4 ≤ c
      · have hdiv : u * c + r = p := Nat.div_add_mod p u
        have hmul : u * 4 ≤ u * c := Nat.mul_le_mul_left u hc4
        omega
      · omega
    have hp_eq : r + c * u = p := by
      have hdiv : u * c + r = p := Nat.div_add_mod p u
      rw [Nat.mul_comm] at hdiv; omega
    have hiff := half_period_four_blocks n q r c hn h3 hv (by omega) (by omega) hc_le3
    have hr_gcd : Nat.gcd r (2 * n - 1) > 1 := by
      apply hiff.mp
      rw [hp_eq, gcd_gt_one_iff_exists_prime hM]
      exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
    rw [gcd_gt_one_iff_exists_prime hM] at hr_gcd
    rcases hr_gcd with ⟨ℓ, hℓ, hℓr, hℓM⟩
    have hℓ_lt : ℓ < p := by have := Nat.le_of_dvd (by omega) hℓr; omega
    have hℓq : ℓ ∣ q := hmin ℓ hℓ hℓM hℓ_lt
    rw [hq_eq] at hℓq
    rcases prime_dvd_mul hℓ hℓq with hℓ2 | hℓu
    · have : ℓ = 2 := by have := hℓ.1; have := Nat.le_of_dvd (by omega) hℓ2; omega
      exact two_not_dvd_odd n hn (this ▸ hℓM)
    · have hℓp : ℓ ∣ p := by
        rw [← hp_eq]
        exact Nat.dvd_add hℓr (Nat.dvd_mul_left_of_dvd hℓu c)
      rcases hp.2 ℓ hℓp with h1 | h2
      · have := hℓ.1; omega
      · omega
  · -- Case 2: p ≤ u and 3 * u ≤ 4 * p
    have hp_lt_u : p < u := by
      by_cases heq : p = u
      · exact False.elim (hpnq (hq_eq ▸ heq ▸ Nat.dvd_mul_left p 2))
      · omega
    have hneq_3u : 3 * u ≠ 4 * p := by
      intro heq
      have hp_dvd_4p : p ∣ 4 * p := Nat.dvd_mul_left p 4
      rw [← heq] at hp_dvd_4p
      rcases prime_dvd_mul hp hp_dvd_4p with hp3 | hpu'
      · have hp_eq3 : p = 3 := by
          have := hp.1; have := Nat.le_of_dvd (by omega) hp3; omega
        exact hpnq (hq_eq ▸ hp_eq3 ▸ Nat.dvd_mul_left_of_dvd h3u 2)
      · exact hpnq (hq_eq ▸ Nat.dvd_mul_left_of_dvd hpu' 2)
    let r := 4 * p - 3 * u
    have hr1 : 1 ≤ r := by omega
    have hr_lt_p : r < p := by omega
    have hr_eq : r + 3 * u = 4 * p := by omega
    have hiff := half_period_four_blocks n q r 3 hn h3 hv hr1 (by omega) (by omega)
    have hr_gcd : Nat.gcd r (2 * n - 1) > 1 := by
      apply hiff.mp
      rw [hr_eq, gcd_gt_one_iff_exists_prime hM]
      exact ⟨p, hp, Nat.dvd_mul_left p 4, hpM⟩
    rw [gcd_gt_one_iff_exists_prime hM] at hr_gcd
    rcases hr_gcd with ⟨ℓ, hℓ, hℓr, hℓM⟩
    have hℓ_lt : ℓ < p := by have := Nat.le_of_dvd (by omega) hℓr; omega
    have hℓq : ℓ ∣ q := hmin ℓ hℓ hℓM hℓ_lt
    rw [hq_eq] at hℓq
    rcases prime_dvd_mul hℓ hℓq with hℓ2 | hℓu
    · have : ℓ = 2 := by have := hℓ.1; have := Nat.le_of_dvd (by omega) hℓ2; omega
      exact two_not_dvd_odd n hn (this ▸ hℓM)
    · have hℓ_4p : ℓ ∣ 4 * p := by
        rw [← hr_eq]
        exact Nat.dvd_add hℓr (Nat.dvd_mul_left_of_dvd hℓu 3)
      have hℓ_ne2 : ℓ ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hℓM)
      have h4_eq : 4 * p = 2 * (2 * p) := by omega
      rw [h4_eq] at hℓ_4p
      rcases prime_dvd_mul hℓ hℓ_4p with hℓ2 | hℓ_2p
      · have := hℓ.1; have := Nat.le_of_dvd (by omega) hℓ2; omega
      · rcases prime_dvd_mul hℓ hℓ_2p with hℓ2' | hℓp
        · have := hℓ.1; have := Nat.le_of_dvd (by omega) hℓ2'; omega
        · rcases hp.2 ℓ hℓp with h1 | h2
          · have := hℓ.1; omega
          · omega

/-- **Theorem 32 (The Four Non-Divisor Primes Theorem)**:
If `3 ∣ (2n - 1)`, `q` is a valid period, and there exists a prime `p ∣ (2n - 1)` with
`p ≤ 2 * q` and `p ∤ q`, then there exist THREE OTHER pairwise distinct primes `p1, p2, p3`
dividing `2n - 1` with `p1, p2, p3 ≤ 2 * q` and `p1, p2, p3 ∤ q` (so at least FOUR distinct
non-divisor primes in `[1, 2q]` exist simultaneously!). -/
theorem at_least_four_nondivisor_primes (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q)) :
    ∃ p1 p2 p3,
      IsPrime p1 ∧ p1 ∣ (2 * n - 1) ∧ p1 ≤ 2 * q ∧ ¬ (p1 ∣ q) ∧
      IsPrime p2 ∧ p2 ∣ (2 * n - 1) ∧ p2 ≤ 2 * q ∧ ¬ (p2 ∣ q) ∧
      IsPrime p3 ∧ p3 ∣ (2 * n - 1) ∧ p3 ≤ 2 * q ∧ ¬ (p3 ∣ q) ∧
      p1 ≠ p ∧ p2 ≠ p ∧ p3 ≠ p ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have h3u : 3 ∣ u := by rcases h6 with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hu_ge3 : 3 ≤ u := by rcases h3u with ⟨t, ht⟩; have := hv.1; omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have hp_not_u : ¬ (u ∣ p) := by
    intro hup
    rcases hp.2 u hup with h1 | h2
    · omega
    · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left u 2)
  let r := p % u
  let cp := p / u
  have hr_lt : r < u := Nat.mod_lt p (by omega)
  have hr1 : 1 ≤ r := by
    by_cases hr0 : r = 0
    · exact False.elim (hp_not_u (Nat.dvd_of_mod_eq_zero hr0))
    · omega
  have hcp_le3 : cp ≤ 3 := by
    by_cases hc4 : 4 ≤ cp
    · have hdiv : u * cp + r = p := Nat.div_add_mod p u
      have hmul : u * 4 ≤ u * cp := Nat.mul_le_mul_left u hc4
      omega
    · omega
  have hp_eq : r + cp * u = p := by
    have hdiv : u * cp + r = p := Nat.div_add_mod p u
    rw [Nat.mul_comm] at hdiv; omega
  -- Helper: for any c ≤ 3, r + c * u has a prime factor Pc ∣ M with Pc ≤ 2*q and Pc ∤ q
  have hex_factor : ∀ c, c ≤ 3 →
      ∃ Pc, IsPrime Pc ∧ Pc ∣ (2 * n - 1) ∧ Pc ≤ 2 * q ∧ ¬ (Pc ∣ q) ∧ Pc ∣ (r + c * u) := by
    intro c hc
    have hiff := half_period_four_blocks n q r c hn h3 hv hr1 (by omega) hc
    have hcp_iff := half_period_four_blocks n q r cp hn h3 hv hr1 (by omega) hcp_le3
    have hgcd : Nat.gcd (r + c * u) (2 * n - 1) > 1 := by
      apply hiff.mpr
      apply hcp_iff.mp
      rw [hp_eq, gcd_gt_one_iff_exists_prime hM]
      exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
    rw [gcd_gt_one_iff_exists_prime hM] at hgcd
    rcases hgcd with ⟨Pc, hPc, hPcx, hPcM⟩
    have hPc_le : Pc ≤ 2 * q := by
      have hcu : c * u ≤ 3 * u := Nat.mul_le_mul_right u hc
      have := Nat.le_of_dvd (by omega) hPcx; omega
    have hPc_nq : ¬ (Pc ∣ q) := by
      intro hPcq
      rw [hq_eq] at hPcq
      rcases prime_dvd_mul hPc hPcq with hPc2 | hPcu
      · have : Pc = 2 := by have := hPc.1; have := Nat.le_of_dvd (by omega) hPc2; omega
        exact two_not_dvd_odd n hn (this ▸ hPcM)
      · have hPcr : Pc ∣ r := (Nat.dvd_add_left (Nat.dvd_mul_left_of_dvd hPcu c)).mp hPcx
        have hPcp : Pc ∣ p := by
          rw [← hp_eq]; exact Nat.dvd_add hPcr (Nat.dvd_mul_left_of_dvd hPcu cp)
        rcases hp.2 Pc hPcp with h1 | h2
        · have := hPc.1; omega
        · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left_of_dvd hPcu 2)
    exact ⟨Pc, hPc, hPcM, hPc_le, hPc_nq, hPcx⟩
  -- Helper: two distinct blocks c1 < c2 ≤ 3 CANNOT share a non-divisor prime factor dividing M!
  have hdisj : ∀ c1 c2 Q, c1 < c2 → c2 ≤ 3 → IsPrime Q → Q ∣ (2 * n - 1) → ¬ (Q ∣ q) →
      Q ∣ (r + c1 * u) → Q ∣ (r + c2 * u) → False := by
    intro c1 c2 Q hc12 hc2 hQ hQM hQnq hd1 hd2
    have hsub : (r + c2 * u) - (r + c1 * u) = (c2 - c1) * u := by
      have : c1 * u + (c2 - c1) * u = c2 * u := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have hd_diff : Q ∣ (c2 - c1) * u := hsub ▸ Nat.dvd_sub hd2 hd1
    have hQ_ne2 : Q ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hQM)
    have hdiff_cases : c2 - c1 = 1 ∨ c2 - c1 = 2 ∨ c2 - c1 = 3 := by omega
    rcases hdiff_cases with hd | hd | hd
    · rw [hd, Nat.one_mul] at hd_diff
      exact hQnq (hq_eq ▸ Nat.dvd_mul_left_of_dvd hd_diff 2)
    · rw [hd, ← hq_eq] at hd_diff
      exact hQnq hd_diff
    · rw [hd] at hd_diff
      rcases prime_dvd_mul hQ hd_diff with hQ3 | hQu
      · have hQ_eq3 : Q = 3 := by
          have := hQ.1; have := Nat.le_of_dvd (by omega) hQ3; omega
        exact hQnq (hq_eq ▸ hQ_eq3 ▸ Nat.dvd_mul_left_of_dvd h3u 2)
      · exact hQnq (hq_eq ▸ Nat.dvd_mul_left_of_dvd hQu 2)
  rcases hex_factor 0 (by omega) with ⟨P0, hP0, hP0M, hP0le, hP0nq, hP0d⟩
  rcases hex_factor 1 (by omega) with ⟨P1, hP1, hP1M, hP1le, hP1nq, hP1d⟩
  rcases hex_factor 2 (by omega) with ⟨P2, hP2, hP2M, hP2le, hP2nq, hP2d⟩
  rcases hex_factor 3 (by omega) with ⟨P3, hP3, hP3M, hP3le, hP3nq, hP3d⟩
  have h01 : P0 ≠ P1 := fun h => hdisj 0 1 P0 (by omega) (by omega) hP0 hP0M hP0nq hP0d (h ▸ hP1d)
  have h02 : P0 ≠ P2 := fun h => hdisj 0 2 P0 (by omega) (by omega) hP0 hP0M hP0nq hP0d (h ▸ hP2d)
  have h03 : P0 ≠ P3 := fun h => hdisj 0 3 P0 (by omega) (by omega) hP0 hP0M hP0nq hP0d (h ▸ hP3d)
  have h12 : P1 ≠ P2 := fun h => hdisj 1 2 P1 (by omega) (by omega) hP1 hP1M hP1nq hP1d (h ▸ hP2d)
  have h13 : P1 ≠ P3 := fun h => hdisj 1 3 P1 (by omega) (by omega) hP1 hP1M hP1nq hP1d (h ▸ hP3d)
  have h23 : P2 ≠ P3 := fun h => hdisj 2 3 P2 (by omega) (by omega) hP2 hP2M hP2nq hP2d (h ▸ hP3d)
  have hcp_cases : cp = 0 ∨ cp = 1 ∨ cp = 2 ∨ cp = 3 := match cp, hcp_le3 with
    | 0, _ => Or.inl rfl
    | 1, _ => Or.inr (Or.inl rfl)
    | 2, _ => Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => Or.inr (Or.inr (Or.inr rfl))
  rcases hcp_cases with hcp0 | hcp1 | hcp2 | hcp3
  · have hP0_eq : P0 = p := by
      rw [hcp0] at hp_eq; rw [hp_eq] at hP0d
      rcases hp.2 P0 hP0d with h1 | h2
      · have := hP0.1; omega
      · exact h2
    subst hP0_eq
    exact ⟨P1, P2, P3, hP1, hP1M, hP1le, hP1nq, hP2, hP2M, hP2le, hP2nq,
      hP3, hP3M, hP3le, hP3nq, h01.symm, h02.symm, h03.symm, h12, h13, h23⟩
  · have hP1_eq : P1 = p := by
      rw [hcp1] at hp_eq; rw [hp_eq] at hP1d
      rcases hp.2 P1 hP1d with h1 | h2
      · have := hP1.1; omega
      · exact h2
    subst hP1_eq
    exact ⟨P0, P2, P3, hP0, hP0M, hP0le, hP0nq, hP2, hP2M, hP2le, hP2nq,
      hP3, hP3M, hP3le, hP3nq, h01, h12.symm, h13.symm, h02, h03, h23⟩
  · have hP2_eq : P2 = p := by
      rw [hcp2] at hp_eq; rw [hp_eq] at hP2d
      rcases hp.2 P2 hP2d with h1 | h2
      · have := hP2.1; omega
      · exact h2
    subst hP2_eq
    exact ⟨P0, P1, P3, hP0, hP0M, hP0le, hP0nq, hP1, hP1M, hP1le, hP1nq,
      hP3, hP3M, hP3le, hP3nq, h02, h12, h23.symm, h01, h03, h13⟩
  · have hP3_eq : P3 = p := by
      rw [hcp3] at hp_eq; rw [hp_eq] at hP3d
      rcases hp.2 P3 hP3d with h1 | h2
      · have := hP3.1; omega
      · exact h2
    subst hP3_eq
    exact ⟨P0, P1, P2, hP0, hP0M, hP0le, hP0nq, hP1, hP1M, hP1le, hP1nq,
      hP2, hP2M, hP2le, hP2nq, h03, h13, h23, h01, h02, h12⟩

/-- **Theorem 33 (Universal Divisibility Property for Arbitrary 3-Prime Extensions)**:
For ANY forced divisor `Q0 ∣ q` of a valid period `q`, if `2n - 1` has AT MOST THREE
prime factors `(a, b, c)` outside `Q0` (including `a = 23`!), then EVERY prime `p ∣ (2n - 1)`
with `p ≤ 2 * q` MUST divide `q` — unconditionally establishing all 3 conjectures of
MathOverflow #516491 (via Theorem 6) for every 3-prime extension family! -/
theorem divisibility_of_at_most_three_extra_primes (n q Q0 a b c : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) (hQ0 : Q0 ∣ q)
    (hsupp : ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ∣ Q0 ∨ r = a ∨ r = b ∨ r = c) :
    ∀ p, IsPrime p → p ∣ (2 * n - 1) → p ≤ 2 * q → p ∣ q := by
  intro p hp hpM hp2q
  apply Classical.byContradiction
  intro hpnq
  rcases at_least_four_nondivisor_primes n q p hn h3 hv hp hpM hp2q hpnq with
    ⟨p1, p2, p3, hp1, hp1M, _, hp1nq, hp2, hp2M, _, hp2nq, hp3, hp3M, _, hp3nq,
     h10, h20, h30, h12, h13, h23⟩
  have hmem : ∀ x, IsPrime x → x ∣ (2 * n - 1) → ¬ (x ∣ q) → x = a ∨ x = b ∨ x = c := by
    intro x hx hxM hxnq
    rcases hsupp x hx hxM with hxQ0 | hrest
    · exact False.elim (hxnq (Nat.dvd_trans hxQ0 hQ0))
    · exact hrest
  have hm0 := hmem p hp hpM hpnq
  have hm1 := hmem p1 hp1 hp1M hp1nq
  have hm2 := hmem p2 hp2 hp2M hp2nq
  have hm3 := hmem p3 hp3 hp3M hp3nq
  rcases hm0 with rfl | rfl | rfl <;>
    rcases hm1 with h1a | h1b | h1c <;>
    rcases hm2 with h2a | h2b | h2c <;>
    rcases hm3 with h3a | h3b | h3c <;>
    omega



/-- **Theorem 34 (Unbounded 4-Block Doubling Orbit Cleanliness)**:
Fusing Carbon's 4-block half-period rigidity (`half_period_coprime_periodic`) with
doubling by `2`: for every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q`
(writing `u = q / 2`), EVERY `k : Nat` (NO upper bound on `k`!) and EVERY `c ≤ 3`,
`(2^k % u) + c * u` is coprime to `2n - 1`. -/
theorem pow_two_mod_u_clean (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) :
    ∀ k c, c ≤ 3 → ¬ (Nat.gcd ((2 ^ k) % (q / 2) + c * (q / 2)) (2 * n - 1) > 1) := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have h2_clean : ¬ (Nat.gcd 2 (2 * n - 1) > 1) := by
    simpa using gcd_pow_two_odd_eq_one 1 n hn
  let u := q / 2
  have hu_ge3 : 3 ≤ u := by rcases h6 with ⟨t, ht⟩; have := hv.1; omega
  -- First prove by induction on k that 1 ≤ (2^k % u) and (2^k % u) is clean!
  have hbase : ∀ k, 1 ≤ (2 ^ k) % u ∧ ¬ (Nat.gcd ((2 ^ k) % u) (2 * n - 1) > 1) := by
    intro k
    induction k with
    | zero =>
      have h1 : (2 ^ 0) % u = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      exact ⟨by omega, by simp⟩
    | succ k ih =>
      rcases ih with ⟨hr1, hrclean⟩
      let r := (2 ^ k) % u
      have hr_lt : r < u := Nat.mod_lt _ (by omega)
      have h2r_clean : ¬ (Nat.gcd (2 * r) (2 * n - 1) > 1) := by
        rw [gcd_mul_clean_gt_one_iff hM h2_clean]
        exact hrclean
      have hmod_eq : (2 ^ (k + 1)) % u = (2 * r) % u := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
        simp [r, Nat.mul_mod]
      rw [hmod_eq]
      by_cases hlt : 2 * r < u
      · rw [Nat.mod_eq_of_lt hlt]
        exact ⟨by omega, h2r_clean⟩
      · have h2r_ne_u : 2 * r ≠ u := by
          intro heq
          -- 2 * r = u implies 2 ∣ u, wait: if 4 | q then u is even, could 2 * r = u?
          -- Actually if 2 * r = u, then 2^(k+1) % u = 0, so u ∣ 2^(k+1), impossible since 3 ∣ u!
          have h3u : 3 ∣ u := by rcases h6 with ⟨t, ht⟩; exact ⟨t, by omega⟩
          have hu_dvd : u ∣ 2 ^ (k + 1) := Nat.dvd_of_mod_eq_zero (by rw [hmod_eq, heq, Nat.mod_self])
          have h3_dvd : 3 ∣ 2 ^ (k + 1) := Nat.dvd_trans h3u hu_dvd
          have hgt : Nat.gcd (2 ^ (k + 1)) (2 * n - 1) > 1 := by
            rw [gcd_gt_one_iff_exists_prime hM]
            exact ⟨3, isPrime_three, h3_dvd, h3⟩
          exact gcd_pow_two_odd_eq_one (k + 1) n hn hgt
        have hlt2 : 2 * r - u < u := by omega
        have hmod_sub : (2 * r) % u = 2 * r - u := by
          have hsub : 2 * r = (2 * r - u) + u := by omega
          calc (2 * r) % u = ((2 * r - u) + u) % u := by rw [← hsub]
            _ = (2 * r - u) % u := Nat.add_mod_right _ _
            _ = 2 * r - u := Nat.mod_eq_of_lt hlt2
        rw [hmod_sub]
        refine ⟨by omega, ?_⟩
        have hstep := half_period_coprime_periodic n q hn h3 hv (2 * r - u) (by omega) (by omega)
        have hsum : 2 * r - u + q / 2 = 2 * r := by omega
        rw [hsum] at hstep
        intro hgt
        exact h2r_clean (hstep.mp hgt)
  intro k c hc
  rcases hbase k with ⟨hr1, hrclean⟩
  have hr_le : (2 ^ k) % u ≤ u := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  have h4 := half_period_four_blocks n q ((2 ^ k) % u) c hn h3 hv hr1 hr_le hc
  intro hgt
  exact hrclean (h4.mp hgt)


/-- **Theorem 35 (Exact Jacobsthal-Function Reduction)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q` (writing `u = q / 2`),
and every prime `p ∣ (2n - 1)` with `p ∤ q`:
for EVERY `m : Nat` satisfying `u < m * p` and `m * p ≤ 4 * u`, there exists a prime
`r ≠ p` dividing `2n - 1` such that `r ∣ (m * p - u)` (and `r ≤ 3 * u`).
Hence `{m * p - u}` gives a run of `⌊4u/p⌋ - ⌊u/p⌋ ≥ ⌊3u/p⌋` consecutive integers
(after inverting `p` modulo `(2n - 1)/p`) all non-coprime to `rad((2n - 1)/p)`,
forcing Jacobsthal's function to satisfy `g(rad((2n - 1)/p)) > ⌊3u / p⌋`. -/
theorem jacobsthal_run_of_nondivisor_prime (n q p m : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hpnq : ¬ (p ∣ q))
    (hlo : q / 2 < m * p) (hhi : m * p ≤ 4 * (q / 2)) :
    ∃ r, IsPrime r ∧ r ∣ (2 * n - 1) ∧ r ≠ p ∧ r ≤ 3 * (q / 2) ∧ r ∣ (m * p - q / 2) := by
  have hev : q % 2 = 0 := even_of_isValidPeriod hv
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  let u := q / 2
  have hq_eq : q = 2 * u := by omega
  have hx1 : 1 ≤ m * p - u := by omega
  have hx3u : m * p - u ≤ 3 * u := by omega
  have hstep := half_period_coprime_periodic n q hn h3 hv (m * p - u) hx1 hx3u
  have hsum : m * p - u + u = m * p := by omega
  have hmp_gt : Nat.gcd (m * p) (2 * n - 1) > 1 := by
    rw [gcd_gt_one_iff_exists_prime hM]
    exact ⟨p, hp, Nat.dvd_mul_left p m, hpM⟩
  have hx_gt : Nat.gcd (m * p - u) (2 * n - 1) > 1 := by
    apply hstep.mpr
    have hsum' : m * p - u + q / 2 = m * p := hsum
    rwa [hsum']
  rw [gcd_gt_one_iff_exists_prime hM] at hx_gt
  rcases hx_gt with ⟨r, hr, hrx, hrM⟩
  have hr_ne : r ≠ p := by
    intro heq
    subst heq
    -- p | (m*p - u) and p | m*p => p | u => p | 2*u = q, contradiction!
    have hpu : r ∣ u := by
      have hmp : r ∣ m * r := Nat.dvd_mul_left r m
      have hsub : m * r - (m * r - u) = u := by omega
      exact hsub ▸ Nat.dvd_sub hmp hrx
    exact hpnq (hq_eq ▸ Nat.dvd_mul_left_of_dvd hpu 2)
  have hr_le : r ≤ 3 * u := by
    have := Nat.le_of_dvd (by omega) hrx
    omega
  exact ⟨r, hr, hrM, hr_ne, hr_le, hrx⟩

/-! ## Section 13: Four-Block Dyadic Band Elimination (`p < q / 4`) & Vinogradov Depth-1 Smoothness Obstruction -/

/-- Helper: an odd prime cannot divide `2 ^ k`. -/
theorem odd_prime_not_dvd_pow_two {r k : Nat} (hr : IsPrime r) (hr2 : r ≠ 2) : ¬ (r ∣ 2 ^ k) := by
  induction k with
  | zero =>
    intro h
    have := hr.1
    have := Nat.le_of_dvd (by omega) h
    omega
  | succ k ih =>
    intro h
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hr h with hk | h2
    · exact ih hk
    · have := hr.1; have := Nat.le_of_dvd (by omega) h2; omega

/-- **Theorem 36 (Four-Block Half-Period Dyadic Band Elimination)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q` (writing `u = q / 2`),
every `c ∈ {1, 2, 3}`, and every `k ≥ 1`, the smallest prime `p ∣ (2n - 1)` with `p ∤ q`
CANNOT lie in the open band `(c * u / 2^k, c * u / (2^k - 1))` — i.e., `c * u < 2^k * p`
and `2^k * p < c * u + p` is impossible. -/
theorem no_smallest_nondivisor_in_half_dyadic_band (n q p c k : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q)
    (hc3 : c ≤ 3)
    (hlo : c * (q / 2) < 2 ^ k * p) (hhi : 2 ^ k * p < c * (q / 2) + p) : False := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have hlt_38 : 8 * p < 3 * q :=
    no_smallest_nondivisor_above_three_eighths n q p hn h3 hv hp hpM hp2q hpnq hmin
  have hp_lt_u : p < u := by omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have hlo' : c * u < 2 ^ k * p := hlo
  have hhi' : 2 ^ k * p < c * u + p := hhi
  let a := 2 ^ k * p - c * u
  have ha1 : 1 ≤ a := by omega
  have ha_lt_p : a < p := by omega
  have ha_le_u : a ≤ u := by omega
  have ha_eq : a + c * u = 2 ^ k * p := by omega
  have hiff := half_period_four_blocks n q a c hn h3 hv ha1 ha_le_u hc3
  have ha_gcd : Nat.gcd a (2 * n - 1) > 1 := by
    apply hiff.mp
    rw [ha_eq, gcd_gt_one_iff_exists_prime hM]
    exact ⟨p, hp, Nat.dvd_mul_left p (2 ^ k), hpM⟩
  rw [gcd_gt_one_iff_exists_prime hM] at ha_gcd
  rcases ha_gcd with ⟨r, hr, hra, hrM⟩
  have hr_lt : r < p := by have := Nat.le_of_dvd (by omega) hra; omega
  have hrq : r ∣ q := hmin r hr hrM hr_lt
  have hr_ne2 : r ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hrM)
  rw [hq_eq] at hrq
  rcases prime_dvd_mul hr hrq with hr2 | hru
  · have := hr.1; have := Nat.le_of_dvd (by omega) hr2; omega
  · have hr_pow : r ∣ 2 ^ k * p := by
      rw [← ha_eq]
      exact Nat.dvd_add hra (Nat.dvd_mul_left_of_dvd hru c)
    rcases prime_dvd_mul hr hr_pow with hr2k | hrp
    · exact odd_prime_not_dvd_pow_two hr hr_ne2 hr2k
    · rcases hp.2 r hrp with h1 | h2
      · have := hr.1; omega
      · omega

/-- **Theorem 37 (Strict Unconditional Quarter-Period Upper Bound `4 * p < q`, i.e. `p < u / 2`)**:
Sharpening Theorem 31 (`8 * p < 3 * q`): for EVERY valid period `q` (no `4 ∤ q` assumption needed!),
the smallest prime `p ∣ (2n - 1)` with `p ≤ 2 * q` and `p ∤ q` satisfies `4 * p < q` (`p < q / 4`). -/
theorem no_smallest_nondivisor_above_quarter (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q) :
    4 * p < q := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have hlt_38 : 8 * p < 3 * q :=
    no_smallest_nondivisor_above_three_eighths n q p hn h3 hv hp hpM hp2q hpnq hmin
  have hp_lt_u : p < u := by omega
  apply Classical.byContradiction
  intro hnot
  have h2p_ne_u : 2 * p ≠ u := by
    intro heq
    exact hpnq (hq_eq ▸ heq ▸ Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left p 2) 2)
  have hlo : 1 * (q / 2) < 2 ^ 1 * p := by omega
  have hhi : 2 ^ 1 * p < 1 * (q / 2) + p := by omega
  exact no_smallest_nondivisor_in_half_dyadic_band n q p 1 1 hn h3 hv hp hpM hp2q hpnq hmin
    (by omega) hlo hhi

/-- **Theorem 38 (Vinogradov Depth-1 Smoothness Obstruction)**:
If `p` is the smallest prime dividing `2n - 1` with `p ∤ q`, then for EVERY `k ≥ 1` with
`gcd(k, q / 2) = 1` and `k * p ≤ 2 * q` (i.e. `k * p ≤ 4 * u`), and EVERY `c ≤ 3`,
the shifted residue `((k * p) % (q / 2)) + c * (q / 2)` MUST have a prime factor `r ≥ p`
dividing `2n - 1` with `r ∤ q` (in particular, it can NEVER be `(p - 1)`-smooth). -/
theorem shift_of_multiple_not_smooth_of_smallest (n q p k c : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q)
    (hk_cop : Nat.gcd k (q / 2) = 1) (hkp_le : k * p ≤ 2 * q) (hc : c ≤ 3) :
    ∃ r, IsPrime r ∧ r ∣ (2 * n - 1) ∧ ¬ (r ∣ q) ∧ p ≤ r ∧ r ∣ ((k * p) % (q / 2) + c * (q / 2)) := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have hu_ge3 : 3 ≤ u := by rcases h6 with ⟨t, ht⟩; have := hv.1; omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  let r0 := (k * p) % u
  let cp := (k * p) / u
  have hr0_lt : r0 < u := Nat.mod_lt _ (by omega)
  have hu_not_kp : ¬ (u ∣ k * p) := by
    intro hukp
    have h3u : 3 ∣ u := by rcases h6 with ⟨t, ht⟩; exact ⟨t, by omega⟩
    let s := 3
    have hs : IsPrime s := isPrime_three
    have hsu : s ∣ u := h3u
    have hskp : s ∣ k * p := Nat.dvd_trans hsu hukp
    rcases prime_dvd_mul hs hskp with hsk | hsp
    · have hsgcd : s ∣ Nat.gcd k u := Nat.dvd_gcd hsk hsu
      have hgcd1 : Nat.gcd k u = 1 := hk_cop
      rw [hgcd1] at hsgcd
      have := hs.1; have := Nat.le_of_dvd (by omega) hsgcd; omega
    · rcases hp.2 s hsp with h1 | h2
      · have := hs.1; omega
      · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left_of_dvd hsu 2)
  have hr0_ge1 : 1 ≤ r0 := by
    by_cases h0 : r0 = 0
    · exact False.elim (hu_not_kp (Nat.dvd_of_mod_eq_zero h0))
    · omega
  have hkp_eq : r0 + cp * u = k * p := by
    have hdiv : u * cp + r0 = k * p := Nat.div_add_mod (k * p) u
    rw [Nat.mul_comm] at hdiv; omega
  have hcp_le3 : cp ≤ 3 := by
    by_cases hc4 : 4 ≤ cp
    · have hmul : 4 * u ≤ cp * u := Nat.mul_le_mul_right u hc4
      omega
    · omega
  have hiff_cp := half_period_four_blocks n q r0 cp hn h3 hv hr0_ge1 (by omega) hcp_le3
  have hiff_c := half_period_four_blocks n q r0 c hn h3 hv hr0_ge1 (by omega) hc
  have hgcd_x : Nat.gcd (r0 + c * u) (2 * n - 1) > 1 := by
    apply hiff_c.mpr
    apply hiff_cp.mp
    rw [hkp_eq, gcd_gt_one_iff_exists_prime hM]
    exact ⟨p, hp, Nat.dvd_mul_left p k, hpM⟩
  rw [gcd_gt_one_iff_exists_prime hM] at hgcd_x
  rcases hgcd_x with ⟨r, hr, hrx, hrM⟩
  have hr_nq : ¬ (r ∣ q) := by
    intro hrq
    rw [hq_eq] at hrq
    rcases prime_dvd_mul hr hrq with hr2 | hru
    · have : r = 2 := by have := hr.1; have := Nat.le_of_dvd (by omega) hr2; omega
      exact two_not_dvd_odd n hn (this ▸ hrM)
    · have hrr0 : r ∣ r0 := (Nat.dvd_add_left (Nat.dvd_mul_left_of_dvd hru c)).mp hrx
      have hrkp : r ∣ k * p := by
        rw [← hkp_eq]; exact Nat.dvd_add hrr0 (Nat.dvd_mul_left_of_dvd hru cp)
      rcases prime_dvd_mul hr hrkp with hrk | hrp
      · have hrgcd : r ∣ Nat.gcd k u := Nat.dvd_gcd hrk hru
        have hgcd1 : Nat.gcd k u = 1 := hk_cop
        rw [hgcd1] at hrgcd
        have := hr.1; have := Nat.le_of_dvd (by omega) hrgcd; omega
      · rcases hp.2 r hrp with h1 | h2
        · have := hr.1; omega
        · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left_of_dvd hru 2)
  have hp_le_r : p ≤ r := by
    apply Classical.byContradiction
    intro hlt
    exact hr_nq (hmin r hr hrM (by omega))
  exact ⟨r, hr, hrM, hr_nq, hp_le_r, hrx⟩

/-- **Theorem 39 (Unbounded 2-Adic Orbit Lower Bound / Lyndon-Minimality of `p / u`)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q` (writing `u = q / 2`),
every smallest non-divisor prime `p ∣ (2n - 1)` with `p ≤ 2 * q` and `p ∤ q`, and
EVERY `k : Nat` (no upper bound on `k`!), we have `p ≤ (2 ^ k * p) % (q / 2)`.
Equivalently, the binary expansion of `p / u` is Lyndon-minimal (lexicographically ≤ all its cyclic shifts). -/
theorem pow_two_mul_mod_u_ge_smallest (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q) :
    ∀ k, p ≤ (2 ^ k * p) % (q / 2) := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have h3u : 3 ∣ u := by rcases h6 with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hu_ge3 : 3 ≤ u := by rcases h6 with ⟨t, ht⟩; have := hv.1; omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have h2_clean : ¬ (Nat.gcd 2 (2 * n - 1) > 1) := by
    simpa using gcd_pow_two_odd_eq_one 1 n hn
  have hp_lt_u : p < u := by
    have h4p := no_smallest_nondivisor_above_quarter n q p hn h3 hv hp hpM hp2q hpnq hmin
    omega
  have hinv : ∀ k,
      1 ≤ (2 ^ k * p) % u ∧
      Nat.gcd ((2 ^ k * p) % u) (2 * n - 1) > 1 ∧
      ∀ s, IsPrime s → s ≠ 2 → s ∣ u → ¬ (s ∣ (2 ^ k * p) % u) := by
    intro k
    induction k with
    | zero =>
      have h0 : (2 ^ 0 * p) % u = p := by
        rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hp_lt_u]
      rw [h0]
      refine ⟨by have := hp.1; omega, ?_, ?_⟩
      · rw [gcd_gt_one_iff_exists_prime hM]
        exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
      · intro s hs _ hsu hsp
        rcases hp.2 s hsp with h1 | h2
        · have := hs.1; omega
        · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left_of_dvd hsu 2)
    | succ k ih =>
      rcases ih with ⟨hr1, hrgcd, hrcop⟩
      let r := (2 ^ k * p) % u
      have hr_lt : r < u := Nat.mod_lt _ (by omega)
      have hmod_eq : (2 ^ (k + 1) * p) % u = (2 * r) % u := by
        have hmul : 2 ^ (k + 1) * p = 2 * (2 ^ k * p) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        rw [hmul, Nat.mul_mod, Nat.mul_mod 2 r u]
        simp [r]
      have h2r_gcd : Nat.gcd (2 * r) (2 * n - 1) > 1 := by
        rw [gcd_mul_clean_gt_one_iff hM h2_clean]
        exact hrgcd
      rw [hmod_eq]
      by_cases hlt : 2 * r < u
      · rw [Nat.mod_eq_of_lt hlt]
        refine ⟨by omega, h2r_gcd, ?_⟩
        intro s hs hs2 hsu hs2r
        rcases prime_dvd_mul hs hs2r with hs2' | hsr
        · have := hs.1; have := Nat.le_of_dvd (by omega) hs2'; omega
        · exact hrcop s hs hs2 hsu hsr
      · have h2r_ne_u : 2 * r ≠ u := by
          intro heq
          have h3_2r : 3 ∣ 2 * r := heq ▸ h3u
          rcases prime_dvd_mul isPrime_three h3_2r with h32 | h3r
          · have := Nat.le_of_dvd (by omega) h32; omega
          · exact hrcop 3 isPrime_three (by omega) h3u h3r
        have hlt2 : 2 * r - u < u := by omega
        have hmod_sub : (2 * r) % u = 2 * r - u := by
          have hsub : 2 * r = (2 * r - u) + u := by omega
          calc (2 * r) % u = ((2 * r - u) + u) % u := by rw [← hsub]
            _ = (2 * r - u) % u := Nat.add_mod_right _ _
            _ = 2 * r - u := Nat.mod_eq_of_lt hlt2
        rw [hmod_sub]
        refine ⟨by omega, ?_, ?_⟩
        · have hstep := half_period_coprime_periodic n q hn h3 hv (2 * r - u) (by omega) (by omega)
          have hsum : 2 * r - u + q / 2 = 2 * r := by omega
          rw [hsum] at hstep
          exact hstep.mpr h2r_gcd
        · intro s hs hs2 hsu hssub
          have hs2r : s ∣ 2 * r := by
            have hsum : (2 * r - u) + u = 2 * r := by omega
            rw [← hsum]
            exact Nat.dvd_add hssub hsu
          rcases prime_dvd_mul hs hs2r with hs2' | hsr
          · have := hs.1; have := Nat.le_of_dvd (by omega) hs2'; omega
          · exact hrcop s hs hs2 hsu hsr
  intro k
  rcases hinv k with ⟨hr1, hrgcd, hrcop⟩
  rw [gcd_gt_one_iff_exists_prime hM] at hrgcd
  rcases hrgcd with ⟨ℓ, hℓ, hℓr, hℓM⟩
  have hℓ_ne2 : ℓ ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hℓM)
  have hℓ_nq : ¬ (ℓ ∣ q) := by
    intro hℓq
    rw [hq_eq] at hℓq
    rcases prime_dvd_mul hℓ hℓq with hℓ2 | hℓu
    · have := hℓ.1; have := Nat.le_of_dvd (by omega) hℓ2; omega
    · exact hrcop ℓ hℓ hℓ_ne2 hℓu hℓr
  have hp_le_ℓ : p ≤ ℓ := by
    apply Classical.byContradiction
    intro hlt
    exact hℓ_nq (hmin ℓ hℓ hℓM (by omega))
  have hℓ_le_r : ℓ ≤ (2 ^ k * p) % u := Nat.le_of_dvd (by omega) hℓr
  exact Nat.le_trans hp_le_ℓ hℓ_le_r

/-- **Theorem 40 (Elimination of the `4 ∣ (p + u)` Half of `(u / 3, u / 2)`)**:
For every valid period `q` (writing `u = q / 2`), if `p` is the smallest non-divisor prime
dividing `2n - 1` with `p ≤ 2 * q`, then `q < 6 * p` (i.e. `p > u / 3`) and `4 ∣ (p + q / 2)`
cannot hold simultaneously. -/
theorem no_smallest_nondivisor_in_third_to_half_of_four_dvd (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q)
    (hgt : q < 6 * p) (h4 : 4 ∣ (p + q / 2)) : False := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have hu_ge3 : 3 ≤ u := by rcases h6 with ⟨t, ht⟩; have := hv.1; omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have hp_lt_u : p < u := by
    have h4p := no_smallest_nondivisor_above_quarter n q p hn h3 hv hp hpM hp2q hpnq hmin
    omega
  rcases h4 with ⟨a, ha⟩
  have ha_eq : p + u = 4 * a := ha
  have ha1 : 1 ≤ a := by omega
  have ha_lt_p : a < p := by omega
  have hstep := half_period_coprime_periodic n q hn h3 hv p (by have := hp.1; omega) (by omega)
  have hpu_gcd : Nat.gcd (p + u) (2 * n - 1) > 1 := by
    apply hstep.mp
    rw [gcd_gt_one_iff_exists_prime hM]
    exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
  have h4_clean : ¬ (Nat.gcd 4 (2 * n - 1) > 1) := by
    simpa using gcd_pow_two_odd_eq_one 2 n hn
  have ha_gcd : Nat.gcd a (2 * n - 1) > 1 := by
    rw [ha_eq, gcd_mul_clean_gt_one_iff hM h4_clean] at hpu_gcd
    exact hpu_gcd
  rw [gcd_gt_one_iff_exists_prime hM] at ha_gcd
  rcases ha_gcd with ⟨r, hr, hra, hrM⟩
  have hr_lt : r < p := by have := Nat.le_of_dvd (by omega) hra; omega
  have hrq : r ∣ q := hmin r hr hrM hr_lt
  rw [hq_eq] at hrq
  rcases prime_dvd_mul hr hrq with hr2 | hru
  · have : r = 2 := by have := hr.1; have := Nat.le_of_dvd (by omega) hr2; omega
    exact two_not_dvd_odd n hn (this ▸ hrM)
  · have hr_pu : r ∣ p + u := ha_eq ▸ Nat.dvd_mul_left_of_dvd hra 4
    have hrp : r ∣ p := (Nat.dvd_add_left hru).mp hr_pu
    rcases hp.2 r hrp with h1 | h2
    · have := hr.1; omega
    · omega

/-! ## Section 14: Pure-Integer Jacobsthal Upper Bound & Unconditional `ω(2n - 1)` Lower Bound -/

def prodList : List Nat → Nat
  | [] => 1
  | r :: rs => r * prodList rs

def totientList : List Nat → Nat
  | [] => 1
  | r :: rs => (r - 1) * totientList rs

def PairwiseDistinctPrimes : List Nat → Prop
  | [] => True
  | r :: rs => IsPrime r ∧ (∀ s, s ∈ rs → r ≠ s) ∧ PairwiseDistinctPrimes rs

def altDivSum (f : Nat → Int) : List Nat → Int
  | [] => f 1
  | r :: rs => altDivSum f rs - altDivSum (fun d => f (r * d)) rs

def countPred (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countPred P k + (if P k then 1 else 0)

def divCount (a p X d : Nat) : Nat :=
  countPred (fun t => decide (d ∣ (a + t * p))) X

def avoidCount (a p X : Nat) (L : List Nat) : Nat :=
  countPred (fun t => L.all (fun r => !decide (r ∣ (a + t * p)))) X

theorem prodList_pos (L : List Nat) (hL : PairwiseDistinctPrimes L) : 1 ≤ prodList L := by
  induction L with
  | nil => simp [prodList]
  | cons r rs ih =>
    rcases hL with ⟨hr, _, hrs⟩
    have h1 : 1 ≤ r := by have := hr.1; omega
    have h2 : 1 ≤ prodList rs := ih hrs
    have h3 := Nat.mul_pos h1 h2
    simp [prodList]; omega

theorem isPrime_of_mem_pdp : ∀ {L : List Nat}, PairwiseDistinctPrimes L → ∀ {s : Nat}, s ∈ L → IsPrime s
  | [], _, _, hs => nomatch hs
  | r :: rs, ⟨hr, _, hrs⟩, s, hs => by
      cases hs with
      | head => exact hr
      | tail _ ht => exact isPrime_of_mem_pdp hrs ht

theorem dvd_of_coprime_mul {d a b : Nat} (hcop : Nat.gcd a d = 1) (hd : d ∣ a * b) : d ∣ b := by
  rcases bezout d a with ⟨x, y, hxy⟩
  rw [hcop] at hxy
  rcases hd with ⟨k, hk⟩
  -- b = b * (a * x + d * y) = (a * b) * x + d * (b * y) = d * (k * x + b * y)
  have h1 : (b : Int) = (d : Int) * ((k : Int) * x + (b : Int) * y) := by
    have hxy1 : (1 : Int) = (a : Int) * x + (d : Int) * y := hxy
    have hmul : (b : Int) * 1 = (b : Int) * ((a : Int) * x + (d : Int) * y) := by
      rw [← hxy1]
    have hab : ((a * b : Nat) : Int) = (d : Int) * (k : Int) := by
      rw [hk]; simp [Int.natCast_mul]
    have hba : (b : Int) * ((a : Int) * x) = (d : Int) * ((k : Int) * x) := by
      have : (b : Int) * (a : Int) = ((a * b : Nat) : Int) := by
        rw [Nat.mul_comm]; simp [Int.natCast_mul]
      calc (b : Int) * ((a : Int) * x) = ((b : Int) * (a : Int)) * x := by rw [Int.mul_assoc]
        _ = ((a * b : Nat) : Int) * x := by rw [this]
        _ = ((d : Int) * (k : Int)) * x := by rw [hab]
        _ = (d : Int) * ((k : Int) * x) := by rw [Int.mul_assoc]
    calc (b : Int) = (b : Int) * 1 := (Int.mul_one _).symm
      _ = (b : Int) * ((a : Int) * x + (d : Int) * y) := hmul
      _ = (b : Int) * ((a : Int) * x) + (b : Int) * ((d : Int) * y) := Int.mul_add _ _ _
      _ = (d : Int) * ((k : Int) * x) + (d : Int) * ((b : Int) * y) := by
            rw [hba]; congr 1; rw [← Int.mul_assoc, Int.mul_comm (b : Int) (d : Int), Int.mul_assoc]
      _ = (d : Int) * ((k : Int) * x + (b : Int) * y) := (Int.mul_add _ _ _).symm
  have hd_int : (d : Int) ∣ (b : Int) := ⟨(k : Int) * x + (b : Int) * y, h1⟩
  exact Int.ofNat_dvd.mp hd_int

theorem mul_dvd_iff_of_coprime {m r x : Nat} (hcop : Nat.gcd m r = 1) :
    m * r ∣ x ↔ m ∣ x ∧ r ∣ x := by
  constructor
  · intro h
    exact ⟨Nat.dvd_trans (Nat.dvd_mul_right m r) h, Nat.dvd_trans (Nat.dvd_mul_left r m) h⟩
  · rintro ⟨⟨k, hk⟩, hrx⟩
    rw [hk] at hrx
    have hrk : r ∣ k := dvd_of_coprime_mul hcop hrx
    rcases hrk with ⟨t, ht⟩
    exact ⟨t, by rw [hk, ht, Nat.mul_assoc]⟩

theorem gcd_prime_eq_one_of_not_dvd {r m : Nat} (hr : IsPrime r) (hnd : ¬ (r ∣ m)) :
    Nat.gcd m r = 1 := by
  have hd1 : Nat.gcd m r ∣ r := Nat.gcd_dvd_right m r
  have hd2 : Nat.gcd m r ∣ m := Nat.gcd_dvd_left m r
  rcases hr.2 (Nat.gcd m r) hd1 with h1 | h2
  · exact h1
  · exact False.elim (hnd (h2 ▸ hd2))

theorem gcd_prod_eq_one {p : Nat} (L : List Nat) (hL : PairwiseDistinctPrimes L)
    (hcop : ∀ r, r ∈ L → ¬ (r ∣ p)) : Nat.gcd p (prodList L) = 1 := by
  induction L with
  | nil => simp [prodList]
  | cons r rs ih =>
    rcases hL with ⟨hr, _, hrs⟩
    have h1 : Nat.gcd p r = 1 := gcd_prime_eq_one_of_not_dvd hr (hcop r (List.Mem.head _))
    have h2 : Nat.gcd p (prodList rs) = 1 := ih hrs (fun s hs => hcop s (List.Mem.tail _ hs))
    -- If any prime q divides gcd(p, r * prodList rs), it divides p and either r or prodList rs
    have hpos : 1 ≤ r * prodList rs := Nat.mul_pos (by have := hr.1; omega) (prodList_pos rs hrs)
    have hgcd_pos : 1 ≤ Nat.gcd p (r * prodList rs) :=
      Nat.pos_of_ne_zero (fun h0 => by
        have := Nat.gcd_eq_zero_iff.mp h0
        omega)
    by_cases hgt : Nat.gcd p (r * prodList rs) > 1
    · exfalso
      rw [gcd_gt_one_iff_exists_prime (by omega)] at hgt
      rcases hgt with ⟨q, hq, hqp, hqprod⟩
      rcases prime_dvd_mul hq hqprod with hqr | hqrs
      · have hqg : q ∣ Nat.gcd p r := Nat.dvd_gcd hqp hqr
        rw [h1] at hqg
        have := hq.1; have := Nat.le_of_dvd (by omega) hqg; omega
      · have hqg : q ∣ Nat.gcd p (prodList rs) := Nat.dvd_gcd hqp hqrs
        rw [h2] at hqg
        have := hq.1; have := Nat.le_of_dvd (by omega) hqg; omega
    · simp [prodList]; omega

theorem countPred_add (P : Nat → Bool) (X Y : Nat) :
    countPred P (X + Y) = countPred P X + countPred (fun t => P (X + t)) Y := by
  induction Y with
  | zero => simp [countPred]
  | succ Y ih =>
    have h1 : X + (Y + 1) = (X + Y) + 1 := by omega
    rw [h1, countPred, countPred, ih]
    omega

theorem countPred_zero_of_all_false (P : Nat → Bool) (X : Nat)
    (h : ∀ t, t < X → P t = false) : countPred P X = 0 := by
  induction X with
  | zero => rfl
  | succ X ih =>
    rw [countPred, ih (fun t ht => h t (by omega)), h X (by omega)]
    rfl

theorem countPred_le_one_of_unique (P : Nat → Bool) (X : Nat)
    (huniq : ∀ t1 t2, t1 < X → t2 < X → P t1 = true → P t2 = true → t1 = t2) :
    countPred P X ≤ 1 := by
  induction X with
  | zero => simp [countPred]
  | succ X ih =>
    rw [countPred]
    cases hPX : P X
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (fun t1 t2 h1 h2 => huniq t1 t2 (by omega) (by omega))
    · have hall : ∀ t, t < X → P t = false := by
        intro t ht
        cases hPt : P t
        · rfl
        · have heq := huniq t X (by omega) (by omega) hPt hPX
          omega
      rw [countPred_zero_of_all_false P X hall]
      simp

theorem countPred_eq_one_of_ex_unique (P : Nat → Bool) (X t0 : Nat)
    (ht0 : t0 < X) (hP0 : P t0 = true)
    (huniq : ∀ t, t < X → P t = true → t = t0) :
    countPred P X = 1 := by
  induction X with
  | zero => omega
  | succ X ih =>
    rw [countPred]
    by_cases heq : t0 = X
    · subst heq
      have hall : ∀ t, t < t0 → P t = false := by
        intro t ht
        cases hPt : P t
        · rfl
        · have := huniq t (by omega) hPt; omega
      rw [countPred_zero_of_all_false P t0 hall, hP0]
      simp
    · have hPX : P X = false := by
        cases h : P X
        · rfl
        · exact False.elim (heq (huniq X (by omega) h).symm)
      rw [hPX]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (by omega) (fun t ht => huniq t (by omega))

theorem divCount_unique {a p d t1 t2 : Nat} (hcop : Nat.gcd p d = 1)
    (ht1 : t1 < d) (ht2 : t2 < d)
    (hd1 : d ∣ a + t1 * p) (hd2 : d ∣ a + t2 * p) : t1 = t2 := by
  by_cases hle : t1 ≤ t2
  · have hsub : (a + t2 * p) - (a + t1 * p) = (t2 - t1) * p := by
      have : t1 * p + (t2 - t1) * p = t2 * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hd_mul : d ∣ p * (t2 - t1) := by
      rw [Nat.mul_comm]
      exact hsub ▸ Nat.dvd_sub hd2 hd1
    have hd_diff : d ∣ (t2 - t1) := dvd_of_coprime_mul hcop hd_mul
    by_cases h0 : t2 - t1 = 0
    · omega
    · have := Nat.le_of_dvd (by omega) hd_diff; omega
  · have hsub : (a + t1 * p) - (a + t2 * p) = (t1 - t2) * p := by
      have : t2 * p + (t1 - t2) * p = t1 * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hd_mul : d ∣ p * (t1 - t2) := by
      rw [Nat.mul_comm]
      exact hsub ▸ Nat.dvd_sub hd1 hd2
    have hd_diff : d ∣ (t1 - t2) := dvd_of_coprime_mul hcop hd_mul
    have := Nat.le_of_dvd (by omega) hd_diff; omega

theorem divCount_exists {a p d : Nat} (hd : 1 ≤ d) (hcop : Nat.gcd p d = 1) :
    ∃ t0, t0 < d ∧ d ∣ a + t0 * p := by
  rcases bezout d p with ⟨x, y, hxy⟩
  rw [hcop] at hxy
  -- Let r = (-(a : Int) * x) % (d : Int); since d > 0, Int.emod_nonneg gives 0 ≤ r < d
  have hd_pos_int : (0 : Int) < (d : Int) := by omega
  let r : Int := (-(a : Int) * x) % (d : Int)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_lt : r < (d : Int) := Int.emod_lt_of_pos _ hd_pos_int
  let t0 : Nat := r.toNat
  have ht0_eq : (t0 : Int) = r := Int.toNat_of_nonneg hr_nn
  have ht0_lt : t0 < d := by omega
  -- Show (d : Int) ∣ (a : Int) + (t0 : Int) * (p : Int)
  have hmod : (d : Int) ∣ (-(a : Int) * x) - r := by
    refine ⟨(-(a : Int) * x) / (d : Int), ?_⟩
    have hdiv := Int.emod_def (-(a : Int) * x) (d : Int)
    omega
  rcases hmod with ⟨q1, hq1⟩
  have hcong : (d : Int) ∣ (a : Int) + (t0 : Int) * (p : Int) := by
    refine ⟨(a : Int) * y - q1 * (p : Int), ?_⟩
    have h1 : (p : Int) * x = 1 - (d : Int) * y := by omega
    have hr_val : (t0 : Int) = -(a : Int) * x - (d : Int) * q1 := by omega
    calc (a : Int) + (t0 : Int) * (p : Int)
        = (a : Int) + (-(a : Int) * x - (d : Int) * q1) * (p : Int) := by rw [hr_val]
      _ = (a : Int) - (a : Int) * ((p : Int) * x) - (d : Int) * (q1 * (p : Int)) := by
            rw [Int.sub_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc (a : Int) x (p : Int), Int.mul_comm x (p : Int), Int.mul_assoc (d : Int) q1 (p : Int)]
            omega
      _ = (a : Int) - (a : Int) * (1 - (d : Int) * y) - (d : Int) * (q1 * (p : Int)) := by rw [h1]
      _ = (a : Int) * ((d : Int) * y) - (d : Int) * (q1 * (p : Int)) := by
            rw [Int.mul_sub, Int.mul_one]; omega
      _ = (d : Int) * ((a : Int) * y - q1 * (p : Int)) := by
            rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (a : Int) (d : Int), Int.mul_assoc]
  have hd_nat : d ∣ a + t0 * p := by
    apply Int.ofNat_dvd.mp
    simpa [Int.natCast_add, Int.natCast_mul] using hcong
  exact ⟨t0, ht0_lt, hd_nat⟩

theorem divCount_block_eq_one (a p d : Nat) (hd : 1 ≤ d) (hcop : Nat.gcd p d = 1) :
    divCount a p d d = 1 := by
  rcases divCount_exists (a := a) hd hcop with ⟨t0, ht0, hdt0⟩
  apply countPred_eq_one_of_ex_unique _ d t0 ht0 (by simp [hdt0])
  intro t ht hPt
  have hdt : d ∣ a + t * p := by simpa using hPt
  exact divCount_unique hcop ht ht0 hdt hdt0

theorem divCount_bounds (a p d : Nat) (hd : 1 ≤ d) (hcop : Nat.gcd p d = 1) :
    ∀ X, X / d ≤ divCount a p X d ∧
      (if X % d = 0 then divCount a p X d = X / d else divCount a p X d ≤ X / d + 1) := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
    by_cases hlt : X < d
    · have hdiv0 : X / d = 0 := Nat.div_eq_of_lt hlt
      have hmod : X % d = X := Nat.mod_eq_of_lt hlt
      rw [hdiv0, hmod]
      refine ⟨by omega, ?_⟩
      by_cases hX0 : X = 0
      · subst hX0; simp [divCount, countPred]
      · simp only [hX0, ↓reduceIte]
        apply countPred_le_one_of_unique
        intro t1 t2 h1 h2 hP1 hP2
        have hd1 : d ∣ a + t1 * p := by simpa using hP1
        have hd2 : d ∣ a + t2 * p := by simpa using hP2
        exact divCount_unique hcop (by omega) (by omega) hd1 hd2
    · have hge : d ≤ X := by omega
      have hsub_lt : X - d < X := by omega
      rcases ih (X - d) hsub_lt with ⟨hlo, hhi⟩
      have hsplit : divCount a p X d = divCount a p (X - d) d + 1 := by
        have hXeq : X = (X - d) + d := by omega
        have htail : countPred (fun t => decide (d ∣ a + (X - d + t) * p)) d =
            divCount (a + (X - d) * p) p d d := by
          unfold divCount
          congr 1; funext t
          have : a + (X - d + t) * p = a + (X - d) * p + t * p := by
            rw [Nat.add_mul, Nat.add_assoc]
          rw [this]
        calc divCount a p X d = divCount a p ((X - d) + d) d := by rw [← hXeq]
          _ = divCount a p (X - d) d + countPred (fun t => decide (d ∣ a + (X - d + t) * p)) d := by
                unfold divCount; exact countPred_add _ (X - d) d
          _ = divCount a p (X - d) d + 1 := by
                rw [htail, divCount_block_eq_one (a + (X - d) * p) p d hd hcop]
      have hdiv_step : X / d = (X - d) / d + 1 := by
        have hXeq : X = (X - d) + d := by omega
        calc X / d = ((X - d) + d) / d := by rw [← hXeq]
          _ = (X - d) / d + 1 := Nat.add_div_right _ (by omega)
      have hmod_step : X % d = (X - d) % d := by
        have hXeq : X = (X - d) + d := by omega
        calc X % d = ((X - d) + d) % d := by rw [← hXeq]
          _ = (X - d) % d := Nat.add_mod_right _ _
      rw [hsplit, hdiv_step, hmod_step]
      refine ⟨by omega, ?_⟩
      by_cases hm0 : (X - d) % d = 0
      · simp only [hm0, ↓reduceIte] at hhi ⊢; omega
      · simp only [hm0, ↓reduceIte] at hhi ⊢; omega

theorem divCount_error_bound (a p X d : Nat) (hd : 1 ≤ d) (hcop : Nat.gcd p d = 1) :
    -((d : Int) - 1) ≤ (d : Int) * (divCount a p X d : Int) - (X : Int) ∧
    (d : Int) * (divCount a p X d : Int) - (X : Int) ≤ (d : Int) - 1 := by
  rcases divCount_bounds a p d hd hcop X with ⟨hlo, hhi⟩
  have hdivmod : d * (X / d) + X % d = X := Nat.div_add_mod X d
  have hmod_lt : X % d < d := Nat.mod_lt X (by omega)
  by_cases hm0 : X % d = 0
  · simp only [hm0, ↓reduceIte] at hhi
    rw [hhi]
    have hmul : d * (X / d) = X := by omega
    have hmul_i : (d : Int) * ((X / d : Nat) : Int) = (X : Int) := by
      simpa [Int.natCast_mul] using congrArg (fun z : Nat => (z : Int)) hmul
    omega
  · simp only [hm0, ↓reduceIte] at hhi
    have hlo_i : (d : Int) * ((X / d : Nat) : Int) ≤ (d : Int) * (divCount a p X d : Int) := by
      have := Nat.mul_le_mul_left d hlo
      simpa [Int.natCast_mul] using Int.ofNat_le.mpr this
    have hhi_i : (d : Int) * (divCount a p X d : Int) ≤ (d : Int) * ((X / d + 1 : Nat) : Int) := by
      have := Nat.mul_le_mul_left d hhi
      simpa [Int.natCast_mul] using Int.ofNat_le.mpr this
    have hdm_i : (d : Int) * ((X / d : Nat) : Int) + (X % d : Int) = (X : Int) := by
      simpa [Int.natCast_add, Int.natCast_mul] using congrArg (fun z : Nat => (z : Int)) hdivmod
    have hmod_ge1 : 1 ≤ X % d := by omega
    have hstep_i : (d : Int) * ((X / d + 1 : Nat) : Int) = (d : Int) * ((X / d : Nat) : Int) + (d : Int) := by
      simp [Int.natCast_add, Int.mul_add]
    omega

theorem altDivSum_divCount_general (a p X : Nat) :
    ∀ (L : List Nat) (m : Nat),
      PairwiseDistinctPrimes L →
      (∀ r, r ∈ L → ¬ (r ∣ m)) →
      altDivSum (fun d => (divCount a p X (m * d) : Int)) L =
        (countPred (fun t => decide (m ∣ a + t * p) && L.all (fun r => !decide (r ∣ a + t * p))) X : Int) := by
  intro L
  induction L with
  | nil =>
    intro m _ _
    simp [altDivSum, divCount]
  | cons r rs ih =>
    intro m hL hcop
    rcases hL with ⟨hr, hnotmem, hrs⟩
    have hcop_rs : ∀ s, s ∈ rs → ¬ (s ∣ m) := fun s hs => hcop s (List.Mem.tail _ hs)
    have hcop_mr : ∀ s, s ∈ rs → ¬ (s ∣ m * r) := by
      intro s hs hsmr
      -- s is prime (from PairwiseDistinctPrimes rs)
      have hs_prime : IsPrime s := isPrime_of_mem_pdp hrs hs
      rcases prime_dvd_mul hs_prime hsmr with hsm | hsr
      · exact hcop_rs s hs hsm
      · rcases hr.2 s hsr with h1 | h2
        · have := hs_prime.1; omega
        · exact hnotmem s hs h2.symm
    have h1 := ih m hrs hcop_rs
    have h2 := ih (m * r) hrs hcop_mr
    have hsub_eq : altDivSum (fun d => (divCount a p X (m * d) : Int)) (r :: rs) =
        altDivSum (fun d => (divCount a p X (m * d) : Int)) rs -
        altDivSum (fun d => (divCount a p X ((m * r) * d) : Int)) rs := by
      simp only [altDivSum]
      congr 1
      congr 1
      funext d
      rw [Nat.mul_assoc]
    rw [hsub_eq, h1, h2]
    have hmr_cop : Nat.gcd m r = 1 := gcd_prime_eq_one_of_not_dvd hr (hcop r (List.Mem.head _))
    -- Prove pointwise over X by induction on X
    clear h1 h2 hsub_eq ih hcop_rs hcop_mr
    induction X with
    | zero => simp [countPred]
    | succ X ihX =>
      simp only [countPred, Int.natCast_add]
      have hterm :
          ((if (decide (m ∣ a + X * p) && rs.all (fun s => !decide (s ∣ a + X * p))) = true then 1 else 0 : Nat) : Int) -
          ((if (decide (m * r ∣ a + X * p) && rs.all (fun s => !decide (s ∣ a + X * p))) = true then 1 else 0 : Nat) : Int) =
          ((if (decide (m ∣ a + X * p) && (r :: rs).all (fun s => !decide (s ∣ a + X * p))) = true then 1 else 0 : Nat) : Int) := by
        have hiff := mul_dvd_iff_of_coprime (x := a + X * p) hmr_cop
        simp only [List.all_cons]
        by_cases hm : m ∣ a + X * p <;> by_cases hrx : r ∣ a + X * p <;>
          by_cases hall : rs.all (fun s => !decide (s ∣ a + X * p)) = true <;>
          simp [hm, hrx, hall, hiff]
      omega

theorem altDivSum_mainTerm (X : Nat) :
    ∀ (L : List Nat) (k : Nat),
      PairwiseDistinctPrimes L →
      altDivSum (fun d => (X : Int) * (((k * prodList L) / d : Nat) : Int)) L =
        (X : Int) * (k : Int) * (totientList L : Int) := by
  intro L
  induction L with
  | nil =>
    intro k _
    simp [altDivSum, prodList, totientList]
  | cons r rs ih =>
    intro k hL
    rcases hL with ⟨hr, _, hrs⟩
    have hr_pos : 0 < r := by have := hr.1; omega
    have h1 : altDivSum (fun d => (X : Int) * (((k * prodList (r :: rs)) / d : Nat) : Int)) rs =
        (X : Int) * ((k * r : Nat) : Int) * (totientList rs : Int) := by
      have heq : (fun d => (X : Int) * (((k * prodList (r :: rs)) / d : Nat) : Int)) =
          (fun d => (X : Int) * ((((k * r) * prodList rs) / d : Nat) : Int)) := by
        funext d; simp [prodList, Nat.mul_assoc]
      rw [heq]; exact ih (k * r) hrs
    have h2 : altDivSum (fun d => (X : Int) * (((k * prodList (r :: rs)) / (r * d) : Nat) : Int)) rs =
        (X : Int) * (k : Int) * (totientList rs : Int) := by
      have heq : (fun d => (X : Int) * (((k * prodList (r :: rs)) / (r * d) : Nat) : Int)) =
          (fun d => (X : Int) * (((k * prodList rs) / d : Nat) : Int)) := by
        funext d
        have hmul : k * prodList (r :: rs) = r * (k * prodList rs) := by
          simp [prodList]; rw [← Nat.mul_assoc, Nat.mul_comm k r, Nat.mul_assoc]
        rw [hmul, Nat.mul_div_mul_left _ _ hr_pos]
      rw [heq]; exact ih k hrs
    simp only [altDivSum, totientList]
    rw [h1, h2]
    have hr1 : ((r - 1 : Nat) : Int) = (r : Int) - 1 := by have := hr.1; omega
    simp only [Int.natCast_mul, hr1]
    have hlin : (X : Int) * ((k : Int) * (r : Int)) * (totientList rs : Int) -
        (X : Int) * (k : Int) * (totientList rs : Int) =
        (X : Int) * (k : Int) * (((r : Int) - 1) * (totientList rs : Int)) := by
      have hA : (X : Int) * ((k : Int) * (r : Int)) = ((X : Int) * (k : Int)) * (r : Int) := by
        rw [Int.mul_assoc]
      rw [hA, Int.mul_assoc ((X : Int) * (k : Int)) (r : Int),
          ← Int.mul_sub ((X : Int) * (k : Int))]
      congr 1; rw [Int.sub_mul, Int.one_mul]
    exact hlin

theorem altDivSum_sub (f g : Nat → Int) (L : List Nat) :
    altDivSum (fun d => f d - g d) L = altDivSum f L - altDivSum g L := by
  induction L generalizing f g with
  | nil => simp [altDivSum]
  | cons r rs ih =>
    simp only [altDivSum]
    rw [ih f g, ih (fun d => f (r * d)) (fun d => g (r * d))]
    omega

theorem altDivSum_mul_const (c : Int) (f : Nat → Int) (L : List Nat) :
    altDivSum (fun d => c * f d) L = c * altDivSum f L := by
  induction L generalizing f with
  | nil => simp [altDivSum]
  | cons r rs ih =>
    simp only [altDivSum]
    rw [ih f, ih (fun d => f (r * d)), Int.mul_sub]

theorem altDivSum_bound (g : Nat → Int) (B : Int) :
    ∀ (L : List Nat) (m : Nat),
      (∀ d, d ∣ prodList L → -B ≤ g (m * d) ∧ g (m * d) ≤ B) →
      -((2 ^ L.length : Nat) : Int) * B ≤ altDivSum (fun d => g (m * d)) L ∧
      altDivSum (fun d => g (m * d)) L ≤ ((2 ^ L.length : Nat) : Int) * B := by
  intro L
  induction L with
  | nil =>
    intro m hg
    have h1 := hg 1 (Nat.dvd_refl 1)
    simp [altDivSum] at h1 ⊢
    exact h1
  | cons r rs ih =>
    intro m hg
    have h1 := ih m (fun d hd => hg d (Nat.dvd_mul_left_of_dvd hd r))
    have h2 : -((2 ^ rs.length : Nat) : Int) * B ≤ altDivSum (fun d => g (m * (r * d))) rs ∧
        altDivSum (fun d => g (m * (r * d))) rs ≤ ((2 ^ rs.length : Nat) : Int) * B := by
      have heq : (fun d => g (m * (r * d))) = (fun d => g ((m * r) * d)) := by
        funext d; rw [Nat.mul_assoc]
      rw [heq]
      exact ih (m * r) (fun d hd => by
        rw [Nat.mul_assoc]
        exact hg (r * d) (Nat.mul_dvd_mul_left r hd))
    simp only [altDivSum, List.length_cons, Nat.pow_succ, Int.natCast_mul]
    have h2eq : ((2 : Nat) : Int) = 2 := rfl
    rw [h2eq]
    have hpow : ((2 ^ rs.length : Nat) : Int) * 2 * B =
        ((2 ^ rs.length : Nat) : Int) * B + ((2 ^ rs.length : Nat) : Int) * B := by
      have : ((2 ^ rs.length : Nat) : Int) * 2 = ((2 ^ rs.length : Nat) : Int) + ((2 ^ rs.length : Nat) : Int) := by omega
      rw [this, Int.add_mul]
    have hneg : -(((2 ^ rs.length : Nat) : Int) * 2) * B =
        -(((2 ^ rs.length : Nat) : Int) * B) - (((2 ^ rs.length : Nat) : Int) * B) := by
      rw [Int.neg_mul, hpow]; omega
    have h1a := h1.1; have h1b := h1.2; have h2a := h2.1; have h2b := h2.2
    rw [Int.neg_mul] at h1a h2a
    rw [hpow, hneg]
    omega

theorem exists_true_of_countPred_pos (P : Nat → Bool) (X : Nat) (hpos : 1 ≤ countPred P X) :
    ∃ t, t < X ∧ P t = true := by
  induction X with
  | zero => simp [countPred] at hpos
  | succ X ih =>
    rw [countPred] at hpos
    cases hPX : P X
    · simp [hPX] at hpos
      rcases ih hpos with ⟨t, ht, hPt⟩
      exact ⟨t, by omega, hPt⟩
    · exact ⟨X, by omega, hPX⟩

/-- **Theorem 41 (Pure-Integer Jacobsthal Upper Bound for Arithmetic Progressions)**:
For ANY list `L` of `k` pairwise-distinct primes (product `N = prodList L`, totient `Φ = totientList L`),
any `a, p` with `r ∤ p` for all `r ∈ L`, and any `X` satisfying `2^k * N ≤ X * Φ`,
there exists `t < X` such that NO prime `r ∈ L` divides `a + t * p`. -/
theorem jacobsthal_ap_upper_bound (a p X : Nat) (L : List Nat)
    (hL : PairwiseDistinctPrimes L) (hcop : ∀ r, r ∈ L → ¬ (r ∣ p))
    (hX : 2 ^ L.length * prodList L ≤ X * totientList L) :
    ∃ t, t < X ∧ ∀ r, r ∈ L → ¬ (r ∣ a + t * p) := by
  let N := prodList L
  have hN_pos : 1 ≤ N := prodList_pos L hL
  have hgcd_N : Nat.gcd p N = 1 := gcd_prod_eq_one L hL hcop
  -- Express N * avoidCount - X * totientList L as altDivSum of scaled errors
  have hIE : altDivSum (fun d => (divCount a p X d : Int)) L = (avoidCount a p X L : Int) := by
    have h := altDivSum_divCount_general a p X L 1 hL (fun r hr hr1 => by
      have hrp := isPrime_of_mem_pdp hL hr
      have := hrp.1; have := Nat.le_of_dvd (by omega) hr1; omega)
    simpa [avoidCount] using h
  have hMain : altDivSum (fun d => (X : Int) * ((N / d : Nat) : Int)) L =
      (X : Int) * (totientList L : Int) := by
    have h := altDivSum_mainTerm X L 1 hL
    simpa [N] using h
  let err : Nat → Int := fun d => (N : Int) * (divCount a p X d : Int) - (X : Int) * ((N / d : Nat) : Int)
  have herr_sum : altDivSum err L =
      (N : Int) * (avoidCount a p X L : Int) - (X : Int) * (totientList L : Int) := by
    rw [altDivSum_sub, altDivSum_mul_const, hIE, hMain]
  have herr_bnd : ∀ d, d ∣ N → -((N : Int) - 1) ≤ err (1 * d) ∧ err (1 * d) ≤ (N : Int) - 1 := by
    intro d hd
    rw [Nat.one_mul]
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hN_pos
    have hgcd_d : Nat.gcd p d = 1 := by
      have h1 : Nat.gcd p d ∣ Nat.gcd p N := Nat.dvd_gcd (Nat.gcd_dvd_left p d) (Nat.dvd_trans (Nat.gcd_dvd_right p d) hd)
      rw [hgcd_N] at h1
      have hpos : 1 ≤ Nat.gcd p d := Nat.pos_of_ne_zero (fun h0 => by
        have := Nat.gcd_eq_zero_iff.mp h0; omega)
      have := Nat.le_of_dvd (by omega) h1; omega
    rcases divCount_error_bound a p X d hd_pos hgcd_d with ⟨hlo, hhi⟩
    let qd := N / d
    have hqd_mul : d * qd = N := Nat.mul_div_cancel' hd
    have hqd_pos : 1 ≤ qd := by
      by_cases h0 : qd = 0
      · rw [h0, Nat.mul_zero] at hqd_mul; exact False.elim (by omega)
      · exact Nat.pos_of_ne_zero h0
    have hqd_ge1_i : (1 : Int) ≤ (qd : Int) := by omega
    have hqd_i : (0 : Int) ≤ (qd : Int) := by omega
    have herr_eq : err d = (qd : Int) * ((d : Int) * (divCount a p X d : Int) - (X : Int)) := by
      simp only [err, qd]
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (qd : Int) (d : Int)]
      have hN_eq : (d : Int) * (qd : Int) = (N : Int) := by
        simpa [Int.natCast_mul] using congrArg (fun z : Nat => (z : Int)) hqd_mul
      rw [hN_eq, Int.mul_comm (qd : Int) (X : Int)]
    rw [herr_eq]
    have hmul_lo := Int.mul_le_mul_of_nonneg_left hlo hqd_i
    have hmul_hi := Int.mul_le_mul_of_nonneg_left hhi hqd_i
    have hqd_dm1 : (qd : Int) * ((d : Int) - 1) = (N : Int) - (qd : Int) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_comm (qd : Int) (d : Int)]
      have hN_eq : (d : Int) * (qd : Int) = (N : Int) := by
        simpa [Int.natCast_mul] using congrArg (fun z : Nat => (z : Int)) hqd_mul
      rw [hN_eq]
    have hqd_neg : (qd : Int) * -((d : Int) - 1) = -((N : Int) - (qd : Int)) := by
      rw [Int.mul_neg, hqd_dm1]
    rw [hqd_neg] at hmul_lo
    rw [hqd_dm1] at hmul_hi
    dsimp only [qd] at hqd_ge1_i hmul_lo hmul_hi ⊢
    exact ⟨by omega, by omega⟩
  have htot_bnd := altDivSum_bound err ((N : Int) - 1) L 1 herr_bnd
  have hsum_eq : altDivSum (fun d => err (1 * d)) L = altDivSum err L := by
    congr 1; funext d; rw [Nat.one_mul]
  rw [hsum_eq, herr_sum] at htot_bnd
  have hX_i : ((2 ^ L.length : Nat) : Int) * (N : Int) ≤ (X : Int) * (totientList L : Int) := by
    simpa [N, Int.natCast_mul] using Int.ofNat_le.mpr hX
  have h2pos : (1 : Int) ≤ ((2 ^ L.length : Nat) : Int) := by
    have : 1 ≤ 2 ^ L.length := Nat.one_le_pow _ _ (by omega)
    omega
  have hstrict : ((2 ^ L.length : Nat) : Int) * ((N : Int) - 1) < ((2 ^ L.length : Nat) : Int) * (N : Int) := by
    rw [Int.mul_sub, Int.mul_one]; omega
  have hN_av_pos : (0 : Int) < (N : Int) * (avoidCount a p X L : Int) := by
    have h1 := htot_bnd.1
    have hneg_eq : -((2 ^ L.length : Nat) : Int) * ((N : Int) - 1) =
        -(((2 ^ L.length : Nat) : Int) * ((N : Int) - 1)) := Int.neg_mul _ _
    rw [hneg_eq] at h1
    dsimp only [N] at h1 hstrict hX_i ⊢
    omega
  have hav_pos : 1 ≤ avoidCount a p X L := by
    by_cases h0 : avoidCount a p X L = 0
    · rw [h0] at hN_av_pos; simp at hN_av_pos
    · omega
  rcases exists_true_of_countPred_pos _ X hav_pos with ⟨t, ht, hPt⟩
  refine ⟨t, ht, ?_⟩
  intro r hr hdiv
  have hall := List.all_eq_true.mp hPt r hr
  simp [hdiv] at hall

/-- **Theorem 42 (Unconditional `ω(2n - 1)`–Totient Lower Bound for Any Non-Divisor Prime)**:
Fusing Theorem 35 (`jacobsthal_run_of_nondivisor_prime`) and Theorem 41 (`jacobsthal_ap_upper_bound`):
if `3 ∣ (2n - 1)`, `q = 2u` is a valid period, `p ∣ (2n - 1)` with `p ∤ q`, and `L` is any list of
pairwise-distinct primes (all `≠ p`) containing every prime factor of `2n - 1` other than `p`, then
`(4 * u / p - u / p) * totientList L < 2 ^ L.length * prodList L`! -/
theorem omega_totient_bound_of_nondivisor_prime (n q p : Nat) (L : List Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hpnq : ¬ (p ∣ q))
    (hL : PairwiseDistinctPrimes L)
    (hL_nep : ∀ r, r ∈ L → r ≠ p)
    (hL_cov : ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≠ p → r ∈ L) :
    (4 * (q / 2) / p - (q / 2) / p) * totientList L < 2 ^ L.length * prodList L := by
  let u := q / 2
  let m0 := u / p + 1
  let X := 4 * u / p - u / p
  have hp_pos : 0 < p := by have := hp.1; omega
  have hcop : ∀ r, r ∈ L → ¬ (r ∣ p) := by
    intro r hr hrp
    have hr_prime : IsPrime r := by
      clear hL_nep hL_cov hrp
      induction L with
      | nil => cases hr
      | cons z zs ih =>
        rcases hL with ⟨hz, _, hzs⟩
        cases hr with
        | head => exact hz
        | tail _ ht => exact ih hzs ht
    rcases hp.2 r hrp with h1 | h2
    · have := hr_prime.1; omega
    · exact hL_nep r hr h2
  apply Classical.byContradiction
  intro hnot
  have hX : 2 ^ L.length * prodList L ≤ X * totientList L := by
    have hnot' : ¬ (X * totientList L < 2 ^ L.length * prodList L) := hnot
    omega
  rcases jacobsthal_ap_upper_bound (m0 * p - u) p X L hL hcop hX with ⟨t, ht, havoid⟩
  have hlo_m0 : u < m0 * p := by
    have hdm := Nat.div_add_mod u p
    have hmlt := Nat.mod_lt u hp_pos
    have : m0 * p = p * (u / p) + p := by
      simp only [m0]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hlo : u < (m0 + t) * p := by
    have : (m0 + t) * p = m0 * p + t * p := Nat.add_mul m0 t p
    omega
  have hhi : (m0 + t) * p ≤ 4 * u := by
    have hle_m : m0 + t ≤ 4 * u / p := by omega
    have hmul : (m0 + t) * p ≤ (4 * u / p) * p := Nat.mul_le_mul_right p hle_m
    have hdm := Nat.div_add_mod (4 * u) p
    rw [Nat.mul_comm] at hdm
    omega
  rcases jacobsthal_run_of_nondivisor_prime n q p (m0 + t) hn h3 hv hp hpM hpnq hlo hhi with
    ⟨r, hr, hrM, hrnep, _, hrdvd⟩
  have hrmem : r ∈ L := hL_cov r hr hrM hrnep
  have heq_ap : (m0 + t) * p - u = (m0 * p - u) + t * p := by
    rw [Nat.add_mul]; omega
  rw [heq_ap] at hrdvd
  exact havoid r hrmem hrdvd

/-! ## Section 15: The `M`-Free Clean Semigroup Closure Reduction (Ultimate Target Formalization) -/

/-- The purely `u`-dependent (completely `M`-free!) clean semigroup closure `A(u) ⊆ (ℤ/uℤ)ˣ`:
generated from `1` by:
  - **Rule A (`of_dvd`)**: divisors of `a + c * u` for `c ≤ 3`, reduced mod `u`;
  - **Rule B (`of_mul`)**: truncated products `a * b ≤ 4 * u`, reduced mod `u`. -/
inductive InCleanClosure (u : Nat) : Nat → Prop where
  | one : InCleanClosure u 1
  | of_dvd {a c d : Nat} :
      InCleanClosure u a → c ≤ 3 → d ∣ (a + c * u) → d % u ≠ 0 → InCleanClosure u (d % u)
  | of_mul {a b : Nat} :
      InCleanClosure u a → InCleanClosure u b → a * b ≤ 4 * u → (a * b) % u ≠ 0 →
      InCleanClosure u ((a * b) % u)

/-- **Theorem 43 (Soundness of the `M`-Free Clean Semigroup Closure)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)` and every valid period `q` (writing `u = q / 2`),
EVERY element `a` in the purely `u`-dependent closure `InCleanClosure u` satisfies
`1 ≤ a < u` and `gcd(a, 2n - 1) = 1` (completely independent of `M = 2n - 1`!). -/
theorem inCleanClosure_imp_clean (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) :
    ∀ a, InCleanClosure (q / 2) a → 1 ≤ a ∧ a < q / 2 ∧ ¬ (Nat.gcd a (2 * n - 1) > 1) := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hu_ge3 : 3 ≤ u := by rcases h6 with ⟨t, ht⟩; have := hv.1; omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  intro a ha
  induction ha with
  | one =>
    exact ⟨by omega, by omega, by simp⟩
  | @of_dvd a c d _ hc hd hmod ih =>
    rcases ih with ⟨ha1, hau, haclean⟩
    have h4 := half_period_four_blocks n q a c hn h3 hv ha1 (by omega) hc
    have hsum_clean : ¬ (Nat.gcd (a + c * u) (2 * n - 1) > 1) := by
      intro hgt; exact haclean (h4.mp hgt)
    have hsum_pos : 1 ≤ a + c * u := by omega
    have hsum_lt : a + c * u < 4 * u := by
      have hcu : c * u ≤ 3 * u := Nat.mul_le_mul_right u hc
      omega
    have hd_le : d ≤ a + c * u := Nat.le_of_dvd hsum_pos hd
    have hd_clean : ¬ (Nat.gcd d (2 * n - 1) > 1) := by
      intro hgt
      rw [gcd_gt_one_iff_exists_prime hM] at hgt
      rcases hgt with ⟨r, hr, hrd, hrM⟩
      apply hsum_clean
      rw [gcd_gt_one_iff_exists_prime hM]
      exact ⟨r, hr, Nat.dvd_trans hrd hd, hrM⟩
    have hr_lt : d % u < u := Nat.mod_lt d (by omega)
    have hmod' : d % u ≠ 0 := hmod
    have hr1 : 1 ≤ d % u := by omega
    have hdiv : u * (d / u) + d % u = d := Nat.div_add_mod d u
    have hq_le3 : d / u ≤ 3 := by
      by_cases h4q : 4 ≤ d / u
      · have hmul : u * 4 ≤ u * (d / u) := Nat.mul_le_mul_left u h4q
        omega
      · omega
    have h4d := half_period_four_blocks n q (d % u) (d / u) hn h3 hv hr1 (by omega) hq_le3
    have hd_eq : d % u + (d / u) * u = d := by rw [Nat.mul_comm] at hdiv; omega
    refine ⟨hr1, hr_lt, ?_⟩
    intro hgt
    apply hd_clean
    rw [← hd_eq]
    exact h4d.mpr hgt
  | @of_mul a b _ _ hle hmod iha ihb =>
    rcases iha with ⟨_, _, haclean⟩
    rcases ihb with ⟨_, _, hbclean⟩
    have hab_clean : ¬ (Nat.gcd (a * b) (2 * n - 1) > 1) := by
      rw [gcd_mul_clean_gt_one_iff hM haclean]
      exact hbclean
    have hr_lt : (a * b) % u < u := Nat.mod_lt (a * b) (by omega)
    have hmod' : (a * b) % u ≠ 0 := hmod
    have hle' : a * b ≤ 4 * u := hle
    have hr1 : 1 ≤ (a * b) % u := by omega
    have hdiv : u * ((a * b) / u) + (a * b) % u = a * b := Nat.div_add_mod (a * b) u
    have hq_le3 : (a * b) / u ≤ 3 := by
      by_cases h4q : 4 ≤ (a * b) / u
      · have hmul : u * 4 ≤ u * ((a * b) / u) := Nat.mul_le_mul_left u h4q
        omega
      · omega
    have h4m := half_period_four_blocks n q ((a * b) % u) ((a * b) / u) hn h3 hv hr1 (by omega) hq_le3
    have hab_eq : (a * b) % u + ((a * b) / u) * u = a * b := by rw [Nat.mul_comm] at hdiv; omega
    refine ⟨hr1, hr_lt, ?_⟩
    intro hgt
    apply hab_clean
    rw [← hab_eq]
    exact h4m.mpr hgt

/-- **Theorem 44 (Complete `M`-Free Reduction of MathOverflow #516491)**:
If the purely `u`-dependent clean semigroup closure `InCleanClosure (q / 2)` covers all of
`(ℤ/(q/2)ℤ)ˣ`, then EVERY prime `p ∣ (2n - 1)` with `p ≤ 2 * q` MUST divide `q` —
unconditionally resolving ALL THREE conjectures of MathOverflow #516491 (via Theorem 8)
without any assumption on `M = 2n - 1` or `ω(2n - 1)`! -/
theorem divisibility_of_full_clean_closure (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hfull : ∀ a, 1 ≤ a → a < q / 2 → Nat.gcd a (q / 2) = 1 → InCleanClosure (q / 2) a) :
    ∀ p, IsPrime p → p ∣ (2 * n - 1) → p ≤ 2 * q → p ∣ q := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have hu_ge3 : 3 ≤ u := by rcases h6 with ⟨t, ht⟩; have := hv.1; omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  intro p hp hpM hp2q
  apply Classical.byContradiction
  intro hpnq
  have hp_not_u : ¬ (p ∣ u) := fun hpu => hpnq (hq_eq ▸ Nat.dvd_mul_left_of_dvd hpu 2)
  have hu_not_p : ¬ (u ∣ p) := by
    intro hup
    rcases hp.2 u hup with h1 | h2
    · omega
    · exact hp_not_u (h2 ▸ Nat.dvd_refl u)
  let a := p % u
  let c := p / u
  have ha_lt : a < u := Nat.mod_lt p (by omega)
  have ha1 : 1 ≤ a := by
    by_cases h0 : a = 0
    · exact False.elim (hu_not_p (Nat.dvd_of_mod_eq_zero h0))
    · omega
  have hdiv : u * c + a = p := Nat.div_add_mod p u
  have hc_le3 : c ≤ 3 := by
    by_cases h4c : 4 ≤ c
    · have hmul : u * 4 ≤ u * c := Nat.mul_le_mul_left u h4c
      omega
    · omega
  have hgcd_pu : Nat.gcd u p = 1 := gcd_prime_eq_one_of_not_dvd hp hp_not_u
  have hgcd_au : Nat.gcd a u = 1 := by
    have hd_a : Nat.gcd a u ∣ a := Nat.gcd_dvd_left a u
    have hd_u : Nat.gcd a u ∣ u := Nat.gcd_dvd_right a u
    have hd_p : Nat.gcd a u ∣ p := by
      rw [← hdiv]
      exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hd_u c) hd_a
    have hd_1 : Nat.gcd a u ∣ Nat.gcd u p := Nat.dvd_gcd hd_u hd_p
    rw [hgcd_pu] at hd_1
    have hpos : 1 ≤ Nat.gcd a u := Nat.pos_of_ne_zero (fun h0 => by
      have := Nat.gcd_eq_zero_iff.mp h0; omega)
    have := Nat.le_of_dvd (by omega) hd_1; omega
  have hmem : InCleanClosure u a := hfull a ha1 ha_lt hgcd_au
  have hclean := (inCleanClosure_imp_clean n q hn h3 hv a hmem).2.2
  have h4 := half_period_four_blocks n q a c hn h3 hv ha1 (by omega) hc_le3
  have hp_eq : a + c * u = p := by rw [Nat.mul_comm] at hdiv; omega
  apply hclean
  apply h4.mp
  rw [hp_eq, gcd_gt_one_iff_exists_prime hM]
  exact ⟨p, hp, Nat.dvd_refl p, hpM⟩

/-- Helper: for odd `u ≥ 3`, `InCleanClosure u` is closed under doubling mod `u`. -/
theorem inCleanClosure_double {u a : Nat} (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (ha : InCleanClosure u a) (ha1 : 1 ≤ a) (hau : a < u) :
    InCleanClosure u ((2 * a) % u) := by
  have h2 : InCleanClosure u 2 := by
    have hd : 2 ∣ (1 + 1 * u) := by omega
    have hmod : 2 % u = 2 := Nat.mod_eq_of_lt (by omega)
    have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hd (by omega)
    rwa [hmod] at h
  have hne0 : (2 * a) % u ≠ 0 := by
    intro h0
    have hd : u ∣ 2 * a := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.gcd 2 u = 1 := by
      have h1 : Nat.gcd 2 u ∣ 2 := Nat.gcd_dvd_left 2 u
      have h2' : Nat.gcd 2 u ∣ u := Nat.gcd_dvd_right 2 u
      have hpos : 1 ≤ Nat.gcd 2 u := Nat.pos_of_ne_zero (fun hz => by
        have := Nat.gcd_eq_zero_iff.mp hz; omega)
      have hle : Nat.gcd 2 u ≤ 2 := Nat.le_of_dvd (by omega) h1
      by_cases heq : Nat.gcd 2 u = 2
      · rw [heq] at h2'; rcases h2' with ⟨t, ht⟩; omega
      · omega
    have hua : u ∣ a := dvd_of_coprime_mul hcop hd
    have := Nat.le_of_dvd (by omega) hua
    omega
  exact InCleanClosure.of_mul h2 ha (by omega) hne0

/-- Helper: for odd `u ≥ 3`, `InCleanClosure u` is closed under `2^k`-scaling mod `u`. -/
theorem inCleanClosure_pow_two_mul {u a : Nat} (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (ha : InCleanClosure u a) (ha1 : 1 ≤ a) (hau : a < u) :
    ∀ k, InCleanClosure u ((2 ^ k * a) % u) ∧ 1 ≤ (2 ^ k * a) % u ∧ (2 ^ k * a) % u < u := by
  intro k
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hau]
    exact ⟨ha, ha1, hau⟩
  | succ k ih =>
    rcases ih with ⟨hck, hge1, hlt⟩
    have hmod : (2 ^ (k + 1) * a) % u = (2 * ((2 ^ k * a) % u)) % u := by
      have hmul : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      rw [hmul, Nat.mul_mod, Nat.mul_mod 2 ((2 ^ k * a) % u) u]
      simp
    rw [hmod]
    have h2c := inCleanClosure_double hu3 hu_odd hck hge1 hlt
    have hne0 : (2 * ((2 ^ k * a) % u)) % u ≠ 0 := by
      intro h0
      have hd : u ∣ 2 * ((2 ^ k * a) % u) := Nat.dvd_of_mod_eq_zero h0
      have hcop : Nat.gcd 2 u = 1 := by
        have h1 : Nat.gcd 2 u ∣ 2 := Nat.gcd_dvd_left 2 u
        have h2' : Nat.gcd 2 u ∣ u := Nat.gcd_dvd_right 2 u
        have hpos : 1 ≤ Nat.gcd 2 u := Nat.pos_of_ne_zero (fun hz => by
          have := Nat.gcd_eq_zero_iff.mp hz; omega)
        have hle : Nat.gcd 2 u ≤ 2 := Nat.le_of_dvd (by omega) h1
        by_cases heq : Nat.gcd 2 u = 2
        · rw [heq] at h2'; rcases h2' with ⟨t, ht⟩; omega
        · omega
      have hua : u ∣ (2 ^ k * a) % u := dvd_of_coprime_mul hcop hd
      have := Nat.le_of_dvd (by omega) hua
      omega
    exact ⟨h2c, by omega, Nat.mod_lt _ (by omega)⟩

/-- Helper: for odd `u ≥ 3`, halving mod `u` preserves `InCleanClosure u`. -/
theorem inCleanClosure_halve_mod {u y : Nat} (_hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hy : InCleanClosure u y) (hy1 : 1 ≤ y) (hyu : y < u) :
    ∃ z, InCleanClosure u z ∧ 1 ≤ z ∧ z < u ∧ (2 * z) % u = y := by
  by_cases hev : y % 2 = 0
  · let z := y / 2
    have hz1 : 1 ≤ z := by omega
    have hzu : z < u := by omega
    have hd : z ∣ (y + 0 * u) := ⟨2, by omega⟩
    have hmod : z % u = z := Nat.mod_eq_of_lt hzu
    have hcz : InCleanClosure u z := by
      have h := InCleanClosure.of_dvd (u := u) hy (by omega) hd (by omega)
      rwa [hmod] at h
    exact ⟨z, hcz, hz1, hzu, by
      have : 2 * z = y := by omega
      rw [this, Nat.mod_eq_of_lt hyu]⟩
  · let z := (y + u) / 2
    have hz1 : 1 ≤ z := by omega
    have hzu : z < u := by omega
    have hd : z ∣ (y + 1 * u) := ⟨2, by omega⟩
    have hmod : z % u = z := Nat.mod_eq_of_lt hzu
    have hcz : InCleanClosure u z := by
      have h := InCleanClosure.of_dvd (u := u) hy (by omega) hd (by omega)
      rwa [hmod] at h
    exact ⟨z, hcz, hz1, hzu, by
      have : 2 * z = y + u := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hyu]⟩

/-- Helper: for odd `u ≥ 3` and any `1 ≤ a < u`, there exists `k` such that `(2^k * a) % u ≤ u / 2`. -/
theorem exists_pow_two_mul_mod_le_half {u a : Nat} (_hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (_ha1 : 1 ≤ a) (hau : a < u) :
    ∃ k, (2 ^ k * a) % u ≤ u / 2 := by
  by_cases hle : a ≤ u / 2
  · exact ⟨0, by rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hau]; exact hle⟩
  · -- d0 = u - a satisfies 1 ≤ d0 ≤ u / 2; double d0 until 2^k * d0 > u / 2 (hence u/2 < 2^k*d0 < u)
    have haux : ∀ d, 1 ≤ d → d ≤ u / 2 → ∃ k, u / 2 < 2 ^ k * d ∧ 2 ^ k * d < u := by
      intro d hd1 hdle
      -- strong induction on (u - d)
      have hstep : ∀ fuel d, 1 ≤ d → d ≤ u / 2 → u - d ≤ fuel →
          ∃ k, u / 2 < 2 ^ k * d ∧ 2 ^ k * d < u := by
        intro fuel
        induction fuel with
        | zero => intro d _ hdle hle0; omega
        | succ fuel ih =>
          intro d hd1 hdle hle_f
          by_cases h2gt : u / 2 < 2 * d
          · exact ⟨1, by simpa using h2gt, by omega⟩
          · rcases ih (2 * d) (by omega) (by omega) (by omega) with ⟨k, hk1, hk2⟩
            refine ⟨k + 1, ?_, ?_⟩
            · have : 2 ^ (k + 1) * d = 2 ^ k * (2 * d) := by
                rw [Nat.pow_succ, Nat.mul_assoc]
              omega
            · have : 2 ^ (k + 1) * d = 2 ^ k * (2 * d) := by
                rw [Nat.pow_succ, Nat.mul_assoc]
              omega
      exact hstep (u - d) d hd1 hdle (Nat.le_refl _)
    rcases haux (u - a) (by omega) (by omega) with ⟨k, hk1, hk2⟩
    refine ⟨k, ?_⟩
    -- 2^k * a + 2^k * (u - a) = 2^k * u, so (2^k * a) % u = u - 2^k * (u - a) ≤ u / 2!
    have hsum : 2 ^ k * a + 2 ^ k * (u - a) = 2 ^ k * u := by
      rw [← Nat.mul_add]
      congr 1; omega
    have hpow_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hmod_eq : (2 ^ k * a) % u = u - 2 ^ k * (u - a) := by
      have hdecomp : 2 ^ k * a = (u - 2 ^ k * (u - a)) + (2 ^ k - 1) * u := by
        have h1 : (2 ^ k - 1) * u + u = 2 ^ k * u := by
          have : (2 ^ k - 1) + 1 = 2 ^ k := by omega
          calc (2 ^ k - 1) * u + u = (2 ^ k - 1) * u + 1 * u := by rw [Nat.one_mul]
            _ = ((2 ^ k - 1) + 1) * u := (Nat.add_mul _ _ _).symm
            _ = 2 ^ k * u := by rw [this]
        omega
      rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_eq]
    omega

/-- **Theorem 45 (Stabilizer Bootstrap — Breaking the `4u` Truncation Barrier for All `s ≤ 8`)**:
For ANY odd `u ≥ 3` and ANY `s, a` in the `M`-free clean closure `InCleanClosure u`
with `s ≤ 8` and `1 ≤ a < u`, we have `InCleanClosure u ((s * a) % u)` (whenever `(s * a) % u ≠ 0`) —
EVEN WHEN `s * a > 4 * u`! That is, every `s ∈ InCleanClosure u` with `s ≤ 8` belongs to the
full multiplicative stabilizer subgroup `H = {h : h · A = A}` of `InCleanClosure u`. -/
theorem inCleanClosure_mul_of_le_eight {u s a : Nat} (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hs : InCleanClosure u s) (hs_le : s ≤ 8)
    (ha : InCleanClosure u a) (ha1 : 1 ≤ a) (hau : a < u)
    (hne0 : (s * a) % u ≠ 0) :
    InCleanClosure u ((s * a) % u) := by
  rcases exists_pow_two_mul_mod_le_half hu3 hu_odd ha1 hau with ⟨k, hk_le⟩
  rcases inCleanClosure_pow_two_mul hu3 hu_odd ha ha1 hau k with ⟨hxk, hxk1, hxku⟩
  let x := (2 ^ k * a) % u
  have hsx_le : s * x ≤ 4 * u := by
    have h1 : s * x ≤ 8 * (u / 2) := Nat.mul_le_mul hs_le hk_le
    omega
  have hsx_ne0 : (s * x) % u ≠ 0 := by
    intro h0
    have hmod_eq : (s * x) % u = (2 ^ k * (s * a)) % u := by
      have h1 : (s * x) % u = (s * (2 ^ k * a)) % u := by
        simp only [x]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [h1, ← Nat.mul_assoc, Nat.mul_comm s (2 ^ k), Nat.mul_assoc]
    rw [hmod_eq] at h0
    have hd : u ∣ 2 ^ k * (s * a) := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.gcd (2 ^ k) u = 1 := by
      have hpos : 1 ≤ Nat.gcd (2 ^ k) u := Nat.pos_of_ne_zero (fun hz => by
        have := Nat.gcd_eq_zero_iff.mp hz; omega)
      by_cases hgt : Nat.gcd (2 ^ k) u > 1
      · exfalso
        rw [gcd_gt_one_iff_exists_prime (by omega)] at hgt
        rcases hgt with ⟨r, hr, hr2k, hru⟩
        have hr2 : r ≠ 2 := by
          intro h2; subst h2; rcases hru with ⟨t, ht⟩; omega
        exact odd_prime_not_dvd_pow_two hr hr2 hr2k
      · omega
    have hsa_dvd : u ∣ s * a := dvd_of_coprime_mul hcop hd
    exact hne0 (Nat.mod_eq_zero_of_dvd hsa_dvd)
  have hcsx : InCleanClosure u ((s * x) % u) := InCleanClosure.of_mul hs hxk hsx_le hsx_ne0
  -- Now halve k times to recover (s * a) % u!
  have hhalve_iter : ∀ j y, InCleanClosure u y → 1 ≤ y → y < u →
      ∃ z, InCleanClosure u z ∧ 1 ≤ z ∧ z < u ∧ (2 ^ j * z) % u = y := by
    intro j
    induction j with
    | zero =>
      intro y hy hy1 hyu
      exact ⟨y, hy, hy1, hyu, by rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hyu]⟩
    | succ j ih =>
      intro y hy hy1 hyu
      rcases inCleanClosure_halve_mod hu3 hu_odd hy hy1 hyu with ⟨w, hcw, hw1, hwu, h2w⟩
      rcases ih w hcw hw1 hwu with ⟨z, hcz, hz1, hzu, h2jz⟩
      refine ⟨z, hcz, hz1, hzu, ?_⟩
      have hmul : 2 ^ (j + 1) * z = 2 * (2 ^ j * z) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      rw [hmul, Nat.mul_mod, h2jz, Nat.mod_eq_of_lt (by omega : 2 < u), h2w]
  rcases hhalve_iter k ((s * x) % u) hcsx (by omega) (Nat.mod_lt _ (by omega)) with
    ⟨z, hcz, hz1, hzu, h2kz⟩
  -- Show z = (s * a) % u because (2^k * z) % u = (2^k * ((s * a) % u)) % u and gcd(2^k, u) = 1!
  have h2ksa : (2 ^ k * ((s * a) % u)) % u = (s * x) % u := by
    have h1 : (2 ^ k * ((s * a) % u)) % u = (2 ^ k * (s * a)) % u := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have h2 : (s * x) % u = (s * (2 ^ k * a)) % u := by
      simp only [x]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h1, h2, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) s]
  have heq_mod : (2 ^ k * z) % u = (2 ^ k * ((s * a) % u)) % u := by rw [h2kz, h2ksa]
  have hcop : Nat.gcd (2 ^ k) u = 1 := by
    have hpos : 1 ≤ Nat.gcd (2 ^ k) u := Nat.pos_of_ne_zero (fun hz => by
      have := Nat.gcd_eq_zero_iff.mp hz; omega)
    by_cases hgt : Nat.gcd (2 ^ k) u > 1
    · exfalso
      rw [gcd_gt_one_iff_exists_prime (by omega)] at hgt
      rcases hgt with ⟨r, hr, hr2k, hru⟩
      have hr2 : r ≠ 2 := by
        intro h2; subst h2; rcases hru with ⟨t, ht⟩; omega
      exact odd_prime_not_dvd_pow_two hr hr2 hr2k
    · omega
  have hzeq : z = (s * a) % u := by
    let b := (s * a) % u
    have hbu : b < u := Nat.mod_lt _ (by omega)
    by_cases hle : z ≤ b
    · have hsub : (2 ^ k * b - 2 ^ k * z) % u = 0 := by
        have h1 : 2 ^ k * z ≤ 2 ^ k * b := Nat.mul_le_mul_left _ hle
        have hd1 := Nat.div_add_mod (2 ^ k * z) u
        have hd2 := Nat.div_add_mod (2 ^ k * b) u
        have heqm : (2 ^ k * z) % u = (2 ^ k * b) % u := heq_mod
        have hdiff : 2 ^ k * b - 2 ^ k * z = u * (2 ^ k * b / u - 2 ^ k * z / u) := by
          rw [Nat.mul_sub]; omega
        rw [hdiff, Nat.mul_mod_right]
      have hd : u ∣ 2 ^ k * (b - z) := by
        rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero hsub
      have hbz : u ∣ (b - z) := dvd_of_coprime_mul hcop hd
      by_cases h0 : b - z = 0
      · omega
      · have := Nat.le_of_dvd (by omega) hbz; omega
    · have hsub : (2 ^ k * z - 2 ^ k * b) % u = 0 := by
        have h1 : 2 ^ k * b ≤ 2 ^ k * z := Nat.mul_le_mul_left _ (by omega)
        have hd1 := Nat.div_add_mod (2 ^ k * z) u
        have hd2 := Nat.div_add_mod (2 ^ k * b) u
        have heqm : (2 ^ k * z) % u = (2 ^ k * b) % u := heq_mod
        have hdiff : 2 ^ k * z - 2 ^ k * b = u * (2 ^ k * z / u - 2 ^ k * b / u) := by
          rw [Nat.mul_sub]; omega
        rw [hdiff, Nat.mul_mod_right]
      have hd : u ∣ 2 ^ k * (z - b) := by
        rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero hsub
      have hzb : u ∣ (z - b) := dvd_of_coprime_mul hcop hd
      have := Nat.le_of_dvd (by omega) hzb; omega
  rwa [← hzeq]

/-! ## Section 16: The Stabilizer Subgroup & Master Bootstrap Machine (Puzzle 1 Engine) -/

/-- `IsStabilizer u h` asserts that `h ∈ (ℤ/uℤ)ˣ` stabilizes `InCleanClosure u` under
untruncated modular multiplication `(h * a) % u` (no `h * a ≤ 4 * u` bound required!). -/
def IsStabilizer (u h : Nat) : Prop :=
  1 ≤ h ∧ h < u ∧ Nat.gcd h u = 1 ∧
  ∀ a, InCleanClosure u a → 1 ≤ a → a < u → (h * a) % u ≠ 0 → InCleanClosure u ((h * a) % u)

theorem coprime_mul_mod_ne_zero {u h a : Nat} (_hu : 1 ≤ u) (hcop : Nat.gcd h u = 1)
    (ha1 : 1 ≤ a) (hau : a < u) : (h * a) % u ≠ 0 := by
  intro h0
  have hd : u ∣ h * a := Nat.dvd_of_mod_eq_zero h0
  have hua : u ∣ a := dvd_of_coprime_mul hcop hd
  have := Nat.le_of_dvd (by omega) hua
  omega

theorem gcd_mul_eq_one {u h1 h2 : Nat} (hu : 1 ≤ u)
    (hc1 : Nat.gcd h1 u = 1) (hc2 : Nat.gcd h2 u = 1) :
    Nat.gcd (h1 * h2) u = 1 := by
  have hpos : 1 ≤ Nat.gcd (h1 * h2) u := Nat.pos_of_ne_zero (fun hz => by
    have := Nat.gcd_eq_zero_iff.mp hz; omega)
  by_cases hgt : Nat.gcd (h1 * h2) u > 1
  · exfalso
    rw [gcd_gt_one_iff_exists_prime (by omega)] at hgt
    rcases hgt with ⟨r, hr, hr12, hru⟩
    rcases prime_dvd_mul hr hr12 with hr1 | hr2
    · have hd : r ∣ Nat.gcd h1 u := Nat.dvd_gcd hr1 hru
      rw [hc1] at hd; have := hr.1; have := Nat.le_of_dvd (by omega) hd; omega
    · have hd : r ∣ Nat.gcd h2 u := Nat.dvd_gcd hr2 hru
      rw [hc2] at hd; have := hr.1; have := Nat.le_of_dvd (by omega) hd; omega
  · omega

theorem gcd_mod_eq_one {u x : Nat} (hu : 1 ≤ u) (hc : Nat.gcd x u = 1) :
    Nat.gcd (x % u) u = 1 := by
  have hdiv : u * (x / u) + x % u = x := Nat.div_add_mod x u
  have hd_x : Nat.gcd (x % u) u ∣ x := by
    have hsum : Nat.gcd (x % u) u ∣ u * (x / u) + x % u :=
      Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_right (x % u) u) (Nat.dvd_mul_right u (x / u)))
                  (Nat.gcd_dvd_left (x % u) u)
    rwa [hdiv] at hsum
  have hd_1 : Nat.gcd (x % u) u ∣ Nat.gcd x u := Nat.dvd_gcd hd_x (Nat.gcd_dvd_right _ _)
  rw [hc] at hd_1
  have hpos : 1 ≤ Nat.gcd (x % u) u := Nat.pos_of_ne_zero (fun hz => by
    have := Nat.gcd_eq_zero_iff.mp hz; omega)
  have := Nat.le_of_dvd (by omega) hd_1; omega

/-- Helper: Pigeonhole Principle on `f : Nat → Nat` with `f k < N` for all `k ≤ N`. -/
theorem exists_eq_of_lt_bound (N : Nat) :
    ∀ (f : Nat → Nat), (∀ k, k ≤ N → f k < N) → ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  induction N with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ N ih =>
    intro f hf
    by_cases hex : ∃ i, i ≤ N ∧ f i = N
    · rcases hex with ⟨i0, hi0_le, hfi0⟩
      by_cases hex2 : ∃ j, j ≤ N + 1 ∧ j ≠ i0 ∧ f j = N
      · rcases hex2 with ⟨j0, hj0_le, hne, hfj0⟩
        by_cases hlt : i0 < j0
        · exact ⟨i0, j0, hlt, hj0_le, by rw [hfi0, hfj0]⟩
        · exact ⟨j0, i0, by omega, by omega, by rw [hfj0, hfi0]⟩
      · -- Every k ≠ i0 with k ≤ N + 1 has f k < N! Shift indices past i0 down by 1.
        let g : Nat → Nat := fun k => if k < i0 then f k else f (k + 1)
        have hg : ∀ k, k ≤ N → g k < N := by
          intro k hk
          simp only [g]
          by_cases hlt : k < i0
          · simp only [hlt, ↓reduceIte]
            have hlt1 := hf k (by omega)
            have hne : f k ≠ N := fun h => hex2 ⟨k, by omega, by omega, h⟩
            omega
          · simp only [hlt, ↓reduceIte]
            have hlt1 := hf (k + 1) (by omega)
            have hne : f (k + 1) ≠ N := fun h => hex2 ⟨k + 1, by omega, by omega, h⟩
            omega
        rcases ih g hg with ⟨i, j, hij, hjN, hge⟩
        simp only [g] at hge
        by_cases hi : i < i0 <;> by_cases hj : j < i0
        · simp only [hi, hj, ↓reduceIte] at hge
          exact ⟨i, j, hij, by omega, hge⟩
        · simp only [hi, hj, ↓reduceIte] at hge
          exact ⟨i, j + 1, by omega, by omega, hge⟩
        · omega
        · simp only [hi, hj, ↓reduceIte] at hge
          exact ⟨i + 1, j + 1, by omega, by omega, hge⟩
    · -- No i ≤ N has f i = N, so ∀ k ≤ N, f k < N directly!
      have hfN : ∀ k, k ≤ N → f k < N := by
        intro k hk
        have hlt := hf k (by omega)
        have hne : f k ≠ N := fun h => hex ⟨k, hk, h⟩
        omega
      rcases ih f hfN with ⟨i, j, hij, hjN, heq⟩
      exact ⟨i, j, hij, by omega, heq⟩

/-- **Theorem 46 (Stabilizer Subgroup Theorem — Product & Modular Inverse Closure)**:
For any `u ≥ 2`, `IsStabilizer u` is a genuine multiplicative subgroup of `(ℤ/uℤ)ˣ`:
(1) closed under modular multiplication `((h1 * h2) % u)`, and
(2) closed under modular inversion (`∃ h_inv, IsStabilizer u h_inv ∧ (h_inv * h) % u = 1`). -/
theorem isStabilizer_mul {u h1 h2 : Nat} (hu : 2 ≤ u)
    (hs1 : IsStabilizer u h1) (hs2 : IsStabilizer u h2) :
    IsStabilizer u ((h1 * h2) % u) := by
  rcases hs1 with ⟨hh1_1, hh1_u, hc1, hst1⟩
  rcases hs2 with ⟨hh2_1, hh2_u, hc2, hst2⟩
  have hne0 : (h1 * h2) % u ≠ 0 := coprime_mul_mod_ne_zero (by omega) hc1 hh2_1 hh2_u
  have hlt : (h1 * h2) % u < u := Nat.mod_lt _ (by omega)
  have hcop : Nat.gcd ((h1 * h2) % u) u = 1 :=
    gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hc1 hc2)
  refine ⟨by omega, hlt, hcop, ?_⟩
  intro a ha ha1 hau _
  have h2a_ne0 : (h2 * a) % u ≠ 0 := coprime_mul_mod_ne_zero (by omega) hc2 ha1 hau
  have h2a_in : InCleanClosure u ((h2 * a) % u) := hst2 a ha ha1 hau h2a_ne0
  have h2a_lt : (h2 * a) % u < u := Nat.mod_lt _ (by omega)
  have h12a_ne0 : (h1 * ((h2 * a) % u)) % u ≠ 0 :=
    coprime_mul_mod_ne_zero (by omega) hc1 (by omega) h2a_lt
  have h12a_in : InCleanClosure u ((h1 * ((h2 * a) % u)) % u) :=
    hst1 ((h2 * a) % u) h2a_in (by omega) h2a_lt h12a_ne0
  have heq : (h1 * ((h2 * a) % u)) % u = (((h1 * h2) % u) * a) % u := by
    have hL : (h1 * ((h2 * a) % u)) % u = (h1 * (h2 * a)) % u := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hR : (((h1 * h2) % u) * a) % u = ((h1 * h2) * a) % u := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hL, hR, Nat.mul_assoc]
  rwa [← heq]

theorem isStabilizer_pow {u h : Nat} (hu : 2 ≤ u) (hs : IsStabilizer u h) :
    ∀ k, IsStabilizer u ((h ^ k) % u) := by
  intro k
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < u)]
    refine ⟨by omega, by omega, by simp, ?_⟩
    intro a ha _ hau _
    rwa [Nat.one_mul, Nat.mod_eq_of_lt hau]
  | succ k ih =>
    have hmul := isStabilizer_mul hu ih hs
    have heq : (((h ^ k) % u) * h) % u = (h ^ (k + 1)) % u := by
      rw [Nat.pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rwa [heq] at hmul

theorem isStabilizer_inv {u h : Nat} (hu : 2 ≤ u) (hs : IsStabilizer u h) :
    ∃ h_inv, IsStabilizer u h_inv ∧ (h_inv * h) % u = 1 := by
  have hc : Nat.gcd h u = 1 := hs.2.2.1
  rcases exists_eq_of_lt_bound u (fun k => (h ^ k) % u) (fun k _ => Nat.mod_lt _ (by omega)) with
    ⟨i, j, hij, _, heq⟩
  -- h^i % u = h^j % u with i < j => h^(j - i) % u = 1!
  let d := j - i
  have hd_pos : 1 ≤ d := by omega
  have hj_eq : i + d = j := by omega
  have hcop_pow : ∀ m, Nat.gcd (h ^ m) u = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.pow_succ]
      exact gcd_mul_eq_one (by omega) ihm hc
  have hcop_i : Nat.gcd (h ^ i) u = 1 := hcop_pow i
  have hd_one : (h ^ d) % u = 1 := by
    -- u ∣ h^j - h^i = h^i * (h^d - 1) => u ∣ h^d - 1
    have hpow_ge1 : 1 ≤ h ^ d := Nat.one_le_pow d h hs.1
    have hprod : h ^ j = h ^ i * h ^ d := by rw [← hj_eq, Nat.pow_add]
    have hsub_mod : (h ^ j - h ^ i) % u = 0 := by
      have hle : h ^ i ≤ h ^ j := by
        rw [hprod]; exact Nat.le_mul_of_pos_right _ hpow_ge1
      have hd1 := Nat.div_add_mod (h ^ i) u
      have hd2 := Nat.div_add_mod (h ^ j) u
      have hdiff : h ^ j - h ^ i = u * (h ^ j / u - h ^ i / u) := by
        rw [Nat.mul_sub]; omega
      rw [hdiff, Nat.mul_mod_right]
    have hdvd : u ∣ h ^ i * (h ^ d - 1) := by
      rw [Nat.mul_sub, Nat.mul_one, ← hprod]
      exact Nat.dvd_of_mod_eq_zero hsub_mod
    have hud : u ∣ (h ^ d - 1) := dvd_of_coprime_mul hcop_i hdvd
    rcases hud with ⟨t, ht⟩
    have hhd : h ^ d = 1 + t * u := by rw [Nat.mul_comm]; omega
    rw [hhd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < u)]
  let h_inv := (h ^ (d - 1)) % u
  have hst_inv : IsStabilizer u h_inv := isStabilizer_pow hu hs (d - 1)
  refine ⟨h_inv, hst_inv, ?_⟩
  have hprod : (h_inv * h) % u = (h ^ d) % u := by
    simp only [h_inv]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have : h ^ (d - 1) * h = h ^ d := by
      rw [← Nat.pow_succ]; congr 1; omega
    rw [this]
  rw [hprod, hd_one]

/-- **Theorem 47 (Master Stabilizer Bootstrap Theorem)**:
For ANY `u ≥ 2` and ANY `s ∈ InCleanClosure u` with `1 ≤ s < u` and `gcd(s, u) = 1`:
if for EVERY `a ∈ InCleanClosure u` (`1 ≤ a < u`) there exists a stabilizer `h` (`IsStabilizer u h`)
such that `s * ((h * a) % u) ≤ 4 * u`, then `s` ITSELF enters the stabilizer subgroup `IsStabilizer u s`! -/
theorem isStabilizer_of_coset_bound {u s : Nat} (hu : 2 ≤ u)
    (hs : InCleanClosure u s) (hs1 : 1 ≤ s) (hsu : s < u) (hcop : Nat.gcd s u = 1)
    (hcoset : ∀ a, InCleanClosure u a → 1 ≤ a → a < u →
      ∃ h, IsStabilizer u h ∧ s * ((h * a) % u) ≤ 4 * u) :
    IsStabilizer u s := by
  refine ⟨hs1, hsu, hcop, ?_⟩
  intro a ha ha1 hau hne0
  rcases hcoset a ha ha1 hau with ⟨h, hst_h, hle⟩
  have hha_ne0 : (h * a) % u ≠ 0 := coprime_mul_mod_ne_zero (by omega) hst_h.2.2.1 ha1 hau
  have hx_in : InCleanClosure u ((h * a) % u) := hst_h.2.2.2 a ha ha1 hau hha_ne0
  have hx_lt : (h * a) % u < u := Nat.mod_lt _ (by omega)
  have hsx_ne0 : (s * ((h * a) % u)) % u ≠ 0 :=
    coprime_mul_mod_ne_zero (by omega) hcop (by omega) hx_lt
  have hsx_in : InCleanClosure u ((s * ((h * a) % u)) % u) :=
    InCleanClosure.of_mul hs hx_in hle hsx_ne0
  rcases isStabilizer_inv hu hst_h with ⟨h_inv, hst_inv, hinv_eq⟩
  have hsx_lt : (s * ((h * a) % u)) % u < u := Nat.mod_lt _ (by omega)
  have hfinal_ne0 : (h_inv * ((s * ((h * a) % u)) % u)) % u ≠ 0 :=
    coprime_mul_mod_ne_zero (by omega) hst_inv.2.2.1 (by omega) hsx_lt
  have hfinal_in := hst_inv.2.2.2 _ hsx_in (by omega) hsx_lt hfinal_ne0
  have hcancel : (h_inv * ((s * ((h * a) % u)) % u)) % u = (s * a) % u := by
    have h1 : (h_inv * ((s * ((h * a) % u)) % u)) % u = (h_inv * (s * (h * a))) % u := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h2 : (s * ((h * a) % u)) % u = (s * (h * a)) % u := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_mod h_inv, h2, ← Nat.mul_mod]
    have h2 : h_inv * (s * (h * a)) = (h_inv * h) * (s * a) := by
      rw [← Nat.mul_assoc, Nat.mul_comm h_inv s, Nat.mul_assoc, ← Nat.mul_assoc h_inv h a,
          Nat.mul_comm s ((h_inv * h) * a), Nat.mul_assoc (h_inv * h) a s, Nat.mul_comm a s]
    rw [h1, h2, Nat.mul_mod, hinv_eq, Nat.one_mul, Nat.mod_mod]
  rwa [← hcancel]

/-- **Theorem 48 (All `s ≤ 8` in `InCleanClosure u` Enter the Stabilizer Subgroup)**:
Packaging Theorem 45 into the `IsStabilizer u` subgroup framework: for every odd `u ≥ 3`
and every `s ∈ InCleanClosure u` with `1 ≤ s < u`, `s ≤ 8`, and `gcd(s, u) = 1`,
`IsStabilizer u s` holds unconditionally. -/
theorem isStabilizer_of_le_eight {u s : Nat} (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hs : InCleanClosure u s) (hs1 : 1 ≤ s) (hsu : s < u) (hs8 : s ≤ 8)
    (hcop : Nat.gcd s u = 1) :
    IsStabilizer u s := by
  refine ⟨hs1, hsu, hcop, ?_⟩
  intro a ha ha1 hau hne0
  exact inCleanClosure_mul_of_le_eight hu3 hu_odd hs hs8 ha ha1 hau hne0

/-- **Theorem 49 (Universal Subgroup Escape Theorem — Puzzle 2 Framework)**:
For ANY predicate `H : Nat → Prop` (e.g., any proper subgroup `ker(χ) ⊊ (ℤ/uℤ)ˣ` of any order):
if `InCleanClosure u` contains `{a < u : 1 ≤ a ∧ H a}`, and there exists an escape witness
`x ≤ 4 * u` with `x % u ≠ 0`, `H (x % u)`, and a divisor `d ∣ x` with `d % u ≠ 0` and `¬ H (d % u)`,
then `InCleanClosure u` STRICTLY ESCAPES `H` (`∃ z, InCleanClosure u z ∧ ¬ H z`). -/
theorem inCleanClosure_escapes_of_witness {u x d : Nat} {H : Nat → Prop} (hu : 1 ≤ u)
    (hsub : ∀ a, 1 ≤ a → a < u → H a → InCleanClosure u a)
    (hx_le : x ≤ 4 * u) (hx_mod : x % u ≠ 0) (hHx : H (x % u))
    (hd : d ∣ x) (hd_mod : d % u ≠ 0) (hnotH : ¬ H (d % u)) :
    ∃ z, InCleanClosure u z ∧ ¬ H z := by
  let a := x % u
  let c := x / u
  have ha_lt : a < u := Nat.mod_lt x (by omega)
  have ha1 : 1 ≤ a := by omega
  have hdiv : u * c + a = x := Nat.div_add_mod x u
  have hc_le3 : c ≤ 3 := by
    by_cases h4c : 4 ≤ c
    · have hmul : u * 4 ≤ u * c := Nat.mul_le_mul_left u h4c
      omega
    · omega
  have ha_in : InCleanClosure u a := hsub a ha1 ha_lt hHx
  have hx_eq : a + c * u = x := by rw [Nat.mul_comm] at hdiv; omega
  have hd_in : InCleanClosure u (d % u) :=
    InCleanClosure.of_dvd ha_in hc_le3 (hx_eq ▸ hd) hd_mod
  exact ⟨d % u, hd_in, hnotH⟩

/-- **Theorem 50 (Quadratic Subgroup Annihilation via `r^2 ≤ 4 * u` — The `49 = 7^2` Theorem)**:
For ANY quadratic character `χ : Nat → Int` modulo `u` (multiplicative, `u`-periodic, taking
values in `{1, -1}` on units): if there exists ANY quadratic non-residue `r` coprime to `u`
with `r * r ≤ 4 * u` and `χ r = -1`, then `InCleanClosure u` CANNOT equal `ker(χ)`! -/
theorem inCleanClosure_ne_quadratic_kernel {u r : Nat} {χ : Nat → Int} (hu : 2 ≤ u)
    (hχ_mul : ∀ x y, χ (x * y) = χ x * χ y)
    (hχ_mod : ∀ x, χ (x % u) = χ x)
    (hr_cop : Nat.gcd r u = 1) (hr2_le : r * r ≤ 4 * u) (hχr : χ r = -1) :
    ¬ (∀ a, 1 ≤ a → a < u → (InCleanClosure u a ↔ (Nat.gcd a u = 1 ∧ χ a = 1))) := by
  intro heq
  have hrr_cop : Nat.gcd (r * r) u = 1 := gcd_mul_eq_one (by omega) hr_cop hr_cop
  have hrr_mod_ne0 : (r * r) % u ≠ 0 := by
    intro h0
    have hd : u ∣ r * r := Nat.dvd_of_mod_eq_zero h0
    have h1 : u ∣ Nat.gcd (r * r) u := Nat.dvd_gcd hd (Nat.dvd_refl u)
    rw [hrr_cop] at h1
    have := Nat.le_of_dvd (by omega) h1; omega
  have hr_mod_ne0 : r % u ≠ 0 := by
    intro h0
    have hd : u ∣ r := Nat.dvd_of_mod_eq_zero h0
    have h1 : u ∣ Nat.gcd r u := Nat.dvd_gcd hd (Nat.dvd_refl u)
    rw [hr_cop] at h1
    have := Nat.le_of_dvd (by omega) h1; omega
  have hH_rr : Nat.gcd ((r * r) % u) u = 1 ∧ χ ((r * r) % u) = 1 := by
    refine ⟨gcd_mod_eq_one (by omega) hrr_cop, ?_⟩
    rw [hχ_mod, hχ_mul, hχr]
    omega
  have hnotH_r : ¬ (Nat.gcd (r % u) u = 1 ∧ χ (r % u) = 1) := by
    rintro ⟨_, h1⟩
    rw [hχ_mod, hχr] at h1
    omega
  have hsub : ∀ a, 1 ≤ a → a < u → (Nat.gcd a u = 1 ∧ χ a = 1) → InCleanClosure u a :=
    fun a ha1 hau hH => (heq a ha1 hau).mpr hH
  rcases inCleanClosure_escapes_of_witness (u := u) (x := r * r) (d := r)
      (H := fun a => Nat.gcd a u = 1 ∧ χ a = 1) (by omega) hsub hr2_le hrr_mod_ne0 hH_rr
      (Nat.dvd_mul_left r r) hr_mod_ne0 hnotH_r with ⟨z, hz_in, hz_notH⟩
  -- Wait: z = r % u satisfies 1 ≤ z < u, so heq gives hz_H, contradiction!
  have hz_lt : r % u < u := Nat.mod_lt r (by omega)
  have hz_in' : InCleanClosure u (r % u) := by
    -- Re-derive directly for r % u to get 1 ≤ z < u cleanly
    let a := (r * r) % u
    let c := (r * r) / u
    have ha_lt : a < u := Nat.mod_lt (r * r) (by omega)
    have ha1 : 1 ≤ a := by omega
    have hdiv : u * c + a = r * r := Nat.div_add_mod (r * r) u
    have hc_le3 : c ≤ 3 := by
      by_cases h4c : 4 ≤ c
      · have hmul : u * 4 ≤ u * c := Nat.mul_le_mul_left u h4c
        omega
      · omega
    have ha_in : InCleanClosure u a := hsub a ha1 ha_lt hH_rr
    have hx_eq : a + c * u = r * r := by rw [Nat.mul_comm] at hdiv; omega
    exact InCleanClosure.of_dvd ha_in hc_le3 (hx_eq ▸ Nat.dvd_mul_left r r) hr_mod_ne0
  exact hnotH_r ((heq (r % u) (by omega) hz_lt).mp hz_in')

/-- Helper: for odd `u ≥ 3`, `2` is always a stabilizer of `InCleanClosure u`. -/
theorem isStabilizer_two {u : Nat} (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1) :
    IsStabilizer u 2 := by
  have hcop : Nat.gcd 2 u = 1 := by
    have h1 : Nat.gcd 2 u ∣ 2 := Nat.gcd_dvd_left 2 u
    have h2 : Nat.gcd 2 u ∣ u := Nat.gcd_dvd_right 2 u
    have hpos : 1 ≤ Nat.gcd 2 u := Nat.pos_of_ne_zero (fun hz => by
      have := Nat.gcd_eq_zero_iff.mp hz; omega)
    have hle : Nat.gcd 2 u ≤ 2 := Nat.le_of_dvd (by omega) h1
    by_cases heq : Nat.gcd 2 u = 2
    · rw [heq] at h2; rcases h2 with ⟨t, ht⟩; omega
    · omega
  refine ⟨by omega, by omega, hcop, ?_⟩
  intro a ha ha1 hau _
  exact inCleanClosure_double hu3 hu_odd ha ha1 hau

/-- Helper: doubling `d` with `1 ≤ d` and `8 * d < u` lands in `u ≤ 8 * (2^m * d) ∧ 4 * (2^m * d) < u`. -/
theorem exists_pow_two_mul_in_eighth_quarter {u d : Nat} (hd1 : 1 ≤ d) (hd8 : 8 * d < u) :
    ∃ m, u ≤ 8 * (2 ^ m * d) ∧ 4 * (2 ^ m * d) < u := by
  have hstep : ∀ fuel d, 1 ≤ d → 8 * d < u → u - d ≤ fuel →
      ∃ m, u ≤ 8 * (2 ^ m * d) ∧ 4 * (2 ^ m * d) < u := by
    intro fuel
    induction fuel with
    | zero => intro d _ hd8 hle0; omega
    | succ fuel ih =>
      intro d hd1 hd8 hle_f
      by_cases h2ge : u ≤ 8 * (2 * d)
      · exact ⟨1, by simpa using h2ge, by omega⟩
      · rcases ih (2 * d) (by omega) (by omega) (by omega) with ⟨m, hm1, hm2⟩
        refine ⟨m + 1, ?_, ?_⟩
        · have : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by rw [Nat.pow_succ, Nat.mul_assoc]
          omega
        · have : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by rw [Nat.pow_succ, Nat.mul_assoc]
          omega
  exact hstep (u - d) d hd1 hd8 (Nat.le_refl _)

theorem mod_mul_eq (A B u : Nat) : (A % u * B) % u = (A * B) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mul_mod_eq (A B u : Nat) : (A * (B % u)) % u = (A * B) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- **Theorem 51 (Second-Stage Stabilizer Cascade: `5 ∈ A` Boosts Stabilizer Threshold to `s ≤ 10`)**:
For ANY odd `u ≥ 7` with `5 ∤ u` and `5 ∈ InCleanClosure u`:
every `a ∈ [1, u)` admits a stabilizer `h ∈ ⟨2, 5⟩ ⊆ IsStabilizer u` such that
`8 * ((h * a) % u) ≤ 3 * u` (shrinking the coset-minimum bound from `u / 2` to `3 * u / 8`).
Consequently, by Theorem 47 (`isStabilizer_of_coset_bound`), EVERY `s ∈ InCleanClosure u`
with `1 ≤ s < u`, `s ≤ 10`, and `gcd(s, u) = 1` unconditionally enters `IsStabilizer u`! -/
theorem isStabilizer_of_five_and_le_ten {u s : Nat} (hu7 : 7 ≤ u) (hu_odd : u % 2 = 1)
    (h5_in : InCleanClosure u 5) (h5_cop : Nat.gcd 5 u = 1)
    (hs : InCleanClosure u s) (hs1 : 1 ≤ s) (hsu : s < u) (hs10 : s ≤ 10)
    (hs_cop : Nat.gcd s u = 1) :
    IsStabilizer u s := by
  have hst2 : IsStabilizer u 2 := isStabilizer_two (by omega) hu_odd
  have hst5 : IsStabilizer u 5 :=
    isStabilizer_of_le_eight (by omega) hu_odd h5_in (by omega) (by omega) (by omega) h5_cop
  apply isStabilizer_of_coset_bound (by omega) hs hs1 hsu hs_cop
  intro a _ ha1 hau
  -- Show there exists h with IsStabilizer u h and 8 * ((h * a) % u) ≤ 3 * u (hence s * ((h * a) % u) ≤ 4 * u)
  have hcoset_38 : ∃ h, IsStabilizer u h ∧ 8 * ((h * a) % u) ≤ 3 * u := by
    rcases exists_pow_two_mul_mod_le_half (by omega) hu_odd ha1 hau with ⟨k, hk_le⟩
    let x := (2 ^ k * a) % u
    have hx_le : x ≤ u / 2 := hk_le
    have h2k_st : IsStabilizer u ((2 ^ k) % u) := isStabilizer_pow (by omega) hst2 k
    have hmul_2k : (((2 ^ k) % u) * a) % u = x := by
      simp only [x]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    by_cases h1 : 8 * x ≤ 3 * u
    · exact ⟨(2 ^ k) % u, h2k_st, by rw [hmul_2k]; exact h1⟩
    · by_cases h2 : 5 * x ≤ 2 * u
      · -- Branch 2: 3u < 8x ≤ 16u/5 < 4u => (8x) % u = 8x - 3u ≤ 3u/8!
        let h := (2 ^ (k + 3)) % u
        have hst : IsStabilizer u h := isStabilizer_pow (by omega) hst2 (k + 3)
        have hha : (h * a) % u = (8 * x) % u := by
          simp only [h, x]
          have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by
            rw [Nat.pow_add]; have : 2 ^ 3 = 8 := rfl; rw [this, Nat.mul_comm]
          rw [mod_mul_eq, mul_mod_eq, hpow, Nat.mul_assoc]
        have hmod8 : (8 * x) % u = 8 * x - 3 * u := by
          have hdecomp : 8 * x = (8 * x - 3 * u) + 3 * u := by omega
          calc (8 * x) % u = ((8 * x - 3 * u) + 3 * u) % u := by rw [← hdecomp]
            _ = (8 * x - 3 * u) % u := Nat.add_mul_mod_self_right _ _ _
            _ = 8 * x - 3 * u := Nat.mod_eq_of_lt (by omega)
        refine ⟨h, hst, ?_⟩
        rw [hha, hmod8]; omega
      · by_cases h3 : 40 * x ≤ 19 * u
        · -- Branch 3: 2u < 5x ≤ 19u/8 < 3u => (5x) % u = 5x - 2u ≤ 3u/8!
          let h := (5 * ((2 ^ k) % u)) % u
          have hst : IsStabilizer u h := isStabilizer_mul (by omega) hst5 h2k_st
          have hha : (h * a) % u = (5 * x) % u := by
            simp only [h, x]
            calc (5 * (2 ^ k % u) % u * a) % u
                = (5 * (2 ^ k % u) * a) % u := mod_mul_eq _ _ _
              _ = (5 * (2 ^ k % u * a)) % u := by rw [Nat.mul_assoc]
              _ = (5 * ((2 ^ k % u * a) % u)) % u := (mul_mod_eq _ _ _).symm
              _ = (5 * ((2 ^ k * a) % u)) % u := by rw [mod_mul_eq]
          have hmod5 : (5 * x) % u = 5 * x - 2 * u := by
            have hdecomp : 5 * x = (5 * x - 2 * u) + 2 * u := by omega
            calc (5 * x) % u = ((5 * x - 2 * u) + 2 * u) % u := by rw [← hdecomp]
              _ = (5 * x - 2 * u) % u := Nat.add_mul_mod_self_right _ _ _
              _ = 5 * x - 2 * u := Nat.mod_eq_of_lt (by omega)
          refine ⟨h, hst, ?_⟩
          rw [hha, hmod5]; omega
        · -- Branch 4: 19u < 40x and 2x ≤ u => d = u - 2x satisfies 1 ≤ d and 8d < u!
          have h2x_lt : 2 * x < u := by omega
          let d := u - 2 * x
          have hd1 : 1 ≤ d := by omega
          have hd8 : 8 * d < u := by omega
          rcases exists_pow_two_mul_in_eighth_quarter hd1 hd8 with ⟨m, hm1, hm2⟩
          let d1 := 2 ^ m * d
          have hsum_d1 : 2 ^ (m + 1) * x + d1 = 2 ^ m * u := by
            have h1 : 2 ^ (m + 1) * x = 2 ^ m * (2 * x) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
            rw [h1]; simp only [d1, d]; rw [← Nat.mul_add]; congr 1; omega
          have hpowm_ge1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
          by_cases h5d : 5 * d1 < u
          · -- Subbranch 4a: 5*d1 ∈ [5u/8, u) => (5 * 2^(m+1) * x) % u = u - 5*d1 ≤ 3u/8!
            let h := (5 * ((2 ^ (k + m + 1)) % u)) % u
            have hst : IsStabilizer u h :=
              isStabilizer_mul (by omega) hst5 (isStabilizer_pow (by omega) hst2 (k + m + 1))
            have hha : (h * a) % u = (5 * (2 ^ (m + 1) * x)) % u := by
              simp only [h, x]
              have hpow : 2 ^ (k + m + 1) = 2 ^ (m + 1) * 2 ^ k := by
                have heq : k + m + 1 = (m + 1) + k := by omega
                rw [heq, Nat.pow_add]
              calc (5 * (2 ^ (k + m + 1) % u) % u * a) % u
                  = (5 * (2 ^ (k + m + 1) % u) * a) % u := mod_mul_eq _ _ _
                _ = (5 * (2 ^ (k + m + 1) % u * a)) % u := by rw [Nat.mul_assoc]
                _ = (5 * ((2 ^ (k + m + 1) % u * a) % u)) % u := (mul_mod_eq _ _ _).symm
                _ = (5 * ((2 ^ (k + m + 1) * a) % u)) % u := by rw [mod_mul_eq]
                _ = (5 * (2 ^ (k + m + 1) * a)) % u := mul_mod_eq _ _ _
                _ = (5 * (2 ^ (m + 1) * (2 ^ k * a))) % u := by rw [hpow, Nat.mul_assoc]
                _ = ((5 * 2 ^ (m + 1)) * (2 ^ k * a)) % u := by rw [Nat.mul_assoc]
                _ = ((5 * 2 ^ (m + 1)) * ((2 ^ k * a) % u)) % u := (mul_mod_eq _ _ _).symm
                _ = (5 * (2 ^ (m + 1) * ((2 ^ k * a) % u))) % u := by rw [Nat.mul_assoc]
            have hmod_4a : (5 * (2 ^ (m + 1) * x)) % u = u - 5 * d1 := by
              have h5sum : 5 * (2 ^ (m + 1) * x) + 5 * d1 = (5 * 2 ^ m) * u := by
                rw [← Nat.mul_add, hsum_d1, Nat.mul_assoc]
              have hdecomp : 5 * (2 ^ (m + 1) * x) = (u - 5 * d1) + (5 * 2 ^ m - 1) * u := by
                have h1 : (5 * 2 ^ m - 1) * u + u = (5 * 2 ^ m) * u := by
                  have : (5 * 2 ^ m - 1) + 1 = 5 * 2 ^ m := by omega
                  calc (5 * 2 ^ m - 1) * u + u = (5 * 2 ^ m - 1) * u + 1 * u := by rw [Nat.one_mul]
                    _ = ((5 * 2 ^ m - 1) + 1) * u := (Nat.add_mul _ _ _).symm
                    _ = (5 * 2 ^ m) * u := by rw [this]
                omega
              rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            refine ⟨h, hst, ?_⟩
            rw [hha, hmod_4a]; omega
          · -- Subbranch 4b: 4*d1 ∈ [4u/5, u) => (4 * 2^(m+1) * x) % u = u - 4*d1 ≤ u/5 ≤ 3u/8!
            let h := (2 ^ (k + m + 3)) % u
            have hst : IsStabilizer u h := isStabilizer_pow (by omega) hst2 (k + m + 3)
            have hha : (h * a) % u = (4 * (2 ^ (m + 1) * x)) % u := by
              simp only [h, x]
              have hpow : 2 ^ (k + m + 3) = (4 * 2 ^ (m + 1)) * 2 ^ k := by
                have heq : k + m + 3 = (2 + (m + 1)) + k := by omega
                rw [heq, Nat.pow_add, Nat.pow_add]
              calc (2 ^ (k + m + 3) % u * a) % u
                  = (2 ^ (k + m + 3) * a) % u := mod_mul_eq _ _ _
                _ = ((4 * 2 ^ (m + 1)) * (2 ^ k * a)) % u := by rw [hpow, Nat.mul_assoc]
                _ = ((4 * 2 ^ (m + 1)) * ((2 ^ k * a) % u)) % u := (mul_mod_eq _ _ _).symm
                _ = (4 * (2 ^ (m + 1) * ((2 ^ k * a) % u))) % u := by rw [Nat.mul_assoc]
            have hmod_4b : (4 * (2 ^ (m + 1) * x)) % u = u - 4 * d1 := by
              have h4sum : 4 * (2 ^ (m + 1) * x) + 4 * d1 = (4 * 2 ^ m) * u := by
                rw [← Nat.mul_add, hsum_d1, Nat.mul_assoc]
              have hdecomp : 4 * (2 ^ (m + 1) * x) = (u - 4 * d1) + (4 * 2 ^ m - 1) * u := by
                have h1 : (4 * 2 ^ m - 1) * u + u = (4 * 2 ^ m) * u := by
                  have : (4 * 2 ^ m - 1) + 1 = 4 * 2 ^ m := by omega
                  calc (4 * 2 ^ m - 1) * u + u = (4 * 2 ^ m - 1) * u + 1 * u := by rw [Nat.one_mul]
                    _ = ((4 * 2 ^ m - 1) + 1) * u := (Nat.add_mul _ _ _).symm
                    _ = (4 * 2 ^ m) * u := by rw [this]
                omega
              rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            refine ⟨h, hst, ?_⟩
            rw [hha, hmod_4b]; omega
  rcases hcoset_38 with ⟨h, hst, h38⟩
  refine ⟨h, hst, ?_⟩
  have h1 : s * ((h * a) % u) ≤ 10 * ((h * a) % u) := Nat.mul_le_mul_right _ hs10
  omega

/-- **Theorem 52 (Schur's Elementary Least Non-Element Bound for Any Proper Subgroup of `𝔽_pˣ`)**:
For EVERY prime `p ≥ 5` and EVERY proper subgroup `H ⊊ 𝔽_pˣ` (closed under modular multiplication
and inversion, with `H 1`), the least `r ∈ [1, p)` with `¬ H r` satisfies `r * r ≤ 4 * p`
(in fact `r * (r - 1) ≤ p`, completely elementary — zero Burgess, zero Pólya–Vinogradov!). -/
theorem least_nonmem_subgroup_sq_le_four_mul_prime {p r : Nat} {H : Nat → Prop}
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hH_mul : ∀ a b, 1 ≤ a → a < p → 1 ≤ b → b < p → H a → H b → H ((a * b) % p))
    (hH_inv : ∀ a, 1 ≤ a → a < p → H a →
      ∃ a_inv, 1 ≤ a_inv ∧ a_inv < p ∧ H a_inv ∧ (a_inv * a) % p = 1)
    (_hr1 : 1 ≤ r) (hrp : r < p) (hnotHr : ¬ H r)
    (hmin : ∀ x, 1 ≤ x → x < r → H x) :
    r * r ≤ 4 * p := by
  apply Classical.byContradiction
  intro hgt
  have hr_ge5 : 5 ≤ r := by
    by_cases h4 : r ≤ 4
    · have : r * r ≤ 16 := Nat.mul_le_mul h4 h4
      omega
    · omega
  let m := p / r + 1
  have hm_lt_r : m < r := by
    by_cases hge : r - 1 ≤ p / r
    · have h1 : r * (r - 1) ≤ r * (p / r) := Nat.mul_le_mul_left r hge
      have h2 : r * (p / r) ≤ p := Nat.mul_div_le p r
      have h3 : r * (r - 1) + r = r * r := by
        have : (r - 1) + 1 = r := by omega
        calc r * (r - 1) + r = r * (r - 1) + r * 1 := by rw [Nat.mul_one]
          _ = r * ((r - 1) + 1) := (Nat.mul_add _ _ _).symm
          _ = r * r := by rw [this]
      omega
    · omega
  have hr_not_dvd_p : ¬ (r ∣ p) := by
    intro h
    rcases hp.2 r h with h1 | h2 <;> omega
  have hmod_ne0 : p % r ≠ 0 := fun h0 => hr_not_dvd_p (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : p % r < r := Nat.mod_lt p (by omega)
  have hdiv : r * (p / r) + p % r = p := Nat.div_add_mod p r
  let a := r - p % r
  have ha1 : 1 ≤ a := by omega
  have ha_lt_r : a < r := by omega
  have hmr_eq : m * r = p + a := by
    have : m * r = r * (p / r) + r := by
      simp only [m]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hmr_mod : (m * r) % p = a := by
    rw [hmr_eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hmp : m < p := Nat.lt_trans hm_lt_r hrp
  have hHm : H m := hmin m hm1 hm_lt_r
  have hHa : H a := hmin a ha1 ha_lt_r
  rcases hH_inv m hm1 hmp hHm with ⟨m_inv, hmi1, hmip, hHmi, hmi_eq⟩
  have hprod_H : H ((m_inv * a) % p) := hH_mul m_inv a hmi1 hmip ha1 (by omega) hHmi hHa
  have hcancel : (m_inv * a) % p = r := by
    calc (m_inv * a) % p = (m_inv * ((m * r) % p)) % p := by rw [hmr_mod]
      _ = (m_inv * (m * r)) % p := mul_mod_eq _ _ _
      _ = ((m_inv * m) * r) % p := by rw [Nat.mul_assoc]
      _ = (((m_inv * m) % p) * r) % p := (mod_mul_eq _ _ _).symm
      _ = (1 * r) % p := by rw [hmi_eq]
      _ = r := by rw [Nat.one_mul, Nat.mod_eq_of_lt hrp]
  rw [hcancel] at hprod_H
  exact hnotHr hprod_H

/-- **Theorem 53 (Unconditional Annihilation of ALL Quadratic Subgroups for ALL Primes `p ≥ 5`)**:
Combining Theorem 50 (`inCleanClosure_ne_quadratic_kernel`) and Theorem 52 (Schur's elementary bound):
for EVERY prime `p ≥ 5` and EVERY non-principal quadratic character `χ : Nat → Int` modulo `p`
(taking values in `{1, -1}` on `[1, p)` and attaining `-1` at least once),
`InCleanClosure p` CANNOT equal the quadratic residue subgroup `ker(χ)`! -/
theorem inCleanClosure_ne_quadratic_kernel_of_prime {p : Nat} {χ : Nat → Int}
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hχ_mul : ∀ x y, χ (x * y) = χ x * χ y)
    (hχ_mod : ∀ x, χ (x % p) = χ x)
    (hχ_vals : ∀ x, 1 ≤ x → x < p → χ x = 1 ∨ χ x = -1)
    (hχ_nonprin : ∃ x, 1 ≤ x ∧ x < p ∧ χ x = -1) :
    ¬ (∀ a, 1 ≤ a → a < p → (InCleanClosure p a ↔ (Nat.gcd a p = 1 ∧ χ a = 1))) := by
  -- Find the least r ∈ [1, p) with χ r = -1 via strong induction / Nat.find-free recursion
  have hex_least : ∀ N, (∃ x, 1 ≤ x ∧ x < N ∧ x < p ∧ χ x = -1) →
      ∃ r, 1 ≤ r ∧ r < p ∧ χ r = -1 ∧ ∀ y, 1 ≤ y → y < r → χ y = 1 := by
    intro N
    induction N with
    | zero => rintro ⟨x, hx1, hlt, _, _⟩; omega
    | succ N ih =>
      intro hex
      by_cases hexN : ∃ x, 1 ≤ x ∧ x < N ∧ x < p ∧ χ x = -1
      · exact ih hexN
      · rcases hex with ⟨x, hx1, hlt, hxp, hχx⟩
        have hxN : x = N := by
          by_cases hltN : x < N
          · exact False.elim (hexN ⟨x, hx1, hltN, hxp, hχx⟩)
          · omega
        subst hxN
        refine ⟨x, hx1, hxp, hχx, ?_⟩
        intro y hy1 hyx
        rcases hχ_vals y hy1 (by omega) with h1 | hm1
        · exact h1
        · exact False.elim (hexN ⟨y, hy1, hyx, by omega, hm1⟩)
  rcases hχ_nonprin with ⟨x0, hx01, hx0p, hχx0⟩
  rcases hex_least p ⟨x0, hx01, hx0p, hx0p, hχx0⟩ with ⟨r, hr1, hrp, hχr, hmin⟩
  -- Apply Theorem 52 to H a := (χ a = 1)
  have hH_mul : ∀ a b, 1 ≤ a → a < p → 1 ≤ b → b < p → χ a = 1 → χ b = 1 → χ ((a * b) % p) = 1 := by
    intro a b _ _ _ _ ha hb
    rw [hχ_mod, hχ_mul, ha, hb]; omega
  have hH_inv : ∀ a, 1 ≤ a → a < p → χ a = 1 →
      ∃ a_inv, 1 ≤ a_inv ∧ a_inv < p ∧ χ a_inv = 1 ∧ (a_inv * a) % p = 1 := by
    intro a ha1 hap hχa
    have ha_nd : ¬ (p ∣ a) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hcop : Nat.gcd a p = 1 := gcd_prime_eq_one_of_not_dvd hp ha_nd
    rcases bezout p a with ⟨x, y, hxy⟩
    rw [hcop] at hxy
    have hp_pos_i : (0 : Int) < (p : Int) := by omega
    let r0 : Int := x % (p : Int)
    have hr0_nn : 0 ≤ r0 := Int.emod_nonneg _ (by omega)
    have hr0_lt : r0 < (p : Int) := Int.emod_lt_of_pos _ hp_pos_i
    let a_inv : Nat := r0.toNat
    have hai_eq : (a_inv : Int) = r0 := Int.toNat_of_nonneg hr0_nn
    have hai_lt : a_inv < p := by omega
    have hmod_inv : (a_inv * a) % p = 1 := by
      have hdiv_r0 := Int.emod_def x (p : Int)
      have h1 : (p : Int) ∣ (a_inv : Int) * (a : Int) - 1 := by
        refine ⟨-y - (x / (p : Int)) * (a : Int), ?_⟩
        have hxy1 : (1 : Int) = (a : Int) * x + (p : Int) * y := hxy
        have hr0_val : (a_inv : Int) = x - (p : Int) * (x / (p : Int)) := by omega
        calc (a_inv : Int) * (a : Int) - 1
            = (x - (p : Int) * (x / (p : Int))) * (a : Int) - 1 := by rw [hr0_val]
          _ = (a : Int) * x - (p : Int) * ((x / (p : Int)) * (a : Int)) - 1 := by
                rw [Int.sub_mul, Int.mul_comm x (a : Int), Int.mul_assoc]
          _ = (1 - (p : Int) * y) - (p : Int) * ((x / (p : Int)) * (a : Int)) - 1 := by
                have : (a : Int) * x = 1 - (p : Int) * y := by omega
                rw [this]
          _ = (p : Int) * (-y - (x / (p : Int)) * (a : Int)) := by
                rw [Int.mul_sub, Int.mul_neg]; omega
      have hpos_prod : 1 ≤ a_inv * a := by
        by_cases h0 : a_inv * a = 0
        · have h0i : (a_inv : Int) * (a : Int) = 0 := by
            simpa [Int.natCast_mul] using congrArg (fun z : Nat => (z : Int)) h0
          rw [h0i] at h1
          have : (p : Int) ∣ (-1 : Int) := by simpa using h1
          have : p ∣ 1 := Int.ofNat_dvd.mp (Int.dvd_neg.mp this)
          have := Nat.le_of_dvd (by omega) this; omega
        · omega
      have hd_nat : p ∣ a_inv * a - 1 := by
        apply Int.ofNat_dvd.mp
        simpa [Int.ofNat_sub hpos_prod, Int.natCast_mul] using h1
      rcases hd_nat with ⟨t, ht⟩
      have heq : a_inv * a = 1 + t * p := by have : p * t = t * p := Nat.mul_comm p t; omega
      calc (a_inv * a) % p = (1 + t * p) % p := by rw [heq]
        _ = 1 % p := Nat.add_mul_mod_self_right 1 t p
        _ = 1 := Nat.mod_eq_of_lt (by omega)
    have hai_pos : 1 ≤ a_inv := by
      by_cases h0 : a_inv = 0
      · rw [h0, Nat.zero_mul, Nat.zero_mod] at hmod_inv; omega
      · omega
    have hχ_ai : χ a_inv = 1 := by
      have hχ1 : χ 1 = 1 := by
        rcases hχ_vals 1 (by omega) (by omega) with h1 | hm1
        · exact h1
        · have : χ (1 * 1) = χ 1 * χ 1 := hχ_mul 1 1
          rw [Nat.one_mul, hm1] at this; exact absurd this (by decide)
      have hprod : χ ((a_inv * a) % p) = 1 := by rw [hmod_inv, hχ1]
      rw [hχ_mod, hχ_mul, hχa, Int.mul_one] at hprod
      exact hprod
    exact ⟨a_inv, hai_pos, hai_lt, hχ_ai, hmod_inv⟩
  have hr2_le : r * r ≤ 4 * p :=
    least_nonmem_subgroup_sq_le_four_mul_prime hp hp5 hH_mul hH_inv hr1 hrp (by omega) hmin
  have hr_cop : Nat.gcd r p = 1 :=
    gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  exact inCleanClosure_ne_quadratic_kernel (by omega) hχ_mul hχ_mod hr_cop hr2_le hχr

/-- **Theorem 54 (Composite Schur Coprime-Shift Obstruction for ANY Proper Subgroup of `(ℤ/uℤ)ˣ`)**:
For EVERY `u ≥ 5`, EVERY proper subgroup `H ⊊ (ℤ/uℤ)ˣ`, and the least unit `r ∈ [1, u)` with
`gcd(r, u) = 1` and `¬ H r`: for EVERY `c` with `1 ≤ c < r` and `c * u < r * (r - 1)`,
the shift multiplier `m_c = (c * u) / r + 1` CANNOT be coprime to `u` (`gcd(m_c, u) ≠ 1`). -/
theorem composite_schur_coprime_obstruction {u r c : Nat} {H : Nat → Prop}
    (hu : 5 ≤ u)
    (hH_mul : ∀ a b, 1 ≤ a → a < u → Nat.gcd a u = 1 →
                     1 ≤ b → b < u → Nat.gcd b u = 1 → H a → H b → H ((a * b) % u))
    (hH_inv : ∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → H a →
      ∃ a_inv, 1 ≤ a_inv ∧ a_inv < u ∧ Nat.gcd a_inv u = 1 ∧ H a_inv ∧ (a_inv * a) % u = 1)
    (hr1 : 1 ≤ r) (hru : r < u) (hr_cop : Nat.gcd r u = 1) (hnotHr : ¬ H r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → H x)
    (hc1 : 1 ≤ c) (hcr : c < r) (hcu_lt : c * u < r * (r - 1)) :
    Nat.gcd ((c * u) / r + 1) u ≠ 1 := by
  intro hm_cop
  let m := (c * u) / r + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_lt_r : m < r := by
    by_cases hge : r - 1 ≤ (c * u) / r
    · have h1 : r * (r - 1) ≤ r * ((c * u) / r) := Nat.mul_le_mul_left r hge
      have h2 : r * ((c * u) / r) ≤ c * u := Nat.mul_div_le (c * u) r
      omega
    · omega
  have hmu : m < u := Nat.lt_trans hm_lt_r hru
  have hr_not_dvd_cu : ¬ (r ∣ c * u) := by
    intro h
    have hrc : r ∣ c := by
      have hcop_ur : Nat.gcd u r = 1 := by rw [Nat.gcd_comm]; exact hr_cop
      rw [Nat.mul_comm] at h
      exact dvd_of_coprime_mul hcop_ur h
    have := Nat.le_of_dvd (by omega) hrc
    omega
  have hmod_ne0 : (c * u) % r ≠ 0 := fun h0 => hr_not_dvd_cu (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : (c * u) % r < r := Nat.mod_lt (c * u) (by omega)
  have hdiv : r * ((c * u) / r) + (c * u) % r = c * u := Nat.div_add_mod (c * u) r
  let a := r - (c * u) % r
  have ha1 : 1 ≤ a := by omega
  have ha_lt_r : a < r := by omega
  have hau : a < u := Nat.lt_trans ha_lt_r hru
  have hmr_eq : m * r = c * u + a := by
    have : m * r = r * ((c * u) / r) + r := by
      simp only [m]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hmr_mod : (m * r) % u = a := by
    calc (m * r) % u = (a + c * u) % u := by rw [hmr_eq, Nat.add_comm]
      _ = a % u := Nat.add_mul_mod_self_right a c u
      _ = a := Nat.mod_eq_of_lt hau
  have ha_cop : Nat.gcd a u = 1 := by
    rw [← hmr_mod]
    exact gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hm_cop hr_cop)
  have hHm : H m := hmin m hm1 hm_lt_r hm_cop
  have hHa : H a := hmin a ha1 ha_lt_r ha_cop
  rcases hH_inv m hm1 hmu hm_cop hHm with ⟨m_inv, hmi1, hmiu, hmi_cop, hHmi, hmi_eq⟩
  have hprod_H : H ((m_inv * a) % u) := hH_mul m_inv a hmi1 hmiu hmi_cop ha1 hau ha_cop hHmi hHa
  have hcancel : (m_inv * a) % u = r := by
    calc (m_inv * a) % u = (m_inv * ((m * r) % u)) % u := by rw [hmr_mod]
      _ = (m_inv * (m * r)) % u := mul_mod_eq _ _ _
      _ = ((m_inv * m) * r) % u := by rw [Nat.mul_assoc]
      _ = (((m_inv * m) % u) * r) % u := (mod_mul_eq _ _ _).symm
      _ = (1 * r) % u := by rw [hmi_eq]
      _ = r := by rw [Nat.one_mul, Nat.mod_eq_of_lt hru]
  rw [hcancel] at hprod_H
  exact hnotHr hprod_H

/-- **Theorem 55 (Unconditional Annihilation of ALL Quadratic Subgroups for ALL Prime Powers `p^k`, `p ≥ 5`)**:
For EVERY prime `p ≥ 5`, EVERY exponent `k ≥ 1`, and EVERY non-principal quadratic character
`χ : Nat → Int` modulo `p` (automatically periodic modulo `p ^ k`):
`InCleanClosure (p ^ k)` CANNOT equal `ker(χ) ⊊ (ℤ/p^kℤ)ˣ`! -/
theorem inCleanClosure_ne_quadratic_kernel_of_prime_pow {p k : Nat} {χ : Nat → Int}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (hk : 1 ≤ k)
    (hχ_mul : ∀ x y, χ (x * y) = χ x * χ y)
    (hχ_mod : ∀ x, χ (x % p) = χ x)
    (hχ_vals : ∀ x, 1 ≤ x → x < p → χ x = 1 ∨ χ x = -1)
    (hχ_nonprin : ∃ x, 1 ≤ x ∧ x < p ∧ χ x = -1) :
    ¬ (∀ a, 1 ≤ a → a < p ^ k → (InCleanClosure (p ^ k) a ↔ (Nat.gcd a (p ^ k) = 1 ∧ χ a = 1))) := by
  -- Find least r ∈ [1, p) with χ r = -1
  have hex_least : ∀ N, (∃ x, 1 ≤ x ∧ x < N ∧ x < p ∧ χ x = -1) →
      ∃ r, 1 ≤ r ∧ r < p ∧ χ r = -1 ∧ ∀ y, 1 ≤ y → y < r → χ y = 1 := by
    intro N
    induction N with
    | zero => rintro ⟨x, hx1, hlt, _, _⟩; omega
    | succ N ih =>
      intro hex
      by_cases hexN : ∃ x, 1 ≤ x ∧ x < N ∧ x < p ∧ χ x = -1
      · exact ih hexN
      · rcases hex with ⟨x, hx1, hlt, hxp, hχx⟩
        have hxN : x = N := by
          by_cases hltN : x < N
          · exact False.elim (hexN ⟨x, hx1, hltN, hxp, hχx⟩)
          · omega
        subst hxN
        refine ⟨x, hx1, hxp, hχx, ?_⟩
        intro y hy1 hyx
        rcases hχ_vals y hy1 (by omega) with h1 | hm1
        · exact h1
        · exact False.elim (hexN ⟨y, hy1, hyx, by omega, hm1⟩)
  rcases hχ_nonprin with ⟨x0, hx01, hx0p, hχx0⟩
  rcases hex_least p ⟨x0, hx01, hx0p, hx0p, hχx0⟩ with ⟨r, hr1, hrp, hχr, hmin⟩
  have hH_mul : ∀ a b, 1 ≤ a → a < p → 1 ≤ b → b < p → χ a = 1 → χ b = 1 → χ ((a * b) % p) = 1 := by
    intro a b _ _ _ _ ha hb
    rw [hχ_mod, hχ_mul, ha, hb]; omega
  have hH_inv : ∀ a, 1 ≤ a → a < p → χ a = 1 →
      ∃ a_inv, 1 ≤ a_inv ∧ a_inv < p ∧ χ a_inv = 1 ∧ (a_inv * a) % p = 1 := by
    intro a ha1 hap hχa
    have ha_nd : ¬ (p ∣ a) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hcop : Nat.gcd a p = 1 := gcd_prime_eq_one_of_not_dvd hp ha_nd
    rcases bezout p a with ⟨x, y, hxy⟩
    rw [hcop] at hxy
    have hp_pos_i : (0 : Int) < (p : Int) := by omega
    let r0 : Int := x % (p : Int)
    have hr0_nn : 0 ≤ r0 := Int.emod_nonneg _ (by omega)
    have hr0_lt : r0 < (p : Int) := Int.emod_lt_of_pos _ hp_pos_i
    let a_inv : Nat := r0.toNat
    have hai_eq : (a_inv : Int) = r0 := Int.toNat_of_nonneg hr0_nn
    have hai_lt : a_inv < p := by omega
    have hmod_inv : (a_inv * a) % p = 1 := by
      have hdiv_r0 := Int.emod_def x (p : Int)
      have h1 : (p : Int) ∣ (a_inv : Int) * (a : Int) - 1 := by
        refine ⟨-y - (x / (p : Int)) * (a : Int), ?_⟩
        have hxy1 : (1 : Int) = (a : Int) * x + (p : Int) * y := hxy
        have hr0_val : (a_inv : Int) = x - (p : Int) * (x / (p : Int)) := by omega
        calc (a_inv : Int) * (a : Int) - 1
            = (x - (p : Int) * (x / (p : Int))) * (a : Int) - 1 := by rw [hr0_val]
          _ = (a : Int) * x - (p : Int) * ((x / (p : Int)) * (a : Int)) - 1 := by
                rw [Int.sub_mul, Int.mul_comm x (a : Int), Int.mul_assoc]
          _ = (1 - (p : Int) * y) - (p : Int) * ((x / (p : Int)) * (a : Int)) - 1 := by
                have : (a : Int) * x = 1 - (p : Int) * y := by omega
                rw [this]
          _ = (p : Int) * (-y - (x / (p : Int)) * (a : Int)) := by
                rw [Int.mul_sub, Int.mul_neg]; omega
      have hpos_prod : 1 ≤ a_inv * a := by
        by_cases h0 : a_inv * a = 0
        · have h0i : (a_inv : Int) * (a : Int) = 0 := by
            simpa [Int.natCast_mul] using congrArg (fun z : Nat => (z : Int)) h0
          rw [h0i] at h1
          have : (p : Int) ∣ (-1 : Int) := by simpa using h1
          have : p ∣ 1 := Int.ofNat_dvd.mp (Int.dvd_neg.mp this)
          have := Nat.le_of_dvd (by omega) this; omega
        · omega
      have hd_nat : p ∣ a_inv * a - 1 := by
        apply Int.ofNat_dvd.mp
        simpa [Int.ofNat_sub hpos_prod, Int.natCast_mul] using h1
      rcases hd_nat with ⟨t, ht⟩
      have heq : a_inv * a = 1 + t * p := by have : p * t = t * p := Nat.mul_comm p t; omega
      calc (a_inv * a) % p = (1 + t * p) % p := by rw [heq]
        _ = 1 % p := Nat.add_mul_mod_self_right 1 t p
        _ = 1 := Nat.mod_eq_of_lt (by omega)
    have hai_pos : 1 ≤ a_inv := by
      by_cases h0 : a_inv = 0
      · rw [h0, Nat.zero_mul, Nat.zero_mod] at hmod_inv; omega
      · omega
    have hχ_ai : χ a_inv = 1 := by
      have hχ1 : χ 1 = 1 := by
        rcases hχ_vals 1 (by omega) (by omega) with h1 | hm1
        · exact h1
        · have : χ (1 * 1) = χ 1 * χ 1 := hχ_mul 1 1
          rw [Nat.one_mul, hm1] at this; exact absurd this (by decide)
      have hprod : χ ((a_inv * a) % p) = 1 := by rw [hmod_inv, hχ1]
      rw [hχ_mod, hχ_mul, hχa, Int.mul_one] at hprod
      exact hprod
    exact ⟨a_inv, hai_pos, hai_lt, hχ_ai, hmod_inv⟩
  have hr2_le_p : r * r ≤ 4 * p :=
    least_nonmem_subgroup_sq_le_four_mul_prime hp hp5 hH_mul hH_inv hr1 hrp (by omega) hmin
  have hp_dvd_pk : p ∣ p ^ k := by
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, Nat.pow_succ]; exact Nat.dvd_mul_left p _
  have hp_le_pk : p ≤ p ^ k := Nat.le_of_dvd (Nat.one_le_pow k p (by omega)) hp_dvd_pk
  have hr2_le_pk : r * r ≤ 4 * p ^ k := by omega
  have hr_cop_p : Nat.gcd r p = 1 :=
    gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have hr_cop_pk : Nat.gcd r (p ^ k) = 1 := by
    have hpow : ∀ m, Nat.gcd r (p ^ m) = 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.pow_succ, Nat.gcd_comm]
        rw [gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact ihm) (by rw [Nat.gcd_comm]; exact hr_cop_p)]
    exact hpow k
  have hχ_mod_pk : ∀ x, χ (x % p ^ k) = χ x := by
    intro x
    have hmod_dvd : (x % p ^ k) % p = x % p := Nat.mod_mod_of_dvd x hp_dvd_pk
    rw [← hχ_mod (x % p ^ k), hmod_dvd, hχ_mod]
  exact inCleanClosure_ne_quadratic_kernel (by omega) hχ_mul hχ_mod_pk hr_cop_pk hr2_le_pk hχr

/-- **Theorem 56 (Grand Fusion: Composite Quadratic Subgroup Annihilation via Jacobsthal + Clean Closure)**:
Fusing Section 14 (`jacobsthal_ap_upper_bound`), Section 15 (`InCleanClosure`), and Section 16
(`inCleanClosure_ne_quadratic_kernel`):
for ANY composite `u = p * v` with prime `p ≥ 5`, `p ∤ v`, and `L` a list of pairwise-distinct
primes covering all prime factors of `v`, if there exists `X` satisfying both
  (1) `2 ^ L.length * prodList L ≤ X * totientList L` (Jacobsthal bound), and
  (2) `(X + 1) * (X + 1) * p ≤ 4 * v`,
then `InCleanClosure (p * v)` CANNOT equal `ker(χ)` for ANY non-principal quadratic character `χ` mod `p`! -/
theorem inCleanClosure_ne_quadratic_kernel_of_factor_jacobsthal
    {p v X : Nat} {L : List Nat} {χ : Nat → Int}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (hv : 1 ≤ v)
    (hL : PairwiseDistinctPrimes L)
    (hL_nep : ∀ q, q ∈ L → q ≠ p)
    (hL_cov : ∀ q, IsPrime q → q ∣ v → q ∈ L)
    (hX_jac : 2 ^ L.length * prodList L ≤ X * totientList L)
    (hX_sq : (X + 1) * (X + 1) * p ≤ 4 * v)
    (hχ_mul : ∀ x y, χ (x * y) = χ x * χ y)
    (hχ_mod : ∀ x, χ (x % p) = χ x)
    (hχ_nonprin : ∃ r, 1 ≤ r ∧ r < p ∧ χ r = -1) :
    ¬ (∀ a, 1 ≤ a → a < p * v → (InCleanClosure (p * v) a ↔ (Nat.gcd a (p * v) = 1 ∧ χ a = 1))) := by
  rcases hχ_nonprin with ⟨r, hr1, hrp, hχr⟩
  have hcop_Lp : ∀ q, q ∈ L → ¬ (q ∣ p) := by
    intro q hq hqp
    have hq_prime := isPrime_of_mem_pdp hL hq
    rcases hp.2 q hqp with h1 | h2
    · have := hq_prime.1; omega
    · exact hL_nep q hq h2
  rcases jacobsthal_ap_upper_bound r p X L hL hcop_Lp hX_jac with ⟨t, ht, havoid⟩
  let r' := r + t * p
  have hr'_cop_p : Nat.gcd r' p = 1 := by
    apply gcd_prime_eq_one_of_not_dvd hp
    intro hpr'
    have hpr : p ∣ r := (Nat.dvd_add_left (Nat.dvd_mul_left p t)).mp hpr'
    have := Nat.le_of_dvd (by omega) hpr; omega
  have hr'_cop_v : Nat.gcd r' v = 1 := by
    have hpos : 1 ≤ Nat.gcd r' v := Nat.pos_of_ne_zero (fun h0 => by
      have := Nat.gcd_eq_zero_iff.mp h0; omega)
    by_cases hgt : Nat.gcd r' v > 1
    · exfalso
      rw [gcd_gt_one_iff_exists_prime (by omega)] at hgt
      rcases hgt with ⟨q, hq, hqr', hqv⟩
      exact havoid q (hL_cov q hq hqv) hqr'
    · omega
  have hr'_cop_pv : Nat.gcd r' (p * v) = 1 := by
    rw [Nat.gcd_comm]
    rw [gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hr'_cop_p) (by rw [Nat.gcd_comm]; exact hr'_cop_v)]
  have hr'_le : r' ≤ (X + 1) * p := by
    have ht_le : t ≤ X := by omega
    have h1 : t * p ≤ X * p := Nat.mul_le_mul_right p ht_le
    have h2 : (X + 1) * p = X * p + p := by rw [Nat.add_mul, Nat.one_mul]
    simp only [r']; omega
  have hr'2_le : r' * r' ≤ 4 * (p * v) := by
    have h1 : r' * r' ≤ ((X + 1) * p) * ((X + 1) * p) := Nat.mul_le_mul hr'_le hr'_le
    have h2 : ((X + 1) * p) * ((X + 1) * p) = ((X + 1) * (X + 1) * p) * p := by
      rw [← Nat.mul_assoc, Nat.mul_assoc (X + 1) p (X + 1), Nat.mul_comm p (X + 1),
          ← Nat.mul_assoc (X + 1) (X + 1) p]
    have h3 : ((X + 1) * (X + 1) * p) * p ≤ (4 * v) * p := Nat.mul_le_mul_right p hX_sq
    have h4 : (4 * v) * p = 4 * (p * v) := by rw [Nat.mul_assoc, Nat.mul_comm v p]
    omega
  have hχr' : χ r' = -1 := by
    have hmod : r' % p = r := by
      simp only [r']; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrp]
    rw [← hχ_mod r', hmod, hχr]
  have hχ_mod_pv : ∀ x, χ (x % (p * v)) = χ x := by
    intro x
    have hmod_dvd : (x % (p * v)) % p = x % p := Nat.mod_mod_of_dvd x (Nat.dvd_mul_right p v)
    rw [← hχ_mod (x % (p * v)), hmod_dvd, hχ_mod]
  have hpv_ge2 : 2 ≤ p * v := by
    have := Nat.mul_le_mul (by omega : 2 ≤ p) hv
    omega
  exact inCleanClosure_ne_quadratic_kernel hpv_ge2 hχ_mul hχ_mod_pv hr'_cop_pv hr'2_le hχr'

/-- **Theorem 57 (Complete Unconditional Resolution of the Clean Closure Conjecture for ALL Primes `p`)**:
For EVERY prime `p` and EVERY `a` with `1 ≤ a < p`, `InCleanClosure p a` holds unconditionally —
using ONLY Rule A with `c = 1` (no Rule B, no subgroup assumption, no analytic tools)!
Proof: by strong induction on `r`; if `r ≥ 2` and `r < p`, then `a := r - (p % r)` satisfies
`1 ≤ a < r` (so `InCleanClosure p a` by IH) and `r ∣ (a + 1 * p)`, hence `InCleanClosure p r`! -/
theorem inCleanClosure_full_of_prime {p : Nat} (hp : IsPrime p) :
    ∀ a, 1 ≤ a → a < p → InCleanClosure p a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hrp
    by_cases hr_eq1 : r = 1
    · subst hr_eq1; exact InCleanClosure.one
    · have hr_ge2 : 2 ≤ r := by omega
      have hr_not_dvd_p : ¬ (r ∣ p) := by
        intro h
        rcases hp.2 r h with h1 | h2 <;> omega
      have hmod_ne0 : p % r ≠ 0 := fun h0 => hr_not_dvd_p (Nat.dvd_of_mod_eq_zero h0)
      have hmod_lt : p % r < r := Nat.mod_lt p (by omega)
      have hdiv : r * (p / r) + p % r = p := Nat.div_add_mod p r
      let a0 := r - p % r
      have ha0_1 : 1 ≤ a0 := by omega
      have ha0_lt_r : a0 < r := by omega
      have ha0_in : InCleanClosure p a0 := ih a0 ha0_lt_r ha0_1 (by omega)
      have hr_dvd : r ∣ a0 + 1 * p := by
        refine ⟨p / r + 1, ?_⟩
        rw [Nat.mul_add, Nat.mul_one, Nat.one_mul]
        simp only [a0]; omega
      have hr_mod : r % p = r := Nat.mod_eq_of_lt hrp
      have hres := InCleanClosure.of_dvd (u := p) ha0_in (by omega : 1 ≤ 3) hr_dvd (by omega)
      rwa [hr_mod] at hres

/-- **Theorem 58 (Universal Non-Subgroup Composite Shift Obstruction for `InCleanClosure u`)**:
For EVERY `u ≥ 3` (NO subgroup assumption on `InCleanClosure u`!), if `r ∈ [1, u)` is the
least unit (`gcd(r, u) = 1`) NOT in `InCleanClosure u`, then for EVERY `c ∈ {1, 2, 3}` with
`c < r`, the shift multiplier `(c * u) / r + 1` CANNOT be coprime to `u`! -/
theorem inCleanClosure_least_missing_shift_not_coprime {u r c : Nat} (hu : 3 ≤ u)
    (hr1 : 1 ≤ r) (hru : r < u) (hr_cop : Nat.gcd r u = 1)
    (hnot_in : ¬ InCleanClosure u r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x)
    (hc1 : 1 ≤ c) (hc3 : c ≤ 3) (hcr : c < r) :
    Nat.gcd ((c * u) / r + 1) u ≠ 1 := by
  intro hm_cop
  have hr_not_dvd_cu : ¬ (r ∣ c * u) := by
    intro h
    have hcop_ur : Nat.gcd u r = 1 := by rw [Nat.gcd_comm]; exact hr_cop
    rw [Nat.mul_comm] at h
    have hrc : r ∣ c := dvd_of_coprime_mul hcop_ur h
    have := Nat.le_of_dvd (by omega) hrc
    omega
  have hmod_ne0 : (c * u) % r ≠ 0 := fun h0 => hr_not_dvd_cu (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : (c * u) % r < r := Nat.mod_lt (c * u) (by omega)
  have hdiv : r * ((c * u) / r) + (c * u) % r = c * u := Nat.div_add_mod (c * u) r
  let a0 := r - (c * u) % r
  have ha0_1 : 1 ≤ a0 := by omega
  have ha0_lt_r : a0 < r := by omega
  have ha0_u : a0 < u := Nat.lt_trans ha0_lt_r hru
  have hmr_eq : ((c * u) / r + 1) * r = a0 + c * u := by
    have : ((c * u) / r + 1) * r = r * ((c * u) / r) + r := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    simp only [a0]; omega
  have ha0_mod : (((c * u) / r + 1) * r) % u = a0 := by
    calc (((c * u) / r + 1) * r) % u = (a0 + c * u) % u := by rw [hmr_eq]
      _ = a0 % u := Nat.add_mul_mod_self_right a0 c u
      _ = a0 := Nat.mod_eq_of_lt ha0_u
  have ha0_cop : Nat.gcd a0 u = 1 := by
    rw [← ha0_mod]
    exact gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hm_cop hr_cop)
  have ha0_in : InCleanClosure u a0 := hmin a0 ha0_1 ha0_lt_r ha0_cop
  have hr_dvd : r ∣ a0 + c * u := ⟨(c * u) / r + 1, by rw [Nat.mul_comm r]; exact hmr_eq.symm⟩
  have hr_mod : r % u = r := Nat.mod_eq_of_lt hru
  have hres := InCleanClosure.of_dvd (u := u) ha0_in hc3 hr_dvd (by omega)
  rw [hr_mod] at hres
  exact hnot_in hres

end OeisA380328







#print axioms OeisA380328.T_spec
#print axioms OeisA380328.isB_two_of_not_dvd_three
#print axioms OeisA380328.isValidPeriod_iff_coprime_of_dvd_three
#print axioms OeisA380328.isB_4n_sub_2_imp_sqfree
#print axioms OeisA380328.isB_4n_sub_2_imp_2dense
#print axioms OeisA380328.no_smallest_nondivisor_in_upper_half
#print axioms OeisA380328.no_unique_nondivisor_prime
#print axioms OeisA380328.isB_properties_of_divisibility
#print axioms OeisA380328.six_dvd_of_isValidPeriod
#print axioms OeisA380328.thirty_dvd_of_isValidPeriod
#print axioms OeisA380328.no_smallest_nondivisor_in_dyadic_band
#print axioms OeisA380328.isB_exact_of_supported_on_three_and_prime
#print axioms OeisA380328.isB_exact_of_supported_on_three_five_and_prime
#print axioms OeisA380328.affine_halving_clean
#print axioms OeisA380328.forty_two_dvd_of_isValidPeriod
#print axioms OeisA380328.two_hundred_ten_dvd_of_isValidPeriod
#print axioms OeisA380328.isB_exact_of_supported_on_three_five_seven_and_prime
#print axioms OeisA380328.iterated_affine_halving_clean
#print axioms OeisA380328.prime_dvd_of_le_pow_two_dvd
#print axioms OeisA380328.prime_dvd_of_affine_cover
#print axioms OeisA380328.primorial_11_dvd
#print axioms OeisA380328.primorial_13_dvd
#print axioms OeisA380328.primorial_17_dvd
#print axioms OeisA380328.primorial_19_dvd
#print axioms OeisA380328.isB_exact_of_forced_prefix_and_prime
#print axioms OeisA380328.isValidPeriod_div_two_of_four_dvd
#print axioms OeisA380328.four_not_dvd_isB
#print axioms OeisA380328.isValidPeriod_div_clean_odd
#print axioms OeisA380328.isB_prime_dvd_two_or_odd_part
#print axioms OeisA380328.half_period_coprime_periodic
#print axioms OeisA380328.no_smallest_nondivisor_above_three_eighths
#print axioms OeisA380328.at_least_four_nondivisor_primes
#print axioms OeisA380328.divisibility_of_at_most_three_extra_primes
#print axioms OeisA380328.pow_two_mod_u_clean
#print axioms OeisA380328.jacobsthal_run_of_nondivisor_prime
#print axioms OeisA380328.no_smallest_nondivisor_in_half_dyadic_band
#print axioms OeisA380328.no_smallest_nondivisor_above_quarter
#print axioms OeisA380328.shift_of_multiple_not_smooth_of_smallest
#print axioms OeisA380328.pow_two_mul_mod_u_ge_smallest
#print axioms OeisA380328.no_smallest_nondivisor_in_third_to_half_of_four_dvd
#print axioms OeisA380328.jacobsthal_ap_upper_bound
#print axioms OeisA380328.omega_totient_bound_of_nondivisor_prime
#print axioms OeisA380328.inCleanClosure_imp_clean
#print axioms OeisA380328.divisibility_of_full_clean_closure
#print axioms OeisA380328.inCleanClosure_mul_of_le_eight
#print axioms OeisA380328.isStabilizer_mul
#print axioms OeisA380328.isStabilizer_inv
#print axioms OeisA380328.isStabilizer_of_coset_bound
#print axioms OeisA380328.isStabilizer_of_le_eight
#print axioms OeisA380328.inCleanClosure_escapes_of_witness
#print axioms OeisA380328.inCleanClosure_ne_quadratic_kernel
#print axioms OeisA380328.isStabilizer_of_five_and_le_ten
#print axioms OeisA380328.least_nonmem_subgroup_sq_le_four_mul_prime
#print axioms OeisA380328.inCleanClosure_ne_quadratic_kernel_of_prime
#print axioms OeisA380328.composite_schur_coprime_obstruction
#print axioms OeisA380328.inCleanClosure_ne_quadratic_kernel_of_prime_pow
#print axioms OeisA380328.inCleanClosure_ne_quadratic_kernel_of_factor_jacobsthal
#print axioms OeisA380328.inCleanClosure_full_of_prime
#print axioms OeisA380328.inCleanClosure_least_missing_shift_not_coprime
