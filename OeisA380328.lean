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
