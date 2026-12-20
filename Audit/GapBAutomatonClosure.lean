/-
  MO #516491 — Task F Pure Lean 4.36.0 Formalization:
  Gap B Right-End Automaton Closure (Mod-11 T₂ Automaton, x_min Open-Interval Exclusion
  for 3, 5, 7, 1155 ∤ u), 5-Line Collision-Free Dirty-Prime Injection, and
  ω(u)-Free r-Bonacci Binary Prefix Injection & Hole-Avoidance Bound.

  Zero Mathlib, zero external imports, zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

namespace MO516491.GapBAutomatonClosure

/-! ## Section 1: Self-Contained Core Definitions & Stabilizer Bootstrap -/

/-- A witness `g : Nat → Bool` to a non-constant completely multiplicative `u`-periodic
    function on `[1, 4u] ∩ {n : gcd(n, u) = 1}` for odd `u ≥ 3`. -/
structure IsValidWitness (u : Nat) (g : Nat → Bool) : Prop where
  u_ge_three : 3 ≤ u
  u_odd : u % 2 = 1
  g_one : g 1 = true
  g_periodic : ∀ n m, Nat.Coprime n u → n % u = m % u → g n = g m
  g_mul_window : ∀ a b, Nat.Coprime a u → Nat.Coprime b u →
    1 ≤ a → 1 ≤ b → a * b ≤ 4 * u → g (a * b) = (g a && g b)
  g_nontrivial : ∃ x, Nat.Coprime x u ∧ g x = false

/-- Stabilizer subgroup `H = Stab_G(C)` represented on natural numbers coprime to `u`. -/
def InStab (u : Nat) (g : Nat → Bool) (a : Nat) : Prop :=
  Nat.Coprime a u ∧ ∀ x, Nat.Coprime x u → g (a * x) = g x

/-- Primality predicate in pure Lean 4. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Lower bound `pmin` on the smallest dirty integer coprime to `u`:
    every `n ∈ [1, pmin)` coprime to `u` is clean (`g n = true`). -/
def IsMinDirtyBound (u : Nat) (g : Nat → Bool) (pmin : Nat) : Prop :=
  ∀ n, 1 ≤ n → n < pmin → Nat.Coprime n u → g n = true

private theorem coprime_of_mod_eq {a b u : Nat} (h : a % u = b % u)
    (ha : Nat.Coprime a u) : Nat.Coprime b u := by
  unfold Nat.Coprime at *
  rw [Nat.gcd_comm, Nat.gcd_rec, ← h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact ha

private theorem coprime_mod_self {a u : Nat} (ha : Nat.Coprime a u) :
    Nat.Coprime (a % u) u :=
  coprime_of_mod_eq (Nat.mod_mod a u).symm ha

private theorem mod_pos_of_coprime {a u : Nat} (hu : 2 ≤ u) (ha : Nat.Coprime a u) :
    0 < a % u := by
  by_cases h : a % u = 0
  · have hdvd : u ∣ a := Nat.dvd_of_mod_eq_zero h
    have hgcd : Nat.gcd a u = u := by
      rw [Nat.gcd_comm]
      exact Nat.gcd_eq_left hdvd
    unfold Nat.Coprime at ha
    omega
  · omega

private theorem coprime_two_of_odd {u : Nat} (hodd : u % 2 = 1) : Nat.Coprime 2 u := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec, hodd]
  rfl

private theorem mul_mod_right_eq (a x u : Nat) : (a * (x % u)) % u = (a * x) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem bezout_int : ∀ b a : Nat,
    ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨1, 0, by simp⟩
    · have hmod_lt : a % b < b := Nat.mod_lt a (by omega)
      have ⟨x, y, hxy⟩ := ih (a % b) hmod_lt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd]
      refine ⟨y, x - ((a / b : Nat) : Int) * y, ?_⟩
      have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        have := Nat.div_add_mod a b
        omega
      have h1 : (a : Int) * y + (b : Int) * (x - ((a / b : Nat) : Int) * y) =
          (b : Int) * x + ((a % b : Nat) : Int) * y := by
        rw [hdiv, Int.add_mul, Int.mul_sub, Int.mul_assoc]
        omega
      rw [h1, hxy]

private theorem exists_mod_inv {a u : Nat} (hu : 2 ≤ u) (ha : Nat.Coprime a u) :
    ∃ aInv, Nat.Coprime aInv u ∧ (a * aInv) % u = 1 := by
  have ⟨c, d, hbez⟩ := bezout_int u a
  have hg : Nat.gcd a u = 1 := ha
  rw [hg] at hbez
  let ui : Int := (u : Int)
  have hui_pos : (0 : Int) < ui := by omega
  let r : Int := (c % ui + ui) % ui
  have hr_nonneg : 0 ≤ r := by
    have h1 : 0 ≤ c % ui := Int.emod_nonneg c (by omega)
    exact Int.emod_nonneg (c % ui + ui) (by omega)
  have hr_lt : r < ui := Int.emod_lt_of_pos (c % ui + ui) hui_pos
  let aInv : Nat := r.toNat
  have haInv_eq : (aInv : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hmod_int : ((a : Int) * (aInv : Int)) % ui = 1 := by
    have hrc : r % ui = c % ui := by
      dsimp only [r]
      rw [Int.emod_emod, Int.add_emod_right, Int.emod_emod]
    have h1 : ((a : Int) * r) % ui = ((a : Int) * c) % ui := by
      rw [Int.mul_emod, hrc, ← Int.mul_emod]
    rw [haInv_eq, h1]
    have h2 : (a : Int) * c = 1 + (-d) * ui := by
      dsimp only [ui]
      rw [Int.neg_mul, Int.mul_comm d (u : Int)]
      omega
    rw [h2, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmod_nat : (a * aInv) % u = 1 := by
    have hdm := Nat.div_add_mod (a * aInv) u
    have hml := Nat.mod_lt (a * aInv) (by omega : 0 < u)
    have hre : ((a : Int) * (aInv : Int)) = ((a * aInv % u : Nat) : Int) + ((a * aInv / u : Nat) : Int) * ui := by
      dsimp only [ui]
      have hcast : ((a : Int) * (aInv : Int)) = ((a * aInv : Nat) : Int) := by rfl
      rw [hcast]
      have hcast2 : ((u * (a * aInv / u) : Nat) : Int) = ((a * aInv / u : Nat) : Int) * (u : Int) := by
        rw [Nat.mul_comm]; rfl
      omega
    rw [hre, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)] at hmod_int
    omega
  have hcop : Nat.Coprime aInv u := by
    have h1 : Nat.Coprime (a * aInv) u := by
      apply coprime_of_mod_eq (a := 1)
      · rw [Nat.mod_eq_of_lt (by omega), hmod_nat]
      · exact Nat.coprime_one_left u
    exact (Nat.coprime_mul_iff_left.mp h1).2
  exact ⟨aInv, hcop, hmod_nat⟩

private theorem one_in_stab {u : Nat} {g : Nat → Bool} : InStab u g 1 :=
  ⟨Nat.coprime_one_left u, fun x _ => by simp⟩

private theorem mul_in_stab {u : Nat} {g : Nat → Bool} {a b : Nat}
    (ha : InStab u g a) (hb : InStab u g b) : InStab u g (a * b) :=
  ⟨Nat.Coprime.mul_left ha.1 hb.1, fun x hx => by
    rw [Nat.mul_assoc, ha.2 (b * x) (Nat.Coprime.mul_left hb.1 hx), hb.2 x hx]⟩

private theorem pow_in_stab {u : Nat} {g : Nat → Bool} {a : Nat}
    (ha : InStab u g a) : ∀ k, InStab u g (a ^ k)
  | 0 => one_in_stab
  | k + 1 => by rw [Nat.pow_succ]; exact mul_in_stab (pow_in_stab ha k) ha

private theorem g_true_of_in_stab {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {a : Nat} (ha : InStab u g a) : g a = true := by
  have h := ha.2 1 (Nat.coprime_one_left u)
  rw [Nat.mul_one, hw.g_one] at h
  exact h

private theorem g_two_true {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g) :
    g 2 = true := by
  have hu3 := hw.u_ge_three
  have hodd := hw.u_odd
  let r := (u + 1) / 2
  have h2r : 2 * r = u + 1 := by omega
  have h2r_mod : (2 * r) % u = 1 % u := by rw [h2r, Nat.add_mod_left]
  have hcop2r : Nat.Coprime (2 * r) u :=
    coprime_of_mod_eq h2r_mod.symm (Nat.coprime_one_left u)
  have hmul := hw.g_mul_window 2 r (Nat.coprime_mul_iff_left.mp hcop2r).1
    (Nat.coprime_mul_iff_left.mp hcop2r).2 (by omega) (by omega) (by omega)
  have hper := hw.g_periodic (2 * r) 1 hcop2r h2r_mod
  rw [hw.g_one] at hper
  rw [hper] at hmul
  cases hg2 : g 2
  · rw [hg2] at hmul; simp at hmul
  · rfl

private theorem two_in_stab {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g) :
    InStab u g 2 := by
  have hcop2 := coprime_two_of_odd hw.u_odd
  refine ⟨hcop2, ?_⟩
  intro x hx
  have hu3 := hw.u_ge_three
  let r := x % u
  have hr_cop : Nat.Coprime r u := coprime_mod_self hx
  have hr_pos : 0 < r := mod_pos_of_coprime (by omega) hx
  have hr_lt : r < u := Nat.mod_lt x (by omega)
  have hmul := hw.g_mul_window 2 r hcop2 hr_cop (by omega) hr_pos (by omega)
  rw [g_two_true hw, Bool.true_and] at hmul
  have h1 := hw.g_periodic (2 * x) (2 * r) (Nat.Coprime.mul_left hcop2 hx)
    (mul_mod_right_eq 2 x u).symm
  have h2 := hw.g_periodic r x hr_cop (Nat.mod_mod x u)
  rw [h1, hmul, h2]

private theorem exists_pow_two_in_upper_half {u : Nat} (hodd : u % 2 = 1) :
    ∀ k y, 0 < y → y < u → u - y ≤ k →
      ∃ j, u < 2 * (2 ^ j * y) ∧ 2 ^ j * y < u := by
  intro k
  induction k with
  | zero => intro y hy hlt hle; omega
  | succ k ih =>
    intro y hy hlt hle
    by_cases hbig : u < 2 * y
    · exact ⟨0, by simpa using hbig, by simpa using hlt⟩
    · have ⟨j, hj1, hj2⟩ := ih (2 * y) (by omega) (by omega) (by omega)
      refine ⟨j + 1, ?_, ?_⟩
      · have hre : 2 ^ (j + 1) * y = 2 ^ j * (2 * y) := by rw [Nat.pow_succ]; ac_rfl
        omega
      · have hre : 2 ^ (j + 1) * y = 2 ^ j * (2 * y) := by rw [Nat.pow_succ]; ac_rfl
        omega

private theorem small_coprime_in_stab {u a : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (ha_cop : Nat.Coprime a u) (ha_pos : 1 ≤ a) (ha_le : a ≤ 8) :
    InStab u g a := by
  have hu3 := hw.u_ge_three
  have hodd := hw.u_odd
  have hM : ∀ x, Nat.Coprime x u → ∃ h, InStab u g h ∧ 0 < (h * x) % u ∧ (h * x) % u ≤ (u - 1) / 2 := by
    intro x hx
    let r := x % u
    have hr_pos : 0 < r := mod_pos_of_coprime (by omega) hx
    have hr_lt : r < u := Nat.mod_lt x (by omega)
    by_cases hle : r ≤ (u - 1) / 2
    · exact ⟨1, one_in_stab, by simpa [r] using hr_pos, by simpa [r] using hle⟩
    · let y := u - r
      have ⟨j, hj1, hj2⟩ := exists_pow_two_in_upper_half hodd (u - y) y (by omega) (by omega) (Nat.le_refl _)
      have hmod : (2 ^ j * x) % u = u - 2 ^ j * y := by
        rw [← mul_mod_right_eq (2 ^ j) x u]
        have hsum : 2 ^ j * r + 2 ^ j * y = 2 ^ j * u := by
          rw [← Nat.mul_add, show r + y = u by omega]
        have hpow_ge1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
        have hge_u : u ≤ 2 ^ j * u := Nat.le_mul_of_pos_left u hpow_ge1
        have hmul_sub : (2 ^ j - 1) * u = 2 ^ j * u - u := by rw [Nat.sub_mul, Nat.one_mul]
        have hsum2 : 2 ^ j * r = (u - 2 ^ j * y) + (2 ^ j - 1) * u := by omega
        rw [hsum2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨2 ^ j, pow_in_stab (two_in_stab hw) j, by rw [hmod]; omega, by rw [hmod]; omega⟩
  have haM : a * ((u - 1) / 2) < 4 * u := by
    have h1 : a * ((u - 1) / 2) ≤ 8 * ((u - 1) / 2) := Nat.mul_le_mul_right _ ha_le
    omega
  have hga : g a = true := by
    have ⟨aInv, haInv_cop, haInv_mod⟩ := exists_mod_inv (by omega) ha_cop
    have ⟨h, hh_stab, hr_pos, hr_le⟩ := hM aInv haInv_cop
    let r := (h * aInv) % u
    have hr_cop : Nat.Coprime r u := coprime_mod_self (Nat.Coprime.mul_left hh_stab.1 haInv_cop)
    have har_le : a * r ≤ 4 * u := by
      have : a * r ≤ a * ((u - 1) / 2) := Nat.mul_le_mul_left a hr_le
      omega
    have hmul := hw.g_mul_window a r ha_cop hr_cop ha_pos hr_pos har_le
    have har_mod : (a * r) % u = h % u := by
      dsimp only [r]
      rw [mul_mod_right_eq]
      have hre : a * (h * aInv) = h * (a * aInv) := by ac_rfl
      rw [hre, Nat.mul_mod, haInv_mod, Nat.mul_one, Nat.mod_mod]
    have hper := hw.g_periodic (a * r) h (Nat.Coprime.mul_left ha_cop hr_cop) har_mod
    rw [g_true_of_in_stab hw hh_stab] at hper
    rw [hper] at hmul
    cases hga_val : g a
    · rw [hga_val] at hmul; simp at hmul
    · rfl
  refine ⟨ha_cop, ?_⟩
  intro x hx
  have ⟨h, hh_stab, hr_pos, hr_le⟩ := hM x hx
  let r := (h * x) % u
  have hr_cop : Nat.Coprime r u := coprime_mod_self (Nat.Coprime.mul_left hh_stab.1 hx)
  have har_le : a * r ≤ 4 * u := by
    have : a * r ≤ a * ((u - 1) / 2) := Nat.mul_le_mul_left a hr_le
    omega
  have hmul := hw.g_mul_window a r ha_cop hr_cop ha_pos hr_pos har_le
  rw [hga, Bool.true_and] at hmul
  have har_mod : (a * r) % u = (h * (a * x)) % u := by
    dsimp only [r]
    rw [mul_mod_right_eq]
    have hre : a * (h * x) = h * (a * x) := by ac_rfl
    rw [hre]
  have h1 := hw.g_periodic (a * r) (h * (a * x)) (Nat.Coprime.mul_left ha_cop hr_cop) har_mod
  have h2 := hh_stab.2 (a * x) (Nat.Coprime.mul_left ha_cop hx)
  have h3 := hw.g_periodic r (h * x) hr_cop (Nat.mod_mod (h * x) u)
  have h4 := hh_stab.2 x hx
  rw [← h2, ← h1, hmul, h3, h4]

/-! ## Section 2: Theorem F1 — Mod-11 T₂ Automaton Right-End Closure (`11 ∤ u, u > 30 → 11 * pmin ≤ 4 * u`) -/

/-- Explicit multiplicative inverse modulo 11. -/
private def inv11 (r : Nat) : Nat :=
  match r % 11 with
  | 1 => 1 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 9
  | 6 => 2 | 7 => 8 | 8 => 7 | 9 => 5 | 10 => 10
  | _ => 0

private theorem mul_inv11_mod11 (u : Nat) (h11 : ¬ (11 ∣ u)) : (u * inv11 u) % 11 = 1 := by
  have hne : u % 11 ≠ 0 := fun h => h11 (Nat.dvd_of_mod_eq_zero h)
  have hlt : u % 11 < 11 := Nat.mod_lt u (by omega)
  rw [Nat.mul_mod]
  dsimp only [inv11]
  have hcases : u % 11 = 1 ∨ u % 11 = 2 ∨ u % 11 = 3 ∨ u % 11 = 4 ∨ u % 11 = 5 ∨
      u % 11 = 6 ∨ u % 11 = 7 ∨ u % 11 = 8 ∨ u % 11 = 9 ∨ u % 11 = 10 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h <;> simp [h]

private theorem two_pow_gt_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_gt_self n
    rw [Nat.pow_succ]
    omega

private theorem eight_pow_ge_four_mul : ∀ n : Nat, 1 ≤ n → 4 * n ≤ 8 ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    by_cases h0 : n = 0
    · subst h0; decide
    · have ih' := ih (by omega)
      rw [Nat.pow_succ]
      omega

private def iterateNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | j + 1, x => f (iterateNat f j x)

private theorem isPrime_11 : IsPrime 11 := ⟨by omega, fun d hd => by
  have hle : d ≤ 11 := Nat.le_of_dvd (by omega) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
      d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases hd with ⟨k, hk⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

private theorem nat_pow_cast_int (a n : Nat) : ((a ^ n : Nat) : Int) = (a : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Int.pow_succ, ← ih]; rfl

/-- **Theorem F1 (Mod-11 `T₂`-Automaton Right-End Closure)**:
    For any odd `u > 30` with `11 ∤ u` and any valid witness `g`, the smallest dirty bound
    satisfies `11 * pmin ≤ 4 * u` (zero `ω(u)` dependence; covers `105p`, `3^a 5^b 7^c`, `2^24 - 1`). -/
theorem mod11_automaton_pmin_bound {u pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hu30 : 30 < u) (h11 : ¬ (11 ∣ u))
    (hpmin : IsMinDirtyBound u g pmin) :
    11 * pmin ≤ 4 * u := by
  apply Classical.byContradiction
  intro hgt
  have h4u_lt : 4 * u < 11 * pmin := by omega
  have hpmin_gt11 : 11 < pmin := by omega
  have hu_lt_4pmin : u < 4 * pmin := by omega
  have hodd := hw.u_odd
  have hcop11 : Nat.Coprime 11 u := by
    unfold Nat.Coprime
    have h11p : ∀ d, d ∣ 11 → d = 1 ∨ d = 11 := by
      intro d hd
      have hle : d ≤ 11 := Nat.le_of_dvd (by omega) hd
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
          d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
      rcases hd with ⟨k, hk⟩
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases h11p (Nat.gcd 11 u) (Nat.gcd_dvd_left 11 u) with h1 | h2
    · exact h1
    · exfalso; exact h11 (by rw [← h2]; exact Nat.gcd_dvd_right 11 u)
  -- Dirty predicate on `(0, u)`.
  let Dirty (x : Nat) : Prop := 0 < x ∧ x < u ∧ Nat.Coprime x u ∧ g x = false
  -- Step 1: Every dirty `x` satisfies `pmin ≤ x`.
  have hdirty_ge : ∀ x, Dirty x → pmin ≤ x := by
    intro x ⟨hx0, _, hxcop, hgx⟩
    by_cases hlt : x < pmin
    · have := hpmin x hx0 hlt hxcop
      rw [this] at hgx; cases hgx
    · omega
  -- Step 2: `T₂ x = (2 * x) % u` preserves `Dirty`.
  let T2 (x : Nat) : Nat := (2 * x) % u
  have hT2_dirty : ∀ x, Dirty x → Dirty (T2 x) := by
    intro x ⟨_, _, hxcop, hgx⟩
    have hcop2 := coprime_two_of_odd hodd
    have hcop2x := Nat.Coprime.mul_left hcop2 hxcop
    have hper := hw.g_periodic (T2 x) (2 * x) (coprime_mod_self hcop2x) (Nat.mod_mod (2 * x) u)
    have hstab := (two_in_stab hw).2 x hxcop
    refine ⟨mod_pos_of_coprime (by omega) hcop2x, Nat.mod_lt _ (by omega),
      coprime_mod_self hcop2x, ?_⟩
    rw [hper, hstab, hgx]
  have hT2_eq_small : ∀ x, Dirty x → 2 * x < u → T2 x = 2 * x :=
    fun x _ h => Nat.mod_eq_of_lt h
  have hT2_eq_big : ∀ x, Dirty x → u < 2 * x → T2 x = 2 * x - u := by
    intro x ⟨_, hxu, _, _⟩ h
    dsimp only [T2]
    have hre : 2 * x = (2 * x - u) + 1 * u := by omega
    conv => lhs; rw [hre]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2x_ne_u : ∀ x, 2 * x ≠ u := fun x heq => by omega
  -- Step 3: For every dirty `x` and `k < 4`, `11 ∤ (x + k * u)`.
  have hnot11 : ∀ x, Dirty x → ∀ k, k < 4 → ¬ (11 ∣ (x + k * u)) := by
    intro x ⟨hx0, hxu, hxcop, hgx⟩ k hk ⟨m, hm⟩
    have hk_le : k * u ≤ 3 * u := Nat.mul_le_mul_right u (by omega)
    have hm_lt : m < pmin := by omega
    have hm_ge1 : 1 ≤ m := by omega
    have hcop_lift : Nat.Coprime (x + k * u) u := by
      apply coprime_of_mod_eq (a := x)
      · rw [Nat.add_mul_mod_self_right]
      · exact hxcop
    rw [hm] at hcop_lift
    have hcopm : Nat.Coprime m u := (Nat.coprime_mul_iff_left.mp hcop_lift).2
    have hmul := hw.g_mul_window 11 m hcop11 hcopm (by omega) hm_ge1 (by omega)
    rw [hpmin 11 (by omega) hpmin_gt11 hcop11, hpmin m hm_ge1 hm_lt hcopm] at hmul
    have hper := hw.g_periodic (x + k * u) x (by rw [hm]; exact hcop_lift)
      (Nat.add_mul_mod_self_right x k u)
    rw [hm, hmul] at hper
    rw [hgx] at hper
    cases hper
  -- Step 4: Automaton state `st x = (x * inv11 u) % 11 ∈ {1..7}`.
  let uInv := inv11 u
  have huInv : (u * uInv) % 11 = 1 := mul_inv11_mod11 u h11
  let st (x : Nat) : Nat := (x * uInv) % 11
  have hst_range : ∀ x, Dirty x → 1 ≤ st x ∧ st x ≤ 7 := by
    intro x hx
    have hlt11 : st x < 11 := Nat.mod_lt _ (by omega)
    have hbad : ∀ k, k < 4 → (st x + k) % 11 ≠ 0 := by
      intro k hk hzero
      apply hnot11 x hx k hk
      have h1 : ((x + k * u) * uInv) % 11 = 0 := by
        rw [Nat.add_mul, Nat.add_mod, Nat.mul_assoc, Nat.mul_mod k (u * uInv), huInv,
          Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
        have hst_add : (x * uInv + k) % 11 = (st x + k) % 11 := by
          dsimp only [st]
          rw [Nat.add_mod (x * uInv) k 11, Nat.add_mod (x * uInv % 11) k 11, Nat.mod_mod]
        rw [hst_add]
        exact hzero
      have hdvd11 : 11 ∣ (x + k * u) * uInv := Nat.dvd_of_mod_eq_zero h1
      have hcop_uInv : Nat.Coprime 11 uInv := by
        unfold Nat.Coprime
        have h11p : ∀ d, d ∣ 11 → d = 1 ∨ d = 11 := by
          intro d hd
          have hle : d ≤ 11 := Nat.le_of_dvd (by omega) hd
          have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
              d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
          rcases hd with ⟨q, hq⟩
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rcases h11p (Nat.gcd 11 uInv) (Nat.gcd_dvd_left 11 uInv) with h1 | h2
        · exact h1
        · exfalso
          have hd : 11 ∣ uInv := by rw [← h2]; exact Nat.gcd_dvd_right 11 uInv
          rcases hd with ⟨q, hq⟩
          rw [hq] at huInv
          have : (u * (11 * q)) % 11 = 0 := by
            rw [show u * (11 * q) = 11 * (u * q) by ac_rfl, Nat.mul_mod_right]
          omega
      exact hcop_uInv.dvd_of_dvd_mul_right hdvd11
    have h0 := hbad 0 (by omega)
    have h1 := hbad 1 (by omega)
    have h2 := hbad 2 (by omega)
    have h3 := hbad 3 (by omega)
    omega
  -- Step 5: Exact state transitions under `T2`.
  have hst_small : ∀ x, Dirty x → 2 * x < u → st (T2 x) = (2 * st x) % 11 := by
    intro x hx hlt
    dsimp only [st]
    rw [hT2_eq_small x hx hlt, Nat.mul_assoc]
    exact (mul_mod_right_eq 2 (x * uInv) 11).symm
  have hst_big : ∀ x, Dirty x → u < 2 * x → st (T2 x) = (2 * st x + 10) % 11 := by
    intro x hx hgt_u
    dsimp only [st]
    rw [hT2_eq_big x hx hgt_u]
    have hadd : (2 * x - u) * uInv + u * uInv = 2 * (x * uInv) := by
      rw [← Nat.add_mul, show 2 * x - u + u = 2 * x by omega, Nat.mul_assoc]
    have hmod : (((2 * x - u) * uInv) % 11 + 1) % 11 = (2 * ((x * uInv) % 11)) % 11 := by
      have hL : (((2 * x - u) * uInv) % 11 + (u * uInv) % 11) % 11 =
          ((2 * x - u) * uInv + u * uInv) % 11 := (Nat.add_mod _ _ 11).symm
      rw [huInv] at hL
      rw [hL, hadd, mul_mod_right_eq]
    omega
  -- No two consecutive `0`s: if `2 * x < u`, then `u < 2 * T2 x`.
  have hno00 : ∀ x, Dirty x → 2 * x < u → u < 2 * T2 x := by
    intro x hx hlt
    rw [hT2_eq_small x hx hlt]
    have := hdirty_ge x hx
    omega
  -- Step 6: State pruning in `{1..7}`.
  have hne5 : ∀ x, Dirty x → st x ≠ 5 := by
    intro x hx h5
    have ⟨hlo, hhi⟩ := hst_range (T2 x) (hT2_dirty x hx)
    by_cases hlt : 2 * x < u
    · rw [hst_small x hx hlt, h5] at hhi; omega
    · rw [hst_big x hx (by have := h2x_ne_u x; omega), h5] at hhi; omega
  have h6_step : ∀ x, Dirty x → st x = 6 → 2 * x < u ∧ st (T2 x) = 1 := by
    intro x hx h6
    have ⟨hlo, _⟩ := hst_range (T2 x) (hT2_dirty x hx)
    by_cases hlt : 2 * x < u
    · exact ⟨hlt, by rw [hst_small x hx hlt, h6]⟩
    · exfalso; rw [hst_big x hx (by have := h2x_ne_u x; omega), h6] at hlo; omega
  have hne3 : ∀ x, Dirty x → st x ≠ 3 := by
    intro x hx h3
    by_cases hlt : 2 * x < u
    · have hst6 : st (T2 x) = 6 := by rw [hst_small x hx hlt, h3]
      have ⟨hlt2, _⟩ := h6_step (T2 x) (hT2_dirty x hx) hst6
      have := hno00 x hx hlt
      omega
    · have hst5 : st (T2 x) = 5 := by
        rw [hst_big x hx (by have := h2x_ne_u x; omega), h3]
      exact hne5 (T2 x) (hT2_dirty x hx) hst5
  have h2_step : ∀ x, Dirty x → st x = 2 → 2 * x < u ∧ st (T2 x) = 4 := by
    intro x hx h2
    by_cases hlt : 2 * x < u
    · exact ⟨hlt, by rw [hst_small x hx hlt, h2]⟩
    · exfalso
      have hst3 : st (T2 x) = 3 := by
        rw [hst_big x hx (by have := h2x_ne_u x; omega), h2]
      exact hne3 (T2 x) (hT2_dirty x hx) hst3
  have hne1 : ∀ x, Dirty x → st x ≠ 1 := by
    intro x hx h1
    have h1_big : ∀ y, Dirty y → st y = 1 → u < 2 * y ∧ st (T2 y) = 1 := by
      intro y hy hy1
      by_cases hlt : 2 * y < u
      · exfalso
        have hst2 : st (T2 y) = 2 := by rw [hst_small y hy hlt, hy1]
        have ⟨hlt2, _⟩ := h2_step (T2 y) (hT2_dirty y hy) hst2
        have := hno00 y hy hlt
        omega
      · have hgt_u : u < 2 * y := by have := h2x_ne_u y; omega
        exact ⟨hgt_u, by rw [hst_big y hy hgt_u, hy1]⟩
    -- Iterate `T2` `u` times: `u - T2^[j] x = 2^j * (u - x) < u`, impossible at `j = u`.
    let iter (j : Nat) : Nat := iterateNat T2 j x
    have hiter : ∀ j, Dirty (iter j) ∧ st (iter j) = 1 ∧ u - iter j = 2 ^ j * (u - x) := by
      intro j
      induction j with
      | zero => exact ⟨hx, h1, by simp [iter, iterateNat]⟩
      | succ j ih =>
        rcases ih with ⟨hdj, hstj, hsub⟩
        have ⟨hgt_u, hst_next⟩ := h1_big (iter j) hdj hstj
        refine ⟨hT2_dirty (iter j) hdj, hst_next, ?_⟩
        change u - T2 (iter j) = 2 ^ (j + 1) * (u - x)
        rw [hT2_eq_big (iter j) hdj hgt_u]
        have hlt_u : iter j < u := hdj.2.1
        have h2pow : 2 ^ (j + 1) * (u - x) = 2 * (2 ^ j * (u - x)) := by
          rw [Nat.pow_succ]; ac_rfl
        omega
    have ⟨hdu, _, hsub_u⟩ := hiter u
    have hux_ge1 : 1 ≤ u - x := by have := hx.2.1; omega
    have h2u_gt : u < 2 ^ u := two_pow_gt_self u
    have hprod_ge : 2 ^ u ≤ 2 ^ u * (u - x) := Nat.le_mul_of_pos_right (2 ^ u) hux_ge1
    omega
  have hne6 : ∀ x, Dirty x → st x ≠ 6 := by
    intro x hx h6
    have ⟨_, hst1⟩ := h6_step x hx h6
    exact hne1 (T2 x) (hT2_dirty x hx) hst1
  have h4_step : ∀ x, Dirty x → st x = 4 → u < 2 * x ∧ st (T2 x) = 7 := by
    intro x hx h4
    have ⟨_, hhi⟩ := hst_range (T2 x) (hT2_dirty x hx)
    by_cases hlt : 2 * x < u
    · exfalso; rw [hst_small x hx hlt, h4] at hhi; omega
    · have hgt_u : u < 2 * x := by have := h2x_ne_u x; omega
      exact ⟨hgt_u, by rw [hst_big x hx hgt_u, h4]⟩
  have h7_step : ∀ x, Dirty x → st x = 7 → u < 2 * x ∧ st (T2 x) = 2 := by
    intro x hx h7
    by_cases hlt : 2 * x < u
    · exfalso
      have hst3 : st (T2 x) = 3 := by rw [hst_small x hx hlt, h7]
      exact hne3 (T2 x) (hT2_dirty x hx) hst3
    · have hgt_u : u < 2 * x := by have := h2x_ne_u x; omega
      exact ⟨hgt_u, by rw [hst_big x hx hgt_u, h7]⟩
  -- Step 7: Obtain a dirty `x0` with `st x0 = 2`.
  have ⟨x_raw, hx_cop, hgx⟩ := hw.g_nontrivial
  let x1 := x_raw % u
  have hx1_dirty : Dirty x1 := by
    have hcop := coprime_mod_self hx_cop
    have hper := hw.g_periodic x1 x_raw hcop (Nat.mod_mod x_raw u)
    exact ⟨mod_pos_of_coprime (by omega) hx_cop, Nat.mod_lt _ (by omega), hcop, by rw [hper, hgx]⟩
  have hex_x0 : ∃ x0, Dirty x0 ∧ st x0 = 2 := by
    have ⟨hlo, hhi⟩ := hst_range x1 hx1_dirty
    have h1 := hne1 x1 hx1_dirty
    have h3 := hne3 x1 hx1_dirty
    have h5 := hne5 x1 hx1_dirty
    have h6 := hne6 x1 hx1_dirty
    have hcases : st x1 = 2 ∨ st x1 = 4 ∨ st x1 = 7 := by omega
    rcases hcases with h2 | h4 | h7
    · exact ⟨x1, hx1_dirty, h2⟩
    · have ⟨_, hst7⟩ := h4_step x1 hx1_dirty h4
      have ⟨_, hst2⟩ := h7_step (T2 x1) (hT2_dirty x1 hx1_dirty) hst7
      exact ⟨T2 (T2 x1), hT2_dirty _ (hT2_dirty x1 hx1_dirty), hst2⟩
    · have ⟨_, hst2⟩ := h7_step x1 hx1_dirty h7
      exact ⟨T2 x1, hT2_dirty x1 hx1_dirty, hst2⟩
  -- Step 8: 3-cycle rigidity `x_{j+1} = 8 * x_j - 3 * u ⇒ 7 * x0 = 3 * u ⇒ u ∣ 7`.
  rcases hex_x0 with ⟨x0, hx0_dirty, hx0_st⟩
  let step3 (y : Nat) : Nat := T2 (T2 (T2 y))
  have hstep3 : ∀ y, Dirty y → st y = 2 →
      Dirty (step3 y) ∧ st (step3 y) = 2 ∧
      ((7 * (step3 y : Int) - 3 * (u : Int)) = 8 * (7 * (y : Int) - 3 * (u : Int))) := by
    intro y hy hy2
    have ⟨h1_lt, h1_st⟩ := h2_step y hy hy2
    have hy1 := hT2_dirty y hy
    have ⟨h2_gt, h2_st⟩ := h4_step (T2 y) hy1 h1_st
    have hy2' := hT2_dirty (T2 y) hy1
    have ⟨h3_gt, h3_st⟩ := h7_step (T2 (T2 y)) hy2' h2_st
    have hy3 := hT2_dirty (T2 (T2 y)) hy2'
    refine ⟨hy3, h3_st, ?_⟩
    have heq1 : T2 y = 2 * y := hT2_eq_small y hy h1_lt
    have heq2 : T2 (T2 y) = 2 * T2 y - u := hT2_eq_big (T2 y) hy1 h2_gt
    have heq3 : T2 (T2 (T2 y)) = 2 * T2 (T2 y) - u := hT2_eq_big (T2 (T2 y)) hy2' h3_gt
    have hstep_nat : step3 y = 8 * y - 3 * u := by
      dsimp only [step3]
      omega
    have h8y : 3 * u < 8 * y := by omega
    rw [hstep_nat]
    omega
  let seq (j : Nat) : Nat := iterateNat step3 j x0
  have hseq : ∀ j, Dirty (seq j) ∧ st (seq j) = 2 ∧
      ((7 * (seq j : Int) - 3 * (u : Int)) = (8 ^ j : Int) * (7 * (x0 : Int) - 3 * (u : Int))) := by
    intro j
    induction j with
    | zero => exact ⟨hx0_dirty, hx0_st, by simp [seq, iterateNat]⟩
    | succ j ih =>
      rcases ih with ⟨hdj, hstj, heq⟩
      have ⟨hdn, hstn, hrel⟩ := hstep3 (seq j) hdj hstj
      refine ⟨hdn, hstn, ?_⟩
      change 7 * (step3 (seq j) : Int) - 3 * (u : Int) = (8 ^ (j + 1) : Int) * (7 * (x0 : Int) - 3 * (u : Int))
      rw [hrel, heq]
      have hpow : ((8 ^ (j + 1) : Nat) : Int) = 8 * ((8 ^ j : Nat) : Int) := by
        rw [Nat.pow_succ]; push_cast; omega
      have hpow' : (8 : Int) ^ (j + 1) = 8 * (8 : Int) ^ j := by
        rw [Int.pow_succ]; omega
      rw [hpow', Int.mul_assoc]
  have ⟨hdu, _, hequ⟩ := hseq u
  have h7x0_eq : 7 * x0 = 3 * u := by
    have hlt_u : seq u < u := hdu.2.1
    have h8u : (4 * u : Int) ≤ (8 : Int) ^ u := by
      have h := eight_pow_ge_four_mul u (by omega)
      have hcast : ((8 ^ u : Nat) : Int) = (8 : Int) ^ u := nat_pow_cast_int 8 u
      omega
    let d : Int := 7 * (x0 : Int) - 3 * (u : Int)
    have hd0 : d = 0 := by
      by_cases hpos : 1 ≤ d
      · have hprod : (8 : Int) ^ u * 1 ≤ (8 : Int) ^ u * d :=
          Int.mul_le_mul_of_nonneg_left hpos (by omega)
        dsimp only [d] at hprod
        omega
      · by_cases hneg : d ≤ -1
        · have hprod : (8 : Int) ^ u * d ≤ (8 : Int) ^ u * (-1) :=
            Int.mul_le_mul_of_nonneg_left hneg (by omega)
          dsimp only [d] at hprod
          omega
        · omega
    dsimp only [d] at hd0
    omega
  have hu_dvd7 : u ∣ 7 := by
    have hdvd : u ∣ 7 * x0 := ⟨3, by rw [h7x0_eq, Nat.mul_comm]⟩
    exact hx0_dirty.2.2.1.symm.dvd_of_dvd_mul_right hdvd
  have hule7 : u ≤ 7 := Nat.le_of_dvd (by omega) hu_dvd7
  omega

/-! ## Section 3: Theorem F2 — `x_min` Open-Interval Exclusion & `3, 5, 7, 1155 ∤ u` Closure -/

/-- Existence of the minimum dirty residue `x_min ∈ (0, u)` coprime to `u`. -/
private theorem exists_min_dirty {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g) :
    ∃ xmin, 0 < xmin ∧ xmin < u ∧ Nat.Coprime xmin u ∧ g xmin = false ∧
      ∀ y, 0 < y → y < xmin → Nat.Coprime y u → g y = true := by
  have hu3 := hw.u_ge_three
  have ⟨x, hxcop, hgx⟩ := hw.g_nontrivial
  let r := x % u
  have hr : 0 < r ∧ r < u ∧ Nat.Coprime r u ∧ g r = false := by
    have hcop := coprime_mod_self hxcop
    have hper := hw.g_periodic r x hcop (Nat.mod_mod x u)
    exact ⟨mod_pos_of_coprime (by omega) hxcop, Nat.mod_lt _ (by omega), hcop, by rw [hper, hgx]⟩
  -- Strong induction to find the least dirty `y ≤ n`.
  have hleast : ∀ n, (∃ y, y ≤ n ∧ 0 < y ∧ y < u ∧ Nat.Coprime y u ∧ g y = false) →
      ∃ xmin, 0 < xmin ∧ xmin < u ∧ Nat.Coprime xmin u ∧ g xmin = false ∧
        ∀ y, 0 < y → y < xmin → Nat.Coprime y u → g y = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ⟨y, hyn, hy0, hyu, hycop, hgy⟩
      by_cases hsmaller : ∃ z, z < y ∧ 0 < z ∧ z < u ∧ Nat.Coprime z u ∧ g z = false
      · rcases hsmaller with ⟨z, hzy, hz0, hzu, hzcop, hgz⟩
        exact ih z (by omega) ⟨z, Nat.le_refl z, hz0, hzu, hzcop, hgz⟩
      · refine ⟨y, hy0, hyu, hycop, hgy, ?_⟩
        intro z hz0 hzy hzcop
        cases hgz : g z
        · exfalso; exact hsmaller ⟨z, hzy, hz0, by omega, hzcop, hgz⟩
        · rfl
  exact hleast r ⟨r, Nat.le_refl r, hr⟩

/-- **Core Open-Interval Exclusion Lemma**:
    For any `N ∈ H = Stab_G(C)` and any `t : Nat`, `x_min / u` cannot lie in `(t / N, t / (N - 1))`. -/
theorem xmin_interval_exclusion {u xmin N t : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g)
    (_hxmin_pos : 0 < xmin) (hxmin_lt : xmin < u) (hxmin_cop : Nat.Coprime xmin u)
    (hxmin_dirty : g xmin = false)
    (hxmin_min : ∀ y, 0 < y → y < xmin → Nat.Coprime y u → g y = true)
    (hN : InStab u g N)
    (hlo : t * u < N * xmin) (hhi : (N - 1) * xmin < t * u) : False := by
  have hN_ge1 : 1 ≤ N := by
    by_cases h0 : N = 0
    · rw [h0, Nat.zero_mul] at hlo; omega
    · omega
  have hN_sub : (N - 1) * xmin + xmin = N * xmin := by
    rw [Nat.sub_mul, Nat.one_mul]
    have : xmin ≤ N * xmin := Nat.le_mul_of_pos_left xmin hN_ge1
    omega
  let y := N * xmin - t * u
  have hy_pos : 0 < y := by omega
  have hy_lt_xmin : y < xmin := by omega
  have hmod : (N * xmin) % u = y := by
    have hre : N * xmin = y + t * u := by omega
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hy_cop : Nat.Coprime y u := by
    rw [← hmod]
    exact coprime_mod_self (Nat.Coprime.mul_left hN.1 hxmin_cop)
  have hgy_true : g y = true := hxmin_min y hy_pos hy_lt_xmin hy_cop
  have hper := hw.g_periodic y (N * xmin) hy_cop (by rw [← hmod, Nat.mod_mod])
  have hstab := hN.2 xmin hxmin_cop
  rw [hgy_true, hstab, hxmin_dirty] at hper
  cases hper

/-- Endpoint unreachability: if `Nat.Coprime a u` and `u ≥ 3`, then `a * xmin ≠ b * u`. -/
private theorem endpoint_ne {u xmin a b : Nat} (hu3 : 3 ≤ u)
    (hxmin_cop : Nat.Coprime xmin u) (ha_cop : Nat.Coprime a u) :
    a * xmin ≠ b * u := by
  intro heq
  have hdvd : u ∣ a * xmin := ⟨b, by rw [heq, Nat.mul_comm]⟩
  have hu_dvd_a : u ∣ a := hxmin_cop.symm.dvd_of_dvd_mul_right hdvd
  have hgcd : Nat.gcd a u = u := by rw [Nat.gcd_comm]; exact Nat.gcd_eq_left hu_dvd_a
  unfold Nat.Coprime at ha_cop
  omega

private theorem coprime_prime_of_not_dvd {p u : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ u)) :
    Nat.Coprime p u := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p u) (Nat.gcd_dvd_left p u) with h1 | h2
  · exact h1
  · exfalso; exact hnd (by rw [← h2]; exact Nat.gcd_dvd_right p u)

private theorem isPrime_3 : IsPrime 3 := ⟨by omega, fun d hd => by
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd with ⟨k, hk⟩
  rcases hcases with rfl | rfl | rfl | rfl <;> omega⟩
private theorem isPrime_5 : IsPrime 5 := ⟨by omega, fun d hd => by
  have hle : d ≤ 5 := Nat.le_of_dvd (by omega) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hd with ⟨k, hk⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩
private theorem isPrime_7 : IsPrime 7 := ⟨by omega, fun d hd => by
  have hle : d ≤ 7 := Nat.le_of_dvd (by omega) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hd with ⟨k, hk⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

/-- **Theorem F2a**: If `3 ∤ u`, then `9 * pmin < 2 * u`. -/
theorem not_dvd_3_pmin_bound {u pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (h3 : ¬ (3 ∣ u)) (hpmin : IsMinDirtyBound u g pmin) :
    9 * pmin < 2 * u := by
  have hu3 := hw.u_ge_three
  have hcop2 := coprime_two_of_odd hw.u_odd
  have hcop3 := coprime_prime_of_not_dvd isPrime_3 h3
  have h2H : InStab u g 2 := two_in_stab hw
  have h3H : InStab u g 3 := small_coprime_in_stab hw hcop3 (by omega) (by omega)
  have h4H : InStab u g 4 := mul_in_stab h2H h2H
  have h9H : InStab u g 9 := mul_in_stab h3H h3H
  have ⟨xm, hxm0, hxmu, hxm_cop, hxm_dirty, hxm_min⟩ := exists_min_dirty hw
  have hpmin_le : pmin ≤ xm := by
    by_cases hlt : xm < pmin
    · have := hpmin xm hxm0 hlt hxm_cop; rw [this] at hxm_dirty; cases hxm_dirty
    · omega
  have hne2 := endpoint_ne hu3 hxm_cop hcop2 (b := 1)
  have hne3 := endpoint_ne hu3 hxm_cop hcop3 (b := 1)
  have hne4 := endpoint_ne hu3 hxm_cop (Nat.Coprime.mul_left hcop2 hcop2) (b := 1)
  have hne9 := endpoint_ne hu3 hxm_cop (Nat.Coprime.mul_left hcop3 hcop3) (b := 2)
  have hlt_half : 2 * xm < u := by
    by_cases h : u < 2 * xm
    · exfalso; exact xmin_interval_exclusion (t := 1) hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h2H (by omega) (by omega)
    · omega
  have hlt_third : 3 * xm < u := by
    by_cases h : u < 3 * xm
    · exfalso; exact xmin_interval_exclusion (t := 1) hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h3H (by omega) (by omega)
    · omega
  have hlt_quarter : 4 * xm < u := by
    by_cases h : u < 4 * xm
    · exfalso; exact xmin_interval_exclusion (t := 1) hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h4H (by omega) (by omega)
    · omega
  have hlt_2_9 : 9 * xm < 2 * u := by
    by_cases h : 2 * u < 9 * xm
    · exfalso; exact xmin_interval_exclusion hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h9H h (by omega)
    · omega
  omega

/-- **Theorem F2b**: If `5 ∤ u`, then `20 * pmin < 7 * u`. -/
theorem not_dvd_5_pmin_bound {u pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (h5 : ¬ (5 ∣ u)) (hpmin : IsMinDirtyBound u g pmin) :
    20 * pmin < 7 * u := by
  have hu3 := hw.u_ge_three
  have hcop2 := coprime_two_of_odd hw.u_odd
  have hcop5 := coprime_prime_of_not_dvd isPrime_5 h5
  have h2H : InStab u g 2 := two_in_stab hw
  have h5H : InStab u g 5 := small_coprime_in_stab hw hcop5 (by omega) (by omega)
  have h4H : InStab u g 4 := mul_in_stab h2H h2H
  have h8H : InStab u g 8 := mul_in_stab h4H h2H
  have h20H : InStab u g 20 := mul_in_stab h4H h5H
  have h25H : InStab u g 25 := mul_in_stab h5H h5H
  have ⟨xm, hxm0, hxmu, hxm_cop, hxm_dirty, hxm_min⟩ := exists_min_dirty hw
  have hpmin_le : pmin ≤ xm := by
    by_cases hlt : xm < pmin
    · have := hpmin xm hxm0 hlt hxm_cop; rw [this] at hxm_dirty; cases hxm_dirty
    · omega
  have hne2 := endpoint_ne hu3 hxm_cop hcop2 (b := 1)
  have hne5 := endpoint_ne hu3 hxm_cop hcop5 (b := 2)
  have hne8 := endpoint_ne hu3 hxm_cop h8H.1 (b := 3)
  have hne25 := endpoint_ne hu3 hxm_cop h25H.1 (b := 9)
  have hne20 := endpoint_ne hu3 hxm_cop h20H.1 (b := 7)
  have hlt1 : 2 * xm < u := by
    by_cases h : u < 2 * xm
    · exfalso; exact xmin_interval_exclusion (t := 1) hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h2H (by omega) (by omega)
    · omega
  have hlt2 : 5 * xm < 2 * u := by
    by_cases h : 2 * u < 5 * xm
    · exfalso; exact xmin_interval_exclusion hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h5H h (by omega)
    · omega
  have hlt3 : 8 * xm < 3 * u := by
    by_cases h : 3 * u < 8 * xm
    · exfalso; exact xmin_interval_exclusion hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h8H h (by omega)
    · omega
  have hlt4 : 25 * xm < 9 * u := by
    by_cases h : 9 * u < 25 * xm
    · exfalso; exact xmin_interval_exclusion hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h25H h (by omega)
    · omega
  have hlt5 : 20 * xm < 7 * u := by
    by_cases h : 7 * u < 20 * xm
    · exfalso; exact xmin_interval_exclusion hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h20H h (by omega)
    · omega
  omega

/-- **Theorem F2c**: If `7 ∤ u`, then `14 * pmin < 5 * u`. -/
theorem not_dvd_7_pmin_bound {u pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (h7 : ¬ (7 ∣ u)) (hpmin : IsMinDirtyBound u g pmin) :
    14 * pmin < 5 * u := by
  have hu3 := hw.u_ge_three
  have hcop2 := coprime_two_of_odd hw.u_odd
  have hcop7 := coprime_prime_of_not_dvd isPrime_7 h7
  have h2H : InStab u g 2 := two_in_stab hw
  have h7H : InStab u g 7 := small_coprime_in_stab hw hcop7 (by omega) (by omega)
  have h8H : InStab u g 8 := mul_in_stab (mul_in_stab h2H h2H) h2H
  have h14H : InStab u g 14 := mul_in_stab h2H h7H
  have ⟨xm, hxm0, hxmu, hxm_cop, hxm_dirty, hxm_min⟩ := exists_min_dirty hw
  have hpmin_le : pmin ≤ xm := by
    by_cases hlt : xm < pmin
    · have := hpmin xm hxm0 hlt hxm_cop; rw [this] at hxm_dirty; cases hxm_dirty
    · omega
  have hne2 := endpoint_ne hu3 hxm_cop hcop2 (b := 1)
  have hne7 := endpoint_ne hu3 hxm_cop hcop7 (b := 3)
  have hne8 := endpoint_ne hu3 hxm_cop h8H.1 (b := 3)
  have hne14 := endpoint_ne hu3 hxm_cop h14H.1 (b := 5)
  have hlt1 : 2 * xm < u := by
    by_cases h : u < 2 * xm
    · exfalso; exact xmin_interval_exclusion (t := 1) hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h2H (by omega) (by omega)
    · omega
  have hlt2 : 7 * xm < 3 * u := by
    by_cases h : 3 * u < 7 * xm
    · exfalso; exact xmin_interval_exclusion hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h7H h (by omega)
    · omega
  have hlt3 : 8 * xm < 3 * u := by
    by_cases h : 3 * u < 8 * xm
    · exfalso; exact xmin_interval_exclusion hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h8H h (by omega)
    · omega
  have hlt4 : 14 * xm < 5 * u := by
    by_cases h : 5 * u < 14 * xm
    · exfalso; exact xmin_interval_exclusion hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h14H h (by omega)
    · omega
  omega

/-- **Theorem F2d (Combined Right-End Closure for `1155 ∤ u`)**:
    For every odd `u > 30` with `1155 ∤ u`, `11 * pmin ≤ 4 * u`. -/
theorem not_dvd_1155_pmin_bound {u pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hu30 : 30 < u) (h1155 : ¬ (1155 ∣ u))
    (hpmin : IsMinDirtyBound u g pmin) :
    11 * pmin ≤ 4 * u := by
  by_cases h3 : 3 ∣ u
  · by_cases h5 : 5 ∣ u
    · by_cases h7 : 7 ∣ u
      · by_cases h11 : 11 ∣ u
        · exfalso
          apply h1155
          rcases h3 with ⟨a, ha⟩
          rcases h5 with ⟨b, hb⟩
          rcases h7 with ⟨c, hc⟩
          rcases h11 with ⟨d, hd⟩
          have h15 : ∃ x, u = 15 * x := ⟨2 * b - a, by omega⟩
          rcases h15 with ⟨x, hx⟩
          have h105 : ∃ y, u = 105 * y := ⟨c - 2 * x, by omega⟩
          rcases h105 with ⟨y, hy⟩
          exact ⟨2 * d - 19 * y, by omega⟩
        · exact mod11_automaton_pmin_bound hw hu30 h11 hpmin
      · have := not_dvd_7_pmin_bound hw h7 hpmin; omega
    · have := not_dvd_5_pmin_bound hw h5 hpmin; omega
  · have := not_dvd_3_pmin_bound hw h3 hpmin; omega

/-! ## Section 4: Theorem F3 — 5-Line Collision-Free Dirty-Prime Injection -/

private theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    exact (coprime_prime_of_not_dvd hp hpa).dvd_of_dvd_mul_left hdvd

/-- **Theorem F3 (5-Line Collision-Free Dirty-Prime Injection)**:
    In Gap B (`q² > 4u`), if a prime `q' ≥ q` divides both `m₁ q + k₁ u` and `m₂ q + k₂ u`
    with `1 ≤ k₁, k₂ ≤ 3` and `m₁ q < u, m₂ q < u`, then `k₂ * m₁ = k₁ * m₂`. -/
theorem gapB_collision_free_injection {u q q' m1 m2 k1 k2 : Nat}
    (hq_prime : IsPrime q) (hq_ndvd : ¬ (q ∣ u)) (hq_sq : 4 * u < q * q)
    (hq'_prime : IsPrime q') (hq'_ge : q ≤ q')
    (hk1_ge : 1 ≤ k1) (hk1_le : k1 ≤ 3) (_hk2_ge : 1 ≤ k2) (hk2_le : k2 ≤ 3)
    (hm1_ge1 : 1 ≤ m1) (hm1_lt : m1 * q < u) (hm2_lt : m2 * q < u)
    (hdvd1 : q' ∣ (m1 * q + k1 * u)) (hdvd2 : q' ∣ (m2 * q + k2 * u)) :
    k2 * m1 = k1 * m2 := by
  have hq_lt_u : q < u := by
    have hle : q ≤ m1 * q := Nat.le_mul_of_pos_left q hm1_ge1
    omega
  have hq_gt3 : 3 < q := by
    by_cases hle4 : q ≤ 4
    · have : q * q ≤ 4 * q := Nat.mul_le_mul_right q hle4
      omega
    · omega
  -- First show `q' ≠ q`: if `q' = q`, then `q ∣ k1 * u`, contradicting `q > 3 ≥ k1` and `q ∤ u`.
  have hne : q' ≠ q := by
    intro heq
    rw [heq] at hdvd1
    have hq_dvd_ku : q ∣ k1 * u := by
      rcases hdvd1 with ⟨t, ht⟩
      refine ⟨t - m1, ?_⟩
      rw [Nat.mul_sub]
      have hre : q * t = m1 * q + k1 * u := ht.symm
      have hre2 : q * m1 = m1 * q := Nat.mul_comm q m1
      omega
    rcases isPrime_dvd_mul hq_prime hq_dvd_ku with hk | hu
    · have := Nat.le_of_dvd (by omega) hk; omega
    · exact hq_ndvd hu
  have hq'_cop_q : Nat.Coprime q' q := by
    apply coprime_prime_of_not_dvd hq'_prime
    intro hdvd
    rcases hq_prime.2 q' hdvd with h1 | h2
    · have := hq'_prime.1; omega
    · exact hne h2
  -- Eliminate `u` via `k2 * (m1 * q + k1 * u) - k1 * (m2 * q + k2 * u)`.
  have hbound : ∀ a b : Nat, a * q < 3 * u → b * q < 3 * u → q' ∣ (a - b) * q → b ≤ a → a = b := by
    intro a b ha _ hdvd_diff hba
    have hdvd_ab : q' ∣ (a - b) := hq'_cop_q.dvd_of_dvd_mul_right hdvd_diff
    by_cases heq : a = b
    · exact heq
    · have hle : q' ≤ a - b := Nat.le_of_dvd (by omega) hdvd_ab
      have hqq : q * q ≤ (a - b) * q := Nat.mul_le_mul_right q (by omega)
      have hab_le : (a - b) * q ≤ a * q := Nat.mul_le_mul_right q (by omega)
      omega
  have hk2m1_lt : (k2 * m1) * q < 3 * u := by
    have h1 : k2 * (m1 * q) ≤ 3 * (m1 * q) := Nat.mul_le_mul_right _ hk2_le
    have h2 : (k2 * m1) * q = k2 * (m1 * q) := by ac_rfl
    omega
  have hk1m2_lt : (k1 * m2) * q < 3 * u := by
    have h1 : k1 * (m2 * q) ≤ 3 * (m2 * q) := Nat.mul_le_mul_right _ hk1_le
    have h2 : (k1 * m2) * q = k1 * (m2 * q) := by ac_rfl
    omega
  rcases hdvd1 with ⟨t1, ht1⟩
  rcases hdvd2 with ⟨t2, ht2⟩
  by_cases hord : k1 * m2 ≤ k2 * m1
  · apply hbound (k2 * m1) (k1 * m2) hk2m1_lt hk1m2_lt _ hord
    refine ⟨k2 * t1 - k1 * t2, ?_⟩
    have h1 : q' * (k2 * t1) = (k2 * m1) * q + k2 * k1 * u := by
      have : k2 * (m1 * q + k1 * u) = k2 * (q' * t1) := congrArg (k2 * ·) ht1
      rw [Nat.mul_add] at this
      have ha : k2 * (q' * t1) = q' * (k2 * t1) := by ac_rfl
      have hb : k2 * (m1 * q) = (k2 * m1) * q := by ac_rfl
      have hc : k2 * (k1 * u) = k2 * k1 * u := by ac_rfl
      omega
    have h2 : q' * (k1 * t2) = (k1 * m2) * q + k2 * k1 * u := by
      have : k1 * (m2 * q + k2 * u) = k1 * (q' * t2) := congrArg (k1 * ·) ht2
      rw [Nat.mul_add] at this
      have ha : k1 * (q' * t2) = q' * (k1 * t2) := by ac_rfl
      have hb : k1 * (m2 * q) = (k1 * m2) * q := by ac_rfl
      have hc : k1 * (k2 * u) = k2 * k1 * u := by ac_rfl
      omega
    rw [Nat.sub_mul, Nat.mul_sub]
    have hge : (k1 * m2) * q ≤ (k2 * m1) * q := Nat.mul_le_mul_right q hord
    omega
  · symm
    apply hbound (k1 * m2) (k2 * m1) hk1m2_lt hk2m1_lt _ (by omega)
    refine ⟨k1 * t2 - k2 * t1, ?_⟩
    have h1 : q' * (k2 * t1) = (k2 * m1) * q + k2 * k1 * u := by
      have : k2 * (m1 * q + k1 * u) = k2 * (q' * t1) := congrArg (k2 * ·) ht1
      rw [Nat.mul_add] at this
      have ha : k2 * (q' * t1) = q' * (k2 * t1) := by ac_rfl
      have hb : k2 * (m1 * q) = (k2 * m1) * q := by ac_rfl
      have hc : k2 * (k1 * u) = k2 * k1 * u := by ac_rfl
      omega
    have h2 : q' * (k1 * t2) = (k1 * m2) * q + k2 * k1 * u := by
      have : k1 * (m2 * q + k2 * u) = k1 * (q' * t2) := congrArg (k1 * ·) ht2
      rw [Nat.mul_add] at this
      have ha : k1 * (q' * t2) = q' * (k1 * t2) := by ac_rfl
      have hb : k1 * (m2 * q) = (k1 * m2) * q := by ac_rfl
      have hc : k1 * (k2 * u) = k2 * k1 * u := by ac_rfl
      omega
    rw [Nat.sub_mul, Nat.mul_sub]
    have hge : (k2 * m1) * q ≤ (k1 * m2) * q := Nat.mul_le_mul_right q (by omega)
    omega

/-! ## Section 5: Theorem F4 — ω(u)-Free r-Bonacci Binary Prefix Injection & Hole-Avoidance Bound -/

/-- **Theorem F4a (Binary Prefix Injection)**:
    For any `u < 2^n`, the `n`-bit binary prefix map `x ↦ (2^n * x) / u` is strictly
    injective on `(0, u)` and lands in `[0, 2^n)`. -/
theorem binary_prefix_injective {u n x1 x2 : Nat} (hu : 0 < u) (h2n : u < 2 ^ n)
    (_hx1_lt : x1 < u) (_hx2_lt : x2 < u)
    (heq : (2 ^ n * x1) / u = (2 ^ n * x2) / u) :
    x1 = x2 := by
  have h1 := Nat.div_add_mod (2 ^ n * x1) u
  have h2 := Nat.div_add_mod (2 ^ n * x2) u
  have hm1 := Nat.mod_lt (2 ^ n * x1) hu
  have hm2 := Nat.mod_lt (2 ^ n * x2) hu
  have hq : u * ((2 ^ n * x1) / u) = u * ((2 ^ n * x2) / u) := congrArg (u * ·) heq
  by_cases hlt : x1 < x2
  · have hge : x1 + 1 ≤ x2 := by omega
    have hmul : 2 ^ n * (x1 + 1) ≤ 2 ^ n * x2 := Nat.mul_le_mul_left (2 ^ n) hge
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · by_cases hgt : x2 < x1
    · have hge : x2 + 1 ≤ x1 := by omega
      have hmul : 2 ^ n * (x2 + 1) ≤ 2 ^ n * x1 := Nat.mul_le_mul_left (2 ^ n) hge
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · omega

/-- **Theorem F4b (Zero-Run Shift Identity)**:
    If bits `[j, j + r)` of `(2^n * x) / u` are all zero (i.e. `(((2^n * x) / u) / 2^(n - j - r)) % 2^r = 0`),
    then `2^r * ((2^j * x) % u) < u` (zero `ω(u)` dependence!). -/
theorem zero_run_implies_small_shift {u n j r x : Nat} (hu : 0 < u) (hjr : j + r ≤ n)
    (hzero : (((2 ^ n * x) / u) / 2 ^ (n - j - r)) % 2 ^ r = 0) :
    2 ^ r * ((2 ^ j * x) % u) < u := by
  let s := n - j - r
  have hn : n = (j + r) + s := by omega
  have h2n : 2 ^ n = 2 ^ (j + r) * 2 ^ s := by rw [hn, Nat.pow_add]
  have h2s_pos : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have h2r_pos : 0 < 2 ^ r := Nat.pow_pos (by omega)
  -- Step 1: `((2^n * x) / u) / 2^s = (2^(j + r) * x) / u`.
  have hQ : ((2 ^ n * x) / u) / 2 ^ s = (2 ^ (j + r) * x) / u := by
    rw [Nat.div_div_eq_div_mul, h2n]
    have hre1 : 2 ^ (j + r) * 2 ^ s * x = 2 ^ s * (2 ^ (j + r) * x) := by ac_rfl
    have hre2 : u * 2 ^ s = 2 ^ s * u := Nat.mul_comm u (2 ^ s)
    rw [hre1, hre2, Nat.mul_div_mul_left _ _ h2s_pos]
  rw [hQ] at hzero
  -- Step 2: `Q = (2^(j+r) * x) / u` is divisible by `2^r`, so `Q = 2^r * K` with `K = (2^j * x) / u`.
  let Q := (2 ^ (j + r) * x) / u
  let K := Q / 2 ^ r
  have hQ_eq : Q = 2 ^ r * K := by
    have hdm : 2 ^ r * K + Q % 2 ^ r = Q := Nat.div_add_mod Q (2 ^ r)
    have hQ_mod : Q % 2 ^ r = 0 := hzero
    omega
  have hK_eq : K = (2 ^ j * x) / u := by
    dsimp only [K, Q]
    rw [Nat.div_div_eq_div_mul, Nat.pow_add]
    have hre1 : 2 ^ j * 2 ^ r * x = 2 ^ r * (2 ^ j * x) := by ac_rfl
    have hre2 : u * 2 ^ r = 2 ^ r * u := Nat.mul_comm u (2 ^ r)
    rw [hre1, hre2, Nat.mul_div_mul_left _ _ h2r_pos]
  -- Step 3: Compare `2^(j+r) * x = 2^r * (K * u + (2^j * x) % u)` with `Q * u + (2^(j+r) * x) % u`.
  have hdm_j := Nat.div_add_mod (2 ^ j * x) u
  have hdm_jr : u * Q + (2 ^ (j + r) * x) % u = 2 ^ (j + r) * x := Nat.div_add_mod (2 ^ (j + r) * x) u
  have hmod_jr_lt := Nat.mod_lt (2 ^ (j + r) * x) hu
  have hLHS : 2 ^ (j + r) * x = u * Q + 2 ^ r * ((2 ^ j * x) % u) := by
    have hre : 2 ^ j * 2 ^ r * x = 2 ^ r * (2 ^ j * x) := by ac_rfl
    have hre2 : 2 ^ r * (u * K) = u * (2 ^ r * K) := by ac_rfl
    conv => lhs; rw [Nat.pow_add, hre, ← hdm_j, Nat.mul_add, ← hK_eq, hre2, ← hQ_eq]
  omega

/-- Decidable check that an `n`-bit word `w` has no run of `r` consecutive zero bits. -/
def hasNoZeroRun (n r w : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 =>
      if k + r ≤ n then
        if (w / 2 ^ (n - k - r)) % 2 ^ r == 0 then false else go k
      else go k
  go n

private theorem hasNoZeroRun_go_true_iff (n r w : Nat) :
    ∀ m, hasNoZeroRun.go n r w m = true ↔
      ∀ j, j < m → j + r ≤ n → (w / 2 ^ (n - j - r)) % 2 ^ r ≠ 0 := by
  intro m
  induction m with
  | zero =>
    constructor
    · intro _ j hj; omega
    · intro _; rfl
  | succ m ih =>
    dsimp only [hasNoZeroRun.go]
    by_cases hmr : m + r ≤ n
    · simp only [hmr, ↓reduceIte]
      by_cases hz : (w / 2 ^ (n - m - r)) % 2 ^ r = 0
      · simp only [beq_iff_eq, hz, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro h
        exact h m (by omega) hmr hz
      · simp only [beq_iff_eq, hz, ↓reduceIte]
        rw [ih]
        constructor
        · intro h j hjm hjr
          by_cases hjm' : j = m
          · subst hjm'; exact hz
          · exact h j (by omega) hjr
        · intro h j hjm hjr
          exact h j (by omega) hjr
    · simp only [hmr, ↓reduceIte]
      rw [ih]
      constructor
      · intro h j hjm hjr
        by_cases hjm' : j = m
        · subst hjm'; omega
        · exact h j (by omega) hjr
      · intro h j hjm hjr
        exact h j (by omega) hjr

/-- Pure-core counting helper: an injective map `f : Nat → Nat` sending a `Nodup` list `l`
    into elements of `target` gives `l.length ≤ target.length`. -/
private theorem nodup_length_le_of_inj_mem {f : Nat → Nat} :
    ∀ (l target : List Nat),
      l.Nodup → (∀ x, x ∈ l → f x ∈ target) →
      (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) →
      l.length ≤ target.length := by
  intro l
  induction l with
  | nil => intro _ _ _ _; simp
  | cons a t ih =>
    intro target hnd hmem hinj
    have ha_notin : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    have hfa_mem : f a ∈ target := hmem a (List.mem_cons_self ..)
    let target' := target.erase (f a)
    have hlen_erase : target'.length + 1 = target.length := by
      dsimp only [target']
      have h1 := List.length_erase_of_mem hfa_mem
      have hpos : 0 < target.length := List.length_pos_of_mem hfa_mem
      omega
    have ht_mem : ∀ x, x ∈ t → f x ∈ target' := by
      intro x hxt
      have hfx_mem : f x ∈ target := hmem x (List.mem_cons_of_mem a hxt)
      have hne : f x ≠ f a := by
        intro heq
        have := hinj x a (List.mem_cons_of_mem a hxt) (List.mem_cons_self ..) heq
        exact ha_notin (this ▸ hxt)
      dsimp only [target']
      exact (List.mem_erase_of_ne hne).mpr hfx_mem
    have ht_inj : ∀ x y, x ∈ t → y ∈ t → f x = f y → x = y :=
      fun x y hx hy heq => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) heq
    have hrec := ih target' ht_nd ht_mem ht_inj
    simp only [List.length_cons]
    omega

/-- **Theorem F4c (`r`-Bonacci Hole-Avoidance Counting Bound)**:
    For any odd `u ≥ 3`, `u < 2^n`, and `2^r * pmin ≥ u`, the number of dirty elements in `(0, u)`
    is bounded above by the number of `n`-bit binary words avoiding `r` consecutive `0`s
    (zero `ω(u)` dependence!). -/
theorem dirty_card_le_noZeroRun {u n r pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (h2n : u < 2 ^ n) (_hr_pos : 1 ≤ r)
    (hpmin : IsMinDirtyBound u g pmin) (h2r_pmin : u ≤ 2 ^ r * pmin)
    (dirtyList : List Nat) (hnd : dirtyList.Nodup)
    (hdirty : ∀ x, x ∈ dirtyList → 0 < x ∧ x < u ∧ Nat.Coprime x u ∧ g x = false) :
    dirtyList.length ≤ ((List.range (2 ^ n)).filter (hasNoZeroRun n r)).length := by
  have hu3 := hw.u_ge_three
  have hcop2 := coprime_two_of_odd hw.u_odd
  let f (x : Nat) : Nat := (2 ^ n * x) / u
  apply nodup_length_le_of_inj_mem dirtyList ((List.range (2 ^ n)).filter (hasNoZeroRun n r)) hnd
  · intro x hx
    have ⟨hx0, hxu, hxcop, hgx⟩ := hdirty x hx
    rw [List.mem_filter, List.mem_range]
    refine ⟨?_, ?_⟩
    · apply Nat.div_lt_of_lt_mul
      have h1 : 2 ^ n * x < 2 ^ n * u := Nat.mul_lt_mul_of_pos_left hxu (Nat.pow_pos (by omega))
      rw [Nat.mul_comm]
      exact h1
    · rw [hasNoZeroRun, hasNoZeroRun_go_true_iff]
      intro j _ hjr hzero
      have hsmall := zero_run_implies_small_shift (by omega : 0 < u) hjr hzero
      let y := (2 ^ j * x) % u
      have h2j_stab : InStab u g (2 ^ j) := pow_in_stab (two_in_stab hw) j
      have hy_cop : Nat.Coprime y u := coprime_mod_self (Nat.Coprime.mul_left h2j_stab.1 hxcop)
      have hy_pos : 0 < y := mod_pos_of_coprime (by omega) (Nat.Coprime.mul_left h2j_stab.1 hxcop)
      have hy_lt_pmin : y < pmin := by
        have hsmall' : 2 ^ r * y < u := hsmall
        by_cases hge : pmin ≤ y
        · have : 2 ^ r * pmin ≤ 2 ^ r * y := Nat.mul_le_mul_left (2 ^ r) hge
          omega
        · omega
      have hgy_true : g y = true := hpmin y hy_pos hy_lt_pmin hy_cop
      have hper := hw.g_periodic y (2 ^ j * x) hy_cop (Nat.mod_mod (2 ^ j * x) u)
      have hstab := h2j_stab.2 x hxcop
      rw [hgy_true, hstab, hgx] at hper
      cases hper
  · intro x1 x2 hx1 hx2 heq
    exact binary_prefix_injective (by omega) h2n (hdirty x1 hx1).2.1 (hdirty x2 hx2).2.1 heq

/-! ## Section 6: Axiom Audit -/

#print axioms mod11_automaton_pmin_bound
#print axioms xmin_interval_exclusion
#print axioms not_dvd_3_pmin_bound
#print axioms not_dvd_5_pmin_bound
#print axioms not_dvd_7_pmin_bound
#print axioms not_dvd_1155_pmin_bound
#print axioms gapB_collision_free_injection
#print axioms binary_prefix_injective
#print axioms zero_run_implies_small_shift
#print axioms dirty_card_le_noZeroRun

end MO516491.GapBAutomatonClosure
