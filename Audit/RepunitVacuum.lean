/-!
# MO #516491 (Layer 1, File 2): Repunit & Odd-Element Vacuum Theorems + Theorem A2 Combinatorial Lemmas

Pure Lean 4.36.0 formalization with zero external dependencies (no Mathlib),
zero `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `partial`.
All theorems depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MO516491.RepunitVacuum

/-! ## Section 1: Self-Contained Core Interface & Arithmetic Helpers -/

/-- Global functional condition on an odd modulus `u ≥ 3`. -/
structure ValidGlobal (u : Nat) (g : Nat → Bool) : Prop where
  g_one : g 1 = true
  g_two : g 2 = true
  g_periodic : ∀ n, Nat.gcd n u = 1 → g (n % u) = g n
  g_mul : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 4 * u → Nat.gcd (a * b) u = 1 →
    g ((a * b) % u) = (g (a % u) && g (b % u))
  g_nontrivial : ∃ r, 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ g r = false

/-- Stabilizer subgroup predicate `IsStab u g h`. -/
def IsStab (u : Nat) (g : Nat → Bool) (h : Nat) : Prop :=
  Nat.gcd h u = 1 ∧ ∀ r, Nat.gcd r u = 1 → g ((h * r) % u) = g (r % u)

/-- Primality predicate in pure Lean 4 core. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

private theorem dvd_add_of_dvd {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b := by
  have ⟨x, hx⟩ := ha
  have ⟨y, hy⟩ := hb
  exact ⟨x + y, by rw [hx, hy, Nat.mul_add]⟩

private theorem dvd_right_of_dvd_add {d a b : Nat} (ha : d ∣ a) (hab : d ∣ a + b) : d ∣ b := by
  have ⟨x, hx⟩ := ha
  have ⟨y, hy⟩ := hab
  refine ⟨y - x, ?_⟩
  rw [Nat.mul_sub]
  omega

private theorem dvd_mul_right_of_dvd {d a : Nat} (b : Nat) (ha : d ∣ a) : d ∣ a * b := by
  have ⟨x, hx⟩ := ha
  exact ⟨x * b, by rw [hx, Nat.mul_assoc]⟩

private theorem gcd_mod_left (a u : Nat) : Nat.gcd (a % u) u = Nat.gcd a u := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd (a % u) u ∣ a % u := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (a % u) u ∣ u := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd (a % u) u ∣ u * (a / u) := dvd_mul_right_of_dvd (a / u) h2
      have h4 := dvd_add_of_dvd h3 h1
      rw [Nat.div_add_mod] at h4
      exact h4
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd a u ∣ a := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd a u ∣ u := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd a u ∣ u * (a / u) := dvd_mul_right_of_dvd (a / u) h2
      have h1' : Nat.gcd a u ∣ u * (a / u) + a % u := by rw [Nat.div_add_mod]; exact h1
      exact dvd_right_of_dvd_add h3 h1' 
    · exact Nat.gcd_dvd_right _ _

private theorem gcd_add_mul_left (a k u : Nat) : Nat.gcd (a + k * u) u = Nat.gcd a u := by
  rw [← gcd_mod_left (a + k * u) u, Nat.add_mul_mod_self_right, gcd_mod_left]

private theorem dvd_of_gcd_one_dvd_mul {a b u : Nat} (hg : Nat.gcd a u = 1) (hd : u ∣ a * b) :
    u ∣ b := by
  have h1 : u ∣ Nat.gcd (a * b) (u * b) := Nat.dvd_gcd hd (Nat.dvd_mul_right u b)
  rw [Nat.gcd_mul_right, hg, Nat.one_mul] at h1
  exact h1

private theorem gcd_mul_eq_one {a b u : Nat} (ha : Nat.gcd a u = 1) (hb : Nat.gcd b u = 1) :
    Nat.gcd (a * b) u = 1 := by
  let d := Nat.gcd (a * b) u
  have hd_ab : d ∣ a * b := Nat.gcd_dvd_left _ _
  have hd_u : d ∣ u := Nat.gcd_dvd_right _ _
  have hga : Nat.gcd a d = 1 := by
    have hdiv : Nat.gcd a d ∣ Nat.gcd a u :=
      Nat.dvd_gcd (Nat.gcd_dvd_left a d) (Nat.dvd_trans (Nat.gcd_dvd_right a d) hd_u)
    rw [ha] at hdiv
    exact Nat.dvd_antisymm hdiv (Nat.one_dvd _)
  have hd_b : d ∣ b := dvd_of_gcd_one_dvd_mul hga hd_ab
  have hdiv : d ∣ Nat.gcd b u := Nat.dvd_gcd hd_b hd_u
  rw [hb] at hdiv
  exact Nat.dvd_antisymm hdiv (Nat.one_dvd _)

private theorem gcd_eq_one_of_mul_left {a b u : Nat} (h : Nat.gcd (a * b) u = 1) :
    Nat.gcd a u = 1 := by
  have hdiv : Nat.gcd a u ∣ Nat.gcd (a * b) u :=
    Nat.dvd_gcd (dvd_mul_right_of_dvd b (Nat.gcd_dvd_left a u)) (Nat.gcd_dvd_right a u)
  rw [h] at hdiv
  exact Nat.dvd_antisymm hdiv (Nat.one_dvd _)

private theorem gcd_eq_one_of_mul_right {a b u : Nat} (h : Nat.gcd (a * b) u = 1) :
    Nat.gcd b u = 1 := by
  rw [Nat.mul_comm] at h
  exact gcd_eq_one_of_mul_left h

private theorem gcd_pow_eq_one {a u : Nat} (k : Nat) (h : Nat.gcd a u = 1) :
    Nat.gcd (a ^ k) u = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_eq_one ih h

private theorem gcd_two_of_odd {u : Nat} (hodd : u % 2 = 1) : Nat.gcd 2 u = 1 := by
  rw [Nat.gcd_comm, ← gcd_mod_left, hodd]
  simp

private theorem mod_pos_of_gcd_one {r u : Nat} (hu : 2 ≤ u) (hg : Nat.gcd r u = 1) :
    1 ≤ r % u := by
  by_cases h0 : r % u = 0
  · have hdiv : u ∣ r := Nat.dvd_of_mod_eq_zero h0
    have hgu : u ∣ Nat.gcd r u := Nat.dvd_gcd hdiv (Nat.dvd_refl u)
    rw [hg] at hgu
    have hle : u ≤ 1 := Nat.le_of_dvd (by omega) hgu
    omega
  · omega

private theorem exists_bezout_int (a b : Nat) :
    ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, 0, ?_⟩
      simp
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      have ⟨x, y, hxy⟩ := ih (a % b) hlt b
      have hgcd : Nat.gcd b (a % b) = Nat.gcd a b := by
        rw [Nat.gcd_comm, gcd_mod_left]
      have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
      have hmod_int : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
        omega
      refine ⟨y, x - ((a / b : Nat) : Int) * y, ?_⟩
      rw [hmod_int, hgcd] at hxy
      have hlin :
          (a : Int) * y + (b : Int) * (x - ((a / b : Nat) : Int) * y) =
          (b : Int) * x + ((a : Int) - (b : Int) * ((a / b : Nat) : Int)) * y := by
        rw [Int.mul_sub, Int.sub_mul, ← Int.mul_assoc]
        omega
      rw [hlin]
      exact hxy

private theorem exists_mod_inv {a u : Nat} (hu : 2 ≤ u) (hg : Nat.gcd a u = 1) :
    ∃ b, 1 ≤ b ∧ b < u ∧ (a * b) % u = 1 ∧ Nat.gcd b u = 1 := by
  have ⟨x, y, hxy⟩ := exists_bezout_int a u
  rw [hg] at hxy
  have hu_pos : (0 : Int) < (u : Int) := by omega
  let rInt : Int := x % (u : Int)
  have hr_nonneg : 0 ≤ rInt := Int.emod_nonneg x (by omega)
  have hr_lt : rInt < (u : Int) := Int.emod_lt_of_pos x hu_pos
  let b : Nat := rInt.toNat
  have hb_cast : (b : Int) = rInt := Int.toNat_of_nonneg hr_nonneg
  have hb_lt : b < u := by omega
  have hq : x = (u : Int) * (x / (u : Int)) + rInt := by
    have := Int.mul_ediv_add_emod x (u : Int)
    omega
  have hab_mod_int : ((a * b : Nat) : Int) % (u : Int) = (1 : Int) % (u : Int) := by
    have hdiff : ((a * b : Nat) : Int) = 1 - (u : Int) * (y + (a : Int) * (x / (u : Int))) := by
      have hcast : ((a * b : Nat) : Int) = (a : Int) * rInt := by
        rw [Int.natCast_mul, hb_cast]
      rw [hcast]
      have hmul : (a : Int) * x = (a : Int) * ((u : Int) * (x / (u : Int))) + (a : Int) * rInt := by
        conv => lhs; rw [hq]
        rw [Int.mul_add]
      have hmul2 : (a : Int) * ((u : Int) * (x / (u : Int))) = (u : Int) * ((a : Int) * (x / (u : Int))) := by
        rw [← Int.mul_assoc, Int.mul_comm (a : Int) (u : Int), Int.mul_assoc]
      rw [Int.mul_add]
      omega
    rw [hdiff]
    have hsub :
        (1 - (u : Int) * (y + (a : Int) * (x / (u : Int)))) =
        1 + (-(y + (a : Int) * (x / (u : Int)))) * (u : Int) := by
      rw [Int.neg_mul, Int.mul_comm (u : Int)]
      omega
    rw [hsub, Int.add_mul_emod_self_right]
  have hab_mod : (a * b) % u = 1 := by
    have h1 : (((a * b) % u : Nat) : Int) = ((a * b : Nat) : Int) % (u : Int) :=
      Int.natCast_emod (a * b) u
    have h2 : (1 : Int) % (u : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  have hb_pos : 1 ≤ b := by
    by_cases h0 : b = 0
    · rw [h0] at hab_mod; simp at hab_mod
    · omega
  have hgb : Nat.gcd b u = 1 := by
    have hab_gcd : Nat.gcd (a * b) u = 1 := by
      rw [← gcd_mod_left, hab_mod]; simp
    exact gcd_eq_one_of_mul_right hab_gcd
  exact ⟨b, hb_pos, hb_lt, hab_mod, hgb⟩

/-! ### Self-Contained Stabilizer Bootstrap (for `g a = true` when `1 ≤ a ≤ 8`) -/

private theorem two_isStab_local {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1) : IsStab u g 2 := by
  have hg2 : Nat.gcd 2 u = 1 := gcd_two_of_odd hu_odd
  refine ⟨hg2, ?_⟩
  intro r hr
  let r' := r % u
  have hr'_pos : 1 ≤ r' := mod_pos_of_gcd_one (by omega) hr
  have hr'_lt : r' < u := Nat.mod_lt r (by omega)
  have hgr' : Nat.gcd r' u = 1 := by rw [gcd_mod_left]; exact hr
  have hmul := hvg.g_mul 2 r' (by omega) hr'_pos (by omega) (gcd_mul_eq_one hg2 hgr')
  have h2mod : 2 % u = 2 := Nat.mod_eq_of_lt (by omega)
  have hrmod : r' % u = r % u := Nat.mod_mod r u
  have h2rmod : (2 * r') % u = (2 * r) % u := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h2mod, hvg.g_two, hrmod, h2rmod] at hmul
  simpa using hmul

private theorem isStab_pow2_local {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1) (k : Nat) : IsStab u g (2 ^ k) := by
  have h2 := two_isStab_local hvg hu_ge hu_odd
  induction k with
  | zero => exact ⟨by simp, fun r _ => by simp⟩
  | succ k ih =>
    refine ⟨gcd_mul_eq_one ih.1 h2.1, ?_⟩
    intro r hr
    rw [Nat.pow_succ, Nat.mul_assoc, ih.2 (2 * r) (gcd_mul_eq_one h2.1 hr), h2.2 r hr]

private theorem coset_min_two_lt_half_local {u : Nat} (_hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1)
    {r : Nat} (hr1 : 1 ≤ r) (hru : r < u) :
    ∃ k, 2 * ((2 ^ k * r) % u) < u := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hlt : 2 * r < u
    · exact ⟨0, by rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hru]; exact hlt⟩
    · let r' := 2 * r - u
      have hr'_eq : (2 * r) % u = r' := by
        have h1 : 2 * r = r' + 1 * u := by omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have ⟨k', hk'⟩ := ih r' (by omega) (by omega) (by omega)
      refine ⟨k' + 1, ?_⟩
      have hstep : (2 ^ (k' + 1) * r) % u = (2 ^ k' * r') % u := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_mod (2 ^ k') (2 * r), hr'_eq,
            Nat.mul_mod (2 ^ k') r', Nat.mod_eq_of_lt (by omega : r' < u)]
      rw [hstep]
      exact hk'

private theorem g_true_of_le_eight_local {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1)
    {a : Nat} (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hga : Nat.gcd a u = 1) : g a = true := by
  have hmul_all : ∀ r, Nat.gcd r u = 1 → g ((a * r) % u) = (g (a % u) && g (r % u)) := by
    intro r hr
    let r' := r % u
    have hr'_pos : 1 ≤ r' := mod_pos_of_gcd_one (by omega) hr
    have hr'_lt : r' < u := Nat.mod_lt r (by omega)
    have hgr' : Nat.gcd r' u = 1 := by rw [gcd_mod_left]; exact hr
    have ⟨k, hk⟩ := coset_min_two_lt_half_local hu_ge hu_odd hr'_pos hr'_lt
    have hh := isStab_pow2_local hvg hu_ge hu_odd k
    let r0 := (2 ^ k * r') % u
    have hgr0 : Nat.gcd r0 u = 1 := by
      rw [gcd_mod_left]; exact gcd_mul_eq_one hh.1 hgr'
    have hr0_pos : 1 ≤ r0 := mod_pos_of_gcd_one (by omega) (gcd_mul_eq_one hh.1 hgr')
    have har0_le : a * r0 ≤ 4 * u := by
      have : a * r0 ≤ 8 * r0 := Nat.mul_le_mul_right r0 ha8
      omega
    have hgm := hvg.g_mul a r0 ha1 hr0_pos har0_le (gcd_mul_eq_one hga hgr0)
    have hr0_g : g (r0 % u) = g (r % u) := by
      rw [Nat.mod_mod]
      have := hh.2 r' hgr'
      rw [Nat.mod_mod] at this
      exact this
    have har0_g : g ((a * r0) % u) = g ((a * r) % u) := by
      have heq : (a * r0) % u = (2 ^ k * (a * r)) % u := by
        calc (a * ((2 ^ k * r') % u)) % u
            = (a * (2 ^ k * r')) % u := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (2 ^ k * (a * r')) % u := by rw [Nat.mul_left_comm]
          _ = (2 ^ k * (a * r)) % u := by
              rw [Nat.mul_mod (2 ^ k) (a * r'), Nat.mul_mod a r', Nat.mod_mod,
                  ← Nat.mul_mod a r, ← Nat.mul_mod (2 ^ k) (a * r)]
      rw [heq, hh.2 (a * r) (gcd_mul_eq_one hga hr)]
    rw [har0_g, hr0_g] at hgm
    exact hgm
  have ⟨b, _, _, hab, hgb⟩ := exists_mod_inv (by omega) hga
  have h1 := hmul_all b hgb
  rw [hab, hvg.g_one] at h1
  rw [← hvg.g_periodic a hga]
  cases hga_val : g (a % u)
  · rw [hga_val] at h1; simp at h1
  · rfl

private theorem pow2_mod_period {u k : Nat} (hk : 1 ≤ k) (hper : 2 ^ k % u = 1) (j : Nat) :
    2 ^ j % u = 2 ^ (j % k) % u := by
  have hdiv : k * (j / k) + j % k = j := Nat.div_add_mod j k
  have hpow : 2 ^ (k * (j / k)) % u = 1 := by
    induction (j / k) with
    | zero =>
      rw [Nat.mul_zero, Nat.pow_zero]
      have hu2 : 2 ≤ u := by
        by_cases hu1 : u ≤ 1
        · cases u with
          | zero =>
            rw [Nat.mod_zero] at hper
            have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
            omega
          | succ u' =>
            have : u' = 0 := by omega
            subst this; rw [Nat.mod_one] at hper; cases hper
        · omega
      exact Nat.mod_eq_of_lt (by omega)
    | succ t ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hper, Nat.one_mul]
      have hu2 : 2 ≤ u := by
        by_cases hu1 : u ≤ 1
        · cases u with
          | zero =>
            rw [Nat.mod_zero] at hper
            have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
            omega
          | succ u' =>
            have : u' = 0 := by omega
            subst this; rw [Nat.mod_one] at hper; cases hper
        · omega
      exact Nat.mod_eq_of_lt (by omega)
  conv => lhs; rw [← hdiv]
  rw [Nat.pow_add, Nat.mul_mod, hpow, Nat.one_mul, Nat.mod_mod]

private theorem pow2_cube_add_one (m : Nat) :
    (2 ^ m + 1) * (2 ^ (2 * m) - 2 ^ m + 1) = 2 ^ (3 * m) + 1 := by
  have hle : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2m : 2 ^ m * 2 ^ (2 * m) = 2 ^ (3 * m) := by
    rw [← Nat.pow_add, show m + 2 * m = 3 * m by omega]
  have hsq : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by
    rw [← Nat.pow_add, show m + m = 2 * m by omega]
  have hexp :
      (2 ^ m + 1) * (2 ^ (2 * m) - 2 ^ m + 1) =
      2 ^ m * (2 ^ (2 * m) - 2 ^ m) + 2 ^ m + (2 ^ (2 * m) - 2 ^ m) + 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  rw [hexp, Nat.mul_sub, h2m, hsq]
  have hge : 2 ^ (2 * m) ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem pow2_mod_3_of_odd {k : Nat} (hodd : k % 2 = 1) : 2 ^ k % 3 = 2 := by
  have hdiv := Nat.div_add_mod k 2
  rw [hodd] at hdiv
  have h2 : 2 ^ (2 * (k / 2)) % 3 = 1 := by
    induction (k / 2) with
    | zero => decide
    | succ t ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]
  rw [← hdiv, Nat.pow_add, Nat.mul_mod, h2]

private theorem pow2_mod_7_ne_one {k : Nat} (hndvd : k % 3 ≠ 0) : 2 ^ k % 7 ≠ 1 := by
  have hdiv := Nat.div_add_mod k 3
  have h3 : 2 ^ (3 * (k / 3)) % 7 = 1 := by
    induction (k / 3) with
    | zero => decide
    | succ t ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]
  rw [← hdiv, Nat.pow_add, Nat.mul_mod, h3, Nat.one_mul, Nat.mod_mod]
  have hrem : k % 3 = 1 ∨ k % 3 = 2 := by omega
  cases hrem with
  | inl h1 => rw [h1]; decide
  | inr h2 => rw [h2]; decide

/-! ## Section 2: Theorem 1.1 — Eliminating `C = ⟨2⟩` on All `u = 2^k - 1` (`k ≥ 3`) -/

private theorem mersenne_no_odd_in_pow2 {k r : Nat} (hk : 3 ≤ k)
    (hr3 : 3 ≤ r) (hru : r < 2 ^ k - 1) (hrodd : r % 2 = 1) :
    ¬ (∃ j, r % (2 ^ k - 1) = 2 ^ j % (2 ^ k - 1)) := by
  intro ⟨j, hj⟩
  let u := 2 ^ k - 1
  have hu7 : 7 ≤ u := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hper : 2 ^ k % u = 1 := by
    have : 2 ^ k = 1 + 1 * u := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [pow2_mod_period (by omega) hper j] at hj
  let m := j % k
  have hm_lt : m < k := Nat.mod_lt j (by omega)
  have h2m_lt : 2 ^ m < u := by
    have hle : 2 ^ m ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hhalf : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpos : 4 ≤ 2 ^ (k - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  rw [Nat.mod_eq_of_lt hru, Nat.mod_eq_of_lt h2m_lt] at hj
  cases hm_eq : m with
  | zero => rw [hm_eq] at hj; simp at hj; omega
  | succ m' =>
    rw [hm_eq] at hj
    have heven : 2 ^ (m' + 1) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_mod_left]
    omega

/-- Theorem 1.1: For every `k ≥ 3` and `u = 2^k - 1`, no `ValidGlobal u g` function
    can have `g r = true ↔ r ∈ ⟨2⟩ (mod u)`. -/
theorem mersenne_no_pow2_solution {k : Nat} {g : Nat → Bool} (hk : 3 ≤ k)
    (hvg : ValidGlobal (2 ^ k - 1) g) :
    ¬ (∀ r, g r = true ↔ ∃ j, r % (2 ^ k - 1) = 2 ^ j % (2 ^ k - 1)) := by
  intro hC
  let u := 2 ^ k - 1
  have h2k_ge : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hu_ge : 7 ≤ u := by omega
  have hu_odd : u % 2 = 1 := by
    have hev : 2 ^ k % 2 = 0 := by
      have : k = (k - 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_mod_left]
    omega
  by_cases hk_odd : k % 2 = 1
  · have h2k3 : 2 ^ k % 3 = 2 := pow2_mod_3_of_odd hk_odd
    have hu3 : u % 3 = 1 := by omega
    have hg3 : Nat.gcd 3 u = 1 := by
      rw [Nat.gcd_comm, ← gcd_mod_left, hu3]; decide
    have gt3 : g 3 = true := g_true_of_le_eight_local hvg (by omega) hu_odd (by omega) (by omega) hg3
    exact mersenne_no_odd_in_pow2 hk (by omega) (by omega) (by decide) ((hC 3).mp gt3)
  · have hk4 : 4 ≤ k := by omega
    have hu15 : 15 ≤ u := by
      have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk4
      omega
    by_cases hk3 : k % 3 ≠ 0
    · have h2k7 : 2 ^ k % 7 ≠ 1 := pow2_mod_7_ne_one hk3
      have hu7_ne : u % 7 ≠ 0 := by omega
      have hg7 : Nat.gcd 7 u = 1 := by
        rw [Nat.gcd_comm, ← gcd_mod_left]
        have hcases : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 3 ∨ u % 7 = 4 ∨ u % 7 = 5 ∨ u % 7 = 6 := by omega
        cases hcases with
        | inl h => rw [h]; decide
        | inr h => cases h with
          | inl h => rw [h]; decide
          | inr h => cases h with
            | inl h => rw [h]; decide
            | inr h => cases h with
              | inl h => rw [h]; decide
              | inr h => cases h with
                | inl h => rw [h]; decide
                | inr h => rw [h]; decide
      have gt7 : g 7 = true := g_true_of_le_eight_local hvg (by omega) hu_odd (by omega) (by omega) hg7
      exact mersenne_no_odd_in_pow2 hk (by omega) (by omega) (by decide) ((hC 7).mp gt7)
    · have hk3_eq : k % 3 = 0 := by omega
      let m := k / 3
      have hk_eq : k = 3 * m := by omega
      have hm2 : 2 ≤ m := by omega
      let A := 2 ^ m + 1
      let B := 2 ^ (2 * m) - 2 ^ m + 1
      have hAB : A * B = u + 2 := by
        have := pow2_cube_add_one m
        rw [← hk_eq] at this
        dsimp only [A, B, u]
        omega
      have hA_odd : A % 2 = 1 := by
        have : 2 ^ m % 2 = 0 := by
          have : m = (m - 1) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_mod_left]
        omega
      have h2m_ge : 4 ≤ 2 ^ m := by
        have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
        omega
      have hA_lt : A < u := by
        have hlt : 2 ^ m + 2 < 2 ^ (3 * m) := by
          have : 2 ^ (3 * m) = 2 ^ (2 * m) * 2 ^ m := by
            rw [← Nat.pow_add, show 2 * m + m = 3 * m by omega]
          have h22m : 16 ≤ 2 ^ (2 * m) := by
            have : 2 ^ 4 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have : 16 * 2 ^ m ≤ 2 ^ (2 * m) * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) h22m
          omega
        dsimp only [A, u]
        rw [hk_eq]
        omega
      have hB_pos : 1 ≤ B := by
        have : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hgAB : Nat.gcd (A * B) u = 1 := by
        rw [hAB, Nat.add_comm, show 2 + u = 2 + 1 * u by omega, gcd_add_mul_left]
        exact gcd_two_of_odd hu_odd
      have hmul := hvg.g_mul A B (by omega) hB_pos (by omega) hgAB
      have hAB_mod : (A * B) % u = 2 := by
        rw [hAB, Nat.add_comm, show 2 + u = 2 + 1 * u by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hAB_mod, hvg.g_two, Nat.mod_eq_of_lt hA_lt] at hmul
      have hAt : g A = true := by
        cases hga : g A
        · rw [hga] at hmul; simp at hmul
        · rfl
      exact mersenne_no_odd_in_pow2 hk (by omega) hA_lt hA_odd ((hC A).mp hAt)

/-! ## Section 3: Theorem 1.3 — Generalized Repunit Zero-Odd Gap & Composite `b + 1` -/

/-- Generalized binary repunit `u = (2^(a*b) - 1) / (2^a - 1)`. -/
def repunit (a b : Nat) : Nat :=
  (2 ^ (a * b) - 1) / (2 ^ a - 1)

private theorem repunit_dvd (a b : Nat) : (2 ^ a - 1) ∣ (2 ^ (a * b) - 1) := by
  induction b with
  | zero =>
    rw [Nat.mul_zero, Nat.pow_zero]
    exact ⟨0, by simp⟩
  | succ b ih =>
    have ⟨q, hq⟩ := ih
    refine ⟨2 ^ a * q + 1, ?_⟩
    have h1 : 1 ≤ 2 ^ (a * b) := Nat.pow_pos (by omega)
    have h2 : 1 ≤ 2 ^ a := Nat.pow_pos (by omega)
    have hstep : 2 ^ (a * (b + 1)) - 1 = 2 ^ a * (2 ^ (a * b) - 1) + (2 ^ a - 1) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (a * b)), Nat.mul_sub, Nat.mul_one]
      have : 2 ^ a ≤ 2 ^ a * 2 ^ (a * b) := Nat.le_mul_of_pos_right (2 ^ a) h1
      omega
    rw [hstep, hq, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

theorem repunit_mul (a b : Nat) (ha : 1 ≤ a) :
    repunit a b * (2 ^ a - 1) = 2 ^ (a * b) - 1 := by
  have hdvd := repunit_dvd a b
  have hpos : 0 < 2 ^ a - 1 := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  rw [repunit, Nat.div_mul_cancel hdvd]

theorem repunit_ge_three {a b : Nat} (ha : 1 ≤ a) (hb : 2 ≤ b) : 3 ≤ repunit a b := by
  have hmul := repunit_mul a b ha
  have h2a_ge : 2 ≤ 2 ^ a := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  have hab_ge : 2 ^ (2 * a) ≤ 2 ^ (a * b) :=
    Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm a b]; exact Nat.mul_le_mul_right a hb)
  have hsq : (2 ^ a + 1) * (2 ^ a - 1) = 2 ^ (2 * a) - 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one, ← Nat.pow_add,
        show a + a = 2 * a by omega]
    have : 2 ^ a ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h3 : 3 * (2 ^ a - 1) ≤ repunit a b * (2 ^ a - 1) := by
    have : 3 * (2 ^ a - 1) ≤ (2 ^ a + 1) * (2 ^ a - 1) :=
      Nat.mul_le_mul_right (2 ^ a - 1) (by omega)
    omega
  by_cases hlt : repunit a b < 3
  · have : repunit a b * (2 ^ a - 1) ≤ 2 * (2 ^ a - 1) :=
      Nat.mul_le_mul_right (2 ^ a - 1) (by omega)
    omega
  · omega

theorem repunit_odd {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : repunit a b % 2 = 1 := by
  have hmul := repunit_mul a b ha
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
  have hev : 2 ^ (a * b) % 2 = 0 := by
    have : a * b = (a * b - 1) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_mod_left]
  have hodd_rhs : (2 ^ (a * b) - 1) % 2 = 1 := by
    have : 1 ≤ 2 ^ (a * b) := Nat.pow_pos (by omega)
    omega
  rw [← hmul, Nat.mul_mod] at hodd_rhs
  by_cases h0 : repunit a b % 2 = 0
  · rw [h0] at hodd_rhs; simp at hodd_rhs
  · omega

/-- Theorem 1.3 (Part 1): For `u = (2^(a*b) - 1) / (2^a - 1)` (`a ≥ 1, b ≥ 2`),
    `⟨2⟩ ∩ [3, u / 2]` contains no odd integer. -/
theorem repunit_zero_odd_gap {a b r : Nat} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hr3 : 3 ≤ r) (hrhalf : 2 * r ≤ repunit a b) (hrodd : r % 2 = 1) :
    ¬ (∃ j, r % repunit a b = 2 ^ j % repunit a b) := by
  intro ⟨j, hj⟩
  let u := repunit a b
  have hu3 : 3 ≤ u := repunit_ge_three ha hb
  have hmul := repunit_mul a b ha
  have h2a_pos : 1 ≤ 2 ^ a - 1 := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  have hper : 2 ^ (a * b) % u = 1 := by
    have h1 : 1 ≤ 2 ^ (a * b) := Nat.pow_pos (by omega)
    have heq : 2 ^ (a * b) = 1 + (2 ^ a - 1) * u := by
      dsimp only [u]; rw [Nat.mul_comm (2 ^ a - 1), hmul]; omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hab_pos : 1 ≤ a * b := Nat.mul_pos ha (by omega)
  rw [pow2_mod_period hab_pos hper j] at hj
  let m := j % (a * b)
  have hm_lt : m < a * b := Nat.mod_lt j (by omega)
  have hr_lt_u : r < u := by omega
  rw [Nat.mod_eq_of_lt hr_lt_u] at hj
  by_cases hm_small : m ≤ (b - 1) * a
  · have h2m_lt_u : 2 ^ m < u := by
      have h1 : 2 ^ m ≤ 2 ^ ((b - 1) * a) := Nat.pow_le_pow_right (by omega) hm_small
      have h2 : 2 ^ ((b - 1) * a) * (2 ^ a - 1) < 2 ^ (a * b) - 1 := by
        rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add]
        have hexp : (b - 1) * a + a = a * b := by
          have : (b - 1) * a + a = b * a := by
            calc (b - 1) * a + a = (b - 1) * a + 1 * a := by rw [Nat.one_mul]
              _ = (b - 1 + 1) * a := by rw [Nat.add_mul]
              _ = b * a := by rw [show b - 1 + 1 = b by omega]
          rw [this, Nat.mul_comm]
        rw [hexp]
        have hle_exp : 2 ^ ((b - 1) * a) ≤ 2 ^ (a * b) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ≤ 2 ^ ((b - 1) * a) := by
          have : 1 ≤ (b - 1) * a := Nat.mul_pos (by omega) ha
          have : 2 ^ 1 ≤ 2 ^ ((b - 1) * a) := Nat.pow_le_pow_right (by omega) this
          omega
        omega
      have h3 : 2 ^ m * (2 ^ a - 1) < u * (2 ^ a - 1) := by
        have := Nat.mul_le_mul_right (2 ^ a - 1) h1
        dsimp only [u]; rw [hmul]
        omega
      by_cases hge : u ≤ 2 ^ m
      · have := Nat.mul_le_mul_right (2 ^ a - 1) hge
        omega
      · omega
    rw [Nat.mod_eq_of_lt h2m_lt_u] at hj
    cases hm_eq : m with
    | zero => rw [hm_eq] at hj; simp at hj; omega
    | succ m' =>
      rw [hm_eq] at hj
      have : 2 ^ (m' + 1) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_mod_left]
      omega
  · -- Case `(b - 1) * a < m < a * b`: set `t = m - (b - 1) * a` (`1 ≤ t < a`).
    let t := m - (b - 1) * a
    have ht1 : 1 ≤ t := by omega
    have hta : t < a := by
      have : (b - 1) * a + a = a * b := by
        calc (b - 1) * a + a = (b - 1) * a + 1 * a := by rw [Nat.one_mul]
          _ = (b - 1 + 1) * a := by rw [Nat.add_mul]
          _ = b * a := by rw [show b - 1 + 1 = b by omega]
          _ = a * b := Nat.mul_comm b a
      omega
    have hm_eq : m = (b - 1) * a + t := by omega
    -- Show `2 ^ m < 2 ^ t * u` and `2 * (2 ^ t * u - 2 ^ m) < u`
    have hdiff_mul :
        (2 ^ t * u - 2 ^ m) * (2 ^ a - 1) = 2 ^ t * (2 ^ ((b - 1) * a) - 1) := by
      have hlt_mul : 2 ^ m * (2 ^ a - 1) ≤ 2 ^ t * u * (2 ^ a - 1) := by
        rw [Nat.mul_assoc, hmul, hm_eq, Nat.pow_add, Nat.mul_comm (2 ^ ((b - 1) * a)),
            Nat.mul_assoc]
        apply Nat.mul_le_mul_left (2 ^ t)
        rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add]
        have hexp : (b - 1) * a + a = a * b := by
          calc (b - 1) * a + a = (b - 1) * a + 1 * a := by rw [Nat.one_mul]
            _ = (b - 1 + 1) * a := by rw [Nat.add_mul]
            _ = b * a := by rw [show b - 1 + 1 = b by omega]
            _ = a * b := Nat.mul_comm b a
        rw [hexp]
        have : 1 ≤ 2 ^ ((b - 1) * a) := Nat.pow_pos (by omega)
        omega
      rw [Nat.sub_mul, Nat.mul_assoc, hmul, hm_eq, Nat.pow_add,
          Nat.mul_comm (2 ^ ((b - 1) * a)), Nat.mul_assoc, ← Nat.mul_sub]
      congr 1
      rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add]
      have hexp : (b - 1) * a + a = a * b := by
        calc (b - 1) * a + a = (b - 1) * a + 1 * a := by rw [Nat.one_mul]
          _ = (b - 1 + 1) * a := by rw [Nat.add_mul]
          _ = b * a := by rw [show b - 1 + 1 = b by omega]
          _ = a * b := Nat.mul_comm b a
      rw [hexp]
      have hpos1 : 1 ≤ 2 ^ ((b - 1) * a) := Nat.pow_pos (by omega)
      have hpos2 : 2 ^ ((b - 1) * a) ≤ 2 ^ (a * b) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2m_lt_tu : 2 ^ m < 2 ^ t * u := by
      have hpos : 0 < 2 ^ t * (2 ^ ((b - 1) * a) - 1) := by
        have h1 : 0 < 2 ^ t := Nat.pow_pos (by omega)
        have h2 : 2 ≤ 2 ^ ((b - 1) * a) := by
          have : 1 ≤ (b - 1) * a := Nat.mul_pos (by omega) ha
          have : 2 ^ 1 ≤ 2 ^ ((b - 1) * a) := Nat.pow_le_pow_right (by omega) this
          omega
        exact Nat.mul_pos h1 (by omega)
      by_cases hge : 2 ^ t * u ≤ 2 ^ m
      · have : 2 ^ t * u - 2 ^ m = 0 := by omega
        rw [this, Nat.zero_mul] at hdiff_mul
        omega
      · omega
    have h2diff_lt : 2 * (2 ^ t * u - 2 ^ m) < u := by
      have h1 : 2 * (2 ^ t * u - 2 ^ m) * (2 ^ a - 1) < u * (2 ^ a - 1) := by
        rw [Nat.mul_assoc, hdiff_mul, ← Nat.mul_assoc, hmul]
        have h2t1 : 2 * 2 ^ t ≤ 2 ^ a := by
          rw [Nat.mul_comm, ← Nat.pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hle1 : 2 * 2 ^ t * (2 ^ ((b - 1) * a) - 1) ≤ 2 ^ a * (2 ^ ((b - 1) * a) - 1) :=
          Nat.mul_le_mul_right _ h2t1
        have hcalc : 2 ^ a * (2 ^ ((b - 1) * a) - 1) = 2 ^ (a * b) - 2 ^ a := by
          rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add]
          have hexp : a + (b - 1) * a = a * b := by
            calc a + (b - 1) * a = 1 * a + (b - 1) * a := by rw [Nat.one_mul]
              _ = (1 + (b - 1)) * a := by rw [Nat.add_mul]
              _ = b * a := by rw [show 1 + (b - 1) = b by omega]
              _ = a * b := Nat.mul_comm b a
          rw [hexp]
        have h2a_ge : 2 ≤ 2 ^ a := by
          have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
          omega
        have hab_ge : 2 ^ a ≤ 2 ^ (a * b) :=
          Nat.pow_le_pow_right (by omega) (by exact Nat.le_mul_of_pos_right a (by omega))
        omega
      by_cases hge : u ≤ 2 * (2 ^ t * u - 2 ^ m)
      · have := Nat.mul_le_mul_right (2 ^ a - 1) hge
        omega
      · omega
    have hmod_m : 2 ^ m % u = u - (2 ^ t * u - 2 ^ m) := by
      have h2t_pos : 1 ≤ 2 ^ t := Nat.pow_pos (by omega)
      have heq : 2 ^ m = (u - (2 ^ t * u - 2 ^ m)) + (2 ^ t - 1) * u := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : u ≤ 2 ^ t * u := Nat.le_mul_of_pos_left u h2t_pos
        omega
      conv => lhs; rw [heq]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_m] at hj
    omega

/-- Theorem 1.3 (Part 2): For any `a ≥ 1` and composite `b + 1 = q * s` (`q ≥ 2, s ≥ 2`),
    no `ValidGlobal (repunit a b) g` function can satisfy `C = ⟨2⟩`. -/
theorem repunit_composite_b_succ_no_pow2_solution {a q s : Nat} {g : Nat → Bool}
    (ha : 1 ≤ a) (hq : 2 ≤ q) (hs : 2 ≤ s)
    (hvg : ValidGlobal (repunit a (q * s - 1)) g) :
    ¬ (∀ r, g r = true ↔ ∃ j, r % repunit a (q * s - 1) = 2 ^ j % repunit a (q * s - 1)) := by
  intro hC
  let b := q * s - 1
  have hb : 3 ≤ b := by
    have : 2 * 2 ≤ q * s := Nat.mul_le_mul hq hs
    omega
  let u := repunit a b
  have hu3 : 3 ≤ u := repunit_ge_three ha (by omega)
  have hu_odd : u % 2 = 1 := repunit_odd ha (by omega)
  let D := repunit a q
  let Q := 2 ^ ((q - 1) * a) * repunit (q * a) (s - 1) + 1
  have h2a_pos : 1 ≤ 2 ^ a - 1 := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  have hD_mul : D * (2 ^ a - 1) = 2 ^ (a * q) - 1 := repunit_mul a q ha
  have hu_mul : u * (2 ^ a - 1) = 2 ^ (a * b) - 1 := repunit_mul a b ha
  have hqa_pos : 1 ≤ q * a := Nat.mul_pos (by omega) ha
  have hR_mul : repunit (q * a) (s - 1) * (2 ^ (q * a) - 1) = 2 ^ (q * a * (s - 1)) - 1 :=
    repunit_mul (q * a) (s - 1) hqa_pos
  -- Prove the key algebraic identity `D * Q = u + 2 ^ ((q - 1) * a)`
  have hDQ : D * Q = u + 2 ^ ((q - 1) * a) := by
    have hmul_eq : (D * Q) * (2 ^ a - 1) = (u + 2 ^ ((q - 1) * a)) * (2 ^ a - 1) := by
      have hLHS : (D * Q) * (2 ^ a - 1) = Q * (2 ^ (q * a) - 1) := by
        rw [Nat.mul_comm D Q, Nat.mul_assoc, hD_mul, Nat.mul_comm a q]
      rw [hLHS]
      have hQ_exp :
          Q * (2 ^ (q * a) - 1) =
          2 ^ ((q - 1) * a) * (2 ^ (q * a * (s - 1)) - 1) + (2 ^ (q * a) - 1) := by
        dsimp only [Q]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, hR_mul]
      rw [hQ_exp, Nat.add_mul, hu_mul]
      have hexp1 : (q - 1) * a + q * a * (s - 1) = a * b := by
        have h1 : (q - 1) * a + q * a * (s - 1) = a * (q - 1) + a * (q * (s - 1)) := by
          rw [Nat.mul_comm (q - 1) a, Nat.mul_comm q a, Nat.mul_assoc]
        rw [h1, ← Nat.mul_add]
        congr 1
        rw [Nat.mul_sub, Nat.mul_one]
        have : q ≤ q * s := Nat.le_mul_of_pos_right q (by omega)
        omega
      have hexp2 : (q - 1) * a + a = q * a := by
        calc (q - 1) * a + a = (q - 1) * a + 1 * a := by rw [Nat.one_mul]
          _ = (q - 1 + 1) * a := by rw [Nat.add_mul]
          _ = q * a := by rw [show q - 1 + 1 = q by omega]
      have hrhs : 2 ^ ((q - 1) * a) * (2 ^ a - 1) = 2 ^ (q * a) - 2 ^ ((q - 1) * a) := by
        rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, hexp2]
      rw [hrhs, Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, hexp1]
      have hle1 : 2 ^ ((q - 1) * a) ≤ 2 ^ (a * b) := by
        apply Nat.pow_le_pow_right (by omega)
        have : q - 1 ≤ b := by
          have : q * 2 ≤ q * s := Nat.mul_le_mul_left q hs
          omega
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left a this
      have hle2 : 2 ^ ((q - 1) * a) ≤ 2 ^ (q * a) :=
        Nat.pow_le_pow_right (by omega) (by exact Nat.mul_le_mul_right a (by omega))
      have hpos1 : 1 ≤ 2 ^ (q * a) := Nat.pow_pos (by omega)
      have hpos2 : 1 ≤ 2 ^ (a * b) := Nat.pow_pos (by omega)
      omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 ^ a - 1) hmul_eq
  -- Check bounds: `D ≥ 3`, `D` odd, `2 * D ≤ u`, `D * Q ≤ 4 * u`
  have hD3 : 3 ≤ D := repunit_ge_three ha hq
  have hD_odd : D % 2 = 1 := repunit_odd ha (by omega)
  have h2D_le : 2 * D ≤ u := by
    have hmul_le : 2 * D * (2 ^ a - 1) ≤ u * (2 ^ a - 1) := by
      rw [Nat.mul_assoc, hD_mul, hu_mul]
      have h1 : a * q + 1 ≤ a * b := by
        have hqs : q + 2 ≤ q * s := by
          have : q * 2 ≤ q * s := Nat.mul_le_mul_left q hs
          omega
        have : a * (q + 1) ≤ a * b := Nat.mul_le_mul_left a (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      have h2 : 2 * 2 ^ (a * q) ≤ 2 ^ (a * b) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by omega) h1
      have h3 : 1 ≤ 2 ^ (a * q) := Nat.pow_pos (by omega)
      omega
    by_cases hgt : u < 2 * D
    · have : u * (2 ^ a - 1) < 2 * D * (2 ^ a - 1) :=
        Nat.mul_lt_mul_of_pos_right hgt (by omega)
      omega
    · omega
  have hpow_lt_u : 2 ^ ((q - 1) * a) < u := by
    have hlt_mul : 2 ^ ((q - 1) * a) * (2 ^ a - 1) < u * (2 ^ a - 1) := by
      rw [hu_mul, Nat.mul_sub, Nat.mul_one, ← Nat.pow_add]
      have hexp : (q - 1) * a + a = q * a := by
        calc (q - 1) * a + a = (q - 1) * a + 1 * a := by rw [Nat.one_mul]
          _ = (q - 1 + 1) * a := by rw [Nat.add_mul]
          _ = q * a := by rw [show q - 1 + 1 = q by omega]
      rw [hexp]
      have hle_ab : q * a ≤ a * b := by
        rw [Nat.mul_comm q a]
        apply Nat.mul_le_mul_left a
        have : q * 2 ≤ q * s := Nat.mul_le_mul_left q hs
        omega
      have hpow_le : 2 ^ (q * a) ≤ 2 ^ (a * b) := Nat.pow_le_pow_right (by omega) hle_ab
      have hle_qa : 2 ^ ((q - 1) * a) ≤ 2 ^ (q * a) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2_ge : 2 ≤ 2 ^ ((q - 1) * a) := by
        have : 1 ≤ (q - 1) * a := Nat.mul_pos (by omega) ha
        have : 2 ^ 1 ≤ 2 ^ ((q - 1) * a) := Nat.pow_le_pow_right (by omega) this
        omega
      omega
    by_cases hge : u ≤ 2 ^ ((q - 1) * a)
    · have := Nat.mul_le_mul_right (2 ^ a - 1) hge
      omega
    · omega
  have hDQ_le : D * Q ≤ 4 * u := by omega
  have hgDQ : Nat.gcd (D * Q) u = 1 := by
    rw [hDQ, Nat.add_comm, show 2 ^ ((q - 1) * a) + u = 2 ^ ((q - 1) * a) + 1 * u by omega,
        gcd_add_mul_left]
    exact gcd_pow_eq_one ((q - 1) * a) (gcd_two_of_odd hu_odd)
  have hmul := hvg.g_mul D Q (by omega) (by omega) hDQ_le hgDQ
  have hDQ_mod : (D * Q) % u = 2 ^ ((q - 1) * a) % u := by
    rw [hDQ, Nat.add_comm, show 2 ^ ((q - 1) * a) + u = 2 ^ ((q - 1) * a) + 1 * u by omega,
        Nat.add_mul_mod_self_right]
  have hpow_true : g (2 ^ ((q - 1) * a) % u) = true := by
    have hst := isStab_pow2_local hvg hu3 hu_odd ((q - 1) * a)
    have h1 := hst.2 1 (by simp)
    rw [Nat.mul_one, hvg.g_periodic 1 (by simp), hvg.g_one] at h1
    exact h1
  rw [hDQ_mod, hpow_true, Nat.mod_eq_of_lt (by omega : D < u)] at hmul
  have hDt : g D = true := by
    cases hgD : g D
    · rw [hgD] at hmul; simp at hmul
    · rfl
  exact repunit_zero_odd_gap ha (by omega) hD3 h2D_le hD_odd ((hC D).mp hDt)

/-! ## Section 4: Theorem 2.1 — Exact `u / d` Odd-Element Vacuum Theorem & `d = 3` Corollary -/

private theorem pow2_le_pow2_log2 : ∀ d m, 1 ≤ d → 2 ^ m ≤ d → 2 ^ m ≤ 2 ^ Nat.log2 d :=
  fun _ _ hd1 hle => Nat.pow_le_pow_right (by omega) ((Nat.le_log2 (by omega)).mpr hle)

/-- Theorem 2.1: For any odd `d ≥ 1`, `u ≥ 3`, `k ≥ 1` with `d * u = 2^k - 1`,
    every odd element `r ∈ ⟨2⟩ ∩ [3, u - 1]` satisfies `2 ^ (Nat.log2 d) * r > u`. -/
theorem odd_vacuum_div_d {d u k r : Nat} (hd1 : 1 ≤ d) (hu3 : 3 ≤ u) (hk1 : 1 ≤ k)
    (hdu : d * u = 2 ^ k - 1)
    (hr3 : 3 ≤ r) (hru : r < u) (hrodd : r % 2 = 1)
    (hin : ∃ j, r % u = 2 ^ j % u) :
    u < 2 ^ Nat.log2 d * r := by
  have ⟨j, hj⟩ := hin
  have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
  have h2k_eq : 2 ^ k = 1 + d * u := by omega
  have hper : 2 ^ k % u = 1 := by
    rw [h2k_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [pow2_mod_period hk1 hper j, Nat.mod_eq_of_lt hru] at hj
  let m := j % k
  have hm_lt : m < k := Nat.mod_lt j (by omega)
  have h2m_ge_u : u ≤ 2 ^ m := by
    by_cases hlt : 2 ^ m < u
    · rw [Nat.mod_eq_of_lt hlt] at hj
      cases hm_eq : m with
      | zero => rw [hm_eq] at hj; simp at hj; omega
      | succ m' =>
        rw [hm_eq] at hj
        have : 2 ^ (m' + 1) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_mod_left]
        omega
    · omega
  have hu_odd : u % 2 = 1 := by
    have h2k_ev : 2 ^ k % 2 = 0 := by
      have : k = (k - 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_mod_left]
    have hodd : (d * u) % 2 = 1 := by omega
    rw [Nat.mul_mod] at hodd
    by_cases h0 : u % 2 = 0
    · rw [h0] at hodd; simp at hodd
    · omega
  have h2m_gt_u : u + 1 ≤ 2 ^ m := by
    by_cases heq : 2 ^ m = u
    · cases hm_eq : m with
      | zero => rw [hm_eq] at heq; simp at heq; omega
      | succ m' =>
        rw [hm_eq] at heq
        have : 2 ^ (m' + 1) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_mod_left]
        omega
    · omega
  have hpow_le_d : 2 ^ (k - m) ≤ d := by
    have hprod : 2 ^ m * 2 ^ (k - m) = 1 + d * u := by
      rw [← Nat.pow_add, show m + (k - m) = k by omega, h2k_eq]
    by_cases hgt : d + 1 ≤ 2 ^ (k - m)
    · have h1 : (u + 1) * (d + 1) ≤ 2 ^ m * 2 ^ (k - m) :=
        Nat.mul_le_mul h2m_gt_u hgt
      have h2 : (u + 1) * (d + 1) = d * u + u + d + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm u d]
        omega
      omega
    · omega
  have hmod_one : (2 ^ (k - m) * r) % u = 1 := by
    calc (2 ^ (k - m) * r) % u
        = (2 ^ (k - m) * (2 ^ m % u)) % u := by rw [hj]
      _ = (2 ^ (k - m) * 2 ^ m) % u := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = 2 ^ k % u := by rw [← Nat.pow_add, show k - m + m = k by omega]
      _ = 1 := hper
  have hprod_ge3 : 3 ≤ 2 ^ (k - m) * r := by
    have hpos : 1 ≤ 2 ^ (k - m) := Nat.pow_pos (by omega)
    have : 1 * r ≤ 2 ^ (k - m) * r := Nat.mul_le_mul_right r hpos
    omega
  have hprod_gt_u : u < 2 ^ (k - m) * r := by
    by_cases hle : 2 ^ (k - m) * r ≤ u
    · by_cases heq : 2 ^ (k - m) * r = u
      · rw [heq, Nat.mod_self] at hmod_one; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod_one; omega
    · omega
  have hlog : 2 ^ (k - m) ≤ 2 ^ Nat.log2 d := pow2_le_pow2_log2 d (k - m) hd1 hpow_le_d
  have hle_r : 2 ^ (k - m) * r ≤ 2 ^ Nat.log2 d * r := Nat.mul_le_mul_right r hlog
  omega

/-- Theorem 2.1 Corollary (`d = 3`, even `k ≥ 6`):
    For even `k ≥ 6` and `u = (2^k - 1) / 3`, no `ValidGlobal u g` function can satisfy `C = ⟨2⟩`. -/
theorem d_eq_three_no_pow2_solution {k : Nat} {g : Nat → Bool}
    (hk6 : 6 ≤ k) (hkeven : k % 2 = 0)
    (hvg : ValidGlobal ((2 ^ k - 1) / 3) g) :
    ¬ (∀ r, g r = true ↔ ∃ j, r % ((2 ^ k - 1) / 3) = 2 ^ j % ((2 ^ k - 1) / 3)) := by
  intro hC
  let u := (2 ^ k - 1) / 3
  have h3u : 3 * u = 2 ^ k - 1 := by
    have hdiv3 : 3 ∣ 2 ^ k - 1 := by
      have h2k : 2 ^ k % 3 = 1 := by
        have hdiv := Nat.div_add_mod k 2
        rw [hkeven, Nat.add_zero] at hdiv
        rw [← hdiv]
        induction (k / 2) with
        | zero => decide
        | succ t ih =>
          rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]
      apply Nat.dvd_of_mod_eq_zero
      have : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
      omega
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv3]
  have hu21 : 21 ≤ u := by
    have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk6
    omega
  have hu_odd : u % 2 = 1 := by
    have hev : 2 ^ k % 2 = 0 := by
      have : k = (k - 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_mod_left]
    omega
  have hlog3 : 2 ^ Nat.log2 3 = 2 := by decide
  by_cases hk3 : k % 3 ≠ 0
  · have h2k7 : 2 ^ k % 7 ≠ 1 := pow2_mod_7_ne_one hk3
    have hu7_ne : u % 7 ≠ 0 := by omega
    have hg7 : Nat.gcd 7 u = 1 := by
      rw [Nat.gcd_comm, ← gcd_mod_left]
      have hcases : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 3 ∨ u % 7 = 4 ∨ u % 7 = 5 ∨ u % 7 = 6 := by omega
      cases hcases with
      | inl h => rw [h]; decide
      | inr h => cases h with
        | inl h => rw [h]; decide
        | inr h => cases h with
          | inl h => rw [h]; decide
          | inr h => cases h with
            | inl h => rw [h]; decide
            | inr h => cases h with
              | inl h => rw [h]; decide
              | inr h => rw [h]; decide
    have gt7 : g 7 = true := g_true_of_le_eight_local hvg (by omega) hu_odd (by omega) (by omega) hg7
    have hvac := odd_vacuum_div_d (by omega : 1 ≤ 3) (by omega) (by omega) h3u
      (by omega : 3 ≤ 7) (by omega : 7 < u) (by decide) ((hC 7).mp gt7)
    rw [hlog3] at hvac
    omega
  · let m := k / 3
    have hk_eq : k = 3 * m := by omega
    have hm2 : 2 ≤ m := by omega
    let A := 2 ^ m + 1
    let B := 2 ^ (2 * m) - 2 ^ m + 1
    have hAB : A * B = 3 * u + 2 := by
      have := pow2_cube_add_one m
      rw [← hk_eq] at this
      have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
      dsimp only [A, B]
      omega
    have hA_odd : A % 2 = 1 := by
      have : 2 ^ m % 2 = 0 := by
        have : m = (m - 1) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_mod_left]
      omega
    have h2m_ge : 4 ≤ 2 ^ m := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
      omega
    have h2A_le : 2 * A ≤ u := by
      have h22m : 16 ≤ 2 ^ (2 * m) := by
        have : 2 ^ 4 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h3m : 2 ^ (3 * m) = 2 ^ (2 * m) * 2 ^ m := by
        rw [← Nat.pow_add, show 2 * m + m = 3 * m by omega]
      have hmul16 : 16 * 2 ^ m ≤ 2 ^ (2 * m) * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) h22m
      rw [← hk_eq] at h3m
      omega
    have hB_pos : 1 ≤ B := by
      have : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hgAB : Nat.gcd (A * B) u = 1 := by
      rw [hAB, Nat.add_comm, gcd_add_mul_left]
      exact gcd_two_of_odd hu_odd
    have hmul := hvg.g_mul A B (by omega) hB_pos (by omega) hgAB
    have hAB_mod : (A * B) % u = 2 := by
      rw [hAB, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hAB_mod, hvg.g_two, Nat.mod_eq_of_lt (by omega : A < u)] at hmul
    have hAt : g A = true := by
      cases hga : g A
      · rw [hga] at hmul; simp at hmul
      · rfl
    have hvac := odd_vacuum_div_d (by omega : 1 ≤ 3) (by omega) (by omega) h3u
      (by omega : 3 ≤ A) (by omega : A < u) hA_odd ((hC A).mp hAt)
    rw [hlog3] at hvac
    omega

/-! ## Section 5: Theorem A2 Combinatorial Lemma 1 — Four-Shift LCM Bound -/

private theorem lcm_mul_gcd_eq (a b : Nat) : Nat.lcm a b * Nat.gcd a b = a * b := by
  dsimp only [Nat.lcm]
  have hdvd : Nat.gcd a b ∣ a * b := dvd_mul_right_of_dvd b (Nat.gcd_dvd_left a b)
  exact Nat.div_mul_cancel hdvd

private theorem lcm_dvd_mul (a b : Nat) : Nat.lcm a b ∣ a * b :=
  ⟨Nat.gcd a b, (lcm_mul_gcd_eq a b).symm⟩

private theorem gcd_dvd_mul_of_coprime_shift {u r s i j : Nat}
    (hsi : s ∣ r + i * u) (hsj : s ∣ r + j * u) (hij : i ≤ j) (hsu : Nat.gcd s u = 1) :
    s ∣ j - i := by
  have hdiff : s ∣ (j - i) * u := by
    have heq : (r + i * u) + (j - i) * u = r + j * u := by
      rw [Nat.sub_mul]
      have : i * u ≤ j * u := Nat.mul_le_mul_right u hij
      omega
    rw [← heq] at hsj
    exact dvd_right_of_dvd_add hsi hsj
  rw [Nat.mul_comm] at hdiff
  exact dvd_of_gcd_one_dvd_mul (by rw [Nat.gcd_comm]; exact hsu) hdiff

private theorem gcd_mul_dvd_mul_gcd (a b c : Nat) :
    Nat.gcd (a * b) c ∣ Nat.gcd a c * Nat.gcd b c := by
  let d := Nat.gcd (a * b) c
  have hd_ab : d ∣ a * b := Nat.gcd_dvd_left _ _
  have hd_c : d ∣ c := Nat.gcd_dvd_right _ _
  -- Direct factor proof:
  -- Direct factor proof using `g1 = gcd(a, c)`:
  -- `d ∣ gcd(a, d) * gcd(b, d)` and `gcd(a, d) ∣ gcd(a, c)`, `gcd(b, d) ∣ gcd(b, c)`
  let da := Nat.gcd a d
  have hda_pos : 0 < da ∨ d = 0 := by
    by_cases h0 : d = 0
    · exact Or.inr h0
    · left
      have : da ∣ d := Nat.gcd_dvd_right a d
      by_cases hda0 : da = 0
      · rw [hda0] at this; have ⟨k, hk⟩ := this; simp at hk; omega
      · omega
  cases hda_pos with
  | inr hd0 =>
    have hc0 : c = 0 := by have ⟨k, hk⟩ := hd_c; rw [hd0, Nat.zero_mul] at hk; exact hk
    have hab0 : a * b = 0 := by have ⟨k, hk⟩ := hd_ab; rw [hd0, Nat.zero_mul] at hk; exact hk
    change d ∣ Nat.gcd a c * Nat.gcd b c
    rw [hd0, hc0, Nat.gcd_zero_right, Nat.gcd_zero_right, hab0]
    exact ⟨0, rfl⟩
  | inl hda_pos =>
    have ⟨q, hq⟩ : da ∣ d := Nat.gcd_dvd_right a d
    have ⟨a', ha'⟩ : da ∣ a := Nat.gcd_dvd_left a d
    have hcop : Nat.gcd a' q = 1 := by
      have h1 : da * Nat.gcd a' q = da * 1 := by
        rw [← Nat.gcd_mul_left, ← ha', ← hq, Nat.mul_one]
      exact Nat.eq_of_mul_eq_mul_left hda_pos h1
    have hq_dvd_a'b : q ∣ a' * b := by
      have ⟨t, ht⟩ := hd_ab
      refine ⟨t, ?_⟩
      have : da * (a' * b) = da * (q * t) := by
        calc da * (a' * b) = (da * a') * b := by rw [Nat.mul_assoc]
          _ = a * b := by rw [← ha']
          _ = d * t := ht
          _ = (da * q) * t := by rw [hq]
          _ = da * (q * t) := by rw [Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left hda_pos this
    have hq_dvd_b : q ∣ b := dvd_of_gcd_one_dvd_mul hcop hq_dvd_a'b
    have hq_dvd_c : q ∣ c := Nat.dvd_trans ⟨da, by rw [Nat.mul_comm, hq]⟩ hd_c
    have hda_dvd_ac : da ∣ Nat.gcd a c :=
      Nat.dvd_gcd (Nat.gcd_dvd_left a d) (Nat.dvd_trans (Nat.gcd_dvd_right a d) hd_c)
    have hq_dvd_bc : q ∣ Nat.gcd b c := Nat.dvd_gcd hq_dvd_b hq_dvd_c
    have ⟨x, hx⟩ := hda_dvd_ac
    have ⟨y, hy⟩ := hq_dvd_bc
    refine ⟨x * y, ?_⟩
    change Nat.gcd a c * Nat.gcd b c = d * (x * y)
    rw [hx, hy, hq]
    dsimp only [da]
    ac_rfl

/-- Theorem A2 Combinatorial Lemma 1:
    If `u` is odd, `Nat.gcd s_k u = 1`, and `s_k ∣ r + k * u` for `k = 0, 1, 2, 3`, then
    `6 * lcm(s0, s1, s2, s3) ≥ s0 * s1 * s2 * s3`. -/
theorem lcm_four_shift_ge {u r s0 s1 s2 s3 : Nat}
    (hu_odd : u % 2 = 1)
    (hg0 : Nat.gcd s0 u = 1) (hg1 : Nat.gcd s1 u = 1)
    (hg2 : Nat.gcd s2 u = 1) (_hg3 : Nat.gcd s3 u = 1)
    (h0 : s0 ∣ r) (h1 : s1 ∣ r + u) (h2 : s2 ∣ r + 2 * u) (h3 : s3 ∣ r + 3 * u) :
    s0 * s1 * s2 * s3 ≤ 6 * Nat.lcm (Nat.lcm (Nat.lcm s0 s1) s2) s3 := by
  have hpair : ∀ {a b i j : Nat},
      Nat.gcd a u = 1 → a ∣ r + i * u → b ∣ r + j * u → i ≤ j → Nat.gcd a b ∣ j - i := by
    intro a b i j hga hai hbj hij
    have hg_u : Nat.gcd (Nat.gcd a b) u = 1 := by
      have hdiv : Nat.gcd (Nat.gcd a b) u ∣ Nat.gcd a u :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left a b))
          (Nat.gcd_dvd_right _ _)
      rw [hga] at hdiv
      exact Nat.dvd_antisymm hdiv (Nat.one_dvd _)
    exact gcd_dvd_mul_of_coprime_shift
      (Nat.dvd_trans (Nat.gcd_dvd_left a b) hai)
      (Nat.dvd_trans (Nat.gcd_dvd_right a b) hbj) hij hg_u
  have h0' : s0 ∣ r + 0 * u := by simpa using h0
  have h1' : s1 ∣ r + 1 * u := by simpa using h1
  have hg01 : Nat.gcd s0 s1 = 1 :=
    Nat.dvd_antisymm (hpair hg0 h0' h1' (by omega)) (Nat.one_dvd _)
  have hg12 : Nat.gcd s1 s2 = 1 :=
    Nat.dvd_antisymm (hpair hg1 h1' h2 (by omega)) (Nat.one_dvd _)
  have hg23 : Nat.gcd s2 s3 = 1 :=
    Nat.dvd_antisymm (hpair hg2 h2 h3 (by omega)) (Nat.one_dvd _)
  have hg02_dvd : Nat.gcd s0 s2 ∣ 2 := hpair hg0 h0' h2 (by omega)
  have hg13_dvd : Nat.gcd s1 s3 ∣ 2 := hpair hg1 h1' h3 (by omega)
  have hg03_dvd : Nat.gcd s0 s3 ∣ 3 := hpair hg0 h0' h3 (by omega)
  have hL01 : Nat.lcm s0 s1 = s0 * s1 := by
    have := lcm_mul_gcd_eq s0 s1
    rw [hg01, Nat.mul_one] at this
    exact this
  let L2 := Nat.lcm (Nat.lcm s0 s1) s2
  let L3 := Nat.lcm L2 s3
  have hL2_mul : L2 * Nat.gcd (s0 * s1) s2 = s0 * s1 * s2 := by
    have := lcm_mul_gcd_eq (Nat.lcm s0 s1) s2
    dsimp only [L2]
    rw [hL01] at this ⊢
    exact this
  have hL3_mul : L3 * Nat.gcd L2 s3 = L2 * s3 := lcm_mul_gcd_eq L2 s3
  have hg01_2 : Nat.gcd (s0 * s1) s2 ∣ Nat.gcd s0 s2 := by
    have := gcd_mul_dvd_mul_gcd s0 s1 s2
    rw [hg12, Nat.mul_one] at this
    exact this
  have hgL2_3 : Nat.gcd L2 s3 ∣ Nat.gcd (s0 * s1 * s2) s3 := by
    have hL2_dvd : L2 ∣ s0 * s1 * s2 := by
      have := lcm_dvd_mul (Nat.lcm s0 s1) s2
      dsimp only [L2]
      rw [hL01] at this ⊢
      exact this
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left L2 s3) hL2_dvd) (Nat.gcd_dvd_right L2 s3)
  have hg012_3 : Nat.gcd (s0 * s1 * s2) s3 ∣ Nat.gcd s0 s3 * Nat.gcd s1 s3 := by
    have h1 := gcd_mul_dvd_mul_gcd (s0 * s1) s2 s3
    rw [hg23, Nat.mul_one] at h1
    exact Nat.dvd_trans h1 (gcd_mul_dvd_mul_gcd s0 s1 s3)
  -- Parity split on `r`: either `r` is even (forcing `gcd(s1, s3) = 1`) or `r` is odd (forcing `gcd(s0, s2) = 1`)
  by_cases hreven : r % 2 = 0
  · -- `r + u` is odd, so `s1` is odd, hence `gcd(s1, s3) = 1`
    have hs1_odd : ¬ (2 ∣ s1) := by
      intro h2s1
      have h2ru : 2 ∣ r + u := Nat.dvd_trans h2s1 h1
      have ⟨t, ht⟩ := h2ru
      omega
    have hg13 : Nat.gcd s1 s3 = 1 := by
      have hle : Nat.gcd s1 s3 ≤ 2 := Nat.le_of_dvd (by omega) hg13_dvd
      by_cases h2 : Nat.gcd s1 s3 = 2
      · exfalso; apply hs1_odd; rw [← h2]; exact Nat.gcd_dvd_left s1 s3
      · by_cases h0' : Nat.gcd s1 s3 = 0
        · rw [h0'] at hg13_dvd; have ⟨k, hk⟩ := hg13_dvd; simp at hk
        · omega
    have hg_a : Nat.gcd (s0 * s1) s2 ≤ 2 :=
      Nat.le_of_dvd (by omega) (Nat.dvd_trans hg01_2 hg02_dvd)
    have hg_b : Nat.gcd L2 s3 ≤ 3 := by
      have hdiv : Nat.gcd L2 s3 ∣ 3 := by
        have := Nat.dvd_trans hgL2_3 hg012_3
        rw [hg13, Nat.mul_one] at this
        exact Nat.dvd_trans this hg03_dvd
      exact Nat.le_of_dvd (by omega) hdiv
    have hstep1 : s0 * s1 * s2 ≤ 2 * L2 := by
      rw [← hL2_mul, Nat.mul_comm L2]
      exact Nat.mul_le_mul_right L2 hg_a
    have hstep2 : L2 * s3 ≤ 3 * L3 := by
      rw [← hL3_mul, Nat.mul_comm L3]
      exact Nat.mul_le_mul_right L3 hg_b
    have hstep3 : s0 * s1 * s2 * s3 ≤ 2 * L2 * s3 := Nat.mul_le_mul_right s3 hstep1
    have hstep4 : 2 * (L2 * s3) ≤ 2 * (3 * L3) := Nat.mul_le_mul_left 2 hstep2
    rw [Nat.mul_assoc 2 L2 s3] at hstep3
    have h6 : 2 * (3 * L3) = 6 * L3 := by omega
    rw [h6] at hstep4
    exact Nat.le_trans hstep3 hstep4
  · -- `r` is odd, so `s0` is odd, hence `gcd(s0, s2) = 1`
    have hs0_odd : ¬ (2 ∣ s0) := by
      intro h2s0
      have h2r : 2 ∣ r := Nat.dvd_trans h2s0 h0
      have ⟨t, ht⟩ := h2r
      omega
    have hg02 : Nat.gcd s0 s2 = 1 := by
      have hle : Nat.gcd s0 s2 ≤ 2 := Nat.le_of_dvd (by omega) hg02_dvd
      by_cases h2 : Nat.gcd s0 s2 = 2
      · exfalso; apply hs0_odd; rw [← h2]; exact Nat.gcd_dvd_left s0 s2
      · by_cases h0' : Nat.gcd s0 s2 = 0
        · rw [h0'] at hg02_dvd; have ⟨k, hk⟩ := hg02_dvd; simp at hk
        · omega
    have hg_a : Nat.gcd (s0 * s1) s2 = 1 := by
      rw [hg02] at hg01_2
      exact Nat.dvd_antisymm hg01_2 (Nat.one_dvd _)
    have hL2_eq : L2 = s0 * s1 * s2 := by
      rw [hg_a, Nat.mul_one] at hL2_mul
      exact hL2_mul
    have hg_b : Nat.gcd L2 s3 ≤ 6 := by
      have hdiv6 : Nat.gcd s0 s3 * Nat.gcd s1 s3 ∣ 6 := by
        have ⟨x, hx⟩ := hg03_dvd
        have ⟨y, hy⟩ := hg13_dvd
        exact ⟨x * y, by
          calc 6 = 3 * 2 := rfl
            _ = (Nat.gcd s0 s3 * x) * (Nat.gcd s1 s3 * y) := by rw [← hx, ← hy]
            _ = Nat.gcd s0 s3 * Nat.gcd s1 s3 * (x * y) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm x, ← Nat.mul_assoc]⟩
      exact Nat.le_of_dvd (by omega) (Nat.dvd_trans (Nat.dvd_trans hgL2_3 hg012_3) hdiv6)
    have hstep : L2 * s3 ≤ 6 * L3 := by
      rw [← hL3_mul, Nat.mul_comm L3]
      exact Nat.mul_le_mul_right L3 hg_b
    rw [hL2_eq] at hstep
    exact hstep

/-! ## Section 6: Theorem A2 Combinatorial Lemma 2 — Threefold Pigeonhole in `F_p^×` -/

/-- List `[1, 2, ..., p - 1]` representing `F_p^×`. -/
def unitsList (p : Nat) : List Nat :=
  (List.range (p - 1)).map (· + 1)

/-- Decidable quadratic residue predicate modulo `p`. -/
def isQR (p x : Nat) : Bool :=
  (unitsList p).any (fun y => (y * y) % p == x % p)

/-- The non-residue complement `F^- = { x ∈ F_p^× | x ∈ QNR_p ∧ x ∉ S3 }`. -/
def F_minus (p : Nat) (S3 : Nat → Bool) : List Nat :=
  (unitsList p).filter (fun x => !isQR p x && !S3 x)

/-! ### Self-Contained `NoDup` & Pigeonhole List Infrastructure -/

private def NoDup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

private def eraseOne (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x == a then xs else x :: eraseOne a xs

private theorem mem_eraseOne_of_ne {a b : Nat} {xs : List Nat} (hne : b ≠ a) (hmem : b ∈ xs) :
    b ∈ eraseOne a xs := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    dsimp only [eraseOne]
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hmem with
      | head => exact False.elim (hne rfl)
      | tail _ h => exact h
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hmem with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail _ (ih h)

private theorem length_eraseOne_of_mem {a : Nat} {xs : List Nat} (hmem : a ∈ xs) :
    (eraseOne a xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    dsimp only [eraseOne]
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      cases hmem with
      | head => exact False.elim (hxa rfl)
      | tail _ h => have := ih h; omega

private theorem length_le_of_noDup_subset {l1 l2 : List Nat}
    (hnd : NoDup l1) (hsub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    have hxin : x ∈ l2 := hsub x (List.Mem.head _)
    have hlen := length_eraseOne_of_mem hxin
    have hsub' : ∀ y, y ∈ xs → y ∈ eraseOne x l2 := by
      intro y hy
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
      exact mem_eraseOne_of_ne hne (hsub y (List.Mem.tail _ hy))
    have hrec := ih hnd.2 hsub'
    simp only [List.length_cons]
    omega

private theorem noDup_filter {l : List Nat} (P : Nat → Bool) (hnd : NoDup l) :
    NoDup (l.filter P) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    dsimp only [List.filter]
    cases hPx : P x
    · exact ih hnd.2
    · refine ⟨?_, ih hnd.2⟩
      intro hmem
      have := List.mem_filter.mp hmem
      exact hnd.1 this.1

private theorem noDup_map_inj {l : List Nat} {f : Nat → Nat} (hnd : NoDup l)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) : NoDup (l.map f) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    dsimp only [List.map]
    refine ⟨?_, ih hnd.2 (fun a b ha hb => hinj a b (List.Mem.tail _ ha) (List.Mem.tail _ hb))⟩
    intro hmem
    have ⟨y, hy_mem, hy_eq⟩ := List.mem_map.mp hmem
    have hxy := hinj y x (List.Mem.tail _ hy_mem) (List.Mem.head _) hy_eq
    subst hxy
    exact hnd.1 hy_mem

private theorem length_filter_add_not (l : List Nat) (P : Nat → Bool) :
    (l.filter P).length + (l.filter (fun x => !P x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.filter]
    cases hPx : P x <;> simp [List.length_cons] <;> omega

private theorem noDup_range_aux : ∀ n, NoDup (List.range n) := by
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ]
    -- Prove `NoDup (l ++ [n])` when `n ∉ l` and `NoDup l`
    have happend : ∀ l, NoDup l → n ∉ l → NoDup (l ++ [n]) := by
      intro l hl hnot
      induction l with
      | nil => exact ⟨by simp, trivial⟩
      | cons x xs ih2 =>
        refine ⟨?_, ih2 hl.2 (fun h => hnot (List.Mem.tail _ h))⟩
        intro hmem
        cases List.mem_append.mp hmem with
        | inl h => exact hl.1 h
        | inr h =>
          cases h with
          | head => exact hnot (List.Mem.head _)
          | tail _ h' => cases h'
    exact happend (List.range n) ih (by
      intro hmem
      have := List.mem_range.mp hmem
      omega)

private theorem noDup_unitsList (p : Nat) : NoDup (unitsList p) := by
  apply noDup_map_inj (noDup_range_aux (p - 1))
  intro x y _ _ h
  omega

private theorem mem_unitsList_iff {p x : Nat} (hp2 : 2 ≤ p) :
    x ∈ unitsList p ↔ 1 ≤ x ∧ x < p := by
  constructor
  · intro h
    have ⟨y, hy, hyx⟩ := List.mem_map.mp h
    have hylt := List.mem_range.mp hy
    omega
  · intro ⟨h1, hlt⟩
    apply List.mem_map.mpr
    exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hga : Nat.gcd a p = 1 := by
      cases hp.2 (Nat.gcd a p) (Nat.gcd_dvd_right a p) with
      | inl h1 => exact h1
      | inr hpeq =>
        exfalso; apply ha
        rw [← hpeq]; exact Nat.gcd_dvd_left a p
    exact dvd_of_gcd_one_dvd_mul hga hd

private theorem gcd_one_of_prime_unit {p x : Nat} (hp : IsPrime p) (hx1 : 1 ≤ x) (hxp : x < p) :
    Nat.gcd x p = 1 := by
  cases hp.2 (Nat.gcd x p) (Nat.gcd_dvd_right x p) with
  | inl h1 => exact h1
  | inr hpeq =>
    have hle : p ≤ x := by
      have := Nat.gcd_dvd_left x p
      rw [hpeq] at this
      exact Nat.le_of_dvd (by omega) this
    omega

private theorem isQR_iff_exists {p x : Nat} (hp2 : 2 ≤ p) (_hx1 : 1 ≤ x) (hxp : x < p) :
    isQR p x = true ↔ ∃ y, 1 ≤ y ∧ y < p ∧ (y * y) % p = x := by
  dsimp only [isQR]
  rw [List.any_eq_true]
  constructor
  · intro ⟨y, hymem, hyprop⟩
    have hy := (mem_unitsList_iff hp2).mp hymem
    simp only [beq_iff_eq] at hyprop
    rw [Nat.mod_eq_of_lt hxp] at hyprop
    exact ⟨y, hy.1, hy.2, hyprop⟩
  · intro ⟨y, hy1, hyp, hyeq⟩
    refine ⟨y, (mem_unitsList_iff hp2).mpr ⟨hy1, hyp⟩, ?_⟩
    simp only [beq_iff_eq]
    rw [Nat.mod_eq_of_lt hxp, hyeq]

/-- Half of `F_p^×` consists of quadratic non-residues: `2 * |QNR_p| = p - 1`. -/
private theorem qnr_count_eq_half {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    2 * ((unitsList p).filter (fun x => !isQR p x)).length = p - 1 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let half := (List.range ((p - 1) / 2)).map (· + 1)
  let sqList := half.map (fun y => (y * y) % p)
  let qrList := (unitsList p).filter (fun x => isQR p x)
  have hhalf_nd : NoDup half := by
    apply noDup_map_inj (noDup_range_aux ((p - 1) / 2))
    intro x y _ _ h; omega
  have hsq_nd : NoDup sqList := by
    apply noDup_map_inj hhalf_nd
    intro x y hx hy heq
    have ⟨x0, hx0, hx0e⟩ := List.mem_map.mp hx
    have ⟨y0, hy0, hy0e⟩ := List.mem_map.mp hy
    have hx0lt := List.mem_range.mp hx0
    have hy0lt := List.mem_range.mp hy0
    have hx_b : 1 ≤ x ∧ x ≤ (p - 1) / 2 := by omega
    have hy_b : 1 ≤ y ∧ y ≤ (p - 1) / 2 := by omega
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      -- WLOG assume `a < b`
      have hdiff : ∀ a b, 1 ≤ a → a < b → b ≤ (p - 1) / 2 → (a * a) % p = (b * b) % p → False := by
        intro a b ha hab hb hmod
        have hdvd : p ∣ b * b - a * a := by
          have ha2 : a * a < b * b := Nat.mul_lt_mul_of_lt_of_lt hab hab
          have h1 : b * b = p * (b * b / p) + (b * b) % p := (Nat.div_add_mod (b * b) p).symm
          have h2 : a * a = p * (a * a / p) + (a * a) % p := (Nat.div_add_mod (a * a) p).symm
          refine ⟨b * b / p - a * a / p, ?_⟩
          rw [Nat.mul_sub]; omega
        have hfac : b * b - a * a = (b - a) * (b + a) := by
          rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm a b]
          have hle1 : a * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
          have hle2 : a * a ≤ a * b := Nat.mul_le_mul_left a (by omega)
          omega
        rw [hfac] at hdvd
        cases prime_dvd_mul hp hdvd with
        | inl h1 => have := Nat.le_of_dvd (by omega) h1; omega
        | inr h2 => have := Nat.le_of_dvd (by omega) h2; omega
      by_cases hlt : x < y
      · exact hdiff x y hx_b.1 hlt hy_b.2 heq
      · exact hdiff y x hy_b.1 (by omega) hx_b.2 heq.symm
  have hsub1 : ∀ z, z ∈ sqList → z ∈ qrList := by
    intro z hz
    have ⟨y, hymem, hyz⟩ := List.mem_map.mp hz
    have ⟨y0, hy0, hy0e⟩ := List.mem_map.mp hymem
    have hy0lt := List.mem_range.mp hy0
    have hy_b : 1 ≤ y ∧ y < p := by omega
    have hz_pos : 1 ≤ z := by
      rw [← hyz]
      exact mod_pos_of_gcd_one (by omega) (gcd_mul_eq_one (gcd_one_of_prime_unit hp hy_b.1 hy_b.2)
        (gcd_one_of_prime_unit hp hy_b.1 hy_b.2))
    have hz_lt : z < p := by rw [← hyz]; exact Nat.mod_lt _ (by omega)
    apply List.mem_filter.mpr
    refine ⟨(mem_unitsList_iff (by omega)).mpr ⟨hz_pos, hz_lt⟩, ?_⟩
    exact (isQR_iff_exists (by omega) hz_pos hz_lt).mpr ⟨y, hy_b.1, hy_b.2, hyz⟩
  have hsub2 : ∀ z, z ∈ qrList → z ∈ sqList := by
    intro z hz
    have ⟨hzmem, hzqr⟩ := List.mem_filter.mp hz
    have hzb := (mem_unitsList_iff (by omega)).mp hzmem
    have ⟨y, hy1, hyp, hyeq⟩ := (isQR_iff_exists (by omega) hzb.1 hzb.2).mp hzqr
    apply List.mem_map.mpr
    by_cases hyle : y ≤ (p - 1) / 2
    · refine ⟨y, List.mem_map.mpr ⟨y - 1, List.mem_range.mpr (by omega), by omega⟩, hyeq⟩
    · let y' := p - y
      have hy'_sq : (y' * y') % p = (y * y) % p := by
        have h1 : y' * y' + 2 * p * y = p * p + y * y := by
          have hle_py : y ≤ p := by omega
          have hpy_sq : y * y ≤ p * y := Nat.mul_le_mul_right y hle_py
          have hpp : p * y ≤ p * p := Nat.mul_le_mul_left p hle_py
          have hsub : y' * y' = p * p - p * y - (p * y - y * y) := by
            dsimp only [y']
            rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub, Nat.mul_comm y p]
          have hge : (p - y) * y ≤ (p - y) * p := Nat.mul_le_mul_left (p - y) hle_py
          rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm y p] at hge
          have h2py : 2 * p * y = p * y + p * y := by
            rw [Nat.succ_mul, Nat.one_mul, Nat.add_mul]
          omega
        have hmod1 : (y' * y' + 2 * p * y) % p = (y' * y') % p := by
          have : 2 * p * y = (2 * y) * p := by rw [Nat.mul_assoc, Nat.mul_comm p y, ← Nat.mul_assoc]
          rw [this, Nat.add_mul_mod_self_right]
        have hmod2 : (p * p + y * y) % p = (y * y) % p := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [← hmod1, h1, hmod2]
      refine ⟨y', List.mem_map.mpr ⟨y' - 1, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
      rw [hy'_sq, hyeq]
  have hle1 : sqList.length ≤ qrList.length := length_le_of_noDup_subset hsq_nd hsub1
  have hle2 : qrList.length ≤ sqList.length :=
    length_le_of_noDup_subset (noDup_filter _ (noDup_unitsList p)) hsub2
  have hsq_len : sqList.length = (p - 1) / 2 := by
    simp only [sqList, half, List.length_map, List.length_range]
  have htot := length_filter_add_not (unitsList p) (fun x => isQR p x)
  have hulen : (unitsList p).length = p - 1 := by
    simp only [unitsList, List.length_map, List.length_range]
  dsimp only [qrList] at hle1 hle2
  omega

private theorem qr_mul_qnr_is_qnr {p c x : Nat} (hp : IsPrime p)
    (hc1 : 1 ≤ c) (hcp : c < p) (hcqr : isQR p c = true)
    (hx1 : 1 ≤ x) (hxp : x < p) (hxqnr : isQR p x = false) :
    isQR p ((c * x) % p) = false := by
  have hp2 : 2 ≤ p := hp.1
  have hcx_pos : 1 ≤ (c * x) % p :=
    mod_pos_of_gcd_one hp2 (gcd_mul_eq_one (gcd_one_of_prime_unit hp hc1 hcp)
      (gcd_one_of_prime_unit hp hx1 hxp))
  have hcx_lt : (c * x) % p < p := Nat.mod_lt _ (by omega)
  cases hval : isQR p ((c * x) % p)
  · rfl
  · exfalso
    have ⟨s, hs1, hsp, hseq⟩ := (isQR_iff_exists hp2 hc1 hcp).mp hcqr
    have ⟨t, ht1, htp, hteq⟩ := (isQR_iff_exists hp2 hcx_pos hcx_lt).mp hval
    have ⟨sinv, hsinv1, hsinvp, hsinv_eq, _⟩ :=
      exists_mod_inv hp2 (gcd_one_of_prime_unit hp hs1 hsp)
    let w := (t * sinv) % p
    have hw_pos : 1 ≤ w :=
      mod_pos_of_gcd_one hp2 (gcd_mul_eq_one (gcd_one_of_prime_unit hp ht1 htp)
        (gcd_one_of_prime_unit hp hsinv1 hsinvp))
    have hw_lt : w < p := Nat.mod_lt _ (by omega)
    have hwx : (w * w) % p = x := by
      have h1 : (w * w) % p = ((t * t) % p * ((sinv * sinv) % p)) % p := by
        dsimp only [w]
        rw [Nat.mul_mod ((t * sinv) % p), Nat.mod_mod, ← Nat.mul_mod]
        have hre : (t * sinv) * (t * sinv) = (t * t) * (sinv * sinv) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm sinv t sinv, ← Nat.mul_assoc]
        rw [hre, Nat.mul_mod]
      rw [h1, hteq]
      have h2 : ((c * x) % p * ((sinv * sinv) % p)) % p = ((s * sinv) * (s * sinv) * x) % p := by
        rw [← Nat.mul_mod (c * x) (sinv * sinv), ← hseq,
            Nat.mul_mod ((s * s) % p * x) (sinv * sinv),
            Nat.mul_mod ((s * s) % p) x, Nat.mod_mod, ← Nat.mul_mod (s * s) x,
            ← Nat.mul_mod (s * s * x) (sinv * sinv)]
        have hre : (s * s * x) * (sinv * sinv) = (s * sinv) * (s * sinv) * x := by
          calc (s * s * x) * (sinv * sinv)
              = (s * s) * (sinv * sinv) * x := by rw [Nat.mul_assoc, Nat.mul_comm x (sinv * sinv), ← Nat.mul_assoc]
            _ = (s * sinv) * (s * sinv) * x := by
                congr 1
                rw [Nat.mul_assoc, Nat.mul_left_comm s sinv sinv, ← Nat.mul_assoc]
        rw [hre]
      rw [h2, Nat.mul_mod ((s * sinv) * (s * sinv)), Nat.mul_mod (s * sinv),
          hsinv_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega : 1 < p),
          Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hxp]
    have hxqr : isQR p x = true := (isQR_iff_exists hp2 hx1 hxp).mpr ⟨w, hw_pos, hw_lt, hwx⟩
    rw [hxqr] at hxqnr; cases hxqnr

private theorem qnr_div_qnr_is_qr {p a y : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (ha1 : 1 ≤ a) (hap : a < p) (haqnr : isQR p a = false)
    (hy1 : 1 ≤ y) (hyp : y < p) (hyqnr : isQR p y = false) :
    ∃ c, 1 ≤ c ∧ c < p ∧ isQR p c = true ∧ (c * y) % p = a := by
  have hp2 : 2 ≤ p := hp.1
  let qrList := (unitsList p).filter (fun x => isQR p x)
  let qnrList := (unitsList p).filter (fun x => !isQR p x)
  let mapped := qrList.map (fun x => (x * y) % p)
  have ⟨yinv, hyinv1, hyinvp, hyinv_eq, _⟩ :=
    exists_mod_inv hp2 (gcd_one_of_prime_unit hp hy1 hyp)
  have hmap_nd : NoDup mapped := by
    apply noDup_map_inj (noDup_filter _ (noDup_unitsList p))
    intro x1 x2 hx1 hx2 heq
    have hx1b := (mem_unitsList_iff hp2).mp (List.mem_filter.mp hx1).1
    have hx2b := (mem_unitsList_iff hp2).mp (List.mem_filter.mp hx2).1
    have hrec : ∀ x, 1 ≤ x → x < p → ((x * y) % p * yinv) % p = x := by
      intro x hx1' hxp'
      rw [Nat.mul_mod ((x * y) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
          Nat.mul_mod x (y * yinv), hyinv_eq, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hxp']
    rw [← hrec x1 hx1b.1 hx1b.2, heq, hrec x2 hx2b.1 hx2b.2]
  have hmap_sub : ∀ z, z ∈ mapped → z ∈ qnrList := by
    intro z hz
    have ⟨x, hxmem, hxz⟩ := List.mem_map.mp hz
    have ⟨hxu, hxqr⟩ := List.mem_filter.mp hxmem
    have hxb := (mem_unitsList_iff hp2).mp hxu
    have hz_pos : 1 ≤ z := by
      rw [← hxz]
      exact mod_pos_of_gcd_one hp2 (gcd_mul_eq_one (gcd_one_of_prime_unit hp hxb.1 hxb.2)
        (gcd_one_of_prime_unit hp hy1 hyp))
    have hz_lt : z < p := by rw [← hxz]; exact Nat.mod_lt _ (by omega)
    have hzqnr : isQR p z = false := by
      rw [← hxz]; exact qr_mul_qnr_is_qnr hp hxb.1 hxb.2 hxqr hy1 hyp hyqnr
    apply List.mem_filter.mpr
    exact ⟨(mem_unitsList_iff hp2).mpr ⟨hz_pos, hz_lt⟩, by simp [hzqnr]⟩
  have hlen_eq : qrList.length = qnrList.length := by
    have hqnr := qnr_count_eq_half hp hp_odd
    have htot := length_filter_add_not (unitsList p) (fun x => isQR p x)
    have hulen : (unitsList p).length = p - 1 := by
      simp only [unitsList, List.length_map, List.length_range]
    dsimp only [qrList, qnrList]
    omega
  have ha_in_qnr : a ∈ qnrList :=
    List.mem_filter.mpr ⟨(mem_unitsList_iff hp2).mpr ⟨ha1, hap⟩, by simp [haqnr]⟩
  have ha_in_map : a ∈ mapped := by
    by_cases hmem : a ∈ mapped
    · exact hmem
    · exfalso
      have hsub_er : ∀ z, z ∈ mapped → z ∈ eraseOne a qnrList := by
        intro z hz
        have hne : z ≠ a := fun heq => hmem (heq ▸ hz)
        exact mem_eraseOne_of_ne hne (hmap_sub z hz)
      have hle := length_le_of_noDup_subset hmap_nd hsub_er
      have her := length_eraseOne_of_mem ha_in_qnr
      have hmlen : mapped.length = qrList.length := List.length_map _
      omega
  have ⟨c, hcmem, hceq⟩ := List.mem_map.mp ha_in_map
  have ⟨hcu, hcqr⟩ := List.mem_filter.mp hcmem
  have hcb := (mem_unitsList_iff hp2).mp hcu
  exact ⟨c, hcb.1, hcb.2, hcqr, hceq⟩

/-- Theorem A2 Combinatorial Lemma 2 (Threefold Pigeonhole in `F_p^×`):
    For an odd prime `p`, `Nat.gcd u p = 1`, and subset `S3 ⊆ F_p^×`,
    if `-u ∉ S3^2` and `-u ∉ S3^3` modulo `p`, then `4 * |F^-| ≥ p - 1`. -/
theorem threefold_pigeonhole_qnr {p u : Nat} {S3 : Nat → Bool}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hgu : Nat.gcd u p = 1)
    (hnot2 : ∀ x y, 1 ≤ x → x < p → 1 ≤ y → y < p →
      S3 x = true → S3 y = true → (x * y) % p ≠ (p - u % p) % p)
    (hnot3 : ∀ x y z, 1 ≤ x → x < p → 1 ≤ y → y < p → 1 ≤ z → z < p →
      S3 x = true → S3 y = true → S3 z = true → (x * y * z) % p ≠ (p - u % p) % p) :
    p - 1 ≤ 4 * (F_minus p S3).length := by
  have hp2 : 2 ≤ p := hp.1
  let a := (p - u % p) % p
  have ha1 : 1 ≤ a := by
    have hup : 1 ≤ u % p := mod_pos_of_gcd_one hp2 hgu
    have hult : u % p < p := Nat.mod_lt u (by omega)
    have heq : a = p - u % p := Nat.mod_eq_of_lt (by omega)
    omega
  have hap : a < p := Nat.mod_lt _ (by omega)
  let qnrList := (unitsList p).filter (fun x => !isQR p x)
  let S_minus := qnrList.filter (fun x => S3 x)
  let F_m := qnrList.filter (fun x => !S3 x)
  have hFm_eq : F_minus p S3 = F_m := by
    dsimp only [F_minus, F_m, qnrList]
    induction (unitsList p) with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [List.filter]
      cases hq : isQR p x <;> cases hs : S3 x <;> simp [hs, ih]
  have hqnr_len : 2 * qnrList.length = p - 1 := qnr_count_eq_half hp hp_odd
  have hsplit : S_minus.length + F_m.length = qnrList.length :=
    length_filter_add_not qnrList S3
  -- Helper: given a QR `c` and proof that `∀ x ∈ S_minus, (c * x⁻¹) % p ∈ F_m`, deduce `|S_minus| ≤ |F_m|`
  have hbound_of_qr :
      (∃ c, 1 ≤ c ∧ c < p ∧ isQR p c = true ∧
        ∀ x z, 1 ≤ x → x < p → 1 ≤ z → z < p →
          S3 x = true → isQR p x = false → (x * z) % p = c → S3 z = false) →
      S_minus.length ≤ F_m.length := by
    intro ⟨c, hc1, hcp, hcqr, hforbid⟩
    -- Define `invMod x` using the unit list search (pure computable inverse in `F_p^×`)
    let invMod (x : Nat) : Nat :=
      match (unitsList p).find? (fun z => (x * z) % p == 1) with
      | some z => z
      | none => 1
    have hinv_spec : ∀ x, 1 ≤ x → x < p →
        1 ≤ invMod x ∧ invMod x < p ∧ (x * invMod x) % p = 1 := by
      intro x hx1 hxp
      have ⟨b, hb1, hbp, hbeq, _⟩ := exists_mod_inv hp2 (gcd_one_of_prime_unit hp hx1 hxp)
      have hsome : ∃ z, (unitsList p).find? (fun z => (x * z) % p == 1) = some z := by
        cases hfind : (unitsList p).find? (fun z => (x * z) % p == 1) with
        | some z => exact ⟨z, rfl⟩
        | none =>
          exfalso
          have hnone := List.find?_eq_none.mp hfind b ((mem_unitsList_iff hp2).mpr ⟨hb1, hbp⟩)
          simp [hbeq] at hnone
      have ⟨z, hz⟩ := hsome
      have hzmem := List.mem_of_find?_eq_some hz
      have hzprop := List.find?_some hz
      simp only [beq_iff_eq] at hzprop
      have hzb := (mem_unitsList_iff hp2).mp hzmem
      dsimp only [invMod]
      rw [hz]
      exact ⟨hzb.1, hzb.2, hzprop⟩
    let f (x : Nat) : Nat := (c * invMod x) % p
    have hmap_nd : NoDup (S_minus.map f) := by
      apply noDup_map_inj (noDup_filter _ (noDup_filter _ (noDup_unitsList p)))
      intro x1 x2 hx1 hx2 heq
      have hx1b := (mem_unitsList_iff hp2).mp (List.mem_filter.mp (List.mem_filter.mp hx1).1).1
      have hx2b := (mem_unitsList_iff hp2).mp (List.mem_filter.mp (List.mem_filter.mp hx2).1).1
      have ⟨cinv, hcinv1, hcinvp, hcinv_eq, _⟩ :=
        exists_mod_inv hp2 (gcd_one_of_prime_unit hp hc1 hcp)
      have hrec : ∀ x, 1 ≤ x → x < p → (x * f x) % p = c := by
        intro x hx1' hxp'
        have hi := hinv_spec x hx1' hxp'
        dsimp only [f]
        rw [Nat.mul_mod x ((c * invMod x) % p), Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_left_comm x c (invMod x), Nat.mul_mod c (x * invMod x),
            hi.2.2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hcp]
      have hmul_eq : (x1 * c) % p = (x2 * c) % p := by
        -- From `f x1 = f x2`, multiply both sides by `x1 * x2`
        have h1 : (x1 * x2 * f x1) % p = (x2 * c) % p := by
          rw [Nat.mul_assoc, Nat.mul_comm x2 (f x1), ← Nat.mul_assoc,
              Nat.mul_mod (x1 * f x1), hrec x1 hx1b.1 hx1b.2,
              Nat.mul_mod x2 c, Nat.mod_eq_of_lt hcp, Nat.mul_comm c]
        have h2 : (x1 * x2 * f x2) % p = (x1 * c) % p := by
          rw [Nat.mul_assoc, Nat.mul_mod x1 (x2 * f x2), hrec x2 hx2b.1 hx2b.2,
              Nat.mul_mod x1 c, Nat.mod_eq_of_lt hcp]
        rw [← h2, ← heq, h1]
      have hcancel : ∀ x, 1 ≤ x → x < p → ((x * c) % p * cinv) % p = x := by
        intro x hx1' hxp'
        rw [Nat.mul_mod ((x * c) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_mod x (c * cinv), hcinv_eq, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hxp']
      rw [← hcancel x1 hx1b.1 hx1b.2, hmul_eq, hcancel x2 hx2b.1 hx2b.2]
    have hmap_sub : ∀ z, z ∈ S_minus.map f → z ∈ F_m := by
      intro z hz
      have ⟨x, hxmem, hxz⟩ := List.mem_map.mp hz
      have ⟨hxqnr_mem, hxS⟩ := List.mem_filter.mp hxmem
      have ⟨hxu, hxqnr_b⟩ := List.mem_filter.mp hxqnr_mem
      have hxqnr : isQR p x = false := by simp at hxqnr_b; exact hxqnr_b
      have hxb := (mem_unitsList_iff hp2).mp hxu
      have hi := hinv_spec x hxb.1 hxb.2
      have hinv_qnr : isQR p (invMod x) = false := by
        cases hq : isQR p (invMod x)
        · rfl
        · exfalso
          have h1 := qr_mul_qnr_is_qnr hp hi.1 hi.2.1 hq hxb.1 hxb.2 hxqnr
          rw [Nat.mul_comm, hi.2.2] at h1
          have h1qr : isQR p 1 = true :=
            (isQR_iff_exists hp2 (by omega) (by omega)).mpr ⟨1, by omega, by omega, by simp [Nat.mod_eq_of_lt (by omega : 1 < p)]⟩
          rw [h1qr] at h1; cases h1
      have hz_pos : 1 ≤ z := by
        rw [← hxz]
        exact mod_pos_of_gcd_one hp2 (gcd_mul_eq_one (gcd_one_of_prime_unit hp hc1 hcp)
          (gcd_one_of_prime_unit hp hi.1 hi.2.1))
      have hz_lt : z < p := by rw [← hxz]; exact Nat.mod_lt _ (by omega)
      have hz_qnr : isQR p z = false := by
        rw [← hxz]; exact qr_mul_qnr_is_qnr hp hc1 hcp hcqr hi.1 hi.2.1 hinv_qnr
      have hxz_eq : (x * z) % p = c := by
        rw [← hxz]
        dsimp only [f]
        rw [Nat.mul_mod x ((c * invMod x) % p), Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_left_comm x c (invMod x), Nat.mul_mod c (x * invMod x),
            hi.2.2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hcp]
      have hzS : S3 z = false := hforbid x z hxb.1 hxb.2 hz_pos hz_lt hxS hxqnr hxz_eq
      apply List.mem_filter.mpr
      refine ⟨List.mem_filter.mpr ⟨(mem_unitsList_iff hp2).mpr ⟨hz_pos, hz_lt⟩, by simp [hz_qnr]⟩,
        by simp [hzS]⟩
    have hle := length_le_of_noDup_subset hmap_nd hmap_sub
    rw [List.length_map] at hle
    exact hle
  -- Now split on whether `a = (-u) % p` is a QR or QNR modulo `p`
  cases haqr : isQR p a
  · -- Case 1: `a ∈ QNR_p`
    cases hSm : S_minus with
    | nil =>
      rw [hFm_eq]
      have : S_minus.length = 0 := by rw [hSm]; rfl
      omega
    | cons y ys =>
      have hymem : y ∈ S_minus := by rw [hSm]; exact List.Mem.head _
      have ⟨hyqnr_mem, hyS⟩ := List.mem_filter.mp hymem
      have ⟨hyu, hyqnr_b⟩ := List.mem_filter.mp hyqnr_mem
      have hyqnr : isQR p y = false := by simp at hyqnr_b; exact hyqnr_b
      have hyb := (mem_unitsList_iff hp2).mp hyu
      have ⟨c, hc1, hcp, hcqr, hcy⟩ :=
        qnr_div_qnr_is_qr hp hp_odd ha1 hap haqr hyb.1 hyb.2 hyqnr
      have hle : S_minus.length ≤ F_m.length := by
        apply hbound_of_qr
        refine ⟨c, hc1, hcp, hcqr, ?_⟩
        intro x z hx1 hxp hz1 hzp hxS _ hxz
        cases hzS : S3 z
        · rfl
        · exfalso
          apply hnot3 x z y hx1 hxp hz1 hzp hyb.1 hyb.2 hxS hzS hyS
          rw [Nat.mul_mod (x * z) y, hxz, ← Nat.mod_eq_of_lt hcp, ← Nat.mul_mod, hcy]
      rw [hFm_eq]
      omega
  · -- Case 2: `a ∈ QR_p`
    have hle : S_minus.length ≤ F_m.length := by
      apply hbound_of_qr
      refine ⟨a, ha1, hap, haqr, ?_⟩
      intro x z hx1 hxp hz1 hzp hxS _ hxz
      cases hzS : S3 z
      · rfl
      · exfalso
        exact hnot2 x z hx1 hxp hz1 hzp hxS hzS hxz
    rw [hFm_eq]
    omega

/-! ## Section 7: Axiom Audit -/

#print axioms mersenne_no_pow2_solution
#print axioms repunit_zero_odd_gap
#print axioms repunit_composite_b_succ_no_pow2_solution
#print axioms odd_vacuum_div_d
#print axioms d_eq_three_no_pow2_solution
#print axioms lcm_four_shift_ge
#print axioms threefold_pigeonhole_qnr

end MO516491.RepunitVacuum
