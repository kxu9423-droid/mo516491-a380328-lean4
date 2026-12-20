/-!
# MO #516491 (Layer 1, File 1): Global Stabilizer Bootstrap, Forbidden Divisor Band & Positive-Shift 2-Forcing

Pure Lean 4.36.0 formalization with zero external dependencies (no Mathlib),
zero `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `partial`.
All theorems depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MO516491.GlobalBootstrap

/-! ## Section 1: Elementary Arithmetic & Coprimality Helpers (Pure Core) -/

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

private theorem dvd_mul_left_of_dvd {d b : Nat} (a : Nat) (hb : d ∣ b) : d ∣ a * b := by
  rw [Nat.mul_comm]
  exact dvd_mul_right_of_dvd a hb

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
    have h1 : (((a * b) % u : Nat) : Int) = ((a * b : Nat) : Int) % (u : Int) := by
      exact Int.natCast_emod (a * b) u
    have h2 : (1 : Int) % (u : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  have hb_pos : 1 ≤ b := by
    by_cases h0 : b = 0
    · rw [h0] at hab_mod
      simp at hab_mod
    · omega
  have hgb : Nat.gcd b u = 1 := by
    have hab_gcd : Nat.gcd (a * b) u = 1 := by
      rw [← gcd_mod_left, hab_mod]
      simp
    exact gcd_eq_one_of_mul_right hab_gcd
  exact ⟨b, hb_pos, hb_lt, hab_mod, hgb⟩

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  have ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · have ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩

/-! ## Section 2: Core Definitions (`ValidGlobal`, `IsStab`, `pMin`) -/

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

/-- Computable bounded search for `pMin`, the smallest positive integer `p`
    with `Nat.gcd p u = 1` and `g p = false`. -/
def findPMinAux (u : Nat) (g : Nat → Bool) (k : Nat) : Nat → Nat
  | 0 => u
  | fuel + 1 =>
    if Nat.gcd k u == 1 && g k == false then k
    else findPMinAux u g (k + 1) fuel

/-- Smallest positive integer `p` with `Nat.gcd p u = 1` and `g p = false`. -/
def pMin (u : Nat) (g : Nat → Bool) : Nat :=
  findPMinAux u g 1 u

private theorem findPMinAux_spec (u : Nat) (g : Nat → Bool) :
    ∀ fuel k,
      (∃ r, k ≤ r ∧ r < k + fuel ∧ Nat.gcd r u = 1 ∧ g r = false) →
      let p := findPMinAux u g k fuel
      k ≤ p ∧ p < k + fuel ∧ Nat.gcd p u = 1 ∧ g p = false ∧
      ∀ n, k ≤ n → n < p → Nat.gcd n u = 1 → g n = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro k ⟨r, hkr, hrlt, _, _⟩
    omega
  | succ fuel ih =>
    intro k hex
    dsimp only [findPMinAux]
    by_cases hcond : (Nat.gcd k u == 1 && g k == false) = true
    · simp only [hcond, ↓reduceIte]
      have hgcd : Nat.gcd k u = 1 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.1
      have hgf : g k = false := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.2
      exact ⟨Nat.le_refl k, by omega, hgcd, hgf, fun n hkn hnk _ => by omega⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hnotk : ¬ (Nat.gcd k u = 1 ∧ g k = false) := by
        intro ⟨h1, h2⟩
        apply hcond
        simp [h1, h2]
      have hex' : ∃ r, k + 1 ≤ r ∧ r < (k + 1) + fuel ∧ Nat.gcd r u = 1 ∧ g r = false := by
        have ⟨r, hkr, hrlt, hg, hgf⟩ := hex
        by_cases heq : r = k
        · subst heq; exact False.elim (hnotk ⟨hg, hgf⟩)
        · exact ⟨r, by omega, by omega, hg, hgf⟩
      have hres := ih (k + 1) hex'
      refine ⟨by omega, by omega, hres.2.2.1, hres.2.2.2.1, ?_⟩
      intro n hkn hnp hgn
      by_cases heq : n = k
      · subst heq
        cases hgk : g n
        · exact False.elim (hnotk ⟨hgn, hgk⟩)
        · rfl
      · exact hres.2.2.2.2 n (by omega) hnp hgn

theorem pMin_spec {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g) :
    1 ≤ pMin u g ∧ pMin u g < u ∧ Nat.gcd (pMin u g) u = 1 ∧ g (pMin u g) = false ∧
    ∀ n, 1 ≤ n → n < pMin u g → Nat.gcd n u = 1 → g n = true := by
  have ⟨r, hr1, hru, hgr, hgf⟩ := hvg.g_nontrivial
  have h := findPMinAux_spec u g u 1 ⟨r, hr1, by omega, hgr, hgf⟩
  exact ⟨h.1, by
    by_cases hlt : pMin u g < u
    · exact hlt
    · have heq : pMin u g = u := by dsimp [pMin] at *; omega
      have hgu : Nat.gcd u u = 1 := by
        have := h.2.2.1
        dsimp [pMin] at heq
        rw [heq] at this
        exact this
      rw [Nat.gcd_self] at hgu
      omega,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem pMin_ge_one {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g) : 1 ≤ pMin u g :=
  (pMin_spec hvg).1

theorem pMin_lt {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g) : pMin u g < u :=
  (pMin_spec hvg).2.1

theorem pMin_coprime {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g) :
    Nat.gcd (pMin u g) u = 1 :=
  (pMin_spec hvg).2.2.1

theorem pMin_false {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g) :
    g (pMin u g) = false :=
  (pMin_spec hvg).2.2.2.1

theorem pMin_minimal {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    {n : Nat} (hn1 : 1 ≤ n) (hnlt : n < pMin u g) (hgn : Nat.gcd n u = 1) :
    g n = true :=
  (pMin_spec hvg).2.2.2.2 n hn1 hnlt hgn

/-! ## Section 3: Stabilizer Subgroup Basic Closure Properties -/

theorem one_isStab (u : Nat) (g : Nat → Bool) : IsStab u g 1 := by
  refine ⟨by simp, fun r _ => by simp⟩

theorem isStab_mul {u : Nat} {g : Nat → Bool} {h₁ h₂ : Nat}
    (hh₁ : IsStab u g h₁) (hh₂ : IsStab u g h₂) : IsStab u g (h₁ * h₂) := by
  refine ⟨gcd_mul_eq_one hh₁.1 hh₂.1, ?_⟩
  intro r hr
  have h2r : Nat.gcd (h₂ * r) u = 1 := gcd_mul_eq_one hh₂.1 hr
  have hmod : (h₁ * h₂ * r) % u = (h₁ * (h₂ * r)) % u := by rw [Nat.mul_assoc]
  rw [hmod, hh₁.2 (h₂ * r) h2r, hh₂.2 r hr]

theorem isStab_pow {u : Nat} {g : Nat → Bool} {h : Nat}
    (hh : IsStab u g h) (k : Nat) : IsStab u g (h ^ k) := by
  induction k with
  | zero => exact one_isStab u g
  | succ k ih =>
    rw [Nat.pow_succ]
    exact isStab_mul ih hh

theorem g_eq_true_of_isStab {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    {h : Nat} (hh : IsStab u g h) : g h = true := by
  have h1 := hh.2 1 (by simp)
  rw [Nat.mul_one] at h1
  rw [← hvg.g_periodic h hh.1, h1, hvg.g_periodic 1 (by simp), hvg.g_one]

/-! ## Section 4: Theorem 1 — Global Stabilizer Bootstrap -/

/-- Theorem 1a: For every odd `u ≥ 3`, `2` lies in the stabilizer subgroup. -/
theorem two_isStab {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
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

/-- Theorem 1b: Every coprime residue `r ∈ [1, u-1]` has a `⟨2⟩`-orbit element `< u / 2 + 1`
    (equivalently `2 * ((2^k * r) % u) < u`). -/
theorem coset_min_two_lt_half {u : Nat} (_hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1)
    {r : Nat} (hr1 : 1 ≤ r) (hru : r < u) :
    ∃ k, 2 * ((2 ^ k * r) % u) < u := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hlt : 2 * r < u
    · refine ⟨0, ?_⟩
      rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hru]
      exact hlt
    · have hgt : u < 2 * r := by omega
      let r' := 2 * r - u
      have hr'_lt_r : r' < r := by omega
      have hr'_pos : 1 ≤ r' := by omega
      have hr'_lt_u : r' < u := by omega
      have hr'_eq : (2 * r) % u = r' := by
        have h1 : 2 * r = r' + 1 * u := by omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr'_lt_u]
      have ⟨k', hk'⟩ := ih r' hr'_lt_r hr'_pos hr'_lt_u
      refine ⟨k' + 1, ?_⟩
      have hstep : (2 ^ (k' + 1) * r) % u = (2 ^ k' * r') % u := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_mod (2 ^ k') (2 * r), hr'_eq,
            Nat.mul_mod (2 ^ k') r', Nat.mod_eq_of_lt hr'_lt_u]
      rw [hstep]
      exact hk'

/-- Theorem 1c: Stabilizer bootstrap multiplication theorem.
    If every coprime `r ∈ [1, u-1]` can be moved by some stabilizer `h` to `(h * r) % u ≤ M`,
    and `1 ≤ a`, `Nat.gcd a u = 1`, `a * M ≤ 4 * u`, then `IsStab u g a`. -/
theorem stab_bootstrap_mul {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_ge : 3 ≤ u) (M a : Nat)
    (hcover : ∀ r, 1 ≤ r → r < u → Nat.gcd r u = 1 →
      ∃ h, IsStab u g h ∧ (h * r) % u ≤ M)
    (ha1 : 1 ≤ a) (hga : Nat.gcd a u = 1) (hle : a * M ≤ 4 * u) :
    IsStab u g a := by
  have hmul_all : ∀ r, Nat.gcd r u = 1 → g ((a * r) % u) = (g (a % u) && g (r % u)) := by
    intro r hr
    let r' := r % u
    have hr'_pos : 1 ≤ r' := mod_pos_of_gcd_one (by omega) hr
    have hr'_lt : r' < u := Nat.mod_lt r (by omega)
    have hgr' : Nat.gcd r' u = 1 := by rw [gcd_mod_left]; exact hr
    have ⟨h, hh, hhr_le⟩ := hcover r' hr'_pos hr'_lt hgr'
    let r0 := (h * r') % u
    have hgr0 : Nat.gcd r0 u = 1 := by
      rw [gcd_mod_left]
      exact gcd_mul_eq_one hh.1 hgr'
    have hr0_pos : 1 ≤ r0 := mod_pos_of_gcd_one (by omega) (gcd_mul_eq_one hh.1 hgr')
    have har0_le : a * r0 ≤ 4 * u := Nat.le_trans (Nat.mul_le_mul_left a hhr_le) hle
    have hgm := hvg.g_mul a r0 ha1 hr0_pos har0_le (gcd_mul_eq_one hga hgr0)
    have hr0_g : g (r0 % u) = g (r % u) := by
      rw [Nat.mod_mod]
      have := hh.2 r' hgr'
      rw [Nat.mod_mod] at this
      exact this
    have har0_g : g ((a * r0) % u) = g ((a * r) % u) := by
      have heq : (a * r0) % u = (h * (a * r)) % u := by
        calc (a * ((h * r') % u)) % u
            = (a * (h * r')) % u := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (h * (a * r')) % u := by rw [Nat.mul_left_comm]
          _ = (h * (a * r)) % u := by
              rw [Nat.mul_mod h (a * r'), Nat.mul_mod a r', Nat.mod_mod,
                  ← Nat.mul_mod a r, ← Nat.mul_mod h (a * r)]
      rw [heq, hh.2 (a * r) (gcd_mul_eq_one hga hr)]
    rw [har0_g, hr0_g] at hgm
    exact hgm
  have hga_true : g (a % u) = true := by
    have ⟨b, _, _, hab, hgb⟩ := exists_mod_inv (by omega) hga
    have h1 := hmul_all b hgb
    rw [hab, hvg.g_one] at h1
    cases hga_val : g (a % u)
    · rw [hga_val] at h1; simp at h1
    · rfl
  refine ⟨hga, fun r hr => ?_⟩
  rw [hmul_all r hr, hga_true]
  simp

/-- Theorem 1d (part 1): For every odd `u ≥ 3`, all `1 ≤ a ≤ 8` coprime to `u` are stabilizers. -/
theorem isStab_of_le_eight {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1)
    {a : Nat} (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hga : Nat.gcd a u = 1) :
    IsStab u g a := by
  have h2 := two_isStab hvg hu_ge hu_odd
  apply stab_bootstrap_mul hvg hu_ge ((u - 1) / 2) a
  · intro r hr1 hru _
    have ⟨k, hk⟩ := coset_min_two_lt_half hu_ge hu_odd hr1 hru
    exact ⟨2 ^ k, isStab_pow h2 k, by omega⟩
  · exact ha1
  · exact hga
  · calc a * ((u - 1) / 2) ≤ 8 * ((u - 1) / 2) := Nat.mul_le_mul_right _ ha8
      _ ≤ 4 * u := by omega

/-- Theorem 1d (part 2): For every odd `u ≥ 3`, `pMin u g ≥ 11`. -/
theorem pMin_ge_11 {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1) :
    11 ≤ pMin u g := by
  let p := pMin u g
  have hp1 : 1 ≤ p := pMin_ge_one hvg
  have hgp : Nat.gcd p u = 1 := pMin_coprime hvg
  have hgf : g p = false := pMin_false hvg
  by_cases hle8 : p ≤ 8
  · have hst := isStab_of_le_eight hvg hu_ge hu_odd hp1 hle8 hgp
    have hgt := g_eq_true_of_isStab hvg hst
    rw [hgt] at hgf; cases hgf
  · by_cases hp9 : p = 9
    · have h3 : Nat.gcd 3 u = 1 := gcd_eq_one_of_mul_left (by rw [show 3 * 3 = 9 by rfl, ← hp9]; exact hgp)
      have hst3 := isStab_of_le_eight hvg hu_ge hu_odd (by omega) (by omega) h3
      have hst9 : IsStab u g 9 := by
        have := isStab_mul hst3 hst3
        simpa using this
      have hgt := g_eq_true_of_isStab hvg hst9
      rw [hp9] at hgf
      rw [hgt] at hgf; cases hgf
    · by_cases hp10 : p = 10
      · have h2 : Nat.gcd 2 u = 1 := gcd_two_of_odd hu_odd
        have h5 : Nat.gcd 5 u = 1 :=
          gcd_eq_one_of_mul_right (by rw [show 2 * 5 = 10 by rfl, ← hp10]; exact hgp)
        have hst2 := two_isStab hvg hu_ge hu_odd
        have hst5 := isStab_of_le_eight hvg hu_ge hu_odd (by omega) (by omega) h5
        have hst10 : IsStab u g 10 := by
          have := isStab_mul hst2 hst5
          simpa using this
        have hgt := g_eq_true_of_isStab hvg hst10
        rw [hp10] at hgf
        rw [hgt] at hgf; cases hgf
      · omega

/-- Primality predicate in pure Lean 4 core. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

private theorem gcd_eq_one_of_prime {u a : Nat} (hprime : IsPrime u) (ha1 : 1 ≤ a) (hau : a < u) :
    Nat.gcd a u = 1 := by
  have hdvd : Nat.gcd a u ∣ u := Nat.gcd_dvd_right a u
  cases hprime.2 (Nat.gcd a u) hdvd with
  | inl h1 => exact h1
  | inr hu =>
    have hle : u ≤ a := by
      have := Nat.gcd_dvd_left a u
      rw [hu] at this
      exact Nat.le_of_dvd (by omega) this
    omega

/-- Theorem 1e: No odd prime `u ≥ 3` admits a `ValidGlobal u g` function. -/
theorem no_solution_of_odd_prime {u : Nat} {g : Nat → Bool}
    (hu_ge : 3 ≤ u) (hprime : IsPrime u) (hvg : ValidGlobal u g) : False := by
  let p := pMin u g
  have hp1 : 1 ≤ p := pMin_ge_one hvg
  have hpu : p < u := pMin_lt hvg
  have hpf : g p = false := pMin_false hvg
  have hp2 : 2 ≤ p := by
    by_cases h1 : p = 1
    · rw [h1, hvg.g_one] at hpf; cases hpf
    · omega
  have hmod_ne : u % p ≠ 0 := by
    intro h0
    have hdvd : p ∣ u := Nat.dvd_of_mod_eq_zero h0
    cases hprime.2 p hdvd with
    | inl h => omega
    | inr h => omega
  have hmod_lt : u % p < p := Nat.mod_lt u (by omega)
  let k := u / p + 1
  have hk_lt : k < u := by
    have : u / p ≤ u / 2 := Nat.div_le_div_left hp2 (by omega)
    omega
  have hkp_eq : k * p = u + (p - u % p) := by
    have hdiv := Nat.div_add_mod u p
    have : k * p = p * (u / p) + p := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hkp_le : k * p ≤ 4 * u := by omega
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hgk : Nat.gcd k u = 1 := gcd_eq_one_of_prime hprime hk1 hk_lt
  have hgp : Nat.gcd p u = 1 := gcd_eq_one_of_prime hprime hp1 hpu
  have hmul := hvg.g_mul k p hk1 hp1 hkp_le (gcd_mul_eq_one hgk hgp)
  rw [Nat.mod_eq_of_lt hpu, hpf, Bool.and_false] at hmul
  have hkp_mod : (k * p) % u = p - u % p := by
    rw [hkp_eq, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hrem_gcd : Nat.gcd (p - u % p) u = 1 :=
    gcd_eq_one_of_prime hprime (by omega) (by omega)
  have hrem_true : g (p - u % p) = true := pMin_minimal hvg (by omega) (by omega) hrem_gcd
  rw [hkp_mod, hrem_true] at hmul
  cases hmul

/-- Theorem 1f: Closed-interval coset-minimum exclusion law.
    If `r0 ∈ [1, u-1]` is a coset minimum (`∀ h', IsStab u g h' → r0 ≤ (h' * r0) % u`),
    `IsStab u g h`, and `2 ≤ h ≤ u`, then no `k ≥ 1` satisfies both
    `k * u ≤ h * r0` and `(h - 1) * r0 ≤ k * u`. -/
theorem closed_interval_exclusion {u : Nat} {g : Nat → Bool}
    (hu_ge : 3 ≤ u) {r0 h k : Nat}
    (_hr0_pos : 1 ≤ r0) (hr0_lt : r0 < u) (hgr0 : Nat.gcd r0 u = 1)
    (hmin : ∀ h', IsStab u g h' → r0 ≤ (h' * r0) % u)
    (hh : IsStab u g h) (hh2 : 2 ≤ h) (hhu : h ≤ u)
    (_hk1 : 1 ≤ k) (hlo : k * u ≤ h * r0) (hhi : (h - 1) * r0 ≤ k * u) : False := by
  have hne_lo : k * u ≠ h * r0 := by
    intro heq
    have hdvd : u ∣ h * r0 := ⟨k, by rw [← heq, Nat.mul_comm]⟩
    have hgc : Nat.gcd (h * r0) u = 1 := gcd_mul_eq_one hh.1 hgr0
    have hu1 : u ∣ 1 := by rw [← hgc]; exact Nat.dvd_gcd hdvd (Nat.dvd_refl u)
    have hle : u ≤ 1 := Nat.le_of_dvd (by omega) hu1
    omega
  have hne_hi : (h - 1) * r0 ≠ k * u := by
    intro heq
    have hdvd : u ∣ (h - 1) * r0 := ⟨k, by rw [heq, Nat.mul_comm]⟩
    have hdvd' : u ∣ h - 1 := by
      rw [Nat.mul_comm] at hdvd
      exact dvd_of_gcd_one_dvd_mul hgr0 hdvd
    have hle : u ≤ h - 1 := Nat.le_of_dvd (by omega) hdvd'
    omega
  have hhr_sub : h * r0 - k * u < r0 := by
    have hsub : (h - 1) * r0 + r0 = h * r0 := by
      have : h - 1 + 1 = h := by omega
      calc (h - 1) * r0 + r0 = (h - 1) * r0 + 1 * r0 := by rw [Nat.one_mul]
        _ = (h - 1 + 1) * r0 := by rw [Nat.add_mul]
        _ = h * r0 := by rw [this]
    omega
  have hmod : (h * r0) % u = h * r0 - k * u := by
    have heq : h * r0 = (h * r0 - k * u) + k * u := by omega
    conv => lhs; rw [heq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hle_min := hmin h hh
  rw [hmod] at hle_min
  omega

/-- Theorem 1g (part 1): If `3 ∤ u`, every coprime residue has a stabilizer-coset representative
    `r0` satisfying `9 * r0 < 2 * u`. -/
theorem coset_min_lt_two_ninths_of_not_dvd_3 {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1) (hndvd3 : ¬ (3 ∣ u))
    {r : Nat} (_hr1 : 1 ≤ r) (_hru : r < u) (hgr : Nat.gcd r u = 1) :
    ∃ h, IsStab u g h ∧ 9 * ((h * r) % u) < 2 * u := by
  have hp11 : 11 ≤ pMin u g := pMin_ge_11 hvg hu_ge hu_odd
  have hu12 : 12 ≤ u := by have := pMin_lt hvg; omega
  have hg3 : Nat.gcd 3 u = 1 := by
    have hmod3 : u % 3 = 1 ∨ u % 3 = 2 := by
      have hne : u % 3 ≠ 0 := fun h0 => hndvd3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    rw [Nat.gcd_comm, ← gcd_mod_left]
    cases hmod3 with
    | inl h1 => rw [h1]; decide
    | inr h2 => rw [h2]; decide
  have hst2 : IsStab u g 2 := two_isStab hvg hu_ge hu_odd
  have hst3 : IsStab u g 3 := isStab_of_le_eight hvg hu_ge hu_odd (by omega) (by omega) hg3
  have hst4 : IsStab u g 4 := by simpa using isStab_mul hst2 hst2
  have hst9 : IsStab u g 9 := by simpa using isStab_mul hst3 hst3
  -- Take minimum element `r0` of the stabilizer coset of `r`
  have hex : ∃ m, ∃ h, IsStab u g h ∧ (h * r) % u = m :=
    ⟨(1 * r) % u, 1, one_isStab u g, rfl⟩
  have ⟨r0, ⟨h0, hh0, hr0_eq⟩, hr0_min⟩ := exists_min_nat (fun m => ∃ h, IsStab u g h ∧ (h * r) % u = m) hex
  have hr0_lt : r0 < u := by rw [← hr0_eq]; exact Nat.mod_lt _ (by omega)
  have hgr0 : Nat.gcd r0 u = 1 := by
    rw [← hr0_eq, gcd_mod_left]
    exact gcd_mul_eq_one hh0.1 hgr
  have hr0_pos : 1 ≤ r0 := by
    rw [← hr0_eq]
    exact mod_pos_of_gcd_one (by omega) (gcd_mul_eq_one hh0.1 hgr)
  have hmin_coset : ∀ h', IsStab u g h' → r0 ≤ (h' * r0) % u := by
    intro h' hh'
    by_cases hlt : (h' * r0) % u < r0
    · exfalso
      apply hr0_min ((h' * r0) % u) hlt
      refine ⟨h' * h0, isStab_mul hh' hh0, ?_⟩
      rw [← hr0_eq, Nat.mul_assoc]
      rw [Nat.mul_mod h' (h0 * r), Nat.mul_mod h' ((h0 * r) % u), Nat.mod_mod]
    · omega
  have h2 : 2 * r0 < u := by
    by_cases hc : u ≤ 2 * r0
    · exact False.elim (closed_interval_exclusion (k := 1) hu_ge hr0_pos hr0_lt hgr0 hmin_coset
        hst2 (by omega) (by omega) (by omega) (by omega) (by omega))
    · omega
  have h3 : 3 * r0 < u := by
    by_cases hc : u ≤ 3 * r0
    · exact False.elim (closed_interval_exclusion (k := 1) hu_ge hr0_pos hr0_lt hgr0 hmin_coset
        hst3 (by omega) (by omega) (by omega) (by omega) (by omega))
    · omega
  have h4 : 4 * r0 < u := by
    by_cases hc : u ≤ 4 * r0
    · exact False.elim (closed_interval_exclusion (k := 1) hu_ge hr0_pos hr0_lt hgr0 hmin_coset
        hst4 (by omega) (by omega) (by omega) (by omega) (by omega))
    · omega
  have h9 : 9 * r0 < 2 * u := by
    by_cases hc : 2 * u ≤ 9 * r0
    · exact False.elim (closed_interval_exclusion (k := 2) hu_ge hr0_pos hr0_lt hgr0 hmin_coset
        hst9 (by omega) (by omega) (by omega) (by omega) (by omega))
    · omega
  exact ⟨h0, hh0, by rw [hr0_eq]; exact h9⟩

/-- Theorem 1g (part 2): If `3 ∤ u`, then `pMin u g ≥ 19`. -/
theorem pMin_ge_19_of_not_dvd_3 {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1) (hndvd3 : ¬ (3 ∣ u)) :
    19 ≤ pMin u g := by
  have hstab18 : ∀ a, 1 ≤ a → a ≤ 18 → Nat.gcd a u = 1 → IsStab u g a := by
    intro a ha1 ha18 hga
    apply stab_bootstrap_mul hvg hu_ge ((2 * u - 1) / 9) a
    · intro r hr1 hru hgr
      have ⟨h, hh, hlt⟩ := coset_min_lt_two_ninths_of_not_dvd_3 hvg hu_ge hu_odd hndvd3 hr1 hru hgr
      exact ⟨h, hh, by omega⟩
    · exact ha1
    · exact hga
    · calc a * ((2 * u - 1) / 9) ≤ 18 * ((2 * u - 1) / 9) := Nat.mul_le_mul_right _ ha18
        _ ≤ 4 * u := by omega
  let p := pMin u g
  have hp1 : 1 ≤ p := pMin_ge_one hvg
  have hgp : Nat.gcd p u = 1 := pMin_coprime hvg
  have hgf : g p = false := pMin_false hvg
  by_cases hle18 : p ≤ 18
  · have hgt := g_eq_true_of_isStab hvg (hstab18 p hp1 hle18 hgp)
    rw [hgt] at hgf; cases hgf
  · omega

/-! ## Section 5: Theorem 3 — Generalized Forbidden Divisor Band -/

/-- Theorem 3: If `r ∈ [1, u-1]`, `Nat.gcd r u = 1`, `g r = false`, and `k ≤ 3`,
    then `r + k * u` has no positive divisor `d < pMin u g` with `d * pMin u g ≥ (k + 1) * u`. -/
theorem forbidden_divisor_band {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    {r k d : Nat} (hr1 : 1 ≤ r) (hru : r < u) (hgr : Nat.gcd r u = 1) (hrf : g r = false)
    (hk : k ≤ 3) (hd1 : 1 ≤ d) (hdlt : d < pMin u g)
    (hdvd : d ∣ r + k * u) (hband : (k + 1) * u ≤ d * pMin u g) : False := by
  have ⟨q, hq_eq⟩ := hdvd
  have hp_lt : pMin u g < u := pMin_lt hvg
  have hN_lt : r + k * u < (k + 1) * u := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hk4 : (k + 1) * u ≤ 4 * u := Nat.mul_le_mul_right u (by omega)
  have hN_le : d * q ≤ 4 * u := by omega
  have hq1 : 1 ≤ q := by
    by_cases h0 : q = 0
    · rw [h0, Nat.mul_zero] at hq_eq; omega
    · omega
  have hq_lt : q < pMin u g := by
    by_cases hge : pMin u g ≤ q
    · have : d * pMin u g ≤ d * q := Nat.mul_le_mul_left d hge
      omega
    · omega
  have hgcd_dq : Nat.gcd (d * q) u = 1 := by
    rw [← hq_eq, gcd_add_mul_left]
    exact hgr
  have hgd : Nat.gcd d u = 1 := gcd_eq_one_of_mul_left hgcd_dq
  have hgq : Nat.gcd q u = 1 := gcd_eq_one_of_mul_right hgcd_dq
  have hd_true : g d = true := pMin_minimal hvg hd1 hdlt hgd
  have hq_true : g q = true := pMin_minimal hvg hq1 hq_lt hgq
  have hmul := hvg.g_mul d q hd1 hq1 hN_le hgcd_dq
  rw [Nat.mod_eq_of_lt (by omega : d < u), Nat.mod_eq_of_lt (by omega : q < u),
      hd_true, hq_true] at hmul
  have hmod_dq : (d * q) % u = r := by
    rw [← hq_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hru]
  rw [hmod_dq, hrf] at hmul
  cases hmul

/-! ## Section 6: Lemma A3 — Positive-Shift 2-Forcing (No Negative Shifts) -/

/-- Universal positive-shift forcing engine:
    Using ONLY positive shifts `c * 2^a + k * u ≤ 4 * u`, if `g p = false`, `g c = true`,
    `Nat.gcd p u = 1`, `Nat.gcd c u = 1`, and `p ∣ c * 2^a + k * u`, then `False`. -/
theorem pos_shift_forcing {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1)
    {p c a k : Nat} (hp1 : 1 ≤ p) (hgp : Nat.gcd p u = 1) (hpf : g p = false)
    (hc1 : 1 ≤ c) (hgc : Nat.gcd c u = 1) (hct : g c = true)
    (hdvd : p ∣ c * 2 ^ a + k * u)
    (hle : c * 2 ^ a + k * u ≤ 4 * u) : False := by
  have ⟨q, hq_eq⟩ := hdvd
  have hpow_pos : 1 ≤ 2 ^ a := Nat.pow_pos (by omega)
  have hN_pos : 1 ≤ c * 2 ^ a + k * u := by
    have : 1 ≤ c * 2 ^ a := Nat.mul_pos hc1 hpow_pos
    omega
  have hq1 : 1 ≤ q := by
    by_cases h0 : q = 0
    · rw [h0, Nat.mul_zero] at hq_eq; omega
    · omega
  have hg2 : Nat.gcd 2 u = 1 := gcd_two_of_odd hu_odd
  have hgN : Nat.gcd (p * q) u = 1 := by
    rw [← hq_eq, gcd_add_mul_left]
    exact gcd_mul_eq_one hgc (gcd_pow_eq_one a hg2)
  have hmul := hvg.g_mul p q hp1 hq1 (by rw [← hq_eq]; exact hle) hgN
  rw [hvg.g_periodic p hgp, hpf, Bool.false_and] at hmul
  have hmod_pq : (p * q) % u = (2 ^ a * c) % u := by
    rw [← hq_eq, Nat.add_mul_mod_self_right, Nat.mul_comm]
  have hst2a : IsStab u g (2 ^ a) := isStab_pow (two_isStab hvg hu_ge hu_odd) a
  have htrue : g ((2 ^ a * c) % u) = true := by
    rw [hst2a.2 c hgc, hvg.g_periodic c hgc, hct]
  rw [hmod_pq, htrue] at hmul
  cases hmul

/-- Kernel-reducible checker for a complete residue table `1 .. n`. -/
def checkWitnessTable (p c uMin : Nat) (tbl : Nat → Nat × Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    let ak := tbl (r + 1)
    let a := ak.1
    let k := ak.2
    (decide (1 ≤ k) && decide (k ≤ 3) &&
      ((c * (2 ^ a % p) + k * (r + 1)) % p == 0) &&
      decide (c * 2 ^ a ≤ (4 - k) * uMin)) &&
    checkWitnessTable p c uMin tbl r

private theorem checkWitnessTable_sound (p c uMin : Nat) (tbl : Nat → Nat × Nat) :
    ∀ n, checkWitnessTable p c uMin tbl n = true →
      ∀ r, 1 ≤ r → r ≤ n →
        let a := (tbl r).1
        let k := (tbl r).2
        1 ≤ k ∧ k ≤ 3 ∧ (c * (2 ^ a % p) + k * r) % p = 0 ∧ c * 2 ^ a ≤ (4 - k) * uMin := by
  intro n
  induction n with
  | zero =>
    intro _ r hr1 hr0
    omega
  | succ n ih =>
    intro h r hr1 hrle
    dsimp only [checkWitnessTable] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_cases heq : r = n + 1
    · subst heq
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · exact ih h.2 r hr1 (by omega)

/-- Kernel-reducible checker for a specific residue list (used for `p = 23`). -/
def checkWitnessList (p c uMin : Nat) (tbl : Nat → Nat × Nat) : List Nat → Bool
  | [] => true
  | r :: rs =>
    let ak := tbl r
    let a := ak.1
    let k := ak.2
    (decide (1 ≤ k) && decide (k ≤ 3) &&
      ((c * (2 ^ a % p) + k * r) % p == 0) &&
      decide (c * 2 ^ a ≤ (4 - k) * uMin)) &&
    checkWitnessList p c uMin tbl rs

private theorem checkWitnessList_sound (p c uMin : Nat) (tbl : Nat → Nat × Nat) :
    ∀ rs, checkWitnessList p c uMin tbl rs = true →
      ∀ r, r ∈ rs →
        let a := (tbl r).1
        let k := (tbl r).2
        1 ≤ k ∧ k ≤ 3 ∧ (c * (2 ^ a % p) + k * r) % p = 0 ∧ c * 2 ^ a ≤ (4 - k) * uMin := by
  intro rs
  induction rs with
  | nil =>
    intro _ r hr
    cases hr
  | cons x xs ih =>
    intro h r hr
    dsimp only [checkWitnessList] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases hr with
    | head => exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    | tail _ hmem => exact ih h.2 r hmem

private theorem dvd_of_mod_witness {p c a k u : Nat}
    (hmod : (c * (2 ^ a % p) + k * (u % p)) % p = 0) :
    p ∣ c * 2 ^ a + k * u := by
  apply Nat.dvd_of_mod_eq_zero
  have h1 : (c * 2 ^ a + k * u) % p = (c * (2 ^ a % p) + k * (u % p)) % p := by
    rw [Nat.add_mod, Nat.mul_mod c (2 ^ a), Nat.mul_mod k u,
        Nat.add_mod (c * (2 ^ a % p)), Nat.mul_mod c (2 ^ a % p), Nat.mod_mod,
        Nat.mul_mod k (u % p), Nat.mod_mod]
  rw [h1, hmod]

private theorem pMin_ne_of_full_table {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_ge : 3 ≤ u) (hu_odd : u % 2 = 1)
    (p uMin : Nat) (hp2 : 2 ≤ p) (huMin : uMin ≤ u)
    (tbl : Nat → Nat × Nat)
    (hcheck : checkWitnessTable p 1 uMin tbl (p - 1) = true) :
    pMin u g ≠ p := by
  intro hp_eq
  have hgp : Nat.gcd p u = 1 := by rw [← hp_eq]; exact pMin_coprime hvg
  have hpf : g p = false := by rw [← hp_eq]; exact pMin_false hvg
  have hr_pos : 1 ≤ u % p := by
    rw [Nat.gcd_comm] at hgp
    exact mod_pos_of_gcd_one hp2 hgp
  have hr_lt : u % p ≤ p - 1 := by
    have := Nat.mod_lt u (by omega : 0 < p)
    omega
  have hw := checkWitnessTable_sound p 1 uMin tbl (p - 1) hcheck (u % p) hr_pos hr_lt
  let a := (tbl (u % p)).1
  let k := (tbl (u % p)).2
  have hk1 : 1 ≤ k := hw.1
  have hk3 : k ≤ 3 := hw.2.1
  have hdvd : p ∣ 1 * 2 ^ a + k * u := dvd_of_mod_witness hw.2.2.1
  have hle : 1 * 2 ^ a + k * u ≤ 4 * u := by
    have hmul : (4 - k) * uMin ≤ (4 - k) * u := Nat.mul_le_mul_left (4 - k) huMin
    have hpow : 1 * 2 ^ a ≤ (4 - k) * uMin := hw.2.2.2
    have h4k : (4 - k) * u + k * u = 4 * u := by
      rw [← Nat.add_mul, show 4 - k + k = 4 by omega]
    omega
  exact pos_shift_forcing hvg hu_ge hu_odd (by omega) hgp hpf
    (by omega) (by simp) hvg.g_one hdvd hle

/-! ### Witness Tables for `p ∈ {11, 13, 17, 19, 29}` -/

private def tbl11 : Nat → Nat × Nat
  | 1 => (3, 3) | 2 => (4, 3) | 3 => (1, 3) | 4 => (5, 3) | 5 => (0, 2)
  | 6 => (2, 3) | 7 => (0, 3) | 8 => (6, 3) | 9 => (1, 1) | 10 => (0, 1)
  | _ => (0, 1)

private def tbl13 : Nat → Nat × Nat
  | 1 => (6, 1) | 2 => (7, 1) | 3 => (2, 3) | 4 => (0, 3) | 5 => (3, 1)
  | 6 => (0, 2) | 7 => (5, 1) | 8 => (1, 3) | 9 => (2, 1) | 10 => (4, 1)
  | 11 => (1, 1) | 12 => (0, 1) | _ => (0, 1)

private def tbl17 : Nat → Nat × Nat
  | 1 => (4, 1) | 2 => (5, 1) | 3 => (3, 3) | 4 => (6, 1) | 5 => (1, 3)
  | 6 => (4, 3) | 7 => (6, 3) | 8 => (0, 2) | 9 => (3, 1) | 10 => (2, 3)
  | 11 => (0, 3) | 12 => (5, 3) | 13 => (2, 1) | 14 => (7, 3) | 15 => (1, 1)
  | 16 => (0, 1) | _ => (0, 1)

private def tbl19 : Nat → Nat × Nat
  | 1 => (4, 3) | 2 => (5, 3) | 3 => (4, 1) | 4 => (6, 3) | 5 => (2, 3)
  | 6 => (0, 3) | 7 => (10, 3) | 8 => (7, 3) | 9 => (0, 2) | 10 => (3, 3)
  | 11 => (3, 1) | 12 => (1, 3) | 13 => (9, 3) | 14 => (11, 3) | 15 => (2, 1)
  | 16 => (8, 3) | 17 => (1, 1) | 18 => (0, 1) | _ => (0, 1)

private def tbl29 : Nat → Nat × Nat
  | 1 => (14, 1) | 2 => (15, 1) | 3 => (19, 1) | 4 => (16, 1) | 5 => (8, 1)
  | 6 => (20, 1) | 7 => (3, 3) | 8 => (17, 1) | 9 => (1, 3) | 10 => (9, 1)
  | 11 => (11, 1) | 12 => (21, 1) | 13 => (4, 1) | 14 => (0, 2) | 15 => (13, 1)
  | 16 => (18, 1) | 17 => (7, 1) | 18 => (2, 3) | 19 => (0, 3) | 20 => (10, 1)
  | 21 => (3, 1) | 22 => (12, 1) | 23 => (6, 1) | 24 => (22, 1) | 25 => (2, 1)
  | 26 => (5, 1) | 27 => (1, 1) | 28 => (0, 1) | _ => (0, 1)

private theorem check_tbl11 : checkWitnessTable 11 1 64 tbl11 10 = true := by decide
private theorem check_tbl13 : checkWitnessTable 13 1 43 tbl13 12 = true := by decide
private theorem check_tbl17 : checkWitnessTable 17 1 128 tbl17 16 = true := by decide
private theorem check_tbl19 : checkWitnessTable 19 1 2048 tbl19 18 = true := by decide
private theorem check_tbl29 : checkWitnessTable 29 1 1398102 tbl29 28 = true := by decide

/-- Lemma A3 (`p = 11`): For odd `u ≥ 64`, `pMin u g ≠ 11`. -/
theorem pMin_ne_11 {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_odd : u % 2 = 1) (hu64 : 64 ≤ u) : pMin u g ≠ 11 :=
  pMin_ne_of_full_table hvg (by omega) hu_odd 11 64 (by omega) hu64 tbl11 check_tbl11

/-- Lemma A3 (`p = 13`): For odd `u ≥ 43`, `pMin u g ≠ 13`. -/
theorem pMin_ne_13 {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_odd : u % 2 = 1) (hu43 : 43 ≤ u) : pMin u g ≠ 13 :=
  pMin_ne_of_full_table hvg (by omega) hu_odd 13 43 (by omega) hu43 tbl13 check_tbl13

/-- Lemma A3 (`p = 17`): For odd `u ≥ 128`, `pMin u g ≠ 17`. -/
theorem pMin_ne_17 {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_odd : u % 2 = 1) (hu128 : 128 ≤ u) : pMin u g ≠ 17 :=
  pMin_ne_of_full_table hvg (by omega) hu_odd 17 128 (by omega) hu128 tbl17 check_tbl17

/-- Lemma A3 (`p = 19`): For odd `u ≥ 2048`, `pMin u g ≠ 19`. -/
theorem pMin_ne_19 {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_odd : u % 2 = 1) (hu2048 : 2048 ≤ u) : pMin u g ≠ 19 :=
  pMin_ne_of_full_table hvg (by omega) hu_odd 19 2048 (by omega) hu2048 tbl19 check_tbl19

/-- Lemma A3 (`p = 29`): For odd `u ≥ 1398102`, `pMin u g ≠ 29`. -/
theorem pMin_ne_29 {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_odd : u % 2 = 1) (hu29 : 1398102 ≤ u) : pMin u g ≠ 29 :=
  pMin_ne_of_full_table hvg (by omega) hu_odd 29 1398102 (by omega) hu29 tbl29 check_tbl29

/-! ### Lemma A3 for `p = 23`: `QNR_23` and `q ∈ {5, 7, 11, 17, 19}` -/

/-- Quadratic non-residues modulo 23. -/
def QNR23 : List Nat := [5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22]

/-- Quadratic residues modulo 23. -/
def QR23 : List Nat := [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18]

private def tbl23_qnr : Nat → Nat × Nat
  | 5 => (3, 3) | 7 => (1, 3) | 10 => (4, 3) | 11 => (0, 2) | 14 => (2, 3)
  | 15 => (0, 3) | 17 => (6, 3) | 19 => (2, 1) | 20 => (5, 3) | 21 => (1, 1)
  | 22 => (0, 1) | _ => (0, 1)

private def tbl23_q5 : Nat → Nat × Nat
  | 1 => (2, 3) | 2 => (3, 3) | 3 => (2, 1) | 4 => (4, 3) | 6 => (0, 3)
  | 8 => (5, 3) | 9 => (0, 2) | 12 => (1, 3) | 13 => (1, 1) | 16 => (6, 3)
  | 18 => (0, 1) | _ => (0, 1)

private def tbl23_q7 : Nat → Nat × Nat
  | 1 => (4, 3) | 2 => (5, 3) | 3 => (1, 3) | 4 => (6, 3) | 6 => (2, 3)
  | 8 => (0, 2) | 9 => (1, 1) | 12 => (3, 3) | 13 => (0, 3) | 16 => (0, 1)
  | 18 => (2, 1) | _ => (0, 1)

private def tbl23_q11 : Nat → Nat × Nat
  | 1 => (1, 1) | 2 => (2, 1) | 3 => (6, 3) | 4 => (0, 3) | 6 => (0, 2)
  | 8 => (1, 3) | 9 => (3, 3) | 12 => (0, 1) | 13 => (5, 3) | 16 => (2, 3)
  | 18 => (4, 3) | _ => (0, 1)

private def tbl23_q17 : Nat → Nat × Nat
  | 1 => (2, 1) | 2 => (0, 3) | 3 => (0, 2) | 4 => (1, 3) | 6 => (0, 1)
  | 8 => (2, 3) | 9 => (4, 3) | 12 => (1, 1) | 13 => (6, 3) | 16 => (3, 3)
  | 18 => (5, 3) | _ => (0, 1)

private def tbl23_q19 : Nat → Nat × Nat
  | 1 => (6, 3) | 2 => (0, 2) | 3 => (3, 3) | 4 => (0, 1) | 6 => (4, 3)
  | 8 => (1, 1) | 9 => (0, 3) | 12 => (5, 3) | 13 => (2, 3) | 16 => (2, 1)
  | 18 => (1, 3) | _ => (0, 1)

private theorem check_tbl23_qnr : checkWitnessList 23 1 64 tbl23_qnr QNR23 = true := by decide
private theorem check_tbl23_q5  : checkWitnessList 23 5 320 tbl23_q5 QR23 = true := by decide
private theorem check_tbl23_q7  : checkWitnessList 23 7 448 tbl23_q7 QR23 = true := by decide
private theorem check_tbl23_q11 : checkWitnessList 23 11 704 tbl23_q11 QR23 = true := by decide
private theorem check_tbl23_q17 : checkWitnessList 23 17 1088 tbl23_q17 QR23 = true := by decide
private theorem check_tbl23_q19 : checkWitnessList 23 19 1216 tbl23_q19 QR23 = true := by decide

private theorem mod23_mem_qr_or_qnr {r : Nat} (hr1 : 1 ≤ r) (hr22 : r ≤ 22) :
    r ∈ QR23 ∨ r ∈ QNR23 := by
  have h : ∀ n, n < 23 → 1 ≤ n → (n ∈ QR23 ∨ n ∈ QNR23) := by decide
  exact h r (by omega) hr1

/-- Lemma A3 (`p = 23`, `QNR_23` branch):
    If `u ≥ 64` is odd and `u % 23 ∈ QNR23`, then `pMin u g ≠ 23`. -/
theorem pMin_ne_23_of_qnr {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_odd : u % 2 = 1) (hu64 : 64 ≤ u) (hqnr : u % 23 ∈ QNR23) :
    pMin u g ≠ 23 := by
  intro hp_eq
  have hgp : Nat.gcd 23 u = 1 := by rw [← hp_eq]; exact pMin_coprime hvg
  have hpf : g 23 = false := by rw [← hp_eq]; exact pMin_false hvg
  have hw := checkWitnessList_sound 23 1 64 tbl23_qnr QNR23 check_tbl23_qnr (u % 23) hqnr
  let a := (tbl23_qnr (u % 23)).1
  let k := (tbl23_qnr (u % 23)).2
  have hk3 : k ≤ 3 := hw.2.1
  have hdvd : 23 ∣ 1 * 2 ^ a + k * u := dvd_of_mod_witness hw.2.2.1
  have hle : 1 * 2 ^ a + k * u ≤ 4 * u := by
    have hpow : 1 * 2 ^ a ≤ (4 - k) * 64 := hw.2.2.2
    have hmul : (4 - k) * 64 ≤ (4 - k) * u := Nat.mul_le_mul_left (4 - k) hu64
    have h4k : (4 - k) * u + k * u = 4 * u := by
      rw [← Nat.add_mul, show 4 - k + k = 4 by omega]
    omega
  exact pos_shift_forcing hvg (by omega) hu_odd (by omega) hgp hpf
    (by omega) (by simp) hvg.g_one hdvd hle

private theorem pMin_ne_23_of_q_aux {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_odd : u % 2 = 1) (hu1216 : 1216 ≤ u)
    (q uMin : Nat) (hq1 : 1 ≤ q) (hq23 : q < 23) (huMin_le : uMin ≤ 1216)
    (hgq : Nat.gcd q u = 1) (tbl : Nat → Nat × Nat)
    (hcheck : checkWitnessList 23 q uMin tbl QR23 = true) :
    pMin u g ≠ 23 := by
  intro hp_eq
  have hgp : Nat.gcd 23 u = 1 := by rw [← hp_eq]; exact pMin_coprime hvg
  have hpf : g 23 = false := by rw [← hp_eq]; exact pMin_false hvg
  have hr_pos : 1 ≤ u % 23 := by
    rw [Nat.gcd_comm] at hgp
    exact mod_pos_of_gcd_one (by omega) hgp
  have hr_le : u % 23 ≤ 22 := by
    have := Nat.mod_lt u (by omega : 0 < 23)
    omega
  cases mod23_mem_qr_or_qnr hr_pos hr_le with
  | inr hqnr =>
    exact pMin_ne_23_of_qnr hvg hu_odd (by omega) hqnr hp_eq
  | inl hqr =>
    have hqt : g q = true := pMin_minimal hvg hq1 (by omega) hgq
    have hw := checkWitnessList_sound 23 q uMin tbl QR23 hcheck (u % 23) hqr
    let a := (tbl (u % 23)).1
    let k := (tbl (u % 23)).2
    have hk3 : k ≤ 3 := hw.2.1
    have hdvd : 23 ∣ q * 2 ^ a + k * u := dvd_of_mod_witness hw.2.2.1
    have hle : q * 2 ^ a + k * u ≤ 4 * u := by
      have hpow : q * 2 ^ a ≤ (4 - k) * uMin := hw.2.2.2
      have hmul : (4 - k) * uMin ≤ (4 - k) * u := Nat.mul_le_mul_left (4 - k) (by omega)
      have h4k : (4 - k) * u + k * u = 4 * u := by
        rw [← Nat.add_mul, show 4 - k + k = 4 by omega]
      omega
    exact pos_shift_forcing hvg (by omega) hu_odd (by omega) hgp hpf
      hq1 hgq hqt hdvd hle

private theorem gcd_eq_one_of_prime_not_dvd {q u : Nat} (hq : IsPrime q) (hndvd : ¬ (q ∣ u)) :
    Nat.gcd q u = 1 := by
  cases hq.2 (Nat.gcd q u) (Nat.gcd_dvd_left q u) with
  | inl h1 => exact h1
  | inr hqeq =>
    exfalso
    apply hndvd
    rw [← hqeq]
    exact Nat.gcd_dvd_right q u

private theorem isPrime_5  : IsPrime 5  := ⟨by omega, fun d hd => by
  have hle : d ≤ 5 := Nat.le_of_dvd (by omega) hd
  have : ∀ x, x ≤ 5 → x ∣ 5 → x = 1 ∨ x = 5 := by decide
  exact this d hle hd⟩

private theorem isPrime_7  : IsPrime 7  := ⟨by omega, fun d hd => by
  have hle : d ≤ 7 := Nat.le_of_dvd (by omega) hd
  have : ∀ x, x ≤ 7 → x ∣ 7 → x = 1 ∨ x = 7 := by decide
  exact this d hle hd⟩

private theorem isPrime_11 : IsPrime 11 := ⟨by omega, fun d hd => by
  have hle : d ≤ 11 := Nat.le_of_dvd (by omega) hd
  have : ∀ x, x ≤ 11 → x ∣ 11 → x = 1 ∨ x = 11 := by decide
  exact this d hle hd⟩

private theorem isPrime_17 : IsPrime 17 := ⟨by omega, fun d hd => by
  have hle : d ≤ 17 := Nat.le_of_dvd (by omega) hd
  have : ∀ x, x ≤ 17 → x ∣ 17 → x = 1 ∨ x = 17 := by decide
  exact this d hle hd⟩

private theorem isPrime_19 : IsPrime 19 := ⟨by omega, fun d hd => by
  have hle : d ≤ 19 := Nat.le_of_dvd (by omega) hd
  have : ∀ x, x ≤ 19 → x ∣ 19 → x = 1 ∨ x = 19 := by decide
  exact this d hle hd⟩

/-- Lemma A3 (`p = 23`, non-dividing small QNR prime branch):
    If `u ≥ 1216` is odd and some `q ∈ {5, 7, 11, 17, 19}` does not divide `u`,
    then `pMin u g ≠ 23`. -/
theorem pMin_ne_23_of_not_dvd_q {u : Nat} {g : Nat → Bool} (hvg : ValidGlobal u g)
    (hu_odd : u % 2 = 1) (hu1216 : 1216 ≤ u)
    (hq : ¬ (5 ∣ u) ∨ ¬ (7 ∣ u) ∨ ¬ (11 ∣ u) ∨ ¬ (17 ∣ u) ∨ ¬ (19 ∣ u)) :
    pMin u g ≠ 23 := by
  cases hq with
  | inl h5 =>
    exact pMin_ne_23_of_q_aux hvg hu_odd hu1216 5 320 (by omega) (by omega) (by omega)
      (gcd_eq_one_of_prime_not_dvd isPrime_5 h5) tbl23_q5 check_tbl23_q5
  | inr hrest =>
    cases hrest with
    | inl h7 =>
      exact pMin_ne_23_of_q_aux hvg hu_odd hu1216 7 448 (by omega) (by omega) (by omega)
        (gcd_eq_one_of_prime_not_dvd isPrime_7 h7) tbl23_q7 check_tbl23_q7
    | inr hrest2 =>
      cases hrest2 with
      | inl h11 =>
        exact pMin_ne_23_of_q_aux hvg hu_odd hu1216 11 704 (by omega) (by omega) (by omega)
          (gcd_eq_one_of_prime_not_dvd isPrime_11 h11) tbl23_q11 check_tbl23_q11
      | inr hrest3 =>
        cases hrest3 with
        | inl h17 =>
          exact pMin_ne_23_of_q_aux hvg hu_odd hu1216 17 1088 (by omega) (by omega) (by omega)
            (gcd_eq_one_of_prime_not_dvd isPrime_17 h17) tbl23_q17 check_tbl23_q17
        | inr h19 =>
          exact pMin_ne_23_of_q_aux hvg hu_odd hu1216 19 1216 (by omega) (by omega) (by omega)
            (gcd_eq_one_of_prime_not_dvd isPrime_19 h19) tbl23_q19 check_tbl23_q19

/-! ## Section 7: Axiom Audit -/

#print axioms two_isStab
#print axioms coset_min_two_lt_half
#print axioms stab_bootstrap_mul
#print axioms pMin_ge_11
#print axioms no_solution_of_odd_prime
#print axioms closed_interval_exclusion
#print axioms pMin_ge_19_of_not_dvd_3
#print axioms forbidden_divisor_band
#print axioms pMin_ne_11
#print axioms pMin_ne_13
#print axioms pMin_ne_17
#print axioms pMin_ne_19
#print axioms pMin_ne_29
#print axioms pMin_ne_23_of_qnr
#print axioms pMin_ne_23_of_not_dvd_q

end MO516491.GlobalBootstrap
