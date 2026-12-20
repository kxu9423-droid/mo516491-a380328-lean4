/-
  MO #516491 — Task E Pure Lean 4.36.0 Formalization:
  Midscale Doubling Cascade, Complete Odd-Prime Closure, Diagonal Rigidity Breaking,
  Coprime Squarefree Smooth Product Injection, and Positive Super-Eigenvector Entropy Bound.

  Zero Mathlib, zero external imports, zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

namespace MO516491.MidscaleDoublingClosure

/-! ## Section 1: Core Definitions and Basic Arithmetic Helpers -/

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

private theorem mul_mod_right_eq (a x u : Nat) : (a * (x % u)) % u = (a * x) % u := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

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

/-! ## Section 2: Stabilizer Closure & 4-Lift Stabilizer Criterion (Theorem E1) -/

theorem one_in_stab {u : Nat} {g : Nat → Bool} : InStab u g 1 := by
  refine ⟨Nat.coprime_one_left u, ?_⟩
  intro x _
  simp

theorem mul_in_stab {u : Nat} {g : Nat → Bool} {a b : Nat}
    (ha : InStab u g a) (hb : InStab u g b) : InStab u g (a * b) := by
  refine ⟨Nat.Coprime.mul_left ha.1 hb.1, ?_⟩
  intro x hx
  rw [Nat.mul_assoc, ha.2 (b * x) (Nat.Coprime.mul_left hb.1 hx), hb.2 x hx]

theorem pow_in_stab {u : Nat} {g : Nat → Bool} {a : Nat}
    (ha : InStab u g a) : ∀ k, InStab u g (a ^ k)
  | 0 => one_in_stab
  | k + 1 => by
    rw [Nat.pow_succ]
    exact mul_in_stab (pow_in_stab ha k) ha

theorem g_true_of_in_stab {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {a : Nat} (ha : InStab u g a) : g a = true := by
  have h := ha.2 1 (Nat.coprime_one_left u)
  rw [Nat.mul_one, hw.g_one] at h
  exact h

/-- `g(2) = true` is a logical consequence of `IsValidWitness`. -/
theorem g_two_true {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g) :
    g 2 = true := by
  have hu3 := hw.u_ge_three
  have hodd := hw.u_odd
  let r := (u + 1) / 2
  have h2r : 2 * r = u + 1 := by omega
  have hr_ge1 : 1 ≤ r := by omega
  have h2r_mod : (2 * r) % u = 1 % u := by
    rw [h2r, Nat.add_mod_left]
  have hcop2r : Nat.Coprime (2 * r) u :=
    coprime_of_mod_eq h2r_mod.symm (Nat.coprime_one_left u)
  have hcop2 : Nat.Coprime 2 u := (Nat.coprime_mul_iff_left.mp hcop2r).1
  have hcopr : Nat.Coprime r u := (Nat.coprime_mul_iff_left.mp hcop2r).2
  have hmul := hw.g_mul_window 2 r hcop2 hcopr (by omega) hr_ge1 (by omega)
  have hper := hw.g_periodic (2 * r) 1 hcop2r h2r_mod
  rw [hw.g_one] at hper
  rw [hper] at hmul
  cases hg2 : g 2
  · rw [hg2] at hmul; simp at hmul
  · rfl

/-- `2` always belongs to the stabilizer subgroup `H = Stab_G(C)`. -/
theorem two_in_stab {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g) :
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
  have hmod2x : (2 * x) % u = (2 * r) % u := (mul_mod_right_eq 2 x u).symm
  have h1 := hw.g_periodic (2 * x) (2 * r) (Nat.Coprime.mul_left hcop2 hx) hmod2x
  have h2 := hw.g_periodic r x hr_cop (Nat.mod_mod x u)
  rw [h1, hmul, h2]

/-- Doubling any `y ∈ (0, u)` eventually lands in `(u/2, u)` when `u ≥ 3` is odd. -/
private theorem exists_pow_two_in_upper_half {u : Nat} (_hu : 3 ≤ u) (hodd : u % 2 = 1) :
    ∀ k y, 0 < y → y < u → u - y ≤ k →
      ∃ j, u < 2 * (2 ^ j * y) ∧ 2 ^ j * y < u := by
  intro k
  induction k with
  | zero =>
    intro y hy hlt hle
    omega
  | succ k ih =>
    intro y hy hlt hle
    by_cases hbig : u < 2 * y
    · exact ⟨0, by simpa using hbig, by simpa using hlt⟩
    · have h2y_lt : 2 * y < u := by omega
      have ⟨j, hj1, hj2⟩ := ih (2 * y) (by omega) h2y_lt (by omega)
      refine ⟨j + 1, ?_, ?_⟩
      · have : 2 ^ (j + 1) * y = 2 ^ j * (2 * y) := by
          rw [Nat.pow_succ]; ac_rfl
        omega
      · have : 2 ^ (j + 1) * y = 2 ^ j * (2 * y) := by
          rw [Nat.pow_succ]; ac_rfl
        omega

/-- Since `2 ∈ H`, every coset `xH` has a representative in `(0, (u - 1) / 2]`. -/
theorem coset_min_le_half_of_two_in_stab {u : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (x : Nat) (hx : Nat.Coprime x u) :
    ∃ h, InStab u g h ∧ 0 < (h * x) % u ∧ (h * x) % u ≤ (u - 1) / 2 := by
  have hu3 := hw.u_ge_three
  have hodd := hw.u_odd
  let r := x % u
  have hr_pos : 0 < r := mod_pos_of_coprime (by omega) hx
  have hr_lt : r < u := Nat.mod_lt x (by omega)
  by_cases hle : r ≤ (u - 1) / 2
  · refine ⟨1, one_in_stab, ?_, ?_⟩
    · simpa [r] using hr_pos
    · simpa [r] using hle
  · let y := u - r
    have hy_pos : 0 < y := by omega
    have hy_lt : y < u := by omega
    have ⟨j, hj1, hj2⟩ := exists_pow_two_in_upper_half hu3 hodd (u - y) y hy_pos hy_lt (Nat.le_refl _)
    have hmod : (2 ^ j * x) % u = u - 2 ^ j * y := by
      rw [← mul_mod_right_eq (2 ^ j) x u]
      have hsum : 2 ^ j * r + 2 ^ j * y = 2 ^ j * u := by
        rw [← Nat.mul_add, show r + y = u by omega]
      have hpow_ge1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
      have hge_u : u ≤ 2 ^ j * u := Nat.le_mul_of_pos_left u hpow_ge1
      have hmul_sub : (2 ^ j - 1) * u = 2 ^ j * u - u := by
        rw [Nat.sub_mul, Nat.one_mul]
      have hsum2 : 2 ^ j * r = (u - 2 ^ j * y) + (2 ^ j - 1) * u := by omega
      rw [hsum2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨2 ^ j, pow_in_stab (two_in_stab hw) j, by rw [hmod]; omega, by rw [hmod]; omega⟩

/-- **4-Lift Stabilizer Lifting Criterion (Sub-lemma 1a)**:
    If every coset `xH` has a representative in `(0, M]` and `a * M < 4u` with `gcd(a, u) = 1`,
    then `a ∈ H`. -/
theorem in_stab_of_mul_M_lt_four_u {u M a : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g)
    (hM : ∀ x, Nat.Coprime x u → ∃ h, InStab u g h ∧ 0 < (h * x) % u ∧ (h * x) % u ≤ M)
    (ha_cop : Nat.Coprime a u) (ha_pos : 1 ≤ a) (haM : a * M < 4 * u) :
    InStab u g a := by
  have hu3 := hw.u_ge_three
  -- Step 1: prove `g a = true` using the coset of `a⁻¹ mod u`.
  have hga : g a = true := by
    have ⟨aInv, haInv_cop, haInv_mod⟩ := exists_mod_inv (by omega) ha_cop
    have ⟨h, hh_stab, hr_pos, hr_le⟩ := hM aInv haInv_cop
    let r := (h * aInv) % u
    have hr_cop : Nat.Coprime r u := coprime_mod_self (Nat.Coprime.mul_left hh_stab.1 haInv_cop)
    have har_le : a * r ≤ 4 * u := by
      have : a * r ≤ a * M := Nat.mul_le_mul_left a hr_le
      omega
    have hmul := hw.g_mul_window a r ha_cop hr_cop ha_pos hr_pos har_le
    have har_mod : (a * r) % u = h % u := by
      dsimp only [r]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hre : a * (h * aInv) = h * (a * aInv) := by ac_rfl
      rw [hre, Nat.mul_mod, haInv_mod, Nat.mul_one, Nat.mod_mod]
    have hper := hw.g_periodic (a * r) h (Nat.Coprime.mul_left ha_cop hr_cop) har_mod
    rw [g_true_of_in_stab hw hh_stab] at hper
    rw [hper] at hmul
    cases hga_val : g a
    · rw [hga_val] at hmul; simp at hmul
    · rfl
  -- Step 2: prove `g (a * x) = g x` for every `x` coprime to `u`.
  refine ⟨ha_cop, ?_⟩
  intro x hx
  have ⟨h, hh_stab, hr_pos, hr_le⟩ := hM x hx
  let r := (h * x) % u
  have hr_cop : Nat.Coprime r u := coprime_mod_self (Nat.Coprime.mul_left hh_stab.1 hx)
  have har_le : a * r ≤ 4 * u := by
    have : a * r ≤ a * M := Nat.mul_le_mul_left a hr_le
    omega
  have hmul := hw.g_mul_window a r ha_cop hr_cop ha_pos hr_pos har_le
  rw [hga, Bool.true_and] at hmul
  have har_mod : (a * r) % u = (h * (a * x)) % u := by
    dsimp only [r]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hre : a * (h * x) = h * (a * x) := by ac_rfl
    rw [hre]
  have h1 := hw.g_periodic (a * r) (h * (a * x)) (Nat.Coprime.mul_left ha_cop hr_cop) har_mod
  have h2 := hh_stab.2 (a * x) (Nat.Coprime.mul_left ha_cop hx)
  have h3 := hw.g_periodic r (h * x) hr_cop (Nat.mod_mod (h * x) u)
  have h4 := hh_stab.2 x hx
  rw [← h2, ← h1, hmul, h3, h4]

/-- **Sub-lemma 1b**: All integers `a ∈ [1, 8]` coprime to `u` lie in `H = Stab_G(C)`. -/
theorem small_coprime_in_stab {u a : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (ha_cop : Nat.Coprime a u) (ha_pos : 1 ≤ a) (ha_le : a ≤ 8) :
    InStab u g a := by
  have hu3 := hw.u_ge_three
  have hodd := hw.u_odd
  apply in_stab_of_mul_M_lt_four_u hw (coset_min_le_half_of_two_in_stab hw) ha_cop ha_pos
  have h1 : a * ((u - 1) / 2) ≤ 8 * ((u - 1) / 2) := Nat.mul_le_mul_right _ ha_le
  omega

/-- **Sub-lemma 1c (4-Lift Divisor Duality)**:
    For `q ≥ 1` coprime to `u` and any `x` coprime to `u`,
    `∃ h ∈ H, ∃ k < 4, q ∣ ((h * x) % u + k * u)`
    is equivalent to `∃ h ∈ H, q * ((h * q⁻¹ * x) % u) < 4 * u` (stated via `q * r' ≡ h * x`). -/
theorem four_lift_divisor_duality {u q x : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (_hq_pos : 1 ≤ q) (_hq_cop : Nat.Coprime q u)
    (hx : Nat.Coprime x u) :
    (∃ h, InStab u g h ∧ ∃ k, k < 4 ∧ q ∣ ((h * x) % u + k * u)) ↔
    (∃ h, InStab u g h ∧ ∃ r', 0 < r' ∧ q * r' < 4 * u ∧ (q * r') % u = (h * x) % u) := by
  have hu3 := hw.u_ge_three
  constructor
  · rintro ⟨h, hh, k, hk, m, hm⟩
    have hr_pos : 0 < (h * x) % u :=
      mod_pos_of_coprime (by omega) (Nat.Coprime.mul_left hh.1 hx)
    have hr_lt : (h * x) % u < u := Nat.mod_lt _ (by omega)
    have hm_pos : 0 < m := by
      by_cases h0 : m = 0
      · rw [h0, Nat.mul_zero] at hm; omega
      · omega
    have hk_le : k * u ≤ 3 * u := Nat.mul_le_mul_right u (by omega)
    have hqm_lt : q * m < 4 * u := by omega
    have hmod : (q * m) % u = (h * x) % u := by
      rw [← hm, Nat.add_mul_mod_self_right, Nat.mod_mod]
    exact ⟨h, hh, m, hm_pos, hqm_lt, hmod⟩
  · rintro ⟨h, hh, r', hr'_pos, hqr_lt, hmod⟩
    let k := (q * r') / u
    have hk_lt : k < 4 := by
      dsimp only [k]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm u 4]; exact hqr_lt)
    have hdiv : q * r' = (q * r') % u + k * u := by
      dsimp only [k]
      have := Nat.div_add_mod (q * r') u
      rw [Nat.mul_comm] at this
      omega
    rw [hmod] at hdiv
    exact ⟨h, hh, k, hk_lt, r', hdiv.symm⟩

/-! ## Section 3: Smooth-Dirichlet Doubling Cascade & Full Odd-Prime Theorem (Theorems E2–E4) -/

/-- Pure-core pigeonhole principle on `Fin (n + 1) → Fin n`. -/
private theorem pigeonhole_fin : ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
    intro f
    exact Fin.elim0 (f ⟨0, by omega⟩)
  | succ n ih =>
    intro f
    by_cases hex : ∃ i j : Fin (n + 2), i.val < j.val ∧ (f i).val = n ∧ (f j).val = n
    · rcases hex with ⟨i, j, hij, hfi, hfj⟩
      exact ⟨i, j, hij, Fin.ext (by omega)⟩
    · by_cases hhit : ∃ k : Fin (n + 2), (f k).val = n
      · rcases hhit with ⟨k, hfk⟩
        -- Define `g : Fin (n + 1) → Fin n` skipping index `k`.
        let skip (i : Fin (n + 1)) : Fin (n + 2) :=
          if i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have hskip_ne : ∀ i : Fin (n + 1), skip i ≠ k := by
          intro i heq
          dsimp only [skip] at heq
          split at heq
          · have : i.val = k.val := congrArg Fin.val heq
            omega
          · have : i.val + 1 = k.val := congrArg Fin.val heq
            omega
        have hskip_lt : ∀ i : Fin (n + 1), (f (skip i)).val < n := by
          intro i
          have hlt := (f (skip i)).isLt
          by_cases hEq : (f (skip i)).val = n
          · exfalso
            have hne := hskip_ne i
            by_cases hord : (skip i).val < k.val
            · exact hex ⟨skip i, k, hord, hEq, hfk⟩
            · have hord2 : k.val < (skip i).val := by
                have : (skip i).val ≠ k.val := fun h => hne (Fin.ext h)
                omega
              exact hex ⟨k, skip i, hord2, hfk, hEq⟩
          · omega
        have hskip_mono : ∀ i j : Fin (n + 1), i.val < j.val → (skip i).val < (skip j).val := by
          intro i j hij
          dsimp only [skip]
          split <;> split <;> simp <;> omega
        let g : Fin (n + 1) → Fin n := fun i => ⟨(f (skip i)).val, hskip_lt i⟩
        have ⟨i, j, hij, hgij⟩ := ih g
        have hval : (f (skip i)).val = (f (skip j)).val := by
          simpa [g] using congrArg Fin.val hgij
        exact ⟨skip i, skip j, hskip_mono i j hij, Fin.ext hval⟩
      · -- No index hits `n`, restrict to first `n + 1` indices.
        have hlt : ∀ i : Fin (n + 1), (f ⟨i.val, by omega⟩).val < n := by
          intro i
          have h1 := (f ⟨i.val, by omega⟩).isLt
          have h2 : (f ⟨i.val, by omega⟩).val ≠ n := fun h => hhit ⟨⟨i.val, by omega⟩, h⟩
          omega
        let g : Fin (n + 1) → Fin n := fun i => ⟨(f ⟨i.val, by omega⟩).val, hlt i⟩
        have ⟨i, j, hij, hgij⟩ := ih g
        have hval : (f ⟨i.val, by omega⟩).val = (f ⟨j.val, by omega⟩).val := by
          simpa [g] using congrArg Fin.val hgij
        exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, Fin.ext hval⟩

/-- Doubling `y` with `Q * y < u` reaches `y' = 2^j * y` with `u ≤ 2 * Q * y'` and `Q * y' < u`. -/
private theorem exists_pow_two_dyadic_band {u Q : Nat} (hQ : 1 ≤ Q) :
    ∀ k y, 0 < y → Q * y < u → u - Q * y ≤ k →
      ∃ j, u ≤ 2 * Q * (2 ^ j * y) ∧ Q * (2 ^ j * y) < u := by
  intro k
  induction k with
  | zero =>
    intro y hy hlt hle
    omega
  | succ k ih =>
    intro y hy hlt hle
    by_cases hbig : u ≤ 2 * Q * y
    · exact ⟨0, by simpa using hbig, by simpa using hlt⟩
    · have h2y : Q * (2 * y) < u := by
        have : Q * (2 * y) = 2 * Q * y := by ac_rfl
        omega
      have hQy_pos : 0 < Q * y := Nat.mul_pos hQ hy
      have hdec : u - Q * (2 * y) ≤ k := by
        have : Q * (2 * y) = 2 * (Q * y) := by ac_rfl
        omega
      have ⟨j, hj1, hj2⟩ := ih (2 * y) (by omega) h2y hdec
      refine ⟨j + 1, ?_, ?_⟩
      · have hre : 2 ^ (j + 1) * y = 2 ^ j * (2 * y) := by rw [Nat.pow_succ]; ac_rfl
        rw [hre]; exact hj1
      · have hre : 2 ^ (j + 1) * y = 2 ^ j * (2 * y) := by rw [Nat.pow_succ]; ac_rfl
        rw [hre]; exact hj2

/-- **Theorem E2a (Smooth-Dirichlet Doubling Bound)**:
    If `2 ≤ Q`, every `d ∈ [1, Q]` is coprime to `u` and belongs to `H`, then every coset `xH`
    contains an element `r ∈ (0, u)` with `Q * r < 2 * u`. -/
theorem dirichlet_doubling_bound {u Q : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hQ_ge2 : 2 ≤ Q)
    (hQ_stab : ∀ d, 1 ≤ d → d ≤ Q → InStab u g d)
    (x : Nat) (hx : Nat.Coprime x u) :
    ∃ h, InStab u g h ∧ 0 < (h * x) % u ∧ Q * ((h * x) % u) < 2 * u := by
  have hu3 := hw.u_ge_three
  have hodd := hw.u_odd
  let bucket (a : Fin (Q + 1)) : Fin Q :=
    ⟨((a.val * x) % u) * Q / u, by
      apply Nat.div_lt_of_lt_mul
      have hlt := Nat.mod_lt (a.val * x) (by omega : 0 < u)
      have h1 : ((a.val * x) % u) * Q < u * Q := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      omega⟩
  have ⟨i, j, hij, hbuck⟩ := pigeonhole_fin Q bucket
  have hdiv_eq : ((i.val * x) % u) * Q / u = ((j.val * x) % u) * Q / u :=
    congrArg Fin.val hbuck
  let r1 := (i.val * x) % u
  let r2 := (j.val * x) % u
  let d := j.val - i.val
  have hd_ge1 : 1 ≤ d := by omega
  have hd_leQ : d ≤ Q := by omega
  have hd_stab : InStab u g d := hQ_stab d hd_ge1 hd_leQ
  have hdx_pos : 0 < (d * x) % u :=
    mod_pos_of_coprime (by omega) (Nat.Coprime.mul_left hd_stab.1 hx)
  have hr1_lt : r1 < u := Nat.mod_lt _ (by omega)
  have hr2_lt : r2 < u := Nat.mod_lt _ (by omega)
  have hr_ne : r1 ≠ r2 := by
    intro heq
    have hjd : j.val * x = i.val * x + d * x := by
      rw [← Nat.add_mul]
      have : i.val + d = j.val := by omega
      rw [this]
    have h1 : (i.val * x + d * x) % u = (i.val * x) % u := by
      rw [← hjd]; exact heq.symm
    have h2 : (r1 + (d * x) % u) % u = r1 % u := by
      dsimp only [r1]
      rw [← Nat.add_mod, h1, Nat.mod_mod]
    rw [Nat.mod_eq_of_lt hr1_lt] at h2
    have hdx_lt : (d * x) % u < u := Nat.mod_lt _ (by omega)
    by_cases hsum : r1 + (d * x) % u < u
    · rw [Nat.mod_eq_of_lt hsum] at h2; omega
    · have hsub : (r1 + (d * x) % u) % u = r1 + (d * x) % u - u := by
        have hre : r1 + (d * x) % u = (r1 + (d * x) % u - u) + 1 * u := by omega
        conv => lhs; rw [hre]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h2; omega
  -- Helper: same quotient mod `u` implies `|r2 - r1| * Q < u`.
  have hq1 := Nat.div_add_mod (r1 * Q) u
  have hq2 := Nat.div_add_mod (r2 * Q) u
  have hmod1_lt := Nat.mod_lt (r1 * Q) (by omega : 0 < u)
  have hmod2_lt := Nat.mod_lt (r2 * Q) (by omega : 0 < u)
  have hq_same : u * (r1 * Q / u) = u * (r2 * Q / u) := by
    dsimp only [r1, r2]; rw [hdiv_eq]
  have hjd : j.val * x = i.val * x + d * x := by
    rw [← Nat.add_mul, show i.val + d = j.val by omega]
  -- Case split on `r1 < r2` vs `r2 < r1`.
  by_cases hlt : r1 < r2
  · have hdiff_Q : Q * (r2 - r1) < u := by
      have hsub : (r2 - r1) * Q = r2 * Q - r1 * Q := Nat.sub_mul r2 r1 Q
      have hcomm : Q * (r2 - r1) = (r2 - r1) * Q := Nat.mul_comm _ _
      omega
    have hdx_eq : (d * x) % u = r2 - r1 := by
      have hmod : (r1 + (d * x) % u) % u = r2 := by
        dsimp only [r1, r2]
        rw [← Nat.add_mod, ← hjd]
      have hdx_lt : (d * x) % u < u := Nat.mod_lt _ (by omega)
      by_cases hsum : r1 + (d * x) % u < u
      · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
      · have hsub : (r1 + (d * x) % u) % u = r1 + (d * x) % u - u := by
          have hre : r1 + (d * x) % u = (r1 + (d * x) % u - u) + 1 * u := by omega
          conv => lhs; rw [hre]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod; omega
    exact ⟨d, hd_stab, hdx_pos, by rw [hdx_eq]; omega⟩
  · have hr2_lt_r1 : r2 < r1 := by omega
    let y := r1 - r2
    have hy_pos : 0 < y := by omega
    have hQy_lt : Q * y < u := by
      have hsub : y * Q = r1 * Q - r2 * Q := Nat.sub_mul r1 r2 Q
      have hcomm : Q * y = y * Q := Nat.mul_comm _ _
      omega
    have hdx_eq : (d * x) % u = u - y := by
      have hmod : (r1 + (d * x) % u) % u = r2 := by
        dsimp only [r1, r2]
        rw [← Nat.add_mod, ← hjd]
      have hdx_lt : (d * x) % u < u := Nat.mod_lt _ (by omega)
      by_cases hsum : r1 + (d * x) % u < u
      · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
      · have hsub : (r1 + (d * x) % u) % u = r1 + (d * x) % u - u := by
          have hre : r1 + (d * x) % u = (r1 + (d * x) % u - u) + 1 * u := by omega
          conv => lhs; rw [hre]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod; omega
    have ⟨k, hk1, hk2⟩ := exists_pow_two_dyadic_band (by omega : 1 ≤ Q) (u - Q * y) y hy_pos hQy_lt (Nat.le_refl _)
    let y' := 2 ^ k * y
    have hy'_pos : 0 < y' := Nat.mul_pos (Nat.pow_pos (by omega)) hy_pos
    have hQy'_lt : Q * y' < u := hk2
    have h2Qy'_ge : u ≤ 2 * Q * y' := hk1
    let m := u / (2 * y')
    have h2y'_lt : 2 * y' < u := by
      have : 2 * y' ≤ Q * y' := Nat.mul_le_mul_right y' hQ_ge2
      omega
    have hm_ge1 : 1 ≤ m := by
      dsimp only [m]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hm_leQ : m ≤ Q := by
      dsimp only [m]
      have h1 : u < (Q + 1) * (2 * y') := by
        have : (Q + 1) * (2 * y') = 2 * Q * y' + 2 * y' := by
          rw [Nat.add_mul, Nat.one_mul]; ac_rfl
        omega
      have h2 := Nat.div_lt_of_lt_mul (m := u) (n := 2 * y') (k := Q + 1) (by
        rw [Nat.mul_comm]; exact h1)
      omega
    have hm_stab : InStab u g m := hQ_stab m hm_ge1 hm_leQ
    have h2my'_le : 2 * m * y' ≤ u := by
      have hle : 2 * y' * m ≤ u := Nat.mul_div_le u (2 * y')
      have hre : 2 * y' * m = 2 * m * y' := by ac_rfl
      omega
    have h2my'_lt : 2 * m * y' < u := by
      by_cases heq : 2 * m * y' = u
      · have : u % 2 = 0 := by
          rw [← heq]
          have : 2 * m * y' = 2 * (m * y') := by ac_rfl
          rw [this, Nat.mul_mod_right]
        omega
      · omega
    have hrem_lt : u - 2 * m * y' < 2 * y' := by
      have hdm : 2 * y' * m + u % (2 * y') = u := Nat.div_add_mod u (2 * y')
      have hml := Nat.mod_lt u (by omega : 0 < 2 * y')
      have hre : 2 * y' * m = 2 * m * y' := by ac_rfl
      omega
    let h := 2 * m * 2 ^ k * d
    have hh_stab : InStab u g h :=
      mul_in_stab (mul_in_stab (mul_in_stab (two_in_stab hw) hm_stab)
        (pow_in_stab (two_in_stab hw) k)) hd_stab
    have hmod_hx : (h * x) % u = u - 2 * m * y' := by
      have h1 : (h * x) % u = (2 * m * 2 ^ k * ((d * x) % u)) % u := by
        dsimp only [h]
        rw [Nat.mul_assoc (2 * m * 2 ^ k) d x]
        exact (mul_mod_right_eq (2 * m * 2 ^ k) (d * x) u).symm
      rw [h1, hdx_eq]
      have hsum : 2 * m * 2 ^ k * (u - y) + 2 * m * y' = (2 * m * 2 ^ k) * u := by
        dsimp only [y']
        have h2 : 2 * m * 2 ^ k * (u - y) + 2 * m * (2 ^ k * y) =
            2 * m * 2 ^ k * ((u - y) + y) := by
          rw [Nat.mul_add]; ac_rfl
        rw [h2, show u - y + y = u by omega]
      have hcoeff_ge1 : 1 ≤ 2 * m * 2 ^ k := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        exact Nat.mul_pos (by omega) hp
      have hge_u : u ≤ (2 * m * 2 ^ k) * u := Nat.le_mul_of_pos_left u hcoeff_ge1
      have hsub2 : 2 * m * 2 ^ k * (u - y) = (u - 2 * m * y') + (2 * m * 2 ^ k - 1) * u := by
        rw [Nat.sub_mul, Nat.one_mul]
        omega
      rw [hsub2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨h, hh_stab, ?_, ?_⟩
    · rw [hmod_hx]; omega
    · rw [hmod_hx]
      have hmul : Q * (u - 2 * m * y') < Q * (2 * y') :=
        Nat.mul_lt_mul_of_pos_left hrem_lt (by omega)
      have hre : Q * (2 * y') = 2 * (Q * y') := by ac_rfl
      omega

/-- **Theorem E2b (Single Doubling Step `Q ↦ 2Q`)**:
    Under `2 ≤ Q` and `[1, Q] ⊆ H`, every `a ∈ [1, 2Q]` coprime to `u` lies in `H`. -/
theorem dirichlet_doubling_step {u Q a : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hQ_ge2 : 2 ≤ Q)
    (hQ_stab : ∀ d, 1 ≤ d → d ≤ Q → InStab u g d)
    (ha_cop : Nat.Coprime a u) (ha_pos : 1 ≤ a) (ha_le : a ≤ 2 * Q) :
    InStab u g a := by
  have hu3 := hw.u_ge_three
  -- Every coset `xH` has `r ≤ (2 * u - 1) / Q`.
  let M := (2 * u - 1) / Q
  have hM : ∀ x, Nat.Coprime x u → ∃ h, InStab u g h ∧ 0 < (h * x) % u ∧ (h * x) % u ≤ M := by
    intro x hx
    have ⟨h, hh, hpos, hlt⟩ := dirichlet_doubling_bound hw hQ_ge2 hQ_stab x hx
    refine ⟨h, hh, hpos, ?_⟩
    dsimp only [M]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
  apply in_stab_of_mul_M_lt_four_u hw hM ha_cop ha_pos
  have h1 : a * M ≤ (2 * Q) * M := Nat.mul_le_mul_right M ha_le
  have h2 : Q * M ≤ 2 * u - 1 := Nat.mul_div_le (2 * u - 1) Q
  have h3 : (2 * Q) * M = 2 * (Q * M) := by ac_rfl
  omega

/-- **Theorem E2c (Iterated Doubling Cascade)**:
    If every `d ∈ [1, B)` is coprime to `u`, then every `a ∈ [1, 2(B - 1)]` coprime to `u`
    belongs to `H = Stab_G(C)`. -/
theorem dirichlet_doubling_cascade {u B : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hB : ∀ d, 1 ≤ d → d < B → Nat.Coprime d u) :
    ∀ a, 1 ≤ a → a ≤ 2 * (B - 1) → Nat.Coprime a u → InStab u g a := by
  -- First prove by strong induction on `Q < B` that `[1, Q] ⊆ H`.
  have hall : ∀ Q, Q < B → ∀ d, 1 ≤ d → d ≤ Q → InStab u g d := by
    intro Q
    induction Q using Nat.strongRecOn with
    | ind Q ih =>
      intro hQB d hd1 hdQ
      by_cases hd8 : d ≤ 8
      · exact small_coprime_in_stab hw (hB d hd1 (by omega)) hd1 hd8
      · let Q' := (d + 1) / 2
        have hQ'_ge2 : 2 ≤ Q' := by omega
        have hQ'_ltQ : Q' < Q := by omega
        have hQ'_stab : ∀ e, 1 ≤ e → e ≤ Q' → InStab u g e :=
          ih Q' hQ'_ltQ (by omega)
        exact dirichlet_doubling_step hw hQ'_ge2 hQ'_stab (hB d hd1 (by omega)) hd1 (by omega)
  intro a ha1 ha2 ha_cop
  by_cases ha8 : a ≤ 8
  · exact small_coprime_in_stab hw ha_cop ha1 ha8
  · have hB_ge3 : 3 ≤ B := by omega
    have hQ_ge2 : 2 ≤ B - 1 := by omega
    have hQ_stab : ∀ d, 1 ≤ d → d ≤ B - 1 → InStab u g d :=
      hall (B - 1) (by omega)
    exact dirichlet_doubling_step hw hQ_ge2 hQ_stab ha_cop ha1 ha2

/-- **Theorem E3 (Complete Unconditional Odd-Prime Closure of MO #516491)**:
    For EVERY odd prime `p`, no valid witness `g` exists!
    Zero analytic number theory, zero Mathlib, 100% elementary Lean 4 proof. -/
theorem no_counterexample_odd_prime {p : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hw : IsValidWitness p g) : False := by
  have hB : ∀ d, 1 ≤ d → d < p → Nat.Coprime d p := by
    intro d hd1 hdp
    unfold Nat.Coprime
    have hdvd : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
    rcases hp.2 (Nat.gcd d p) hdvd with h1 | h2
    · exact h1
    · have hdvd_d : p ∣ d := by rw [← h2]; exact Nat.gcd_dvd_left d p
      have hle := Nat.le_of_dvd (by omega) hdvd_d
      omega
  have hp2 : 2 ≤ p := hp.1
  have ⟨x, hx_cop, hgx⟩ := hw.g_nontrivial
  let r := x % p
  have hr_pos : 0 < r := mod_pos_of_coprime hp2 hx_cop
  have hr_lt : r < p := Nat.mod_lt x (by omega)
  have hr_cop : Nat.Coprime r p := coprime_mod_self hx_cop
  have hr_stab : InStab p g r :=
    dirichlet_doubling_cascade hw hB r hr_pos (by omega) hr_cop
  have hgr_true : g r = true := g_true_of_in_stab hw hr_stab
  have hper := hw.g_periodic r x hr_cop (Nat.mod_mod x p)
  rw [hgr_true, hgx] at hper
  cases hper

/-- **Theorem E4 (Diagonal Rigidity Breaking for Semiprimes `u = p₁ * p₂`)**:
    For any odd semiprime `u = p₁ * p₂` (`3 ≤ p₁ < p₂`, both prime), there exist two distinct
    stabilizer elements `a, b ∈ H ∩ (0, u)` with `a ≡ b (mod p₁)`, proving `|K_{p₁}| ≥ 2`. -/
theorem semiprime_kernel_nontrivial {p1 p2 : Nat} {g : Nat → Bool}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hlt : p1 < p2)
    (hw : IsValidWitness (p1 * p2) g) :
    ∃ a b, 1 ≤ a ∧ a < b ∧ b < p1 * p2 ∧ InStab (p1 * p2) g a ∧ InStab (p1 * p2) g b ∧
      a % p1 = b % p1 := by
  have hp1_ge3 : 3 ≤ p1 := by
    have hodd := hw.u_odd
    by_cases h2 : p1 = 2
    · rw [h2, Nat.mul_mod_right] at hodd; omega
    · have := hp1.1; omega
  have hcop_lt : ∀ d, 1 ≤ d → d < p1 → Nat.Coprime d (p1 * p2) := by
    intro d hd1 hdp1
    have hcop_p : ∀ q, IsPrime q → d < q → Nat.Coprime d q := by
      intro q hq hdq
      unfold Nat.Coprime
      rcases hq.2 (Nat.gcd d q) (Nat.gcd_dvd_right d q) with h1 | h2
      · exact h1
      · have hdvd_d : q ∣ d := by rw [← h2]; exact Nat.gcd_dvd_left d q
        have hle := Nat.le_of_dvd (by omega) hdvd_d
        omega
    exact Nat.Coprime.mul_right (hcop_p p1 hp1 hdp1) (hcop_p p2 hp2 (by omega))
  -- Take `a = 1` and `b = p1 + 1`! Wait: check `gcd(p1 + 1, p1 * p2) = 1`!
  -- If `p1 + 1 = p2`, since `p1 ≥ 3` is odd, `p1 + 1` is even, so `p1 + 1 ≠ p2` (odd prime)!
  -- Wait: could `p2 ∣ (p1 + 1)`? No, `p1 + 1 < 2 * p1 < 2 * p2` and `p1 + 1 ≠ p2` (parity)!
  -- Even simpler: `p1 + 1 ≤ 2 * (p1 - 1)` holds for all `p1 ≥ 3`!
  have hp2_odd : p2 % 2 = 1 := by
    have hodd := hw.u_odd
    by_cases h2 : p2 % 2 = 0
    · have : (p1 * p2) % 2 = 0 := by rw [Nat.mul_mod, h2, Nat.mul_zero]
      omega
    · omega
  have hp1_odd : p1 % 2 = 1 := by
    have hodd := hw.u_odd
    by_cases h2 : p1 % 2 = 0
    · have : (p1 * p2) % 2 = 0 := by rw [Nat.mul_mod, h2, Nat.zero_mul]
      omega
    · omega
  have hb_cop : Nat.Coprime (p1 + 1) (p1 * p2) := by
    have hcop1 : Nat.Coprime (p1 + 1) p1 := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact Nat.gcd_one_left p1
    have hcop2 : Nat.Coprime (p1 + 1) p2 := by
      unfold Nat.Coprime
      rcases hp2.2 (Nat.gcd (p1 + 1) p2) (Nat.gcd_dvd_right _ _) with h1 | h2
      · exact h1
      · have hdvd : p2 ∣ (p1 + 1) := by rw [← h2]; exact Nat.gcd_dvd_left _ _
        have hle : p2 ≤ p1 + 1 := Nat.le_of_dvd (by omega) hdvd
        omega
    exact Nat.Coprime.mul_right hcop1 hcop2
  have hb_stab : InStab (p1 * p2) g (p1 + 1) :=
    dirichlet_doubling_cascade hw hcop_lt (p1 + 1) (by omega) (by omega) hb_cop
  have hb_lt : p1 + 1 < p1 * p2 := by
    have h1 : p1 * 3 ≤ p1 * p2 := Nat.mul_le_mul_left p1 (by omega)
    omega
  refine ⟨1, p1 + 1, by omega, by omega, hb_lt, one_in_stab, hb_stab, ?_⟩
  rw [Nat.add_mod_left]

/-! ## Section 4: Coprime Squarefree Smooth Product Injection (Theorem E5) -/

/-- Strictly increasing list predicate. -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ StrictlySorted (b :: t)

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | a :: t => a * listProd t

private theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
      · exact h1
      · exfalso; exact hpa (by rw [← h2]; exact Nat.gcd_dvd_right p a)
    exact hcop.dvd_of_dvd_mul_left hdvd

private theorem prime_dvd_listProd {p : Nat} (hp : IsPrime p) :
    ∀ l : List Nat, (∀ q, q ∈ l → IsPrime q) → p ∣ listProd l → p ∈ l := by
  intro l
  induction l with
  | nil =>
    intro _ hdvd
    dsimp only [listProd] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    have := hp.1
    omega
  | cons q t ih =>
    intro hpr hdvd
    dsimp only [listProd] at hdvd
    rcases isPrime_dvd_mul hp hdvd with h1 | h2
    · have hq := hpr q (List.mem_cons_self ..)
      rcases hq.2 p h1 with h_one | h_eq
      · have := hp.1; omega
      · rw [h_eq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem q (ih (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) h2)

private theorem strictlySorted_head_lt : ∀ {a : Nat} {t : List Nat},
    StrictlySorted (a :: t) → ∀ x, x ∈ t → a < x := by
  intro a t
  induction t generalizing a with
  | nil => intro _ x hx; cases hx
  | cons b t' ih =>
    intro hs x hx
    rcases hs with ⟨hab, hbt⟩
    cases hx with
    | head => exact hab
    | tail _ hxt => exact Nat.lt_trans hab (ih hbt x hxt)

private theorem strictlySorted_tail {a : Nat} {t : List Nat}
    (hs : StrictlySorted (a :: t)) : StrictlySorted t := by
  cases t with
  | nil => trivial
  | cons b t' => exact hs.2

private theorem listProd_pos_of_primes {l : List Nat} (hpr : ∀ q, q ∈ l → IsPrime q) :
    0 < listProd l := by
  induction l with
  | nil => decide
  | cons q t ih =>
    dsimp only [listProd]
    have hq := (hpr q (List.mem_cons_self ..)).1
    have ht := ih (fun r hr => hpr r (List.mem_cons_of_mem _ hr))
    exact Nat.mul_pos (by omega) ht

/-- Unique prime factorization on strictly sorted prime lists: equal products imply equal lists. -/
theorem strictlySorted_prime_listProd_inj : ∀ l1 l2 : List Nat,
    StrictlySorted l1 → StrictlySorted l2 →
    (∀ q, q ∈ l1 → IsPrime q) → (∀ q, q ∈ l2 → IsPrime q) →
    listProd l1 = listProd l2 → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ _ hpr2 heq
    cases l2 with
    | nil => rfl
    | cons q t =>
      dsimp only [listProd] at heq
      have hq := (hpr2 q (List.mem_cons_self ..)).1
      have ht := listProd_pos_of_primes (fun r hr => hpr2 r (List.mem_cons_of_mem _ hr))
      have : 2 ≤ q * listProd t := by
        have := Nat.mul_le_mul hq ht
        omega
      omega
  | cons p1 t1 ih =>
    intro l2 hs1 hs2 hpr1 hpr2 heq
    cases l2 with
    | nil =>
      dsimp only [listProd] at heq
      have hp1 := (hpr1 p1 (List.mem_cons_self ..)).1
      have ht1 := listProd_pos_of_primes (fun r hr => hpr1 r (List.mem_cons_of_mem _ hr))
      have : 2 ≤ p1 * listProd t1 := by
        have := Nat.mul_le_mul hp1 ht1
        omega
      omega
    | cons p2 t2 =>
      have hp1 := hpr1 p1 (List.mem_cons_self ..)
      have hp2 := hpr2 p2 (List.mem_cons_self ..)
      have hp1_dvd : p1 ∣ listProd (p2 :: t2) := by
        rw [← heq]; exact ⟨listProd t1, rfl⟩
      have hp2_dvd : p2 ∣ listProd (p1 :: t1) := by
        rw [heq]; exact ⟨listProd t2, rfl⟩
      have hp1_mem : p1 ∈ p2 :: t2 := prime_dvd_listProd hp1 (p2 :: t2) hpr2 hp1_dvd
      have hp2_mem : p2 ∈ p1 :: t1 := prime_dvd_listProd hp2 (p1 :: t1) hpr1 hp2_dvd
      have hp1_eq : p1 = p2 := by
        cases hp1_mem with
        | head => rfl
        | tail _ h1 =>
          have hlt1 := strictlySorted_head_lt hs2 p1 h1
          cases hp2_mem with
          | head => omega
          | tail _ h2 =>
            have hlt2 := strictlySorted_head_lt hs1 p2 h2
            omega
      subst hp1_eq
      have ht_eq : listProd t1 = listProd t2 := by
        dsimp only [listProd] at heq
        have hp1_pos : 0 < p1 := by have := hp1.1; omega
        exact Nat.eq_of_mul_eq_mul_left hp1_pos heq
      have := ih t2 (strictlySorted_tail hs1) (strictlySorted_tail hs2)
        (fun r hr => hpr1 r (List.mem_cons_of_mem _ hr))
        (fun r hr => hpr2 r (List.mem_cons_of_mem _ hr)) ht_eq
      rw [this]

/-- **Theorem E5 (Coprime Squarefree Smooth Product Injection into `H`)**:
    Distinct strictly-sorted lists of primes in `H` whose products are `< u` map to distinct
    residues modulo `u`, and every such product belongs to `H`. -/
theorem smooth_subset_prod_injective {u : Nat} {g : Nat → Bool}
    (l1 l2 : List Nat)
    (hs1 : StrictlySorted l1) (hs2 : StrictlySorted l2)
    (hpr1 : ∀ q, q ∈ l1 → IsPrime q) (hpr2 : ∀ q, q ∈ l2 → IsPrime q)
    (hH1 : ∀ q, q ∈ l1 → InStab u g q)
    (hlt1 : listProd l1 < u) (hlt2 : listProd l2 < u) :
    InStab u g (listProd l1) ∧
    (listProd l1 % u = listProd l2 % u → l1 = l2) := by
  have hprod_stab : ∀ l, (∀ q, q ∈ l → InStab u g q) → InStab u g (listProd l) := by
    intro l
    induction l with
    | nil => intro _; exact one_in_stab
    | cons q t ih =>
      intro hq
      dsimp only [listProd]
      exact mul_in_stab (hq q (List.mem_cons_self ..))
        (ih (fun r hr => hq r (List.mem_cons_of_mem _ hr)))
  refine ⟨hprod_stab l1 hH1, ?_⟩
  intro hmod
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  exact strictlySorted_prime_listProd_inj l1 l2 hs1 hs2 hpr1 hpr2 hmod

/-! ## Section 5: Positive Super-Eigenvector Walk Bound (Theorem C / E6) -/

/-- Sum of `f : Fin n → Nat` over `0 .. k - 1`. -/
def finSum {n : Nat} (f : Fin n → Nat) : Nat :=
  let rec go : (k : Nat) → k ≤ n → Nat
    | 0, _ => 0
    | k + 1, hk => go k (by omega) + f ⟨k, hk⟩
  go n (Nat.le_refl n)

private theorem finSum_go_le {n : Nat} (f1 f2 : Fin n → Nat)
    (hle : ∀ i, f1 i ≤ f2 i) :
    ∀ k (hk : k ≤ n), finSum.go f1 k hk ≤ finSum.go f2 k hk := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro hk
    dsimp only [finSum.go]
    exact Nat.add_le_add (ih (by omega)) (hle ⟨k, hk⟩)

private theorem finSum_le {n : Nat} (f1 f2 : Fin n → Nat)
    (hle : ∀ i, f1 i ≤ f2 i) : finSum f1 ≤ finSum f2 :=
  finSum_go_le f1 f2 hle n (Nat.le_refl n)

private theorem finSum_go_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    ∀ k (hk : k ≤ n), finSum.go (fun i => c * f i) k hk = c * finSum.go f k hk := by
  intro k
  induction k with
  | zero => intro _; simp [finSum.go]
  | succ k ih =>
    intro hk
    dsimp only [finSum.go]
    rw [ih (by omega), Nat.mul_add]

private theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => c * f i) = c * finSum f :=
  finSum_go_mul_left c f n (Nat.le_refl n)

/-- Matrix-vector product `(M · w)_i = ∑_j M_{i,j} * w_j`. -/
def matVec {n : Nat} (M : Fin n → Fin n → Nat) (w : Fin n → Nat) (i : Fin n) : Nat :=
  finSum (fun j => M i j * w j)

/-- Iterated matrix-vector product `M^L · w`. -/
def matPowVec {n : Nat} (M : Fin n → Fin n → Nat) : Nat → (Fin n → Nat) → (Fin n → Nat)
  | 0, w => w
  | L + 1, w => matVec M (matPowVec M L w)

private theorem matVec_mono {n : Nat} (M : Fin n → Fin n → Nat) (w1 w2 : Fin n → Nat)
    (hle : ∀ i, w1 i ≤ w2 i) (i : Fin n) :
    matVec M w1 i ≤ matVec M w2 i := by
  apply finSum_le
  intro j
  exact Nat.mul_le_mul_left (M i j) (hle j)

private theorem matVec_scale {n : Nat} (M : Fin n → Fin n → Nat) (c : Nat) (w : Fin n → Nat)
    (i : Fin n) :
    matVec M (fun j => c * w j) i = c * matVec M w i := by
  dsimp only [matVec]
  rw [← finSum_mul_left]
  congr 1
  funext j
  ac_rfl

/-- **Theorem E6 (Positive Super-Eigenvector Walk Bound — Rational Scale `Λ / D`)**:
    For any non-negative adjacency matrix `M` and positive integer vector `v` (`1 ≤ v i` for all `i`)
    satisfying `D * (M · v)_i ≤ Λ * v_i` for every state `i`, the total number of length-`L` walks
    `∑_i (M^L · 1)_i` satisfies
    `D^L * ∑_i (M^L · 1)_i ≤ Λ^L * ∑_i v_i`.
    Zero real numbers, zero Perron–Frobenius dependency, 100% pure Lean 4. -/
theorem super_eigenvector_walk_bound {n D Λ : Nat}
    (M : Fin n → Fin n → Nat) (v : Fin n → Nat)
    (hv_pos : ∀ i, 1 ≤ v i)
    (hsuper : ∀ i, D * matVec M v i ≤ Λ * v i) :
    ∀ L, D ^ L * finSum (matPowVec M L (fun _ => 1)) ≤ Λ ^ L * finSum v := by
  have hpointwise : ∀ L i, D ^ L * matPowVec M L (fun _ => 1) i ≤ Λ ^ L * v i := by
    intro L
    induction L with
    | zero =>
      intro i
      simpa [matPowVec] using hv_pos i
    | succ L ih =>
      intro i
      dsimp only [matPowVec]
      have h1 : D ^ (L + 1) * matVec M (matPowVec M L (fun _ => 1)) i =
          D * matVec M (fun j => D ^ L * matPowVec M L (fun _ => 1) j) i := by
        rw [matVec_scale, Nat.pow_succ]
        ac_rfl
      rw [h1]
      have h2 : matVec M (fun j => D ^ L * matPowVec M L (fun _ => 1) j) i ≤
          matVec M (fun j => Λ ^ L * v j) i :=
        matVec_mono M _ _ ih i
      have h3 : D * matVec M (fun j => D ^ L * matPowVec M L (fun _ => 1) j) i ≤
          D * (Λ ^ L * matVec M v i) := by
        rw [← matVec_scale M (Λ ^ L) v i]
        exact Nat.mul_le_mul_left D h2
      have h4 : D * (Λ ^ L * matVec M v i) = Λ ^ L * (D * matVec M v i) := by ac_rfl
      rw [h4] at h3
      have h5 : Λ ^ L * (D * matVec M v i) ≤ Λ ^ L * (Λ * v i) :=
        Nat.mul_le_mul_left (Λ ^ L) (hsuper i)
      have h6 : Λ ^ L * (Λ * v i) = Λ ^ (L + 1) * v i := by
        rw [Nat.pow_succ]; ac_rfl
      omega
  intro L
  rw [← finSum_mul_left, ← finSum_mul_left]
  exact finSum_le _ _ (hpointwise L)

/-! ## Section 6: Axiom Audit -/

#print axioms g_two_true
#print axioms two_in_stab
#print axioms coset_min_le_half_of_two_in_stab
#print axioms in_stab_of_mul_M_lt_four_u
#print axioms small_coprime_in_stab
#print axioms four_lift_divisor_duality
#print axioms dirichlet_doubling_bound
#print axioms dirichlet_doubling_step
#print axioms dirichlet_doubling_cascade
#print axioms no_counterexample_odd_prime
#print axioms semiprime_kernel_nontrivial
#print axioms smooth_subset_prod_injective
#print axioms super_eigenvector_walk_bound

end MO516491.MidscaleDoublingClosure
