/-
  TaskY1RightEndAndOneSided.lean
  Pure Lean 4.36.0 (0 imports, 0 Mathlib) formalization of Wall 2 Right-End &
  Wall 3 One-Sided / Killer-Family Layer 1 Breakthrough Theorems
  (MathOverflow #516491 / OEIS A380328).

  Contains all 11 core theorems inside `namespace TaskY1RightEndAndOneSided`:
    1.  thm_dyadic_forbidden_bands
    2.  thm_P_ne_half_minus_one
    3.  thm_right_bound_not_dvd_3
    4.  thm_right_bound_not_dvd_5
    5.  thm_right_bound_not_dvd_7
    6.  thm_right_bound_not_dvd_11
    7.  thm_onesided_not_dvd_3
    8.  thm_onesided_P_ge_13_of_not_dvd_105
    9.  thm_killer_family_P_ne_23
    10. thm_odd_coset_separation
    11. thm_prime_egyptian_diagonalization
-/

namespace TaskY1RightEndAndOneSided

-- ============================================================================
-- Section 1: Core Definitions (Pure 4-Axiom ValidColoring, Zero Extra Axioms)
-- ============================================================================

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

structure ValidColoring (u : Nat) (g : Nat → Bool) : Prop where
  one_clean : g 1 = true
  two_clean : g 2 = true
  mul_clean : ∀ a b : Nat, 1 ≤ a → 1 ≤ b → a * b < 4 * u →
                g a = true → g b = true → g (a * b) = true
  dvd_clean : ∀ d n : Nat, 1 ≤ d → d ∣ n → n < 4 * u →
                g n = true → g d = true
  period_u  : ∀ x : Nat, 1 ≤ x → x + u < 4 * u → g (x + u) = g x

def IsUnit (u x : Nat) : Prop :=
  1 ≤ x ∧ x < u ∧ Nat.gcd x u = 1

def IsDirty (u : Nat) (g : Nat → Bool) (x : Nat) : Prop :=
  IsUnit u x ∧ g x = false

def IsMinDirty (u : Nat) (g : Nat → Bool) (P : Nat) : Prop :=
  IsDirty u g P ∧ ∀ x : Nat, IsUnit u x → x < P → g x = true

def InHMod (u : Nat) (g : Nat → Bool) (h : Nat) : Prop :=
  Nat.gcd h u = 1 ∧ ∀ x : Nat, IsUnit u x → g ((h * x) % u) = g x

def InH (u : Nat) (g : Nat → Bool) (h : Nat) : Prop :=
  IsUnit u h ∧ ∀ x : Nat, IsUnit u x → g ((h * x) % u) = g x

def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterN f k (f x)

def modPowAcc (base exp mod acc : Nat) : Nat :=
  match exp with
  | 0 => acc % mod
  | k + 1 => modPowAcc base k mod ((acc * base) % mod)

-- ============================================================================
-- Section 2: Elementary Number Theory & Well-Ordering (Zero-Import)
-- ============================================================================

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hpk⟩ := hlt
      exact ih k hkn hpk
    · refine ⟨n, hn, ?_⟩
      intro k hpk
      apply Classical.byContradiction
      intro hnot
      have hkn : k < n := by omega
      exact hlt ⟨k, hkn, hpk⟩

private theorem bezout_int (a b : Nat) :
    ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    cases a with
    | zero =>
      refine ⟨0, 1, ?_⟩
      simp [Nat.gcd_zero_left]
    | succ a' =>
      let r := b % (a' + 1)
      have hr : r < a' + 1 := Nat.mod_lt b (Nat.succ_pos a')
      obtain ⟨x', y', hxy⟩ := ih r hr (a' + 1)
      let q := b / (a' + 1)
      have hdiv : (a' + 1) * q + r = b := Nat.div_add_mod b (a' + 1)
      have hgcd : Nat.gcd (a' + 1) b = Nat.gcd r (a' + 1) := Nat.gcd_rec (a' + 1) b
      refine ⟨y' - (q : Int) * x', x', ?_⟩
      rw [hgcd, ← hxy]
      have hdivI : ((a' + 1 : Nat) : Int) * (q : Int) + (r : Int) = (b : Int) := by
        exact_mod_cast hdiv
      have hr_eq : (r : Int) = (b : Int) - ((a' + 1 : Nat) : Int) * (q : Int) := by omega
      rw [hr_eq, Int.sub_mul, Int.mul_sub, Int.mul_assoc ((a' + 1 : Nat) : Int) (q : Int) x']
      omega

private theorem dvd_nat_of_dvd_int {d n : Nat} (h : (d : Int) ∣ (n : Int)) : d ∣ n := by
  obtain ⟨k, hk⟩ := h
  cases d with
  | zero =>
    simp at hk
    have : n = 0 := by omega
    subst this
    exact ⟨0, rfl⟩
  | succ d' =>
    have hk_nonneg : 0 ≤ k := by
      cases k with
      | ofNat m => exact Int.natCast_nonneg m
      | negSucc m =>
        have hpos : (0 : Int) < ((d' + 1 : Nat) : Int) := by omega
        have hneg : ((d' + 1 : Nat) : Int) * Int.negSucc m < 0 :=
          Int.mul_neg_of_pos_of_neg hpos (Int.negSucc_lt_zero m)
        omega
    refine ⟨k.toNat, ?_⟩
    have hk_eq : (k.toNat : Int) = k := Int.toNat_of_nonneg hk_nonneg
    have : (n : Int) = (((d' + 1) * k.toNat : Nat) : Int) := by
      push_cast
      rw [hk_eq]
      exact hk
    exact_mod_cast this

private theorem coprime_dvd_of_dvd_mul {a b c : Nat}
    (hg : Nat.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c := by
  obtain ⟨x, y, hxy⟩ := bezout_int a b
  rw [hg] at hxy
  obtain ⟨k, hk⟩ := hd
  have h1 : (a : Int) * (x * (c : Int)) + (b : Int) * (c : Int) * y = (c : Int) := by
    have := congrArg (fun z : Int => z * (c : Int)) hxy
    simp only [Int.add_mul] at this
    have ht1 : (a : Int) * x * (c : Int) = (a : Int) * (x * (c : Int)) := Int.mul_assoc _ _ _
    have ht2 : (b : Int) * y * (c : Int) = (b : Int) * (c : Int) * y := by
      rw [Int.mul_assoc, Int.mul_comm y (c : Int), ← Int.mul_assoc]
    omega
  have hkI : (b : Int) * (c : Int) = (a : Int) * (k : Int) := by exact_mod_cast hk
  rw [hkI, Int.mul_assoc, ← Int.mul_add] at h1
  exact dvd_nat_of_dvd_int ⟨x * (c : Int) + (k : Int) * y, h1.symm⟩

private theorem gcd_eq_one_of_dvd_gcd {a b : Nat}
    (h : ∀ d, d ∣ a → d ∣ b → d = 1) : Nat.gcd a b = 1 :=
  h (Nat.gcd a b) (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

private theorem coprime_mul_left {a b c : Nat}
    (ha : Nat.gcd a c = 1) (hb : Nat.gcd b c = 1) : Nat.gcd (a * b) c = 1 := by
  apply gcd_eq_one_of_dvd_gcd
  intro d hdab hdc
  have hda_gcd : Nat.gcd d a = 1 := by
    have h1 : Nat.gcd d a ∣ c := Nat.dvd_trans (Nat.gcd_dvd_left d a) hdc
    have h2 : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
    have h3 : Nat.gcd d a ∣ Nat.gcd a c := Nat.dvd_gcd h2 h1
    rw [ha] at h3
    exact Nat.dvd_one.mp h3
  have hdb : d ∣ b := coprime_dvd_of_dvd_mul hda_gcd hdab
  have hd1 : d ∣ Nat.gcd b c := Nat.dvd_gcd hdb hdc
  rw [hb] at hd1
  exact Nat.dvd_one.mp hd1

private theorem coprime_of_mul_left {a b c : Nat} (h : Nat.gcd (a * b) c = 1) :
    Nat.gcd a c = 1 := by
  have hd : Nat.gcd a c ∣ Nat.gcd (a * b) c :=
    Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left a c) (Nat.dvd_mul_right a b))
      (Nat.gcd_dvd_right a c)
  rw [h] at hd
  exact Nat.dvd_one.mp hd

private theorem coprime_of_mul_right {a b c : Nat} (h : Nat.gcd (a * b) c = 1) :
    Nat.gcd b c = 1 := by
  rw [Nat.mul_comm] at h
  exact coprime_of_mul_left h

private theorem coprime_pow_left {a c : Nat} (ha : Nat.gcd a c = 1) (k : Nat) :
    Nat.gcd (a ^ k) c = 1 := by
  induction k with
  | zero => simp [Nat.gcd_one_left]
  | succ k ih =>
    rw [Nat.pow_succ]
    exact coprime_mul_left ih ha

private theorem gcd_mod_left (a m : Nat) : Nat.gcd (a % m) m = Nat.gcd a m := by
  cases m with
  | zero => simp
  | succ m' =>
    rw [Nat.gcd_comm a (m' + 1), Nat.gcd_rec (m' + 1) a]

private theorem gcd_add_mul_right (a k u : Nat) : Nat.gcd (a + k * u) u = Nat.gcd a u := by
  rw [← gcd_mod_left (a + k * u) u, Nat.add_mul_mod_self_right, gcd_mod_left]

private theorem gcd_add_right (a u : Nat) : Nat.gcd (a + u) u = Nat.gcd a u := by
  have h := gcd_add_mul_right a 1 u
  rw [Nat.one_mul] at h
  exact h

private theorem gcd_sub_right {x u : Nat} (hx : x ≤ u) : Nat.gcd (u - x) u = Nat.gcd x u := by
  have h3 : (u - x) + x = u := Nat.sub_add_cancel hx
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd (u - x) u ∣ u - x := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (u - x) u ∣ (u - x) + x := h3.symm ▸ Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right h1).mp h2
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd x u ∣ x := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd x u ∣ (u - x) + x := h3.symm ▸ Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_left h1).mp h2

private theorem odd_gcd_two {u : Nat} (hu : u % 2 = 1) : Nat.gcd 2 u = 1 := by
  rw [Nat.gcd_rec 2 u, hu]
  decide

private theorem odd_gcd_eight {u : Nat} (hu : u % 2 = 1) : Nat.gcd 8 u = 1 := by
  have h2 := odd_gcd_two hu
  have h8 : (8 : Nat) = 2 ^ 3 := rfl
  rw [h8]
  exact coprime_pow_left h2 3

private theorem prime_not_dvd_imp_gcd_one {p a : Nat}
    (hp : IsPrime p) (hnd : ¬ p ∣ a) : Nat.gcd p a = 1 := by
  have hd := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  cases hd with
  | inl h1 => exact h1
  | inr h2 =>
    exfalso
    exact hnd (h2 ▸ Nat.gcd_dvd_right p a)

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (coprime_dvd_of_dvd_mul (prime_not_dvd_imp_gcd_one hp ha) h)

private theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  obtain ⟨p, ⟨hp2, hpn⟩, hmin⟩ := exists_min_nat (fun d => 2 ≤ d ∧ d ∣ n) ⟨n, hn, Nat.dvd_refl n⟩
  refine ⟨p, ⟨hp2, ?_⟩, hpn⟩
  intro d hdp
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨k, hk⟩ := hdp
    omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · have hd2 : 2 ≤ d := by omega
      have hdn : d ∣ n := Nat.dvd_trans hdp hpn
      have hle : p ≤ d := hmin d ⟨hd2, hdn⟩
      have hge : d ≤ p := Nat.le_of_dvd (by omega) hdp
      exact Or.inr (by omega)

private theorem exists_mod_inv {a u : Nat} (hu : 2 ≤ u) (hcop : Nat.gcd a u = 1) :
    ∃ b, IsUnit u b ∧ (a * b) % u = 1 := by
  obtain ⟨x, y, hxy⟩ := bezout_int a u
  rw [hcop] at hxy
  have huI : (0 : Int) < (u : Int) := by omega
  let bI : Int := x % (u : Int)
  have hb0 : 0 ≤ bI := Int.emod_nonneg x (by omega)
  have hbu : bI < (u : Int) := Int.emod_lt_of_pos x huI
  let b : Nat := bI.toNat
  have hbI : (b : Int) = bI := Int.toNat_of_nonneg hb0
  have hbuN : b < u := by omega
  have hcong : ((a * b : Nat) : Int) % (u : Int) = 1 := by
    have h1 : ((a * b : Nat) : Int) % (u : Int) = ((a : Int) * x) % (u : Int) := by
      push_cast
      rw [hbI, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (a : Int) * x = 1 + (u : Int) * (-y) := by
      rw [Int.mul_neg]
      omega
    rw [h2, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hmod : (a * b) % u = 1 := by exact_mod_cast hcong
  have hbpos : 1 ≤ b := by
    by_cases hb0' : b = 0
    · rw [hb0'] at hmod; simp at hmod
    · omega
  have hbcop : Nat.gcd b u = 1 := by
    have h1 : Nat.gcd (a * b) u = 1 := by
      rw [← gcd_mod_left (a * b) u, hmod, Nat.gcd_one_left]
    exact coprime_of_mul_right h1
  exact ⟨b, ⟨hbpos, hbuN, hbcop⟩, hmod⟩

private theorem isUnit_mul_mod {u a b : Nat} (hu : 2 ≤ u)
    (ha : Nat.gcd a u = 1) (hb : Nat.gcd b u = 1) :
    IsUnit u ((a * b) % u) := by
  have hcop : Nat.gcd ((a * b) % u) u = 1 := by
    rw [gcd_mod_left]
    exact coprime_mul_left ha hb
  have hlt : (a * b) % u < u := Nat.mod_lt _ (by omega)
  have hpos : 1 ≤ (a * b) % u := by
    by_cases hz : (a * b) % u = 0
    · rw [hz, Nat.gcd_zero_left] at hcop
      omega
    · omega
  exact ⟨hpos, hlt, hcop⟩

-- ============================================================================
-- Section 3: Core Coloring, Doubling & Self-Bootstrapping Absorption
-- ============================================================================

private theorem period_u_mul {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    {x k : Nat} (hx : 1 ≤ x) (hbound : x + k * u < 4 * u) :
    g (x + k * u) = g x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x + (k + 1) * u = (x + k * u) + u := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [h1]
    have h2 : g ((x + k * u) + u) = g (x + k * u) :=
      hg.period_u (x + k * u) (by omega) (by omega)
    rw [h2]
    exact ih (by omega)

private theorem g_eq_g_mod {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    {n : Nat} (hpos : 1 ≤ n % u) (hbound : n < 4 * u) :
    g n = g (n % u) := by
  have hdiv : n = n % u + (n / u) * u := by
    have h := Nat.div_add_mod n u
    rw [Nat.mul_comm] at h
    omega
  conv => lhs; rw [hdiv]
  exact period_u_mul hg hpos (by omega)

private theorem two_in_HMod {u : Nat} {g : Nat → Bool} (hu : 3 ≤ u) (hodd : u % 2 = 1)
    (hg : ValidColoring u g) : InHMod u g 2 := by
  refine ⟨odd_gcd_two hodd, ?_⟩
  intro x hx
  have hlt : 2 * x < 4 * u := by have := hx.2.1; omega
  have hmodpos : 1 ≤ (2 * x) % u := (isUnit_mul_mod (by omega) (odd_gcd_two hodd) hx.2.2).1
  have h2x : g (2 * x) = g ((2 * x) % u) := g_eq_g_mod hg hmodpos hlt
  rw [← h2x]
  cases hgx : g x with
  | true =>
    exact hg.mul_clean 2 x (by omega) hx.1 hlt hg.two_clean hgx
  | false =>
    cases h2 : g (2 * x) with
    | false => rfl
    | true =>
      have := hg.dvd_clean x (2 * x) hx.1 ⟨2, Nat.mul_comm 2 x⟩ hlt h2
      rw [hgx] at this
      exact absurd this (by decide)

private theorem inHMod_mul {u : Nat} {g : Nat → Bool} (hu : 2 ≤ u)
    {a b : Nat} (ha : InHMod u g a) (hb : InHMod u g b) :
    InHMod u g (a * b) := by
  refine ⟨coprime_mul_left ha.1 hb.1, ?_⟩
  intro x hx
  have hbx : IsUnit u ((b * x) % u) := isUnit_mul_mod hu hb.1 hx.2.2
  have h1 : ((a * b) * x) % u = (a * ((b * x) % u)) % u := by
    rw [Nat.mul_assoc, Nat.mul_mod a ((b * x) % u) u, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1, ha.2 _ hbx, hb.2 _ hx]

private theorem inHMod_pow {u : Nat} {g : Nat → Bool} (hu : 2 ≤ u)
    {a : Nat} (ha : InHMod u g a) (k : Nat) :
    InHMod u g (a ^ k) := by
  induction k with
  | zero =>
    refine ⟨Nat.gcd_one_left u, ?_⟩
    intro x hx
    simp [Nat.mod_eq_of_lt hx.2.1]
  | succ k ih =>
    rw [Nat.pow_succ]
    exact inHMod_mul hu ih ha

private theorem pow_two_in_HMod {u : Nat} {g : Nat → Bool} (hu : 3 ≤ u) (hodd : u % 2 = 1)
    (hg : ValidColoring u g) (k : Nat) : InHMod u g (2 ^ k) :=
  inHMod_pow (by omega) (two_in_HMod hu hodd hg) k

private theorem dirty_mul_inHMod {u : Nat} {g : Nat → Bool} (hu : 2 ≤ u)
    {h x : Nat} (hh : InHMod u g h) (hx : IsDirty u g x) :
    IsDirty u g ((h * x) % u) :=
  ⟨isUnit_mul_mod hu hh.1 hx.1.2.2, by rw [hh.2 x hx.1]; exact hx.2⟩

private theorem self_bootstrap_absorption {u q : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hg : ValidColoring u g)
    (hq1 : 1 ≤ q) (hqcop : Nat.gcd q u = 1)
    (hcover : ∀ x : Nat, IsUnit u x → ∃ h : Nat, InHMod u g h ∧ q * ((h * x) % u) < 4 * u) :
    g q = true ∧ InHMod u g q := by
  -- Step 1: Prove g q = true using x = q⁻¹ mod u
  obtain ⟨qinv, hqinv_unit, hqinv_mod⟩ := exists_mod_inv (by omega) hqcop
  obtain ⟨h0, hh0, hlt0⟩ := hcover qinv hqinv_unit
  let y0 := (h0 * qinv) % u
  have hqy0_mod : (q * y0) % u = (h0 * 1) % u := by
    have h1 : (q * y0) % u = (h0 * (q * qinv)) % u := by
      change (q * ((h0 * qinv) % u)) % u = _
      rw [Nat.mul_mod q ((h0 * qinv) % u) u, Nat.mod_mod, ← Nat.mul_mod]
      have hcomm : q * (h0 * qinv) = h0 * (q * qinv) := by
        rw [← Nat.mul_assoc, Nat.mul_comm q h0, Nat.mul_assoc]
      rw [hcomm]
    rw [h1, Nat.mul_mod h0 (q * qinv) u, hqinv_mod, Nat.mul_one, Nat.mod_mod, Nat.mul_one]
  have h1_unit : IsUnit u 1 := ⟨Nat.le_refl 1, by omega, Nat.gcd_one_left u⟩
  have hqy0_pos : 1 ≤ (q * y0) % u := by
    rw [hqy0_mod]
    exact (isUnit_mul_mod (by omega) hh0.1 h1_unit.2.2).1
  have hg_qy0 : g (q * y0) = true := by
    rw [g_eq_g_mod hg hqy0_pos hlt0, hqy0_mod, hh0.2 1 h1_unit, hg.one_clean]
  have hgq : g q = true := hg.dvd_clean q (q * y0) hq1 (Nat.dvd_mul_right q y0) hlt0 hg_qy0
  -- Step 2: Prove InHMod u g q
  refine ⟨hgq, hqcop, ?_⟩
  intro x hx
  obtain ⟨h, hh, hlt⟩ := hcover x hx
  let y := (h * x) % u
  have hy_unit : IsUnit u y := isUnit_mul_mod (by omega) hh.1 hx.2.2
  have hgy : g y = g x := hh.2 x hx
  have hqx_unit : IsUnit u ((q * x) % u) := isUnit_mul_mod (by omega) hqcop hx.2.2
  have hqy_mod : (q * y) % u = (h * ((q * x) % u)) % u := by
    change (q * ((h * x) % u)) % u = (h * ((q * x) % u)) % u
    rw [Nat.mul_mod q ((h * x) % u) u, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.mul_mod h ((q * x) % u) u, Nat.mod_mod, ← Nat.mul_mod]
    have hcomm : q * (h * x) = h * (q * x) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q h, Nat.mul_assoc]
    rw [hcomm]
  have hqy_pos : 1 ≤ (q * y) % u := by
    rw [hqy_mod]
    exact (isUnit_mul_mod (by omega) hh.1 hqx_unit.2.2).1
  have hg_qy : g (q * y) = g ((q * x) % u) := by
    rw [g_eq_g_mod hg hqy_pos hlt, hqy_mod, hh.2 _ hqx_unit]
  rw [← hg_qy]
  cases hgx : g x with
  | true =>
    have hgy_t : g y = true := by rw [hgy, hgx]
    exact hg.mul_clean q y hq1 hy_unit.1 hlt hgq hgy_t
  | false =>
    cases hgqy : g (q * y) with
    | false => rfl
    | true =>
      have hgy_t : g y = true :=
        hg.dvd_clean y (q * y) hy_unit.1 (Nat.dvd_mul_left y q) hlt hgqy
      rw [hgy, hgx] at hgy_t
      exact absurd hgy_t (by decide)

-- ============================================================================
-- Section 4: Orbit Minimum Exclusion & M(<2>) <= (u-1)/2 & P >= 11
-- ============================================================================

private theorem orbit_min_two {u : Nat} (hu : 3 ≤ u) (hodd : u % 2 = 1)
    {x : Nat} (hx : IsUnit u x) :
    ∃ k : Nat, 2 * ((2 ^ k * x) % u) < u := by
  let S : Nat → Prop := fun y => ∃ k : Nat, y = (2 ^ k * x) % u
  have hS0 : S x := ⟨0, by simp [Nat.mod_eq_of_lt hx.2.1]⟩
  obtain ⟨x0, ⟨k0, hk0⟩, hmin⟩ := exists_min_nat S ⟨x, hS0⟩
  have hx0_unit : IsUnit u x0 := by
    rw [hk0]
    exact isUnit_mul_mod (by omega) (coprime_pow_left (odd_gcd_two hodd) k0) hx.2.2
  refine ⟨k0, ?_⟩
  rw [← hk0]
  have hne : 2 * x0 ≠ u := by omega
  by_cases hlt : 2 * x0 < u
  · exact hlt
  · exfalso
    have hgt : u < 2 * x0 := by omega
    have hsub_lt : 2 * x0 - u < x0 := by have := hx0_unit.2.1; omega
    have hsub_eq : 2 * x0 - u = (2 ^ (k0 + 1) * x) % u := by
      have h1 : (2 * x0) % u = 2 * x0 - u := by
        have h2 : 2 * x0 = (2 * x0 - u) + u := by omega
        conv => lhs; rw [h2]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := hx0_unit.2.1; omega)]
      rw [← h1, hk0, Nat.pow_succ, Nat.mul_comm (2 ^ k0) 2, Nat.mul_assoc]
      rw [Nat.mul_mod 2 ((2 ^ k0 * x) % u) u, Nat.mod_mod, ← Nat.mul_mod]
    have hle : x0 ≤ 2 * x0 - u := hmin (2 * x0 - u) ⟨k0 + 1, hsub_eq⟩
    omega

private theorem absorb_le_eight {u q : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hq1 : 1 ≤ q) (hq8 : q ≤ 8) (hqcop : Nat.gcd q u = 1) :
    g q = true ∧ InHMod u g q := by
  apply self_bootstrap_absorption hu hg hq1 hqcop
  intro x hx
  obtain ⟨k, hk⟩ := orbit_min_two hu hodd hx
  refine ⟨2 ^ k, pow_two_in_HMod hu hodd hg k, ?_⟩
  have h1 : q * ((2 ^ k * x) % u) ≤ 8 * ((2 ^ k * x) % u) := Nat.mul_le_mul_right _ hq8
  omega

private theorem min_dirty_ge_11 {u P : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g) (hP : IsMinDirty u g P) :
    11 ≤ P := by
  have hP1 : 1 ≤ P := hP.1.1.1
  have hPcop : Nat.gcd P u = 1 := hP.1.1.2.2
  have hPg : g P = false := hP.1.2
  by_cases h8 : P ≤ 8
  · have htrue := (absorb_le_eight hu hodd hg hP1 h8 hPcop).1
    rw [hPg] at htrue
    exact absurd htrue (by decide)
  · by_cases h9 : P = 9
    · subst h9
      have h3cop : Nat.gcd 3 u = 1 := coprime_of_mul_left (b := 3) hPcop
      have hg3 : g 3 = true := (absorb_le_eight hu hodd hg (by omega) (by omega) h3cop).1
      have hg9 : g 9 = true := hg.mul_clean 3 3 (by omega) (by omega) (by omega) hg3 hg3
      rw [hPg] at hg9
      exact absurd hg9 (by decide)
    · by_cases h10 : P = 10
      · subst h10
        have h5cop : Nat.gcd 5 u = 1 := coprime_of_mul_right (a := 2) hPcop
        have hg5 : g 5 = true := (absorb_le_eight hu hodd hg (by omega) (by omega) h5cop).1
        have hg10 : g 10 = true := hg.mul_clean 2 5 (by omega) (by omega) (by omega) hg.two_clean hg5
        rw [hPg] at hg10
        exact absurd hg10 (by decide)
      · omega

private theorem min_dirty_two_mul_lt {u P : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g) (hP : IsMinDirty u g P) :
    2 * P < u := by
  have hlt : P < u := hP.1.1.2.1
  have hne : 2 * P ≠ u := by omega
  by_cases h : 2 * P < u
  · exact h
  · exfalso
    have hgt : u < 2 * P := by omega
    have hmod : (2 * P) % u = 2 * P - u := by
      have h2 : 2 * P = (2 * P - u) + u := by omega
      conv => lhs; rw [h2]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hdirty : IsDirty u g (2 * P - u) := by
      rw [← hmod]
      exact dirty_mul_inHMod (by omega) (two_in_HMod hu hodd hg) hP.1
    have hclean := hP.2 (2 * P - u) hdirty.1 (by omega)
    rw [hdirty.2] at hclean
    exact absurd hclean (by decide)

private theorem min_dirty_odd {u P : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g) (hP : IsMinDirty u g P) :
    P % 2 = 1 := by
  by_cases hev : P % 2 = 0
  · exfalso
    let q := P / 2
    have hPeq : P = 2 * q := by omega
    have hq1 : 1 ≤ q := by
      have := min_dirty_ge_11 hu hodd hg hP
      omega
    have hqlt : q < P := by omega
    have hqcop : Nat.gcd q u = 1 := coprime_of_mul_right (a := 2) (hPeq ▸ hP.1.1.2.2)
    have hqunit : IsUnit u q := ⟨hq1, by have := hP.1.1.2.1; omega, hqcop⟩
    have hgq : g q = true := hP.2 q hqunit hqlt
    have hgP : g P = true := by
      rw [hPeq]
      exact hg.mul_clean 2 q (by omega) hq1 (by have := hP.1.1.2.1; omega) hg.two_clean hgq
    rw [hP.1.2] at hgP
    exact absurd hgP (by decide)
  · omega

-- ============================================================================
-- Theorem 1: Infinite Dyadic Forbidden Bands
-- ============================================================================

theorem thm_dyadic_forbidden_bands
    {u P m : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g) (hP : IsMinDirty u g P)
    (hm : 1 ≤ m) :
    ¬ ((2 ^ m - 1) * u < 2 ^ (m + 1) * P ∧ (2 ^ (m + 1) - 1) * P < (2 ^ m - 1) * u) := by
  intro ⟨hleft, hright⟩
  have _ := hm
  have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hpow2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
  let x := 2 ^ (m + 1) * P - (2 ^ m - 1) * u
  have hxpos : 1 ≤ x := by omega
  have hxltP : x < P := by
    have hsub : (2 ^ (m + 1) - 1) * P = 2 ^ (m + 1) * P - P := by
      rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hxltU : x < u := Nat.lt_trans hxltP hP.1.1.2.1
  have hxeq : x + (2 ^ m - 1) * u = 2 ^ (m + 1) * P := by omega
  have hxmod : (2 ^ (m + 1) * P) % u = x := by
    rw [← hxeq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxltU]
  have hdirty : IsDirty u g x := by
    rw [← hxmod]
    exact dirty_mul_inHMod (by omega) (pow_two_in_HMod hu hodd hg (m + 1)) hP.1
  have hclean : g x = true := hP.2 x hdirty.1 hxltP
  rw [hdirty.2] at hclean
  exact absurd hclean (by decide)

-- ============================================================================
-- Theorem 2: 2-Adic Descent Killing P = (u - 1) / 2
-- ============================================================================

private theorem split_two_adic (n : Nat) (hn : 1 ≤ n) :
    ∃ v w : Nat, w % 2 = 1 ∧ n = 2 ^ v * w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · have hlt : n / 2 < n := by omega
      have hpos : 1 ≤ n / 2 := by omega
      obtain ⟨v, w, hwodd, heq⟩ := ih (n / 2) hlt hpos
      refine ⟨v + 1, w, hwodd, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc, ← heq]
      omega
    · refine ⟨0, n, by omega, by simp⟩

private theorem two_adic_descent_bound
    {u P Δ v w : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g) (hP : IsMinDirty u g P)
    (hΔ : 2 * P + Δ = u) (hv : 1 ≤ v) (hwodd : w % 2 = 1) (hfac : u + Δ = 2 ^ v * w) :
    w ≤ Δ := by
  have hchain : ∀ j : Nat, 1 ≤ j → j ≤ v → IsDirty u g (u - 2 ^ (v - j) * w) := by
    intro j hj1 hjv
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero =>
        have hv1 : 2 ^ v = 2 * 2 ^ (v - 1) := by
          have : v = (v - 1) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.pow_succ, Nat.mul_comm]
        have h2y : 2 * (2 ^ (v - 1) * w) = u + Δ := by
          rw [← Nat.mul_assoc, ← hv1, hfac]
        have heq : u - 2 ^ (v - 1) * w = P := by omega
        rw [heq]
        exact hP.1
      | succ j' =>
        have hprev := ih (by omega) (by omega)
        let yprev := u - 2 ^ (v - (j' + 1)) * w
        let ycur := u - 2 ^ (v - (j' + 2)) * w
        have hpow_step : 2 ^ (v - (j' + 1)) = 2 * 2 ^ (v - (j' + 2)) := by
          have : v - (j' + 1) = (v - (j' + 2)) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.pow_succ, Nat.mul_comm]
        have hle_u : 2 ^ (v - (j' + 1)) * w < u := by
          have h1 : 2 ^ (v - (j' + 1)) * w ≤ 2 ^ (v - 1) * w := by
            apply Nat.mul_le_mul_right
            exact Nat.pow_le_pow_right (by omega) (by omega)
          have hv1 : 2 ^ v = 2 * 2 ^ (v - 1) := by
            have : v = (v - 1) + 1 := by omega
            conv => lhs; rw [this]
            rw [Nat.pow_succ, Nat.mul_comm]
          have : 2 * (2 ^ (v - 1) * w) = u + Δ := by rw [← Nat.mul_assoc, ← hv1, hfac]
          have hΔlt : Δ < u := by
            have := hP.1.1.1
            omega
          omega
        have h2ycur : 2 * ycur = yprev + u := by
          have h1 : 2 ^ (v - (j' + 1)) * w = 2 * (2 ^ (v - (j' + 2)) * w) := by
            rw [hpow_step, Nat.mul_assoc]
          have h2 : 2 ^ (v - (j' + 2)) * w < u := by omega
          omega
        have hycur_pos : 1 ≤ ycur := by omega
        have hycur_lt : ycur < u := by
          have hpw : 1 ≤ 2 ^ (v - (j' + 2)) * w :=
            Nat.mul_pos (Nat.one_le_pow _ 2 (by omega)) (by omega)
          omega
        have hycur_cop : Nat.gcd ycur u = 1 := by
          have h1 : Nat.gcd (2 * ycur) u = 1 := by
            rw [h2ycur, gcd_add_right]
            exact hprev.1.2.2
          exact coprime_of_mul_right h1
        have hycur_unit : IsUnit u ycur := ⟨hycur_pos, hycur_lt, hycur_cop⟩
        refine ⟨hycur_unit, ?_⟩
        cases hgy : g ycur with
        | false => rfl
        | true =>
          exfalso
          have hg2 : g (2 * ycur) = true :=
            hg.mul_clean 2 ycur (by omega) hycur_pos (by omega) hg.two_clean hgy
          rw [h2ycur] at hg2
          have hgprev : g yprev = true := by
            have hp := hg.period_u yprev hprev.1.1 (by have := hprev.1.2.1; omega)
            rw [← hp]
            exact hg2
          rw [hprev.2] at hgprev
          exact absurd hgprev (by decide)
  have hyv : IsDirty u g (u - w) := by
    have h := hchain v hv (Nat.le_refl v)
    simpa [Nat.sub_self] using h
  have hw_lt : w < u := by
    have hv1 : 2 ^ v ≥ 2 := Nat.le_trans (by omega) (Nat.pow_le_pow_right (by omega) hv)
    have hΔlt : Δ < u := by have := hP.1.1.1; omega
    have h2w : 2 * w ≤ 2 ^ v * w := Nat.mul_le_mul_right w hv1
    omega
  let half := (u - w) / 2
  have h2half : 2 * half = u - w := by omega
  have hhalf_pos : 1 ≤ half := by
    have := hyv.1.1
    omega
  have hhalf_lt : half < u := by omega
  have hhalf_cop : Nat.gcd half u = 1 := coprime_of_mul_right (a := 2) (h2half ▸ hyv.1.2.2)
  have hhalf_unit : IsUnit u half := ⟨hhalf_pos, hhalf_lt, hhalf_cop⟩
  have hhalf_dirty : g half = false := by
    cases hgh : g half with
    | false => rfl
    | true =>
      exfalso
      have hg2 := hg.mul_clean 2 half (by omega) hhalf_pos (by omega) hg.two_clean hgh
      rw [h2half, hyv.2] at hg2
      exact absurd hg2 (by decide)
  have hPle : P ≤ half := by
    apply Classical.byContradiction
    intro hnot
    have hlt : half < P := by omega
    have hclean := hP.2 half hhalf_unit hlt
    rw [hhalf_dirty] at hclean
    exact absurd hclean (by decide)
  omega

private theorem pow_two_odd_mod_three (k : Nat) : (2 ^ (2 * k + 1)) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [he, Nat.pow_add, Nat.mul_comm]
    rw [h, Nat.mul_mod, ih]

theorem thm_P_ne_half_minus_one
    {u P : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g) (hP : IsMinDirty u g P) :
    2 * P + 1 ≠ u := by
  intro heq
  have hP11 : 11 ≤ P := min_dirty_ge_11 hu hodd hg hP
  obtain ⟨v, w, hwodd, hfac⟩ := split_two_adic (u + 1) (by omega)
  have hv1 : 1 ≤ v := by
    by_cases hv0 : v = 0
    · subst hv0; simp at hfac; omega
    · omega
  have hwle : w ≤ 1 := two_adic_descent_bound hu hodd hg hP heq hv1 hwodd hfac
  have hw1 : w = 1 := by omega
  rw [hw1, Nat.mul_one] at hfac
  have hv5 : 5 ≤ v := by
    by_cases hlt : v < 5
    · have hpow : 2 ^ v ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have h16 : 2 ^ 4 = 16 := rfl
      omega
    · omega
  by_cases hvodd : v % 2 = 1
  · let k := v / 2
    have hvk : v = 2 * k + 1 := by omega
    have hmod3 : (2 ^ v) % 3 = 2 := hvk ▸ pow_two_odd_mod_three k
    have hu3 : u % 3 = 1 := by omega
    have h3cop : Nat.gcd 3 u = 1 := by
      rw [Nat.gcd_rec 3 u, hu3]
      decide
    let z := P - 1
    have hz1 : 1 ≤ z := by omega
    have hzlt : z < P := by omega
    have h2z : 2 * z + 3 = u := by omega
    have hzcop : Nat.gcd z u = 1 := by
      have h1 : Nat.gcd (2 * z) u = 1 := by
        have hsub : 2 * z = u - 3 := by omega
        rw [hsub, gcd_sub_right (by omega)]
        exact h3cop
      exact coprime_of_mul_right h1
    have hgz : g z = true := hP.2 z ⟨hz1, by omega, hzcop⟩ hzlt
    have h3P : z + u = 3 * P := by omega
    have hg3P : g (3 * P) = true := by
      rw [← h3P, hg.period_u z hz1 (by omega)]
      exact hgz
    have hgP : g P = true :=
      hg.dvd_clean P (3 * P) hP.1.1.1 ⟨3, Nat.mul_comm 3 P⟩ (by omega) hg3P
    rw [hP.1.2] at hgP
    exact absurd hgP (by decide)
  · let k := v / 2
    have hvk : v = 2 * k := by omega
    have hk3 : 3 ≤ k := by omega
    let B := 2 ^ k
    have hB8 : 8 ≤ B := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk3
    have hB2 : B * B = u + 1 := by
      change 2 ^ k * 2 ^ k = u + 1
      rw [← Nat.pow_add, ← Nat.two_mul, ← hvk, ← hfac]
    let a := B - 3
    let b := B + 3
    have hab : a * b + 8 = u := by
      have hdiff : (B - 3) * (B + 3) + 9 = B * B := by
        have h1 : (B - 3) * (B + 3) + 3 * (B + 3) = B * (B + 3) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : B * (B + 3) = B * B + 3 * B := by
          rw [Nat.mul_add, Nat.mul_comm B 3]
        omega
      change (B - 3) * (B + 3) + 8 = u
      omega
    have hab_cop : Nat.gcd (a * b) u = 1 := by
      have hsub : a * b = u - 8 := by omega
      rw [hsub, gcd_sub_right (by omega)]
      exact odd_gcd_eight hodd
    have ha_cop : Nat.gcd a u = 1 := coprime_of_mul_left hab_cop
    have hb_cop : Nat.gcd b u = 1 := coprime_of_mul_right hab_cop
    have hb_lt_P : b < P := by
      have h4B : 4 * B ≤ B * B := Nat.mul_le_mul_right B (by omega)
      omega
    have ha_lt_P : a < P := by omega
    have hga : g a = true := hP.2 a ⟨by omega, Nat.lt_trans ha_lt_P hP.1.1.2.1, ha_cop⟩ ha_lt_P
    have hgb : g b = true := hP.2 b ⟨by omega, Nat.lt_trans hb_lt_P hP.1.1.2.1, hb_cop⟩ hb_lt_P
    have hg8 : g (u - 8) = true := by
      have h1 : a * b = u - 8 := by omega
      rw [← h1]
      exact hg.mul_clean a b (by omega) (by omega) (by omega) hga hgb
    have hg4 : g (u - 4) = true := by
      have h1 : (u - 8) + u = 2 * (u - 4) := by omega
      have h2 : g (2 * (u - 4)) = true := by
        rw [← h1, hg.period_u (u - 8) (by omega) (by omega)]
        exact hg8
      exact hg.dvd_clean (u - 4) (2 * (u - 4)) (by omega) (Nat.dvd_mul_left _ 2) (by omega) h2
    have hg2 : g (u - 2) = true := by
      have h1 : (u - 4) + u = 2 * (u - 2) := by omega
      have h2 : g (2 * (u - 2)) = true := by
        rw [← h1, hg.period_u (u - 4) (by omega) (by omega)]
        exact hg4
      exact hg.dvd_clean (u - 2) (2 * (u - 2)) (by omega) (Nat.dvd_mul_left _ 2) (by omega) h2
    have hg1 : g (u - 1) = true := by
      have h1 : (u - 2) + u = 2 * (u - 1) := by omega
      have h2 : g (2 * (u - 1)) = true := by
        rw [← h1, hg.period_u (u - 2) (by omega) (by omega)]
        exact hg2
      exact hg.dvd_clean (u - 1) (2 * (u - 1)) (by omega) (Nat.dvd_mul_left _ 2) (by omega) h2
    have hgP : g P = true := by
      have h1 : u - 1 = 2 * P := by omega
      rw [h1] at hg1
      exact hg.dvd_clean P (2 * P) hP.1.1.1 (Nat.dvd_mul_left P 2) (by omega) hg1
    rw [hP.1.2] at hgP
    exact absurd hgP (by decide)

-- ============================================================================
-- Theorem 3: Right-End Bound for 3 ∤ u (P ≤ u / 4)
-- ============================================================================

theorem thm_right_bound_not_dvd_3
    {u P : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (h3 : u % 3 ≠ 0)
    (hg : ValidColoring u g) (hP : IsMinDirty u g P) :
    4 * P ≤ u := by
  apply Classical.byContradiction
  intro hnot
  have hgt : u < 4 * P := by omega
  have h2P : 2 * P < u := min_dirty_two_mul_lt hu hodd hg hP
  have hP11 : 11 ≤ P := min_dirty_ge_11 hu hodd hg hP
  have hPodd : P % 2 = 1 := min_dirty_odd hu hodd hg hP
  have h3cop : Nat.gcd 3 u = 1 := by
    rw [Nat.gcd_rec 3 u]
    have : u % 3 = 1 ∨ u % 3 = 2 := by omega
    cases this with
    | inl h => rw [h]; decide
    | inr h => rw [h]; decide
  have hg3 : g 3 = true := hP.2 3 ⟨by omega, by omega, h3cop⟩ (by omega)
  have hP3 : P % 3 ≠ 0 := by
    intro h0
    let k := P / 3
    have hPk : P = 3 * k := by omega
    have hkcop : Nat.gcd k u = 1 := coprime_of_mul_right (a := 3) (hPk ▸ hP.1.1.2.2)
    have hgk : g k = true := hP.2 k ⟨by omega, by omega, hkcop⟩ (by omega)
    have hgP : g P = true := by
      rw [hPk]
      exact hg.mul_clean 3 k (by omega) (by omega) (by omega) hg3 hgk
    rw [hP.1.2] at hgP
    exact absurd hgP (by decide)
  by_cases hsame : P % 3 = u % 3
  · let z := (4 * P - u) / 3
    have h3z : 3 * z = 4 * P - u := by omega
    have hzcop : Nat.gcd z u = 1 := by
      have h1 : Nat.gcd (3 * z) u = 1 := by
        have h2 : 3 * z + u = 4 * P := by omega
        rw [← gcd_add_right (3 * z) u, h2]
        exact coprime_mul_left (coprime_pow_left (odd_gcd_two hodd) 2) hP.1.1.2.2
      exact coprime_of_mul_right h1
    have hzlt : z < P := by omega
    have hgz : g z = true := hP.2 z ⟨by omega, by omega, hzcop⟩ hzlt
    have hg3z : g (3 * z) = true :=
      hg.mul_clean 3 z (by omega) (by omega) (by omega) hg3 hgz
    have hg4P : g (4 * P) = true := by
      have h1 : 3 * z + u = 4 * P := by omega
      rw [← h1, hg.period_u (3 * z) (by omega) (by omega)]
      exact hg3z
    have hgP : g P = true :=
      hg.dvd_clean P (4 * P) hP.1.1.1 (Nat.dvd_mul_left P 4) (by omega) hg4P
    rw [hP.1.2] at hgP
    exact absurd hgP (by decide)
  · have hsum3 : (P + u) % 3 = 0 := by
      have hP3' : P % 3 = 1 ∨ P % 3 = 2 := by omega
      have hu3' : u % 3 = 1 ∨ u % 3 = 2 := by omega
      rcases hP3' with hp1 | hp2 <;> rcases hu3' with hu1 | hu2 <;> omega
    have hsum2 : (P + u) % 2 = 0 := by omega
    have hsum6 : (P + u) % 6 = 0 := by omega
    let z := (P + u) / 6
    have h6z : 6 * z = P + u := by omega
    have hzcop : Nat.gcd z u = 1 := by
      have h1 : Nat.gcd (6 * z) u = 1 := by
        rw [h6z, gcd_add_right]
        exact hP.1.1.2.2
      exact coprime_of_mul_right h1
    have hzlt : z < P := by omega
    have hgz : g z = true := hP.2 z ⟨by omega, by omega, hzcop⟩ hzlt
    have hg6 : g 6 = true := hg.mul_clean 2 3 (by omega) (by omega) (by omega) hg.two_clean hg3
    have hg6z : g (6 * z) = true :=
      hg.mul_clean 6 z (by omega) (by omega) (by omega) hg6 hgz
    rw [h6z, hg.period_u P hP.1.1.1 (by omega)] at hg6z
    rw [hP.1.2] at hg6z
    exact absurd hg6z (by decide)

-- ============================================================================
-- Section 5: Finite-State Doubling Automaton Infrastructure (Theorems 4, 5, 6)
-- ============================================================================

private def step2 (u x : Nat) : Nat := (2 * x) % u

private theorem step2_dirty {u x : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g) (hx : IsDirty u g x) :
    IsDirty u g (step2 u x) :=
  dirty_mul_inHMod (by omega) (two_in_HMod hu hodd hg) hx

private theorem step2_eq_bit0 {u x : Nat} (h : 2 * x < u) : step2 u x = 2 * x :=
  Nat.mod_eq_of_lt h

private theorem step2_eq_bit1 {u x : Nat} (hx : x < u) (h : u < 2 * x) :
    step2 u x = 2 * x - u := by
  unfold step2
  have h1 : 2 * x = (2 * x - u) + u := by omega
  conv => lhs; rw [h1]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem no_zero_zero {u P x : Nat} {g : Nat → Bool}
    (hodd : u % 2 = 1) (hP : IsMinDirty u g P)
    (h4P : u < 4 * P) (hx : IsDirty u g x) (h0 : 2 * x < u) :
    u < 2 * step2 u x := by
  have h1 : step2 u x = 2 * x := step2_eq_bit0 h0
  rw [h1]
  have hPx : P ≤ x := by
    apply Classical.byContradiction
    intro hnot
    have hclean := hP.2 x hx.1 (by omega)
    rw [hx.2] at hclean
    exact absurd hclean (by decide)
  have hne : 4 * x ≠ u := by omega
  omega

private theorem dirty_not_dvd_add_mul {u P q x k : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hP : IsMinDirty u g P)
    (hq1 : 1 ≤ q) (hgq : g q = true)
    (hx : IsDirty u g x) (hltP : x + k * u < q * P) (hlt4 : x + k * u < 4 * u)
    (hdvd : (x + k * u) % q = 0) : False := by
  let z := (x + k * u) / q
  have hqz : q * z = x + k * u := by
    dsimp only [z]
    have hdiv := Nat.div_add_mod (x + k * u) q
    omega
  have hz1 : 1 ≤ z := by
    by_cases hz0 : z = 0
    · exfalso
      have h0 : x + k * u = 0 := by rw [← hqz, hz0, Nat.mul_zero]
      have := hx.1.1
      omega
    · exact Nat.pos_of_ne_zero hz0
  have hzltP : z < P := by
    apply Classical.byContradiction
    intro hnot
    have hge : P ≤ z := by omega
    have := Nat.mul_le_mul_left q hge
    omega
  have hzcop : Nat.gcd z u = 1 := by
    have h1 : Nat.gcd (q * z) u = 1 := by
      rw [hqz, gcd_add_mul_right]
      exact hx.1.2.2
    exact coprime_of_mul_right h1
  have hgz : g z = true := hP.2 z ⟨hz1, Nat.lt_trans hzltP hP.1.1.2.1, hzcop⟩ hzltP
  have hgqz : g (q * z) = true := hg.mul_clean q z hq1 hz1 (by omega) hgq hgz
  rw [hqz, period_u_mul hg hx.1.1 hlt4, hx.2] at hgqz
  exact absurd hgqz (by decide)

private theorem state_step_bit0 {u q inv x : Nat} (h0 : 2 * x < u) :
    ((step2 u x) * inv) % q = (2 * ((x * inv) % q)) % q := by
  rw [step2_eq_bit0 h0, Nat.mul_assoc, Nat.mul_mod 2 (x * inv) q,
      Nat.mul_mod 2 ((x * inv) % q) q, Nat.mod_mod]

private theorem state_step_bit1 {u q inv x : Nat}
    (hq : 1 ≤ q) (hinv : (u * inv) % q = 1) (hx : x < u) (h1 : u < 2 * x) :
    ((step2 u x) * inv) % q = (2 * ((x * inv) % q) + q - 1) % q := by
  rw [step2_eq_bit1 hx h1]
  have hadd : (2 * x - u) * inv + u * inv = 2 * (x * inv) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_assoc]
  have hmod1 : (((2 * x - u) * inv) % q + 1) % q = (2 * ((x * inv) % q)) % q := by
    rw [← hinv, ← Nat.add_mod, hadd, Nat.mul_mod 2 (x * inv) q,
        Nat.mul_mod 2 ((x * inv) % q) q, Nat.mod_mod]
  let a := ((2 * x - u) * inv) % q
  let m := (2 * ((x * inv) % q)) % q
  have ha_lt : a < q := Nat.mod_lt _ (by omega)
  have hm_lt : m < q := Nat.mod_lt _ (by omega)
  have hmod2 : (2 * ((x * inv) % q) + q - 1) % q = (m + (q - 1)) % q := by
    have hsub : 2 * ((x * inv) % q) + q - 1 = 2 * ((x * inv) % q) + (q - 1) := by omega
    rw [hsub, Nat.add_mod (2 * ((x * inv) % q)) (q - 1) q, Nat.add_mod m (q - 1) q, Nat.mod_mod]
  change a = (2 * ((x * inv) % q) + q - 1) % q
  rw [hmod2]
  change (a + 1) % q = m at hmod1
  by_cases ha_top : a + 1 = q
  · have hm0 : m = 0 := by rw [← hmod1, ha_top, Nat.mod_self]
    rw [hm0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : a + 1 < q := by omega
    have hmeq : m = a + 1 := by rw [← hmod1, Nat.mod_eq_of_lt hlt]
    rw [hmeq]
    have hsum : a + 1 + (q - 1) = a + q := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]

private theorem dvd_of_state {u q inv x k : Nat}
    (hinv : (u * inv) % q = 1) (hstate : ((x * inv) % q + k) % q = 0) :
    (x + k * u) % q = 0 := by
  have h1 : ((x + k * u) * inv) % q = 0 := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mod, Nat.mul_mod k (u * inv) q, hinv]
    simpa [Nat.mod_mod] using hstate
  have h2 : ((x + k * u) * (u * inv)) % q = 0 := by
    have hcomm : (x + k * u) * (u * inv) = u * ((x + k * u) * inv) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (x + k * u) u, Nat.mul_assoc]
    rw [hcomm, Nat.mul_mod, h1, Nat.mul_zero, Nat.zero_mod]
  rw [Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod] at h2
  exact h2

-- ============================================================================
-- Theorem 4: Right-End Bound for 5 ∤ u (8 * P ≤ 3 * u)
-- ============================================================================

private def invMod5 (u : Nat) : Nat :=
  match u % 5 with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | _ => 4

private theorem invMod5_spec {u : Nat} (h5 : u % 5 ≠ 0) : (u * invMod5 u) % 5 = 1 := by
  unfold invMod5
  rw [Nat.mul_mod]
  have h : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
  rcases h with h | h | h | h <;> simp [h]

theorem thm_right_bound_not_dvd_5
    {u P : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (h5 : u % 5 ≠ 0)
    (hg : ValidColoring u g) (hP : IsMinDirty u g P) :
    8 * P ≤ 3 * u := by
  apply Classical.byContradiction
  intro hnot
  have hgt : 3 * u < 8 * P := by omega
  have h4P : u < 4 * P := by omega
  have hP11 : 11 ≤ P := min_dirty_ge_11 hu hodd hg hP
  have hPu : P < u := hP.1.1.2.1
  have h5cop : Nat.gcd 5 u = 1 := by
    rw [Nat.gcd_rec 5 u]
    have : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
    rcases this with h | h | h | h <;> (rw [h]; decide)
  have hg5 : g 5 = true := hP.2 5 ⟨by omega, by omega, h5cop⟩ (by omega)
  let inv := invMod5 u
  have hinv : (u * inv) % 5 = 1 := invMod5_spec h5
  let r : Nat → Nat := fun x => (x * inv) % 5
  have h011 : ∀ x, IsDirty u g x → 2 * x < u →
      u < 2 * step2 u x ∧ u < 2 * step2 u (step2 u x) := by
    intro x hx h0
    have hb1 : u < 2 * step2 u x := no_zero_zero hodd hP h4P hx h0
    refine ⟨hb1, ?_⟩
    have hx1_eq : step2 u x = 2 * x := step2_eq_bit0 h0
    have hx2_eq : step2 u (step2 u x) = 4 * x - u := by
      rw [step2_eq_bit1 (by omega) hb1, hx1_eq]
      omega
    have hPx : P ≤ x := by
      apply Classical.byContradiction
      intro hn; have hc := hP.2 x hx.1 (by omega); rw [hx.2] at hc; exact absurd hc (by decide)
    rw [hx2_eq]
    omega
  have hr0 : ∀ x, IsDirty u g x → r x ≠ 0 := by
    intro x hx hrx
    have hdvd : (x + 0 * u) % 5 = 0 := dvd_of_state hinv (by change (r x + 0) % 5 = 0; omega)
    exact dirty_not_dvd_add_mul hg hP (by omega) hg5 hx (by have := hx.1.2.1; omega)
      (by have := hx.1.2.1; omega) hdvd
  have hr4_bit1 : ∀ x, IsDirty u g x → r x = 4 → u < 2 * x := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · exfalso
      have hdvd : (x + 1 * u) % 5 = 0 := dvd_of_state hinv (by change (r x + 1) % 5 = 0; omega)
      exact dirty_not_dvd_add_mul hg hP (by omega) hg5 hx (by omega) (by omega) hdvd
    · omega
  have hr1 : ∀ x, IsDirty u g x → r x ≠ 1 := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx hrx
      by_cases h0 : 2 * x < u
      · have ⟨hb1, hb2⟩ := h011 x hx h0
        let x1 := step2 u x
        have hx1 : IsDirty u g x1 := step2_dirty hu hodd hg hx
        have hr_x1 : r x1 = 2 := by
          change ((step2 u x) * inv) % 5 = 2
          rw [state_step_bit0 h0]
          change (2 * r x) % 5 = 2
          omega
        let x2 := step2 u x1
        have hx2 : IsDirty u g x2 := step2_dirty hu hodd hg hx1
        have hr_x2 : r x2 = 3 := by
          change ((step2 u x1) * inv) % 5 = 3
          rw [state_step_bit1 (by omega) hinv hx1.1.2.1 hb1]
          change (2 * r x1 + 5 - 1) % 5 = 3
          omega
        let x3 := step2 u x2
        have hx3 : IsDirty u g x3 := step2_dirty hu hodd hg hx2
        have hr_x3 : r x3 = 0 := by
          change ((step2 u x2) * inv) % 5 = 0
          rw [state_step_bit1 (by omega) hinv hx2.1.2.1 hb2]
          change (2 * r x2 + 5 - 1) % 5 = 0
          omega
        exact hr0 x3 hx3 hr_x3
      · have hb1 : u < 2 * x := by omega
        let x1 := step2 u x
        have hx1 : IsDirty u g x1 := step2_dirty hu hodd hg hx
        have hx1_lt : x1 < x := by
          change step2 u x < x
          rw [step2_eq_bit1 hx.1.2.1 hb1]
          have := hx.1.2.1
          omega
        have hr_x1 : r x1 = 1 := by
          change ((step2 u x) * inv) % 5 = 1
          rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
          change (2 * r x + 5 - 1) % 5 = 1
          omega
        exact ih x1 hx1_lt hx1 hr_x1
  have hr3 : ∀ x, IsDirty u g x → r x ≠ 3 := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · have hx1 := step2_dirty hu hodd hg hx
      have hr_x1 : r (step2 u x) = 1 := by
        change ((step2 u x) * inv) % 5 = 1
        rw [state_step_bit0 h0]
        change (2 * r x) % 5 = 1
        omega
      exact hr1 _ hx1 hr_x1
    · have hb1 : u < 2 * x := by omega
      have hx1 := step2_dirty hu hodd hg hx
      have hr_x1 : r (step2 u x) = 0 := by
        change ((step2 u x) * inv) % 5 = 0
        rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
        change (2 * r x + 5 - 1) % 5 = 0
        omega
      exact hr0 _ hx1 hr_x1
  have hr2 : ∀ x, IsDirty u g x → r x ≠ 2 := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · have ⟨hb1, hb2⟩ := h011 x hx h0
      let x1 := step2 u x
      have hx1 := step2_dirty hu hodd hg hx
      have hr_x1 : r x1 = 4 := by
        change ((step2 u x) * inv) % 5 = 4
        rw [state_step_bit0 h0]
        change (2 * r x) % 5 = 4
        omega
      let x2 := step2 u x1
      have hx2 := step2_dirty hu hodd hg hx1
      have hr_x2 : r x2 = 2 := by
        change ((step2 u x1) * inv) % 5 = 2
        rw [state_step_bit1 (by omega) hinv hx1.1.2.1 hb1]
        change (2 * r x1 + 5 - 1) % 5 = 2
        omega
      let x3 := step2 u x2
      have hx3 := step2_dirty hu hodd hg hx2
      have hr_x3 : r x3 = 3 := by
        change ((step2 u x2) * inv) % 5 = 3
        rw [state_step_bit1 (by omega) hinv hx2.1.2.1 hb2]
        change (2 * r x2 + 5 - 1) % 5 = 3
        omega
      exact hr3 x3 hx3 hr_x3
    · have hb1 : u < 2 * x := by omega
      have hx1 := step2_dirty hu hodd hg hx
      have hr_x1 : r (step2 u x) = 3 := by
        change ((step2 u x) * inv) % 5 = 3
        rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
        change (2 * r x + 5 - 1) % 5 = 3
        omega
      exact hr3 _ hx1 hr_x1
  have hr4 : ∀ x, IsDirty u g x → r x ≠ 4 := by
    intro x hx hrx
    have hb1 := hr4_bit1 x hx hrx
    have hx1 := step2_dirty hu hodd hg hx
    have hr_x1 : r (step2 u x) = 2 := by
      change ((step2 u x) * inv) % 5 = 2
      rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
      change (2 * r x + 5 - 1) % 5 = 2
      omega
    exact hr2 _ hx1 hr_x1
  have hlt5 : r P < 5 := Nat.mod_lt _ (by omega)
  have h0 := hr0 P hP.1
  have h1 := hr1 P hP.1
  have h2 := hr2 P hP.1
  have h3 := hr3 P hP.1
  have h4 := hr4 P hP.1
  omega

-- ============================================================================
-- Theorem 5: Right-End Bound for 7 ∤ u (14 * P ≤ 5 * u)
-- ============================================================================

private def invMod7 (u : Nat) : Nat :=
  match u % 7 with
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3
  | _ => 6

private theorem invMod7_spec {u : Nat} (h7 : u % 7 ≠ 0) : (u * invMod7 u) % 7 = 1 := by
  unfold invMod7
  rw [Nat.mul_mod]
  have h : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 3 ∨ u % 7 = 4 ∨ u % 7 = 5 ∨ u % 7 = 6 := by omega
  rcases h with h | h | h | h | h | h <;> simp [h]

theorem thm_right_bound_not_dvd_7
    {u P : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (h7 : u % 7 ≠ 0)
    (hg : ValidColoring u g) (hP : IsMinDirty u g P) :
    14 * P ≤ 5 * u := by
  apply Classical.byContradiction
  intro hnot
  have hgt : 5 * u < 14 * P := by omega
  have h4P : u < 4 * P := by omega
  have hP11 : 11 ≤ P := min_dirty_ge_11 hu hodd hg hP
  have hPu : P < u := hP.1.1.2.1
  have h7cop : Nat.gcd 7 u = 1 := by
    rw [Nat.gcd_rec 7 u]
    have h : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 3 ∨ u % 7 = 4 ∨ u % 7 = 5 ∨ u % 7 = 6 := by omega
    rcases h with h | h | h | h | h | h <;> (rw [h]; decide)
  have hg7 : g 7 = true := hP.2 7 ⟨by omega, by omega, h7cop⟩ (by omega)
  let inv := invMod7 u
  have hinv : (u * inv) % 7 = 1 := invMod7_spec h7
  let r : Nat → Nat := fun x => (x * inv) % 7
  have hr0 : ∀ x, IsDirty u g x → r x ≠ 0 := by
    intro x hx hrx
    have hdvd : (x + 0 * u) % 7 = 0 := dvd_of_state hinv (by change (r x + 0) % 7 = 0; omega)
    exact dirty_not_dvd_add_mul hg hP (by omega) hg7 hx (by have := hx.1.2.1; omega)
      (by have := hx.1.2.1; omega) hdvd
  have hr6 : ∀ x, IsDirty u g x → r x ≠ 6 := by
    intro x hx hrx
    have hdvd : (x + 1 * u) % 7 = 0 := dvd_of_state hinv (by change (r x + 1) % 7 = 0; omega)
    exact dirty_not_dvd_add_mul hg hP (by omega) hg7 hx (by have := hx.1.2.1; omega)
      (by have := hx.1.2.1; omega) hdvd
  have hr5_bit1 : ∀ x, IsDirty u g x → r x = 5 → u < 2 * x := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · exfalso
      have hdvd : (x + 2 * u) % 7 = 0 := dvd_of_state hinv (by change (r x + 2) % 7 = 0; omega)
      exact dirty_not_dvd_add_mul hg hP (by omega) hg7 hx (by omega) (by omega) hdvd
    · omega
  have hr3_bit1 : ∀ x, IsDirty u g x → r x = 3 → u < 2 * x := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · exfalso
      have hx1 := step2_dirty hu hodd hg hx
      have hr1 : r (step2 u x) = 6 := by
        change ((step2 u x) * inv) % 7 = 6
        rw [state_step_bit0 h0]
        change (2 * r x) % 7 = 6
        omega
      exact hr6 _ hx1 hr1
    · omega
  have hr4_bit0 : ∀ x, IsDirty u g x → r x = 4 → 2 * x < u := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · exact h0
    · exfalso
      have hb1 : u < 2 * x := by omega
      have hx1 := step2_dirty hu hodd hg hx
      have hr1 : r (step2 u x) = 0 := by
        change ((step2 u x) * inv) % 7 = 0
        rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
        change (2 * r x + 7 - 1) % 7 = 0
        omega
      exact hr0 _ hx1 hr1
  have hr2_bit1 : ∀ x, IsDirty u g x → r x = 2 → u < 2 * x := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · exfalso
      have hb1 := no_zero_zero hodd hP h4P hx h0
      have hx1 := step2_dirty hu hodd hg hx
      have hr1 : r (step2 u x) = 4 := by
        change ((step2 u x) * inv) % 7 = 4
        rw [state_step_bit0 h0]
        change (2 * r x) % 7 = 4
        omega
      have h40 := hr4_bit0 _ hx1 hr1
      omega
    · omega
  have hr235 : ∀ x, IsDirty u g x → r x ≠ 2 ∧ r x ≠ 3 ∧ r x ≠ 5 := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      have hstep : ∀ (hb1 : u < 2 * x),
          r (step2 u x) ≠ 2 ∧ r (step2 u x) ≠ 3 ∧ r (step2 u x) ≠ 5 := by
        intro hb1
        have hx1 := step2_dirty hu hodd hg hx
        have hlt : step2 u x < x := by
          rw [step2_eq_bit1 hx.1.2.1 hb1]; have := hx.1.2.1; omega
        exact ih (step2 u x) hlt hx1
      refine ⟨?_, ?_, ?_⟩
      · intro hrx
        have hb1 := hr2_bit1 x hx hrx
        have hr1 : r (step2 u x) = 3 := by
          change ((step2 u x) * inv) % 7 = 3
          rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
          change (2 * r x + 7 - 1) % 7 = 3; omega
        exact (hstep hb1).2.1 hr1
      · intro hrx
        have hb1 := hr3_bit1 x hx hrx
        have hr1 : r (step2 u x) = 5 := by
          change ((step2 u x) * inv) % 7 = 5
          rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
          change (2 * r x + 7 - 1) % 7 = 5; omega
        exact (hstep hb1).2.2 hr1
      · intro hrx
        have hb1 := hr5_bit1 x hx hrx
        have hr1 : r (step2 u x) = 2 := by
          change ((step2 u x) * inv) % 7 = 2
          rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
          change (2 * r x + 7 - 1) % 7 = 2; omega
        exact (hstep hb1).1 hr1
  have hr1 : ∀ x, IsDirty u g x → r x ≠ 1 := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx hrx
      by_cases h0 : 2 * x < u
      · have hx1 := step2_dirty hu hodd hg hx
        have hr_x1 : r (step2 u x) = 2 := by
          change ((step2 u x) * inv) % 7 = 2
          rw [state_step_bit0 h0]
          change (2 * r x) % 7 = 2; omega
        exact (hr235 _ hx1).1 hr_x1
      · have hb1 : u < 2 * x := by omega
        have hx1 := step2_dirty hu hodd hg hx
        have hlt : step2 u x < x := by
          rw [step2_eq_bit1 hx.1.2.1 hb1]; have := hx.1.2.1; omega
        have hr_x1 : r (step2 u x) = 1 := by
          change ((step2 u x) * inv) % 7 = 1
          rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
          change (2 * r x + 7 - 1) % 7 = 1; omega
        exact ih _ hlt hx1 hr_x1
  have hr4 : ∀ x, IsDirty u g x → r x ≠ 4 := by
    intro x hx hrx
    have h0 := hr4_bit0 x hx hrx
    have hx1 := step2_dirty hu hodd hg hx
    have hr_x1 : r (step2 u x) = 1 := by
      change ((step2 u x) * inv) % 7 = 1
      rw [state_step_bit0 h0]
      change (2 * r x) % 7 = 1; omega
    exact hr1 _ hx1 hr_x1
  have hlt7 : r P < 7 := Nat.mod_lt _ (by omega)
  have h0 := hr0 P hP.1
  have h1 := hr1 P hP.1
  have ⟨h2, h3, h5⟩ := hr235 P hP.1
  have h4 := hr4 P hP.1
  have h6 := hr6 P hP.1
  omega

-- ============================================================================
-- Theorem 6: Right-End Bound for 11 ∤ u, u ≥ 41 (11 * P ≤ 3 * u)
-- ============================================================================

private def invMod11 (u : Nat) : Nat :=
  match u % 11 with
  | 1 => 1
  | 2 => 6
  | 3 => 4
  | 4 => 3
  | 5 => 9
  | 6 => 2
  | 7 => 8
  | 8 => 7
  | 9 => 5
  | _ => 10

private theorem invMod11_spec {u : Nat} (h11 : u % 11 ≠ 0) : (u * invMod11 u) % 11 = 1 := by
  unfold invMod11
  rw [Nat.mul_mod]
  have h : u % 11 = 1 ∨ u % 11 = 2 ∨ u % 11 = 3 ∨ u % 11 = 4 ∨ u % 11 = 5 ∨
           u % 11 = 6 ∨ u % 11 = 7 ∨ u % 11 = 8 ∨ u % 11 = 9 ∨ u % 11 = 10 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h <;> simp [h]

theorem thm_right_bound_not_dvd_11
    {u P : Nat} {g : Nat → Bool}
    (hu : 41 ≤ u) (hodd : u % 2 = 1) (h11 : u % 11 ≠ 0)
    (hg : ValidColoring u g) (hP : IsMinDirty u g P) :
    11 * P ≤ 3 * u := by
  apply Classical.byContradiction
  intro hnot
  have hgt : 3 * u < 11 * P := by omega
  have h4P : u < 4 * P := by omega
  have hP12 : 12 ≤ P := by omega
  have h11cop : Nat.gcd 11 u = 1 := by
    rw [Nat.gcd_rec 11 u]
    have h : u % 11 = 1 ∨ u % 11 = 2 ∨ u % 11 = 3 ∨ u % 11 = 4 ∨ u % 11 = 5 ∨
             u % 11 = 6 ∨ u % 11 = 7 ∨ u % 11 = 8 ∨ u % 11 = 9 ∨ u % 11 = 10 := by omega
    rcases h with h | h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)
  have hg11 : g 11 = true := hP.2 11 ⟨by omega, by omega, h11cop⟩ (by omega)
  let inv := invMod11 u
  have hinv : (u * inv) % 11 = 1 := invMod11_spec h11
  let r : Nat → Nat := fun x => (x * inv) % 11
  have hr0 : ∀ x, IsDirty u g x → r x ≠ 0 := by
    intro x hx hrx
    have hdvd : (x + 0 * u) % 11 = 0 := dvd_of_state hinv (by change (r x + 0) % 11 = 0; omega)
    exact dirty_not_dvd_add_mul hg hP (by omega) hg11 hx (by have := hx.1.2.1; omega)
      (by have := hx.1.2.1; omega) hdvd
  have hr10 : ∀ x, IsDirty u g x → r x ≠ 10 := by
    intro x hx hrx
    have hdvd : (x + 1 * u) % 11 = 0 := dvd_of_state hinv (by change (r x + 1) % 11 = 0; omega)
    exact dirty_not_dvd_add_mul hg hP (by omega) hg11 hx (by have := hx.1.2.1; omega)
      (by have := hx.1.2.1; omega) hdvd
  have hr9 : ∀ x, IsDirty u g x → r x ≠ 9 := by
    intro x hx hrx
    have hdvd : (x + 2 * u) % 11 = 0 := dvd_of_state hinv (by change (r x + 2) % 11 = 0; omega)
    exact dirty_not_dvd_add_mul hg hP (by omega) hg11 hx (by have := hx.1.2.1; omega)
      (by have := hx.1.2.1; omega) hdvd
  have hr5 : ∀ x, IsDirty u g x → r x ≠ 5 := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · have hx1 := step2_dirty (by omega) hodd hg hx
      have h1 : r (step2 u x) = 10 := by
        change ((step2 u x) * inv) % 11 = 10
        rw [state_step_bit0 h0]; change (2 * r x) % 11 = 10; omega
      exact hr10 _ hx1 h1
    · have hb1 : u < 2 * x := by omega
      have hx1 := step2_dirty (by omega) hodd hg hx
      have h1 : r (step2 u x) = 9 := by
        change ((step2 u x) * inv) % 11 = 9
        rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
        change (2 * r x + 11 - 1) % 11 = 9; omega
      exact hr9 _ hx1 h1
  have hr6_bit0 : ∀ x, IsDirty u g x → r x = 6 → 2 * x < u := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · exact h0
    · exfalso
      have hb1 : u < 2 * x := by omega
      have hx1 := step2_dirty (by omega) hodd hg hx
      have h1 : r (step2 u x) = 0 := by
        change ((step2 u x) * inv) % 11 = 0
        rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
        change (2 * r x + 11 - 1) % 11 = 0; omega
      exact hr0 _ hx1 h1
  have hr3 : ∀ x, IsDirty u g x → r x ≠ 3 := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · have hb1 := no_zero_zero hodd hP h4P hx h0
      have hx1 := step2_dirty (by omega) hodd hg hx
      have h1 : r (step2 u x) = 6 := by
        change ((step2 u x) * inv) % 11 = 6
        rw [state_step_bit0 h0]; change (2 * r x) % 11 = 6; omega
      have h60 := hr6_bit0 _ hx1 h1
      omega
    · have hb1 : u < 2 * x := by omega
      have hx1 := step2_dirty (by omega) hodd hg hx
      have h1 : r (step2 u x) = 5 := by
        change ((step2 u x) * inv) % 11 = 5
        rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
        change (2 * r x + 11 - 1) % 11 = 5; omega
      exact hr5 _ hx1 h1
  have hr2_bit0 : ∀ x, IsDirty u g x → r x = 2 → 2 * x < u := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · exact h0
    · exfalso
      have hb1 : u < 2 * x := by omega
      have hx1 := step2_dirty (by omega) hodd hg hx
      have h1 : r (step2 u x) = 3 := by
        change ((step2 u x) * inv) % 11 = 3
        rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
        change (2 * r x + 11 - 1) % 11 = 3; omega
      exact hr3 _ hx1 h1
  have hr7_bit1 : ∀ x, IsDirty u g x → r x = 7 → u < 2 * x := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · exfalso
      have hx1 := step2_dirty (by omega) hodd hg hx
      have h1 : r (step2 u x) = 3 := by
        change ((step2 u x) * inv) % 11 = 3
        rw [state_step_bit0 h0]; change (2 * r x) % 11 = 3; omega
      exact hr3 _ hx1 h1
    · omega
  have hr8_bit1 : ∀ x, IsDirty u g x → r x = 8 → u < 2 * x := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · exfalso
      have hx1 := step2_dirty (by omega) hodd hg hx
      have h1 : r (step2 u x) = 5 := by
        change ((step2 u x) * inv) % 11 = 5
        rw [state_step_bit0 h0]; change (2 * r x) % 11 = 5; omega
      exact hr5 _ hx1 h1
    · omega
  have hr1 : ∀ x, IsDirty u g x → r x ≠ 1 := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx hrx
      by_cases h0 : 2 * x < u
      · have hb1 := no_zero_zero hodd hP h4P hx h0
        have hx1 := step2_dirty (by omega) hodd hg hx
        have h1 : r (step2 u x) = 2 := by
          change ((step2 u x) * inv) % 11 = 2
          rw [state_step_bit0 h0]; change (2 * r x) % 11 = 2; omega
        have h20 := hr2_bit0 _ hx1 h1
        omega
      · have hb1 : u < 2 * x := by omega
        have hx1 := step2_dirty (by omega) hodd hg hx
        have hlt : step2 u x < x := by
          rw [step2_eq_bit1 hx.1.2.1 hb1]; have := hx.1.2.1; omega
        have h1 : r (step2 u x) = 1 := by
          change ((step2 u x) * inv) % 11 = 1
          rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
          change (2 * r x + 11 - 1) % 11 = 1; omega
        exact ih _ hlt hx1 h1
  have hr6 : ∀ x, IsDirty u g x → r x ≠ 6 := by
    intro x hx hrx
    have h0 := hr6_bit0 x hx hrx
    have hx1 := step2_dirty (by omega) hodd hg hx
    have h1 : r (step2 u x) = 1 := by
      change ((step2 u x) * inv) % 11 = 1
      rw [state_step_bit0 h0]; change (2 * r x) % 11 = 1; omega
    exact hr1 _ hx1 h1
  have hr7 : ∀ x, IsDirty u g x → r x ≠ 7 := by
    have hgen : ∀ n x, IsDirty u g x → r x = 7 →
        7 * u - Int.natAbs (7 * (x : Int) - 5 * (u : Int)) ≤ n → False := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x hx hrx hmeas
        have hb1 := hr7_bit1 x hx hrx
        let x1 := step2 u x
        have hx1 := step2_dirty (by omega) hodd hg hx
        have hx1_eq : x1 = 2 * x - u := step2_eq_bit1 hx.1.2.1 hb1
        have hr_x1 : r x1 = 2 := by
          change ((step2 u x) * inv) % 11 = 2
          rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
          change (2 * r x + 11 - 1) % 11 = 2; omega
        have h10 := hr2_bit0 x1 hx1 hr_x1
        let x2 := step2 u x1
        have hx2 := step2_dirty (by omega) hodd hg hx1
        have hx2_eq : x2 = 2 * x1 := step2_eq_bit0 h10
        have hr_x2 : r x2 = 4 := by
          change ((step2 u x1) * inv) % 11 = 4
          rw [state_step_bit0 h10]; change (2 * r x1) % 11 = 4; omega
        have h21 := no_zero_zero hodd hP h4P hx1 h10
        let x3 := step2 u x2
        have hx3 := step2_dirty (by omega) hodd hg hx2
        have hx3_eq : x3 = 2 * x2 - u := step2_eq_bit1 hx2.1.2.1 h21
        have hr_x3 : r x3 = 7 := by
          change ((step2 u x2) * inv) % 11 = 7
          rw [state_step_bit1 (by omega) hinv hx2.1.2.1 h21]
          change (2 * r x2 + 11 - 1) % 11 = 7; omega
        have h21' : u < 2 * x2 := h21
        have hx3_lin : (x3 : Int) = 8 * (x : Int) - 5 * (u : Int) := by omega
        have hne0 : 7 * (x : Int) - 5 * (u : Int) ≠ 0 := by
          intro hzero
          have hdvd : u ∣ 7 * x := ⟨5, by omega⟩
          have hdvd7 : u ∣ 7 := coprime_dvd_of_dvd_mul (Nat.gcd_comm x u ▸ hx.1.2.2) (Nat.mul_comm 7 x ▸ hdvd)
          have hle7 : u ≤ 7 := Nat.le_of_dvd (by omega) hdvd7
          omega
        have hd_pos : 1 ≤ Int.natAbs (7 * (x : Int) - 5 * (u : Int)) := by omega
        have hd_lt : Int.natAbs (7 * (x : Int) - 5 * (u : Int)) < 7 * u := by
          have := hx.1.2.1; omega
        have hd3_eq : Int.natAbs (7 * (x3 : Int) - 5 * (u : Int)) =
            8 * Int.natAbs (7 * (x : Int) - 5 * (u : Int)) := by
          have h1 : 7 * (x3 : Int) - 5 * (u : Int) = 8 * (7 * (x : Int) - 5 * (u : Int)) := by omega
          rw [h1, Int.natAbs_mul]
          rfl
        have hd3_lt : Int.natAbs (7 * (x3 : Int) - 5 * (u : Int)) < 7 * u := by
          have := hx3.1.2.1; omega
        have hmeas_lt : 7 * u - Int.natAbs (7 * (x3 : Int) - 5 * (u : Int)) < n := by omega
        exact ih _ hmeas_lt x3 hx3 hr_x3 (Nat.le_refl _)
    intro x hx hrx
    exact hgen (7 * u - Int.natAbs (7 * (x : Int) - 5 * (u : Int))) x hx hrx (Nat.le_refl _)
  have hr2 : ∀ x, IsDirty u g x → r x ≠ 2 := by
    intro x hx hrx
    have h0 := hr2_bit0 x hx hrx
    have hb1 := no_zero_zero hodd hP h4P hx h0
    have hx1 := step2_dirty (by omega) hodd hg hx
    have hr_x1 : r (step2 u x) = 4 := by
      change ((step2 u x) * inv) % 11 = 4
      rw [state_step_bit0 h0]; change (2 * r x) % 11 = 4; omega
    have hx2 := step2_dirty (by omega) hodd hg hx1
    have hr_x2 : r (step2 u (step2 u x)) = 7 := by
      change ((step2 u (step2 u x)) * inv) % 11 = 7
      rw [state_step_bit1 (by omega) hinv hx1.1.2.1 hb1]
      change (2 * r (step2 u x) + 11 - 1) % 11 = 7; omega
    exact hr7 _ hx2 hr_x2
  have hr4_bit0 : ∀ x, IsDirty u g x → r x = 4 → 2 * x < u := by
    intro x hx hrx
    by_cases h0 : 2 * x < u
    · exact h0
    · exfalso
      have hb1 : u < 2 * x := by omega
      have hx1 := step2_dirty (by omega) hodd hg hx
      have h1 : r (step2 u x) = 7 := by
        change ((step2 u x) * inv) % 11 = 7
        rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
        change (2 * r x + 11 - 1) % 11 = 7; omega
      exact hr7 _ hx1 h1
  have hr4 : ∀ x, IsDirty u g x → r x ≠ 4 := by
    have hgen : ∀ n x, IsDirty u g x → r x = 4 →
        3 * u - Int.natAbs (3 * (x : Int) - (u : Int)) ≤ n → False := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x hx hrx hmeas
        have h0 := hr4_bit0 x hx hrx
        let x1 := step2 u x
        have hx1 := step2_dirty (by omega) hodd hg hx
        have hx1_eq : x1 = 2 * x := step2_eq_bit0 h0
        have hr_x1 : r x1 = 8 := by
          change ((step2 u x) * inv) % 11 = 8
          rw [state_step_bit0 h0]; change (2 * r x) % 11 = 8; omega
        have hb1 := hr8_bit1 x1 hx1 hr_x1
        let x2 := step2 u x1
        have hx2 := step2_dirty (by omega) hodd hg hx1
        have hx2_eq : x2 = 2 * x1 - u := step2_eq_bit1 hx1.1.2.1 hb1
        have hr_x2 : r x2 = 4 := by
          change ((step2 u x1) * inv) % 11 = 4
          rw [state_step_bit1 (by omega) hinv hx1.1.2.1 hb1]
          change (2 * r x1 + 11 - 1) % 11 = 4; omega
        have hx2_lin : (x2 : Int) = 4 * (x : Int) - (u : Int) := by omega
        have hne0 : 3 * (x : Int) - (u : Int) ≠ 0 := by
          intro hzero
          have hdvd : u ∣ 3 * x := ⟨1, by omega⟩
          have hdvd3 : u ∣ 3 := coprime_dvd_of_dvd_mul (Nat.gcd_comm x u ▸ hx.1.2.2) (Nat.mul_comm 3 x ▸ hdvd)
          have hle3 : u ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
          omega
        have hd_pos : 1 ≤ Int.natAbs (3 * (x : Int) - (u : Int)) := by omega
        have hd_lt : Int.natAbs (3 * (x : Int) - (u : Int)) < 3 * u := by
          have := hx.1.2.1; omega
        have hd2_eq : Int.natAbs (3 * (x2 : Int) - (u : Int)) =
            4 * Int.natAbs (3 * (x : Int) - (u : Int)) := by
          have h1 : 3 * (x2 : Int) - (u : Int) = 4 * (3 * (x : Int) - (u : Int)) := by omega
          rw [h1, Int.natAbs_mul]
          rfl
        have hd2_lt : Int.natAbs (3 * (x2 : Int) - (u : Int)) < 3 * u := by
          have := hx2.1.2.1; omega
        have hmeas_lt : 3 * u - Int.natAbs (3 * (x2 : Int) - (u : Int)) < n := by omega
        exact ih _ hmeas_lt x2 hx2 hr_x2 (Nat.le_refl _)
    intro x hx hrx
    exact hgen (3 * u - Int.natAbs (3 * (x : Int) - (u : Int))) x hx hrx (Nat.le_refl _)
  have hr8 : ∀ x, IsDirty u g x → r x ≠ 8 := by
    intro x hx hrx
    have hb1 := hr8_bit1 x hx hrx
    have hx1 := step2_dirty (by omega) hodd hg hx
    have h1 : r (step2 u x) = 4 := by
      change ((step2 u x) * inv) % 11 = 4
      rw [state_step_bit1 (by omega) hinv hx.1.2.1 hb1]
      change (2 * r x + 11 - 1) % 11 = 4; omega
    exact hr4 _ hx1 h1
  have hlt11 : r P < 11 := Nat.mod_lt _ (by omega)
  have h0 := hr0 P hP.1
  have h1 := hr1 P hP.1
  have h2 := hr2 P hP.1
  have h3 := hr3 P hP.1
  have h4 := hr4 P hP.1
  have h5 := hr5 P hP.1
  have h6 := hr6 P hP.1
  have h7 := hr7 P hP.1
  have h8 := hr8 P hP.1
  have h9 := hr9 P hP.1
  have h10 := hr10 P hP.1
  omega

-- ============================================================================
-- Section 6: One-Sided Orbit Minimum Certificates (Theorems 7 & 8)
-- ============================================================================

private theorem orbit_min_two_prime {u p : Nat} (hu : 3 ≤ u) (hodd : u % 2 = 1)
    (hp : Nat.gcd p u = 1) {x : Nat} (hx : IsUnit u x) :
    ∃ x0 : Nat, (∃ a b : Nat, x0 = (2 ^ a * p ^ b * x) % u) ∧ IsUnit u x0 ∧
      ∀ a b k : Nat, 1 ≤ k → 2 ≤ 2 ^ a * p ^ b →
        ¬ (k * u < 2 ^ a * p ^ b * x0 ∧ 2 ^ a * p ^ b * x0 < k * u + x0) ∧
        2 ^ a * p ^ b * x0 ≠ k * u := by
  let S : Nat → Prop := fun y => ∃ a b : Nat, y = (2 ^ a * p ^ b * x) % u
  have hS0 : S x := ⟨0, 0, by simp [Nat.mod_eq_of_lt hx.2.1]⟩
  obtain ⟨x0, ⟨a0, b0, hx0⟩, hmin⟩ := exists_min_nat S ⟨x, hS0⟩
  have hx0_unit : IsUnit u x0 := by
    rw [hx0]
    exact isUnit_mul_mod (by omega)
      (coprime_mul_left (coprime_pow_left (odd_gcd_two hodd) a0) (coprime_pow_left hp b0))
      hx.2.2
  refine ⟨x0, ⟨a0, b0, hx0⟩, hx0_unit, ?_⟩
  intro a b k _ _
  let m := 2 ^ a * p ^ b
  have hm_cop : Nat.gcd m u = 1 :=
    coprime_mul_left (coprime_pow_left (odd_gcd_two hodd) a) (coprime_pow_left hp b)
  refine ⟨?_, ?_⟩
  · intro ⟨hlt1, hlt2⟩
    change k * u < m * x0 at hlt1
    change m * x0 < k * u + x0 at hlt2
    have hx0_lt : x0 < u := hx0_unit.2.1
    have hlt_ku1 : m * x0 < (k + 1) * u := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmod : (m * x0) % u = m * x0 - k * u := by
      have h1 : m * x0 = (m * x0 - k * u) + k * u := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmem : S (m * x0 - k * u) := by
      refine ⟨a + a0, b + b0, ?_⟩
      rw [← hmod, hx0, Nat.pow_add, Nat.pow_add]
      rw [Nat.mul_mod m ((2 ^ a0 * p ^ b0 * x) % u) u, Nat.mod_mod, ← Nat.mul_mod]
      have hassoc : (2 ^ a * p ^ b) * (2 ^ a0 * p ^ b0 * x) =
          (2 ^ a * 2 ^ a0) * (p ^ b * p ^ b0) * x := by
        have h1 : (2 ^ a * p ^ b) * (2 ^ a0 * p ^ b0 * x) =
            ((2 ^ a * p ^ b) * (2 ^ a0 * p ^ b0)) * x := by
          rw [← Nat.mul_assoc]
        have h2 : (2 ^ a * p ^ b) * (2 ^ a0 * p ^ b0) =
            (2 ^ a * 2 ^ a0) * (p ^ b * p ^ b0) := by
          rw [Nat.mul_assoc (2 ^ a), ← Nat.mul_assoc (p ^ b), Nat.mul_comm (p ^ b) (2 ^ a0),
              Nat.mul_assoc (2 ^ a0), ← Nat.mul_assoc (2 ^ a)]
        rw [h1, h2]
      rw [hassoc]
    have hle : x0 ≤ m * x0 - k * u := hmin (m * x0 - k * u) hmem
    omega
  · intro heq
    have hcop : Nat.gcd (m * x0) u = 1 := coprime_mul_left hm_cop hx0_unit.2.2
    rw [heq] at hcop
    have hd : u ∣ Nat.gcd (k * u) u := Nat.dvd_gcd (Nat.dvd_mul_left u k) (Nat.dvd_refl u)
    rw [hcop] at hd
    have := Nat.dvd_one.mp hd
    omega

private theorem onesided_step {u x0 m k : Nat}
    (hstep : ¬ (k * u < m * x0 ∧ m * x0 < k * u + x0) ∧ m * x0 ≠ k * u)
    (hprev : (m - 1) * x0 < k * u) (hm : 1 ≤ m) :
    m * x0 < k * u := by
  have h1 : m * x0 = (m - 1) * x0 + x0 := by
    rw [Nat.sub_mul, Nat.one_mul]
    have : x0 ≤ m * x0 := Nat.le_mul_of_pos_left x0 hm
    omega
  omega

private theorem onesided_cover_23 {u : Nat} (hu : 3 ≤ u) (hodd : u % 2 = 1) (h3 : u % 3 ≠ 0) :
    ∀ x : Nat, IsUnit u x → ∃ a b : Nat, 32 * ((2 ^ a * 3 ^ b * x) % u) < 7 * u := by
  have h3cop : Nat.gcd 3 u = 1 := by
    rw [Nat.gcd_rec 3 u]
    have : u % 3 = 1 ∨ u % 3 = 2 := by omega
    cases this with | inl h => rw [h]; decide | inr h => rw [h]; decide
  intro x hx
  obtain ⟨x0, ⟨a0, b0, hx0⟩, hx0_unit, hexcl⟩ := orbit_min_two_prime hu hodd h3cop hx
  have h21 : 2 * x0 < u := by
    have hs := hexcl 1 0 1 (by omega) (by decide)
    have hprev : (2 - 1) * x0 < 1 * u := by simpa using hx0_unit.2.1
    simpa using onesided_step hs hprev (by omega)
  have h31 : 3 * x0 < u := by
    have hs := hexcl 0 1 1 (by omega) (by decide)
    have hprev : (3 - 1) * x0 < 1 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  have h41 : 4 * x0 < u := by
    have hs := hexcl 2 0 1 (by omega) (by decide)
    have hprev : (4 - 1) * x0 < 1 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  have h92 : 9 * x0 < 2 * u := by
    have hs := hexcl 0 2 2 (by omega) (by decide)
    have hprev : (9 - 1) * x0 < 2 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  have h327 : 32 * x0 < 7 * u := by
    have hs := hexcl 5 0 7 (by omega) (by decide)
    have hprev : (32 - 1) * x0 < 7 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  exact ⟨a0, b0, hx0 ▸ h327⟩

private theorem onesided_cover_25 {u : Nat} (hu : 3 ≤ u) (hodd : u % 2 = 1) (h5 : u % 5 ≠ 0) :
    ∀ x : Nat, IsUnit u x → ∃ a b : Nat, 20 * ((2 ^ a * 5 ^ b * x) % u) < 7 * u := by
  have h5cop : Nat.gcd 5 u = 1 := by
    rw [Nat.gcd_rec 5 u]
    have h : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
    rcases h with h | h | h | h <;> (rw [h]; decide)
  intro x hx
  obtain ⟨x0, ⟨a0, b0, hx0⟩, hx0_unit, hexcl⟩ := orbit_min_two_prime hu hodd h5cop hx
  have h21 : 2 * x0 < u := by
    have hs := hexcl 1 0 1 (by omega) (by decide)
    have hprev : (2 - 1) * x0 < 1 * u := by simpa using hx0_unit.2.1
    simpa using onesided_step hs hprev (by omega)
  have h52 : 5 * x0 < 2 * u := by
    have hs := hexcl 0 1 2 (by omega) (by decide)
    have hprev : (5 - 1) * x0 < 2 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  have h83 : 8 * x0 < 3 * u := by
    have hs := hexcl 3 0 3 (by omega) (by decide)
    have hprev : (8 - 1) * x0 < 3 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  have h259 : 25 * x0 < 9 * u := by
    have hs := hexcl 0 2 9 (by omega) (by decide)
    have hprev : (25 - 1) * x0 < 9 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  have h207 : 20 * x0 < 7 * u := by
    have hs := hexcl 2 1 7 (by omega) (by decide)
    have hprev : (20 - 1) * x0 < 7 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  exact ⟨a0, b0, hx0 ▸ h207⟩

private theorem onesided_cover_27 {u : Nat} (hu : 3 ≤ u) (hodd : u % 2 = 1) (h7 : u % 7 ≠ 0) :
    ∀ x : Nat, IsUnit u x → ∃ a b : Nat, 14 * ((2 ^ a * 7 ^ b * x) % u) < 5 * u := by
  have h7cop : Nat.gcd 7 u = 1 := by
    rw [Nat.gcd_rec 7 u]
    have h : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 3 ∨ u % 7 = 4 ∨ u % 7 = 5 ∨ u % 7 = 6 := by omega
    rcases h with h | h | h | h | h | h <;> (rw [h]; decide)
  intro x hx
  obtain ⟨x0, ⟨a0, b0, hx0⟩, hx0_unit, hexcl⟩ := orbit_min_two_prime hu hodd h7cop hx
  have h21 : 2 * x0 < u := by
    have hs := hexcl 1 0 1 (by omega) (by decide)
    have hprev : (2 - 1) * x0 < 1 * u := by simpa using hx0_unit.2.1
    simpa using onesided_step hs hprev (by omega)
  have h73 : 7 * x0 < 3 * u := by
    have hs := hexcl 0 1 3 (by omega) (by decide)
    have hprev : (7 - 1) * x0 < 3 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  have h83 : 8 * x0 < 3 * u := by
    have hs := hexcl 3 0 3 (by omega) (by decide)
    have hprev : (8 - 1) * x0 < 3 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  have h145 : 14 * x0 < 5 * u := by
    have hs := hexcl 1 1 5 (by omega) (by decide)
    have hprev : (14 - 1) * x0 < 5 * u := by omega
    simpa using onesided_step hs hprev (by omega)
  exact ⟨a0, b0, hx0 ▸ h145⟩

-- ============================================================================
-- Theorem 7: One-Sided 4-Step Certificate for 3 ∤ u (M(<2,3>) < 7u/32 & P >= 19)
-- ============================================================================

theorem thm_onesided_not_dvd_3
    {u : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (h3 : u % 3 ≠ 0) (hg : ValidColoring u g) :
    (∀ x : Nat, IsUnit u x → ∃ a b : Nat, 32 * ((2 ^ a * 3 ^ b * x) % u) < 7 * u) ∧
    (∀ P : Nat, IsMinDirty u g P → 19 ≤ P) := by
  have hcov := onesided_cover_23 hu hodd h3
  refine ⟨hcov, ?_⟩
  intro P hP
  have h3cop : Nat.gcd 3 u = 1 := by
    rw [Nat.gcd_rec 3 u]
    have : u % 3 = 1 ∨ u % 3 = 2 := by omega
    cases this with | inl h => rw [h]; decide | inr h => rw [h]; decide
  have h3H : InHMod u g 3 := (absorb_le_eight hu hodd hg (by omega) (by omega) h3cop).2
  apply Classical.byContradiction
  intro hnot
  have hPle18 : P ≤ 18 := by omega
  have hgP : g P = true := by
    refine (self_bootstrap_absorption hu hg hP.1.1.1 hP.1.1.2.2 ?_).1
    intro x hx
    obtain ⟨a, b, hab⟩ := hcov x hx
    refine ⟨2 ^ a * 3 ^ b,
      inHMod_mul (by omega) (pow_two_in_HMod hu hodd hg a) (inHMod_pow (by omega) h3H b), ?_⟩
    have h1 : P * ((2 ^ a * 3 ^ b * x) % u) ≤ 18 * ((2 ^ a * 3 ^ b * x) % u) :=
      Nat.mul_le_mul_right _ hPle18
    omega
  rw [hP.1.2] at hgP
  exact absurd hgP (by decide)

-- ============================================================================
-- Theorem 8: Zero-Exception P >= 13 and 11 ∈ H(u) for all 105 ∤ u
-- ============================================================================

theorem thm_onesided_P_ge_13_of_not_dvd_105
    {u : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (h105 : u % 105 ≠ 0) (hg : ValidColoring u g) :
    (u % 11 ≠ 0 → g 11 = true ∧ InHMod u g 11) ∧
    (∀ P : Nat, IsMinDirty u g P → 13 ≤ P) := by
  have h11_abs : u % 11 ≠ 0 → g 11 = true ∧ InHMod u g 11 := by
    intro h11
    have h11cop : Nat.gcd 11 u = 1 := by
      rw [Nat.gcd_rec 11 u]
      have h : u % 11 = 1 ∨ u % 11 = 2 ∨ u % 11 = 3 ∨ u % 11 = 4 ∨ u % 11 = 5 ∨
               u % 11 = 6 ∨ u % 11 = 7 ∨ u % 11 = 8 ∨ u % 11 = 9 ∨ u % 11 = 10 := by omega
      rcases h with h | h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)
    apply self_bootstrap_absorption hu hg (by omega) h11cop
    by_cases h3 : u % 3 ≠ 0
    · have h3cop : Nat.gcd 3 u = 1 := by
        rw [Nat.gcd_rec 3 u]
        have : u % 3 = 1 ∨ u % 3 = 2 := by omega
        cases this with | inl h => rw [h]; decide | inr h => rw [h]; decide
      have h3H : InHMod u g 3 := (absorb_le_eight hu hodd hg (by omega) (by omega) h3cop).2
      intro x hx
      obtain ⟨a, b, hab⟩ := onesided_cover_23 hu hodd h3 x hx
      refine ⟨2 ^ a * 3 ^ b,
        inHMod_mul (by omega) (pow_two_in_HMod hu hodd hg a) (inHMod_pow (by omega) h3H b), ?_⟩
      omega
    · by_cases h5 : u % 5 ≠ 0
      · have h5cop : Nat.gcd 5 u = 1 := by
          rw [Nat.gcd_rec 5 u]
          have h : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
          rcases h with h | h | h | h <;> (rw [h]; decide)
        have h5H : InHMod u g 5 := (absorb_le_eight hu hodd hg (by omega) (by omega) h5cop).2
        intro x hx
        obtain ⟨a, b, hab⟩ := onesided_cover_25 hu hodd h5 x hx
        refine ⟨2 ^ a * 5 ^ b,
          inHMod_mul (by omega) (pow_two_in_HMod hu hodd hg a) (inHMod_pow (by omega) h5H b), ?_⟩
        omega
      · have h7 : u % 7 ≠ 0 := by omega
        have h7cop : Nat.gcd 7 u = 1 := by
          rw [Nat.gcd_rec 7 u]
          have h : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 3 ∨ u % 7 = 4 ∨ u % 7 = 5 ∨ u % 7 = 6 := by omega
          rcases h with h | h | h | h | h | h <;> (rw [h]; decide)
        have h7H : InHMod u g 7 := (absorb_le_eight hu hodd hg (by omega) (by omega) h7cop).2
        intro x hx
        obtain ⟨a, b, hab⟩ := onesided_cover_27 hu hodd h7 x hx
        refine ⟨2 ^ a * 7 ^ b,
          inHMod_mul (by omega) (pow_two_in_HMod hu hodd hg a) (inHMod_pow (by omega) h7H b), ?_⟩
        omega
  refine ⟨h11_abs, ?_⟩
  intro P hP
  have h11 : 11 ≤ P := min_dirty_ge_11 hu hodd hg hP
  have hoddP : P % 2 = 1 := min_dirty_odd hu hodd hg hP
  by_cases hP11 : P = 11
  · exfalso
    subst hP11
    have hu11 : u % 11 ≠ 0 := by
      intro h0
      have hd : 11 ∣ Nat.gcd 11 u := Nat.dvd_gcd (Nat.dvd_refl 11) (Nat.dvd_of_mod_eq_zero h0)
      rw [hP.1.1.2.2] at hd
      have := Nat.dvd_one.mp hd
      omega
    have hg11 := (h11_abs hu11).1
    rw [hP.1.2] at hg11
    exact absurd hg11 (by decide)
  · omega

-- ============================================================================
-- Theorem 9: Killer Family u_r^* = 2^(360*r) - 1 Eliminating P = 23
-- ============================================================================

def uKiller (r : Nat) : Nat := 2 ^ (360 * r) - 1

private def isQR23 (x : Nat) : Bool :=
  let m := x % 23
  m == 1 || m == 2 || m == 3 || m == 4 || m == 6 || m == 8 ||
  m == 9 || m == 12 || m == 13 || m == 16 || m == 18

private def isNQR23 (x : Nat) : Bool :=
  let m := x % 23
  m == 5 || m == 7 || m == 10 || m == 11 || m == 14 || m == 15 ||
  m == 17 || m == 19 || m == 20 || m == 21 || m == 22

private theorem isQR23_mod (x : Nat) : isQR23 (x % 23) = isQR23 x := by
  unfold isQR23
  rw [Nat.mod_mod]

private theorem isNQR23_mod (x : Nat) : isNQR23 (x % 23) = isNQR23 x := by
  unfold isNQR23
  rw [Nat.mod_mod]

private theorem qr23_or_nqr23_of_ne_zero {x : Nat} (hx : x % 23 ≠ 0) :
    isQR23 x = true ∨ isNQR23 x = true := by
  have h : ∀ m : Fin 23, m.val ≠ 0 → isQR23 m.val = true ∨ isNQR23 m.val = true := by decide
  have hm := h ⟨x % 23, Nat.mod_lt x (by omega)⟩ hx
  rw [isQR23_mod, isNQR23_mod] at hm
  exact hm

private theorem qr23_mul {a b : Nat} (ha : isQR23 a = true) (hb : isQR23 b = true) :
    isQR23 (a * b) = true := by
  have h : ∀ x y : Fin 23, isQR23 x.val = true → isQR23 y.val = true →
      isQR23 (x.val * y.val) = true := by decide
  have ha' : isQR23 (a % 23) = true := by rw [isQR23_mod]; exact ha
  have hb' : isQR23 (b % 23) = true := by rw [isQR23_mod]; exact hb
  have h1 := h ⟨a % 23, Nat.mod_lt a (by omega)⟩ ⟨b % 23, Nat.mod_lt b (by omega)⟩ ha' hb'
  rw [← isQR23_mod (a * b), Nat.mul_mod a b 23, isQR23_mod]
  exact h1

private theorem nqr23_not_qr23 {x : Nat} (h1 : isNQR23 x = true) (h2 : isQR23 x = true) : False := by
  have h : ∀ m : Fin 23, ¬ (isNQR23 m.val = true ∧ isQR23 m.val = true) := by decide
  have h1' : isNQR23 (x % 23) = true := by rw [isNQR23_mod]; exact h1
  have h2' : isQR23 (x % 23) = true := by rw [isQR23_mod]; exact h2
  exact h ⟨x % 23, Nat.mod_lt x (by omega)⟩ ⟨h1', h2'⟩

private theorem nqr23_ne_zero {x : Nat} (hx : isNQR23 x = true) : x % 23 ≠ 0 := by
  intro h0
  unfold isNQR23 at hx
  rw [h0] at hx
  exact absurd hx (by decide)

private theorem exists_prime_nqr23 {n : Nat} (hn : 1 ≤ n) (hnqr : isNQR23 n = true) :
    ∃ q : Nat, IsPrime q ∧ q ∣ n ∧ isNQR23 q = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn2 : 2 ≤ n := by
      by_cases h1 : n = 1
      · subst h1; exact absurd hnqr (by decide)
      · omega
    obtain ⟨p, hp, hpn⟩ := exists_prime_dvd hn2
    obtain ⟨m, hm⟩ := hpn
    have hne0 : n % 23 ≠ 0 := nqr23_ne_zero hnqr
    have hp_ne0 : p % 23 ≠ 0 := by
      intro h0
      have : (p * m) % 23 = 0 := by rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
      omega
    have hm_ne0 : m % 23 ≠ 0 := by
      intro h0
      have : (p * m) % 23 = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
      omega
    cases qr23_or_nqr23_of_ne_zero hp_ne0 with
    | inr hpnqr => exact ⟨p, hp, ⟨m, hm⟩, hpnqr⟩
    | inl hpqr =>
      cases qr23_or_nqr23_of_ne_zero hm_ne0 with
      | inl hmqr =>
        exfalso
        have hnqr' : isQR23 n = true := hm ▸ qr23_mul hpqr hmqr
        exact nqr23_not_qr23 hnqr hnqr'
      | inr hmnqr =>
        have hm1 : 1 ≤ m := by
          by_cases h0 : m = 0
          · subst h0; simp at hm; omega
          · omega
        have hmlt : m < n := by
          have := hp.1
          have : 2 * m ≤ p * m := Nat.mul_le_mul_right m this
          omega
        obtain ⟨q, hq, hqm, hqnqr⟩ := ih m hmlt hm1 hmnqr
        exact ⟨q, hq, Nat.dvd_trans hqm ⟨p, by rw [Nat.mul_comm, ← hm]⟩, hqnqr⟩

private theorem pow_add_one_dvd_odd_mul {a k : Nat} :
    (a + 1) ∣ (a ^ (2 * k + 1) + 1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    have hpow : a ^ (2 * (k + 1) + 1) = a ^ 2 * a ^ (2 * k + 1) := by
      have : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
      rw [this, Nat.pow_add]
    have hpowI : (a : Int) ^ (2 * (k + 1) + 1) = (a : Int) ^ 2 * (a : Int) ^ (2 * k + 1) := by
      exact_mod_cast hpow
    have htI : (a : Int) ^ (2 * k + 1) + 1 = ((a : Int) + 1) * (t : Int) := by exact_mod_cast ht
    have heq : ((a ^ (2 * (k + 1) + 1) + 1 : Nat) : Int) =
        ((a + 1 : Nat) : Int) * ((a : Int) ^ 2 * (t : Int) - ((a : Int) - 1)) := by
      push_cast
      rw [hpowI]
      have h1 : (a : Int) ^ 2 * (a : Int) ^ (2 * k + 1) + 1 =
          (a : Int) ^ 2 * ((a : Int) ^ (2 * k + 1) + 1) - ((a : Int) ^ 2 - 1) := by
        rw [Int.mul_add, Int.mul_one]
        omega
      rw [h1, htI]
      have h2 : (a : Int) ^ 2 - 1 = ((a : Int) + 1) * ((a : Int) - 1) := by
        have hsq : (a : Int) ^ 2 = (a : Int) * (a : Int) := by rw [Int.pow_succ, Int.pow_one]
        rw [Int.mul_sub, Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_one, hsq]
        omega
      rw [h2, ← Int.mul_assoc, Int.mul_comm ((a : Int) ^ 2) ((a : Int) + 1), Int.mul_assoc,
          ← Int.mul_sub]
    exact dvd_nat_of_dvd_int ⟨_, heq⟩

private theorem pow_two_mod_23 (k : Nat) : (2 ^ k) % 23 = (2 ^ (k % 11)) % 23 := by
  have h11 : (2 ^ 11) % 23 = 1 := by decide
  have hdiv : k = 11 * (k / 11) + k % 11 := (Nat.div_add_mod k 11).symm
  conv => lhs; rw [hdiv, Nat.pow_add, Nat.pow_mul, Nat.mul_mod]
  have hpow1 : ∀ m, ((2 ^ 11) ^ m) % 23 = 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih, h11]
  rw [hpow1, Nat.one_mul, Nat.mod_mod]

private theorem exists_d_nqr23_mod11 :
    ∀ s : Fin 11, s.val ≠ 0 →
      (isNQR23 (2 ^ ((8 * s.val) % 11) + 1) = true ∨
       isNQR23 (2 ^ ((24 * s.val) % 11) + 1) = true ∨
       isNQR23 (2 ^ ((40 * s.val) % 11) + 1) = true ∨
       isNQR23 (2 ^ ((72 * s.val) % 11) + 1) = true ∨
       isNQR23 (2 ^ ((120 * s.val) % 11) + 1) = true) := by
  decide

private theorem hit_neg_u_mod_23 :
    ∀ u_mod q_mod : Fin 23, u_mod.val ≠ 0 → isNQR23 q_mod.val = true →
      (∃ a : Fin 11, (2 ^ a.val + u_mod.val) % 23 = 0) ∨
      (∃ a : Fin 11, (2 ^ a.val * q_mod.val + u_mod.val) % 23 = 0) := by
  decide

private theorem uKiller_lower_bounds (r : Nat) (hr : 1 ≤ r) :
    let B := 2 ^ (120 * r)
    4096 ≤ B ∧ uKiller r + 1 = B * B * B ∧ 1024 * (B + 1) < uKiller r := by
  intro B
  have h120 : 12 ≤ 120 * r := by omega
  have hB : 4096 ≤ B := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h120
  have hB3 : 2 ^ (360 * r) = B * B * B := by
    have h3 : 360 * r = 120 * r + 120 * r + 120 * r := by omega
    rw [h3, Nat.pow_add, Nat.pow_add]
  have hpos : 1 ≤ B * B * B := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hu_eq : uKiller r + 1 = B * B * B := by
    unfold uKiller
    rw [hB3]
    omega
  have hBB : 2048 ≤ B * B := by
    have : 4096 * 4096 ≤ B * B := Nat.mul_le_mul hB hB
    omega
  have hBBB : 2048 * B ≤ B * B * B := Nat.mul_le_mul_right B hBB
  refine ⟨hB, hu_eq, ?_⟩
  omega

private theorem g_pow_two_of_lt {u k : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hlt : 2 ^ k < 4 * u) : g (2 ^ k) = true := by
  induction k with
  | zero => exact hg.one_clean
  | succ k ih =>
    have hlt' : 2 ^ k < 4 * u := by
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.pow_succ, Nat.mul_comm]
    exact hg.mul_clean 2 (2 ^ k) (by omega) (Nat.one_le_pow k 2 (by omega))
      (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hlt) hg.two_clean (ih hlt')

theorem thm_killer_family_P_ne_23
    {r : Nat} {g : Nat → Bool}
    (hr : 1 ≤ r) (hr11 : r % 11 ≠ 0)
    (hg : ValidColoring (uKiller r) g) :
    g 23 = true := by
  let u := uKiller r
  let B := 2 ^ (120 * r)
  have ⟨hB4096, huB3, h1024B⟩ := uKiller_lower_bounds r hr
  have hu_pos : 3 ≤ u := by omega
  have hex_d : ∃ d : Nat, d ≤ 120 ∧ (2 ^ (d * r) + 1) ∣ (u + 2) ∧ isNQR23 (2 ^ (d * r) + 1) = true := by
    have hcase := exists_d_nqr23_mod11 ⟨r % 11, Nat.mod_lt r (by omega)⟩ hr11
    have hmod_eq : ∀ d : Nat, isNQR23 (2 ^ ((d * (r % 11)) % 11) + 1) = true →
        isNQR23 (2 ^ (d * r) + 1) = true := by
      intro d hd
      have h1 : (2 ^ (d * r) + 1) % 23 = (2 ^ ((d * (r % 11)) % 11) + 1) % 23 := by
        rw [Nat.add_mod (2 ^ (d * r)) 1 23, Nat.add_mod (2 ^ ((d * (r % 11)) % 11)) 1 23]
        rw [pow_two_mod_23 (d * r), Nat.mul_mod d r 11]
        have h2 : ((d % 11) * (r % 11)) % 11 = (d * (r % 11)) % 11 := by
          rw [Nat.mul_mod d (r % 11) 11, Nat.mod_mod]
        rw [h2]
      rw [← isNQR23_mod (2 ^ (d * r) + 1), h1, isNQR23_mod]
      exact hd
    have hu2 : u + 2 = 2 ^ (360 * r) + 1 := by
      change uKiller r + 2 = 2 ^ (360 * r) + 1
      unfold uKiller
      have h1 : 1 ≤ 2 ^ (360 * r) := Nat.one_le_pow _ 2 (by omega)
      omega
    rcases hcase with h8 | h24 | h40 | h72 | h120
    · refine ⟨8, by omega, ?_, hmod_eq 8 h8⟩
      rw [hu2]
      have : 2 ^ (360 * r) = (2 ^ (8 * r)) ^ (2 * 22 + 1) := by
        rw [← Nat.pow_mul]; congr 1; omega
      rw [this]; exact pow_add_one_dvd_odd_mul
    · refine ⟨24, by omega, ?_, hmod_eq 24 h24⟩
      rw [hu2]
      have : 2 ^ (360 * r) = (2 ^ (24 * r)) ^ (2 * 7 + 1) := by
        rw [← Nat.pow_mul]; congr 1; omega
      rw [this]; exact pow_add_one_dvd_odd_mul
    · refine ⟨40, by omega, ?_, hmod_eq 40 h40⟩
      rw [hu2]
      have : 2 ^ (360 * r) = (2 ^ (40 * r)) ^ (2 * 4 + 1) := by
        rw [← Nat.pow_mul]; congr 1; omega
      rw [this]; exact pow_add_one_dvd_odd_mul
    · refine ⟨72, by omega, ?_, hmod_eq 72 h72⟩
      rw [hu2]
      have : 2 ^ (360 * r) = (2 ^ (72 * r)) ^ (2 * 2 + 1) := by
        rw [← Nat.pow_mul]; congr 1; omega
      rw [this]; exact pow_add_one_dvd_odd_mul
    · refine ⟨120, by omega, ?_, hmod_eq 120 h120⟩
      rw [hu2]
      have : 2 ^ (360 * r) = (2 ^ (120 * r)) ^ (2 * 1 + 1) := by
        rw [← Nat.pow_mul]; congr 1; omega
      rw [this]; exact pow_add_one_dvd_odd_mul
  obtain ⟨d, hdle, hNd_dvd, hNd_nqr⟩ := hex_d
  have hNd_pos : 1 ≤ 2 ^ (d * r) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨q, hq_prime, hq_dvd, hq_nqr⟩ := exists_prime_nqr23 hNd_pos hNd_nqr
  have hq_le : q ≤ B + 1 := by
    have h1 : q ≤ 2 ^ (d * r) + 1 := Nat.le_of_dvd (Nat.succ_pos _) hq_dvd
    have h2 : 2 ^ (d * r) ≤ B := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r hdle)
    omega
  have hg_u2 : g (u + 2) = true := by
    have h1 : u + 2 = 2 + u := Nat.add_comm u 2
    rw [h1, hg.period_u 2 (by omega) (by omega)]
    exact hg.two_clean
  have hgq : g q = true :=
    hg.dvd_clean q (u + 2) (by have := hq_prime.1; omega) (Nat.dvd_trans hq_dvd hNd_dvd) (by omega) hg_u2
  have hu23 : u % 23 ≠ 0 := by
    have hpow_ne1 : ∀ s : Fin 11, s.val ≠ 0 → (2 ^ ((360 * s.val) % 11)) % 23 ≠ 1 := by decide
    have h1 := hpow_ne1 ⟨r % 11, Nat.mod_lt r (by omega)⟩ hr11
    have h2 : (2 ^ (360 * r)) % 23 = (2 ^ ((360 * (r % 11)) % 11)) % 23 := by
      rw [pow_two_mod_23 (360 * r), Nat.mul_mod 360 r 11]
      have : ((360 % 11) * (r % 11)) % 11 = (360 * (r % 11)) % 11 := by
        rw [Nat.mul_mod 360 (r % 11) 11, Nat.mod_mod]
      rw [this]
    have hne1 : (2 ^ (360 * r)) % 23 ≠ 1 := h2 ▸ h1
    have hu_eq : u + 1 = 2 ^ (360 * r) := by
      change uKiller r + 1 = 2 ^ (360 * r)
      unfold uKiller
      have : 1 ≤ 2 ^ (360 * r) := Nat.one_le_pow _ 2 (by omega)
      omega
    omega
  have hq_nqr_mod : isNQR23 (q % 23) = true := by rw [isNQR23_mod]; exact hq_nqr
  have hhit := hit_neg_u_mod_23 ⟨u % 23, Nat.mod_lt u (by omega)⟩
    ⟨q % 23, Nat.mod_lt q (by omega)⟩ hu23 hq_nqr_mod
  rcases hhit with ⟨a, ha⟩ | ⟨a, ha⟩
  · have h2a_le : 2 ^ a.val ≤ 1024 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by have := a.isLt; omega : a.val ≤ 10)
    have hg2a : g (2 ^ a.val) = true := g_pow_two_of_lt hg (by omega)
    have hgu : g (2 ^ a.val + u) = true := by
      rw [hg.period_u (2 ^ a.val) (Nat.one_le_pow _ 2 (by omega)) (by omega)]
      exact hg2a
    have hdvd23 : 23 ∣ (2 ^ a.val + u) := by
      apply Nat.dvd_of_mod_eq_zero
      have h1 : (2 ^ a.val + u) % 23 = (2 ^ a.val + u % 23) % 23 := by
        rw [Nat.add_mod (2 ^ a.val) u 23, Nat.add_mod (2 ^ a.val) (u % 23) 23, Nat.mod_mod]
      rw [h1]
      exact ha
    exact hg.dvd_clean 23 (2 ^ a.val + u) (by omega) hdvd23 (by omega) hgu
  · have h2a_le : 2 ^ a.val ≤ 1024 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by have := a.isLt; omega : a.val ≤ 10)
    have hprod_lt : 2 ^ a.val * q < u := by
      have h1 : 2 ^ a.val * q ≤ 1024 * (B + 1) := Nat.mul_le_mul h2a_le hq_le
      omega
    have hg2a : g (2 ^ a.val) = true := g_pow_two_of_lt hg (by omega)
    have hgprod : g (2 ^ a.val * q) = true :=
      hg.mul_clean (2 ^ a.val) q (Nat.one_le_pow _ 2 (by omega)) (by have := hq_prime.1; omega)
        (by omega) hg2a hgq
    have hgu : g (2 ^ a.val * q + u) = true := by
      rw [hg.period_u (2 ^ a.val * q)
        (Nat.mul_pos (Nat.one_le_pow _ 2 (by omega)) (by have := hq_prime.1; omega)) (by omega)]
      exact hgprod
    have hdvd23 : 23 ∣ (2 ^ a.val * q + u) := by
      apply Nat.dvd_of_mod_eq_zero
      have h1 : (2 ^ a.val * q + u) % 23 = (2 ^ a.val * (q % 23) + u % 23) % 23 := by
        rw [Nat.add_mod (2 ^ a.val * q) u 23, Nat.add_mod (2 ^ a.val * (q % 23)) (u % 23) 23,
            Nat.mod_mod u 23]
        have hm : (2 ^ a.val * q) % 23 = (2 ^ a.val * (q % 23)) % 23 := by
          rw [Nat.mul_mod (2 ^ a.val) q 23, Nat.mul_mod (2 ^ a.val) (q % 23) 23, Nat.mod_mod]
        rw [hm]
      rw [h1]
      exact ha
    exact hg.dvd_clean 23 (2 ^ a.val * q + u) (by omega) hdvd23 (by omega) hgu

-- ============================================================================
-- Theorem 10: Odd Coset Separation Lemma (4-Line Binary Shift Separation)
-- ============================================================================

theorem thm_odd_coset_separation
    {M m₁ m₂ t : Nat}
    (hM : 4 ≤ M)
    (hm₁_pos : 1 ≤ m₁) (hm₁_odd : m₁ % 2 = 1) (hm₂_odd : m₂ % 2 = 1)
    (hlt12 : m₁ < m₂) (hm₂_lt : m₂ < 2 ^ (M / 2))
    (ht0 : 0 < t) (htM : t < M) :
    (2 ^ t * m₁) % (2 ^ M - 1) ≠ m₂ := by
  intro heq
  have hm₁_lt : m₁ < 2 ^ (M / 2) := Nat.lt_trans hlt12 hm₂_lt
  by_cases hhalf : t ≤ M - M / 2
  · have hpow_le : 2 ^ t * (m₁ + 1) ≤ 2 ^ M := by
      calc 2 ^ t * (m₁ + 1)
          ≤ 2 ^ t * 2 ^ (M / 2) := Nat.mul_le_mul_left (2 ^ t) hm₁_lt
        _ = 2 ^ (t + M / 2) := (Nat.pow_add 2 t (M / 2)).symm
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
    have h2t : 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega : 1 ≤ 2) ht0
    have hlt_mod : 2 ^ t * m₁ < 2 ^ M - 1 := by
      rw [Nat.mul_add, Nat.mul_one] at hpow_le
      omega
    rw [Nat.mod_eq_of_lt hlt_mod] at heq
    have hev : (2 ^ t * m₁) % 2 = 0 := by
      have : 2 ^ t = 2 * 2 ^ (t - 1) := by
        have ht1 : t = (t - 1) + 1 := by omega
        conv => lhs; rw [ht1]
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [this, Nat.mul_assoc]
      omega
    omega
  · let s := M - t
    have hs1 : 1 ≤ s := by omega
    have hs_sum : s + M / 2 ≤ M := by omega
    have hpow_le : 2 ^ s * (m₂ + 1) ≤ 2 ^ M := by
      calc 2 ^ s * (m₂ + 1)
          ≤ 2 ^ s * 2 ^ (M / 2) := Nat.mul_le_mul_left (2 ^ s) hm₂_lt
        _ = 2 ^ (s + M / 2) := (Nat.pow_add 2 s (M / 2)).symm
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hs_sum
    have h2s : 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hs1
    have hlt_mod : 2 ^ s * m₂ < 2 ^ M - 1 := by
      rw [Nat.mul_add, Nat.mul_one] at hpow_le
      omega
    have hm₁_lt_mod : m₁ < 2 ^ M - 1 := by
      have h1 : 2 ^ (M / 2) ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ M = 2 * 2 ^ (M - 1) := by
        have : M = (M - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : 1 ≤ 2 ^ (M - 1) := Nat.one_le_pow _ 2 (by omega)
      omega
    have h2M_mod : (2 ^ M) % (2 ^ M - 1) = 1 := by
      have h1 : 2 ≤ 2 ^ M := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ M)
      have h2 : 2 ^ M = 1 + (2 ^ M - 1) := by omega
      conv => lhs; arg 1; rw [h2]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hback : (2 ^ s * m₂) % (2 ^ M - 1) = m₁ := by
      rw [← heq, Nat.mul_mod (2 ^ s) ((2 ^ t * m₁) % (2 ^ M - 1)), Nat.mod_mod, ← Nat.mul_mod]
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      have hst : s + t = M := by omega
      rw [hst, Nat.mul_mod, h2M_mod, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hm₁_lt_mod]
    rw [Nat.mod_eq_of_lt hlt_mod] at hback
    have hev : (2 ^ s * m₂) % 2 = 0 := by
      have : 2 ^ s = 2 * 2 ^ (s - 1) := by
        have hs' : s = (s - 1) + 1 := by omega
        conv => lhs; rw [hs']
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [this, Nat.mul_assoc]
      omega
    omega

-- ============================================================================
-- Theorem 11: Prime Egyptian Fraction Strict Diagonalization
-- ============================================================================

def listProd : List Nat → Nat
  | [] => 1
  | p :: rest => p * listProd rest

def egyptianNum : List Nat → Nat
  | [] => 0
  | p :: rest => listProd rest + p * egyptianNum rest

private theorem listProd_le_pow {L : List Nat} {A : Nat} (hA : ∀ x ∈ L, x ≤ A) :
    listProd L ≤ A ^ L.length := by
  induction L with
  | nil => simp [listProd]
  | cons p rest ih =>
    simp only [listProd, List.length_cons, Nat.pow_succ]
    have hp : p ≤ A := hA p (by simp)
    have hrest : listProd rest ≤ A ^ rest.length := ih (fun x hx => hA x (by simp [hx]))
    rw [Nat.mul_comm (A ^ rest.length) A]
    exact Nat.mul_le_mul hp hrest

private theorem egyptianNum_le_pow {L : List Nat} {A : Nat}
    (hA : ∀ x ∈ L, x ≤ A) (hne : 1 ≤ L.length) :
    egyptianNum L ≤ L.length * A ^ (L.length - 1) := by
  induction L with
  | nil => simp at hne
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp [egyptianNum, listProd]
    | cons p2 rest2 =>
      have hp : p ≤ A := hA p (by simp)
      have hrest_le : ∀ x ∈ p2 :: rest2, x ≤ A := fun x hx => hA x (by simp [hx])
      have hprod : listProd (p2 :: rest2) ≤ A ^ (rest2.length + 1) := by
        simpa [List.length_cons] using listProd_le_pow hrest_le
      have hegy : egyptianNum (p2 :: rest2) ≤ (rest2.length + 1) * A ^ rest2.length := by
        simpa [List.length_cons, Nat.add_sub_cancel] using ih hrest_le (by simp)
      have hmul : p * egyptianNum (p2 :: rest2) ≤
          A * ((rest2.length + 1) * A ^ rest2.length) := Nat.mul_le_mul hp hegy
      have hmul2 : A * ((rest2.length + 1) * A ^ rest2.length) =
          (rest2.length + 1) * A ^ (rest2.length + 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm A (rest2.length + 1), Nat.mul_assoc,
            Nat.pow_succ, Nat.mul_comm (A ^ rest2.length) A]
      rw [hmul2] at hmul
      have hsum : listProd (p2 :: rest2) + p * egyptianNum (p2 :: rest2) ≤
          A ^ (rest2.length + 1) + (rest2.length + 1) * A ^ (rest2.length + 1) :=
        Nat.add_le_add hprod hmul
      have hfac : A ^ (rest2.length + 1) + (rest2.length + 1) * A ^ (rest2.length + 1) =
          (rest2.length + 1 + 1) * A ^ (rest2.length + 1) := by
        rw [Nat.add_mul (rest2.length + 1) 1 (A ^ (rest2.length + 1)), Nat.one_mul, Nat.add_comm]
      have hlen : (p :: p2 :: rest2).length = rest2.length + 1 + 1 := rfl
      have hlen1 : (p :: p2 :: rest2).length - 1 = rest2.length + 1 := by simp [List.length_cons]
      rw [hlen1, hlen]
      change listProd (p2 :: rest2) + p * egyptianNum (p2 :: rest2) ≤ _
      omega

private theorem count_cons_eq_of_ne {q p : Nat} (hpq : p ≠ q) (rest : List Nat) :
    (p :: rest).count q = rest.count q := by
  have hbeq : (p == q) = false := by
    cases h : (p == q) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp h) hpq
  simp [List.count_cons, hbeq]

private theorem listProd_split_count (q : Nat) (L : List Nat) :
    listProd L = q ^ (L.count q) * listProd (L.filter (fun x => x != q)) := by
  induction L with
  | nil => simp [listProd]
  | cons p rest ih =>
    by_cases hpq : p = q
    · subst hpq
      simp only [listProd, List.count_cons_self, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, Nat.pow_succ]
      rw [ih, ← Nat.mul_assoc, Nat.mul_comm p (p ^ rest.count p)]
    · have hbne : (p != q) = true := by simp [hpq]
      rw [count_cons_eq_of_ne hpq]
      simp only [listProd, List.filter_cons, hbne, ↓reduceIte]
      rw [ih, ← Nat.mul_assoc, Nat.mul_comm p (q ^ rest.count q), Nat.mul_assoc]

private theorem egyptianNum_split_count (q : Nat) (L : List Nat) :
    q * egyptianNum L =
      q ^ (L.count q) *
        (L.count q * listProd (L.filter (fun x => x != q)) +
         q * egyptianNum (L.filter (fun x => x != q))) := by
  induction L with
  | nil => simp [egyptianNum, listProd]
  | cons p rest ih =>
    let c := rest.count q
    let P' := listProd (rest.filter (fun x => x != q))
    let E' := egyptianNum (rest.filter (fun x => x != q))
    have hP : listProd rest = q ^ c * P' := listProd_split_count q rest
    by_cases hpq : p = q
    · subst hpq
      simp only [egyptianNum, List.count_cons_self, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mul_add, hP, ih]
      change p * (p ^ c * P') + p * (p ^ c * (c * P' + p * E')) =
        p ^ (c + 1) * ((c + 1) * P' + p * E')
      rw [Nat.pow_succ, Nat.mul_comm (p ^ c) p, ← Nat.mul_assoc p (p ^ c) P',
          ← Nat.mul_assoc p (p ^ c) (c * P' + p * E'), ← Nat.mul_add]
      congr 1
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hbne : (p != q) = true := by simp [hpq]
      rw [count_cons_eq_of_ne hpq]
      simp only [egyptianNum, List.filter_cons, hbne, ↓reduceIte]
      rw [Nat.mul_add, hP, ← Nat.mul_assoc q p (egyptianNum rest), Nat.mul_comm q p,
          Nat.mul_assoc p q (egyptianNum rest), ih]
      change q * (q ^ c * P') + p * (q ^ c * (c * P' + q * E')) =
        q ^ c * (c * (p * P') + q * (P' + p * E'))
      have h1 : q * (q ^ c * P') = q ^ c * (q * P') := by
        rw [← Nat.mul_assoc, Nat.mul_comm q (q ^ c), Nat.mul_assoc]
      have h2 : p * (q ^ c * (c * P' + q * E')) = q ^ c * (p * (c * P' + q * E')) := by
        rw [← Nat.mul_assoc, Nat.mul_comm p (q ^ c), Nat.mul_assoc]
      rw [h1, h2, ← Nat.mul_add]
      congr 1
      rw [Nat.mul_add p (c * P') (q * E'), Nat.mul_add q P' (p * E')]
      have ha : p * (c * P') = c * (p * P') := by
        rw [← Nat.mul_assoc, Nat.mul_comm p c, Nat.mul_assoc]
      have hb : p * (q * E') = q * (p * E') := by
        rw [← Nat.mul_assoc, Nat.mul_comm p q, Nat.mul_assoc]
      rw [ha, hb]
      omega

private theorem prime_not_dvd_filter_prod {q : Nat} (hq : IsPrime q)
    {L : List Nat} (hL : ∀ x ∈ L, IsPrime x) :
    ¬ (q ∣ listProd (L.filter (fun x => x != q))) := by
  induction L with
  | nil =>
    simp only [List.filter_nil, listProd]
    intro hd
    have := Nat.dvd_one.mp hd
    have := hq.1
    omega
  | cons p rest ih =>
    have hrest : ∀ x ∈ rest, IsPrime x := fun x hx => hL x (by simp [hx])
    by_cases hpq : p = q
    · subst hpq
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest
    · have hbne : (p != q) = true := by simp [hpq]
      simp only [List.filter_cons, hbne, ↓reduceIte, listProd]
      intro hd
      cases prime_dvd_mul hq hd with
      | inl hqp =>
        have hp_prime : IsPrime p := hL p (by simp)
        cases hp_prime.2 q hqp with
        | inl h1 => have := hq.1; omega
        | inr h2 => exact hpq h2.symm
      | inr hqrest => exact ih hrest hqrest

private theorem count_le_length (q : Nat) (L : List Nat) : L.count q ≤ L.length := by
  induction L with
  | nil => simp
  | cons p rest ih =>
    by_cases hpq : p = q
    · subst hpq
      simp only [List.count_cons_self, List.length_cons]
      omega
    · rw [count_cons_eq_of_ne hpq]
      simp only [List.length_cons]
      omega

private theorem mod_eq_zero_of_add_mod_eq {a b q : Nat} (hq : 1 ≤ q)
    (h : (a + b) % q = b % q) : a % q = 0 := by
  have ha : a % q < q := Nat.mod_lt a hq
  have hb : b % q < q := Nat.mod_lt b hq
  rw [Nat.add_mod] at h
  by_cases hsum : a % q + b % q < q
  · rw [Nat.mod_eq_of_lt hsum] at h; omega
  · have h1 : (a % q + b % q) % q = a % q + b % q - q := by
      have h2 : a % q + b % q = (a % q + b % q - q) + q := by omega
      conv => lhs; rw [h2]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1] at h; omega

private theorem mem_of_count_pos {q : Nat} {L : List Nat} (h : 1 ≤ L.count q) : q ∈ L := by
  induction L with
  | nil => simp at h
  | cons p rest ih =>
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [count_cons_eq_of_ne hpq] at h
      exact List.mem_cons_of_mem p (ih h)

theorem thm_prime_egyptian_diagonalization
    {P r A : Nat} {ps qs : List Nat}
    (hr : 1 ≤ r)
    (hps_len : ps.length = r) (hqs_len : qs.length = r)
    (hps : ∀ p ∈ ps, IsPrime p ∧ r < p ∧ p ≤ A ∧ p < P)
    (hqs : ∀ q ∈ qs, IsPrime q ∧ r < q ∧ q ≤ A ∧ q < P)
    (hbound : r * A ^ (2 * r - 1) < P)
    (hcong : (egyptianNum ps * listProd qs) % P = (egyptianNum qs * listProd ps) % P) :
    ∀ q : Nat, IsPrime q → ps.count q = qs.count q := by
  have hpow_eq : A ^ (r - 1) * A ^ r = A ^ (2 * r - 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hlhs_lt : egyptianNum ps * listProd qs < P := by
    have h1 : egyptianNum ps ≤ r * A ^ (r - 1) := by
      rw [← hps_len]
      exact egyptianNum_le_pow (fun x hx => (hps x hx).2.2.1) (by omega)
    have h2 : listProd qs ≤ A ^ r := by
      rw [← hqs_len]
      exact listProd_le_pow (fun x hx => (hqs x hx).2.2.1)
    have h3 : egyptianNum ps * listProd qs ≤ (r * A ^ (r - 1)) * A ^ r :=
      Nat.mul_le_mul h1 h2
    rw [Nat.mul_assoc, hpow_eq] at h3
    omega
  have hrhs_lt : egyptianNum qs * listProd ps < P := by
    have h1 : egyptianNum qs ≤ r * A ^ (r - 1) := by
      rw [← hqs_len]
      exact egyptianNum_le_pow (fun x hx => (hqs x hx).2.2.1) (by omega)
    have h2 : listProd ps ≤ A ^ r := by
      rw [← hps_len]
      exact listProd_le_pow (fun x hx => (hps x hx).2.2.1)
    have h3 : egyptianNum qs * listProd ps ≤ (r * A ^ (r - 1)) * A ^ r :=
      Nat.mul_le_mul h1 h2
    rw [Nat.mul_assoc, hpow_eq] at h3
    omega
  rw [Nat.mod_eq_of_lt hlhs_lt, Nat.mod_eq_of_lt hrhs_lt] at hcong
  intro q hq
  let c1 := ps.count q
  let c2 := qs.count q
  let P1 := listProd (ps.filter (fun x => x != q))
  let P2 := listProd (qs.filter (fun x => x != q))
  let E1 := egyptianNum (ps.filter (fun x => x != q))
  let E2 := egyptianNum (qs.filter (fun x => x != q))
  by_cases hboth0 : c1 = 0 ∧ c2 = 0
  · exact hboth0.1.trans hboth0.2.symm
  · have hq_gt_r : r < q := by
      by_cases hc1 : 1 ≤ c1
      · exact (hps q (mem_of_count_pos hc1)).2.1
      · have hc2 : 1 ≤ c2 := by omega
        exact (hqs q (mem_of_count_pos hc2)).2.1
    have hq_pos : 1 ≤ q := by have := hq.1; omega
    have hmul_eq : (q * egyptianNum ps) * listProd qs = (q * egyptianNum qs) * listProd ps := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact congrArg (fun z => q * z) hcong
    rw [egyptianNum_split_count q ps, listProd_split_count q qs,
        egyptianNum_split_count q qs, listProd_split_count q ps] at hmul_eq
    have hlhs_rearr :
        q ^ c1 * (c1 * P1 + q * E1) * (q ^ c2 * P2) =
        q ^ (c1 + c2) * ((c1 * P1 + q * E1) * P2) := by
      rw [Nat.pow_add, Nat.mul_assoc (q ^ c1), ← Nat.mul_assoc (c1 * P1 + q * E1),
          Nat.mul_comm (c1 * P1 + q * E1) (q ^ c2), Nat.mul_assoc (q ^ c2),
          ← Nat.mul_assoc (q ^ c1)]
    have hrhs_rearr :
        q ^ c2 * (c2 * P2 + q * E2) * (q ^ c1 * P1) =
        q ^ (c1 + c2) * ((c2 * P2 + q * E2) * P1) := by
      rw [Nat.add_comm c1 c2, Nat.pow_add, Nat.mul_assoc (q ^ c2),
          ← Nat.mul_assoc (c2 * P2 + q * E2),
          Nat.mul_comm (c2 * P2 + q * E2) (q ^ c1), Nat.mul_assoc (q ^ c1),
          ← Nat.mul_assoc (q ^ c2)]
    change q ^ c1 * (c1 * P1 + q * E1) * (q ^ c2 * P2) =
           q ^ c2 * (c2 * P2 + q * E2) * (q ^ c1 * P1) at hmul_eq
    rw [hlhs_rearr, hrhs_rearr] at hmul_eq
    have hpow_pos : 0 < q ^ (c1 + c2) := Nat.pow_pos hq_pos
    have hcancel : (c1 * P1 + q * E1) * P2 = (c2 * P2 + q * E2) * P1 :=
      Nat.eq_of_mul_eq_mul_left hpow_pos hmul_eq
    have hmod_eq : (c1 * (P1 * P2)) % q = (c2 * (P1 * P2)) % q := by
      have h1 : (c1 * P1 + q * E1) * P2 = c1 * (P1 * P2) + q * (E1 * P2) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      have h2 : (c2 * P2 + q * E2) * P1 = c2 * (P1 * P2) + q * (E2 * P1) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm P2 P1, Nat.mul_assoc]
      rw [h1, h2] at hcancel
      have hmod := congrArg (fun z => z % q) hcancel
      simpa [Nat.add_mul_mod_self_left] using hmod
    have hnd1 : ¬ (q ∣ P1) := prime_not_dvd_filter_prod hq (fun x hx => (hps x hx).1)
    have hnd2 : ¬ (q ∣ P2) := prime_not_dvd_filter_prod hq (fun x hx => (hqs x hx).1)
    have hcop12 : Nat.gcd q (P1 * P2) = 1 :=
      coprime_mul_left (Nat.gcd_comm q P1 ▸ prime_not_dvd_imp_gcd_one hq hnd1)
        (Nat.gcd_comm q P2 ▸ prime_not_dvd_imp_gcd_one hq hnd2) |> fun h => by
          rw [Nat.gcd_comm]; exact h
    have hc1_le : c1 ≤ r := by rw [← hps_len]; exact count_le_length q ps
    have hc2_le : c2 ≤ r := by rw [← hqs_len]; exact count_le_length q qs
    by_cases hle : c2 ≤ c1
    · have hdvd_diff : q ∣ (c1 - c2) * (P1 * P2) := by
        apply Nat.dvd_of_mod_eq_zero
        have hsub : (c1 - c2) * (P1 * P2) + c2 * (P1 * P2) = c1 * (P1 * P2) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        have hm1 : ((c1 - c2) * (P1 * P2) + c2 * (P1 * P2)) % q = (c2 * (P1 * P2)) % q := by
          rw [hsub, hmod_eq]
        exact mod_eq_zero_of_add_mod_eq hq_pos hm1
      have hdvd : q ∣ (c1 - c2) :=
        coprime_dvd_of_dvd_mul hcop12 (Nat.mul_comm (c1 - c2) (P1 * P2) ▸ hdvd_diff)
      have hzero : c1 - c2 = 0 := by
        by_cases hz : c1 - c2 = 0
        · exact hz
        · exfalso
          have := Nat.le_of_dvd (by omega) hdvd
          omega
      omega
    · have hle' : c1 ≤ c2 := by omega
      have hdvd_diff : q ∣ (c2 - c1) * (P1 * P2) := by
        apply Nat.dvd_of_mod_eq_zero
        have hsub : (c2 - c1) * (P1 * P2) + c1 * (P1 * P2) = c2 * (P1 * P2) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hle']
        have hm1 : ((c2 - c1) * (P1 * P2) + c1 * (P1 * P2)) % q = (c1 * (P1 * P2)) % q := by
          rw [hsub, ← hmod_eq]
        exact mod_eq_zero_of_add_mod_eq hq_pos hm1
      have hdvd : q ∣ (c2 - c1) :=
        coprime_dvd_of_dvd_mul hcop12 (Nat.mul_comm (c2 - c1) (P1 * P2) ▸ hdvd_diff)
      have hzero : c2 - c1 = 0 := by
        by_cases hz : c2 - c1 = 0
        · exact hz
        · exfalso
          have := Nat.le_of_dvd (by omega) hdvd
          omega
      omega

end TaskY1RightEndAndOneSided

-- ============================================================================
-- Axiom Audit for All 11 Public Theorems
-- ============================================================================

#print axioms TaskY1RightEndAndOneSided.thm_dyadic_forbidden_bands
#print axioms TaskY1RightEndAndOneSided.thm_P_ne_half_minus_one
#print axioms TaskY1RightEndAndOneSided.thm_right_bound_not_dvd_3
#print axioms TaskY1RightEndAndOneSided.thm_right_bound_not_dvd_5
#print axioms TaskY1RightEndAndOneSided.thm_right_bound_not_dvd_7
#print axioms TaskY1RightEndAndOneSided.thm_right_bound_not_dvd_11
#print axioms TaskY1RightEndAndOneSided.thm_onesided_not_dvd_3
#print axioms TaskY1RightEndAndOneSided.thm_onesided_P_ge_13_of_not_dvd_105
#print axioms TaskY1RightEndAndOneSided.thm_killer_family_P_ne_23
#print axioms TaskY1RightEndAndOneSided.thm_odd_coset_separation
#print axioms TaskY1RightEndAndOneSided.thm_prime_egyptian_diagonalization
