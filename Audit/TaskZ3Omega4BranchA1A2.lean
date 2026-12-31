/-
  TaskZ3Omega4BranchA1A2.lean
  Pure Lean 4.36.0 (0 imports, 0 Mathlib) formalization of:
    1. Dynamical Cluster-Repeller Covering Radius Engine:
         thm_cluster_repeller_sound
         thm_M_23_lt_quarter, thm_M_235_lt_eighth, thm_M_237_lt_eighth
    2. Universal Regime 1 Bijection Lower Bound (all omega(u)=4, all exponents):
         thm_omega4_regime1_P_gt_sqrt_u
    3. Unconditional Exponent-Independent Closure of Branch A1 (7 <= p1 < p2 < p3 < p4):
         thm_omega4_branch_A1_closed
    4. Unconditional Exponent-Independent Closure of Branch A2 (p1 = 5, 11 <= p2 < p3 < p4):
         thm_omega4_branch_A2_closed

  Strictly uses only the 4 original axioms in ValidColoring u g.
  Zero sorry / admit / axiom / native_decide / unsafe / partial.
-/

namespace TaskZ3Omega4BranchA1A2

-- ============================================================================
-- MODULE 0: CORE DEFINITIONS & ELEMENTARY NUMBER THEORY (0 IMPORTS)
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
  1 ≤ x ∧ x < u ∧ Nat.Coprime x u

def DirtySet (u : Nat) (g : Nat → Bool) (x : Nat) : Prop :=
  IsUnit u x ∧ g x = false

def IsMinDirty (u : Nat) (g : Nat → Bool) (P : Nat) : Prop :=
  DirtySet u g P ∧ ∀ x : Nat, DirtySet u g x → P ≤ x

def IsStabilizer (u : Nat) (g : Nat → Bool) (h : Nat) : Prop :=
  Nat.Coprime h u ∧ ∀ x : Nat, IsUnit u x → g ((h * x) % u) = g x

inductive InGenSubgroup (u : Nat) (gens : List Nat) : Nat → Prop where
  | one : InGenSubgroup u gens 1
  | mul (g h : Nat) : g ∈ gens → InGenSubgroup u gens h → InGenSubgroup u gens ((g * h) % u)

def CoveringRadiusLt (u : Nat) (gens : List Nat) (num den : Nat) : Prop :=
  ∀ x : Nat, IsUnit u x → ∃ h : Nat, InGenSubgroup u gens h ∧ den * ((h * x) % u) < num * u

-- --- Bezout & Basic Divisibility ---

theorem bezout_int (a b : Nat) :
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

theorem dvd_nat_of_dvd_int {d n : Nat} (h : (d : Int) ∣ (n : Int)) : d ∣ n := by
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
      push_cast; rw [hk_eq]; exact hk
    exact_mod_cast this

theorem coprime_dvd_of_dvd_mul {a b c : Nat}
    (hg : Nat.Coprime a b) (hd : a ∣ b * c) : a ∣ c := by
  obtain ⟨x, y, hxy⟩ := bezout_int a b
  have hgcd : Nat.gcd a b = 1 := hg
  rw [hgcd] at hxy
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

theorem prime_not_dvd_imp_coprime {p a : Nat}
    (hp : IsPrime p) (hnd : ¬ p ∣ a) : Nat.Coprime p a := by
  unfold Nat.Coprime
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | h2
  · exact h1
  · exfalso
    apply hnd
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_mul {p a b : Nat}
    (hp : IsPrime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (coprime_dvd_of_dvd_mul (prime_not_dvd_imp_coprime hp ha) hd)

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (hd : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at hd
    have := Nat.le_of_dvd (by omega) hd
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · exact ih h1
    · exact h2

theorem coprime_mod_left (a m : Nat) : Nat.Coprime (a % m) m ↔ Nat.Coprime a m := by
  unfold Nat.Coprime
  by_cases hm : m = 0
  · subst hm; simp
  · rw [Nat.gcd_comm a m, Nat.gcd_rec m a]

theorem coprime_mul_mod_left (a b m : Nat) (ha : Nat.Coprime a m) (hb : Nat.Coprime b m) :
    Nat.Coprime ((a * b) % m) m :=
  (coprime_mod_left (a * b) m).mpr (Nat.Coprime.mul_left ha hb)

theorem coprime_pow_right {a b k : Nat} (h : Nat.Coprime a b) : Nat.Coprime a (b ^ k) := by
  induction k with
  | zero => simp [Nat.Coprime]
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_right ih h

theorem coprime_of_coprime_pow_right {a b k : Nat} (hk : 1 ≤ k) (h : Nat.Coprime a (b ^ k)) :
    Nat.Coprime a b := by
  have hbdvd : b ∣ b ^ k := by
    cases k with
    | zero => omega
    | succ k' => exact ⟨b ^ k', by rw [Nat.pow_succ, Nat.mul_comm]⟩
  exact Nat.Coprime.coprime_dvd_right hbdvd h

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsPrime at hp
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n :=
        Classical.byContradiction fun h => by
          apply hp
          refine ⟨hn, fun d hd => ?_⟩
          exact Classical.byContradiction fun h12 =>
            h ⟨d, hd, fun h1 => h12 (Or.inl h1), fun h2 => h12 (Or.inr h2)⟩
      obtain ⟨d, hdn, hd1, hdn_ne⟩ := hex
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hd_ge2 : 2 ≤ d := by omega
      have hd_lt : d < n := by omega
      obtain ⟨p, hp_pr, hpd⟩ := ih d hd_lt hd_ge2
      exact ⟨p, hp_pr, Nat.dvd_trans hpd hdn⟩

theorem not_coprime_iff_exists_prime_dvd {a b : Nat} (hb : 1 ≤ b) :
    ¬ Nat.Coprime a b ↔ ∃ p, IsPrime p ∧ p ∣ a ∧ p ∣ b := by
  constructor
  · intro hnc
    have hg_pos : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
    have hg_ne1 : Nat.gcd a b ≠ 1 := hnc
    obtain ⟨p, hp, hpd⟩ := exists_prime_dvd (n := Nat.gcd a b) (by omega)
    exact ⟨p, hp, Nat.dvd_trans hpd (Nat.gcd_dvd_left a b), Nat.dvd_trans hpd (Nat.gcd_dvd_right a b)⟩
  · rintro ⟨p, hp, hpa, hpb⟩ hcop
    have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    have h1 : Nat.gcd a b = 1 := hcop
    rw [h1] at hpg
    have := Nat.le_of_dvd (by omega) hpg
    have := hp.1
    omega

theorem unit_mul_mod {u a b : Nat} (hu : 2 ≤ u) (ha : Nat.Coprime a u) (hb : IsUnit u b) :
    IsUnit u ((a * b) % u) := by
  have hcop : Nat.Coprime ((a * b) % u) u := coprime_mul_mod_left a b u ha hb.2.2
  have hlt : (a * b) % u < u := Nat.mod_lt _ (by omega)
  have hpos : 1 ≤ (a * b) % u :=
    Classical.byContradiction fun h0 => by
      have hz : (a * b) % u = 0 := by omega
      rw [hz] at hcop
      have : u = 1 := by simpa [Nat.Coprime] using hcop
      omega
  exact ⟨hpos, hlt, hcop⟩

-- --- Basic ValidColoring Consequences ---

theorem g_add_mul_u {u : Nat} {g : Nat → Bool} (hvc : ValidColoring u g)
    {x c : Nat} (hx : 1 ≤ x) (hlt : x + c * u < 4 * u) :
    g (x + c * u) = g x := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hstep : x + (c + 1) * u = (x + c * u) + u := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hstep]
    have h1 : 1 ≤ x + c * u := by omega
    have h2 : (x + c * u) + u < 4 * u := by omega
    rw [hvc.period_u (x + c * u) h1 h2]
    exact ih (by omega)

theorem g_mod_u {u : Nat} {g : Nat → Bool} (hvc : ValidColoring u g)
    {x : Nat} (hpos : 1 ≤ x % u) (hlt : x < 4 * u) :
    g x = g (x % u) := by
  have hdiv : x % u + (x / u) * u = x := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod x u
  have h1 : g (x % u + (x / u) * u) = g (x % u) :=
    g_add_mul_u hvc hpos (hdiv.symm ▸ hlt)
  rwa [hdiv] at h1

theorem two_in_H {u : Nat} {g : Nat → Bool} (hvc : ValidColoring u g)
    (hu : 3 ≤ u) (hodd : u % 2 = 1) :
    IsStabilizer u g 2 := by
  have hcop2 : Nat.Coprime 2 u := by
    unfold Nat.Coprime
    have hd : Nat.gcd 2 u ∣ 2 := Nat.gcd_dvd_left 2 u
    have hle : Nat.gcd 2 u ≤ 2 := Nat.le_of_dvd (by omega) hd
    have hpos : 1 ≤ Nat.gcd 2 u := Nat.gcd_pos_of_pos_left u (by omega)
    by_cases h2 : Nat.gcd 2 u = 2
    · have : 2 ∣ u := h2 ▸ Nat.gcd_dvd_right 2 u
      omega
    · omega
  refine ⟨hcop2, fun x hx => ?_⟩
  have h2x_lt : 2 * x < 4 * u := by have := hx.2.1; omega
  have hmod_pos : 1 ≤ (2 * x) % u := (unit_mul_mod (by omega) hcop2 hx).1
  rw [← g_mod_u hvc hmod_pos h2x_lt]
  cases hgx : g x with
  | true =>
    exact hvc.mul_clean 2 x (by omega) hx.1 h2x_lt hvc.two_clean hgx
  | false =>
    cases hg2x : g (2 * x) with
    | false => rfl
    | true =>
      have := hvc.dvd_clean x (2 * x) hx.1 ⟨2, Nat.mul_comm 2 x⟩ h2x_lt hg2x
      rw [hgx] at this
      exact absurd this (by decide)

theorem inGenSubgroup_coprime {u : Nat} {gens : List Nat}
    (hgens : ∀ a ∈ gens, Nat.Coprime a u) {h : Nat} (hh : InGenSubgroup u gens h) :
    Nat.Coprime h u := by
  induction hh with
  | one => exact Nat.coprime_one_left u
  | mul a b ha _ ih => exact coprime_mul_mod_left a b u (hgens a ha) ih

theorem inGenSubgroup_stabilizer {u : Nat} {g : Nat → Bool} {gens : List Nat}
    (hu : 2 ≤ u) (hgens : ∀ a ∈ gens, IsStabilizer u g a) {h : Nat} (hh : InGenSubgroup u gens h) :
    IsStabilizer u g h := by
  induction hh with
  | one =>
    refine ⟨Nat.coprime_one_left u, fun x hx => ?_⟩
    rw [Nat.one_mul, Nat.mod_eq_of_lt hx.2.1]
  | mul a b ha _ ih =>
    have hsa := hgens a ha
    refine ⟨coprime_mul_mod_left a b u hsa.1 ih.1, fun x hx => ?_⟩
    have hmul : ((a * b) % u * x) % u = (a * ((b * x) % u)) % u := by
      rw [Nat.mul_mod ((a * b) % u) x, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
      rw [Nat.mul_mod a ((b * x) % u), Nat.mod_mod, ← Nat.mul_mod]
    rw [hmul, hsa.2 _ (unit_mul_mod hu ih.1 hx), ih.2 x hx]

theorem min_dirty_prime {u : Nat} {g : Nat → Bool} (hvc : ValidColoring u g)
    {P : Nat} (hP : IsMinDirty u g P) : IsPrime P := by
  have hP1 : P ≠ 1 := by
    intro h1; subst h1
    have := hP.1.2; rw [hvc.one_clean] at this; exact absurd this (by decide)
  have hP_ge2 : 2 ≤ P := by have := hP.1.1.1; omega
  refine ⟨hP_ge2, fun d hd => ?_⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdP : d = P
    · exact Or.inr hdP
    · exfalso
      obtain ⟨k, hk⟩ := hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ (by omega)
      have hd_lt : d < P := by
        have := Nat.le_of_dvd (by omega) ⟨k, hk⟩; omega
      have hk_pos : 1 ≤ k :=
        Classical.byContradiction fun h0 => by
          have hk0 : k = 0 := by omega
          rw [hk0, Nat.mul_zero] at hk
          omega
      have hk_lt : k < P := by
        have : d ≥ 2 := by omega
        have : 2 * k ≤ d * k := Nat.mul_le_mul_right k this
        omega
      have hcop_d : Nat.Coprime d u := Nat.Coprime.coprime_dvd_left ⟨k, hk⟩ hP.1.1.2.2
      have hcop_k : Nat.Coprime k u := Nat.Coprime.coprime_dvd_left ⟨d, by rw [Nat.mul_comm, ← hk]⟩ hP.1.1.2.2
      have hu_d : IsUnit u d := ⟨hd_pos, Nat.lt_trans hd_lt hP.1.1.2.1, hcop_d⟩
      have hu_k : IsUnit u k := ⟨hk_pos, Nat.lt_trans hk_lt hP.1.1.2.1, hcop_k⟩
      have hgd : g d = true := by
        cases h : g d
        · have := hP.2 d ⟨hu_d, h⟩; omega
        · rfl
      have hgk : g k = true := by
        cases h : g k
        · have := hP.2 k ⟨hu_k, h⟩; omega
        · rfl
      have hdk_lt : d * k < 4 * u := by rw [← hk]; have := hP.1.1.2.1; omega
      have hgP : g P = true := by rw [hk]; exact hvc.mul_clean d k hd_pos hk_pos hdk_lt hgd hgk
      rw [hP.1.2] at hgP
      exact absurd hgP (by decide)

theorem min_dirty_lt_covering_radius {u : Nat} {g : Nat → Bool} {gens : List Nat}
    {num den P : Nat} (hu : 2 ≤ u)
    (hgens : ∀ a ∈ gens, IsStabilizer u g a)
    (hcov : CoveringRadiusLt u gens num den)
    (hP : IsMinDirty u g P) :
    den * P < num * u := by
  obtain ⟨h, hh, hlt⟩ := hcov P hP.1.1
  have hsh := inGenSubgroup_stabilizer hu hgens hh
  have hdirty : DirtySet u g ((h * P) % u) := by
    refine ⟨unit_mul_mod hu hsh.1 hP.1.1, ?_⟩
    rw [hsh.2 P hP.1.1, hP.1.2]
  have hle : P ≤ (h * P) % u := hP.2 _ hdirty
  have hmul : den * P ≤ den * ((h * P) % u) := Nat.mul_le_mul_left den hle
  omega

theorem self_bootstrap_in_H {u : Nat} {g : Nat → Bool} {gens : List Nat}
    {num den s : Nat} (hvc : ValidColoring u g) (hu : 3 ≤ u)
    (hgens : ∀ a ∈ gens, IsStabilizer u g a)
    (hcov : CoveringRadiusLt u gens num den)
    (hs1 : 1 ≤ s) (hs_cop : Nat.Coprime s u) (hgs : g s = true)
    (hbound : s * num ≤ 4 * den) :
    IsStabilizer u g s := by
  refine ⟨hs_cop, fun x hx => ?_⟩
  obtain ⟨h, hh, hlt⟩ := hcov x hx
  have hsh := inGenSubgroup_stabilizer (by omega) hgens hh
  let y := (h * x) % u
  have hy : IsUnit u y := unit_mul_mod (by omega) hsh.1 hx
  have hsy_lt : s * y < 4 * u := by
    have h1 : den * (s * y) = s * (den * y) := by rw [Nat.mul_left_comm]
    have h2 : s * (den * y) < s * (num * u) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have h3 : s * (num * u) = (s * num) * u := by rw [Nat.mul_assoc]
    have h4 : (s * num) * u ≤ (4 * den) * u := Nat.mul_le_mul_right u hbound
    have h5 : (4 * den) * u = den * (4 * u) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
    have h6 : den * (s * y) < den * (4 * u) := by omega
    exact Nat.lt_of_mul_lt_mul_left h6
  have hsy_mod_pos : 1 ≤ (s * y) % u := (unit_mul_mod (by omega) hs_cop hy).1
  have hgy_eq : g ((s * y) % u) = g y := by
    rw [← g_mod_u hvc hsy_mod_pos hsy_lt]
    cases hgy : g y with
    | true => exact hvc.mul_clean s y hs1 hy.1 hsy_lt hgs hgy
    | false =>
      cases hgsy : g (s * y) with
      | false => rfl
      | true =>
        have := hvc.dvd_clean y (s * y) hy.1 ⟨s, Nat.mul_comm s y⟩ hsy_lt hgsy
        rw [hgy] at this; exact absurd this (by decide)
  have hcomm : (h * ((s * x) % u)) % u = (s * y) % u := by
    show (h * ((s * x) % u)) % u = (s * ((h * x) % u)) % u
    rw [Nat.mul_mod h ((s * x) % u), Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.mul_mod s ((h * x) % u), Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.mul_left_comm]
  have h1 : g ((s * x) % u) = g ((h * ((s * x) % u)) % u) :=
    (hsh.2 _ (unit_mul_mod (by omega) hs_cop hx)).symm
  rw [h1, hcomm, hgy_eq, hsh.2 x hx]

theorem covering_2_lt_half {u : Nat} (hu : 3 ≤ u) (_hodd : u % 2 = 1) :
    CoveringRadiusLt u [2] 1 2 := by
  intro x hx
  suffices ∀ y : Nat, (∃ h, InGenSubgroup u [2] h ∧ (h * x) % u = y) →
      ∃ h, InGenSubgroup u [2] h ∧ 2 * ((h * x) % u) < 1 * u by
    exact this x ⟨1, InGenSubgroup.one, by rw [Nat.one_mul, Nat.mod_eq_of_lt hx.2.1]⟩
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rintro ⟨h, hh, rfl⟩
    by_cases hlt : 2 * ((h * x) % u) < u
    · exact ⟨h, hh, by omega⟩
    · have hlt_u : (h * x) % u < u := Nat.mod_lt _ (by omega)
      have hnew : ((2 * h) % u * x) % u = 2 * ((h * x) % u) - u := by
        have h1 : ((2 * h) % u * x) % u = (2 * ((h * x) % u)) % u := by
          rw [Nat.mul_mod ((2 * h) % u) x, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
          rw [Nat.mul_mod 2 ((h * x) % u), Nat.mod_mod, ← Nat.mul_mod]
        rw [h1]
        have hsub : 2 * ((h * x) % u) = (2 * ((h * x) % u) - u) + u := by omega
        have hlt2 : 2 * ((h * x) % u) - u < u := by omega
        have hmod : ((2 * ((h * x) % u) - u) + u) % u = 2 * ((h * x) % u) - u := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [← hsub] at hmod
        exact hmod
      have hdec : ((2 * h) % u * x) % u < (h * x) % u := by rw [hnew]; omega
      exact ih _ hdec ⟨(2 * h) % u, InGenSubgroup.mul 2 h (by simp) hh, rfl⟩

theorem three_clean {u : Nat} {g : Nat → Bool} (hvc : ValidColoring u g)
    (hu : 3 ≤ u) (hnd3 : ¬ 3 ∣ u) : g 3 = true := by
  have hm : u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hm with h1 | h2
  · have hlt : 1 + 2 * u < 4 * u := by omega
    have hg : g (1 + 2 * u) = true := by
      rw [g_add_mul_u hvc (by omega) hlt]; exact hvc.one_clean
    have hd : 3 ∣ (1 + 2 * u) := by omega
    exact hvc.dvd_clean 3 (1 + 2 * u) (by omega) hd hlt hg
  · have hlt : 1 + 1 * u < 4 * u := by omega
    have hg : g (1 + 1 * u) = true := by
      rw [g_add_mul_u hvc (by omega) hlt]; exact hvc.one_clean
    have hd : 3 ∣ (1 + 1 * u) := by omega
    exact hvc.dvd_clean 3 (1 + 1 * u) (by omega) hd hlt hg

theorem four_clean {u : Nat} {g : Nat → Bool} (hvc : ValidColoring u g) (hu : 3 ≤ u) :
    g 4 = true :=
  hvc.mul_clean 2 2 (by omega) (by omega) (by omega) hvc.two_clean hvc.two_clean

theorem five_clean {u : Nat} {g : Nat → Bool} (hvc : ValidColoring u g)
    (hu : 5 ≤ u) (hnd5 : ¬ 5 ∣ u) : g 5 = true := by
  have hg4 := four_clean hvc (by omega)
  have hm : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
  rcases hm with h1 | h2 | h3 | h4
  · have hlt : 4 + 1 * u < 4 * u := by omega
    have hg : g (4 + 1 * u) = true := by rw [g_add_mul_u hvc (by omega) hlt]; exact hg4
    exact hvc.dvd_clean 5 (4 + 1 * u) (by omega) (by omega) hlt hg
  · have hlt : 1 + 2 * u < 4 * u := by omega
    have hg : g (1 + 2 * u) = true := by rw [g_add_mul_u hvc (by omega) hlt]; exact hvc.one_clean
    exact hvc.dvd_clean 5 (1 + 2 * u) (by omega) (by omega) hlt hg
  · have hlt : 2 + 1 * u < 4 * u := by omega
    have hg : g (2 + 1 * u) = true := by rw [g_add_mul_u hvc (by omega) hlt]; exact hvc.two_clean
    exact hvc.dvd_clean 5 (2 + 1 * u) (by omega) (by omega) hlt hg
  · have hlt : 1 + 1 * u < 4 * u := by omega
    have hg : g (1 + 1 * u) = true := by rw [g_add_mul_u hvc (by omega) hlt]; exact hvc.one_clean
    exact hvc.dvd_clean 5 (1 + 1 * u) (by omega) (by omega) hlt hg

theorem seven_clean {u : Nat} {g : Nat → Bool} (hvc : ValidColoring u g)
    (hu : 5 ≤ u) (hnd7 : ¬ 7 ∣ u) : g 7 = true := by
  have hg4 := four_clean hvc (by omega)
  have hm : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 3 ∨ u % 7 = 4 ∨ u % 7 = 5 ∨ u % 7 = 6 := by omega
  rcases hm with h1 | h2 | h3 | h4 | h5 | h6
  · have hlt : 4 + 3 * u < 4 * u := by omega
    have hg : g (4 + 3 * u) = true := by rw [g_add_mul_u hvc (by omega) hlt]; exact hg4
    exact hvc.dvd_clean 7 (4 + 3 * u) (by omega) (by omega) hlt hg
  · have hlt : 1 + 3 * u < 4 * u := by omega
    have hg : g (1 + 3 * u) = true := by rw [g_add_mul_u hvc (by omega) hlt]; exact hvc.one_clean
    exact hvc.dvd_clean 7 (1 + 3 * u) (by omega) (by omega) hlt hg
  · have hlt : 4 + 1 * u < 4 * u := by omega
    have hg : g (4 + 1 * u) = true := by rw [g_add_mul_u hvc (by omega) hlt]; exact hg4
    exact hvc.dvd_clean 7 (4 + 1 * u) (by omega) (by omega) hlt hg
  · have hlt : 2 + 3 * u < 4 * u := by omega
    have hg : g (2 + 3 * u) = true := by rw [g_add_mul_u hvc (by omega) hlt]; exact hvc.two_clean
    exact hvc.dvd_clean 7 (2 + 3 * u) (by omega) (by omega) hlt hg
  · have hlt : 2 + 1 * u < 4 * u := by omega
    have hg : g (2 + 1 * u) = true := by rw [g_add_mul_u hvc (by omega) hlt]; exact hvc.two_clean
    exact hvc.dvd_clean 7 (2 + 1 * u) (by omega) (by omega) hlt hg
  · have hlt : 1 + 1 * u < 4 * u := by omega
    have hg : g (1 + 1 * u) = true := by rw [g_add_mul_u hvc (by omega) hlt]; exact hvc.one_clean
    exact hvc.dvd_clean 7 (1 + 1 * u) (by omega) (by omega) hlt hg

theorem three_in_H {u : Nat} {g : Nat → Bool} (hvc : ValidColoring u g)
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hnd3 : ¬ 3 ∣ u) :
    IsStabilizer u g 3 := by
  have h2H := two_in_H hvc hu hodd
  have hcov := covering_2_lt_half hu hodd
  have h3p : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    rcases hd with ⟨k, hk⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl <;> omega⟩
  have hcop3 : Nat.Coprime 3 u := prime_not_dvd_imp_coprime h3p hnd3
  exact self_bootstrap_in_H hvc hu (fun a ha => by simp at ha; subst ha; exact h2H)
    hcov (by omega) hcop3 (three_clean hvc hu hnd3) (by omega)

-- ============================================================================
-- MODULE 1: RATIONAL INTERVAL DYNAMICAL CLUSTER-REPELLER ENGINE
-- ============================================================================

structure Q where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

def qMk (n d : Nat) : Q :=
  let g := Nat.gcd n d
  if g == 0 then ⟨0, 1⟩ else ⟨n / g, d / g⟩

def qLe (a b : Q) : Bool := a.num * b.den ≤ b.num * a.den
def qLt (a b : Q) : Bool := a.num * b.den < b.num * a.den
def qMax (a b : Q) : Q := if qLe a b then b else a
def qMin (a b : Q) : Q := if qLe a b then a else b

def qShiftDiv (k : Nat) (q : Q) (g : Nat) : Q :=
  qMk (k * q.den + q.num) (q.den * g)

structure Ivl where
  lo : Q
  hi : Q
  deriving DecidableEq, Repr

def preimageUnion (B : List Ivl) (g : Nat) : List Ivl :=
  (List.range g).flatMap fun k =>
    B.map fun iv => ⟨qShiftDiv k iv.lo g, qShiftDiv k iv.hi g⟩

def intersectMergeAux : Nat → List Ivl → List Ivl → List Ivl
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _, [] => []
  | fuel + 1, a :: as, b :: bs =>
    let lo := qMax a.lo b.lo
    let hi := qMin a.hi b.hi
    let rest :=
      if qLt a.hi b.hi then intersectMergeAux fuel as (b :: bs)
      else intersectMergeAux fuel (a :: as) bs
    if qLt lo hi then ⟨lo, hi⟩ :: rest else rest

def intersectSorted (A B : List Ivl) : List Ivl :=
  intersectMergeAux (A.length + B.length + 1) A B

inductive RepellerOp where
  | pre (g : Nat)
  | zero (k : Nat)
  | rat (r d ord2 i1 i2 : Nat)
  deriving DecidableEq, Repr

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def checkSorted (B : List Ivl) : Bool :=
  match B with
  | [] => true
  | [iv] => iv.lo.den > 0 && iv.hi.den > 0 && qLt iv.lo iv.hi
  | iv1 :: iv2 :: rest =>
    iv1.lo.den > 0 && iv1.hi.den > 0 && qLt iv1.lo iv1.hi &&
    qLe iv1.hi iv2.lo && checkSorted (iv2 :: rest)

def applyOp (gens excList : List Nat) (B : List Ivl) (op : RepellerOp) : Option (List Ivl) :=
  match op with
  | .pre g =>
    if g ∈ gens && g ≥ 2 then
      let pre := preimageUnion B g
      if checkSorted pre then
        let B' := intersectSorted B pre
        if checkSorted B' then some B' else none
      else none
    else none
  | .zero k =>
    let nB := B.length
    if 2 ∈ gens && k ≥ 1 && k ≤ nB then
      match B.getLast?, B[nB - k]? with
      | some lastIv, some startIv =>
        if lastIv.hi.num == lastIv.hi.den && lastIv.hi.den > 0 &&
           startIv.lo.den ≤ 2 * startIv.lo.num && startIv.lo.num ≤ startIv.lo.den then
          let annL : Q := ⟨2 * startIv.lo.num - startIv.lo.den, startIv.lo.den⟩
          let okPrev : Bool :=
            if nB - k = 0 then true
            else match B[nB - k - 1]? with
              | some prevIv => qLe prevIv.hi annL
              | none => false
          let B' := B.take (nB - k)
          match okPrev, checkSorted B' with
          | true, true => some B'
          | _, _ => none
        else none
      | _, _ => none
    else none
  | .rat r d ord2 i1 i2 =>
    let nB := B.length
    if 2 ∈ gens && d ≥ 3 && d % 2 == 1 && r ≥ 1 && r < d && Nat.gcd r d == 1 &&
       ord2 ≥ 1 && pow2 ord2 % d == 1 && d ∈ excList &&
       i1 ≤ i2 && i2 < nB then
      match B[i1]?, B[i2]? with
      | some iv1, some iv2 =>
        let M := pow2 ord2
        let lNum := iv1.lo.num
        let lDen := iv1.lo.den
        let rNum := iv2.hi.num
        let rDen := iv2.hi.den
        if lNum * d ≤ r * lDen && r * rDen ≤ rNum * d &&
           M * (r * lDen - lNum * d) ≤ r * lDen &&
           r * rDen + M * (rNum * d - r * rDen) ≤ d * rDen then
          let aL : Q := ⟨r * lDen - M * (r * lDen - lNum * d), d * lDen⟩
          let aR : Q := ⟨r * rDen + M * (rNum * d - r * rDen), d * rDen⟩
          let okL : Bool :=
            if i1 == 0 then true
            else match B[i1 - 1]? with
              | some prevIv => qLe prevIv.hi aL
              | none => false
          let okR : Bool :=
            if i2 + 1 == nB then true
            else match B[i2 + 1]? with
              | some nextIv => qLe aR nextIv.lo
              | none => false
          let B' := B.take i1 ++ B.drop (i2 + 1)
          match okL, okR, checkSorted B' with
          | true, true, true => some B'
          | _, _, _ => none
        else none
      | _, _ => none
    else none

def replayOps (gens excList : List Nat) (B : List Ivl) : List RepellerOp → Option (List Ivl)
  | [] => some B
  | op :: ops =>
    match applyOp gens excList B op with
    | some B' => replayOps gens excList B' ops
    | none => none

def checkRepellerCert (gens excList : List Nat) (num den : Nat) (ops : List RepellerOp) : Bool :=
  if den > 0 && num < den then
    match replayOps gens excList [⟨⟨num, den⟩, ⟨1, 1⟩⟩] ops with
    | some [] => true
    | _ => false
  else false

-- --- Rational & Interval Soundness Lemmas ---

def InOpenIvl (iv : Ivl) (x u : Nat) : Prop :=
  iv.lo.num * u < x * iv.lo.den ∧ x * iv.hi.den < iv.hi.num * u

def InIvlList (B : List Ivl) (x u : Nat) : Prop :=
  ∃ iv ∈ B, InOpenIvl iv x u

theorem qMk_pos {n d : Nat} (hd : 0 < d) : 0 < (qMk n d).den := by
  have hg : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_right n hd
  have hne : (Nat.gcd n d == 0) = false := by
    cases h : (Nat.gcd n d == 0)
    · rfl
    · exfalso; simp at h; omega
  dsimp only [qMk]
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right n d)) hg

theorem qMk_eq_cross (n d : Nat) (hd : 0 < d) :
    (qMk n d).num * d = n * (qMk n d).den := by
  have hg : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_right n hd
  have hne : (Nat.gcd n d == 0) = false := by
    cases h : (Nat.gcd n d == 0)
    · rfl
    · exfalso; simp at h; omega
  dsimp only [qMk]
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : Nat.gcd n d * (n / Nat.gcd n d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)
  have h2 : Nat.gcd n d * (d / Nat.gcd n d) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right n d)
  have hmul : Nat.gcd n d * ((n / Nat.gcd n d) * d) = Nat.gcd n d * (n * (d / Nat.gcd n d)) := by
    rw [← Nat.mul_assoc, h1, Nat.mul_left_comm, h2]
  exact Nat.eq_of_mul_eq_mul_left hg hmul

theorem qLt_iff {a b : Q} : qLt a b = true ↔ a.num * b.den < b.num * a.den := by
  unfold qLt; simp

theorem qLe_iff {a b : Q} : qLe a b = true ↔ a.num * b.den ≤ b.num * a.den := by
  unfold qLe; simp

theorem qLe_trans_lt_left {a b : Q} {x u : Nat}
    (ha : 0 < a.den) (hle : qLe a b = true) (hlt : b.num * u < x * b.den) :
    a.num * u < x * a.den := by
  rw [qLe_iff] at hle
  have h1 : (a.num * u) * b.den ≤ (b.num * u) * a.den := by
    have e1 : a.num * u * b.den = (a.num * b.den) * u := by rw [Nat.mul_right_comm]
    have e2 : b.num * u * a.den = (b.num * a.den) * u := by rw [Nat.mul_right_comm]
    have := Nat.mul_le_mul_right u hle
    omega
  have h2 : (b.num * u) * a.den < (x * b.den) * a.den := Nat.mul_lt_mul_of_pos_right hlt ha
  have h3 : (x * b.den) * a.den = (x * a.den) * b.den := by rw [Nat.mul_right_comm]
  have h4 : (a.num * u) * b.den < (x * a.den) * b.den := by omega
  exact Nat.lt_of_mul_lt_mul_right h4

theorem qLe_trans_lt_right {a b : Q} {x u : Nat}
    (hb : 0 < b.den) (hle : qLe a b = true) (hlt : x * a.den < a.num * u) :
    x * b.den < b.num * u := by
  rw [qLe_iff] at hle
  have h1 : (x * a.den) * b.den < (a.num * u) * b.den := Nat.mul_lt_mul_of_pos_right hlt hb
  have h2 : (a.num * u) * b.den ≤ (b.num * u) * a.den := by
    have e1 : a.num * u * b.den = (a.num * b.den) * u := by rw [Nat.mul_right_comm]
    have e2 : b.num * u * a.den = (b.num * a.den) * u := by rw [Nat.mul_right_comm]
    have := Nat.mul_le_mul_right u hle
    omega
  have h3 : (x * a.den) * b.den = (x * b.den) * a.den := by rw [Nat.mul_right_comm]
  have h4 : (x * b.den) * a.den < (b.num * u) * a.den := by omega
  exact Nat.lt_of_mul_lt_mul_right h4

theorem checkSorted_den_pos {B : List Ivl} (hs : checkSorted B = true) :
    ∀ iv ∈ B, 0 < iv.lo.den ∧ 0 < iv.hi.den := by
  induction B with
  | nil => intro iv hiv; simp at hiv
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [checkSorted] at hs
      intro iv hiv
      simp at hiv; subst hiv
      exact ⟨hs.1.1, hs.1.2⟩
    | cons b bs =>
      simp only [checkSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
      intro iv hiv
      simp only [List.mem_cons] at hiv
      rcases hiv with rfl | hmem
      · exact ⟨hs.1.1.1.1, hs.1.1.1.2⟩
      · exact ih hs.2 iv (by simp [hmem])

theorem checkSorted_lt {B : List Ivl} (hs : checkSorted B = true) :
    ∀ iv ∈ B, qLt iv.lo iv.hi = true := by
  induction B with
  | nil => intro iv hiv; simp at hiv
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [checkSorted] at hs
      intro iv hiv; simp at hiv; subst hiv; exact hs.2
    | cons b bs =>
      simp only [checkSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
      intro iv hiv
      simp only [List.mem_cons] at hiv
      rcases hiv with rfl | hmem
      · exact hs.1.1.2
      · exact ih hs.2 iv (by simp [hmem])

theorem checkSorted_ordered {B : List Ivl} (hs : checkSorted B = true) :
    ∀ i j : Nat, i < j → ∀ iv1 iv2, B[i]? = some iv1 → B[j]? = some iv2 →
      qLe iv1.hi iv2.lo = true := by
  induction B with
  | nil => intro i j _ iv1 _ h1; simp at h1
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro i j hij iv1 iv2 h1 h2
      cases j with
      | zero => omega
      | succ j' => simp at h2
    | cons b bs =>
      simp only [checkSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
      intro i j hij iv1 iv2 h1 h2
      cases i with
      | zero =>
        simp at h1; subst h1
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem?_cons_succ] at h2
          cases j' with
          | zero =>
            simp at h2; subst h2
            exact hs.1.2
          | succ j'' =>
            have hle_b := ih hs.2 0 (j'' + 1) (by omega) b iv2 (by simp) h2
            have hden_blo : 0 < b.lo.den := (checkSorted_den_pos hs.2 b (by simp)).1
            have hden_bhi : 0 < b.hi.den := (checkSorted_den_pos hs.2 b (by simp)).2
            have hlt_b : qLt b.lo b.hi = true := checkSorted_lt hs.2 b (by simp)
            have h1' : a.hi.num * b.lo.den ≤ b.lo.num * a.hi.den := qLe_iff.mp hs.1.2
            have h2' : b.lo.num * b.hi.den < b.hi.num * b.lo.den := qLt_iff.mp hlt_b
            have h3' : b.hi.num * iv2.lo.den ≤ iv2.lo.num * b.hi.den := qLe_iff.mp hle_b
            rw [qLe_iff]
            have hstep1 : a.hi.num * b.hi.den ≤ b.hi.num * a.hi.den := by
              have t1 : (a.hi.num * b.lo.den) * b.hi.den ≤ (b.lo.num * a.hi.den) * b.hi.den :=
                Nat.mul_le_mul_right b.hi.den h1'
              have t2 : (b.lo.num * b.hi.den) * a.hi.den ≤ (b.hi.num * b.lo.den) * a.hi.den :=
                Nat.mul_le_mul_right a.hi.den (Nat.le_of_lt h2')
              have e1 : a.hi.num * b.lo.den * b.hi.den = (a.hi.num * b.hi.den) * b.lo.den := by rw [Nat.mul_right_comm]
              have e2 : b.lo.num * a.hi.den * b.hi.den = (b.lo.num * b.hi.den) * a.hi.den := by rw [Nat.mul_right_comm]
              have e3 : b.hi.num * b.lo.den * a.hi.den = (b.hi.num * a.hi.den) * b.lo.den := by rw [Nat.mul_right_comm]
              exact Nat.le_of_mul_le_mul_right (by omega) hden_blo
            have t1 : (a.hi.num * b.hi.den) * iv2.lo.den ≤ (b.hi.num * a.hi.den) * iv2.lo.den :=
              Nat.mul_le_mul_right iv2.lo.den hstep1
            have t2 : (b.hi.num * iv2.lo.den) * a.hi.den ≤ (iv2.lo.num * b.hi.den) * a.hi.den :=
              Nat.mul_le_mul_right a.hi.den h3'
            have e1 : a.hi.num * b.hi.den * iv2.lo.den = (a.hi.num * iv2.lo.den) * b.hi.den := by rw [Nat.mul_right_comm]
            have e2 : b.hi.num * a.hi.den * iv2.lo.den = (b.hi.num * iv2.lo.den) * a.hi.den := by rw [Nat.mul_right_comm]
            have e3 : iv2.lo.num * b.hi.den * a.hi.den = (iv2.lo.num * a.hi.den) * b.hi.den := by rw [Nat.mul_right_comm]
            exact Nat.le_of_mul_le_mul_right (by omega) hden_bhi
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem?_cons_succ] at h1 h2
          exact ih hs.2 i' j' (by omega) iv1 iv2 h1 h2

theorem checkSorted_lo_le {B : List Ivl} (hs : checkSorted B = true)
    {i j : Nat} (hij : i ≤ j) {iv1 iv2 : Ivl}
    (h1 : B[i]? = some iv1) (h2 : B[j]? = some iv2) :
    qLe iv1.lo iv2.lo = true := by
  by_cases heq : i = j
  · subst heq; rw [h1] at h2; cases h2; rw [qLe_iff]; exact Nat.le_refl _
  · have hlt : i < j := by omega
    have hhi_lo := checkSorted_ordered hs i j hlt iv1 iv2 h1 h2
    have hmem1 : iv1 ∈ B := List.mem_of_getElem? h1
    have hlt1 := checkSorted_lt hs iv1 hmem1
    have hden1 : 0 < iv1.hi.den := (checkSorted_den_pos hs iv1 hmem1).2
    have a1 : iv1.lo.num * iv1.hi.den ≤ iv1.hi.num * iv1.lo.den := Nat.le_of_lt (qLt_iff.mp hlt1)
    have a2 : iv1.hi.num * iv2.lo.den ≤ iv2.lo.num * iv1.hi.den := qLe_iff.mp hhi_lo
    rw [qLe_iff]
    have t1 : (iv1.lo.num * iv1.hi.den) * iv2.lo.den ≤ (iv1.hi.num * iv1.lo.den) * iv2.lo.den :=
      Nat.mul_le_mul_right iv2.lo.den a1
    have t2 : (iv1.hi.num * iv2.lo.den) * iv1.lo.den ≤ (iv2.lo.num * iv1.hi.den) * iv1.lo.den :=
      Nat.mul_le_mul_right iv1.lo.den a2
    have e1 : iv1.lo.num * iv1.hi.den * iv2.lo.den = (iv1.lo.num * iv2.lo.den) * iv1.hi.den := by rw [Nat.mul_right_comm]
    have e2 : iv1.hi.num * iv1.lo.den * iv2.lo.den = (iv1.hi.num * iv2.lo.den) * iv1.lo.den := by rw [Nat.mul_right_comm]
    have e3 : iv2.lo.num * iv1.hi.den * iv1.lo.den = (iv2.lo.num * iv1.lo.den) * iv1.hi.den := by rw [Nat.mul_right_comm]
    exact Nat.le_of_mul_le_mul_right (by omega) hden1

theorem checkSorted_hi_le {B : List Ivl} (hs : checkSorted B = true)
    {i j : Nat} (hij : i ≤ j) {iv1 iv2 : Ivl}
    (h1 : B[i]? = some iv1) (h2 : B[j]? = some iv2) :
    qLe iv1.hi iv2.hi = true := by
  by_cases heq : i = j
  · subst heq; rw [h1] at h2; cases h2; rw [qLe_iff]; exact Nat.le_refl _
  · have hlt : i < j := by omega
    have hhi_lo := checkSorted_ordered hs i j hlt iv1 iv2 h1 h2
    have hmem2 : iv2 ∈ B := List.mem_of_getElem? h2
    have hlt2 := checkSorted_lt hs iv2 hmem2
    have hden2 : 0 < iv2.lo.den := (checkSorted_den_pos hs iv2 hmem2).1
    have a1 : iv1.hi.num * iv2.lo.den ≤ iv2.lo.num * iv1.hi.den := qLe_iff.mp hhi_lo
    have a2 : iv2.lo.num * iv2.hi.den ≤ iv2.hi.num * iv2.lo.den := Nat.le_of_lt (qLt_iff.mp hlt2)
    rw [qLe_iff]
    have t1 : (iv1.hi.num * iv2.lo.den) * iv2.hi.den ≤ (iv2.lo.num * iv1.hi.den) * iv2.hi.den :=
      Nat.mul_le_mul_right iv2.hi.den a1
    have t2 : (iv2.lo.num * iv2.hi.den) * iv1.hi.den ≤ (iv2.hi.num * iv2.lo.den) * iv1.hi.den :=
      Nat.mul_le_mul_right iv1.hi.den a2
    have e1 : iv1.hi.num * iv2.lo.den * iv2.hi.den = (iv1.hi.num * iv2.hi.den) * iv2.lo.den := by rw [Nat.mul_right_comm]
    have e2 : iv2.lo.num * iv1.hi.den * iv2.hi.den = (iv2.lo.num * iv2.hi.den) * iv1.hi.den := by rw [Nat.mul_right_comm]
    have e3 : iv2.hi.num * iv2.lo.den * iv1.hi.den = (iv2.hi.num * iv1.hi.den) * iv2.lo.den := by rw [Nat.mul_right_comm]
    exact Nat.le_of_mul_le_mul_right (by omega) hden2

theorem intersectMergeAux_mem {fuel : Nat} {A B : List Ivl} {x u : Nat}
    (hfuel : A.length + B.length < fuel)
    (hAs : checkSorted A = true) (hBs : checkSorted B = true)
    (hA : InIvlList A x u) (hB : InIvlList B x u) :
    InIvlList (intersectMergeAux fuel A B) x u := by
  induction fuel generalizing A B with
  | zero => omega
  | succ fuel ih =>
    cases A with
    | nil => obtain ⟨_, hm, _⟩ := hA; simp at hm
    | cons a as =>
      cases B with
      | nil => obtain ⟨_, hm, _⟩ := hB; simp at hm
      | cons b bs =>
        have hAs_tail : checkSorted as = true := by
          cases as with
          | nil => rfl
          | cons c cs => simp [checkSorted] at hAs; exact hAs.2
        have hBs_tail : checkSorted bs = true := by
          cases bs with
          | nil => rfl
          | cons c cs => simp [checkSorted] at hBs; exact hBs.2
        have hda : 0 < a.lo.den ∧ 0 < a.hi.den := checkSorted_den_pos hAs a (by simp)
        have hdb : 0 < b.lo.den ∧ 0 < b.hi.den := checkSorted_den_pos hBs b (by simp)
        obtain ⟨iva, hiva_mem, hiva_in⟩ := hA
        obtain ⟨ivb, hivb_mem, hivb_in⟩ := hB
        simp only [List.mem_cons] at hiva_mem hivb_mem
        rcases hiva_mem with hiva_eq | hiva_as
        · subst hiva_eq
          rcases hivb_mem with hivb_eq | hivb_bs
          · subst hivb_eq
            let lo := qMax iva.lo ivb.lo
            let hi := qMin iva.hi ivb.hi
            have hlo : lo.num * u < x * lo.den := by
              dsimp only [lo, qMax]; split
              · exact hivb_in.1
              · exact hiva_in.1
            have hhi : x * hi.den < hi.num * u := by
              dsimp only [hi, qMin]; split
              · exact hiva_in.2
              · exact hivb_in.2
            have hhi_den_pos : 0 < hi.den := by
              dsimp only [hi, qMin]; split
              · exact hda.2
              · exact hdb.2
            have hlo_den_pos : 0 < lo.den := by
              dsimp only [lo, qMax]; split
              · exact hdb.1
              · exact hda.1
            have hlo_lt_hi : qLt lo hi = true := by
              rw [qLt_iff]
              have hu_pos : 0 < u :=
                Classical.byContradiction fun h0 => by
                  have hu0 : u = 0 := by omega
                  rw [hu0, Nat.mul_zero] at hhi
                  omega
              have h1 : (lo.num * u) * hi.den < (x * lo.den) * hi.den :=
                Nat.mul_lt_mul_of_pos_right hlo hhi_den_pos
              have h2 : (x * hi.den) * lo.den < (hi.num * u) * lo.den :=
                Nat.mul_lt_mul_of_pos_right hhi hlo_den_pos
              have e1 : lo.num * u * hi.den = (lo.num * hi.den) * u := by rw [Nat.mul_right_comm]
              have e2 : x * lo.den * hi.den = (x * hi.den) * lo.den := by rw [Nat.mul_right_comm]
              have e3 : hi.num * u * lo.den = (hi.num * lo.den) * u := by rw [Nat.mul_right_comm]
              have hfin : (lo.num * hi.den) * u < (hi.num * lo.den) * u := by omega
              exact Nat.lt_of_mul_lt_mul_right hfin
            refine ⟨⟨lo, hi⟩, ?_, hlo, hhi⟩
            unfold intersectMergeAux
            dsimp only
            change Ivl.mk lo hi ∈ if qLt lo hi = true then Ivl.mk lo hi :: _ else _
            rw [hlo_lt_hi]; simp
          · have hble : qLe b.hi ivb.lo = true := by
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hivb_bs
              exact checkSorted_ordered hBs 0 (idx + 1) (by omega) b ivb (by simp)
                (by simp [List.getElem?_eq_getElem hidx_lt, hidx_eq])
            have hb_lt_x : b.hi.num * u < x * b.hi.den :=
              qLe_trans_lt_left hdb.2 hble hivb_in.1
            have hnotlt : qLt iva.hi b.hi = false := by
              cases h : qLt iva.hi b.hi
              · rfl
              · exfalso
                have hle_ab : qLe iva.hi b.hi = true := by rw [qLe_iff]; exact Nat.le_of_lt (qLt_iff.mp h)
                have hxa := qLe_trans_lt_right hdb.2 hle_ab hiva_in.2
                omega
            have hrec := ih (A := iva :: as) (B := bs) (by simp at hfuel ⊢; omega) hAs hBs_tail
              ⟨iva, List.mem_cons_self, hiva_in⟩ ⟨ivb, hivb_bs, hivb_in⟩
            obtain ⟨iv, hiv_mem, hiv_in⟩ := hrec
            refine ⟨iv, ?_, hiv_in⟩
            simp only [intersectMergeAux, hnotlt, Bool.false_eq_true, ↓reduceIte]
            split
            · exact List.mem_cons_of_mem _ hiv_mem
            · exact hiv_mem
        · have hale : qLe a.hi iva.lo = true := by
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hiva_as
            exact checkSorted_ordered hAs 0 (idx + 1) (by omega) a iva (by simp)
              (by simp [List.getElem?_eq_getElem hidx_lt, hidx_eq])
          have ha_lt_x : a.hi.num * u < x * a.hi.den :=
            qLe_trans_lt_left hda.2 hale hiva_in.1
          rcases hivb_mem with hivb_eq | hivb_bs
          · subst hivb_eq
            have hlt_ab : qLt a.hi ivb.hi = true := by
              rw [qLt_iff]
              have hu_pos : 0 < u :=
                Classical.byContradiction fun h0 => by
                  have hu0 : u = 0 := by omega
                  have := hivb_in.2
                  rw [hu0, Nat.mul_zero] at this
                  omega
              have h1 : (a.hi.num * u) * ivb.hi.den < (x * a.hi.den) * ivb.hi.den :=
                Nat.mul_lt_mul_of_pos_right ha_lt_x hdb.2
              have h2 : (x * ivb.hi.den) * a.hi.den < (ivb.hi.num * u) * a.hi.den :=
                Nat.mul_lt_mul_of_pos_right hivb_in.2 hda.2
              have e1 : a.hi.num * u * ivb.hi.den = (a.hi.num * ivb.hi.den) * u := by rw [Nat.mul_right_comm]
              have e2 : x * a.hi.den * ivb.hi.den = (x * ivb.hi.den) * a.hi.den := by rw [Nat.mul_right_comm]
              have e3 : ivb.hi.num * u * a.hi.den = (ivb.hi.num * a.hi.den) * u := by rw [Nat.mul_right_comm]
              have hfin : (a.hi.num * ivb.hi.den) * u < (ivb.hi.num * a.hi.den) * u := by omega
              exact Nat.lt_of_mul_lt_mul_right hfin
            have hrec := ih (A := as) (B := ivb :: bs) (by simp at hfuel ⊢; omega) hAs_tail hBs
              ⟨iva, hiva_as, hiva_in⟩ ⟨ivb, List.mem_cons_self, hivb_in⟩
            obtain ⟨iv, hiv_mem, hiv_in⟩ := hrec
            refine ⟨iv, ?_, hiv_in⟩
            simp only [intersectMergeAux, hlt_ab, ↓reduceIte]
            split
            · exact List.mem_cons_of_mem _ hiv_mem
            · exact hiv_mem
          · by_cases hlt_ab : qLt a.hi b.hi = true
            · have hrec := ih (A := as) (B := b :: bs) (by simp at hfuel ⊢; omega) hAs_tail hBs
                ⟨iva, hiva_as, hiva_in⟩ ⟨ivb, List.mem_cons_of_mem _ hivb_bs, hivb_in⟩
              obtain ⟨iv, hiv_mem, hiv_in⟩ := hrec
              refine ⟨iv, ?_, hiv_in⟩
              simp only [intersectMergeAux, hlt_ab, ↓reduceIte]
              split
              · exact List.mem_cons_of_mem _ hiv_mem
              · exact hiv_mem
            · have hfalse : qLt a.hi b.hi = false := by
                cases h : qLt a.hi b.hi
                · rfl
                · exact absurd h hlt_ab
              have hrec := ih (A := a :: as) (B := bs) (by simp at hfuel ⊢; omega) hAs hBs_tail
                ⟨iva, List.mem_cons_of_mem _ hiva_as, hiva_in⟩ ⟨ivb, hivb_bs, hivb_in⟩
              obtain ⟨iv, hiv_mem, hiv_in⟩ := hrec
              refine ⟨iv, ?_, hiv_in⟩
              simp only [intersectMergeAux, hfalse, Bool.false_eq_true, ↓reduceIte]
              split
              · exact List.mem_cons_of_mem _ hiv_mem
              · exact hiv_mem

theorem pow2_pos (n : Nat) : 1 ≤ pow2 n := by
  induction n with
  | zero => simp [pow2]
  | succ n ih => simp [pow2]; omega

theorem pow2_ge_two {n : Nat} (hn : 1 ≤ n) : 2 ≤ pow2 n := by
  cases n with
  | zero => omega
  | succ n' =>
    have := pow2_pos n'
    simp [pow2]; omega

theorem orbit_mul_pow2 {u : Nat} {gens : List Nat} (h2 : 2 ∈ gens) (n : Nat)
    {h : Nat} (hh : InGenSubgroup u gens h) :
    ∃ h', InGenSubgroup u gens h' ∧ ∀ x, (h' * x) % u = (pow2 n * (h * x)) % u := by
  induction n with
  | zero =>
    refine ⟨h, hh, fun x => ?_⟩
    simp [pow2]
  | succ n ih =>
    obtain ⟨h', hh', heq⟩ := ih
    refine ⟨(2 * h') % u, InGenSubgroup.mul 2 h' h2 hh', fun x => ?_⟩
    have hstep : ((2 * h') % u * x) % u = (2 * ((h' * x) % u)) % u := by
      rw [Nat.mul_mod ((2 * h') % u) x, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
      rw [Nat.mul_mod 2 ((h' * x) % u), Nat.mod_mod, ← Nat.mul_mod]
    rw [hstep, heq x, Nat.mul_mod 2 ((pow2 n * (h * x)) % u), Nat.mod_mod, ← Nat.mul_mod]
    simp [pow2, Nat.mul_assoc]

theorem coprime_ne_fraction {y u r d : Nat}
    (hyu : Nat.Coprime y u) (hrd : Nat.Coprime r d) (hne : u ≠ d) :
    y * d ≠ r * u := by
  intro heq
  have hu_dvd : u ∣ d := by
    have h1 : u ∣ y * d := ⟨r, by rw [heq, Nat.mul_comm]⟩
    exact coprime_dvd_of_dvd_mul hyu.symm h1
  have hd_dvd : d ∣ u := by
    have h1 : d ∣ r * u := ⟨y, by rw [← heq, Nat.mul_comm]⟩
    exact coprime_dvd_of_dvd_mul hrd.symm h1
  exact hne (Nat.dvd_antisymm hu_dvd hd_dvd)

theorem preimageUnion_mem {B : List Ivl} {g x u : Nat}
    (hg : 2 ≤ g) (hx : x < u)
    (hs : checkSorted B = true)
    (hmem : InIvlList B ((g * x) % u) u) :
    InIvlList (preimageUnion B g) x u := by
  obtain ⟨iv, hiv_mem, hiv_in⟩ := hmem
  have hden := checkSorted_den_pos hs iv hiv_mem
  let k := (g * x) / u
  have hk_lt : k < g := by
    have hu_pos : 0 < u := by omega
    have hgx_lt : g * x < g * u := Nat.mul_lt_mul_of_pos_left hx (by omega)
    exact (Nat.div_lt_iff_lt_mul hu_pos).mpr hgx_lt
  have hdiv : u * k + (g * x) % u = g * x := Nat.div_add_mod (g * x) u
  have hlo : (qShiftDiv k iv.lo g).num * u < x * (qShiftDiv k iv.lo g).den := by
    have hd_pos : 0 < iv.lo.den * g := Nat.mul_pos hden.1 (by omega)
    have hcr := qMk_eq_cross (k * iv.lo.den + iv.lo.num) (iv.lo.den * g) hd_pos
    have hqpos := qMk_pos (n := k * iv.lo.den + iv.lo.num) hd_pos
    -- From iv.lo.num * u < ((g*x)%u) * iv.lo.den, add k * u * iv.lo.den to both sides
    have hstep : (k * iv.lo.den + iv.lo.num) * u < x * (iv.lo.den * g) := by
      have e1 : (k * iv.lo.den + iv.lo.num) * u = (u * k) * iv.lo.den + iv.lo.num * u := by
        rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_comm k u]
      have e2 : x * (iv.lo.den * g) = (g * x) * iv.lo.den := by
        rw [Nat.mul_comm g x, Nat.mul_assoc, Nat.mul_comm iv.lo.den g, ← Nat.mul_assoc]
      have e3 : (g * x) * iv.lo.den = (u * k) * iv.lo.den + ((g * x) % u) * iv.lo.den := by
        rw [← Nat.add_mul, hdiv]
      have := hiv_in.1
      omega
    have h1 : ((qShiftDiv k iv.lo g).num * u) * (iv.lo.den * g) <
              (x * (qShiftDiv k iv.lo g).den) * (iv.lo.den * g) := by
      have e1 : (qShiftDiv k iv.lo g).num * u * (iv.lo.den * g) =
                ((qShiftDiv k iv.lo g).num * (iv.lo.den * g)) * u := by rw [Nat.mul_right_comm]
      have e2 : x * (qShiftDiv k iv.lo g).den * (iv.lo.den * g) =
                (x * (iv.lo.den * g)) * (qShiftDiv k iv.lo g).den := by rw [Nat.mul_right_comm]
      rw [e1, e2]
      dsimp only [qShiftDiv] at hcr ⊢
      rw [hcr, Nat.mul_right_comm]
      exact Nat.mul_lt_mul_of_pos_right hstep hqpos
    exact Nat.lt_of_mul_lt_mul_right h1
  have hhi : x * (qShiftDiv k iv.hi g).den < (qShiftDiv k iv.hi g).num * u := by
    have hd_pos : 0 < iv.hi.den * g := Nat.mul_pos hden.2 (by omega)
    have hcr := qMk_eq_cross (k * iv.hi.den + iv.hi.num) (iv.hi.den * g) hd_pos
    have hqpos := qMk_pos (n := k * iv.hi.den + iv.hi.num) hd_pos
    have hstep : x * (iv.hi.den * g) < (k * iv.hi.den + iv.hi.num) * u := by
      have e1 : (k * iv.hi.den + iv.hi.num) * u = (u * k) * iv.hi.den + iv.hi.num * u := by
        rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_comm k u]
      have e2 : x * (iv.hi.den * g) = (g * x) * iv.hi.den := by
        rw [Nat.mul_comm g x, Nat.mul_assoc, Nat.mul_comm iv.hi.den g, ← Nat.mul_assoc]
      have e3 : (g * x) * iv.hi.den = (u * k) * iv.hi.den + ((g * x) % u) * iv.hi.den := by
        rw [← Nat.add_mul, hdiv]
      have := hiv_in.2
      omega
    have h1 : (x * (qShiftDiv k iv.hi g).den) * (iv.hi.den * g) <
              ((qShiftDiv k iv.hi g).num * u) * (iv.hi.den * g) := by
      have e1 : (qShiftDiv k iv.hi g).num * u * (iv.hi.den * g) =
                ((qShiftDiv k iv.hi g).num * (iv.hi.den * g)) * u := by rw [Nat.mul_right_comm]
      have e2 : x * (qShiftDiv k iv.hi g).den * (iv.hi.den * g) =
                (x * (iv.hi.den * g)) * (qShiftDiv k iv.hi g).den := by rw [Nat.mul_right_comm]
      rw [e1, e2]
      dsimp only [qShiftDiv] at hcr ⊢
      rw [hcr, Nat.mul_right_comm (k * iv.hi.den + iv.hi.num)]
      exact Nat.mul_lt_mul_of_pos_right hstep hqpos
    exact Nat.lt_of_mul_lt_mul_right h1
  refine ⟨⟨qShiftDiv k iv.lo g, qShiftDiv k iv.hi g⟩, ?_, hlo, hhi⟩
  unfold preimageUnion
  rw [List.mem_flatMap]
  exact ⟨k, List.mem_range.mpr hk_lt, List.mem_map.mpr ⟨iv, hiv_mem, rfl⟩⟩

theorem applyOp_sound {u x₀ : Nat} {gens excList : List Nat} {B B' : List Ivl} {op : RepellerOp}
    (hu : 3 ≤ u) (hx₀ : IsUnit u x₀)
    (hgens_cop : ∀ a ∈ gens, Nat.Coprime a u)
    (hexc : ∀ d ∈ excList, u ≠ d)
    (hBs : checkSorted B = true)
    (horb : ∀ h, InGenSubgroup u gens h → InIvlList B ((h * x₀) % u) u)
    (hop : applyOp gens excList B op = some B') :
    checkSorted B' = true ∧ ∀ h, InGenSubgroup u gens h → InIvlList B' ((h * x₀) % u) u := by
  cases op with
  | pre g =>
    dsimp only [applyOp] at hop
    split at hop
    · rename_i hg_cond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg_cond
      split at hop
      · rename_i hpre_sorted
        split at hop
        · rename_i hB'_sorted
          cases hop
          refine ⟨hB'_sorted, fun h hh => ?_⟩
          have h1 := horb h hh
          have h2 := horb ((g * h) % u) (InGenSubgroup.mul g h hg_cond.1 hh)
          have hmul : ((g * h) % u * x₀) % u = (g * ((h * x₀) % u)) % u := by
            rw [Nat.mul_mod ((g * h) % u) x₀, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
            rw [Nat.mul_mod g ((h * x₀) % u), Nat.mod_mod, ← Nat.mul_mod]
          rw [hmul] at h2
          have hpre_mem := preimageUnion_mem hg_cond.2 (Nat.mod_lt _ (by omega)) hBs h2
          exact intersectMergeAux_mem (by omega) hBs hpre_sorted h1 hpre_mem
        · cases hop
      · cases hop
    · cases hop
  | zero k =>
    dsimp only [applyOp] at hop
    split at hop
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases hlast : B.getLast? with
      | none => rw [hlast] at hop; cases hop
      | some lastIv =>
        cases hstart : B[B.length - k]? with
        | none => rw [hlast, hstart] at hop; cases hop
        | some startIv =>
          rw [hlast, hstart] at hop
          dsimp only at hop
          split at hop
          · rename_i hvals
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvals
            cases hokPrev : (if B.length - k = 0 then true
                else match B[B.length - k - 1]? with
                  | some prevIv => qLe prevIv.hi ⟨2 * startIv.lo.num - startIv.lo.den, startIv.lo.den⟩
                  | none => false) with
            | false => rw [hokPrev] at hop; cases hop
            | true =>
              cases hB's : checkSorted (B.take (B.length - k)) with
              | false => rw [hokPrev, hB's] at hop; cases hop
              | true =>
                rw [hokPrev, hB's] at hop; cases hop
                refine ⟨hB's, fun h hh => ?_⟩
                have hnot_tail : ∀ y, (∃ h1, InGenSubgroup u gens h1 ∧ (h1 * x₀) % u = y) →
                    ¬ (startIv.lo.num * u < y * startIv.lo.den) := by
                  intro y
                  induction y using Nat.strongRecOn with
                  | ind y ih =>
                    rintro ⟨h1, hh1, rfl⟩ hlt_start
                    have hy_lt : (h1 * x₀) % u < u := Nat.mod_lt _ (by omega)
                    have h2y_gt : u < 2 * ((h1 * x₀) % u) := by
                      have hden_pos : 0 < startIv.lo.den :=
                        (checkSorted_den_pos hBs startIv (List.mem_of_getElem? hstart)).1
                      have t1 : startIv.lo.den * u ≤ 2 * startIv.lo.num * u :=
                        Nat.mul_le_mul_right u hvals.1.2
                      have t2 : 2 * (startIv.lo.num * u) < 2 * (((h1 * x₀) % u) * startIv.lo.den) :=
                        Nat.mul_lt_mul_of_pos_left hlt_start (by omega)
                      have e1 : 2 * startIv.lo.num * u = 2 * (startIv.lo.num * u) := by rw [Nat.mul_assoc]
                      have e2 : 2 * (((h1 * x₀) % u) * startIv.lo.den) = (2 * ((h1 * x₀) % u)) * startIv.lo.den := by
                        rw [Nat.mul_assoc]
                      have e3 : startIv.lo.den * u = u * startIv.lo.den := Nat.mul_comm _ _
                      have hfin : u * startIv.lo.den < (2 * ((h1 * x₀) % u)) * startIv.lo.den := by omega
                      exact Nat.lt_of_mul_lt_mul_right hfin
                    let y2 := ((2 * h1) % u * x₀) % u
                    have hy2_eq : y2 = 2 * ((h1 * x₀) % u) - u := by
                      dsimp only [y2]
                      have hm : ((2 * h1) % u * x₀) % u = (2 * ((h1 * x₀) % u)) % u := by
                        rw [Nat.mul_mod ((2 * h1) % u) x₀, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
                        rw [Nat.mul_mod 2 ((h1 * x₀) % u), Nat.mod_mod, ← Nat.mul_mod]
                      rw [hm]
                      have hsub : 2 * ((h1 * x₀) % u) = (2 * ((h1 * x₀) % u) - u) + u := by omega
                      have hlt2 : 2 * ((h1 * x₀) % u) - u < u := by omega
                      have hmod : ((2 * ((h1 * x₀) % u) - u) + u) % u = 2 * ((h1 * x₀) % u) - u := by
                        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
                      rw [← hsub] at hmod; exact hmod
                    have hy2_lt : y2 < (h1 * x₀) % u := by omega
                    by_cases hstill : startIv.lo.num * u < y2 * startIv.lo.den
                    · exact ih y2 hy2_lt ⟨(2 * h1) % u, InGenSubgroup.mul 2 h1 hcond.1.1 hh1, rfl⟩ hstill
                    · -- y2 is in the forbidden gap: annL < y2 <= startIv.lo!
                      have hy2_in_B := horb ((2 * h1) % u) (InGenSubgroup.mul 2 h1 hcond.1.1 hh1)
                      obtain ⟨iv, hiv_mem, hiv_in⟩ := hy2_in_B
                      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hiv_mem
                      have hget : B[idx]? = some iv := by rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
                      by_cases hge : B.length - k ≤ idx
                      · have hle_lo := checkSorted_lo_le hBs hge hstart hget
                        have hden_s : 0 < startIv.lo.den :=
                          (checkSorted_den_pos hBs startIv (List.mem_of_getElem? hstart)).1
                        have := qLe_trans_lt_left hden_s hle_lo hiv_in.1
                        exact hstill this
                      · have hlt_nk : idx < B.length - k := by omega
                        have hnk_ne0 : B.length - k ≠ 0 := by omega
                        simp only [hnk_ne0, ↓reduceIte] at hokPrev
                        cases hprev : B[B.length - k - 1]? with
                        | none => rw [hprev] at hokPrev; cases hokPrev
                        | some prevIv =>
                          rw [hprev] at hokPrev
                          dsimp only at hokPrev
                          have hle_hi := checkSorted_hi_le hBs (by omega : idx ≤ B.length - k - 1) hget hprev
                          have hden_s : 0 < startIv.lo.den :=
                            (checkSorted_den_pos hBs startIv (List.mem_of_getElem? hstart)).1
                          have hden_p : 0 < prevIv.hi.den :=
                            (checkSorted_den_pos hBs prevIv (List.mem_of_getElem? hprev)).2
                          have h1_lt := qLe_trans_lt_right hden_p hle_hi hiv_in.2
                          have h2_lt := qLe_trans_lt_right (b := ⟨2 * startIv.lo.num - startIv.lo.den, startIv.lo.den⟩) hden_s hokPrev h1_lt
                          -- h2 : y2 * startIv.lo.den < (2 * startIv.lo.num - startIv.lo.den) * u
                          -- Contradicts hlt_start and hy2_eq!
                          have hmul_sub : (2 * startIv.lo.num - startIv.lo.den) * u =
                              2 * (startIv.lo.num * u) - u * startIv.lo.den := by
                            rw [Nat.sub_mul, Nat.mul_assoc, Nat.mul_comm u startIv.lo.den]
                          have hy2_mul : y2 * startIv.lo.den =
                              2 * (((h1 * x₀) % u) * startIv.lo.den) - u * startIv.lo.den := by
                            rw [hy2_eq, Nat.sub_mul, Nat.mul_assoc]
                          have t_le : u * startIv.lo.den ≤ 2 * (startIv.lo.num * u) := by
                            have := Nat.mul_le_mul_right u hvals.1.2
                            rw [Nat.mul_comm u startIv.lo.den, ← Nat.mul_assoc]
                            exact this
                          dsimp only at h2_lt
                          dsimp only [y2] at hy2_mul
                          rw [hmul_sub] at h2_lt
                          omega
                have hin := horb h hh
                obtain ⟨iv, hiv_mem, hiv_in⟩ := hin
                obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hiv_mem
                have hget : B[idx]? = some iv := by rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
                by_cases hlt_nk : idx < B.length - k
                · refine ⟨iv, ?_, hiv_in⟩
                  have : (B.take (B.length - k))[idx]? = some iv := by
                    rw [List.getElem?_take_of_lt hlt_nk]; exact hget
                  exact List.mem_of_getElem? this
                · exfalso
                  have hle_lo := checkSorted_lo_le hBs (by omega : B.length - k ≤ idx) hstart hget
                  have hden_s : 0 < startIv.lo.den :=
                    (checkSorted_den_pos hBs startIv (List.mem_of_getElem? hstart)).1
                  have hlt_s := qLe_trans_lt_left hden_s hle_lo hiv_in.1
                  exact hnot_tail ((h * x₀) % u) ⟨h, hh, rfl⟩ hlt_s
          · cases hop
    · cases hop
  | rat r d ord2 i1 i2 =>
    dsimp only [applyOp] at hop
    split at hop
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      cases hiv1 : B[i1]? with
      | none => rw [hiv1] at hop; cases hop
      | some iv1 =>
        cases hiv2 : B[i2]? with
        | none => rw [hiv1, hiv2] at hop; cases hop
        | some iv2 =>
          rw [hiv1, hiv2] at hop
          dsimp only at hop
          split at hop
          · rename_i hvals
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvals
            cases hokL : (if i1 == 0 then true
                else match B[i1 - 1]? with
                  | some prevIv => qLe prevIv.hi ⟨r * iv1.lo.den - pow2 ord2 * (r * iv1.lo.den - iv1.lo.num * d), d * iv1.lo.den⟩
                  | none => false) with
            | false => rw [hokL] at hop; cases hop
            | true =>
              cases hokR : (if i2 + 1 == B.length then true
                  else match B[i2 + 1]? with
                    | some nextIv => qLe ⟨r * iv2.hi.den + pow2 ord2 * (iv2.hi.num * d - r * iv2.hi.den), d * iv2.hi.den⟩ nextIv.lo
                    | none => false) with
              | false => rw [hokL, hokR] at hop; cases hop
              | true =>
                cases hB's : checkSorted (B.take i1 ++ B.drop (i2 + 1)) with
                | false => rw [hokL, hokR, hB's] at hop; cases hop
                | true =>
                  rw [hokL, hokR, hB's] at hop; cases hop
                  refine ⟨hB's, fun h hh => ?_⟩
                  have h2_mem : 2 ∈ gens := hcond.1.1.1.1.1.1.1.1.1.1
                  have hd_ge3 : 3 ≤ d := hcond.1.1.1.1.1.1.1.1.1.2
                  have hr_ge1 : 1 ≤ r := hcond.1.1.1.1.1.1.1.2
                  have hr_lt : r < d := hcond.1.1.1.1.1.1.2
                  have hgcd_rd : Nat.Coprime r d := hcond.1.1.1.1.1.2
                  have hord_ge1 : 1 ≤ ord2 := hcond.1.1.1.1.2
                  have hpow_mod : pow2 ord2 % d = 1 := hcond.1.1.1.2
                  have hd_exc : d ∈ excList := hcond.1.1.2
                  have hi1_le : i1 ≤ i2 := hcond.1.2
                  have hi2_lt : i2 < B.length := hcond.2
                  have hu_ne_d : u ≠ d := hexc d hd_exc
                  have hM_ge2 : 2 ≤ pow2 ord2 := pow2_ge_two hord_ge1
                  let M := pow2 ord2
                  have hK_eq : ((M - 1) / d * r) * d + r = M * r := by
                    have hd_dvd : d ∣ M - 1 := by
                      have hdiv := Nat.div_add_mod M d
                      have hMmod : M % d = 1 := hpow_mod
                      exact ⟨M / d, by omega⟩
                    have hm1 : (M - 1) / d * d = M - 1 := Nat.div_mul_cancel hd_dvd
                    have : ((M - 1) / d * r) * d = ((M - 1) / d * d) * r := by rw [Nat.mul_right_comm]
                    rw [this, hm1, Nat.sub_mul, Nat.one_mul]
                    have : r ≤ M * r := Nat.le_mul_of_pos_left r (by omega)
                    omega
                  let K := (M - 1) / d * r
                  have hden1 : 0 < iv1.lo.den := (checkSorted_den_pos hBs iv1 (List.mem_of_getElem? hiv1)).1
                  have hden2 : 0 < iv2.hi.den := (checkSorted_den_pos hBs iv2 (List.mem_of_getElem? hiv2)).2
                  -- Helper: cannot be on right side r*u < y*d and y*iv2.hi.den < iv2.hi.num*u
                  have hno_right : ∀ gap : Nat, ∀ h1, InGenSubgroup u gens h1 →
                      let y := (h1 * x₀) % u
                      r * u < y * d → y * iv2.hi.den < iv2.hi.num * u →
                      (iv2.hi.num * d - r * iv2.hi.den) * u - (y * d - r * u) * iv2.hi.den = gap →
                      False := by
                    intro gap
                    induction gap using Nat.strongRecOn with
                    | ind gap ih =>
                      intro h1 hh1 y hgt hlt hgap
                      let e := y * d - r * u
                      have he_pos : 1 ≤ e := by omega
                      have he_lt : e * iv2.hi.den < (iv2.hi.num * d - r * iv2.hi.den) * u := by
                        have h1' : e * iv2.hi.den = y * iv2.hi.den * d - r * iv2.hi.den * u := by
                          dsimp only [e]; rw [Nat.sub_mul, Nat.mul_right_comm y d, Nat.mul_right_comm r u]
                        have h2' : (iv2.hi.num * d - r * iv2.hi.den) * u = iv2.hi.num * u * d - r * iv2.hi.den * u := by
                          rw [Nat.sub_mul, Nat.mul_right_comm iv2.hi.num d]
                        have h3' : y * iv2.hi.den * d < iv2.hi.num * u * d :=
                          Nat.mul_lt_mul_of_pos_right hlt (by omega)
                        have h4' : r * iv2.hi.den * u < y * iv2.hi.den * d := by
                          have := Nat.mul_lt_mul_of_pos_right hgt hden2
                          rw [Nat.mul_right_comm r u, Nat.mul_right_comm y d] at this; exact this
                        omega
                      obtain ⟨h2, hh2, hh2_eq⟩ := orbit_mul_pow2 h2_mem ord2 hh1
                      let y' := (h2 * x₀) % u
                      have hy'_eq_mod : y' = (M * y) % u := by
                        dsimp only [y', M, y]
                        rw [hh2_eq x₀, Nat.mul_mod (pow2 ord2) ((h1 * x₀) % u), Nat.mod_mod, ← Nat.mul_mod]
                      -- Compute (M * y) % u directly via M * y * d = (K * u) * d + (r * u + M * e)
                      have hMyd : M * y * d = K * u * d + (r * u + M * e) := by
                        have hyd : y * d = r * u + e := by omega
                        have e1 : M * y * d = M * (y * d) := Nat.mul_assoc M y d
                        rw [e1, hyd, Nat.mul_add, ← Nat.mul_assoc, ← hK_eq, Nat.add_mul, Nat.mul_right_comm K d u, Nat.add_assoc]
                      have hruMe_lt : r * u + M * e < d * u := by
                        have t1 : M * e * iv2.hi.den < M * ((iv2.hi.num * d - r * iv2.hi.den) * u) := by
                          rw [Nat.mul_assoc]
                          exact Nat.mul_lt_mul_of_pos_left he_lt (by omega)
                        have t2 : (r * u + M * e) * iv2.hi.den < (d * u) * iv2.hi.den := by
                          rw [Nat.add_mul, Nat.mul_right_comm r u, Nat.mul_right_comm d u]
                          have t3 := Nat.mul_le_mul_right u hvals.2
                          rw [Nat.add_mul, Nat.mul_assoc M] at t3
                          omega
                        exact Nat.lt_of_mul_lt_mul_right t2
                      have hMy_ge : K * u < M * y := by
                        have hr_pos : 1 ≤ r * u := Nat.mul_pos hr_ge1 (by omega)
                        have : (K * u) * d < (M * y) * d := by omega
                        exact Nat.lt_of_mul_lt_mul_right this
                      have hMy_lt : M * y - K * u < u := by
                        have : (M * y - K * u) * d = r * u + M * e := by
                          rw [Nat.sub_mul]; omega
                        have : (M * y - K * u) * d < u * d := by rw [Nat.mul_comm u d]; omega
                        exact Nat.lt_of_mul_lt_mul_right this
                      have hy'_val : y' = M * y - K * u := by
                        rw [hy'_eq_mod]
                        have hsum : M * y = (M * y - K * u) + K * u := by omega
                        have hmod : ((M * y - K * u) + K * u) % u = M * y - K * u := by
                          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hMy_lt]
                        rw [← hsum] at hmod; exact hmod
                      have hy'd : y' * d = r * u + M * e := by
                        rw [hy'_val, Nat.sub_mul]; omega
                      by_cases hstill : y' * iv2.hi.den < iv2.hi.num * u
                      · have hgap' : (iv2.hi.num * d - r * iv2.hi.den) * u - (y' * d - r * u) * iv2.hi.den < gap := by
                          have hsub_eq : y' * d - r * u = M * e := by omega
                          have hMe_gt : e < M * e := by
                            have : 2 * e ≤ M * e := Nat.mul_le_mul_right e hM_ge2; omega
                          have hmul_gt : e * iv2.hi.den < (M * e) * iv2.hi.den :=
                            Nat.mul_lt_mul_of_pos_right hMe_gt hden2
                          have he_eq : y * d - r * u = e := rfl
                          rw [hsub_eq]; rw [he_eq] at hgap; omega
                        have hMe_pos : 0 < M * e := Nat.mul_pos (by omega) (by omega)
                        exact ih _ hgap' h2 hh2 (by change r * u < y' * d; omega) hstill rfl
                      · -- y' is in the forbidden right annulus [iv2.hi, aR)!
                        obtain ⟨iv, hiv_mem, hiv_in⟩ := horb h2 hh2
                        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hiv_mem
                        have hget : B[idx]? = some iv := by rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
                        by_cases hle2 : idx ≤ i2
                        · have hhi_le := checkSorted_hi_le hBs hle2 hget hiv2
                          have := qLe_trans_lt_right hden2 hhi_le hiv_in.2
                          exact hstill this
                        · have hne_end : (i2 + 1 == B.length) = false := by
                            cases h : (i2 + 1 == B.length)
                            · rfl
                            · exfalso; simp at h; omega
                          rw [hne_end] at hokR; simp only [Bool.false_eq_true, ↓reduceIte] at hokR
                          cases hnext : B[i2 + 1]? with
                          | none => rw [hnext] at hokR; cases hokR
                          | some nextIv =>
                            rw [hnext] at hokR
                            have hlo_le := checkSorted_lo_le hBs (by omega : i2 + 1 ≤ idx) hnext hget
                            have hden_n : 0 < nextIv.lo.den :=
                              (checkSorted_den_pos hBs nextIv (List.mem_of_getElem? hnext)).1
                            have h1' := qLe_trans_lt_left hden_n hlo_le hiv_in.1
                            have h2' := qLe_trans_lt_left (Nat.mul_pos (by omega : 0 < d) hden2) hokR h1'
                            -- h2' : (r * rDen + M * (rNum * d - r * rDen)) * u < y' * (d * rDen)
                            have h3' : y' * (d * iv2.hi.den) = (r * iv2.hi.den) * u + M * (e * iv2.hi.den) := by
                              rw [← Nat.mul_assoc, hy'd, Nat.add_mul, Nat.mul_right_comm r u, Nat.mul_assoc M e]
                            have h4' : M * (e * iv2.hi.den) < M * ((iv2.hi.num * d - r * iv2.hi.den) * u) :=
                              Nat.mul_lt_mul_of_pos_left he_lt (by omega)
                            dsimp only at h2'
                            rw [Nat.add_mul, Nat.mul_assoc M] at h2'
                            change (r * iv2.hi.den) * u + M * ((iv2.hi.num * d - r * iv2.hi.den) * u) < y' * (d * iv2.hi.den) at h2'
                            omega
                  -- Helper: cannot be on left side y*d < r*u and iv1.lo.num*u < y*iv1.lo.den
                  have hno_left : ∀ gap : Nat, ∀ h1, InGenSubgroup u gens h1 →
                      let y := (h1 * x₀) % u
                      y * d < r * u → iv1.lo.num * u < y * iv1.lo.den →
                      (r * iv1.lo.den - iv1.lo.num * d) * u - (r * u - y * d) * iv1.lo.den = gap →
                      False := by
                    intro gap
                    induction gap using Nat.strongRecOn with
                    | ind gap ih =>
                      intro h1 hh1 y hlt_r hgt_l hgap
                      let e := r * u - y * d
                      have he_pos : 1 ≤ e := by omega
                      have he_lt : e * iv1.lo.den < (r * iv1.lo.den - iv1.lo.num * d) * u := by
                        have h1' : e * iv1.lo.den = r * iv1.lo.den * u - y * iv1.lo.den * d := by
                          dsimp only [e]; rw [Nat.sub_mul, Nat.mul_right_comm r u, Nat.mul_right_comm y d]
                        have h2' : (r * iv1.lo.den - iv1.lo.num * d) * u = r * iv1.lo.den * u - iv1.lo.num * u * d := by
                          rw [Nat.sub_mul, Nat.mul_right_comm iv1.lo.num d]
                        have h3' : iv1.lo.num * u * d < y * iv1.lo.den * d :=
                          Nat.mul_lt_mul_of_pos_right hgt_l (by omega)
                        have h4' : y * iv1.lo.den * d < r * iv1.lo.den * u := by
                          have := Nat.mul_lt_mul_of_pos_right hlt_r hden1
                          rw [Nat.mul_right_comm y d, Nat.mul_right_comm r u] at this; exact this
                        omega
                      obtain ⟨h2, hh2, hh2_eq⟩ := orbit_mul_pow2 h2_mem ord2 hh1
                      let y' := (h2 * x₀) % u
                      have hy'_eq_mod : y' = (M * y) % u := by
                        dsimp only [y', M, y]
                        rw [hh2_eq x₀, Nat.mul_mod (pow2 ord2) ((h1 * x₀) % u), Nat.mod_mod, ← Nat.mul_mod]
                      have hMe_lt_ru : M * e < r * u := by
                        have t1 : M * (e * iv1.lo.den) < M * ((r * iv1.lo.den - iv1.lo.num * d) * u) :=
                          Nat.mul_lt_mul_of_pos_left he_lt (by omega)
                        have t2 := Nat.mul_le_mul_right u hvals.1.2
                        rw [Nat.mul_assoc M] at t2
                        have t3 : (M * e) * iv1.lo.den < (r * u) * iv1.lo.den := by
                          rw [Nat.mul_assoc M e, Nat.mul_right_comm r u]; omega
                        exact Nat.lt_of_mul_lt_mul_right t3
                      have hMyd : M * y * d + M * e = K * u * d + r * u := by
                        have hyd : y * d + e = r * u := by omega
                        have e1 : M * y * d + M * e = M * (y * d + e) := by rw [Nat.mul_add, Nat.mul_assoc]
                        rw [e1, hyd, ← Nat.mul_assoc, ← hK_eq, Nat.add_mul, Nat.mul_right_comm K d u]
                      have hMy_gt : K * u < M * y := by
                        have : (K * u) * d < (M * y) * d := by omega
                        exact Nat.lt_of_mul_lt_mul_right this
                      have hMy_lt : M * y - K * u < u := by
                        have : (M * y - K * u) * d = r * u - M * e := by
                          rw [Nat.sub_mul]; omega
                        have hru_lt : r * u < d * u := Nat.mul_lt_mul_of_pos_right hr_lt (by omega)
                        have : (M * y - K * u) * d < u * d := by rw [Nat.mul_comm u d]; omega
                        exact Nat.lt_of_mul_lt_mul_right this
                      have hy'_val : y' = M * y - K * u := by
                        rw [hy'_eq_mod]
                        have hsum : M * y = (M * y - K * u) + K * u := by omega
                        have hmod : ((M * y - K * u) + K * u) % u = M * y - K * u := by
                          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hMy_lt]
                        rw [← hsum] at hmod; exact hmod
                      have hy'd : y' * d = r * u - M * e := by
                        rw [hy'_val, Nat.sub_mul]; omega
                      by_cases hstill : iv1.lo.num * u < y' * iv1.lo.den
                      · have hgap' : (r * iv1.lo.den - iv1.lo.num * d) * u - (r * u - y' * d) * iv1.lo.den < gap := by
                          have hsub_eq : r * u - y' * d = M * e := by omega
                          have hMe_gt : e < M * e := by
                            have : 2 * e ≤ M * e := Nat.mul_le_mul_right e hM_ge2; omega
                          have hmul_gt : e * iv1.lo.den < (M * e) * iv1.lo.den :=
                            Nat.mul_lt_mul_of_pos_right hMe_gt hden1
                          have he_eq : r * u - y * d = e := rfl
                          rw [hsub_eq]; rw [he_eq] at hgap; omega
                        have hMe_pos : 0 < M * e := Nat.mul_pos (by omega) (by omega)
                        exact ih _ hgap' h2 hh2 (by change y' * d < r * u; omega) hstill rfl
                      · -- y' is in the forbidden left annulus (aL, iv1.lo]!
                        obtain ⟨iv, hiv_mem, hiv_in⟩ := horb h2 hh2
                        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hiv_mem
                        have hget : B[idx]? = some iv := by rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
                        by_cases hge1 : i1 ≤ idx
                        · have hlo_le := checkSorted_lo_le hBs hge1 hiv1 hget
                          have := qLe_trans_lt_left hden1 hlo_le hiv_in.1
                          exact hstill this
                        · have hi1_ne0 : (i1 == 0) = false := by
                            cases h : (i1 == 0)
                            · rfl
                            · exfalso; simp at h; omega
                          rw [hi1_ne0] at hokL; simp only [Bool.false_eq_true, ↓reduceIte] at hokL
                          cases hprev : B[i1 - 1]? with
                          | none => rw [hprev] at hokL; cases hokL
                          | some prevIv =>
                            rw [hprev] at hokL
                            have hhi_le := checkSorted_hi_le hBs (by omega : idx ≤ i1 - 1) hget hprev
                            have hden_p : 0 < prevIv.hi.den :=
                              (checkSorted_den_pos hBs prevIv (List.mem_of_getElem? hprev)).2
                            have h1' := qLe_trans_lt_right hden_p hhi_le hiv_in.2
                            have h2' := qLe_trans_lt_right (Nat.mul_pos (by omega : 0 < d) hden1) hokL h1'
                            have h3' : y' * (d * iv1.lo.den) + M * (e * iv1.lo.den) = (r * iv1.lo.den) * u := by
                              rw [← Nat.mul_assoc, hy'd, Nat.sub_mul, Nat.mul_right_comm r u, Nat.mul_assoc M e]
                              have : M * (e * iv1.lo.den) ≤ r * iv1.lo.den * u := by
                                have := Nat.mul_le_mul_right iv1.lo.den (Nat.le_of_lt hMe_lt_ru)
                                rw [Nat.mul_assoc M, Nat.mul_right_comm r u] at this; exact this
                              omega
                            have h4' : M * (e * iv1.lo.den) < M * ((r * iv1.lo.den - iv1.lo.num * d) * u) :=
                              Nat.mul_lt_mul_of_pos_left he_lt (by omega)
                            dsimp only at h2'
                            rw [Nat.sub_mul, Nat.mul_assoc M] at h2'
                            change y' * (d * iv1.lo.den) < (r * iv1.lo.den) * u - M * ((r * iv1.lo.den - iv1.lo.num * d) * u) at h2'
                            omega
                  -- Now conclude (h * x0) % u ∈ B.take i1 ++ B.drop (i2 + 1)
                  obtain ⟨iv, hiv_mem, hiv_in⟩ := horb h hh
                  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hiv_mem
                  have hget : B[idx]? = some iv := by rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
                  by_cases hlt1 : idx < i1
                  · refine ⟨iv, List.mem_append_left _ ?_, hiv_in⟩
                    have : (B.take i1)[idx]? = some iv := by
                      rw [List.getElem?_take_of_lt hlt1]; exact hget
                    exact List.mem_of_getElem? this
                  · by_cases hgt2 : i2 < idx
                    · refine ⟨iv, List.mem_append_right _ ?_, hiv_in⟩
                      have : (B.drop (i2 + 1))[idx - (i2 + 1)]? = some iv := by
                        rw [List.getElem?_drop]
                        have heq_idx : i2 + 1 + (idx - (i2 + 1)) = idx := by omega
                        rw [heq_idx]; exact hget
                      exact List.mem_of_getElem? this
                    · exfalso
                      have hlo_le := checkSorted_lo_le hBs (by omega : i1 ≤ idx) hiv1 hget
                      have hhi_le := checkSorted_hi_le hBs (by omega : idx ≤ i2) hget hiv2
                      have hgt_l := qLe_trans_lt_left hden1 hlo_le hiv_in.1
                      have hlt_r := qLe_trans_lt_right hden2 hhi_le hiv_in.2
                      have hcop_y : Nat.Coprime ((h * x₀) % u) u :=
                        coprime_mul_mod_left h x₀ u (inGenSubgroup_coprime hgens_cop hh) hx₀.2.2
                      have hne_frac := coprime_ne_fraction hcop_y hgcd_rd hu_ne_d
                      by_cases hside : r * u < ((h * x₀) % u) * d
                      · exact hno_right _ h hh hside hlt_r rfl
                      · exact hno_left _ h hh (by omega) hgt_l rfl
          · cases hop
    · cases hop

theorem replayOps_sound {u x₀ : Nat} {gens excList : List Nat} {B B' : List Ivl} {ops : List RepellerOp}
    (hu : 3 ≤ u) (hx₀ : IsUnit u x₀)
    (hgens_cop : ∀ a ∈ gens, Nat.Coprime a u)
    (hexc : ∀ d ∈ excList, u ≠ d)
    (hBs : checkSorted B = true)
    (horb : ∀ h, InGenSubgroup u gens h → InIvlList B ((h * x₀) % u) u)
    (hrep : replayOps gens excList B ops = some B') :
    checkSorted B' = true ∧ ∀ h, InGenSubgroup u gens h → InIvlList B' ((h * x₀) % u) u := by
  induction ops generalizing B with
  | nil =>
    simp only [replayOps] at hrep; cases hrep
    exact ⟨hBs, horb⟩
  | cons op ops ih =>
    simp only [replayOps] at hrep
    cases hop : applyOp gens excList B op with
    | none => rw [hop] at hrep; cases hrep
    | some B1 =>
      rw [hop] at hrep
      have ⟨hB1s, hB1orb⟩ := applyOp_sound hu hx₀ hgens_cop hexc hBs horb hop
      exact ih hB1s hB1orb hrep

theorem thm_cluster_repeller_sound
    {u num den : Nat} {gens excList : List Nat} {ops : List RepellerOp}
    (hu : 3 ≤ u) (hgens_cop : ∀ a ∈ gens, Nat.Coprime a u)
    (hexc : ∀ d ∈ excList, u ≠ d)
    (hno_eq : ∀ y : Nat, IsUnit u y → den * y ≠ num * u)
    (hcert : checkRepellerCert gens excList num den ops = true) :
    CoveringRadiusLt u gens num den := by
  unfold checkRepellerCert at hcert
  split at hcert
  · rename_i hnd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
    cases hrep : replayOps gens excList [⟨⟨num, den⟩, ⟨1, 1⟩⟩] ops with
    | none => rw [hrep] at hcert; cases hcert
    | some Bf =>
      rw [hrep] at hcert
      cases Bf with
      | cons _ _ => cases hcert
      | nil =>
        intro x₀ hx₀
        exact Classical.byContradiction fun hnot => by
          have horb0 : ∀ h, InGenSubgroup u gens h →
              InIvlList [⟨⟨num, den⟩, ⟨1, 1⟩⟩] ((h * x₀) % u) u := by
            intro h hh
            have hunit : IsUnit u ((h * x₀) % u) :=
              unit_mul_mod (by omega) (inGenSubgroup_coprime hgens_cop hh) hx₀
            have hge : num * u ≤ den * ((h * x₀) % u) :=
              Classical.byContradiction fun hlt => hnot ⟨h, hh, by omega⟩
            have hne := hno_eq ((h * x₀) % u) hunit
            refine ⟨⟨⟨num, den⟩, ⟨1, 1⟩⟩, List.mem_cons_self, ?_, ?_⟩
            · dsimp only; rw [Nat.mul_comm ((h * x₀) % u) den]; omega
            · dsimp only; have := hunit.2.1; omega
          have hB0s : checkSorted [⟨⟨num, den⟩, ⟨1, 1⟩⟩] = true := by
            simp [checkSorted, qLt, hnd.1, hnd.2]
          have ⟨_, horbf⟩ := replayOps_sound hu hx₀ hgens_cop hexc hB0s horb0 hrep
          obtain ⟨_, hm, _⟩ := horbf 1 InGenSubgroup.one
          simp at hm
  · cases hcert

-- --- Concrete Hint Lists & Three Corollaries ---

def ops_23_quarter : List RepellerOp :=
  [ .pre 2, .pre 3, .rat 2 3 2 2 2, .pre 2, .pre 3, .zero 2, .pre 2 ]

def ops_235_eighth : List RepellerOp :=
  [ .pre 2, .pre 3, .pre 2, .pre 3, .pre 2, .pre 5, .pre 2, .pre 3,
    .zero 11, .rat 1 7 3 0 2, .pre 2, .rat 14 15 4 116 119,
    .pre 5, .pre 2, .pre 3 ]

def ops_237_eighth : List RepellerOp :=
  [ .pre 2, .pre 3, .pre 2, .pre 7,
    .rat 2 7 3 9 9, .rat 3 7 3 16 16, .rat 4 7 3 21 21, .rat 5 7 3 28 28, .rat 6 7 3 35 35,
    .pre 2, .pre 3, .pre 2, .zero 12, .pre 7, .pre 2, .pre 3,
    .rat 1 5 4 0 4, .pre 7, .pre 2, .rat 2 5 4 0 3 ]

theorem cert_23_quarter_ok : checkRepellerCert [2, 3] [3] 1 4 ops_23_quarter = true := by
  decide

set_option maxRecDepth 4096 in
theorem cert_235_eighth_ok : checkRepellerCert [2, 3, 5] [15, 7] 1 8 ops_235_eighth = true := by
  decide

set_option maxRecDepth 4096 in
theorem cert_237_eighth_ok : checkRepellerCert [2, 3, 7] [7, 5] 1 8 ops_237_eighth = true := by
  decide

theorem coprime_of_odd_prime_not_dvd {p u : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ u) :
    Nat.Coprime p u :=
  prime_not_dvd_imp_coprime hp hnd

theorem isPrime_2 : IsPrime 2 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd; have hpos := Nat.pos_of_dvd_of_pos hd (by omega); omega⟩

theorem isPrime_3 : IsPrime 3 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd; have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
  rcases hd with ⟨k, hk⟩
  have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl <;> omega⟩

theorem isPrime_5 : IsPrime 5 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd; have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
  rcases hd with ⟨k, hk⟩
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega⟩

theorem isPrime_7 : IsPrime 7 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd; have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
  rcases hd with ⟨k, hk⟩
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

theorem thm_M_23_lt_quarter {u : Nat} (hu : 3 ≤ u) (hodd : u % 2 = 1) (hnd3 : ¬ 3 ∣ u) :
    CoveringRadiusLt u [2, 3] 1 4 := by
  apply thm_cluster_repeller_sound (ops := ops_23_quarter) (excList := [3]) hu
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact prime_not_dvd_imp_coprime isPrime_2 (by omega)
    · exact prime_not_dvd_imp_coprime isPrime_3 hnd3
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; intro heq; subst heq; exact hnd3 (Nat.dvd_refl 3)
  · intro y _; omega
  · exact cert_23_quarter_ok

theorem thm_M_235_lt_eighth {u : Nat} (hu : 3 ≤ u) (hodd : u % 2 = 1)
    (hnd3 : ¬ 3 ∣ u) (hnd5 : ¬ 5 ∣ u) (hne7 : u ≠ 7) :
    CoveringRadiusLt u [2, 3, 5] 1 8 := by
  apply thm_cluster_repeller_sound (ops := ops_235_eighth) (excList := [15, 7]) hu
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact prime_not_dvd_imp_coprime isPrime_2 (by omega)
    · exact prime_not_dvd_imp_coprime isPrime_3 hnd3
    · exact prime_not_dvd_imp_coprime isPrime_5 hnd5
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · intro heq; subst heq; exact hnd3 ⟨5, rfl⟩
    · exact hne7
  · intro y _; omega
  · exact cert_235_eighth_ok

theorem thm_M_237_lt_eighth {u : Nat} (hu : 3 ≤ u) (hodd : u % 2 = 1)
    (hnd3 : ¬ 3 ∣ u) (hnd7 : ¬ 7 ∣ u) (hne5 : u ≠ 5) :
    CoveringRadiusLt u [2, 3, 7] 1 8 := by
  apply thm_cluster_repeller_sound (ops := ops_237_eighth) (excList := [7, 5]) hu
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact prime_not_dvd_imp_coprime isPrime_2 (by omega)
    · exact prime_not_dvd_imp_coprime isPrime_3 hnd3
    · exact prime_not_dvd_imp_coprime isPrime_7 hnd7
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · intro heq; subst heq; exact hnd7 (Nat.dvd_refl 7)
    · exact hne5
  · intro y _; omega
  · exact cert_237_eighth_ok



-- ============================================================================
-- MODULE 2: OMEGA=4 REGIME 1 BIJECTION LOWER BOUND (EXPONENT-INDEPENDENT)
-- ============================================================================

private def NoDup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

private theorem length_erase_of_mem {x : Nat} : ∀ {L : List Nat}, x ∈ L → (L.erase x).length + 1 = L.length
  | [], h => nomatch h
  | y :: ys, h => by
    by_cases heq : (y == x) = true
    · simp only [List.erase_cons, heq, ↓reduceIte, List.length_cons]
    · have hf : (y == x) = false := Bool.eq_false_iff.mpr heq
      simp only [List.erase_cons, hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hne : y ≠ x := by intro h'; subst h'; simp at heq
      have hmem : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
      have ih := length_erase_of_mem hmem
      omega

private theorem mem_erase_of_ne {x y : Nat} (hne : x ≠ y) : ∀ {L : List Nat}, x ∈ L → x ∈ L.erase y
  | [], h => nomatch h
  | z :: zs, h => by
    by_cases hzy : (z == y) = true
    · simp only [List.erase_cons, hzy, ↓reduceIte]
      have hzeq : z = y := by simpa using hzy
      cases h with
      | head => exact absurd hzeq hne
      | tail _ hm => exact hm
    · have hf : (z == y) = false := Bool.eq_false_iff.mpr hzy
      simp only [List.erase_cons, hf, Bool.false_eq_true, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_erase_of_ne hne hm)

private theorem noDup_inj_length_le :
    ∀ {L₁ L₂ : List Nat} {f : Nat → Nat},
      NoDup L₁ →
      (∀ x ∈ L₁, f x ∈ L₂) →
      (∀ x ∈ L₁, ∀ y ∈ L₁, f x = f y → x = y) →
      L₁.length ≤ L₂.length
  | [], _, _, _, _, _ => Nat.zero_le _
  | x :: xs, L₂, f, ⟨hx, hxs⟩, hmap, hinj => by
    have hfx : f x ∈ L₂ := hmap x (List.Mem.head _)
    have hlen_er := length_erase_of_mem hfx
    have ih := noDup_inj_length_le (L₁ := xs) (L₂ := L₂.erase (f x)) (f := f) hxs
      (fun y hy => by
        have hfy : f y ∈ L₂ := hmap y (List.Mem.tail _ hy)
        have hne : f y ≠ f x := by
          intro heq
          have := hinj y (List.Mem.tail _ hy) x (List.Mem.head _) heq
          subst this; exact hx hy
        exact mem_erase_of_ne hne hfy)
      (fun a ha b hb hab => hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb) hab)
    simp only [List.length_cons]
    omega

private theorem noDup_filter (p : Nat → Bool) : ∀ {L : List Nat}, NoDup L → NoDup (L.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
    simp only [List.filter_cons]
    cases p x
    · exact noDup_filter p hxs
    · refine ⟨?_, noDup_filter p hxs⟩
      intro hmem
      exact hx (List.mem_filter.mp hmem).1

private def interval (a L : Nat) : List Nat :=
  (List.range L).map (fun k => a + 1 + k)

private theorem mem_interval {a L x : Nat} :
    x ∈ interval a L ↔ a + 1 ≤ x ∧ x ≤ a + L := by
  simp only [interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨x - (a + 1), by omega, by omega⟩

private theorem noDup_map_inj {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {L : List Nat}, NoDup L → NoDup (L.map f)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
    simp only [List.map_cons]
    refine ⟨?_, noDup_map_inj hinj hxs⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have := hinj y x hfy; subst this; exact hx hy

private theorem noDup_range : ∀ n : Nat, NoDup (List.range n)
  | 0 => trivial
  | n + 1 => by
    rw [List.range_succ]
    have hih := noDup_range n
    suffices ∀ {L : List Nat}, NoDup L → n ∉ L → NoDup (L ++ [n]) by
      exact this hih (by simp)
    intro L hL hn
    induction L with
    | nil => simp [NoDup]
    | cons a as ih =>
      simp only [List.cons_append, NoDup]
      refine ⟨?_, ih hL.2 (fun h => hn (List.Mem.tail _ h))⟩
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hL.1 h1
      · simp at h2; subst h2; exact hn (List.Mem.head _)

private theorem noDup_interval (a L : Nat) : NoDup (interval a L) :=
  noDup_map_inj (fun _ _ h => by omega) (noDup_range L)

private theorem interval_append (a L₁ L₂ : Nat) :
    interval a (L₁ + L₂) = interval a L₁ ++ interval (a + L₁) L₂ := by
  unfold interval
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp]
  omega

private def intSum : List Int → Int
  | [] => 0
  | x :: xs => x + intSum xs

private theorem intSum_append (L₁ L₂ : List Int) :
    intSum (L₁ ++ L₂) = intSum L₁ + intSum L₂ := by
  induction L₁ with
  | nil => simp [intSum]
  | cons x xs ih => simp only [List.cons_append, intSum, ih]; omega

private theorem intSum_map_add {α : Type} (L : List α) (f g : α → Int) :
    intSum (L.map (fun x => f x + g x)) = intSum (L.map f) + intSum (L.map g) := by
  induction L with
  | nil => simp [intSum]
  | cons x xs ih => simp only [List.map_cons, intSum, ih]; omega

private theorem intSum_map_neg {α : Type} (L : List α) (f : α → Int) :
    intSum (L.map (fun x => -f x)) = -intSum (L.map f) := by
  induction L with
  | nil => simp [intSum]
  | cons x xs ih => simp only [List.map_cons, intSum, ih]; omega

private theorem intSum_map_mul_left {α : Type} (c : Int) (L : List α) (f : α → Int) :
    intSum (L.map (fun x => c * f x)) = c * intSum (L.map f) := by
  induction L with
  | nil => simp [intSum]
  | cons x xs ih => simp only [List.map_cons, intSum, ih, Int.mul_add]

private theorem intSum_map_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) :
    intSum (L.map f) = intSum (L.map g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, intSum]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem intSum_map_le {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x ≤ g x) :
    intSum (L.map f) ≤ intSum (L.map g) := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, intSum]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

private theorem intSum_map_const {α : Type} (L : List α) (c : Int) :
    intSum (L.map (fun _ => c)) = (L.length : Int) * c := by
  induction L with
  | nil => simp [intSum]
  | cons x xs ih =>
    simp only [List.map_cons, intSum, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    rw [Int.add_mul, Int.one_mul, Int.add_comm]

private theorem intSum_swap {α β : Type} (L₁ : List α) (L₂ : List β) (F : α → β → Int) :
    intSum (L₁.map (fun x => intSum (L₂.map (fun y => F x y)))) =
    intSum (L₂.map (fun y => intSum (L₁.map (fun x => F x y)))) := by
  induction L₁ with
  | nil =>
    simp only [List.map_nil, intSum]
    induction L₂ with
    | nil => rfl
    | cons y ys ih2 =>
      rw [List.map_cons, intSum, ← ih2]
      omega
  | cons x xs ih =>
    simp only [List.map_cons, intSum, ih]
    rw [← intSum_map_add]

private theorem intSum_filter_indicator {α : Type} (L : List α) (p : α → Bool) :
    ((L.filter p).length : Int) = intSum (L.map (fun x => if p x then (1 : Int) else 0)) := by
  induction L with
  | nil => simp [intSum]
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, intSum]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]; exact ih
    · simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one, ih]; omega

private theorem crt_3r_unique {d1 d2 t : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hcop12 : Nat.Coprime d1 d2) (hcop32 : Nat.Coprime 3 d2) :
    ∃ r₀ < d1 * d2, ∀ r, (r % d1 = 0 ∧ (3 * r) % d2 = t % d2) ↔ r % (d1 * d2) = r₀ := by
  have hcop31 : Nat.Coprime (3 * d1) d2 := Nat.Coprime.mul_left hcop32 hcop12
  obtain ⟨u_i, v_i, huv⟩ := bezout_int (3 * d1) d2
  have hg1 : Nat.gcd (3 * d1) d2 = 1 := hcop31
  rw [hg1] at huv
  let inv : Nat := (u_i % (d2 : Int)).toNat
  have hinv_mod : ((3 * d1 * inv : Nat) : Int) % (d2 : Int) = 1 % (d2 : Int) := by
    have hnonneg : 0 ≤ u_i % (d2 : Int) := Int.emod_nonneg u_i (by omega)
    have htoNat : ((inv : Nat) : Int) = u_i % (d2 : Int) := Int.toNat_of_nonneg hnonneg
    have h1 : ((3 * d1 * inv : Nat) : Int) % (d2 : Int) =
        (((3 * d1 : Nat) : Int) * (u_i % (d2 : Int))) % (d2 : Int) := by
      rw [Int.natCast_mul, htoNat]
    rw [h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : ((3 * d1 : Nat) : Int) * u_i = 1 - ((d2 : Nat) : Int) * v_i := by omega
    rw [h2]
    have h3 : (1 - ((d2 : Nat) : Int) * v_i) = 1 + ((d2 : Nat) : Int) * (-v_i) := by
      rw [Int.mul_neg]; omega
    rw [h3, Int.add_mul_emod_self_left]
  have hinv_nat : (3 * d1 * inv) % d2 = 1 % d2 := by
    have := congrArg Int.toNat hinv_mod
    simp only [← Int.natCast_emod, Int.toNat_natCast] at this
    exact this
  let k : Nat := (inv * (t % d2)) % d2
  have hk_lt : k < d2 := Nat.mod_lt _ hd2
  let r₀ : Nat := d1 * k
  have hr₀_lt : r₀ < d1 * d2 := Nat.mul_lt_mul_of_pos_left hk_lt hd1
  have hr₀_1 : r₀ % d1 = 0 := Nat.mul_mod_right d1 k
  have hr₀_2 : (3 * r₀) % d2 = t % d2 := by
    dsimp only [r₀, k]
    calc (3 * (d1 * ((inv * (t % d2)) % d2))) % d2
        = ((3 * d1) * ((inv * (t % d2)) % d2)) % d2 := by rw [← Nat.mul_assoc]
      _ = ((3 * d1) % d2 * (((inv * (t % d2)) % d2) % d2)) % d2 := Nat.mul_mod _ _ _
      _ = ((3 * d1) % d2 * ((inv * (t % d2)) % d2)) % d2 := by rw [Nat.mod_mod]
      _ = ((3 * d1) * (inv * (t % d2))) % d2 := (Nat.mul_mod _ _ _).symm
      _ = ((3 * d1 * inv) * (t % d2)) % d2 := by rw [← Nat.mul_assoc]
      _ = ((3 * d1 * inv) % d2 * ((t % d2) % d2)) % d2 := Nat.mul_mod _ _ _
      _ = ((1 % d2) * ((t % d2) % d2)) % d2 := by rw [hinv_nat]
      _ = (1 * (t % d2)) % d2 := (Nat.mul_mod 1 (t % d2) d2).symm
      _ = t % d2 := by rw [Nat.one_mul, Nat.mod_mod]
  refine ⟨r₀, hr₀_lt, fun r => ?_⟩
  constructor
  · intro ⟨hr1, hr2⟩
    let q := r % (d1 * d2)
    have hq_lt : q < d1 * d2 := Nat.mod_lt r (Nat.mul_pos hd1 hd2)
    have hq1 : q % d1 = 0 := by
      dsimp only [q]
      rw [Nat.mod_mod_of_dvd r (Nat.dvd_mul_right d1 d2)]; exact hr1
    have hq2 : (3 * q) % d2 = t % d2 := by
      dsimp only [q]
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd r (Nat.dvd_mul_left d2 d1), ← Nat.mul_mod]; exact hr2
    have hsame : ∀ a b : Nat, a < d1 * d2 → b < d1 * d2 → a ≤ b →
        a % d1 = 0 → b % d1 = 0 → (3 * a) % d2 = (3 * b) % d2 → a = b := by
      intro a b ha hb hab ha1 hb1 h3eq
      have hd1_ab : d1 ∣ (b - a) := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hb1) (Nat.dvd_of_mod_eq_zero ha1)
      have hd2_3ab : d2 ∣ 3 * (b - a) := by
        rw [Nat.mul_sub]
        have h1 : 3 * a ≤ 3 * b := Nat.mul_le_mul_left 3 hab
        have hmod : (3 * b - 3 * a) % d2 = 0 := by
          have := Nat.div_add_mod (3 * a) d2
          have := Nat.div_add_mod (3 * b) d2
          have hsub : 3 * b - 3 * a = d2 * (3 * b / d2 - 3 * a / d2) := by
            rw [Nat.mul_sub]; omega
          rw [hsub, Nat.mul_mod_right]
        exact Nat.dvd_of_mod_eq_zero hmod
      have hd2_ab : d2 ∣ (b - a) := coprime_dvd_of_dvd_mul (Nat.Coprime.symm hcop32) hd2_3ab
      have hd12_ab : d1 * d2 ∣ (b - a) := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop12 hd1_ab hd2_ab
      rcases hd12_ab with ⟨m, hm⟩
      cases m with
      | zero => omega
      | succ m' =>
        have : d1 * d2 ≤ b - a := by rw [hm]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
    by_cases hle : q ≤ r₀
    · exact hsame q r₀ hq_lt hr₀_lt hle hq1 hr₀_1 (by rw [hq2, hr₀_2])
    · exact (hsame r₀ q hr₀_lt hq_lt (by omega) hr₀_1 hq1 (by rw [hr₀_2, hq2])).symm
  · intro hq
    refine ⟨?_, ?_⟩
    · rw [← Nat.mod_mod_of_dvd r (Nat.dvd_mul_right d1 d2), hq]; exact hr₀_1
    · rw [Nat.mul_mod, ← Nat.mod_mod_of_dvd r (Nat.dvd_mul_left d2 d1), hq, ← Nat.mul_mod]; exact hr₀_2

private theorem count_mod_interval_lt {D r₀ a L : Nat} (_hD : 0 < D) (hL : L ≤ D) :
    ((interval a L).filter (fun r => decide (r % D = r₀))).length ≤ 1 := by
  have huniq : ∀ x ∈ (interval a L).filter (fun r => decide (r % D = r₀)),
      ∀ y ∈ (interval a L).filter (fun r => decide (r % D = r₀)), x = y := by
    intro x hx y hy
    simp only [List.mem_filter, mem_interval, decide_eq_true_eq] at hx hy
    have := Nat.div_add_mod x D
    have := Nat.div_add_mod y D
    by_cases hxy : x ≤ y
    · have hdiff : y - x < D := by omega
      have hdvd : D ∣ (y - x) := by
        have : y - x = D * (y / D - x / D) := by rw [Nat.mul_sub]; omega
        exact ⟨y / D - x / D, this⟩
      rcases hdvd with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have hle' : D ≤ y - x := by rw [hk]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
    · have hdiff : x - y < D := by omega
      have hdvd : D ∣ (x - y) := by
        have : x - y = D * (x / D - y / D) := by rw [Nat.mul_sub]; omega
        exact ⟨x / D - y / D, this⟩
      rcases hdvd with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
        have hle' : D ≤ x - y := by rw [hk]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
  have hnd : NoDup ((interval a L).filter (fun r => decide (r % D = r₀))) :=
    noDup_filter _ (noDup_interval a L)
  cases hlist : (interval a L).filter (fun r => decide (r % D = r₀)) with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [hlist] at huniq hnd
      have heq := huniq x (List.Mem.head _) y (List.Mem.tail _ (List.Mem.head _))
      subst heq
      exact absurd (List.Mem.head _) hnd.1

private theorem count_mod_interval_full {D r₀ a : Nat} (hD : 0 < D) (hr₀ : r₀ < D) :
    ((interval a D).filter (fun r => decide (r % D = r₀))).length = 1 := by
  have hle := count_mod_interval_lt (a := a) (L := D) (r₀ := r₀) hD (Nat.le_refl D)
  let rem := (a + 1) % D
  let k := if rem ≤ r₀ then r₀ - rem else D + r₀ - rem
  have hk_lt : k < D := by dsimp only [k, rem]; have := Nat.mod_lt (a + 1) hD; split <;> omega
  let x := a + 1 + k
  have hx_mem : x ∈ interval a D := mem_interval.mpr ⟨by omega, by omega⟩
  have hx_mod : x % D = r₀ := by
    have hdiv := Nat.div_add_mod (a + 1) D
    have hmod_lt := Nat.mod_lt (a + 1) hD
    dsimp only [x, k, rem]
    split
    · next h =>
      have hmul : ((a + 1) / D) * D = D * ((a + 1) / D) := Nat.mul_comm _ _
      have h1 : a + 1 + (r₀ - (a + 1) % D) = r₀ + ((a + 1) / D) * D := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀]
    · next h =>
      have hmul : ((a + 1) / D + 1) * D = D * ((a + 1) / D) + D := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      have h1 : a + 1 + (D + r₀ - (a + 1) % D) = r₀ + ((a + 1) / D + 1) * D := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀]
  have hpos : 0 < ((interval a D).filter (fun r => decide (r % D = r₀))).length := by
    have hmem_f : x ∈ (interval a D).filter (fun r => decide (r % D = r₀)) :=
      List.mem_filter.mpr ⟨hx_mem, decide_eq_true hx_mod⟩
    cases h : (interval a D).filter (fun r => decide (r % D = r₀)) with
    | nil => rw [h] at hmem_f; cases hmem_f
    | cons _ _ => simp
  omega

private theorem count_mod_interval_bounds {D r₀ a L : Nat} (hD : 0 < D) (hr₀ : r₀ < D) :
    L / D ≤ ((interval a L).filter (fun r => decide (r % D = r₀))).length ∧
    ((interval a L).filter (fun r => decide (r % D = r₀))).length ≤ L / D + 1 := by
  induction L using Nat.strongRecOn generalizing a with
  | ind L ih =>
    by_cases hlt : L < D
    · have hdiv : L / D = 0 := Nat.div_eq_of_lt hlt
      have hle := count_mod_interval_lt (a := a) (L := L) (r₀ := r₀) hD (by omega)
      omega
    · have hsplit : L = D + (L - D) := by omega
      have hlen_app : ((interval a L).filter (fun r => decide (r % D = r₀))).length =
          ((interval a D).filter (fun r => decide (r % D = r₀))).length +
          ((interval (a + D) (L - D)).filter (fun r => decide (r % D = r₀))).length := by
        have h1 : interval a L = interval a D ++ interval (a + D) (L - D) := by
          rw [← interval_append, ← hsplit]
        rw [h1, List.filter_append, List.length_append]
      rw [hlen_app, count_mod_interval_full hD hr₀]
      have ⟨ih1, ih2⟩ := ih (L - D) (by omega) (a := a + D)
      have hdiv : L / D = (L - D) / D + 1 := by
        have h1 := Nat.div_add_mod (L - D) D
        have h3 : L = D * ((L - D) / D + 1) + (L - D) % D := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hlt_m : (L - D) % D < D := Nat.mod_lt _ hD
        have h4 : L / D = (D * ((L - D) / D + 1) + (L - D) % D) / D := by rw [← h3]
        rw [h4, Nat.mul_add_div hD, Nat.div_eq_of_lt hlt_m]
      omega

private theorem count_dvd_range1 {d L : Nat} (hd : 0 < d) :
    ((interval 0 L).filter (fun r => decide (r % d = 0))).length = L / d := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    by_cases hlt : L < d
    · have hdiv : L / d = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv]
      cases h : (interval 0 L).filter (fun r => decide (r % d = 0)) with
      | nil => rfl
      | cons x xs =>
        exfalso
        have hx : x ∈ (interval 0 L).filter (fun r => decide (r % d = 0)) := by rw [h]; exact List.Mem.head _
        simp only [List.mem_filter, mem_interval, decide_eq_true_eq] at hx
        have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hx.2
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    · have hsplit : L = (L - d) + d := by omega
      have h1 : interval 0 L = interval 0 (L - d) ++ interval (0 + (L - d)) d := by
        rw [← interval_append, ← hsplit]
      rw [h1, List.filter_append, List.length_append, ih (L - d) (by omega), count_mod_interval_full hd hd]
      have h2 := Nat.div_add_mod (L - d) d
      have h3 : L = d * ((L - d) / d + 1) + (L - d) % d := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hlt_m : (L - d) % d < d := Nat.mod_lt _ hd
      have h4 : L / d = (d * ((L - d) / d + 1) + (L - d) % d) / d := by rw [← h3]
      rw [h4, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt_m]

private theorem mul_count_crt_bounds {M d1 d2 t a L : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hdvd : d1 * d2 ∣ M)
    (hcop12 : Nat.Coprime d1 d2) (hcop32 : Nat.Coprime 3 d2) :
    let cnt := ((interval a L).filter (fun r => decide (r % d1 = 0 ∧ (3 * r) % d2 = t % d2))).length
    (L : Int) * ((M / (d1 * d2) : Nat) : Int) - (M : Int) ≤ (M : Int) * (cnt : Int) ∧
    (M : Int) * (cnt : Int) ≤ (L : Int) * ((M / (d1 * d2) : Nat) : Int) + (M : Int) := by
  intro cnt
  obtain ⟨r₀, hr₀_lt, hr₀_iff⟩ := crt_3r_unique hd1 hd2 hcop12 hcop32
  have hcnt_eq : cnt = ((interval a L).filter (fun r => decide (r % (d1 * d2) = r₀))).length := by
    dsimp only [cnt]
    congr 1
    apply List.filter_congr
    intro r _
    simp only [decide_eq_decide]
    exact hr₀_iff r
  rw [hcnt_eq]
  have hD : 0 < d1 * d2 := Nat.mul_pos hd1 hd2
  obtain ⟨hb1, hb2⟩ := count_mod_interval_bounds (a := a) (L := L) hD hr₀_lt
  let D := d1 * d2
  let q := M / D
  have hDq : D * q = M := Nat.mul_div_cancel' hdvd
  have hL_div := Nat.div_add_mod L D
  have hL_mod : L % D < D := Nat.mod_lt L hD
  have h1 : M * (L / D) ≤ L * q := by
    calc M * (L / D) = (D * q) * (L / D) := by rw [hDq]
      _ = (D * (L / D)) * q := by rw [Nat.mul_right_comm]
      _ ≤ L * q := Nat.mul_le_mul_right q (by omega)
  have h2 : L * q ≤ M * (L / D) + M := by
    calc L * q ≤ (D * (L / D) + D) * q := Nat.mul_le_mul_right q (by omega)
      _ = (D * (L / D)) * q + D * q := Nat.add_mul _ _ _
      _ = M * (L / D) + M := by rw [Nat.mul_right_comm, hDq]
  have h3 : M * (L / D) ≤ M * ((interval a L).filter (fun r => decide (r % D = r₀))).length :=
    Nat.mul_le_mul_left M hb1
  have h4 : M * ((interval a L).filter (fun r => decide (r % D = r₀))).length ≤ M * (L / D + 1) :=
    Nat.mul_le_mul_left M hb2
  have h5 : M * (L / D + 1) = M * (L / D) + M := by rw [Nat.mul_add, Nat.mul_one]
  dsimp only [D, q] at h1 h2 h3 h4 h5
  omega

-- Recursive Inclusion-Exclusion lists
private def ieSingle : List Nat → List (Int × Nat)
  | [] => [(1, 1)]
  | p :: rest =>
    let sub := ieSingle rest
    sub ++ sub.map (fun (s, d) => (-s, d * p))

private def iePairsAux : List Nat → List (Int × Nat × Nat) → List (Int × Nat × Nat)
  | [], acc => acc
  | p :: rest, acc =>
    iePairsAux rest (acc ++ acc.map (fun (s, d1, d2) => (-s, d1 * p, d2))
                         ++ acc.map (fun (s, d1, d2) => (-s, d1, d2 * p)))

private def iePairs (psS psB : List Nat) : List (Int × Nat × Nat) :=
  let base := (ieSingle psS).map (fun (s, d) => (s, d, 1))
  iePairsAux psB base

private def ieAnd (psS psB : List Nat) : List (Int × Nat × Nat) :=
  (iePairs psS psB).filter (fun (_, d1, d2) => decide (1 < d1 ∧ 1 < d2))

private def listProd : List Nat → Nat
  | [] => 1
  | p :: rest => p * listProd rest

private def listPhi : List Nat → Nat
  | [] => 1
  | p :: rest => (p - 1) * listPhi rest

private def listPsi : List Nat → Nat
  | [] => 1
  | p :: rest => (p - 2) * listPsi rest

private theorem listProd_append (L₁ L₂ : List Nat) :
    listProd (L₁ ++ L₂) = listProd L₁ * listProd L₂ := by
  induction L₁ with
  | nil => simp [listProd]
  | cons p ps ih => simp only [List.cons_append, listProd, ih, Nat.mul_assoc]

private theorem listPhi_append (L₁ L₂ : List Nat) :
    listPhi (L₁ ++ L₂) = listPhi L₁ * listPhi L₂ := by
  induction L₁ with
  | nil => simp [listPhi]
  | cons p ps ih => simp only [List.cons_append, listPhi, ih, Nat.mul_assoc]

private theorem prime_coprime_listProd {p : Nat} (hp : IsPrime p) :
    ∀ {ps : List Nat}, (∀ q ∈ ps, IsPrime q) → p ∉ ps → Nat.Coprime p (listProd ps)
  | [], _, _ => by simp [listProd]
  | q :: qs, hpr, hnot => by
    simp only [listProd]
    have hq : IsPrime q := hpr q (List.Mem.head _)
    have hne : p ≠ q := fun h => hnot (h ▸ List.Mem.head _)
    have hndvd : ¬ p ∣ q := by
      intro hd
      rcases hq.2 p hd with h1 | h2
      · have := hp.1; omega
      · exact hne h2
    have hcop_pq : Nat.Coprime p q := prime_not_dvd_imp_coprime hp hndvd
    have hcop_qs : Nat.Coprime p (listProd qs) :=
      prime_coprime_listProd hp (fun r hr => hpr r (List.Mem.tail _ hr)) (fun h => hnot (List.Mem.tail _ h))
    exact Nat.Coprime.mul_right hcop_pq hcop_qs

private theorem listProd_pos : ∀ {ps : List Nat}, (∀ p ∈ ps, IsPrime p) → 0 < listProd ps
  | [], _ => by simp [listProd]
  | p :: rest, hpr => by
    simp only [listProd]
    have hp := (hpr p (List.Mem.head _)).1
    have hr := listProd_pos (fun q hq => hpr q (List.Mem.tail _ hq))
    exact Nat.mul_pos (by omega) hr

private theorem ieSingle_dvd : ∀ {ps : List Nat}, ∀ sd ∈ ieSingle ps, sd.2 ∣ listProd ps
  | [], (s, d), h => by simp [ieSingle] at h; rw [h.2]; exact Nat.dvd_refl 1
  | p :: rest, (s, d), h => by
    simp only [ieSingle, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨⟨s', d'⟩, hmem, heq⟩
    · exact Nat.dvd_trans (ieSingle_dvd _ h1) (Nat.dvd_mul_left _ p)
    · cases heq
      have ih := ieSingle_dvd (s', d') hmem
      simp only [listProd]
      rw [Nat.mul_comm d' p]
      exact Nat.mul_dvd_mul_left p ih

private theorem ieSingle_pos {ps : List Nat} (hpr : ∀ p ∈ ps, IsPrime p) :
    ∀ sd ∈ ieSingle ps, 0 < sd.2 := fun sd hsd =>
  Nat.pos_of_dvd_of_pos (ieSingle_dvd sd hsd) (listProd_pos hpr)

private theorem ieSingle_sign : ∀ {ps : List Nat}, ∀ sd ∈ ieSingle ps, sd.1 = 1 ∨ sd.1 = -1
  | [], (s, d), h => by simp [ieSingle] at h; left; exact h.1
  | p :: rest, (s, d), h => by
    simp only [ieSingle, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨⟨s', d'⟩, hmem, heq⟩
    · exact ieSingle_sign _ h1
    · cases heq
      rcases ieSingle_sign _ hmem with h1 | h1
      · right; omega
      · left; omega

private theorem ieSingle_ind {r : Nat} : ∀ (ps : List Nat),
    (∀ p ∈ ps, IsPrime p) →
    NoDup ps →
    intSum ((ieSingle ps).map (fun (s, d) => s * (if r % d = 0 then (1 : Int) else 0))) =
      if (∀ p ∈ ps, ¬ p ∣ r) then 1 else 0
  | [], _, _ => by simp [ieSingle, intSum, Nat.mod_one]
  | p :: rest, hpr, ⟨hnotmem, hnd⟩ => by
    have hp : IsPrime p := hpr p (List.Mem.head _)
    have hpr_r : ∀ q ∈ rest, IsPrime q := fun q hq => hpr q (List.Mem.tail _ hq)
    have hcop_prod : Nat.Coprime p (listProd rest) := prime_coprime_listProd hp hpr_r hnotmem
    simp only [ieSingle, List.map_append, intSum_append, List.map_map]
    have hih := ieSingle_ind (r := r) rest hpr_r hnd
    by_cases hpr_dvd : p ∣ r
    · have hmap_neg : intSum ((ieSingle rest).map ((fun (s, d) => s * (if r % d = 0 then (1 : Int) else 0)) ∘
          (fun (s, d) => (-s, d * p)))) =
          -intSum ((ieSingle rest).map (fun (s, d) => s * (if r % d = 0 then (1 : Int) else 0))) := by
        rw [← intSum_map_neg]
        apply intSum_map_congr
        intro ⟨s, d⟩ hsd
        dsimp only [Function.comp]
        have hd_dvd : d ∣ listProd rest := ieSingle_dvd (s, d) hsd
        have hcop_dp : Nat.Coprime d p := Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right hd_dvd hcop_prod)
        have hiff : r % (d * p) = 0 ↔ r % d = 0 := by
          constructor
          · intro h
            have hdvd : d * p ∣ r := Nat.dvd_of_mod_eq_zero h
            exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right d p) hdvd)
          · intro h
            have hdvd : d ∣ r := Nat.dvd_of_mod_eq_zero h
            exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_dp hdvd hpr_dvd)
        by_cases hr : r % d = 0
        · simp only [hiff.mpr hr, hr, ↓reduceIte]; exact Int.neg_mul s 1
        · simp only [show ¬(r % (d * p) = 0) from fun h => hr (hiff.mp h), hr, ↓reduceIte]; simp
      rw [hmap_neg]
      have hfalse : ¬ (∀ q ∈ p :: rest, ¬ q ∣ r) := fun h => h p (List.Mem.head _) hpr_dvd
      simp only [hfalse, ↓reduceIte]; omega
    · have hmap_zero : intSum ((ieSingle rest).map ((fun (s, d) => s * (if r % d = 0 then (1 : Int) else 0)) ∘
          (fun (s, d) => (-s, d * p)))) = 0 := by
        have hcongr : intSum ((ieSingle rest).map ((fun (s, d) => s * (if r % d = 0 then (1 : Int) else 0)) ∘
            (fun (s, d) => (-s, d * p)))) = intSum ((ieSingle rest).map (fun _ => (0 : Int))) := by
          apply intSum_map_congr
          intro ⟨s, d⟩ _
          dsimp only [Function.comp]
          have hne : r % (d * p) ≠ 0 := by
            intro h
            have hdvd : d * p ∣ r := Nat.dvd_of_mod_eq_zero h
            exact hpr_dvd (Nat.dvd_trans (Nat.dvd_mul_left p d) hdvd)
          simp only [hne, ↓reduceIte, Int.mul_zero]
        rw [hcongr, intSum_map_const]; omega
      rw [hmap_zero, hih]
      have hiff : (∀ q ∈ p :: rest, ¬ q ∣ r) ↔ (∀ q ∈ rest, ¬ q ∣ r) := by
        constructor
        · intro h q hq; exact h q (List.Mem.tail _ hq)
        · intro h q hq
          cases hq with
          | head => exact hpr_dvd
          | tail _ hm => exact h q hm
      by_cases h1 : ∀ q ∈ rest, ¬ q ∣ r
      · have h2 : ∀ q ∈ p :: rest, ¬ q ∣ r := hiff.mpr h1
        simp [h2]
      · have h2 : ¬ (∀ q ∈ p :: rest, ¬ q ∣ r) := fun h => h1 (hiff.mp h)
        simp [h1]

private theorem ieSingle_density : ∀ (ps : List Nat) (K : Nat),
    (∀ p ∈ ps, IsPrime p) →
    listProd ps ∣ K →
    intSum ((ieSingle ps).map (fun (s, d) => s * ((K / d : Nat) : Int))) =
      ((K / listProd ps * listPhi ps : Nat) : Int)
  | [], K, _, _ => by simp [ieSingle, intSum, listProd, listPhi]
  | p :: rest, K, hpr, hdvd => by
    have hp : IsPrime p := hpr p (List.Mem.head _)
    have hpr_r : ∀ q ∈ rest, IsPrime q := fun q hq => hpr q (List.Mem.tail _ hq)
    simp only [ieSingle, List.map_append, intSum_append, List.map_map]
    have hdvd_r : listProd rest ∣ K := Nat.dvd_trans (Nat.dvd_mul_left _ p) hdvd
    have hdvd_Kp : listProd rest ∣ K / p := by
      rcases hdvd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      simp only [listProd] at hm
      have hp_pos : 0 < p := by have := hp.1; omega
      have : K / p = (p * (listProd rest * m)) / p := by rw [hm, Nat.mul_assoc]
      rw [this, Nat.mul_div_cancel_left _ hp_pos]
    have ih1 := ieSingle_density rest K hpr_r hdvd_r
    have ih2 := ieSingle_density rest (K / p) hpr_r hdvd_Kp
    have hmap2 : intSum ((ieSingle rest).map ((fun (s, d) => s * ((K / d : Nat) : Int)) ∘
        (fun (s, d) => (-s, d * p)))) =
        -intSum ((ieSingle rest).map (fun (s, d) => s * (((K / p) / d : Nat) : Int))) := by
      rw [← intSum_map_neg]
      apply intSum_map_congr
      intro ⟨s, d⟩ _
      dsimp only [Function.comp]
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm p d]
      exact Int.neg_mul _ _
    rw [ih1, hmap2, ih2]
    have hp_ge1 : 1 ≤ p := by have := hp.1; omega
    have hQ : K / listProd rest = p * (K / listProd (p :: rest)) := by
      simp only [listProd]
      rcases hdvd with ⟨m, hm⟩
      simp only [listProd] at hm
      have hp_pos : 0 < p := by have := hp.1; omega
      have hr_pos : 0 < listProd rest := listProd_pos hpr_r
      have hA : K / (p * listProd rest) = m := by
        rw [hm, Nat.mul_div_cancel_left m (Nat.mul_pos hp_pos hr_pos)]
      have hB : K / listProd rest = p * m := by
        have : K = listProd rest * (p * m) := by rw [hm, Nat.mul_left_comm, Nat.mul_assoc]
        rw [this, Nat.mul_div_cancel_left (p * m) hr_pos]
      rw [hA, hB]
    have hQ2 : (K / p) / listProd rest = K / listProd (p :: rest) := by
      simp only [listProd]
      rw [Nat.div_div_eq_div_mul]
    rw [hQ, hQ2]
    simp only [listPhi]
    have hnat : p * (K / listProd (p :: rest)) * listPhi rest -
        (K / listProd (p :: rest)) * listPhi rest =
        (K / listProd (p :: rest)) * ((p - 1) * listPhi rest) := by
      have h1 : (p - 1) * ((K / listProd (p :: rest)) * listPhi rest) =
          p * ((K / listProd (p :: rest)) * listPhi rest) - 1 * ((K / listProd (p :: rest)) * listPhi rest) :=
        Nat.sub_mul p 1 _
      rw [Nat.one_mul] at h1
      rw [Nat.mul_assoc p, ← h1, Nat.mul_left_comm]
    have hle : (K / listProd (p :: rest)) * listPhi rest ≤
        p * (K / listProd (p :: rest)) * listPhi rest := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

private theorem ieSingle_range1_bounds {ps : List Nat} {M L : Nat}
    (hpr : ∀ p ∈ ps, IsPrime p) (hnd : NoDup ps) (hM : listProd ps = M) :
    let cnt := ((interval 0 L).filter (fun r => decide (∀ p ∈ ps, ¬ p ∣ r))).length
    (L : Int) * (listPhi ps : Int) - ((ieSingle ps).length : Int) * (M : Int) ≤ (M : Int) * (cnt : Int) ∧
    (M : Int) * (cnt : Int) ≤ (L : Int) * (listPhi ps : Int) + ((ieSingle ps).length : Int) * (M : Int) := by
  intro cnt
  have hcnt : (cnt : Int) = intSum ((interval 0 L).map (fun r =>
      if (∀ p ∈ ps, ¬ p ∣ r) then (1 : Int) else 0)) := by
    dsimp only [cnt]
    rw [intSum_filter_indicator]
    apply intSum_map_congr; intro r _; simp
  have hswap : (cnt : Int) = intSum ((ieSingle ps).map (fun (s, d) =>
      s * (((interval 0 L).filter (fun r => decide (r % d = 0))).length : Int))) := by
    rw [hcnt]
    have hcongr : intSum ((interval 0 L).map (fun r => if (∀ p ∈ ps, ¬ p ∣ r) then (1 : Int) else 0)) =
        intSum ((interval 0 L).map (fun r => intSum ((ieSingle ps).map (fun (s, d) =>
          s * (if r % d = 0 then (1 : Int) else 0))))) := by
      apply intSum_map_congr; intro r _; exact (ieSingle_ind ps hpr hnd).symm
    rw [hcongr, intSum_swap]
    apply intSum_map_congr
    intro ⟨s, d⟩ _
    dsimp only; rw [intSum_map_mul_left, intSum_filter_indicator]; congr 1; apply intSum_map_congr; intro r _; simp
  have hM_mul : (M : Int) * (cnt : Int) = intSum ((ieSingle ps).map (fun (s, d) =>
      s * ((M : Int) * ((L / d : Nat) : Int)))) := by
    rw [hswap, ← intSum_map_mul_left]
    apply intSum_map_congr
    intro ⟨s, d⟩ hsd
    have hd_pos : 0 < d := ieSingle_pos hpr (s, d) hsd
    dsimp only; rw [count_dvd_range1 hd_pos, Int.mul_left_comm]
  have hdens : (L : Int) * (listPhi ps : Int) = intSum ((ieSingle ps).map (fun (s, d) =>
      s * ((L : Int) * ((M / d : Nat) : Int)))) := by
    have hd := ieSingle_density ps M hpr (by rw [hM]; exact Nat.dvd_refl M)
    rw [hM, Nat.div_self (by rw [← hM]; exact listProd_pos hpr), Nat.one_mul] at hd
    rw [← hd, ← intSum_map_mul_left]
    apply intSum_map_congr; intro ⟨s, d⟩ _; dsimp only; rw [Int.mul_left_comm]
  have hper_term : ∀ sd ∈ ieSingle ps,
      sd.1 * ((L : Int) * ((M / sd.2 : Nat) : Int)) - (M : Int) ≤ sd.1 * ((M : Int) * ((L / sd.2 : Nat) : Int)) ∧
      sd.1 * ((M : Int) * ((L / sd.2 : Nat) : Int)) ≤ sd.1 * ((L : Int) * ((M / sd.2 : Nat) : Int)) + (M : Int) := by
    intro ⟨s, d⟩ hsd
    have hd_pos : 0 < d := ieSingle_pos hpr (s, d) hsd
    have hd_dvd : d ∣ M := by rw [← hM]; exact ieSingle_dvd (s, d) hsd
    have hqM : d * (M / d) = M := Nat.mul_div_cancel' hd_dvd
    have hLdiv := Nat.div_add_mod L d
    have hLmod : L % d < d := Nat.mod_lt L hd_pos
    have h1 : M * (L / d) ≤ L * (M / d) := by
      calc M * (L / d) = (d * (M / d)) * (L / d) := by rw [hqM]
        _ = (d * (L / d)) * (M / d) := by rw [Nat.mul_right_comm]
        _ ≤ L * (M / d) := Nat.mul_le_mul_right _ (by omega)
    have h2 : L * (M / d) ≤ M * (L / d) + M := by
      calc L * (M / d) ≤ (d * (L / d) + d) * (M / d) := Nat.mul_le_mul_right _ (by omega)
        _ = (d * (L / d)) * (M / d) + d * (M / d) := Nat.add_mul _ _ _
        _ = M * (L / d) + M := by rw [Nat.mul_right_comm, hqM]
    rcases ieSingle_sign (s, d) hsd with hs | hs
    · dsimp only at hs ⊢; rw [hs]; omega
    · dsimp only at hs ⊢; rw [hs]; omega
  constructor
  · have hle := intSum_map_le (L := ieSingle ps)
      (f := fun sd => sd.1 * ((L : Int) * ((M / sd.2 : Nat) : Int)) + (-(M : Int)))
      (g := fun sd => sd.1 * ((M : Int) * ((L / sd.2 : Nat) : Int)))
      (fun sd hsd => by have := (hper_term sd hsd).1; omega)
    rw [intSum_map_add, intSum_map_const] at hle
    have hf1 : intSum ((ieSingle ps).map (fun sd => sd.1 * ((L : Int) * ((M / sd.2 : Nat) : Int)))) = (L : Int) * (listPhi ps : Int) := by
      exact hdens.symm
    have hf2 : intSum ((ieSingle ps).map (fun sd => sd.1 * ((M : Int) * ((L / sd.2 : Nat) : Int)))) = (M : Int) * (cnt : Int) := by
      exact hM_mul.symm
    rw [hf1, hf2] at hle
    have : ((ieSingle ps).length : Int) * (-(M : Int)) = -(((ieSingle ps).length : Int) * (M : Int)) :=
      Int.mul_neg _ _
    omega
  · have hle := intSum_map_le (L := ieSingle ps)
      (f := fun sd => sd.1 * ((M : Int) * ((L / sd.2 : Nat) : Int)))
      (g := fun sd => sd.1 * ((L : Int) * ((M / sd.2 : Nat) : Int)) + (M : Int))
      (fun sd hsd => (hper_term sd hsd).2)
    rw [intSum_map_add, intSum_map_const] at hle
    have hf1 : intSum ((ieSingle ps).map (fun sd => sd.1 * ((L : Int) * ((M / sd.2 : Nat) : Int)))) = (L : Int) * (listPhi ps : Int) := by
      exact hdens.symm
    have hf2 : intSum ((ieSingle ps).map (fun sd => sd.1 * ((M : Int) * ((L / sd.2 : Nat) : Int)))) = (M : Int) * (cnt : Int) := by
      exact hM_mul.symm
    rw [hf1, hf2] at hle
    omega

private theorem iePairsAux_mem_props {psB : List Nat} {acc : List (Int × Nat × Nat)} {M₀ : Nat}
    (hprB : ∀ p ∈ psB, IsPrime p) (hndB : NoDup psB)
    (hcop_acc : ∀ x ∈ acc, Nat.Coprime x.2.1 x.2.2 ∧ x.2.1 * x.2.2 ∣ M₀ ∧ (x.1 = 1 ∨ x.1 = -1))
    (hcop_BM : Nat.Coprime (listProd psB) M₀) :
    ∀ x ∈ iePairsAux psB acc,
      Nat.Coprime x.2.1 x.2.2 ∧ x.2.1 * x.2.2 ∣ listProd psB * M₀ ∧ (x.1 = 1 ∨ x.1 = -1) := by
  induction psB generalizing acc M₀ with
  | nil =>
    intro x hx
    simp only [iePairsAux, listProd, Nat.one_mul] at hx ⊢
    exact hcop_acc x hx
  | cons p rest ih =>
    simp only [iePairsAux, listProd]
    have hp : IsPrime p := hprB p (List.Mem.head _)
    have hpr_r : ∀ q ∈ rest, IsPrime q := fun q hq => hprB q (List.Mem.tail _ hq)
    have hcop_pM : Nat.Coprime p M₀ := Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_right p _) hcop_BM
    have hcop_rM : Nat.Coprime (listProd rest) M₀ := Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_left _ p) hcop_BM
    have hcop_pr : Nat.Coprime p (listProd rest) := prime_coprime_listProd hp hpr_r hndB.1
    have hcop_r_pM : Nat.Coprime (listProd rest) (p * M₀) :=
      Nat.Coprime.mul_right (Nat.Coprime.symm hcop_pr) hcop_rM
    have hacc' : ∀ x ∈ acc ++ acc.map (fun (s, d1, d2) => (-s, d1 * p, d2)) ++
        acc.map (fun (s, d1, d2) => (-s, d1, d2 * p)),
        Nat.Coprime x.2.1 x.2.2 ∧ x.2.1 * x.2.2 ∣ p * M₀ ∧ (x.1 = 1 ∨ x.1 = -1) := by
      intro x hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (h1 | ⟨⟨s, d1, d2⟩, hm, rfl⟩) | ⟨⟨s, d1, d2⟩, hm, rfl⟩
      · obtain ⟨hc, hd, hs⟩ := hcop_acc x h1
        exact ⟨hc, Nat.dvd_trans hd (Nat.dvd_mul_left M₀ p), hs⟩
      · obtain ⟨hc, hd, hs⟩ := hcop_acc (s, d1, d2) hm
        have hcp2 : Nat.Coprime p d2 :=
          Nat.Coprime.coprime_dvd_right (Nat.dvd_trans (Nat.dvd_mul_left d2 d1) hd) hcop_pM
        refine ⟨Nat.Coprime.mul_left hc hcp2, ?_, ?_⟩
        · have : d1 * p * d2 = p * (d1 * d2) := by rw [Nat.mul_comm d1 p, Nat.mul_assoc]
          rw [this]; exact Nat.mul_dvd_mul_left p hd
        · rcases hs with h | h
          · right; omega
          · left; omega
      · obtain ⟨hc, hd, hs⟩ := hcop_acc (s, d1, d2) hm
        have hcp1 : Nat.Coprime d1 p :=
          Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (Nat.dvd_trans (Nat.dvd_mul_right d1 d2) hd) hcop_pM)
        refine ⟨Nat.Coprime.mul_right hc hcp1, ?_, ?_⟩
        · have : d1 * (d2 * p) = p * (d1 * d2) := by rw [Nat.mul_comm d2 p, Nat.mul_left_comm]
          rw [this]; exact Nat.mul_dvd_mul_left p hd
        · rcases hs with h | h
          · right; omega
          · left; omega
    have hres := ih (M₀ := p * M₀) hpr_r hndB.2 hacc' hcop_r_pM
    intro x hx
    obtain ⟨hc, hd, hs⟩ := hres x hx
    refine ⟨hc, ?_, hs⟩
    have : p * listProd rest * M₀ = listProd rest * (p * M₀) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    rw [this]; exact hd

private theorem iePairsAux_sum_split {psB : List Nat} {acc : List (Int × Nat × Nat)} :
    ∀ (r t : Nat),
    (∀ p ∈ psB, IsPrime p) → NoDup psB →
    (∀ p ∈ psB, ∀ x ∈ acc, Nat.Coprime p x.2.1 ∧ Nat.Coprime p x.2.2) →
    (∀ p ∈ psB, ¬ (r % p = 0 ∧ (3 * r) % p = t % p)) →
    intSum ((iePairsAux psB acc).map (fun (s, d1, d2) =>
      s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0))) =
    (if (∀ p ∈ psB, r % p ≠ 0 ∧ (3 * r) % p ≠ t % p) then (1 : Int) else 0) *
    intSum (acc.map (fun (s, d1, d2) =>
      s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0))) := by
  intro r t hprB hndB hcopB hdisj
  induction psB generalizing acc with
  | nil => simp [iePairsAux]
  | cons p rest ih =>
    simp only [iePairsAux]
    have hp : IsPrime p := hprB p (List.Mem.head _)
    have hpr_r : ∀ q ∈ rest, IsPrime q := fun q hq => hprB q (List.Mem.tail _ hq)
    have hcop_rest : ∀ q ∈ rest, ∀ x ∈ acc ++ acc.map (fun (s, d1, d2) => (-s, d1 * p, d2)) ++
        acc.map (fun (s, d1, d2) => (-s, d1, d2 * p)), Nat.Coprime q x.2.1 ∧ Nat.Coprime q x.2.2 := by
      intro q hq x hx
      have hq_pr : IsPrime q := hpr_r q hq
      have hne : q ≠ p := fun h => hndB.1 (h ▸ hq)
      have hcop_qp : Nat.Coprime q p := prime_not_dvd_imp_coprime hq_pr (fun hd => by
        rcases hp.2 q hd with h1 | h2
        · have := hq_pr.1; omega
        · exact hne h2)
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (h1 | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
      · exact hcopB q (List.Mem.tail _ hq) x h1
      · have ⟨c1, c2⟩ := hcopB q (List.Mem.tail _ hq) y hy
        exact ⟨Nat.Coprime.mul_right c1 hcop_qp, c2⟩
      · have ⟨c1, c2⟩ := hcopB q (List.Mem.tail _ hq) y hy
        exact ⟨c1, Nat.Coprime.mul_right c2 hcop_qp⟩
    rw [ih hpr_r hndB.2 hcop_rest (fun q hq => hdisj q (List.Mem.tail _ hq))]
    simp only [List.map_append, intSum_append, List.map_map]
    have hdisj_p := hdisj p (List.Mem.head _)
    have hcop_p := hcopB p (List.Mem.head _)
    have hterm1 : intSum (acc.map ((fun (s, d1, d2) => s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0)) ∘
        (fun (s, d1, d2) => (-s, d1 * p, d2)))) =
        (if r % p = 0 then (-1 : Int) else 0) *
        intSum (acc.map (fun (s, d1, d2) => s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0))) := by
      rw [← intSum_map_mul_left]
      apply intSum_map_congr
      intro ⟨s, d1, d2⟩ hm
      dsimp only [Function.comp]
      have hcop_d1p : Nat.Coprime d1 p := Nat.Coprime.symm (hcop_p _ hm).1
      have hiff : r % (d1 * p) = 0 ↔ r % d1 = 0 ∧ r % p = 0 := by
        constructor
        · intro h
          have hdvd := Nat.dvd_of_mod_eq_zero h
          exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right d1 p) hdvd),
                 Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left p d1) hdvd)⟩
        · intro ⟨h1, h2⟩
          exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_d1p
            (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2))
      by_cases hp1 : r % p = 0 <;> by_cases hd1 : r % d1 = 0 <;> by_cases hd2 : (3 * r) % d2 = t % d2 <;>
        simp [hiff, hp1, hd1, hd2]
    have hterm2 : intSum (acc.map ((fun (s, d1, d2) => s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0)) ∘
        (fun (s, d1, d2) => (-s, d1, d2 * p)))) =
        (if (3 * r) % p = t % p then (-1 : Int) else 0) *
        intSum (acc.map (fun (s, d1, d2) => s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0))) := by
      rw [← intSum_map_mul_left]
      apply intSum_map_congr
      intro ⟨s, d1, d2⟩ hm
      dsimp only [Function.comp]
      have hcop_d2p : Nat.Coprime d2 p := Nat.Coprime.symm (hcop_p _ hm).2
      have hiff : (3 * r) % (d2 * p) = t % (d2 * p) ↔ (3 * r) % d2 = t % d2 ∧ (3 * r) % p = t % p := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · rw [← Nat.mod_mod_of_dvd (3 * r) (Nat.dvd_mul_right d2 p), h, Nat.mod_mod_of_dvd t (Nat.dvd_mul_right d2 p)]
          · rw [← Nat.mod_mod_of_dvd (3 * r) (Nat.dvd_mul_left p d2), h, Nat.mod_mod_of_dvd t (Nat.dvd_mul_left p d2)]
        · intro ⟨h1, h2⟩
          have hdiff : ∀ a b : Nat, a ≤ b → a % d2 = b % d2 → a % p = b % p → a % (d2 * p) = b % (d2 * p) := by
            intro a b hab hm1 hm2
            have hd2_ab : d2 ∣ (b - a) := by
              have := Nat.div_add_mod a d2; have := Nat.div_add_mod b d2
              exact ⟨b / d2 - a / d2, by rw [Nat.mul_sub]; omega⟩
            have hp_ab : p ∣ (b - a) := by
              have := Nat.div_add_mod a p; have := Nat.div_add_mod b p
              exact ⟨b / p - a / p, by rw [Nat.mul_sub]; omega⟩
            rcases Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_d2p hd2_ab hp_ab with ⟨k, hk⟩
            have hb_eq : b = a + (d2 * p) * k := by omega
            rw [hb_eq, Nat.mul_comm (d2 * p) k, Nat.add_mul_mod_self_right]
          by_cases hle : 3 * r ≤ t
          · exact hdiff (3 * r) t hle h1 h2
          · exact (hdiff t (3 * r) (by omega) h1.symm h2.symm).symm
      by_cases hp2 : (3 * r) % p = t % p <;> by_cases hd1 : r % d1 = 0 <;> by_cases hd2 : (3 * r) % d2 = t % d2 <;>
        simp [hiff, hp2, hd1, hd2]
    rw [hterm1, hterm2]
    by_cases hr_all : ∀ q ∈ rest, r % q ≠ 0 ∧ (3 * r) % q ≠ t % q
    · by_cases hp1 : r % p = 0
      · have hp2 : (3 * r) % p ≠ t % p := fun h => hdisj_p ⟨hp1, h⟩
        have hnot : ¬ (∀ q ∈ p :: rest, r % q ≠ 0 ∧ (3 * r) % q ≠ t % q) := fun h => (h p (List.Mem.head _)).1 hp1
        simp [hp1, hp2]; omega
      · by_cases hp2 : (3 * r) % p = t % p
        · have hnot : ¬ (∀ q ∈ p :: rest, r % q ≠ 0 ∧ (3 * r) % q ≠ t % q) := fun h => (h p (List.Mem.head _)).2 hp2
          simp [hp1, hp2]; omega
        · have hall : ∀ q ∈ p :: rest, r % q ≠ 0 ∧ (3 * r) % q ≠ t % q := by
            intro q hq; cases hq with
            | head => exact ⟨hp1, hp2⟩
            | tail _ hm => exact hr_all q hm
          simp [hp1, hp2]
    · have hnot : ¬ (∀ q ∈ p :: rest, r % q ≠ 0 ∧ (3 * r) % q ≠ t % q) :=
        fun h => hr_all (fun q hq => h q (List.Mem.tail _ hq))
      simp only [hr_all, hnot, ↓reduceIte, Int.zero_mul]

private theorem iePairsAux_density {psB : List Nat} {acc : List (Int × Nat × Nat)} {K : Nat}
    (hK : 0 < K) (hprB : ∀ p ∈ psB, IsPrime p) (hdiv : ∀ x ∈ acc, x.2.1 * x.2.2 * listProd psB ∣ K) :
    intSum ((iePairsAux psB acc).map (fun (s, d1, d2) => s * ((K / (d1 * d2) : Nat) : Int))) =
    (listPsi psB : Int) *
    intSum (acc.map (fun (s, d1, d2) => s * ((K / (d1 * d2 * listProd psB) : Nat) : Int))) := by
  induction psB generalizing acc with
  | nil => simp [iePairsAux, listPsi, listProd]
  | cons p rest ih =>
    simp only [iePairsAux, listPsi, listProd]
    have hp : IsPrime p := hprB p (List.Mem.head _)
    have hpr_r : ∀ q ∈ rest, IsPrime q := fun q hq => hprB q (List.Mem.tail _ hq)
    have hdiv' : ∀ x ∈ acc ++ acc.map (fun (s, d1, d2) => (-s, d1 * p, d2)) ++
        acc.map (fun (s, d1, d2) => (-s, d1, d2 * p)), x.2.1 * x.2.2 * listProd rest ∣ K := by
      intro x hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (h1 | ⟨⟨s, d1, d2⟩, hm, rfl⟩) | ⟨⟨s, d1, d2⟩, hm, rfl⟩
      · exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ p)) (hdiv x h1)
      · have h0 := hdiv (s, d1, d2) hm
        have : d1 * p * d2 * listProd rest = d1 * d2 * (p * listProd rest) := by
          rw [Nat.mul_right_comm d1 p d2, Nat.mul_assoc (d1 * d2) p]
        rw [this]; exact h0
      · have h0 := hdiv (s, d1, d2) hm
        have : d1 * (d2 * p) * listProd rest = d1 * d2 * (p * listProd rest) := by
          rw [← Nat.mul_assoc d1 d2 p, Nat.mul_assoc (d1 * d2) p]
        rw [this]; exact h0
    rw [ih hpr_r hdiv']
    simp only [List.map_append, intSum_append, List.map_map]
    have hcombine : intSum (acc.map (fun (s, d1, d2) => s * ((K / (d1 * d2 * listProd rest) : Nat) : Int))) +
        intSum (acc.map ((fun (s, d1, d2) => s * ((K / (d1 * d2 * listProd rest) : Nat) : Int)) ∘
          (fun (s, d1, d2) => (-s, d1 * p, d2)))) +
        intSum (acc.map ((fun (s, d1, d2) => s * ((K / (d1 * d2 * listProd rest) : Nat) : Int)) ∘
          (fun (s, d1, d2) => (-s, d1, d2 * p)))) =
        ((p - 2 : Nat) : Int) *
        intSum (acc.map (fun (s, d1, d2) => s * ((K / (d1 * d2 * (p * listProd rest)) : Nat) : Int))) := by
      rw [← intSum_map_add, ← intSum_map_add, ← intSum_map_mul_left]
      apply intSum_map_congr
      intro ⟨s, d1, d2⟩ hm
      dsimp only [Function.comp]
      have h0 : d1 * d2 * (p * listProd rest) ∣ K := hdiv (s, d1, d2) hm
      have h1 : d1 * p * d2 * listProd rest = d1 * d2 * (p * listProd rest) := by
        rw [Nat.mul_right_comm d1 p d2, Nat.mul_assoc (d1 * d2) p]
      have h2 : d1 * (d2 * p) * listProd rest = d1 * d2 * (p * listProd rest) := by
        rw [← Nat.mul_assoc d1 d2 p, Nat.mul_assoc (d1 * d2) p]
      have h3 : K / (d1 * d2 * listProd rest) = p * (K / (d1 * d2 * (p * listProd rest))) := by
        have hpos_all : 0 < d1 * d2 * (p * listProd rest) := Nat.pos_of_dvd_of_pos h0 hK
        have hpos : 0 < d1 * d2 * listProd rest := by
          have h2' : 0 < d1 * d2 := Nat.pos_of_mul_pos_right hpos_all
          have h3' : 0 < p * listProd rest := Nat.pos_of_mul_pos_left hpos_all
          have h4' : 0 < listProd rest := Nat.pos_of_mul_pos_left h3'
          exact Nat.mul_pos h2' h4'
        rcases h0 with ⟨m, hm'⟩
        have hA : K / (d1 * d2 * (p * listProd rest)) = m := by
          rw [hm', Nat.mul_div_cancel_left m hpos_all]
        have hB : K / (d1 * d2 * listProd rest) = p * m := by
          have : K = (d1 * d2 * listProd rest) * (p * m) := by
            rw [hm', ← Nat.mul_assoc (d1 * d2) p (listProd rest),
                Nat.mul_right_comm (d1 * d2) p (listProd rest),
                Nat.mul_assoc (d1 * d2 * listProd rest) p m]
          rw [this, Nat.mul_div_cancel_left (p * m) hpos]
        rw [hA, hB]
      rw [h1, h2, h3]
      have hp_ge2 : 2 ≤ p := hp.1
      let Q := K / (d1 * d2 * (p * listProd rest))
      change s * ((p * Q : Nat) : Int) + (-s) * (Q : Int) + (-s) * (Q : Int) = ((p - 2 : Nat) : Int) * (s * (Q : Int))
      have hsub : ((p * Q : Nat) : Int) - (Q : Int) - (Q : Int) = ((p - 2 : Nat) : Int) * (Q : Int) := by
        have hnat : (p - 2) * Q + 2 * Q = p * Q := by
          rw [← Nat.add_mul]
          have hp2 : p - 2 + 2 = p := by omega
          rw [hp2]
        have hcast : ((p - 2 : Nat) : Int) * (Q : Int) + ((2 : Nat) : Int) * (Q : Int) = ((p * Q : Nat) : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_add]; exact congrArg Nat.cast hnat
        omega
      have hlhs : s * ((p * Q : Nat) : Int) + (-s) * (Q : Int) + (-s) * (Q : Int) =
          s * (((p * Q : Nat) : Int) - (Q : Int) - (Q : Int)) := by
        rw [Int.mul_sub, Int.mul_sub, Int.neg_mul]; omega
      rw [hlhs, hsub, Int.mul_left_comm]
    rw [hcombine, ← Int.mul_assoc, ← Int.natCast_mul, Nat.mul_comm (listPsi rest) (p - 2)]

-- 4-way split on any list of (s, d1, d2) with d1 ≥ 1, d2 ≥ 1
private theorem intSum_four_way_split (L : List (Int × Nat × Nat)) (f : Int × Nat × Nat → Int)
    (hpos : ∀ x ∈ L, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2) :
    intSum ((L.filter (fun (_, d1, d2) => decide (1 < d1 ∧ 1 < d2))).map f) =
    intSum (L.map f) -
    intSum ((L.filter (fun (_, d1, _) => decide (d1 = 1))).map f) -
    intSum ((L.filter (fun (_, _, d2) => decide (d2 = 1))).map f) +
    intSum ((L.filter (fun (_, d1, d2) => decide (d1 = 1 ∧ d2 = 1))).map f) := by
  induction L with
  | nil => simp [intSum]
  | cons x xs ih =>
    rcases x with ⟨s, d1, d2⟩
    have h1 : 1 ≤ d1 := (hpos (s, d1, d2) (List.Mem.head _)).1
    have h2 : 1 ≤ d2 := (hpos (s, d1, d2) (List.Mem.head _)).2
    have ih' := ih (fun y hy => hpos y (List.Mem.tail _ hy))
    dsimp only at ih'
    have hfc : ∀ (p : Int × Nat × Nat → Bool),
        intSum ((List.filter p ((s, d1, d2) :: xs)).map f) =
        (if p (s, d1, d2) = true then f (s, d1, d2) else 0) + intSum ((xs.filter p).map f) := by
      intro p; rw [List.filter_cons]
      cases hp : p (s, d1, d2) <;> simp [intSum]
    rw [hfc, hfc, hfc, hfc, List.map_cons, intSum]
    dsimp only
    by_cases hd1 : d1 = 1
    · by_cases hd2 : d2 = 1
      · subst hd1; subst hd2
        simp only [Nat.lt_irrefl, and_self, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]; omega
      · subst hd1
        simp only [Nat.lt_irrefl, false_and, true_and, decide_false, decide_true, decide_eq_false hd2, Bool.false_eq_true, ↓reduceIte]; omega
    · by_cases hd2 : d2 = 1
      · subst hd2
        simp only [Nat.lt_irrefl, and_false, and_true, decide_false, decide_true, decide_eq_false hd1, Bool.false_eq_true, ↓reduceIte]; omega
      · have h1 : 1 < d1 ∧ 1 < d2 := by omega
        have h4 : ¬ (d1 = 1 ∧ d2 = 1) := by omega
        simp only [decide_eq_true h1, decide_eq_false hd1, decide_eq_false hd2, decide_eq_false h4, Bool.false_eq_true, ↓reduceIte]; omega

private theorem ite_true_eq {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by split; rfl; contradiction

private theorem ite_false_eq {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by split; contradiction; rfl


private def ieSingleAux : List Nat → List (Int × Nat) → List (Int × Nat)
  | [], acc => acc
  | p :: rest, acc => ieSingleAux rest (acc ++ acc.map (fun (s, d) => (-s, d * p)))

private theorem ieSingleAux_ind {r : Nat} (ps : List Nat) (acc : List (Int × Nat))
    (hpr : ∀ p ∈ ps, IsPrime p) (hnd : NoDup ps)
    (hcop : ∀ p ∈ ps, ∀ x ∈ acc, Nat.Coprime p x.2)
    (m : Nat) (hm : m = 1 ∨ m = 3) (t : Nat) :
    intSum ((ieSingleAux ps acc).map (fun (s, d) => s * (if (m * r) % d = (if m = 1 then 0 else t % d) then (1 : Int) else 0))) =
    (if (∀ p ∈ ps, (m * r) % p ≠ (if m = 1 then 0 else t % p)) then (1 : Int) else 0) *
    intSum (acc.map (fun (s, d) => s * (if (m * r) % d = (if m = 1 then 0 else t % d) then (1 : Int) else 0))) := by
  induction ps generalizing acc with
  | nil => simp [ieSingleAux]
  | cons p rest ih =>
    simp only [ieSingleAux]
    have hp : IsPrime p := hpr p (List.Mem.head _)
    have hpr_r : ∀ q ∈ rest, IsPrime q := fun q hq => hpr q (List.Mem.tail _ hq)
    have hcop_rest : ∀ q ∈ rest, ∀ x ∈ acc ++ acc.map (fun (s, d) => (-s, d * p)), Nat.Coprime q x.2 := by
      intro q hq x hx
      have hq_pr : IsPrime q := hpr_r q hq
      have hne : q ≠ p := fun h => hnd.1 (h ▸ hq)
      have hcop_qp : Nat.Coprime q p := prime_not_dvd_imp_coprime hq_pr (fun hd => by
        rcases hp.2 q hd with h1 | h2
        · have := hq_pr.1; omega
        · exact hne h2)
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with h1 | ⟨y, hy, rfl⟩
      · exact hcop q (List.Mem.tail _ hq) x h1
      · exact Nat.Coprime.mul_right (hcop q (List.Mem.tail _ hq) y hy) hcop_qp
    rw [ih _ hpr_r hnd.2 hcop_rest]
    simp only [List.map_append, intSum_append, List.map_map]
    have hcop_p := hcop p (List.Mem.head _)
    have hterm : intSum (acc.map ((fun (s, d) => s * (if (m * r) % d = (if m = 1 then 0 else t % d) then (1 : Int) else 0)) ∘
        (fun (s, d) => (-s, d * p)))) =
        (if (m * r) % p = (if m = 1 then 0 else t % p) then (-1 : Int) else 0) *
        intSum (acc.map (fun (s, d) => s * (if (m * r) % d = (if m = 1 then 0 else t % d) then (1 : Int) else 0))) := by
      rw [← intSum_map_mul_left]
      apply intSum_map_congr
      intro ⟨s, d⟩ hmem
      dsimp only [Function.comp]
      have hcop_dp : Nat.Coprime d p := Nat.Coprime.symm (hcop_p (s, d) hmem)
      rcases hm with rfl | rfl
      · simp only [↓reduceIte, Nat.one_mul]
        have hiff : r % (d * p) = 0 ↔ r % d = 0 ∧ r % p = 0 := by
          constructor
          · intro h
            have hdvd := Nat.dvd_of_mod_eq_zero h
            exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right d p) hdvd),
                   Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left p d) hdvd)⟩
          · intro ⟨h1, h2⟩
            exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_dp
              (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2))
        by_cases hp1 : r % p = 0 <;> by_cases hd1 : r % d = 0 <;> simp [hiff, hp1, hd1]
      · simp only [show ¬(3 = 1) by omega, ↓reduceIte]
        have hiff : (3 * r) % (d * p) = t % (d * p) ↔ (3 * r) % d = t % d ∧ (3 * r) % p = t % p := by
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · rw [← Nat.mod_mod_of_dvd (3 * r) (Nat.dvd_mul_right d p), h, Nat.mod_mod_of_dvd t (Nat.dvd_mul_right d p)]
            · rw [← Nat.mod_mod_of_dvd (3 * r) (Nat.dvd_mul_left p d), h, Nat.mod_mod_of_dvd t (Nat.dvd_mul_left p d)]
          · intro ⟨h1, h2⟩
            have hdiff : ∀ a b : Nat, a ≤ b → a % d = b % d → a % p = b % p → a % (d * p) = b % (d * p) := by
              intro a b hab hm1 hm2
              have hd_ab : d ∣ (b - a) := by
                have := Nat.div_add_mod a d; have := Nat.div_add_mod b d
                exact ⟨b / d - a / d, by rw [Nat.mul_sub]; omega⟩
              have hp_ab : p ∣ (b - a) := by
                have := Nat.div_add_mod a p; have := Nat.div_add_mod b p
                exact ⟨b / p - a / p, by rw [Nat.mul_sub]; omega⟩
              rcases Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_dp hd_ab hp_ab with ⟨k, hk⟩
              have hb_eq : b = a + (d * p) * k := by omega
              rw [hb_eq, Nat.mul_comm (d * p) k, Nat.add_mul_mod_self_right]
            by_cases hle : 3 * r ≤ t
            · exact hdiff (3 * r) t hle h1 h2
            · exact (hdiff t (3 * r) (by omega) h1.symm h2.symm).symm
        by_cases hp1 : (3 * r) % p = t % p <;> by_cases hd1 : (3 * r) % d = t % d <;> simp [hiff, hp1, hd1]
    rw [hterm]
    by_cases hr_all : ∀ q ∈ rest, (m * r) % q ≠ (if m = 1 then 0 else t % q)
    · by_cases hp1 : (m * r) % p = (if m = 1 then 0 else t % p)
      · have hnot : ¬ (∀ q ∈ p :: rest, (m * r) % q ≠ (if m = 1 then 0 else t % q)) :=
          fun h => h p (List.Mem.head _) hp1
        simp [hp1]; omega
      · have hall : ∀ q ∈ p :: rest, (m * r) % q ≠ (if m = 1 then 0 else t % q) := by
          intro q hq; cases hq with
          | head => exact hp1
          | tail _ hm' => exact hr_all q hm'
        simp [hp1]
    · have hnot : ¬ (∀ q ∈ p :: rest, (m * r) % q ≠ (if m = 1 then 0 else t % q)) :=
        fun h => hr_all (fun q hq => h q (List.Mem.tail _ hq))
      simp only [hr_all, hnot, ↓reduceIte, Int.zero_mul]

private theorem ieSingleAux_density {ps : List Nat} {acc : List (Int × Nat)} {K : Nat}
    (hK : 0 < K) (hpr : ∀ p ∈ ps, IsPrime p) (hdiv : ∀ x ∈ acc, x.2 * listProd ps ∣ K) :
    intSum ((ieSingleAux ps acc).map (fun (s, d) => s * ((K / d : Nat) : Int))) =
    (listPhi ps : Int) * intSum (acc.map (fun (s, d) => s * ((K / (d * listProd ps) : Nat) : Int))) := by
  induction ps generalizing acc with
  | nil => simp [ieSingleAux, listPhi, listProd]
  | cons p rest ih =>
    simp only [ieSingleAux, listPhi, listProd]
    have hp : IsPrime p := hpr p (List.Mem.head _)
    have hpr_r : ∀ q ∈ rest, IsPrime q := fun q hq => hpr q (List.Mem.tail _ hq)
    have hdiv' : ∀ x ∈ acc ++ acc.map (fun (s, d) => (-s, d * p)), x.2 * listProd rest ∣ K := by
      intro x hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with h1 | ⟨⟨s, d⟩, hm, rfl⟩
      · exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ p)) (hdiv x h1)
      · have h0 : d * (p * listProd rest) ∣ K := hdiv (s, d) hm
        rw [Nat.mul_assoc d p (listProd rest)]; exact h0
    rw [ih hpr_r hdiv']
    simp only [List.map_append, intSum_append, List.map_map]
    have hcombine : intSum (acc.map (fun (s, d) => s * ((K / (d * listProd rest) : Nat) : Int))) +
        intSum (acc.map ((fun (s, d) => s * ((K / (d * listProd rest) : Nat) : Int)) ∘
          (fun (s, d) => (-s, d * p)))) =
        ((p - 1 : Nat) : Int) *
        intSum (acc.map (fun (s, d) => s * ((K / (d * (p * listProd rest)) : Nat) : Int))) := by
      rw [← intSum_map_add, ← intSum_map_mul_left]
      apply intSum_map_congr
      intro ⟨s, d⟩ hm
      dsimp only [Function.comp]
      have h0 : d * (p * listProd rest) ∣ K := hdiv (s, d) hm
      have h1 : d * p * listProd rest = d * (p * listProd rest) := Nat.mul_assoc d p _
      have h3 : K / (d * listProd rest) = p * (K / (d * (p * listProd rest))) := by
        have hpos_all : 0 < d * (p * listProd rest) := Nat.pos_of_dvd_of_pos h0 hK
        have hpos : 0 < d * listProd rest := by
          have h2' : 0 < d := Nat.pos_of_mul_pos_right hpos_all
          have h3' : 0 < p * listProd rest := Nat.pos_of_mul_pos_left hpos_all
          exact Nat.mul_pos h2' (Nat.pos_of_mul_pos_left h3')
        rcases h0 with ⟨m, hm'⟩
        have hA : K / (d * (p * listProd rest)) = m := by rw [hm', Nat.mul_div_cancel_left m hpos_all]
        have hB : K / (d * listProd rest) = p * m := by
          have : K = (d * listProd rest) * (p * m) := by
            rw [hm', ← Nat.mul_assoc d p (listProd rest),
                Nat.mul_right_comm d p (listProd rest),
                Nat.mul_assoc (d * listProd rest) p m]
          rw [this, Nat.mul_div_cancel_left (p * m) hpos]
        rw [hA, hB]
      rw [h1, h3]
      have hp_ge1 : 1 ≤ p := by have := hp.1; omega
      let Q := K / (d * (p * listProd rest))
      change s * ((p * Q : Nat) : Int) + (-s) * (Q : Int) = ((p - 1 : Nat) : Int) * (s * (Q : Int))
      have hsub : ((p * Q : Nat) : Int) - (Q : Int) = ((p - 1 : Nat) : Int) * (Q : Int) := by
        have hnat : (p - 1) * Q + Q = p * Q := by
          have : (p - 1) * Q + 1 * Q = p * Q := by
            rw [← Nat.add_mul]
            have hp1 : p - 1 + 1 = p := by omega
            rw [hp1]
          omega
        have hcast : ((p - 1 : Nat) : Int) * (Q : Int) + (Q : Int) = ((p * Q : Nat) : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_add]; exact congrArg Nat.cast hnat
        omega
      have hlhs : s * ((p * Q : Nat) : Int) + (-s) * (Q : Int) =
          s * (((p * Q : Nat) : Int) - (Q : Int)) := by
        rw [Int.mul_sub, Int.neg_mul]; omega
      rw [hlhs, hsub, Int.mul_left_comm]
    rw [hcombine, ← Int.mul_assoc, ← Int.natCast_mul, Nat.mul_comm (listPhi rest) (p - 1)]

private theorem filter_map_empty {α β : Type} (L : List α) (f : α → β) (p : β → Bool)
    (h : ∀ x ∈ L, p (f x) = false) : (L.map f).filter p = [] := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, h x (List.Mem.head _)]
    exact ih (fun y hy => h y (List.Mem.tail _ hy))

private theorem iePairsAux_d2_dvd {psB : List Nat} {acc : List (Int × Nat × Nat)} {D₀ : Nat}
    (hacc : ∀ x ∈ acc, x.2.2 ∣ D₀) :
    ∀ x ∈ iePairsAux psB acc, x.2.2 ∣ listProd psB * D₀ := by
  induction psB generalizing acc D₀ with
  | nil => intro x hx; simp only [iePairsAux, listProd, Nat.one_mul] at hx ⊢; exact hacc x hx
  | cons p rest ih =>
    simp only [iePairsAux, listProd]
    have hacc' : ∀ x ∈ acc ++ acc.map (fun (s, d1, d2) => (-s, d1 * p, d2)) ++
        acc.map (fun (s, d1, d2) => (-s, d1, d2 * p)), x.2.2 ∣ p * D₀ := by
      intro x hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (h1 | ⟨⟨s, d1, d2⟩, hm, rfl⟩) | ⟨⟨s, d1, d2⟩, hm, rfl⟩
      · exact Nat.dvd_trans (hacc x h1) (Nat.dvd_mul_left D₀ p)
      · exact Nat.dvd_trans (hacc (s, d1, d2) hm) (Nat.dvd_mul_left D₀ p)
      · rw [Nat.mul_comm d2 p]; exact Nat.mul_dvd_mul_left p (hacc (s, d1, d2) hm)
    intro x hx
    have := ih (D₀ := p * D₀) hacc' x hx
    have heq : p * listProd rest * D₀ = listProd rest * (p * D₀) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    rw [heq]; exact this

private theorem iePairsAux_filter_d1 (psB : List Nat) (acc : List (Int × Nat × Nat))
    (hge2 : ∀ p ∈ psB, 2 ≤ p) (hpos : ∀ x ∈ acc, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2) :
    (iePairsAux psB acc).filter (fun (_, d1, _) => decide (d1 = 1)) =
    (ieSingleAux psB ((acc.filter (fun (_, d1, _) => decide (d1 = 1))).map (fun (s, _, d2) => (s, d2)))).map
      (fun (s, d2) => (s, 1, d2)) := by
  induction psB generalizing acc with
  | nil =>
    simp only [iePairsAux, ieSingleAux]
    induction acc with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨s, d1, d2⟩
      simp only [List.filter_cons]
      by_cases h1 : d1 = 1
      · subst h1; exact congrArg (List.cons _) (ih (fun y hy => hpos y (List.Mem.tail _ hy)))
      · simp only [decide_eq_false h1]; exact ih (fun y hy => hpos y (List.Mem.tail _ hy))
  | cons p rest ih =>
    simp only [iePairsAux, ieSingleAux]
    have hp : 2 ≤ p := hge2 p (List.Mem.head _)
    have hpos' : ∀ x ∈ acc ++ acc.map (fun (s, d1, d2) => (-s, d1 * p, d2)) ++
        acc.map (fun (s, d1, d2) => (-s, d1, d2 * p)), 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 := by
      intro x hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (h1 | ⟨⟨s, d1, d2⟩, hm, rfl⟩) | ⟨⟨s, d1, d2⟩, hm, rfl⟩
      · exact hpos x h1
      · have a : 1 ≤ d1 := (hpos (s, d1, d2) hm).1
        have b : 1 ≤ d2 := (hpos (s, d1, d2) hm).2
        exact ⟨Nat.mul_pos a (by omega), b⟩
      · have a : 1 ≤ d1 := (hpos (s, d1, d2) hm).1
        have b : 1 ≤ d2 := (hpos (s, d1, d2) hm).2
        exact ⟨a, Nat.mul_pos b (by omega)⟩
    rw [ih _ (fun q hq => hge2 q (List.Mem.tail _ hq)) hpos']
    congr 2
    rw [List.filter_append, List.filter_append]
    have hmid : (acc.map (fun (s, d1, d2) => (-s, d1 * p, d2))).filter (fun (_, d1, _) => decide (d1 = 1)) = [] := by
      apply filter_map_empty
      intro ⟨s, d1, d2⟩ hm
      have a : 1 ≤ d1 := (hpos (s, d1, d2) hm).1
      have := Nat.mul_le_mul a hp
      exact decide_eq_false (by omega)
    rw [hmid, List.append_nil, List.map_append]
    congr 1
    clear ih hpos' hmid
    induction acc with
    | nil => rfl
    | cons x xs ih2 =>
      rcases x with ⟨s, d1, d2⟩
      simp only [List.map_cons, List.filter_cons]
      by_cases h1 : d1 = 1
      · subst h1; exact congrArg (List.cons _) (ih2 (fun y hy => hpos y (List.Mem.tail _ hy)))
      · simp only [decide_eq_false h1]; exact ih2 (fun y hy => hpos y (List.Mem.tail _ hy))

private theorem iePairsAux_filter_d2 (psB : List Nat) (acc : List (Int × Nat × Nat))
    (hge2 : ∀ p ∈ psB, 2 ≤ p) (hpos : ∀ x ∈ acc, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2) :
    (iePairsAux psB acc).filter (fun (_, _, d2) => decide (d2 = 1)) =
    (ieSingleAux psB ((acc.filter (fun (_, _, d2) => decide (d2 = 1))).map (fun (s, d1, _) => (s, d1)))).map
      (fun (s, d1) => (s, d1, 1)) := by
  induction psB generalizing acc with
  | nil =>
    simp only [iePairsAux, ieSingleAux]
    induction acc with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨s, d1, d2⟩
      simp only [List.filter_cons]
      by_cases h2 : d2 = 1
      · subst h2; exact congrArg (List.cons _) (ih (fun y hy => hpos y (List.Mem.tail _ hy)))
      · simp only [decide_eq_false h2]; exact ih (fun y hy => hpos y (List.Mem.tail _ hy))
  | cons p rest ih =>
    simp only [iePairsAux, ieSingleAux]
    have hp : 2 ≤ p := hge2 p (List.Mem.head _)
    have hpos' : ∀ x ∈ acc ++ acc.map (fun (s, d1, d2) => (-s, d1 * p, d2)) ++
        acc.map (fun (s, d1, d2) => (-s, d1, d2 * p)), 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 := by
      intro x hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (h1 | ⟨⟨s, d1, d2⟩, hm, rfl⟩) | ⟨⟨s, d1, d2⟩, hm, rfl⟩
      · exact hpos x h1
      · have a : 1 ≤ d1 := (hpos (s, d1, d2) hm).1
        have b : 1 ≤ d2 := (hpos (s, d1, d2) hm).2
        exact ⟨Nat.mul_pos a (by omega), b⟩
      · have a : 1 ≤ d1 := (hpos (s, d1, d2) hm).1
        have b : 1 ≤ d2 := (hpos (s, d1, d2) hm).2
        exact ⟨a, Nat.mul_pos b (by omega)⟩
    rw [ih _ (fun q hq => hge2 q (List.Mem.tail _ hq)) hpos']
    congr 2
    rw [List.filter_append, List.filter_append]
    have hlast : (acc.map (fun (s, d1, d2) => (-s, d1, d2 * p))).filter (fun (_, _, d2) => decide (d2 = 1)) = [] := by
      apply filter_map_empty
      intro ⟨s, d1, d2⟩ hm
      have b : 1 ≤ d2 := (hpos (s, d1, d2) hm).2
      have := Nat.mul_le_mul b hp
      exact decide_eq_false (by omega)
    rw [hlast, List.append_nil, List.map_append]
    congr 1
    clear ih hpos' hlast
    induction acc with
    | nil => rfl
    | cons x xs ih2 =>
      rcases x with ⟨s, d1, d2⟩
      simp only [List.map_cons, List.filter_cons]
      by_cases h2 : d2 = 1
      · subst h2; exact congrArg (List.cons _) (ih2 (fun y hy => hpos y (List.Mem.tail _ hy)))
      · simp only [decide_eq_false h2]; exact ih2 (fun y hy => hpos y (List.Mem.tail _ hy))

private theorem iePairsAux_filter_both1 (psB : List Nat) (acc : List (Int × Nat × Nat))
    (hge2 : ∀ p ∈ psB, 2 ≤ p) (hpos : ∀ x ∈ acc, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2) :
    (iePairsAux psB acc).filter (fun (_, d1, d2) => decide (d1 = 1 ∧ d2 = 1)) =
    acc.filter (fun (_, d1, d2) => decide (d1 = 1 ∧ d2 = 1)) := by
  induction psB generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    simp only [iePairsAux]
    have hp : 2 ≤ p := hge2 p (List.Mem.head _)
    have hpos' : ∀ x ∈ acc ++ acc.map (fun (s, d1, d2) => (-s, d1 * p, d2)) ++
        acc.map (fun (s, d1, d2) => (-s, d1, d2 * p)), 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 := by
      intro x hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (h1 | ⟨⟨s, d1, d2⟩, hm, rfl⟩) | ⟨⟨s, d1, d2⟩, hm, rfl⟩
      · exact hpos x h1
      · have a : 1 ≤ d1 := (hpos (s, d1, d2) hm).1
        have b : 1 ≤ d2 := (hpos (s, d1, d2) hm).2
        exact ⟨Nat.mul_pos a (by omega), b⟩
      · have a : 1 ≤ d1 := (hpos (s, d1, d2) hm).1
        have b : 1 ≤ d2 := (hpos (s, d1, d2) hm).2
        exact ⟨a, Nat.mul_pos b (by omega)⟩
    rw [ih _ (fun q hq => hge2 q (List.Mem.tail _ hq)) hpos', List.filter_append, List.filter_append]
    have h1 : (acc.map (fun (s, d1, d2) => (-s, d1 * p, d2))).filter (fun (_, d1, d2) => decide (d1 = 1 ∧ d2 = 1)) = [] := by
      apply filter_map_empty
      intro ⟨s, d1, d2⟩ hm
      have a : 1 ≤ d1 := (hpos (s, d1, d2) hm).1
      have := Nat.mul_le_mul a hp
      exact decide_eq_false (by omega)
    have h2 : (acc.map (fun (s, d1, d2) => (-s, d1, d2 * p))).filter (fun (_, d1, d2) => decide (d1 = 1 ∧ d2 = 1)) = [] := by
      apply filter_map_empty
      intro ⟨s, d1, d2⟩ hm
      have b : 1 ≤ d2 := (hpos (s, d1, d2) hm).2
      have := Nat.mul_le_mul b hp
      exact decide_eq_false (by omega)
    rw [h1, h2, List.append_nil, List.append_nil]

private theorem iePairsAux_length (psB : List Nat) (acc : List (Int × Nat × Nat)) :
    (iePairsAux psB acc).length = 3 ^ psB.length * acc.length := by
  induction psB generalizing acc with
  | nil => simp [iePairsAux]
  | cons p rest ih =>
    simp only [iePairsAux, ih, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
    have h3 : acc.length + acc.length + acc.length = 3 * acc.length := by omega
    rw [h3, Nat.mul_assoc]

private theorem ieSingleAux_length (ps : List Nat) (acc : List (Int × Nat)) :
    (ieSingleAux ps acc).length = 2 ^ ps.length * acc.length := by
  induction ps generalizing acc with
  | nil => simp [ieSingleAux]
  | cons p rest ih =>
    simp only [ieSingleAux, ih, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
    have h2 : acc.length + acc.length = 2 * acc.length := by omega
    rw [h2, Nat.mul_assoc]

private theorem ieAnd_length_bound {psS psB : List Nat}
    (hprS : ∀ p ∈ psS, IsPrime p) (hprB : ∀ p ∈ psB, IsPrime p) (hS_len : psS.length ≤ 1) :
    ((ieAnd psS psB).length : Int) =
      (3 ^ psB.length * (ieSingle psS).length : Nat) - (2 ^ psB.length : Nat) -
      (2 ^ psB.length * (ieSingle psS).length : Nat) + 1 := by
  let base := (ieSingle psS).map (fun (s, d) => (s, d, 1))
  have hbase_pos : ∀ x ∈ base, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 := by
    intro x hx; simp only [base, List.mem_map] at hx
    rcases hx with ⟨⟨s, d⟩, hm, rfl⟩; exact ⟨ieSingle_pos hprS (s, d) hm, Nat.le_refl 1⟩
  have hge2_B : ∀ p ∈ psB, 2 ≤ p := fun p hp => (hprB p hp).1
  have hpairs_pos : ∀ x ∈ iePairs psS psB, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 := by
    have hgen : ∀ (qs : List Nat) (acc : List (Int × Nat × Nat)),
        (∀ q ∈ qs, 2 ≤ q) → (∀ x ∈ acc, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2) →
        ∀ x ∈ iePairsAux qs acc, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 := by
      intro qs acc hq ha
      induction qs generalizing acc with
      | nil => exact ha
      | cons p rest ih =>
        apply ih _ (fun q hm => hq q (List.Mem.tail _ hm))
        intro x hx; simp only [List.mem_append, List.mem_map] at hx
        have hp := hq p (List.Mem.head _)
        rcases hx with (h1 | ⟨⟨s, d1, d2⟩, hm, rfl⟩) | ⟨⟨s, d1, d2⟩, hm, rfl⟩
        · exact ha x h1
        · have a : 1 ≤ d1 := (ha (s, d1, d2) hm).1; have b : 1 ≤ d2 := (ha (s, d1, d2) hm).2
          exact ⟨Nat.mul_pos a (by omega), b⟩
        · have a : 1 ≤ d1 := (ha (s, d1, d2) hm).1; have b : 1 ≤ d2 := (ha (s, d1, d2) hm).2
          exact ⟨a, Nat.mul_pos b (by omega)⟩
    exact hgen psB base hge2_B hbase_pos
  have hbase_f1 : base.filter (fun (_, d1, _) => decide (d1 = 1)) = [(1, 1, 1)] := by
    cases psS with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | nil =>
        have hp2 : 2 ≤ p := (hprS p (List.Mem.head _)).1
        simp [base, ieSingle, show p ≠ 1 by omega]
      | cons _ _ => simp at hS_len
  have hbase_f2 : base.filter (fun (_, _, d2) => decide (d2 = 1)) = base := by
    have : ∀ (L : List (Int × Nat)), (L.map (fun (s, d) => (s, d, 1))).filter (fun (_, _, d2) => decide (d2 = 1)) =
        L.map (fun (s, d) => (s, d, 1)) := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ih => rcases x with ⟨s, d⟩; simp only [List.map_cons, List.filter_cons, decide_true, ↓reduceIte, ih]
    exact this (ieSingle psS)
  have hbase_fb : base.filter (fun (_, d1, d2) => decide (d1 = 1 ∧ d2 = 1)) = [(1, 1, 1)] := by
    cases psS with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | nil =>
        have hp2 : 2 ≤ p := (hprS p (List.Mem.head _)).1
        simp [base, ieSingle, show p ≠ 1 by omega]
      | cons _ _ => simp at hS_len
  have hbase_map_d1 : (base.filter (fun (_, _, d2) => decide (d2 = 1))).map (fun (s, d1, _) => (s, d1)) = ieSingle psS := by
    rw [hbase_f2]; dsimp only [base]; rw [List.map_map]
    generalize ieSingle psS = L
    induction L with
    | nil => rfl
    | cons x xs ih => rcases x with ⟨s, d⟩; exact congrArg (List.cons (s, d)) ih
  have hsplit := intSum_four_way_split (iePairs psS psB) (fun _ => (1 : Int)) hpairs_pos
  simp only [intSum_map_const, Int.mul_one] at hsplit
  change ((ieAnd psS psB).length : Int) = _ at hsplit
  rw [hsplit]
  unfold iePairs
  rw [iePairsAux_filter_d1 psB base hge2_B hbase_pos,
      iePairsAux_filter_d2 psB base hge2_B hbase_pos,
      iePairsAux_filter_both1 psB base hge2_B hbase_pos,
      hbase_f1, hbase_map_d1, hbase_fb]
  simp only [iePairsAux_length, List.length_map, ieSingleAux_length, List.length_cons, List.length_nil]
  omega

-- Master interval upper bound via ieAnd for I1 and I2!
private theorem ieAnd_interval_upper
    {psS psB : List Nat} {M a L t : Nat}
    (hprS : ∀ p ∈ psS, IsPrime p) (hndS : NoDup psS)
    (hprB : ∀ p ∈ psB, IsPrime p) (hndB : NoDup psB)
    (hdisj_SB : ∀ p ∈ psS, p ∉ psB)
    (hno3_B : ∀ p ∈ psB, p ≠ 3)
    (hM : listProd psS * listProd psB = M)
    (hdisj_rt : ∀ r ∈ interval a L, ∀ p ∈ psB, ¬ (r % p = 0 ∧ (3 * r) % p = t % p))
    (hS_len : psS.length ≤ 1) :
    let cnt := ((interval a L).filter (fun r =>
      decide ((∃ p ∈ psS ++ psB, p ∣ r) ∧ (∃ p ∈ psB, (3 * r) % p = t % p)))).length
    (M : Int) * (cnt : Int) ≤
      (L : Int) * ((M : Int) - (listPhi psS : Int) * (listPhi psB : Int)
                   - (listProd psS : Int) * (listPhi psB : Int)
                   + (listPhi psS : Int) * (listPsi psB : Int))
      + ((ieAnd psS psB).length : Int) * (M : Int) := by
  intro cnt
  have hM_pos : 0 < M := by rw [← hM]; exact Nat.mul_pos (listProd_pos hprS) (listProd_pos hprB)
  have hcop_BS : Nat.Coprime (listProd psB) (listProd psS) := by
    have : ∀ {qs : List Nat}, (∀ q ∈ qs, IsPrime q) → (∀ p ∈ psS, p ∉ qs) → Nat.Coprime (listProd qs) (listProd psS) := by
      intro qs hprq hnot
      induction qs with
      | nil => simp [listProd]
      | cons q rest ih =>
        simp only [listProd]
        have hq : IsPrime q := hprq q (List.Mem.head _)
        have hcop_qS : Nat.Coprime q (listProd psS) :=
          prime_coprime_listProd hq hprS (fun h => hnot q h (List.Mem.head _))
        exact Nat.Coprime.mul_left hcop_qS (ih (fun x hx => hprq x (List.Mem.tail _ hx))
          (fun p hp hmem => hnot p hp (List.Mem.tail _ hmem)))
    exact this hprB hdisj_SB
  let base := (ieSingle psS).map (fun (s, d) => (s, d, 1))
  have hbase_pos : ∀ x ∈ base, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 := by
    intro x hx
    simp only [base, List.mem_map] at hx
    rcases hx with ⟨⟨s, d⟩, hm, rfl⟩
    exact ⟨ieSingle_pos hprS (s, d) hm, Nat.le_refl 1⟩
  have hge2_B : ∀ p ∈ psB, 2 ≤ p := fun p hp => (hprB p hp).1
  have hbase_props : ∀ x ∈ base, Nat.Coprime x.2.1 x.2.2 ∧ x.2.1 * x.2.2 ∣ listProd psS ∧ (x.1 = 1 ∨ x.1 = -1) := by
    intro x hx
    simp only [base, List.mem_map] at hx
    rcases hx with ⟨⟨s, d⟩, hm, rfl⟩
    exact ⟨Nat.coprime_one_right d, by rw [Nat.mul_one]; exact ieSingle_dvd (s, d) hm, ieSingle_sign (s, d) hm⟩
  have hpairs_props := iePairsAux_mem_props hprB hndB hbase_props hcop_BS
  have hpairs_pos : ∀ x ∈ iePairs psS psB, 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 := by
    intro x hx
    obtain ⟨_, hdvd, _⟩ := hpairs_props x hx
    have hpos_prod : 0 < x.2.1 * x.2.2 :=
      Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos (listProd_pos hprB) (listProd_pos hprS))
    exact ⟨Nat.pos_of_mul_pos_right hpos_prod, Nat.pos_of_mul_pos_left hpos_prod⟩
  have hbase_f1 : base.filter (fun (_, d1, _) => decide (d1 = 1)) = [(1, 1, 1)] := by
    cases psS with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | nil =>
        have hp2 : 2 ≤ p := (hprS p (List.Mem.head _)).1
        simp [base, ieSingle, show p ≠ 1 by omega]
      | cons _ _ => simp at hS_len
  have hbase_f2 : base.filter (fun (_, _, d2) => decide (d2 = 1)) = base := by
    have : ∀ (L : List (Int × Nat)), (L.map (fun (s, d) => (s, d, 1))).filter (fun (_, _, d2) => decide (d2 = 1)) =
        L.map (fun (s, d) => (s, d, 1)) := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ih => rcases x with ⟨s, d⟩; simp only [List.map_cons, List.filter_cons, decide_true, ↓reduceIte, ih]
    exact this (ieSingle psS)
  have hbase_fb : base.filter (fun (_, d1, d2) => decide (d1 = 1 ∧ d2 = 1)) = [(1, 1, 1)] := by
    cases psS with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | nil =>
        have hp2 : 2 ≤ p := (hprS p (List.Mem.head _)).1
        simp [base, ieSingle, show p ≠ 1 by omega]
      | cons _ _ => simp at hS_len
  have hbase_map_d1 : (base.filter (fun (_, _, d2) => decide (d2 = 1))).map (fun (s, d1, _) => (s, d1)) = ieSingle psS := by
    rw [hbase_f2]; dsimp only [base]; rw [List.map_map]
    generalize ieSingle psS = L
    induction L with
    | nil => rfl
    | cons x xs ih => rcases x with ⟨s, d⟩; exact congrArg (List.cons (s, d)) ih
  have hcop_B_S : ∀ p ∈ psB, ∀ x ∈ ieSingle psS, Nat.Coprime p x.2 := by
    intro p hp x hx
    have hpr_p : IsPrime p := hprB p hp
    have hcop_pS : Nat.Coprime p (listProd psS) := prime_coprime_listProd hpr_p hprS (fun h => hdisj_SB p h hp)
    exact Nat.Coprime.coprime_dvd_right (ieSingle_dvd x hx) hcop_pS
  have hind : ∀ r ∈ interval a L,
      (if (∃ p ∈ psS ++ psB, p ∣ r) ∧ (∃ p ∈ psB, (3 * r) % p = t % p) then (1 : Int) else 0) =
      intSum ((ieAnd psS psB).map (fun (s, d1, d2) =>
        s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0))) := by
    intro r hr
    unfold ieAnd
    rw [intSum_four_way_split (iePairs psS psB) _ hpairs_pos]
    unfold iePairs
    rw [iePairsAux_filter_d1 psB base hge2_B hbase_pos,
        iePairsAux_filter_d2 psB base hge2_B hbase_pos,
        iePairsAux_filter_both1 psB base hge2_B hbase_pos,
        hbase_f1, hbase_map_d1, hbase_fb]
    have hp4 : intSum ([(1, 1, 1)].map (fun (s, d1, d2) =>
        s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0))) = 1 := by
      simp [intSum, Nat.mod_one]
    have hmap11 : ([(1, 1, 1)] : List (Int × Nat × Nat)).map (fun (s, _, d2) => (s, d2)) = [(1, 1)] := rfl
    rw [hmap11]
    have hp2 : intSum (((ieSingleAux psB [(1, 1)]).map
        (fun (s, d2) => (s, 1, d2))).map (fun (s, d1, d2) =>
        s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0))) =
        if (∀ p ∈ psB, (3 * r) % p ≠ t % p) then (1 : Int) else 0 := by
      rw [List.map_map]
      have hcongr : intSum ((ieSingleAux psB [(1, 1)]).map ((fun (s, d1, d2) =>
          s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0)) ∘ (fun (s, d2) => (s, 1, d2)))) =
          intSum ((ieSingleAux psB [(1, 1)]).map (fun (s, d) =>
          s * (if (3 * r) % d = (if 3 = 1 then 0 else t % d) then (1 : Int) else 0))) := by
        apply intSum_map_congr; intro ⟨s, d⟩ _; simp [Nat.mod_one]
      rw [hcongr, ieSingleAux_ind psB [(1, 1)] hprB hndB (fun p _ x hx => by simp at hx; rw [hx]; exact Nat.coprime_one_right p) 3 (Or.inr rfl) t]
      simp [intSum, Nat.mod_one]
    have hp3 : intSum (((ieSingleAux psB (ieSingle psS)).map (fun (s, d1) => (s, d1, 1))).map
        (fun (s, d1, d2) => s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0))) =
        if (∀ p ∈ psS ++ psB, ¬ p ∣ r) then (1 : Int) else 0 := by
      rw [List.map_map]
      have hcongr : intSum ((ieSingleAux psB (ieSingle psS)).map ((fun (s, d1, d2) =>
          s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0)) ∘ (fun (s, d1) => (s, d1, 1)))) =
          intSum ((ieSingleAux psB (ieSingle psS)).map (fun (s, d) =>
          s * (if (1 * r) % d = (if 1 = 1 then 0 else t % d) then (1 : Int) else 0))) := by
        apply intSum_map_congr; intro ⟨s, d⟩ _; simp [Nat.mod_one]
      rw [hcongr, ieSingleAux_ind psB (ieSingle psS) hprB hndB hcop_B_S 1 (Or.inl rfl) t]
      have hbase_ind : intSum ((ieSingle psS).map (fun (s, d) =>
          s * (if (1 * r) % d = (if 1 = 1 then 0 else t % d) then (1 : Int) else 0))) =
          if (∀ p ∈ psS, ¬ p ∣ r) then (1 : Int) else 0 := by
        have h1 := ieSingle_ind (r := r) psS hprS hndS
        rw [← h1]; apply intSum_map_congr; intro ⟨s, d⟩ _; simp
      rw [hbase_ind]
      simp only [↓reduceIte, Nat.one_mul]
      by_cases hA : ∀ p ∈ psS, ¬ p ∣ r <;> by_cases hB : ∀ p ∈ psB, r % p ≠ 0
      · have hall : ∀ p ∈ psS ++ psB, ¬ p ∣ r := by
          intro p hp; rcases List.mem_append.mp hp with h1 | h2
          · exact hA p h1
          · intro hd; exact hB p h2 (Nat.mod_eq_zero_of_dvd hd)
        rw [ite_true_eq hB, ite_true_eq hA, ite_true_eq hall]; decide
      · have hnot : ¬ (∀ p ∈ psS ++ psB, ¬ p ∣ r) := by
          intro hall; apply hB; intro p hp hmod
          exact hall p (List.mem_append.mpr (Or.inr hp)) (Nat.dvd_of_mod_eq_zero hmod)
        rw [ite_false_eq hB, ite_false_eq hnot]; exact Int.zero_mul _
      · have hnot : ¬ (∀ p ∈ psS ++ psB, ¬ p ∣ r) := by
          intro hall; apply hA; intro p hp; exact hall p (List.mem_append.mpr (Or.inl hp))
        rw [ite_false_eq hA, ite_false_eq hnot]; exact Int.mul_zero _
      · have hnot : ¬ (∀ p ∈ psS ++ psB, ¬ p ∣ r) := by
          intro hall; apply hA; intro p hp; exact hall p (List.mem_append.mpr (Or.inl hp))
        rw [ite_false_eq hB, ite_false_eq hnot]; exact Int.zero_mul _
    have hp1 : intSum ((iePairsAux psB base).map (fun (s, d1, d2) =>
        s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0))) =
        (if (∀ p ∈ psB, r % p ≠ 0 ∧ (3 * r) % p ≠ t % p) then (1 : Int) else 0) *
        (if (∀ p ∈ psS, ¬ p ∣ r) then (1 : Int) else 0) := by
      have hcop_B_base : ∀ p ∈ psB, ∀ x ∈ base, Nat.Coprime p x.2.1 ∧ Nat.Coprime p x.2.2 := by
        intro p hp x hx
        simp only [base, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        exact ⟨hcop_B_S p hp y hy, Nat.coprime_one_right p⟩
      rw [iePairsAux_sum_split r t hprB hndB hcop_B_base (hdisj_rt r hr)]
      congr 1
      dsimp only [base]; rw [List.map_map]
      have h1 := ieSingle_ind (r := r) psS hprS hndS
      rw [← h1]; apply intSum_map_congr; intro ⟨s, d⟩ _; simp [Nat.mod_one]
    dsimp only [base] at hp1; rw [hp1]; rw [hp2]; rw [hp3]; rw [hp4]
    by_cases hE1 : ∃ p ∈ psS ++ psB, p ∣ r <;> by_cases hE2 : ∃ p ∈ psB, (3 * r) % p = t % p
    · have hn1 : ¬ (∀ p ∈ psS ++ psB, ¬ p ∣ r) := by rcases hE1 with ⟨p, hp, hd⟩; exact fun h => h p hp hd
      have hn2 : ¬ (∀ p ∈ psB, (3 * r) % p ≠ t % p) := by rcases hE2 with ⟨p, hp, hm⟩; exact fun h => h p hp hm
      have hn12 : ¬ (∀ p ∈ psB, r % p ≠ 0 ∧ (3 * r) % p ≠ t % p) := by rcases hE2 with ⟨p, hp, hm⟩; exact fun h => (h p hp).2 hm
      rw [ite_true_eq ⟨hE1, hE2⟩, ite_false_eq hn12, ite_false_eq hn2, ite_false_eq hn1, Int.zero_mul]; omega
    · have ha2 : ∀ p ∈ psB, (3 * r) % p ≠ t % p := fun p hp hm => hE2 ⟨p, hp, hm⟩
      have hn1 : ¬ (∀ p ∈ psS ++ psB, ¬ p ∣ r) := by rcases hE1 with ⟨p, hp, hd⟩; exact fun h => h p hp hd
      have hn12 : (if (∀ p ∈ psB, r % p ≠ 0 ∧ (3 * r) % p ≠ t % p) then (1 : Int) else 0) *
          (if (∀ p ∈ psS, ¬ p ∣ r) then (1 : Int) else 0) = 0 := by
        rcases hE1 with ⟨p, hp, hd⟩
        rcases List.mem_append.mp hp with hS | hB
        · have hnotS : ¬ (∀ q ∈ psS, ¬ q ∣ r) := fun h => h p hS hd
          rw [ite_false_eq hnotS]; exact Int.mul_zero _
        · have hnotB : ¬ (∀ q ∈ psB, r % q ≠ 0 ∧ (3 * r) % q ≠ t % q) := fun h => (h p hB).1 (Nat.mod_eq_zero_of_dvd hd)
          rw [ite_false_eq hnotB]; exact Int.zero_mul _
      rw [ite_false_eq (fun h => hE2 h.2), hn12, ite_true_eq ha2, ite_false_eq hn1]; omega
    · have ha1 : ∀ p ∈ psS ++ psB, ¬ p ∣ r := fun p hp hd => hE1 ⟨p, hp, hd⟩
      have hn2 : ¬ (∀ p ∈ psB, (3 * r) % p ≠ t % p) := by rcases hE2 with ⟨p, hp, hm⟩; exact fun h => h p hp hm
      have hn12 : ¬ (∀ p ∈ psB, r % p ≠ 0 ∧ (3 * r) % p ≠ t % p) := by rcases hE2 with ⟨p, hp, hm⟩; exact fun h => (h p hp).2 hm
      rw [ite_false_eq (fun h => hE1 h.1), ite_false_eq hn12, ite_false_eq hn2, ite_true_eq ha1, Int.zero_mul]; omega
    · have ha1 : ∀ p ∈ psS ++ psB, ¬ p ∣ r := fun p hp hd => hE1 ⟨p, hp, hd⟩
      have ha2 : ∀ p ∈ psB, (3 * r) % p ≠ t % p := fun p hp hm => hE2 ⟨p, hp, hm⟩
      have haS : ∀ p ∈ psS, ¬ p ∣ r := fun p hp => ha1 p (List.mem_append.mpr (Or.inl hp))
      have haB : ∀ p ∈ psB, r % p ≠ 0 ∧ (3 * r) % p ≠ t % p := fun p hp =>
        ⟨fun hm => ha1 p (List.mem_append.mpr (Or.inr hp)) (Nat.dvd_of_mod_eq_zero hm), ha2 p hp⟩
      rw [ite_false_eq (fun h => hE1 h.1), ite_true_eq haB, ite_true_eq haS, ite_true_eq ha2, ite_true_eq ha1, Int.one_mul]; omega
  have hdens : intSum ((ieAnd psS psB).map (fun (s, d1, d2) => s * ((M / (d1 * d2) : Nat) : Int))) =
      (M : Int) - (listPhi psS : Int) * (listPhi psB : Int)
                - (listProd psS : Int) * (listPhi psB : Int)
                + (listPhi psS : Int) * (listPsi psB : Int) := by
    unfold ieAnd
    rw [intSum_four_way_split (iePairs psS psB) _ hpairs_pos]
    unfold iePairs
    rw [iePairsAux_filter_d1 psB base hge2_B hbase_pos,
        iePairsAux_filter_d2 psB base hge2_B hbase_pos,
        iePairsAux_filter_both1 psB base hge2_B hbase_pos,
        hbase_f1, hbase_map_d1, hbase_fb]
    have hd4 : intSum ([(1, 1, 1)].map (fun (s, d1, d2) => s * ((M / (d1 * d2) : Nat) : Int))) = (M : Int) := by
      simp [intSum]
    have hmap11 : ([(1, 1, 1)] : List (Int × Nat × Nat)).map (fun (s, _, d2) => (s, d2)) = [(1, 1)] := rfl
    rw [hmap11]
    have hd2 : intSum (((ieSingleAux psB [(1, 1)]).map
        (fun (s, d2) => (s, 1, d2))).map (fun (s, d1, d2) => s * ((M / (d1 * d2) : Nat) : Int))) =
        (listProd psS : Int) * (listPhi psB : Int) := by
      rw [List.map_map]
      have hcongr : intSum ((ieSingleAux psB [(1, 1)]).map ((fun (s, d1, d2) => s * ((M / (d1 * d2) : Nat) : Int)) ∘
          (fun (s, d2) => (s, 1, d2)))) =
          intSum ((ieSingleAux psB [(1, 1)]).map (fun (s, d) => s * ((M / d : Nat) : Int))) := by
        apply intSum_map_congr; intro ⟨s, d⟩ _; simp
      rw [hcongr, ieSingleAux_density hM_pos hprB (fun x hx => by
        simp at hx; rw [hx, Nat.one_mul, ← hM]; exact Nat.dvd_mul_left _ _)]
      simp only [List.map_cons, List.map_nil, intSum, Int.add_zero, Nat.one_mul, Int.one_mul]
      rw [← hM, Nat.mul_div_cancel _ (listProd_pos hprB), Int.mul_comm]
    have hd3 : intSum (((ieSingleAux psB (ieSingle psS)).map (fun (s, d1) => (s, d1, 1))).map
        (fun (s, d1, d2) => s * ((M / (d1 * d2) : Nat) : Int))) =
        (listPhi psS : Int) * (listPhi psB : Int) := by
      rw [List.map_map]
      have hcongr : intSum ((ieSingleAux psB (ieSingle psS)).map ((fun (s, d1, d2) => s * ((M / (d1 * d2) : Nat) : Int)) ∘
          (fun (s, d1) => (s, d1, 1)))) =
          intSum ((ieSingleAux psB (ieSingle psS)).map (fun (s, d) => s * ((M / d : Nat) : Int))) := by
        apply intSum_map_congr; intro ⟨s, d⟩ _; simp
      rw [hcongr, ieSingleAux_density hM_pos hprB (fun x hx => by
        rw [← hM]; exact Nat.mul_dvd_mul_right (ieSingle_dvd x hx) _)]
      have hbase_d : intSum ((ieSingle psS).map (fun (s, d) => s * ((M / (d * listProd psB) : Nat) : Int))) =
          (listPhi psS : Int) := by
        have h1 := ieSingle_density psS (listProd psS) hprS (Nat.dvd_refl _)
        rw [Nat.div_self (listProd_pos hprS), Nat.one_mul] at h1
        rw [← h1]; apply intSum_map_congr; intro ⟨s, d⟩ _
        dsimp only
        rw [← hM, Nat.mul_div_mul_right _ _ (listProd_pos hprB)]
      rw [hbase_d, Int.mul_comm]
    have hd1 : intSum ((iePairsAux psB base).map (fun (s, d1, d2) => s * ((M / (d1 * d2) : Nat) : Int))) =
        (listPhi psS : Int) * (listPsi psB : Int) := by
      rw [iePairsAux_density hM_pos hprB (fun x hx => by
        obtain ⟨_, hd, _⟩ := hbase_props x hx; rw [← hM]; exact Nat.mul_dvd_mul_right hd _)]
      have hbase_d : intSum (base.map (fun (s, d1, d2) => s * ((M / (d1 * d2 * listProd psB) : Nat) : Int))) =
          (listPhi psS : Int) := by
        dsimp only [base]; rw [List.map_map]
        have h1 := ieSingle_density psS (listProd psS) hprS (Nat.dvd_refl _)
        rw [Nat.div_self (listProd_pos hprS), Nat.one_mul] at h1
        rw [← h1]; apply intSum_map_congr; intro ⟨s, d⟩ _
        dsimp only [Function.comp]
        rw [Nat.mul_one, ← hM, Nat.mul_div_mul_right _ _ (listProd_pos hprB)]
      rw [hbase_d, Int.mul_comm]
    dsimp only [base] at hd1; rw [hd1, hd2, hd3, hd4]; omega
  have hcnt_swap : (cnt : Int) = intSum ((ieAnd psS psB).map (fun (s, d1, d2) =>
      s * (((interval a L).filter (fun r => decide (r % d1 = 0 ∧ (3 * r) % d2 = t % d2))).length : Int))) := by
    dsimp only [cnt]
    rw [intSum_filter_indicator]
    have hcongr : intSum ((interval a L).map (fun r =>
        if decide ((∃ p ∈ psS ++ psB, p ∣ r) ∧ (∃ p ∈ psB, (3 * r) % p = t % p)) then (1 : Int) else 0)) =
        intSum ((interval a L).map (fun r => intSum ((ieAnd psS psB).map (fun (s, d1, d2) =>
          s * (if r % d1 = 0 ∧ (3 * r) % d2 = t % d2 then (1 : Int) else 0))))) := by
      apply intSum_map_congr; intro r hr; rw [← hind r hr]
      by_cases h : (∃ p ∈ psS ++ psB, p ∣ r) ∧ (∃ p ∈ psB, (3 * r) % p = t % p)
      · rw [decide_eq_true h, ite_true_eq rfl, ite_true_eq h]
      · rw [decide_eq_false h, ite_false_eq Bool.false_ne_true, ite_false_eq h]
    rw [hcongr, intSum_swap]
    apply intSum_map_congr; intro ⟨s, d1, d2⟩ _
    dsimp only; rw [intSum_map_mul_left, intSum_filter_indicator]; congr 1; apply intSum_map_congr; intro r _; simp
  have hM_mul : (M : Int) * (cnt : Int) = intSum ((ieAnd psS psB).map (fun (s, d1, d2) =>
      s * ((M : Int) * (((interval a L).filter (fun r => decide (r % d1 = 0 ∧ (3 * r) % d2 = t % d2))).length : Int)))) := by
    rw [hcnt_swap, ← intSum_map_mul_left]
    apply intSum_map_congr; intro ⟨s, d1, d2⟩ _; rw [Int.mul_left_comm]
  have hdens_L : (L : Int) * ((M : Int) - (listPhi psS : Int) * (listPhi psB : Int)
      - (listProd psS : Int) * (listPhi psB : Int) + (listPhi psS : Int) * (listPsi psB : Int)) =
      intSum ((ieAnd psS psB).map (fun (s, d1, d2) => s * ((L : Int) * ((M / (d1 * d2) : Nat) : Int)))) := by
    rw [← hdens, ← intSum_map_mul_left]
    apply intSum_map_congr; intro ⟨s, d1, d2⟩ _; rw [Int.mul_left_comm]
  have h3p : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
    have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with ⟨k, hk⟩
    rcases hc with rfl | rfl | rfl | rfl <;> omega⟩
  have hcop3_B : Nat.Coprime 3 (listProd psB) := by
    apply prime_coprime_listProd h3p hprB
    intro hmem; exact hno3_B 3 hmem rfl
  have hbase_d2_1 : ∀ x ∈ base, x.2.2 ∣ 1 := by
    intro x hx; simp only [base, List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; exact Nat.dvd_refl 1
  have hle := intSum_map_le (L := ieAnd psS psB)
    (f := fun (s, d1, d2) => s * ((M : Int) * (((interval a L).filter (fun r => decide (r % d1 = 0 ∧ (3 * r) % d2 = t % d2))).length : Int)))
    (g := fun (s, d1, d2) => s * ((L : Int) * ((M / (d1 * d2) : Nat) : Int)) + (M : Int))
    (fun ⟨s, d1, d2⟩ hm => by
      have hm_p : (s, d1, d2) ∈ iePairs psS psB := (List.mem_filter.mp hm).1
      obtain ⟨hcop12, hdvd_prod, hsign⟩ := hpairs_props (s, d1, d2) hm_p
      have hd1_pos : 0 < d1 := (hpairs_pos (s, d1, d2) hm_p).1
      have hd2_pos : 0 < d2 := (hpairs_pos (s, d1, d2) hm_p).2
      have hdvd_M : d1 * d2 ∣ M := by rw [← hM, Nat.mul_comm (listProd psS) (listProd psB)]; exact hdvd_prod
      have hd2_dvd_B : d2 ∣ listProd psB := by
        have := iePairsAux_d2_dvd hbase_d2_1 (s, d1, d2) hm_p
        rw [Nat.mul_one] at this; exact this
      have hcop32 : Nat.Coprime 3 d2 := Nat.Coprime.coprime_dvd_right hd2_dvd_B hcop3_B
      obtain ⟨hb1, hb2⟩ := mul_count_crt_bounds (M := M) (a := a) (L := L) (t := t) hd1_pos hd2_pos hdvd_M hcop12 hcop32
      rcases hsign with hs | hs
      · dsimp only at hs ⊢; rw [hs]; omega
      · dsimp only at hs ⊢; rw [hs]; omega)
  rw [intSum_map_add, intSum_map_const, ← hdens_L, ← hM_mul] at hle
  exact hle


-- --- Modular Inverse Injection & Interval Partition ---

private theorem inv_mod_exists {u P m : Nat} (hP : IsPrime P) (hcopu : Nat.Coprime P u)
    (hm1 : 1 ≤ m) (hmP : m < P) :
    ∃ r : Nat, 1 ≤ r ∧ r < P ∧ P ∣ u + m * r := by
  have hndvd_m : ¬ P ∣ m := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  have hcopm : Nat.Coprime m P := (prime_not_dvd_imp_coprime hP hndvd_m).symm
  obtain ⟨x, y, hbez⟩ := bezout_int m P
  rw [hcopm.gcd_eq_one] at hbez
  have hP_pos : (0 : Int) < (P : Int) := by have := hP.1; omega
  let z : Int := (-(u : Int) * x) % (P : Int)
  have hz_nn : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have hz_lt : z < (P : Int) := Int.emod_lt_of_pos _ hP_pos
  let r : Nat := z.toNat
  have hr_eq : (r : Int) = z := Int.toNat_of_nonneg hz_nn
  have hr_lt : r < P := by omega
  have hdiv_z : (P : Int) ∣ (-(u : Int) * x - z) := by
    refine ⟨(-(u : Int) * x) / (P : Int), ?_⟩
    have hdm := Int.emod_def (-(u : Int) * x) (P : Int)
    dsimp only [z]; omega
  obtain ⟨q, hq⟩ := hdiv_z
  have hdvd_int : (P : Int) ∣ ((u + m * r : Nat) : Int) := by
    refine ⟨(u : Int) * y - (m : Int) * q, ?_⟩
    have h1 : (m : Int) * (r : Int) = (m : Int) * (-(u : Int) * x) - (m : Int) * ((P : Int) * q) := by
      rw [hr_eq]; have : z = -(u : Int) * x - (P : Int) * q := by omega
      rw [this, Int.mul_sub]
    have h2 : (u : Int) + (m : Int) * (-(u : Int) * x) = (u : Int) * ((P : Int) * y) := by
      have hmx : (m : Int) * x = 1 - (P : Int) * y := by omega
      have : (m : Int) * (-(u : Int) * x) = -(u : Int) * ((m : Int) * x) :=
        Int.mul_left_comm (m : Int) (-(u : Int)) x
      rw [this, hmx, Int.mul_sub, Int.mul_one, Int.neg_mul]; omega
    have h3 : ((u + m * r : Nat) : Int) = (u : Int) + (m : Int) * (r : Int) := by omega
    rw [h3, h1]
    have h4 : (u : Int) + ((m : Int) * (-(u : Int) * x) - (m : Int) * ((P : Int) * q)) =
        ((u : Int) + (m : Int) * (-(u : Int) * x)) - (m : Int) * ((P : Int) * q) := by omega
    rw [h4, h2, Int.mul_sub, Int.mul_left_comm (P : Int) (u : Int) y,
        Int.mul_left_comm (P : Int) (m : Int) q]
  have hdvd_nat : P ∣ u + m * r := dvd_nat_of_dvd_int hdvd_int
  have hr1 : 1 ≤ r := by
    by_cases hr0 : r = 0
    · exfalso; rw [hr0, Nat.mul_zero, Nat.add_zero] at hdvd_nat
      have h1 : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hdvd_nat
      rw [hcopu.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by omega) h1; have := hP.1; omega
    · omega
  exact ⟨r, hr1, hr_lt, hdvd_nat⟩

private theorem inv_mod_unique {u P m1 m2 r : Nat} (hP : IsPrime P)
    (hm1P : m1 < P) (hm2P : m2 < P) (hr1 : 1 ≤ r) (hrP : r < P)
    (h1 : P ∣ u + m1 * r) (h2 : P ∣ u + m2 * r) : m1 = m2 := by
  have hndvd_r : ¬ P ∣ r := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  have hcopr : Nat.Coprime P r := prime_not_dvd_imp_coprime hP hndvd_r
  have hsub : ∀ {a b : Nat}, b ≤ a → a < P → P ∣ u + a * r → P ∣ u + b * r → a = b := by
    intro a b hba haP ha hb
    have hd : P ∣ (u + a * r) - (u + b * r) := Nat.dvd_sub ha hb
    have heq : (u + a * r) - (u + b * r) = (a - b) * r := by
      rw [Nat.add_sub_add_left, Nat.sub_mul]
    rw [heq] at hd
    have hPab : P ∣ a - b := coprime_dvd_of_dvd_mul hcopr (by rw [Nat.mul_comm]; exact hd)
    by_cases h0 : a - b = 0
    · omega
    · have := Nat.le_of_dvd (by omega) hPab; omega
  by_cases hle : m2 ≤ m1
  · exact hsub hle hm1P h1 h2
  · exact (hsub (by omega) hm2P h2 h1).symm

private theorem dirty_inv_props {u P m r : Nat} {g : Nat → Bool}
    (hvc : ValidColoring u g) (hP : IsMinDirty u g P) (hP_prime : IsPrime P)
    (hP3 : 3 < P) (hP2 : P * P ≤ u)
    (hm1 : 1 ≤ m) (hmP : m < P) (hcopm : Nat.Coprime m u)
    (hr1 : 1 ≤ r) (hrP : r < P) (hdvd : P ∣ u + m * r) :
    ¬ Nat.Coprime r u ∧ ¬ Nat.Coprime ((3 * r) % P) u := by
  have hPu : P < u := hP.1.1.2.1
  have hgm : g m = true := by
    cases h : g m
    · exfalso; have := hP.2 m ⟨⟨hm1, Nat.lt_trans hmP hPu, hcopm⟩, h⟩; omega
    · rfl
  have hmr_lt_u : m * r < u := by
    have h1 : m * r < P * P := Nat.mul_lt_mul_of_lt_of_lt hmP hrP
    omega
  have hg_mr_false : g (m * r) = false := by
    cases h : g (m * r)
    · rfl
    · exfalso
      have hlt : m * r + 1 * u < 4 * u := by omega
      have hgu : g (m * r + 1 * u) = true := by rw [g_add_mul_u hvc (Nat.mul_pos hm1 hr1) hlt]; exact h
      rw [Nat.one_mul, Nat.add_comm] at hgu
      have hgP : g P = true := hvc.dvd_clean P (u + m * r) (by omega) hdvd (by omega) hgu
      rw [hP.1.2] at hgP; exact absurd hgP (by decide)
  have hncop_r : ¬ Nat.Coprime r u := by
    intro hcopr
    have hgr : g r = true := by
      cases h : g r
      · exfalso; have := hP.2 r ⟨⟨hr1, Nat.lt_trans hrP hPu, hcopr⟩, h⟩; omega
      · rfl
    have hgmr : g (m * r) = true := hvc.mul_clean m r hm1 hr1 (by omega) hgm hgr
    rw [hg_mr_false] at hgmr; exact absurd hgmr (by decide)
  let r' := (3 * r) % P
  let k := (3 * r) / P
  have hr'_lt : r' < P := Nat.mod_lt _ (by omega)
  have hr'_pos : 1 ≤ r' := by
    by_cases h0 : r' = 0
    · exfalso
      have hP3r : P ∣ 3 * r := Nat.dvd_of_mod_eq_zero h0
      rcases prime_dvd_mul hP_prime hP3r with h3 | hr
      · have := Nat.le_of_dvd (by omega) h3; omega
      · have := Nat.le_of_dvd (by omega) hr; omega
    · omega
  have h3r_eq : 3 * r = P * k + r' := (Nat.div_add_mod (3 * r) P).symm
  have hdvd3 : P ∣ 3 * u + m * r' := by
    have h3 : P ∣ 3 * (u + m * r) := Nat.dvd_trans hdvd (Nat.dvd_mul_left _ 3)
    have hrew : 3 * (u + m * r) = (3 * u + m * r') + P * (m * k) := by
      have h1 : 3 * (m * r) = m * (3 * r) := by rw [Nat.mul_left_comm]
      rw [Nat.mul_add, h1, h3r_eq, Nat.mul_add, Nat.mul_left_comm m P k]
      omega
    rw [hrew] at h3
    exact (Nat.dvd_add_left (Nat.dvd_mul_right P (m * k))).mp h3
  have hmr'_lt_u : m * r' < u := by
    have h1 : m * r' < P * P := Nat.mul_lt_mul_of_lt_of_lt hmP hr'_lt
    omega
  have hg_mr'_false : g (m * r') = false := by
    cases h : g (m * r')
    · rfl
    · exfalso
      have hlt : m * r' + 3 * u < 4 * u := by omega
      have hgu : g (m * r' + 3 * u) = true := by rw [g_add_mul_u hvc (Nat.mul_pos hm1 hr'_pos) hlt]; exact h
      rw [Nat.add_comm] at hgu
      have hgP : g P = true := hvc.dvd_clean P (3 * u + m * r') (by omega) hdvd3 (by omega) hgu
      rw [hP.1.2] at hgP; exact absurd hgP (by decide)
  have hncop_r' : ¬ Nat.Coprime r' u := by
    intro hcopr'
    have hgr' : g r' = true := by
      cases h : g r'
      · exfalso; have := hP.2 r' ⟨⟨hr'_pos, Nat.lt_trans hr'_lt hPu, hcopr'⟩, h⟩; omega
      · rfl
    have hgmr' : g (m * r') = true := hvc.mul_clean m r' hm1 hr'_pos (by omega) hgm hgr'
    rw [hg_mr'_false] at hgmr'; exact absurd hgmr' (by decide)
  exact ⟨hncop_r, hncop_r'⟩


private theorem coprime_u_iff_coprime_listProd {ps : List Nat} {u x : Nat}
    (hpr : ∀ p ∈ ps, IsPrime p)
    (hprim : ∀ p, IsPrime p → (p ∣ u ↔ p ∈ ps))
    (hu : 1 ≤ u) :
    Nat.Coprime x u ↔ ∀ p ∈ ps, ¬ p ∣ x := by
  constructor
  · intro hcop p hp hpx
    have hpu : p ∣ u := (hprim p (hpr p hp)).mpr hp
    have h1 : p ∣ Nat.gcd x u := Nat.dvd_gcd hpx hpu
    rw [hcop.gcd_eq_one] at h1
    have := Nat.le_of_dvd (by omega) h1; have := (hpr p hp).1; omega
  · intro hall
    by_cases hc : Nat.Coprime x u
    · exact hc
    · exfalso
      obtain ⟨p, hp, hpx, hpu⟩ := (not_coprime_iff_exists_prime_dvd hu).mp hc
      exact hall p ((hprim p hp).mp hpu) hpx

private theorem not_coprime_u_iff_exists_dvd {ps : List Nat} {u x : Nat}
    (hpr : ∀ p ∈ ps, IsPrime p)
    (hprim : ∀ p, IsPrime p → (p ∣ u ↔ p ∈ ps))
    (hu : 1 ≤ u) :
    ¬ Nat.Coprime x u ↔ ∃ p ∈ ps, p ∣ x := by
  rw [coprime_u_iff_coprime_listProd hpr hprim hu]
  constructor
  · intro h
    exact Classical.byContradiction fun hne => h (fun p hp hd => hne ⟨p, hp, hd⟩)
  · rintro ⟨p, hp, hd⟩ hall; exact hall p hp hd

private theorem listPhi_le_listProd {ps : List Nat} (hpr : ∀ p ∈ ps, IsPrime p) :
    listPhi ps ≤ listProd ps := by
  induction ps with
  | nil => simp [listPhi, listProd]
  | cons p rest ih =>
    simp only [listPhi, listProd]
    exact Nat.mul_le_mul (by omega) (ih (fun q hq => hpr q (List.Mem.tail _ hq)))

private theorem listPsi_le_listPhi {ps : List Nat} (hpr : ∀ p ∈ ps, IsPrime p) :
    listPsi ps ≤ listPhi ps := by
  induction ps with
  | nil => simp [listPsi, listPhi]
  | cons p rest ih =>
    simp only [listPsi, listPhi]
    exact Nat.mul_le_mul (by omega) (ih (fun q hq => hpr q (List.Mem.tail _ hq)))

private theorem filter_length_le_of_imp {α : Type} (L : List α) (f g : α → Bool)
    (himp : ∀ x ∈ L, f x = true → g x = true) :
    (L.filter f).length ≤ (L.filter g).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => himp y (List.Mem.tail _ hy))
    rw [List.filter_cons, List.filter_cons]
    cases hf : f x
    · cases g x <;> simp <;> omega
    · rw [himp x (List.Mem.head _) hf]; simp; omega

private theorem mod_eq_sub_of_range {a P t : Nat} (h1 : t ≤ a) (h2 : a < t + P) (ht : P ∣ t) :
    a % P = a - t := by
  obtain ⟨k, hk⟩ := ht
  have heq : a = (a - t) + P * k := by omega
  conv => lhs; rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem regime1_density_core
    {u P : Nat} {g : Nat → Bool} {psS psB : List Nat}
    (hvc : ValidColoring u g) (hP : IsMinDirty u g P) (hP3 : 3 < P) (hP2 : P * P ≤ u)
    (hprS : ∀ p ∈ psS, IsPrime p) (hndS : NoDup psS)
    (hprB : ∀ p ∈ psB, IsPrime p) (hndB : NoDup psB)
    (hdisj_SB : ∀ p ∈ psS, p ∉ psB)
    (hno2_B : ∀ p ∈ psB, p ≠ 2)
    (hno3_B : ∀ p ∈ psB, p ≠ 3)
    (hS_only3 : ∀ p ∈ psS, p = 3)
    (hS_len : psS.length ≤ 1)
    (hprim : ∀ p, IsPrime p → (p ∣ u ↔ p ∈ psS ++ psB))
    (hu : 1 ≤ u) :
    let M := listProd psS * listProd psB
    let phiM := listPhi psS * listPhi psB
    let d0 : Int := (M : Int) - (phiM : Int)
    let d12 : Int := (M : Int) - (phiM : Int) - (listProd psS : Int) * (listPhi psB : Int) +
                     (listPhi psS : Int) * (listPsi psB : Int)
    ((P - 1 : Nat) : Int) * (3 * (phiM : Int) - d0 - 2 * d12) ≤
      3 * (2 * ((ieSingle (psS ++ psB)).length : Int) + 2 * ((ieAnd psS psB).length : Int)) * (M : Int) := by
  intro M phiM d0 d12
  have hP_prime : IsPrime P := min_dirty_prime hvc hP
  have hprAll : ∀ p ∈ psS ++ psB, IsPrime p := by
    intro p hp; rcases List.mem_append.mp hp with h | h; exact hprS p h; exact hprB p h
  have hndAll : NoDup (psS ++ psB) := by
    have happ : ∀ (l1 l2 : List Nat), NoDup l1 → NoDup l2 → (∀ x ∈ l1, x ∉ l2) → NoDup (l1 ++ l2) := by
      intro l1 l2 hl1 hl2 hd
      induction l1 with
      | nil => exact hl2
      | cons x xs ih =>
        refine ⟨fun hm => ?_, ih hl1.2 (fun y hy => hd y (List.Mem.tail _ hy))⟩
        rcases List.mem_append.mp hm with h1 | h2
        · exact hl1.1 h1
        · exact hd x (List.Mem.head _) h2
    exact happ psS psB hndS hndB hdisj_SB
  have hM_all : listProd (psS ++ psB) = M := by
    have hprod_app : ∀ (l1 l2 : List Nat), listProd (l1 ++ l2) = listProd l1 * listProd l2 := by
      intro l1 l2; induction l1 with
      | nil => simp [listProd]
      | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]
    exact hprod_app psS psB
  have hphi_all : listPhi (psS ++ psB) = phiM := by
    have hphi_app : ∀ (l1 l2 : List Nat), listPhi (l1 ++ l2) = listPhi l1 * listPhi l2 := by
      intro l1 l2; induction l1 with
      | nil => simp [listPhi]
      | cons x xs ih => simp [listPhi, ih, Nat.mul_assoc]
    exact hphi_app psS psB
  let A := (interval 0 (P - 1)).filter (fun m => decide (∀ p ∈ psS ++ psB, ¬ p ∣ m))
  let B13 := (interval 0 (P - 1)).filter (fun r => decide (¬ Nat.Coprime r u ∧ ¬ Nat.Coprime ((3 * r) % P) u))
  have hA_le_B13 : A.length ≤ B13.length := by
    have hndA : NoDup A := noDup_filter _ (noDup_interval 0 (P - 1))
    have hex : ∀ m ∈ A, ∃ r ∈ B13, P ∣ u + m * r := by
      intro m hm
      have h1 := List.mem_filter.mp hm
      have hm_ivl := mem_interval.mp h1.1
      have hm_all : ∀ p ∈ psS ++ psB, ¬ p ∣ m := of_decide_eq_true h1.2
      have hcopm : Nat.Coprime m u := (coprime_u_iff_coprime_listProd hprAll hprim hu).mpr hm_all
      obtain ⟨r, hr1, hrP, hdvd⟩ := inv_mod_exists (m := m) hP_prime hP.1.1.2.2 (by omega) (by omega)
      have hprops := dirty_inv_props hvc hP hP_prime hP3 hP2 (by omega) (by omega) hcopm hr1 hrP hdvd
      refine ⟨r, List.mem_filter.mpr ⟨mem_interval.mpr (by omega), decide_eq_true hprops⟩, hdvd⟩
    let f : Nat → Nat := fun m =>
      if h : m ∈ A then Classical.choose (hex m h) else 0
    apply noDup_inj_length_le (f := f) hndA
    · intro m hm; dsimp only [f]; simp only [hm, ↓reduceDIte]; exact (Classical.choose_spec (hex m hm)).1
    · intro m1 hm1 m2 hm2 heq
      dsimp only [f] at heq; simp only [hm1, hm2, ↓reduceDIte] at heq
      have h1_spec := Classical.choose_spec (hex m1 hm1)
      have h2_spec := Classical.choose_spec (hex m2 hm2)
      rw [← heq] at h2_spec
      have hr_ivl := mem_interval.mp (List.mem_filter.mp h1_spec.1).1
      have hm1_ivl := mem_interval.mp (List.mem_filter.mp hm1).1
      have hm2_ivl := mem_interval.mp (List.mem_filter.mp hm2).1
      exact inv_mod_unique hP_prime (by omega) (by omega) (by omega) (by omega) h1_spec.2 h2_spec.2
  have hA_lo : ((P - 1 : Nat) : Int) * (phiM : Int) - ((ieSingle (psS ++ psB)).length : Int) * (M : Int) ≤
      (M : Int) * (A.length : Int) := by
    have h := (ieSingle_range1_bounds hprAll hndAll hM_all (L := P - 1)).1
    rw [hphi_all] at h; exact h
  let q0 := (P - 1) / 3
  let q1 := (2 * P - 1) / 3
  have hq0_le : q0 ≤ q1 := by omega
  have hq1_le : q1 ≤ P - 1 := by omega
  have hivl_split : interval 0 (P - 1) = interval 0 q0 ++ interval q0 (q1 - q0) ++ interval q1 (P - 1 - q1) := by
    have h1 : P - 1 = (q0 + (q1 - q0)) + (P - 1 - q1) := by omega
    conv => lhs; rw [h1]
    rw [interval_append, interval_append]
    simp only [Nat.zero_add, show q0 + (q1 - q0) = q1 from by omega]
  let I0 := interval 0 q0
  let I1 := interval q0 (q1 - q0)
  let I2 := interval q1 (P - 1 - q1)
  let predB13 := fun r => decide (¬ Nat.Coprime r u ∧ ¬ Nat.Coprime ((3 * r) % P) u)
  have hB13_split : B13.length = (I0.filter predB13).length + (I1.filter predB13).length + (I2.filter predB13).length := by
    dsimp only [B13, I0, I1, I2, predB13]
    rw [hivl_split, List.filter_append, List.filter_append, List.length_append, List.length_append]
  -- Bound I0
  let A0 := I0.filter (fun r => decide (∀ p ∈ psS ++ psB, ¬ p ∣ r))
  have hI0_le : (I0.filter predB13).length + A0.length ≤ q0 := by
    have hdisj : ∀ r ∈ I0, ¬ (predB13 r = true ∧ decide (∀ p ∈ psS ++ psB, ¬ p ∣ r) = true) := by
      intro r _ ⟨h1, h2⟩
      have hnc := (of_decide_eq_true h1).1
      have hc := (coprime_u_iff_coprime_listProd hprAll hprim hu).mpr (of_decide_eq_true h2)
      exact hnc hc
    have hsum : ∀ (L : List Nat) (f1 f2 : Nat → Bool),
        (∀ x ∈ L, ¬ (f1 x = true ∧ f2 x = true)) → (L.filter f1).length + (L.filter f2).length ≤ L.length := by
      intro L f1 f2 hd; induction L with
      | nil => simp
      | cons x xs ih =>
        have ih' := ih (fun y hy => hd y (List.Mem.tail _ hy))
        rw [List.filter_cons, List.filter_cons]
        cases hf1 : f1 x <;> cases hf2 : f2 x
        · simp; omega
        · simp; omega
        · simp; omega
        · exact absurd ⟨hf1, hf2⟩ (hd x (List.Mem.head _))
    have hlen : I0.length = q0 := by
      have hli : ∀ a L, (interval a L).length = L := fun a L => by
        induction L generalizing a with | zero => rfl | succ k ih => simp [interval]
      exact hli 0 q0
    rw [← hlen]; exact hsum I0 predB13 _ hdisj
  have hA0_lo : (q0 : Int) * (phiM : Int) - ((ieSingle (psS ++ psB)).length : Int) * (M : Int) ≤
      (M : Int) * (A0.length : Int) := by
    have h := (ieSingle_range1_bounds hprAll hndAll hM_all (L := q0)).1
    rw [hphi_all] at h; exact h
  have hI0_ub : (M : Int) * ((I0.filter predB13).length : Int) ≤
      (q0 : Int) * d0 + ((ieSingle (psS ++ psB)).length : Int) * (M : Int) := by
    have h1 : (M : Int) * ((I0.filter predB13).length : Int) + (M : Int) * (A0.length : Int) ≤ (M : Int) * (q0 : Int) := by
      have : ((I0.filter predB13).length : Int) + (A0.length : Int) ≤ (q0 : Int) := by omega
      have hM_nn : (0 : Int) ≤ (M : Int) := by omega
      rw [← Int.mul_add]; exact Int.mul_le_mul_of_nonneg_left this hM_nn
    dsimp only [d0]; rw [Int.mul_sub, Int.mul_comm (q0 : Int) (M : Int)]; omega
  -- Helper for I1 (t = P) and I2 (t = 2*P)
  have hcopP_p : ∀ p ∈ psS ++ psB, ¬ p ∣ P := by
    intro p hp hd
    have hpu : p ∣ u := (hprim p (hprAll p hp)).mpr hp
    have h1 : p ∣ Nat.gcd P u := Nat.dvd_gcd hd hpu
    rw [hP.1.1.2.2.gcd_eq_one] at h1
    have := Nat.le_of_dvd (by omega) h1; have := (hprAll p hp).1; omega
  have hsub_bound : ∀ (a L t : Nat) (ht_dvd : P ∣ t) (ht_lt : t = P ∨ t = 2 * P)
      (hrange : ∀ r ∈ interval a L, t ≤ 3 * r ∧ 3 * r < t + P),
      (M : Int) * (((interval a L).filter predB13).length : Int) ≤
        (L : Int) * d12 + ((ieAnd psS psB).length : Int) * (M : Int) := by
    intro a L t ht_dvd ht_lt hrange
    have hdisj_rt : ∀ r ∈ interval a L, ∀ p ∈ psB, ¬ (r % p = 0 ∧ (3 * r) % p = t % p) := by
      intro r _ p hp ⟨hr0, h3r⟩
      have hpr : p ∣ r := Nat.dvd_of_mod_eq_zero hr0
      have hp3r : (3 * r) % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hpr (Nat.dvd_mul_left r 3))
      have hpt : p ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
      have hpP : p ∣ P := by
        rcases ht_lt with rfl | rfl
        · exact hpt
        · rcases prime_dvd_mul (hprB p hp) hpt with h2 | hP'
          · have h2le := Nat.le_of_dvd (by omega) h2
            have hp2 : p = 2 := by have := (hprB p hp).1; omega
            exact absurd hp2 (hno2_B p hp)
          · exact hP'
      exact hcopP_p p (List.mem_append.mpr (Or.inr hp)) hpP
    have himp : ∀ r ∈ interval a L, predB13 r = true →
        decide ((∃ p ∈ psS ++ psB, p ∣ r) ∧ (∃ p ∈ psB, (3 * r) % p = t % p)) = true := by
      intro r hr hpred
      have ⟨hnc1, hnc2⟩ := of_decide_eq_true hpred
      have hE1 : ∃ p ∈ psS ++ psB, p ∣ r := (not_coprime_u_iff_exists_dvd hprAll hprim hu).mp hnc1
      have hE2_all : ∃ p ∈ psS ++ psB, p ∣ (3 * r) % P := (not_coprime_u_iff_exists_dvd hprAll hprim hu).mp hnc2
      rcases hrange r hr with ⟨hlo, hhi⟩
      have hmod : (3 * r) % P = 3 * r - t := mod_eq_sub_of_range hlo hhi ht_dvd
      rw [hmod] at hE2_all
      rcases hE2_all with ⟨p, hp, hpd⟩
      have hp_mod : (3 * r) % p = t % p := by
        obtain ⟨k, hk⟩ := hpd
        have h3eq : 3 * r = t + p * k := by omega
        rw [h3eq, Nat.add_mul_mod_self_left]
      have hp_B : p ∈ psB := by
        rcases List.mem_append.mp hp with hS | hB
        · exfalso
          have hp3 : p = 3 := hS_only3 p hS
          subst hp3
          have h3t : 3 ∣ t := Nat.dvd_of_mod_eq_zero (by rw [← hp_mod]; exact Nat.mul_mod_right 3 r)
          have h3P : 3 ∣ P := by
            rcases ht_lt with rfl | rfl
            · exact h3t
            · have h3pr : IsPrime 3 := hprS 3 hS
              rcases prime_dvd_mul h3pr h3t with h2 | hP'
              · have := Nat.le_of_dvd (by omega) h2; omega
              · exact hP'
          exact hcopP_p 3 (List.mem_append.mpr (Or.inl hS)) h3P
        · exact hB
      exact decide_eq_true ⟨hE1, p, hp_B, hp_mod⟩
    have hle_len := filter_length_le_of_imp (interval a L) predB13 _ himp
    have hub := ieAnd_interval_upper (a := a) (L := L) (t := t) hprS hndS hprB hndB hdisj_SB hno3_B rfl hdisj_rt hS_len
    have hM_nn : (0 : Int) ≤ (M : Int) := by omega
    have hmul_le : (M : Int) * (((interval a L).filter predB13).length : Int) ≤
        (M : Int) * (((interval a L).filter (fun r => decide ((∃ p ∈ psS ++ psB, p ∣ r) ∧ (∃ p ∈ psB, (3 * r) % p = t % p)))).length : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hM_nn
    exact Int.le_trans hmul_le hub
  have hI1_ub : (M : Int) * ((I1.filter predB13).length : Int) ≤
      ((q1 - q0 : Nat) : Int) * d12 + ((ieAnd psS psB).length : Int) * (M : Int) := by
    apply hsub_bound q0 (q1 - q0) P (Nat.dvd_refl P) (Or.inl rfl)
    intro r hr; have := mem_interval.mp hr; omega
  have hI2_ub : (M : Int) * ((I2.filter predB13).length : Int) ≤
      ((P - 1 - q1 : Nat) : Int) * d12 + ((ieAnd psS psB).length : Int) * (M : Int) := by
    apply hsub_bound q1 (P - 1 - q1) (2 * P) (Nat.dvd_mul_left P 2) (Or.inr rfl)
    intro r hr; have := mem_interval.mp hr; omega
  have hB13_ub : (M : Int) * (B13.length : Int) ≤
      (q0 : Int) * d0 + (((P - 1 - q0 : Nat) : Int)) * d12 +
      (((ieSingle (psS ++ psB)).length : Int) + 2 * ((ieAnd psS psB).length : Int)) * (M : Int) := by
    rw [hB13_split]
    have hcast : (((I0.filter predB13).length + (I1.filter predB13).length + (I2.filter predB13).length : Nat) : Int) =
        ((I0.filter predB13).length : Int) + ((I1.filter predB13).length : Int) + ((I2.filter predB13).length : Int) := by omega
    rw [hcast, Int.mul_add, Int.mul_add]
    have hq_add : ((q1 - q0 : Nat) : Int) * d12 + ((P - 1 - q1 : Nat) : Int) * d12 = ((P - 1 - q0 : Nat) : Int) * d12 := by
      rw [← Int.add_mul]; congr 1; omega
    have hmul_err : (((ieSingle (psS ++ psB)).length : Int) + 2 * ((ieAnd psS psB).length : Int)) * (M : Int) =
        ((ieSingle (psS ++ psB)).length : Int) * (M : Int) +
        ((ieAnd psS psB).length : Int) * (M : Int) + ((ieAnd psS psB).length : Int) * (M : Int) := by
      rw [Int.add_mul, Int.mul_assoc 2, Int.two_mul]; omega
    rw [hmul_err]; omega
  have hd_diff_nn : 0 ≤ d0 - d12 := by
    have h1 : listPhi psS ≤ listProd psS := listPhi_le_listProd hprS
    have h2 : listPsi psB ≤ listPhi psB := listPsi_le_listPhi hprB
    have h3 : listPhi psS * listPsi psB ≤ listProd psS * listPhi psB := Nat.mul_le_mul h1 h2
    dsimp only [d0, d12]; omega
  have h3_q0 : 3 * ((q0 : Int) * d0 + ((P - 1 - q0 : Nat) : Int) * d12) ≤
      ((P - 1 : Nat) : Int) * (d0 + 2 * d12) := by
    have hgen : ∀ (D0 D12 : Int), 0 ≤ D0 - D12 →
        3 * ((q0 : Int) * D0 + ((P - 1 - q0 : Nat) : Int) * D12) ≤ ((P - 1 : Nat) : Int) * (D0 + 2 * D12) := by
      intro D0 D12 hnn
      have hq0_3 : 3 * (q0 : Int) ≤ ((P - 1 : Nat) : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hq0_3 hnn
      have hsub_eq : ((P - 1 - q0 : Nat) : Int) = ((P - 1 : Nat) : Int) - (q0 : Int) := by omega
      rw [hsub_eq]
      have hL : 3 * ((q0 : Int) * D0 + (((P - 1 : Nat) : Int) - (q0 : Int)) * D12) =
          3 * ((P - 1 : Nat) : Int) * D12 + (3 * (q0 : Int)) * (D0 - D12) := by
        rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc 3]
        omega
      have hR : ((P - 1 : Nat) : Int) * (D0 + 2 * D12) =
          3 * ((P - 1 : Nat) : Int) * D12 + ((P - 1 : Nat) : Int) * (D0 - D12) := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_left_comm ((P - 1 : Nat) : Int) 2 D12, Int.mul_assoc 3]
        omega
      rw [hL, hR]; omega
    exact hgen d0 d12 hd_diff_nn
  have hM_A_le_B : (M : Int) * (A.length : Int) ≤ (M : Int) * (B13.length : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hcomb : 3 * ((P - 1 : Nat) : Int) * (phiM : Int) - 3 * ((ieSingle (psS ++ psB)).length : Int) * (M : Int) ≤
      ((P - 1 : Nat) : Int) * (d0 + 2 * d12) +
      3 * (((ieSingle (psS ++ psB)).length : Int) + 2 * ((ieAnd psS psB).length : Int)) * (M : Int) := by
    have h1 : 3 * ((M : Int) * (A.length : Int)) ≤ 3 * ((M : Int) * (B13.length : Int)) := by omega
    have h2 : 3 * ((P - 1 : Nat) : Int) * (phiM : Int) - 3 * ((ieSingle (psS ++ psB)).length : Int) * (M : Int) ≤
        3 * ((M : Int) * (A.length : Int)) := by
      rw [Int.mul_assoc 3 ((P - 1 : Nat) : Int), Int.mul_assoc 3 ((ieSingle (psS ++ psB)).length : Int)]; omega
    have h3 : 3 * ((M : Int) * (B13.length : Int)) ≤
        3 * ((q0 : Int) * d0 + ((P - 1 - q0 : Nat) : Int) * d12) +
        3 * (((ieSingle (psS ++ psB)).length : Int) + 2 * ((ieAnd psS psB).length : Int)) * (M : Int) := by
      rw [Int.mul_assoc 3 (((ieSingle (psS ++ psB)).length : Int) + 2 * ((ieAnd psS psB).length : Int))]; omega
    omega
  have hrewL : ((P - 1 : Nat) : Int) * (3 * (phiM : Int) - d0 - 2 * d12) =
      3 * ((P - 1 : Nat) : Int) * (phiM : Int) - ((P - 1 : Nat) : Int) * (d0 + 2 * d12) := by
    have hg : ∀ (X Y Z : Int), ((P - 1 : Nat) : Int) * (3 * X - Y - 2 * Z) =
        3 * ((P - 1 : Nat) : Int) * X - ((P - 1 : Nat) : Int) * (Y + 2 * Z) := by
      intro X Y Z
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_left_comm ((P - 1 : Nat) : Int) 3 X, ← Int.mul_assoc]
      omega
    exact hg (phiM : Int) d0 d12
  have hrewR : 3 * (2 * ((ieSingle (psS ++ psB)).length : Int) + 2 * ((ieAnd psS psB).length : Int)) * (M : Int) =
      3 * ((ieSingle (psS ++ psB)).length : Int) * (M : Int) +
      3 * (((ieSingle (psS ++ psB)).length : Int) + 2 * ((ieAnd psS psB).length : Int)) * (M : Int) := by
    rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
    have : 3 * (2 * ((ieSingle (psS ++ psB)).length : Int)) * (M : Int) =
        3 * ((ieSingle (psS ++ psB)).length : Int) * (M : Int) +
        3 * ((ieSingle (psS ++ psB)).length : Int) * (M : Int) := by
      rw [Int.mul_left_comm 3 2, Int.mul_assoc 2, Int.two_mul]
    rw [this]; omega
  rw [hrewL, hrewR]; omega

-- --- Nonnegative Polynomial Margins for omega(u) = 4 ---

private theorem poly_margin_case1 (p2 p3 p4 : Nat) (h2 : 5 ≤ p2) (h3 : 7 ≤ p3) (h4 : 11 ≤ p4) :
    108 * (p2 * p3 * p4) + 44 * ((p2 - 2) * (p3 - 2) * (p4 - 2)) ≤
      198 * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by
  obtain ⟨x, rfl⟩ : ∃ x, p2 = x + 5 := ⟨p2 - 5, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, p3 = y + 7 := ⟨p3 - 7, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z, p4 = z + 11 := ⟨p4 - 11, by omega⟩
  have hx1 : x + 5 - 1 = x + 4 := by omega
  have hx2 : x + 5 - 2 = x + 3 := by omega
  have hy1 : y + 7 - 1 = y + 6 := by omega
  have hy2 : y + 7 - 2 = y + 5 := by omega
  have hz1 : z + 11 - 1 = z + 10 := by omega
  have hz2 : z + 11 - 2 = z + 9 := by omega
  rw [hx1, hx2, hy1, hy2, hz1, hz2]
  have expand3 : ∀ (a b c : Nat),
      (x + a) * (y + b) * (z + c) =
        x * (y * z) + c * (x * y) + b * (x * z) + a * (y * z) +
        (b * c) * x + (a * c) * y + (a * b) * z + a * (b * c) := by
    intro a b c
    conv => lhs; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    rw [show x * (y * c) = c * (x * y) from by rw [← Nat.mul_assoc, Nat.mul_comm],
        show x * (b * z) = b * (x * z) from Nat.mul_left_comm x b z,
        show x * (b * c) = b * c * x from Nat.mul_comm x (b * c),
        show a * (y * c) = a * c * y from by rw [Nat.mul_comm y c, ← Nat.mul_assoc],
        show a * (b * z) = a * b * z from (Nat.mul_assoc a b z).symm]
    omega
  rw [expand3 5 7 11, expand3 3 5 9, expand3 4 6 10]
  omega

private theorem poly_margin_case2 (p1 p2 p3 p4 : Nat)
    (h1 : 5 ≤ p1) (h2 : 7 ≤ p2) (h3 : 11 ≤ p3) (h4 : 13 ≤ p4) :
    36 * (p1 * p2 * p3 * p4) + 22 * ((p1 - 2) * (p2 - 2) * (p3 - 2) * (p4 - 2)) ≤
      88 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) := by
  obtain ⟨w, rfl⟩ : ∃ w, p1 = w + 5 := ⟨p1 - 5, by omega⟩
  obtain ⟨x, rfl⟩ : ∃ x, p2 = x + 7 := ⟨p2 - 7, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, p3 = y + 11 := ⟨p3 - 11, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z, p4 = z + 13 := ⟨p4 - 13, by omega⟩
  have hw1 : w + 5 - 1 = w + 4 := by omega
  have hw2 : w + 5 - 2 = w + 3 := by omega
  have hx1 : x + 7 - 1 = x + 6 := by omega
  have hx2 : x + 7 - 2 = x + 5 := by omega
  have hy1 : y + 11 - 1 = y + 10 := by omega
  have hy2 : y + 11 - 2 = y + 9 := by omega
  have hz1 : z + 13 - 1 = z + 12 := by omega
  have hz2 : z + 13 - 2 = z + 11 := by omega
  rw [hw1, hw2, hx1, hx2, hy1, hy2, hz1, hz2]
  -- Reduce to 3-variable expansion by factoring (w + a)
  have hstep : ∀ (A B C : Nat),
      36 * ((w + 5) * A) + 22 * ((w + 3) * B) ≤ 88 * ((w + 4) * C) ↔
      (36 * A + 22 * B) * w + (180 * A + 66 * B) ≤ (88 * C) * w + 352 * C := by
    intro A B C
    have h1 : 36 * ((w + 5) * A) = (36 * A) * w + 180 * A := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm w A, ← Nat.mul_assoc]; omega
    have h2 : 22 * ((w + 3) * B) = (22 * B) * w + 66 * B := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm w B, ← Nat.mul_assoc]; omega
    have h3 : 88 * ((w + 4) * C) = (88 * C) * w + 352 * C := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm w C, ← Nat.mul_assoc]; omega
    rw [h1, h2, h3, Nat.add_mul]; omega
  have hA : (w + 5) * (x + 7) * (y + 11) * (z + 13) = (w + 5) * ((x + 7) * ((y + 11) * (z + 13))) := by
    simp only [Nat.mul_assoc]
  have hB : (w + 3) * (x + 5) * (y + 9) * (z + 11) = (w + 3) * ((x + 5) * ((y + 9) * (z + 11))) := by
    simp only [Nat.mul_assoc]
  have hC : (w + 4) * (x + 6) * (y + 10) * (z + 12) = (w + 4) * ((x + 6) * ((y + 10) * (z + 12))) := by
    simp only [Nat.mul_assoc]
  rw [hA, hB, hC, hstep]
  have expand3 : ∀ (a b c : Nat),
      (x + a) * ((y + b) * (z + c)) =
        x * (y * z) + c * (x * y) + b * (x * z) + a * (y * z) +
        (b * c) * x + (a * c) * y + (a * b) * z + a * (b * c) := by
    intro a b c
    rw [← Nat.mul_assoc]
    conv => lhs; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    rw [show x * (y * c) = c * (x * y) from by rw [← Nat.mul_assoc, Nat.mul_comm],
        show x * (b * z) = b * (x * z) from Nat.mul_left_comm x b z,
        show x * (b * c) = b * c * x from Nat.mul_comm x (b * c),
        show a * (y * c) = a * c * y from by rw [Nat.mul_comm y c, ← Nat.mul_assoc],
        show a * (b * z) = a * b * z from (Nat.mul_assoc a b z).symm]
    omega
  have h1 : 36 * ((x + 7) * ((y + 11) * (z + 13))) + 22 * ((x + 5) * ((y + 9) * (z + 11))) ≤
      88 * ((x + 6) * ((y + 10) * (z + 12))) := by
    rw [expand3 7 11 13, expand3 5 9 11, expand3 6 10 12]; omega
  have h2 : 180 * ((x + 7) * ((y + 11) * (z + 13))) + 66 * ((x + 5) * ((y + 9) * (z + 11))) ≤
      352 * ((x + 6) * ((y + 10) * (z + 12))) := by
    rw [expand3 7 11 13, expand3 5 9 11, expand3 6 10 12]; omega
  exact Nat.add_le_add (Nat.mul_le_mul_right w h1) h2

private theorem prime_dvd_prod4_iff {p1 p2 p3 p4 a1 a2 a3 a4 p : Nat}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3) (hp4 : IsPrime p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp : IsPrime p) :
    p ∣ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 ↔ p ∈ [p1, p2, p3, p4] := by
  constructor
  · intro hd
    have h1 : p ∣ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ∨ p ∣ p4 ^ a4 := prime_dvd_mul hp hd
    rcases h1 with h123 | h4
    · rcases prime_dvd_mul hp h123 with h12 | h3
      · rcases prime_dvd_mul hp h12 with h1' | h2'
        · have h := prime_dvd_pow hp h1'
          rcases hp1.2 p h with hpe1 | rfl
          · have := hp.1; omega
          · simp
        · have h := prime_dvd_pow hp h2'
          rcases hp2.2 p h with hpe1 | rfl
          · have := hp.1; omega
          · simp
      · have h := prime_dvd_pow hp h3
        rcases hp3.2 p h with hpe1 | rfl
        · have := hp.1; omega
        · simp
    · have h := prime_dvd_pow hp h4
      rcases hp4.2 p h with hpe1 | rfl
      · have := hp.1; omega
      · simp
  · intro hm
    have hpow : ∀ {q a : Nat}, 1 ≤ a → q ∣ q ^ a := by
      intro q a ha; cases a with
      | zero => omega
      | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left q _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact Nat.dvd_trans (hpow ha1) (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)))
    · exact Nat.dvd_trans (hpow ha2) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)))
    · exact Nat.dvd_trans (hpow ha3) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
    · exact Nat.dvd_trans (hpow ha4) (Nat.dvd_mul_left _ _)

private theorem pow_pos_of_pos {a k : Nat} (ha : 1 ≤ a) : 1 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih ha

private theorem prime_ge_5_of_gt_3 {p : Nat} (hp : IsPrime p) (h : 3 < p) : 5 ≤ p := by
  by_cases h4 : p = 4
  · subst h4; have := hp.2 2 ⟨2, rfl⟩; omega
  · omega

private theorem prime_ge_7_of_gt_5 {p : Nat} (hp : IsPrime p) (h : 5 < p) : 7 ≤ p := by
  by_cases h6 : p = 6
  · subst h6; have := hp.2 2 ⟨3, rfl⟩; omega
  · omega

private theorem prime_ge_11_of_gt_7 {p : Nat} (hp : IsPrime p) (h : 7 < p) : 11 ≤ p := by
  by_cases h8 : p = 8
  · subst h8; have := hp.2 2 ⟨4, rfl⟩; omega
  · by_cases h9 : p = 9
    · subst h9; have := hp.2 3 ⟨3, rfl⟩; omega
    · by_cases h10 : p = 10
      · subst h10; have := hp.2 2 ⟨5, rfl⟩; omega
      · omega

private theorem prime_ge_13_of_gt_11 {p : Nat} (hp : IsPrime p) (h : 11 < p) : 13 ≤ p := by
  by_cases h12 : p = 12
  · subst h12; have := hp.2 2 ⟨6, rfl⟩; omega
  · omega

theorem thm_omega4_regime1_P_gt_sqrt_u
    {p1 p2 p3 p4 a1 a2 a3 a4 P : Nat} {g : Nat → Bool}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3) (hp4 : IsPrime p4)
    (hodd1 : 3 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hvc : ValidColoring (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) g)
    (hP : IsMinDirty (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) g P)
    (hP_gt : 1837 < P) :
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < P * P := by
  let u := p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  have hu_pos : 1 ≤ u := by
    have h1 := pow_pos_of_pos (k := a1) (a := p1) (by omega)
    have h2 := pow_pos_of_pos (k := a2) (a := p2) (by omega)
    have h3 := pow_pos_of_pos (k := a3) (a := p3) (by omega)
    have h4 := pow_pos_of_pos (k := a4) (a := p4) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  exact Classical.byContradiction fun hle => by
    have hP2 : P * P ≤ u := by omega
    by_cases hp1_3 : p1 = 3
    · -- Case 1: p1 = 3, psS = [3], psB = [p2, p3, p4]
      subst hp1_3
      have hp2_ge5 : 5 ≤ p2 := prime_ge_5_of_gt_3 hp2 h12
      have hp3_ge7 : 7 ≤ p3 := prime_ge_7_of_gt_5 hp3 (by omega)
      have hp4_ge11 : 11 ≤ p4 := prime_ge_11_of_gt_7 hp4 (by omega)
      let psS := [3]
      let psB := [p2, p3, p4]
      have hprS : ∀ p ∈ psS, IsPrime p := by intro p hp; simp [psS] at hp; subst hp; exact hp1
      have hndS : NoDup psS := by simp [psS, NoDup]
      have hprB : ∀ p ∈ psB, IsPrime p := by
        intro p hp; simp [psB] at hp; rcases hp with rfl | rfl | rfl; exact hp2; exact hp3; exact hp4
      have hndB : NoDup psB := by simp [psB, NoDup]; omega
      have hdisj_SB : ∀ p ∈ psS, p ∉ psB := by intro p hp; simp [psS] at hp; subst hp; simp [psB]; omega
      have hno2_B : ∀ p ∈ psB, p ≠ 2 := by intro p hp; simp [psB] at hp; omega
      have hno3_B : ∀ p ∈ psB, p ≠ 3 := by intro p hp; simp [psB] at hp; omega
      have hS_only3 : ∀ p ∈ psS, p = 3 := by intro p hp; simp [psS] at hp; exact hp
      have hprim : ∀ p, IsPrime p → (p ∣ u ↔ p ∈ psS ++ psB) := by
        intro p hp; exact prime_dvd_prod4_iff hp1 hp2 hp3 hp4 ha1 ha2 ha3 ha4 hp
      have hcore := regime1_density_core hvc hP (by omega) hP2 hprS hndS hprB hndB
        hdisj_SB hno2_B hno3_B hS_only3 (by simp [psS]) hprim hu_pos
      have hlen_s : (ieSingle (psS ++ psB)).length = 16 := by simp [psS, psB, ieSingle]
      have hlen_a : ((ieAnd psS psB).length : Int) = 31 := by
        have h := ieAnd_length_bound hprS hprB (by simp [psS])
        simp [psS, psB, ieSingle] at h; omega
      have hM_eq : listProd psS * listProd psB = 3 * (p2 * p3 * p4) := by
        simp [psS, psB, listProd, Nat.mul_assoc]
      have hphi_eq : listPhi psS * listPhi psB = 2 * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by
        simp [psS, psB, listPhi, Nat.mul_assoc]
      have hprodS : listProd psS = 3 := by simp [psS, listProd]
      have hphiS : listPhi psS = 2 := by simp [psS, listPhi]
      have hphiB : listPhi psB = (p2 - 1) * (p3 - 1) * (p4 - 1) := by simp [psB, listPhi, Nat.mul_assoc]
      have hpsiB : listPsi psB = (p2 - 2) * (p3 - 2) * (p4 - 2) := by simp [psB, listPsi, Nat.mul_assoc]
      rw [hlen_s, hlen_a, hM_eq, hphi_eq, hprodS, hphiS, hphiB, hpsiB] at hcore
      have hpoly := poly_margin_case1 p2 p3 p4 hp2_ge5 hp3_ge7 hp4_ge11
      have hM_pos : 0 < p2 * p3 * p4 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hcoeff : 3 * ((3 * (p2 * p3 * p4) : Nat) : Int) ≤
          11 * (3 * ((2 * ((p2 - 1) * (p3 - 1) * (p4 - 1)) : Nat) : Int)
            - (((3 * (p2 * p3 * p4) : Nat) : Int) - ((2 * ((p2 - 1) * (p3 - 1) * (p4 - 1)) : Nat) : Int))
            - 2 * (((3 * (p2 * p3 * p4) : Nat) : Int) - ((2 * ((p2 - 1) * (p3 - 1) * (p4 - 1)) : Nat) : Int)
                   - (3 : Int) * (((p2 - 1) * (p3 - 1) * (p4 - 1) : Nat) : Int)
                   + (2 : Int) * (((p2 - 2) * (p3 - 2) * (p4 - 2) : Nat) : Int))) := by
        have hc1 : ((3 * (p2 * p3 * p4) : Nat) : Int) = 3 * ((p2 * p3 * p4 : Nat) : Int) := by omega
        have hc2 : ((2 * ((p2 - 1) * (p3 - 1) * (p4 - 1)) : Nat) : Int) = 2 * (((p2 - 1) * (p3 - 1) * (p4 - 1) : Nat) : Int) := by omega
        omega
      have hmul11 : ((P - 1 : Nat) : Int) * (3 * ((3 * (p2 * p3 * p4) : Nat) : Int)) ≤
          11 * (3 * (2 * (16 : Int) + 2 * (31 : Int)) * ((3 * (p2 * p3 * p4) : Nat) : Int)) := by
        have h1 := Int.mul_le_mul_of_nonneg_left hcoeff (by omega : (0 : Int) ≤ ((P - 1 : Nat) : Int))
        rw [Int.mul_left_comm ((P - 1 : Nat) : Int) 11] at h1
        have h2 := Int.mul_le_mul_of_nonneg_left hcore (by omega : (0 : Int) ≤ 11)
        exact Int.le_trans h1 h2
      have hP_le : ((P - 1 : Nat) : Int) * ((3 * (p2 * p3 * p4) : Nat) : Int) ≤
          1034 * ((3 * (p2 * p3 * p4) : Nat) : Int) := by
        have hL : ((P - 1 : Nat) : Int) * (3 * ((3 * (p2 * p3 * p4) : Nat) : Int)) =
            3 * (((P - 1 : Nat) : Int) * ((3 * (p2 * p3 * p4) : Nat) : Int)) := by
          rw [Int.mul_left_comm]
        have hR : 11 * (3 * (2 * (16 : Int) + 2 * (31 : Int)) * ((3 * (p2 * p3 * p4) : Nat) : Int)) =
            3 * (1034 * ((3 * (p2 * p3 * p4) : Nat) : Int)) := by
          have : (2 * (16 : Int) + 2 * (31 : Int)) = 94 := by decide
          rw [this, ← Int.mul_assoc, ← Int.mul_assoc]; omega
        rw [hL, hR] at hmul11; omega
      have hP_lt : (P - 1 : Int) ≤ 1034 := by
        apply Classical.byContradiction; intro hgt
        have h1 : (1035 : Int) ≤ ((P - 1 : Nat) : Int) := by omega
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ ((3 * (p2 * p3 * p4) : Nat) : Int))
        omega
      omega
    · -- Case 2: p1 >= 5, psS = [], psB = [p1, p2, p3, p4]
      have hp1_ge5 : 5 ≤ p1 := prime_ge_5_of_gt_3 hp1 (by omega)
      have hp2_ge7 : 7 ≤ p2 := prime_ge_7_of_gt_5 hp2 (by omega)
      have hp3_ge11 : 11 ≤ p3 := prime_ge_11_of_gt_7 hp3 (by omega)
      have hp4_ge13 : 13 ≤ p4 := prime_ge_13_of_gt_11 hp4 (by omega)
      let psS : List Nat := []
      let psB := [p1, p2, p3, p4]
      have hprS : ∀ p ∈ psS, IsPrime p := by intro p hp; simp [psS] at hp
      have hndS : NoDup psS := by simp [psS, NoDup]
      have hprB : ∀ p ∈ psB, IsPrime p := by
        intro p hp; simp [psB] at hp; rcases hp with rfl | rfl | rfl | rfl
        exact hp1; exact hp2; exact hp3; exact hp4
      have hndB : NoDup psB := by simp [psB, NoDup]; omega
      have hdisj_SB : ∀ p ∈ psS, p ∉ psB := by intro p hp; simp [psS] at hp
      have hno2_B : ∀ p ∈ psB, p ≠ 2 := by intro p hp; simp [psB] at hp; omega
      have hno3_B : ∀ p ∈ psB, p ≠ 3 := by intro p hp; simp [psB] at hp; omega
      have hS_only3 : ∀ p ∈ psS, p = 3 := by intro p hp; simp [psS] at hp
      have hprim : ∀ p, IsPrime p → (p ∣ u ↔ p ∈ psS ++ psB) := by
        intro p hp; exact prime_dvd_prod4_iff hp1 hp2 hp3 hp4 ha1 ha2 ha3 ha4 hp
      have hcore := regime1_density_core hvc hP (by omega) hP2 hprS hndS hprB hndB
        hdisj_SB hno2_B hno3_B hS_only3 (by simp [psS]) hprim hu_pos
      have hlen_s : (ieSingle (psS ++ psB)).length = 16 := by simp [psS, psB, ieSingle]
      have hlen_a : ((ieAnd psS psB).length : Int) = 50 := by
        have h := ieAnd_length_bound hprS hprB (by simp [psS])
        simp [psS, psB, ieSingle] at h; omega
      have hM_eq : listProd psS * listProd psB = p1 * p2 * p3 * p4 := by
        simp [psS, psB, listProd, Nat.mul_assoc]
      have hphi_eq : listPhi psS * listPhi psB = (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
        simp [psS, psB, listPhi, Nat.mul_assoc]
      have hprodS : listProd psS = 1 := by simp [psS, listProd]
      have hphiS : listPhi psS = 1 := by simp [psS, listPhi]
      have hphiB : listPhi psB = (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by simp [psB, listPhi, Nat.mul_assoc]
      have hpsiB : listPsi psB = (p1 - 2) * (p2 - 2) * (p3 - 2) * (p4 - 2) := by simp [psB, listPsi, Nat.mul_assoc]
      rw [hlen_s, hlen_a, hM_eq, hphi_eq, hprodS, hphiS, hphiB, hpsiB] at hcore
      have hpoly := poly_margin_case2 p1 p2 p3 p4 hp1_ge5 hp2_ge7 hp3_ge11 hp4_ge13
      have hM_pos : 0 < p1 * p2 * p3 * p4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
      have hcoeff : 3 * ((p1 * p2 * p3 * p4 : Nat) : Int) ≤
          11 * (3 * (((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) : Nat) : Int)
            - (((p1 * p2 * p3 * p4 : Nat) : Int) - (((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) : Nat) : Int))
            - 2 * (((p1 * p2 * p3 * p4 : Nat) : Int) - (((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) : Nat) : Int)
                   - (1 : Int) * (((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) : Nat) : Int)
                   + (1 : Int) * (((p1 - 2) * (p2 - 2) * (p3 - 2) * (p4 - 2) : Nat) : Int))) := by
        omega
      have hmul11 : ((P - 1 : Nat) : Int) * (3 * ((p1 * p2 * p3 * p4 : Nat) : Int)) ≤
          11 * (3 * (2 * (16 : Int) + 2 * (50 : Int)) * ((p1 * p2 * p3 * p4 : Nat) : Int)) := by
        have h1 := Int.mul_le_mul_of_nonneg_left hcoeff (by omega : (0 : Int) ≤ ((P - 1 : Nat) : Int))
        rw [Int.mul_left_comm ((P - 1 : Nat) : Int) 11] at h1
        have h2 := Int.mul_le_mul_of_nonneg_left hcore (by omega : (0 : Int) ≤ 11)
        exact Int.le_trans h1 h2
      have hP_le : ((P - 1 : Nat) : Int) * ((p1 * p2 * p3 * p4 : Nat) : Int) ≤
          1452 * ((p1 * p2 * p3 * p4 : Nat) : Int) := by
        have hL : ((P - 1 : Nat) : Int) * (3 * ((p1 * p2 * p3 * p4 : Nat) : Int)) =
            3 * (((P - 1 : Nat) : Int) * ((p1 * p2 * p3 * p4 : Nat) : Int)) := by
          rw [Int.mul_left_comm]
        have hR : 11 * (3 * (2 * (16 : Int) + 2 * (50 : Int)) * ((p1 * p2 * p3 * p4 : Nat) : Int)) =
            3 * (1452 * ((p1 * p2 * p3 * p4 : Nat) : Int)) := by
          have : (2 * (16 : Int) + 2 * (50 : Int)) = 132 := by decide
          rw [this, ← Int.mul_assoc, ← Int.mul_assoc]; omega
        rw [hL, hR] at hmul11; omega
      have hP_lt : (P - 1 : Int) ≤ 1452 := by
        apply Classical.byContradiction; intro hgt
        have h1 : (1453 : Int) ≤ ((P - 1 : Nat) : Int) := by omega
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ ((p1 * p2 * p3 * p4 : Nat) : Int))
        omega
      omega

-- ============================================================================
-- MODULE 3: LAW I + LAW II & SCALE-INVARIANT EMBEDDING (PURE 4 AXIOMS)
-- ============================================================================

inductive IsSmooth (gens : List Nat) : Nat → Prop where
  | one : IsSmooth gens 1
  | mul (p k : Nat) : p ∈ gens → IsSmooth gens k → IsSmooth gens (p * k)

private theorem isSmooth_mul {gens : List Nat} {a b : Nat}
    (ha : IsSmooth gens a) (hb : IsSmooth gens b) : IsSmooth gens (a * b) := by
  induction ha with
  | one => simpa using hb
  | mul p k hp _ ih =>
    rw [Nat.mul_assoc]
    exact IsSmooth.mul p _ hp ih

private theorem isSmooth_pos {gens : List Nat} (hge1 : ∀ p ∈ gens, 1 ≤ p)
    {s : Nat} (hs : IsSmooth gens s) : 1 ≤ s := by
  induction hs with
  | one => exact Nat.le_refl 1
  | mul p k hp _ ih => exact Nat.mul_pos (hge1 p hp) ih

private theorem isSmooth_coprime {gens : List Nat} {u s : Nat}
    (hcop : ∀ p ∈ gens, Nat.Coprime p u) (hs : IsSmooth gens s) : Nat.Coprime s u := by
  induction hs with
  | one => exact Nat.coprime_one_left u
  | mul p k hp _ ih => exact Nat.Coprime.mul_left (hcop p hp) ih

private theorem isSmooth_inGenSubgroup {gens : List Nat} {u s : Nat} (hu : 2 ≤ u)
    (hs : IsSmooth gens s) : InGenSubgroup u gens (s % u) := by
  induction hs with
  | one =>
    rw [Nat.mod_eq_of_lt (by omega)]
    exact InGenSubgroup.one
  | mul p k hp _ ih =>
    have heq : (p * k) % u = (p * (k % u)) % u := by rw [Nat.mul_mod p (k % u), Nat.mod_mod, ← Nat.mul_mod]
    rw [heq]
    exact InGenSubgroup.mul p (k % u) hp ih

private theorem isSmooth_weaken {g1 g2 : List Nat} (hsub : ∀ p ∈ g1, p ∈ g2)
    {s : Nat} (hs : IsSmooth g1 s) : IsSmooth g2 s := by
  induction hs with
  | one => exact IsSmooth.one
  | mul p k hp _ ih => exact IsSmooth.mul p k (hsub p hp) ih

-- Unified Law I + Law II from ValidColoring + Stabilizer
private theorem stabilizer_not_coprime {u P m s y : Nat} {g : Nat → Bool} {gens : List Nat}
    (hvc : ValidColoring u g) (hP : IsMinDirty u g P)
    (hgens : ∀ a ∈ gens, IsStabilizer u g a)
    (hs : IsSmooth gens s)
    (_hm1 : 1 ≤ m) (hm_lt : m * P < 4 * u)
    (hy1 : 1 ≤ y) (hyP : y < P)
    (hcong : (s * y) % u = (m * P) % u) :
    ¬ Nat.Coprime m u := by
  intro hcopm
  have hu2 : 2 ≤ u := by have := hP.1.1.1; have := hP.1.1.2.1; omega
  have hcop_mP : Nat.Coprime (m * P) u := Nat.Coprime.mul_left hcopm hP.1.1.2.2
  have hcop_rem : Nat.Coprime ((m * P) % u) u := (coprime_mod_left (m * P) u).mpr hcop_mP
  have hrem_pos : 1 ≤ (m * P) % u := by
    by_cases h0 : (m * P) % u = 0
    · exfalso; rw [h0] at hcop_rem
      have h1 : u = 1 := by simpa [Nat.Coprime] using hcop_rem
      omega
    · omega
  have hg_mP : g (m * P) = false := by
    cases h : g (m * P)
    · rfl
    · exfalso
      have hgP := hvc.dvd_clean P (m * P) hP.1.1.1 (Nat.dvd_mul_left P m) hm_lt h
      rw [hP.1.2] at hgP; exact absurd hgP (by decide)
  have hg_rem : g ((m * P) % u) = false := by
    rw [← g_mod_u hvc hrem_pos hm_lt]; exact hg_mP
  have hcop_sy : Nat.Coprime (s * y) u := by
    rw [← coprime_mod_left (s * y) u, hcong]; exact hcop_rem
  have hcop_y : Nat.Coprime y u := Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_left y s) hcop_sy
  have huy : IsUnit u y := ⟨hy1, Nat.lt_trans hyP hP.1.1.2.1, hcop_y⟩
  have hstab := inGenSubgroup_stabilizer hu2 hgens (isSmooth_inGenSubgroup hu2 hs)
  have hgy : g y = false := by
    have h1 := hstab.2 y huy
    have h2 : ((s % u) * y) % u = (s * y) % u := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h2, hcong, hg_rem] at h1
    exact h1.symm
  have hle := hP.2 y ⟨huy, hgy⟩
  omega

-- Inverse mod M for smooth M coprime to P
private theorem exists_mod_inv_uP {u P M : Nat} (hM : 1 ≤ M) (hcopPM : Nat.Coprime P M) :
    ∃ T : Nat, T < M ∧ (T * P) % M = u % M := by
  obtain ⟨x, y, hbez⟩ := bezout_int P M
  rw [hcopPM.gcd_eq_one] at hbez
  have hM_pos : (0 : Int) < (M : Int) := by omega
  let z : Int := ((u : Int) * x) % (M : Int)
  have hz_nn : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have hz_lt : z < (M : Int) := Int.emod_lt_of_pos _ hM_pos
  let T : Nat := z.toNat
  have hT_eq : (T : Int) = z := Int.toNat_of_nonneg hz_nn
  refine ⟨T, by omega, ?_⟩
  have hdiv : (M : Int) ∣ ((T * P : Nat) : Int) - (u : Int) := by
    have hdm := Int.emod_def ((u : Int) * x) (M : Int)
    have hz_sub : z - (u : Int) * x = -((M : Int) * (((u : Int) * x) / (M : Int))) := by
      dsimp only [z]; omega
    refine ⟨-((P : Int) * (((u : Int) * x) / (M : Int))) - (u : Int) * y, ?_⟩
    have hTP : ((T * P : Nat) : Int) = z * (P : Int) := by rw [← hT_eq]; omega
    have hPx : (P : Int) * x = 1 - (M : Int) * y := by omega
    rw [hTP]
    have h1 : z * (P : Int) - (u : Int) = (z - (u : Int) * x) * (P : Int) + (u : Int) * ((P : Int) * x) - (u : Int) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm x (P : Int)]; omega
    rw [h1, hz_sub, hPx, Int.mul_sub, Int.mul_one, Int.neg_mul, Int.mul_sub, Int.mul_neg]
    have hA : (M : Int) * ((u : Int) * x / (M : Int)) * (P : Int) = (P : Int) * ((M : Int) * ((u : Int) * x / (M : Int))) := by rw [Int.mul_comm]
    rw [hA, Int.mul_left_comm (M : Int) (P : Int), Int.mul_left_comm (M : Int) (u : Int)]; omega
  obtain ⟨k, hk⟩ := hdiv
  have hmod_int : ((T * P : Nat) : Int) % (M : Int) = (u : Int) % (M : Int) := by
    have heq : ((T * P : Nat) : Int) = (u : Int) + (M : Int) * k := by omega
    rw [heq, Int.add_mul_emod_self_left]
  have hc1 : (((T * P) % M : Nat) : Int) = ((T * P : Nat) : Int) % (M : Int) := by omega
  have hc2 : ((u % M : Nat) : Int) = (u : Int) % (M : Int) := by omega
  omega

-- Law I (c = 1): m = q1 + (X % s)
private theorem law_I_c1 {u P M s X : Nat} {g : Nat → Bool} {gens : List Nat}
    (hvc : ValidColoring u g) (hP : IsMinDirty u g P)
    (hgens : ∀ a ∈ gens, IsStabilizer u g a)
    (hs : IsSmooth gens s) (hs_pos : 1 ≤ s) (hsM : s ∣ M)
    (hX : ((u / P + 1 + X) * P) % M = u % M)
    (hm_lt : (u / P + 1 + X % s) * P < 4 * u) :
    ¬ Nat.Coprime (u / P + 1 + X % s) u := by
  let q1 := u / P + 1
  let m := q1 + X % s
  have hP_pos : 1 ≤ P := hP.1.1.1
  have hP_ndvd_u : ¬ P ∣ u := by
    intro hd
    have h1 : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hd
    rw [hP.1.1.2.2.gcd_eq_one] at h1
    have hP2 := (min_dirty_prime hvc hP).1
    have := Nat.le_of_dvd (by omega) h1; omega
  have hrem_pos : 1 ≤ u % P := by
    by_cases h0 : u % P = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hP_ndvd_u
    · omega
  have hu_lt_q1P : u < q1 * P := by
    have hdm := Nat.div_add_mod u P
    have hlt := Nat.mod_lt u hP_pos
    dsimp only [q1]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (u / P) P]; omega
  have hq1P_lt : q1 * P < u + P := by
    have hdm := Nat.div_add_mod u P
    dsimp only [q1]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (u / P) P]; omega
  have hmP_gt_u : u < m * P := by
    have : q1 * P ≤ m * P := Nat.mul_le_mul_right P (by omega)
    omega
  have hmP_lt_sP : m * P - u < s * P := by
    have hmod_lt : X % s < s := Nat.mod_lt X hs_pos
    have h1 : m * P = q1 * P + (X % s) * P := by dsimp only [m]; rw [Nat.add_mul]
    have h2 : (X % s) * P + P ≤ s * P := by
      have : (X % s + 1) * P ≤ s * P := Nat.mul_le_mul_right P (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    omega
  have hs_dvd : s ∣ m * P - u := by
    have h1 : ((q1 + X) * P) % s = u % s := by
      have hm1 := Nat.mod_mod_of_dvd ((q1 + X) * P) hsM
      have hm2 := Nat.mod_mod_of_dvd u hsM
      rw [← hm1, ← hm2, hX]
    have h2 : (m * P) % s = ((q1 + X) * P) % s := by
      dsimp only [m]
      rw [Nat.mul_mod, Nat.add_mod q1 (X % s), Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
    have h3 : (m * P) % s = u % s := h2.trans h1
    have hsub : (m * P - u) % s = 0 := by
      have hdm1 := Nat.div_add_mod (m * P) s
      have hdm2 := Nat.div_add_mod u s
      have hle : u / s ≤ m * P / s := by
        apply Classical.byContradiction; intro hgt
        have : m * P / s + 1 ≤ u / s := by omega
        have : s * (m * P / s + 1) ≤ s * (u / s) := Nat.mul_le_mul_left s this
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have heq : m * P - u = s * (m * P / s - u / s) := by
        rw [Nat.mul_sub]; omega
      rw [heq, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hsub
  let y := (m * P - u) / s
  have hsy : s * y = m * P - u := Nat.mul_div_cancel' hs_dvd
  have hy1 : 1 ≤ y := by
    have hne : y ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hsy; omega
    exact Nat.pos_of_ne_zero hne
  have hyP : y < P := by
    by_cases hge : P ≤ y
    · have : s * P ≤ s * y := Nat.mul_le_mul_left s hge; omega
    · omega
  have hcong : (s * y) % u = (m * P) % u := by
    have heq : m * P = s * y + 1 * u := by omega
    rw [heq, Nat.add_mul_mod_self_right]
  exact stabilizer_not_coprime hvc hP hgens hs (Nat.le_trans (Nat.le_add_left 1 (u / P)) (Nat.le_add_right _ _)) hm_lt hy1 hyP hcong

-- Law II (c = 1): m = s - q1 - (X % s)
private theorem law_II_c1 {u P M s X : Nat} {g : Nat → Bool} {gens : List Nat}
    (hvc : ValidColoring u g) (hP : IsMinDirty u g P)
    (hgens : ∀ a ∈ gens, IsStabilizer u g a)
    (hs : IsSmooth gens s) (_hs_pos : 1 ≤ s) (hsM : s ∣ M)
    (hX : ((u / P + 1 + X) * P) % M = u % M)
    (hm1 : 1 ≤ s - (u / P + 1) - X % s)
    (hm_lt : (s - (u / P + 1) - X % s) * P < 4 * u) :
    ¬ Nat.Coprime (s - (u / P + 1) - X % s) u := by
  let q1 := u / P + 1
  let m := s - q1 - X % s
  have hP_pos : 1 ≤ P := hP.1.1.1
  have hP_ndvd_u : ¬ P ∣ u := by
    intro hd
    have h1 : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hd
    rw [hP.1.1.2.2.gcd_eq_one] at h1
    have hP2 := (min_dirty_prime hvc hP).1
    have := Nat.le_of_dvd (by omega) h1; omega
  have hrem_pos : 1 ≤ u % P := by
    by_cases h0 : u % P = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hP_ndvd_u
    · omega
  have hu_lt_q1P : u < q1 * P := by
    have hdm := Nat.div_add_mod u P
    have hlt := Nat.mod_lt u hP_pos
    dsimp only [q1]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (u / P) P]; omega
  have hmq_le : m + q1 ≤ s := by omega
  have hlt_sP : m * P + u < s * P := by
    have h1 : (m + q1) * P ≤ s * P := Nat.mul_le_mul_right P hmq_le
    rw [Nat.add_mul] at h1; omega
  have hs_dvd : s ∣ m * P + u := by
    have h1 : ((q1 + X) * P) % s = u % s := by
      have hm1' := Nat.mod_mod_of_dvd ((q1 + X) * P) hsM
      have hm2' := Nat.mod_mod_of_dvd u hsM
      rw [← hm1', ← hm2', hX]
    have h2 : ((q1 + X % s) * P) % s = u % s := by
      rw [Nat.mul_mod, Nat.add_mod q1 (X % s), Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]; exact h1
    have hsum : m + (q1 + X % s) = s := by omega
    have hmod0 : (m * P + u) % s = 0 := by
      rw [Nat.add_mod, ← h2, ← Nat.add_mod, ← Nat.add_mul, hsum, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hmod0
  let y := (m * P + u) / s
  have hsy : s * y = m * P + u := Nat.mul_div_cancel' hs_dvd
  have hy1 : 1 ≤ y := by
    have hne : y ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hsy; have := hP.1.1.2.1; omega
    exact Nat.pos_of_ne_zero hne
  have hyP : y < P := by
    by_cases hge : P ≤ y
    · have : s * P ≤ s * y := Nat.mul_le_mul_left s hge; omega
    · omega
  have hcong : (s * y) % u = (m * P) % u := by
    rw [hsy, show m * P + u = m * P + 1 * u from by omega, Nat.add_mul_mod_self_right]
  exact stabilizer_not_coprime hvc hP hgens hs hm1 hm_lt hy1 hyP hcong

-- Law I (c = 2): m = (2*q1 - b2) + ((2*X + b2) % s)
private theorem law_I_c2 {u P M s X b2 : Nat} {g : Nat → Bool} {gens : List Nat}
    (hvc : ValidColoring u g) (hP : IsMinDirty u g P)
    (hgens : ∀ a ∈ gens, IsStabilizer u g a)
    (hs : IsSmooth gens s) (hs_pos : 1 ≤ s) (hsM : s ∣ M)
    (hX : ((u / P + 1 + X) * P) % M = u % M)
    (hb2_lt : 2 * u < (2 * (u / P + 1) - b2) * P)
    (hb2_hi : (2 * (u / P + 1) - b2) * P < 2 * u + P)
    (hb2_le : b2 ≤ 2 * (u / P + 1))
    (hm_lt : (2 * (u / P + 1) - b2 + (2 * X + b2) % s) * P < 4 * u) :
    ¬ Nat.Coprime (2 * (u / P + 1) - b2 + (2 * X + b2) % s) u := by
  let q1 := u / P + 1
  let q2 := 2 * q1 - b2
  let m := q2 + (2 * X + b2) % s
  have hP_pos : 1 ≤ P := hP.1.1.1
  have hq2_gt : 2 * u < q2 * P := hb2_lt
  have hq2_hi : q2 * P < 2 * u + P := hb2_hi
  have hmP_gt : 2 * u < m * P := by
    have : q2 * P ≤ m * P := Nat.mul_le_mul_right P (by omega)
    omega
  have hmP_lt_sP : m * P - 2 * u < s * P := by
    have hmod_lt : (2 * X + b2) % s < s := Nat.mod_lt _ hs_pos
    have h1 : m * P = q2 * P + ((2 * X + b2) % s) * P := by dsimp only [m]; rw [Nat.add_mul]
    have h2 : ((2 * X + b2) % s) * P + P ≤ s * P := by
      have : ((2 * X + b2) % s + 1) * P ≤ s * P := Nat.mul_le_mul_right P (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    omega
  have hs_dvd : s ∣ m * P - 2 * u := by
    have h1 : ((q1 + X) * P) % s = u % s := by
      have hm1 := Nat.mod_mod_of_dvd ((q1 + X) * P) hsM
      have hm2 := Nat.mod_mod_of_dvd u hsM
      rw [← hm1, ← hm2, hX]
    have h2 : (2 * ((q1 + X) * P)) % s = (2 * u) % s := by
      rw [Nat.mul_mod 2, h1, ← Nat.mul_mod]
    have h3 : (m * P) % s = (2 * ((q1 + X) * P)) % s := by
      dsimp only [m, q2]
      rw [Nat.mul_mod, Nat.add_mod (2 * q1 - b2), Nat.mod_mod, ← Nat.add_mod]
      have heq : 2 * q1 - b2 + (2 * X + b2) = 2 * (q1 + X) := by omega
      rw [heq, ← Nat.mul_mod, Nat.mul_assoc]
    have h4 : (m * P) % s = (2 * u) % s := h3.trans h2
    have hsub : (m * P - 2 * u) % s = 0 := by
      have hdm1 := Nat.div_add_mod (m * P) s
      have hdm2 := Nat.div_add_mod (2 * u) s
      have hle : (2 * u) / s ≤ m * P / s := by
        apply Classical.byContradiction; intro hgt
        have : m * P / s + 1 ≤ (2 * u) / s := by omega
        have : s * (m * P / s + 1) ≤ s * ((2 * u) / s) := Nat.mul_le_mul_left s this
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have heq : m * P - 2 * u = s * (m * P / s - (2 * u) / s) := by rw [Nat.mul_sub]; omega
      rw [heq, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hsub
  let y := (m * P - 2 * u) / s
  have hsy : s * y = m * P - 2 * u := Nat.mul_div_cancel' hs_dvd
  have hy1 : 1 ≤ y := by
    have hne : y ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hsy; omega
    exact Nat.pos_of_ne_zero hne
  have hyP : y < P := by
    by_cases hge : P ≤ y
    · have : s * P ≤ s * y := Nat.mul_le_mul_left s hge; omega
    · omega
  have hcong : (s * y) % u = (m * P) % u := by
    have heq : m * P = s * y + 2 * u := by omega
    rw [heq, Nat.add_mul_mod_self_right]
  have hm1 : 1 ≤ m := by
    by_cases h0 : m = 0
    · rw [h0, Nat.zero_mul] at hmP_gt; omega
    · omega
  exact stabilizer_not_coprime hvc hP hgens hs hm1 hm_lt hy1 hyP hcong

-- Law II (c = 2): m = s - (2*q1 - b2) - ((2*X + b2) % s)
private theorem law_II_c2 {u P M s X b2 : Nat} {g : Nat → Bool} {gens : List Nat}
    (hvc : ValidColoring u g) (hP : IsMinDirty u g P)
    (hgens : ∀ a ∈ gens, IsStabilizer u g a)
    (hs : IsSmooth gens s) (_hs_pos : 1 ≤ s) (hsM : s ∣ M)
    (hX : ((u / P + 1 + X) * P) % M = u % M)
    (hb2_lt : 2 * u < (2 * (u / P + 1) - b2) * P)
    (hb2_le : b2 ≤ 2 * (u / P + 1))
    (hm1 : 1 ≤ s - (2 * (u / P + 1) - b2) - (2 * X + b2) % s)
    (hm_lt : (s - (2 * (u / P + 1) - b2) - (2 * X + b2) % s) * P < 4 * u) :
    ¬ Nat.Coprime (s - (2 * (u / P + 1) - b2) - (2 * X + b2) % s) u := by
  let q1 := u / P + 1
  let q2 := 2 * q1 - b2
  let m := s - q2 - (2 * X + b2) % s
  have hP_pos : 1 ≤ P := hP.1.1.1
  have hq2_gt : 2 * u < q2 * P := hb2_lt
  have hmq_le : m + q2 ≤ s := by omega
  have hlt_sP : m * P + 2 * u < s * P := by
    have h1 : (m + q2) * P ≤ s * P := Nat.mul_le_mul_right P hmq_le
    rw [Nat.add_mul] at h1; omega
  have hs_dvd : s ∣ m * P + 2 * u := by
    have h1 : ((q1 + X) * P) % s = u % s := by
      have hm1' := Nat.mod_mod_of_dvd ((q1 + X) * P) hsM
      have hm2' := Nat.mod_mod_of_dvd u hsM
      rw [← hm1', ← hm2', hX]
    have h2 : (2 * ((q1 + X) * P)) % s = (2 * u) % s := by
      rw [Nat.mul_mod 2, h1, ← Nat.mul_mod]
    have h3 : ((q2 + (2 * X + b2) % s) * P) % s = (2 * u) % s := by
      dsimp only [q2]
      rw [Nat.mul_mod, Nat.add_mod (2 * q1 - b2), Nat.mod_mod, ← Nat.add_mod]
      have heq : 2 * q1 - b2 + (2 * X + b2) = 2 * (q1 + X) := by omega
      rw [heq, ← Nat.mul_mod, Nat.mul_assoc]; exact h2
    have hsum : m + (q2 + (2 * X + b2) % s) = s := by omega
    have hmod0 : (m * P + 2 * u) % s = 0 := by
      rw [Nat.add_mod, ← h3, ← Nat.add_mod, ← Nat.add_mul, hsum, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hmod0
  let y := (m * P + 2 * u) / s
  have hsy : s * y = m * P + 2 * u := Nat.mul_div_cancel' hs_dvd
  have hy1 : 1 ≤ y := by
    have hne : y ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at hsy; have := hP.1.1.2.1; omega
    exact Nat.pos_of_ne_zero hne
  have hyP : y < P := by
    by_cases hge : P ≤ y
    · have : s * P ≤ s * y := Nat.mul_le_mul_left s hge; omega
    · omega
  have hcong : (s * y) % u = (m * P) % u := by
    rw [hsy, Nat.add_mul_mod_self_right]
  exact stabilizer_not_coprime hvc hP hgens hs hm1 hm_lt hy1 hyP hcong

-- Scale-invariant {2,3}-smooth S >= 6 with 12*S <= q1 < 16*S for all q1 >= 72
private theorem exists_pow2_bracket : ∀ n : Nat, 72 ≤ n → ∃ k : Nat, 72 * 2 ^ k ≤ n ∧ n < 144 * 2 ^ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h144 : n < 144
    · exact ⟨0, by simp; omega, by simp; omega⟩
    · have hhalf : 72 ≤ n / 2 := by omega
      obtain ⟨k, hlo, hhi⟩ := ih (n / 2) (by omega) hhalf
      refine ⟨k + 1, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

private theorem isSmooth23_pow2 (k : Nat) : IsSmooth [2, 3] (2 ^ k) := by
  induction k with
  | zero => exact IsSmooth.one
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact IsSmooth.mul 2 (2 ^ k) (by simp) ih

private theorem exists_smooth23_scale {q1 : Nat} (hq : 72 ≤ q1) :
    ∃ S : Nat, 6 ≤ S ∧ IsSmooth [2, 3] S ∧ 12 * S ≤ q1 ∧ q1 < 16 * S := by
  obtain ⟨k, hlo, hhi⟩ := exists_pow2_bracket q1 hq
  have hp2 : 1 ≤ 2 ^ k := by
    induction k with | zero => simp | succ k ih => rw [Nat.pow_succ]; omega
  have hs2 : IsSmooth [2, 3] (2 ^ k) := isSmooth23_pow2 k
  by_cases h1 : q1 < 96 * 2 ^ k
  · refine ⟨6 * 2 ^ k, by omega, ?_, by omega, by omega⟩
    have h6 : IsSmooth [2, 3] 6 := IsSmooth.mul 2 3 (by simp) (IsSmooth.mul 3 1 (by simp) IsSmooth.one)
    exact isSmooth_mul h6 hs2
  · by_cases h2 : q1 < 108 * 2 ^ k
    · refine ⟨8 * 2 ^ k, by omega, ?_, by omega, by omega⟩
      have h8 : IsSmooth [2, 3] 8 := IsSmooth.mul 2 4 (by simp) (IsSmooth.mul 2 2 (by simp) (IsSmooth.mul 2 1 (by simp) IsSmooth.one))
      exact isSmooth_mul h8 hs2
    · refine ⟨9 * 2 ^ k, by omega, ?_, by omega, by omega⟩
      have h9 : IsSmooth [2, 3] 9 := IsSmooth.mul 3 3 (by simp) (IsSmooth.mul 3 1 (by simp) IsSmooth.one)
      exact isSmooth_mul h9 hs2

-- ============================================================================
-- MODULE 4: COMPACT CRT REFLECTION ENGINE & BRANCH A1 / A2 FULL CLOSURE
-- ============================================================================

inductive WTree where
  | leaf (wits : List (Nat × Nat))
  | split (p : Nat) (children : List WTree)

private def K235 : Nat := 13996800000
private def K2357 : Nat := 33606316800000

private def hasGe7 (n : Nat) : Bool := n == 0 || K235 % n != 0
private def hasGe11 (n : Nat) : Bool := n == 0 || K2357 % n != 0
private def hasGe7Pos (n : Nat) : Bool := K235 % n != 0
private def hasGe11Pos (n : Nat) : Bool := K2357 % n != 0

private theorem hasGe7Pos_true {p n : Nat} (hp : IsPrime p) (hp7 : 7 ≤ p)
    (_hn : 1 ≤ n) (hd : p ∣ n) : hasGe7Pos n = true := by
  unfold hasGe7Pos
  suffices K235 % n ≠ 0 by
    have h1 : (K235 % n == 0) = false := beq_false_of_ne this
    simp [bne, h1]
  intro hmod
  have hndvd : n ∣ K235 := Nat.dvd_of_mod_eq_zero hmod
  have hpdvd : p ∣ 2 ^ 11 * 3 ^ 7 * 5 ^ 5 := by
    have hK : K235 = 2 ^ 11 * 3 ^ 7 * 5 ^ 5 := by decide
    rw [← hK]; exact Nat.dvd_trans hd hndvd
  rcases prime_dvd_mul hp hpdvd with h23 | h5
  · rcases prime_dvd_mul hp h23 with h2 | h3
    · have := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h2); omega
    · have := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h3); omega
  · have := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h5); omega

private theorem hasGe11Pos_true {p n : Nat} (hp : IsPrime p) (hp11 : 11 ≤ p)
    (_hn : 1 ≤ n) (hd : p ∣ n) : hasGe11Pos n = true := by
  unfold hasGe11Pos
  suffices K2357 % n ≠ 0 by
    have h1 : (K2357 % n == 0) = false := beq_false_of_ne this
    simp [bne, h1]
  intro hmod
  have hndvd : n ∣ K2357 := Nat.dvd_of_mod_eq_zero hmod
  have hpdvd : p ∣ 2 ^ 11 * 3 ^ 7 * 5 ^ 5 * 7 ^ 4 := by
    have hK : K2357 = 2 ^ 11 * 3 ^ 7 * 5 ^ 5 * 7 ^ 4 := by decide
    rw [← hK]; exact Nat.dvd_trans hd hndvd
  rcases prime_dvd_mul hp hpdvd with h235 | h7
  · rcases prime_dvd_mul hp h235 with h23 | h5
    · rcases prime_dvd_mul hp h23 with h2 | h3
      · have := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h2); omega
      · have := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h3); omega
    · have := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h5); omega
  · have := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h7); omega

private theorem hasGe7_true {p n : Nat} (hp : IsPrime p) (hp7 : 7 ≤ p)
    (hd : p ∣ n) : hasGe7 n = true := by
  unfold hasGe7
  by_cases h0 : n = 0
  · subst h0; decide
  · have hpos := hasGe7Pos_true hp hp7 (by omega) hd
    unfold hasGe7Pos at hpos; simp [hpos]

private theorem hasGe11_true {p n : Nat} (hp : IsPrime p) (hp11 : 11 ≤ p)
    (hd : p ∣ n) : hasGe11 n = true := by
  unfold hasGe11
  by_cases h0 : n = 0
  · subst h0; decide
  · have hpos := hasGe11Pos_true hp hp11 (by omega) hd
    unfold hasGe11Pos at hpos; simp [hpos]

-- Pure Nat representation of (c, e): (cNeg, cMag, eNeg, eMag)
private def signedInt (neg : Bool) (mag : Nat) : Int :=
  if neg then -(mag : Int) else (mag : Int)

private def crossDetNat (w0 w : Bool × Nat × Bool × Nat) : Nat :=
  let (cn0, cm0, en0, em0) := w0
  let (cn, cm, en, em) := w
  let p1 := cm0 * em
  let p2 := cm * em0
  let s1 := cn0 != en
  let s2 := cn != en0
  if s1 == s2 then (if p1 ≥ p2 then p1 - p2 else p2 - p1) else p1 + p2

private theorem crossDetNat_eq (w0 w : Bool × Nat × Bool × Nat) :
    crossDetNat w0 w =
      Int.natAbs (signedInt w0.1 w0.2.1 * signedInt w.2.2.1 w.2.2.2 -
                  signedInt w.1 w.2.1 * signedInt w0.2.2.1 w0.2.2.2) := by
  rcases w0 with ⟨cn0, cm0, en0, em0⟩
  rcases w with ⟨cn, cm, en, em⟩
  cases cn0 <;> cases en0 <;> cases cn <;> cases en <;>
    simp [crossDetNat, signedInt, Int.mul_neg, Int.neg_mul, Int.neg_neg] <;>
    (try split) <;> omega

private def canCoverDiffA1 : List (Bool × Nat × Bool × Nat) →
    Option ((Bool × Nat × Bool × Nat) × Nat) → Option ((Bool × Nat × Bool × Nat) × Nat) →
    Option ((Bool × Nat × Bool × Nat) × Nat) → Option ((Bool × Nat × Bool × Nat) × Nat) → Bool
  | [], _, _, _, _ => true
  | w :: rest, s1, s2, s3, s4 =>
    match s1 with
    | none => canCoverDiffA1 rest (some (w, 0)) s2 s3 s4
    | some (w0, g) =>
      let ng := Nat.gcd g (crossDetNat w0 w)
      (if hasGe7 ng then canCoverDiffA1 rest (some (w0, ng)) s2 s3 s4 else false) ||
      match s2 with
      | none => canCoverDiffA1 rest s1 (some (w, 0)) s3 s4
      | some (w0, g) =>
        let ng := Nat.gcd g (crossDetNat w0 w)
        (if hasGe7 ng then canCoverDiffA1 rest s1 (some (w0, ng)) s3 s4 else false) ||
        match s3 with
        | none => canCoverDiffA1 rest s1 s2 (some (w, 0)) s4
        | some (w0, g) =>
          let ng := Nat.gcd g (crossDetNat w0 w)
          (if hasGe7 ng then canCoverDiffA1 rest s1 s2 (some (w0, ng)) s4 else false) ||
          match s4 with
          | none => canCoverDiffA1 rest s1 s2 s3 (some (w, 0))
          | some (w0, g) =>
            let ng := Nat.gcd g (crossDetNat w0 w)
            if hasGe7 ng then canCoverDiffA1 rest s1 s2 s3 (some (w0, ng)) else false

private def canCoverDiffA2 : List (Bool × Nat × Bool × Nat) →
    Option ((Bool × Nat × Bool × Nat) × Nat) → Option ((Bool × Nat × Bool × Nat) × Nat) →
    Option ((Bool × Nat × Bool × Nat) × Nat) → Option ((Bool × Nat × Bool × Nat) × Nat) → Bool
  | [], _, _, _, _ => true
  | w :: rest, s5, s2, s3, s4 =>
    (match s5 with
    | none => canCoverDiffA2 rest (some (w, 0)) s2 s3 s4
    | some (w0, g) =>
      let ng := Nat.gcd g (crossDetNat w0 w)
      if ng % 5 == 0 then canCoverDiffA2 rest (some (w0, ng)) s2 s3 s4 else false) ||
    match s2 with
    | none => canCoverDiffA2 rest s5 (some (w, 0)) s3 s4
    | some (w0, g) =>
      let ng := Nat.gcd g (crossDetNat w0 w)
      (if hasGe11 ng then canCoverDiffA2 rest s5 (some (w0, ng)) s3 s4 else false) ||
      match s3 with
      | none => canCoverDiffA2 rest s5 s2 (some (w, 0)) s4
      | some (w0, g) =>
        let ng := Nat.gcd g (crossDetNat w0 w)
        (if hasGe11 ng then canCoverDiffA2 rest s5 s2 (some (w0, ng)) s4 else false) ||
        match s4 with
        | none => canCoverDiffA2 rest s5 s2 s3 (some (w, 0))
        | some (w0, g) =>
          let ng := Nat.gcd g (crossDetNat w0 w)
          if hasGe11 ng then canCoverDiffA2 rest s5 s2 s3 (some (w0, ng)) else false

private def canCoverExact4A1 : List Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _ => true
  | v :: rest, g1, g2, g3, g4 =>
    if g1 == 0 then
      if hasGe7Pos v then canCoverExact4A1 rest v g2 g3 g4 else false
    else
      (let ng := Nat.gcd g1 v
       if hasGe7Pos ng then canCoverExact4A1 rest ng g2 g3 g4 else false) ||
      if g2 == 0 then
        if hasGe7Pos v then canCoverExact4A1 rest g1 v g3 g4 else false
      else
        (let ng := Nat.gcd g2 v
         if hasGe7Pos ng then canCoverExact4A1 rest g1 ng g3 g4 else false) ||
        if g3 == 0 then
          if hasGe7Pos v then canCoverExact4A1 rest g1 g2 v g4 else false
        else
          (let ng := Nat.gcd g3 v
           if hasGe7Pos ng then canCoverExact4A1 rest g1 g2 ng g4 else false) ||
          if g4 == 0 then
            if hasGe7Pos v then canCoverExact4A1 rest g1 g2 g3 v else false
          else
            let ng := Nat.gcd g4 v
            if hasGe7Pos ng then canCoverExact4A1 rest g1 g2 g3 ng else false

private def canCoverExact3A2 : List Nat → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | v :: rest, g2, g3, g4 =>
    if v % 5 == 0 then canCoverExact3A2 rest g2 g3 g4
    else if g2 == 0 then
      if hasGe11Pos v then canCoverExact3A2 rest v g3 g4 else false
    else
      (let ng := Nat.gcd g2 v
       if hasGe11Pos ng then canCoverExact3A2 rest ng g3 g4 else false) ||
      if g3 == 0 then
        if hasGe11Pos v then canCoverExact3A2 rest g2 v g4 else false
      else
        (let ng := Nat.gcd g3 v
         if hasGe11Pos ng then canCoverExact3A2 rest g2 ng g4 else false) ||
        if g4 == 0 then
          if hasGe11Pos v then canCoverExact3A2 rest g2 g3 v else false
        else
          let ng := Nat.gcd g4 v
          if hasGe11Pos ng then canCoverExact3A2 rest g2 g3 ng else false

-- ============================================================================
-- SLOT-CHECKER SOUNDNESS PROOFS
-- ============================================================================

private def WitDiv (Q S p : Nat) (w : Bool × Nat × Bool × Nat) : Prop :=
  (p : Int) ∣ signedInt w.1 w.2.1 * (Q : Int) + signedInt w.2.2.1 w.2.2.2 * (S : Int)

private def SlotOk (Q S p : Nat) : Option ((Bool × Nat × Bool × Nat) × Nat) → Prop
  | none => True
  | some (w0, g) => WitDiv Q S p w0 ∧ (p ∣ g)

private theorem cross_det_dvd_nat {Q S p : Nat} {w0 w : Bool × Nat × Bool × Nat}
    (hcopS : Nat.Coprime p S) (h0 : WitDiv Q S p w0) (h1 : WitDiv Q S p w) :
    p ∣ crossDetNat w0 w := by
  rw [crossDetNat_eq]
  unfold WitDiv at h0 h1
  let c0 := signedInt w0.1 w0.2.1
  let e0 := signedInt w0.2.2.1 w0.2.2.2
  let c := signedInt w.1 w.2.1
  let e := signedInt w.2.2.1 w.2.2.2
  change (p : Int) ∣ c0 * (Q : Int) + e0 * (S : Int) at h0
  change (p : Int) ∣ c * (Q : Int) + e * (S : Int) at h1
  change p ∣ Int.natAbs (c0 * e - c * e0)
  obtain ⟨k0, hk0⟩ := h0
  obtain ⟨k1, hk1⟩ := h1
  have hcomb : (c0 * e - c * e0) * (S : Int) = (p : Int) * (c0 * k1 - c * k0) := by
    have ha : c0 * (c * (Q : Int) + e * (S : Int)) - c * (c0 * (Q : Int) + e0 * (S : Int)) =
        (c0 * e - c * e0) * (S : Int) := by
      rw [Int.mul_add, Int.mul_add, Int.sub_mul]
      have hq : c0 * (c * (Q : Int)) = c * (c0 * (Q : Int)) := by rw [Int.mul_left_comm]
      have hs1 : c0 * (e * (S : Int)) = (c0 * e) * (S : Int) := by rw [Int.mul_assoc]
      have hs2 : c * (e0 * (S : Int)) = (c * e0) * (S : Int) := by rw [Int.mul_assoc]
      omega
    rw [← ha, hk0, hk1]
    rw [Int.mul_sub, Int.mul_left_comm c0 (p : Int) k1, Int.mul_left_comm c (p : Int) k0]
  have hdvd_nat : p ∣ Int.natAbs (c0 * e - c * e0) * S := by
    refine ⟨Int.natAbs (c0 * k1 - c * k0), ?_⟩
    have h1' : Int.natAbs ((c0 * e - c * e0) * (S : Int)) = Int.natAbs ((p : Int) * (c0 * k1 - c * k0)) :=
      congrArg Int.natAbs hcomb
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1'
    exact h1'
  exact coprime_dvd_of_dvd_mul hcopS (by rw [Nat.mul_comm]; exact hdvd_nat)

private theorem bool_or_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> simp_all

private theorem perm4_12 {p a b c d : Nat} (h : p ∈ [a, b, c, d]) : p ∈ [b, a, c, d] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp

private theorem perm4_13 {p a b c d : Nat} (h : p ∈ [a, b, c, d]) : p ∈ [c, b, a, d] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp

private theorem perm4_14 {p a b c d : Nat} (h : p ∈ [a, b, c, d]) : p ∈ [d, b, c, a] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp

private theorem perm4_23 {p a b c d : Nat} (h : p ∈ [a, b, c, d]) : p ∈ [a, c, b, d] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp

private theorem perm4_24 {p a b c d : Nat} (h : p ∈ [a, b, c, d]) : p ∈ [a, d, c, b] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp

private theorem perm4_34 {p a b c d : Nat} (h : p ∈ [a, b, c, d]) : p ∈ [a, b, d, c] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp

private theorem canCoverDiffA1_sound (Q S : Nat) :
    ∀ (ws : List (Bool × Nat × Bool × Nat))
      (s1 s2 s3 s4 : Option ((Bool × Nat × Bool × Nat) × Nat)),
      canCoverDiffA1 ws s1 s2 s3 s4 = false →
      (s1 = none → s2 = none) → (s2 = none → s3 = none) → (s3 = none → s4 = none) →
      ∀ p1 p2 p3 p4 : Nat,
        IsPrime p1 → 7 ≤ p1 → Nat.Coprime p1 S →
        IsPrime p2 → 7 ≤ p2 → Nat.Coprime p2 S →
        IsPrime p3 → 7 ≤ p3 → Nat.Coprime p3 S →
        IsPrime p4 → 7 ≤ p4 → Nat.Coprime p4 S →
        SlotOk Q S p1 s1 → SlotOk Q S p2 s2 → SlotOk Q S p3 s3 → SlotOk Q S p4 s4 →
        (∀ w ∈ ws, ∃ p ∈ [p1, p2, p3, p4], WitDiv Q S p w) →
        False
  | [], _, _, _, _, hf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [canCoverDiffA1] at hf
  | w :: rest, s1, s2, s3, s4, hf, hi1, hi2, hi3,
    p1, p2, p3, p4, hp1, h71, hc1, hp2, h72, hc2, hp3, h73, hc3, hp4, h74, hc4,
    hs1, hs2, hs3, hs4, hall => by
    have hhead := hall w (by simp)
    have hrest : ∀ x ∈ rest, ∃ p ∈ [p1, p2, p3, p4], WitDiv Q S p x :=
      fun x hx => hall x (by simp [hx])
    obtain ⟨p, hpmem, hpdiv⟩ := hhead
    simp only [List.mem_cons, List.not_mem_nil, or_false, eq_comm (a := p)] at hpmem
    cases s1 with
    | none =>
      have hs2n : s2 = none := hi1 rfl
      have hs3n : s3 = none := hi2 hs2n
      have hs4n : s4 = none := hi3 hs3n
      subst hs2n hs3n hs4n
      simp only [canCoverDiffA1] at hf
      rcases hpmem with rfl | rfl | rfl | rfl
      · exact canCoverDiffA1_sound Q S rest (some (w, 0)) none none none hf
          (by intro h; cases h) (fun _ => rfl) (fun _ => rfl)
          p1 p2 p3 p4 hp1 h71 hc1 hp2 h72 hc2 hp3 h73 hc3 hp4 h74 hc4
          ⟨hpdiv, Nat.dvd_zero p1⟩ trivial trivial trivial hrest
      · exact canCoverDiffA1_sound Q S rest (some (w, 0)) none none none hf
          (by intro h; cases h) (fun _ => rfl) (fun _ => rfl)
          p2 p1 p3 p4 hp2 h72 hc2 hp1 h71 hc1 hp3 h73 hc3 hp4 h74 hc4
          ⟨hpdiv, Nat.dvd_zero p2⟩ trivial trivial trivial
          (fun x hx => let ⟨q, hq, hd⟩ := hrest x hx; ⟨q, perm4_12 hq, hd⟩)
      · exact canCoverDiffA1_sound Q S rest (some (w, 0)) none none none hf
          (by intro h; cases h) (fun _ => rfl) (fun _ => rfl)
          p3 p2 p1 p4 hp3 h73 hc3 hp2 h72 hc2 hp1 h71 hc1 hp4 h74 hc4
          ⟨hpdiv, Nat.dvd_zero p3⟩ trivial trivial trivial
          (fun x hx => let ⟨q, hq, hd⟩ := hrest x hx; ⟨q, perm4_13 hq, hd⟩)
      · exact canCoverDiffA1_sound Q S rest (some (w, 0)) none none none hf
          (by intro h; cases h) (fun _ => rfl) (fun _ => rfl)
          p4 p2 p3 p1 hp4 h74 hc4 hp2 h72 hc2 hp3 h73 hc3 hp1 h71 hc1
          ⟨hpdiv, Nat.dvd_zero p4⟩ trivial trivial trivial
          (fun x hx => let ⟨q, hq, hd⟩ := hrest x hx; ⟨q, perm4_14 hq, hd⟩)
    | some t1 =>
      rcases t1 with ⟨w1, g1⟩
      simp only [canCoverDiffA1] at hf
      obtain ⟨hf1, hf_rem1⟩ := bool_or_false hf
      rcases hpmem with rfl | hpmem2
      · have hng : p1 ∣ Nat.gcd g1 (crossDetNat w1 w) :=
          Nat.dvd_gcd hs1.2 (cross_det_dvd_nat hc1 hs1.1 hpdiv)
        rw [hasGe7_true hp1 h71 hng] at hf1; simp only [ite_true] at hf1
        exact canCoverDiffA1_sound Q S rest (some (w1, Nat.gcd g1 (crossDetNat w1 w))) s2 s3 s4 hf1
          (by intro h; cases h) hi2 hi3
          p1 p2 p3 p4 hp1 h71 hc1 hp2 h72 hc2 hp3 h73 hc3 hp4 h74 hc4
          ⟨hs1.1, hng⟩ hs2 hs3 hs4 hrest
      · cases s2 with
        | none =>
          have hs3n : s3 = none := hi2 rfl
          have hs4n : s4 = none := hi3 hs3n
          subst hs3n hs4n
          rcases hpmem2 with rfl | rfl | rfl
          · exact canCoverDiffA1_sound Q S rest (some (w1, g1)) (some (w, 0)) none none hf_rem1
              (by intro h; cases h) (by intro h; cases h) (fun _ => rfl)
              p1 p2 p3 p4 hp1 h71 hc1 hp2 h72 hc2 hp3 h73 hc3 hp4 h74 hc4
              hs1 ⟨hpdiv, Nat.dvd_zero p2⟩ trivial trivial hrest
          · exact canCoverDiffA1_sound Q S rest (some (w1, g1)) (some (w, 0)) none none hf_rem1
              (by intro h; cases h) (by intro h; cases h) (fun _ => rfl)
              p1 p3 p2 p4 hp1 h71 hc1 hp3 h73 hc3 hp2 h72 hc2 hp4 h74 hc4
              hs1 ⟨hpdiv, Nat.dvd_zero p3⟩ trivial trivial
              (fun x hx => let ⟨q, hq, hd⟩ := hrest x hx; ⟨q, perm4_23 hq, hd⟩)
          · exact canCoverDiffA1_sound Q S rest (some (w1, g1)) (some (w, 0)) none none hf_rem1
              (by intro h; cases h) (by intro h; cases h) (fun _ => rfl)
              p1 p4 p3 p2 hp1 h71 hc1 hp4 h74 hc4 hp3 h73 hc3 hp2 h72 hc2
              hs1 ⟨hpdiv, Nat.dvd_zero p4⟩ trivial trivial
              (fun x hx => let ⟨q, hq, hd⟩ := hrest x hx; ⟨q, perm4_24 hq, hd⟩)
        | some t2 =>
          rcases t2 with ⟨w2, g2⟩
          obtain ⟨hf2, hf_rem2⟩ := bool_or_false hf_rem1
          rcases hpmem2 with rfl | hpmem3
          · have hng : p2 ∣ Nat.gcd g2 (crossDetNat w2 w) :=
              Nat.dvd_gcd hs2.2 (cross_det_dvd_nat hc2 hs2.1 hpdiv)
            rw [hasGe7_true hp2 h72 hng] at hf2; simp only [ite_true] at hf2
            exact canCoverDiffA1_sound Q S rest (some (w1, g1)) (some (w2, Nat.gcd g2 (crossDetNat w2 w))) s3 s4 hf2
              (by intro h; cases h) (by intro h; cases h) hi3
              p1 p2 p3 p4 hp1 h71 hc1 hp2 h72 hc2 hp3 h73 hc3 hp4 h74 hc4
              hs1 ⟨hs2.1, hng⟩ hs3 hs4 hrest
          · cases s3 with
            | none =>
              have hs4n : s4 = none := hi3 rfl
              subst hs4n
              rcases hpmem3 with rfl | rfl
              · exact canCoverDiffA1_sound Q S rest (some (w1, g1)) (some (w2, g2)) (some (w, 0)) none hf_rem2
                  (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
                  p1 p2 p3 p4 hp1 h71 hc1 hp2 h72 hc2 hp3 h73 hc3 hp4 h74 hc4
                  hs1 hs2 ⟨hpdiv, Nat.dvd_zero p3⟩ trivial hrest
              · exact canCoverDiffA1_sound Q S rest (some (w1, g1)) (some (w2, g2)) (some (w, 0)) none hf_rem2
                  (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
                  p1 p2 p4 p3 hp1 h71 hc1 hp2 h72 hc2 hp4 h74 hc4 hp3 h73 hc3
                  hs1 hs2 ⟨hpdiv, Nat.dvd_zero p4⟩ trivial
                  (fun x hx => let ⟨q, hq, hd⟩ := hrest x hx; ⟨q, perm4_34 hq, hd⟩)
            | some t3 =>
              rcases t3 with ⟨w3, g3⟩
              obtain ⟨hf3, hf_rem3⟩ := bool_or_false hf_rem2
              rcases hpmem3 with rfl | rfl
              · have hng : p3 ∣ Nat.gcd g3 (crossDetNat w3 w) :=
                  Nat.dvd_gcd hs3.2 (cross_det_dvd_nat hc3 hs3.1 hpdiv)
                rw [hasGe7_true hp3 h73 hng] at hf3; simp only [ite_true] at hf3
                exact canCoverDiffA1_sound Q S rest (some (w1, g1)) (some (w2, g2))
                  (some (w3, Nat.gcd g3 (crossDetNat w3 w))) s4 hf3
                  (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
                  p1 p2 p3 p4 hp1 h71 hc1 hp2 h72 hc2 hp3 h73 hc3 hp4 h74 hc4
                  hs1 hs2 ⟨hs3.1, hng⟩ hs4 hrest
              · cases s4 with
                | none =>
                  exact canCoverDiffA1_sound Q S rest (some (w1, g1)) (some (w2, g2))
                    (some (w3, g3)) (some (w, 0)) hf_rem3
                    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
                    p1 p2 p3 p4 hp1 h71 hc1 hp2 h72 hc2 hp3 h73 hc3 hp4 h74 hc4
                    hs1 hs2 hs3 ⟨hpdiv, Nat.dvd_zero p4⟩ hrest
                | some t4 =>
                  rcases t4 with ⟨w4, g4⟩
                  have hng : p4 ∣ Nat.gcd g4 (crossDetNat w4 w) :=
                    Nat.dvd_gcd hs4.2 (cross_det_dvd_nat hc4 hs4.1 hpdiv)
                  dsimp only at hf_rem3; rw [hasGe7_true hp4 h74 hng] at hf_rem3; simp only [ite_true] at hf_rem3
                  exact canCoverDiffA1_sound Q S rest (some (w1, g1)) (some (w2, g2))
                    (some (w3, g3)) (some (w4, Nat.gcd g4 (crossDetNat w4 w))) hf_rem3
                    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
                    p1 p2 p3 p4 hp1 h71 hc1 hp2 h72 hc2 hp3 h73 hc3 hp4 h74 hc4
                    hs1 hs2 hs3 ⟨hs4.1, hng⟩ hrest

private theorem canCoverDiffA2_sound (Q S : Nat) :
    ∀ (ws : List (Bool × Nat × Bool × Nat))
      (s5 s2 s3 s4 : Option ((Bool × Nat × Bool × Nat) × Nat)),
      canCoverDiffA2 ws s5 s2 s3 s4 = false →
      (s2 = none → s3 = none) → (s3 = none → s4 = none) →
      ∀ p2 p3 p4 : Nat,
        Nat.Coprime 5 S →
        IsPrime p2 → 11 ≤ p2 → Nat.Coprime p2 S →
        IsPrime p3 → 11 ≤ p3 → Nat.Coprime p3 S →
        IsPrime p4 → 11 ≤ p4 → Nat.Coprime p4 S →
        SlotOk Q S 5 s5 → SlotOk Q S p2 s2 → SlotOk Q S p3 s3 → SlotOk Q S p4 s4 →
        (∀ w ∈ ws, ∃ p ∈ [5, p2, p3, p4], WitDiv Q S p w) →
        False
  | [], _, _, _, _, hf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [canCoverDiffA2] at hf
  | w :: rest, s5, s2, s3, s4, hf, hi2, hi3,
    p2, p3, p4, hc5, hp2, h112, hc2, hp3, h113, hc3, hp4, h114, hc4,
    hs5, hs2, hs3, hs4, hall => by
    have hhead := hall w (by simp)
    have hrest : ∀ x ∈ rest, ∃ p ∈ [5, p2, p3, p4], WitDiv Q S p x :=
      fun x hx => hall x (by simp [hx])
    obtain ⟨p, hpmem, hpdiv⟩ := hhead
    simp only [List.mem_cons, List.not_mem_nil, or_false, eq_comm (a := p)] at hpmem
    simp only [canCoverDiffA2] at hf
    obtain ⟨hf5, hf_rem5⟩ := bool_or_false hf
    rcases hpmem with rfl | hpmem2
    · cases s5 with
      | none =>
        exact canCoverDiffA2_sound Q S rest (some (w, 0)) s2 s3 s4 hf5 hi2 hi3
          p2 p3 p4 hc5 hp2 h112 hc2 hp3 h113 hc3 hp4 h114 hc4
          ⟨hpdiv, Nat.dvd_zero 5⟩ hs2 hs3 hs4 hrest
      | some t5 =>
        rcases t5 with ⟨w5, g5⟩
        have hng : 5 ∣ Nat.gcd g5 (crossDetNat w5 w) :=
          Nat.dvd_gcd hs5.2 (cross_det_dvd_nat hc5 hs5.1 hpdiv)
        have hmod : (Nat.gcd g5 (crossDetNat w5 w) % 5 == 0) = true := by
          simp [Nat.mod_eq_zero_of_dvd hng]
        dsimp only at hf5; rw [hmod] at hf5; simp only [ite_true] at hf5
        exact canCoverDiffA2_sound Q S rest (some (w5, Nat.gcd g5 (crossDetNat w5 w))) s2 s3 s4 hf5 hi2 hi3
          p2 p3 p4 hc5 hp2 h112 hc2 hp3 h113 hc3 hp4 h114 hc4
          ⟨hs5.1, hng⟩ hs2 hs3 hs4 hrest
    · cases s2 with
      | none =>
        have hs3n : s3 = none := hi2 rfl
        have hs4n : s4 = none := hi3 hs3n
        subst hs3n hs4n
        rcases hpmem2 with rfl | rfl | rfl
        · exact canCoverDiffA2_sound Q S rest s5 (some (w, 0)) none none hf_rem5
            (by intro h; cases h) (fun _ => rfl)
            p2 p3 p4 hc5 hp2 h112 hc2 hp3 h113 hc3 hp4 h114 hc4
            hs5 ⟨hpdiv, Nat.dvd_zero p2⟩ trivial trivial hrest
        · exact canCoverDiffA2_sound Q S rest s5 (some (w, 0)) none none hf_rem5
            (by intro h; cases h) (fun _ => rfl)
            p3 p2 p4 hc5 hp3 h113 hc3 hp2 h112 hc2 hp4 h114 hc4
            hs5 ⟨hpdiv, Nat.dvd_zero p3⟩ trivial trivial
            (fun x hx => let ⟨q, hq, hd⟩ := hrest x hx; ⟨q, perm4_23 hq, hd⟩)
        · exact canCoverDiffA2_sound Q S rest s5 (some (w, 0)) none none hf_rem5
            (by intro h; cases h) (fun _ => rfl)
            p4 p3 p2 hc5 hp4 h114 hc4 hp3 h113 hc3 hp2 h112 hc2
            hs5 ⟨hpdiv, Nat.dvd_zero p4⟩ trivial trivial
            (fun x hx => let ⟨q, hq, hd⟩ := hrest x hx; ⟨q, perm4_24 hq, hd⟩)
      | some t2 =>
        rcases t2 with ⟨w2, g2⟩
        obtain ⟨hf2, hf_rem2⟩ := bool_or_false hf_rem5
        rcases hpmem2 with rfl | hpmem3
        · have hng : p2 ∣ Nat.gcd g2 (crossDetNat w2 w) :=
            Nat.dvd_gcd hs2.2 (cross_det_dvd_nat hc2 hs2.1 hpdiv)
          rw [hasGe11_true hp2 h112 hng] at hf2; simp only [ite_true] at hf2
          exact canCoverDiffA2_sound Q S rest s5 (some (w2, Nat.gcd g2 (crossDetNat w2 w))) s3 s4 hf2
            (by intro h; cases h) hi3
            p2 p3 p4 hc5 hp2 h112 hc2 hp3 h113 hc3 hp4 h114 hc4
            hs5 ⟨hs2.1, hng⟩ hs3 hs4 hrest
        · cases s3 with
          | none =>
            have hs4n : s4 = none := hi3 rfl
            subst hs4n
            rcases hpmem3 with rfl | rfl
            · exact canCoverDiffA2_sound Q S rest s5 (some (w2, g2)) (some (w, 0)) none hf_rem2
                (by intro h; cases h) (by intro h; cases h)
                p2 p3 p4 hc5 hp2 h112 hc2 hp3 h113 hc3 hp4 h114 hc4
                hs5 hs2 ⟨hpdiv, Nat.dvd_zero p3⟩ trivial hrest
            · exact canCoverDiffA2_sound Q S rest s5 (some (w2, g2)) (some (w, 0)) none hf_rem2
                (by intro h; cases h) (by intro h; cases h)
                p2 p4 p3 hc5 hp2 h112 hc2 hp4 h114 hc4 hp3 h113 hc3
                hs5 hs2 ⟨hpdiv, Nat.dvd_zero p4⟩ trivial
                (fun x hx => let ⟨q, hq, hd⟩ := hrest x hx; ⟨q, perm4_34 hq, hd⟩)
          | some t3 =>
            rcases t3 with ⟨w3, g3⟩
            obtain ⟨hf3, hf_rem3⟩ := bool_or_false hf_rem2
            rcases hpmem3 with rfl | rfl
            · have hng : p3 ∣ Nat.gcd g3 (crossDetNat w3 w) :=
                Nat.dvd_gcd hs3.2 (cross_det_dvd_nat hc3 hs3.1 hpdiv)
              rw [hasGe11_true hp3 h113 hng] at hf3; simp only [ite_true] at hf3
              exact canCoverDiffA2_sound Q S rest s5 (some (w2, g2))
                (some (w3, Nat.gcd g3 (crossDetNat w3 w))) s4 hf3
                (by intro h; cases h) (by intro h; cases h)
                p2 p3 p4 hc5 hp2 h112 hc2 hp3 h113 hc3 hp4 h114 hc4
                hs5 hs2 ⟨hs3.1, hng⟩ hs4 hrest
            · cases s4 with
              | none =>
                exact canCoverDiffA2_sound Q S rest s5 (some (w2, g2))
                  (some (w3, g3)) (some (w, 0)) hf_rem3
                  (by intro h; cases h) (by intro h; cases h)
                  p2 p3 p4 hc5 hp2 h112 hc2 hp3 h113 hc3 hp4 h114 hc4
                  hs5 hs2 hs3 ⟨hpdiv, Nat.dvd_zero p4⟩ hrest
              | some t4 =>
                rcases t4 with ⟨w4, g4⟩
                have hng : p4 ∣ Nat.gcd g4 (crossDetNat w4 w) :=
                  Nat.dvd_gcd hs4.2 (cross_det_dvd_nat hc4 hs4.1 hpdiv)
                dsimp only at hf_rem3; rw [hasGe11_true hp4 h114 hng] at hf_rem3; simp only [ite_true] at hf_rem3
                exact canCoverDiffA2_sound Q S rest s5 (some (w2, g2))
                  (some (w3, g3)) (some (w4, Nat.gcd g4 (crossDetNat w4 w))) hf_rem3
                  (by intro h; cases h) (by intro h; cases h)
                  p2 p3 p4 hc5 hp2 h112 hc2 hp3 h113 hc3 hp4 h114 hc4
                  hs5 hs2 hs3 ⟨hs4.1, hng⟩ hrest

private theorem canCoverExact4A1_sound :
    ∀ (vs : List Nat) (g1 g2 g3 g4 : Nat),
      canCoverExact4A1 vs g1 g2 g3 g4 = false →
      (g1 = 0 → g2 = 0) → (g2 = 0 → g3 = 0) → (g3 = 0 → g4 = 0) →
      ∀ p1 p2 p3 p4 : Nat,
        IsPrime p1 → 7 ≤ p1 → IsPrime p2 → 7 ≤ p2 →
        IsPrime p3 → 7 ≤ p3 → IsPrime p4 → 7 ≤ p4 →
        p1 ∣ g1 → p2 ∣ g2 → p3 ∣ g3 → p4 ∣ g4 →
        (∀ v ∈ vs, 1 ≤ v ∧ ∃ p ∈ [p1, p2, p3, p4], p ∣ v) →
        False
  | [], _, _, _, _, hf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [canCoverExact4A1] at hf
  | v :: rest, g1, g2, g3, g4, hf, hi1, hi2, hi3,
    p1, p2, p3, p4, hp1, h71, hp2, h72, hp3, h73, hp4, h74,
    hd1, hd2, hd3, hd4, hall => by
    obtain ⟨hv1, p, hpmem, hpdiv⟩ := hall v (by simp)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ ∃ q ∈ [p1, p2, p3, p4], q ∣ x :=
      fun x hx => hall x (by simp [hx])
    simp only [List.mem_cons, List.not_mem_nil, or_false, eq_comm (a := p)] at hpmem
    simp only [canCoverExact4A1] at hf
    by_cases hg1 : g1 = 0
    · have hg2 : g2 = 0 := hi1 hg1
      have hg3 : g3 = 0 := hi2 hg2
      have hg4 : g4 = 0 := hi3 hg3
      subst hg1 hg2 hg3 hg4
      simp only [beq_self_eq_true, ite_true] at hf
      rcases hpmem with rfl | rfl | rfl | rfl
      · rw [hasGe7Pos_true hp1 h71 hv1 hpdiv] at hf; simp only [ite_true] at hf
        exact canCoverExact4A1_sound rest v 0 0 0 hf (by omega) (fun _ => rfl) (fun _ => rfl)
          p1 p2 p3 p4 hp1 h71 hp2 h72 hp3 h73 hp4 h74 hpdiv (Nat.dvd_zero _) (Nat.dvd_zero _) (Nat.dvd_zero _) hrest
      · rw [hasGe7Pos_true hp2 h72 hv1 hpdiv] at hf; simp only [ite_true] at hf
        exact canCoverExact4A1_sound rest v 0 0 0 hf (by omega) (fun _ => rfl) (fun _ => rfl)
          p2 p1 p3 p4 hp2 h72 hp1 h71 hp3 h73 hp4 h74 hpdiv (Nat.dvd_zero _) (Nat.dvd_zero _) (Nat.dvd_zero _)
          (fun x hx => let ⟨h1, q, hq, hd⟩ := hrest x hx; ⟨h1, q, perm4_12 hq, hd⟩)
      · rw [hasGe7Pos_true hp3 h73 hv1 hpdiv] at hf; simp only [ite_true] at hf
        exact canCoverExact4A1_sound rest v 0 0 0 hf (by omega) (fun _ => rfl) (fun _ => rfl)
          p3 p2 p1 p4 hp3 h73 hp2 h72 hp1 h71 hp4 h74 hpdiv (Nat.dvd_zero _) (Nat.dvd_zero _) (Nat.dvd_zero _)
          (fun x hx => let ⟨h1, q, hq, hd⟩ := hrest x hx; ⟨h1, q, perm4_13 hq, hd⟩)
      · rw [hasGe7Pos_true hp4 h74 hv1 hpdiv] at hf; simp only [ite_true] at hf
        exact canCoverExact4A1_sound rest v 0 0 0 hf (by omega) (fun _ => rfl) (fun _ => rfl)
          p4 p2 p3 p1 hp4 h74 hp2 h72 hp3 h73 hp1 h71 hpdiv (Nat.dvd_zero _) (Nat.dvd_zero _) (Nat.dvd_zero _)
          (fun x hx => let ⟨h1, q, hq, hd⟩ := hrest x hx; ⟨h1, q, perm4_14 hq, hd⟩)
    · have hne1 : (g1 == 0) = false := beq_false_of_ne hg1
      rw [hne1] at hf; simp only [Bool.false_eq_true, ite_false] at hf
      obtain ⟨hf1, hf_rem1⟩ := bool_or_false hf
      rcases hpmem with rfl | hpmem2
      · have hng : p1 ∣ Nat.gcd g1 v := Nat.dvd_gcd hd1 hpdiv
        have hpos : 1 ≤ Nat.gcd g1 v := Nat.gcd_pos_of_pos_right g1 hv1
        rw [hasGe7Pos_true hp1 h71 hpos hng] at hf1; simp only [ite_true] at hf1
        exact canCoverExact4A1_sound rest (Nat.gcd g1 v) g2 g3 g4 hf1 (by omega) hi2 hi3
          p1 p2 p3 p4 hp1 h71 hp2 h72 hp3 h73 hp4 h74 hng hd2 hd3 hd4 hrest
      · by_cases hg2 : g2 = 0
        · have hg3 : g3 = 0 := hi2 hg2
          have hg4 : g4 = 0 := hi3 hg3
          subst hg2 hg3 hg4
          simp only [beq_self_eq_true, ite_true] at hf_rem1
          rcases hpmem2 with rfl | rfl | rfl
          · rw [hasGe7Pos_true hp2 h72 hv1 hpdiv] at hf_rem1; simp only [ite_true] at hf_rem1
            exact canCoverExact4A1_sound rest g1 v 0 0 hf_rem1 (by omega) (by omega) (fun _ => rfl)
              p1 p2 p3 p4 hp1 h71 hp2 h72 hp3 h73 hp4 h74 hd1 hpdiv (Nat.dvd_zero _) (Nat.dvd_zero _) hrest
          · rw [hasGe7Pos_true hp3 h73 hv1 hpdiv] at hf_rem1; simp only [ite_true] at hf_rem1
            exact canCoverExact4A1_sound rest g1 v 0 0 hf_rem1 (by omega) (by omega) (fun _ => rfl)
              p1 p3 p2 p4 hp1 h71 hp3 h73 hp2 h72 hp4 h74 hd1 hpdiv (Nat.dvd_zero _) (Nat.dvd_zero _)
              (fun x hx => let ⟨h1, q, hq, hd⟩ := hrest x hx; ⟨h1, q, perm4_23 hq, hd⟩)
          · rw [hasGe7Pos_true hp4 h74 hv1 hpdiv] at hf_rem1; simp only [ite_true] at hf_rem1
            exact canCoverExact4A1_sound rest g1 v 0 0 hf_rem1 (by omega) (by omega) (fun _ => rfl)
              p1 p4 p3 p2 hp1 h71 hp4 h74 hp3 h73 hp2 h72 hd1 hpdiv (Nat.dvd_zero _) (Nat.dvd_zero _)
              (fun x hx => let ⟨h1, q, hq, hd⟩ := hrest x hx; ⟨h1, q, perm4_24 hq, hd⟩)
        · have hne2 : (g2 == 0) = false := beq_false_of_ne hg2
          rw [hne2] at hf_rem1; simp only [Bool.false_eq_true, ite_false] at hf_rem1
          obtain ⟨hf2, hf_rem2⟩ := bool_or_false hf_rem1
          rcases hpmem2 with rfl | hpmem3
          · have hng : p2 ∣ Nat.gcd g2 v := Nat.dvd_gcd hd2 hpdiv
            have hpos : 1 ≤ Nat.gcd g2 v := Nat.gcd_pos_of_pos_right g2 hv1
            rw [hasGe7Pos_true hp2 h72 hpos hng] at hf2; simp only [ite_true] at hf2
            exact canCoverExact4A1_sound rest g1 (Nat.gcd g2 v) g3 g4 hf2 (by omega) (by omega) hi3
              p1 p2 p3 p4 hp1 h71 hp2 h72 hp3 h73 hp4 h74 hd1 hng hd3 hd4 hrest
          · by_cases hg3 : g3 = 0
            · have hg4 : g4 = 0 := hi3 hg3
              subst hg3 hg4
              simp only [beq_self_eq_true, ite_true] at hf_rem2
              rcases hpmem3 with rfl | rfl
              · rw [hasGe7Pos_true hp3 h73 hv1 hpdiv] at hf_rem2; simp only [ite_true] at hf_rem2
                exact canCoverExact4A1_sound rest g1 g2 v 0 hf_rem2 (by omega) (by omega) (by omega)
                  p1 p2 p3 p4 hp1 h71 hp2 h72 hp3 h73 hp4 h74 hd1 hd2 hpdiv (Nat.dvd_zero _) hrest
              · rw [hasGe7Pos_true hp4 h74 hv1 hpdiv] at hf_rem2; simp only [ite_true] at hf_rem2
                exact canCoverExact4A1_sound rest g1 g2 v 0 hf_rem2 (by omega) (by omega) (by omega)
                  p1 p2 p4 p3 hp1 h71 hp2 h72 hp4 h74 hp3 h73 hd1 hd2 hpdiv (Nat.dvd_zero _)
                  (fun x hx => let ⟨h1, q, hq, hd⟩ := hrest x hx; ⟨h1, q, perm4_34 hq, hd⟩)
            · have hne3 : (g3 == 0) = false := beq_false_of_ne hg3
              rw [hne3] at hf_rem2; simp only [Bool.false_eq_true, ite_false] at hf_rem2
              obtain ⟨hf3, hf_rem3⟩ := bool_or_false hf_rem2
              rcases hpmem3 with rfl | rfl
              · have hng : p3 ∣ Nat.gcd g3 v := Nat.dvd_gcd hd3 hpdiv
                have hpos : 1 ≤ Nat.gcd g3 v := Nat.gcd_pos_of_pos_right g3 hv1
                rw [hasGe7Pos_true hp3 h73 hpos hng] at hf3; simp only [ite_true] at hf3
                exact canCoverExact4A1_sound rest g1 g2 (Nat.gcd g3 v) g4 hf3 (by omega) (by omega) (by omega)
                  p1 p2 p3 p4 hp1 h71 hp2 h72 hp3 h73 hp4 h74 hd1 hd2 hng hd4 hrest
              · by_cases hg4 : g4 = 0
                · subst hg4
                  simp only [beq_self_eq_true, ite_true] at hf_rem3
                  rw [hasGe7Pos_true hp4 h74 hv1 hpdiv] at hf_rem3; simp only [ite_true] at hf_rem3
                  exact canCoverExact4A1_sound rest g1 g2 g3 v hf_rem3 (by omega) (by omega) (by omega)
                    p1 p2 p3 p4 hp1 h71 hp2 h72 hp3 h73 hp4 h74 hd1 hd2 hd3 hpdiv hrest
                · have hne4 : (g4 == 0) = false := beq_false_of_ne hg4
                  rw [hne4] at hf_rem3; simp only [Bool.false_eq_true, ite_false] at hf_rem3
                  have hng : p4 ∣ Nat.gcd g4 v := Nat.dvd_gcd hd4 hpdiv
                  have hpos : 1 ≤ Nat.gcd g4 v := Nat.gcd_pos_of_pos_right g4 hv1
                  rw [hasGe7Pos_true hp4 h74 hpos hng] at hf_rem3; simp only [ite_true] at hf_rem3
                  exact canCoverExact4A1_sound rest g1 g2 g3 (Nat.gcd g4 v) hf_rem3 (by omega) (by omega) (by omega)
                    p1 p2 p3 p4 hp1 h71 hp2 h72 hp3 h73 hp4 h74 hd1 hd2 hd3 hng hrest

private theorem canCoverExact3A2_sound :
    ∀ (vs : List Nat) (g2 g3 g4 : Nat),
      canCoverExact3A2 vs g2 g3 g4 = false →
      (g2 = 0 → g3 = 0) → (g3 = 0 → g4 = 0) →
      ∀ p2 p3 p4 : Nat,
        IsPrime p2 → 11 ≤ p2 → IsPrime p3 → 11 ≤ p3 → IsPrime p4 → 11 ≤ p4 →
        p2 ∣ g2 → p3 ∣ g3 → p4 ∣ g4 →
        (∀ v ∈ vs, 1 ≤ v ∧ ∃ p ∈ [5, p2, p3, p4], p ∣ v) →
        False
  | [], _, _, _, hf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [canCoverExact3A2] at hf
  | v :: rest, g2, g3, g4, hf, hi2, hi3,
    p2, p3, p4, hp2, h112, hp3, h113, hp4, h114,
    hd2, hd3, hd4, hall => by
    obtain ⟨hv1, p, hpmem, hpdiv⟩ := hall v (by simp)
    have hrest : ∀ x ∈ rest, 1 ≤ x ∧ ∃ q ∈ [5, p2, p3, p4], q ∣ x :=
      fun x hx => hall x (by simp [hx])
    simp only [List.mem_cons, List.not_mem_nil, or_false, eq_comm (a := p)] at hpmem
    simp only [canCoverExact3A2] at hf
    by_cases hv5 : (v % 5 == 0) = true
    · rw [hv5] at hf; simp only [ite_true] at hf
      exact canCoverExact3A2_sound rest g2 g3 g4 hf hi2 hi3
        p2 p3 p4 hp2 h112 hp3 h113 hp4 h114 hd2 hd3 hd4 hrest
    · have hv5f : (v % 5 == 0) = false := by cases h : (v % 5 == 0) <;> simp_all
      rw [hv5f] at hf; simp only [Bool.false_eq_true, ite_false] at hf
      have hnd5 : ¬ 5 ∣ v := fun hd5 => by
        have : (v % 5 == 0) = true := by simp [Nat.mod_eq_zero_of_dvd hd5]
        rw [this] at hv5f; exact absurd hv5f (by decide)
      rcases hpmem with rfl | hpmem2
      · exact hnd5 hpdiv
      · by_cases hg2 : g2 = 0
        · have hg3 : g3 = 0 := hi2 hg2
          have hg4 : g4 = 0 := hi3 hg3
          subst hg2 hg3 hg4
          simp only [beq_self_eq_true, ite_true] at hf
          rcases hpmem2 with rfl | rfl | rfl
          · rw [hasGe11Pos_true hp2 h112 hv1 hpdiv] at hf; simp only [ite_true] at hf
            exact canCoverExact3A2_sound rest v 0 0 hf (by omega) (fun _ => rfl)
              p2 p3 p4 hp2 h112 hp3 h113 hp4 h114 hpdiv (Nat.dvd_zero _) (Nat.dvd_zero _) hrest
          · rw [hasGe11Pos_true hp3 h113 hv1 hpdiv] at hf; simp only [ite_true] at hf
            exact canCoverExact3A2_sound rest v 0 0 hf (by omega) (fun _ => rfl)
              p3 p2 p4 hp3 h113 hp2 h112 hp4 h114 hpdiv (Nat.dvd_zero _) (Nat.dvd_zero _)
              (fun x hx => let ⟨h1, q, hq, hd⟩ := hrest x hx; ⟨h1, q, perm4_23 hq, hd⟩)
          · rw [hasGe11Pos_true hp4 h114 hv1 hpdiv] at hf; simp only [ite_true] at hf
            exact canCoverExact3A2_sound rest v 0 0 hf (by omega) (fun _ => rfl)
              p4 p3 p2 hp4 h114 hp3 h113 hp2 h112 hpdiv (Nat.dvd_zero _) (Nat.dvd_zero _)
              (fun x hx => let ⟨h1, q, hq, hd⟩ := hrest x hx; ⟨h1, q, perm4_24 hq, hd⟩)
        · have hne2 : (g2 == 0) = false := beq_false_of_ne hg2
          rw [hne2] at hf; simp only [Bool.false_eq_true, ite_false] at hf
          obtain ⟨hf2, hf_rem2⟩ := bool_or_false hf
          rcases hpmem2 with rfl | hpmem3
          · have hng : p2 ∣ Nat.gcd g2 v := Nat.dvd_gcd hd2 hpdiv
            have hpos : 1 ≤ Nat.gcd g2 v := Nat.gcd_pos_of_pos_right g2 hv1
            rw [hasGe11Pos_true hp2 h112 hpos hng] at hf2; simp only [ite_true] at hf2
            exact canCoverExact3A2_sound rest (Nat.gcd g2 v) g3 g4 hf2 (by omega) hi3
              p2 p3 p4 hp2 h112 hp3 h113 hp4 h114 hng hd3 hd4 hrest
          · by_cases hg3 : g3 = 0
            · have hg4 : g4 = 0 := hi3 hg3
              subst hg3 hg4
              simp only [beq_self_eq_true, ite_true] at hf_rem2
              rcases hpmem3 with rfl | rfl
              · rw [hasGe11Pos_true hp3 h113 hv1 hpdiv] at hf_rem2; simp only [ite_true] at hf_rem2
                exact canCoverExact3A2_sound rest g2 v 0 hf_rem2 (by omega) (by omega)
                  p2 p3 p4 hp2 h112 hp3 h113 hp4 h114 hd2 hpdiv (Nat.dvd_zero _) hrest
              · rw [hasGe11Pos_true hp4 h114 hv1 hpdiv] at hf_rem2; simp only [ite_true] at hf_rem2
                exact canCoverExact3A2_sound rest g2 v 0 hf_rem2 (by omega) (by omega)
                  p2 p4 p3 hp2 h112 hp4 h114 hp3 h113 hd2 hpdiv (Nat.dvd_zero _)
                  (fun x hx => let ⟨h1, q, hq, hd⟩ := hrest x hx; ⟨h1, q, perm4_34 hq, hd⟩)
            · have hne3 : (g3 == 0) = false := beq_false_of_ne hg3
              rw [hne3] at hf_rem2; simp only [Bool.false_eq_true, ite_false] at hf_rem2
              obtain ⟨hf3, hf_rem3⟩ := bool_or_false hf_rem2
              rcases hpmem3 with rfl | rfl
              · have hng : p3 ∣ Nat.gcd g3 v := Nat.dvd_gcd hd3 hpdiv
                have hpos : 1 ≤ Nat.gcd g3 v := Nat.gcd_pos_of_pos_right g3 hv1
                rw [hasGe11Pos_true hp3 h113 hpos hng] at hf3; simp only [ite_true] at hf3
                exact canCoverExact3A2_sound rest g2 (Nat.gcd g3 v) g4 hf3 (by omega) (by omega)
                  p2 p3 p4 hp2 h112 hp3 h113 hp4 h114 hd2 hng hd4 hrest
              · by_cases hg4 : g4 = 0
                · subst hg4
                  simp only [beq_self_eq_true, ite_true] at hf_rem3
                  rw [hasGe11Pos_true hp4 h114 hv1 hpdiv] at hf_rem3; simp only [ite_true] at hf_rem3
                  exact canCoverExact3A2_sound rest g2 g3 v hf_rem3 (by omega) (by omega)
                    p2 p3 p4 hp2 h112 hp3 h113 hp4 h114 hd2 hd3 hpdiv hrest
                · have hne4 : (g4 == 0) = false := beq_false_of_ne hg4
                  rw [hne4] at hf_rem3; simp only [Bool.false_eq_true, ite_false] at hf_rem3
                  have hng : p4 ∣ Nat.gcd g4 v := Nat.dvd_gcd hd4 hpdiv
                  have hpos : 1 ≤ Nat.gcd g4 v := Nat.gcd_pos_of_pos_right g4 hv1
                  rw [hasGe11Pos_true hp4 h114 hpos hng] at hf_rem3; simp only [ite_true] at hf_rem3
                  exact canCoverExact3A2_sound rest g2 g3 (Nat.gcd g4 v) hf_rem3 (by omega) (by omega)
                    p2 p3 p4 hp2 h112 hp3 h113 hp4 h114 hd2 hd3 hng hrest

-- ============================================================================
-- MODULE 4 DATA: COMPACT ADAPTIVE CRT WITNESS TREES (A1 & A2)
-- ============================================================================

private def treeA1Large_0_0 : WTree := .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (1, 15), (1, 18), (1, 20), (1, 24)], .leaf [(0, 1), (0, 5), (0, 15), (2, 15), (1, 18)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 30)], .leaf [(0, 1), (0, 5), (0, 10), (0, 20), (1, 24)], .leaf [(0, 1), (1, 18), (1, 24), (1, 36), (1, 45)]], .leaf [(0, 1), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (0, 10), (0, 18), (1, 24)], .leaf [(0, 1), (0, 9), (1, 15), (0, 18), (1, 24)], .leaf [(0, 1), (0, 5), (0, 9), (0, 15), (2, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (1, 24)]]], .split 3 [.split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 20), (1, 24)], .leaf [(0, 3), (2, 3), (2, 5), (2, 9), (2, 15)], .leaf [(0, 3), (0, 5), (2, 9), (0, 10), (0, 15)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (2, 9), (0, 18)], .split 5 [.leaf [(0, 1), (0, 3), (0, 6), (0, 15), (2, 15)], .leaf [(0, 5), (0, 6), (0, 15), (0, 20), (0, 30)], .leaf [(0, 1), (0, 3), (0, 5), (2, 5), (1, 18), (0, 24), (1, 30)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(0, 3), (0, 5), (2, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(0, 5), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(0, 3), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 3), (0, 6), (0, 15), (2, 15)], .leaf [(0, 5), (0, 6), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (2, 9), (0, 18)]], .split 3 [.split 5 [.leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 10)], .leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 18)], .leaf [(0, 1), (0, 9), (1, 15), (0, 18), (1, 36)]], .split 5 [.leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 20)], .leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 24)], .leaf [(0, 1), (1, 15), (1, 18), (1, 20), (0, 24)], .leaf [(0, 1), (0, 5), (0, 8), (0, 15), (2, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 30)]], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 8), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 3), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 3), (2, 3), (2, 5), (0, 15), (2, 15)], .leaf [(0, 3), (0, 5), (0, 10), (0, 15), (2, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 24)], .leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (0, 8), (0, 15), (0, 20)], .leaf [(0, 3), (0, 8), (1, 20), (0, 24), (1, 36)], .leaf [(0, 1), (0, 3), (0, 5), (2, 5), (0, 8)], .leaf [(0, 3), (0, 5), (0, 8), (0, 15), (2, 15)]], .leaf [(0, 3), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 2), (1, 15), (1, 18), (1, 20), (1, 24)], .leaf [(0, 2), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 10), (0, 15), (2, 15)], .leaf [(0, 2), (0, 5), (0, 10), (0, 20), (1, 24)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)]], .leaf [(0, 2), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 2), (0, 9), (1, 15), (0, 18), (1, 24)], .leaf [(0, 2), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 9), (0, 10), (0, 15)], .leaf [(0, 2), (0, 5), (0, 9), (0, 10), (1, 24)]]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 24)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .split 3 [.split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 8)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9), (0, 15)], .leaf [(0, 1), (0, 2), (0, 5), (0, 8), (0, 9)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9), (1, 15), (0, 18), (1, 20), (1, 30)]], .split 5 [.leaf [(0, 2), (0, 5), (0, 8), (0, 10), (0, 20)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 2), (1, 15), (1, 18), (1, 20), (0, 24)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 8)], .leaf [(0, 1), (0, 2), (0, 8), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 4), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 1), (0, 2), (0, 4), (0, 10), (1, 15)], .leaf [(0, 1), (0, 4), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 4), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 2), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 2), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 2), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)], .split 5 [.leaf [(0, 1), (0, 2), (0, 4), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 8), (0, 15), (0, 20)], .leaf [(0, 1), (0, 2), (0, 4), (2, 5), (0, 8), (1, 18), (1, 20)], .leaf [(0, 1), (0, 2), (0, 4), (0, 10), (1, 15)], .leaf [(0, 1), (0, 4), (0, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 24), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4)]]]]]
private def treeA1Large_0_1 : WTree := .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (1, 15), (1, 18), (1, 20), (1, 24)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 15), (1, 18), (1, 20), (1, 24)], .leaf [(0, 1), (0, 5), (0, 10), (0, 20), (1, 24)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 10), (1, 24), (1, 36), (1, 45)]], .leaf [(0, 1), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (0, 10), (0, 18), (1, 24)], .leaf [(0, 1), (0, 9), (1, 15), (0, 18), (1, 24)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (1, 24)]]], .split 3 [.split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 20), (1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 9)], .split 5 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (0, 6)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (2, 5)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(2, 1), (0, 3), (2, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 3), (0, 5), (2, 5)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(2, 1), (0, 3), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (0, 6)]], .leaf [(0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 9)]], .split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 5), (0, 8), (0, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 10)], .leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 18)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (0, 18), (1, 20)]], .split 5 [.leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 20)], .leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 24)], .leaf [(0, 1), (1, 15), (1, 18), (1, 20), (0, 24)], .leaf [(0, 1), (2, 1), (0, 5), (0, 8), (0, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 30)]], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 8), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 3), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 15), (1, 18), (0, 20)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 24)], .leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (0, 8), (0, 15), (0, 20)], .leaf [(0, 3), (0, 8), (1, 20), (0, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)]], .leaf [(0, 3), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 2), (1, 15), (1, 18), (1, 20), (1, 24)], .leaf [(2, 1), (0, 2), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 10), (0, 15), (2, 15)], .leaf [(2, 1), (0, 2), (0, 5), (0, 10), (1, 24)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)]], .leaf [(0, 2), (0, 9), (1, 24), (0, 36), (1, 72)], .leaf [(2, 1), (0, 2), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 24)], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .split 3 [.leaf [(2, 1), (0, 2), (0, 9), (0, 18), (1, 36)], .split 5 [.leaf [(0, 2), (0, 5), (0, 8), (0, 10), (0, 20)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 2), (1, 15), (1, 18), (1, 20), (0, 24)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 8)], .leaf [(0, 1), (0, 2), (0, 8), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 4), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 1), (0, 2), (0, 4), (0, 10), (1, 15)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 2), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(2, 1), (0, 2), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (0, 18)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)], .split 5 [.leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 8), (0, 15), (0, 20)], .leaf [(0, 1), (0, 2), (0, 4), (2, 5), (0, 8), (1, 18), (1, 20)], .leaf [(0, 1), (0, 2), (0, 4), (0, 10), (1, 15)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 24), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)]]]]]
private def treeA1Large_1_0 : WTree := .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (1, 15), (1, 18), (1, 20), (1, 24)], .leaf [(0, 1), (0, 5), (0, 15), (2, 15), (1, 18)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 30)], .leaf [(0, 1), (0, 5), (0, 10), (0, 20), (1, 24)], .leaf [(0, 1), (1, 18), (1, 24), (1, 36), (1, 45)]], .leaf [(0, 1), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (0, 10), (0, 18), (1, 24)], .leaf [(0, 1), (0, 9), (1, 15), (0, 18), (1, 24)], .leaf [(0, 1), (0, 5), (0, 9), (0, 15), (2, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (1, 24)]]], .split 3 [.split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 20), (1, 24)], .leaf [(0, 3), (2, 3), (2, 5), (2, 9), (2, 15)], .leaf [(0, 3), (0, 5), (2, 9), (0, 10), (0, 15)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (2, 9), (0, 18)], .split 5 [.leaf [(0, 1), (0, 3), (0, 6), (0, 15), (2, 15)], .leaf [(0, 5), (0, 6), (0, 15), (0, 20), (0, 30)], .leaf [(0, 1), (0, 5), (1, 20), (0, 24), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(0, 3), (0, 5), (2, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(0, 1), (0, 5), (1, 20), (1, 24), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(0, 3), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 3), (0, 6), (0, 15), (2, 15)], .leaf [(0, 5), (0, 6), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (2, 9), (0, 18)]], .split 3 [.split 5 [.leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 10)], .leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 18)], .leaf [(0, 1), (0, 9), (1, 15), (0, 18), (1, 36)]], .leaf [(0, 1), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 8), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 3), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 3), (2, 3), (2, 5), (0, 15), (2, 15)], .leaf [(0, 3), (0, 5), (0, 10), (0, 15), (2, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 24)], .leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (0, 8), (0, 15), (0, 20)], .leaf [(0, 3), (0, 8), (1, 20), (0, 24), (1, 36)], .leaf [(0, 1), (0, 3), (0, 5), (2, 5), (0, 8)], .leaf [(0, 3), (0, 5), (0, 8), (0, 15), (2, 15)]], .leaf [(0, 3), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 2), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 2), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 10), (0, 15), (2, 15)], .leaf [(0, 2), (0, 5), (0, 10), (0, 20), (1, 24)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)]], .leaf [(0, 2), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 2), (1, 20), (1, 24), (1, 30), (1, 40)], .leaf [(0, 2), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 9), (0, 10), (0, 15)], .leaf [(0, 2), (0, 5), (0, 9), (0, 10), (1, 24)]]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 24)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .split 3 [.split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 8)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9), (0, 15)], .leaf [(0, 1), (0, 2), (0, 5), (0, 8), (0, 9)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9), (0, 18), (1, 20), (1, 30), (1, 36)]], .split 5 [.leaf [(0, 2), (0, 5), (0, 8), (0, 10), (0, 20)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 2), (0, 8), (1, 20), (0, 24), (1, 36)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 8)], .leaf [(0, 1), (0, 2), (0, 8), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 4), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 1), (0, 2), (0, 4), (0, 10), (1, 15)], .leaf [(0, 1), (0, 4), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 4), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 2), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 2), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 2), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)], .split 5 [.leaf [(0, 1), (0, 2), (0, 4), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 8), (0, 15), (0, 20)], .leaf [(0, 1), (0, 2), (0, 4), (2, 5), (0, 8), (1, 18), (1, 20)], .leaf [(0, 1), (0, 2), (0, 4), (0, 10), (1, 15)], .leaf [(0, 1), (0, 4), (0, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 24), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4)]]]]]
private def treeA1Large_1_1 : WTree := .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (1, 15), (1, 18), (1, 20), (1, 24)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 15), (1, 18), (1, 20), (1, 24)], .leaf [(0, 1), (0, 5), (0, 10), (0, 20), (1, 24)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 10), (1, 24), (1, 36), (1, 45)]], .leaf [(0, 1), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (0, 10), (0, 18), (1, 24)], .leaf [(0, 1), (0, 9), (1, 15), (0, 18), (1, 24)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (1, 24)]]], .split 3 [.split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 20), (1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 9)], .split 5 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (0, 6)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (2, 5)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(2, 1), (0, 3), (2, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 3), (0, 5), (2, 5)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(2, 1), (0, 3), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (0, 6)]], .leaf [(0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 9)]], .split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 5), (0, 8), (0, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 10)], .leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 18)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (0, 18), (1, 20)]], .leaf [(0, 1), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 8), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 3), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 15), (1, 18), (0, 20)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 24)], .leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (0, 8), (0, 15), (0, 20)], .leaf [(0, 3), (0, 8), (1, 20), (0, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)]], .leaf [(0, 3), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 2), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(2, 1), (0, 2), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 10), (0, 15), (2, 15)], .leaf [(2, 1), (0, 2), (0, 5), (0, 10), (1, 24)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)]], .leaf [(0, 2), (0, 9), (1, 24), (0, 36), (1, 72)], .leaf [(2, 1), (0, 2), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 24)], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .split 3 [.leaf [(2, 1), (0, 2), (0, 9), (0, 18), (1, 36)], .split 5 [.leaf [(0, 2), (0, 5), (0, 8), (0, 10), (0, 20)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 2), (0, 8), (1, 20), (0, 24), (1, 36)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 8)], .leaf [(0, 1), (0, 2), (0, 8), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 4), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 1), (0, 2), (0, 4), (0, 10), (1, 15)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 2), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(2, 1), (0, 2), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (0, 18)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)], .split 5 [.leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 8), (0, 15), (0, 20)], .leaf [(0, 1), (0, 2), (0, 4), (2, 5), (0, 8), (1, 18), (1, 20)], .leaf [(0, 1), (0, 2), (0, 4), (0, 10), (1, 15)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 24), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)]]]]]
private def treeA1Large_2_0 : WTree := .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 1), (0, 5), (0, 15), (2, 15), (1, 18)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 30)], .leaf [(0, 1), (0, 5), (0, 10), (0, 20), (1, 24)], .leaf [(0, 1), (1, 18), (1, 24), (1, 36), (1, 45)]], .leaf [(0, 1), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (0, 10), (0, 18), (1, 24)], .leaf [(0, 1), (1, 20), (1, 24), (1, 30), (1, 40)], .leaf [(0, 1), (0, 5), (0, 9), (0, 15), (2, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (1, 24)]]], .split 3 [.split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 20), (1, 24)], .leaf [(0, 3), (2, 3), (2, 5), (2, 9), (2, 15)], .leaf [(0, 3), (0, 5), (2, 9), (0, 10), (0, 15)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (2, 9), (0, 18)], .split 5 [.leaf [(0, 1), (0, 3), (0, 6), (0, 15), (2, 15)], .leaf [(0, 5), (0, 6), (0, 15), (0, 20), (0, 30)], .leaf [(0, 1), (0, 5), (1, 20), (0, 24), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(0, 3), (0, 5), (2, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(0, 1), (0, 5), (1, 20), (1, 24), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(0, 3), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 3), (0, 6), (0, 15), (2, 15)], .leaf [(0, 5), (0, 6), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (2, 9), (0, 18)]], .split 3 [.split 5 [.leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 10)], .leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 18)], .leaf [(0, 1), (0, 8), (0, 18), (1, 20), (0, 40)]], .leaf [(0, 1), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 8), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 3), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 3), (2, 3), (2, 5), (0, 15), (2, 15)], .leaf [(0, 3), (0, 5), (0, 10), (0, 15), (2, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 24)], .leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 3), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 3), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 2), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 2), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 10), (0, 15), (2, 15)], .leaf [(0, 2), (0, 5), (0, 10), (0, 20), (1, 24)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)]], .leaf [(0, 2), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 2), (1, 20), (1, 24), (1, 30), (1, 40)], .leaf [(0, 2), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 9), (0, 10), (0, 15)], .leaf [(0, 2), (0, 5), (0, 9), (0, 10), (1, 24)]]], .split 3 [.split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 15)], .leaf [(0, 2), (0, 5), (0, 12), (0, 20), (0, 40)], .leaf [(0, 1), (0, 2), (0, 6), (0, 10), (0, 12)], .leaf [(0, 1), (0, 5), (0, 6), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9)], .split 5 [.leaf [(0, 1), (0, 5), (0, 6), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 15)], .leaf [(0, 2), (0, 5), (0, 12), (0, 20), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 10), (0, 12)]]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .split 3 [.split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 8)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9), (0, 15)], .leaf [(0, 1), (0, 2), (0, 5), (0, 8), (0, 9)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9), (0, 18), (1, 20), (1, 30), (1, 36)]], .leaf [(0, 2), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 4), (1, 20), (1, 24), (1, 30), (1, 36)], .leaf [(0, 1), (0, 4), (0, 10), (0, 20), (0, 45)], .leaf [(0, 1), (0, 4), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 4), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 2), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 2), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 2), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)], .leaf [(0, 4), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 4), (0, 18), (0, 24), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4)]]]]]
private def treeA1Large_2_1 : WTree := .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 15), (1, 18), (1, 20), (1, 24)], .leaf [(0, 1), (0, 5), (0, 10), (0, 20), (1, 24)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 10), (1, 24), (1, 36), (1, 45)]], .leaf [(0, 1), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (0, 10), (0, 18), (1, 24)], .leaf [(0, 1), (1, 20), (1, 24), (1, 30), (1, 40)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (1, 24)]]], .split 3 [.split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 20), (1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 9)], .split 5 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (0, 6)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (2, 5)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(2, 1), (0, 3), (2, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 3), (0, 5), (2, 5)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(2, 1), (0, 3), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (0, 6)]], .leaf [(0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 9)]], .split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 5), (0, 8), (0, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 10)], .leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 18)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (0, 18), (1, 20)]], .leaf [(0, 1), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 8), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 3), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 15), (1, 18), (0, 20)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 24)], .leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 3), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 3), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 2), (1, 18), (1, 20), (1, 24), (1, 30)], .leaf [(2, 1), (0, 2), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 10), (0, 15), (2, 15)], .leaf [(2, 1), (0, 2), (0, 5), (0, 10), (1, 24)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)]], .leaf [(0, 2), (0, 9), (1, 24), (0, 36), (1, 72)], .leaf [(2, 1), (0, 2), (0, 9), (0, 18), (1, 24)]], .split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 15)], .leaf [(0, 2), (0, 5), (0, 12), (0, 20), (0, 40)], .leaf [(0, 1), (0, 2), (0, 6), (0, 10), (0, 12)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9)], .split 5 [.leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 15)], .leaf [(0, 2), (0, 5), (0, 12), (0, 20), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 10), (0, 12)]]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .split 3 [.leaf [(2, 1), (0, 2), (0, 9), (0, 18), (1, 36)], .leaf [(0, 2), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 4), (1, 20), (1, 24), (1, 30), (1, 36)], .leaf [(0, 1), (0, 4), (0, 10), (0, 20), (0, 45)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 2), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(2, 1), (0, 2), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (0, 18)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)], .leaf [(0, 4), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 4), (0, 18), (0, 24), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)]]]]]
private def treeA1Large_3_0 : WTree := .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (1, 18), (1, 24), (1, 36), (1, 72)], .leaf [(0, 1), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (0, 10), (0, 18), (1, 24)], .leaf [(0, 1), (1, 20), (1, 24), (1, 30), (1, 40)], .leaf [(0, 1), (0, 5), (0, 9), (0, 15), (2, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (1, 24)]]], .split 3 [.split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 15)], .leaf [(0, 1), (0, 3), (0, 9), (0, 20), (0, 40)], .leaf [(0, 3), (2, 3), (2, 5), (2, 9), (2, 15)], .leaf [(0, 3), (0, 5), (2, 9), (0, 10), (0, 15)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .split 5 [.leaf [(0, 3), (0, 5), (0, 10), (0, 15), (2, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 15)], .leaf [(0, 1), (0, 3), (0, 12), (0, 20), (0, 36)], .leaf [(0, 3), (2, 3), (2, 5), (0, 15), (2, 15)]]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (2, 9), (0, 18)], .leaf [(0, 1), (0, 6), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(0, 1), (0, 5), (1, 24), (1, 36), (1, 40)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(0, 3), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 3), (0, 6), (0, 15), (2, 15)], .leaf [(0, 5), (0, 6), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (2, 9), (0, 18)]], .split 3 [.split 5 [.leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 10)], .leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 18)], .leaf [(0, 1), (0, 8), (0, 18), (1, 20), (0, 40)]], .leaf [(0, 1), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 8), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 3), (1, 20), (1, 24), (1, 30), (1, 36)], .leaf [(0, 3), (2, 3), (2, 5), (0, 15), (2, 15)], .leaf [(0, 3), (0, 5), (0, 10), (0, 15), (2, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 24)], .leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 3), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 3), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 2), (1, 18), (1, 24), (1, 36), (1, 72)], .leaf [(0, 2), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 2), (1, 20), (1, 24), (1, 30), (1, 40)], .leaf [(0, 2), (0, 5), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 9), (0, 10), (0, 15)], .leaf [(0, 2), (0, 5), (0, 9), (0, 10), (1, 24)]]], .split 3 [.split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 15)], .leaf [(0, 2), (0, 5), (0, 12), (0, 20), (0, 40)], .leaf [(0, 1), (0, 2), (0, 6), (0, 10), (0, 12)], .leaf [(0, 1), (0, 5), (0, 6), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9)], .split 5 [.leaf [(0, 1), (0, 5), (0, 6), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 15)], .leaf [(0, 2), (0, 5), (0, 12), (0, 20), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 10), (0, 12)]]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .split 3 [.split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 8)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9), (0, 15)], .leaf [(0, 1), (0, 2), (0, 5), (0, 8), (0, 9)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9), (0, 18), (1, 20), (1, 30), (1, 36)]], .leaf [(0, 2), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 4), (1, 20), (1, 24), (1, 30), (1, 36)], .leaf [(0, 1), (0, 4), (0, 10), (0, 20), (0, 45)], .leaf [(0, 1), (0, 4), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 4), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 2), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 2), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 2), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)], .leaf [(0, 4), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 4), (0, 18), (0, 24), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4)]]]]]
private def treeA1Large_3_1 : WTree := .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (1, 18), (1, 24), (1, 36), (1, 72)], .leaf [(0, 1), (0, 9), (1, 24), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (0, 10), (0, 18), (1, 24)], .leaf [(0, 1), (1, 20), (1, 24), (1, 30), (1, 40)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (1, 24)]]], .split 3 [.split 5 [.leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 15)], .leaf [(0, 1), (0, 3), (0, 9), (0, 20), (0, 40)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .split 5 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 15)], .leaf [(0, 1), (0, 3), (0, 12), (0, 20), (0, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)]]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 9)], .leaf [(0, 1), (0, 6), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 3), (0, 5), (2, 5)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(2, 1), (0, 3), (2, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 15)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (0, 6)]], .leaf [(0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 9)]], .split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 5), (0, 8), (0, 15)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 1), (0, 5), (0, 8), (0, 9), (0, 10)], .leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 18)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (0, 18), (1, 20)]], .leaf [(0, 1), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 8), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 3), (1, 20), (1, 24), (1, 30), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (2, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 24)], .leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 3), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 3), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 2), (1, 18), (1, 24), (1, 36), (1, 72)], .leaf [(0, 2), (0, 9), (1, 24), (0, 36), (1, 72)], .leaf [(2, 1), (0, 2), (0, 9), (0, 18), (1, 24)]], .split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 15)], .leaf [(0, 2), (0, 5), (0, 12), (0, 20), (0, 40)], .leaf [(0, 1), (0, 2), (0, 6), (0, 10), (0, 12)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9)], .split 5 [.leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 15)], .leaf [(0, 2), (0, 5), (0, 12), (0, 20), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 10), (0, 12)]]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .split 3 [.leaf [(2, 1), (0, 2), (0, 9), (0, 18), (1, 36)], .leaf [(0, 2), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 4), (1, 20), (1, 24), (1, 30), (1, 36)], .leaf [(0, 1), (0, 4), (0, 10), (0, 20), (0, 45)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 2), (0, 4), (0, 15), (0, 20), (0, 30)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(0, 2), (0, 4), (0, 9), (0, 24), (1, 36)], .leaf [(2, 1), (0, 2), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 4), (0, 8), (1, 24), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (0, 18)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)], .leaf [(0, 4), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 4), (0, 18), (0, 24), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)]]]]]
private def treeA2Large_0_0 : WTree := .split 2 [.split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (0, 18), (1, 21), (1, 24)], .leaf [(0, 1), (0, 7), (0, 14), (0, 18), (1, 21), (0, 28)], .leaf [(0, 1), (1, 14), (1, 16), (0, 18), (1, 24), (1, 28)], .leaf [(0, 1), (0, 7), (0, 9), (1, 16), (0, 18), (0, 21)], .leaf [(0, 1), (0, 7), (0, 9), (0, 14), (0, 21), (2, 21)], .leaf [(0, 1), (0, 7), (2, 7), (0, 14), (1, 16), (1, 24), (1, 48)], .leaf [(0, 1), (0, 7), (1, 16), (0, 18), (0, 21), (0, 28)]], .leaf [(0, 1), (0, 9), (1, 16), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24), (0, 36)], .leaf [(0, 1), (0, 6), (1, 16), (1, 18), (0, 24), (1, 36)]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 36)], .leaf [(0, 1), (0, 3), (0, 12), (1, 16), (0, 36), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 36)], .split 7 [.leaf [(0, 1), (0, 3), (2, 3), (0, 12), (1, 14), (0, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 12), (1, 18)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 12), (1, 18), (0, 36)], .leaf [(0, 1), (0, 3), (0, 7), (2, 7), (0, 14), (1, 18)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 28)], .leaf [(0, 1), (0, 3), (0, 7), (0, 12), (0, 21), (2, 21)], .leaf [(0, 3), (0, 7), (0, 12), (0, 14), (0, 21), (2, 21)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)]], .split 3 [.leaf [(0, 1), (0, 9), (0, 16), (0, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 7), (0, 16), (0, 21), (0, 28)], .leaf [(0, 1), (0, 7), (1, 18), (1, 21), (1, 24), (1, 36)], .leaf [(0, 1), (0, 7), (1, 18), (1, 24), (0, 28)], .leaf [(0, 1), (1, 14), (1, 18), (1, 21), (1, 24), (1, 28)], .leaf [(0, 1), (0, 7), (2, 7), (0, 16), (2, 21), (1, 24)], .leaf [(0, 1), (0, 7), (0, 14), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 14), (0, 16), (1, 24), (1, 28)]], .leaf [(0, 1), (0, 9), (0, 18), (1, 24), (0, 48)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 24), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (0, 16)], .leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 18), (0, 24)]]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 6), (1, 18), (1, 24), (1, 36), (1, 48)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 48)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12), (0, 24)], .split 3 [.split 7 [.leaf [(0, 1), (0, 7), (0, 8), (0, 14), (2, 21)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 14), (1, 28), (1, 42)], .leaf [(0, 1), (0, 7), (0, 8), (0, 21), (0, 24), (0, 28)], .leaf [(0, 1), (0, 7), (0, 8), (1, 18), (0, 24), (1, 36)], .leaf [(0, 1), (0, 7), (0, 8), (0, 14), (0, 24), (0, 28)], .leaf [(0, 1), (0, 8), (1, 14), (1, 18), (1, 21), (1, 28)], .leaf [(0, 1), (0, 7), (2, 7), (0, 21), (2, 21), (1, 28)]], .leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 8), (2, 9), (1, 21), (0, 24)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 14)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (1, 14), (1, 21), (1, 42)], .leaf [(0, 1), (0, 7), (0, 9), (0, 21), (0, 24)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (2, 21)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 24)]]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 8), (0, 9), (0, 14), (0, 16)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9), (0, 16), (1, 21)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 14)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 16), (1, 42)]], .split 7 [.leaf [(0, 1), (0, 7), (0, 8), (0, 14), (0, 16), (0, 28)], .leaf [(0, 1), (0, 8), (1, 14), (1, 18), (1, 21), (1, 28)], .leaf [(0, 1), (0, 7), (0, 16), (0, 21), (1, 28)], .leaf [(0, 1), (0, 7), (0, 8), (0, 14), (2, 21)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 14), (1, 28), (1, 42)], .leaf [(0, 1), (0, 7), (0, 8), (0, 16), (0, 21), (0, 28)], .leaf [(0, 1), (0, 7), (0, 8), (0, 16), (1, 18), (1, 36)]]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 16), (1, 18), (0, 48)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 3), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 16)]], .leaf [(0, 1), (0, 4), (0, 12), (1, 16), (0, 24), (1, 48)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (1, 16)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (1, 24)], .split 3 [.leaf [(0, 3), (0, 9), (0, 16), (0, 36), (1, 72)], .leaf [(0, 3), (2, 3), (0, 16), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 9), (1, 14), (0, 16), (0, 24)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (0, 14), (0, 16)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (0, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 4), (0, 12), (0, 16), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 16), (0, 18)]]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (1, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8), (2, 9)], .leaf [(0, 1), (0, 4), (0, 8), (2, 9), (1, 14), (0, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8), (2, 9), (2, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 4), (0, 8), (2, 9), (0, 21), (1, 24)]], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8), (0, 12)], .split 3 [.split 7 [.leaf [(0, 3), (0, 7), (0, 8), (0, 14), (2, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (1, 14), (0, 21)], .leaf [(0, 1), (0, 3), (0, 7), (0, 8), (0, 28)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 3), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (1, 21), (0, 24), (1, 28), (1, 36)], .leaf [(0, 1), (0, 3), (0, 7), (0, 21), (2, 21), (0, 24)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 9), (2, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 16), (1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (0, 3), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 16), (1, 21), (1, 28), (1, 36)], .leaf [(0, 1), (0, 3), (0, 7), (0, 16), (0, 21), (2, 21)], .leaf [(0, 3), (0, 7), (0, 8), (0, 14), (2, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (1, 14), (0, 16)], .leaf [(0, 1), (0, 3), (0, 7), (0, 8), (0, 28)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 8), (0, 14)]]], .leaf [(0, 1), (0, 4), (0, 8), (0, 16), (1, 24), (0, 48)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8), (0, 12)]]]]], .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 2), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .split 7 [.leaf [(0, 2), (0, 9), (0, 14), (0, 18), (1, 21), (1, 24)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (0, 18), (1, 21), (1, 24)], .leaf [(0, 2), (1, 16), (0, 18), (1, 21), (1, 24), (1, 28)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 9), (1, 16), (0, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 9), (0, 14), (0, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (1, 16), (1, 24), (1, 48)], .leaf [(0, 1), (0, 2), (0, 7), (0, 9), (0, 18), (0, 21)]], .leaf [(0, 1), (0, 2), (0, 9), (2, 9), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 9)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 18)], .split 7 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (2, 7)], .leaf [(0, 1), (0, 2), (0, 3), (0, 6), (0, 14), (1, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (2, 21), (1, 63)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 7)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (2, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 7)]]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 16), (0, 48)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 24), (1, 48)], .split 3 [.leaf [(0, 1), (0, 2), (0, 9), (0, 16), (1, 24), (0, 36)], .split 7 [.leaf [(0, 2), (0, 7), (0, 16), (0, 21), (0, 28)], .leaf [(0, 2), (0, 14), (1, 18), (1, 21), (1, 24), (1, 36)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 14), (0, 16), (1, 18), (1, 24)], .leaf [(0, 2), (0, 16), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 2), (0, 7), (2, 7), (0, 16), (2, 21), (1, 24)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (0, 21), (2, 21), (1, 24)], .leaf [(0, 2), (0, 14), (0, 16), (1, 24), (1, 28)]], .leaf [(0, 2), (0, 9), (0, 18), (1, 24), (0, 48)]], .leaf [(0, 1), (0, 2), (0, 3), (0, 6), (0, 16), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (2, 7)], .leaf [(0, 1), (0, 2), (0, 3), (0, 6), (0, 14), (1, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 7), (1, 24)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 7)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (2, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 7)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 21)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 9)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 18)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 24)], .split 3 [.split 7 [.leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 14), (0, 21)], .leaf [(0, 2), (0, 7), (2, 7), (0, 8), (0, 14), (1, 28), (1, 42)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (1, 18), (0, 21), (0, 24)], .leaf [(0, 1), (0, 2), (0, 8), (0, 14), (1, 18), (1, 21), (1, 36)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 2), (0, 8), (1, 18), (1, 21), (0, 24), (1, 28)], .leaf [(0, 2), (0, 7), (2, 7), (0, 21), (2, 21), (1, 28)]], .leaf [(0, 2), (0, 8), (0, 9), (0, 18), (1, 36)], .split 7 [.leaf [(0, 2), (0, 8), (0, 9), (2, 9), (1, 21), (0, 24)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 24), (1, 42)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (2, 9), (0, 21), (2, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 2), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 24)]]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 2), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 2), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 16)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 16), (1, 21)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 16), (1, 42)]], .split 7 [.leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 2), (0, 8), (0, 16), (1, 18), (1, 21), (1, 28)], .leaf [(0, 2), (0, 7), (0, 16), (0, 21), (1, 28)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 14), (0, 21)], .leaf [(0, 2), (0, 7), (2, 7), (0, 8), (0, 14), (1, 28), (1, 42)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 16), (1, 18), (0, 21)], .leaf [(0, 1), (0, 2), (0, 14), (0, 16), (1, 18), (1, 36)]]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (1, 24), (0, 48)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 4), (1, 18), (1, 21), (1, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 14), (1, 21), (0, 42)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (2, 21), (1, 24)], .leaf [(0, 1), (0, 2), (0, 4), (0, 21), (2, 21), (1, 42)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (0, 28)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 14)], .leaf [(0, 2), (0, 4), (0, 7), (2, 7), (0, 14), (1, 18)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 18), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24), (1, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (0, 12)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 4), (0, 16), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 4), (0, 16), (1, 18), (1, 24), (0, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 18)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 16)], .leaf [(0, 2), (0, 4), (0, 12), (0, 16), (1, 18), (0, 24)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (0, 12)]]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (2, 9), (1, 24)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)], .split 3 [.split 7 [.leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 8)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (1, 18), (2, 21)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (0, 28)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 14)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (0, 8)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (1, 21), (0, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (1, 21), (0, 24), (1, 36)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9), (0, 16)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 18)], .split 7 [.leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (0, 8)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (1, 21), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (0, 16), (1, 21), (1, 36)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 8)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (2, 21)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (0, 28)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 14)]]], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (1, 24)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)]]]]]]
private def treeA2Large_0_1 : WTree := .split 2 [.split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .split 7 [.leaf [(0, 1), (2, 1), (0, 7), (0, 9), (0, 18), (1, 24)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14), (0, 18), (0, 28)], .leaf [(0, 1), (2, 1), (0, 9), (1, 14), (1, 16), (0, 18), (1, 21), (1, 24)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 9), (0, 18)], .leaf [(0, 1), (2, 1), (0, 7), (0, 9), (0, 14), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (2, 1), (0, 7), (0, 9), (1, 16), (0, 21), (0, 28)]], .leaf [(0, 1), (2, 1), (0, 9), (2, 9), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (1, 16), (0, 24), (0, 36)], .leaf [(0, 1), (2, 1), (0, 6), (1, 18), (1, 36)]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 12), (1, 16), (0, 36), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (0, 3), (2, 3), (0, 12), (1, 14), (0, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 28)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12), (0, 14)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 9), (2, 9), (0, 16), (1, 24), (0, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 16), (0, 21), (0, 28)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 16), (1, 18), (1, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14), (1, 18), (0, 28)], .leaf [(0, 1), (1, 14), (1, 18), (1, 21), (1, 24), (1, 28)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 16), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14), (1, 18), (0, 21), (2, 21), (1, 36)], .leaf [(0, 1), (0, 14), (0, 16), (1, 24), (1, 28)]], .leaf [(0, 1), (2, 1), (0, 9), (0, 16), (0, 18), (0, 48)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 6), (1, 18), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 18), (0, 24)]]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 6), (1, 18), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 48)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (0, 12)], .split 3 [.split 7 [.leaf [(0, 1), (0, 7), (0, 8), (0, 14), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 8), (0, 14), (1, 18)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (1, 18), (0, 21), (0, 28)], .leaf [(0, 1), (0, 7), (0, 8), (1, 18), (0, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (0, 14), (0, 24)], .leaf [(0, 1), (0, 8), (1, 14), (1, 18), (1, 21), (1, 28)], .leaf [(0, 1), (0, 7), (2, 7), (0, 21), (2, 21), (1, 28)]], .leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 8), (2, 9), (1, 21), (0, 24)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (2, 9), (0, 14)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9), (1, 14), (1, 28)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (2, 9), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 14)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 24)]]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 14)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9), (0, 16), (1, 21)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (2, 9), (0, 14)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9), (1, 14), (1, 28)]], .split 7 [.leaf [(0, 1), (2, 1), (0, 7), (0, 8), (0, 14), (0, 16)], .leaf [(0, 1), (0, 8), (1, 14), (1, 18), (1, 21), (1, 28)], .leaf [(0, 1), (0, 7), (0, 16), (0, 21), (1, 28)], .leaf [(0, 1), (0, 7), (0, 8), (0, 14), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 8), (0, 14), (1, 18)], .leaf [(0, 1), (0, 7), (0, 8), (0, 16), (0, 21), (0, 28)], .leaf [(0, 1), (0, 7), (0, 8), (0, 16), (1, 18), (1, 36)]]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 16), (1, 18)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (0, 12)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (1, 16), (1, 18), (1, 24), (1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 4), (0, 12), (1, 16), (0, 24), (1, 48)], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 12)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .split 3 [.split 7 [.leaf [(0, 1), (2, 1), (0, 4), (0, 9), (2, 9), (1, 14), (0, 24)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (2, 7), (2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (0, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 4), (0, 12), (0, 16), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 16), (0, 18)]]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (1, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8), (2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 8), (1, 14), (1, 21), (1, 24)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (2, 7), (2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (0, 8), (2, 9)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 4), (0, 8), (2, 9), (0, 21), (1, 24)]], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 8)], .split 3 [.split 7 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (1, 14), (0, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 14)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (1, 21), (1, 28), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 21), (2, 21)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 16), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (0, 16), (1, 28), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (1, 14), (0, 16)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 16)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 14)]]], .leaf [(0, 1), (0, 4), (0, 8), (0, 16), (1, 24), (0, 48)], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 8)]]]]], .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 2), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .leaf [(2, 1), (0, 2), (0, 9), (1, 16), (0, 18), (1, 24), (1, 48)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (2, 9), (1, 16), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 16), (0, 48)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 24), (1, 48)], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 9), (2, 9), (1, 24), (0, 36)], .leaf [(2, 1), (0, 2), (0, 16), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(2, 1), (0, 2), (0, 9), (0, 16), (0, 18), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)]]], .split 2 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 24)], .split 3 [.split 7 [.leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 14), (0, 21)], .leaf [(2, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14), (1, 18), (1, 28)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 21), (0, 24)], .leaf [(0, 1), (2, 1), (0, 2), (0, 8), (0, 14), (1, 21), (1, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (2, 7)], .leaf [(0, 1), (0, 2), (0, 8), (1, 18), (1, 21), (0, 24), (1, 28)], .leaf [(0, 2), (0, 7), (2, 7), (0, 21), (2, 21), (1, 28)]], .leaf [(0, 2), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (2, 9), (0, 24)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 8), (0, 9), (0, 16), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (2, 9), (0, 16)], .split 7 [.leaf [(0, 1), (2, 1), (0, 2), (0, 7), (2, 7)], .leaf [(0, 1), (0, 2), (0, 8), (0, 16), (1, 18), (1, 21), (1, 28)], .leaf [(0, 2), (0, 7), (0, 16), (0, 21), (1, 28)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 8), (0, 14), (0, 16), (1, 18)], .leaf [(2, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14), (1, 18), (1, 28)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 16), (0, 21)], .leaf [(2, 1), (0, 2), (0, 8), (0, 14), (0, 16), (1, 36)]]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 4), (1, 18), (1, 21), (1, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 14), (1, 18)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 7)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (1, 18), (2, 21)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 7)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 14)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 7), (0, 14)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 18), (1, 24), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 12), (0, 24), (1, 48)], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 18), (1, 24), (0, 36)], .leaf [(0, 1), (0, 4), (0, 16), (1, 18), (1, 24), (0, 48)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 12), (0, 16), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (2, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (1, 18), (0, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (0, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (0, 16)]]]]]
private def treeA2Large_1_0 : WTree := .split 2 [.split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (0, 18), (1, 21), (1, 24)], .leaf [(0, 1), (0, 7), (0, 14), (0, 18), (1, 21), (0, 28)], .leaf [(0, 1), (1, 16), (0, 18), (1, 21), (1, 24), (1, 28)], .leaf [(0, 1), (0, 7), (0, 9), (1, 16), (0, 18), (0, 21)], .leaf [(0, 1), (0, 7), (0, 9), (0, 14), (0, 21), (2, 21)], .leaf [(0, 1), (0, 7), (2, 7), (0, 14), (1, 16), (1, 24), (1, 48)], .leaf [(0, 1), (0, 7), (1, 16), (0, 18), (0, 21), (0, 28)]], .leaf [(0, 1), (0, 9), (1, 16), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24), (0, 36)], .split 7 [.leaf [(0, 1), (0, 3), (0, 6), (0, 21), (0, 24), (1, 28)], .leaf [(0, 1), (0, 3), (0, 6), (2, 7), (1, 16), (1, 28), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 14), (1, 16), (0, 24)], .leaf [(0, 3), (0, 6), (0, 7), (2, 7), (2, 21), (1, 63)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7), (1, 16), (0, 21)], .leaf [(0, 3), (0, 6), (0, 7), (2, 7), (0, 21), (0, 28)], .leaf [(0, 1), (0, 3), (0, 6), (0, 14), (1, 16), (0, 24), (0, 28)]]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 36)], .leaf [(0, 1), (0, 3), (0, 12), (1, 16), (0, 36), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 36)], .split 7 [.leaf [(0, 1), (0, 3), (2, 3), (0, 12), (1, 18), (0, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 12), (1, 18)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 12), (1, 18), (0, 36)], .leaf [(0, 1), (0, 3), (0, 7), (2, 7), (0, 14), (1, 18)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 28)], .leaf [(0, 1), (0, 3), (0, 7), (0, 12), (0, 21), (2, 21)], .leaf [(0, 3), (0, 7), (0, 12), (0, 14), (0, 21), (2, 21)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)]], .split 3 [.leaf [(0, 1), (0, 9), (0, 16), (0, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 7), (0, 16), (0, 21), (0, 28)], .leaf [(0, 1), (0, 7), (1, 18), (1, 21), (1, 24), (1, 36)], .leaf [(0, 1), (0, 7), (1, 18), (1, 24), (0, 28)], .leaf [(0, 1), (0, 16), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 1), (0, 7), (2, 7), (0, 16), (2, 21), (1, 24)], .leaf [(0, 1), (0, 7), (0, 14), (0, 21), (2, 21), (0, 42)], .leaf [(0, 1), (0, 14), (0, 16), (1, 24), (1, 28)]], .leaf [(0, 1), (0, 9), (0, 18), (1, 24), (0, 48)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 24), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (0, 16)], .leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 18), (0, 24)]]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 3), (0, 6), (2, 7), (1, 24), (1, 28), (1, 36)], .leaf [(0, 3), (0, 6), (0, 14), (1, 21), (0, 42)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7), (2, 7), (0, 21), (1, 24)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7), (0, 21), (1, 24), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7), (2, 7), (0, 21), (1, 24)], .leaf [(0, 1), (0, 6), (0, 7), (0, 14), (0, 28), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 21), (0, 42)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 48)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12), (0, 24)], .split 3 [.leaf [(0, 1), (0, 8), (1, 18), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 24), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 8), (0, 9), (0, 14), (0, 16)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9), (0, 16), (1, 21)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 14)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 16), (1, 42)]], .leaf [(0, 1), (0, 8), (0, 16), (1, 18), (1, 36), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 3), (0, 6), (0, 7), (2, 7), (0, 21), (1, 24)], .leaf [(0, 1), (0, 6), (0, 7), (0, 14), (0, 16), (0, 28)], .leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 21), (1, 24), (1, 28)], .leaf [(0, 1), (0, 3), (0, 6), (2, 7), (0, 16), (1, 24), (1, 28)], .leaf [(0, 3), (0, 6), (0, 14), (1, 21), (0, 42)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7), (2, 7), (0, 21), (1, 24)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7), (0, 16), (0, 21)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 3), (1, 18), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 3), (0, 7), (2, 7), (0, 21), (2, 21), (1, 24)], .leaf [(0, 1), (0, 3), (0, 7), (0, 14), (0, 21), (2, 21), (1, 24)], .leaf [(0, 1), (0, 3), (2, 3), (0, 21), (2, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (1, 18), (0, 28)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 14), (0, 28), (1, 36)], .leaf [(0, 1), (0, 3), (0, 7), (2, 7), (0, 14), (1, 18)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)], .split 7 [.leaf [(0, 1), (0, 3), (2, 3), (2, 9), (0, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (2, 7), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 21), (0, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 9), (2, 9)], .leaf [(0, 3), (2, 3), (0, 7), (2, 9), (0, 21), (2, 21)]]], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24), (1, 48)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18), (0, 24)], .split 7 [.leaf [(0, 1), (0, 4), (0, 9), (0, 21), (0, 24)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (0, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (0, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9), (2, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 9), (0, 14)]]], .split 3 [.leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (1, 36)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (0, 36)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (1, 36)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (0, 36)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 9), (2, 9)]], .split 3 [.leaf [(0, 3), (0, 9), (0, 16), (0, 36), (1, 72)], .leaf [(0, 3), (2, 3), (0, 16), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (0, 14), (0, 16)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (0, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 4), (0, 12), (0, 16), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 16), (0, 18)]]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (1, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8), (2, 9)], .leaf [(0, 1), (0, 4), (0, 8), (2, 9), (1, 24), (0, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8), (2, 9), (2, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 4), (0, 8), (2, 9), (0, 21), (1, 24)]], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8), (0, 12)], .split 3 [.split 7 [.leaf [(0, 3), (0, 7), (0, 8), (0, 14), (2, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 21), (2, 21)], .leaf [(0, 1), (0, 3), (0, 7), (0, 8), (0, 28)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 3), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (1, 21), (0, 24), (1, 28), (1, 36)], .leaf [(0, 1), (0, 3), (0, 7), (0, 21), (2, 21), (0, 24)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 9), (2, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 16), (1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (0, 3), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 16), (1, 21), (1, 28), (1, 36)], .leaf [(0, 1), (0, 3), (0, 7), (0, 16), (0, 21), (2, 21)], .leaf [(0, 3), (0, 7), (0, 8), (0, 14), (2, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 16), (2, 21)], .leaf [(0, 1), (0, 3), (0, 7), (0, 8), (0, 28)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 8), (0, 14)]]], .leaf [(0, 1), (0, 4), (0, 8), (0, 16), (1, 24), (0, 48)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8), (0, 12)]]]]], .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 2), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .split 7 [.leaf [(0, 2), (0, 9), (0, 14), (1, 16), (0, 18), (1, 24), (0, 28)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (0, 18), (1, 21), (1, 24)], .leaf [(0, 2), (1, 16), (0, 18), (1, 21), (1, 24), (1, 28)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 9), (1, 16), (0, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 9), (0, 14), (0, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (1, 16), (1, 24), (1, 48)], .leaf [(0, 1), (0, 2), (0, 7), (0, 9), (0, 18), (0, 21)]], .leaf [(0, 1), (0, 2), (0, 9), (2, 9), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 9)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 18)], .split 7 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (2, 7)], .leaf [(0, 1), (0, 2), (0, 3), (0, 6), (0, 14), (1, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (2, 21), (1, 63)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 7)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (2, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 7)]]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 16), (0, 48)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 24), (1, 48)], .split 3 [.leaf [(0, 1), (0, 2), (0, 9), (0, 16), (1, 24), (0, 36)], .split 7 [.leaf [(0, 2), (0, 7), (0, 16), (0, 21), (0, 28)], .leaf [(0, 1), (0, 2), (0, 14), (1, 18), (1, 24), (0, 28), (1, 36)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 14), (0, 16), (1, 18), (1, 24)], .leaf [(0, 2), (0, 16), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 2), (0, 7), (2, 7), (0, 16), (2, 21), (1, 24)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (0, 21), (2, 21), (1, 24)], .leaf [(0, 2), (0, 14), (0, 16), (1, 24), (1, 28)]], .leaf [(0, 2), (0, 9), (0, 18), (1, 24), (0, 48)]], .leaf [(0, 1), (0, 2), (0, 3), (0, 6), (0, 16), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (2, 7)], .leaf [(0, 1), (0, 2), (0, 3), (0, 6), (0, 14), (1, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 7), (1, 24)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 7)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (2, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 7)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 21)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 9)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 18)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 24)], .split 3 [.split 7 [.leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 14), (0, 21)], .leaf [(0, 2), (0, 7), (2, 7), (0, 8), (0, 14), (1, 28), (1, 42)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (1, 18), (0, 21), (0, 24)], .leaf [(0, 1), (0, 2), (0, 14), (1, 18), (0, 24), (1, 36)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 2), (0, 8), (1, 18), (1, 21), (0, 24), (1, 28)], .leaf [(0, 2), (0, 7), (2, 7), (0, 21), (2, 21), (1, 28)]], .leaf [(0, 2), (0, 8), (0, 9), (0, 18), (1, 36)], .split 7 [.leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 24), (0, 28)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 24), (1, 42)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (2, 9), (0, 21), (2, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 2), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 24)]]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 2), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 2), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 16)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 16), (1, 42)]], .split 7 [.leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 2), (0, 8), (0, 16), (1, 18), (1, 21), (1, 28)], .leaf [(0, 2), (0, 7), (0, 16), (0, 21), (1, 28)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 14), (0, 21)], .leaf [(0, 2), (0, 7), (2, 7), (0, 8), (0, 14), (1, 28), (1, 42)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 16), (1, 18), (0, 21)], .leaf [(0, 1), (0, 2), (0, 14), (0, 16), (1, 18), (1, 36)]]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (1, 24), (0, 48)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 4), (1, 18), (1, 21), (1, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 14), (1, 21), (0, 42)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (2, 21), (1, 24)], .leaf [(0, 1), (0, 2), (0, 4), (0, 21), (2, 21), (1, 42)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (0, 28)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 14)], .leaf [(0, 2), (0, 4), (0, 7), (2, 7), (0, 14), (1, 18)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 18), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24), (1, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (0, 12)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 4), (0, 16), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 4), (0, 16), (1, 18), (1, 24), (0, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 18)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 16)], .leaf [(0, 2), (0, 4), (0, 12), (0, 16), (1, 18), (0, 24)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (0, 12)]]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (2, 9), (1, 24)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)], .split 3 [.split 7 [.leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 8)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (1, 18), (2, 21)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (0, 28)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 14)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (0, 8)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (1, 21), (0, 24), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (1, 21), (0, 24), (1, 36)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9), (0, 16)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 18)], .split 7 [.leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (0, 8)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (1, 21), (1, 36)], .leaf [(0, 1), (0, 4), (0, 8), (0, 16), (1, 21), (1, 36)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 8)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (2, 21)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (2, 7), (0, 28)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 14)]]], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (1, 24)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)]]]]]]
private def treeA2Large_1_1 : WTree := .split 2 [.split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .split 7 [.leaf [(0, 1), (2, 1), (0, 7), (0, 9), (0, 18), (1, 24)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14), (0, 18), (0, 28)], .leaf [(0, 1), (1, 16), (0, 18), (1, 21), (1, 24), (1, 28)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 9), (0, 18)], .leaf [(0, 1), (2, 1), (0, 7), (0, 9), (0, 14), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (2, 1), (0, 7), (0, 9), (1, 16), (0, 21), (0, 28)]], .leaf [(0, 1), (2, 1), (0, 9), (2, 9), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (1, 16), (0, 24), (0, 36)], .split 7 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 21), (0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 14), (1, 16), (0, 24)], .leaf [(2, 1), (0, 3), (0, 6), (2, 7), (2, 21), (1, 63)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7), (0, 21)], .leaf [(2, 1), (0, 3), (0, 6), (2, 7), (0, 21)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7)]]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 12), (1, 16), (0, 36), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (0, 3), (2, 3), (0, 12), (1, 18), (0, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 28)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12), (0, 14)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 9), (2, 9), (0, 16), (1, 24), (0, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 16), (0, 21), (0, 28)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 16), (1, 18), (1, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14), (1, 18), (0, 28)], .leaf [(0, 1), (0, 16), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 16), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14), (1, 18), (0, 21), (2, 21), (1, 36)], .leaf [(0, 1), (0, 14), (0, 16), (1, 24), (1, 28)]], .leaf [(0, 1), (2, 1), (0, 9), (0, 16), (0, 18), (0, 48)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 18), (0, 24)]]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 7)], .leaf [(0, 3), (0, 6), (0, 14), (1, 21), (0, 42)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7), (2, 7), (1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7), (0, 21)], .leaf [(2, 1), (0, 3), (0, 6), (2, 7), (0, 21)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 21), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 48)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (0, 12)], .split 3 [.leaf [(0, 1), (0, 8), (1, 18), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (0, 24), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 14)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9), (0, 16), (1, 21)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (2, 9), (0, 14)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9), (0, 16), (1, 28)]], .leaf [(0, 1), (0, 8), (0, 16), (1, 18), (1, 36), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .split 7 [.leaf [(2, 1), (0, 3), (0, 6), (2, 7), (0, 21)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 21), (1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 7)], .leaf [(0, 3), (0, 6), (0, 14), (1, 21), (0, 42)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7), (2, 7), (1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7), (0, 21)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (0, 12)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (1, 18), (1, 24), (1, 36), (1, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)]], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24), (1, 48)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18), (0, 24)], .split 7 [.leaf [(0, 1), (0, 4), (0, 9), (0, 21), (0, 24)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (0, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (0, 28)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (2, 7), (2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 9), (0, 14)]]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 12)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (2, 7), (2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (0, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 4), (0, 12), (0, 16), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 16), (0, 18)]]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (1, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8), (2, 9)], .leaf [(0, 1), (0, 4), (0, 8), (2, 9), (1, 24), (0, 28)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (2, 7), (2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (0, 8), (2, 9)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 4), (0, 8), (2, 9), (0, 21), (1, 24)]], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 8)], .split 3 [.split 7 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 3), (2, 3), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 14)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (1, 21), (1, 28), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 21), (2, 21)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 16), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (0, 16), (1, 28), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 3), (2, 3), (0, 16), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 16)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 14)]]], .leaf [(0, 1), (0, 4), (0, 8), (0, 16), (1, 24), (0, 48)], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 8)]]]]], .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 2), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .leaf [(2, 1), (0, 2), (0, 9), (1, 16), (0, 18), (1, 24), (1, 48)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (2, 9), (1, 16), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 16), (0, 48)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 24), (1, 48)], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 9), (2, 9), (1, 24), (0, 36)], .leaf [(2, 1), (0, 2), (0, 16), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(2, 1), (0, 2), (0, 9), (0, 16), (0, 18), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)]]], .split 2 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 24)], .split 3 [.split 7 [.leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 14), (0, 21)], .leaf [(2, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14), (1, 18), (1, 28)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 21), (0, 24)], .leaf [(2, 1), (0, 2), (0, 8), (0, 14), (0, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (2, 7)], .leaf [(0, 1), (0, 2), (0, 8), (1, 18), (1, 21), (0, 24), (1, 28)], .leaf [(0, 2), (0, 7), (2, 7), (0, 21), (2, 21), (1, 28)]], .leaf [(0, 2), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (2, 9), (0, 24)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 8), (0, 9), (0, 16), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (2, 9), (0, 16)], .split 7 [.leaf [(0, 1), (2, 1), (0, 2), (0, 7), (2, 7)], .leaf [(0, 1), (0, 2), (0, 8), (0, 16), (1, 18), (1, 21), (1, 28)], .leaf [(0, 2), (0, 7), (0, 16), (0, 21), (1, 28)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 8), (0, 14), (0, 16), (1, 18)], .leaf [(2, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14), (1, 18), (1, 28)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 16), (0, 21)], .leaf [(2, 1), (0, 2), (0, 8), (0, 14), (0, 16), (1, 36)]]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 4), (1, 18), (1, 21), (1, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 14), (1, 18)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 7)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (1, 18), (2, 21)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 7)], .leaf [(0, 1), (0, 2), (0, 4), (0, 7), (0, 14)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 7), (0, 14)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 18), (1, 24), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 12), (0, 24), (1, 48)], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 18), (1, 24), (0, 36)], .leaf [(0, 1), (0, 4), (0, 16), (1, 18), (1, 24), (0, 48)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 12), (0, 16), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (2, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (1, 18), (0, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (0, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (0, 16)]]]]]
private def treeA2Large_2_0 : WTree := .split 2 [.split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (1, 16), (0, 18), (1, 24), (0, 28)], .leaf [(0, 1), (0, 7), (0, 14), (0, 18), (1, 21), (0, 28)], .leaf [(0, 1), (1, 16), (0, 18), (1, 21), (1, 24), (1, 28)], .leaf [(0, 1), (0, 7), (0, 9), (1, 16), (0, 18), (0, 21)], .leaf [(0, 1), (0, 7), (0, 9), (0, 14), (0, 21), (2, 21)], .leaf [(0, 1), (0, 7), (2, 7), (0, 14), (1, 16), (1, 24), (1, 48)], .leaf [(0, 1), (0, 7), (1, 16), (0, 18), (0, 21), (0, 28)]], .leaf [(0, 1), (0, 9), (1, 16), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24), (0, 36)], .split 7 [.leaf [(0, 1), (0, 3), (0, 6), (0, 21), (0, 24), (1, 28)], .leaf [(0, 1), (0, 3), (0, 6), (2, 7), (1, 16), (1, 28), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 14), (1, 16), (0, 24)], .leaf [(0, 3), (0, 6), (0, 7), (2, 7), (2, 21), (1, 63)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7), (1, 16), (0, 21)], .leaf [(0, 3), (0, 6), (0, 7), (2, 7), (0, 21), (0, 28)], .leaf [(0, 1), (0, 3), (0, 6), (0, 14), (1, 16), (0, 24), (0, 28)]]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 36)], .leaf [(0, 1), (0, 3), (0, 12), (1, 16), (0, 36), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 36)], .split 7 [.leaf [(0, 1), (0, 3), (2, 3), (0, 12), (1, 18), (0, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 12), (1, 18)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 12), (1, 18), (0, 36)], .leaf [(0, 1), (0, 3), (0, 7), (2, 7), (0, 14), (1, 18)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 28)], .leaf [(0, 1), (0, 3), (0, 7), (0, 12), (0, 21), (2, 21)], .leaf [(0, 3), (0, 7), (0, 12), (0, 14), (0, 21), (2, 21)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)]], .split 3 [.leaf [(0, 1), (0, 9), (0, 16), (0, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 7), (0, 16), (0, 21), (0, 28)], .leaf [(0, 1), (0, 7), (0, 16), (1, 24), (0, 28), (0, 48)], .leaf [(0, 1), (0, 7), (1, 18), (1, 24), (0, 28)], .leaf [(0, 1), (0, 16), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 1), (0, 7), (2, 7), (0, 16), (2, 21), (1, 24)], .leaf [(0, 1), (0, 7), (0, 14), (0, 21), (2, 21), (0, 42)], .leaf [(0, 1), (0, 14), (0, 16), (1, 24), (1, 28)]], .leaf [(0, 1), (0, 9), (0, 18), (1, 24), (0, 48)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 24), (1, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (0, 16)], .leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 18), (0, 24)]]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 6), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 48)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12), (0, 24)], .split 3 [.leaf [(0, 1), (0, 8), (1, 18), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 24), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 8), (0, 9), (0, 14), (0, 16)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 14)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 16), (1, 42)]], .leaf [(0, 1), (0, 8), (0, 16), (1, 18), (1, 36), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 6), (0, 16), (1, 24), (0, 48), (1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 3), (1, 18), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 3), (0, 7), (2, 7), (0, 21), (2, 21), (1, 24)], .leaf [(0, 1), (0, 3), (0, 7), (0, 14), (0, 21), (2, 21), (1, 24)], .leaf [(0, 1), (0, 3), (2, 3), (0, 21), (2, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (1, 18), (0, 28)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 14), (0, 28), (1, 36)], .leaf [(0, 1), (0, 3), (0, 7), (2, 7), (0, 14), (1, 18)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)], .split 7 [.leaf [(0, 1), (0, 3), (2, 3), (2, 9), (0, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (2, 7), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 21), (0, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 9), (2, 9)], .leaf [(0, 3), (2, 3), (0, 7), (2, 9), (0, 21), (2, 21)]]], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24), (1, 48)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18), (0, 24)], .split 7 [.leaf [(0, 1), (0, 4), (0, 9), (0, 21), (0, 24)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (0, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (0, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9), (2, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 9), (0, 14)]]], .split 3 [.leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (1, 36)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (0, 36)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (1, 36)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (0, 36)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 9), (2, 9)]], .split 3 [.leaf [(0, 3), (0, 9), (0, 16), (0, 36), (1, 72)], .leaf [(0, 3), (2, 3), (0, 16), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (0, 14), (0, 16)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (0, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 4), (0, 12), (0, 16), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 16), (0, 18)]]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 8), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8), (0, 12)], .split 3 [.leaf [(0, 3), (2, 3), (0, 8), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 9), (2, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 16), (1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 9), (2, 9)], .leaf [(0, 3), (2, 3), (0, 8), (0, 16), (1, 36), (0, 72)]], .leaf [(0, 1), (0, 4), (0, 8), (0, 16), (1, 24), (0, 48)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8), (0, 12)]]]]], .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 2), (1, 18), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 2), (0, 7), (2, 7), (0, 21), (2, 21), (1, 24)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (0, 21), (2, 21), (1, 24)], .leaf [(0, 1), (0, 2), (2, 7), (0, 14), (1, 18), (1, 24), (1, 36)], .leaf [(0, 1), (0, 2), (1, 18), (0, 21), (1, 24), (1, 36), (1, 48)], .leaf [(0, 1), (0, 2), (0, 14), (1, 18), (1, 24), (0, 28), (1, 36)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 14), (0, 28)]], .split 7 [.leaf [(0, 2), (0, 14), (0, 18), (1, 24), (0, 28), (1, 42)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (0, 18), (1, 21), (1, 24)], .leaf [(0, 2), (0, 9), (0, 18), (1, 24), (1, 28), (1, 42)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 9), (0, 18), (2, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 9), (0, 14), (0, 21)], .leaf [(0, 2), (0, 7), (2, 7), (0, 9), (0, 14), (1, 63)], .leaf [(0, 1), (0, 2), (0, 7), (0, 9), (0, 18), (0, 21)]], .leaf [(0, 1), (0, 2), (0, 9), (2, 9), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 9)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 18)], .split 7 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (2, 7)], .leaf [(0, 1), (0, 2), (0, 3), (0, 6), (0, 14), (1, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (2, 21), (1, 63)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 7)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (2, 21)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 7)]]], .split 3 [.leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9), (0, 12)], .leaf [(0, 1), (0, 2), (0, 12), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 21), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 14)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (2, 21)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 1), (0, 6), (0, 7), (0, 12), (0, 42)]]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 12), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (2, 21)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 1), (0, 6), (0, 7), (0, 12), (0, 42)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 21), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 14)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9), (0, 12)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 9), (0, 16), (1, 24), (0, 36)], .split 7 [.leaf [(0, 2), (0, 7), (0, 16), (0, 21), (0, 28)], .leaf [(0, 1), (0, 2), (0, 14), (1, 18), (1, 24), (0, 28), (1, 36)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 14), (0, 16), (1, 18), (1, 24)], .leaf [(0, 2), (0, 16), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 2), (0, 7), (2, 7), (0, 16), (2, 21), (1, 24)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (0, 21), (2, 21), (1, 24)], .leaf [(0, 1), (0, 2), (2, 7), (0, 14), (1, 18), (1, 24), (1, 36)]], .leaf [(0, 2), (0, 9), (0, 18), (1, 24), (0, 48)]], .leaf [(0, 1), (0, 2), (0, 3), (0, 6), (0, 16), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 6), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 9)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 18)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 24)], .split 3 [.leaf [(0, 2), (0, 8), (1, 18), (0, 24), (1, 36), (0, 48)], .leaf [(0, 2), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 24), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 2), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 2), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 16)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 16), (1, 42)]], .leaf [(0, 2), (0, 8), (0, 16), (1, 18), (1, 36), (0, 72)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (1, 24), (0, 48)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 4), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 18), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24), (1, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (0, 12)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 4), (0, 16), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 4), (0, 16), (1, 24), (0, 48), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 18)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 16)], .leaf [(0, 2), (0, 4), (0, 12), (0, 16), (1, 18), (0, 24)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (0, 12)]]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (2, 9), (1, 24)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9), (0, 16)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 18)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (1, 36), (0, 72)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (1, 24)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)]]]]]]
private def treeA2Large_2_1 : WTree := .split 2 [.split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (1, 16), (1, 18), (1, 24), (1, 36), (1, 48)], .split 7 [.leaf [(0, 1), (2, 1), (0, 7), (0, 9), (0, 18), (1, 24)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14), (0, 18), (0, 28)], .leaf [(0, 1), (1, 16), (0, 18), (1, 21), (1, 24), (1, 28)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 9), (0, 18)], .leaf [(0, 1), (2, 1), (0, 7), (0, 9), (0, 14), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (2, 1), (0, 7), (0, 9), (1, 16), (0, 21), (0, 28)]], .leaf [(0, 1), (2, 1), (0, 9), (2, 9), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (1, 16), (0, 24), (0, 36)], .split 7 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 21), (0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 14), (1, 16), (0, 24)], .leaf [(2, 1), (0, 3), (0, 6), (2, 7), (2, 21), (1, 63)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7), (0, 21)], .leaf [(2, 1), (0, 3), (0, 6), (2, 7), (0, 21)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7)]]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 12), (1, 16), (0, 36), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (0, 3), (2, 3), (0, 12), (1, 18), (0, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7)], .leaf [(0, 1), (0, 3), (0, 12), (1, 18), (0, 28)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12), (0, 14)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 9), (2, 9), (0, 16), (1, 24), (0, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 16), (0, 21), (0, 28)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 16), (1, 18), (1, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14), (1, 18), (0, 28)], .leaf [(0, 1), (0, 16), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 16), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14), (1, 18), (0, 21), (2, 21), (1, 36)], .leaf [(0, 1), (0, 14), (0, 16), (1, 24), (1, 28)]], .leaf [(0, 1), (2, 1), (0, 9), (0, 16), (0, 18), (0, 48)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 18), (0, 24)]]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 6), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 48)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (0, 12)], .split 3 [.leaf [(0, 1), (0, 8), (1, 18), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (0, 24), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 14)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (2, 9), (0, 14)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9), (0, 16), (1, 28)]], .leaf [(0, 1), (0, 8), (0, 16), (1, 18), (1, 36), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 6), (0, 16), (1, 24), (0, 48), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (0, 12)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (1, 18), (1, 24), (1, 36), (1, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)]], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24), (1, 48)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18), (0, 24)], .split 7 [.leaf [(0, 1), (0, 4), (0, 9), (0, 21), (0, 24)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (0, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 9), (0, 24), (0, 28)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (2, 7), (2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 9), (0, 14)]]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 12)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (2, 7), (2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7), (2, 9), (0, 24), (1, 28)], .leaf [(0, 1), (0, 4), (0, 7), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 4), (0, 12), (0, 16), (1, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 16), (0, 18)]]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 8), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 8)], .split 3 [.leaf [(0, 3), (2, 3), (0, 8), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 16), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 3), (2, 3), (0, 8), (0, 16), (1, 36), (0, 72)]], .leaf [(0, 1), (0, 4), (0, 8), (0, 16), (1, 24), (0, 48)], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 8)]]]]], .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 2), (1, 18), (1, 21), (1, 24), (1, 28), (1, 36)], .leaf [(0, 2), (0, 7), (2, 7), (0, 21), (2, 21), (1, 24)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (0, 21), (2, 21), (1, 24)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 14), (1, 18), (1, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 21), (0, 28)], .leaf [(0, 1), (0, 2), (0, 14), (1, 18), (1, 24), (0, 28), (1, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (2, 7)]], .split 7 [.leaf [(0, 1), (2, 1), (0, 2), (0, 9), (0, 14), (0, 28), (1, 42)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (2, 7)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (0, 18), (1, 21), (1, 24)], .leaf [(0, 1), (2, 1), (0, 2), (2, 7), (0, 9), (0, 18), (2, 21)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 9), (0, 14)], .leaf [(2, 1), (0, 2), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (2, 9), (1, 24), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 6), (2, 9)], .leaf [(0, 1), (0, 2), (0, 12), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 21), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 14)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 7)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (2, 21)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (2, 7)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)]]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 12), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (2, 21)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (2, 7)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 21), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 14)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 7)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (2, 9)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 9), (2, 9), (1, 24), (0, 36)], .leaf [(2, 1), (0, 2), (0, 16), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(2, 1), (0, 2), (0, 9), (0, 16), (0, 18), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)]]], .split 2 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 24)], .split 3 [.leaf [(2, 1), (0, 2), (0, 8), (0, 24), (1, 36), (0, 48)], .leaf [(0, 2), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (2, 9), (0, 24)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 8), (0, 9), (0, 16), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (2, 9), (0, 16)], .leaf [(2, 1), (0, 2), (0, 8), (0, 16), (1, 36), (0, 72)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 4), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 18), (1, 24), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 12), (0, 24), (1, 48)], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 18), (1, 24), (0, 36)], .leaf [(0, 1), (0, 4), (0, 16), (1, 24), (0, 48), (1, 72)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 12), (0, 16), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (2, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (1, 18), (0, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (0, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (0, 16)]]]]]
private def treeA2Large_3_0 : WTree := .split 2 [.split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (1, 18), (1, 24), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 7), (0, 18), (1, 24), (0, 28), (1, 42)], .leaf [(0, 1), (0, 7), (0, 14), (0, 18), (1, 21), (0, 28)], .leaf [(0, 1), (0, 9), (0, 18), (1, 24), (1, 28), (1, 42)], .leaf [(0, 1), (0, 7), (0, 9), (0, 18), (0, 21), (2, 21)], .leaf [(0, 1), (0, 7), (0, 9), (0, 14), (0, 21), (2, 21)], .leaf [(0, 1), (0, 7), (2, 7), (0, 9), (0, 14), (1, 63)], .leaf [(0, 1), (0, 7), (0, 9), (0, 18), (0, 21), (0, 42)]], .split 7 [.leaf [(0, 1), (0, 7), (2, 7), (0, 9), (0, 14), (0, 36)], .leaf [(0, 1), (0, 7), (0, 9), (2, 9), (0, 21), (0, 28)], .leaf [(0, 1), (0, 7), (2, 7), (2, 9), (0, 28), (0, 36), (1, 42)], .leaf [(0, 1), (0, 7), (0, 9), (0, 14), (1, 21), (1, 24)], .leaf [(0, 1), (1, 21), (1, 24), (1, 28), (1, 42)], .leaf [(0, 1), (0, 7), (2, 7), (0, 9), (0, 21), (1, 24)], .leaf [(0, 1), (0, 7), (0, 9), (2, 9), (0, 21), (2, 21)]]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24), (0, 36)], .split 7 [.leaf [(0, 1), (0, 3), (0, 6), (0, 21), (0, 24), (1, 28)], .leaf [(0, 1), (0, 3), (0, 6), (2, 7), (1, 21), (0, 24), (1, 36), (1, 42)], .leaf [(0, 1), (0, 3), (0, 6), (0, 14), (1, 21), (0, 24)], .leaf [(0, 1), (0, 6), (0, 7), (2, 7), (0, 14), (0, 21), (0, 42)], .leaf [(0, 3), (0, 6), (0, 7), (0, 21), (2, 21), (1, 42)], .leaf [(0, 3), (0, 6), (0, 7), (2, 7), (0, 21), (0, 28)], .leaf [(0, 1), (0, 6), (0, 7), (0, 14), (0, 28), (1, 36)]]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 36)], .split 7 [.leaf [(0, 1), (0, 3), (0, 12), (1, 21), (0, 28), (0, 36)], .leaf [(0, 1), (0, 3), (0, 7), (0, 12), (0, 21), (2, 21)], .leaf [(0, 3), (0, 7), (0, 12), (0, 14), (0, 21), (2, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 21), (2, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 12), (0, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 12), (0, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 14), (0, 42)]]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 36)], .split 7 [.leaf [(0, 1), (0, 3), (2, 3), (0, 21), (2, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 12), (0, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 12), (0, 36), (1, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 14), (0, 42)], .leaf [(0, 1), (0, 3), (0, 12), (1, 21), (0, 28), (0, 36)], .leaf [(0, 1), (0, 3), (0, 7), (0, 12), (0, 21), (2, 21)], .leaf [(0, 3), (0, 7), (0, 12), (0, 14), (0, 21), (2, 21)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)]], .split 3 [.leaf [(0, 1), (0, 9), (0, 16), (0, 36), (1, 72)], .leaf [(0, 1), (1, 18), (1, 24), (1, 36), (1, 72)], .leaf [(0, 1), (0, 9), (0, 18), (1, 24), (0, 48)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 24), (0, 48)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 6), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 48)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12), (0, 24)], .split 3 [.leaf [(0, 1), (0, 8), (1, 18), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 24), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 8), (0, 9), (0, 14), (0, 16)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 14)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 16), (1, 42)]], .leaf [(0, 1), (0, 8), (0, 16), (1, 18), (1, 36), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 6), (0, 16), (1, 24), (0, 48), (1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9), (0, 18)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 3), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)], .split 7 [.leaf [(0, 1), (0, 3), (2, 3), (2, 9), (0, 21)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (2, 7), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9), (1, 21), (0, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7), (0, 9), (2, 9)], .leaf [(0, 3), (2, 3), (0, 7), (2, 9), (0, 21), (2, 21)]]], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24), (1, 48)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (1, 36), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (1, 36)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (0, 36)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (1, 36)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12), (0, 36)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 9), (2, 9)]], .split 3 [.leaf [(0, 3), (0, 9), (0, 16), (0, 36), (1, 72)], .leaf [(0, 3), (0, 16), (1, 24), (1, 36), (0, 48), (1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (0, 4), (0, 12), (0, 16), (0, 24), (0, 48)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 8), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18), (0, 36)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8), (0, 12)], .split 3 [.leaf [(0, 3), (2, 3), (0, 8), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 9), (2, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 16), (1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 9), (2, 9)], .leaf [(0, 3), (2, 3), (0, 8), (0, 16), (1, 36), (0, 72)]], .leaf [(0, 1), (0, 4), (0, 8), (0, 16), (1, 24), (0, 48)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8), (0, 12)]]]]], .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 2), (1, 18), (1, 24), (1, 36), (1, 72)], .split 7 [.leaf [(0, 2), (0, 14), (0, 18), (1, 24), (0, 28), (1, 42)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14), (0, 18), (1, 21), (1, 24)], .leaf [(0, 2), (0, 9), (0, 18), (1, 24), (1, 28), (1, 42)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 9), (0, 18), (2, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 9), (0, 14), (0, 21)], .leaf [(0, 2), (0, 7), (2, 7), (0, 9), (0, 14), (1, 63)], .leaf [(0, 1), (0, 2), (0, 7), (0, 9), (0, 18), (0, 21)]], .leaf [(0, 1), (0, 2), (0, 9), (2, 9), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 9)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 18)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (1, 36), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9), (0, 12)], .leaf [(0, 1), (0, 2), (0, 12), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 21), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 14)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (2, 21)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 1), (0, 6), (0, 7), (0, 12), (0, 42)]]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 12), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (2, 21)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 1), (0, 6), (0, 7), (0, 12), (0, 42)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 21), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 14)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9), (0, 12)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 9), (0, 16), (1, 24), (0, 36)], .leaf [(0, 2), (1, 18), (1, 24), (1, 36), (1, 72)], .leaf [(0, 2), (0, 9), (0, 18), (1, 24), (0, 48)]], .leaf [(0, 1), (0, 2), (0, 3), (0, 6), (0, 16), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 6), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 9)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (0, 18)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 24)], .split 3 [.leaf [(0, 2), (0, 8), (1, 18), (0, 24), (1, 36), (0, 48)], .leaf [(0, 2), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 24), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 2), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 2), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (0, 16)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7), (0, 8), (0, 14)], .leaf [(0, 2), (0, 8), (0, 9), (2, 9), (0, 16), (1, 42)]], .leaf [(0, 2), (0, 8), (0, 16), (1, 18), (1, 36), (0, 72)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6), (1, 24), (0, 48)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 4), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 18), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 2), (0, 4), (0, 12), (1, 18), (0, 24), (1, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (0, 12)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 4), (0, 16), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 4), (0, 16), (1, 24), (0, 48), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 18)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9), (0, 16)], .leaf [(0, 2), (0, 4), (0, 12), (0, 16), (1, 18), (0, 24)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (0, 12)]]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (2, 9), (1, 24)], .leaf [(0, 2), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9), (0, 16)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 18)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (1, 36), (0, 72)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (1, 24)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 6)]]]]]]
private def treeA2Large_3_1 : WTree := .split 2 [.split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (1, 18), (1, 24), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (2, 1), (0, 7), (0, 9), (0, 18), (1, 24)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14), (0, 18), (0, 28)], .leaf [(0, 1), (0, 9), (0, 18), (1, 24), (1, 28), (1, 42)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 9), (0, 18)], .leaf [(0, 1), (2, 1), (0, 7), (0, 9), (0, 14), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 9), (0, 18), (0, 21), (0, 42)]], .leaf [(0, 1), (2, 1), (0, 9), (2, 9), (1, 24), (0, 36), (1, 48)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24), (0, 36)], .split 7 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 21), (0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 14), (1, 21), (0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 7), (0, 14), (0, 42)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7), (0, 21)], .leaf [(2, 1), (0, 3), (0, 6), (2, 7), (0, 21)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 7)]]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (0, 3), (0, 12), (1, 21), (0, 28), (0, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12), (0, 14)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7)]]]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7)], .leaf [(0, 1), (0, 3), (0, 12), (1, 21), (0, 28), (0, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (2, 7), (0, 21), (2, 21)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 7), (0, 12), (0, 14)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12), (0, 18)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 9), (2, 9), (0, 16), (1, 24), (0, 36)], .leaf [(0, 1), (1, 18), (1, 24), (1, 36), (1, 72)], .leaf [(0, 1), (2, 1), (0, 9), (0, 16), (0, 18), (0, 48)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 16), (0, 24), (0, 48)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 6), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 48)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (0, 12)], .split 3 [.leaf [(0, 1), (0, 8), (1, 18), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (0, 24), (0, 48)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 16), (1, 36)], .split 7 [.leaf [(0, 1), (0, 7), (0, 9), (0, 16), (0, 21)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 14)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 9), (2, 9), (0, 16)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9), (0, 16), (0, 28)], .leaf [(0, 1), (2, 1), (0, 7), (0, 8), (2, 9), (0, 14)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9), (0, 16), (1, 28)]], .leaf [(0, 1), (0, 8), (0, 16), (1, 18), (1, 36), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36), (1, 72)], .leaf [(0, 1), (0, 6), (0, 16), (1, 24), (0, 48), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8), (0, 12)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 3), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)]], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24), (1, 48)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (1, 36), (0, 72)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 12)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (1, 24), (1, 36), (0, 48), (1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 24)]], .leaf [(0, 1), (0, 4), (0, 12), (0, 16), (0, 24), (0, 48)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 8), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36), (1, 48)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 8)], .split 3 [.leaf [(0, 3), (2, 3), (0, 8), (0, 24), (1, 36), (0, 48)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 16), (1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 3), (2, 3), (0, 8), (0, 16), (1, 36), (0, 72)]], .leaf [(0, 1), (0, 4), (0, 8), (0, 16), (1, 24), (0, 48)], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6), (0, 8)]]]]], .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 2), (1, 18), (1, 24), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (2, 1), (0, 2), (0, 9), (0, 14), (0, 28), (1, 42)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (2, 7)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (0, 18), (1, 21), (1, 24)], .leaf [(0, 1), (2, 1), (0, 2), (2, 7), (0, 9), (0, 18), (2, 21)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 9), (0, 14)], .leaf [(2, 1), (0, 2), (2, 7), (0, 9), (0, 14)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (2, 9), (1, 24), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 6), (2, 9)], .leaf [(0, 1), (0, 2), (0, 12), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 21), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 14)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 7)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (2, 21)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (2, 7)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)]]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 12), (1, 36), (1, 72)], .split 7 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (2, 21)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (2, 7)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 7), (2, 7), (0, 12)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 21), (0, 36)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 14)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 7)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (2, 9)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 9), (2, 9), (1, 24), (0, 36)], .leaf [(2, 1), (0, 2), (0, 16), (1, 18), (1, 24), (1, 36), (0, 48)], .leaf [(2, 1), (0, 2), (0, 9), (0, 16), (0, 18), (1, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)]]], .split 2 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 24)], .split 3 [.leaf [(2, 1), (0, 2), (0, 8), (0, 24), (1, 36), (0, 48)], .leaf [(0, 2), (0, 8), (0, 9), (0, 18), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (2, 9), (0, 24)]]], .split 3 [.split 3 [.leaf [(0, 2), (0, 8), (0, 9), (0, 16), (1, 36)], .leaf [(2, 1), (0, 2), (0, 8), (0, 9), (2, 9), (0, 16)], .leaf [(2, 1), (0, 2), (0, 8), (0, 16), (1, 36), (0, 72)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12), (0, 16)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 4), (1, 24), (1, 36), (1, 48), (1, 72)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 18), (1, 24), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 12), (0, 24), (1, 48)], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 18), (1, 24), (0, 36)], .leaf [(0, 1), (0, 4), (0, 16), (1, 24), (0, 48), (1, 72)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 12), (0, 16), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (2, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (1, 18), (0, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (0, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8), (0, 16)]]]]]
private def treesA1Small : List (Nat × Nat × WTree) := [
  (9, 0, .leaf [(0, 1)]),
  (9, 1, .leaf [(0, 1)]),
  (10, 0, .leaf [(0, 1)]),
  (10, 1, .leaf [(0, 1)]),
  (11, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 12)], .leaf [(1, 24)], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 18)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 9)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 18), (0, 24)], .leaf [(2, 9)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(2, 9)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (1, 18), (0, 36)]], .leaf [(0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (11, 1, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 12)], .leaf [(1, 24)], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 18)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 8), (0, 18)], .leaf [(0, 1), (2, 1), (0, 4), (0, 8), (0, 36)]], .leaf [(0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (12, 0, .leaf [(0, 1)]),
  (12, 1, .leaf [(0, 1)]),
  (13, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 18)], .leaf [(0, 1), (0, 9), (2, 9), (1, 24), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(1, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.leaf [(1, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 24)], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 6)], .leaf [(0, 3)]], .leaf [(0, 8)]], .leaf [(0, 4)]]]),
  (13, 1, .leaf [(2, 1)]),
  (14, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 3)]], .leaf [(0, 8)]], .leaf [(0, 4)]], .leaf [(0, 2)]]),
  (14, 1, .leaf [(2, 1)]),
  (15, 0, .leaf [(0, 1)]),
  (15, 1, .leaf [(0, 1)]),
  (16, 0, .leaf [(0, 1)]),
  (16, 1, .leaf [(0, 1)]),
  (17, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 18)], .leaf [(0, 1), (0, 9), (2, 9), (1, 24), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(1, 18)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 12)]]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .split 3 [.leaf [(1, 18)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 24)], .leaf [(0, 9)]]], .split 3 [.leaf [(1, 24)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (17, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 18)], .leaf [(0, 1), (2, 1), (0, 9), (2, 9), (1, 24)], .leaf [(0, 9)]], .leaf [(0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(1, 18)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 12)]]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.leaf [(1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (18, 0, .leaf [(0, 1)]),
  (18, 1, .leaf [(0, 1)]),
  (19, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 9)]], .leaf [(0, 12)]]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .leaf [(0, 2)]]),
  (19, 1, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24), (1, 36)], .leaf [(0, 9)]], .leaf [(0, 12)]]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .leaf [(0, 2)]]),
  (20, 0, .leaf [(0, 1)]),
  (20, 1, .leaf [(0, 1)]),
  (21, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .split 3 [.split 5 [.leaf [(0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 15)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 20)], .leaf [(0, 5)], .leaf [(0, 10)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 6)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 6)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 8), (0, 24), (0, 72)], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 24)]], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (21, 1, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 6)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 6)], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .leaf [(0, 1), (2, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (22, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(1, 36)], .leaf [(0, 18)]]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9)]], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 6)], .leaf [(0, 3)]], .leaf [(0, 8)]], .leaf [(0, 4)]]]),
  (22, 1, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 18)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9)]], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 6)], .leaf [(0, 3)]], .leaf [(0, 8)]], .leaf [(0, 4)]]]),
  (23, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 3)]], .leaf [(0, 8)]], .leaf [(0, 4)]], .leaf [(0, 2)]]),
  (23, 1, .leaf [(2, 1)]),
  (24, 0, .leaf [(0, 1)]),
  (24, 1, .leaf [(0, 1)]),
  (25, 0, .leaf [(0, 1)]),
  (25, 1, .leaf [(0, 1)]),
  (26, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .split 5 [.leaf [(1, 40)], .leaf [(1, 30)], .leaf [(0, 1), (0, 5), (0, 9), (0, 15), (2, 15)], .leaf [(0, 5)], .leaf [(0, 5)]]], .split 3 [.leaf [(1, 36)], .leaf [(0, 18)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .leaf [(0, 2)]]),
  (26, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18), (0, 72)]], .split 3 [.leaf [(1, 36)], .leaf [(0, 18)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 36)]], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .leaf [(0, 2)]]),
  (27, 0, .leaf [(0, 1)]),
  (27, 1, .leaf [(0, 1)]),
  (28, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 3)], .leaf [(0, 6)]], .leaf [(0, 8)]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 30)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 15)], .leaf [(0, 1), (0, 2), (0, 10), (0, 15), (2, 15)], .leaf [(0, 5)], .leaf [(0, 5)]], .leaf [(0, 1), (0, 2), (2, 9), (0, 36), (1, 72)], .leaf [(0, 9)]], .split 3 [.split 5 [.leaf [(0, 5)], .leaf [(0, 45)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 12)], .leaf [(0, 1), (0, 2), (0, 6), (0, 10), (0, 12)], .leaf [(0, 5)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 72)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 8), (0, 24), (0, 72)], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 24)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 2), (0, 4), (0, 18), (0, 36)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 3)], .split 3 [.leaf [(1, 72)], .leaf [(1, 36)], .leaf [(0, 9)]]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 4), (0, 36), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)], .leaf [(1, 36)], .leaf [(0, 1), (0, 2), (0, 4), (0, 18), (0, 24)]], .leaf [(0, 3)]]]]]),
  (28, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 3)], .leaf [(0, 6)]], .leaf [(0, 8)]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 30)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)], .leaf [(0, 1), (2, 1), (0, 2), (0, 15), (2, 15)], .leaf [(0, 5)], .leaf [(0, 5)]], .leaf [(0, 1), (2, 1), (0, 2), (2, 9), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 24), (0, 72)], .leaf [(0, 1), (2, 1), (0, 2), (2, 9), (0, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 18)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 24)]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 24)], .leaf [(0, 3)]]]]]),
  (29, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 30)], .leaf [(0, 1), (0, 5), (0, 15), (2, 15), (1, 36)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 30)], .leaf [(0, 5)], .leaf [(0, 5)]], .leaf [(0, 1), (0, 9), (2, 9), (0, 36), (1, 72)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 3)], .split 3 [.leaf [(1, 72)], .leaf [(1, 36)], .leaf [(0, 9)]]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 1), (0, 4), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (29, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 30)], .leaf [(0, 1), (2, 1), (0, 5), (0, 15), (2, 15)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 30)], .leaf [(0, 5)], .leaf [(0, 5)]], .leaf [(0, 1), (2, 1), (0, 9), (2, 9), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24), (1, 36)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 8), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (30, 0, .leaf [(0, 1)]),
  (30, 1, .leaf [(0, 1)]),
  (31, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 9), (2, 9), (0, 36), (1, 72)], .split 5 [.leaf [(1, 40)], .leaf [(1, 40)], .leaf [(1, 45)], .leaf [(0, 15)], .leaf [(0, 5)]]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 72)], .leaf [(1, 36)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (0, 24), (1, 72)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (2, 9), (1, 72)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (31, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 9), (2, 9), (0, 36)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (2, 1), (0, 8), (0, 9), (0, 18)], .leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 4), (0, 8), (2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 8), (0, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 8), (0, 36)]], .leaf [(0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (32, 0, .leaf [(0, 1)]),
  (32, 1, .leaf [(0, 1)]),
  (33, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 36)]], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 24), (0, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 45)], .leaf [(0, 5)], .leaf [(0, 1), (0, 3), (0, 6), (0, 15), (2, 15)], .leaf [(0, 15)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 24)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .split 3 [.split 5 [.leaf [(0, 5)], .leaf [(1, 45)], .leaf [(0, 15)], .leaf [(1, 45)], .leaf [(0, 1), (0, 4), (0, 5), (0, 10), (0, 40)]], .leaf [(0, 72)], .leaf [(0, 9)]]], .split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 5)], .leaf [(0, 45)], .leaf [(0, 15)], .leaf [(0, 1), (0, 4), (0, 5), (2, 5), (0, 8)]], .leaf [(0, 9)], .leaf [(0, 1), (0, 4), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 24)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 6)], .leaf [(0, 24)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .split 3 [.leaf [(0, 1), (0, 2), (0, 8), (0, 9), (0, 18)], .leaf [(1, 36)], .leaf [(0, 9)]], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (33, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 18)], .leaf [(0, 9)]], .leaf [(0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)], .split 3 [.split 5 [.leaf [(0, 5)], .leaf [(1, 45)], .leaf [(0, 15)], .leaf [(1, 45)], .leaf [(0, 1), (2, 1), (0, 4), (0, 5), (0, 40)]], .leaf [(0, 72)], .leaf [(0, 9)]]], .split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 5)], .leaf [(0, 45)], .leaf [(0, 15)], .leaf [(0, 1), (2, 1), (0, 4), (0, 5), (2, 5)]], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 36), (0, 72)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (0, 18)]], .leaf [(0, 6)], .leaf [(0, 24)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .leaf [(0, 1), (2, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (34, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .split 5 [.leaf [(1, 45)], .leaf [(1, 40)], .leaf [(0, 5)], .leaf [(1, 60)], .leaf [(0, 10)]]], .leaf [(0, 3)], .leaf [(0, 24)]], .split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 10)], .leaf [(0, 1), (0, 3), (0, 5), (2, 5), (0, 6)], .leaf [(0, 40)], .leaf [(0, 5)]], .leaf [(1, 72)], .leaf [(0, 18)]], .split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 72)], .leaf [(1, 36)], .leaf [(0, 9)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 2), (0, 9), (2, 9), (0, 36)], .leaf [(0, 1), (0, 2), (0, 9), (0, 18), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 72)], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(1, 72)], .leaf [(1, 36)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 45)], .leaf [(0, 5)], .leaf [(0, 1), (0, 2), (0, 4), (0, 5), (2, 5)], .leaf [(0, 15)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 18), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (0, 2), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (2, 9)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 9)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 36)]], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 18)]], .leaf [(0, 3)]]]]]),
  (34, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 3)], .leaf [(0, 24)]], .split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 10)], .leaf [(0, 1), (2, 1), (0, 3), (0, 5), (2, 5)], .leaf [(0, 40)], .leaf [(0, 5)]], .leaf [(1, 72)], .leaf [(0, 18)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 8), (0, 9), (0, 18)], .leaf [(1, 36)], .leaf [(0, 9)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (0, 18)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 8)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 45)], .leaf [(0, 5)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 5)], .leaf [(0, 15)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 18)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 12)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 8)]]]]),
  (35, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 9), (2, 9), (0, 36), (1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (2, 5), (0, 10), (0, 18)], .leaf [(1, 40)], .leaf [(0, 1), (0, 5), (0, 9), (0, 15), (2, 15)], .leaf [(1, 60)], .leaf [(0, 5)]]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (1, 72)], .leaf [(0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(1, 72)], .leaf [(1, 36)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 45)], .leaf [(0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 15)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (0, 24), (1, 72)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (2, 9), (1, 72)], .leaf [(0, 1), (0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (0, 36), (0, 72)]], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 9)]], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (35, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 9), (2, 9), (0, 36)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(1, 72)], .leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 45)], .leaf [(0, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 5)], .leaf [(0, 15)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 4), (0, 8), (2, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 8), (0, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 8), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (36, 0, .leaf [(0, 1)]),
  (36, 1, .leaf [(0, 1)]),
  (37, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 45)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 30)], .leaf [(0, 1), (0, 5), (0, 10), (0, 20), (0, 45)], .leaf [(0, 5)]], .split 5 [.leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(1, 45)], .leaf [(0, 5)], .leaf [(1, 40)], .leaf [(0, 1), (0, 5), (0, 9), (2, 9), (2, 15)]], .leaf [(0, 9)]], .leaf [(2, 3)], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 24), (0, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(0, 1), (0, 3), (0, 6), (0, 10), (0, 20)], .leaf [(0, 5)], .leaf [(0, 1), (0, 3), (0, 6), (0, 15), (2, 15)], .leaf [(0, 1), (0, 3), (0, 5), (0, 6), (0, 15)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 36)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9), (2, 9)]], .split 3 [.leaf [(0, 9)], .split 5 [.leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 20)], .leaf [(0, 5)], .leaf [(1, 45)], .leaf [(0, 45)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 30)]], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 36)]], .leaf [(2, 3)]]], .split 2 [.split 3 [.leaf [(2, 3)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (0, 24), (1, 72)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 72)], .leaf [(0, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (2, 9), (1, 72)], .leaf [(0, 9)], .split 5 [.leaf [(0, 1), (0, 4), (0, 5), (2, 5), (0, 8)], .leaf [(0, 1), (0, 4), (0, 5), (0, 8), (0, 36)], .leaf [(0, 5)], .leaf [(1, 45)], .leaf [(0, 45)]]], .leaf [(2, 3)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 8)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 5)], .leaf [(0, 1), (0, 2), (0, 10), (0, 15), (2, 15)], .leaf [(0, 20)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)]], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 6)], .leaf [(2, 3)]], .split 3 [.leaf [(2, 3)], .leaf [(0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (37, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 45)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 15)], .leaf [(0, 1), (2, 1), (0, 5), (0, 10), (0, 20)], .leaf [(0, 5)]], .leaf [(0, 1), (2, 1), (0, 9), (2, 9), (0, 36)], .leaf [(0, 9)]], .leaf [(2, 3)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 18)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 9)]], .split 3 [.leaf [(0, 9)], .split 5 [.leaf [(0, 1), (2, 1), (0, 5), (0, 8), (0, 10)], .leaf [(0, 5)], .leaf [(1, 45)], .leaf [(0, 45)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 15)]], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(2, 3)]]], .split 2 [.split 3 [.leaf [(2, 3)], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 4), (0, 8), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 8), (0, 36)]], .leaf [(2, 3)], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 5)], .leaf [(0, 1), (2, 1), (0, 2), (0, 10), (0, 15)], .leaf [(0, 20)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)]], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 6)], .leaf [(2, 3)]], .split 3 [.leaf [(2, 3)], .leaf [(0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (38, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(0, 5)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 30)], .leaf [(0, 20)], .leaf [(0, 1), (0, 5), (2, 5), (0, 10), (0, 60)]], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 3)], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 18)], .leaf [(0, 9)]], .leaf [(0, 24)], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(1, 60)], .leaf [(0, 15)], .leaf [(0, 5)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)]], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 9), (0, 18), (0, 72)]], .split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 2), (0, 8), (0, 9), (0, 18)], .leaf [(0, 72)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(0, 1), (0, 2), (0, 4), (0, 10), (0, 20)], .leaf [(0, 5)], .leaf [(0, 1), (0, 2), (0, 4), (0, 5), (2, 5)], .leaf [(0, 1), (0, 2), (0, 4), (0, 15), (0, 20)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 18), (1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]]]),
  (38, 1, .leaf [(2, 1)]),
  (39, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(1, 60)], .leaf [(2, 5)], .leaf [(0, 5)], .leaf [(0, 1), (0, 5), (2, 5), (0, 10), (0, 30)]], .leaf [(0, 9)], .split 5 [.leaf [(1, 45)], .leaf [(1, 40)], .leaf [(1, 60)], .leaf [(2, 5)], .leaf [(0, 5)]]], .split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.split 5 [.leaf [(1, 60)], .leaf [(2, 5)], .leaf [(0, 5)], .leaf [(1, 45)], .leaf [(0, 1), (0, 8), (0, 9), (0, 18), (0, 40)]], .leaf [(0, 72)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(2, 5)], .leaf [(0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (2, 3), (0, 15), (0, 20)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .leaf [(0, 2)]]),
  (39, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 40)], .leaf [(1, 60)], .leaf [(2, 5)], .leaf [(0, 5)], .leaf [(0, 1), (2, 1), (2, 5), (0, 10), (0, 30)]], .leaf [(0, 9)], .split 5 [.leaf [(1, 45)], .leaf [(1, 40)], .leaf [(1, 60)], .leaf [(2, 5)], .leaf [(0, 5)]]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.split 5 [.leaf [(1, 60)], .leaf [(2, 5)], .leaf [(0, 5)], .leaf [(1, 45)], .leaf [(0, 1), (2, 1), (0, 8), (0, 18), (0, 40)]], .leaf [(0, 72)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 18)]], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .leaf [(0, 2)]]),
  (40, 0, .leaf [(0, 1)]),
  (40, 1, .leaf [(0, 1)]),
  (41, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(0, 1), (0, 5), (0, 15), (2, 15), (0, 40)], .leaf [(0, 5)], .leaf [(0, 1), (0, 5), (0, 10), (0, 20), (2, 45)], .leaf [(0, 1), (0, 5), (2, 5), (0, 10), (0, 30)]], .leaf [(0, 1), (0, 9), (2, 9), (0, 36), (1, 72)], .split 5 [.leaf [(1, 45)], .leaf [(0, 1), (0, 9), (0, 18), (0, 45), (2, 45)], .leaf [(0, 1), (0, 5), (0, 9), (0, 15), (2, 15)], .leaf [(0, 5)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (0, 18)]]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (2, 3), (0, 5), (0, 10)], .leaf [(0, 1), (0, 3), (2, 3), (0, 15), (0, 20)]], .leaf [(1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 6)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (0, 24), (1, 72)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 24)], .leaf [(0, 1), (0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (0, 4), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 24)], .leaf [(0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 9)]], .leaf [(0, 12)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .leaf [(0, 24)], .leaf [(0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(1, 60)], .leaf [(0, 10)], .leaf [(0, 5)], .leaf [(0, 1), (0, 2), (0, 4), (0, 15), (0, 20)]], .leaf [(0, 18)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4)], .leaf [(0, 12)]], .leaf [(0, 8)]]]]),
  (41, 1, .leaf [(2, 1)]),
  (42, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 9)]], .leaf [(0, 12)], .split 3 [.leaf [(0, 1), (0, 3), (0, 6), (2, 9), (0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 24), (0, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.split 5 [.leaf [(0, 1), (0, 3), (0, 5), (2, 5), (1, 72)], .leaf [(0, 10)], .leaf [(0, 5)], .leaf [(1, 90)], .leaf [(0, 20)]], .leaf [(1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (2, 9), (0, 18)]], .leaf [(0, 24)], .leaf [(0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(1, 60)], .leaf [(0, 10)], .leaf [(0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 15), (0, 20)]], .leaf [(0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 72)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6), (0, 12)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(0, 5)], .leaf [(0, 1), (0, 2), (0, 10), (0, 15), (2, 15)], .leaf [(0, 1), (0, 2), (0, 5), (0, 20), (0, 45)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)]], .leaf [(1, 72)], .split 5 [.leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)], .leaf [(0, 1), (0, 2), (0, 9), (0, 18), (0, 45)], .leaf [(0, 5)], .leaf [(0, 1), (0, 2), (0, 9), (0, 10), (0, 15)], .leaf [(0, 45)]]], .leaf [(0, 6)], .leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3), (0, 6)], .split 3 [.leaf [(0, 1), (0, 2), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 2), (0, 8), (0, 24), (0, 72)], .leaf [(0, 1), (0, 2), (0, 8), (2, 9), (0, 24)]], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (42, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 9)]], .leaf [(0, 12)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6), (1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (2, 9)]], .leaf [(0, 24)], .leaf [(0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(1, 60)], .leaf [(0, 10)], .leaf [(0, 5)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 15)]], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4), (0, 6)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(0, 5)], .leaf [(0, 1), (2, 1), (0, 2), (0, 10), (0, 15)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (0, 20)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)]], .leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (0, 18)]], .leaf [(0, 6)], .leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 3), (2, 3)], .leaf [(0, 1), (2, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (43, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(0, 5)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 30)], .leaf [(0, 1), (0, 5), (0, 10), (0, 20), (0, 45)], .leaf [(0, 1), (0, 5), (2, 5), (0, 10), (0, 30)]], .leaf [(1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (2, 5), (0, 10), (0, 18)], .leaf [(0, 1), (0, 9), (0, 18), (0, 45), (2, 45)], .leaf [(0, 5)], .leaf [(0, 1), (0, 5), (2, 5), (0, 9), (0, 15)], .leaf [(0, 45)]]], .leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (0, 3), (0, 6), (0, 24), (0, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18), (0, 24)]]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 18), (1, 72)], .split 5 [.leaf [(0, 1), (0, 5), (0, 8), (0, 10), (0, 20)], .leaf [(0, 1), (0, 5), (2, 5), (0, 8), (0, 10)], .leaf [(1, 45)], .leaf [(0, 5)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 24)]], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(1, 60)], .leaf [(0, 10)], .leaf [(0, 5)], .leaf [(0, 1), (0, 2), (0, 5), (2, 5), (0, 10)]], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 9), (0, 18), (0, 72)]], .split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9)], .leaf [(0, 36)]], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (0, 2), (0, 4), (2, 5), (1, 60)], .leaf [(0, 10)], .leaf [(0, 5)], .leaf [(1, 90)], .leaf [(0, 20)]], .leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]]]),
  (43, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(0, 5)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 15)], .leaf [(0, 1), (2, 1), (0, 5), (0, 10), (0, 20)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 30)]], .leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24), (0, 72)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(1, 60)], .leaf [(0, 10)], .leaf [(0, 5)], .leaf [(0, 1), (2, 1), (0, 2), (0, 5), (2, 5)]], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9), (0, 18)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 4), (1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]]]),
  (44, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(1, 60)], .leaf [(0, 5)], .leaf [(0, 5)], .leaf [(0, 1), (0, 5), (2, 5), (0, 10), (0, 30)]], .leaf [(0, 9)], .split 5 [.leaf [(0, 1), (0, 5), (2, 5), (0, 10), (0, 18)], .leaf [(1, 60)], .leaf [(1, 60)], .leaf [(0, 5)], .leaf [(0, 5)]]], .split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 36)]], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (0, 3), (2, 3), (1, 60), (1, 72)], .leaf [(0, 5)], .leaf [(0, 5)], .leaf [(1, 90)], .leaf [(0, 20)]], .leaf [(1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .leaf [(0, 2)]]),
  (44, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(1, 45)], .leaf [(1, 60)], .leaf [(0, 5)], .leaf [(0, 5)], .leaf [(0, 1), (2, 1), (0, 5), (2, 5), (0, 10)]], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .leaf [(0, 2)]]),
  (45, 0, .leaf [(0, 1)]),
  (45, 1, .leaf [(0, 1)]),
  (46, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (1, 60), (1, 72), (1, 90), (1, 120)], .leaf [(0, 5)], .leaf [(0, 5)], .leaf [(1, 90)], .leaf [(0, 10)]], .leaf [(1, 72)], .split 5 [.leaf [(0, 10)], .leaf [(0, 1), (0, 9), (0, 18), (0, 45), (2, 45)], .leaf [(0, 5)], .leaf [(0, 5)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (0, 18)]]], .leaf [(0, 3)], .leaf [(0, 6)]], .leaf [(0, 8)]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 6), (0, 12), (1, 72)], .leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (0, 2), (0, 6), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 8), (0, 24), (0, 72)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (0, 2), (0, 4), (2, 5), (1, 60)], .leaf [(0, 40)], .leaf [(0, 5)], .leaf [(0, 5)], .leaf [(0, 1), (0, 2), (0, 4), (0, 15), (0, 20)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 18), (0, 36)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (0, 2), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (0, 8), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 24)], .leaf [(0, 3)]]]]]),
  (46, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (1, 60), (1, 72), (1, 90), (1, 120)], .leaf [(0, 5)], .leaf [(0, 5)], .leaf [(1, 90)], .leaf [(0, 10)]], .leaf [(1, 72)], .split 5 [.leaf [(0, 10)], .leaf [(0, 1), (2, 1), (0, 18), (0, 45), (2, 45)], .leaf [(0, 5)], .leaf [(0, 5)], .leaf [(0, 1), (0, 5), (0, 9), (0, 10), (0, 18)]]], .leaf [(0, 3)], .leaf [(0, 6)]], .leaf [(0, 8)]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 12), (1, 72)], .leaf [(0, 1), (0, 2), (0, 6), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 1), (2, 1), (0, 2), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (2, 1), (0, 2), (2, 5), (1, 60)], .leaf [(0, 40)], .leaf [(0, 5)], .leaf [(0, 5)], .leaf [(0, 1), (0, 2), (0, 4), (0, 15), (0, 20)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 18), (0, 36)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (0, 2), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (0, 8), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 4), (0, 8), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 3)]]]]]),
  (47, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .split 5 [.leaf [(0, 5)], .leaf [(0, 5)], .leaf [(0, 1), (0, 8), (0, 24), (0, 40), (1, 60)], .leaf [(1, 60)], .leaf [(0, 1), (0, 5), (2, 5), (0, 15), (0, 24)]], .leaf [(0, 1), (0, 8), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 5 [.leaf [(0, 1), (0, 3), (2, 3), (1, 60), (1, 72)], .leaf [(0, 40)], .leaf [(0, 5)], .leaf [(0, 5)], .leaf [(0, 1), (0, 3), (2, 3), (0, 15), (0, 30)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 3)], .split 3 [.split 5 [.leaf [(0, 5)], .leaf [(0, 1), (0, 4), (0, 12), (0, 20), (0, 24)], .leaf [(0, 1), (0, 4), (0, 12), (0, 15), (2, 15)], .leaf [(0, 40)], .leaf [(0, 5)]], .leaf [(0, 1), (0, 4), (0, 9), (2, 9), (0, 24)], .leaf [(0, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (2, 9), (1, 72)], .leaf [(0, 9)], .leaf [(0, 1), (0, 4), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8), (0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (47, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24), (0, 72)], .leaf [(0, 1), (2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 4), (0, 8), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 8), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3), (0, 8)], .leaf [(0, 3)]]]], .leaf [(0, 2)]])
]
private def treesA2Small : List (Nat × Nat × WTree) := [
  (9, 0, .leaf [(0, 1)]),
  (9, 1, .leaf [(0, 1)]),
  (10, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 12)], .leaf [(0, 3)], .leaf [(0, 6)]], .leaf [(0, 8)]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.leaf [(1, 12)], .split 3 [.leaf [(0, 2), (0, 6), (0, 12), (1, 36)], .leaf [(0, 9)], .leaf [(0, 2), (0, 6), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .leaf [(1, 12)], .leaf [(0, 2), (0, 6), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 14)], .leaf [(1, 56)], .leaf [(3, 21)], .leaf [(0, 7)], .leaf [(0, 7)], .leaf [(0, 7)], .leaf [(1, 14)]], .split 7 [.leaf [(0, 7)], .leaf [(1, 14)], .leaf [(1, 14)], .leaf [(1, 56)], .leaf [(3, 21)], .leaf [(0, 7)], .leaf [(0, 7)]], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 2), (0, 4), (0, 12), (0, 24)]], .split 3 [.leaf [(1, 24)], .split 3 [.leaf [(0, 9)], .leaf [(0, 2), (0, 4), (0, 8), (1, 36)], .leaf [(0, 2), (0, 4), (0, 8), (0, 18)]], .leaf [(0, 3)]]]]]),
  (10, 1, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 12)], .leaf [(0, 3)], .leaf [(0, 6)]], .leaf [(0, 8)]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.leaf [(1, 12)], .split 3 [.leaf [(2, 1), (0, 2), (0, 6), (1, 36)], .leaf [(0, 9)], .leaf [(2, 1), (0, 2), (0, 6), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .leaf [(1, 12)], .leaf [(2, 1), (0, 2), (0, 6), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(2, 1), (0, 2), (0, 4), (1, 36)], .split 7 [.leaf [(0, 7)], .leaf [(1, 14)], .leaf [(1, 14)], .leaf [(1, 56)], .leaf [(3, 21)], .leaf [(0, 7)], .leaf [(0, 7)]], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(2, 1), (0, 2), (0, 4), (0, 12)]], .leaf [(2, 1), (0, 2), (0, 4), (0, 8)]]]]),
  (11, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 12)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .leaf [(1, 12)], .leaf [(0, 1), (0, 3), (2, 3), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 14)], .leaf [(1, 56)], .leaf [(2, 7)], .leaf [(0, 7)], .leaf [(0, 7)], .leaf [(0, 7)], .leaf [(1, 14)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.leaf [(1, 24)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (11, 1, .leaf [(2, 1)]),
  (12, 0, .leaf [(0, 1)]),
  (12, 1, .leaf [(0, 1)]),
  (13, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 14)], .leaf [(1, 56)], .leaf [(2, 7)], .leaf [(1, 21)], .leaf [(0, 7)], .leaf [(0, 7)], .leaf [(0, 7)]], .leaf [(0, 1), (0, 9), (2, 9), (1, 24)], .leaf [(0, 9)]], .leaf [(2, 3)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .split 7 [.leaf [(0, 7)], .leaf [(0, 7)], .leaf [(0, 7)], .leaf [(1, 14)], .leaf [(0, 1), (0, 8), (0, 21), (0, 28)], .leaf [(2, 7)], .leaf [(1, 21)]], .leaf [(0, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(2, 3)]]], .split 2 [.split 3 [.leaf [(2, 3)], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 12), (0, 24), (1, 72)], .leaf [(0, 1), (0, 9), (2, 9), (0, 24)], .leaf [(0, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 8), (2, 9), (1, 36)], .leaf [(0, 9)], .split 7 [.leaf [(0, 7)], .leaf [(1, 14)], .leaf [(0, 1), (0, 8), (0, 21), (0, 36)], .leaf [(2, 7)], .leaf [(1, 21)], .leaf [(0, 7)], .leaf [(0, 7)]]], .leaf [(2, 3)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (13, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 14)], .leaf [(1, 56)], .leaf [(2, 7)], .leaf [(1, 21)], .leaf [(0, 7)], .leaf [(0, 7)], .leaf [(0, 7)]], .leaf [(0, 1), (0, 9), (2, 9), (1, 24)], .leaf [(0, 9)]], .leaf [(2, 3)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .split 7 [.leaf [(0, 7)], .leaf [(0, 7)], .leaf [(0, 7)], .leaf [(1, 14)], .leaf [(0, 1), (0, 8), (0, 21), (0, 28)], .leaf [(2, 7)], .leaf [(1, 21)]], .leaf [(0, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(2, 3)]]], .split 2 [.split 3 [.leaf [(2, 3)], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 12), (0, 24), (1, 72)], .leaf [(0, 1), (0, 9), (2, 9), (0, 24)], .leaf [(0, 9)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 8), (2, 9), (1, 36)], .leaf [(0, 9)], .split 7 [.leaf [(0, 7)], .leaf [(1, 14)], .leaf [(0, 1), (0, 8), (0, 21), (0, 36)], .leaf [(2, 7)], .leaf [(1, 21)], .leaf [(0, 7)], .leaf [(0, 7)]]], .leaf [(2, 3)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (14, 0, .leaf [(0, 1)]),
  (14, 1, .leaf [(0, 1)]),
  (15, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(1, 24)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .leaf [(0, 24)], .leaf [(0, 3), (2, 3), (0, 8), (0, 12)]]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .leaf [(0, 2)]]),
  (15, 1, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(1, 24)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .leaf [(0, 24)], .leaf [(2, 1), (0, 3), (2, 3), (0, 8)]]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .leaf [(0, 2)]]),
  (16, 0, .leaf [(0, 1)]),
  (16, 1, .leaf [(0, 1)]),
  (17, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .split 3 [.leaf [(0, 1), (0, 3), (2, 9), (1, 36)], .leaf [(0, 36)], .split 7 [.leaf [(0, 1), (0, 3), (0, 21), (2, 21)], .leaf [(1, 21)], .leaf [(0, 7)], .leaf [(0, 1), (0, 3), (0, 7), (2, 7)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 63)]]], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 21)], .leaf [(0, 7)], .leaf [(0, 1), (0, 3), (0, 7), (2, 7)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 63)], .leaf [(0, 1), (0, 3), (0, 21), (2, 21)]], .leaf [(0, 1), (0, 3), (2, 9), (0, 36)], .leaf [(0, 1), (0, 3), (0, 9), (0, 18)]], .leaf [(0, 3)], .split 3 [.leaf [(1, 18)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 12), (0, 18)]]], .split 3 [.leaf [(1, 24)], .leaf [(0, 1), (0, 3), (0, 8), (0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (17, 1, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 9)], .leaf [(0, 36)], .leaf [(0, 1), (2, 1), (0, 3), (0, 36)]], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (2, 9)], .leaf [(0, 1), (2, 1), (0, 3), (0, 18)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12)]], .leaf [(0, 1), (2, 1), (0, 4), (0, 8)]]], .leaf [(0, 2)]]),
  (18, 0, .leaf [(0, 1)]),
  (18, 1, .leaf [(0, 1)]),
  (19, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 21)], .leaf [(0, 7)], .leaf [(0, 1), (0, 7), (2, 7), (0, 21)], .leaf [(0, 1), (2, 7), (0, 28), (1, 36)], .leaf [(0, 14)], .leaf [(0, 63)], .leaf [(0, 7)]], .leaf [(0, 1), (2, 9), (0, 36), (1, 72)], .leaf [(0, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 3)], .split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 6), (1, 36), (0, 72)], .leaf [(0, 1), (0, 6), (0, 18), (0, 36)]]], .split 3 [.leaf [(1, 24)], .split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 8), (0, 24), (1, 36)], .leaf [(0, 1), (0, 8), (2, 9), (0, 24)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 12)], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 72)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9)], .leaf [(0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (2, 9)], .leaf [(0, 18)], .split 7 [.leaf [(0, 14)], .leaf [(1, 21)], .leaf [(1, 28)], .leaf [(0, 7)], .leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7)]]], .leaf [(0, 1), (0, 4), (0, 8), (0, 24)], .leaf [(0, 3)]]]]]),
  (19, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (1, 36), (1, 72)], .leaf [(0, 1), (2, 1), (2, 9), (0, 36)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18)]], .leaf [(0, 3)], .split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 6), (1, 36)], .leaf [(0, 1), (2, 1), (0, 6), (0, 18)]]], .split 3 [.leaf [(1, 24)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24)], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 12)], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12)]], .leaf [(0, 1), (2, 1), (0, 4), (0, 8)]]]]),
  (20, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 12)], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .split 3 [.leaf [(0, 4), (0, 12), (0, 24), (1, 72)], .leaf [(0, 4), (0, 9), (2, 9), (0, 24)], .leaf [(0, 18)]]], .split 3 [.split 3 [.leaf [(0, 4), (0, 8), (2, 9), (1, 72)], .leaf [(0, 18)], .leaf [(0, 4), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 3), (2, 3), (0, 8), (0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (20, 1, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 12)], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .split 3 [.leaf [(2, 1), (0, 4), (0, 24), (1, 72)], .leaf [(2, 1), (0, 4), (2, 9), (0, 24)], .leaf [(0, 18)]]], .split 3 [.split 3 [.leaf [(2, 1), (0, 4), (2, 9), (1, 72)], .leaf [(0, 18)], .leaf [(2, 1), (0, 4), (0, 36), (0, 72)]], .leaf [(2, 1), (0, 3), (2, 3), (0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (21, 0, .leaf [(0, 1)]),
  (21, 1, .leaf [(0, 1)]),
  (22, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 56)], .leaf [(0, 14)], .leaf [(0, 7)], .leaf [(1, 28)], .leaf [(0, 7)]], .leaf [(0, 18)], .leaf [(2, 9)]], .split 3 [.leaf [(1, 36)], .leaf [(1, 36)], .leaf [(0, 9)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .split 3 [.leaf [(0, 1), (0, 2), (0, 12), (1, 72)], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 12), (0, 36)]], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 1), (0, 2), (0, 14), (0, 42)], .leaf [(0, 7)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 1), (0, 2), (0, 21), (2, 21)]], .leaf [(0, 36)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (0, 2), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(2, 9)], .leaf [(0, 1), (0, 2), (0, 8), (0, 9)], .leaf [(0, 1), (0, 2), (0, 8), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 3)]]]]]),
  (22, 1, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24)], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .leaf [(0, 1), (2, 1), (0, 2), (0, 12)], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (1, 72)], .leaf [(0, 36)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 2), (0, 12)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 8)]]]]),
  (23, 0, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .split 3 [.leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 1), (2, 3), (0, 7), (2, 7)], .leaf [(0, 7)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 1), (2, 3), (0, 21), (2, 21)]], .leaf [(0, 36)], .leaf [(0, 9)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 12), (0, 24), (1, 72)], .leaf [(2, 9)], .leaf [(0, 1), (0, 9), (0, 12), (0, 24)]]], .split 3 [.split 3 [.leaf [(2, 9)], .leaf [(0, 1), (0, 8), (0, 9), (0, 36)], .leaf [(0, 1), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 1), (2, 3), (0, 8), (0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (23, 1, .split 2 [.split 2 [.split 2 [.split 3 [.leaf [(1, 24)], .split 3 [.leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 3)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 1), (2, 3), (0, 7), (2, 7)], .leaf [(0, 7)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 1), (2, 3), (0, 21), (2, 21)]], .leaf [(0, 36)], .leaf [(0, 9)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 12), (0, 24), (1, 72)], .leaf [(2, 9)], .leaf [(0, 1), (0, 9), (0, 12), (0, 24)]]], .split 3 [.split 3 [.leaf [(2, 9)], .leaf [(0, 1), (0, 8), (0, 9), (0, 36)], .leaf [(0, 1), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 1), (2, 3), (0, 8), (0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (24, 0, .leaf [(0, 1)]),
  (24, 1, .leaf [(0, 1)]),
  (25, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 7), (2, 7), (0, 21), (1, 36)], .leaf [(0, 7), (1, 36), (0, 56), (0, 63)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(2, 7), (0, 14), (1, 36), (0, 63)]], .leaf [(0, 36)], .leaf [(0, 9)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 9)], .leaf [(1, 36)], .leaf [(0, 3), (0, 6), (0, 24), (0, 36)]]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 3), (0, 6), (0, 36), (1, 72)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 9)], .leaf [(0, 8), (0, 24), (1, 36), (0, 72)], .leaf [(0, 36)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 2), (2, 7), (0, 21), (2, 21)], .leaf [(0, 14)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(1, 42)]], .leaf [(0, 9)], .leaf [(0, 2), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 6)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 2), (0, 9), (0, 18), (1, 72)], .split 7 [.leaf [(0, 7)], .leaf [(0, 14)], .leaf [(1, 42)], .leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 2), (2, 7), (0, 21), (2, 21)], .leaf [(0, 14)]], .leaf [(0, 9)]], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (25, 1, .leaf [(2, 1)]),
  (26, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 1), (2, 7), (0, 21), (2, 21)], .leaf [(0, 7)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(1, 42)]], .leaf [(0, 9)], .leaf [(0, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 3)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 9), (0, 18), (1, 72)], .split 7 [.leaf [(0, 7)], .leaf [(0, 14)], .leaf [(1, 42)], .leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 1), (2, 7), (0, 21), (2, 21)], .leaf [(0, 7)]], .leaf [(0, 9)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .leaf [(0, 2)]]),
  (26, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 28)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (2, 7), (0, 21)], .leaf [(0, 7)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(1, 42)]], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18)]], .leaf [(0, 3)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (2, 1), (0, 9), (0, 18)], .leaf [(0, 1), (2, 1), (0, 24), (0, 72)], .leaf [(0, 9)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .leaf [(0, 2)]]),
  (27, 0, .leaf [(0, 1)]),
  (27, 1, .leaf [(0, 1)]),
  (28, 0, .leaf [(0, 1)]),
  (28, 1, .leaf [(0, 1)]),
  (29, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 9), (0, 36), (1, 72)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 12)], .split 3 [.leaf [(0, 9)], .leaf [(1, 36)], .leaf [(0, 1), (0, 6), (0, 18), (0, 36)]]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 6), (0, 18), (0, 36)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 9)], .leaf [(1, 36)], .leaf [(0, 1), (0, 8), (2, 9), (0, 24)]], .leaf [(0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 1), (0, 4), (0, 6), (0, 12)], .split 3 [.split 7 [.leaf [(1, 56)], .leaf [(2, 7)], .leaf [(0, 1), (0, 4), (0, 14), (0, 21)], .leaf [(0, 7)], .leaf [(1, 42)], .leaf [(0, 1), (0, 4), (0, 24), (0, 28)], .leaf [(0, 1), (0, 4), (0, 21), (0, 24)]], .leaf [(1, 36)], .leaf [(0, 9)]]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 1), (0, 4), (0, 36), (0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 24)], .leaf [(0, 1), (0, 4), (0, 6), (0, 12)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 18)]], .leaf [(0, 6)], .leaf [(0, 1), (0, 3), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 6)], .leaf [(0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (29, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (2, 9), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .split 3 [.leaf [(0, 9)], .leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 6), (0, 18)]]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 6), (0, 18)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 8), (0, 24)], .leaf [(0, 24)]]], .split 2 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 6)], .leaf [(0, 1), (2, 1), (0, 4), (0, 24)]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 18)]], .leaf [(0, 6)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (30, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 18)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 3), (0, 6), (0, 9), (0, 18)], .leaf [(1, 36)], .leaf [(0, 3), (0, 6), (0, 24), (0, 36)]]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 3), (0, 6), (0, 9), (0, 18)]], .leaf [(0, 24)], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 63)], .leaf [(1, 56)], .leaf [(2, 7)], .leaf [(0, 2), (0, 14), (0, 28), (0, 56)], .leaf [(0, 7)], .leaf [(1, 56)], .leaf [(0, 7)]], .split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 2), (0, 9), (1, 42), (0, 63)], .leaf [(1, 56)], .leaf [(2, 7)], .leaf [(0, 2), (0, 9), (0, 28), (0, 56)], .leaf [(0, 7)]], .leaf [(0, 2), (0, 9), (0, 18), (0, 72)]], .split 3 [.split 7 [.leaf [(0, 7)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(1, 168)], .leaf [(1, 42)], .leaf [(2, 7)], .leaf [(3, 63)]], .leaf [(0, 9)], .leaf [(0, 2), (0, 6), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 2), (0, 9), (0, 18), (1, 72)], .split 7 [.leaf [(0, 7)], .leaf [(0, 2), (0, 7), (2, 7), (0, 14)], .leaf [(0, 7)], .leaf [(1, 63)], .leaf [(0, 2), (0, 7), (0, 24), (0, 28)], .leaf [(2, 7)], .leaf [(0, 2), (0, 14), (0, 24), (0, 28)]], .leaf [(0, 2), (0, 9), (0, 24), (0, 72)]], .leaf [(0, 2), (0, 6), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 2), (0, 4), (0, 18), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(0, 2), (0, 4), (0, 8), (1, 56)], .leaf [(0, 7)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 2), (0, 4), (0, 8), (0, 63)], .leaf [(0, 2), (0, 4), (0, 8), (0, 42)], .leaf [(2, 7)]], .leaf [(0, 2), (0, 4), (0, 8), (0, 9)], .leaf [(0, 36)]], .split 3 [.leaf [(0, 9)], .leaf [(1, 36)], .leaf [(0, 2), (0, 4), (0, 8), (0, 18)]], .leaf [(0, 3)]]]]]),
  (30, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9)], .leaf [(0, 18)]], .leaf [(0, 3)], .leaf [(2, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(2, 1), (0, 3), (0, 6), (0, 9)]], .leaf [(0, 24)], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 63)], .leaf [(1, 56)], .leaf [(2, 7)], .leaf [(2, 1), (0, 2), (0, 14), (0, 28)], .leaf [(0, 7)], .leaf [(1, 56)], .leaf [(0, 7)]], .leaf [(2, 1), (0, 2), (0, 9), (1, 72)], .leaf [(2, 1), (0, 2), (0, 9), (0, 18)]], .leaf [(2, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(2, 1), (0, 2), (0, 9), (0, 18)], .leaf [(2, 1), (0, 2), (0, 24), (0, 72)], .leaf [(2, 1), (0, 2), (0, 9), (0, 24)]], .leaf [(2, 1), (0, 2), (0, 6), (0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(2, 1), (0, 2), (0, 4), (0, 18)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 24)]], .leaf [(2, 1), (0, 2), (0, 4), (0, 8)]]]]),
  (31, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 63)], .leaf [(1, 56)], .leaf [(2, 7)], .leaf [(0, 1), (0, 7), (2, 7), (0, 28)], .leaf [(0, 7)], .leaf [(1, 56)], .leaf [(0, 7)]], .split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (0, 9), (1, 42), (0, 63)], .leaf [(1, 56)], .leaf [(2, 7)], .leaf [(0, 1), (0, 7), (2, 7), (0, 28)], .leaf [(0, 7)]], .leaf [(0, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(2, 3)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 9), (0, 18), (1, 72)], .split 7 [.leaf [(0, 7)], .leaf [(0, 1), (0, 7), (0, 14), (0, 24)], .leaf [(0, 7)], .leaf [(1, 63)], .leaf [(0, 1), (0, 7), (0, 24), (0, 28)], .leaf [(2, 7)], .leaf [(0, 1), (0, 7), (2, 7), (0, 24)]], .leaf [(0, 1), (0, 9), (0, 24), (0, 72)]], .leaf [(2, 3)]]], .split 2 [.split 3 [.leaf [(2, 3)], .leaf [(0, 3)], .leaf [(0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 7), (2, 7)], .leaf [(0, 7)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 1), (0, 4), (0, 8), (0, 63)], .leaf [(0, 1), (0, 4), (0, 8), (0, 42)], .leaf [(2, 7)]], .leaf [(0, 1), (0, 4), (0, 8), (0, 9)], .leaf [(0, 36)]], .leaf [(2, 3)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (31, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 63)], .leaf [(1, 56)], .leaf [(2, 7)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7)], .leaf [(0, 7)], .leaf [(1, 56)], .leaf [(0, 7)]], .leaf [(0, 1), (2, 1), (0, 9), (1, 72)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18)]], .leaf [(2, 3)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (2, 1), (0, 9), (0, 18)], .leaf [(0, 1), (2, 1), (0, 24), (0, 72)], .leaf [(0, 1), (2, 1), (0, 9), (0, 24)]], .leaf [(2, 3)]]], .split 2 [.split 3 [.leaf [(2, 3)], .leaf [(0, 3)], .leaf [(0, 24)]], .leaf [(0, 1), (2, 1), (0, 4), (0, 8)]]], .leaf [(0, 2)]]),
  (32, 0, .leaf [(0, 1)]),
  (32, 1, .leaf [(0, 1)]),
  (33, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 9), (2, 9), (0, 36)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(1, 72)], .leaf [(0, 1), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 3), (0, 6), (2, 7)], .leaf [(1, 56)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 42)], .leaf [(0, 21)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 18)], .leaf [(0, 18)]], .split 3 [.leaf [(0, 9)], .leaf [(1, 36)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 3), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 12)], .split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 9), (2, 9), (0, 24)], .leaf [(0, 9)]]], .split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(1, 168)], .leaf [(1, 42)], .leaf [(0, 21)], .leaf [(2, 21)]], .leaf [(0, 9)], .leaf [(0, 1), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 1), (2, 3), (0, 8), (0, 24)], .leaf [(0, 1), (0, 3), (0, 6), (0, 8)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 9), (0, 18)]], .leaf [(0, 6)], .leaf [(0, 1), (0, 2), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (33, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 9), (2, 9), (0, 36)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(1, 72)], .leaf [(0, 1), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 3), (0, 6), (2, 7)], .leaf [(1, 56)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 42)], .leaf [(0, 21)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 18)], .leaf [(0, 18)]], .split 3 [.leaf [(0, 9)], .leaf [(1, 36)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 1), (2, 3), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 12)], .split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 9), (2, 9), (0, 24)], .leaf [(0, 9)]]], .split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(1, 168)], .leaf [(1, 42)], .leaf [(0, 21)], .leaf [(2, 21)]], .leaf [(0, 9)], .leaf [(0, 1), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 1), (2, 3), (0, 8), (0, 24)], .leaf [(0, 1), (0, 3), (0, 6), (0, 8)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 9), (0, 18)]], .leaf [(0, 6)], .leaf [(0, 1), (0, 2), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (34, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 6), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (0, 6), (0, 7), (2, 7)], .leaf [(0, 1), (0, 6), (0, 21), (0, 42)], .leaf [(0, 7)], .leaf [(1, 42)], .leaf [(0, 28)], .leaf [(0, 14)], .leaf [(0, 126)]], .leaf [(0, 72)]]], .split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 28)], .leaf [(0, 14)], .leaf [(0, 126)], .leaf [(0, 1), (0, 6), (0, 7), (2, 7)], .leaf [(0, 1), (0, 6), (0, 21), (0, 42)], .leaf [(0, 7)]], .leaf [(0, 1), (0, 6), (0, 18), (0, 36)], .leaf [(0, 1), (0, 6), (0, 9), (2, 9)]], .split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 18)], .leaf [(1, 36)], .leaf [(0, 1), (0, 8), (2, 9), (0, 24)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (0, 9), (2, 9), (0, 36)], .leaf [(0, 1), (0, 9), (0, 18), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 6), (0, 12), (1, 72)], .leaf [(0, 18)], .leaf [(0, 1), (0, 6), (0, 12), (0, 72)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 18)], .leaf [(1, 36)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 6), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 4), (1, 56), (1, 63)], .leaf [(1, 56)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7)], .leaf [(0, 1), (0, 4), (2, 7), (0, 14)], .leaf [(0, 21)]], .leaf [(0, 1), (0, 4), (0, 18), (0, 36)], .leaf [(0, 18)]], .leaf [(0, 3)], .leaf [(0, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (2, 9)], .leaf [(1, 72)], .leaf [(0, 1), (0, 4), (0, 8), (0, 36)]], .leaf [(0, 24)], .leaf [(0, 3)]]]]]),
  (34, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (2, 1), (0, 6), (0, 9)], .leaf [(0, 1), (2, 1), (0, 6), (0, 72)], .leaf [(0, 72)]]], .split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 28)], .leaf [(0, 14)], .leaf [(0, 126)], .leaf [(0, 1), (2, 1), (0, 6), (0, 7)], .leaf [(0, 1), (2, 1), (0, 6), (0, 21)], .leaf [(0, 7)]], .leaf [(0, 1), (2, 1), (0, 6), (0, 18)], .leaf [(0, 1), (2, 1), (0, 6), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 8), (0, 24)], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 1), (2, 1), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18)]], .leaf [(0, 1), (2, 1), (0, 6), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24)], .leaf [(0, 1), (2, 1), (0, 6), (0, 8)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (2, 1), (0, 4), (1, 56)], .leaf [(1, 56)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7)], .leaf [(0, 1), (2, 1), (0, 4), (2, 7)], .leaf [(0, 21)]], .leaf [(0, 1), (2, 1), (0, 4), (0, 18)], .leaf [(0, 18)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12)]], .leaf [(0, 1), (2, 1), (0, 4), (0, 8)]]]]),
  (35, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(0, 9), (2, 9), (0, 36), (1, 72)], .split 7 [.leaf [(1, 42)], .leaf [(0, 7)], .leaf [(0, 7), (0, 18), (0, 28), (0, 72)], .leaf [(1, 63)], .leaf [(1, 42)], .leaf [(0, 7), (0, 9), (0, 18), (0, 21)], .leaf [(0, 7), (2, 7), (0, 9), (0, 18)]]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 18)], .leaf [(0, 3), (2, 3), (0, 12), (0, 72)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.split 7 [.leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 7), (0, 8), (0, 9), (0, 18)], .leaf [(0, 7), (2, 7), (0, 9), (0, 18)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(0, 7), (0, 8), (0, 18), (0, 28)]], .leaf [(1, 36)], .leaf [(0, 8), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 3), (2, 3), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 3), (2, 3), (1, 56), (1, 63)], .leaf [(1, 56)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 3), (2, 3), (0, 7), (0, 21)], .leaf [(0, 3), (2, 3), (2, 7), (0, 14)], .leaf [(0, 21)]], .leaf [(0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 18)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 4), (0, 12), (0, 24), (1, 72)], .leaf [(0, 4), (0, 9), (2, 9), (0, 24)], .leaf [(0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 4), (0, 8), (2, 9), (1, 72)], .leaf [(1, 72)], .leaf [(0, 4), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (35, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 36)], .leaf [(2, 1), (0, 9), (2, 9), (0, 36)], .leaf [(2, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(2, 1), (0, 8), (0, 9), (0, 18)], .leaf [(1, 36)], .leaf [(2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(2, 1), (0, 3), (2, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(2, 1), (0, 3), (2, 3), (1, 56)], .leaf [(1, 56)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(2, 1), (0, 3), (2, 3), (0, 7)], .leaf [(2, 1), (0, 3), (2, 3), (2, 7)], .leaf [(0, 21)]], .leaf [(2, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 18)]], .leaf [(0, 3)], .leaf [(2, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(2, 1), (0, 4), (0, 8), (2, 9)], .leaf [(1, 72)], .leaf [(2, 1), (0, 4), (0, 8), (0, 36)]], .leaf [(0, 24)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (36, 0, .leaf [(0, 1)]),
  (36, 1, .leaf [(0, 1)]),
  (37, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (1, 56), (1, 63), (1, 84)], .leaf [(1, 56)], .leaf [(1, 63)], .leaf [(0, 63)], .leaf [(0, 1), (0, 7), (0, 21), (2, 21)], .leaf [(0, 1), (0, 14), (0, 28), (0, 63)], .leaf [(0, 7)]], .leaf [(0, 1), (0, 9), (2, 9), (0, 36)], .leaf [(0, 18)]], .split 3 [.leaf [(2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (0, 3), (0, 36), (0, 72)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (0, 3), (0, 6), (1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9)]], .leaf [(0, 24)], .leaf [(0, 1), (0, 3), (0, 8), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 21)], .leaf [(1, 63)], .leaf [(1, 168)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(2, 21)]], .leaf [(2, 9)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6)], .split 3 [.leaf [(0, 1), (0, 4), (0, 12), (1, 72)], .leaf [(0, 1), (0, 4), (0, 9), (2, 9)], .leaf [(0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (2, 9)], .leaf [(0, 18)], .split 7 [.leaf [(0, 7)], .leaf [(0, 1), (0, 4), (0, 8), (0, 28)], .leaf [(0, 1), (0, 4), (0, 8), (0, 21)], .leaf [(1, 63)], .leaf [(0, 63)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8)], .leaf [(0, 1), (0, 4), (0, 8), (0, 14)]]], .leaf [(0, 1), (0, 3), (0, 8), (0, 24)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 28)], .leaf [(0, 7)], .leaf [(0, 126)], .leaf [(0, 1), (0, 2), (0, 7), (0, 14)], .leaf [(0, 14)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7)]], .leaf [(0, 1), (0, 2), (0, 9), (2, 9)], .leaf [(0, 1), (0, 2), (0, 9), (0, 72)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 12), (1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 12), (0, 36)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 36)], .leaf [(0, 1), (0, 2), (0, 9), (2, 9)]], .leaf [(0, 6)], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 36)]], .leaf [(0, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 6)]]]]]),
  (37, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (2, 1), (1, 56), (1, 63)], .leaf [(1, 56)], .leaf [(1, 63)], .leaf [(0, 63)], .leaf [(0, 1), (2, 1), (0, 7), (0, 21)], .leaf [(0, 1), (2, 1), (0, 14), (0, 28)], .leaf [(0, 7)]], .leaf [(0, 1), (2, 1), (0, 9), (2, 9)], .leaf [(0, 18)]], .split 3 [.leaf [(2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 3), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6)], .leaf [(0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (1, 72)], .leaf [(2, 9)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12)]], .leaf [(0, 1), (2, 1), (0, 4), (0, 8)]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 2), (1, 72)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 12)], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9)]], .leaf [(0, 6)], .leaf [(0, 24)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 8)]]]]),
  (38, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 28)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 1), (0, 7), (0, 14), (0, 21)], .leaf [(0, 14)], .leaf [(0, 1), (0, 7), (2, 7), (0, 56)]], .leaf [(0, 1), (0, 9), (2, 9), (0, 36)], .split 7 [.leaf [(2, 7)], .leaf [(0, 1), (0, 7), (0, 9), (0, 14)], .leaf [(0, 14)], .leaf [(0, 1), (0, 7), (2, 7), (0, 9)], .leaf [(1, 42)], .leaf [(0, 28)], .leaf [(0, 7)]]], .split 3 [.leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(1, 72)], .leaf [(0, 1), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 36)], .leaf [(0, 1), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 6)], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 36)]], .split 3 [.leaf [(0, 1), (2, 3), (0, 9), (0, 18)], .split 7 [.leaf [(0, 14)], .leaf [(0, 28)], .leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 1), (2, 3), (0, 7), (0, 14)]], .leaf [(0, 36)]], .leaf [(0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 21)], .leaf [(1, 63)], .leaf [(1, 168)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(2, 7)]], .leaf [(2, 9)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 1), (0, 2), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 12)], .split 3 [.split 7 [.leaf [(1, 63)], .leaf [(0, 1), (0, 2), (0, 4), (0, 56)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(1, 42)], .leaf [(0, 21)]], .leaf [(2, 9)], .leaf [(0, 9)]]], .split 3 [.split 3 [.leaf [(2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 4), (0, 72)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 24)], .leaf [(0, 12)]]]]]),
  (38, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 28)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 1), (0, 7), (0, 14), (0, 21)], .leaf [(0, 14)], .leaf [(0, 1), (0, 7), (2, 7), (0, 56)]], .leaf [(0, 1), (0, 9), (2, 9), (0, 36)], .split 7 [.leaf [(2, 7)], .leaf [(0, 1), (0, 7), (0, 9), (0, 14)], .leaf [(0, 14)], .leaf [(0, 1), (0, 7), (2, 7), (0, 9)], .leaf [(1, 42)], .leaf [(0, 28)], .leaf [(0, 7)]]], .split 3 [.leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(1, 72)], .leaf [(0, 1), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 36)], .leaf [(0, 1), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 6)], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 36)]], .split 3 [.leaf [(0, 1), (2, 3), (0, 9), (0, 18)], .split 7 [.leaf [(0, 14)], .leaf [(0, 28)], .leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 1), (2, 3), (0, 7), (0, 14)]], .leaf [(0, 36)]], .leaf [(0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 21)], .leaf [(1, 63)], .leaf [(1, 168)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(2, 7)]], .leaf [(2, 9)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 1), (0, 2), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (2, 3), (0, 6)], .leaf [(0, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 12)], .split 3 [.split 7 [.leaf [(1, 63)], .leaf [(0, 1), (0, 2), (0, 4), (0, 56)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(1, 42)], .leaf [(0, 21)]], .leaf [(2, 9)], .leaf [(0, 9)]]], .split 3 [.split 3 [.leaf [(2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 4), (0, 72)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 24)], .leaf [(0, 12)]]]]]),
  (39, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 21)], .leaf [(1, 63)], .leaf [(1, 168)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(2, 7)]], .leaf [(2, 9)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 12)], .split 3 [.leaf [(0, 1), (0, 6), (0, 9), (2, 9)], .split 7 [.leaf [(2, 7)], .leaf [(0, 1), (0, 6), (0, 21), (0, 42)], .leaf [(1, 56)], .leaf [(0, 1), (0, 6), (2, 7), (0, 56)], .leaf [(0, 1), (0, 6), (2, 7), (0, 28)], .leaf [(1, 56)], .leaf [(0, 7)]], .leaf [(0, 18)]]], .split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 6), (2, 7), (1, 72)], .leaf [(0, 1), (0, 6), (2, 7), (0, 28)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 1), (0, 6), (0, 21), (0, 42)], .leaf [(0, 1), (0, 6), (0, 7), (2, 21)]], .leaf [(0, 18)], .leaf [(0, 1), (0, 6), (0, 9), (2, 9)]], .split 3 [.leaf [(0, 9)], .split 7 [.leaf [(0, 21)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(1, 42)], .leaf [(0, 21)], .leaf [(1, 63)], .leaf [(0, 1), (2, 7), (0, 8), (0, 24)]], .leaf [(2, 9)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (1, 72)], .leaf [(1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 12)], .split 3 [.split 7 [.leaf [(1, 63)], .leaf [(0, 1), (0, 4), (2, 7), (0, 24)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(1, 42)], .leaf [(0, 21)]], .leaf [(2, 9)], .leaf [(0, 9)]]], .split 3 [.split 3 [.leaf [(2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (0, 4), (0, 36), (0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 24)], .leaf [(0, 12)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 36)], .split 7 [.leaf [(0, 1), (0, 9), (0, 14), (0, 56)], .leaf [(0, 14)], .leaf [(0, 28)], .leaf [(1, 84)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)]]], .leaf [(0, 6)], .leaf [(0, 24)]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 6)], .split 3 [.split 7 [.leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 1), (0, 8), (0, 9), (0, 14)], .leaf [(0, 14)], .leaf [(0, 28)]], .split 7 [.leaf [(0, 14)], .leaf [(0, 28)], .leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 1), (0, 8), (0, 14), (0, 63)]], .leaf [(0, 36)]], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (39, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 21)], .leaf [(1, 63)], .leaf [(1, 168)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(2, 7)]], .leaf [(2, 9)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .split 3 [.leaf [(0, 1), (2, 1), (0, 6), (0, 9)], .leaf [(0, 1), (2, 1), (0, 6), (0, 72)], .leaf [(0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 6), (1, 72)], .leaf [(0, 18)], .leaf [(0, 1), (2, 1), (0, 6), (0, 9)]], .leaf [(0, 1), (2, 1), (0, 8), (0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)]]], .split 2 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 12)], .leaf [(0, 1), (2, 1), (0, 4), (0, 24)]], .split 3 [.split 3 [.leaf [(2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 12)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 36)], .split 7 [.leaf [(0, 1), (2, 1), (0, 9), (0, 14)], .leaf [(0, 14)], .leaf [(0, 28)], .leaf [(1, 84)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)]]], .leaf [(0, 6)], .leaf [(0, 24)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .split 3 [.split 7 [.leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 1), (2, 1), (0, 9), (0, 14)], .leaf [(0, 14)], .leaf [(0, 28)]], .split 7 [.leaf [(0, 14)], .leaf [(0, 28)], .leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 1), (2, 1), (0, 14), (0, 63)]], .leaf [(0, 36)]], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (40, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 36)], .split 7 [.leaf [(0, 7), (0, 9), (0, 18), (0, 56)], .leaf [(0, 14)], .leaf [(0, 28)], .leaf [(1, 84)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)]]], .leaf [(0, 3)], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 18)]], .split 3 [.split 7 [.leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 7), (0, 8), (0, 9), (0, 18)], .leaf [(0, 14)], .leaf [(0, 28)]], .split 7 [.leaf [(0, 14)], .leaf [(0, 28)], .leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 7), (0, 8), (0, 24), (0, 63)]], .leaf [(0, 36)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 2), (0, 7), (0, 28), (0, 42)], .leaf [(1, 63)], .leaf [(0, 2), (0, 14), (0, 28), (0, 56)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 56)]], .leaf [(1, 72)], .leaf [(0, 2), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 2), (0, 9), (0, 18), (1, 72)], .split 7 [.leaf [(0, 7)], .leaf [(2, 7)], .leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 2), (0, 7), (0, 24), (0, 28)], .leaf [(1, 63)], .leaf [(0, 2), (0, 14), (0, 24), (0, 28)]], .leaf [(0, 2), (0, 9), (0, 24), (0, 72)]], .leaf [(0, 12)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 2), (0, 4), (1, 56), (1, 72)], .leaf [(0, 2), (0, 4), (2, 7), (0, 21)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 2), (0, 4), (0, 7), (0, 14)], .leaf [(0, 2), (0, 4), (2, 21), (0, 56)]], .leaf [(0, 18)], .leaf [(0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 3)], .leaf [(0, 2), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 2), (0, 4), (0, 7), (0, 8)], .leaf [(1, 42)], .leaf [(0, 2), (0, 4), (0, 8), (0, 42)], .leaf [(0, 2), (0, 4), (2, 7), (0, 8)]], .leaf [(1, 72)], .leaf [(0, 2), (0, 4), (0, 8), (0, 36)]], .split 3 [.leaf [(0, 2), (0, 4), (0, 8), (0, 9)], .leaf [(0, 2), (0, 4), (0, 8), (0, 72)], .leaf [(0, 18)]], .leaf [(0, 3)]]]]]),
  (40, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 36)], .leaf [(2, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 3)], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 18)]], .split 3 [.leaf [(2, 1), (0, 8), (0, 9), (0, 18)], .leaf [(2, 1), (0, 8), (0, 24), (0, 72)], .leaf [(0, 36)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(2, 1), (0, 2), (0, 7), (0, 28)], .leaf [(1, 63)], .leaf [(2, 1), (0, 2), (0, 14), (0, 28)], .leaf [(0, 7)], .leaf [(2, 7)], .leaf [(0, 56)]], .leaf [(1, 72)], .leaf [(2, 1), (0, 2), (0, 9), (0, 18)]], .leaf [(0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(2, 1), (0, 2), (0, 9), (0, 18)], .leaf [(2, 1), (0, 2), (0, 24), (0, 72)], .leaf [(2, 1), (0, 2), (0, 9), (0, 24)]], .leaf [(0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(2, 1), (0, 2), (0, 4), (1, 72)], .leaf [(0, 18)], .leaf [(2, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 3)], .leaf [(2, 1), (0, 2), (0, 4), (0, 12)]], .leaf [(2, 1), (0, 2), (0, 4), (0, 8)]]]]),
  (41, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 42)], .leaf [(0, 1), (0, 7), (0, 28), (0, 42)], .leaf [(1, 63)], .leaf [(0, 1), (0, 7), (2, 7), (0, 28)], .leaf [(0, 7)], .leaf [(0, 1), (0, 7), (0, 14), (0, 63)], .leaf [(0, 56)]], .leaf [(1, 72)], .leaf [(0, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 9), (0, 18), (1, 72)], .split 7 [.leaf [(0, 7)], .leaf [(0, 1), (0, 7), (0, 14), (0, 24)], .leaf [(1, 56)], .leaf [(1, 42)], .leaf [(0, 1), (0, 7), (0, 24), (0, 28)], .leaf [(1, 63)], .leaf [(0, 1), (0, 7), (2, 7), (0, 24)]], .leaf [(0, 1), (0, 9), (0, 24), (0, 72)]], .leaf [(0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (1, 72)], .leaf [(0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8)], .leaf [(1, 42)], .leaf [(0, 1), (0, 4), (0, 8), (0, 42)], .leaf [(0, 1), (0, 4), (2, 7), (0, 8)]], .leaf [(1, 72)], .leaf [(0, 1), (0, 4), (0, 8), (0, 36)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 8)], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (41, 1, .leaf [(2, 1)]),
  (42, 0, .leaf [(0, 1)]),
  (42, 1, .leaf [(0, 1)]),
  (43, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (1, 56), (1, 72), (1, 84)], .leaf [(0, 1), (0, 21), (0, 28), (0, 42)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 1), (0, 7), (0, 14), (0, 21)], .leaf [(0, 1), (0, 7), (0, 14), (0, 28)], .leaf [(0, 7)]], .leaf [(0, 9)], .split 7 [.leaf [(0, 7)], .leaf [(0, 1), (0, 7), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 14), (0, 28)], .leaf [(0, 7)], .leaf [(0, 63)], .leaf [(0, 1), (0, 9), (0, 21), (0, 28)], .leaf [(0, 1), (0, 7), (2, 7), (0, 9)]]], .split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 36)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 14)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7)], .leaf [(0, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 42)], .leaf [(0, 1), (0, 3), (0, 6), (0, 21)]], .leaf [(1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (2, 9)]], .split 3 [.leaf [(0, 1), (0, 8), (0, 9), (1, 72)], .split 7 [.leaf [(0, 1), (0, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 14)], .leaf [(0, 7)], .leaf [(0, 1), (0, 8), (0, 56), (0, 72)], .leaf [(0, 1), (0, 8), (0, 21), (0, 28)], .leaf [(1, 56)], .leaf [(0, 7)]], .leaf [(0, 9)]], .leaf [(0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 12)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 6)], .leaf [(0, 1), (0, 2), (0, 4), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (2, 9)], .leaf [(0, 18)], .leaf [(0, 72)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 24)], .leaf [(0, 6)]]]]]),
  (43, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (1, 56), (1, 72), (1, 84)], .leaf [(0, 1), (0, 21), (0, 28), (0, 42)], .leaf [(1, 63)], .leaf [(0, 7)], .leaf [(0, 1), (0, 7), (0, 14), (0, 21)], .leaf [(0, 1), (0, 7), (0, 14), (0, 28)], .leaf [(0, 7)]], .leaf [(0, 9)], .split 7 [.leaf [(0, 7)], .leaf [(0, 1), (0, 7), (0, 9), (0, 14)], .leaf [(0, 1), (0, 7), (0, 14), (0, 28)], .leaf [(0, 7)], .leaf [(0, 63)], .leaf [(0, 1), (0, 9), (0, 21), (0, 28)], .leaf [(0, 1), (0, 7), (2, 7), (0, 9)]]], .split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 36)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 14)], .leaf [(0, 1), (0, 3), (0, 6), (0, 7)], .leaf [(0, 7)], .leaf [(0, 1), (0, 3), (0, 6), (0, 42)], .leaf [(0, 1), (0, 3), (0, 6), (0, 21)]], .leaf [(1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (2, 9)]], .split 3 [.leaf [(0, 1), (0, 8), (0, 9), (1, 72)], .split 7 [.leaf [(0, 1), (0, 7), (0, 8), (0, 14)], .leaf [(0, 1), (0, 7), (0, 8), (0, 14)], .leaf [(0, 7)], .leaf [(0, 1), (0, 8), (0, 56), (0, 72)], .leaf [(0, 1), (0, 8), (0, 21), (0, 28)], .leaf [(1, 56)], .leaf [(0, 7)]], .leaf [(0, 9)]], .leaf [(0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 12)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 6)], .leaf [(0, 1), (0, 2), (0, 4), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (2, 9)], .leaf [(0, 18)], .leaf [(0, 72)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 24)], .leaf [(0, 6)]]]]]),
  (44, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(0, 1), (0, 3), (2, 3), (1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 6)], .split 3 [.split 7 [.leaf [(0, 7)], .leaf [(0, 1), (0, 4), (2, 7), (0, 56)], .leaf [(0, 1), (0, 4), (0, 14), (0, 21)], .leaf [(0, 14)], .leaf [(0, 7)], .leaf [(0, 1), (0, 4), (0, 24), (0, 28)], .leaf [(0, 1), (0, 4), (0, 21), (0, 24)]], .leaf [(0, 1), (0, 4), (2, 9), (0, 24)], .leaf [(0, 18)]]], .split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(1, 63)], .leaf [(0, 14)], .leaf [(0, 7)], .leaf [(0, 1), (0, 4), (2, 9), (0, 28)], .leaf [(0, 1), (0, 4), (2, 9), (0, 21)], .leaf [(0, 7)]], .leaf [(0, 18)], .leaf [(0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 24)], .leaf [(0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 1), (0, 6), (0, 12), (1, 72)], .leaf [(0, 1), (0, 6), (2, 9), (0, 12)], .leaf [(0, 1), (0, 6), (0, 12), (0, 72)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (0, 4), (0, 14), (0, 56)], .leaf [(0, 1), (0, 4), (0, 7), (0, 14)], .leaf [(0, 7)], .leaf [(0, 1), (0, 4), (2, 7), (0, 14)], .leaf [(0, 1), (0, 4), (0, 21), (2, 21)]], .leaf [(1, 72)], .leaf [(0, 1), (0, 4), (2, 9), (0, 18)]], .leaf [(0, 6)], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 36)]], .leaf [(0, 1), (0, 4), (0, 8), (0, 24)], .leaf [(0, 6)]]]]]),
  (44, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 18)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 6)], .leaf [(0, 1), (2, 1), (0, 4), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 4), (2, 9)], .leaf [(0, 18)], .leaf [(0, 72)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 6), (0, 12)], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 4), (0, 14)], .leaf [(0, 1), (2, 1), (0, 4), (0, 7)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 4), (2, 7)], .leaf [(0, 1), (2, 1), (0, 4), (0, 21)]], .leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 4), (2, 9)]], .leaf [(0, 6)], .leaf [(0, 24)]], .leaf [(0, 1), (2, 1), (0, 4), (0, 8)]]]]),
  (45, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 3), (2, 3), (0, 12), (0, 18)], .leaf [(0, 3), (2, 3), (0, 12), (0, 72)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 3), (2, 3), (0, 7), (2, 21)], .leaf [(0, 3), (2, 3), (0, 7), (0, 14)], .leaf [(0, 7)], .leaf [(0, 3), (2, 3), (2, 7), (0, 14)], .leaf [(0, 3), (2, 3), (0, 21), (2, 21)]], .leaf [(1, 72)], .split 7 [.leaf [(0, 3), (2, 3), (0, 7), (0, 14)], .leaf [(0, 7)], .leaf [(0, 3), (2, 3), (2, 7), (0, 14)], .leaf [(1, 63)], .leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 3), (2, 3), (0, 7), (0, 18)]]], .leaf [(0, 6)], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 36)]], .leaf [(0, 3), (2, 3), (0, 8), (0, 24)], .leaf [(0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 2), (1, 63), (1, 72), (1, 84)], .leaf [(0, 7)], .leaf [(0, 21)], .leaf [(0, 2), (0, 14), (0, 28), (0, 56)], .leaf [(0, 14)], .leaf [(0, 7)], .leaf [(0, 2), (0, 7), (0, 14), (0, 56)]], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 6)], .leaf [(0, 2), (0, 3), (2, 3), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 2), (0, 3), (2, 3), (1, 72)], .leaf [(0, 18)], .leaf [(0, 72)]], .split 3 [.leaf [(0, 9)], .split 7 [.leaf [(0, 14)], .leaf [(0, 7)], .leaf [(0, 2), (0, 7), (0, 14), (2, 63)], .leaf [(0, 2), (0, 24), (0, 56), (1, 63)], .leaf [(0, 7)], .leaf [(0, 21)], .leaf [(0, 2), (0, 14), (0, 24), (0, 28)]], .leaf [(0, 2), (0, 9), (0, 24), (0, 72)]], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (45, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(2, 1), (0, 3), (2, 3), (0, 7)], .leaf [(2, 1), (0, 3), (2, 3), (0, 7)], .leaf [(0, 7)], .leaf [(2, 1), (0, 3), (2, 3), (2, 7)], .leaf [(2, 1), (0, 3), (2, 3), (0, 21)]], .leaf [(1, 72)], .leaf [(2, 1), (0, 3), (2, 3), (0, 18)]], .leaf [(0, 6)], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 36)]], .leaf [(2, 1), (0, 3), (2, 3), (0, 8)], .leaf [(0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(2, 1), (0, 2), (1, 63), (1, 72)], .leaf [(0, 7)], .leaf [(0, 21)], .leaf [(2, 1), (0, 2), (0, 14), (0, 28)], .leaf [(0, 14)], .leaf [(0, 7)], .leaf [(2, 1), (0, 2), (0, 7), (0, 14)]], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 6)], .leaf [(2, 1), (0, 2), (0, 3), (2, 3)]], .split 3 [.leaf [(2, 1), (0, 2), (0, 3), (2, 3)], .split 3 [.leaf [(0, 9)], .leaf [(2, 1), (0, 2), (0, 24), (0, 72)], .leaf [(2, 1), (0, 2), (0, 9), (0, 24)]], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (46, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (1, 63), (1, 72), (1, 84)], .leaf [(0, 7)], .leaf [(0, 21)], .leaf [(0, 1), (0, 7), (2, 7), (0, 28)], .leaf [(0, 14)], .leaf [(0, 7)], .leaf [(0, 1), (0, 7), (0, 14), (0, 56)]], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 24), (0, 72)], .leaf [(0, 18)]]], .split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(1, 63)], .leaf [(0, 14)], .leaf [(0, 7)], .leaf [(0, 1), (0, 3), (0, 7), (0, 14)], .leaf [(0, 1), (0, 3), (0, 21), (0, 42)], .leaf [(0, 7)]], .leaf [(0, 18)], .leaf [(0, 72)]], .split 3 [.leaf [(0, 9)], .split 7 [.leaf [(0, 14)], .leaf [(0, 7)], .leaf [(0, 1), (0, 7), (0, 14), (2, 63)], .leaf [(0, 1), (0, 24), (0, 56), (1, 63)], .leaf [(0, 7)], .leaf [(0, 21)], .leaf [(0, 1), (0, 7), (2, 7), (0, 24)]], .leaf [(0, 1), (0, 9), (0, 24), (0, 72)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (0, 2), (0, 7), (2, 21)], .leaf [(0, 1), (0, 2), (0, 14), (0, 28)], .leaf [(0, 7)], .leaf [(0, 1), (0, 2), (2, 7), (0, 14)], .leaf [(0, 1), (0, 2), (0, 7), (2, 7)]], .leaf [(1, 72)], .split 7 [.leaf [(0, 1), (0, 2), (0, 14), (0, 18)], .leaf [(0, 7)], .leaf [(0, 1), (0, 2), (2, 7), (0, 14)], .leaf [(1, 63)], .leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (0, 2), (0, 7), (0, 18)]]], .leaf [(0, 6)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .leaf [(0, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (46, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (2, 1), (1, 63), (1, 84)], .leaf [(0, 7)], .leaf [(0, 21)], .leaf [(0, 1), (2, 1), (2, 7), (0, 28)], .leaf [(0, 14)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 7), (0, 14)]], .leaf [(1, 72)], .leaf [(0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 3), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (1, 72)], .leaf [(0, 18)], .leaf [(0, 72)]], .split 3 [.leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 24), (0, 72)], .leaf [(0, 1), (2, 1), (0, 24), (0, 72)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7)], .leaf [(0, 1), (2, 1), (0, 2), (0, 14)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 2), (2, 7)], .leaf [(0, 1), (2, 1), (0, 2), (2, 7)]], .leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 2), (0, 18)]], .leaf [(0, 6)], .leaf [(0, 3)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 8)]], .leaf [(0, 4)]]]),
  (47, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (0, 7), (2, 21), (0, 56)], .leaf [(0, 1), (0, 7), (2, 7), (0, 28)], .leaf [(0, 7)], .leaf [(0, 1), (0, 14), (0, 28), (0, 63)], .leaf [(0, 1), (0, 7), (2, 7), (0, 14)]], .leaf [(1, 72)], .split 7 [.leaf [(0, 1), (0, 7), (2, 7), (0, 18)], .leaf [(0, 7)], .leaf [(0, 1), (0, 14), (0, 18), (0, 28)], .leaf [(1, 63)], .leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (0, 7), (0, 18), (2, 21)]]], .leaf [(0, 3)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (0, 8), (0, 18), (1, 72)], .leaf [(0, 1), (0, 8), (0, 24), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .leaf [(0, 2)]]),
  (47, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 7), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 14), (0, 28)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7)]], .leaf [(1, 72)], .split 7 [.leaf [(0, 1), (2, 1), (0, 7), (2, 7)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 14), (0, 18)], .leaf [(1, 63)], .leaf [(1, 56)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 7), (0, 18)]]], .leaf [(0, 3)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24)], .leaf [(0, 3)]]], .leaf [(0, 4)]], .leaf [(0, 2)]]),
  (64, 0, .leaf [(0, 1)]),
  (64, 1, .leaf [(0, 1)]),
  (65, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .split 7 [.leaf [(0, 7), (0, 9), (2, 9), (0, 28)], .leaf [(0, 63)], .leaf [(0, 9), (2, 9), (0, 36), (0, 63)], .leaf [(0, 28)], .leaf [(1, 126)], .leaf [(0, 7), (2, 9), (0, 36), (0, 56)], .leaf [(0, 7), (0, 9), (2, 9), (0, 14)]], .split 7 [.leaf [(0, 7), (0, 9), (0, 18), (0, 56)], .leaf [(0, 7), (0, 9), (0, 14), (2, 21)], .leaf [(0, 7), (0, 18), (0, 28), (0, 72)], .leaf [(1, 84)], .leaf [(0, 9), (0, 18), (0, 63), (0, 72)], .leaf [(0, 28)], .leaf [(0, 7), (2, 7), (0, 9), (0, 18)]]], .split 3 [.leaf [(0, 3), (2, 3), (0, 9), (2, 9)], .leaf [(0, 3), (2, 3), (0, 12), (0, 18)], .leaf [(0, 3), (2, 3), (0, 12), (0, 72)]], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .split 7 [.leaf [(0, 21)], .leaf [(0, 21)], .leaf [(0, 3), (0, 6), (2, 7), (0, 36)], .leaf [(1, 168)], .leaf [(0, 3), (0, 6), (0, 14), (0, 36)], .leaf [(0, 3), (0, 6), (0, 7), (0, 28)], .leaf [(0, 21)]], .leaf [(0, 9)]], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 8), (0, 9), (0, 18), (0, 56)], .leaf [(0, 28)], .leaf [(0, 7), (2, 7), (0, 9), (0, 18)], .leaf [(0, 7), (0, 8), (0, 9), (0, 18)], .leaf [(0, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 7), (0, 8), (0, 18), (0, 28)]], .split 7 [.leaf [(0, 7), (0, 8), (0, 14), (2, 21)], .leaf [(0, 7), (0, 8), (0, 24), (0, 28)], .leaf [(1, 84)], .leaf [(0, 8), (0, 24), (0, 56), (0, 72)], .leaf [(0, 28)], .leaf [(0, 7), (2, 7), (0, 21), (0, 24)], .leaf [(0, 7), (0, 8), (0, 24), (0, 72)]], .leaf [(0, 8), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 3), (2, 3), (0, 8), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 3), (2, 3), (1, 84), (1, 126)], .leaf [(0, 3), (2, 3), (0, 7), (0, 21)], .leaf [(0, 3), (2, 3), (0, 7), (2, 21)], .leaf [(0, 3), (2, 3), (0, 7), (0, 14)], .leaf [(0, 3), (2, 3), (0, 7), (0, 21)], .leaf [(0, 63)], .leaf [(0, 3), (2, 3), (0, 21), (2, 21)]], .leaf [(0, 3), (2, 3), (0, 9), (2, 9)], .split 7 [.leaf [(0, 3), (2, 3), (0, 7), (0, 14)], .leaf [(0, 3), (2, 3), (0, 7), (0, 18)], .leaf [(0, 3), (2, 3), (2, 7), (0, 14)], .leaf [(0, 3), (2, 3), (0, 18), (2, 21)], .leaf [(0, 3), (2, 3), (0, 18), (0, 63)], .leaf [(0, 3), (2, 3), (0, 7), (0, 18)], .leaf [(0, 3), (2, 3), (0, 7), (0, 18)]]], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 21)], .leaf [(0, 21)], .leaf [(0, 21)], .leaf [(0, 3), (0, 4), (0, 6), (2, 7)], .leaf [(0, 3), (0, 4), (0, 6), (0, 7)], .leaf [(0, 3), (0, 4), (0, 6), (0, 14)]], .leaf [(0, 9)], .leaf [(0, 3), (0, 4), (0, 6), (0, 36)]], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 4), (0, 7), (0, 24), (0, 56)], .leaf [(0, 4), (0, 7), (0, 12), (0, 14)], .leaf [(0, 4), (0, 7), (0, 12), (0, 24)], .leaf [(1, 126)], .leaf [(0, 4), (0, 12), (0, 24), (0, 28)], .leaf [(0, 4), (0, 12), (0, 21), (0, 24)]], .leaf [(0, 4), (0, 9), (2, 9), (0, 24)], .leaf [(0, 4), (0, 9), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 4), (0, 8), (0, 9), (0, 18)], .leaf [(0, 4), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 3), (2, 3), (0, 8), (0, 24)], .leaf [(0, 3), (0, 4), (0, 6), (0, 8)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 2), (0, 9), (0, 18), (0, 72)]], .split 3 [.split 7 [.leaf [(0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 2), (0, 6), (0, 7), (2, 7)], .leaf [(0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 2), (0, 6), (0, 12), (2, 21)], .leaf [(1, 126)], .leaf [(0, 42)], .leaf [(0, 14)]], .leaf [(0, 36)], .leaf [(0, 2), (0, 6), (0, 12), (0, 36)]], .leaf [(0, 2), (0, 3), (2, 3), (0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 2), (0, 3), (2, 3), (0, 18)], .leaf [(0, 2), (0, 3), (2, 3), (0, 9)]], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(1, 84)], .leaf [(0, 42)], .leaf [(0, 21)], .leaf [(0, 14)], .leaf [(0, 21)], .leaf [(0, 2), (0, 7), (2, 7), (0, 14)]], .split 7 [.leaf [(0, 21)], .leaf [(0, 2), (0, 7), (2, 7), (0, 14)], .leaf [(1, 84)], .leaf [(1, 84)], .leaf [(0, 42)], .leaf [(0, 21)], .leaf [(0, 14)]], .leaf [(0, 9)]], .leaf [(0, 2), (0, 6), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 2), (0, 4), (0, 18), (0, 36)], .leaf [(0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 2), (0, 3), (2, 3), (0, 4)], .leaf [(0, 12)]], .leaf [(0, 8)]]]]),
  (65, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(2, 1), (0, 9), (2, 9), (0, 36)], .leaf [(2, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(2, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(2, 1), (0, 3), (0, 6), (0, 36)], .leaf [(0, 9)]], .split 3 [.leaf [(2, 1), (0, 8), (0, 9), (0, 18)], .leaf [(2, 1), (0, 8), (0, 24), (0, 72)], .leaf [(2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(2, 1), (0, 3), (2, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(2, 1), (0, 3), (2, 3), (1, 84)], .leaf [(2, 1), (0, 3), (2, 3), (0, 7)], .leaf [(2, 1), (0, 3), (2, 3), (0, 7)], .leaf [(2, 1), (0, 3), (2, 3), (0, 7)], .leaf [(2, 1), (0, 3), (2, 3), (0, 7)], .leaf [(0, 63)], .leaf [(2, 1), (0, 3), (2, 3), (0, 21)]], .leaf [(2, 1), (0, 3), (2, 3), (0, 9)], .leaf [(2, 1), (0, 3), (2, 3), (0, 18)]], .leaf [(2, 1), (0, 3), (0, 4), (0, 6)], .leaf [(2, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(2, 1), (0, 4), (0, 8), (0, 9)], .leaf [(2, 1), (0, 4), (0, 8), (0, 36)]], .leaf [(2, 1), (0, 3), (2, 3), (0, 8)], .leaf [(2, 1), (0, 3), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(2, 1), (0, 2), (0, 9), (0, 18)]], .leaf [(2, 1), (0, 2), (0, 6), (0, 12)], .leaf [(2, 1), (0, 2), (0, 3), (2, 3)]], .split 3 [.leaf [(2, 1), (0, 2), (0, 3), (2, 3)], .split 3 [.leaf [(2, 1), (0, 2), (0, 9), (0, 18)], .leaf [(2, 1), (0, 2), (0, 24), (0, 72)], .leaf [(0, 9)]], .leaf [(2, 1), (0, 2), (0, 6), (0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(2, 1), (0, 2), (0, 4), (0, 18)], .leaf [(2, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(2, 1), (0, 2), (0, 3), (2, 3)], .leaf [(0, 12)]], .leaf [(0, 8)]]]]),
  (66, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 12)], .split 3 [.leaf [(0, 1), (0, 3), (0, 9), (2, 9)], .leaf [(0, 1), (0, 3), (0, 24), (0, 72)], .leaf [(0, 1), (0, 3), (0, 18), (0, 24)]]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 3), (0, 18), (0, 36)], .leaf [(0, 1), (0, 3), (0, 9), (2, 9)]], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(1, 84)], .leaf [(0, 42)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(0, 21)], .leaf [(0, 1), (0, 7), (0, 14), (0, 18)]], .split 7 [.leaf [(0, 21)], .leaf [(0, 1), (0, 7), (0, 14), (0, 24)], .leaf [(1, 84)], .leaf [(1, 84)], .leaf [(0, 42)], .leaf [(0, 21)], .leaf [(0, 7)]], .leaf [(0, 9)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 12)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 12)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 2), (1, 84), (1, 126)], .leaf [(0, 1), (0, 2), (0, 7), (0, 21)], .leaf [(0, 1), (0, 2), (0, 7), (2, 21)], .leaf [(0, 1), (0, 2), (0, 14), (0, 28)], .leaf [(0, 1), (0, 2), (0, 7), (0, 21)], .leaf [(0, 63)], .leaf [(0, 7)]], .leaf [(0, 1), (0, 2), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (0, 2), (0, 14), (0, 18)], .leaf [(0, 1), (0, 2), (0, 7), (0, 18)], .leaf [(0, 1), (0, 2), (2, 7), (0, 18)], .leaf [(0, 7)], .leaf [(0, 1), (0, 2), (0, 18), (1, 84)], .leaf [(0, 1), (0, 2), (0, 7), (0, 18)], .leaf [(0, 1), (0, 2), (0, 7), (0, 18)]]], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(0, 21)], .leaf [(0, 1), (0, 2), (0, 6), (0, 28)], .leaf [(0, 1), (0, 2), (0, 6), (0, 7)], .leaf [(0, 1), (0, 2), (0, 6), (0, 14)]], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 6), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3)]], .split 3 [.leaf [(0, 1), (0, 2), (0, 3), (2, 3)], .leaf [(0, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 2), (0, 3), (2, 3)], .leaf [(0, 1), (0, 2), (0, 4), (0, 12)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 8)]]]]),
  (66, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 1), (2, 1), (0, 3), (0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (0, 18)], .leaf [(0, 1), (2, 1), (0, 3), (0, 9)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 9), (0, 18)], .leaf [(0, 1), (2, 1), (0, 24), (0, 72)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)]]], .split 2 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 1), (2, 1), (0, 3), (0, 4)], .leaf [(0, 12)]], .leaf [(0, 8)]]], .split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (2, 1), (0, 2), (1, 84)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7)], .leaf [(0, 1), (2, 1), (0, 2), (0, 14)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7)], .leaf [(0, 63)], .leaf [(0, 7)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 18)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 6)], .leaf [(0, 1), (2, 1), (0, 2), (0, 3)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 8)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 4)]]]),
  (67, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (1, 84), (1, 126), (1, 168)], .leaf [(0, 1), (0, 7), (0, 21), (0, 28)], .leaf [(0, 1), (0, 7), (2, 21), (0, 56)], .leaf [(0, 1), (0, 7), (2, 7), (0, 28)], .leaf [(0, 1), (0, 7), (0, 21), (2, 21)], .leaf [(0, 63)], .leaf [(0, 7)]], .leaf [(0, 1), (0, 9), (2, 9), (0, 36)], .split 7 [.leaf [(0, 1), (0, 7), (2, 7), (0, 18)], .leaf [(0, 1), (0, 7), (0, 18), (0, 21)], .leaf [(0, 1), (0, 14), (0, 18), (0, 28)], .leaf [(0, 7)], .leaf [(0, 1), (0, 18), (0, 63), (1, 84)], .leaf [(0, 1), (0, 7), (0, 18), (0, 21)], .leaf [(0, 1), (0, 7), (0, 18), (2, 21)]]], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(0, 21)], .leaf [(0, 1), (0, 3), (2, 9), (0, 28)], .leaf [(0, 1), (0, 3), (0, 7), (2, 9)], .leaf [(0, 1), (0, 3), (0, 7), (2, 7)]], .leaf [(0, 9)], .leaf [(0, 1), (0, 3), (0, 36), (0, 72)]], .leaf [(0, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 3), (0, 6), (0, 18)], .leaf [(0, 1), (0, 3), (0, 6), (0, 9)]], .split 3 [.split 7 [.leaf [(0, 7)], .leaf [(0, 1), (0, 8), (0, 18), (0, 63)], .leaf [(0, 1), (0, 7), (0, 8), (0, 18)], .leaf [(0, 1), (0, 7), (0, 18), (2, 21)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8)], .leaf [(0, 1), (0, 7), (0, 8), (0, 18)], .leaf [(0, 1), (0, 8), (0, 14), (0, 18)]], .leaf [(0, 1), (0, 8), (0, 24), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 1), (0, 3), (0, 8), (0, 24)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 3), (2, 9), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 3), (0, 4), (0, 6)], .split 3 [.split 7 [.leaf [(0, 1), (0, 4), (0, 7), (0, 12)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7)], .leaf [(0, 1), (0, 4), (0, 7), (0, 12)], .leaf [(0, 63)], .leaf [(0, 7)], .leaf [(0, 28)], .leaf [(0, 1), (0, 4), (0, 12), (0, 21)]], .leaf [(0, 1), (0, 4), (0, 9), (2, 9)], .leaf [(0, 1), (0, 4), (0, 12), (0, 18)]]], .split 3 [.split 3 [.leaf [(0, 1), (0, 4), (0, 8), (2, 9)], .leaf [(0, 1), (0, 4), (0, 8), (0, 18)], .leaf [(0, 1), (0, 4), (0, 8), (0, 72)]], .leaf [(0, 24)], .leaf [(0, 1), (0, 3), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 9), (2, 9)], .leaf [(0, 1), (0, 2), (0, 9), (0, 72)]], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 1), (0, 2), (0, 7), (0, 12)], .leaf [(0, 56)], .leaf [(0, 1), (0, 2), (0, 12), (0, 21)], .leaf [(0, 28)], .leaf [(0, 7)], .leaf [(0, 252)]], .leaf [(0, 1), (0, 2), (0, 9), (2, 9)], .leaf [(0, 1), (0, 2), (0, 12), (0, 36)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 18), (0, 36)], .leaf [(0, 1), (0, 2), (0, 9), (2, 9)]], .leaf [(0, 6)], .leaf [(0, 1), (0, 2), (0, 12), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 8), (2, 9)], .leaf [(0, 36)], .leaf [(0, 1), (0, 2), (0, 8), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 8), (0, 24)], .leaf [(0, 6)]]]]]),
  (67, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (2, 1), (1, 84), (1, 126)], .leaf [(0, 1), (2, 1), (0, 7), (0, 28)], .leaf [(0, 1), (2, 1), (0, 7), (2, 21)], .leaf [(0, 1), (2, 1), (0, 7), (2, 7)], .leaf [(0, 1), (2, 1), (0, 7), (0, 21)], .leaf [(0, 63)], .leaf [(0, 7)]], .leaf [(0, 1), (2, 1), (0, 9), (2, 9)], .split 7 [.leaf [(0, 1), (2, 1), (0, 7), (2, 7)], .leaf [(0, 1), (2, 1), (0, 7), (0, 18)], .leaf [(0, 1), (2, 1), (0, 14), (0, 18)], .leaf [(0, 7)], .leaf [(0, 1), (2, 1), (0, 18), (0, 63)], .leaf [(0, 1), (2, 1), (0, 7), (0, 18)], .leaf [(0, 1), (2, 1), (0, 7), (0, 18)]]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 3), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (0, 6)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 3), (2, 9)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (0, 4)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12)]], .leaf [(0, 1), (2, 1), (0, 4), (0, 8)]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9)]], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 1), (2, 1), (0, 2), (0, 7)], .leaf [(0, 56)], .leaf [(0, 1), (2, 1), (0, 2), (0, 21)], .leaf [(0, 28)], .leaf [(0, 7)], .leaf [(0, 252)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 9)], .leaf [(0, 1), (2, 1), (0, 2), (0, 36)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 2), (0, 36)], .leaf [(0, 1), (2, 1), (0, 2), (0, 9)]], .leaf [(0, 6)], .leaf [(0, 1), (2, 1), (0, 2), (0, 12)]], .leaf [(0, 1), (2, 1), (0, 2), (0, 8)]]]]),
  (68, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 9), (2, 9), (0, 36)], .split 7 [.leaf [(0, 1), (0, 7), (2, 7), (0, 9)], .leaf [(1, 252)], .leaf [(0, 1), (0, 7), (0, 14), (0, 28)], .leaf [(0, 56)], .leaf [(1, 84)], .leaf [(0, 28)], .leaf [(0, 7)]]], .split 3 [.leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 6)], .split 3 [.split 7 [.leaf [(0, 7)], .leaf [(0, 1), (0, 7), (2, 7), (0, 24)], .leaf [(0, 1), (0, 7), (0, 12), (0, 14)], .leaf [(0, 1), (0, 7), (0, 12), (0, 14)], .leaf [(1, 126)], .leaf [(0, 1), (0, 12), (0, 24), (0, 28)], .leaf [(0, 42)]], .leaf [(0, 1), (0, 9), (2, 9), (0, 24)], .leaf [(0, 36)]]], .split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 7), (2, 7), (2, 9)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8)], .leaf [(1, 126)], .leaf [(0, 42)], .leaf [(0, 7)]], .leaf [(0, 36)], .leaf [(0, 1), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 1), (2, 3), (0, 8), (0, 24)], .leaf [(0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 2), (2, 9), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 1), (0, 2), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (2, 3), (0, 6)], .leaf [(0, 24)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 18)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 1), (0, 2), (2, 3), (0, 4)], .leaf [(0, 1), (0, 2), (0, 4), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 4), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 24)], .leaf [(0, 1), (0, 2), (2, 3), (0, 4)]]]]]),
  (68, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 9), (2, 9), (0, 36)], .split 7 [.leaf [(0, 1), (0, 7), (2, 7), (0, 9)], .leaf [(1, 252)], .leaf [(0, 1), (0, 7), (0, 14), (0, 28)], .leaf [(0, 56)], .leaf [(1, 84)], .leaf [(0, 28)], .leaf [(0, 7)]]], .split 3 [.leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (2, 3), (0, 9), (0, 12)], .leaf [(0, 1), (2, 3), (0, 12), (0, 36)]], .leaf [(0, 6)]], .leaf [(0, 8)]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (2, 3), (0, 9), (2, 9)], .leaf [(0, 1), (2, 3), (0, 9), (0, 18)]], .leaf [(0, 6)], .split 3 [.split 7 [.leaf [(0, 7)], .leaf [(0, 1), (0, 7), (2, 7), (0, 24)], .leaf [(0, 1), (0, 7), (0, 12), (0, 14)], .leaf [(0, 1), (0, 7), (0, 12), (0, 14)], .leaf [(1, 126)], .leaf [(0, 1), (0, 12), (0, 24), (0, 28)], .leaf [(0, 42)]], .leaf [(0, 1), (0, 9), (2, 9), (0, 24)], .leaf [(0, 36)]]], .split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 7), (2, 7), (2, 9)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9)], .leaf [(0, 1), (0, 7), (0, 8), (2, 9)], .leaf [(0, 1), (0, 7), (2, 7), (0, 8)], .leaf [(1, 126)], .leaf [(0, 42)], .leaf [(0, 7)]], .leaf [(0, 36)], .leaf [(0, 1), (0, 8), (0, 36), (0, 72)]], .leaf [(0, 1), (2, 3), (0, 8), (0, 24)], .leaf [(0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 2), (2, 9), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 1), (0, 2), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 2), (2, 3), (0, 6)], .leaf [(0, 24)], .leaf [(0, 1), (0, 2), (0, 6), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 2), (0, 4), (0, 18)], .leaf [(0, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 1), (0, 2), (2, 3), (0, 4)], .leaf [(0, 1), (0, 2), (0, 4), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (0, 2), (0, 4), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (0, 2), (0, 4), (0, 36)]], .leaf [(0, 1), (0, 2), (0, 4), (0, 24)], .leaf [(0, 1), (0, 2), (2, 3), (0, 4)]]]]]),
  (69, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .split 7 [.leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 1), (2, 9), (0, 36), (0, 63)], .leaf [(1, 168)], .leaf [(0, 1), (0, 7), (2, 7), (2, 9)], .leaf [(0, 1), (2, 7), (2, 9), (0, 28)], .leaf [(0, 21)]], .leaf [(0, 9)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 12)], .split 3 [.leaf [(0, 1), (0, 6), (0, 9), (2, 9)], .split 7 [.leaf [(0, 14)], .leaf [(0, 1), (0, 6), (0, 21), (0, 42)], .leaf [(0, 1), (0, 6), (0, 7), (2, 21)], .leaf [(0, 1), (0, 6), (2, 7), (0, 56)], .leaf [(0, 1), (0, 6), (2, 7), (0, 21)], .leaf [(0, 1), (0, 6), (0, 14), (0, 42)], .leaf [(0, 7)]], .leaf [(0, 1), (0, 6), (0, 18), (0, 36)]]], .split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 6), (2, 7), (1, 84)], .leaf [(0, 1), (0, 6), (2, 7), (0, 21)], .leaf [(0, 1), (0, 6), (0, 14), (0, 42)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 1), (0, 6), (0, 21), (0, 42)], .leaf [(0, 1), (0, 6), (0, 7), (2, 21)]], .leaf [(0, 1), (0, 6), (0, 18), (0, 36)], .leaf [(0, 1), (0, 6), (0, 9), (2, 9)]], .leaf [(0, 24)], .leaf [(0, 1), (0, 3), (2, 3), (0, 8)]]], .split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 1), (0, 4), (0, 6), (0, 12)], .split 3 [.split 7 [.leaf [(1, 168)], .leaf [(0, 63)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 1), (0, 4), (0, 24), (0, 28)], .leaf [(0, 1), (0, 4), (0, 21), (0, 24)]], .leaf [(0, 1), (0, 4), (2, 9), (0, 24)], .leaf [(0, 9)]]], .split 3 [.split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 21)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 1), (0, 4), (2, 9), (0, 28)], .leaf [(0, 1), (0, 4), (2, 9), (0, 21)], .leaf [(0, 1), (0, 4), (0, 7), (2, 7)]], .leaf [(0, 9)], .leaf [(0, 1), (0, 4), (0, 36), (0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 24)], .leaf [(0, 1), (0, 4), (0, 6), (0, 12)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (0, 9), (2, 9), (0, 36)], .leaf [(0, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 6)], .leaf [(0, 1), (0, 3), (2, 3), (0, 6)]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 6)], .split 3 [.leaf [(0, 1), (0, 8), (0, 9), (0, 18)], .leaf [(0, 1), (0, 8), (0, 24), (0, 72)], .leaf [(0, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (69, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (2, 1), (2, 9), (0, 36)], .leaf [(0, 9)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .split 3 [.leaf [(0, 1), (2, 1), (0, 6), (0, 9)], .leaf [(0, 1), (2, 1), (0, 6), (0, 72)], .leaf [(0, 1), (2, 1), (0, 6), (0, 18)]]], .split 3 [.split 3 [.split 7 [.leaf [(0, 1), (2, 1), (0, 6), (2, 7)], .leaf [(0, 1), (2, 1), (0, 6), (2, 7)], .leaf [(0, 1), (2, 1), (0, 6), (0, 14)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 1), (2, 1), (0, 6), (0, 21)], .leaf [(0, 1), (2, 1), (0, 6), (0, 7)]], .leaf [(0, 1), (2, 1), (0, 6), (0, 18)], .leaf [(0, 1), (2, 1), (0, 6), (0, 9)]], .leaf [(0, 24)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)]]], .split 2 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 6)], .leaf [(0, 1), (2, 1), (0, 4), (0, 24)]], .split 3 [.split 3 [.leaf [(0, 1), (2, 1), (0, 4), (2, 9)], .leaf [(0, 9)], .leaf [(0, 1), (2, 1), (0, 4), (0, 36)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 6)]]]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(0, 1), (2, 1), (0, 9), (2, 9)], .leaf [(0, 1), (2, 1), (0, 9), (0, 18)]], .leaf [(0, 6)], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)]], .split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 1), (2, 1), (0, 8), (0, 24)], .leaf [(0, 6)]]], .leaf [(0, 4)]]]),
  (70, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .split 7 [.leaf [(1, 126)], .leaf [(1, 84)], .leaf [(0, 63)], .leaf [(0, 7)], .leaf [(0, 7), (2, 7), (0, 9), (2, 9)], .leaf [(0, 7), (2, 9), (0, 36), (0, 56)], .leaf [(0, 7), (0, 9), (2, 9), (2, 21)]], .split 7 [.leaf [(1, 126)], .leaf [(0, 7), (0, 9), (0, 14), (0, 18)], .leaf [(0, 7), (0, 18), (0, 28), (0, 72)], .leaf [(1, 84)], .leaf [(1, 84)], .leaf [(0, 7)], .leaf [(0, 7), (2, 7), (0, 9), (0, 18)]]], .leaf [(0, 3)], .split 3 [.leaf [(0, 3), (0, 6), (0, 9), (0, 18)], .split 7 [.leaf [(1, 126)], .leaf [(0, 42)], .leaf [(0, 7)], .leaf [(0, 3), (0, 6), (2, 7), (0, 24)], .leaf [(0, 3), (0, 6), (0, 7), (0, 21)], .leaf [(0, 3), (0, 6), (0, 14), (0, 24)], .leaf [(0, 3), (0, 6), (0, 7), (0, 24)]], .leaf [(0, 36)]]], .split 3 [.split 3 [.split 7 [.leaf [(0, 3), (0, 6), (2, 7), (1, 126)], .leaf [(0, 3), (0, 6), (0, 7), (0, 21)], .leaf [(0, 3), (0, 6), (0, 14), (0, 42)], .leaf [(0, 3), (0, 6), (0, 7), (0, 28)], .leaf [(1, 126)], .leaf [(0, 42)], .leaf [(0, 7)]], .leaf [(0, 36)], .leaf [(0, 3), (0, 6), (0, 9), (0, 18)]], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 56)], .leaf [(0, 7)], .leaf [(0, 7), (2, 7), (0, 9), (0, 18)], .leaf [(1, 126)], .leaf [(0, 7), (0, 8), (0, 9), (0, 14)], .leaf [(0, 7), (0, 8), (0, 18), (0, 28)]], .split 7 [.leaf [(0, 7), (0, 8), (0, 14), (2, 21)], .leaf [(0, 7), (0, 8), (0, 24), (0, 28)], .leaf [(1, 84)], .leaf [(0, 56)], .leaf [(0, 7)], .leaf [(0, 7), (2, 7), (0, 21), (0, 24)], .leaf [(0, 7), (0, 8), (0, 24), (0, 63)]], .leaf [(0, 8), (0, 9), (2, 9), (0, 24)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .split 7 [.leaf [(0, 14)], .leaf [(1, 84)], .leaf [(0, 2), (0, 9), (0, 63), (2, 63)], .leaf [(0, 2), (0, 7), (0, 9), (0, 28)], .leaf [(0, 2), (2, 7), (0, 21), (2, 21)], .leaf [(1, 126)], .leaf [(0, 7)]], .leaf [(0, 2), (0, 9), (0, 18), (0, 72)]], .split 3 [.split 7 [.leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 2), (0, 6), (0, 7), (0, 12)], .leaf [(0, 2), (0, 6), (0, 12), (2, 21)], .leaf [(0, 2), (0, 6), (0, 12), (0, 28)], .leaf [(0, 2), (0, 6), (2, 7), (0, 12)], .leaf [(0, 2), (0, 6), (0, 12), (0, 14)]], .leaf [(0, 2), (0, 6), (0, 9), (2, 9)], .leaf [(0, 2), (0, 6), (0, 12), (0, 36)]], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 2), (0, 9), (0, 18), (0, 56)], .leaf [(0, 2), (0, 7), (0, 9), (0, 18)], .leaf [(0, 2), (2, 7), (0, 9), (0, 18)], .leaf [(1, 126)], .leaf [(0, 7)], .leaf [(0, 14)]], .split 7 [.leaf [(0, 7)], .leaf [(0, 14)], .leaf [(1, 84)], .leaf [(0, 2), (0, 24), (0, 56), (0, 72)], .leaf [(0, 2), (0, 7), (0, 24), (0, 28)], .leaf [(0, 2), (2, 7), (0, 21), (2, 21)], .leaf [(0, 63)]], .leaf [(0, 2), (0, 9), (0, 24), (0, 72)]], .leaf [(0, 2), (0, 6), (0, 12), (0, 24)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 2), (0, 4), (1, 84), (1, 126)], .leaf [(0, 2), (0, 4), (2, 7), (0, 21)], .leaf [(0, 2), (0, 4), (0, 14), (0, 42)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 2), (0, 4), (0, 7), (0, 14)], .leaf [(0, 2), (0, 4), (2, 21), (0, 56)]], .leaf [(0, 2), (0, 4), (0, 18), (0, 36)], .leaf [(0, 2), (0, 4), (0, 9), (2, 9)]], .leaf [(0, 3)], .leaf [(0, 2), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 2), (0, 4), (0, 7), (0, 8)], .leaf [(0, 2), (0, 4), (0, 8), (0, 63)], .leaf [(0, 2), (0, 4), (0, 8), (0, 42)], .leaf [(0, 2), (0, 4), (2, 7), (0, 21)]], .leaf [(0, 2), (0, 4), (0, 8), (0, 9)], .leaf [(0, 2), (0, 4), (0, 8), (0, 36)]], .split 3 [.leaf [(0, 2), (0, 4), (0, 8), (0, 9)], .leaf [(0, 2), (0, 4), (0, 8), (0, 72)], .leaf [(0, 2), (0, 4), (0, 8), (0, 18)]], .leaf [(0, 3)]]]]]),
  (70, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .leaf [(2, 1), (0, 9), (2, 9), (0, 36)], .leaf [(2, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 3)], .leaf [(2, 1), (0, 3), (0, 6), (0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(2, 1), (0, 3), (0, 6), (2, 7)], .leaf [(2, 1), (0, 3), (0, 6), (0, 7)], .leaf [(2, 1), (0, 3), (0, 6), (0, 14)], .leaf [(2, 1), (0, 3), (0, 6), (0, 7)], .leaf [(1, 126)], .leaf [(0, 42)], .leaf [(0, 7)]], .leaf [(0, 36)], .leaf [(2, 1), (0, 3), (0, 6), (0, 9)]], .split 3 [.leaf [(2, 1), (0, 8), (0, 9), (0, 18)], .leaf [(2, 1), (0, 8), (0, 24), (0, 72)], .leaf [(2, 1), (0, 8), (0, 9), (2, 9)]], .leaf [(0, 3)]]], .leaf [(0, 4)]], .split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .split 7 [.leaf [(0, 14)], .leaf [(1, 84)], .leaf [(2, 1), (0, 2), (0, 9), (0, 63)], .leaf [(2, 1), (0, 2), (0, 7), (0, 9)], .leaf [(2, 1), (0, 2), (2, 7), (0, 21)], .leaf [(1, 126)], .leaf [(0, 7)]], .leaf [(2, 1), (0, 2), (0, 9), (0, 18)]], .leaf [(2, 1), (0, 2), (0, 6), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(2, 1), (0, 2), (0, 9), (0, 18)], .leaf [(2, 1), (0, 2), (0, 24), (0, 72)], .leaf [(2, 1), (0, 2), (0, 9), (0, 24)]], .leaf [(2, 1), (0, 2), (0, 6), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(2, 1), (0, 2), (0, 4), (1, 84)], .leaf [(2, 1), (0, 2), (0, 4), (2, 7)], .leaf [(2, 1), (0, 2), (0, 4), (0, 14)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(2, 1), (0, 2), (0, 4), (0, 7)], .leaf [(2, 1), (0, 2), (0, 4), (2, 21)]], .leaf [(2, 1), (0, 2), (0, 4), (0, 18)], .leaf [(2, 1), (0, 2), (0, 4), (0, 9)]], .leaf [(0, 3)], .leaf [(2, 1), (0, 2), (0, 4), (0, 12)]], .leaf [(2, 1), (0, 2), (0, 4), (0, 8)]]]]),
  (71, 0, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .split 7 [.leaf [(0, 14)], .leaf [(1, 84)], .leaf [(0, 1), (0, 9), (0, 63), (2, 63)], .leaf [(0, 1), (0, 7), (0, 9), (0, 28)], .leaf [(0, 1), (2, 7), (0, 21), (2, 21)], .leaf [(2, 7)], .leaf [(0, 7)]], .leaf [(0, 1), (0, 9), (0, 18), (0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 12)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.split 7 [.leaf [(1, 84)], .leaf [(0, 1), (0, 9), (0, 18), (0, 56)], .leaf [(0, 1), (0, 7), (0, 9), (0, 18)], .leaf [(0, 1), (2, 7), (0, 9), (0, 18)], .leaf [(2, 7)], .leaf [(0, 7)], .leaf [(0, 14)]], .split 7 [.leaf [(0, 7)], .leaf [(0, 14)], .leaf [(1, 84)], .leaf [(0, 1), (0, 24), (0, 56), (0, 72)], .leaf [(0, 1), (0, 7), (0, 24), (0, 28)], .leaf [(0, 1), (2, 7), (0, 21), (2, 21)], .leaf [(2, 7)]], .leaf [(0, 1), (0, 9), (0, 24), (0, 72)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 12)]]], .split 2 [.split 3 [.split 3 [.split 7 [.leaf [(0, 1), (0, 3), (2, 3), (1, 126)], .leaf [(0, 1), (0, 3), (2, 3), (0, 21)], .leaf [(2, 7)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 1), (0, 3), (2, 3), (0, 7)], .leaf [(0, 1), (0, 3), (2, 3), (2, 21)]], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 3)], .leaf [(0, 1), (0, 4), (0, 12), (0, 24)]], .split 3 [.split 3 [.split 7 [.leaf [(2, 7)], .leaf [(0, 7)], .leaf [(0, 14)], .leaf [(0, 1), (0, 4), (0, 7), (0, 8)], .leaf [(0, 1), (0, 4), (0, 8), (0, 63)], .leaf [(0, 1), (0, 4), (0, 8), (0, 42)], .leaf [(0, 1), (0, 4), (2, 7), (0, 21)]], .leaf [(0, 1), (0, 4), (0, 8), (0, 9)], .leaf [(0, 1), (0, 4), (0, 8), (0, 36)]], .split 3 [.leaf [(0, 1), (0, 3), (2, 3), (0, 9)], .leaf [(0, 1), (0, 3), (2, 3), (0, 72)], .leaf [(0, 1), (0, 3), (2, 3), (0, 9)]], .leaf [(0, 3)]]]], .leaf [(0, 2)]]),
  (71, 1, .split 2 [.split 2 [.split 2 [.split 3 [.split 3 [.leaf [(1, 72)], .split 7 [.leaf [(0, 14)], .leaf [(1, 84)], .leaf [(0, 1), (2, 1), (0, 9), (0, 63)], .leaf [(0, 1), (2, 1), (0, 7), (0, 9)], .leaf [(0, 1), (2, 1), (2, 7), (0, 21)], .leaf [(2, 7)], .leaf [(0, 7)]], .leaf [(0, 1), (2, 1), (0, 9), (0, 18)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 3)]], .split 3 [.leaf [(0, 3)], .split 3 [.leaf [(0, 1), (2, 1), (0, 9), (0, 18)], .leaf [(0, 1), (2, 1), (0, 24), (0, 72)], .leaf [(0, 1), (2, 1), (0, 9), (0, 24)]], .leaf [(0, 1), (2, 1), (0, 3), (2, 3)]]], .split 2 [.split 3 [.leaf [(0, 1), (2, 1), (0, 3), (2, 3)], .leaf [(0, 3)], .leaf [(0, 1), (2, 1), (0, 4), (0, 12)]], .leaf [(0, 1), (2, 1), (0, 4), (0, 8)]]], .leaf [(0, 2)]])
]

-- ============================================================================
-- MODULE 4 PART 2: TREE VERIFICATION SOUNDNESS & BRANCH A1/A2 MAIN THEOREMS
-- ============================================================================

private theorem isSmooth235_of_dvd_360 : ∀ a : Nat, 1 ≤ a → a ∣ 360 → IsSmooth [2, 3, 5] a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha hd
    by_cases ha1 : a = 1
    · subst ha1; exact IsSmooth.one
    · obtain ⟨p, hp, hpa⟩ := exists_prime_dvd (by omega : 2 ≤ a)
      have hp360 : p ∣ 2 ^ 3 * 3 ^ 2 * 5 := Nat.dvd_trans hpa hd
      have hpmem : p ∈ [2, 3, 5] := by
        rcases prime_dvd_mul hp hp360 with h23 | h5
        · rcases prime_dvd_mul hp h23 with h2 | h3
          · have hle := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h2)
            have hge := hp.1
            have : p = 2 := by omega
            subst this; simp
          · have hle := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h3)
            have hge := hp.1
            have hnd2 : p ≠ 2 := fun h2 => by subst h2; exact absurd (prime_dvd_pow hp h3) (by decide)
            have : p = 3 := by omega
            subst this; simp
        · have hle := Nat.le_of_dvd (by omega) h5
          have hge := hp.1
          have hnd2 : p ≠ 2 := fun h2 => by subst h2; exact absurd h5 (by decide)
          have hnd3 : p ≠ 3 := fun h3 => by subst h3; exact absurd h5 (by decide)
          have hnd4 : p ≠ 4 := fun h4 => by subst h4; have := hp.2 2 (by decide); omega
          have : p = 5 := by omega
          subst this; simp
      obtain ⟨k, hk⟩ := hpa
      have hk_pos : 1 ≤ k := by
        by_cases h0 : k = 0
        · rw [h0, Nat.mul_zero] at hk; omega
        · omega
      have hk_lt : k < a := by
        have hp2 : 2 ≤ p := hp.1
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp2
        omega
      have hk360 : k ∣ 360 := Nat.dvd_trans ⟨p, by rw [Nat.mul_comm, ← hk]⟩ hd
      rw [hk]
      exact IsSmooth.mul p k hpmem (ih k hk_lt hk_pos hk360)

private theorem isSmooth237_of_dvd_1008 : ∀ a : Nat, 1 ≤ a → a ∣ 1008 → IsSmooth [2, 3, 7] a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha hd
    by_cases ha1 : a = 1
    · subst ha1; exact IsSmooth.one
    · obtain ⟨p, hp, hpa⟩ := exists_prime_dvd (by omega : 2 ≤ a)
      have hp1008 : p ∣ 2 ^ 4 * 3 ^ 2 * 7 := Nat.dvd_trans hpa hd
      have hpmem : p ∈ [2, 3, 7] := by
        rcases prime_dvd_mul hp hp1008 with h23 | h7
        · rcases prime_dvd_mul hp h23 with h2 | h3
          · have hle := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h2)
            have hge := hp.1
            have : p = 2 := by omega
            subst this; simp
          · have hle := Nat.le_of_dvd (by omega) (prime_dvd_pow hp h3)
            have hge := hp.1
            have hnd2 : p ≠ 2 := fun h2 => by subst h2; exact absurd (prime_dvd_pow hp h3) (by decide)
            have : p = 3 := by omega
            subst this; simp
        · have hle := Nat.le_of_dvd (by omega) h7
          have hge := hp.1
          have hnd2 : p ≠ 2 := fun h2 => by subst h2; exact absurd h7 (by decide)
          have hnd3 : p ≠ 3 := fun h3 => by subst h3; exact absurd h7 (by decide)
          have hnd4 : p ≠ 4 := fun h4 => by subst h4; have := hp.2 2 (by decide); omega
          have hnd5 : p ≠ 5 := fun h5 => by subst h5; exact absurd h7 (by decide)
          have hnd6 : p ≠ 6 := fun h6 => by subst h6; have := hp.2 2 (by decide); omega
          have : p = 7 := by omega
          subst this; simp
      obtain ⟨k, hk⟩ := hpa
      have hk_pos : 1 ≤ k := by
        by_cases h0 : k = 0
        · rw [h0, Nat.mul_zero] at hk; omega
        · omega
      have hk_lt : k < a := by
        have hp2 : 2 ≤ p := hp.1
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp2
        omega
      have hk1008 : k ∣ 1008 := Nat.dvd_trans ⟨p, by rw [Nat.mul_comm, ← hk]⟩ hd
      rw [hk]
      exact IsSmooth.mul p k hpmem (ih k hk_lt hk_pos hk1008)

private theorem isSmooth237_of_dvd_504 (a : Nat) (ha : 1 ≤ a) (hd : a ∣ 504) : IsSmooth [2, 3, 7] a :=
  isSmooth237_of_dvd_1008 a ha (Nat.dvd_trans hd ⟨2, rfl⟩)

-- ============================================================================
-- TREE EVALUATORS & CHECKERS
-- ============================================================================

private def evalLargeWit (L j k2 m r : Nat) (w : Nat × Nat) : Option (Bool × Nat × Bool × Nat) :=
  let kind := w.1
  let a := w.2
  if a == 0 || L % a != 0 || m % a != 0 then none
  else if kind == 0 then
    let e := r % a
    if e ≤ 33 + 3 * j then some (false, 1, false, e) else none
  else if kind == 1 then
    let e := a - (r % a)
    if 14 + j ≤ e && e ≤ 59 + 5 * j then some (true, 1, false, e) else none
  else if kind == 2 then
    let rem2 := (2 * r + k2) % a
    if rem2 ≤ 19 + 2 * j + k2 then
      if rem2 ≥ k2 then some (false, 2, false, rem2 - k2)
      else some (false, 2, true, k2 - rem2)
    else none
  else if kind == 3 then
    let rem2 := (2 * r + k2) % a
    let e := a - rem2 + k2
    if 28 + 2 * j ≤ e && e ≤ 71 + 6 * j then some (true, 2, false, e) else none
  else none

private def evalLargeList (L j k2 m r : Nat) : List (Nat × Nat) → Option (List (Bool × Nat × Bool × Nat))
  | [] => some []
  | w :: ws =>
    match evalLargeWit L j k2 m r w, evalLargeList L j k2 m r ws with
    | some ce, some rest => some (ce :: rest)
    | _, _ => none

private def checkLargeTree (L j k2 : Nat) (isA1 : Bool) (m r : Nat) : WTree → Bool
  | .leaf wits =>
    match evalLargeList L j k2 m r wits with
    | none => false
    | some ces =>
      if isA1 then !canCoverDiffA1 ces none none none none
      else !canCoverDiffA2 ces none none none none
  | .split p children =>
    p ≥ 1 && children.length == p &&
    checkChildren L j k2 isA1 (m * p) r m 0 children
where
  checkChildren (L j k2 : Nat) (isA1 : Bool) (mp r m k : Nat) : List WTree → Bool
    | [] => true
    | c :: cs =>
      checkLargeTree L j k2 isA1 mp (r + k * m) c &&
      checkChildren L j k2 isA1 mp r m (k + 1) cs

private def evalSmallWit (L q1 b2 m r : Nat) (w : Nat × Nat) : Option Nat :=
  let kind := w.1
  let a := w.2
  let lim := 4 * q1 - 4
  if a == 0 || L % a != 0 || m % a != 0 then none
  else if kind == 0 then
    let v := q1 + (r % a)
    if 1 ≤ v && v ≤ lim then some v else none
  else if kind == 1 then
    if q1 + (r % a) < a then
      let v := a - q1 - (r % a)
      if 1 ≤ v && v ≤ lim then some v else none
    else none
  else if kind == 2 then
    let q2 := 2 * q1 - b2
    let v := q2 + ((2 * r + b2) % a)
    if 1 ≤ v && v ≤ lim then some v else none
  else if kind == 3 then
    let q2 := 2 * q1 - b2
    if q2 + ((2 * r + b2) % a) < a then
      let v := a - q2 - ((2 * r + b2) % a)
      if 1 ≤ v && v ≤ lim then some v else none
    else none
  else none

private def evalSmallList (L q1 b2 m r : Nat) : List (Nat × Nat) → Option (List Nat)
  | [] => some []
  | w :: ws =>
    match evalSmallWit L q1 b2 m r w, evalSmallList L q1 b2 m r ws with
    | some v, some rest => some (v :: rest)
    | _, _ => none

private def checkSmallTree (L q1 b2 : Nat) (isA1 : Bool) (m r : Nat) : WTree → Bool
  | .leaf wits =>
    match evalSmallList L q1 b2 m r wits with
    | none => false
    | some vs =>
      if isA1 then !canCoverExact4A1 vs 0 0 0 0
      else !canCoverExact3A2 vs 0 0 0
  | .split p children =>
    p ≥ 1 && children.length == p &&
    checkSmallChildren L q1 b2 isA1 (m * p) r m 0 children
where
  checkSmallChildren (L q1 b2 : Nat) (isA1 : Bool) (mp r m k : Nat) : List WTree → Bool
    | [] => true
    | c :: cs =>
      checkSmallTree L q1 b2 isA1 mp (r + k * m) c &&
      checkSmallChildren L q1 b2 isA1 mp r m (k + 1) cs

private def checkSmallSeqA1 : Nat → List (Nat × Nat × WTree) → Bool
  | idx, [] => idx == 78
  | idx, (q, b, t) :: rest =>
    q == 9 + idx / 2 && b == idx % 2 &&
    checkSmallTree 360 q b true 1 0 t &&
    checkSmallSeqA1 (idx + 1) rest

private def checkSmallSeqA2 : Nat → List (Nat × Nat × WTree) → Bool
  | idx, [] => idx == 94
  | idx, (q, b, t) :: rest =>
    let expQ := if idx < 78 then 9 + idx / 2 else 64 + (idx - 78) / 2
    q == expQ && b == idx % 2 &&
    checkSmallTree 504 q b false 1 0 t &&
    checkSmallSeqA2 (idx + 1) rest

-- ============================================================================
-- KERNEL DECIDE CERTIFICATES (ALL 18 CERTIFICATES)
-- ============================================================================

private theorem cert_A1_large_0_0 : checkLargeTree 360 0 0 true 1 0 treeA1Large_0_0 = true := by decide
private theorem cert_A1_large_0_1 : checkLargeTree 360 0 1 true 1 0 treeA1Large_0_1 = true := by decide
private theorem cert_A1_large_1_0 : checkLargeTree 360 1 0 true 1 0 treeA1Large_1_0 = true := by decide
private theorem cert_A1_large_1_1 : checkLargeTree 360 1 1 true 1 0 treeA1Large_1_1 = true := by decide
private theorem cert_A1_large_2_0 : checkLargeTree 360 2 0 true 1 0 treeA1Large_2_0 = true := by decide
private theorem cert_A1_large_2_1 : checkLargeTree 360 2 1 true 1 0 treeA1Large_2_1 = true := by decide
private theorem cert_A1_large_3_0 : checkLargeTree 360 3 0 true 1 0 treeA1Large_3_0 = true := by decide
private theorem cert_A1_large_3_1 : checkLargeTree 360 3 1 true 1 0 treeA1Large_3_1 = true := by decide

private theorem cert_A2_large_0_0 : checkLargeTree 1008 0 0 false 1 0 treeA2Large_0_0 = true := by decide
private theorem cert_A2_large_0_1 : checkLargeTree 1008 0 1 false 1 0 treeA2Large_0_1 = true := by decide
private theorem cert_A2_large_1_0 : checkLargeTree 1008 1 0 false 1 0 treeA2Large_1_0 = true := by decide
private theorem cert_A2_large_1_1 : checkLargeTree 1008 1 1 false 1 0 treeA2Large_1_1 = true := by decide
private theorem cert_A2_large_2_0 : checkLargeTree 1008 2 0 false 1 0 treeA2Large_2_0 = true := by decide
private theorem cert_A2_large_2_1 : checkLargeTree 1008 2 1 false 1 0 treeA2Large_2_1 = true := by decide
private theorem cert_A2_large_3_0 : checkLargeTree 1008 3 0 false 1 0 treeA2Large_3_0 = true := by decide
private theorem cert_A2_large_3_1 : checkLargeTree 1008 3 1 false 1 0 treeA2Large_3_1 = true := by decide

private theorem cert_A1_small : checkSmallSeqA1 0 treesA1Small = true := by decide
private theorem cert_A2_small : checkSmallSeqA2 0 treesA2Small = true := by decide

-- ============================================================================
-- TREE SOUNDNESS: CONNECTING WTree TO LAW I + LAW II
-- ============================================================================

private theorem mod_mul_split {x m p r : Nat} (hm : 1 ≤ m) (hp : 1 ≤ p) (hxm : x % m = r) :
    x % (m * p) = r + ((x / m) % p) * m := by
  have h1 : x = m * (x / m) + r := by rw [← hxm]; exact (Nat.div_add_mod x m).symm
  have h2 : x / m = p * (x / m / p) + (x / m) % p := (Nat.div_add_mod (x / m) p).symm
  have h3 : x = (m * p) * (x / m / p) + (r + ((x / m) % p) * m) := by
    calc x = m * (p * (x / m / p) + (x / m) % p) + r := by rw [← h2]; exact h1
      _ = m * (p * (x / m / p)) + m * ((x / m) % p) + r := by rw [Nat.mul_add]
      _ = (m * p) * (x / m / p) + (r + ((x / m) % p) * m) := by rw [← Nat.mul_assoc, Nat.mul_comm m ((x / m) % p)]; omega
  have hr_lt : r < m := by rw [← hxm]; exact Nat.mod_lt x hm
  have hk_lt : (x / m) % p < p := Nat.mod_lt (x / m) hp
  have hrem_lt : r + ((x / m) % p) * m < m * p := by
    have : ((x / m) % p + 1) * m ≤ p * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p m] at this; omega
  calc x % (m * p) = ((m * p) * (x / m / p) + (r + ((x / m) % p) * m)) % (m * p) := congrArg (· % (m * p)) h3
    _ = (r + ((x / m) % p) * m) % (m * p) := Nat.mul_add_mod _ _ _
    _ = r + ((x / m) % p) * m := Nat.mod_eq_of_lt hrem_lt

private theorem mod_div_mul_mod {X S a : Nat} (hS : 1 ≤ S) (ha : 1 ≤ a) :
    X % (a * S) = ((X / S) % a) * S + X % S := by
  have h := mod_mul_split hS ha (rfl : X % S = X % S)
  rw [Nat.mul_comm S a] at h; omega

private theorem not_coprime_prime_in_4 {m u p1 p2 p3 p4 a1 a2 a3 a4 : Nat}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3) (hp4 : IsPrime p4)
    (hu : u = p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (h1 : 1 ≤ u) (hnc : ¬ Nat.Coprime m u) :
    ∃ p ∈ [p1, p2, p3, p4], p ∣ m := by
  obtain ⟨q, hq, hqm, hqu⟩ := (not_coprime_iff_exists_prime_dvd h1).mp hnc
  rw [hu] at hqu
  rcases prime_dvd_mul hq hqu with h123 | h4
  · rcases prime_dvd_mul hq h123 with h12 | h3
    · rcases prime_dvd_mul hq h12 with h1' | h2'
      · have hd := prime_dvd_pow hq h1'
        have heq : q = p1 := by rcases hp1.2 q hd with h | h; exact absurd h (by have := hq.1; omega); exact h
        exact ⟨p1, by simp, heq ▸ hqm⟩
      · have hd := prime_dvd_pow hq h2'
        have heq : q = p2 := by rcases hp2.2 q hd with h | h; exact absurd h (by have := hq.1; omega); exact h
        exact ⟨p2, by simp, heq ▸ hqm⟩
    · have hd := prime_dvd_pow hq h3
      have heq : q = p3 := by rcases hp3.2 q hd with h | h; exact absurd h (by have := hq.1; omega); exact h
      exact ⟨p3, by simp, heq ▸ hqm⟩
  · have hd := prime_dvd_pow hq h4
    have heq : q = p4 := by rcases hp4.2 q hd with h | h; exact absurd h (by have := hq.1; omega); exact h
    exact ⟨p4, by simp, heq ▸ hqm⟩

private theorem evalLargeWit_sound {u P L S X b2 j k2 m r : Nat}
    {g : Nat → Bool} {gens : List Nat} {w : Nat × Nat} {ce : Bool × Nat × Bool × Nat}
    {p1 p2 p3 p4 a1 a2 a3 a4 : Nat}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3) (hp4 : IsPrime p4)
    (hu_eq : u = p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (hu1 : 1 ≤ u)
    (hvc : ValidColoring u g) (hP : IsMinDirty u g P)
    (hgens : ∀ a ∈ gens, IsStabilizer u g a)
    (hsS : IsSmooth gens S) (hS4 : 4 ≤ S)
    (hsL : ∀ a, 1 ≤ a → a ∣ L → IsSmooth gens a)
    (hX : ((u / P + 1 + X) * P) % (L * S) = u % (L * S))
    (hb2_lt : 2 * u < (2 * (u / P + 1) - b2) * P)
    (hb2_hi : (2 * (u / P + 1) - b2) * P < 2 * u + P)
    (hb2_le1 : b2 ≤ 1)
    (hj_lo : (12 + j) * S ≤ u / P + 1) (hj_hi : u / P + 1 < (13 + j) * S)
    (hk2 : k2 = if S ≤ 2 * (X % S) + b2 then 1 else 0)
    (hxr : (X / S) % m = r)
    (heval : evalLargeWit L j k2 m r w = some ce) :
    ∃ p ∈ [p1, p2, p3, p4], WitDiv (u / P + 1 + X % S) S p ce := by
  let q1 := u / P + 1
  let dS := X % S
  let x := X / S
  let Q := q1 + dS
  have hP_pos : 1 ≤ P := hP.1.1.1
  have hrem_pos : 1 ≤ u % P := by
    by_cases h0 : u % P = 0
    · exfalso
      have hd : P ∣ u := Nat.dvd_of_mod_eq_zero h0
      have h1 : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hd
      rw [hP.1.1.2.2.gcd_eq_one] at h1
      have hP2 := (min_dirty_prime hvc hP).1
      have := Nat.le_of_dvd (by omega) h1; omega
    · omega
  have h4u_gt : (47 + 4 * j) * S * P < 4 * u := by
    have hdm := Nat.div_add_mod u P
    have h1 : (12 + j) * S - 1 ≤ u / P := Nat.sub_le_of_le_add hj_lo
    have h2 : ((12 + j) * S - 1) * P ≤ (u / P) * P := Nat.mul_le_mul_right P h1
    have h3 : (u / P) * P + 1 ≤ u := by rw [Nat.mul_comm]; omega
    have h4 : (48 + 4 * j) * S * P - 4 * P + 4 ≤ 4 * u := by
      have : 4 * (((12 + j) * S - 1) * P) = (48 + 4 * j) * S * P - 4 * P := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub, ← Nat.mul_assoc, ← Nat.mul_assoc]
        have : 4 * (12 + j) = 48 + 4 * j := by omega
        rw [this]
      omega
    have h5 : (47 + 4 * j) * S * P + S * P = (48 + 4 * j) * S * P := by
      have hS1 : (47 + 4 * j) * S + S = (48 + 4 * j) * S := by
        rw [show (47 + 4 * j) * S + S = (47 + 4 * j) * S + 1 * S from by rw [Nat.one_mul], ← Nat.add_mul]
        congr 1; omega
      rw [← Nat.add_mul, hS1]
    have h6 : 4 * P ≤ S * P := Nat.mul_le_mul_right P hS4
    omega
  have hdS_lt : dS < S := Nat.mod_lt X (by omega)
  have hQ_lo : (12 + j) * S ≤ Q := by omega
  have hQ_hi : Q < (14 + j) * S := by
    have hS1 : (13 + j) * S + S = (14 + j) * S := by
      rw [show (13 + j) * S + S = (13 + j) * S + 1 * S from by rw [Nat.one_mul], ← Nat.add_mul]
      congr 1; omega
    dsimp only [Q, q1, dS]; omega
  -- Extract a, kind from heval
  rcases w with ⟨kind, a⟩
  unfold evalLargeWit at heval
  dsimp only at heval
  by_cases hbad : (a == 0 || L % a != 0 || m % a != 0) = true
  · rw [hbad] at heval; simp at heval
  · have hbadf : (a == 0 || L % a != 0 || m % a != 0) = false := by
      cases h : (a == 0 || L % a != 0 || m % a != 0) <;> simp_all
    rw [hbadf] at heval; simp only [Bool.false_eq_true, ite_false] at heval
    obtain ⟨hb1, hma_f⟩ := bool_or_false hbadf
    obtain ⟨ha0_f, hLa_f⟩ := bool_or_false hb1
    have ha_pos : 1 ≤ a := by
      by_cases h0 : a = 0; · subst h0; simp at ha0_f
      · omega
    have haL : a ∣ L := by
      have h0 : L % a = 0 := by
        by_cases h : L % a = 0; · exact h
        · exfalso; have : (L % a == 0) = false := beq_false_of_ne h; simp [bne, this] at hLa_f
      exact Nat.dvd_of_mod_eq_zero h0
    have ham : a ∣ m := by
      have h0 : m % a = 0 := by
        by_cases h : m % a = 0; · exact h
        · exfalso; have : (m % a == 0) = false := beq_false_of_ne h; simp [bne, this] at hma_f
      exact Nat.dvd_of_mod_eq_zero h0
    have hsa : IsSmooth gens (a * S) := isSmooth_mul (hsL a ha_pos haL) hsS
    have haS_pos : 1 ≤ a * S := Nat.mul_pos ha_pos (by omega)
    have haS_dvd : a * S ∣ L * S := Nat.mul_dvd_mul_right haL S
    have hxa : x % a = r % a := by
      rw [← hxr, Nat.mod_mod_of_dvd x ham]
    have h2xa : (2 * x + k2) % a = (2 * r + k2) % a := by
      rw [Nat.add_mod, Nat.mul_mod 2 x a, hxa, ← Nat.mul_mod, ← Nat.add_mod]
    have hX_mod : X % (a * S) = (r % a) * S + dS := by
      rw [mod_div_mul_mod (by omega) ha_pos, hxa]
    -- Helper for 2*X + b2 mod (a*S)
    have ht_lt : 2 * dS + b2 - k2 * S < S := by rw [hk2]; split <;> omega
    have h2X_eq : 2 * X + b2 = (2 * x + k2) * S + (2 * dS + b2 - k2 * S) := by
      have hdm := Nat.div_add_mod X S
      have : k2 * S ≤ 2 * dS + b2 := by rw [hk2]; split <;> omega
      dsimp only [x, dS]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (X / S) S]; omega
    have h2X_mod : (2 * X + b2) % (a * S) = ((2 * r + k2) % a) * S + (2 * dS + b2 - k2 * S) := by
      have hdiv_eq : (2 * X + b2) / S = 2 * x + k2 := by
        rw [h2X_eq, Nat.mul_comm (2 * x + k2) S, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht_lt, Nat.add_zero]
      have hmod_eq : (2 * X + b2) % S = 2 * dS + b2 - k2 * S := by
        rw [h2X_eq, Nat.mul_comm (2 * x + k2) S, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_lt]
      rw [mod_div_mul_mod (by omega) ha_pos, hdiv_eq, hmod_eq, h2xa]
    -- Split on kind
    by_cases hk0 : kind = 0
    · subst hk0; simp only [beq_self_eq_true, ite_true] at heval
      by_cases hle : r % a ≤ 33 + 3 * j
      · simp only [hle, ite_true, Option.some.injEq] at heval
        subst heval
        have hm_eq : q1 + X % (a * S) = Q + (r % a) * S := by rw [hX_mod]; dsimp only [Q]; omega
        have hm_le : q1 + X % (a * S) ≤ (47 + 4 * j) * S := by
          rw [hm_eq]
          have : (r % a) * S ≤ (33 + 3 * j) * S := Nat.mul_le_mul_right S hle
          have : (14 + j) * S + (33 + 3 * j) * S = (47 + 4 * j) * S := by rw [← Nat.add_mul]; congr 1; omega
          omega
        have hm_lt : (q1 + X % (a * S)) * P < 4 * u :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hm_le) h4u_gt
        have hnc := law_I_c1 hvc hP hgens hsa haS_pos haS_dvd hX hm_lt
        obtain ⟨p, hpmem, hpdvd⟩ := not_coprime_prime_in_4 hp1 hp2 hp3 hp4 hu_eq hu1 hnc
        refine ⟨p, hpmem, ?_⟩
        unfold WitDiv signedInt
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨k, hk⟩ := hpdvd
        refine ⟨(k : Int), ?_⟩
        have hnat : q1 + X % (a * S) = p * k := hk
        dsimp only [Q, q1, dS] at hm_eq hnat; omega
      · simp only [hle, ite_false] at heval; cases heval
    · have hk0f : (kind == 0) = false := beq_false_of_ne hk0
      rw [hk0f] at heval; simp only [Bool.false_eq_true, ite_false] at heval
      by_cases hk1 : kind = 1
      · subst hk1; simp only [beq_self_eq_true, ite_true] at heval
        by_cases hrg : 14 + j ≤ a - r % a ∧ a - r % a ≤ 59 + 5 * j
        · have hcond : (decide (14 + j ≤ a - r % a) && decide (a - r % a ≤ 59 + 5 * j)) = true := by
            simp [hrg.1, hrg.2]
          rw [hcond] at heval; simp only [ite_true, Option.some.injEq] at heval
          subst heval
          have hm_eq : a * S - q1 - X % (a * S) = (a - r % a) * S - Q := by
            rw [hX_mod, Nat.sub_mul]; dsimp only [Q]; omega
          have hQ_lt_eS : Q < (a - r % a) * S := by
            have : (14 + j) * S ≤ (a - r % a) * S := Nat.mul_le_mul_right S hrg.1
            omega
          have hm1 : 1 ≤ a * S - q1 - X % (a * S) := by rw [hm_eq]; omega
          have hm_le : a * S - q1 - X % (a * S) ≤ (47 + 4 * j) * S := by
            rw [hm_eq]
            have : (a - r % a) * S ≤ (59 + 5 * j) * S := Nat.mul_le_mul_right S hrg.2
            have : (59 + 5 * j) * S - (12 + j) * S = (47 + 4 * j) * S := by rw [← Nat.sub_mul]; congr 1; omega
            omega
          have hm_lt : (a * S - q1 - X % (a * S)) * P < 4 * u :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hm_le) h4u_gt
          have hnc := law_II_c1 hvc hP hgens hsa haS_pos haS_dvd hX hm1 hm_lt
          obtain ⟨p, hpmem, hpdvd⟩ := not_coprime_prime_in_4 hp1 hp2 hp3 hp4 hu_eq hu1 hnc
          refine ⟨p, hpmem, ?_⟩
          unfold WitDiv signedInt
          simp only [ite_true, Bool.false_eq_true, ite_false]
          obtain ⟨k, hk⟩ := hpdvd
          refine ⟨(k : Int), ?_⟩
          have hnat : a * S - q1 - X % (a * S) = p * k := hk
          dsimp only [Q, q1, dS] at hm_eq hQ_lt_eS hnat; omega
        · have hcond : (decide (14 + j ≤ a - r % a) && decide (a - r % a ≤ 59 + 5 * j)) = false := by
            by_cases h1 : 14 + j ≤ a - r % a
            · have h2 : ¬ (a - r % a ≤ 59 + 5 * j) := fun h2 => hrg ⟨h1, h2⟩
              simp [h1, h2]
            · simp [h1]
          rw [hcond] at heval; simp only [Bool.false_eq_true, ite_false] at heval; cases heval
      · have hk1f : (kind == 1) = false := beq_false_of_ne hk1
        rw [hk1f] at heval; simp only [Bool.false_eq_true, ite_false] at heval
        have hb2_le : b2 ≤ 2 * q1 := by have : 1 ≤ q1 := Nat.succ_le_succ (Nat.zero_le _); omega
        by_cases hk2_eq : kind = 2
        · subst hk2_eq; simp only [beq_self_eq_true, ite_true] at heval
          let rem2 := (2 * r + k2) % a
          by_cases hle : rem2 ≤ 19 + 2 * j + k2
          · have hle' : (2 * r + k2) % a ≤ 19 + 2 * j + k2 := hle
            simp only [hle', ite_true] at heval
            have hk2_le1 : k2 ≤ 1 := by rw [hk2]; split <;> omega
            have hm_int : ((2 * q1 - b2 + (2 * X + b2) % (a * S) : Nat) : Int) =
                (2 : Int) * (Q : Int) + ((rem2 : Int) - (k2 : Int)) * (S : Int) := by
              rw [h2X_mod]
              have hk2S : k2 * S ≤ 2 * dS + b2 := by rw [hk2]; split <;> omega
              have h1 : (2 * q1 - b2 + (rem2 * S + (2 * dS + b2 - k2 * S)) : Nat) + k2 * S =
                  2 * Q + rem2 * S := by dsimp only [Q]; omega
              have h2 : ((rem2 : Int) - (k2 : Int)) * (S : Int) = (rem2 : Int) * (S : Int) - (k2 : Int) * (S : Int) :=
                Int.sub_mul _ _ _
              have h1i : (((2 * q1 - b2 + (rem2 * S + (2 * dS + b2 - k2 * S)) : Nat) + k2 * S : Nat) : Int) =
                  ((2 * Q + rem2 * S : Nat) : Int) := congrArg Nat.cast h1
              simp only [Int.natCast_add, Int.natCast_mul] at h1i
              rw [h2]; dsimp only [rem2] at h1i ⊢; omega
            have hm_le : 2 * q1 - b2 + (2 * X + b2) % (a * S) ≤ (47 + 4 * j) * S := by
              have h1 : 2 * Q < (28 + 2 * j) * S := by
                have h2s : 2 * ((14 + j) * S) = (28 + 2 * j) * S := by rw [← Nat.mul_assoc]; congr 1; omega
                omega
              have h2 : ((rem2 : Int) - (k2 : Int)) * (S : Int) ≤ ((19 + 2 * j : Nat) : Int) * (S : Int) := by
                have : (rem2 : Int) - (k2 : Int) ≤ ((19 + 2 * j : Nat) : Int) := by omega
                exact Int.mul_le_mul_of_nonneg_right this (by omega)
              have h3 : ((28 + 2 * j : Nat) : Int) * (S : Int) + ((19 + 2 * j : Nat) : Int) * (S : Int) =
                  ((47 + 4 * j : Nat) : Int) * (S : Int) := by
                rw [← Int.add_mul]; congr 1; omega
              omega
            have hm_lt : (2 * q1 - b2 + (2 * X + b2) % (a * S)) * P < 4 * u :=
              Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hm_le) h4u_gt
            have hnc := law_I_c2 hvc hP hgens hsa haS_pos haS_dvd hX hb2_lt hb2_hi hb2_le hm_lt
            obtain ⟨p, hpmem, hpdvd⟩ := not_coprime_prime_in_4 hp1 hp2 hp3 hp4 hu_eq hu1 hnc
            refine ⟨p, hpmem, ?_⟩
            by_cases hge : (2 * r + k2) % a ≥ k2
            · simp only [hge, ite_true, Option.some.injEq] at heval
              subst heval
              unfold WitDiv signedInt
              simp only [Bool.false_eq_true, ite_false]
              obtain ⟨k, hk⟩ := hpdvd
              refine ⟨(k : Int), ?_⟩
              have hnat : 2 * q1 - b2 + (2 * X + b2) % (a * S) = p * k := hk
              have heq2 : (((2 * r + k2) % a - k2 : Nat) : Int) = (rem2 : Int) - (k2 : Int) := by dsimp only [rem2]; omega
              rw [heq2]; dsimp only [Q, q1, dS] at hm_int hnat; omega
            · simp only [hge, ite_false, Option.some.injEq] at heval
              subst heval
              unfold WitDiv signedInt
              simp only [Bool.false_eq_true, ite_false, ite_true]
              obtain ⟨k, hk⟩ := hpdvd
              refine ⟨(k : Int), ?_⟩
              have hnat : 2 * q1 - b2 + (2 * X + b2) % (a * S) = p * k := hk
              have heq2 : -((k2 - (2 * r + k2) % a : Nat) : Int) = (rem2 : Int) - (k2 : Int) := by dsimp only [rem2]; omega
              rw [heq2]; dsimp only [Q, q1, dS] at hm_int hnat; omega
          · have hle' : ¬ ((2 * r + k2) % a ≤ 19 + 2 * j + k2) := hle
            simp only [hle', ite_false] at heval; cases heval
        · have hk2f : (kind == 2) = false := beq_false_of_ne hk2_eq
          rw [hk2f] at heval; simp only [Bool.false_eq_true, ite_false] at heval
          by_cases hk3_eq : kind = 3
          · subst hk3_eq; simp only [beq_self_eq_true, ite_true] at heval
            let rem2 := (2 * r + k2) % a
            let e := a - rem2 + k2
            by_cases hrg : 28 + 2 * j ≤ e ∧ e ≤ 71 + 6 * j
            · have hcond : (decide (28 + 2 * j ≤ e) && decide (e ≤ 71 + 6 * j)) = true := by
                simp [hrg.1, hrg.2]
              rw [hcond] at heval; simp only [ite_true, Option.some.injEq] at heval
              subst heval
              have hrem2_lt : rem2 < a := Nat.mod_lt _ ha_pos
              have hk2S : k2 * S ≤ 2 * dS + b2 := by rw [hk2]; split <;> omega
              have hsum_eq : 2 * q1 - b2 + (2 * X + b2) % (a * S) + e * S = a * S + 2 * Q := by
                rw [h2X_mod]
                have he_S : e * S = a * S - rem2 * S + k2 * S := by
                  dsimp only [e]; rw [Nat.add_mul, Nat.sub_mul]
                have hrem_le : rem2 * S ≤ a * S := Nat.mul_le_mul_right S (by omega)
                dsimp only [Q, rem2] at he_S hrem_le ⊢; omega
              have h2Q_lt_eS : 2 * Q < e * S := by
                have h1 : (28 + 2 * j) * S ≤ e * S := Nat.mul_le_mul_right S hrg.1
                have h2 : 2 * ((14 + j) * S) = (28 + 2 * j) * S := by rw [← Nat.mul_assoc]; congr 1; omega
                omega
              have hm_eq : a * S - (2 * q1 - b2) - (2 * X + b2) % (a * S) = e * S - 2 * Q := by omega
              have hm1 : 1 ≤ a * S - (2 * q1 - b2) - (2 * X + b2) % (a * S) := by rw [hm_eq]; omega
              have hm_le : a * S - (2 * q1 - b2) - (2 * X + b2) % (a * S) ≤ (47 + 4 * j) * S := by
                rw [hm_eq]
                have h1 : e * S ≤ (71 + 6 * j) * S := Nat.mul_le_mul_right S hrg.2
                have h2 : 2 * ((12 + j) * S) = (24 + 2 * j) * S := by rw [← Nat.mul_assoc]; congr 1; omega
                have h3 : (71 + 6 * j) * S - (24 + 2 * j) * S = (47 + 4 * j) * S := by rw [← Nat.sub_mul]; congr 1; omega
                omega
              have hm_lt : (a * S - (2 * q1 - b2) - (2 * X + b2) % (a * S)) * P < 4 * u :=
                Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hm_le) h4u_gt
              have hnc := law_II_c2 hvc hP hgens hsa haS_pos haS_dvd hX hb2_lt hb2_le hm1 hm_lt
              obtain ⟨p, hpmem, hpdvd⟩ := not_coprime_prime_in_4 hp1 hp2 hp3 hp4 hu_eq hu1 hnc
              refine ⟨p, hpmem, ?_⟩
              unfold WitDiv signedInt
              simp only [ite_true, Bool.false_eq_true, ite_false]
              obtain ⟨k, hk⟩ := hpdvd
              refine ⟨(k : Int), ?_⟩
              have hnat : a * S - (2 * q1 - b2) - (2 * X + b2) % (a * S) = p * k := hk
              dsimp only [Q, q1, dS, e, rem2] at hm_eq h2Q_lt_eS hnat; omega
            · have hcond : (decide (28 + 2 * j ≤ e) && decide (e ≤ 71 + 6 * j)) = false := by
                by_cases h1 : 28 + 2 * j ≤ e
                · have h2 : ¬ (e ≤ 71 + 6 * j) := fun h2 => hrg ⟨h1, h2⟩
                  simp [h1, h2]
                · simp [h1]
              rw [hcond] at heval; simp only [Bool.false_eq_true, ite_false] at heval; cases heval
          · have hk3f : (kind == 3) = false := beq_false_of_ne hk3_eq
            rw [hk3f] at heval; simp at heval

private theorem evalLargeList_sound {L j k2 m r : Nat}
    {P_prop : (Bool × Nat × Bool × Nat) → Prop}
    (hw : ∀ w ce, evalLargeWit L j k2 m r w = some ce → P_prop ce) :
    ∀ (wits : List (Nat × Nat)) (ces : List (Bool × Nat × Bool × Nat)),
      evalLargeList L j k2 m r wits = some ces → ∀ ce ∈ ces, P_prop ce
  | [], _, heq, ce, hmem => by
    simp [evalLargeList] at heq; subst heq; simp at hmem
  | w :: ws, ces, heq, ce, hmem => by
    unfold evalLargeList at heq
    cases h1 : evalLargeWit L j k2 m r w with
    | none => rw [h1] at heq; simp at heq
    | some ce0 =>
      cases h2 : evalLargeList L j k2 m r ws with
      | none => rw [h1, h2] at heq; simp at heq
      | some rest =>
        rw [h1, h2] at heq; simp only [Option.some.injEq] at heq
        subst heq
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact hw w ce h1
        · exact evalLargeList_sound hw ws rest h2 ce hmem'

mutual
private theorem checkLargeTree_get {L j k2 : Nat} {isA1 : Bool} :
    ∀ (t : WTree) (m r x : Nat),
      1 ≤ m → x % m = r → checkLargeTree L j k2 isA1 m r t = true →
      ∃ (m' r' : Nat) (ces : List (Bool × Nat × Bool × Nat)) (wits : List (Nat × Nat)),
        x % m' = r' ∧ evalLargeList L j k2 m' r' wits = some ces ∧
        (if isA1 then canCoverDiffA1 ces none none none none = false
         else canCoverDiffA2 ces none none none none = false)
  | .leaf wits, m, r, x, _, hxm, hchk => by
    unfold checkLargeTree at hchk
    cases he : evalLargeList L j k2 m r wits with
    | none => rw [he] at hchk; simp at hchk
    | some ces =>
      rw [he] at hchk
      refine ⟨m, r, ces, wits, hxm, he, ?_⟩
      cases isA1 <;> simp_all
  | .split p children, m, r, x, hm, hxm, hchk => by
    unfold checkLargeTree at hchk
    have hsplit : (decide (p ≥ 1) && (children.length == p)) = true ∧
        checkLargeTree.checkChildren L j k2 isA1 (m * p) r m 0 children = true := by
      cases h1 : (decide (p ≥ 1) && (children.length == p)) <;>
        cases h2 : checkLargeTree.checkChildren L j k2 isA1 (m * p) r m 0 children <;> simp_all
    have hp1 : 1 ≤ p := by cases h1 : decide (p ≥ 1) <;> simp_all
    have hlen : children.length = p := by
      have : (children.length == p) = true := by cases h1 : (children.length == p) <;> simp_all
      simpa using this
    exact checkLargeChildren_get children (m * p) r m 0 ((x / m) % p) x (Nat.mul_pos hm hp1)
      (by rw [Nat.zero_add]; exact mod_mul_split hm hp1 hxm) hsplit.2 (by rw [hlen]; exact Nat.mod_lt _ hp1)

private theorem checkLargeChildren_get {L j k2 : Nat} {isA1 : Bool} :
    ∀ (cs : List WTree) (mp r m k j_off x : Nat),
      1 ≤ mp → x % mp = r + (k + j_off) * m →
      checkLargeTree.checkChildren L j k2 isA1 mp r m k cs = true →
      j_off < cs.length →
      ∃ (m' r' : Nat) (ces : List (Bool × Nat × Bool × Nat)) (wits : List (Nat × Nat)),
        x % m' = r' ∧ evalLargeList L j k2 m' r' wits = some ces ∧
        (if isA1 then canCoverDiffA1 ces none none none none = false
         else canCoverDiffA2 ces none none none none = false)
  | [], _, _, _, _, _, _, _, _, _, hlt => by simp at hlt
  | c :: cs, mp, r, m, k, j_off, x, hmp, hxm, hcc, hlt => by
    unfold checkLargeTree.checkChildren at hcc
    have hboth : checkLargeTree L j k2 isA1 mp (r + k * m) c = true ∧
        checkLargeTree.checkChildren L j k2 isA1 mp r m (k + 1) cs = true := by
      cases h1 : checkLargeTree L j k2 isA1 mp (r + k * m) c <;>
        cases h2 : checkLargeTree.checkChildren L j k2 isA1 mp r m (k + 1) cs <;> simp_all
    cases j_off with
    | zero =>
      rw [Nat.add_zero] at hxm
      exact checkLargeTree_get c mp (r + k * m) x hmp hxm hboth.1
    | succ j' =>
      have hxm' : x % mp = r + (k + 1 + j') * m := by
        have : k + (j' + 1) = k + 1 + j' := by omega
        rwa [← this]
      exact checkLargeChildren_get cs mp r m (k + 1) j' x hmp hxm' hboth.2 (by simp at hlt; omega)
end

private theorem evalSmallWit_sound {u P L X b2 m r : Nat}
    {g : Nat → Bool} {gens : List Nat} {w : Nat × Nat} {v : Nat}
    {p1 p2 p3 p4 a1 a2 a3 a4 : Nat}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3) (hp4 : IsPrime p4)
    (hu_eq : u = p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (hu1 : 1 ≤ u)
    (hvc : ValidColoring u g) (hP : IsMinDirty u g P)
    (hgens : ∀ a ∈ gens, IsStabilizer u g a)
    (hsL : ∀ a, 1 ≤ a → a ∣ L → IsSmooth gens a)
    (hX : ((u / P + 1 + X) * P) % L = u % L)
    (hb2_lt : 2 * u < (2 * (u / P + 1) - b2) * P)
    (hb2_hi : (2 * (u / P + 1) - b2) * P < 2 * u + P)
    (hb2_le1 : b2 ≤ 1)
    (hxr : X % m = r)
    (heval : evalSmallWit L (u / P + 1) b2 m r w = some v) :
    1 ≤ v ∧ ∃ p ∈ [p1, p2, p3, p4], p ∣ v := by
  let q1 := u / P + 1
  have hP_pos : 1 ≤ P := hP.1.1.1
  have hrem_pos : 1 ≤ u % P := by
    by_cases h0 : u % P = 0
    · exfalso
      have hd : P ∣ u := Nat.dvd_of_mod_eq_zero h0
      have h1 : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hd
      rw [hP.1.1.2.2.gcd_eq_one] at h1
      have hP2 := (min_dirty_prime hvc hP).1
      have := Nat.le_of_dvd (by omega) h1; omega
    · omega
  have h4u_gt : (4 * q1 - 4) * P < 4 * u := by
    have hdm := Nat.div_add_mod u P
    have h1 : (4 * q1 - 4) * P = 4 * ((u / P) * P) := by
      have : 4 * q1 - 4 = 4 * (u / P) := by dsimp only [q1]; omega
      rw [this, Nat.mul_assoc]
    have h2 : (u / P) * P + 1 ≤ u := by rw [Nat.mul_comm]; omega
    omega
  rcases w with ⟨kind, a⟩
  unfold evalSmallWit at heval
  dsimp only at heval
  by_cases hbad : (a == 0 || L % a != 0 || m % a != 0) = true
  · rw [hbad] at heval; simp at heval
  · have hbadf : (a == 0 || L % a != 0 || m % a != 0) = false := by
      cases h : (a == 0 || L % a != 0 || m % a != 0) <;> simp_all
    rw [hbadf] at heval; simp only [Bool.false_eq_true, ite_false] at heval
    obtain ⟨hb1, hma_f⟩ := bool_or_false hbadf
    obtain ⟨ha0_f, hLa_f⟩ := bool_or_false hb1
    have ha_pos : 1 ≤ a := by
      by_cases h0 : a = 0; · subst h0; simp at ha0_f
      · omega
    have haL : a ∣ L := by
      have h0 : L % a = 0 := by
        by_cases h : L % a = 0; · exact h
        · exfalso; have : (L % a == 0) = false := beq_false_of_ne h; simp [bne, this] at hLa_f
      exact Nat.dvd_of_mod_eq_zero h0
    have ham : a ∣ m := by
      have h0 : m % a = 0 := by
        by_cases h : m % a = 0; · exact h
        · exfalso; have : (m % a == 0) = false := beq_false_of_ne h; simp [bne, this] at hma_f
      exact Nat.dvd_of_mod_eq_zero h0
    have hsa : IsSmooth gens a := hsL a ha_pos haL
    have hxa : X % a = r % a := by rw [← hxr, Nat.mod_mod_of_dvd X ham]
    have h2xa : (2 * X + b2) % a = (2 * r + b2) % a := by
      rw [Nat.add_mod, Nat.mul_mod 2 X a, hxa, ← Nat.mul_mod, ← Nat.add_mod]
    have hb2_le : b2 ≤ 2 * q1 := by have : 1 ≤ q1 := Nat.succ_le_succ (Nat.zero_le _); omega
    by_cases hk0 : kind = 0
    · subst hk0; simp only [beq_self_eq_true, ite_true] at heval
      by_cases hrg : 1 ≤ q1 + r % a ∧ q1 + r % a ≤ 4 * q1 - 4
      · have hcond : (decide (1 ≤ q1 + r % a) && decide (q1 + r % a ≤ 4 * q1 - 4)) = true := by
          simp [hrg.1, hrg.2]
        rw [hcond] at heval; simp only [ite_true, Option.some.injEq] at heval
        subst heval
        have hm_lt : (q1 + X % a) * P < 4 * u := by
          rw [hxa]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hrg.2) h4u_gt
        have hnc := law_I_c1 hvc hP hgens hsa ha_pos haL hX hm_lt
        rw [hxa] at hnc
        exact ⟨hrg.1, not_coprime_prime_in_4 hp1 hp2 hp3 hp4 hu_eq hu1 hnc⟩
      · have hcond : (decide (1 ≤ q1 + r % a) && decide (q1 + r % a ≤ 4 * q1 - 4)) = false := by
          by_cases h1 : 1 ≤ q1 + r % a
          · have h2 : ¬ (q1 + r % a ≤ 4 * q1 - 4) := fun h2 => hrg ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
        rw [hcond] at heval; simp only [Bool.false_eq_true, ite_false] at heval; cases heval
    · have hk0f : (kind == 0) = false := beq_false_of_ne hk0
      rw [hk0f] at heval; simp only [Bool.false_eq_true, ite_false] at heval
      by_cases hk1 : kind = 1
      · subst hk1; simp only [beq_self_eq_true, ite_true] at heval
        by_cases hlt_a : q1 + r % a < a
        · have hlt_a' : u / P + 1 + r % a < a := hlt_a
          simp only [hlt_a', ite_true] at heval
          by_cases hrg : 1 ≤ a - q1 - r % a ∧ a - q1 - r % a ≤ 4 * q1 - 4
          · have hcond : (decide (1 ≤ a - q1 - r % a) && decide (a - q1 - r % a ≤ 4 * q1 - 4)) = true := by
              simp [hrg.1, hrg.2]
            rw [hcond] at heval; simp only [ite_true, Option.some.injEq] at heval
            subst heval
            have hm1 : 1 ≤ a - q1 - X % a := by rw [hxa]; exact hrg.1
            have hm_lt : (a - q1 - X % a) * P < 4 * u := by
              rw [hxa]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hrg.2) h4u_gt
            have hnc := law_II_c1 hvc hP hgens hsa ha_pos haL hX hm1 hm_lt
            rw [hxa] at hnc
            exact ⟨hrg.1, not_coprime_prime_in_4 hp1 hp2 hp3 hp4 hu_eq hu1 hnc⟩
          · have hcond : (decide (1 ≤ a - q1 - r % a) && decide (a - q1 - r % a ≤ 4 * q1 - 4)) = false := by
              by_cases h1 : 1 ≤ a - q1 - r % a
              · have h2 : ¬ (a - q1 - r % a ≤ 4 * q1 - 4) := fun h2 => hrg ⟨h1, h2⟩
                simp [h1, h2]
              · simp [h1]
            rw [hcond] at heval; simp only [Bool.false_eq_true, ite_false] at heval; cases heval
        · have hlt_a' : ¬ (u / P + 1 + r % a < a) := hlt_a; simp only [hlt_a', ite_false] at heval; cases heval
      · have hk1f : (kind == 1) = false := beq_false_of_ne hk1
        rw [hk1f] at heval; simp only [Bool.false_eq_true, ite_false] at heval
        by_cases hk2 : kind = 2
        · subst hk2; simp only [beq_self_eq_true, ite_true] at heval
          let v0 := 2 * q1 - b2 + (2 * r + b2) % a
          by_cases hrg : 1 ≤ v0 ∧ v0 ≤ 4 * q1 - 4
          · have hcond : (decide (1 ≤ v0) && decide (v0 ≤ 4 * q1 - 4)) = true := by simp [hrg.1, hrg.2]
            rw [hcond] at heval; simp only [ite_true, Option.some.injEq] at heval
            subst heval
            have hm_lt : (2 * q1 - b2 + (2 * X + b2) % a) * P < 4 * u := by
              rw [h2xa]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hrg.2) h4u_gt
            have hnc := law_I_c2 hvc hP hgens hsa ha_pos haL hX hb2_lt hb2_hi hb2_le hm_lt
            rw [h2xa] at hnc
            exact ⟨hrg.1, not_coprime_prime_in_4 hp1 hp2 hp3 hp4 hu_eq hu1 hnc⟩
          · have hcond : (decide (1 ≤ v0) && decide (v0 ≤ 4 * q1 - 4)) = false := by
              by_cases h1 : 1 ≤ v0
              · have h2 : ¬ (v0 ≤ 4 * q1 - 4) := fun h2 => hrg ⟨h1, h2⟩
                simp [h1, h2]
              · simp [h1]
            rw [hcond] at heval; simp only [Bool.false_eq_true, ite_false] at heval; cases heval
        · have hk2f : (kind == 2) = false := beq_false_of_ne hk2
          rw [hk2f] at heval; simp only [Bool.false_eq_true, ite_false] at heval
          by_cases hk3 : kind = 3
          · subst hk3; simp only [beq_self_eq_true, ite_true] at heval
            let q2 := 2 * q1 - b2
            by_cases hlt_a : q2 + (2 * r + b2) % a < a
            · have hlt_a' : 2 * (u / P + 1) - b2 + (2 * r + b2) % a < a := hlt_a
              simp only [hlt_a', ite_true] at heval
              let v0 := a - q2 - (2 * r + b2) % a
              by_cases hrg : 1 ≤ v0 ∧ v0 ≤ 4 * q1 - 4
              · have hcond : (decide (1 ≤ v0) && decide (v0 ≤ 4 * q1 - 4)) = true := by simp [hrg.1, hrg.2]
                rw [hcond] at heval; simp only [ite_true, Option.some.injEq] at heval
                subst heval
                have hm1 : 1 ≤ a - q2 - (2 * X + b2) % a := by rw [h2xa]; exact hrg.1
                have hm_lt : (a - q2 - (2 * X + b2) % a) * P < 4 * u := by
                  rw [h2xa]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hrg.2) h4u_gt
                have hnc := law_II_c2 hvc hP hgens hsa ha_pos haL hX hb2_lt hb2_le hm1 hm_lt
                rw [h2xa] at hnc
                exact ⟨hrg.1, not_coprime_prime_in_4 hp1 hp2 hp3 hp4 hu_eq hu1 hnc⟩
              · have hcond : (decide (1 ≤ v0) && decide (v0 ≤ 4 * q1 - 4)) = false := by
                  by_cases h1 : 1 ≤ v0
                  · have h2 : ¬ (v0 ≤ 4 * q1 - 4) := fun h2 => hrg ⟨h1, h2⟩
                    simp [h1, h2]
                  · simp [h1]
                rw [hcond] at heval; simp only [Bool.false_eq_true, ite_false] at heval; cases heval
            · have hlt_a' : ¬ (2 * (u / P + 1) - b2 + (2 * r + b2) % a < a) := hlt_a; simp only [hlt_a', ite_false] at heval; cases heval
          · have hk3f : (kind == 3) = false := beq_false_of_ne hk3
            rw [hk3f] at heval; simp at heval

private theorem evalSmallList_sound {L q1 b2 m r : Nat} {P_prop : Nat → Prop}
    (hw : ∀ w v, evalSmallWit L q1 b2 m r w = some v → P_prop v) :
    ∀ (wits : List (Nat × Nat)) (vs : List Nat),
      evalSmallList L q1 b2 m r wits = some vs → ∀ v ∈ vs, P_prop v
  | [], _, heq, v, hmem => by
    simp [evalSmallList] at heq; subst heq; simp at hmem
  | w :: ws, vs, heq, v, hmem => by
    unfold evalSmallList at heq
    cases h1 : evalSmallWit L q1 b2 m r w with
    | none => rw [h1] at heq; simp at heq
    | some v0 =>
      cases h2 : evalSmallList L q1 b2 m r ws with
      | none => rw [h1, h2] at heq; simp at heq
      | some rest =>
        rw [h1, h2] at heq; simp only [Option.some.injEq] at heq
        subst heq
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact hw w v h1
        · exact evalSmallList_sound hw ws rest h2 v hmem'

mutual
private theorem checkSmallTree_get {L q1 b2 : Nat} {isA1 : Bool} :
    ∀ (t : WTree) (m r x : Nat),
      1 ≤ m → x % m = r → checkSmallTree L q1 b2 isA1 m r t = true →
      ∃ (m' r' : Nat) (vs : List Nat) (wits : List (Nat × Nat)),
        x % m' = r' ∧ evalSmallList L q1 b2 m' r' wits = some vs ∧
        (if isA1 then canCoverExact4A1 vs 0 0 0 0 = false
         else canCoverExact3A2 vs 0 0 0 = false)
  | .leaf wits, m, r, x, _, hxm, hchk => by
    unfold checkSmallTree at hchk
    cases he : evalSmallList L q1 b2 m r wits with
    | none => rw [he] at hchk; simp at hchk
    | some vs =>
      rw [he] at hchk
      refine ⟨m, r, vs, wits, hxm, he, ?_⟩
      cases isA1 <;> simp_all
  | .split p children, m, r, x, hm, hxm, hchk => by
    unfold checkSmallTree at hchk
    have hsplit : (decide (p ≥ 1) && (children.length == p)) = true ∧
        checkSmallTree.checkSmallChildren L q1 b2 isA1 (m * p) r m 0 children = true := by
      cases h1 : (decide (p ≥ 1) && (children.length == p)) <;>
        cases h2 : checkSmallTree.checkSmallChildren L q1 b2 isA1 (m * p) r m 0 children <;> simp_all
    have hp1 : 1 ≤ p := by cases h1 : decide (p ≥ 1) <;> simp_all
    have hlen : children.length = p := by
      have : (children.length == p) = true := by cases h1 : (children.length == p) <;> simp_all
      simpa using this
    exact checkSmallChildren_get children (m * p) r m 0 ((x / m) % p) x (Nat.mul_pos hm hp1)
      (by rw [Nat.zero_add]; exact mod_mul_split hm hp1 hxm) hsplit.2 (by rw [hlen]; exact Nat.mod_lt _ hp1)

private theorem checkSmallChildren_get {L q1 b2 : Nat} {isA1 : Bool} :
    ∀ (cs : List WTree) (mp r m k j_off x : Nat),
      1 ≤ mp → x % mp = r + (k + j_off) * m →
      checkSmallTree.checkSmallChildren L q1 b2 isA1 mp r m k cs = true →
      j_off < cs.length →
      ∃ (m' r' : Nat) (vs : List Nat) (wits : List (Nat × Nat)),
        x % m' = r' ∧ evalSmallList L q1 b2 m' r' wits = some vs ∧
        (if isA1 then canCoverExact4A1 vs 0 0 0 0 = false
         else canCoverExact3A2 vs 0 0 0 = false)
  | [], _, _, _, _, _, _, _, _, _, hlt => by simp at hlt
  | c :: cs, mp, r, m, k, j_off, x, hmp, hxm, hcc, hlt => by
    unfold checkSmallTree.checkSmallChildren at hcc
    have hboth : checkSmallTree L q1 b2 isA1 mp (r + k * m) c = true ∧
        checkSmallTree.checkSmallChildren L q1 b2 isA1 mp r m (k + 1) cs = true := by
      cases h1 : checkSmallTree L q1 b2 isA1 mp (r + k * m) c <;>
        cases h2 : checkSmallTree.checkSmallChildren L q1 b2 isA1 mp r m (k + 1) cs <;> simp_all
    cases j_off with
    | zero =>
      rw [Nat.add_zero] at hxm
      exact checkSmallTree_get c mp (r + k * m) x hmp hxm hboth.1
    | succ j' =>
      have hxm' : x % mp = r + (k + 1 + j') * m := by
        have : k + (j' + 1) = k + 1 + j' := by omega
        rwa [← this]
      exact checkSmallChildren_get cs mp r m (k + 1) j' x hmp hxm' hboth.2 (by simp at hlt; omega)
end

private theorem checkSmallSeqA1_get :
    ∀ (tbl : List (Nat × Nat × WTree)) (idx target : Nat),
      checkSmallSeqA1 idx tbl = true → idx ≤ target → target < 78 →
      ∃ t, checkSmallTree 360 (9 + target / 2) (target % 2) true 1 0 t = true
  | [], idx, target, hchk, hle, hlt => by
    unfold checkSmallSeqA1 at hchk
    have : idx = 78 := by simpa using hchk
    omega
  | (q, b, t) :: rest, idx, target, hchk, hle, hlt => by
    unfold checkSmallSeqA1 at hchk
    have hall : (q == 9 + idx / 2) = true ∧ (b == idx % 2) = true ∧
        checkSmallTree 360 q b true 1 0 t = true ∧ checkSmallSeqA1 (idx + 1) rest = true := by
      cases h1 : (q == 9 + idx / 2) <;> cases h2 : (b == idx % 2) <;>
        cases h3 : checkSmallTree 360 q b true 1 0 t <;> cases h4 : checkSmallSeqA1 (idx + 1) rest <;> simp_all
    by_cases heq : target = idx
    · subst heq
      have hq : q = 9 + target / 2 := by simpa using hall.1
      have hb : b = target % 2 := by simpa using hall.2.1
      exact ⟨t, hq ▸ hb ▸ hall.2.2.1⟩
    · exact checkSmallSeqA1_get rest (idx + 1) target hall.2.2.2 (by omega) hlt

private theorem checkSmallSeqA2_get :
    ∀ (tbl : List (Nat × Nat × WTree)) (idx target : Nat),
      checkSmallSeqA2 idx tbl = true → idx ≤ target → target < 94 →
      ∃ t, checkSmallTree 504 (if target < 78 then 9 + target / 2 else 64 + (target - 78) / 2) (target % 2) false 1 0 t = true
  | [], idx, target, hchk, hle, hlt => by
    unfold checkSmallSeqA2 at hchk
    have : idx = 94 := by simpa using hchk
    omega
  | (q, b, t) :: rest, idx, target, hchk, hle, hlt => by
    unfold checkSmallSeqA2 at hchk
    dsimp only at hchk
    have hall : (q == (if idx < 78 then 9 + idx / 2 else 64 + (idx - 78) / 2)) = true ∧ (b == idx % 2) = true ∧
        checkSmallTree 504 q b false 1 0 t = true ∧ checkSmallSeqA2 (idx + 1) rest = true := by
      cases h1 : (q == (if idx < 78 then 9 + idx / 2 else 64 + (idx - 78) / 2)) <;> cases h2 : (b == idx % 2) <;>
        cases h3 : checkSmallTree 504 q b false 1 0 t <;> cases h4 : checkSmallSeqA2 (idx + 1) rest <;> simp_all
    by_cases heq : target = idx
    · subst heq
      have hq : q = (if target < 78 then 9 + target / 2 else 64 + (target - 78) / 2) := by simpa using hall.1
      have hb : b = target % 2 := by simpa using hall.2.1
      exact ⟨t, hq ▸ hb ▸ hall.2.2.1⟩
    · exact checkSmallSeqA2_get rest (idx + 1) target hall.2.2.2 (by omega) hlt

-- ============================================================================
-- BOOTSTRAP LEMMAS & SCALE EXTENSIONS (PURE 4 AXIOMS)
-- ============================================================================

private theorem exists_min_dirty {u : Nat} {g : Nat → Bool} (hx : ∃ x, DirtySet u g x) :
    ∃ P, IsMinDirty u g P := by
  obtain ⟨x0, hx0⟩ := hx
  suffices ∀ n : Nat, (∃ x ≤ n, DirtySet u g x) → ∃ P, IsMinDirty u g P from
    this x0 ⟨x0, Nat.le_refl x0, hx0⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hex
    by_cases hlt : ∃ x < n, DirtySet u g x
    · obtain ⟨y, hyn, hdy⟩ := hlt
      exact ih y hyn ⟨y, Nat.le_refl y, hdy⟩
    · obtain ⟨x, hxn, hdx⟩ := hex
      have hxe : x = n := by
        by_cases h : x < n
        · exact absurd ⟨x, h, hdx⟩ hlt
        · omega
      subst hxe
      refine ⟨x, hdx, fun y hdy => ?_⟩
      by_cases h : y < x
      · exact absurd ⟨y, h, hdy⟩ hlt
      · omega

private theorem three_clean_of_ndvd3 {u : Nat} {g : Nat → Bool}
    (hvc : ValidColoring u g) (hu : 3 ≤ u) (hnd3 : ¬ 3 ∣ u) : g 3 = true := by
  have hmod : u % 3 = 1 ∨ u % 3 = 2 := by
    have : u % 3 ≠ 0 := fun h0 => hnd3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  rcases hmod with h1 | h2
  · have hd : 3 ∣ 2 * u + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hlt : 2 * u + 1 < 4 * u := by omega
    have hg1 : g (2 * u + 1) = true := by
      have heq : 2 * u + 1 = 1 + 2 * u := by omega
      rw [heq, g_add_mul_u hvc (by omega) (by omega), hvc.one_clean]
    exact hvc.dvd_clean 3 (2 * u + 1) (by omega) hd hlt hg1
  · have hd : 3 ∣ u + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hlt : u + 1 < 4 * u := by omega
    have hg1 : g (u + 1) = true := by
      have heq : u + 1 = 1 + 1 * u := by omega
      rw [heq, g_add_mul_u hvc (by omega) (by omega), hvc.one_clean]
    exact hvc.dvd_clean 3 (u + 1) (by omega) hd hlt hg1

private theorem five_clean_of_ndvd5 {u : Nat} {g : Nat → Bool}
    (hvc : ValidColoring u g) (hu : 5 ≤ u) (hnd3 : ¬ 3 ∣ u) (hnd5 : ¬ 5 ∣ u) : g 5 = true := by
  have hg3 : g 3 = true := three_clean_of_ndvd3 hvc (by omega) hnd3
  have hg4 : g 4 = true := hvc.mul_clean 2 2 (by omega) (by omega) (by omega) hvc.two_clean hvc.two_clean
  have hne0 : u % 5 ≠ 0 := fun h0 => hnd5 (Nat.dvd_of_mod_eq_zero h0)
  have hcases : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · have hg : g (u + 4) = true := by
      rw [show u + 4 = 4 + 1 * u from by omega, g_add_mul_u hvc (by omega) (by omega), hg4]
    exact hvc.dvd_clean 5 (u + 4) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hg
  · have hg : g (u + 3) = true := by
      rw [show u + 3 = 3 + 1 * u from by omega, g_add_mul_u hvc (by omega) (by omega), hg3]
    exact hvc.dvd_clean 5 (u + 3) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hg
  · have hg : g (u + 2) = true := by
      rw [show u + 2 = 2 + 1 * u from by omega, g_add_mul_u hvc (by omega) (by omega), hvc.two_clean]
    exact hvc.dvd_clean 5 (u + 2) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hg
  · have hg : g (u + 1) = true := by
      rw [show u + 1 = 1 + 1 * u from by omega, g_add_mul_u hvc (by omega) (by omega), hvc.one_clean]
    exact hvc.dvd_clean 5 (u + 1) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hg

private theorem seven_clean_of_ndvd7 {u : Nat} {g : Nat → Bool}
    (hvc : ValidColoring u g) (hu : 7 ≤ u) (hnd3 : ¬ 3 ∣ u) (hnd7 : ¬ 7 ∣ u) : g 7 = true := by
  have hg3 : g 3 = true := three_clean_of_ndvd3 hvc (by omega) hnd3
  have hg4 : g 4 = true := hvc.mul_clean 2 2 (by omega) (by omega) (by omega) hvc.two_clean hvc.two_clean
  have hg6 : g 6 = true := hvc.mul_clean 2 3 (by omega) (by omega) (by omega) hvc.two_clean hg3
  have hne0 : u % 7 ≠ 0 := fun h0 => hnd7 (Nat.dvd_of_mod_eq_zero h0)
  have hcases : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 3 ∨ u % 7 = 4 ∨ u % 7 = 5 ∨ u % 7 = 6 := by omega
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6
  · have hg : g (u + 6) = true := by
      rw [show u + 6 = 6 + 1 * u from by omega, g_add_mul_u hvc (by omega) (by omega), hg6]
    exact hvc.dvd_clean 7 (u + 6) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hg
  · have hg : g (2 * u + 3) = true := by
      rw [show 2 * u + 3 = 3 + 2 * u from by omega, g_add_mul_u hvc (by omega) (by omega), hg3]
    exact hvc.dvd_clean 7 (2 * u + 3) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hg
  · have hg : g (u + 4) = true := by
      rw [show u + 4 = 4 + 1 * u from by omega, g_add_mul_u hvc (by omega) (by omega), hg4]
    exact hvc.dvd_clean 7 (u + 4) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hg
  · have hg : g (u + 3) = true := by
      rw [show u + 3 = 3 + 1 * u from by omega, g_add_mul_u hvc (by omega) (by omega), hg3]
    exact hvc.dvd_clean 7 (u + 3) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hg
  · have hg : g (u + 2) = true := by
      rw [show u + 2 = 2 + 1 * u from by omega, g_add_mul_u hvc (by omega) (by omega), hvc.two_clean]
    exact hvc.dvd_clean 7 (u + 2) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hg
  · have hg : g (u + 1) = true := by
      rw [show u + 1 = 1 + 1 * u from by omega, g_add_mul_u hvc (by omega) (by omega), hvc.one_clean]
    exact hvc.dvd_clean 7 (u + 1) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) hg

private theorem exists_smooth235_scale_48 {q1 : Nat} (hq : 48 ≤ q1) :
    ∃ S : Nat, 4 ≤ S ∧ IsSmooth [2, 3, 5] S ∧ 12 * S ≤ q1 ∧ q1 < 16 * S := by
  by_cases h64 : q1 < 64
  · refine ⟨4, by omega, ?_, by omega, by omega⟩
    exact IsSmooth.mul 2 2 (by simp) (IsSmooth.mul 2 1 (by simp) IsSmooth.one)
  · by_cases h72 : q1 < 72
    · refine ⟨5, by omega, ?_, by omega, by omega⟩
      exact IsSmooth.mul 5 1 (by simp) IsSmooth.one
    · obtain ⟨S, hS6, hSm, hlo, hhi⟩ := exists_smooth23_scale (by omega : 72 ≤ q1)
      exact ⟨S, by omega, isSmooth_weaken (by intro p hp; simp at hp ⊢; rcases hp with rfl | rfl <;> simp) hSm, hlo, hhi⟩

private theorem exists_smooth23_scale_48 {q1 : Nat} (hq : (48 ≤ q1 ∧ q1 < 64) ∨ 72 ≤ q1) :
    ∃ S : Nat, 4 ≤ S ∧ IsSmooth [2, 3] S ∧ 12 * S ≤ q1 ∧ q1 < 16 * S := by
  rcases hq with ⟨h48, h64⟩ | h72
  · refine ⟨4, by omega, ?_, by omega, by omega⟩
    exact IsSmooth.mul 2 2 (by simp) (IsSmooth.mul 2 1 (by simp) IsSmooth.one)
  · obtain ⟨S, hS6, hSm, hlo, hhi⟩ := exists_smooth23_scale h72
    exact ⟨S, by omega, hSm, hlo, hhi⟩

private theorem prime_coprime_of_gt {p q : Nat} (hp : IsPrime p) (hlt : q < p) (hq : 1 ≤ q) :
    Nat.Coprime p q := by
  unfold Nat.Coprime
  have hd : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  rcases hp.2 (Nat.gcd p q) hd with h1 | h2
  · exact h1
  · exfalso
    have hle : p ≤ q := Nat.le_of_dvd hq (h2 ▸ Nat.gcd_dvd_right p q)
    omega

private theorem prime_ndvd_prod4 {q p1 p2 p3 p4 a1 a2 a3 a4 : Nat}
    (hq : IsPrime q) (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3) (hp4 : IsPrime p4)
    (h1 : q ≠ p1) (h2 : q ≠ p2) (h3 : q ≠ p3) (h4 : q ≠ p4) :
    ¬ q ∣ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
  intro hd
  rcases prime_dvd_mul hq hd with h123 | hd4
  · rcases prime_dvd_mul hq h123 with h12 | hd3
    · rcases prime_dvd_mul hq h12 with hd1 | hd2
      · rcases hp1.2 q (prime_dvd_pow hq hd1) with heq | heq
        · have := hq.1; omega
        · exact h1 heq
      · rcases hp2.2 q (prime_dvd_pow hq hd2) with heq | heq
        · have := hq.1; omega
        · exact h2 heq
    · rcases hp3.2 q (prime_dvd_pow hq hd3) with heq | heq
      · have := hq.1; omega
      · exact h3 heq
  · rcases hp4.2 q (prime_dvd_pow hq hd4) with heq | heq
    · have := hq.1; omega
    · exact h4 heq

private theorem coprime_of_prime_ndvd {q u : Nat} (hq : IsPrime q) (hnd : ¬ q ∣ u) :
    Nat.Coprime q u := by
  unfold Nat.Coprime
  rcases hq.2 (Nat.gcd q u) (Nat.gcd_dvd_left q u) with h1 | h2
  · exact h1
  · exact absurd (h2 ▸ Nat.gcd_dvd_right q u) hnd

private theorem b2_bounds {u P : Nat} (hP : 1 ≤ P) (hP_odd : P % 2 = 1) (hrem : 1 ≤ u % P) :
    let q1 := u / P + 1
    let r1 := q1 * P - u
    let b2 := if P < 2 * r1 then 1 else 0
    b2 ≤ 1 ∧ 2 * u < (2 * q1 - b2) * P ∧ (2 * q1 - b2) * P < 2 * u + P := by
  intro q1 r1 b2
  have hdm := Nat.div_add_mod u P
  have hlt := Nat.mod_lt u hP
  have hq1P : q1 * P = (u / P) * P + P := by dsimp only [q1]; rw [Nat.add_mul, Nat.one_mul]
  have hu_eq : (u / P) * P + u % P = u := by rw [Nat.mul_comm]; exact hdm
  have hr1_eq : r1 = P - u % P := by dsimp only [r1]; omega
  have hr1_pos : 1 ≤ r1 := by omega
  have hr1_lt : r1 < P := by omega
  have h2q1P : 2 * q1 * P = 2 * u + 2 * r1 := by rw [Nat.mul_assoc]; omega
  dsimp only [b2]
  split
  · rename_i hlt2
    refine ⟨by omega, ?_, ?_⟩
    · have : (2 * q1 - 1) * P = 2 * q1 * P - P := by rw [Nat.sub_mul, Nat.one_mul]
      omega
    · have : (2 * q1 - 1) * P = 2 * q1 * P - P := by rw [Nat.sub_mul, Nat.one_mul]
      omega
  · rename_i hge2
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.sub_zero, h2q1P]; omega
    · rw [Nat.sub_zero, h2q1P]; omega

private theorem add_mod_sub_mod (q1 T M : Nat) (hM : 0 < M) :
    (q1 + (T + M - q1 % M) % M) % M = T % M := by
  have hlt : q1 % M < M := Nat.mod_lt q1 hM
  have heq : q1 % M + (T + M - q1 % M) = T + 1 * M := by omega
  calc (q1 + (T + M - q1 % M) % M) % M
      = (q1 % M + (T + M - q1 % M) % M % M) % M := Nat.add_mod _ _ _
    _ = ((q1 % M) % M + (T + M - q1 % M) % M) % M := by rw [Nat.mod_mod, Nat.mod_mod]
    _ = (q1 % M + (T + M - q1 % M)) % M := (Nat.add_mod _ _ _).symm
    _ = (T + 1 * M) % M := by rw [heq]
    _ = T % M := Nat.add_mul_mod_self_right T 1 M

-- ============================================================================
-- MILESTONE THEOREM 3: FULL BRANCH A1 CLOSURE (ZERO EXCEPTIONS, EXPONENT-INDEPENDENT)
-- ============================================================================

theorem thm_omega4_branch_A1_closed
    {p1 p2 p3 p4 a1 a2 a3 a4 : Nat} {g : Nat → Bool}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3) (hp4 : IsPrime p4)
    (h7 : 7 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hvc : ValidColoring (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) g) :
    ∀ x, ¬ DirtySet (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) g x := by
  have _ := ha3; have _ := ha4
  let u := p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  intro x0 hx0
  obtain ⟨P, hP⟩ := exists_min_dirty ⟨x0, hx0⟩
  have hP_prime : IsPrime P := min_dirty_prime hvc hP
  have hu_ge : 11 ≤ u := by
    have h1 : 7 ≤ p1 ^ a1 := by
      have : p1 ^ 1 ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1
      simp at this; omega
    have h2 : 8 ≤ p2 ^ a2 := by
      have : p2 ^ 1 ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2
      simp at this; omega
    have h3 : 1 ≤ p3 ^ a3 := pow_pos_of_pos (by omega)
    have h4 : 1 ≤ p4 ^ a4 := pow_pos_of_pos (by omega)
    have hm1 : 7 * 8 ≤ p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul h1 h2
    have hm2 : 56 * 1 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (by omega) h3
    have hm3 : 56 * 1 ≤ u := Nat.mul_le_mul (by omega) h4
    omega
  have hnd2 : ¬ 2 ∣ u := prime_ndvd_prod4 isPrime_2 hp1 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega)
  have hnd3 : ¬ 3 ∣ u := prime_ndvd_prod4 isPrime_3 hp1 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega)
  have hnd5 : ¬ 5 ∣ u := prime_ndvd_prod4 isPrime_5 hp1 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega)
  have hodd : u % 2 = 1 := by
    by_cases h0 : u % 2 = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnd2
    · omega
  have hstab2 : IsStabilizer u g 2 := two_in_H hvc (by omega) hodd
  have hcov2 : CoveringRadiusLt u [2] 1 2 := covering_2_lt_half (by omega) hodd
  have hg3 : g 3 = true := three_clean_of_ndvd3 hvc (by omega) hnd3
  have hstab3 : IsStabilizer u g 3 :=
    self_bootstrap_in_H hvc (by omega) (fun a ha => by simp at ha; subst ha; exact hstab2)
      hcov2 (by omega) (coprime_of_prime_ndvd isPrime_3 hnd3) hg3 (by omega)
  have hgens23 : ∀ a ∈ [2, 3], IsStabilizer u g a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl; exact hstab2; exact hstab3
  have hcov23 : CoveringRadiusLt u [2, 3] 1 4 := thm_M_23_lt_quarter (by omega) hodd hnd3
  have hg5 : g 5 = true := five_clean_of_ndvd5 hvc (by omega) hnd3 hnd5
  have hstab5 : IsStabilizer u g 5 :=
    self_bootstrap_in_H hvc (by omega) hgens23 hcov23 (by omega)
      (coprime_of_prime_ndvd isPrime_5 hnd5) hg5 (by omega)
  have hgens235 : ∀ a ∈ [2, 3, 5], IsStabilizer u g a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl; exact hstab2; exact hstab3; exact hstab5
  have hcov235 : CoveringRadiusLt u [2, 3, 5] 1 8 := thm_M_235_lt_eighth (by omega) hodd hnd3 hnd5 (by omega)
  have h8P_lt_u : 8 * P < u := by
    have := min_dirty_lt_covering_radius (by omega) hgens235 hcov235 hP; omega
  have hP_ge7 : 7 ≤ P := by
    have hP2 : 2 ≤ P := hP_prime.1
    have hne2 : P ≠ 2 := fun h => by subst h; have := hP.1.2; rw [hvc.two_clean] at this; exact absurd this (by decide)
    have hne3 : P ≠ 3 := fun h => by subst h; have := hP.1.2; rw [hg3] at this; exact absurd this (by decide)
    have hne4 : P ≠ 4 := fun h => by subst h; have := hP_prime.2 2 (by decide); omega
    have hne5 : P ≠ 5 := fun h => by subst h; have := hP.1.2; rw [hg5] at this; exact absurd this (by decide)
    have hne6 : P ≠ 6 := fun h => by subst h; have := hP_prime.2 2 (by decide); omega
    omega
  have hrem_pos : 1 ≤ u % P := by
    by_cases h0 : u % P = 0
    · exfalso
      have hd : P ∣ u := Nat.dvd_of_mod_eq_zero h0
      have h1 : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hd
      rw [hP.1.1.2.2.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by omega) h1; omega
    · omega
  let q1 := u / P + 1
  have hq1_ge9 : 9 ≤ q1 := by
    have hdm := Nat.div_add_mod u P
    have hlt := Nat.mod_lt u (by omega : 1 ≤ P)
    have : 8 * P < P * (u / P) + P := by omega
    have : 8 ≤ u / P := by
      apply Classical.byContradiction; intro hlt8
      have : u / P + 1 ≤ 8 := by omega
      have : P * (u / P + 1) ≤ P * 8 := Nat.mul_le_mul_left P this
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm P 8] at this; omega
    omega
  let r1 := q1 * P - u
  let b2 := if P < 2 * r1 then 1 else 0
  have hP_odd : P % 2 = 1 := by
    by_cases h0 : P % 2 = 0
    · exfalso
      have hd2 : 2 ∣ P := Nat.dvd_of_mod_eq_zero h0
      rcases hP_prime.2 2 hd2 with h | h <;> omega
    · omega
  obtain ⟨hb2_le1, hb2_lt, hb2_hi⟩ := b2_bounds (by omega : 1 ≤ P) hP_odd hrem_pos
  have hb2_le1' : b2 ≤ 1 := hb2_le1
  have hcopP_smooth : ∀ s, IsSmooth [2, 3, 5] s → Nat.Coprime P s := by
    intro s hs
    have hcop := isSmooth_coprime (u := P) (by
      intro q hq; simp at hq
      rcases hq with rfl | rfl | rfl
      · exact (prime_coprime_of_gt hP_prime (by omega) (by omega)).symm
      · exact (prime_coprime_of_gt hP_prime (by omega) (by omega)).symm
      · exact (prime_coprime_of_gt hP_prime (by omega) (by omega)).symm) hs
    exact hcop.symm
  by_cases hq48 : 48 ≤ q1
  · obtain ⟨S, hS4, hSmS, hlo, hhi⟩ := exists_smooth235_scale_48 hq48
    have hSm360 : IsSmooth [2, 3, 5] 360 := isSmooth235_of_dvd_360 360 (by omega) (Nat.dvd_refl 360)
    have hSmM : IsSmooth [2, 3, 5] (360 * S) := isSmooth_mul hSm360 hSmS
    obtain ⟨T, _, hTP⟩ := exists_mod_inv_uP (u := u) (P := P) (M := 360 * S) (by omega) (hcopP_smooth _ hSmM)
    let X := (T + 360 * S - q1 % (360 * S)) % (360 * S)
    have hX : ((q1 + X) * P) % (360 * S) = u % (360 * S) := by
      have h1 : (q1 + X) % (360 * S) = T % (360 * S) := add_mod_sub_mod q1 T (360 * S) (by omega)
      rw [Nat.mul_mod, h1, ← Nat.mul_mod, hTP]
    let k2 := if S ≤ 2 * (X % S) + b2 then 1 else 0
    have hcopS_p : ∀ p, IsPrime p → 7 ≤ p → Nat.Coprime p S := fun p hp h7p =>
      (isSmooth_coprime (u := p) (by
        intro q hq; simp at hq
        rcases hq with rfl | rfl | rfl
        · exact (prime_coprime_of_gt hp (by omega) (by omega)).symm
        · exact (prime_coprime_of_gt hp (by omega) (by omega)).symm
        · exact (prime_coprime_of_gt hp (by omega) (by omega)).symm) hSmS).symm
    have hrun : ∀ (j : Nat) (t : WTree), (12 + j) * S ≤ q1 → q1 < (13 + j) * S →
        checkLargeTree 360 j k2 true 1 0 t = true → False := by
      intro j t hjlo hjhi hchk
      obtain ⟨m', r', ces, wits, hxr, heval, hncov⟩ :=
        checkLargeTree_get t 1 0 (X / S) (by omega) (Nat.mod_one _) hchk
      simp only [ite_true] at hncov
      have hall : ∀ ce ∈ ces, ∃ p ∈ [p1, p2, p3, p4], WitDiv (q1 + X % S) S p ce :=
        evalLargeList_sound (fun w ce hw =>
          evalLargeWit_sound hp1 hp2 hp3 hp4 rfl (by omega) hvc hP hgens235 hSmS hS4
            isSmooth235_of_dvd_360 hX hb2_lt hb2_hi hb2_le1 hjlo hjhi rfl hxr hw) wits ces heval
      exact canCoverDiffA1_sound (q1 + X % S) S ces none none none none hncov
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        p1 p2 p3 p4 hp1 h7 (hcopS_p p1 hp1 h7)
        hp2 (by omega) (hcopS_p p2 hp2 (by omega))
        hp3 (by omega) (hcopS_p p3 hp3 (by omega))
        hp4 (by omega) (hcopS_p p4 hp4 (by omega))
        trivial trivial trivial trivial hall
    have hk2_cases : k2 = 0 ∨ k2 = 1 := by dsimp only [k2]; split <;> omega
    by_cases hj0 : q1 < 13 * S
    · rcases hk2_cases with hk0 | hk1
      · exact hrun 0 treeA1Large_0_0 (by omega) hj0 (by rw [hk0]; exact cert_A1_large_0_0)
      · exact hrun 0 treeA1Large_0_1 (by omega) hj0 (by rw [hk1]; exact cert_A1_large_0_1)
    · by_cases hj1 : q1 < 14 * S
      · rcases hk2_cases with hk0 | hk1
        · exact hrun 1 treeA1Large_1_0 (by omega) hj1 (by rw [hk0]; exact cert_A1_large_1_0)
        · exact hrun 1 treeA1Large_1_1 (by omega) hj1 (by rw [hk1]; exact cert_A1_large_1_1)
      · by_cases hj2 : q1 < 15 * S
        · rcases hk2_cases with hk0 | hk1
          · exact hrun 2 treeA1Large_2_0 (by omega) hj2 (by rw [hk0]; exact cert_A1_large_2_0)
          · exact hrun 2 treeA1Large_2_1 (by omega) hj2 (by rw [hk1]; exact cert_A1_large_2_1)
        · rcases hk2_cases with hk0 | hk1
          · exact hrun 3 treeA1Large_3_0 (by omega) (by omega) (by rw [hk0]; exact cert_A1_large_3_0)
          · exact hrun 3 treeA1Large_3_1 (by omega) (by omega) (by rw [hk1]; exact cert_A1_large_3_1)
  · -- Small q1 in [9, 47]
    have hSm360 : IsSmooth [2, 3, 5] 360 := isSmooth235_of_dvd_360 360 (by omega) (Nat.dvd_refl 360)
    obtain ⟨T, _, hTP⟩ := exists_mod_inv_uP (u := u) (P := P) (M := 360) (by omega) (hcopP_smooth _ hSm360)
    let X := (T + 360 - q1 % 360) % 360
    have hX : ((q1 + X) * P) % 360 = u % 360 := by
      have h1 : (q1 + X) % 360 = T % 360 := add_mod_sub_mod q1 T 360 (by omega)
      rw [Nat.mul_mod, h1, ← Nat.mul_mod, hTP]
    let target := 2 * (q1 - 9) + b2
    have htarget_lt : target < 78 := by dsimp only [target]; omega
    obtain ⟨t, ht⟩ := checkSmallSeqA1_get treesA1Small 0 target cert_A1_small (by omega) htarget_lt
    have hq_eq : 9 + target / 2 = q1 := by dsimp only [target]; omega
    have hb_eq : target % 2 = b2 := by dsimp only [target]; omega
    rw [hq_eq, hb_eq] at ht
    obtain ⟨m', r', vs, wits, hxr, heval, hncov⟩ :=
      checkSmallTree_get t 1 0 X (by omega) (Nat.mod_one _) ht
    simp only [ite_true] at hncov
    have hall : ∀ v ∈ vs, 1 ≤ v ∧ ∃ p ∈ [p1, p2, p3, p4], p ∣ v :=
      evalSmallList_sound (fun w v hw =>
        evalSmallWit_sound hp1 hp2 hp3 hp4 rfl (by omega) hvc hP hgens235
          isSmooth235_of_dvd_360 hX hb2_lt hb2_hi hb2_le1 hxr hw) wits vs heval
    exact canCoverExact4A1_sound vs 0 0 0 0 hncov (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      p1 p2 p3 p4 hp1 h7 hp2 (by omega) hp3 (by omega) hp4 (by omega)
      (Nat.dvd_zero _) (Nat.dvd_zero _) (Nat.dvd_zero _) (Nat.dvd_zero _) hall

-- ============================================================================
-- MILESTONE THEOREM 4: FULL BRANCH A2 CLOSURE (ZERO EXCEPTIONS, EXPONENT-INDEPENDENT)
-- ============================================================================

theorem thm_omega4_branch_A2_closed
    {p2 p3 p4 a1 a2 a3 a4 : Nat} {g : Nat → Bool}
    (hp2 : IsPrime p2) (hp3 : IsPrime p3) (hp4 : IsPrime p4)
    (h11 : 11 ≤ p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hvc : ValidColoring (5 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) g) :
    ∀ x, ¬ DirtySet (5 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) g x := by
  have _ := ha3; have _ := ha4
  let u := 5 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  intro x0 hx0
  obtain ⟨P, hP⟩ := exists_min_dirty ⟨x0, hx0⟩
  have hP_prime : IsPrime P := min_dirty_prime hvc hP
  have hu_ge : 11 ≤ u := by
    have h1 : 1 ≤ 5 ^ a1 := pow_pos_of_pos (by omega)
    have h2 : 11 ≤ p2 ^ a2 := by
      have : p2 ^ 1 ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2
      simp at this; omega
    have h3 : 1 ≤ p3 ^ a3 := pow_pos_of_pos (by omega)
    have h4 : 1 ≤ p4 ^ a4 := pow_pos_of_pos (by omega)
    have hm1 : 1 * 11 ≤ 5 ^ a1 * p2 ^ a2 := Nat.mul_le_mul h1 h2
    have hm2 : 11 * 1 ≤ 5 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (by omega) h3
    have hm3 : 11 * 1 ≤ u := Nat.mul_le_mul (by omega) h4
    omega
  have hnd2 : ¬ 2 ∣ u := prime_ndvd_prod4 isPrime_2 isPrime_5 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega)
  have hnd3 : ¬ 3 ∣ u := prime_ndvd_prod4 isPrime_3 isPrime_5 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega)
  have hnd7 : ¬ 7 ∣ u := prime_ndvd_prod4 isPrime_7 isPrime_5 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega)
  have hodd : u % 2 = 1 := by
    by_cases h0 : u % 2 = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnd2
    · omega
  have hstab2 : IsStabilizer u g 2 := two_in_H hvc (by omega) hodd
  have hcov2 : CoveringRadiusLt u [2] 1 2 := covering_2_lt_half (by omega) hodd
  have hg3 : g 3 = true := three_clean_of_ndvd3 hvc (by omega) hnd3
  have hstab3 : IsStabilizer u g 3 :=
    self_bootstrap_in_H hvc (by omega) (fun a ha => by simp at ha; subst ha; exact hstab2)
      hcov2 (by omega) (coprime_of_prime_ndvd isPrime_3 hnd3) hg3 (by omega)
  have hgens23 : ∀ a ∈ [2, 3], IsStabilizer u g a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl; exact hstab2; exact hstab3
  have hcov23 : CoveringRadiusLt u [2, 3] 1 4 := thm_M_23_lt_quarter (by omega) hodd hnd3
  have hg7 : g 7 = true := seven_clean_of_ndvd7 hvc (by omega) hnd3 hnd7
  have hstab7 : IsStabilizer u g 7 :=
    self_bootstrap_in_H hvc (by omega) hgens23 hcov23 (by omega)
      (coprime_of_prime_ndvd isPrime_7 hnd7) hg7 (by omega)
  have hgens237 : ∀ a ∈ [2, 3, 7], IsStabilizer u g a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl; exact hstab2; exact hstab3; exact hstab7
  have hcov237 : CoveringRadiusLt u [2, 3, 7] 1 8 := thm_M_237_lt_eighth (by omega) hodd hnd3 hnd7 (by omega)
  have h8P_lt_u : 8 * P < u := by
    have := min_dirty_lt_covering_radius (by omega) hgens237 hcov237 hP; omega
  have h5_dvd_u : 5 ∣ u := by
    have h5a : 5 ∣ 5 ^ a1 := by
      cases a1 with
      | zero => omega
      | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 5 _
    exact Nat.dvd_trans h5a (Nat.dvd_trans (Nat.dvd_mul_right _ _)
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)))
  have hP_ge11 : 11 ≤ P := by
    have hP2 : 2 ≤ P := hP_prime.1
    have hne2 : P ≠ 2 := fun h => by subst h; have := hP.1.2; rw [hvc.two_clean] at this; exact absurd this (by decide)
    have hne3 : P ≠ 3 := fun h => by subst h; have := hP.1.2; rw [hg3] at this; exact absurd this (by decide)
    have hne4 : P ≠ 4 := fun h => by subst h; have := hP_prime.2 2 (by decide); omega
    have hne5 : P ≠ 5 := fun h => by
      subst h
      have h1 : 5 ∣ Nat.gcd 5 u := Nat.dvd_gcd (Nat.dvd_refl 5) h5_dvd_u
      rw [hP.1.1.2.2.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by omega) h1; omega
    have hne6 : P ≠ 6 := fun h => by subst h; have := hP_prime.2 2 (by decide); omega
    have hne7 : P ≠ 7 := fun h => by subst h; have := hP.1.2; rw [hg7] at this; exact absurd this (by decide)
    have hne8 : P ≠ 8 := fun h => by subst h; have := hP_prime.2 2 (by decide); omega
    have hne9 : P ≠ 9 := fun h => by subst h; have := hP_prime.2 3 (by decide); omega
    have hne10 : P ≠ 10 := fun h => by subst h; have := hP_prime.2 2 (by decide); omega
    omega
  have hrem_pos : 1 ≤ u % P := by
    by_cases h0 : u % P = 0
    · exfalso
      have hd : P ∣ u := Nat.dvd_of_mod_eq_zero h0
      have h1 : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hd
      rw [hP.1.1.2.2.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by omega) h1; omega
    · omega
  let q1 := u / P + 1
  have hq1_ge9 : 9 ≤ q1 := by
    have hdm := Nat.div_add_mod u P
    have hlt := Nat.mod_lt u (by omega : 1 ≤ P)
    have : 8 ≤ u / P := by
      apply Classical.byContradiction; intro hlt8
      have : u / P + 1 ≤ 8 := by omega
      have : P * (u / P + 1) ≤ P * 8 := Nat.mul_le_mul_left P this
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm P 8] at this; omega
    omega
  let r1 := q1 * P - u
  let b2 := if P < 2 * r1 then 1 else 0
  have hP_odd : P % 2 = 1 := by
    by_cases h0 : P % 2 = 0
    · exfalso
      have hd2 : 2 ∣ P := Nat.dvd_of_mod_eq_zero h0
      rcases hP_prime.2 2 hd2 with h | h <;> omega
    · omega
  obtain ⟨hb2_le1, hb2_lt, hb2_hi⟩ := b2_bounds (by omega : 1 ≤ P) hP_odd hrem_pos
  have hb2_le1' : b2 ≤ 1 := hb2_le1
  have hcopP_smooth : ∀ s, IsSmooth [2, 3, 7] s → Nat.Coprime P s := by
    intro s hs
    have hcop := isSmooth_coprime (u := P) (by
      intro q hq; simp at hq
      rcases hq with rfl | rfl | rfl
      · exact (prime_coprime_of_gt hP_prime (by omega) (by omega)).symm
      · exact (prime_coprime_of_gt hP_prime (by omega) (by omega)).symm
      · exact (prime_coprime_of_gt hP_prime (by omega) (by omega)).symm) hs
    exact hcop.symm
  by_cases hlarge : (48 ≤ q1 ∧ q1 < 64) ∨ 72 ≤ q1
  · obtain ⟨S, hS4, hSmS23, hlo, hhi⟩ := exists_smooth23_scale_48 hlarge
    have hSmS : IsSmooth [2, 3, 7] S :=
      isSmooth_weaken (by intro p hp; simp at hp ⊢; rcases hp with rfl | rfl <;> simp) hSmS23
    have hSm1008 : IsSmooth [2, 3, 7] 1008 := isSmooth237_of_dvd_1008 1008 (by omega) (Nat.dvd_refl 1008)
    have hSmM : IsSmooth [2, 3, 7] (1008 * S) := isSmooth_mul hSm1008 hSmS
    obtain ⟨T, _, hTP⟩ := exists_mod_inv_uP (u := u) (P := P) (M := 1008 * S) (by omega) (hcopP_smooth _ hSmM)
    let X := (T + 1008 * S - q1 % (1008 * S)) % (1008 * S)
    have hX : ((q1 + X) * P) % (1008 * S) = u % (1008 * S) := by
      have h1 : (q1 + X) % (1008 * S) = T % (1008 * S) := add_mod_sub_mod q1 T (1008 * S) (by omega)
      rw [Nat.mul_mod, h1, ← Nat.mul_mod, hTP]
    let k2 := if S ≤ 2 * (X % S) + b2 then 1 else 0
    have hcopS_p : ∀ p, IsPrime p → 5 ≤ p → Nat.Coprime p S := fun p hp h5p =>
      (isSmooth_coprime (u := p) (by
        intro q hq; simp at hq
        rcases hq with rfl | rfl
        · exact (prime_coprime_of_gt hp (by omega) (by omega)).symm
        · exact (prime_coprime_of_gt hp (by omega) (by omega)).symm) hSmS23).symm
    have hrun : ∀ (j : Nat) (t : WTree), (12 + j) * S ≤ q1 → q1 < (13 + j) * S →
        checkLargeTree 1008 j k2 false 1 0 t = true → False := by
      intro j t hjlo hjhi hchk
      obtain ⟨m', r', ces, wits, hxr, heval, hncov⟩ :=
        checkLargeTree_get t 1 0 (X / S) (by omega) (Nat.mod_one _) hchk
      simp only [Bool.false_eq_true, ite_false] at hncov
      have hall : ∀ ce ∈ ces, ∃ p ∈ [5, p2, p3, p4], WitDiv (q1 + X % S) S p ce :=
        evalLargeList_sound (fun w ce hw =>
          evalLargeWit_sound isPrime_5 hp2 hp3 hp4 rfl (by omega) hvc hP hgens237 hSmS hS4
            isSmooth237_of_dvd_1008 hX hb2_lt hb2_hi hb2_le1 hjlo hjhi rfl hxr hw) wits ces heval
      exact canCoverDiffA2_sound (q1 + X % S) S ces none none none none hncov
        (fun _ => rfl) (fun _ => rfl)
        p2 p3 p4 (hcopS_p 5 isPrime_5 (by omega))
        hp2 h11 (hcopS_p p2 hp2 (by omega))
        hp3 (by omega) (hcopS_p p3 hp3 (by omega))
        hp4 (by omega) (hcopS_p p4 hp4 (by omega))
        trivial trivial trivial trivial hall
    have hk2_cases : k2 = 0 ∨ k2 = 1 := by dsimp only [k2]; split <;> omega
    by_cases hj0 : q1 < 13 * S
    · rcases hk2_cases with hk0 | hk1
      · exact hrun 0 treeA2Large_0_0 (by omega) hj0 (by rw [hk0]; exact cert_A2_large_0_0)
      · exact hrun 0 treeA2Large_0_1 (by omega) hj0 (by rw [hk1]; exact cert_A2_large_0_1)
    · by_cases hj1 : q1 < 14 * S
      · rcases hk2_cases with hk0 | hk1
        · exact hrun 1 treeA2Large_1_0 (by omega) hj1 (by rw [hk0]; exact cert_A2_large_1_0)
        · exact hrun 1 treeA2Large_1_1 (by omega) hj1 (by rw [hk1]; exact cert_A2_large_1_1)
      · by_cases hj2 : q1 < 15 * S
        · rcases hk2_cases with hk0 | hk1
          · exact hrun 2 treeA2Large_2_0 (by omega) hj2 (by rw [hk0]; exact cert_A2_large_2_0)
          · exact hrun 2 treeA2Large_2_1 (by omega) hj2 (by rw [hk1]; exact cert_A2_large_2_1)
        · rcases hk2_cases with hk0 | hk1
          · exact hrun 3 treeA2Large_3_0 (by omega) (by omega) (by rw [hk0]; exact cert_A2_large_3_0)
          · exact hrun 3 treeA2Large_3_1 (by omega) (by omega) (by rw [hk1]; exact cert_A2_large_3_1)
  · -- Small q1 in [9, 47] union [64, 71]
    have hSm504 : IsSmooth [2, 3, 7] 504 := isSmooth237_of_dvd_504 504 (by omega) (Nat.dvd_refl 504)
    obtain ⟨T, _, hTP⟩ := exists_mod_inv_uP (u := u) (P := P) (M := 504) (by omega) (hcopP_smooth _ hSm504)
    let X := (T + 504 - q1 % 504) % 504
    have hX : ((q1 + X) * P) % 504 = u % 504 := by
      have h1 : (q1 + X) % 504 = T % 504 := add_mod_sub_mod q1 T 504 (by omega)
      rw [Nat.mul_mod, h1, ← Nat.mul_mod, hTP]
    have hq_rng : (9 ≤ q1 ∧ q1 ≤ 47) ∨ (64 ≤ q1 ∧ q1 ≤ 71) := by omega
    let target := if q1 ≤ 47 then 2 * (q1 - 9) + b2 else 78 + 2 * (q1 - 64) + b2
    have htarget_lt : target < 94 := by dsimp only [target]; rcases hq_rng with ⟨_, _⟩ | ⟨_, _⟩ <;> split <;> omega
    obtain ⟨t, ht⟩ := checkSmallSeqA2_get treesA2Small 0 target cert_A2_small (by omega) htarget_lt
    have hq_eq : (if target < 78 then 9 + target / 2 else 64 + (target - 78) / 2) = q1 := by
      dsimp only [target]; rcases hq_rng with ⟨_, _⟩ | ⟨_, _⟩ <;> split <;> split <;> omega
    have hb_eq : target % 2 = b2 := by
      dsimp only [target]; rcases hq_rng with ⟨_, _⟩ | ⟨_, _⟩ <;> split <;> omega
    rw [hq_eq, hb_eq] at ht
    obtain ⟨m', r', vs, wits, hxr, heval, hncov⟩ :=
      checkSmallTree_get t 1 0 X (by omega) (Nat.mod_one _) ht
    simp only [Bool.false_eq_true, ite_false] at hncov
    have hall : ∀ v ∈ vs, 1 ≤ v ∧ ∃ p ∈ [5, p2, p3, p4], p ∣ v :=
      evalSmallList_sound (fun w v hw =>
        evalSmallWit_sound isPrime_5 hp2 hp3 hp4 rfl (by omega) hvc hP hgens237
          isSmooth237_of_dvd_504 hX hb2_lt hb2_hi hb2_le1 hxr hw) wits vs heval
    exact canCoverExact3A2_sound vs 0 0 0 hncov (fun _ => rfl) (fun _ => rfl)
      p2 p3 p4 hp2 h11 hp3 (by omega) hp4 (by omega)
      (Nat.dvd_zero _) (Nat.dvd_zero _) (Nat.dvd_zero _) hall

end TaskZ3Omega4BranchA1A2

#print axioms TaskZ3Omega4BranchA1A2.thm_cluster_repeller_sound
#print axioms TaskZ3Omega4BranchA1A2.thm_M_23_lt_quarter
#print axioms TaskZ3Omega4BranchA1A2.thm_M_235_lt_eighth
#print axioms TaskZ3Omega4BranchA1A2.thm_M_237_lt_eighth
#print axioms TaskZ3Omega4BranchA1A2.thm_omega4_regime1_P_gt_sqrt_u
#print axioms TaskZ3Omega4BranchA1A2.thm_omega4_branch_A1_closed
#print axioms TaskZ3Omega4BranchA1A2.thm_omega4_branch_A2_closed
