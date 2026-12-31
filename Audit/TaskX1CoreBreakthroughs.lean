/-
  TaskX1CoreBreakthroughs.lean
  MathOverflow #516491 (OEIS A380328) — Zero-Mathlib Lean 4.36.0 Formalization
  Core Layer 1 Breakthroughs (audited & verified):
    1. Coprime Truncation Theorem (report_left_barrier_reduction.md Thm 1.1)
    2. Self-Bootstrapping Absorption & Quadratic Closure (report_wall_c_fermat_snowball.md L1.1)
    3. Universal M(<2>) <= (u-1)/2, 8-Order Absorption & P >= 11
    4. 12-Line Pure-Integer 1/5-Lemma M(<-1, 2>) <= u/5 & P >= 23 for all u | 2^m + 1 (L1.2)
    5. Cross-omega P-Smooth Cleanliness, P < u/2, & Mod-4 / Mod-8 Locks (report_cross_omega_unified.md)
    6. 14-State Mod-11 <2>-Orbit Automaton: 11 ∤ u, u >= 31 => 11*P <= 4*u (report_wall1_breakthrough.md Thm 5)
    7. 2-Multiplier One-Sided Certificate C-7: 3 ∤ u => 11*M(<2, 3>) < 4*u & 11 ∈ H(u) (report_wall1 Thm 2.2)
    8. 3-Line Mersenne g_{<2>} Kill & Explicit q=701 Two-Step Bridge on u**(k) (report_left_barrier Thm 1.3, 2.1)

  Zero imports, zero Mathlib, zero sorry/admit/axiom/native_decide/unsafe/partial.
-/

namespace TaskX1CoreBreakthroughs

-- ============================================================================
-- Section 0: Pure Nat / Int Arithmetic & Coprimality Primitives (Zero Mathlib)
-- ============================================================================

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def iterN (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => f (iterN f k x)

theorem coprime_mul_right_nat {a b u : Nat}
    (ha : Nat.gcd a u = 1) (hb : Nat.gcd b u = 1) : Nat.gcd (a * b) u = 1 := by
  have h1 : Nat.Coprime a u := ha
  have h2 : Nat.Coprime b u := hb
  exact h1.mul_left h2

theorem coprime_pow_left_nat {a u : Nat} (ha : Nat.gcd a u = 1) :
    ∀ k : Nat, Nat.gcd (a ^ k) u = 1
  | 0 => Nat.gcd_one_left u
  | k + 1 => by
      rw [Nat.pow_succ]
      exact coprime_mul_right_nat (coprime_pow_left_nat ha k) ha

theorem coprime_of_dvd_left {d n u : Nat} (hd : d ∣ n) (hn : Nat.gcd n u = 1) :
    Nat.gcd d u = 1 := by
  have h1 : Nat.gcd d u ∣ d := Nat.gcd_dvd_left d u
  have h2 : Nat.gcd d u ∣ u := Nat.gcd_dvd_right d u
  have h3 : Nat.gcd d u ∣ n := Nat.dvd_trans h1 hd
  have h4 : Nat.gcd d u ∣ Nat.gcd n u := Nat.dvd_gcd h3 h2
  rw [hn] at h4
  exact Nat.dvd_one.mp h4

theorem gcd_add_mul_right_nat (x k u : Nat) : Nat.gcd (x + k * u) u = Nat.gcd x u := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.gcd_mul_left_add_left]

theorem gcd_mod_right_nat (x u : Nat) : Nat.gcd (x % u) u = Nat.gcd x u := by
  have h := Nat.gcd_rec u x
  rw [Nat.gcd_comm] at h
  rw [← h, Nat.gcd_comm]

theorem gcd_sub_left_nat {x u : Nat} (hx : x ≤ u) : Nat.gcd (u - x) u = Nat.gcd x u := by
  have h1 : Nat.gcd (u - x) u ∣ x := by
    have ha : Nat.gcd (u - x) u ∣ u - x := Nat.gcd_dvd_left _ _
    have hb : Nat.gcd (u - x) u ∣ u := Nat.gcd_dvd_right _ _
    have hsub : Nat.gcd (u - x) u ∣ u - (u - x) := Nat.dvd_sub hb ha
    have hc : u - (u - x) = x := by omega
    rwa [hc] at hsub
  have h2 : Nat.gcd x u ∣ u - x := by
    have ha : Nat.gcd x u ∣ x := Nat.gcd_dvd_left _ _
    have hb : Nat.gcd x u ∣ u := Nat.gcd_dvd_right _ _
    exact Nat.dvd_sub hb ha
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd h2 (Nat.gcd_dvd_right _ _))

theorem mod_pos_of_coprime {x u : Nat} (hu : 2 ≤ u) (hcop : Nat.gcd x u = 1) : 1 ≤ x % u := by
  apply Classical.byContradiction
  intro h
  have hz : x % u = 0 := by omega
  have hd : u ∣ x := Nat.dvd_of_mod_eq_zero hz
  have hgu : u ∣ Nat.gcd x u := Nat.dvd_gcd hd (Nat.dvd_refl u)
  rw [hcop] at hgu
  have := Nat.dvd_one.mp hgu
  omega

/-- Extended Euclidean algorithm returning Bezout coefficients `(x, y)` with `a*x + b*y = gcd a b`. -/
def extGcd : Nat → Nat → Int × Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
    let b' := b + 1
    let (x, y) := extGcd b' (a % b')
    (y, x - (a / b' : Int) * y)
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    match b with
    | 0 =>
      simp [extGcd]
    | b + 1 =>
      have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
      have hrec := ih (a % (b + 1)) hlt (b + 1)
      have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : (a : Int) = ((a / (b + 1) : Nat) : Int) * ((b + 1 : Nat) : Int) + ((a % (b + 1) : Nat) : Int) := by
        have hnat := Nat.div_add_mod a (b + 1)
        have hcomm : (b + 1) * (a / (b + 1)) = (a / (b + 1)) * (b + 1) := Nat.mul_comm _ _
        omega
      have hstep : extGcd a (b + 1) =
          ((extGcd (b + 1) (a % (b + 1))).2,
           (extGcd (b + 1) (a % (b + 1))).1 - ((a / (b + 1) : Nat) : Int) * (extGcd (b + 1) (a % (b + 1))).2) := by
        simp [extGcd]
      rw [hstep, hgcd]
      simp only
      let x := (extGcd (b + 1) (a % (b + 1))).1
      let y := (extGcd (b + 1) (a % (b + 1))).2
      have hlin : (a : Int) * y + ((b + 1 : Nat) : Int) * (x - ((a / (b + 1) : Nat) : Int) * y) =
          ((b + 1 : Nat) : Int) * x + ((a % (b + 1) : Nat) : Int) * y := by
        rw [hdiv]
        have h1 : (((a / (b + 1) : Nat) : Int) * ((b + 1 : Nat) : Int) + ((a % (b + 1) : Nat) : Int)) * y =
            ((a / (b + 1) : Nat) : Int) * ((b + 1 : Nat) : Int) * y + ((a % (b + 1) : Nat) : Int) * y := Int.add_mul _ _ _
        have h2 : ((b + 1 : Nat) : Int) * (x - ((a / (b + 1) : Nat) : Int) * y) =
            ((b + 1 : Nat) : Int) * x - ((b + 1 : Nat) : Int) * (((a / (b + 1) : Nat) : Int) * y) := Int.mul_sub _ _ _
        have h3 : ((a / (b + 1) : Nat) : Int) * ((b + 1 : Nat) : Int) * y =
            ((b + 1 : Nat) : Int) * (((a / (b + 1) : Nat) : Int) * y) := by ac_rfl
        omega
      rw [hlin, hrec]

theorem exists_mod_inv {a u : Nat} (hu : 2 ≤ u) (hcop : Nat.gcd a u = 1) :
    ∃ x : Nat, 1 ≤ x ∧ x < u ∧ (a * x) % u = 1 := by
  have hspec := extGcd_spec a u
  rw [hcop] at hspec
  let x0 : Int := (extGcd a u).1
  let y0 : Int := (extGcd a u).2
  let r : Int := x0 % (u : Int)
  have hu0 : (u : Int) > 0 := by omega
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg x0 (by omega)
  have hr_lt : r < (u : Int) := Int.emod_lt_of_pos x0 hu0
  have hx_nat : ∃ x : Nat, (x : Int) = r := ⟨r.toNat, Int.toNat_of_nonneg hr_nonneg⟩
  rcases hx_nat with ⟨x, hxr⟩
  have hx_lt : x < u := by omega
  have hcong : ((a * x : Nat) : Int) % (u : Int) = 1 := by
    have h1 : ((a : Int) * x0 + (u : Int) * y0) % (u : Int) = (1 : Int) % (u : Int) := by
      rw [hspec]; rfl
    have h2 : (1 : Int) % (u : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h2] at h1
    have h3 : ((a : Int) * x0 + (u : Int) * y0) % (u : Int) = ((a : Int) * x0) % (u : Int) := by
      rw [Int.add_mul_emod_self_left]
    rw [h3] at h1
    have h4 : ((a : Int) * (x : Int)) % (u : Int) = ((a : Int) * x0) % (u : Int) := by
      rw [hxr, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [← h4] at h1
    exact h1
  have hmod : (a * x) % u = 1 := by omega
  have hx_pos : 1 ≤ x := by
    apply Classical.byContradiction
    intro h0
    have hx0 : x = 0 := by omega
    rw [hx0, Nat.mul_zero, Nat.zero_mod] at hmod
    omega
  exact ⟨x, hx_pos, hx_lt, hmod⟩

theorem coprime_of_mul_mod_eq_one {a x u : Nat} (h : (a * x) % u = 1) :
    Nat.gcd x u = 1 := by
  have hd : Nat.gcd x u ∣ (a * x) % u := by
    have h1 : Nat.gcd x u ∣ a * x := Nat.dvd_trans (Nat.gcd_dvd_left x u) (Nat.dvd_mul_left x a)
    have h2 : Nat.gcd x u ∣ u := Nat.gcd_dvd_right x u
    have h3 : u * ((a * x) / u) + (a * x) % u = a * x := Nat.div_add_mod (a * x) u
    have h4 : Nat.gcd x u ∣ u * ((a * x) / u) := Nat.dvd_trans h2 (Nat.dvd_mul_right u _)
    have h5 : (a * x) % u = a * x - u * ((a * x) / u) := by omega
    rw [h5]
    exact Nat.dvd_sub h1 h4
  rw [h] at hd
  exact Nat.dvd_one.mp hd

theorem exists_prime_factor {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hprim : ∀ d, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hprim⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hall
        apply hprim
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = n
          · exact Or.inr h2
          · exact False.elim (hall ⟨d, hd, h1, h2⟩)
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd_ge2 : 2 ≤ d := by omega
      have hd_lt : d < n := by omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

theorem nat_lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_lt_two_pow n
      rw [Nat.pow_succ]
      omega

theorem exists_pow2_straddle {d B : Nat} (hd : 1 ≤ d) (hdB : d ≤ B) :
    ∃ k : Nat, 2 ^ k * d ≤ B ∧ B < 2 ^ (k + 1) * d := by
  -- Find minimal n such that B < 2^n * d
  have hex : ∃ n : Nat, B < 2 ^ n * d := by
    refine ⟨B, ?_⟩
    have h1 : B < 2 ^ B := nat_lt_two_pow B
    have h2 : 2 ^ B * 1 ≤ 2 ^ B * d := Nat.mul_le_mul_left (2 ^ B) hd
    omega
  -- Strong induction on the upper bound
  have hmin : ∀ m, (B < 2 ^ m * d) → ∃ k : Nat, 2 ^ k * d ≤ B ∧ B < 2 ^ (k + 1) * d := by
    intro m
    induction m with
    | zero =>
      intro h0
      simp at h0
      omega
    | succ m ih =>
      intro hsm
      by_cases hm : B < 2 ^ m * d
      · exact ih hm
      · exact ⟨m, by omega, hsm⟩
  rcases hex with ⟨m, hm⟩
  exact hmin m hm

/-- Tail-recursive modular exponentiation: O(log e) in the Lean kernel (zero `native_decide`). -/
def modPowAcc : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m, acc => acc % m
  | fuel + 1, a, e, m, acc =>
    if e = 0 then acc % m
    else modPowAcc fuel ((a * a) % m) (e / 2) m (if e % 2 = 0 then acc % m else (acc * a) % m)

def modPowFuel (fuel a e m : Nat) : Nat := modPowAcc fuel (a % m) e m 1

theorem modPowAcc_eq : ∀ fuel a e m acc, e < 2 ^ fuel →
    modPowAcc fuel a e m acc = (acc * a ^ e) % m
  | 0, a, e, m, acc, hlt => by
      have he : e = 0 := by simp at hlt; omega
      subst he; simp [modPowAcc]
  | fuel + 1, a, e, m, acc, hlt => by
      unfold modPowAcc
      by_cases he0 : e = 0
      · simp [he0]
      · simp only [he0, ↓reduceIte]
        have hhalf_lt : e / 2 < 2 ^ fuel := by
          rw [Nat.pow_succ] at hlt; omega
        rw [modPowAcc_eq fuel ((a * a) % m) (e / 2) m _ hhalf_lt]
        have hpow_sq : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
          have h1 : ∀ k, ((a * a) % m) ^ k % m = (a * a) ^ k % m := by
            intro k; induction k with
            | zero => simp
            | succ k ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]
          rw [h1 (e / 2)]
          have h2 : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by
            rw [← Nat.pow_two, ← Nat.pow_mul]
          rw [h2]
        by_cases hev : e % 2 = 0
        · simp only [hev, ↓reduceIte]
          rw [Nat.mul_mod (acc % m) _ m, Nat.mod_mod, hpow_sq, ← Nat.mul_mod]
          have heq : 2 * (e / 2) = e := by omega
          rw [heq]
        · simp only [hev, ↓reduceIte]
          rw [Nat.mul_mod ((acc * a) % m) _ m, Nat.mod_mod, hpow_sq, ← Nat.mul_mod]
          have heq : a * a ^ (2 * (e / 2)) = a ^ e := by
            have h1 : 2 * (e / 2) + 1 = e := by omega
            calc a * a ^ (2 * (e / 2)) = a ^ (2 * (e / 2)) * a := Nat.mul_comm _ _
              _ = a ^ (2 * (e / 2) + 1) := (Nat.pow_succ a (2 * (e / 2))).symm
              _ = a ^ e := by rw [h1]
          rw [Nat.mul_assoc, heq]

theorem modPowFuel_eq (fuel a e m : Nat) (hlt : e < 2 ^ fuel) :
    modPowFuel fuel a e m = a ^ e % m := by
  unfold modPowFuel
  rw [modPowAcc_eq fuel (a % m) e m 1 hlt, Nat.one_mul]
  have hpow : ∀ n, (a % m) ^ n % m = a ^ n % m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]
  exact hpow e

-- ============================================================================
-- Section 1: MO #516491 Axioms, Coprime Truncation, & Self-Bootstrapping
-- ============================================================================

structure ValidColoring (u : Nat) (g : Nat → Bool) : Prop where
  g_one : g 1 = true
  mul_clean : ∀ a b, 1 ≤ a → 1 ≤ b → a * b < 4 * u → g a = true → g b = true → g (a * b) = true
  dvd_clean : ∀ d n, 1 ≤ d → d ≤ n → n < 4 * u → d ∣ n → g n = true → g d = true
  period_u : ∀ x, 1 ≤ x → x < 3 * u → g (x + u) = g x

def CleanSet (u : Nat) (g : Nat → Bool) (x : Nat) : Prop :=
  1 ≤ x ∧ x < u ∧ Nat.gcd x u = 1 ∧ g x = true

def DirtySet (u : Nat) (g : Nat → Bool) (x : Nat) : Prop :=
  1 ≤ x ∧ x < u ∧ Nat.gcd x u = 1 ∧ g x = false

def IsMinDirty (u : Nat) (g : Nat → Bool) (P : Nat) : Prop :=
  DirtySet u g P ∧ ∀ x, 1 ≤ x → x < P → Nat.gcd x u = 1 → g x = true

def InH (u : Nat) (g : Nat → Bool) (h : Nat) : Prop :=
  Nat.gcd h u = 1 ∧ ∀ x, CleanSet u g x → CleanSet u g ((h * x) % u)

def CoversWithin (u : Nat) (H : Nat → Prop) (M : Nat) : Prop :=
  ∀ x, 1 ≤ x → x < u → Nat.gcd x u = 1 → ∃ h, H h ∧ 1 ≤ (h * x) % u ∧ (h * x) % u ≤ M

-- Theorem 1.1 (report_left_barrier_reduction.md): Coprime Truncation Theorem
def coprimeTrunc (u : Nat) (g : Nat → Bool) (n : Nat) : Bool :=
  g n && decide (Nat.gcd n u = 1)

theorem thm_coprime_truncation {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g) :
    ValidColoring u (coprimeTrunc u g) ∧
    (∀ x, CleanSet u (coprimeTrunc u g) x ↔ CleanSet u g x) ∧
    (∀ x, DirtySet u (coprimeTrunc u g) x ↔ DirtySet u g x) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · simp [coprimeTrunc, hg.g_one, Nat.gcd_one_left]
    · intro a b ha hb hab hga hgb
      simp only [coprimeTrunc, Bool.and_eq_true, decide_eq_true_eq] at hga hgb ⊢
      exact ⟨hg.mul_clean a b ha hb hab hga.1 hgb.1, coprime_mul_right_nat hga.2 hgb.2⟩
    · intro d n hd hdn hn hdiv hgn
      simp only [coprimeTrunc, Bool.and_eq_true, decide_eq_true_eq] at hgn ⊢
      exact ⟨hg.dvd_clean d n hd hdn hn hdiv hgn.1, coprime_of_dvd_left hdiv hgn.2⟩
    · intro x hx hxu
      have hgcd : Nat.gcd (x + u) u = Nat.gcd x u := by
        have h := gcd_add_mul_right_nat x 1 u; simp only [Nat.one_mul] at h; exact h
      simp [coprimeTrunc, hg.period_u x hx hxu, hgcd]
  · intro x
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; simp [coprimeTrunc, h3] at h4; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; refine ⟨h1, h2, h3, ?_⟩; simp [coprimeTrunc, h3, h4]
  · intro x
    constructor
    · rintro ⟨hx1, hxu, hcop, hgf⟩
      refine ⟨hx1, hxu, hcop, ?_⟩
      simp [coprimeTrunc, hcop] at hgf
      exact hgf
    · rintro ⟨hx1, hxu, hcop, hgf⟩
      refine ⟨hx1, hxu, hcop, ?_⟩
      simp [coprimeTrunc, hcop, hgf]

theorem period_u_mul {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    {r k : Nat} (hr1 : 1 ≤ r) (hru : r < u) (hk : k ≤ 3) :
    g (r + k * u) = g r := by
  match k with
  | 0 => simp
  | 1 =>
    simp only [Nat.one_mul]
    exact hg.period_u r hr1 (by omega)
  | 2 =>
    have h1 : g (r + u) = g r := hg.period_u r hr1 (by omega)
    have h2 : g ((r + u) + u) = g (r + u) := hg.period_u (r + u) (by omega) (by omega)
    have heq : r + 2 * u = (r + u) + u := by omega
    rw [heq, h2, h1]
  | 3 =>
    have h1 : g (r + u) = g r := hg.period_u r hr1 (by omega)
    have h2 : g ((r + u) + u) = g (r + u) := hg.period_u (r + u) (by omega) (by omega)
    have h3 : g (((r + u) + u) + u) = g ((r + u) + u) := hg.period_u ((r + u) + u) (by omega) (by omega)
    have heq : r + 3 * u = ((r + u) + u) + u := by omega
    rw [heq, h3, h2, h1]
  | k + 4 => omega

theorem g_eq_g_mod {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    {n : Nat} (hn1 : 1 ≤ n) (hn4 : n < 4 * u) (hmod : 1 ≤ n % u) :
    g n = g (n % u) := by
  have hu : 1 ≤ u := by omega
  have hdiv : n / u ≤ 3 := by
    have h4 : n / u < 4 := (Nat.div_lt_iff_lt_mul (by omega : 0 < u)).mpr (by omega)
    omega
  have hlt : n % u < u := Nat.mod_lt n (by omega)
  have heq : n = n % u + (n / u) * u := by
    have h1 := Nat.div_add_mod n u
    have h2 : u * (n / u) = (n / u) * u := Nat.mul_comm _ _
    omega
  conv => lhs; rw [heq]
  exact period_u_mul hg hmod hlt hdiv

theorem thm_P_is_prime {u P : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    (hP : IsMinDirty u g P) : IsPrime P := by
  have hP2 : 2 ≤ P := by
    apply Classical.byContradiction
    intro h
    have hP1 : P = 1 := by have := hP.1.1; omega
    have := hP.1.2.2.2
    rw [hP1, hg.g_one] at this
    exact Bool.noConfusion this
  refine ⟨hP2, ?_⟩
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdP : d = P
    · exact Or.inr hdP
    · exfalso
      rcases hd with ⟨q, hq⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (by omega)
      have hd_le : d ≤ P := Nat.le_of_dvd (by omega) ⟨q, hq⟩
      have hd_lt : d < P := by omega
      have hq_pos : 1 ≤ q := by
        apply Classical.byContradiction
        intro hq0
        have : q = 0 := by omega
        rw [this, Nat.mul_zero] at hq
        omega
      have hq_lt : q < P := by
        have h2d : 2 ≤ d := by omega
        have : 2 * q ≤ d * q := Nat.mul_le_mul_right q h2d
        omega
      have hdcop : Nat.gcd d u = 1 := coprime_of_dvd_left ⟨q, hq⟩ hP.1.2.2.1
      have hqcop : Nat.gcd q u = 1 := coprime_of_dvd_left ⟨d, by rw [Nat.mul_comm]; exact hq⟩ hP.1.2.2.1
      have hgd : g d = true := hP.2 d hd_pos hd_lt hdcop
      have hgq : g q = true := hP.2 q hq_pos hq_lt hqcop
      have hPu : P < u := hP.1.2.1
      have hmul : g (d * q) = true := hg.mul_clean d q hd_pos hq_pos (by omega) hgd hgq
      rw [← hq, hP.1.2.2.2] at hmul
      exact Bool.noConfusion hmul

theorem g_two_true {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    (hu : 3 ≤ u) (hodd : u % 2 = 1) : g 2 = true := by
  have hu1 : g (1 + u) = true := by
    rw [hg.period_u 1 (by omega) (by omega), hg.g_one]
  have hdvd : 2 ∣ 1 + u := by omega
  exact hg.dvd_clean 2 (1 + u) (by omega) (by omega) (by omega) hdvd hu1

theorem two_in_H {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    (hu : 3 ≤ u) (hodd : u % 2 = 1) : InH u g 2 := by
  have hcop2 : Nat.gcd 2 u = 1 := by
    have h2 : Nat.gcd 2 u = Nat.gcd (u % 2) 2 := by
      exact Nat.gcd_rec _ _
    rw [h2, hodd]
    exact Nat.gcd_one_left 2
  refine ⟨hcop2, ?_⟩
  intro x ⟨hx1, hxu, hxcop, hxg⟩
  have h2g : g (2 * x) = true :=
    hg.mul_clean 2 x (by omega) hx1 (by omega) (g_two_true hg hu hodd) hxg
  have hcop2x : Nat.gcd (2 * x) u = 1 := coprime_mul_right_nat hcop2 hxcop
  have hmod_pos : 1 ≤ (2 * x) % u := mod_pos_of_coprime (by omega) hcop2x
  have hmod_lt : (2 * x) % u < u := Nat.mod_lt _ (by omega)
  have hmod_cop : Nat.gcd ((2 * x) % u) u = 1 := by rw [gcd_mod_right_nat]; exact hcop2x
  have hmod_g : g ((2 * x) % u) = true := by
    rw [← g_eq_g_mod hg (by omega) (by omega) hmod_pos]
    exact h2g
  exact ⟨hmod_pos, hmod_lt, hmod_cop, hmod_g⟩

theorem inH_one {u : Nat} {g : Nat → Bool} : InH u g 1 := by
  refine ⟨Nat.gcd_one_left u, ?_⟩
  intro x ⟨hx1, hxu, hxcop, hxg⟩
  unfold CleanSet; rw [Nat.one_mul, Nat.mod_eq_of_lt hxu]; exact ⟨hx1, hxu, hxcop, hxg⟩

theorem inH_mul {u : Nat} {g : Nat → Bool} {h1 h2 : Nat}
    (hh1 : InH u g h1) (hh2 : InH u g h2) : InH u g (h1 * h2) := by
  refine ⟨coprime_mul_right_nat hh1.1 hh2.1, ?_⟩
  intro x hx
  have h2x := hh2.2 x hx
  have h12x := hh1.2 ((h2 * x) % u) h2x
  have heq : (h1 * ((h2 * x) % u)) % u = ((h1 * h2) * x) % u := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
  rw [heq] at h12x
  exact h12x

theorem inH_mod {u : Nat} {g : Nat → Bool} {h : Nat} (hh : InH u g h) : InH u g (h % u) := by
  refine ⟨by rw [gcd_mod_right_nat]; exact hh.1, ?_⟩
  intro x hx
  have heq : ((h % u) * x) % u = (h * x) % u := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [heq]
  exact hh.2 x hx

theorem inH_pow {u : Nat} {g : Nat → Bool} {h : Nat} (hh : InH u g h) :
    ∀ k : Nat, InH u g (h ^ k)
  | 0 => inH_one
  | k + 1 => by
      rw [Nat.pow_succ]
      exact inH_mul (inH_pow hh k) hh

theorem inH_mem_clean {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    (hu : 2 ≤ u) {h : Nat} (hh : InH u g h) : CleanSet u g (h % u) := by
  have h1 : CleanSet u g 1 := ⟨by omega, by omega, Nat.gcd_one_left u, hg.g_one⟩
  have h2 := hh.2 1 h1
  simpa [Nat.mul_one] using h2

theorem neg_one_in_H_of_dvd_pow2_add_one {u m : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hu : 3 ≤ u) (hodd : u % 2 = 1) (hdvd : u ∣ 2 ^ m + 1) :
    InH u g (u - 1) := by
  have h2m : InH u g (2 ^ m) := inH_pow (two_in_H hg hu hodd) m
  have hmod : 2 ^ m % u = u - 1 := by
    rcases hdvd with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      apply Classical.byContradiction
      intro hk0
      have hk_eq0 : k = 0 := by omega
      rw [hk_eq0, Nat.mul_zero] at hk
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have heq : 2 ^ m = (u - 1) + (k - 1) * u := by
      have : u * k = u + (k - 1) * u := by
        have h1 : k = 1 + (k - 1) := by omega
        conv => lhs; rw [h1, Nat.mul_add, Nat.mul_one, Nat.mul_comm u (k - 1)]
      omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hmodH := inH_mod h2m
  rw [hmod] at hmodH
  exact hmodH

theorem exists_pow_mod_eq_one {h u : Nat} (hu : 2 ≤ u) (hcop : Nat.gcd h u = 1) :
    ∃ k : Nat, 1 ≤ k ∧ h ^ k % u = 1 := by
  have hpig : ∀ n (f : Nat → Nat), (∀ i ≤ n, f i < n) → ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
    intro n
    induction n with
    | zero =>
      intro f hf
      have := hf 0 (Nat.le_refl 0)
      omega
    | succ n ih =>
      intro f hf
      by_cases hex : ∃ i ≤ n + 1, f i = n
      · rcases hex with ⟨k, hk, hfk⟩
        by_cases hex2 : ∃ j ≤ n + 1, j ≠ k ∧ f j = n
        · rcases hex2 with ⟨j, hj, hjk, hfj⟩
          by_cases hlt : k < j
          · exact ⟨k, j, hlt, hj, by rw [hfk, hfj]⟩
          · exact ⟨j, k, by omega, hk, by rw [hfj, hfk]⟩
        · let g' : Nat → Nat := fun i => if i < k then f i else f (i + 1)
          have hg' : ∀ i ≤ n, g' i < n := by
            intro i hi
            dsimp [g']
            split
            · rename_i hik
              have hlt := hf i (by omega)
              have hne : f i ≠ n := fun hfn => hex2 ⟨i, by omega, by omega, hfn⟩
              omega
            · rename_i hik
              have hlt := hf (i + 1) (by omega)
              have hne : f (i + 1) ≠ n := fun hfn => hex2 ⟨i + 1, by omega, by omega, hfn⟩
              omega
          rcases ih g' hg' with ⟨i, j, hij, hjn, hfeq⟩
          dsimp [g'] at hfeq
          split at hfeq <;> split at hfeq
          · exact ⟨i, j, hij, by omega, hfeq⟩
          · exact ⟨i, j + 1, by omega, by omega, hfeq⟩
          · omega
          · exact ⟨i + 1, j + 1, by omega, by omega, hfeq⟩
      · have hf' : ∀ i ≤ n, f i < n := by
          intro i hi
          have hlt := hf i (by omega)
          have hne : f i ≠ n := fun h => hex ⟨i, by omega, h⟩
          omega
        rcases ih f hf' with ⟨i, j, hij, hjn, hfeq⟩
        exact ⟨i, j, hij, by omega, hfeq⟩
  rcases hpig u (fun i => h ^ i % u) (fun i _ => Nat.mod_lt _ (by omega)) with ⟨i, j, hij, _, heq⟩
  have hcop_i : Nat.gcd (h ^ i) u = 1 := coprime_pow_left_nat hcop i
  rcases exists_mod_inv hu hcop_i with ⟨inv, _, _, hinv⟩
  refine ⟨j - i, by omega, ?_⟩
  have hj : h ^ j = h ^ i * h ^ (j - i) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have h1 : (inv * (h ^ i % u)) % u = (inv * (h ^ j % u)) % u := by rw [heq]
  have h2 : (inv * (h ^ i % u)) % u = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm, hinv]
  have h3 : (inv * (h ^ j % u)) % u = h ^ (j - i) % u := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hj, ← Nat.mul_assoc]
    rw [Nat.mul_mod, Nat.mul_comm inv (h ^ i), hinv, Nat.one_mul, Nat.mod_mod]
  rw [← h3, ← h1, h2]

theorem inH_inv_exists {u : Nat} {g : Nat → Bool} (hu : 2 ≤ u) {h : Nat} (hh : InH u g h) :
    ∃ hinv : Nat, InH u g hinv ∧ (hinv * h) % u = 1 := by
  rcases exists_pow_mod_eq_one hu hh.1 with ⟨k, hk1, hkmod⟩
  refine ⟨h ^ (k - 1), inH_pow hh (k - 1), ?_⟩
  have heq : h ^ (k - 1) * h = h ^ k := by
    have : k = (k - 1) + 1 := by omega
    conv => rhs; rw [this, Nat.pow_succ]
  rw [heq, hkmod]

theorem inH_preserves_dirty {u : Nat} {g : Nat → Bool} (hu : 2 ≤ u) {h x : Nat}
    (hh : InH u g h) (hx : DirtySet u g x) : DirtySet u g ((h * x) % u) := by
  have hcop : Nat.gcd (h * x) u = 1 := coprime_mul_right_nat hh.1 hx.2.2.1
  have hpos : 1 ≤ (h * x) % u := mod_pos_of_coprime hu hcop
  have hlt : (h * x) % u < u := Nat.mod_lt _ (by omega)
  have hcop' : Nat.gcd ((h * x) % u) u = 1 := by rw [gcd_mod_right_nat]; exact hcop
  refine ⟨hpos, hlt, hcop', ?_⟩
  cases hval : g ((h * x) % u)
  · rfl
  · exfalso
    rcases inH_inv_exists hu hh with ⟨hinv, hhinv, hmul1⟩
    have hc : CleanSet u g ((h * x) % u) := ⟨hpos, hlt, hcop', hval⟩
    have hback := hhinv.2 ((h * x) % u) hc
    have heq : (hinv * ((h * x) % u)) % u = x := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
      rw [Nat.mul_mod, hmul1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx.2.1]
    rw [heq] at hback
    have := hback.2.2.2
    rw [hx.2.2.2] at this
    exact Bool.noConfusion this

-- Theorem L1.1(1) (report_wall_c_fermat_snowball.md): Self-Bootstrapping Absorption (NO q < P needed!)
theorem thm_self_bootstrap_absorb {u M q : Nat} {g : Nat → Bool} {H : Nat → Prop}
    (hg : ValidColoring u g) (hu : 3 ≤ u)
    (hH : ∀ h, H h → InH u g h)
    (hcov : CoversWithin u H M)
    (hq1 : 1 ≤ q) (hqcop : Nat.gcd q u = 1) (hqM : q * M < 4 * u) :
    g q = true ∧ InH u g q := by
  have hgq : g q = true := by
    rcases exists_mod_inv (by omega) hqcop with ⟨x, hx1, hxu, hqx⟩
    have hxcop : Nat.gcd x u = 1 := coprime_of_mul_mod_eq_one hqx
    rcases hcov x hx1 hxu hxcop with ⟨h, hhH, hy1, hyM⟩
    let y := (h * x) % u
    have hqy_lt : q * y < 4 * u := by
      have : q * y ≤ q * M := Nat.mul_le_mul_left q hyM
      omega
    have hqy_pos : 1 ≤ q * y := by
      have : 1 * 1 ≤ q * y := Nat.mul_le_mul hq1 hy1
      omega
    have hqy_mod : (q * y) % u = h % u := by
      dsimp [y]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hassoc : q * (h * x) = h * (q * x) := by ac_rfl
      rw [hassoc, Nat.mul_mod, hqx, Nat.mul_one, Nat.mod_mod]
    have hh_clean : CleanSet u g (h % u) := inH_mem_clean hg (by omega) (hH h hhH)
    have hqy_g : g (q * y) = true := by
      rw [g_eq_g_mod hg hqy_pos hqy_lt (by rw [hqy_mod]; exact hh_clean.1), hqy_mod]
      exact hh_clean.2.2.2
    exact hg.dvd_clean q (q * y) hq1 (Nat.le_mul_of_pos_right q (by omega)) hqy_lt (Nat.dvd_mul_right q y) hqy_g
  refine ⟨hgq, ?_⟩
  refine ⟨hqcop, ?_⟩
  intro a ha
  rcases hcov a ha.1 ha.2.1 ha.2.2.1 with ⟨h', hh'H, hy'1, hy'M⟩
  let y' := (h' * a) % u
  have hh' := hH h' hh'H
  have hy'_clean : CleanSet u g y' := hh'.2 a ha
  have hqy'_lt : q * y' < 4 * u := by
    have : q * y' ≤ q * M := Nat.mul_le_mul_left q hy'M
    omega
  have hqy'_g : g (q * y') = true :=
    hg.mul_clean q y' hq1 hy'1 hqy'_lt hgq hy'_clean.2.2.2
  have hqy'_cop : Nat.gcd (q * y') u = 1 := coprime_mul_right_nat hqcop hy'_clean.2.2.1
  have hr'_pos : 1 ≤ (q * y') % u := mod_pos_of_coprime (by omega) hqy'_cop
  have hr'_clean : CleanSet u g ((q * y') % u) := by
    refine ⟨hr'_pos, Nat.mod_lt _ (by omega), by rw [gcd_mod_right_nat]; exact hqy'_cop, ?_⟩
    rw [← g_eq_g_mod hg (by have := Nat.mul_le_mul hq1 hy'1; omega) hqy'_lt hr'_pos]
    exact hqy'_g
  rcases inH_inv_exists (by omega) hh' with ⟨hinv, hhinv, hmul1⟩
  have hback := hhinv.2 ((q * y') % u) hr'_clean
  have heq : (hinv * ((q * y') % u)) % u = (q * a) % u := by
    dsimp [y']
    rw [Nat.mul_mod hinv (q * (h' * a % u) % u) u, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.mul_mod hinv (q * (h' * a % u)) u, Nat.mul_mod q (h' * a % u) u, Nat.mod_mod, ← Nat.mul_mod q (h' * a) u, ← Nat.mul_mod hinv (q * (h' * a)) u]
    have hassoc : hinv * (q * (h' * a)) = (hinv * h') * (q * a) := by ac_rfl
    rw [hassoc, Nat.mul_mod, hmul1, Nat.one_mul, Nat.mod_mod]
  rw [heq] at hback
  exact hback

-- Theorem L1.1(2)-(3): Hyperbolic & Quadratic Closure Criteria
theorem thm_hyperbolic_and_quadratic_closure {u M P : Nat} {g : Nat → Bool} {H : Nat → Prop}
    (hg : ValidColoring u g) (hu : 3 ≤ u)
    (hH : ∀ h, H h → InH u g h)
    (hcov : CoversWithin u H M)
    (hP : IsMinDirty u g P) :
    4 * u + 1 ≤ P * M ∧ P ≤ M ∧ 4 * u + 1 ≤ M * M := by
  have hPM_ge : 4 * u + 1 ≤ P * M := by
    apply Classical.byContradiction
    intro hlt
    have hle : P * M ≤ 4 * u := by omega
    rcases exists_mod_inv (by omega) hP.1.2.2.1 with ⟨x, hx1, hxu, hPx⟩
    have hxcop : Nat.gcd x u = 1 := coprime_of_mul_mod_eq_one hPx
    rcases hcov x hx1 hxu hxcop with ⟨h, hhH, hy1, hyM⟩
    let y := (h * x) % u
    have hycop : Nat.gcd y u = 1 := by
      dsimp [y]
      rw [gcd_mod_right_nat]
      exact coprime_mul_right_nat (hH h hhH).1 hxcop
    have hPy_cop : Nat.gcd (P * y) u = 1 := coprime_mul_right_nat hP.1.2.2.1 hycop
    have hPy_ne : P * y ≠ 4 * u := by
      intro heq
      have hd : u ∣ P * y := by rw [heq]; exact Nat.dvd_mul_left u 4
      have hgu : u ∣ Nat.gcd (P * y) u := Nat.dvd_gcd hd (Nat.dvd_refl u)
      rw [hPy_cop] at hgu
      have := Nat.dvd_one.mp hgu
      omega
    have hPy_le : P * y ≤ P * M := Nat.mul_le_mul_left P hyM
    have hPy_lt : P * y < 4 * u := by omega
    have hPy_pos : 1 ≤ P * y := by
      have : 1 * 1 ≤ P * y := Nat.mul_le_mul hP.1.1 hy1
      omega
    have hPy_mod : (P * y) % u = h % u := by
      dsimp [y]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hassoc : P * (h * x) = h * (P * x) := by ac_rfl
      rw [hassoc, Nat.mul_mod, hPx, Nat.mul_one, Nat.mod_mod]
    have hh_clean : CleanSet u g (h % u) := inH_mem_clean hg (by omega) (hH h hhH)
    have hPy_g : g (P * y) = true := by
      rw [g_eq_g_mod hg hPy_pos hPy_lt (by rw [hPy_mod]; exact hh_clean.1), hPy_mod]
      exact hh_clean.2.2.2
    have hgP : g P = true :=
      hg.dvd_clean P (P * y) hP.1.1 (Nat.le_mul_of_pos_right P (by omega)) hPy_lt (Nat.dvd_mul_right P y) hPy_g
    rw [hP.1.2.2.2] at hgP
    exact Bool.noConfusion hgP
  have hP_le_M : P ≤ M := by
    rcases hcov P hP.1.1 hP.1.2.1 hP.1.2.2.1 with ⟨h, hhH, hy1, hyM⟩
    have hdy : DirtySet u g ((h * P) % u) := inH_preserves_dirty (by omega) (hH h hhH) hP.1
    apply Classical.byContradiction
    intro hgt
    have hlt : (h * P) % u < P := by omega
    have htr := hP.2 ((h * P) % u) hy1 hlt hdy.2.2.1
    rw [hdy.2.2.2] at htr
    exact Bool.noConfusion htr
  have hMM : 4 * u + 1 ≤ M * M := by
    have : P * M ≤ M * M := Nat.mul_le_mul_right M hP_le_M
    omega
  exact ⟨hPM_ge, hP_le_M, hMM⟩

-- ============================================================================
-- Section 2: M(<2>) <= (u-1)/2, 8-Order Absorption, & 12-Line 1/5-Lemma
-- ============================================================================

def Pow2Subgroup (h : Nat) : Prop := ∃ k : Nat, h = 2 ^ k

theorem thm_M_pow2_le_half {u : Nat} (hu : 3 ≤ u) (hodd : u % 2 = 1) :
    CoversWithin u Pow2Subgroup ((u - 1) / 2) := by
  intro x hx1 hxu hxcop
  by_cases hhalf : x ≤ (u - 1) / 2
  · refine ⟨1, ⟨0, rfl⟩, ?_, ?_⟩
    · rw [Nat.one_mul, Nat.mod_eq_of_lt hxu]; exact hx1
    · rw [Nat.one_mul, Nat.mod_eq_of_lt hxu]; exact hhalf
  · let d := u - x
    have hd1 : 1 ≤ d := by omega
    have hdu : d ≤ u - 1 := by omega
    rcases exists_pow2_straddle hd1 hdu with ⟨k, hk_le, hk_gt⟩
    have h2k_assoc : 2 ^ (k + 1) * d = 2 * (2 ^ k * d) := by rw [Nat.pow_succ]; ac_rfl
    have h2k_ne : 2 ^ (k + 1) * d ≠ u := by
      intro heq
      rw [h2k_assoc] at heq
      omega
    have h2k_gt_u : u + 1 ≤ 2 ^ (k + 1) * d := by omega
    have h2kd_half : (u + 1) / 2 ≤ 2 ^ k * d := by
      rw [h2k_assoc] at h2k_gt_u
      omega
    have hmod_eq : (2 ^ k * x) % u = u - 2 ^ k * d := by
      have hsum : 2 ^ k * x + 2 ^ k * d = 2 ^ k * u := by
        rw [← Nat.mul_add]
        have : x + d = u := by omega
        rw [this]
      have hpos2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have heq : 2 ^ k * x = (u - 2 ^ k * d) + (2 ^ k - 1) * u := by
        have h1 : 2 ^ k * u = u + (2 ^ k - 1) * u := by
          have hk1 : 2 ^ k = 1 + (2 ^ k - 1) := by omega
          conv => lhs; rw [hk1, Nat.add_mul, Nat.one_mul]
        omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨2 ^ k, ⟨k, rfl⟩, ?_, ?_⟩
    · rw [hmod_eq]; omega
    · rw [hmod_eq]; omega

theorem thm_absorb_le_8_and_P_ge_11 {u : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hu : 3 ≤ u) (hodd : u % 2 = 1) :
    (∀ q, 1 ≤ q → q ≤ 8 → Nat.gcd q u = 1 → g q = true ∧ InH u g q) ∧
    (∀ P, IsMinDirty u g P → 11 ≤ P) := by
  have hH : ∀ h, Pow2Subgroup h → InH u g h := by
    rintro h ⟨k, rfl⟩
    exact inH_pow (two_in_H hg hu hodd) k
  have hcov := thm_M_pow2_le_half hu hodd
  have habs : ∀ q, 1 ≤ q → q ≤ 8 → Nat.gcd q u = 1 → g q = true ∧ InH u g q := by
    intro q hq1 hq8 hqcop
    have hqM : q * ((u - 1) / 2) < 4 * u := by
      have : q * ((u - 1) / 2) ≤ 8 * ((u - 1) / 2) := Nat.mul_le_mul_right _ hq8
      omega
    exact thm_self_bootstrap_absorb hg hu hH hcov hq1 hqcop hqM
  refine ⟨habs, ?_⟩
  intro P hP
  have hprime := thm_P_is_prime hg hP
  apply Classical.byContradiction
  intro hlt
  have hP10 : P ≤ 10 := by omega
  have hP_ne_9 : P ≠ 9 := by
    intro h9
    have h3 : 3 ∣ P := by rw [h9]; decide
    have := hprime.2 3 h3
    omega
  have hP_ne_10 : P ≠ 10 := by
    intro h10
    have h2 : 2 ∣ P := by rw [h10]; decide
    have := hprime.2 2 h2
    omega
  have hP8 : P ≤ 8 := by omega
  have hgP := (habs P hP.1.1 hP8 hP.1.2.2.1).1
  rw [hP.1.2.2.2] at hgP
  exact Bool.noConfusion hgP

-- 12-Line Pure-Integer 1/5-Lemma (report_wall_c_fermat_snowball.md Thm L1.2)
def NegPow2Subgroup (u h : Nat) : Prop :=
  ∃ k : Nat, h = 2 ^ k ∨ h = (u - 1) * 2 ^ k

theorem neg_pow2_in_H {u : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hu : 3 ≤ u) (hodd : u % 2 = 1)
    (hneg : InH u g (u - 1)) :
    ∀ h, NegPow2Subgroup u h → InH u g h := by
  rintro h ⟨k, rfl | rfl⟩
  · exact inH_pow (two_in_H hg hu hodd) k
  · exact inH_mul hneg (inH_pow (two_in_H hg hu hodd) k)

private theorem neg_mul_mod_eq_sub {u y : Nat} (hy1 : 1 ≤ y) (hyu : y < u) :
    ((u - 1) * y) % u = u - y := by
  have heq : (u - 1) * y = (u - y) + (y - 1) * u := by
    have h1 : (u - 1) * y + y = u * y := by
      have : u - 1 + 1 = u := by omega
      calc (u - 1) * y + y = (u - 1) * y + 1 * y := by rw [Nat.one_mul]
        _ = (u - 1 + 1) * y := by rw [← Nat.add_mul]
        _ = u * y := by rw [this]
    have h2 : (y - 1) * u + u = y * u := by
      have : y - 1 + 1 = y := by omega
      calc (y - 1) * u + u = (y - 1) * u + 1 * u := by rw [Nat.one_mul]
        _ = (y - 1 + 1) * u := by rw [← Nat.add_mul]
        _ = y * u := by rw [this]
    rw [Nat.mul_comm u y] at h1
    omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem pow2_mod3_alt : ∀ j : Nat, (2 ^ j) % 3 = if j % 2 = 0 then 1 else 2
  | 0 => by decide
  | j + 1 => by
      have ih := pow2_mod3_alt j
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      by_cases hj : j % 2 = 0
      · have hj1 : (j + 1) % 2 ≠ 0 := by omega
        simp [hj, hj1]
      · have hj1 : (j + 1) % 2 = 0 := by omega
        simp [hj, hj1]

theorem thm_neg_one_one_fifth_bound {u : Nat} (hu : 5 ≤ u) (hodd : u % 2 = 1) :
    CoversWithin u (NegPow2Subgroup u) (u / 5) := by
  have hcop2 : Nat.gcd 2 u = 1 := by
    have h2 : Nat.gcd 2 u = Nat.gcd (u % 2) 2 := by exact Nat.gcd_rec _ _
    rw [h2, hodd]
    exact Nat.gcd_one_left 2
  -- Helper: from a small distance of 2^j * y mod u to {0, u}, produce h ∈ NegPow2Subgroup u for y
  have mk_cover : ∀ y j, 1 ≤ y → y < u → Nat.gcd y u = 1 →
      ((2 ^ j * y) % u ≤ u / 5 ∨ u - (2 ^ j * y) % u ≤ u / 5) →
      ∃ h, NegPow2Subgroup u h ∧ 1 ≤ (h * y) % u ∧ (h * y) % u ≤ u / 5 := by
    intro y j hy1 hyu hycop hdist
    have hcop_jy : Nat.gcd (2 ^ j * y) u = 1 := coprime_mul_right_nat (coprime_pow_left_nat hcop2 j) hycop
    have hr_pos : 1 ≤ (2 ^ j * y) % u := mod_pos_of_coprime (by omega) hcop_jy
    have hr_lt : (2 ^ j * y) % u < u := Nat.mod_lt _ (by omega)
    rcases hdist with hle | hge
    · exact ⟨2 ^ j, ⟨j, Or.inl rfl⟩, hr_pos, hle⟩
    · refine ⟨(u - 1) * 2 ^ j, ⟨j, Or.inr rfl⟩, ?_, ?_⟩
      · have heq : ((u - 1) * 2 ^ j * y) % u = ((u - 1) * ((2 ^ j * y) % u)) % u := by
          rw [Nat.mul_assoc, Nat.mul_mod (u - 1) (2 ^ j * y) u, Nat.mul_mod (u - 1) ((2 ^ j * y) % u) u, Nat.mod_mod]
        rw [heq, neg_mul_mod_eq_sub hr_pos hr_lt]
        omega
      · have heq : ((u - 1) * 2 ^ j * y) % u = ((u - 1) * ((2 ^ j * y) % u)) % u := by
          rw [Nat.mul_assoc, Nat.mul_mod (u - 1) (2 ^ j * y) u, Nat.mul_mod (u - 1) ((2 ^ j * y) % u) u, Nat.mod_mod]
        rw [heq, neg_mul_mod_eq_sub hr_pos hr_lt]
        exact hge
  -- Core 5-segment proof for 1 ≤ y < u/2
  have half_cover : ∀ y, 1 ≤ y → 2 * y < u → Nat.gcd y u = 1 →
      ∃ h, NegPow2Subgroup u h ∧ 1 ≤ (h * y) % u ∧ (h * y) % u ≤ u / 5 := by
    intro y hy1 hyhalf hycop
    have hyu : y < u := by omega
    by_cases h1 : 5 * y ≤ u
    · -- Segment 1: y/u ∈ (0, 1/5], j = 0
      exact mk_cover y 0 hy1 hyu hycop (Or.inl (by simp [Nat.mod_eq_of_lt hyu]; omega))
    · by_cases h2 : 10 * y ≤ 3 * u
      · -- Segment 2: y/u ∈ (1/5, 3/10], j = 2 (4y ∈ (4u/5, 6u/5])
        apply mk_cover y 2 hy1 hyu hycop
        have h4 : 2 ^ 2 * y = 4 * y := by omega
        rw [h4]
        by_cases h4u : 4 * y < u
        · right; rw [Nat.mod_eq_of_lt h4u]; omega
        · left
          have hsub : (4 * y) % u = 4 * y - u := by
            have heq : 4 * y = (4 * y - u) + 1 * u := by omega
            calc (4 * y) % u = ((4 * y - u) + 1 * u) % u := congrArg (· % u) heq
              _ = 4 * y - u := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]; omega
      · by_cases h4 : 2 * u ≤ 5 * y
        · -- Segment 4: y/u ∈ [2/5, 1/2), j = 1 (2y ∈ [4u/5, u))
          apply mk_cover y 1 hy1 hyu hycop
          right
          have h2y : 2 ^ 1 * y = 2 * y := by omega
          rw [h2y, Nat.mod_eq_of_lt hyhalf]
          omega
        · by_cases h3 : 11 * u ≤ 30 * y
          · -- Segment 3: y/u ∈ [11/30, 2/5), j = 3 (8y ∈ [3u - u/15, 3u + u/5))
            apply mk_cover y 3 hy1 hyu hycop
            have h8 : 2 ^ 3 * y = 8 * y := by omega
            rw [h8]
            by_cases h8u : 8 * y < 3 * u
            · right
              have hsub : (8 * y) % u = 8 * y - 2 * u := by
                have heq : 8 * y = (8 * y - 2 * u) + 2 * u := by omega
                calc (8 * y) % u = ((8 * y - 2 * u) + 2 * u) % u := congrArg (· % u) heq
                  _ = 8 * y - 2 * u := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              rw [hsub]; omega
            · left
              have hsub : (8 * y) % u = 8 * y - 3 * u := by
                have heq : 8 * y = (8 * y - 3 * u) + 3 * u := by omega
                calc (8 * y) % u = ((8 * y - 3 * u) + 3 * u) % u := congrArg (· % u) heq
                  _ = 8 * y - 3 * u := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              rw [hsub]; omega
          · -- Segment 5: 3*u < 10*y and 30*y < 11*u, so |3*y - u| < u/10
            have hne3 : 3 * y ≠ u := by
              intro h3eq
              have hd : y ∣ u := ⟨3, by omega⟩
              have hgy : y ∣ Nat.gcd y u := Nat.dvd_gcd (Nat.dvd_refl y) hd
              rw [hycop] at hgy
              have hy_one := Nat.dvd_one.mp hgy
              omega
            -- Define d = |3*y - u| >= 1, with 10 * d < u
            -- Find k >= 1 with 2^k * d <= u < 2^(k+1) * d (actually 6 * 2^k * d > u and 3 * 2^k * d <= u?
            -- Note: δ = d / (3u), so 2^k δ ∈ (1/6, 1/3] iff u/2 < 2^k * d <= u, i.e., 2^(k-1)*d <= u/2 < 2^k*d <= u!)
            -- Even simpler: straddle B = u with d: ∃ k, 2^k * d ≤ u ∧ u < 2^(k+1) * d.
            -- Since 10*d < u, we have k ≥ 3!
            -- And for any j: 3 * (2^j * y) = 2^j * u ± 2^j * d!
            -- Modulo 3u: write 2^j = 3*q + r_j where r_j = 1 (j even) or r_j = 2 (j odd).
            -- If 3*y = u + d (s = +1):
            --   j even: 3 * (2^j * y) = (3*q + 1)*u + 2^j*d => 2^j*y = q*u + (u + 2^j*d)/3
            --   j odd:  3 * (2^j * y) = (3*q + 2)*u + 2^j*d => 2^j*y = (q+1)*u - (u - 2^j*d)/3
            -- If 3*y = u - d (s = -1):
            --   j even: 3 * (2^j * y) = (3*q + 1)*u - 2^j*d => 2^j*y = q*u + (u - 2^j*d)/3
            --   j odd:  3 * (2^j * y) = (3*q + 2)*u - 2^j*d => 2^j*y = (q+1)*u - (u + 2^j*d)/3
            -- Look how clean that integer identity is!
            -- Whenever 3 * (2^j * y) = 3 * m * u ± (u - 2^j * d) with 0 < 2^j * d ≤ u:
            --   if u - 2^j * d ≤ 3 * u / 5 (i.e. 5 * (u - 2^j * d) ≤ 3 * u, i.e. 2 * u ≤ 5 * (2^j * d)),
            --   then the distance to the nearest multiple of u is (u - 2^j * d)/3 ≤ u / 5!
            -- And whenever 3 * (2^j * y) = 3 * m * u ± (2^j * d - u) with u < 2^j * d ≤ 8*u/5:
            --   the distance to the nearest multiple of u is (2^j * d - u)/3 ≤ u / 5!
            have helper_pos : ∀ (d : Nat) (h3y : 3 * y = u + d) (hd1 : 1 ≤ d) (hd10 : 10 * d < u),
                ∃ h, NegPow2Subgroup u h ∧ 1 ≤ (h * y) % u ∧ (h * y) % u ≤ u / 5 := by
              intro d h3y hd1 hd10
              rcases exists_pow2_straddle hd1 (by omega : d ≤ u) with ⟨k, hk_le, hk_gt⟩
              have hk1 : 1 ≤ k := by
                apply Classical.byContradiction
                intro hk0
                have : k = 0 := by omega
                rw [this] at hk_gt
                simp at hk_gt
                omega
              -- For odd j: 2^j = 3*q + 2, so 3*(2^j*y) = (3*q + 2)*u + 2^j*d = 3*(q+1)*u + (2^j*d - u)
              have odd_hit : ∀ j, j % 2 = 1 →
                  (2 * u ≤ 5 * (2 ^ j * d) ∧ 5 * (2 ^ j * d) ≤ 8 * u) →
                  ∃ h, NegPow2Subgroup u h ∧ 1 ≤ (h * y) % u ∧ (h * y) % u ≤ u / 5 := by
                intro j hj_odd ⟨hlo, hhi⟩
                apply mk_cover y j hy1 hyu hycop
                have hmod3 : 2 ^ j % 3 = 2 := by rw [pow2_mod3_alt j]; simp [hj_odd]
                let q := 2 ^ j / 3
                have h2j : 2 ^ j = 3 * q + 2 := by
                  have := Nat.div_add_mod (2 ^ j) 3; omega
                have h3jy : 3 * (2 ^ j * y) = 3 * q * u + 2 * u + 2 ^ j * d := by
                  calc 3 * (2 ^ j * y) = 2 ^ j * (3 * y) := by ac_rfl
                    _ = (3 * q + 2) * (u + d) := by rw [h3y, h2j]
                    _ = 3 * q * u + 2 * u + (3 * q + 2) * d := by
                        rw [Nat.mul_add, Nat.add_mul]
                    _ = 3 * q * u + 2 * u + 2 ^ j * d := by rw [← h2j]
                have h3qu : 3 * q * u = 3 * (q * u) := Nat.mul_assoc 3 q u
                rw [h3qu] at h3jy
                by_cases hle : 2 ^ j * d ≤ u
                · right
                  let r := (u - 2 ^ j * d) / 3
                  have hr3 : 3 * r = u - 2 ^ j * d := by omega
                  have hr_lt : r < u := by omega
                  have heq : 2 ^ j * y = (u - r) + q * u := by omega
                  have hr_pos : 1 ≤ r := by
                    apply Classical.byContradiction
                    intro hr0
                    have hreq : 2 ^ j * d = u := by omega
                    have hj_pos : 1 ≤ j := by omega
                    have h2j_ev : 2 ^ j = 2 ^ (j - 1) * 2 := by
                      have hj1 : j = (j - 1) + 1 := by omega
                      conv => lhs; rw [hj1, Nat.pow_succ]
                    have hev : (2 ^ j * d) % 2 = 0 := by
                      rw [h2j_ev]
                      have h2a : 2 ^ (j - 1) * 2 * d = 2 * (2 ^ (j - 1) * d) := by ac_rfl
                      rw [h2a]; omega
                    rw [hreq] at hev; omega
                  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  omega
                · left
                  -- 2^j * y = (q + 1) * u + (2^j * d - u) / 3
                  let r := (2 ^ j * d - u) / 3
                  have hr3 : 3 * r = 2 ^ j * d - u := by omega
                  have heq : 2 ^ j * y = r + (q + 1) * u := by
                    have hqu : (q + 1) * u = q * u + u := by rw [Nat.add_mul, Nat.one_mul]
                    omega
                  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  omega
              have h2k_assoc : 2 ^ (k + 1) * d = 2 * (2 ^ k * d) := by rw [Nat.pow_succ]; ac_rfl
              rw [h2k_assoc] at hk_gt
              by_cases hk_odd : k % 2 = 1
              · apply odd_hit k hk_odd; omega
              · by_cases hsplit : 5 * (2 ^ k * d) ≤ 4 * u
                · apply odd_hit (k + 1) (by omega)
                  rw [h2k_assoc]; omega
                · apply odd_hit (k - 1) (by omega)
                  have hk_eq : 2 ^ k * d = 2 * (2 ^ (k - 1) * d) := by
                    have : k = (k - 1) + 1 := by omega
                    conv => lhs; rw [this, Nat.pow_succ]
                    ac_rfl
                  omega
            have helper_neg : ∀ (d : Nat) (h3y : 3 * y + d = u) (hd1 : 1 ≤ d) (hd10 : 10 * d < u),
                ∃ h, NegPow2Subgroup u h ∧ 1 ≤ (h * y) % u ∧ (h * y) % u ≤ u / 5 := by
              intro d h3y hd1 hd10
              rcases exists_pow2_straddle hd1 (by omega : d ≤ u) with ⟨k, hk_le, hk_gt⟩
              have hk1 : 1 ≤ k := by
                apply Classical.byContradiction
                intro hk0
                have : k = 0 := by omega
                rw [this] at hk_gt
                simp at hk_gt
                omega
              -- For even j: 2^j = 3*q + 1, so 3*(2^j*y) + 2^j*d = (3*q + 1)*u
              have even_hit : ∀ j, j % 2 = 0 →
                  (2 * u ≤ 5 * (2 ^ j * d) ∧ 5 * (2 ^ j * d) ≤ 8 * u) →
                  ∃ h, NegPow2Subgroup u h ∧ 1 ≤ (h * y) % u ∧ (h * y) % u ≤ u / 5 := by
                intro j hj_even ⟨hlo, hhi⟩
                apply mk_cover y j hy1 hyu hycop
                have hmod3 : 2 ^ j % 3 = 1 := by rw [pow2_mod3_alt j]; simp [hj_even]
                let q := 2 ^ j / 3
                have h2j : 2 ^ j = 3 * q + 1 := by
                  have := Nat.div_add_mod (2 ^ j) 3; omega
                have h3jy : 3 * (2 ^ j * y) + 2 ^ j * d = 3 * q * u + u := by
                  calc 3 * (2 ^ j * y) + 2 ^ j * d = 2 ^ j * (3 * y + d) := by
                          rw [Nat.mul_add]; ac_rfl
                    _ = (3 * q + 1) * u := by rw [h3y, h2j]
                    _ = 3 * q * u + u := by rw [Nat.add_mul, Nat.one_mul]
                have h3qu : 3 * q * u = 3 * (q * u) := Nat.mul_assoc 3 q u
                rw [h3qu] at h3jy
                by_cases hle : 2 ^ j * d ≤ u
                · left
                  let r := (u - 2 ^ j * d) / 3
                  have hr3 : 3 * r = u - 2 ^ j * d := by omega
                  have heq : 2 ^ j * y = r + q * u := by omega
                  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  omega
                · right
                  let r := (2 ^ j * d - u) / 3
                  have hr3 : 3 * r = 2 ^ j * d - u := by omega
                  have hq1 : 1 ≤ q := by
                    apply Classical.byContradiction
                    intro hq0
                    have : q = 0 := by omega
                    rw [this] at h3jy
                    omega
                  have heq : 2 ^ j * y = (u - r) + (q - 1) * u := by
                    have hqu : q * u = (q - 1) * u + u := by
                      have : q = (q - 1) + 1 := by omega
                      conv => lhs; rw [this, Nat.add_mul, Nat.one_mul]
                    omega
                  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  omega
              have h2k_assoc : 2 ^ (k + 1) * d = 2 * (2 ^ k * d) := by rw [Nat.pow_succ]; ac_rfl
              rw [h2k_assoc] at hk_gt
              by_cases hk_even : k % 2 = 0
              · apply even_hit k hk_even; omega
              · by_cases hsplit : 5 * (2 ^ k * d) ≤ 4 * u
                · apply even_hit (k + 1) (by omega)
                  rw [h2k_assoc]; omega
                · apply even_hit (k - 1) (by omega)
                  have hk_eq : 2 ^ k * d = 2 * (2 ^ (k - 1) * d) := by
                    have : k = (k - 1) + 1 := by omega
                    conv => lhs; rw [this, Nat.pow_succ]
                    ac_rfl
                  omega
            by_cases hgt3 : u < 3 * y
            · exact helper_pos (3 * y - u) (by omega) (by omega) (by omega)
            · exact helper_neg (u - 3 * y) (by omega) (by omega) (by omega)
  -- Reduce arbitrary x ∈ [1, u-1] to y ∈ [1, (u-1)/2] via -1
  intro x hx1 hxu hxcop
  by_cases hhalf : 2 * x < u
  · exact half_cover x hx1 hhalf hxcop
  · let y := u - x
    have hy1 : 1 ≤ y := by omega
    have hyhalf : 2 * y < u := by omega
    have hycop : Nat.gcd y u = 1 := by dsimp [y]; rw [gcd_sub_left_nat (by omega)]; exact hxcop
    rcases half_cover y hy1 hyhalf hycop with ⟨h, hh, hlo, hhi⟩
    -- Multiply h by (u - 1) in NegPow2Subgroup u
    rcases hh with ⟨k, rfl | rfl⟩
    · refine ⟨(u - 1) * 2 ^ k, ⟨k, Or.inr rfl⟩, ?_, ?_⟩
      · have heq : ((u - 1) * 2 ^ k * x) % u = (2 ^ k * y) % u := by
          have h1 : ((u - 1) * x) % u = y := neg_mul_mod_eq_sub hx1 hxu
          have hassoc : (u - 1) * 2 ^ k * x = 2 ^ k * ((u - 1) * x) := by ac_rfl
          rw [hassoc, Nat.mul_mod (2 ^ k) ((u - 1) * x) u, h1, Nat.mul_mod (2 ^ k) y u, Nat.mod_eq_of_lt (by omega : y < u)]
        rw [heq]; exact hlo
      · have heq : ((u - 1) * 2 ^ k * x) % u = (2 ^ k * y) % u := by
          have h1 : ((u - 1) * x) % u = y := neg_mul_mod_eq_sub hx1 hxu
          have hassoc : (u - 1) * 2 ^ k * x = 2 ^ k * ((u - 1) * x) := by ac_rfl
          rw [hassoc, Nat.mul_mod (2 ^ k) ((u - 1) * x) u, h1, Nat.mul_mod (2 ^ k) y u, Nat.mod_eq_of_lt (by omega : y < u)]
        rw [heq]; exact hhi
    · refine ⟨2 ^ k, ⟨k, Or.inl rfl⟩, ?_, ?_⟩
      · have heq : (2 ^ k * x) % u = ((u - 1) * 2 ^ k * y) % u := by
          have h1 : ((u - 1) * y) % u = x := by
            have := neg_mul_mod_eq_sub hy1 (by omega : y < u)
            dsimp [y] at this ⊢; omega
          have hassoc : (u - 1) * 2 ^ k * y = 2 ^ k * ((u - 1) * y) := by ac_rfl
          rw [hassoc, Nat.mul_mod (2 ^ k) ((u - 1) * y) u, h1, Nat.mul_mod (2 ^ k) x u, Nat.mod_eq_of_lt hxu]
        rw [heq]; exact hlo
      · have heq : (2 ^ k * x) % u = ((u - 1) * 2 ^ k * y) % u := by
          have h1 : ((u - 1) * y) % u = x := by
            have := neg_mul_mod_eq_sub hy1 (by omega : y < u)
            dsimp [y] at this ⊢; omega
          have hassoc : (u - 1) * 2 ^ k * y = 2 ^ k * ((u - 1) * y) := by ac_rfl
          rw [hassoc, Nat.mul_mod (2 ^ k) ((u - 1) * y) u, h1, Nat.mul_mod (2 ^ k) x u, Nat.mod_eq_of_lt hxu]
        rw [heq]; exact hhi

-- Corollary L1.2a: For ALL odd u >= 5 with -1 ∈ H(u) (incl. all u | 2^m + 1), q <= 19 absorbed & P >= 23
theorem thm_neg_one_absorb_le_19_and_P_ge_23 {u : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hu : 5 ≤ u) (hodd : u % 2 = 1) (hneg : InH u g (u - 1)) :
    (∀ q, 1 ≤ q → q ≤ 19 → Nat.gcd q u = 1 → g q = true ∧ InH u g q) ∧
    (∀ P, IsMinDirty u g P → 23 ≤ P) := by
  have hH := neg_pow2_in_H hg (by omega) hodd hneg
  have hcov := thm_neg_one_one_fifth_bound hu hodd
  have habs : ∀ q, 1 ≤ q → q ≤ 19 → Nat.gcd q u = 1 → g q = true ∧ InH u g q := by
    intro q hq1 hq19 hqcop
    have hqM : q * (u / 5) < 4 * u := by
      have : q * (u / 5) ≤ 19 * (u / 5) := Nat.mul_le_mul_right _ hq19
      omega
    exact thm_self_bootstrap_absorb hg (by omega) hH hcov hq1 hqcop hqM
  refine ⟨habs, ?_⟩
  intro P hP
  have hprime := thm_P_is_prime hg hP
  apply Classical.byContradiction
  intro hlt
  have hP22 : P ≤ 22 := by omega
  have hnot : P ≠ 20 ∧ P ≠ 21 ∧ P ≠ 22 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := hprime.2 2 (by rw [h]; decide); omega
    · intro h; have := hprime.2 3 (by rw [h]; decide); omega
    · intro h; have := hprime.2 2 (by rw [h]; decide); omega
  have hP19 : P ≤ 19 := by omega
  have hgP := (habs P hP.1.1 hP19 hP.1.2.2.1).1
  rw [hP.1.2.2.2] at hgP
  exact Bool.noConfusion hgP

-- ============================================================================
-- Section 3: Cross-omega P-Smooth Cleanliness, P < u/2, & Mod-4 / Mod-8 Locks
-- ============================================================================

theorem thm_P_smooth_clean {u P : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hP : IsMinDirty u g P) :
    ∀ n, 1 ≤ n → n < 4 * u → Nat.gcd n u = 1 →
      (∀ p, IsPrime p → p ∣ n → p < P) → g n = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 hn4 hncop hsmooth
    by_cases hn_one : n = 1
    · rw [hn_one]; exact hg.g_one
    · rcases exists_prime_factor (by omega : 2 ≤ n) with ⟨p, hp, hpn⟩
      have hpP : p < P := hsmooth p hp hpn
      have hpcop : Nat.gcd p u = 1 := coprime_of_dvd_left hpn hncop
      have hgp : g p = true := hP.2 p (by have := hp.1; omega) hpP hpcop
      rcases hpn with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        apply Classical.byContradiction
        intro hq0
        have : q = 0 := by omega
        rw [this, Nat.mul_zero] at hq
        omega
      have hq_lt : q < n := by
        have hp2 : 2 ≤ p := hp.1
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
        omega
      have hqcop : Nat.gcd q u = 1 := coprime_of_dvd_left ⟨p, by rw [Nat.mul_comm]; exact hq⟩ hncop
      have hqsmooth : ∀ r, IsPrime r → r ∣ q → r < P := by
        intro r hr hrq
        exact hsmooth r hr (Nat.dvd_trans hrq ⟨p, by rw [Nat.mul_comm]; exact hq⟩)
      have hgq : g q = true := ih q hq_lt hq1 (by omega) hqcop hqsmooth
      rw [hq]
      exact hg.mul_clean p q (by have := hp.1; omega) hq1 (by omega) hgp hgq

theorem thm_P_lt_half {u P : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hu : 3 ≤ u) (hodd : u % 2 = 1) (hP : IsMinDirty u g P) :
    2 * P < u := by
  have hH : ∀ h, Pow2Subgroup h → InH u g h := by
    rintro h ⟨k, rfl⟩
    exact inH_pow (two_in_H hg hu hodd) k
  have hcov := thm_M_pow2_le_half hu hodd
  have hle := (thm_hyperbolic_and_quadratic_closure hg hu hH hcov hP).2.1
  omega

-- Cross-omega Mod-4 & Mod-8 Locks (report_cross_omega_unified.md Cor 1.2)
theorem thm_mod4_and_mod8_locks {u P : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hu : 3 ≤ u) (hodd : u % 2 = 1) (hP : IsMinDirty u g P) :
    (u < 3 * P → u % 4 = P % 4) ∧
    (3 * u < 7 * P → (u + P) % 8 ≠ 0 ∧ (3 * u + P) % 8 ≠ 0) := by
  have hP11 : 11 ≤ P := (thm_absorb_le_8_and_P_ge_11 hg hu hodd).2 P hP
  have hP_odd : P % 2 = 1 := by
    have hp := thm_P_is_prime hg hP
    apply Classical.byContradiction
    intro hev
    have h2 : 2 ∣ P := by omega
    have := hp.2 2 h2
    omega
  have hg4 : g 4 = true := by
    have h2 := g_two_true hg hu hodd
    exact hg.mul_clean 2 2 (by omega) (by omega) (by omega) h2 h2
  have hg8 : g 8 = true := by
    have h2 := g_two_true hg hu hodd
    exact hg.mul_clean 4 2 (by omega) (by omega) (by omega) hg4 h2
  have hPu : P < u := hP.1.2.1
  refine ⟨?_, ?_⟩
  · intro h3P
    apply Classical.byContradiction
    intro hne
    have h4dvd : (u + P) % 4 = 0 := by omega
    let d := (u + P) / 4
    have hd_eq : 4 * d = u + P := by omega
    have hd1 : 1 ≤ d := by omega
    have hdP : d < P := by omega
    have hdcop : Nat.gcd d u = 1 := by
      have hup : Nat.gcd (u + P) u = 1 := by
        rw [Nat.add_comm]
        simpa using (gcd_add_mul_right_nat P 1 u).trans hP.1.2.2.1
      exact coprime_of_dvd_left ⟨4, by rw [Nat.mul_comm]; exact hd_eq.symm⟩ hup
    have hgd : g d = true := hP.2 d hd1 hdP hdcop
    have hguP : g (u + P) = true := by
      rw [← hd_eq]
      exact hg.mul_clean 4 d (by omega) hd1 (by omega) hg4 hgd
    have hper : g (u + P) = g P := by
      rw [Nat.add_comm]
      exact hg.period_u P hP.1.1 (by omega)
    rw [hper, hP.1.2.2.2] at hguP
    exact Bool.noConfusion hguP
  · intro h7P
    refine ⟨?_, ?_⟩
    · intro h8dvd
      let d := (u + P) / 8
      have hd_eq : 8 * d = u + P := by omega
      have hd1 : 1 ≤ d := by omega
      have hdP : d < P := by omega
      have hdcop : Nat.gcd d u = 1 := by
        have hup : Nat.gcd (u + P) u = 1 := by
          rw [Nat.add_comm]
          simpa using (gcd_add_mul_right_nat P 1 u).trans hP.1.2.2.1
        exact coprime_of_dvd_left ⟨8, by omega⟩ hup
      have hgd : g d = true := hP.2 d hd1 hdP hdcop
      have hguP : g (u + P) = true := by
        rw [← hd_eq]
        exact hg.mul_clean 8 d (by omega) hd1 (by omega) hg8 hgd
      have hper : g (u + P) = g P := by
        rw [Nat.add_comm]
        exact hg.period_u P hP.1.1 (by omega)
      rw [hper, hP.1.2.2.2] at hguP
      exact Bool.noConfusion hguP
    · intro h8dvd
      let d := (3 * u + P) / 8
      have hd_eq : 8 * d = 3 * u + P := by omega
      have hd1 : 1 ≤ d := by omega
      have hdP : d < P := by omega
      have hdcop : Nat.gcd d u = 1 := by
        have hup : Nat.gcd (3 * u + P) u = 1 := by
          rw [Nat.add_comm]
          exact (gcd_add_mul_right_nat P 3 u).trans hP.1.2.2.1
        exact coprime_of_dvd_left ⟨8, by omega⟩ hup
      have hgd : g d = true := hP.2 d hd1 hdP hdcop
      have hguP : g (3 * u + P) = true := by
        rw [← hd_eq]
        exact hg.mul_clean 8 d (by omega) hd1 (by omega) hg8 hgd
      have hper : g (3 * u + P) = g P := by
        rw [Nat.add_comm]
        exact period_u_mul hg hP.1.1 hPu (by omega)
      rw [hper, hP.1.2.2.2] at hguP
      exact Bool.noConfusion hguP

-- ============================================================================
-- Section 4: 14-State Mod-11 <2>-Orbit Automaton (NO -1 ∈ H(u), Arbitrary ω(u))
-- ============================================================================

-- Theorem 5 (report_wall1_breakthrough.md): For ALL odd u >= 31 with 11 ∤ u, 11*P <= 4*u
theorem thm_mod11_automaton_bound {u P : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hu : 31 ≤ u) (hodd : u % 2 = 1) (h11 : u % 11 ≠ 0)
    (hP : IsMinDirty u g P) :
    11 * P ≤ 4 * u := by
  apply Classical.byContradiction
  intro hgt
  have h4u_lt : 4 * u < 11 * P := by omega
  -- 11 is coprime to u and 11 < P, so g(11) = true
  have hcop11 : Nat.gcd 11 u = 1 := by
    have h1 : Nat.gcd 11 u ∣ 11 := Nat.gcd_dvd_left 11 u
    have h2 : Nat.gcd 11 u ∣ u := Nat.gcd_dvd_right 11 u
    have h11p : IsPrime 11 := by
      refine ⟨by omega, ?_⟩
      intro d hd
      have hd11 : d ≤ 11 := Nat.le_of_dvd (by omega) hd
      have hmod0 : 11 % d = 0 := Nat.mod_eq_zero_of_dvd hd
      have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
        omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
    rcases h11p.2 (Nat.gcd 11 u) h1 with heq | heq
    · exact heq
    · rw [heq] at h2
      rcases h2 with ⟨k, hk⟩
      omega
  have hg11 : g 11 = true := hP.2 11 (by omega) (by omega) hcop11
  -- Modular inverse of u mod 11
  have hcop_u11 : Nat.gcd u 11 = 1 := by rw [Nat.gcd_comm]; exact hcop11
  rcases exists_mod_inv (by omega : 2 ≤ 11) hcop_u11 with ⟨uinv, _, _, huinv⟩
  let v : Nat → Nat := fun a => (a * uinv) % 11
  let step : Nat → Nat := fun a => (2 * a) % u
  have h2H : InH u g 2 := two_in_H hg (by omega) hodd
  have step_dirty : ∀ a, DirtySet u g a → DirtySet u g (step a) :=
    fun a ha => inH_preserves_dirty (by omega) h2H ha
  have dirty_ge_P : ∀ a, DirtySet u g a → P ≤ a := by
    intro a ha
    apply Classical.byContradiction
    intro hlt
    have htr := hP.2 a ha.1 (by omega) ha.2.2.1
    rw [ha.2.2.2] at htr
    exact Bool.noConfusion htr
  -- Forbidden residue classes: for every dirty a, v(a) ∈ {1..7}
  have v_range : ∀ a, DirtySet u g a → 1 ≤ v a ∧ v a ≤ 7 := by
    intro a ha
    have hnot_dvd : ∀ j, j ≤ 3 → (a + j * u) % 11 ≠ 0 := by
      intro j hj h0
      let d := (a + j * u) / 11
      have hd_eq : 11 * d = a + j * u := by omega
      have hd1 : 1 ≤ d := by have := ha.1; omega
      have hju : j * u ≤ 3 * u := Nat.mul_le_mul_right u hj
      have hdP : d < P := by have := ha.2.1; omega
      have hdcop : Nat.gcd d u = 1 := by
        have h1 : Nat.gcd (a + j * u) u = 1 := (gcd_add_mul_right_nat a j u).trans ha.2.2.1
        exact coprime_of_dvd_left ⟨11, by omega⟩ h1
      have hgd : g d = true := hP.2 d hd1 hdP hdcop
      have hgj : g (a + j * u) = true := by
        rw [← hd_eq]
        exact hg.mul_clean 11 d (by omega) hd1 (by have := ha.2.1; omega) hg11 hgd
      have hper : g (a + j * u) = g a := period_u_mul hg ha.1 ha.2.1 hj
      rw [hper, ha.2.2.2] at hgj
      exact Bool.noConfusion hgj
    have hmod_equiv : ∀ j, ((a + j * u) * uinv) % 11 = (v a + j) % 11 := by
      intro j
      dsimp [v]
      rw [Nat.add_mul, Nat.add_mod, Nat.mul_assoc, Nat.mul_mod j (u * uinv) 11, huinv]
      rw [Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod (a * uinv) j 11, Nat.add_mod (a * uinv % 11) j 11, Nat.mod_mod]
    have hne : ∀ j, j ≤ 3 → (v a + j) % 11 ≠ 0 := by
      intro j hj hv0
      apply hnot_dvd j hj
      have h1 : ((a + j * u) * uinv) % 11 = 0 := by rw [hmod_equiv j, hv0]
      -- Since (u * uinv) % 11 = 1, uinv is coprime to 11, so 11 | (a + j*u)
      have h2 : (((a + j * u) * uinv) * u) % 11 = 0 := by
        rw [Nat.mul_mod, h1, Nat.zero_mul, Nat.zero_mod]
      have h3 : ((a + j * u) * uinv) * u = (a + j * u) * (u * uinv) := by ac_rfl
      rw [h3, Nat.mul_mod, huinv, Nat.mul_one, Nat.mod_mod] at h2
      exact h2
    have h0 := hne 0 (by omega)
    have h1 := hne 1 (by omega)
    have h2 := hne 2 (by omega)
    have h3 := hne 3 (by omega)
    have hlt11 : v a < 11 := Nat.mod_lt _ (by omega)
    omega
  -- Exact transition laws for L (2*a < u) and R (2*a > u)
  have step_L : ∀ a, DirtySet u g a → 2 * a < u →
      step a = 2 * a ∧ u < 2 * (step a) ∧ v (step a) = (2 * v a) % 11 := by
    intro a ha hL
    have haP := dirty_ge_P a ha
    have hst : step a = 2 * a := Nat.mod_eq_of_lt hL
    refine ⟨hst, by omega, ?_⟩
    dsimp [v]
    rw [hst, Nat.mul_assoc, Nat.mul_mod 2 (a * uinv) 11, Nat.mul_mod 2 (a * uinv % 11) 11, Nat.mod_mod]
  have step_R : ∀ a, DirtySet u g a → u < 2 * a →
      step a = 2 * a - u ∧ v (step a) = (2 * v a + 10) % 11 := by
    intro a ha hR
    have hst : step a = 2 * a - u := by
      have heq : 2 * a = (2 * a - u) + 1 * u := by omega
      dsimp [step]
      calc (2 * a) % u = ((2 * a - u) + 1 * u) % u := congrArg (· % u) heq
        _ = 2 * a - u := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := ha.2.1; omega)]
    refine ⟨hst, ?_⟩
    dsimp [v]
    -- (2*a - u) * uinv + u * uinv = 2 * a * uinv
    have hsum : (2 * a - u) * uinv + u * uinv = 2 * (a * uinv) := by
      rw [← Nat.add_mul]
      have : 2 * a - u + u = 2 * a := by omega
      rw [this, Nat.mul_assoc]
    have hmod_sum : (((2 * a - u) * uinv) % 11 + (u * uinv) % 11) % 11 = (2 * (a * uinv)) % 11 := by
      rw [← Nat.add_mod, hsum]
    rw [huinv] at hmod_sum
    have h2v : (2 * (a * uinv)) % 11 = (2 * ((a * uinv) % 11)) % 11 := by
      rw [Nat.mul_mod 2 (a * uinv) 11, Nat.mul_mod 2 (a * uinv % 11) 11, Nat.mod_mod]
    rw [h2v] at hmod_sum
    rw [hst]
    have hlt1 : ((2 * a - u) * uinv) % 11 < 11 := Nat.mod_lt _ (by omega)
    have hlt2 : (a * uinv) % 11 < 11 := Nat.mod_lt _ (by omega)
    omega
  -- Round 1 pruning: (4,L), (5,L), (5,R), (6,R) impossible
  have no_4L : ∀ a, DirtySet u g a → 2 * a < u → v a ≠ 4 := by
    intro a ha hL hv4
    have hvr := v_range (step a) (step_dirty a ha)
    have hst := (step_L a ha hL).2.2
    rw [hv4] at hst; omega
  have no_5 : ∀ a, DirtySet u g a → v a ≠ 5 := by
    intro a ha hv5
    have hvr := v_range (step a) (step_dirty a ha)
    by_cases hL : 2 * a < u
    · have hst := (step_L a ha hL).2.2; rw [hv5] at hst; omega
    · have hR : u < 2 * a := by omega
      have hst := (step_R a ha hR).2; rw [hv5] at hst; omega
  have no_6R : ∀ a, DirtySet u g a → u < 2 * a → v a ≠ 6 := by
    intro a ha hR hv6
    have hvr := v_range (step a) (step_dirty a ha)
    have hst := (step_R a ha hR).2
    rw [hv6] at hst; omega
  -- Round 2 pruning: v a = 3 impossible
  have no_3 : ∀ a, DirtySet u g a → v a ≠ 3 := by
    intro a ha hv3
    have hd1 := step_dirty a ha
    by_cases hL : 2 * a < u
    · have hst := step_L a ha hL
      have hv6 : v (step a) = 6 := by rw [hst.2.2, hv3]
      exact no_6R (step a) hd1 hst.2.1 hv6
    · have hR : u < 2 * a := by omega
      have hst := step_R a ha hR
      have hv5 : v (step a) = 5 := by rw [hst.2, hv3]
      exact no_5 (step a) hd1 hv5
  -- Round 3 pruning: (2,R) and (7,L) impossible
  have no_2R : ∀ a, DirtySet u g a → u < 2 * a → v a ≠ 2 := by
    intro a ha hR hv2
    have hst := step_R a ha hR
    exact no_3 (step a) (step_dirty a ha) (by rw [hst.2, hv2])
  have no_7L : ∀ a, DirtySet u g a → 2 * a < u → v a ≠ 7 := by
    intro a ha hL hv7
    have hst := step_L a ha hL
    exact no_3 (step a) (step_dirty a ha) (by rw [hst.2.2, hv7])
  -- Round 4 pruning: (1,L) impossible
  have no_1L : ∀ a, DirtySet u g a → 2 * a < u → v a ≠ 1 := by
    intro a ha hL hv1
    have hst := step_L a ha hL
    exact no_2R (step a) (step_dirty a ha) hst.2.1 (by rw [hst.2.2, hv1])
  -- Round 5 pruning: (1,R) impossible (self-loop doubles u - a every step)
  have no_1R : ∀ a, DirtySet u g a → u < 2 * a → v a ≠ 1 := by
    intro a ha hR hv1
    have hloop : ∀ k, DirtySet u g (iterN step k a) ∧ u < 2 * (iterN step k a) ∧
        v (iterN step k a) = 1 ∧ u - iterN step k a = 2 ^ k * (u - a) := by
      intro k
      induction k with
      | zero =>
        simp [iterN, ha, hR, hv1]
      | succ k ih =>
        rcases ih with ⟨hdk, hRk, hvk, hdist⟩
        have hd_next : DirtySet u g (step (iterN step k a)) := step_dirty _ hdk
        have hst := step_R _ hdk hRk
        have hv_next : v (step (iterN step k a)) = 1 := by rw [hst.2, hvk]
        have hR_next : u < 2 * step (iterN step k a) := by
          apply Classical.byContradiction
          intro hle
          have hL_next : 2 * step (iterN step k a) < u := by omega
          exact no_1L _ hd_next hL_next hv_next
        have hdist_next : u - step (iterN step k a) = 2 ^ (k + 1) * (u - a) := by
          have h2assoc : 2 ^ (k + 1) * (u - a) = 2 * (2 ^ k * (u - a)) := by rw [Nat.pow_succ]; ac_rfl
          rw [hst.1, h2assoc]
          have : iterN step k a < u := hdk.2.1
          omega
        exact And.intro hd_next (And.intro hR_next (And.intro hv_next hdist_next))
    have hfin := (hloop u).2.2.2
    have h1 : 1 ≤ u - a := by have := ha.2.1; omega
    have h2 : u < 2 ^ u := nat_lt_two_pow u
    have h3 : 2 ^ u * 1 ≤ 2 ^ u * (u - a) := Nat.mul_le_mul_left (2 ^ u) h1
    omega
  -- Round 6 pruning: (6,L) impossible
  have no_6L : ∀ a, DirtySet u g a → 2 * a < u → v a ≠ 6 := by
    intro a ha hL hv6
    have hst := step_L a ha hL
    exact no_1R (step a) (step_dirty a ha) hst.2.1 (by rw [hst.2.2, hv6])
  -- Unique surviving 3-cycle: every a ∈ DirtyL has v a = 2 and f(a) = 8*a - 3*u ∈ DirtyL!
  let f : Nat → Nat := fun a => 8 * a - 3 * u
  have f_preserves : ∀ a, DirtySet u g a → 2 * a < u →
      DirtySet u g (f a) ∧ 2 * (f a) < u ∧ 3 * u < 8 * a := by
    intro a ha hL
    have hvr := v_range a ha
    have hv2 : v a = 2 := by
      have h1 := no_1L a ha hL
      have h3 := no_3 a ha
      have h4 := no_4L a ha hL
      have h5 := no_5 a ha
      have h6 := no_6L a ha hL
      have h7 := no_7L a ha hL
      omega
    -- Step 1: (2,L) -> (4,R), step a = 2*a
    have hd1 := step_dirty a ha
    have hst1 := step_L a ha hL
    have hv1 : v (step a) = 4 := by rw [hst1.2.2, hv2]
    -- Step 2: (4,R) -> (7,R), step^2 a = 4*a - u
    have hd2 := step_dirty (step a) hd1
    have hst2 := step_R (step a) hd1 hst1.2.1
    have hv2' : v (step (step a)) = 7 := by rw [hst2.2, hv1]
    have hR2 : u < 2 * step (step a) := by
      apply Classical.byContradiction
      intro hle
      exact no_7L _ hd2 (by omega) hv2'
    -- Step 3: (7,R) -> (2,L), step^3 a = 8*a - 3*u
    have hd3 := step_dirty (step (step a)) hd2
    have hst3 := step_R (step (step a)) hd2 hR2
    have hv3 : v (step (step (step a))) = 2 := by rw [hst3.2, hv2']
    have hL3 : 2 * step (step (step a)) < u := by
      apply Classical.byContradiction
      intro hle
      exact no_2R _ hd3 (by omega) hv3
    have h3eq : step (step (step a)) = f a := by
      dsimp [f]
      rw [hst3.1, hst2.1, hst1.1]
      have haP := dirty_ge_P a ha
      omega
    rw [h3eq] at hd3 hL3
    have haP := dirty_ge_P a ha
    exact ⟨hd3, hL3, by omega⟩
  -- Iterate f starting from P ∈ DirtyL (we have 2*P < u by thm_P_lt_half)
  have hPL : 2 * P < u := thm_P_lt_half hg (by omega) hodd hP
  have hiter_dirty : ∀ k, DirtySet u g (iterN f k P) ∧ 2 * (iterN f k P) < u := by
    intro k
    induction k with
    | zero => exact ⟨hP.1, hPL⟩
    | succ k ih =>
      have hstep := f_preserves _ ih.1 ih.2
      exact And.intro hstep.1 hstep.2.1
  -- Trichotomy on 7 * P vs 3 * u
  by_cases hgt7 : 3 * u < 7 * P
  · -- Strictly increasing: iterN f k P >= P + k
    have hinc : ∀ k, P + k ≤ iterN f k P := by
      intro k
      induction k with
      | zero => simp [iterN]
      | succ k ih =>
        have hk := hiter_dirty k
        have hstep := f_preserves _ hk.1 hk.2
        have hfk : iterN f (k + 1) P = 8 * (iterN f k P) - 3 * u := by
          rfl
        omega
    have h1 := hinc u
    have h2 := (hiter_dirty u).1.2.1
    omega
  · by_cases hlt7 : 7 * P < 3 * u
    · -- Strictly decreasing: iterN f k P + k <= P
      have hdec : ∀ k, iterN f k P + k ≤ P := by
        intro k
        induction k with
        | zero => simp [iterN]
        | succ k ih =>
          have hk := hiter_dirty k
          have hstep := f_preserves _ hk.1 hk.2
          have hfk : iterN f (k + 1) P = 8 * (iterN f k P) - 3 * u := by
            rfl
          omega
      have h1 := hdec P
      have h2 := (hiter_dirty P).1.1
      omega
    · -- 7 * P = 3 * u => u | 7, contradicting u >= 31!
      have heq7 : 7 * P = 3 * u := by omega
      have hdvd : u ∣ 7 * P := ⟨3, by omega⟩
      have hcop_uP : Nat.Coprime u P := by rw [Nat.Coprime, Nat.gcd_comm]; exact hP.1.2.2.1
      have hu7 : u ∣ 7 := hcop_uP.dvd_of_dvd_mul_right hdvd
      have hle7 : u ≤ 7 := Nat.le_of_dvd (by omega) hu7
      omega

-- ============================================================================
-- Section 5: 3-Line Mersenne g_{<2>} Kill & q=701 Two-Step Bridge on u**(k)
-- ============================================================================

-- Theorem 1.3 (report_left_barrier_reduction.md): 3-Line Mersenne <2>-Subgroup Kill
def mersennePow2Coloring (m n : Nat) : Bool :=
  decide (∃ k < m, n % (2 ^ m - 1) = 2 ^ k % (2 ^ m - 1))

private theorem pow2_mod_mersenne_is_pow2 {m k : Nat} (hm : 2 ≤ m) (hk : k < m) :
    2 ^ k % (2 ^ m - 1) = 2 ^ k := by
  have hlt : 2 ^ k < 2 ^ m - 1 := by
    have hle : 2 ^ k ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have h1 : 2 ≤ 2 ^ (m - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem odd_ge3_not_pow2 {d : Nat} (hd3 : 3 ≤ d) (hodd : d % 2 = 1) :
    ∀ k, d ≠ 2 ^ k := by
  intro k heq
  cases k with
  | zero => simp at heq; omega
  | succ k' =>
    rw [Nat.pow_succ] at heq
    omega

private theorem pow_add_one_dvd_odd_mul (a b : Nat) (hodd : b % 2 = 1) :
    (a + 1) ∣ (a ^ b + 1) := by
  have haux : ∀ k, (a + 1) ∣ (a ^ (2 * k + 1) + 1) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [hexp, Nat.pow_add]
      cases a with
      | zero =>
        simp
      | succ a' =>
        have h1 : 1 ≤ (a' + 1) ^ 2 := Nat.one_le_pow 2 (a' + 1) (by omega)
        have hdiff : (a' + 1) + 1 ∣ ((a' + 1) ^ 2 - 1) := by
          refine ⟨a', ?_⟩
          have hsq : (a' + 1) ^ 2 = a' * a' + 2 * a' + 1 := by
            rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
          have hrhs : (a' + 1 + 1) * a' = a' * a' + 2 * a' := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
          omega
        have hmul : (a' + 1) + 1 ∣ (a' + 1) ^ (2 * k + 1) * (a' + 1) ^ 2 + (a' + 1) ^ 2 := by
          have : (a' + 1) ^ (2 * k + 1) * (a' + 1) ^ 2 + (a' + 1) ^ 2 = ((a' + 1) ^ (2 * k + 1) + 1) * (a' + 1) ^ 2 := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [this]
          exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)
        have hsub_eq : (a' + 1) ^ (2 * k + 1) * (a' + 1) ^ 2 + 1 =
            ((a' + 1) ^ (2 * k + 1) * (a' + 1) ^ 2 + (a' + 1) ^ 2) - ((a' + 1) ^ 2 - 1) := by omega
        rw [hsub_eq]
        exact Nat.dvd_sub hmul hdiff
  have hb : b = 2 * (b / 2) + 1 := by omega
  rw [hb]
  exact haux (b / 2)

private theorem split_pow2_odd : ∀ m, 1 ≤ m → ∃ t b, m = 2 ^ t * b ∧ b % 2 = 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m, by simp, hodd⟩
    · have hhalf_pos : 1 ≤ m / 2 := by omega
      have hhalf_lt : m / 2 < m := by omega
      rcases ih (m / 2) hhalf_lt hhalf_pos with ⟨t, b, hmb, hbodd⟩
      refine ⟨t + 1, b, ?_, hbodd⟩
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 b, ← Nat.mul_assoc]
      omega

theorem thm_mersenne_pow2_subgroup_impossible {m : Nat} (hm : 3 ≤ m) :
    ¬ ValidColoring (2 ^ m - 1) (mersennePow2Coloring m) := by
  intro hg
  let u := 2 ^ m - 1
  have hu7 : 7 ≤ u := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have hu_odd : u % 2 = 1 := by
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  rcases split_pow2_odd m (by omega) with ⟨t, b, hmb, hbodd⟩
  by_cases hb3 : 3 ≤ b
  · -- Case 1: m has an odd factor b >= 3 => d = 2^(2^t) + 1 | 2^m + 1 = u + 2 < 4*u
    let a := 2 ^ (2 ^ t)
    let d := a + 1
    have hd_dvd : d ∣ u + 2 := by
      have hu2 : u + 2 = a ^ b + 1 := by
        dsimp [u, a]
        rw [← Nat.pow_mul, ← hmb]
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      rw [hu2]
      exact pow_add_one_dvd_odd_mul a b hbodd
    have hgu2 : mersennePow2Coloring m (u + 2) = true := by
      have h2 := g_two_true hg (by omega) hu_odd
      have hper : mersennePow2Coloring m (2 + u) = mersennePow2Coloring m 2 :=
        hg.period_u 2 (by omega) (by omega)
      rw [Nat.add_comm, hper, h2]
    have hd3 : 3 ≤ d := by
      have : 2 ≤ a := by
        have : 2 ^ 1 ≤ 2 ^ (2 ^ t) := Nat.pow_le_pow_right (by omega) Nat.one_le_two_pow
        simpa using this
      omega
    have hd_lt_u : d < u := by
      have ht_le : 2 ^ t + 2 ≤ m := by
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        have h2 : 3 * 2 ^ t ≤ b * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) hb3
        rw [Nat.mul_comm b (2 ^ t)] at h2
        omega
      have hpow : 4 * a ≤ 2 ^ m := by
        have : 2 ^ (2 ^ t + 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ht_le
        rw [Nat.pow_add] at this
        dsimp [a]
        omega
      omega
    have hgd : mersennePow2Coloring m d = true :=
      hg.dvd_clean d (u + 2) (by omega) (by omega) (by omega) hd_dvd hgu2
    simp only [mersennePow2Coloring, decide_eq_true_eq] at hgd
    rcases hgd with ⟨k, hkm, hdk⟩
    rw [Nat.mod_eq_of_lt hd_lt_u, pow2_mod_mersenne_is_pow2 (by omega) hkm] at hdk
    have hd_odd : d % 2 = 1 := by
      have : 2 ^ t ≥ 1 := Nat.one_le_two_pow
      have ha_ev : a % 2 = 0 := by
        dsimp [a]
        have : 2 ^ t = (2 ^ t - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      omega
    exact odd_ge3_not_pow2 hd3 hd_odd k hdk
  · -- Case 2: b = 1, so m = 2^t with t >= 2 => 7 | (u + 4) or 7 | (3u + 4)
    have hb1 : b = 1 := by omega
    rw [hb1, Nat.mul_one] at hmb
    have ht2 : 2 ≤ t := by
      apply Classical.byContradiction
      intro ht
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl <;> simp at hmb <;> omega
    have hg4 : mersennePow2Coloring m 4 = true := by
      have h2 := g_two_true hg (by omega) hu_odd
      exact hg.mul_clean 2 2 (by omega) (by omega) (by omega) h2 h2
    have h2m_mod7 : 2 ^ m % 7 = 2 ∨ 2 ^ m % 7 = 4 := by
      -- m = 2^t: 2^t % 3 ∈ {1, 2}, and 2^3 ≡ 1 (mod 7)
      have hm3 : m % 3 = 1 ∨ m % 3 = 2 := by
        rw [hmb, pow2_mod3_alt t]; split <;> simp
      have h23 : 2 ^ 3 % 7 = 1 := by decide
      have hpow_mod7 : ∀ e, 2 ^ e % 7 = 2 ^ (e % 3) % 7 := by
        intro e
        have he : e = 3 * (e / 3) + e % 3 := by omega
        conv => lhs; rw [he, Nat.pow_add, Nat.pow_mul, Nat.mul_mod]
        have h1 : (2 ^ 3) ^ (e / 3) % 7 = 1 := by
          induction (e / 3) with
          | zero => decide
          | succ q ih => rw [Nat.pow_succ, Nat.mul_mod, ih, h23]
        rw [h1, Nat.one_mul, Nat.mod_mod]
      rw [hpow_mod7 m]
      rcases hm3 with h1 | h2
      · rw [h1]; left; decide
      · rw [h2]; right; decide
    have hu15 : 15 ≤ u := by
      have hm4 : 4 ≤ m := by
        have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht2
        omega
      have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm4
      omega
    have hg7 : mersennePow2Coloring m 7 = true := by
      rcases h2m_mod7 with hmod2 | hmod4
      · -- 2^m ≡ 2 (mod 7) => u ≡ 1 (mod 7) => 3*u + 4 ≡ 0 (mod 7)
        have hdvd7 : 7 ∣ 4 + 3 * u := by omega
        have hper : mersennePow2Coloring m (4 + 3 * u) = true := by
          rw [period_u_mul hg (by omega) (by omega) (by omega), hg4]
        exact hg.dvd_clean 7 (4 + 3 * u) (by omega) (by omega) (by omega) hdvd7 hper
      · -- 2^m ≡ 4 (mod 7) => u ≡ 3 (mod 7) => u + 4 ≡ 0 (mod 7)
        have hdvd7 : 7 ∣ 4 + u := by omega
        have hper : mersennePow2Coloring m (4 + u) = true := by
          rw [hg.period_u 4 (by omega) (by omega), hg4]
        exact hg.dvd_clean 7 (4 + u) (by omega) (by omega) (by omega) hdvd7 hper
    simp only [mersennePow2Coloring, decide_eq_true_eq] at hg7
    rcases hg7 with ⟨k, hkm, hk7⟩
    rw [Nat.mod_eq_of_lt (by omega : 7 < u), pow2_mod_mersenne_is_pow2 (by omega) hkm] at hk7
    exact odd_ge3_not_pow2 (by omega) (by decide) k hk7

-- Theorem 2.1 (report_left_barrier_reduction.md): Explicit q=701 Two-Step Bridge on u**(k)
private theorem pow32_sub_one_div31_spec : ∀ N : Nat,
    31 * ((32 ^ N - 1) / 31) = 32 ^ N - 1 ∧ ((32 ^ N - 1) / 31) % 31 = N % 31 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rcases ih with ⟨hdiv, hmod⟩
    let q := (32 ^ N - 1) / 31
    have hpow : 32 ^ (N + 1) - 1 = 31 * (32 * q + 1) := by
      rw [Nat.pow_succ]
      have h1 : 1 ≤ 32 ^ N := Nat.one_le_pow N 32 (by omega)
      have h2 : 32 ^ N = 31 * q + 1 := by omega
      omega
    have hquot : (32 ^ (N + 1) - 1) / 31 = 32 * q + 1 := by
      rw [hpow, Nat.mul_div_right _ (by omega)]
    refine ⟨by rw [hquot, hpow], ?_⟩
    rw [hquot]
    omega

private theorem pow_mod_eq_one_of_base {b m : Nat} (hb : b % m = 1) :
    ∀ q : Nat, b ^ q % m = 1 % m
  | 0 => by rw [Nat.pow_zero]
  | q + 1 => by
      rw [Nat.pow_succ, Nat.mul_mod, pow_mod_eq_one_of_base hb q, hb, Nat.mul_one, Nat.mod_mod]

private theorem pow2_mod701_period (q r : Nat) : 2 ^ (700 * q + r) % 701 = 2 ^ r % 701 := by
  have h700 : 2 ^ 700 % 701 = 1 := by
    rw [← modPowFuel_eq 10 2 700 701 (by decide)]
    decide
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, pow_mod_eq_one_of_base h700 q]
  have h1 : (1 : Nat) % 701 = 1 := by decide
  rw [h1, Nat.one_mul, Nat.mod_mod]

theorem thm_q701_kills_u_star_star {k : Nat} {g : Nat → Bool}
    (hk5 : (31 * k + 1) % 5 ≠ 0)
    (hg : ValidColoring ((2 ^ (498960 * (31 * k + 1)) - 1) / 31) g) :
    g 31 = true := by
  let K := 31 * k + 1
  let M := 498960 * K
  let N := 99792 * K
  let u := (2 ^ M - 1) / 31
  have hM5 : M = 5 * N := by
    have : ∀ x, 498960 * x = 5 * (99792 * x) := fun x => by omega
    exact this K
  have h2M_eq : 2 ^ M = 32 ^ N := by
    rw [hM5, Nat.pow_mul]
  have h31u : 31 * u = 2 ^ M - 1 := by
    dsimp [u]; rw [h2M_eq]; exact (pow32_sub_one_div31_spec N).1
  have hu_mod31 : u % 31 = 3 := by
    dsimp [u]; rw [h2M_eq, (pow32_sub_one_div31_spec N).2]
    have : ∀ x, (99792 * (31 * x + 1)) % 31 = 3 := fun x => by omega
    exact this k
  have hM_ge : 498960 ≤ M := by
    have : ∀ x, 498960 ≤ 498960 * (31 * x + 1) := fun x => by omega
    exact this k
  have h2t_bound : ∀ t ≤ 680, 2 ^ t < u := by
    intro t ht680
    have htM : t + 6 ≤ M := Nat.le_trans (by omega : t + 6 ≤ 498960) hM_ge
    have hpow : 2 ^ (t + 6) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) htM
    have hshift : 2 ^ (t + 6) = 64 * 2 ^ t := by rw [Nat.pow_add, Nat.mul_comm]
    rw [hshift] at hpow
    have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hposM : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have hsub : ∀ p q r, 1 ≤ p → 1 ≤ r → 31 * q = r - 1 → 64 * p ≤ r → p < q := by
      intro p q r hp hr hqr hle; omega
    exact hsub (2 ^ t) u (2 ^ M) hpos hposM h31u hpow
  have hu_gt_10000 : 10000 < u :=
    Nat.lt_of_le_of_lt (by omega : 10000 ≤ 2 ^ 14) (h2t_bound 14 (by omega))
  have hu_odd : u % 2 = 1 := by
    have hpow2_ev : ∀ e, 1 ≤ e → 2 ^ e % 2 = 0 := by
      intro e he
      cases e with
      | zero => omega
      | succ e' => rw [Nat.pow_succ]; exact Nat.mul_mod_left (2 ^ e') 2
    have h2M_ev : 2 ^ M % 2 = 0 := hpow2_ev M (Nat.le_trans (by omega : 1 ≤ 498960) hM_ge)
    have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have hodd_aux : ∀ q r, 1 ≤ r → r % 2 = 0 → 31 * q = r - 1 → q % 2 = 1 := by
      intro q r hr hre hqr; omega
    exact hodd_aux u (2 ^ M) h1 h2M_ev h31u
  have h2M_mod701 : 2 ^ M % 701 = 2 ^ (560 * (K % 5)) % 701 := by
    have hdecomp : M = 700 * (712 * K + 4 * (K / 5)) + 560 * (K % 5) := by
      have : ∀ x, 498960 * x = 700 * (712 * x + 4 * (x / 5)) + 560 * (x % 5) := fun x => by omega
      exact this K
    rw [hdecomp, pow2_mod701_period]
  have hex_t : ∃ t : Nat, t ≤ 680 ∧ (2 ^ M - 1 + 31 * 2 ^ t) % 701 = 0 := by
    have hmod_step : ∀ r t, r ≤ 4 → t ≤ 680 → K % 5 = r →
        ((modPowFuel 12 2 (560 * r) 701 + 700 + 31 * modPowFuel 12 2 t 701) % 701 = 0) →
        (2 ^ M - 1 + 31 * 2 ^ t) % 701 = 0 := by
      intro r t hr4 ht680 hKr hcheck
      have hlt1 : 560 * r < 2 ^ 12 := by omega
      have hlt2 : t < 2 ^ 12 := by omega
      rw [modPowFuel_eq 12 2 (560 * r) 701 hlt1, modPowFuel_eq 12 2 t 701 hlt2] at hcheck
      have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      have h2 : (2 ^ M - 1 + 31 * 2 ^ t) % 701 =
          ((2 ^ M - 1) % 701 + (31 * (2 ^ t % 701)) % 701) % 701 := by
        rw [Nat.add_mod, Nat.mul_mod 31 (2 ^ t) 701, Nat.mul_mod 31 (2 ^ t % 701) 701, Nat.mod_mod]
      have h3 : (2 ^ M - 1) % 701 = (2 ^ M % 701 + 700) % 701 := by
        have : ∀ x, 1 ≤ x → (x - 1) % 701 = (x % 701 + 700) % 701 := fun x hx => by omega
        exact this (2 ^ M) h1
      rw [h2, h3, h2M_mod701, hKr]
      have : ∀ a b, (a + 700 + 31 * b) % 701 = 0 → ((a + 700) % 701 + (31 * b) % 701) % 701 = 0 := by
        intro a b h; omega
      exact this (2 ^ (560 * r) % 701) (2 ^ t % 701) hcheck
    have hK5 : K % 5 = 1 ∨ K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4 := by
      have : ∀ x, x % 5 ≠ 0 → x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := fun x hx => by omega
      exact this K hk5
    rcases hK5 with h1 | h2 | h3 | h4
    · exact ⟨357, by omega, hmod_step 1 357 (by omega) (by omega) h1 (by decide)⟩
    · exact ⟨50, by omega, hmod_step 2 50 (by omega) (by omega) h2 (by decide)⟩
    · exact ⟨680, by omega, hmod_step 3 680 (by omega) (by omega) h3 (by decide)⟩
    · exact ⟨147, by omega, hmod_step 4 147 (by omega) (by omega) h4 (by decide)⟩
  rcases hex_t with ⟨t, ht680, hdiv701⟩
  have h2t_lt_u : 2 ^ t < u := h2t_bound t ht680
  have hu_ge3 : 3 ≤ u := Nat.le_trans (by decide : 3 ≤ 10000) (Nat.le_of_lt hu_gt_10000)
  have hu_ge2 : 2 ≤ u := Nat.le_trans (by decide : 2 ≤ 3) hu_ge3
  -- Step 1: 701 | (u + 2^t) and g(u + 2^t) = g(2^t) = true => g(701) = true
  have h701_dvd : 701 ∣ u + 2 ^ t := by
    have hmul : 31 * (u + 2 ^ t) = 2 ^ M - 1 + 31 * 2 ^ t := by rw [Nat.mul_add, h31u]
    have hd1 : 701 ∣ 31 * (u + 2 ^ t) := by rw [hmul]; exact Nat.dvd_of_mod_eq_zero hdiv701
    have hcop : Nat.Coprime 701 31 := by decide
    exact hcop.dvd_of_dvd_mul_left hd1
  have hg2t : g (2 ^ t) = true := by
    have hH2t : InH u g (2 ^ t) := inH_pow (two_in_H hg hu_ge3 hu_odd) t
    have hc := inH_mem_clean hg hu_ge2 hH2t
    rw [Nat.mod_eq_of_lt h2t_lt_u] at hc
    exact hc.2.2.2
  have hgu2t : g (u + 2 ^ t) = true := by
    have h3u : 2 ^ t < 3 * u := Nat.lt_of_lt_of_le h2t_lt_u (Nat.le_mul_of_pos_left u (by decide))
    rw [Nat.add_comm, hg.period_u (2 ^ t) Nat.one_le_two_pow h3u, hg2t]
  have hg701 : g 701 = true := by
    have hle : 701 ≤ u + 2 ^ t := Nat.le_trans (by decide : 701 ≤ 10000) (Nat.le_trans (Nat.le_of_lt hu_gt_10000) (Nat.le_add_right u _))
    have hlt4 : u + 2 ^ t < 4 * u := by
      have : ∀ a b, b < a → a + b < 4 * a := fun a b h => by omega
      exact this u (2 ^ t) h2t_lt_u
    exact hg.dvd_clean 701 (u + 2 ^ t) (by decide) hle hlt4 h701_dvd hgu2t
  -- Step 2: 31 | (u + 8 * 701) and g(u + 5608) = g(5608) = true => g(31) = true
  have hg2 : g 2 = true := g_two_true hg hu_ge3 hu_odd
  have h4lt : 2 * 2 < 4 * u := Nat.lt_of_lt_of_le (by decide : 4 < 10000) (Nat.le_trans (Nat.le_of_lt hu_gt_10000) (Nat.le_mul_of_pos_left u (by decide)))
  have hg4 : g 4 = true := hg.mul_clean 2 2 (by decide) (by decide) h4lt hg2 hg2
  have h8lt : 4 * 2 < 4 * u := Nat.lt_of_lt_of_le (by decide : 8 < 10000) (Nat.le_trans (Nat.le_of_lt hu_gt_10000) (Nat.le_mul_of_pos_left u (by decide)))
  have hg8 : g 8 = true := hg.mul_clean 4 2 (by decide) (by decide) h8lt hg4 hg2
  have h5608lt : 8 * 701 < 4 * u := Nat.lt_of_lt_of_le (by decide : 8 * 701 < 10000) (Nat.le_trans (Nat.le_of_lt hu_gt_10000) (Nat.le_mul_of_pos_left u (by decide)))
  have hg5608 : g 5608 = true := hg.mul_clean 8 701 (by decide) (by decide) h5608lt hg8 hg701
  have hgu5608 : g (u + 5608) = true := by
    have h3u : 5608 < 3 * u := Nat.lt_of_lt_of_le (by decide : 5608 < 10000) (Nat.le_trans (Nat.le_of_lt hu_gt_10000) (Nat.le_mul_of_pos_left u (by decide)))
    rw [Nat.add_comm, hg.period_u 5608 (by decide) h3u, hg5608]
  have h31_dvd : 31 ∣ u + 5608 := by
    have : ∀ x, x % 31 = 3 → 31 ∣ x + 5608 := fun x hx => by omega
    exact this u hu_mod31
  have hle31 : 31 ≤ u + 5608 := Nat.le_trans (by decide : 31 ≤ 5608) (Nat.le_add_left 5608 u)
  have hlt4_5608 : u + 5608 < 4 * u := by
    have : ∀ x, 10000 < x → x + 5608 < 4 * x := fun x hx => by omega
    exact this u hu_gt_10000
  exact hg.dvd_clean 31 (u + 5608) (by decide) hle31 hlt4_5608 h31_dvd hgu5608

-- ============================================================================
-- Section 6: 2-Multiplier One-Sided Certificate C-7 (3 ∤ u => 11 ∈ H(u))
-- ============================================================================

def TwoThreeSubgroup (h : Nat) : Prop := ∃ a b : Nat, h = 2 ^ a * 3 ^ b

-- Theorem 2.2 (report_wall1_breakthrough.md, Certificate C-7): 3 ∤ u => 11*M(<2,3>) < 4*u
theorem thm_cert_C7_one_sided_23 {u : Nat} (hu : 3 ≤ u) (hodd : u % 2 = 1) (h3 : u % 3 ≠ 0) :
    CoversWithin u TwoThreeSubgroup ((4 * u - 1) / 11) := by
  have hcop2 : Nat.gcd 2 u = 1 := by
    have h2 : Nat.gcd 2 u = Nat.gcd (u % 2) 2 := by exact Nat.gcd_rec _ _
    rw [h2, hodd]; exact Nat.gcd_one_left 2
  have hcop3 : Nat.gcd 3 u = 1 := by
    have h1 : Nat.gcd 3 u = Nat.gcd (u % 3) 3 := by exact Nat.gcd_rec _ _
    rw [h1]
    have : u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  -- Helper: any x with 11*x < 4u, or 4u <= 11x < 5u, or u <= 2x ∧ 22x < 15u, or 2u <= 3x ∧ 33x < 26u is directly covered
  have direct_cover : ∀ x, 1 ≤ x → x < u → Nat.gcd x u = 1 →
      (11 * x < 4 * u ∨ (4 * u ≤ 11 * x ∧ 11 * x < 5 * u) ∨
       (u ≤ 2 * x ∧ 22 * x < 15 * u) ∨ (2 * u ≤ 3 * x ∧ 33 * x < 26 * u)) →
      ∃ h, TwoThreeSubgroup h ∧ 1 ≤ (h * x) % u ∧ (h * x) % u ≤ (4 * u - 1) / 11 := by
    intro x hx1 hxu hxcop hcases
    rcases hcases with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩ | ⟨h4a, h4b⟩
    · refine ⟨1, ⟨0, 0, rfl⟩, ?_, ?_⟩
      · rw [Nat.one_mul, Nat.mod_eq_of_lt hxu]; exact hx1
      · rw [Nat.one_mul, Nat.mod_eq_of_lt hxu]; omega
    · -- (0, 1): 3x - u ∈ [u/11, 4u/11)
      refine ⟨3, ⟨0, 1, rfl⟩, ?_, ?_⟩
      · have hmod : (3 * x) % u = 3 * x - u := by
          have heq : 3 * x = (3 * x - u) + 1 * u := by omega
          calc (3 * x) % u = ((3 * x - u) + 1 * u) % u := congrArg (· % u) heq
            _ = 3 * x - u := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · have hmod : (3 * x) % u = 3 * x - u := by
          have heq : 3 * x = (3 * x - u) + 1 * u := by omega
          calc (3 * x) % u = ((3 * x - u) + 1 * u) % u := congrArg (· % u) heq
            _ = 3 * x - u := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
    · -- (1, 0): 2x - u ∈ (0, 4u/11)
      refine ⟨2, ⟨1, 0, rfl⟩, ?_, ?_⟩
      · have hmod : (2 * x) % u = 2 * x - u := by
          have heq : 2 * x = (2 * x - u) + 1 * u := by omega
          calc (2 * x) % u = ((2 * x - u) + 1 * u) % u := congrArg (· % u) heq
            _ = 2 * x - u := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · have hmod : (2 * x) % u = 2 * x - u := by
          have heq : 2 * x = (2 * x - u) + 1 * u := by omega
          calc (2 * x) % u = ((2 * x - u) + 1 * u) % u := congrArg (· % u) heq
            _ = 2 * x - u := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
    · -- (0, 1): 3x - 2u ∈ [0, 4u/11)
      have hpos : 1 ≤ (3 * x) % u := mod_pos_of_coprime (by omega) (coprime_mul_right_nat hcop3 hxcop)
      have hmod : (3 * x) % u = 3 * x - 2 * u := by
        have heq : 3 * x = (3 * x - 2 * u) + 2 * u := by omega
        calc (3 * x) % u = ((3 * x - 2 * u) + 2 * u) % u := congrArg (· % u) heq
          _ = 3 * x - 2 * u := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨3, ⟨0, 1, rfl⟩, hpos, ?_⟩
      rw [hmod]; omega
  -- Helper: Gap B (26*u <= 33*x < 33*u) jumps via 2^k into [19u/33, 26u/33) ⊆ direct_cover!
  have gapB_cover : ∀ x, 1 ≤ x → x < u → Nat.gcd x u = 1 → 26 * u ≤ 33 * x →
      ∃ h, TwoThreeSubgroup h ∧ 1 ≤ (h * x) % u ∧ (h * x) % u ≤ (4 * u - 1) / 11 := by
    intro x hx1 hxu hxcop h26
    let d := u - x
    have hd1 : 1 ≤ d := by omega
    have h33d : 33 * d ≤ 7 * u := by omega
    -- Find k such that 33 * (2^k * d) ≤ 7 * u < 33 * (2^(k+1) * d), so 7*u < 33*(2^(k+1)*d) ≤ 14*u
    rcases exists_pow2_straddle (by omega : 1 ≤ 33 * d) h33d with ⟨k, hk_le, hk_gt⟩
    let y := (2 ^ (k + 1) * x) % u
    have h2k_double : 2 ^ (k + 1) * (33 * d) = 2 * (2 ^ k * (33 * d)) := by rw [Nat.pow_succ]; ac_rfl
    have h2k_le14 : 2 ^ (k + 1) * (33 * d) ≤ 14 * u := by omega
    have h2kd_lt : 2 ^ (k + 1) * d < u := by
      have : 2 ^ (k + 1) * (33 * d) = 33 * (2 ^ (k + 1) * d) := by ac_rfl
      omega
    have h2kd_pos : 1 ≤ 2 ^ (k + 1) * d := by
      have : 1 * 1 ≤ 2 ^ (k + 1) * d := Nat.mul_le_mul Nat.one_le_two_pow hd1
      omega
    have hy_eq : y = u - 2 ^ (k + 1) * d := by
      dsimp [y]
      have hsum : 2 ^ (k + 1) * x + 2 ^ (k + 1) * d = 2 ^ (k + 1) * u := by
        rw [← Nat.mul_add]
        have : x + d = u := by omega
        rw [this]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have heq : 2 ^ (k + 1) * x = (u - 2 ^ (k + 1) * d) + (2 ^ (k + 1) - 1) * u := by
        have h1 : 2 ^ (k + 1) * u = u + (2 ^ (k + 1) - 1) * u := by
          have hk1 : 2 ^ (k + 1) = 1 + (2 ^ (k + 1) - 1) := by omega
          conv => lhs; rw [hk1, Nat.add_mul, Nat.one_mul]
        omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hy_cop : Nat.gcd y u = 1 := by
      dsimp [y]; rw [gcd_mod_right_nat]
      exact coprime_mul_right_nat (coprime_pow_left_nat hcop2 (k + 1)) hxcop
    have hy_bounds : 19 * u ≤ 33 * y ∧ 33 * y < 26 * u := by
      have h1 : 2 ^ (k + 1) * (33 * d) = 33 * (2 ^ (k + 1) * d) := by ac_rfl
      omega
    -- y ∈ [19u/33, 26u/33): either 22*y < 15*u (and u ≤ 2*y) or 2*u ≤ 3*y (and 33*y < 26*u)
    have hy_dir : (u ≤ 2 * y ∧ 22 * y < 15 * u) ∨ (2 * u ≤ 3 * y ∧ 33 * y < 26 * u) := by omega
    rcases direct_cover y (by omega) (by omega) hy_cop (Or.inr (Or.inr hy_dir)) with ⟨h, ⟨a, b, rfl⟩, hlo, hhi⟩
    refine ⟨2 ^ (a + (k + 1)) * 3 ^ b, ⟨a + (k + 1), b, rfl⟩, ?_, ?_⟩
    · have heq : (2 ^ (a + (k + 1)) * 3 ^ b * x) % u = (2 ^ a * 3 ^ b * y) % u := by
        dsimp [y]
        rw [Nat.mul_mod (2 ^ a * 3 ^ b) _ _, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_add]
        have hassoc : 2 ^ a * 2 ^ (k + 1) * 3 ^ b * x = 2 ^ a * 3 ^ b * (2 ^ (k + 1) * x) := by ac_rfl
        rw [hassoc]
      rw [heq]; exact hlo
    · have heq : (2 ^ (a + (k + 1)) * 3 ^ b * x) % u = (2 ^ a * 3 ^ b * y) % u := by
        dsimp [y]
        rw [Nat.mul_mod (2 ^ a * 3 ^ b) _ _, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_add]
        have hassoc : 2 ^ a * 2 ^ (k + 1) * 3 ^ b * x = 2 ^ a * 3 ^ b * (2 ^ (k + 1) * x) := by ac_rfl
        rw [hassoc]
      rw [heq]; exact hhi
  -- Main case split on x ∈ [1, u-1]
  intro x hx1 hxu hxcop
  by_cases hdir : 11 * x < 4 * u ∨ (4 * u ≤ 11 * x ∧ 11 * x < 5 * u) ∨
      (u ≤ 2 * x ∧ 22 * x < 15 * u) ∨ (2 * u ≤ 3 * x ∧ 33 * x < 26 * u)
  · exact direct_cover x hx1 hxu hxcop hdir
  · by_cases h26 : 26 * u ≤ 33 * x
    · exact gapB_cover x hx1 hxu hxcop h26
    · -- Remaining Gap A: 5*u ≤ 11*x ∧ 2*x < u => 2*x lands in Gap B (10*u ≤ 11*(2x) < 11*u => 26*u ≤ 33*(2x))!
      have h2x_lt : 2 * x < u := by omega
      have h2x_cop : Nat.gcd (2 * x) u = 1 := coprime_mul_right_nat hcop2 hxcop
      have h2x_gapB : 26 * u ≤ 33 * (2 * x) := by omega
      rcases gapB_cover (2 * x) (by omega) h2x_lt h2x_cop h2x_gapB with ⟨h, ⟨a, b, rfl⟩, hlo, hhi⟩
      refine ⟨2 ^ (a + 1) * 3 ^ b, ⟨a + 1, b, rfl⟩, ?_, ?_⟩
      · have heq : 2 ^ (a + 1) * 3 ^ b * x = 2 ^ a * 3 ^ b * (2 * x) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [heq]; exact hlo
      · have heq : 2 ^ (a + 1) * 3 ^ b * x = 2 ^ a * 3 ^ b * (2 * x) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [heq]; exact hhi

-- Corollary: For ALL odd u >= 3 with 3 ∤ u and 11 ∤ u (NO -1 ∈ H(u)!), 11 ∈ H(u) unconditionally!
theorem thm_absorb_11_of_not_dvd_3 {u : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hu : 3 ≤ u) (hodd : u % 2 = 1) (h3 : u % 3 ≠ 0) (h11 : u % 11 ≠ 0) :
    g 11 = true ∧ InH u g 11 := by
  have hcop3 : Nat.gcd 3 u = 1 := by
    have h1 : Nat.gcd 3 u = Nat.gcd (u % 3) 3 := by exact Nat.gcd_rec _ _
    rw [h1]
    have : u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  have hcop11 : Nat.gcd 11 u = 1 := by
    have h1 : Nat.gcd 11 u ∣ 11 := Nat.gcd_dvd_left 11 u
    have h2 : Nat.gcd 11 u ∣ u := Nat.gcd_dvd_right 11 u
    have h11p : IsPrime 11 := by
      refine ⟨by omega, ?_⟩
      intro d hd
      have hd11 : d ≤ 11 := Nat.le_of_dvd (by omega) hd
      have hmod0 : 11 % d = 0 := Nat.mod_eq_zero_of_dvd hd
      have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
        omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
    rcases h11p.2 (Nat.gcd 11 u) h1 with heq | heq
    · exact heq
    · rw [heq] at h2; rcases h2 with ⟨k, hk⟩; omega
  have h3H : InH u g 3 := ((thm_absorb_le_8_and_P_ge_11 hg hu hodd).1 3 (by omega) (by omega) hcop3).2
  have h2H : InH u g 2 := two_in_H hg hu hodd
  have hH : ∀ h, TwoThreeSubgroup h → InH u g h := by
    rintro h ⟨a, b, rfl⟩
    exact inH_mul (inH_pow h2H a) (inH_pow h3H b)
  have hcov := thm_cert_C7_one_sided_23 hu hodd h3
  have hqM : 11 * ((4 * u - 1) / 11) < 4 * u := by omega
  exact thm_self_bootstrap_absorb hg hu hH hcov (by omega) hcop11 hqM

end TaskX1CoreBreakthroughs

-- ============================================================================
-- Kernel Axiom Audits (Must all be subsets of [propext, Classical.choice, Quot.sound])
-- ============================================================================
#print axioms TaskX1CoreBreakthroughs.thm_coprime_truncation
#print axioms TaskX1CoreBreakthroughs.thm_self_bootstrap_absorb
#print axioms TaskX1CoreBreakthroughs.thm_hyperbolic_and_quadratic_closure
#print axioms TaskX1CoreBreakthroughs.thm_M_pow2_le_half
#print axioms TaskX1CoreBreakthroughs.thm_absorb_le_8_and_P_ge_11
#print axioms TaskX1CoreBreakthroughs.thm_neg_one_one_fifth_bound
#print axioms TaskX1CoreBreakthroughs.thm_neg_one_absorb_le_19_and_P_ge_23
#print axioms TaskX1CoreBreakthroughs.thm_P_smooth_clean
#print axioms TaskX1CoreBreakthroughs.thm_mod4_and_mod8_locks
#print axioms TaskX1CoreBreakthroughs.thm_mod11_automaton_bound
#print axioms TaskX1CoreBreakthroughs.thm_mersenne_pow2_subgroup_impossible
#print axioms TaskX1CoreBreakthroughs.thm_q701_kills_u_star_star
#print axioms TaskX1CoreBreakthroughs.thm_cert_C7_one_sided_23
#print axioms TaskX1CoreBreakthroughs.thm_absorb_11_of_not_dvd_3
