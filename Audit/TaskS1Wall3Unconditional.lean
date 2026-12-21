/-
  TaskS1Wall3Unconditional.lean
  Pure Lean 4.36.0 (0 imports) formalization of Wall 3 Unconditional Breakthroughs:
    - Part A (W3-A1): Full-kernel HasColdStart105 p 130 (+ 6-candidate 168 bonus bound)
    - Part B (W3-A2-single): No single <2>-coset dirty set for u = 105*p (prime p > 19)
    - Part C (W3-C-extremal + W3-C-equiv): Extremal coset kill & j=0 odd-part redundancy
    - Part D (W3-B-new13): Zero-entropy coupled automata Q_{1,alt37} (22 states)
                           and subcritical (13,17,19,23,q5) for q5 in {53,61,79} (154 states)
-/

-- ============================================================================
-- Section 1: Core Definitions & Elementary Number Theory (0 imports)
-- ============================================================================

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

structure ValidColoring (u : Nat) (g : Nat → Bool) : Prop where
  one_clean : g 1 = true
  period_u  : ∀ x : Nat, 1 ≤ x → x < 3 * u → g (x + u) = g x
  mul_clean : ∀ a b : Nat, 1 ≤ a → 1 ≤ b → a * b < 4 * u →
                g a = true → g b = true → g (a * b) = true

def IsUnit (u x : Nat) : Prop :=
  1 ≤ x ∧ x < u ∧ Nat.Coprime x u

def InC (u : Nat) (g : Nat → Bool) (x : Nat) : Prop :=
  IsUnit u x ∧ g x = true

def InH (u : Nat) (g : Nat → Bool) (h : Nat) : Prop :=
  IsUnit u h ∧ ∀ x : Nat, IsUnit u x → g ((h * x) % u) = g x

def TwoCoset (u d₀ x : Nat) : Prop :=
  ∃ k : Nat, x = (d₀ * 2 ^ k) % u

def HasMod105FullKernel (p : Nat) (g : Nat → Bool) : Prop :=
  ∀ x : Nat, IsUnit (105 * p) x → x % p = 1 → InH (105 * p) g x

def HasCleanColdStart105 (p N : Nat) (g : Nat → Bool) : Prop :=
  ∀ a : Nat, 1 ≤ a → a ≤ N → Nat.Coprime a (105 * p) → InC (105 * p) g a

def HasColdStart105 (p N : Nat) (g : Nat → Bool) : Prop :=
  ∀ a : Nat, 1 ≤ a → a ≤ N → Nat.Coprime a (105 * p) → InH (105 * p) g a

def InExtremalCoset (u x : Nat) : Prop :=
  ∃ k : Nat, x = (u - (2 ^ k % u)) % u

def oddPartAux : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => if n % 2 = 0 then oddPartAux k (n / 2) else n

def oddPart (n : Nat) : Nat :=
  oddPartAux n n

def InOddSet0123 (u : Nat) (K : Nat → Prop) (m : Nat) : Prop :=
  ∃ x j : Nat, K x ∧ j ≤ 3 ∧ oddPart (x + j * u) = m

def InOddSet123 (u : Nat) (K : Nat → Prop) (m : Nat) : Prop :=
  ∃ x j : Nat, K x ∧ 1 ≤ j ∧ j ≤ 3 ∧ oddPart (x + j * u) = m

def SatisfiesQForbidden (u : Nat) (K : Nat → Prop) (qs : List Nat) : Prop :=
  ∀ q ∈ qs, ∀ x : Nat, K x → ∀ j : Nat, j ≤ 3 → ¬ (q ∣ (x + j * u))

-- Basic modular and coprimality lemmas

theorem coprime_mod_left (a m : Nat) : Nat.Coprime (a % m) m ↔ Nat.Coprime a m := by
  unfold Nat.Coprime
  by_cases hm : m = 0
  · subst hm; simp
  · have h1 : Nat.gcd m a = Nat.gcd (a % m) m := Nat.gcd_rec m a
    rw [Nat.gcd_comm a m, h1]

private theorem mod_mul_of_dvd {a b u p : Nat} (hd : p ∣ u) : (a % u * b) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd a hd, ← Nat.mul_mod]

private theorem mul_mod_of_dvd {a b u p : Nat} (hd : p ∣ u) : (a * (b % u)) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd b hd, ← Nat.mul_mod]

theorem coprime_mul_mod_left (a b m : Nat) (ha : Nat.Coprime a m) (hb : Nat.Coprime b m) :
    Nat.Coprime ((a * b) % m) m :=
  (coprime_mod_left (a * b) m).mpr (Nat.Coprime.mul_left ha hb)

theorem coprime_of_mul_coprime_right (a b m : Nat) (h : Nat.Coprime (a * b) m) :
    Nat.Coprime b m :=
  Nat.Coprime.coprime_dvd_left ⟨a, Nat.mul_comm a b⟩ h

theorem coprime_mul_right_iff (a b c : Nat) :
    Nat.Coprime a (b * c) ↔ Nat.Coprime a b ∧ Nat.Coprime a c := by
  constructor
  · intro h
    exact ⟨Nat.Coprime.coprime_dvd_right ⟨c, rfl⟩ h,
           Nat.Coprime.coprime_dvd_right ⟨b, Nat.mul_comm b c⟩ h⟩
  · intro ⟨hb, hc⟩
    exact Nat.Coprime.mul_right hb hc

theorem prime_coprime_of_lt {p a : Nat} (hp : IsPrime p) (h1 : 1 ≤ a) (h2 : a < p) :
    Nat.Coprime a p := by
  unfold Nat.Coprime
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 _ hd with h | h
  · exact h
  · have hda : p ∣ a := h ▸ Nat.gcd_dvd_left a p
    have hle : p ≤ a := Nat.le_of_dvd (by omega) hda
    omega

theorem coprime_two_of_odd {m : Nat} (hodd : m % 2 = 1) : Nat.Coprime 2 m := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec 2 m, hodd]
  decide

theorem isUnit_mul_mod {u a b : Nat} (ha : IsUnit u a) (hb : IsUnit u b) :
    IsUnit u ((a * b) % u) := by
  have hu_ge2 : 2 ≤ u := by have h1 := ha.1; have h2 := ha.2.1; omega
  have hc : Nat.Coprime ((a * b) % u) u := coprime_mul_mod_left a b u ha.2.2 hb.2.2
  have hpos : 1 ≤ (a * b) % u := by
    by_cases hz : (a * b) % u = 0
    · rw [hz] at hc
      unfold Nat.Coprime at hc
      rw [Nat.gcd_zero_left] at hc
      omega
    · omega
  exact ⟨hpos, Nat.mod_lt _ (by omega), hc⟩

theorem isUnit_pow_mod {u a : Nat} (hu : u ≥ 2) (ha : IsUnit u a) :
    ∀ k : Nat, IsUnit u (a ^ k % u)
  | 0 => ⟨by rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]; omega,
          by rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]; omega,
          by rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]; unfold Nat.Coprime; simp⟩
  | k + 1 => by
    have ih := isUnit_pow_mod hu ha k
    have hmul : (a * (a ^ k % u)) % u = a ^ (k + 1) % u := by
      rw [Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_comm a (a ^ k)]
    rw [← hmul]
    exact isUnit_mul_mod ha ih

theorem pigeonhole : ∀ (n : Nat) (f : Nat → Nat),
    (∀ i : Nat, i < n + 1 → f i < n) →
    ∃ i j : Nat, i < j ∧ j < n + 1 ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (by omega)) (by omega)
  | n + 1, f, hf => by
    by_cases hex : ∃ i : Nat, i < n + 1 ∧ f i = f (n + 1)
    · rcases hex with ⟨i, hi, heq⟩
      exact ⟨i, n + 1, hi, by omega, heq⟩
    · have hlt : ∀ i : Nat, i < n + 1 → (if f i < f (n + 1) then f i else f i - 1) < n := by
        intro i hi
        have hne : f i ≠ f (n + 1) := fun heq => hex ⟨i, hi, heq⟩
        have hfi : f i < n + 1 := hf i (by omega)
        have hfl : f (n + 1) < n + 1 := hf (n + 1) (by omega)
        by_cases h : f i < f (n + 1)
        · rw [ite_eq_left h]; omega
        · rw [ite_eq_right h]; omega
      let f' : Nat → Nat := fun i => if f i < f (n + 1) then f i else f i - 1
      rcases pigeonhole n f' hlt with ⟨i, j, hij, hj, heq⟩
      refine ⟨i, j, hij, by omega, ?_⟩
      have hni : f i ≠ f (n + 1) := fun e => hex ⟨i, by omega, e⟩
      have hnj : f j ≠ f (n + 1) := fun e => hex ⟨j, hj, e⟩
      dsimp only [f'] at heq
      split at heq <;> split at heq <;> omega

private theorem dvd_sub_of_mod_eq {m a b : Nat} (h : a % m = b % m) (hle : b ≤ a) :
    m ∣ (a - b) := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hdiv : b / m ≤ a / m := Nat.div_le_div_right hle
  refine ⟨a / m - b / m, ?_⟩
  rw [Nat.mul_sub]
  omega

theorem exists_pow_mod_eq_one {m a : Nat} (hm : m ≥ 2) (hc : Nat.Coprime a m) :
    ∃ d : Nat, d ≥ 1 ∧ a ^ d % m = 1 := by
  let f : Nat → Nat := fun i => a ^ i % m
  have hf : ∀ i : Nat, i < m + 1 → f i < m := fun i _ => Nat.mod_lt _ (by omega)
  rcases pigeonhole m f hf with ⟨i, j, hij, _, heq⟩
  refine ⟨j - i, by omega, ?_⟩
  have ha_pos : a ≥ 1 := by
    by_cases hz : a = 0
    · subst hz; unfold Nat.Coprime at hc; rw [Nat.gcd_zero_left] at hc; omega
    · omega
  have hge1 : a ^ (j - i) ≥ 1 := Nat.one_le_pow _ _ ha_pos
  have hpow : a ^ j = a ^ i * a ^ (j - i) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hle : a ^ i ≤ a ^ j := by
    rw [hpow]; exact Nat.le_mul_of_pos_right _ hge1
  have hsub : m ∣ a ^ j - a ^ i := dvd_sub_of_mod_eq heq.symm hle
  have hfac : a ^ j - a ^ i = a ^ i * (a ^ (j - i) - 1) := by
    rw [hpow, Nat.mul_sub, Nat.mul_one]
  rw [hfac] at hsub
  have hci : Nat.Coprime m (a ^ i) := (Nat.Coprime.pow_left i hc).symm
  have hdvd : m ∣ a ^ (j - i) - 1 := Nat.Coprime.dvd_of_dvd_mul_left hci hsub
  rcases hdvd with ⟨q, hq⟩
  have hdecomp : a ^ (j - i) = 1 + m * q := by omega
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem exists_mod_inv {m a : Nat} (hm : m ≥ 2) (hc : Nat.Coprime a m) :
    ∃ b : Nat, b < m ∧ (a * b) % m = 1 := by
  rcases exists_pow_mod_eq_one hm hc with ⟨d, hd, hpow⟩
  refine ⟨a ^ (d - 1) % m, Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.mul_mod_mod]
  have hmul : a * a ^ (d - 1) = a ^ d := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  rw [hmul, hpow]

theorem period_mod {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    {n : Nat} (h1 : 1 ≤ n) (h4 : n < 4 * u) (hpos : 1 ≤ n % u) :
    g (n % u) = g n := by
  by_cases c0 : n < u
  · rw [Nat.mod_eq_of_lt c0]
  · by_cases c1 : n < 2 * u
    · have hm : n % u = n - u := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have heq : g ((n - u) + u) = g (n - u) := hg.period_u (n - u) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at heq
      rw [hm, heq]
    · by_cases c2 : n < 3 * u
      · have hm : n % u = n - 2 * u := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
              show n - u - u = n - 2 * u by omega, Nat.mod_eq_of_lt (by omega)]
        have e1 : g ((n - 2 * u) + u) = g (n - 2 * u) := hg.period_u (n - 2 * u) (by omega) (by omega)
        have e2 : g ((n - u) + u) = g (n - u) := hg.period_u (n - u) (by omega) (by omega)
        rw [show (n - 2 * u) + u = n - u by omega] at e1
        rw [show (n - u) + u = n by omega] at e2
        rw [hm, e2, e1]
      · have hm : n % u = n - 3 * u := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_sub_mod (by omega),
              show n - u - u - u = n - 3 * u by omega, Nat.mod_eq_of_lt (by omega)]
        have e1 : g ((n - 3 * u) + u) = g (n - 3 * u) := hg.period_u (n - 3 * u) (by omega) (by omega)
        have e2 : g ((n - 2 * u) + u) = g (n - 2 * u) := hg.period_u (n - 2 * u) (by omega) (by omega)
        have e3 : g ((n - u) + u) = g (n - u) := hg.period_u (n - u) (by omega) (by omega)
        rw [show (n - 3 * u) + u = n - 2 * u by omega] at e1
        rw [show (n - 2 * u) + u = n - u by omega] at e2
        rw [show (n - u) + u = n by omega] at e3
        rw [hm, e3, e2, e1]

theorem inH_one {u : Nat} {g : Nat → Bool} (hu : u ≥ 2) : InH u g 1 := by
  refine ⟨⟨by omega, by omega, by unfold Nat.Coprime; simp⟩, ?_⟩
  intro x hx
  rw [Nat.one_mul, Nat.mod_eq_of_lt hx.2.1]

theorem inH_mul_mod {u : Nat} {g : Nat → Bool} {h₁ h₂ : Nat}
    (hh₁ : InH u g h₁) (hh₂ : InH u g h₂) : InH u g ((h₁ * h₂) % u) := by
  refine ⟨isUnit_mul_mod hh₁.1 hh₂.1, ?_⟩
  intro x hx
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod h₁ (h₂ * x) u]
  rw [hh₁.2 ((h₂ * x) % u) (isUnit_mul_mod hh₂.1 hx), hh₂.2 x hx]

theorem inH_pow_mod {u : Nat} {g : Nat → Bool} {h : Nat}
    (hu : u ≥ 2) (hh : InH u g h) : ∀ k : Nat, InH u g (h ^ k % u)
  | 0 => by
    rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]
    exact inH_one hu
  | k + 1 => by
    have ih := inH_pow_mod hu hh k
    have hmul : (h * (h ^ k % u)) % u = h ^ (k + 1) % u := by
      rw [Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_comm h (h ^ k)]
    rw [← hmul]
    exact inH_mul_mod hh ih

-- General M(H) absorption lemma (NO -1 ∈ H assumption, NO finite cardinality needed!)
theorem inH_of_coset_bound {u : Nat} {g : Nat → Bool} {a : Nat}
    (hu : u ≥ 2) (hg : ValidColoring u g) (ha : InC u g a)
    (hbound : ∀ x : Nat, IsUnit u x → ∃ h : Nat, InH u g h ∧ a * ((h * x) % u) < 4 * u) :
    InH u g a := by
  have himp : ∀ x : Nat, IsUnit u x → g x = true → g ((a * x) % u) = true := by
    intro x hx hgx
    rcases hbound x hx with ⟨h, hh, hlt⟩
    let y := (h * x) % u
    have hy : IsUnit u y := isUnit_mul_mod hh.1 hx
    have hgy : g y = true := by rw [hh.2 x hx]; exact hgx
    have hay : IsUnit u ((a * y) % u) := isUnit_mul_mod ha.1 hy
    have hmul_clean : g (a * y) = true :=
      hg.mul_clean a y ha.1.1 hy.1 hlt ha.2 hgy
    have hg_mod : g ((a * y) % u) = true := by
      rw [period_mod hg (Nat.mul_pos ha.1.1 hy.1) hlt hay.1]
      exact hmul_clean
    have hcomm : (h * ((a * x) % u)) % u = (a * y) % u := by
      dsimp only [y]
      rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_comm h a]
    rw [← hh.2 ((a * x) % u) (isUnit_mul_mod ha.1 hx), hcomm]
    exact hg_mod
  have himp_pow : ∀ k x : Nat, IsUnit u x → g x = true → g (((a ^ k % u) * x) % u) = true := by
    intro k
    induction k with
    | zero =>
      intro x hx hgx
      rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < u), Nat.one_mul, Nat.mod_eq_of_lt hx.2.1]
      exact hgx
    | succ k ih =>
      intro x hx hgx
      have hmul : (((a ^ (k + 1) % u) * x) % u) = (a * (((a ^ k % u) * x) % u)) % u := by
        rw [Nat.mod_mul_mod, Nat.mul_mod_mod,
            ← Nat.mul_assoc a (a ^ k % u) x,
            ← Nat.mod_mul_mod (a * (a ^ k % u)) x u,
            Nat.mul_mod_mod, Nat.mod_mul_mod,
            Nat.pow_succ, Nat.mul_comm (a ^ k) a]
      rw [hmul]
      exact himp _ (isUnit_mul_mod (isUnit_pow_mod hu ha.1 k) hx) (ih x hx hgx)
  refine ⟨ha.1, ?_⟩
  intro x hx
  rcases Bool.eq_false_or_eq_true (g x) with hgx | hgx
  · rw [hgx, himp x hx hgx]
  · rw [hgx]
    rcases Bool.eq_false_or_eq_true (g ((a * x) % u)) with hax | hax
    · exfalso
      rcases exists_pow_mod_eq_one hu ha.1.2.2 with ⟨d, hd, hpow⟩
      have hres := himp_pow (d - 1) ((a * x) % u) (isUnit_mul_mod ha.1 hx) hax
      have heq : (((a ^ (d - 1) % u) * ((a * x) % u)) % u) = x := by
        rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.mul_assoc]
        have hp : a ^ (d - 1) * a = a ^ d := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [hp, ← Nat.mod_mul_mod, hpow, Nat.one_mul, Nat.mod_eq_of_lt hx.2.1]
      rw [heq, hgx] at hres
      cases hres
    · exact hax

theorem inH_two_of_clean {u : Nat} {g : Nat → Bool}
    (hu : u ≥ 3) (hodd : u % 2 = 1) (hg : ValidColoring u g) (h2 : g 2 = true) :
    InH u g 2 := by
  have h2u : IsUnit u 2 := ⟨by omega, by omega, coprime_two_of_odd hodd⟩
  exact inH_of_coset_bound (by omega) hg ⟨h2u, h2⟩ fun x hx =>
    ⟨1, inH_one (by omega), by
      rw [Nat.one_mul, Nat.mod_eq_of_lt hx.2.1]
      have := hx.2.1; omega⟩

-- ============================================================================
-- Section 2: Part A — W3-A1 Full-Kernel HasColdStart105 p 130 (+ 6-cand bonus)
-- ============================================================================

theorem partA_five_cand_mod105_cover :
    ∀ t : Fin 105,
      Nat.gcd t.val 105 = 1 ∨
      Nat.gcd (t.val + 1) 105 = 1 ∨
      Nat.gcd (t.val + 2) 105 = 1 ∨
      Nat.gcd (2 * t.val + 1) 105 = 1 ∨
      Nat.gcd (4 * t.val + 1) 105 = 1 := by
  decide

theorem partA_six_cand_mod105_cover :
    ∀ t : Fin 105,
      Nat.gcd t.val 105 = 1 ∨
      Nat.gcd (t.val + 1) 105 = 1 ∨
      Nat.gcd (t.val + 2) 105 = 1 ∨
      Nat.gcd (2 * t.val + 1) 105 = 1 ∨
      (Nat.gcd (4 * t.val + 1) 105 = 1 ∧ Nat.gcd (8 * t.val + 102) 105 = 1) := by
  decide

theorem mod_p_halving_orbit {p : Nat} (hodd : p % 2 = 1) (hp : p ≥ 3) :
    ∀ r : Nat, 1 ≤ r → r < p → ∃ k : Nat, 1 ≤ (2 ^ k * r) % p ∧ (2 ^ k * r) % p ≤ (p - 1) / 2 := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro h1 hlt
    by_cases hle : r ≤ (p - 1) / 2
    · exact ⟨0, by rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hlt]; exact h1,
               by rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hlt]; exact hle⟩
    · have hr' : 1 ≤ 2 * r - p ∧ 2 * r - p < r := by omega
      rcases ih (2 * r - p) hr'.2 hr'.1 (by omega) with ⟨k, hk1, hk2⟩
      have hmod : (2 ^ (k + 1) * r) % p = (2 ^ k * (2 * r - p)) % p := by
        have heq : 2 ^ (k + 1) * r = 2 ^ k * (2 * r - p) + 2 ^ k * p := by
          rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        rw [heq, Nat.add_mul_mod_self_right]
      exact ⟨k + 1, by rw [hmod]; exact hk1, by rw [hmod]; exact hk2⟩

private theorem partA_cand_in_coset {p : Nat} {g : Nat → Bool}
    (hp : p ≥ 3) (hcop_p : Nat.Coprime p 105)
    (h2H : InH (105 * p) g 2) (hker : HasMod105FullKernel p g)
    {x y c e : Nat} (hx : IsUnit (105 * p) x)
    (hxy : ∃ h0 : Nat, InH (105 * p) g h0 ∧ y = (h0 * x) % (105 * p))
    (hc_pos : 1 ≤ c) (hc_lt : c < 105 * p) (hc105 : Nat.Coprime c 105)
    (hcp : c % p = (2 ^ e * y) % p) :
    ∃ h : Nat, InH (105 * p) g h ∧ (h * x) % (105 * p) = c := by
  let _ := hcop_p
  let u := 105 * p
  have hu : u ≥ 2 := by omega
  rcases hxy with ⟨h0, hh0, hy_eq⟩
  have hy_u : IsUnit u y := by rw [hy_eq]; exact isUnit_mul_mod hh0.1 hx
  have h2eH : InH u g (2 ^ e % u) := inH_pow_mod hu h2H e
  let z := ((2 ^ e % u) * y) % u
  have hz_u : IsUnit u z := isUnit_mul_mod h2eH.1 hy_u
  have hz_p : z % p = c % p := by
    have hdvd : p ∣ u := ⟨105, Nat.mul_comm 105 p⟩
    dsimp only [z]
    rw [Nat.mod_mod_of_dvd _ hdvd, mod_mul_of_dvd hdvd, hcp]
  rcases exists_mod_inv hu hz_u.2.2 with ⟨w, hw_lt, hw⟩
  have hcp_unit : Nat.Coprime c p := by
    rw [← coprime_mod_left c p, ← hz_p, coprime_mod_left z p]
    exact ((coprime_mul_right_iff z 105 p).mp hz_u.2.2).2
  have hc_u : IsUnit u c := ⟨hc_pos, hc_lt, (coprime_mul_right_iff c 105 p).mpr ⟨hc105, hcp_unit⟩⟩
  let k := (c * w) % u
  have hk_u : IsUnit u k := by
    have hw_u : IsUnit u w := by
      have hpos : 1 ≤ w := by
        by_cases h0w : w = 0
        · rw [h0w, Nat.mul_zero, Nat.zero_mod] at hw; omega
        · omega
      have hc_w : Nat.Coprime w u := by
        unfold Nat.Coprime
        apply Nat.dvd_antisymm
        · have d1 : Nat.gcd w u ∣ w := Nat.gcd_dvd_left w u
          have d2 : Nat.gcd w u ∣ u := Nat.gcd_dvd_right w u
          have d3 : Nat.gcd w u ∣ z * w := Nat.dvd_trans d1 ⟨z, Nat.mul_comm z w⟩
          have d4 : Nat.gcd w u ∣ (z * w) % u := by
            have hrem : (z * w) % u = z * w - u * (z * w / u) := by
              have := Nat.div_add_mod (z * w) u; omega
            rw [hrem]
            exact Nat.dvd_sub d3 (Nat.dvd_trans d2 ⟨z * w / u, rfl⟩)
          rw [hw] at d4; exact d4
        · exact Nat.one_dvd _
      exact ⟨hpos, hw_lt, hc_w⟩
    exact isUnit_mul_mod hc_u hw_u
  have hk_p : k % p = 1 := by
    have hdvd : p ∣ u := ⟨105, Nat.mul_comm 105 p⟩
    have hzw_p : (z * w) % p = 1 := by
      have := Nat.mod_mod_of_dvd (z * w) hdvd
      rw [hw, Nat.mod_eq_of_lt (by omega : 1 < p)] at this
      exact this.symm
    have hcw_p : (c * w) % p = (z * w) % p := by
      rw [Nat.mul_mod, ← hz_p, ← Nat.mul_mod]
    dsimp only [k]
    rw [Nat.mod_mod_of_dvd _ hdvd, hcw_p, hzw_p]
  have hkH : InH u g k := hker k hk_u hk_p
  refine ⟨(k * ((2 ^ e % u) * h0 % u)) % u, inH_mul_mod hkH (inH_mul_mod h2eH hh0), ?_⟩
  have heq : ((k * ((2 ^ e % u) * h0 % u)) % u * x) % u = (k * z) % u := by
    dsimp only [z]
    rw [hy_eq]
    have h1 : (k * (2 ^ e % u * h0 % u) % u * x) % u = (k * (2 ^ e * (h0 * x))) % u := by
      have ha : (2 ^ e % u * h0 % u * x) % u = (2 ^ e * (h0 * x)) % u := by
        rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mod_mul_mod]
      calc (k * (2 ^ e % u * h0 % u) % u * x) % u
          = (k * (2 ^ e % u * h0 % u) * x) % u := Nat.mod_mul_mod _ _ _
        _ = (k * (2 ^ e % u * h0 % u * x)) % u := by rw [Nat.mul_assoc]
        _ = (k * (2 ^ e % u * h0 % u * x % u)) % u := (Nat.mul_mod_mod _ _ _).symm
        _ = (k * (2 ^ e * (h0 * x) % u)) % u := by rw [ha]
        _ = (k * (2 ^ e * (h0 * x))) % u := Nat.mul_mod_mod _ _ _
    have h2 : (k * ((2 ^ e % u * (h0 * x % u)) % u)) % u = (k * (2 ^ e * (h0 * x))) % u := by
      rw [Nat.mod_mul_mod (2 ^ e) (h0 * x % u) u,
          Nat.mul_mod_mod (2 ^ e) (h0 * x) u,
          Nat.mul_mod_mod k (2 ^ e * (h0 * x)) u]
    rw [h1, h2]
  rw [heq]
  dsimp only [k]
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm w z,
      ← Nat.mul_mod_mod c (z * w) u, hw, Nat.mul_one, Nat.mod_eq_of_lt hc_lt]

private theorem partA_pick_t {p r₀ : Nat} (hcop_p : Nat.Coprime p 105) :
    ∃ t : Fin 105, (p * t.val) % 105 = r₀ % 105 := by
  rcases exists_mod_inv (by omega : 105 ≥ 2) hcop_p with ⟨pInv, _, hpInv⟩
  refine ⟨⟨(r₀ * pInv) % 105, Nat.mod_lt _ (by omega)⟩, ?_⟩
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm p r₀, Nat.mul_assoc,
      ← Nat.mul_mod_mod r₀ (p * pInv) 105, hpInv, Nat.mul_one]

private theorem partA_cand_gcd105 {p t a b : Nat} (hcop_p : Nat.Coprime p 105)
    {r₀ : Nat} (ht : (p * t) % 105 = r₀ % 105) (hab : Nat.gcd (a * t + b) 105 = 1) :
    Nat.Coprime (a * r₀ + b * p) 105 := by
  have hmod : (a * r₀ + b * p) % 105 = (p * (a * t + b)) % 105 := by
    have h1 : (a * r₀) % 105 = (a * (p * t)) % 105 := by
      rw [Nat.mul_mod, ← ht, ← Nat.mul_mod]
    rw [Nat.add_mod, h1, ← Nat.add_mod]
    congr 1
    rw [Nat.mul_add, Nat.mul_comm b p, Nat.mul_comm p (a * t),
        Nat.mul_assoc a t p, Nat.mul_comm t p, ← Nat.mul_assoc a p t,
        Nat.mul_comm a p, Nat.mul_assoc p a t]
  rw [← coprime_mod_left (a * r₀ + b * p) 105, hmod, coprime_mod_left]
  exact Nat.Coprime.mul_left hcop_p hab

theorem partA_coset_rep_le_3p_sub_2 {p : Nat} {g : Nat → Bool}
    (hp : p ≥ 3) (hodd : p % 2 = 1) (hcop_p : Nat.Coprime p 105)
    (h2H : InH (105 * p) g 2) (hker : HasMod105FullKernel p g)
    {x : Nat} (hx : IsUnit (105 * p) x) :
    ∃ h : Nat, InH (105 * p) g h ∧ (h * x) % (105 * p) ≤ 3 * p - 2 := by
  let u := 105 * p
  have hu : u ≥ 2 := by omega
  have hxp_cop : Nat.Coprime x p := ((coprime_mul_right_iff x 105 p).mp hx.2.2).2
  have hxp_pos : 1 ≤ x % p := by
    by_cases hz : x % p = 0
    · rw [← coprime_mod_left x p, hz] at hxp_cop
      unfold Nat.Coprime at hxp_cop; rw [Nat.gcd_zero_left] at hxp_cop; omega
    · omega
  rcases mod_p_halving_orbit hodd hp (x % p) hxp_pos (Nat.mod_lt _ (by omega)) with ⟨k, hk1, hk2⟩
  let h0 := 2 ^ k % u
  have hh0 : InH u g h0 := inH_pow_mod hu h2H k
  let y := (h0 * x) % u
  let r₀ := y % p
  have hr₀_eq : r₀ = (2 ^ k * (x % p)) % p := by
    have hdvd : p ∣ u := ⟨105, Nat.mul_comm 105 p⟩
    dsimp only [r₀, y, h0]
    rw [Nat.mod_mod_of_dvd _ hdvd, mod_mul_of_dvd hdvd, Nat.mul_mod,
        Nat.mul_mod (2 ^ k) (x % p) p, Nat.mod_mod]
  have hr₀_mod : r₀ % p = y % p := Nat.mod_mod y p
  have hr₀_lo : 1 ≤ r₀ := hr₀_eq ▸ hk1
  have hr₀_hi : r₀ ≤ (p - 1) / 2 := hr₀_eq ▸ hk2
  rcases partA_pick_t hcop_p (r₀ := r₀) with ⟨t, ht⟩
  have hxy : ∃ h0' : Nat, InH u g h0' ∧ y = (h0' * x) % u := ⟨h0, hh0, rfl⟩
  have hmod_r : ∀ e a b : Nat, a = 2 ^ e →
      ((a * r₀ + b * p) % p = (2 ^ e * y) % p) := by
    intro e a b ha
    rw [ha, Nat.add_mul_mod_self_right, Nat.mul_mod, Nat.mul_mod (2 ^ e) y p, hr₀_mod]
  rcases partA_five_cand_mod105_cover t with c0 | c1 | c2 | c3 | c4
  · have hc : Nat.Coprime r₀ 105 := by
      have := partA_cand_gcd105 hcop_p ht (a := 1) (b := 0) (by simpa using c0)
      simpa using this
    rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := r₀) (e := 0)
      hr₀_lo (by omega) hc (by rw [Nat.pow_zero, Nat.one_mul, hr₀_mod]) with ⟨h, hh, heq⟩
    exact ⟨h, hh, by rw [heq]; omega⟩
  · have hc : Nat.Coprime (r₀ + p) 105 := by
      have := partA_cand_gcd105 hcop_p ht (a := 1) (b := 1) (by simpa using c1)
      simpa using this
    rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := r₀ + p) (e := 0)
      (by omega) (by omega) hc (by rw [Nat.add_mod_right, Nat.pow_zero, Nat.one_mul, hr₀_mod]) with ⟨h, hh, heq⟩
    exact ⟨h, hh, by rw [heq]; omega⟩
  · have hc : Nat.Coprime (r₀ + 2 * p) 105 := by
      have := partA_cand_gcd105 hcop_p ht (a := 1) (b := 2) (by simpa using c2)
      simpa using this
    rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := r₀ + 2 * p) (e := 0)
      (by omega) (by omega) hc (by rw [Nat.add_mul_mod_self_right, Nat.pow_zero, Nat.one_mul, hr₀_mod]) with ⟨h, hh, heq⟩
    exact ⟨h, hh, by rw [heq]; omega⟩
  · have hc : Nat.Coprime (2 * r₀ + p) 105 := by
      have := partA_cand_gcd105 hcop_p ht (a := 2) (b := 1) c3
      simpa using this
    rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := 2 * r₀ + p) (e := 1)
      (by omega) (by omega) hc (by simpa using hmod_r 1 2 1 rfl) with ⟨h, hh, heq⟩
    exact ⟨h, hh, by rw [heq]; omega⟩
  · have hc : Nat.Coprime (4 * r₀ + p) 105 := by
      have := partA_cand_gcd105 hcop_p ht (a := 4) (b := 1) c4
      simpa using this
    rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := 4 * r₀ + p) (e := 2)
      (by omega) (by omega) hc (by simpa using hmod_r 2 4 1 rfl) with ⟨h, hh, heq⟩
    exact ⟨h, hh, by rw [heq]; omega⟩

theorem partA_full_kernel_absorb_140 {p : Nat} {g : Nat → Bool}
    (hp : p > 105) (hodd : p % 2 = 1) (hcop_p : Nat.Coprime p 105)
    (hg : ValidColoring (105 * p) g) (h2 : g 2 = true) (hker : HasMod105FullKernel p g)
    {a : Nat} (ha_le : a ≤ 140) (haC : InC (105 * p) g a) :
    InH (105 * p) g a := by
  have hu : 105 * p ≥ 3 := by omega
  have h2H : InH (105 * p) g 2 := inH_two_of_clean hu (by omega) hg h2
  refine inH_of_coset_bound (by omega) hg haC ?_
  intro x hx
  rcases partA_coset_rep_le_3p_sub_2 (by omega) hodd hcop_p h2H hker hx with ⟨h, hh, hle⟩
  refine ⟨h, hh, ?_⟩
  have hm : a * ((h * x) % (105 * p)) ≤ 140 * (3 * p - 2) := Nat.mul_le_mul ha_le hle
  omega

theorem partA_HasColdStart105_130 {p : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hgt : p > 420)
    (hg : ValidColoring (105 * p) g) (hker : HasMod105FullKernel p g)
    (hclean : HasCleanColdStart105 p 130 g) :
    HasColdStart105 p 130 g := by
  have hodd : p % 2 = 1 := by
    by_cases he : p % 2 = 0
    · have h2d : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
      rcases hp.2 2 h2d with h | h <;> omega
    · omega
  have hcop_p : Nat.Coprime p 105 := by
    have h1 : Nat.Coprime p 3 := (prime_coprime_of_lt hp (by omega) (by omega)).symm
    have h2 : Nat.Coprime p 5 := (prime_coprime_of_lt hp (by omega) (by omega)).symm
    have h3 : Nat.Coprime p 7 := (prime_coprime_of_lt hp (by omega) (by omega)).symm
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right h1 h2) h3
  have h2cop : Nat.Coprime 2 (105 * p) := coprime_two_of_odd (by omega)
  have h2C : InC (105 * p) g 2 := hclean 2 (by omega) (by omega) h2cop
  intro a ha1 ha130 hacop
  exact partA_full_kernel_absorb_140 (by omega) hodd hcop_p hg h2C.2 hker (by omega)
    (hclean a ha1 ha130 hacop)

-- Bonus: 6-candidate strengthened bound M(H) ≤ (5p - 1) / 2 and [1, 168]* ∩ C ⊆ H
theorem partA_six_cand_coset_rep_bound {p : Nat} {g : Nat → Bool}
    (hp : p ≥ 3) (hodd : p % 2 = 1) (hcop_p : Nat.Coprime p 105)
    (h2H : InH (105 * p) g 2) (hker : HasMod105FullKernel p g)
    {x : Nat} (hx : IsUnit (105 * p) x) :
    ∃ h : Nat, InH (105 * p) g h ∧ (h * x) % (105 * p) ≤ (5 * p - 1) / 2 := by
  let u := 105 * p
  have hu : u ≥ 2 := by omega
  have hxp_cop : Nat.Coprime x p := ((coprime_mul_right_iff x 105 p).mp hx.2.2).2
  have hxp_pos : 1 ≤ x % p := by
    by_cases hz : x % p = 0
    · rw [← coprime_mod_left x p, hz] at hxp_cop
      unfold Nat.Coprime at hxp_cop; rw [Nat.gcd_zero_left] at hxp_cop; omega
    · omega
  rcases mod_p_halving_orbit hodd hp (x % p) hxp_pos (Nat.mod_lt _ (by omega)) with ⟨k, hk1, hk2⟩
  let h0 := 2 ^ k % u
  have hh0 : InH u g h0 := inH_pow_mod hu h2H k
  let y := (h0 * x) % u
  let r₀ := y % p
  have hr₀_eq : r₀ = (2 ^ k * (x % p)) % p := by
    have hdvd : p ∣ u := ⟨105, Nat.mul_comm 105 p⟩
    dsimp only [r₀, y, h0]
    rw [Nat.mod_mod_of_dvd _ hdvd, mod_mul_of_dvd hdvd, Nat.mul_mod,
        Nat.mul_mod (2 ^ k) (x % p) p, Nat.mod_mod]
  have hr₀_mod : r₀ % p = y % p := Nat.mod_mod y p
  have hr₀_lo : 1 ≤ r₀ := hr₀_eq ▸ hk1
  have hr₀_hi : r₀ ≤ (p - 1) / 2 := hr₀_eq ▸ hk2
  rcases partA_pick_t hcop_p (r₀ := r₀) with ⟨t, ht⟩
  have hxy : ∃ h0' : Nat, InH u g h0' ∧ y = (h0' * x) % u := ⟨h0, hh0, rfl⟩
  have hmod_r : ∀ e a b : Nat, a = 2 ^ e →
      ((a * r₀ + b * p) % p = (2 ^ e * y) % p) := by
    intro e a b ha
    rw [ha, Nat.add_mul_mod_self_right, Nat.mul_mod, Nat.mul_mod (2 ^ e) y p, hr₀_mod]
  rcases partA_six_cand_mod105_cover t with c0 | c1 | c2 | c3 | ⟨c4, c5⟩
  · have hc : Nat.Coprime r₀ 105 := by
      have := partA_cand_gcd105 hcop_p ht (a := 1) (b := 0) (by simpa using c0)
      simpa using this
    rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := r₀) (e := 0)
      hr₀_lo (by omega) hc (by rw [Nat.pow_zero, Nat.one_mul, hr₀_mod]) with ⟨h, hh, heq⟩
    exact ⟨h, hh, by rw [heq]; omega⟩
  · have hc : Nat.Coprime (r₀ + p) 105 := by
      have := partA_cand_gcd105 hcop_p ht (a := 1) (b := 1) (by simpa using c1)
      simpa using this
    rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := r₀ + p) (e := 0)
      (by omega) (by omega) hc (by rw [Nat.add_mod_right, Nat.pow_zero, Nat.one_mul, hr₀_mod]) with ⟨h, hh, heq⟩
    exact ⟨h, hh, by rw [heq]; omega⟩
  · have hc : Nat.Coprime (r₀ + 2 * p) 105 := by
      have := partA_cand_gcd105 hcop_p ht (a := 1) (b := 2) (by simpa using c2)
      simpa using this
    rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := r₀ + 2 * p) (e := 0)
      (by omega) (by omega) hc (by rw [Nat.add_mul_mod_self_right, Nat.pow_zero, Nat.one_mul, hr₀_mod]) with ⟨h, hh, heq⟩
    exact ⟨h, hh, by rw [heq]; omega⟩
  · have hc : Nat.Coprime (2 * r₀ + p) 105 := by
      have := partA_cand_gcd105 hcop_p ht (a := 2) (b := 1) c3
      simpa using this
    rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := 2 * r₀ + p) (e := 1)
      (by omega) (by omega) hc (by simpa using hmod_r 1 2 1 rfl) with ⟨h, hh, heq⟩
    exact ⟨h, hh, by rw [heq]; omega⟩
  · by_cases hsplit : 8 * r₀ ≤ 3 * p
    · have hc : Nat.Coprime (4 * r₀ + p) 105 := by
        have := partA_cand_gcd105 hcop_p ht (a := 4) (b := 1) c4
        simpa using this
      rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := 4 * r₀ + p) (e := 2)
        (by omega) (by omega) hc (by simpa using hmod_r 2 4 1 rfl) with ⟨h, hh, heq⟩
      exact ⟨h, hh, by rw [heq]; omega⟩
    · let c := 8 * r₀ - 3 * p
      have hplus : c + 3 * p = 8 * r₀ := by omega
      have h105_eq : c % 105 = (p * (8 * t.val + 102)) % 105 := by
        have hsum : (c + 3 * p) % 105 = (p * (8 * t.val)) % 105 := by
          rw [hplus, Nat.mul_mod, ← ht, ← Nat.mul_mod]
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm 8 p, Nat.mul_assoc]
        have hadd : (c + 3 * p + 102 * p) % 105 = (p * (8 * t.val) + 102 * p) % 105 := by
          rw [Nat.add_mod, hsum, ← Nat.add_mod]
        have hlhs : (c + 3 * p + 102 * p) % 105 = c % 105 := by
          have : c + 3 * p + 102 * p = c + p * 105 := by omega
          rw [this, Nat.add_mul_mod_self_right]
        have hrhs : p * (8 * t.val) + 102 * p = p * (8 * t.val + 102) := by
          rw [Nat.mul_add, Nat.mul_comm 102 p]
        rw [hlhs, hrhs] at hadd; exact hadd
      have hc : Nat.Coprime c 105 := by
        rw [← coprime_mod_left c 105, h105_eq, coprime_mod_left]
        exact Nat.Coprime.mul_left hcop_p c5
      have hcp : c % p = (2 ^ 3 * y) % p := by
        have : (c + 3 * p) % p = c % p := Nat.add_mul_mod_self_right c 3 p
        rw [← this, hplus, show 8 = 2 ^ 3 from rfl, Nat.mul_mod, Nat.mul_mod (2 ^ 3) y p, hr₀_mod]
      rcases partA_cand_in_coset hp hcop_p h2H hker hx hxy (c := c) (e := 3)
        (by omega) (by omega) hc hcp with ⟨h, hh, heq⟩
      exact ⟨h, hh, by rw [heq]; omega⟩

theorem partA_six_cand_absorb_168 {p : Nat} {g : Nat → Bool}
    (hp : p > 105) (hodd : p % 2 = 1) (hcop_p : Nat.Coprime p 105)
    (hg : ValidColoring (105 * p) g) (h2 : g 2 = true) (hker : HasMod105FullKernel p g)
    {a : Nat} (ha_le : a ≤ 168) (haC : InC (105 * p) g a) :
    InH (105 * p) g a := by
  have h2H : InH (105 * p) g 2 := inH_two_of_clean (by omega) (by omega) hg h2
  refine inH_of_coset_bound (by omega) hg haC ?_
  intro x hx
  rcases partA_six_cand_coset_rep_bound (by omega) hodd hcop_p h2H hker hx with ⟨h, hh, hle⟩
  refine ⟨h, hh, ?_⟩
  have hm : a * ((h * x) % (105 * p)) ≤ 168 * ((5 * p - 1) / 2) := Nat.mul_le_mul ha_le hle
  omega

-- ============================================================================
-- Section 3: Part C — W3-C-extremal & W3-C-equiv
-- ============================================================================

private theorem pow_two_mod_mersenne {d : Nat} (hd : d ≥ 2) (q : Nat) :
    2 ^ (d * q) % (2 ^ d - 1) = 1 := by
  have hge4 : 2 ^ d ≥ 4 := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  have hbase : 2 ^ d % (2 ^ d - 1) = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega), show 2 ^ d - (2 ^ d - 1) = 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
  rw [Nat.pow_mul, Nat.pow_mod, hbase, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]

private theorem sq_sub_nine (k : Nat) (hk : k ≥ 3) : (k - 3) * (k + 3) + 9 = k * k := by
  have h : k = (k - 3) + 3 := by omega
  generalize k - 3 = x at h ⊢
  subst h
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

private theorem extremal_coset_lower_bound {m y : Nat} (hm : m ≥ 3)
    (hy : InExtremalCoset (2 ^ (2 * m) - 1) y) (hpos : 1 ≤ y) :
    2 ^ (2 * m - 1) - 1 ≤ y := by
  let _ := hpos
  let u := 2 ^ (2 * m) - 1
  have h2m_ge : 2 ^ (2 * m) ≥ 64 := by
    have : 2 ^ 6 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rcases hy with ⟨k, hk⟩
  let r := k % (2 * m)
  let q := k / (2 * m)
  have hdiv : k = 2 * m * q + r := (Nat.div_add_mod k (2 * m)).symm
  have hpow_r : 2 ^ k % u = 2 ^ r % u := by
    have hmul : 2 ^ k % u = (2 ^ (2 * m * q) % u * (2 ^ r % u)) % u := by
      rw [hdiv, Nat.pow_add, Nat.mul_mod]
    rw [hmul, pow_two_mod_mersenne (d := 2 * m) (by omega) q, Nat.one_mul, Nat.mod_mod]
  have hr_lt : r < 2 * m := Nat.mod_lt k (by omega)
  have h2r_le : 2 ^ r ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2m_split : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    rw [Nat.mul_comm 2 (2 ^ (2 * m - 1)), ← Nat.pow_succ]; congr 1; omega
  have h2r_lt_u : 2 ^ r < u := by omega
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  rw [hpow_r, Nat.mod_eq_of_lt h2r_lt_u] at hk
  rw [Nat.mod_eq_of_lt (by omega : u - 2 ^ r < u)] at hk
  omega

private theorem pow_m_add_3_lt {m : Nat} (hm : m ≥ 3) :
    2 ^ m + 3 < 2 ^ (2 * m - 1) - 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have : k = 2 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
        have heq : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
        rw [heq, Nat.pow_add]; omega
      omega

private theorem coprime_pow_m_pm3 {m : Nat} (hm : m ≥ 3) :
    Nat.Coprime (2 ^ m - 3) (2 ^ (2 * m) - 1) ∧ Nat.Coprime (2 ^ m + 3) (2 ^ (2 * m) - 1) := by
  have h2m_ge : 2 ^ m ≥ 8 := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  let a := 2 ^ m - 3
  let b := 2 ^ m + 3
  let u := 2 ^ (2 * m) - 1
  have hab : a * b = u - 8 := by
    have hsq : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← Nat.pow_add]; congr 1; omega
    have h1 := sq_sub_nine (2 ^ m) (by omega)
    dsimp only [a, b, u]; omega
  have h2m_even : 2 ^ m % 2 = 0 := by
    have hsplit : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    rw [hsplit, Nat.mul_mod_right]
  have ha_odd : a % 2 = 1 := by dsimp only [a]; omega
  have hb_odd : b % 2 = 1 := by dsimp only [b]; omega
  have aux : ∀ x : Nat, x ∣ u - 8 → x % 2 = 1 → Nat.Coprime x u := by
    intro x hdx hxodd
    unfold Nat.Coprime
    apply Nat.dvd_antisymm
    · have d1 : Nat.gcd x u ∣ x := Nat.gcd_dvd_left x u
      have d2 : Nat.gcd x u ∣ u := Nat.gcd_dvd_right x u
      have d3 : Nat.gcd x u ∣ u - 8 := Nat.dvd_trans d1 hdx
      have hsq : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← Nat.pow_add]; congr 1; omega
      have hu_ge : u ≥ 63 := by
        have h64 : 2 ^ m * 2 ^ m ≥ 64 := Nat.mul_le_mul h2m_ge h2m_ge
        omega
      have d8 : Nat.gcd x u ∣ 8 := by
        have hsub : u - (u - 8) = 8 := by omega
        rw [← hsub]; exact Nat.dvd_sub d2 d3
      have hg_odd : Nat.gcd x u % 2 = 1 := by
        by_cases he : Nat.gcd x u % 2 = 0
        · have : 2 ∣ x := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) d1
          omega
        · omega
      have hmod8 : 8 % Nat.gcd x u = 0 := Nat.mod_eq_zero_of_dvd d8
      have hle8 : Nat.gcd x u ≤ 8 := Nat.le_of_dvd (by omega) d8
      have hcases : Nat.gcd x u = 1 ∨ Nat.gcd x u = 3 ∨ Nat.gcd x u = 5 ∨ Nat.gcd x u = 7 := by omega
      rcases hcases with h | h | h | h
      · rw [h]; exact Nat.dvd_refl 1
      · rw [h] at hmod8; omega
      · rw [h] at hmod8; omega
      · rw [h] at hmod8; omega
    · exact Nat.one_dvd _
  exact ⟨aux a ⟨b, hab.symm⟩ ha_odd, aux b ⟨a, by rw [Nat.mul_comm]; exact hab.symm⟩ hb_odd⟩

theorem partC_extremal_coset_kill {m : Nat} {g : Nat → Bool} (hm : m ≥ 3)
    (hg : ValidColoring (2 ^ (2 * m) - 1) g)
    (h2 : g 2 = true)
    (hneg1 : g ((2 ^ (2 * m) - 1) - 1) = false)
    (hclean_out : ∀ x : Nat, IsUnit (2 ^ (2 * m) - 1) x →
      ¬ InExtremalCoset (2 ^ (2 * m) - 1) x → g x = true) :
    False := by
  let u := 2 ^ (2 * m) - 1
  have h2m_ge : 2 ^ m ≥ 8 := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have h2m_sq : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← Nat.pow_add]; congr 1; omega
  have hu_ge : u ≥ 63 := by
    have h64 : 2 ^ m * 2 ^ m ≥ 64 := Nat.mul_le_mul h2m_ge h2m_ge
    omega
  have hu_odd : u % 2 = 1 := by
    have hsplit : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
      rw [Nat.mul_comm 2 (2 ^ (2 * m - 1)), ← Nat.pow_succ]; congr 1; omega
    have hev : 2 ^ (2 * m) % 2 = 0 := by rw [hsplit, Nat.mul_mod_right]
    dsimp only [u]; omega
  let a := 2 ^ m - 3
  let b := 2 ^ m + 3
  have hab : a * b = u - 8 := by
    have h1 := sq_sub_nine (2 ^ m) (by omega)
    dsimp only [a, b, u]; omega
  have hlt_ext : b < 2 ^ (2 * m - 1) - 1 := pow_m_add_3_lt hm
  have h2m_split : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    rw [Nat.mul_comm 2 (2 ^ (2 * m - 1)), ← Nat.pow_succ]; congr 1; omega
  have ⟨hca, hcb⟩ := coprime_pow_m_pm3 hm
  have ha_u : IsUnit u a := ⟨by omega, by omega, hca⟩
  have hb_u : IsUnit u b := ⟨by omega, by omega, hcb⟩
  have ha_not : ¬ InExtremalCoset u a := fun he => by
    have := extremal_coset_lower_bound hm he (by omega); omega
  have hb_not : ¬ InExtremalCoset u b := fun he => by
    have := extremal_coset_lower_bound hm he (by omega); omega
  have hga : g a = true := hclean_out a ha_u ha_not
  have hgb : g b = true := hclean_out b hb_u hb_not
  have hg_prod : g (u - 8) = true := by
    rw [← hab]
    exact hg.mul_clean a b (by omega) (by omega) (by omega) hga hgb
  have h2H : InH u g 2 := inH_two_of_clean (by omega) hu_odd hg h2
  have h8H : InH u g 8 := by
    have hp := inH_pow_mod (by omega : u ≥ 2) h2H 3
    rw [show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega : 8 < u)] at hp
    exact hp
  have hneg1_u : IsUnit u (u - 1) := by
    refine ⟨by omega, by omega, ?_⟩
    unfold Nat.Coprime
    apply Nat.dvd_antisymm
    · have d1 := Nat.gcd_dvd_left (u - 1) u
      have d2 := Nat.gcd_dvd_right (u - 1) u
      have hsub : Nat.gcd (u - 1) u ∣ u - (u - 1) := Nat.dvd_sub d2 d1
      have h1 : u - (u - 1) = 1 := by omega
      rw [h1] at hsub
      exact hsub
    · exact Nat.one_dvd _
  have hmul8 : (8 * (u - 1)) % u = u - 8 := by
    have : 8 * (u - 1) = (u - 8) + 7 * u := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hg_false : g (u - 8) = false := by
    rw [← hmul8, h8H.2 (u - 1) hneg1_u, hneg1]
  rw [hg_prod] at hg_false
  cases hg_false

theorem partC_extremal_coset_kill_direct {m : Nat} {g : Nat → Bool} (hm : m ≥ 3)
    (hg : ValidColoring (2 ^ (2 * m) - 1) g)
    (hiff : ∀ x : Nat, IsUnit (2 ^ (2 * m) - 1) x →
      (g x = false ↔ InExtremalCoset (2 ^ (2 * m) - 1) x)) :
    False := by
  let u := 2 ^ (2 * m) - 1
  have h2m_ge : 2 ^ (2 * m) ≥ 64 := by
    have : 2 ^ 6 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hu_odd : u % 2 = 1 := by
    have hsplit : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
      rw [Nat.mul_comm 2 (2 ^ (2 * m - 1)), ← Nat.pow_succ]; congr 1; omega
    have hev : 2 ^ (2 * m) % 2 = 0 := by rw [hsplit, Nat.mul_mod_right]
    dsimp only [u]; omega
  have h2_u : IsUnit u 2 := ⟨by omega, by omega, coprime_two_of_odd hu_odd⟩
  have h2_not : ¬ InExtremalCoset u 2 := fun he => by
    have hlo := extremal_coset_lower_bound hm he (by omega)
    have hlt := pow_m_add_3_lt hm
    have h8 : 2 ^ m ≥ 8 := by
      have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    omega
  have h2 : g 2 = true := by
    rcases Bool.eq_false_or_eq_true (g 2) with h | h
    · exact h
    · exact absurd ((hiff 2 h2_u).mp h) h2_not
  have hneg1_u : IsUnit u (u - 1) := by
    refine ⟨by omega, by omega, ?_⟩
    unfold Nat.Coprime
    apply Nat.dvd_antisymm
    · have d1 := Nat.gcd_dvd_left (u - 1) u
      have d2 := Nat.gcd_dvd_right (u - 1) u
      have hsub : Nat.gcd (u - 1) u ∣ u - (u - 1) := Nat.dvd_sub d2 d1
      have h1 : u - (u - 1) = 1 := by omega
      rw [h1] at hsub
      exact hsub
    · exact Nat.one_dvd _
  have hneg1 : g (u - 1) = false :=
    (hiff (u - 1) hneg1_u).mpr ⟨0, by rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < u), Nat.mod_eq_of_lt (by omega : u - 1 < u)]⟩
  exact partC_extremal_coset_kill hm hg h2 hneg1 fun x hx hnot => by
    rcases Bool.eq_false_or_eq_true (g x) with h | h
    · exact h
    · exact absurd ((hiff x hx).mp h) hnot

private theorem oddPartAux_zero : ∀ k : Nat, oddPartAux k 0 = 0
  | 0 => rfl
  | k + 1 => by simp [oddPartAux, oddPartAux_zero k]

private theorem oddPartAux_eq_of_ge : ∀ (k₁ k₂ n : Nat), n ≤ k₁ → n ≤ k₂ →
    oddPartAux k₁ n = oddPartAux k₂ n
  | 0, k₂, n, h1, _ => by
    have : n = 0 := by omega
    subst this
    exact (oddPartAux_zero k₂).symm
  | k₁ + 1, 0, n, _, h2 => by
    have : n = 0 := by omega
    subst this
    exact oddPartAux_zero (k₁ + 1)
  | k₁ + 1, k₂ + 1, n, h1, h2 => by
    simp only [oddPartAux]
    by_cases he : n % 2 = 0
    · rw [ite_eq_left he, ite_eq_left he]
      exact oddPartAux_eq_of_ge k₁ k₂ (n / 2) (by omega) (by omega)
    · rw [ite_eq_right he, ite_eq_right he]

theorem oddPart_two_mul (n : Nat) : oddPart (2 * n) = oddPart n := by
  unfold oddPart
  by_cases hz : n = 0
  · subst hz; decide
  · have hstep : oddPartAux (2 * n) (2 * n) = oddPartAux ((2 * n - 1) + 1) (2 * n) := by
      congr 1; omega
    rw [hstep]
    simp only [oddPartAux]
    rw [ite_eq_left (by omega : (2 * n) % 2 = 0), show (2 * n) / 2 = n by omega]
    exact oddPartAux_eq_of_ge (2 * n - 1) n n (by omega) (Nat.le_refl n)

theorem oddPart_two_pow_mul (k n : Nat) : oddPart (2 ^ k * n) = oddPart n := by
  induction k with
  | zero => rw [Nat.pow_zero, Nat.one_mul]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, oddPart_two_mul, ih]

private theorem exists_double_over_u {u : Nat} {K : Nat → Prop} (_hu : u ≥ 3) (hodd : u % 2 = 1)
    (hinv : ∀ x : Nat, K x → K ((2 * x) % u))
    (hbd : ∀ x : Nat, K x → 1 ≤ x ∧ x < u) :
    ∀ x : Nat, K x → ∃ k y : Nat, K y ∧ k ≥ 1 ∧ y + u = 2 ^ k * x := by
  have aux : ∀ d x : Nat, u - x = d → K x → ∃ k y : Nat, K y ∧ k ≥ 1 ∧ y + u = 2 ^ k * x := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro x hd hx
      have ⟨h1, hlt⟩ := hbd x hx
      by_cases hbig : 2 * x > u
      · refine ⟨1, 2 * x - u, ?_, by omega, by rw [Nat.pow_one]; omega⟩
        have hmod : (2 * x) % u = 2 * x - u := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [← hmod]; exact hinv x hx
      · have h2lt : 2 * x < u := by omega
        have h2K : K (2 * x) := by
          have hmod : (2 * x) % u = 2 * x := Nat.mod_eq_of_lt h2lt
          rw [← hmod]; exact hinv x hx
        rcases ih (u - 2 * x) (by omega) (2 * x) rfl h2K with ⟨k, y, hyK, _, heq⟩
        refine ⟨k + 1, y, hyK, by omega, ?_⟩
        rw [heq, Nat.pow_succ, Nat.mul_assoc]
  intro x hx
  exact aux (u - x) x rfl hx

theorem partC_j0_redundancy {u : Nat} {K : Nat → Prop}
    (hu : u ≥ 3) (hodd : u % 2 = 1)
    (hbd : ∀ x : Nat, K x → 1 ≤ x ∧ x < u)
    (hinv : ∀ x : Nat, K x → K ((2 * x) % u)) :
    ∀ m : Nat, InOddSet0123 u K m ↔ InOddSet123 u K m := by
  intro m
  constructor
  · rintro ⟨x, j, hxK, hj3, hm⟩
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.zero_mul, Nat.add_zero] at hm
      rcases exists_double_over_u hu hodd hinv hbd x hxK with ⟨k, y, hyK, _, heq⟩
      refine ⟨y, 1, hyK, by omega, by omega, ?_⟩
      rw [Nat.one_mul, heq, oddPart_two_pow_mul, hm]
    · exact ⟨x, j, hxK, by omega, hj3, hm⟩
  · rintro ⟨x, j, hxK, _, hj3, hm⟩
    exact ⟨x, j, hxK, hj3, hm⟩

-- ============================================================================
-- Section 4: Unified HubGraph Cascade & Zero-Entropy Reflection Engine
-- ============================================================================

def getBit (w j : Nat) : Bool :=
  Nat.beq ((w / 2 ^ j) % 2) 1

def revBits : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, w, acc => revBits k (w / 2) (acc * 2 + w % 2)

def isWordBound : Nat → Nat → Bool
  | 0, w => Nat.beq w 0
  | k + 1, w => isWordBound k (w / 2)

def stepFwd (q qm1 qm4 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | k + 1, w, r =>
    let r' := (2 * r + (if Nat.beq (w % 2) 1 then qm1 else 0)) % q
    if Nat.ble 1 r' && Nat.ble r' qm4 then stepFwd q qm1 qm4 k (w / 2) r' else 0

def stepBwd (q half qm4 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | k + 1, w, r =>
    let r' := ((r + w % 2) * half) % q
    if Nat.ble 1 r' && Nat.ble r' qm4 then stepBwd q half qm4 k (w / 2) r' else 0

-- Binary divide-and-conquer range quantifier (kernel recursion depth = log2 N ≤ 10)
def allRangePow2 : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, hi, f => if Nat.blt lo hi then f lo else true
  | k + 1, lo, hi, f =>
    if Nat.ble hi lo then true
    else allRangePow2 k lo hi f && allRangePow2 k (lo + 2 ^ k) hi f

structure HubGraph where
  numHubs  : Nat
  outEdges : Nat → List (Nat × Nat × Nat)
  inEdges  : Nat → List (Nat × Nat × Nat)

def G0 : HubGraph :=
  ⟨1, fun _ => [(0, 1, 0), (0, 1, 1)], fun _ => [(0, 1, 0), (0, 1, 1)]⟩

def listMemEdge (e : Nat × Nat × Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | (v, L, w) :: es =>
    (Nat.beq e.1 v && Nat.beq e.2.1 L && Nat.beq e.2.2 w) || listMemEdge e es

def checkOutEdgesIn (G : HubGraph) (u : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (v, L, fw) :: es =>
    Nat.ble (v + 1) G.numHubs && Nat.ble 1 L && isWordBound L fw &&
    listMemEdge (u, L, revBits L fw 0) (G.inEdges v) &&
    checkOutEdgesIn G u es

def checkInEdgesOut (G : HubGraph) (v : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (u, L, rw) :: es =>
    Nat.ble (u + 1) G.numHubs && Nat.ble 1 L && isWordBound L rw &&
    listMemEdge (v, L, revBits L rw 0) (G.outEdges u) &&
    checkInEdgesOut G v es

def checkInOutConsistent (G : HubGraph) : Bool :=
  allRangePow2 10 0 G.numHubs fun u =>
    checkOutEdgesIn G u (G.outEdges u) && checkInEdgesOut G u (G.inEdges u)

def getCode (row r : Nat) : Nat :=
  (row / 128 ^ (r - 1)) % 128

def getMap (mrow r : Nat) : Nat :=
  (mrow / 1024 ^ (r - 1)) % 1024

def checkOutList (q qm1 qm4 : Nat) (row : Nat → Nat) (rk r : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (v, L, fw) :: es =>
    let r' := stepFwd q qm1 qm4 L fw r
    let ok := if Nat.beq r' 0 then true
              else let c' := getCode (row v) r'
                   Nat.ble 1 (c' / 2) && Nat.ble (c' / 2 + 1) rk
    ok && checkOutList q qm1 qm4 row rk r es

def checkInList (q half qm4 : Nat) (row : Nat → Nat) (rk r : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (u0, L, rw) :: es =>
    let r' := stepBwd q half qm4 L rw r
    let ok := if Nat.beq r' 0 then true
              else let c' := getCode (row u0) r'
                   Nat.ble 1 (c' / 2) && Nat.ble (c' / 2 + 1) rk
    ok && checkInList q half qm4 row rk r es

def checkHubPeelRowGo (q qm1 qm4 half : Nat) (row : Nat → Nat)
    (oEs iEs : List (Nat × Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, r, cur =>
    let c := cur % 128
    let rk := c / 2
    let ok :=
      if Nat.beq rk 0 then true
      else if Nat.beq (c % 2) 0 then checkOutList q qm1 qm4 row rk r oEs
      else checkInList q half qm4 row rk r iEs
    ok && checkHubPeelRowGo q qm1 qm4 half row oEs iEs k (r + 1) (cur / 128)

def checkHubPeelRow (G : HubGraph) (q qm1 qm4 half : Nat) (row : Nat → Nat) (u : Nat) : Bool :=
  checkHubPeelRowGo q qm1 qm4 half row (G.outEdges u) (G.inEdges u) qm4 1 (row u)

def checkAllHubsPeel (G : HubGraph) (q qm1 qm4 half : Nat) (row : Nat → Nat) : Bool :=
  allRangePow2 10 0 G.numHubs fun u => checkHubPeelRow G q qm1 qm4 half row u

def checkLiftOut (G' : HubGraph) (q qm1 qm4 : Nat) (row mapRow : Nat → Nat) (uid r : Nat) :
    List (Nat × Nat × Nat) → Bool
  | [] => true
  | (v, L, fw) :: es =>
    let r' := stepFwd q qm1 qm4 L fw r
    let ok :=
      if Nat.beq r' 0 then true
      else if Nat.beq (getCode (row v) r' / 2) 0 then
        let m' := getMap (mapRow v) r'
        Nat.ble 1 m' && Nat.ble m' G'.numHubs && listMemEdge (m' - 1, L, fw) (G'.outEdges uid)
      else true
    ok && checkLiftOut G' q qm1 qm4 row mapRow uid r es

def checkLiftRowGo (G' : HubGraph) (q qm1 qm4 : Nat) (row mapRow : Nat → Nat)
    (oEs : List (Nat × Nat × Nat)) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k + 1, r, rcur, mcur =>
    let rk := (rcur % 128) / 2
    let m := mcur % 1024
    let ok :=
      if Nat.beq rk 0 then
        Nat.ble 1 m && Nat.ble m G'.numHubs &&
        checkLiftOut G' q qm1 qm4 row mapRow (m - 1) r oEs
      else Nat.beq m 0
    ok && checkLiftRowGo G' q qm1 qm4 row mapRow oEs k (r + 1) (rcur / 128) (mcur / 1024)

def checkLiftRow (G G' : HubGraph) (q qm1 qm4 : Nat) (row mapRow : Nat → Nat) (u : Nat) : Bool :=
  checkLiftRowGo G' q qm1 qm4 row mapRow (G.outEdges u) qm4 1 (row u) (mapRow u)

def checkLiftDirect (G G' : HubGraph) (q qm1 qm4 : Nat) (row mapRow : Nat → Nat) : Bool :=
  allRangePow2 10 0 G.numHubs fun u => checkLiftRow G G' q qm1 qm4 row mapRow u

def followChain (G G' : HubGraph) (isHub : Nat → Bool) (hubId fdist : Nat → Nat)
    (uid : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, cur, totL, totFw =>
    isHub cur && listMemEdge (hubId cur, totL, totFw) (G'.outEdges uid)
  | fuel + 1, cur, totL, totFw =>
    if isHub cur then listMemEdge (hubId cur, totL, totFw) (G'.outEdges uid)
    else
      match G.outEdges cur with
      | [(nxt, Ln, fwn)] =>
        Nat.ble (nxt + 1) G.numHubs && Nat.ble 1 Ln && isWordBound Ln fwn &&
        (isHub nxt || Nat.ble (fdist nxt + 1) (fdist cur)) &&
        followChain G G' isHub hubId fdist uid fuel nxt (totL + Ln) (totFw + fwn * 2 ^ totL)
      | _ => false

def checkHubChains (G G' : HubGraph) (isHub : Nat → Bool) (hubId fdist : Nat → Nat)
    (uid : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (v, L, fw) :: es =>
    Nat.ble (v + 1) G.numHubs && Nat.ble 1 L && isWordBound L fw &&
    followChain G G' isHub hubId fdist uid (fdist v + 1) v L fw &&
    checkHubChains G G' isHub hubId fdist uid es

def checkContractNode (G G' : HubGraph) (isHub : Nat → Bool) (hubId fdist bdist : Nat → Nat)
    (u : Nat) : Bool :=
  if isHub u then
    Nat.ble (hubId u + 1) G'.numHubs &&
    checkHubChains G G' isHub hubId fdist (hubId u) (G.outEdges u)
  else
    (match G.outEdges u with
     | [(v, L, fw)] =>
       Nat.ble (v + 1) G.numHubs && Nat.ble 1 L && isWordBound L fw &&
       (isHub v || Nat.ble (fdist v + 1) (fdist u))
     | _ => false) &&
    (match G.inEdges u with
     | [(u0, L0, rw0)] =>
       Nat.ble (u0 + 1) G.numHubs && Nat.ble 1 L0 && isWordBound L0 rw0 &&
       (isHub u0 || Nat.ble (bdist u0 + 1) (bdist u))
     | _ => false)

def checkContract (G G' : HubGraph) (isHub : Nat → Bool) (hubId fdist bdist : Nat → Nat) : Bool :=
  allRangePow2 10 0 G.numHubs fun u => checkContractNode G G' isHub hubId fdist bdist u

def listMemNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || listMemNat x ys

def checkWordMatch (fw W ph L0 : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, j =>
    Nat.beq (if getBit fw j then 1 else 0) (if getBit W ((ph + j) % L0) then 1 else 0) &&
    checkWordMatch fw W ph L0 k (j + 1)

def checkFinalNode (G : HubGraph) (bitPer bitWord bitPhase denom : Nat → Nat)
    (allowed : List Nat) (u : Nat) : Bool :=
  match G.outEdges u with
  | [(v, L, fw)] =>
    let L0 := bitPer u
    let W := bitWord u
    let ph := bitPhase u
    let den := denom u
    Nat.ble (v + 1) G.numHubs && Nat.ble 1 L && isWordBound L fw &&
    Nat.ble 1 L0 && Nat.ble (ph + 1) L0 && listMemNat den allowed &&
    Nat.beq (bitPer v) L0 && Nat.beq (bitWord v) W && Nat.beq (denom v) den &&
    Nat.beq (bitPhase v) ((ph + L) % L0) &&
    checkWordMatch fw W ph L0 L 0 &&
    Nat.beq (den * Nat.gcd (revBits L0 W 0) (2 ^ L0 - 1)) (2 ^ L0 - 1)
  | _ => false

def checkFinalCycles (G : HubGraph) (bitPer bitWord bitPhase denom : Nat → Nat)
    (allowed : List Nat) : Bool :=
  allRangePow2 10 0 G.numHubs fun u => checkFinalNode G bitPer bitWord bitPhase denom allowed u

def expandedCoreSizeAux (G : HubGraph) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let len := match G.outEdges k with
               | [(_, L, _)] => L
               | _ => 0
    len + expandedCoreSizeAux G k

def expandedCoreSize (G : HubGraph) : Nat :=
  expandedCoreSizeAux G G.numHubs

-- Soundness proofs for boolean helpers

private theorem nat_beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  Iff.of_eq Nat.beq_eq

private theorem nat_ble_true_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b :=
  Iff.of_eq Nat.ble_eq

private theorem nat_blt_true_iff (a b : Nat) : Nat.blt a b = true ↔ a < b :=
  Iff.of_eq Nat.blt_eq

private theorem allRangePow2_sound :
    ∀ (d lo hi : Nat) (f : Nat → Bool),
      allRangePow2 d lo hi f = true →
      ∀ u : Nat, lo ≤ u → u < hi → u < lo + 2 ^ d → f u = true
  | 0, lo, hi, f, h, u, h1, h2, h3 => by
    have hu : u = lo := by omega
    subst hu
    simp only [allRangePow2] at h
    rw [ite_eq_left ((nat_blt_true_iff u hi).mpr h2)] at h
    exact h
  | k + 1, lo, hi, f, h, u, h1, h2, h3 => by
    simp only [allRangePow2] at h
    have hnot : ¬ Nat.ble hi lo = true := fun e => by
      have := (nat_ble_true_iff hi lo).mp e; omega
    rw [ite_eq_right hnot, Bool.and_eq_true] at h
    by_cases hleft : u < lo + 2 ^ k
    · exact allRangePow2_sound k lo hi f h.1 u h1 h2 hleft
    · have hbound : u < (lo + 2 ^ k) + 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
        omega
      exact allRangePow2_sound k (lo + 2 ^ k) hi f h.2 u (by omega) h2 hbound

private theorem listMemNat_true_iff (x : Nat) : ∀ xs : List Nat, listMemNat x xs = true ↔ x ∈ xs
  | [] => by simp [listMemNat]
  | y :: ys => by
    simp only [listMemNat, Bool.or_eq_true, nat_beq_true_iff, List.mem_cons]
    rw [listMemNat_true_iff x ys]

private theorem listMemEdge_true_iff (e : Nat × Nat × Nat) :
    ∀ es : List (Nat × Nat × Nat), listMemEdge e es = true ↔ e ∈ es
  | [] => by simp [listMemEdge]
  | (v, L, w) :: es => by
    simp only [listMemEdge, Bool.or_eq_true, Bool.and_eq_true, nat_beq_true_iff, List.mem_cons]
    rw [listMemEdge_true_iff e es]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | h)
      · left; cases e with | mk e1 e2 => cases e2; dsimp at h1 h2 h3; subst h1 h2 h3; rfl
      · right; exact h
    · rintro (h | h)
      · left; subst h; exact ⟨⟨rfl, rfl⟩, rfl⟩
      · right; exact h

private theorem revBits_acc : ∀ (k w acc : Nat), revBits k w acc = revBits k w 0 + acc * 2 ^ k
  | 0, _, acc => by simp [revBits]
  | k + 1, w, acc => by
    simp only [revBits]
    rw [revBits_acc k (w / 2) (acc * 2 + w % 2), revBits_acc k (w / 2) (0 * 2 + w % 2)]
    rw [Nat.pow_succ, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
    omega

private theorem isWordBound_iff : ∀ (L w : Nat), isWordBound L w = true ↔ w < 2 ^ L
  | 0, w => by simp [isWordBound]
  | k + 1, w => by
    simp only [isWordBound, isWordBound_iff k (w / 2), Nat.pow_succ]
    omega

private theorem getBit_add_shift {L1 w1 w2 j : Nat} (hw1 : w1 < 2 ^ L1) :
    getBit (w1 + w2 * 2 ^ L1) j = if j < L1 then getBit w1 j else getBit w2 (j - L1) := by
  unfold getBit
  by_cases hj : j < L1
  · rw [ite_eq_left hj]
    have hsplit : 2 ^ L1 = 2 ^ j * 2 ^ (L1 - j) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (w1 + w2 * 2 ^ L1) / 2 ^ j = w1 / 2 ^ j + w2 * 2 ^ (L1 - j) := by
      have hterm : w2 * 2 ^ L1 = (w2 * 2 ^ (L1 - j)) * 2 ^ j := by
        rw [hsplit, Nat.mul_assoc, Nat.mul_comm (2 ^ j) (2 ^ (L1 - j)), ← Nat.mul_assoc]
      rw [hterm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
    have hmod2 : 2 ^ (L1 - j) % 2 = 0 := by
      have : 2 ^ (L1 - j) = 2 * 2 ^ (L1 - j - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      rw [this, Nat.mul_mod_right]
    rw [hdiv, Nat.add_mod, Nat.mul_mod, hmod2, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  · rw [ite_eq_right hj]
    have hsplit : 2 ^ j = 2 ^ L1 * 2 ^ (j - L1) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (w1 + w2 * 2 ^ L1) / 2 ^ j = w2 / 2 ^ (j - L1) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos L1),
          Nat.div_eq_of_lt hw1, Nat.zero_add]
    rw [hdiv]

private theorem getBit_div_two (w j : Nat) : getBit (w / 2) j = getBit w (j + 1) := by
  unfold getBit
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]

private theorem checkHubPeelRowGo_spec (q qm1 qm4 half : Nat) (row : Nat → Nat) (u : Nat)
    (oEs iEs : List (Nat × Nat × Nat)) :
    ∀ (k r0 cur : Nat),
      cur = row u / 128 ^ (r0 - 1) →
      1 ≤ r0 →
      checkHubPeelRowGo q qm1 qm4 half row oEs iEs k r0 cur = true →
      ∀ r : Nat, r0 ≤ r → r < r0 + k →
        let c := getCode (row u) r
        let rk := c / 2
        rk = 0 ∨
        (c % 2 = 0 ∧ checkOutList q qm1 qm4 row rk r oEs = true) ∨
        (c % 2 = 1 ∧ checkInList q half qm4 row rk r iEs = true)
  | 0, _, _, _, _, _, r, hr1, hr2 => by omega
  | k + 1, r0, cur, hcur, hr0, hok, r, hr1, hr2 => by
    simp only [checkHubPeelRowGo, Bool.and_eq_true] at hok
    by_cases heq : r = r0
    · subst heq
      have hc : cur % 128 = getCode (row u) r := by rw [hcur]; rfl
      rw [hc] at hok
      have h1 := hok.1
      by_cases hz : Nat.beq (getCode (row u) r / 2) 0 = true
      · left; exact (nat_beq_true_iff _ _).mp hz
      · right
        rw [ite_eq_right hz] at h1
        by_cases hdir : Nat.beq (getCode (row u) r % 2) 0 = true
        · left; rw [ite_eq_left hdir] at h1; exact ⟨(nat_beq_true_iff _ _).mp hdir, h1⟩
        · right; rw [ite_eq_right hdir] at h1
          have hne : getCode (row u) r % 2 ≠ 0 := fun e => hdir ((nat_beq_true_iff _ _).mpr e)
          exact ⟨by omega, h1⟩
    · have hcur' : cur / 128 = row u / 128 ^ r0 := by
        rw [hcur, Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 1; congr 1; omega
      exact checkHubPeelRowGo_spec q qm1 qm4 half row u oEs iEs k (r0 + 1) (cur / 128)
        (by rw [show r0 + 1 - 1 = r0 by omega]; exact hcur') (by omega) hok.2 r (by omega) (by omega)

private theorem checkLiftRowGo_spec (G' : HubGraph) (q qm1 qm4 : Nat)
    (row mapRow : Nat → Nat) (u : Nat) (oEs : List (Nat × Nat × Nat)) :
    ∀ (k r0 rcur mcur : Nat),
      rcur = row u / 128 ^ (r0 - 1) →
      mcur = mapRow u / 1024 ^ (r0 - 1) →
      1 ≤ r0 →
      checkLiftRowGo G' q qm1 qm4 row mapRow oEs k r0 rcur mcur = true →
      ∀ r : Nat, r0 ≤ r → r < r0 + k →
        getCode (row u) r / 2 = 0 →
        let m := getMap (mapRow u) r
        1 ≤ m ∧ m ≤ G'.numHubs ∧ checkLiftOut G' q qm1 qm4 row mapRow (m - 1) r oEs = true
  | 0, _, _, _, _, _, _, _, r, hr1, hr2, _ => by omega
  | k + 1, r0, rcur, mcur, hrcur, hmcur, hr0, hok, r, hr1, hr2, hdead => by
    simp only [checkLiftRowGo, Bool.and_eq_true] at hok
    by_cases heq : r = r0
    · subst heq
      have hrc : rcur % 128 = getCode (row u) r := by rw [hrcur]; rfl
      have hmc : mcur % 1024 = getMap (mapRow u) r := by rw [hmcur]; rfl
      rw [hrc, hmc] at hok
      have h1 := hok.1
      rw [ite_eq_left ((nat_beq_true_iff _ _).mpr hdead)] at h1
      simp only [Bool.and_eq_true, nat_ble_true_iff] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
    · have hrcur' : rcur / 128 = row u / 128 ^ r0 := by
        rw [hrcur, Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 1; congr 1; omega
      have hmcur' : mcur / 1024 = mapRow u / 1024 ^ r0 := by
        rw [hmcur, Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 1; congr 1; omega
      exact checkLiftRowGo_spec G' q qm1 qm4 row mapRow u oEs k (r0 + 1) (rcur / 128) (mcur / 1024)
        (by rw [show r0 + 1 - 1 = r0 by omega]; exact hrcur')
        (by rw [show r0 + 1 - 1 = r0 by omega]; exact hmcur')
        (by omega) hok.2 r (by omega) (by omega) hdead

private theorem checkOutEdgesIn_mem (G : HubGraph) (u : Nat) :
    ∀ es : List (Nat × Nat × Nat), checkOutEdgesIn G u es = true →
    ∀ v L fw, (v, L, fw) ∈ es →
      v < G.numHubs ∧ 1 ≤ L ∧ fw < 2 ^ L ∧ (u, L, revBits L fw 0) ∈ G.inEdges v
  | [], _, _, _, _, hm => by cases hm
  | (v', L', fw') :: es, h, v, L, fw, hm => by
    simp only [checkOutEdgesIn, Bool.and_eq_true, nat_ble_true_iff, isWordBound_iff, listMemEdge_true_iff] at h
    simp only [List.mem_cons] at hm
    rcases hm with heq | hm'
    · cases heq; exact ⟨by omega, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · exact checkOutEdgesIn_mem G u es h.2 v L fw hm'

private theorem checkOutList_mem (q qm1 qm4 : Nat) (row : Nat → Nat) (rk r : Nat) :
    ∀ es : List (Nat × Nat × Nat), checkOutList q qm1 qm4 row rk r es = true →
    ∀ v L fw, (v, L, fw) ∈ es →
      let r' := stepFwd q qm1 qm4 L fw r
      r' = 0 ∨ (1 ≤ getCode (row v) r' / 2 ∧ getCode (row v) r' / 2 < rk)
  | [], _, _, _, _, hm => by cases hm
  | (v', L', fw') :: es, h, v, L, fw, hm => by
    simp only [checkOutList, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hm
    rcases hm with heq | hm'
    · cases heq
      have h1 := h.1
      by_cases hz : Nat.beq (stepFwd q qm1 qm4 L' fw' r) 0 = true
      · left; exact (nat_beq_true_iff _ _).mp hz
      · right; rw [ite_eq_right hz] at h1
        simp only [Bool.and_eq_true, nat_ble_true_iff] at h1
        exact ⟨h1.1, by omega⟩
    · exact checkOutList_mem q qm1 qm4 row rk r es h.2 v L fw hm'

private theorem checkInList_mem (q half qm4 : Nat) (row : Nat → Nat) (rk r : Nat) :
    ∀ es : List (Nat × Nat × Nat), checkInList q half qm4 row rk r es = true →
    ∀ u0 L rw, (u0, L, rw) ∈ es →
      let r' := stepBwd q half qm4 L rw r
      r' = 0 ∨ (1 ≤ getCode (row u0) r' / 2 ∧ getCode (row u0) r' / 2 < rk)
  | [], _, _, _, _, hm => by cases hm
  | (u0', L', rw') :: es, h, u0, L, rw, hm => by
    simp only [checkInList, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hm
    rcases hm with heq | hm'
    · cases heq
      have h1 := h.1
      by_cases hz : Nat.beq (stepBwd q half qm4 L' rw' r) 0 = true
      · left; exact (nat_beq_true_iff _ _).mp hz
      · right; rw [ite_eq_right hz] at h1
        simp only [Bool.and_eq_true, nat_ble_true_iff] at h1
        exact ⟨h1.1, by omega⟩
    · exact checkInList_mem q half qm4 row rk r es h.2 u0 L rw hm'

private theorem checkLiftOut_mem (G' : HubGraph) (q qm1 qm4 : Nat)
    (row mapRow : Nat → Nat) (uid r : Nat) :
    ∀ es : List (Nat × Nat × Nat), checkLiftOut G' q qm1 qm4 row mapRow uid r es = true →
    ∀ v L fw, (v, L, fw) ∈ es →
      stepFwd q qm1 qm4 L fw r ≠ 0 →
      getCode (row v) (stepFwd q qm1 qm4 L fw r) / 2 = 0 →
      1 ≤ getMap (mapRow v) (stepFwd q qm1 qm4 L fw r) ∧
      getMap (mapRow v) (stepFwd q qm1 qm4 L fw r) ≤ G'.numHubs ∧
      (getMap (mapRow v) (stepFwd q qm1 qm4 L fw r) - 1, L, fw) ∈ G'.outEdges uid
  | [], _, _, _, _, hm => by cases hm
  | (v', L', fw') :: es, h, v, L, fw, hm => by
    simp only [checkLiftOut, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hm
    rcases hm with heq | hm'
    · cases heq
      intro hne halive
      have h1 := h.1
      have hne' : ¬ Nat.beq (stepFwd q qm1 qm4 L' fw' r) 0 = true :=
        fun e => hne ((nat_beq_true_iff _ _).mp e)
      rw [ite_eq_right hne', ite_eq_left ((nat_beq_true_iff _ _).mpr halive)] at h1
      simp only [Bool.and_eq_true, nat_ble_true_iff, listMemEdge_true_iff] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
    · exact checkLiftOut_mem G' q qm1 qm4 row mapRow uid r es h.2 v L fw hm'

-- MatchesWord and HubOrbit

def MatchesWord (zbit : Int → Bool) (t : Int) (L w : Nat) : Prop :=
  ∀ j : Nat, j < L → zbit (t + j) = getBit w j

private theorem matchesWord_concat {zbit : Int → Bool} {t : Int} {L1 w1 L2 w2 : Nat}
    (hw1 : w1 < 2 ^ L1) (h1 : MatchesWord zbit t L1 w1)
    (h2 : MatchesWord zbit (t + L1) L2 w2) :
    MatchesWord zbit t (L1 + L2) (w1 + w2 * 2 ^ L1) := by
  intro j hj
  rw [getBit_add_shift hw1]
  by_cases hlt : j < L1
  · rw [ite_eq_left hlt]; exact h1 j hlt
  · rw [ite_eq_right hlt]
    have hidx : t + (j : Int) = (t + (L1 : Int)) + ((j - L1 : Nat) : Int) := by omega
    rw [hidx]; exact h2 (j - L1) (by omega)

structure HubOrbit (G : HubGraph) (zbit : Int → Bool) : Prop where
  exists_orbit :
    ∃ (τ : Int → Int) (h wLen wVal : Int → Nat),
      (∀ k : Int, h k < G.numHubs) ∧
      (∀ k : Int, 1 ≤ wLen k) ∧
      (∀ k : Int, τ (k + 1) = τ k + wLen k) ∧
      (∀ k : Int, (h (k + 1), wLen k, wVal k) ∈ G.outEdges (h k)) ∧
      (∀ k : Int, MatchesWord zbit (τ k) (wLen k) (wVal k))

theorem hubOrbit_base (zbit : Int → Bool) : HubOrbit G0 zbit := by
  refine ⟨⟨fun k => k, fun _ => 0, fun _ => 1, fun k => if zbit k then 1 else 0,
           fun _ => by dsimp [G0]; omega,
           fun _ => Nat.le_refl 1,
           fun _ => rfl,
           fun k => by
             dsimp [G0]
             by_cases hb : zbit k = true
             · rw [ite_eq_left hb]; simp
             · rw [ite_eq_right hb]; simp,
           fun k j hj => by
             dsimp at hj
             have : j = 0 := by omega
             subst this
             simp only [getBit, Nat.pow_zero, Nat.div_one, Int.natCast_zero, Int.add_zero]
             by_cases hb : zbit k = true
             · rw [hb]; decide
             · have hf : zbit k = false := by cases h : zbit k <;> simp_all
               rw [hf]; decide⟩⟩

-- revBits LSB/rest split helper
private theorem revBits_split : ∀ (j x : Nat),
    revBits (j + 1) x 0 % 2 = (x / 2 ^ j) % 2 ∧
    revBits (j + 1) x 0 / 2 = revBits j x 0
  | 0, x => by simp [revBits]
  | j + 1, x => by
    have ih := revBits_split j (x / 2)
    have hpow : x / 2 / 2 ^ j = x / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ j), ← Nat.pow_succ]
    have hmod2 : 2 ^ (j + 1) % 2 = 0 := by
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this, Nat.mul_mod_right]
    have hacc1 : revBits (j + 2) x 0 = revBits (j + 1) (x / 2) 0 + (x % 2) * 2 ^ (j + 1) := by
      change revBits (j + 1) (x / 2) (0 * 2 + x % 2) = _
      rw [revBits_acc (j + 1) (x / 2) (0 * 2 + x % 2)]; simp
    have hacc0 : revBits (j + 1) x 0 = revBits j (x / 2) 0 + (x % 2) * 2 ^ j := by
      change revBits j (x / 2) (0 * 2 + x % 2) = _
      rw [revBits_acc j (x / 2) (0 * 2 + x % 2)]; simp
    constructor
    · rw [hacc1, Nat.add_mod, Nat.mul_mod, hmod2, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
          Nat.mod_mod, ih.1, hpow]
    · have hterm : x % 2 * 2 ^ (j + 1) = (x % 2 * 2 ^ j) * 2 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hacc1, hacc0, hterm, Nat.add_mul_div_right _ _ (by omega : 0 < 2), ih.2]

private theorem revBits_succ_eq : ∀ (j w : Nat),
    revBits (j + 1) w 0 = 2 * revBits j w 0 + (if getBit w j then 1 else 0)
  | 0, w => by
    simp only [revBits, getBit, Nat.pow_zero, Nat.div_one]
    by_cases h : w % 2 = 1
    · rw [ite_eq_left ((nat_beq_true_iff _ _).mpr h)]; omega
    · have hf : Nat.beq (w % 2) 1 ≠ true := fun e => h ((nat_beq_true_iff _ _).mp e)
      rw [ite_eq_right hf]; omega
  | j + 1, w => by
    have ih := revBits_succ_eq j (w / 2)
    have hacc1 : revBits (j + 2) w 0 = revBits (j + 1) (w / 2) 0 + (w % 2) * 2 ^ (j + 1) := by
      change revBits (j + 1) (w / 2) (0 * 2 + w % 2) = _
      rw [revBits_acc (j + 1) (w / 2) (0 * 2 + w % 2)]; simp
    have hacc0 : revBits (j + 1) w 0 = revBits j (w / 2) 0 + (w % 2) * 2 ^ j := by
      change revBits j (w / 2) (0 * 2 + w % 2) = _
      rw [revBits_acc j (w / 2) (0 * 2 + w % 2)]; simp
    rw [hacc1, hacc0, ih, getBit_div_two, Nat.pow_succ, Nat.mul_add]
    have h2 : 2 * (w % 2 * 2 ^ j) = w % 2 * (2 ^ j * 2) := by
      rw [Nat.mul_comm 2 (w % 2 * 2 ^ j), Nat.mul_assoc]
    omega

-- Step soundness for lift_peel_direct
private theorem stepFwd_sound {q : Nat} {zbit : Int → Bool} {rq : Int → Nat}
    (hq : q ≥ 5)
    (hrq_bd : ∀ t : Int, 1 ≤ rq t ∧ rq t ≤ q - 4)
    (hrq_step : ∀ t : Int, rq (t + 1) = (2 * rq t + (if zbit t then q - 1 else 0)) % q) :
    ∀ (L : Nat) (t : Int) (w : Nat),
      MatchesWord zbit t L w →
      stepFwd q (q - 1) (q - 4) L w (rq t) = rq (t + L)
  | 0, t, _, _ => by simp [stepFwd]
  | k + 1, t, w, hm => by
    simp only [stepFwd]
    have hb0 : zbit t = getBit w 0 := by
      have := hm 0 (by omega); simpa using this
    have hif : (if Nat.beq (w % 2) 1 then q - 1 else 0) = (if zbit t then q - 1 else 0) := by
      rw [hb0]; simp only [getBit, Nat.pow_zero, Nat.div_one]
    rw [hif, ← hrq_step t]
    have hbd := hrq_bd (t + 1)
    have hcond : (Nat.ble 1 (rq (t + 1)) && Nat.ble (rq (t + 1)) (q - 4)) = true := by
      simp only [Bool.and_eq_true, nat_ble_true_iff]; exact hbd
    rw [ite_eq_left hcond]
    have hm' : MatchesWord zbit (t + 1) k (w / 2) := by
      intro j hj
      rw [getBit_div_two]
      have := hm (j + 1) (by omega)
      rw [show t + ((j + 1 : Nat) : Int) = (t + 1) + (j : Int) by omega] at this
      exact this
    have ih := stepFwd_sound hq hrq_bd hrq_step k (t + 1) (w / 2) hm'
    rw [show (t + 1) + (k : Int) = t + ((k + 1 : Nat) : Int) by omega] at ih
    exact ih

private theorem stepBwd_of_stepFwd {q half : Nat} {zbit : Int → Bool} {rq : Int → Nat}
    (hq : q ≥ 5) (hhalf : (2 * half) % q = 1)
    (hrq_bd : ∀ t : Int, 1 ≤ rq t ∧ rq t ≤ q - 4)
    (hrq_step : ∀ t : Int, rq (t + 1) = (2 * rq t + (if zbit t then q - 1 else 0)) % q) :
    ∀ (L : Nat) (t : Int) (w : Nat),
      MatchesWord zbit t L w →
      stepBwd q half (q - 4) L (revBits L w 0) (rq (t + L)) = rq t
  | 0, t, _, _ => by simp [stepBwd]
  | k + 1, t, w, hm => by
    have hstep_bwd : ∀ (t0 : Int), ((rq (t0 + 1) + (if zbit t0 then 1 else 0)) * half) % q = rq t0 := by
      intro t0
      rw [hrq_step t0, ← Nat.mod_mul_mod _ half q, Nat.mod_add_mod, Nat.mod_mul_mod]
      by_cases hz : zbit t0 = true
      · rw [ite_eq_left hz, ite_eq_left hz]
        have hsum : 2 * rq t0 + (q - 1) + 1 = 2 * rq t0 + q := by omega
        rw [hsum, ← Nat.mod_mul_mod (2 * rq t0 + q) half q, Nat.add_mod_right, Nat.mod_mul_mod,
            show 2 * rq t0 * half = rq t0 * (2 * half) by rw [Nat.mul_comm 2 (rq t0), Nat.mul_assoc],
            ← Nat.mul_mod_mod, hhalf, Nat.mul_one,
            Nat.mod_eq_of_lt (by have := hrq_bd t0; omega)]
      · have hf : zbit t0 = false := by cases h : zbit t0 <;> simp_all
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [show 2 * rq t0 * half = rq t0 * (2 * half) by rw [Nat.mul_comm 2 (rq t0), Nat.mul_assoc],
            ← Nat.mul_mod_mod, hhalf, Nat.mul_one,
            Nat.mod_eq_of_lt (by have := hrq_bd t0; omega)]
    have hm_head : MatchesWord zbit t k w := fun j hj => hm j (by omega)
    have hlast : zbit (t + k) = getBit w k := hm k (by omega)
    rcases revBits_split k w with ⟨hlsb, hrest⟩
    have hb_last : revBits (k + 1) w 0 % 2 = (if zbit (t + k) then 1 else 0) := by
      rw [hlsb, hlast]
      unfold getBit
      by_cases h : (w / 2 ^ k) % 2 = 1
      · simp [h]
      · have h0 : (w / 2 ^ k) % 2 = 0 := by omega
        simp [h0]
    simp only [stepBwd]
    rw [hb_last, hrest]
    rw [show t + ((k + 1 : Nat) : Int) = (t + (k : Int)) + 1 by omega]
    rw [hstep_bwd (t + k)]
    have hbd := hrq_bd (t + k)
    have hcond : (Nat.ble 1 (rq (t + k)) && Nat.ble (rq (t + k)) (q - 4)) = true := by
      simp only [Bool.and_eq_true, nat_ble_true_iff]; exact hbd
    rw [ite_eq_left hcond]
    exact stepBwd_of_stepFwd hq hhalf hrq_bd hrq_step k t w hm_head

theorem lift_peel_direct {G G' : HubGraph} {q half : Nat} {row mapRow : Nat → Nat}
    {zbit : Int → Bool} {rq : Int → Nat}
    (hq : q ≥ 5) (hH : G.numHubs ≤ 1024) (hhalf : (2 * half) % q = 1)
    (hinout : checkInOutConsistent G = true)
    (hpeel : checkAllHubsPeel G q (q - 1) (q - 4) half row = true)
    (hlift : checkLiftDirect G G' q (q - 1) (q - 4) row mapRow = true)
    (hrq_bd : ∀ t : Int, 1 ≤ rq t ∧ rq t ≤ q - 4)
    (hrq_step : ∀ t : Int, rq (t + 1) = (2 * rq t + (if zbit t then q - 1 else 0)) % q)
    (horb : HubOrbit G zbit) :
    HubOrbit G' zbit := by
  rcases horb.exists_orbit with ⟨τ, h, wLen, wVal, hh, hlen, hτ, hedge, hmatch⟩
  have h1024 : (0 : Nat) + 2 ^ 10 = 1024 := rfl
  have hdead_contra : ∀ (rk : Nat), rk ≥ 1 → ∀ k : Int, getCode (row (h k)) (rq (τ k)) / 2 ≠ rk := by
    intro rk
    induction rk using Nat.strongRecOn with
    | ind rk ih =>
      intro hrk k heq
      have hhk : h k < G.numHubs := hh k
      have hrow_ok := allRangePow2_sound 10 0 G.numHubs _ hpeel (h k) (by omega) hhk (by omega)
      have hrbd := hrq_bd (τ k)
      have hcell := checkHubPeelRowGo_spec q (q - 1) (q - 4) half row (h k) (G.outEdges (h k)) (G.inEdges (h k))
        (q - 4) 1 (row (h k)) (by simp) (by omega) hrow_ok (rq (τ k)) hrbd.1 (by omega)
      rcases hcell with hz | ⟨_, hout⟩ | ⟨_, hin⟩
      · omega
      · have hfwd_mem := checkOutList_mem q (q - 1) (q - 4) row _ (rq (τ k))
          (G.outEdges (h k)) hout (h (k + 1)) (wLen k) (wVal k) (hedge k)
        have hstep := stepFwd_sound hq hrq_bd hrq_step (wLen k) (τ k) (wVal k) (hmatch k)
        rw [← hτ k] at hstep; rw [hstep] at hfwd_mem
        rcases hfwd_mem with hz0 | ⟨hge1, hlt⟩
        · have := (hrq_bd (τ (k + 1))).1; omega
        · rw [heq] at hlt
          exact ih (getCode (row (h (k + 1))) (rq (τ (k + 1))) / 2) hlt hge1 (k + 1) rfl
      · have hhk1 := hh (k - 1)
        have hio_pair := allRangePow2_sound 10 0 G.numHubs _ hinout (h (k - 1)) (by omega) hhk1 (by omega)
        simp only [Bool.and_eq_true] at hio_pair
        have hedge_prev : (h k, wLen (k - 1), wVal (k - 1)) ∈ G.outEdges (h (k - 1)) := by
          have := hedge (k - 1); rw [show k - 1 + 1 = k by omega] at this; exact this
        have ⟨_, _, _, hin_mem⟩ := checkOutEdgesIn_mem G (h (k - 1)) (G.outEdges (h (k - 1))) hio_pair.1
          (h k) (wLen (k - 1)) (wVal (k - 1)) hedge_prev
        have hbwd_mem := checkInList_mem q half (q - 4) row _ (rq (τ k))
          (G.inEdges (h k)) hin (h (k - 1)) (wLen (k - 1)) (revBits (wLen (k - 1)) (wVal (k - 1)) 0) hin_mem
        have hstep := stepBwd_of_stepFwd hq hhalf hrq_bd hrq_step (wLen (k - 1)) (τ (k - 1)) (wVal (k - 1)) (hmatch (k - 1))
        have hτ_prev : τ (k - 1) + (wLen (k - 1) : Int) = τ k := by
          have := hτ (k - 1); rw [show k - 1 + 1 = k by omega] at this; exact this.symm
        rw [hτ_prev] at hstep; rw [hstep] at hbwd_mem
        rcases hbwd_mem with hz0 | ⟨hge1, hlt⟩
        · have := (hrq_bd (τ (k - 1))).1; omega
        · rw [heq] at hlt
          exact ih (getCode (row (h (k - 1))) (rq (τ (k - 1))) / 2) hlt hge1 (k - 1) rfl
  have halive : ∀ k : Int, getCode (row (h k)) (rq (τ k)) / 2 = 0 := by
    intro k
    by_cases hz : getCode (row (h k)) (rq (τ k)) / 2 = 0
    · exact hz
    · exact absurd rfl (hdead_contra _ (by omega) k)
  let h' : Int → Nat := fun k => getMap (mapRow (h k)) (rq (τ k)) - 1
  have hinfo : ∀ k : Int,
      let m := getMap (mapRow (h k)) (rq (τ k))
      1 ≤ m ∧ m ≤ G'.numHubs ∧
      checkLiftOut G' q (q - 1) (q - 4) row mapRow (m - 1) (rq (τ k)) (G.outEdges (h k)) = true := by
    intro k
    have hhk := hh k
    have hlrow := allRangePow2_sound 10 0 G.numHubs _ hlift (h k) (by omega) hhk (by omega)
    have hbd := hrq_bd (τ k)
    exact checkLiftRowGo_spec G' q (q - 1) (q - 4) row mapRow (h k) (G.outEdges (h k))
      (q - 4) 1 (row (h k)) (mapRow (h k)) (by simp) (by simp) (by omega) hlrow (rq (τ k)) hbd.1 (by omega) (halive k)
  refine ⟨⟨τ, h', wLen, wVal, ?_, hlen, hτ, ?_, hmatch⟩⟩
  · intro k; have := hinfo k; dsimp only [h']; omega
  · intro k
    have hlo := (hinfo k).2.2
    have hmem := checkLiftOut_mem G' q (q - 1) (q - 4) row mapRow (h' k) (rq (τ k))
      (G.outEdges (h k)) hlo (h (k + 1)) (wLen k) (wVal k) (hedge k)
    have hstep := stepFwd_sound hq hrq_bd hrq_step (wLen k) (τ k) (wVal k) (hmatch k)
    rw [← hτ k] at hstep; rw [hstep] at hmem
    exact (hmem (by have := (hrq_bd (τ (k + 1))).1; omega) (halive (k + 1))).2.2

-- Soundness for contract_hub_graph
private theorem checkHubChains_mem (G G' : HubGraph) (isHub : Nat → Bool)
    (hubId fdist : Nat → Nat) (uid : Nat) :
    ∀ es : List (Nat × Nat × Nat), checkHubChains G G' isHub hubId fdist uid es = true →
    ∀ v L fw, (v, L, fw) ∈ es →
      v < G.numHubs ∧ 1 ≤ L ∧ fw < 2 ^ L ∧
      followChain G G' isHub hubId fdist uid (fdist v + 1) v L fw = true
  | [], _, _, _, _, hm => by cases hm
  | (v', L', fw') :: es, h, v, L, fw, hm => by
    simp only [checkHubChains, Bool.and_eq_true, nat_ble_true_iff, isWordBound_iff] at h
    simp only [List.mem_cons] at hm
    rcases hm with heq | hm'
    · cases heq; exact ⟨by omega, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · exact checkHubChains_mem G G' isHub hubId fdist uid es h.2 v L fw hm'

theorem contract_hub_graph_clean {G G' : HubGraph}
    {isHub : Nat → Bool} {hubId fdist bdist : Nat → Nat} {zbit : Int → Bool}
    (hH : G.numHubs ≤ 1024)
    (hinout : checkInOutConsistent G = true)
    (hct : checkContract G G' isHub hubId fdist bdist = true)
    (horb : HubOrbit G zbit) :
    HubOrbit G' zbit := by
  rcases horb.exists_orbit with ⟨τ, h, wLen, wVal, hh, hlen, hτ, hedge, hmatch⟩
  have h1024 : (0 : Nat) + 2 ^ 10 = 1024 := rfl
  have hnode : ∀ u : Nat, u < G.numHubs →
      checkContractNode G G' isHub hubId fdist bdist u = true :=
    fun u hu => allRangePow2_sound 10 0 G.numHubs _ hct u (by omega) hu (by omega)
  have hchain : ∀ (fuel : Nat) (uid : Nat) (k : Int) (t0 : Int) (totL totFw : Nat),
      followChain G G' isHub hubId fdist uid fuel (h k) totL totFw = true →
      totFw < 2 ^ totL → 1 ≤ totL → τ k = t0 + totL → MatchesWord zbit t0 totL totFw →
      ∃ (m : Nat) (L' fw' : Nat),
        isHub (h (k + m)) = true ∧
        (∀ j : Nat, j < m → isHub (h (k + j)) = false) ∧
        1 ≤ L' ∧ τ (k + m) = t0 + L' ∧
        (hubId (h (k + m)), L', fw') ∈ G'.outEdges uid ∧
        MatchesWord zbit t0 L' fw' := by
    intro fuel
    induction fuel with
    | zero =>
      intro uid k t0 totL totFw hfc _ hL1 hτk hmw
      simp only [followChain, Bool.and_eq_true, listMemEdge_true_iff] at hfc
      exact ⟨0, totL, totFw, by simpa using hfc.1, fun j hj => by omega, hL1,
             by simpa using hτk, by simpa using hfc.2, hmw⟩
    | succ fuel ih =>
      intro uid k t0 totL totFw hfc hwb hL1 hτk hmw
      simp only [followChain] at hfc
      by_cases hish : isHub (h k) = true
      · rw [ite_eq_left hish, listMemEdge_true_iff] at hfc
        exact ⟨0, totL, totFw, by simpa using hish, fun j hj => by omega, hL1,
               by simpa using hτk, by simpa using hfc, hmw⟩
      · have hishf : isHub (h k) = false := by cases hc : isHub (h k) <;> simp_all
        rw [ite_eq_right hish] at hfc
        cases he : G.outEdges (h k) with
        | nil => rw [he] at hfc; cases hfc
        | cons e es =>
          cases es with
          | cons _ _ => rw [he] at hfc; cases hfc
          | nil =>
            rcases e with ⟨nxt, Ln, fwn⟩
            rw [he] at hfc
            simp only [Bool.and_eq_true, nat_ble_true_iff, isWordBound_iff] at hfc
            have hm := hedge k; rw [he, List.mem_singleton] at hm
            have hnxt : h (k + 1) = nxt := congrArg Prod.fst hm
            have hLn : wLen k = Ln := congrArg (fun p => p.2.1) hm
            have hfwn : wVal k = fwn := congrArg (fun p => p.2.2) hm
            have hwb_new : totFw + fwn * 2 ^ totL < 2 ^ (totL + Ln) := by
              rw [Nat.pow_add]
              have h1 := hfc.1.1.2
              have h2 : fwn + 1 ≤ 2 ^ Ln := by omega
              have h3 : (fwn + 1) * 2 ^ totL ≤ 2 ^ Ln * 2 ^ totL := Nat.mul_le_mul_right _ h2
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ Ln)] at h3
              omega
            have hτk1 : τ (k + 1) = t0 + ((totL + Ln : Nat) : Int) := by
              rw [hτ k, hτk, hLn]; omega
            have hmw_new : MatchesWord zbit t0 (totL + Ln) (totFw + fwn * 2 ^ totL) := by
              apply matchesWord_concat hwb hmw
              rw [← hτk, ← hLn, ← hfwn]
              exact hmatch k
            have hfc' := hfc.2; rw [← hnxt] at hfc'
            rcases ih uid (k + 1) t0 (totL + Ln) (totFw + fwn * 2 ^ totL) hfc' hwb_new (by omega) hτk1 hmw_new
              with ⟨m, L', fw', hmhub, hnone, hL1', hτm, hedg', hmw'⟩
            refine ⟨m + 1, L', fw', ?_, ?_, hL1', ?_, ?_, hmw'⟩
            · rw [show k + ((m + 1 : Nat) : Int) = (k + 1) + (m : Int) by omega]; exact hmhub
            · intro j hj
              by_cases hj0 : j = 0
              · subst hj0; simpa using hishf
              · rw [show k + (j : Int) = (k + 1) + ((j - 1 : Nat) : Int) by omega]
                exact hnone (j - 1) (by omega)
            · rw [show k + ((m + 1 : Nat) : Int) = (k + 1) + (m : Int) by omega]; exact hτm
            · rw [show k + ((m + 1 : Nat) : Int) = (k + 1) + (m : Int) by omega]; exact hedg'
  have hnext : ∀ k : Int, isHub (h k) = true →
      ∃ (k' : Int) (L fw : Nat),
        k < k' ∧ isHub (h k') = true ∧
        (∀ j : Int, k < j → j < k' → isHub (h j) = false) ∧
        1 ≤ L ∧ τ k' = τ k + L ∧
        (hubId (h k'), L, fw) ∈ G'.outEdges (hubId (h k)) ∧
        MatchesWord zbit (τ k) L fw := by
    intro k hk
    have hn := hnode (h k) (hh k)
    simp only [checkContractNode, ite_eq_left hk, Bool.and_eq_true, nat_ble_true_iff] at hn
    have ⟨_, hL1, hwb, hfc⟩ := checkHubChains_mem G G' isHub hubId fdist (hubId (h k))
      (G.outEdges (h k)) hn.2 (h (k + 1)) (wLen k) (wVal k) (hedge k)
    rcases hchain (fdist (h (k + 1)) + 1) (hubId (h k)) (k + 1) (τ k) (wLen k) (wVal k)
      hfc hwb hL1 (hτ k) (hmatch k) with ⟨m, L', fw', hmhub, hnone, hL1', hτm, hedg', hmw'⟩
    refine ⟨(k + 1) + m, L', fw', by omega, hmhub, ?_, hL1', hτm, hedg', hmw'⟩
    intro j hj1 hj2
    rw [show j = (k + 1) + ((j - (k + 1)).toNat : Int) by omega]
    exact hnone (j - (k + 1)).toNat (by omega)
  have hex_bwd : ∀ d (k : Int), bdist (h k) = d →
      ∃ m : Nat, isHub (h (k - m)) = true := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k hbd
      by_cases hish : isHub (h k) = true
      · exact ⟨0, by simpa using hish⟩
      · have hn := hnode (h k) (hh k)
        simp only [checkContractNode, ite_eq_right hish, Bool.and_eq_true] at hn
        have hi := hn.2
        cases he : G.inEdges (h k) with
        | nil => rw [he] at hi; cases hi
        | cons e es =>
          cases es with
          | cons _ _ => rw [he] at hi; cases hi
          | nil =>
            rcases e with ⟨u0, L0, rw0⟩
            rw [he] at hi
            simp only [Bool.and_eq_true, nat_ble_true_iff, Bool.or_eq_true] at hi
            have hhk1 := hh (k - 1)
            have hio_pair := allRangePow2_sound 10 0 G.numHubs _ hinout (h (k - 1)) (by omega) hhk1 (by omega)
            simp only [Bool.and_eq_true] at hio_pair
            have hp : (h k, wLen (k - 1), wVal (k - 1)) ∈ G.outEdges (h (k - 1)) := by
              have := hedge (k - 1); rw [show k - 1 + 1 = k by omega] at this; exact this
            have hinm := (checkOutEdgesIn_mem G (h (k - 1)) (G.outEdges (h (k - 1))) hio_pair.1
              (h k) (wLen (k - 1)) (wVal (k - 1)) hp).2.2.2
            rw [he, List.mem_singleton] at hinm
            have hu0 : h (k - 1) = u0 := congrArg Prod.fst hinm
            rcases hi.2 with hu0hub | hu0lt
            · exact ⟨1, by change isHub (h (k - 1)) = true; rw [hu0]; exact hu0hub⟩
            · rw [hbd] at hu0lt
              rcases ih (bdist u0) (by omega) (k - 1) (by rw [hu0]) with ⟨m, hmhub⟩
              refine ⟨m + 1, ?_⟩
              rw [show k - ((m + 1 : Nat) : Int) = (k - 1) - (m : Int) by omega]
              exact hmhub
  have hprev : ∀ k : Int, isHub (h k) = true →
      ∃ k' : Int, k' < k ∧ isHub (h k') = true ∧
        ∀ j : Int, k' < j → j < k → isHub (h j) = false := by
    intro k _
    rcases hex_bwd (bdist (h (k - 1))) (k - 1) rfl with ⟨m₀, hm₀⟩
    have hex_min : ∀ n : Nat, (∃ r : Nat, r ≤ n ∧ isHub (h (k - 1 - r)) = true) →
        ∃ r : Nat, isHub (h (k - 1 - r)) = true ∧ ∀ s : Nat, s < r → isHub (h (k - 1 - s)) = false := by
      intro n
      induction n with
      | zero =>
        rintro ⟨r, hr, hh_r⟩
        have : r = 0 := by omega
        subst this; exact ⟨0, hh_r, fun s hs => by omega⟩
      | succ n ih =>
        rintro ⟨r, hr, hh_r⟩
        by_cases hsub : ∃ r' : Nat, r' ≤ n ∧ isHub (h (k - 1 - r')) = true
        · exact ih hsub
        · have hnotle : ¬ r ≤ n := fun hle => hsub ⟨r, hle, hh_r⟩
          have heq : r = n + 1 := by omega
          subst heq
          refine ⟨n + 1, hh_r, fun s hs => ?_⟩
          cases hc : isHub (h (k - 1 - s))
          · rfl
          · exact absurd ⟨s, by omega, hc⟩ hsub
    rcases hex_min m₀ ⟨m₀, Nat.le_refl _, hm₀⟩ with ⟨r, hhr, hmin⟩
    refine ⟨k - 1 - r, by omega, hhr, ?_⟩
    intro j hj1 hj2
    rw [show j = k - 1 - ((k - 1 - j).toNat : Int) by omega]
    exact hmin (k - 1 - j).toNat (by omega)
  rcases hex_bwd (bdist (h 0)) 0 rfl with ⟨m0, hm0⟩
  let k0 : Int := 0 - m0
  let posSeq : Nat → { k : Int // isHub (h k) = true } :=
    Nat.rec ⟨k0, hm0⟩ fun _ prev =>
      ⟨Classical.choose (hnext prev.1 prev.2),
       (Classical.choose_spec (hnext prev.1 prev.2)).choose_spec.choose_spec.2.1⟩
  let negSeq : Nat → { k : Int // isHub (h k) = true } :=
    Nat.rec ⟨k0, hm0⟩ fun _ prev =>
      ⟨Classical.choose (hprev prev.1 prev.2),
       (Classical.choose_spec (hprev prev.1 prev.2)).2.1⟩
  let visit : Int → Int := fun i =>
    match i with
    | Int.ofNat n => (posSeq n).1
    | Int.negSucc n => (negSeq (n + 1)).1
  have hvisit_hub : ∀ i : Int, isHub (h (visit i)) = true := by
    intro i; cases i with
    | ofNat n => exact (posSeq n).2
    | negSucc n => exact (negSeq (n + 1)).2
  have hvisit_step : ∀ i : Int,
      ∃ (L fw : Nat), 1 ≤ L ∧ τ (visit (i + 1)) = τ (visit i) + L ∧
        (hubId (h (visit (i + 1))), L, fw) ∈ G'.outEdges (hubId (h (visit i))) ∧
        MatchesWord zbit (τ (visit i)) L fw := by
    intro i
    cases i with
    | ofNat n =>
      have hspec := Classical.choose_spec (hnext (posSeq n).1 (posSeq n).2)
      rcases hspec with ⟨L, fw, _, _, _, hL1, hτe, hedg, hmw⟩
      have hv1 : visit (Int.ofNat n + 1) = Classical.choose (hnext (posSeq n).1 (posSeq n).2) := rfl
      have hv0 : visit (Int.ofNat n) = (posSeq n).1 := rfl
      rw [hv1, hv0]
      exact ⟨L, fw, hL1, hτe, hedg, hmw⟩
    | negSucc n =>
      have hp_eq : Int.negSucc n + 1 = match n with | 0 => Int.ofNat 0 | m + 1 => Int.negSucc m := by
        cases n <;> rfl
      have hv1 : visit (Int.negSucc n + 1) = (negSeq n).1 := by
        rw [hp_eq]; cases n <;> rfl
      have hv0 : visit (Int.negSucc n) = (negSeq (n + 1)).1 := rfl
      have hps := Classical.choose_spec (hprev (negSeq n).1 (negSeq n).2)
      have hlt_p : (negSeq (n + 1)).1 < (negSeq n).1 := hps.1
      have hnone_p : ∀ j : Int, (negSeq (n + 1)).1 < j → j < (negSeq n).1 → isHub (h j) = false := hps.2.2
      have hns := Classical.choose_spec (hnext (negSeq (n + 1)).1 (negSeq (n + 1)).2)
      let kn := Classical.choose (hnext (negSeq (n + 1)).1 (negSeq (n + 1)).2)
      rcases hns with ⟨L, fw, hkn_gt, hkn_hub, hkn_none, hL1, hτe, hedg, hmw⟩
      have hkn_eq : kn = (negSeq n).1 := by
        by_cases h1 : kn < (negSeq n).1
        · have := hnone_p kn hkn_gt h1; rw [hkn_hub] at this; cases this
        · by_cases h2 : (negSeq n).1 < kn
          · have := hkn_none (negSeq n).1 hlt_p h2; rw [(negSeq n).2] at this; cases this
          · omega
      rw [hv1, hv0, ← hkn_eq]
      exact ⟨L, fw, hL1, hτe, hedg, hmw⟩
  let wL' : Int → Nat := fun i => Classical.choose (hvisit_step i)
  let wF' : Int → Nat := fun i => Classical.choose (Classical.choose_spec (hvisit_step i))
  refine ⟨⟨fun i => τ (visit i), fun i => hubId (h (visit i)), wL', wF', ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    have hn := hnode (h (visit i)) (hh (visit i))
    simp only [checkContractNode, ite_eq_left (hvisit_hub i), Bool.and_eq_true, nat_ble_true_iff] at hn
    dsimp only; have := hn.1; omega
  · intro i; exact (Classical.choose_spec (Classical.choose_spec (hvisit_step i))).1
  · intro i; exact (Classical.choose_spec (Classical.choose_spec (hvisit_step i))).2.1
  · intro i; exact (Classical.choose_spec (Classical.choose_spec (hvisit_step i))).2.2.1
  · intro i; exact (Classical.choose_spec (Classical.choose_spec (hvisit_step i))).2.2.2

-- Final cycle extraction & rational denominator theorem

private theorem checkWordMatch_sound (fw W ph L0 : Nat) :
    ∀ (k j0 : Nat), checkWordMatch fw W ph L0 k j0 = true →
    ∀ j : Nat, j0 ≤ j → j < j0 + k → getBit fw j = getBit W ((ph + j) % L0)
  | 0, _, _, j, h1, h2 => by omega
  | k + 1, j0, h, j, h1, h2 => by
    simp only [checkWordMatch, Bool.and_eq_true, nat_beq_true_iff] at h
    by_cases heq : j = j0
    · subst heq
      have hbit := h.1
      cases ha : getBit fw j <;> cases hb : getBit W ((ph + j) % L0) <;> simp_all
    · exact checkWordMatch_sound fw W ph L0 k (j0 + 1) h.2 j (by omega) (by omega)

theorem final_cycles_periodic_bits {G : HubGraph}
    {bitPer bitWord bitPhase denom : Nat → Nat} {allowed : List Nat} {zbit : Int → Bool}
    (hH : G.numHubs ≤ 1024)
    (hcyc : checkFinalCycles G bitPer bitWord bitPhase denom allowed = true)
    (horb : HubOrbit G zbit) :
    ∃ (t0 : Int) (L0 W d : Nat),
      1 ≤ L0 ∧ d ∈ allowed ∧
      d * Nat.gcd (revBits L0 W 0) (2 ^ L0 - 1) = 2 ^ L0 - 1 ∧
      ∀ n : Nat, zbit (t0 + n) = getBit W (n % L0) := by
  rcases horb.exists_orbit with ⟨τ, h, wLen, wVal, hh, hlen, hτ, hedge, hmatch⟩
  have h1024 : (0 : Nat) + 2 ^ 10 = 1024 := rfl
  have hfn : ∀ u : Nat, u < G.numHubs →
      checkFinalNode G bitPer bitWord bitPhase denom allowed u = true :=
    fun u hu => allRangePow2_sound 10 0 G.numHubs _ hcyc u (by omega) hu (by omega)
  have hstep : ∀ k : Int,
      let L0 := bitPer (h k)
      let W := bitWord (h k)
      let ph := bitPhase (h k)
      1 ≤ L0 ∧ ph < L0 ∧ denom (h k) ∈ allowed ∧
      bitPer (h (k + 1)) = L0 ∧ bitWord (h (k + 1)) = W ∧ denom (h (k + 1)) = denom (h k) ∧
      bitPhase (h (k + 1)) = (ph + wLen k) % L0 ∧
      (∀ j : Nat, j < wLen k → zbit (τ k + j) = getBit W ((ph + j) % L0)) ∧
      denom (h k) * Nat.gcd (revBits L0 W 0) (2 ^ L0 - 1) = 2 ^ L0 - 1 := by
    intro k
    have hn := hfn (h k) (hh k)
    dsimp only [checkFinalNode] at hn
    cases he : G.outEdges (h k) with
    | nil => rw [he] at hn; cases hn
    | cons e es =>
      cases es with
      | cons _ _ => rw [he] at hn; cases hn
      | nil =>
        rcases e with ⟨v, L, fw⟩
        rw [he] at hn
        have hm := hedge k; rw [he, List.mem_singleton] at hm
        have hv : h (k + 1) = v := congrArg Prod.fst hm
        have hL : wLen k = L := congrArg (fun p => p.2.1) hm
        have hfw : wVal k = fw := congrArg (fun p => p.2.2) hm
        simp only [Bool.and_eq_true, nat_ble_true_iff, nat_beq_true_iff, listMemNat_true_iff] at hn
        have hwm := checkWordMatch_sound fw (bitWord (h k)) (bitPhase (h k)) (bitPer (h k)) L 0 hn.1.2
        refine ⟨hn.1.1.1.1.1.1.1.1.2,
                by omega,
                hn.1.1.1.1.1.1.2,
                by rw [hv]; exact hn.1.1.1.1.1.2,
                by rw [hv]; exact hn.1.1.1.1.2,
                by rw [hv]; exact hn.1.1.1.2,
                by rw [hv, hL]; exact hn.1.1.2,
                fun j hj => by
                  rw [hmatch k j hj, hfw]
                  exact hwm j (by omega) (by rw [hL] at hj; omega),
                hn.2⟩
  let L0 := bitPer (h 0)
  let W := bitWord (h 0)
  let ph0 := bitPhase (h 0)
  let d := denom (h 0)
  have hτ_mono0 : ∀ k : Nat, τ 0 ≤ τ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      have := hτ k
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]; omega
  have hinv : ∀ k : Nat,
      bitPer (h k) = L0 ∧ bitWord (h k) = W ∧ denom (h k) = d ∧
      bitPhase (h k) = (ph0 + (τ k - τ 0).toNat) % L0 := by
    intro k
    induction k with
    | zero =>
      have h0 := hstep 0
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp only [Int.natCast_zero, Int.sub_self, Int.toNat_zero, Nat.add_zero]
      exact (Nat.mod_eq_of_lt h0.2.1).symm
    | succ k ih =>
      have hs := hstep k
      have hτ_ge := hτ_mono0 k
      have hτ_step : τ ((k + 1 : Nat) : Int) = τ k + wLen k := by
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]; exact hτ k
      refine ⟨by rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, hs.2.2.2.1, ih.1],
              by rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, hs.2.2.2.2.1, ih.2.1],
              by rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, hs.2.2.2.2.2.1, ih.2.2.1],
              ?_⟩
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, hs.2.2.2.2.2.2.1, ih.1, ih.2.2.2]
      rw [Nat.mod_add_mod, Nat.add_assoc]
      congr 1; congr 1
      rw [show ((k : Int) + 1) = ((k + 1 : Nat) : Int) by omega, hτ_step]
      omega
  have hcover : ∀ n : Nat, ∃ k : Nat, (τ k - τ 0).toNat ≤ n ∧ n < (τ (k + 1) - τ 0).toNat := by
    intro n
    have aux : ∀ r k : Nat, (τ k - τ 0).toNat ≤ n → n - (τ k - τ 0).toNat = r →
        ∃ k' : Nat, (τ k' - τ 0).toNat ≤ n ∧ n < (τ (k' + 1) - τ 0).toNat := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih =>
        intro k hle hr
        by_cases hlt : n < (τ (k + 1) - τ 0).toNat
        · exact ⟨k, hle, hlt⟩
        · have hge : (τ (k + 1) - τ 0).toNat ≤ n := by omega
          have hstep_pos : (τ k - τ 0).toNat < (τ (k + 1) - τ 0).toNat := by
            have h1 := hτ k; have h2 := hlen k; have h3 := hτ_mono0 k
            omega
          exact ih (n - (τ (k + 1) - τ 0).toNat) (by omega) (k + 1) hge rfl
    exact aux n 0 (by simp) (by simp)
  have h0 := hstep 0
  let shift := (L0 - ph0) % L0
  refine ⟨τ 0 + shift, L0, W, d, h0.1, h0.2.2.1, h0.2.2.2.2.2.2.2.2, ?_⟩
  intro n
  let m := shift + n
  rcases hcover m with ⟨k, hle, hlt⟩
  have hk_inv := hinv k
  have hs := hstep k
  have hτ_k := hτ_mono0 k
  let j := m - (τ k - τ 0).toNat
  have hj_lt : j < wLen k := by
    have h1 := hτ k
    omega
  have hidx : τ 0 + (shift : Int) + (n : Int) = τ k + (j : Int) := by omega
  rw [hidx, hs.2.2.2.2.2.2.2.1 j hj_lt, hk_inv.1, hk_inv.2.1, hk_inv.2.2.2]
  rw [Nat.mod_add_mod]
  congr 1
  have hmod_add : (ph0 + (τ k - τ 0).toNat + j) % L0 = (ph0 + shift + n) % L0 := by
    congr 1; omega
  rw [hmod_add]
  have hshift_zero : (ph0 + shift) % L0 = 0 := by
    dsimp only [shift]
    rw [Nat.add_mod_mod]
    have hph_lt : ph0 < L0 := h0.2.1
    rw [Nat.add_sub_cancel' (by omega), Nat.mod_self]
  rw [Nat.add_mod (ph0 + shift) n L0, hshift_zero, Nat.zero_add, Nat.mod_mod]

-- Connect periodic bits to u ∣ denom
private theorem orb_pow_step {u : Nat} {orb : Int → Nat} {bit : Int → Bool}
    (hstep : ∀ t : Int, orb (t + 1) + (if bit t then u else 0) = 2 * orb t)
    {t0 : Int} {L W : Nat}
    (hbits : ∀ j : Nat, j < L → bit (t0 + j) = getBit W j) :
    ∀ k : Nat, k ≤ L → orb (t0 + k) + revBits k W 0 * u = 2 ^ k * orb t0 := by
  intro k
  induction k with
  | zero =>
    intro _; simp [revBits]
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    have hs := hstep (t0 + k)
    have hbit_k : bit (t0 + k) = getBit W k := hbits k (by omega)
    rw [show t0 + ((k + 1 : Nat) : Int) = (t0 + (k : Int)) + 1 by omega]
    rw [hbit_k] at hs
    rw [revBits_succ_eq k W, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have h2ih := congrArg (2 * ·) ihk
    rw [Nat.mul_add] at h2ih
    by_cases hg : getBit W k = true
    · rw [hg] at hs ⊢
      simp only [↓reduceIte] at hs ⊢
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    · have hf : getBit W k = false := by cases h : getBit W k <;> simp_all
      rw [hf] at hs ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs ⊢
      rw [Nat.mul_assoc]
      omega

theorem periodic_bit_denom_coprime {u T : Nat} {zorb : Int → Nat} {zbit : Int → Bool}
    (_hu : u ≥ 3) (hT : T ≥ 1)
    (hper : ∀ t : Int, zorb (t + T) = zorb t)
    (hstep : ∀ t : Int, zorb (t + 1) + (if zbit t then u else 0) = 2 * zorb t)
    (hcop : ∀ t : Int, Nat.Coprime (zorb t) u)
    {t0 : Int} {L0 W d : Nat}
    (hL0 : L0 ≥ 1)
    (hd : d * Nat.gcd (revBits L0 W 0) (2 ^ L0 - 1) = 2 ^ L0 - 1)
    (hbits : ∀ n : Nat, zbit (t0 + n) = getBit W (n % L0)) :
    u ∣ d := by
  let B := revBits L0 W 0
  let D := 2 ^ L0 - 1
  have hD_pos : D ≥ 1 := by
    have : 2 ^ 1 ≤ 2 ^ L0 := Nat.pow_le_pow_right (by omega) hL0
    omega
  have hblock : ∀ m : Nat, zorb (t0 + (m + 1) * L0) + B * u = 2 ^ L0 * zorb (t0 + m * L0) := by
    intro m
    have hbm : ∀ j : Nat, j < L0 → zbit ((t0 + (m * L0 : Nat)) + j) = getBit W j := by
      intro j hj
      rw [show (t0 + ((m * L0 : Nat) : Int)) + (j : Int) = t0 + ((m * L0 + j : Nat) : Int) by omega]
      rw [hbits (m * L0 + j), Nat.mul_comm m L0, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have h := orb_pow_step hstep hbm L0 (Nat.le_refl L0)
    rw [show (t0 + ((m * L0 : Nat) : Int)) + (L0 : Int) = t0 + (((m + 1) * L0 : Nat) : Int) by
      rw [Nat.add_mul, Nat.one_mul]; omega] at h
    exact h
  let Δ : Nat → Int := fun m => (D : Int) * (zorb (t0 + (m * L0 : Nat)) : Int) - (B * u : Nat)
  have hΔ_step : ∀ m : Nat, Δ (m + 1) = ((2 ^ L0 : Nat) : Int) * Δ m := by
    intro m
    dsimp only [Δ]
    have hb := hblock m
    have hz : (zorb (t0 + ((m + 1) * L0 : Nat)) : Int) + (B * u : Nat) =
        ((2 ^ L0 : Nat) : Int) * (zorb (t0 + (m * L0 : Nat)) : Int) := by
      have := congrArg (Nat.cast (R := Int)) hb
      rw [Int.natCast_add, Int.natCast_mul] at this
      exact this
    have hD_int : (D : Int) = ((2 ^ L0 : Nat) : Int) - 1 := by
      show ((2 ^ L0 - 1 : Nat) : Int) = ((2 ^ L0 : Nat) : Int) - 1
      rw [Int.ofNat_sub (by omega : 1 ≤ 2 ^ L0)]; rfl
    have h1 : (D : Int) * ((zorb (t0 + ((m + 1) * L0 : Nat)) : Int) + (B * u : Nat)) =
        (D : Int) * (((2 ^ L0 : Nat) : Int) * (zorb (t0 + (m * L0 : Nat)) : Int)) := by rw [hz]
    have hBU : (D : Int) * (B * u : Nat) + (B * u : Nat) = ((2 ^ L0 : Nat) : Int) * (B * u : Nat) := by
      rw [hD_int, Int.sub_mul, Int.one_mul, Int.sub_add_cancel]
    have hswap : (D : Int) * (((2 ^ L0 : Nat) : Int) * (zorb (t0 + (m * L0 : Nat)) : Int)) =
        ((2 ^ L0 : Nat) : Int) * ((D : Int) * (zorb (t0 + (m * L0 : Nat)) : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (D : Int) ((2 ^ L0 : Nat) : Int), Int.mul_assoc]
    rw [Int.mul_add, hswap] at h1
    rw [Int.mul_sub]
    omega
  have hΔ_pow : ∀ m : Nat, Δ m = ((2 ^ (L0 * m) : Nat) : Int) * Δ 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hΔ_step m, ih, ← Int.mul_assoc]
      congr 1
      have hpow_nat : 2 ^ L0 * 2 ^ (L0 * m) = 2 ^ (L0 * (m + 1)) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      have hcast := congrArg (Nat.cast (R := Int)) hpow_nat
      rw [Int.natCast_mul] at hcast
      exact hcast
  have hper_m : zorb (t0 + ((T * L0 : Nat) : Int)) = zorb t0 := by
    have aux : ∀ r : Nat, zorb (t0 + ((r * T : Nat) : Int)) = zorb t0 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show t0 + (((r + 1) * T : Nat) : Int) = (t0 + ((r * T : Nat) : Int)) + (T : Int) by
          rw [Nat.add_mul, Nat.one_mul]; omega]
        rw [hper, ih]
    rw [Nat.mul_comm T L0]
    exact aux L0
  have hΔ_eq : Δ T = Δ 0 := by
    dsimp only [Δ]; rw [hper_m]; simp
  have hΔ_zero : Δ 0 = 0 := by
    rw [hΔ_pow T] at hΔ_eq
    have hge2 : ((2 ^ (L0 * T) : Nat) : Int) ≥ 2 := by
      have : 2 ^ 1 ≤ 2 ^ (L0 * T) := Nat.pow_le_pow_right (by omega) (Nat.mul_pos hL0 hT)
      omega
    have hmul0 : (((2 ^ (L0 * T) : Nat) : Int) - 1) * Δ 0 = 0 := by
      rw [Int.sub_mul, Int.one_mul, hΔ_eq, Int.sub_self]
    rcases Int.mul_eq_zero.mp hmul0 with h1 | h2
    · omega
    · exact h2
  have hnat_eq : D * zorb t0 = B * u := by
    dsimp only [Δ] at hΔ_zero
    simp only [Nat.zero_mul, Int.natCast_zero, Int.add_zero] at hΔ_zero
    omega
  let g := Nat.gcd B D
  have hg_pos : g ≥ 1 := by
    by_cases hz : g = 0
    · have hdvdD : g ∣ D := Nat.gcd_dvd_right B D
      rw [hz] at hdvdD
      have : D = 0 := Nat.eq_zero_of_zero_dvd hdvdD
      omega
    · omega
  have hB_eq : B = g * (B / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left B D)).symm
  have hD_eq : D = g * d := by rw [Nat.mul_comm]; exact hd.symm
  have hcancel : zorb t0 * d = u * (B / g) := by
    rw [hD_eq, hB_eq, Nat.mul_assoc, Nat.mul_assoc] at hnat_eq
    have hc := Nat.eq_of_mul_eq_mul_left (by omega) hnat_eq
    rw [Nat.mul_comm d (zorb t0), Nat.mul_comm (B / g) u] at hc
    exact hc
  exact Nat.Coprime.dvd_of_dvd_mul_left (hcop t0).symm ⟨B / g, hcancel⟩

-- Periodic orbit builder from a nonempty ⟨2⟩-invariant unit set K
def makeOrbit (u T : Nat) (x0 : Nat) (t : Int) : Nat :=
  (x0 * 2 ^ ((t % (T : Int)).toNat)) % u

def makeBit (u T : Nat) (x0 : Nat) (t : Int) : Bool :=
  Nat.ble u (2 * makeOrbit u T x0 t)

theorem makeOrbit_props {u T x0 : Nat}
    (hu : u ≥ 3) (hT : T ≥ 1) (h2T : 2 ^ T % u = 1) (hx0 : IsUnit u x0) :
    (∀ t : Int, IsUnit u (makeOrbit u T x0 t)) ∧
    (∀ t : Int, makeOrbit u T x0 (t + T) = makeOrbit u T x0 t) ∧
    (∀ t : Int, makeOrbit u T x0 (t + 1) + (if makeBit u T x0 t then u else 0) = 2 * makeOrbit u T x0 t) := by
  have hodd : u % 2 = 1 := by
    by_cases he : u % 2 = 0
    · have h2d : 2 ∣ u := Nat.dvd_of_mod_eq_zero he
      have hpow2 : (2 ^ T) % 2 = 0 := by
        have : 2 ^ T = 2 * 2 ^ (T - 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
        rw [this, Nat.mul_mod_right]
      have hmod := Nat.mod_mod_of_dvd (2 ^ T) h2d
      rw [h2T, Nat.mod_eq_of_lt (by omega : 1 < 2)] at hmod
      omega
    · omega
  have h2u : IsUnit u 2 := ⟨by omega, by omega, coprime_two_of_odd hodd⟩
  have hunit : ∀ t : Int, IsUnit u (makeOrbit u T x0 t) := by
    intro t
    dsimp only [makeOrbit]
    rw [← Nat.mul_mod_mod]
    exact isUnit_mul_mod hx0 (isUnit_pow_mod (by omega) h2u _)
  have hper : ∀ t : Int, makeOrbit u T x0 (t + T) = makeOrbit u T x0 t := by
    intro t
    dsimp only [makeOrbit]
    rw [Int.add_emod_right]
  have hstep : ∀ t : Int,
      makeOrbit u T x0 (t + 1) + (if makeBit u T x0 t then u else 0) = 2 * makeOrbit u T x0 t := by
    intro t
    have hnext : makeOrbit u T x0 (t + 1) = (2 * makeOrbit u T x0 t) % u := by
      dsimp only [makeOrbit]
      have hmod_step : ((t + 1) % (T : Int)).toNat = ((t % (T : Int)).toNat + 1) % T := by
        have h1 : 0 ≤ t % (T : Int) := Int.emod_nonneg t (by omega)
        have h2 : t % (T : Int) < (T : Int) := Int.emod_lt_of_pos t (by omega)
        have h3 : (t + 1) % (T : Int) = (t % (T : Int) + 1) % (T : Int) := by
          rw [Int.add_emod, Int.add_emod (t % (T : Int)) 1 (T : Int), Int.emod_emod]
        rw [h3]
        by_cases hlt : t % (T : Int) + 1 < (T : Int)
        · rw [Int.emod_eq_of_lt (by omega) hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have heq : t % (T : Int) + 1 = (T : Int) := by omega
          rw [heq, Int.emod_self, show (t % (T : Int)).toNat + 1 = T by omega, Nat.mod_self]; rfl
      rw [hmod_step]
      have heq_pow : (2 ^ (((t % (T : Int)).toNat + 1) % T)) % u =
          (2 ^ ((t % (T : Int)).toNat + 1)) % u := by
        let s := (t % (T : Int)).toNat + 1
        have hdiv : s = T * (s / T) + s % T := (Nat.div_add_mod s T).symm
        have hmul : 2 ^ s % u = (2 ^ (T * (s / T)) % u * (2 ^ (s % T) % u)) % u := by
          rw [← Nat.mul_mod, ← Nat.pow_add, ← hdiv]
        have hp1 : 2 ^ (T * (s / T)) % u = 1 := by
          rw [Nat.pow_mul, Nat.pow_mod, h2T, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
        rw [hmul, hp1, Nat.one_mul, Nat.mod_mod]
      rw [← Nat.mul_mod_mod x0, heq_pow, Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_mod_mod,
          ← Nat.mul_assoc, Nat.mul_comm (x0 * 2 ^ _) 2]
    have hbd := (hunit t).2.1
    rw [hnext]
    dsimp only [makeBit]
    by_cases hge : u ≤ 2 * makeOrbit u T x0 t
    · have hb : u.ble (2 * makeOrbit u T x0 t) = true := (nat_ble_true_iff _ _).mpr hge
      simp only [hb, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hb : u.ble (2 * makeOrbit u T x0 t) = false := by
        cases hc : u.ble (2 * makeOrbit u T x0 t)
        · rfl
        · exact absurd ((nat_ble_true_iff _ _).mp hc) hge
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  exact ⟨hunit, hper, hstep⟩

theorem makeOrbit_in_K_clean {u T x0 : Nat} {K : Nat → Prop}
    (hx0_lt : x0 < u) (hK0 : K x0) (hinv : ∀ x : Nat, K x → K ((2 * x) % u)) (t : Int) :
    K (makeOrbit u T x0 t) := by
  have aux : ∀ k : Nat, K ((x0 * 2 ^ k) % u) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hx0_lt]; exact hK0
    | succ k ih =>
      have : (x0 * 2 ^ (k + 1)) % u = (2 * ((x0 * 2 ^ k) % u)) % u := by
        rw [Nat.mul_mod_mod, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (x0 * 2 ^ k)]
      rw [this]; exact hinv _ ih
  exact aux ((t % (T : Int)).toNat)

theorem makeOrbit_rq_props {u T x0 q : Nat} {K : Nat → Prop}
    (hu : u ≥ 3) (hT : T ≥ 1) (h2T : 2 ^ T % u = 1) (hq : q ≥ 5)
    (hcop_uq : Nat.Coprime u q) (hx0 : IsUnit u x0)
    (hK0 : K x0) (hinv : ∀ x : Nat, K x → K ((2 * x) % u))
    (hforb : ∀ x : Nat, K x → ∀ j : Nat, j ≤ 3 → ¬ (q ∣ (x + j * u))) :
    ∃ rq : Int → Nat,
      (∀ t : Int, 1 ≤ rq t ∧ rq t ≤ q - 4) ∧
      (∀ t : Int, rq (t + 1) = (2 * rq t + (if makeBit u T x0 t then q - 1 else 0)) % q) := by
  rcases exists_mod_inv (by omega : q ≥ 2) hcop_uq with ⟨uInv, _, huInv⟩
  let rq : Int → Nat := fun t => (makeOrbit u T x0 t * uInv) % q
  have ⟨_, _, hstep⟩ := makeOrbit_props hu hT h2T hx0
  refine ⟨rq, ?_, ?_⟩
  · intro t
    have hxt : K (makeOrbit u T x0 t) := makeOrbit_in_K_clean hx0.2.1 hK0 hinv t
    have hne : ∀ j : Nat, j ≤ 3 → (makeOrbit u T x0 t + j * u) % q ≠ 0 :=
      fun j hj hz => hforb _ hxt j hj (Nat.dvd_of_mod_eq_zero hz)
    have h0 : rq t ≠ 0 := by
      intro hz
      dsimp only [rq] at hz
      have hmul : ((makeOrbit u T x0 t * uInv) * u) % q = 0 := by
        rw [← Nat.mod_mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
      rw [Nat.mul_assoc, Nat.mul_comm uInv u, ← Nat.mul_mod_mod, huInv, Nat.mul_one] at hmul
      exact hne 0 (by omega) (by simpa using hmul)
    have hneg : ∀ j : Nat, 1 ≤ j → j ≤ 3 → rq t ≠ q - j := by
      intro j hj1 hj3 heq
      have hsum : ((makeOrbit u T x0 t + j * u) * uInv) % q = 0 := by
        rw [Nat.add_mul, Nat.add_mod]
        have h1 : (makeOrbit u T x0 t * uInv) % q = q - j := heq
        have h2 : (j * u * uInv) % q = j % q := by
          rw [Nat.mul_assoc, ← Nat.mul_mod_mod j (u * uInv) q, huInv, Nat.mul_one]
        rw [h1, h2, Nat.mod_eq_of_lt (by omega : j < q),
            Nat.sub_add_cancel (by omega : j ≤ q), Nat.mod_self]
      have hmul : (((makeOrbit u T x0 t + j * u) * uInv) * u) % q = 0 := by
        rw [← Nat.mod_mul_mod, hsum, Nat.zero_mul, Nat.zero_mod]
      rw [Nat.mul_assoc, Nat.mul_comm uInv u, ← Nat.mul_mod_mod, huInv, Nat.mul_one] at hmul
      exact hne j hj3 hmul
    have hlt : rq t < q := Nat.mod_lt _ (by omega)
    have n1 := hneg 1 (by omega) (by omega)
    have n2 := hneg 2 (by omega) (by omega)
    have n3 := hneg 3 (by omega) (by omega)
    omega
  · intro t
    dsimp only [rq]
    have hs := hstep t
    have hmul : ((makeOrbit u T x0 (t + 1) + (if makeBit u T x0 t then u else 0)) * uInv) % q =
        (2 * makeOrbit u T x0 t * uInv) % q := by rw [hs]
    by_cases hb : makeBit u T x0 t = true
    · rw [ite_eq_left hb] at hmul ⊢
      rw [Nat.add_mul, Nat.add_mod, huInv] at hmul
      have hadd := congrArg (fun x => (x + (q - 1)) % q) hmul
      have hlhs : ((makeOrbit u T x0 (t + 1) * uInv % q + 1) % q + (q - 1)) % q =
          (makeOrbit u T x0 (t + 1) * uInv) % q := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_cancel' (by omega : 1 ≤ q),
            Nat.add_mod_right, Nat.mod_mod]
      have hrhs : (2 * makeOrbit u T x0 t * uInv % q + (q - 1)) % q =
          (2 * (makeOrbit u T x0 t * uInv % q) + (q - 1)) % q := by
        rw [Nat.mod_add_mod, Nat.add_mod (2 * makeOrbit u T x0 t * uInv),
            Nat.mul_assoc 2 (makeOrbit u T x0 t) uInv,
            ← Nat.mul_mod_mod 2 (makeOrbit u T x0 t * uInv) q,
            ← Nat.add_mod]
      rw [hlhs, hrhs] at hadd
      exact hadd
    · rw [ite_eq_right hb] at hmul ⊢
      rw [Nat.add_zero] at hmul
      rw [Nat.add_zero, Nat.mul_mod_mod, ← Nat.mul_assoc, ← hmul]

-- ============================================================================
-- Section 5a: Auto-Generated Pure-Kernel HubGraph Cascade Certificates
-- ============================================================================

private def pb_s0_row (_u : Nat) : Nat := 536870912
private def pb_s0_map (_u : Nat) : Nat := 6923158531473410049
private def pb_s0_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 2 then (if Nat.ble u 0 then [(1, 1, 0), (0, 1, 1)] else (if Nat.ble u 1 then [(3, 1, 0), (2, 1, 1)] else [(4, 1, 0)])) else (if Nat.ble u 3 then [(5, 1, 1)] else (if Nat.ble u 4 then [(0, 1, 0)] else [(2, 1, 0), (1, 1, 1)])))
private def pb_s0_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 2 then (if Nat.ble u 0 then [(0, 1, 1), (4, 1, 0)] else (if Nat.ble u 1 then [(0, 1, 0), (5, 1, 1)] else [(1, 1, 1), (5, 1, 0)])) else (if Nat.ble u 3 then [(1, 1, 0)] else (if Nat.ble u 4 then [(2, 1, 0)] else [(3, 1, 1)])))
private def GB_1 : HubGraph := ⟨6, pb_s0_out, pb_s0_in⟩
private theorem pb_s0_peel_ok : checkAllHubsPeel G0 11 10 7 6 pb_s0_row = true := rfl
private theorem pb_s0_lift_ok : checkLiftDirect G0 GB_1 11 10 7 pb_s0_row pb_s0_map = true := rfl

private def pb_s1_row (u : Nat) : Nat := (if Nat.ble u 2 then (if Nat.ble u 0 then 68719476736 else (if Nat.ble u 1 then 30856655732736 else 291608145128652800)) else (if Nat.ble u 3 then 216181646926284041 else (if Nat.ble u 4 then 216186045509730304 else 1688918590357515)))
private def pb_s1_map (u : Nat) : Nat := (if Nat.ble u 2 then (if Nat.ble u 0 then 9679677615796584774109185 else (if Nat.ble u 1 then 15730202754438800017991689 else 19599665595496283150)) else (if Nat.ble u 3 then 24792424057076289896448 else (if Nat.ble u 4 then 29514790517961052412950 else 35058881050656061872171008)))
private def pb_s1_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 13 then (if Nat.ble u 6 then (if Nat.ble u 2 then (if Nat.ble u 0 then [(9, 1, 0), (0, 1, 1)] else (if Nat.ble u 1 then [(10, 1, 0), (2, 1, 1)] else [(4, 1, 1)])) else (if Nat.ble u 4 then (if Nat.ble u 3 then [(11, 1, 0), (5, 1, 1)] else [(7, 1, 1)]) else (if Nat.ble u 5 then [(8, 1, 0)] else [(1, 1, 1)]))) else (if Nat.ble u 9 then (if Nat.ble u 7 then [(3, 1, 1)] else (if Nat.ble u 8 then [(13, 1, 1)] else [(18, 1, 0)])) else (if Nat.ble u 11 then (if Nat.ble u 10 then [(20, 1, 0), (16, 1, 1)] else [(17, 1, 0), (14, 1, 1)]) else (if Nat.ble u 12 then [(19, 1, 0), (15, 1, 1)] else [(22, 1, 0)])))) else (if Nat.ble u 20 then (if Nat.ble u 16 then (if Nat.ble u 14 then [(23, 1, 0)] else (if Nat.ble u 15 then [(24, 1, 0)] else [(21, 1, 0)])) else (if Nat.ble u 18 then (if Nat.ble u 17 then [(26, 1, 1)] else [(27, 1, 1)]) else (if Nat.ble u 19 then [(28, 1, 1)] else [(25, 1, 1)]))) else (if Nat.ble u 24 then (if Nat.ble u 22 then (if Nat.ble u 21 then [(1, 1, 0)] else [(3, 1, 0)]) else (if Nat.ble u 23 then [(6, 1, 0)] else [(2, 1, 0)])) else (if Nat.ble u 26 then (if Nat.ble u 25 then [(15, 1, 0)] else [(12, 1, 1)]) else (if Nat.ble u 27 then [(13, 1, 0)] else [(10, 1, 1)])))))
private def pb_s1_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 13 then (if Nat.ble u 6 then (if Nat.ble u 2 then (if Nat.ble u 0 then [(0, 1, 1)] else (if Nat.ble u 1 then [(6, 1, 1), (21, 1, 0)] else [(1, 1, 1), (24, 1, 0)])) else (if Nat.ble u 4 then (if Nat.ble u 3 then [(7, 1, 1), (22, 1, 0)] else [(2, 1, 1)]) else (if Nat.ble u 5 then [(3, 1, 1)] else [(23, 1, 0)]))) else (if Nat.ble u 9 then (if Nat.ble u 7 then [(4, 1, 1)] else (if Nat.ble u 8 then [(5, 1, 0)] else [(0, 1, 0)])) else (if Nat.ble u 11 then (if Nat.ble u 10 then [(1, 1, 0), (28, 1, 1)] else [(3, 1, 0)]) else (if Nat.ble u 12 then [(26, 1, 1)] else [(8, 1, 1), (27, 1, 0)])))) else (if Nat.ble u 20 then (if Nat.ble u 16 then (if Nat.ble u 14 then [(11, 1, 1)] else (if Nat.ble u 15 then [(12, 1, 1), (25, 1, 0)] else [(10, 1, 1)])) else (if Nat.ble u 18 then (if Nat.ble u 17 then [(11, 1, 0)] else [(9, 1, 0)]) else (if Nat.ble u 19 then [(12, 1, 0)] else [(10, 1, 0)]))) else (if Nat.ble u 24 then (if Nat.ble u 22 then (if Nat.ble u 21 then [(16, 1, 0)] else [(13, 1, 0)]) else (if Nat.ble u 23 then [(14, 1, 0)] else [(15, 1, 0)])) else (if Nat.ble u 26 then (if Nat.ble u 25 then [(20, 1, 1)] else [(17, 1, 1)]) else (if Nat.ble u 27 then [(18, 1, 1)] else [(19, 1, 1)])))))
private def GB_2 : HubGraph := ⟨29, pb_s1_out, pb_s1_in⟩
private theorem pb_s1_prev_inout : checkInOutConsistent GB_1 = true := rfl
private theorem pb_s1_peel_ok : checkAllHubsPeel GB_1 13 12 9 7 pb_s1_row = true := rfl
private theorem pb_s1_lift_ok : checkLiftDirect GB_1 GB_2 13 12 9 pb_s1_row pb_s1_map = true := rfl

private def pb_s2_row (u : Nat) : Nat := (if Nat.ble u 13 then (if Nat.ble u 6 then (if Nat.ble u 2 then (if Nat.ble u 0 then 251918210267467473792123520 else (if Nat.ble u 1 then 270810009423818844746548224 else 78922651447319240705671168)) else (if Nat.ble u 4 then (if Nat.ble u 3 then 541607344924501159522324352 else 77836433369282790079596160) else (if Nat.ble u 5 then 77851781780910672330638080 else 58032073495396419771991936))) else (if Nat.ble u 9 then (if Nat.ble u 7 then 77831711002905369347605120 else (if Nat.ble u 8 then 59845443778026878745526282 else 59089893531445694667244301)) else (if Nat.ble u 11 then (if Nat.ble u 10 then 77384442743166001639063568 else 61507819966449043171180544) else (if Nat.ble u 12 then 77831712443956095027970708 else 136047995340627034486342408)))) else (if Nat.ble u 20 then (if Nat.ble u 16 then (if Nat.ble u 14 then 469903928930565938479884 else (if Nat.ble u 15 then 174698192650746569590686476 else 453375718297764565615372)) else (if Nat.ble u 18 then (if Nat.ble u 17 then 59543239993242796989693976 else 59240980868236188902967178) else (if Nat.ble u 19 then 59089791353790507329341716 else 59240980868196849150134026))) else (if Nat.ble u 24 then (if Nat.ble u 22 then (if Nat.ble u 21 then 59240906937113677802849546 else 59241027489468512920191773) else (if Nat.ble u 23 then 60752322466048999426180365 else 59240981516723818711975168)) else (if Nat.ble u 26 then (if Nat.ble u 25 then 467542961861428970193672 else 77831711002799925478033046) else (if Nat.ble u 27 then 213234944934770852413768456 else 77831711002799955543064594)))))
private def pb_s2_map (u : Nat) : Nat := (if Nat.ble u 13 then (if Nat.ble u 6 then (if Nat.ble u 2 then (if Nat.ble u 0 then 1 else (if Nat.ble u 1 then 7788451477502437874200718619967490 else 8199)) else (if Nat.ble u 4 then (if Nat.ble u 3 then 14278816373060034174605156652417033 else 13631500) else (if Nat.ble u 5 then 14 else 20769187434139310514121985316880399))) else (if Nat.ble u 9 then (if Nat.ble u 7 then 19791209299985 else (if Nat.ble u 8 then 19456 else 0)) else (if Nat.ble u 11 then (if Nat.ble u 10 then 31153781151208992313147381905379328 else 31128880624384895001) else (if Nat.ble u 12 then 30786325577728 else 30408704)))) else (if Nat.ble u 20 then (if Nat.ble u 16 then (if Nat.ble u 14 then 41206067869332392060018018868722139136 else (if Nat.ble u 15 then 38685626227668133590597632 else 47852252216027979412566143938134540288)) else (if Nat.ble u 18 then (if Nat.ble u 17 then 37888 else 0) else (if Nat.ble u 19 then 47041721492844450446166720512 else 44963938679667032064))) else (if Nat.ble u 24 then (if Nat.ble u 22 then (if Nat.ble u 21 then 53282196573741372122645659648 else 49539595901075456) else (if Nat.ble u 23 then 55610587752938437844402176 else 47)) else (if Nat.ble u 26 then (if Nat.ble u 25 then 63802943797675961899382738893456539648 else 51380224) else (if Nat.ble u 27 then 0 else 51200)))))
private def pb_s2_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 24 then (if Nat.ble u 11 then (if Nat.ble u 5 then (if Nat.ble u 2 then (if Nat.ble u 0 then [(0, 1, 1)] else (if Nat.ble u 1 then [(19, 1, 0), (6, 1, 1)] else [(21, 1, 0)])) else (if Nat.ble u 3 then [(23, 1, 0)] else (if Nat.ble u 4 then [(20, 1, 0), (7, 1, 1)] else [(22, 1, 0)]))) else (if Nat.ble u 8 then (if Nat.ble u 6 then [(11, 1, 1)] else (if Nat.ble u 7 then [(12, 1, 1)] else [(25, 1, 0), (13, 1, 1)])) else (if Nat.ble u 9 then [(24, 1, 0)] else (if Nat.ble u 10 then [(26, 1, 0)] else [(16, 1, 1)])))) else (if Nat.ble u 17 then (if Nat.ble u 14 then (if Nat.ble u 12 then [(17, 1, 1)] else (if Nat.ble u 13 then [(18, 1, 0)] else [(1, 1, 1)])) else (if Nat.ble u 15 then [(3, 1, 1)] else (if Nat.ble u 16 then [(8, 1, 1)] else [(9, 1, 1)]))) else (if Nat.ble u 20 then (if Nat.ble u 18 then [(28, 1, 1)] else (if Nat.ble u 19 then [(32, 1, 1)] else [(33, 1, 1)])) else (if Nat.ble u 22 then (if Nat.ble u 21 then [(34, 1, 1)] else [(35, 1, 1)]) else (if Nat.ble u 23 then [(38, 1, 0)] else [(36, 1, 0)]))))) else (if Nat.ble u 36 then (if Nat.ble u 30 then (if Nat.ble u 27 then (if Nat.ble u 25 then [(29, 1, 1)] else (if Nat.ble u 26 then [(30, 1, 1)] else [(37, 1, 0), (31, 1, 1)])) else (if Nat.ble u 28 then [(43, 1, 0)] else (if Nat.ble u 29 then [(44, 1, 0)] else [(45, 1, 0)]))) else (if Nat.ble u 33 then (if Nat.ble u 31 then [(46, 1, 0)] else (if Nat.ble u 32 then [(40, 1, 0)] else [(42, 1, 0)])) else (if Nat.ble u 34 then [(39, 1, 0)] else (if Nat.ble u 35 then [(41, 1, 0)] else [(48, 1, 1)])))) else (if Nat.ble u 42 then (if Nat.ble u 39 then (if Nat.ble u 37 then [(49, 1, 1)] else (if Nat.ble u 38 then [(47, 1, 1)] else [(4, 1, 0)])) else (if Nat.ble u 40 then [(5, 1, 0)] else (if Nat.ble u 41 then [(1, 1, 0)] else [(2, 1, 0)]))) else (if Nat.ble u 45 then (if Nat.ble u 43 then [(10, 1, 0)] else (if Nat.ble u 44 then [(15, 1, 0)] else [(14, 1, 0)])) else (if Nat.ble u 47 then (if Nat.ble u 46 then [(7, 1, 0)] else [(31, 1, 0)]) else (if Nat.ble u 48 then [(27, 1, 1)] else [(20, 1, 1)]))))))
private def pb_s2_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 24 then (if Nat.ble u 11 then (if Nat.ble u 5 then (if Nat.ble u 2 then (if Nat.ble u 0 then [(0, 1, 1)] else (if Nat.ble u 1 then [(14, 1, 1), (41, 1, 0)] else [(42, 1, 0)])) else (if Nat.ble u 3 then [(15, 1, 1)] else (if Nat.ble u 4 then [(39, 1, 0)] else [(40, 1, 0)]))) else (if Nat.ble u 8 then (if Nat.ble u 6 then [(1, 1, 1)] else (if Nat.ble u 7 then [(4, 1, 1), (46, 1, 0)] else [(16, 1, 1)])) else (if Nat.ble u 9 then [(17, 1, 1)] else (if Nat.ble u 10 then [(43, 1, 0)] else [(6, 1, 1)])))) else (if Nat.ble u 17 then (if Nat.ble u 14 then (if Nat.ble u 12 then [(7, 1, 1)] else (if Nat.ble u 13 then [(8, 1, 1)] else [(45, 1, 0)])) else (if Nat.ble u 15 then [(44, 1, 0)] else (if Nat.ble u 16 then [(11, 1, 1)] else [(12, 1, 1)]))) else (if Nat.ble u 20 then (if Nat.ble u 18 then [(13, 1, 0)] else (if Nat.ble u 19 then [(1, 1, 0)] else [(4, 1, 0), (49, 1, 1)])) else (if Nat.ble u 22 then (if Nat.ble u 21 then [(2, 1, 0)] else [(5, 1, 0)]) else (if Nat.ble u 23 then [(3, 1, 0)] else [(9, 1, 0)]))))) else (if Nat.ble u 36 then (if Nat.ble u 30 then (if Nat.ble u 27 then (if Nat.ble u 25 then [(8, 1, 0)] else (if Nat.ble u 26 then [(10, 1, 0)] else [(48, 1, 1)])) else (if Nat.ble u 28 then [(18, 1, 1)] else (if Nat.ble u 29 then [(25, 1, 1)] else [(26, 1, 1)]))) else (if Nat.ble u 33 then (if Nat.ble u 31 then [(27, 1, 1), (47, 1, 0)] else (if Nat.ble u 32 then [(19, 1, 1)] else [(20, 1, 1)])) else (if Nat.ble u 34 then [(21, 1, 1)] else (if Nat.ble u 35 then [(22, 1, 1)] else [(24, 1, 0)])))) else (if Nat.ble u 42 then (if Nat.ble u 39 then (if Nat.ble u 37 then [(27, 1, 0)] else (if Nat.ble u 38 then [(23, 1, 0)] else [(34, 1, 0)])) else (if Nat.ble u 40 then [(32, 1, 0)] else (if Nat.ble u 41 then [(35, 1, 0)] else [(33, 1, 0)]))) else (if Nat.ble u 45 then (if Nat.ble u 43 then [(28, 1, 0)] else (if Nat.ble u 44 then [(29, 1, 0)] else [(30, 1, 0)])) else (if Nat.ble u 47 then (if Nat.ble u 46 then [(31, 1, 0)] else [(38, 1, 1)]) else (if Nat.ble u 48 then [(36, 1, 1)] else [(37, 1, 1)]))))))
private def GB_3 : HubGraph := ⟨50, pb_s2_out, pb_s2_in⟩
private theorem pb_s2_prev_inout : checkInOutConsistent GB_2 = true := rfl
private theorem pb_s2_peel_ok : checkAllHubsPeel GB_2 17 16 13 9 pb_s2_row = true := rfl
private theorem pb_s2_lift_ok : checkLiftDirect GB_2 GB_3 17 16 13 pb_s2_row pb_s2_map = true := rfl

private def pb_s3_row (u : Nat) : Nat := (if Nat.ble u 24 then (if Nat.ble u 11 then (if Nat.ble u 5 then (if Nat.ble u 2 then (if Nat.ble u 0 then 1275252790953658457584228729856 else (if Nat.ble u 1 then 3189074861622625496751422047375 else 960700411586828277693244884248)) else (if Nat.ble u 3 then 5395078573805719077735542997900 else (if Nat.ble u 4 then 970605443058388090768974939277 else 960700411586828277693225960607))) else (if Nat.ble u 8 then (if Nat.ble u 6 then 1275446219084797453492467893265 else (if Nat.ble u 7 then 1312357471594333443577379652623 else 2225990755356493562810625935632)) else (if Nat.ble u 9 then 2226648412210623967726194280085 else (if Nat.ble u 10 then 960700411586828277693223748776 else 1275581619957185416110431896595)))) else (if Nat.ble u 17 then (if Nat.ble u 14 then (if Nat.ble u 12 then 1275446232071310840514778075153 else (if Nat.ble u 13 then 2225990787232465631990841083150 else 970607860863913274249220031629)) else (if Nat.ble u 15 then 960700411540718736373727839374 else (if Nat.ble u 16 then 2226687094202844742732176524946 else 4444398635517937565987372501907))) else (if Nat.ble u 20 then (if Nat.ble u 18 then 960700415082489121005644776971 else (if Nat.ble u 19 then 960700415082499808258397980169 else 5080700264335445518721304987163)) else (if Nat.ble u 22 then (if Nat.ble u 21 then 960700411540722677092121168649 else 960700411540719862101835894921) else (if Nat.ble u 23 then 960700578142480523615069979911 else 960700416484438992643936373642))))) else (if Nat.ble u 36 then (if Nat.ble u 30 then (if Nat.ble u 27 then (if Nat.ble u 25 then 960700416263080737428088358411 else (if Nat.ble u 26 then 960700411540717047248989573897 else 11416670360357215125538680754068)) else (if Nat.ble u 28 then 2859796700814683039490369553165 else (if Nat.ble u 29 then 2859796709078824384505269355917 else 3176690013961584659375411757963))) else (if Nat.ble u 33 then (if Nat.ble u 31 then 2228718537116253598217329460498 else (if Nat.ble u 32 then 7613486451670543295098443170571 else 6028923201468266891662604796700)) else (if Nat.ble u 34 then 6345816526338074370291282543499 else (if Nat.ble u 35 then 6028903863294509192025582650251 else 1049835418915271182434074461208)))) else (if Nat.ble u 42 then (if Nat.ble u 39 then (if Nat.ble u 37 then 1000315282613640155331649700887 else (if Nat.ble u 38 then 960700411540716484780072633486 else 960700426971412853103031436935)) else (if Nat.ble u 40 then 960700582975527470926961739399 else (if Nat.ble u 41 then 960700426971412853755866220167 else 960700430651538282270339271948))) else (if Nat.ble u 45 then (if Nat.ble u 43 then 960700570108923479514549487495 else (if Nat.ble u 44 then 960700418753388354727429096711 else 960700415165496646478405617287)) else (if Nat.ble u 47 then (if Nat.ble u 46 then 960700415183943438964984399882 else 4127427980661039400543039161228) else (if Nat.ble u 48 then 6028903878614550481807136097174 else 1275388194187237498337513017369))))))
private def pb_s3_map (u : Nat) : Nat := (if Nat.ble u 24 then (if Nat.ble u 11 then (if Nat.ble u 5 then (if Nat.ble u 2 then (if Nat.ble u 0 then 1 else (if Nat.ble u 1 then 0 else 0)) else (if Nat.ble u 3 then 0 else (if Nat.ble u 4 then 0 else 0))) else (if Nat.ble u 8 then (if Nat.ble u 6 then 0 else (if Nat.ble u 7 then 0 else 0)) else (if Nat.ble u 9 then 0 else (if Nat.ble u 10 then 0 else 0)))) else (if Nat.ble u 17 then (if Nat.ble u 14 then (if Nat.ble u 12 then 0 else (if Nat.ble u 13 then 0 else 0)) else (if Nat.ble u 15 then 0 else (if Nat.ble u 16 then 0 else 0))) else (if Nat.ble u 20 then (if Nat.ble u 18 then 0 else (if Nat.ble u 19 then 0 else 0)) else (if Nat.ble u 22 then (if Nat.ble u 21 then 0 else 0) else (if Nat.ble u 23 then 0 else 0))))) else (if Nat.ble u 36 then (if Nat.ble u 30 then (if Nat.ble u 27 then (if Nat.ble u 25 then 0 else (if Nat.ble u 26 then 0 else 0)) else (if Nat.ble u 28 then 0 else (if Nat.ble u 29 then 0 else 0))) else (if Nat.ble u 33 then (if Nat.ble u 31 then 0 else (if Nat.ble u 32 then 0 else 0)) else (if Nat.ble u 34 then 0 else (if Nat.ble u 35 then 0 else 0)))) else (if Nat.ble u 42 then (if Nat.ble u 39 then (if Nat.ble u 37 then 0 else (if Nat.ble u 38 then 0 else 0)) else (if Nat.ble u 40 then 0 else (if Nat.ble u 41 then 0 else 0))) else (if Nat.ble u 45 then (if Nat.ble u 43 then 0 else (if Nat.ble u 44 then 0 else 0)) else (if Nat.ble u 47 then (if Nat.ble u 46 then 0 else 0) else (if Nat.ble u 48 then 0 else 0))))))
private def pb_s3_out (_u : Nat) : List (Nat × Nat × Nat) := [(0, 1, 1)]
private def pb_s3_in (_u : Nat) : List (Nat × Nat × Nat) := [(0, 1, 1)]
private def GB_4 : HubGraph := ⟨1, pb_s3_out, pb_s3_in⟩
private theorem pb_s3_prev_inout : checkInOutConsistent GB_3 = true := rfl
private theorem pb_s3_peel_ok : checkAllHubsPeel GB_3 19 18 15 10 pb_s3_row = true := rfl
private theorem pb_s3_lift_ok : checkLiftDirect GB_3 GB_4 19 18 15 pb_s3_row pb_s3_map = true := rfl

private def pb_final_bitPer (_u : Nat) : Nat := 1
private def pb_final_bitWord (_u : Nat) : Nat := 1
private def pb_final_bitPhase (_u : Nat) : Nat := 0
private def pb_final_denom (_u : Nat) : Nat := 1
private theorem pb_final_cycles_ok : checkFinalCycles GB_4 pb_final_bitPer pb_final_bitWord pb_final_bitPhase pb_final_denom [1] = true := rfl
private theorem pb_final_expanded_eq : expandedCoreSize GB_4 = 1 := rfl

private def pd_s0_row (_u : Nat) : Nat := 68719476736
private def pd_s0_map (_u : Nat) : Nat := 9679677615796584774109185
private def pd_s0_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then [(1, 1, 0), (0, 1, 1)] else [(3, 1, 0), (2, 1, 1)]) else (if Nat.ble u 2 then [(4, 1, 1)] else [(6, 1, 0), (5, 1, 1)])) else (if Nat.ble u 5 then (if Nat.ble u 4 then [(7, 1, 1)] else [(0, 1, 0)]) else (if Nat.ble u 6 then [(2, 1, 0), (1, 1, 1)] else [(4, 1, 0), (3, 1, 1)])))
private def pd_s0_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then [(0, 1, 1), (5, 1, 0)] else [(0, 1, 0), (6, 1, 1)]) else (if Nat.ble u 2 then [(1, 1, 1), (6, 1, 0)] else [(1, 1, 0), (7, 1, 1)])) else (if Nat.ble u 5 then (if Nat.ble u 4 then [(2, 1, 1), (7, 1, 0)] else [(3, 1, 1)]) else (if Nat.ble u 6 then [(3, 1, 0)] else [(4, 1, 1)])))
private def GD_p1 : HubGraph := ⟨8, pd_s0_out, pd_s0_in⟩
private theorem pd_s0_peel_ok : checkAllHubsPeel G0 13 12 9 7 pd_s0_row = true := rfl
private theorem pd_s0_lift_ok : checkLiftDirect G0 GD_p1 13 12 9 pd_s0_row pd_s0_map = true := rfl

private def pd_s1_row (u : Nat) : Nat := (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then 1125899906842624 else 1152288202686464) else (if Nat.ble u 2 then 77371252600603744533479424 else 1125899915231232)) else (if Nat.ble u 5 then (if Nat.ble u 4 then 77371252600603743442960384 else 453374853606292513095680) else (if Nat.ble u 6 then 58031981117490252543426560 else 77824627308933763592880128)))
private def pd_s1_map (u : Nat) : Nat := (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then 15965027453437095301320709496336549889 else 29270300842330083024716016804806277133) else (if Nat.ble u 2 then 37679679865564951464628825957097495 else 53219792942337460981703477988692098078)) else (if Nat.ble u 5 then (if Nat.ble u 4 then 63666541929044439925484263073425449 else 75766066748240308456503147725108333618) else (if Nat.ble u 6 then 85672978709298534579734979784272954 else 95073884477712101007581821079619)))
private def pd_s1_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 36 then (if Nat.ble u 17 then (if Nat.ble u 8 then (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then [(13, 1, 0), (0, 1, 1)] else [(2, 1, 1)]) else (if Nat.ble u 2 then [(16, 1, 0), (4, 1, 1)] else [(6, 1, 1)])) else (if Nat.ble u 5 then (if Nat.ble u 4 then [(18, 1, 0), (7, 1, 1)] else [(20, 1, 0), (9, 1, 1)]) else (if Nat.ble u 6 then [(11, 1, 1)] else (if Nat.ble u 7 then [(12, 1, 0)] else [(14, 1, 0), (1, 1, 1)])))) else (if Nat.ble u 12 then (if Nat.ble u 10 then (if Nat.ble u 9 then [(15, 1, 0), (3, 1, 1)] else [(5, 1, 1)]) else (if Nat.ble u 11 then [(17, 1, 0)] else [(30, 1, 0), (22, 1, 1)])) else (if Nat.ble u 14 then (if Nat.ble u 13 then [(24, 1, 1)] else [(33, 1, 0)]) else (if Nat.ble u 15 then [(36, 1, 0)] else (if Nat.ble u 16 then [(38, 1, 0), (27, 1, 1)] else [(29, 1, 0)]))))) else (if Nat.ble u 26 then (if Nat.ble u 21 then (if Nat.ble u 19 then (if Nat.ble u 18 then [(31, 1, 0), (23, 1, 1)] else [(32, 1, 0)]) else (if Nat.ble u 20 then [(34, 1, 0), (25, 1, 1)] else [(35, 1, 0)])) else (if Nat.ble u 23 then (if Nat.ble u 22 then [(40, 1, 1)] else [(42, 1, 1)]) else (if Nat.ble u 24 then [(44, 1, 1)] else (if Nat.ble u 25 then [(47, 1, 1)] else [(41, 1, 1)])))) else (if Nat.ble u 31 then (if Nat.ble u 28 then (if Nat.ble u 27 then [(43, 1, 1)] else [(45, 1, 1)]) else (if Nat.ble u 29 then [(58, 1, 0), (49, 1, 1)] else (if Nat.ble u 30 then [(51, 1, 1)] else [(61, 1, 0), (52, 1, 1)]))) else (if Nat.ble u 33 then (if Nat.ble u 32 then [(64, 1, 0), (54, 1, 1)] else [(65, 1, 0), (55, 1, 1)]) else (if Nat.ble u 34 then [(56, 1, 1)] else (if Nat.ble u 35 then [(57, 1, 0)] else [(59, 1, 0), (50, 1, 1)])))))) else (if Nat.ble u 55 then (if Nat.ble u 45 then (if Nat.ble u 40 then (if Nat.ble u 38 then (if Nat.ble u 37 then [(60, 1, 0)] else [(62, 1, 0), (53, 1, 1)]) else (if Nat.ble u 39 then [(63, 1, 0)] else [(66, 1, 1)])) else (if Nat.ble u 42 then (if Nat.ble u 41 then [(68, 1, 1)] else [(70, 1, 1)]) else (if Nat.ble u 43 then [(72, 1, 1)] else (if Nat.ble u 44 then [(73, 1, 1)] else [(74, 1, 1)])))) else (if Nat.ble u 50 then (if Nat.ble u 47 then (if Nat.ble u 46 then [(67, 1, 1)] else [(69, 1, 1)]) else (if Nat.ble u 48 then [(71, 1, 1)] else (if Nat.ble u 49 then [(1, 1, 0)] else [(3, 1, 0)]))) else (if Nat.ble u 52 then (if Nat.ble u 51 then [(5, 1, 0)] else [(8, 1, 0)]) else (if Nat.ble u 53 then [(10, 1, 0)] else (if Nat.ble u 54 then [(0, 1, 0)] else [(4, 1, 0)]))))) else (if Nat.ble u 64 then (if Nat.ble u 59 then (if Nat.ble u 57 then (if Nat.ble u 56 then [(7, 1, 0)] else [(23, 1, 0), (12, 1, 1)]) else (if Nat.ble u 58 then [(14, 1, 1)] else [(25, 1, 0), (15, 1, 1)])) else (if Nat.ble u 61 then (if Nat.ble u 60 then [(26, 1, 0), (17, 1, 1)] else [(28, 1, 0), (19, 1, 1)]) else (if Nat.ble u 62 then [(21, 1, 1)] else (if Nat.ble u 63 then [(22, 1, 0)] else [(24, 1, 0), (13, 1, 1)])))) else (if Nat.ble u 69 then (if Nat.ble u 66 then (if Nat.ble u 65 then [(16, 1, 1)] else [(41, 1, 0), (29, 1, 1)]) else (if Nat.ble u 67 then [(43, 1, 0), (31, 1, 1)] else (if Nat.ble u 68 then [(45, 1, 0), (32, 1, 1)] else [(34, 1, 1)]))) else (if Nat.ble u 71 then (if Nat.ble u 70 then [(46, 1, 0), (35, 1, 1)] else [(48, 1, 0), (37, 1, 1)]) else (if Nat.ble u 72 then [(39, 1, 1)] else (if Nat.ble u 73 then [(40, 1, 0)] else [(44, 1, 0)])))))))
private def pd_s1_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 36 then (if Nat.ble u 17 then (if Nat.ble u 8 then (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then [(0, 1, 1), (54, 1, 0)] else [(8, 1, 1), (49, 1, 0)]) else (if Nat.ble u 2 then [(1, 1, 1)] else [(9, 1, 1), (50, 1, 0)])) else (if Nat.ble u 5 then (if Nat.ble u 4 then [(2, 1, 1), (55, 1, 0)] else [(10, 1, 1), (51, 1, 0)]) else (if Nat.ble u 6 then [(3, 1, 1)] else (if Nat.ble u 7 then [(4, 1, 1), (56, 1, 0)] else [(52, 1, 0)])))) else (if Nat.ble u 12 then (if Nat.ble u 10 then (if Nat.ble u 9 then [(5, 1, 1)] else [(53, 1, 0)]) else (if Nat.ble u 11 then [(6, 1, 1)] else [(7, 1, 0), (57, 1, 1)])) else (if Nat.ble u 14 then (if Nat.ble u 13 then [(0, 1, 0), (64, 1, 1)] else [(8, 1, 0), (58, 1, 1)]) else (if Nat.ble u 15 then [(9, 1, 0), (59, 1, 1)] else (if Nat.ble u 16 then [(2, 1, 0), (65, 1, 1)] else [(11, 1, 0), (60, 1, 1)]))))) else (if Nat.ble u 26 then (if Nat.ble u 21 then (if Nat.ble u 19 then (if Nat.ble u 18 then [(4, 1, 0)] else [(61, 1, 1)]) else (if Nat.ble u 20 then [(5, 1, 0)] else [(62, 1, 1)])) else (if Nat.ble u 23 then (if Nat.ble u 22 then [(12, 1, 1), (63, 1, 0)] else [(18, 1, 1), (57, 1, 0)]) else (if Nat.ble u 24 then [(13, 1, 1), (64, 1, 0)] else (if Nat.ble u 25 then [(20, 1, 1), (59, 1, 0)] else [(60, 1, 0)])))) else (if Nat.ble u 31 then (if Nat.ble u 28 then (if Nat.ble u 27 then [(16, 1, 1)] else [(61, 1, 0)]) else (if Nat.ble u 29 then [(17, 1, 0), (66, 1, 1)] else (if Nat.ble u 30 then [(12, 1, 0)] else [(18, 1, 0), (67, 1, 1)]))) else (if Nat.ble u 33 then (if Nat.ble u 32 then [(19, 1, 0), (68, 1, 1)] else [(14, 1, 0)]) else (if Nat.ble u 34 then [(20, 1, 0), (69, 1, 1)] else (if Nat.ble u 35 then [(21, 1, 0), (70, 1, 1)] else [(15, 1, 0)])))))) else (if Nat.ble u 55 then (if Nat.ble u 45 then (if Nat.ble u 40 then (if Nat.ble u 38 then (if Nat.ble u 37 then [(71, 1, 1)] else [(16, 1, 0)]) else (if Nat.ble u 39 then [(72, 1, 1)] else [(22, 1, 1), (73, 1, 0)])) else (if Nat.ble u 42 then (if Nat.ble u 41 then [(26, 1, 1), (66, 1, 0)] else [(23, 1, 1)]) else (if Nat.ble u 43 then [(27, 1, 1), (67, 1, 0)] else (if Nat.ble u 44 then [(24, 1, 1), (74, 1, 0)] else [(28, 1, 1), (68, 1, 0)])))) else (if Nat.ble u 50 then (if Nat.ble u 47 then (if Nat.ble u 46 then [(70, 1, 0)] else [(25, 1, 1)]) else (if Nat.ble u 48 then [(71, 1, 0)] else (if Nat.ble u 49 then [(29, 1, 1)] else [(36, 1, 1)]))) else (if Nat.ble u 52 then (if Nat.ble u 51 then [(30, 1, 1)] else [(31, 1, 1)]) else (if Nat.ble u 53 then [(38, 1, 1)] else (if Nat.ble u 54 then [(32, 1, 1)] else [(33, 1, 1)]))))) else (if Nat.ble u 64 then (if Nat.ble u 59 then (if Nat.ble u 57 then (if Nat.ble u 56 then [(34, 1, 1)] else [(35, 1, 0)]) else (if Nat.ble u 58 then [(29, 1, 0)] else [(36, 1, 0)])) else (if Nat.ble u 61 then (if Nat.ble u 60 then [(37, 1, 0)] else [(31, 1, 0)]) else (if Nat.ble u 62 then [(38, 1, 0)] else (if Nat.ble u 63 then [(39, 1, 0)] else [(32, 1, 0)])))) else (if Nat.ble u 69 then (if Nat.ble u 66 then (if Nat.ble u 65 then [(33, 1, 0)] else [(40, 1, 1)]) else (if Nat.ble u 67 then [(46, 1, 1)] else (if Nat.ble u 68 then [(41, 1, 1)] else [(47, 1, 1)]))) else (if Nat.ble u 71 then (if Nat.ble u 70 then [(42, 1, 1)] else [(48, 1, 1)]) else (if Nat.ble u 72 then [(43, 1, 1)] else (if Nat.ble u 73 then [(44, 1, 1)] else [(45, 1, 1)])))))))
private def GD_p2 : HubGraph := ⟨75, pd_s1_out, pd_s1_in⟩
private theorem pd_s1_prev_inout : checkInOutConsistent GD_p1 = true := rfl
private theorem pd_s1_peel_ok : checkAllHubsPeel GD_p1 17 16 13 9 pd_s1_row = true := rfl
private theorem pd_s1_lift_ok : checkLiftDirect GD_p1 GD_p2 17 16 13 pd_s1_row pd_s1_map = true := rfl

private def pd_s2_row (u : Nat) : Nat := (if Nat.ble u 36 then (if Nat.ble u 17 then (if Nat.ble u 8 then (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then 144115189149597696 else 91607562925708999605394341888) else (if Nat.ble u 2 then 7428093583060707371594547200 else 1315138264251375114717178724365)) else (if Nat.ble u 5 then (if Nat.ble u 4 then 13003323230463870685529094750208 else 20098240635509873388959039497) else (if Nat.ble u 6 then 7621521732635703854644592655 else (if Nat.ble u 7 then 9904427008793192171166498832 else 950795978610657668512354402304)))) else (if Nat.ble u 12 then (if Nat.ble u 10 then (if Nat.ble u 9 then 7428093583042222966242803723 else 950797036439196632560904962055) else (if Nat.ble u 11 then 7296573819276243395396996431889 else 4236230814434718793593673221888)) else (if Nat.ble u 14 then (if Nat.ble u 13 then 1267650612052739907206047171584 else 11735672479184478588749823868928) else (if Nat.ble u 15 then 6031382142289136390003362891392 else (if Nat.ble u 16 then 19944858172149645023641600000 else 2862640562991173211756626923392))))) else (if Nat.ble u 26 then (if Nat.ble u 21 then (if Nat.ble u 19 then (if Nat.ble u 18 then 950796029376100737061811650560 else 7428093629156764970622386191) else (if Nat.ble u 20 then 970603019239227205789276964096 else 7563493320953603435245077425)) else (if Nat.ble u 23 then (if Nat.ble u 22 then 1267653471445641845503852381184 else 1267650600246820260759562454016) else (if Nat.ble u 24 then 1267882714004186269561106039808 else (if Nat.ble u 25 then 1285351703903537326033274504192 else 1017648222315217413293408879635)))) else (if Nat.ble u 31 then (if Nat.ble u 28 then (if Nat.ble u 27 then 1275078693829718275903885247488 else 950797495689337056827487126528) else (if Nat.ble u 29 then 9903520314427157388411797504 else (if Nat.ble u 30 then 960699516652261765546160160768 else 9903528680025594814550507520))) else (if Nat.ble u 33 then (if Nat.ble u 32 then 9904578124519320187796717568 else 960699544968013918690296725513) else (if Nat.ble u 34 then 2228486419724877885116394766336 else (if Nat.ble u 35 then 2228292977408194486460724805632 else 960699523966395830358985670656)))))) else (if Nat.ble u 55 then (if Nat.ble u 45 then (if Nat.ble u 40 then (if Nat.ble u 38 then (if Nat.ble u 37 then 8564514538227698473829373626763 else 960699499339992491952139403264) else (if Nat.ble u 39 then 3176554594264293873070498889728 else 18590859262859247616)) else (if Nat.ble u 42 then (if Nat.ble u 41 then 7922951651136821457084821372928 else 7428093601485496398194507776) else (if Nat.ble u 43 then 1302313992143419959124603011072 else (if Nat.ble u 44 then 9905182605875871920764846080 else 10040582297672710388348716800)))) else (if Nat.ble u 50 then (if Nat.ble u 47 then (if Nat.ble u 46 then 950795978629108353235446497280 else 1275388210715513380755032081408) else (if Nat.ble u 48 then 1007742295955204571757753238919 else (if Nat.ble u 49 then 7428093583040032156019589120 else 7640874018141953821293676288))) else (if Nat.ble u 52 then (if Nat.ble u 51 then 7428093629156782559855642752 else 7428093583039878223317959808) else (if Nat.ble u 53 then 7640864573408913315212558336 else (if Nat.ble u 54 then 7428093583039878223336833024 else 7428093629156764967669601419))))) else (if Nat.ble u 64 then (if Nat.ble u 59 then (if Nat.ble u 57 then (if Nat.ble u 56 then 7602178984074759819333993728 else 970603029864554531816638251008) else (if Nat.ble u 58 then 960699498943407158033351966720 else 960699505040045963285430124573)) else (if Nat.ble u 61 then (if Nat.ble u 60 then 960699533318899087465150301841 else 960699498924940710711256039437) else (if Nat.ble u 62 then 960700411540710291334152323119 else (if Nat.ble u 63 then 960700415064039513906449743882 else 970603031045143337784282447872)))) else (if Nat.ble u 69 then (if Nat.ble u 66 then (if Nat.ble u 65 then 970603025160628622561448183168 else 7428093583038752324484857856) else (if Nat.ble u 67 then 2859641944142671766048139640832 else (if Nat.ble u 68 then 7428093832069797628801449984 else 1275078720983325042402729758336))) else (if Nat.ble u 71 then (if Nat.ble u 70 then 7428093583041567074262450176 else 4127292564440972885848666359945) else (if Nat.ble u 72 then 4444398622531433497704066451072 else (if Nat.ble u 73 then 7428103027772843963709390848 else 7428103027772870661226299392)))))))
private def pd_s2_map (u : Nat) : Nat := (if Nat.ble u 36 then (if Nat.ble u 17 then (if Nat.ble u 8 then (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then 18135703661918450888086323503046645378975745 else 33451148398624091149938632729073241634651150) else (if Nat.ble u 2 then 48782925315579466893137886927652084251650073 else 49438373453763469903929607753728)) else (if Nat.ble u 5 then (if Nat.ble u 4 then 65132232698872924932856298298922804264 else 80840201344745834296987182652161593005099008) else (if Nat.ble u 6 then 86415387644383491360064830300003699794177024 else (if Nat.ble u 7 then 97565851960389468586212149599684797166320640 else 108890460061535332661763921057340367904839)))) else (if Nat.ble u 12 then (if Nat.ble u 10 then (if Nat.ble u 9 then 121260416330725755122848237306094220648465408 else 127946170080164368192068718296528338378752) else (if Nat.ble u 11 then 121318123849967373592842828800 else 142365124647795959501495876219622654051)) else (if Nat.ble u 14 then (if Nat.ble u 13 then 153956647470029920404677364520290556575852 else 160836739608046848009022945855342234738) else (if Nat.ble u 15 then 161147606673935232642340225024122 else (if Nat.ble u 16 then 189556334187681595418049834014849005426705536 else 173311605500109738721104887945))))) else (if Nat.ble u 26 then (if Nat.ble u 21 then (if Nat.ble u 19 then (if Nat.ble u 18 then 202808482800045067198736962353422067185805 else 216038673812070713102506617050997444219918336) else (if Nat.ble u 20 then 209192969484529575128055828540555420 else 229976434860054945845524524308710907921301504)) else (if Nat.ble u 23 then (if Nat.ble u 22 then 235704025341332675086717519220690212880550 else 247966387265948362892778223781068822020270) else (if Nat.ble u 24 then 258614844434258111066662561961168720625847 else (if Nat.ble u 25 then 206158430399 else 0)))) else (if Nat.ble u 31 then (if Nat.ble u 28 then (if Nat.ble u 27 then 260528934365710555817546247565800898753 else 272225893536750771005637418468392019427525) else (if Nat.ble u 29 then 294091356715063145948459380352439390160758985 else (if Nat.ble u 30 then 282980178790404543409721203470062804 else 319179719012615429396167531130462764979679451))) else (if Nat.ble u 33 then (if Nat.ble u 32 then 335905293567889762572655222711352678473243878 else 323220786453214652675184644777560064) else (if Nat.ble u 34 then 299870556514899166751994 else (if Nat.ble u 35 then 348258066074319028483162003656901132543 else 347883889522148669373764178374041863)))))) else (if Nat.ble u 55 then (if Nat.ble u 45 then (if Nat.ble u 40 then (if Nat.ble u 38 then (if Nat.ble u 37 then 302867074940665856 else 359916429019524467594744116883504398) else (if Nat.ble u 39 then 374842651021164940291335719435913944342 else 408780233434810339082798380379947614018498843)) else (if Nat.ble u 42 then (if Nat.ble u 41 then 411061490341127449031345192741904715128102 else 433471146857509384673355623500462270938661167) else (if Nat.ble u 43 then 420036046668033415837957689856399566136 else (if Nat.ble u 44 then 451590519611295940637578071663223835222931773 else 458559073145201727745089495537407947446419781)))) else (if Nat.ble u 50 then (if Nat.ble u 47 then (if Nat.ble u 46 then 458701067187024116750992067588674925440330 else 390840390061721125202) else (if Nat.ble u 48 then 391993311566327971840 else (if Nat.ble u 49 then 486435467214732053511004414079329671606262101 else 492010190942581873060131784390304854050865502))) else (if Nat.ble u 52 then (if Nat.ble u 51 then 501767244160243326384233739727451502551236962 else 515705223201618054526849415094735042515042665) else (if Nat.ble u 53 then 525461308740854444398121608399804407928443251 else (if Nat.ble u 54 then 539399787571954341063485522494258247301983610 else 547762574996778429985682496060707447966269440))))) else (if Nat.ble u 64 then (if Nat.ble u 59 then (if Nat.ble u 57 then (if Nat.ble u 56 then 554731036813952507933991599104957590652584330 else 527018632507001381108882667250008463) else (if Nat.ble u 58 then 536626922691015457471547743361458583 else 539998873287622073834420079579002880)) else (if Nat.ble u 61 then (if Nat.ble u 60 then 541296947502255780274304242321195008 else 552219548722957518030230717293037568) else (if Nat.ble u 62 then 506474287172930025990144 else (if Nat.ble u 63 then 537265977549070051265293498368 else 573749348799656285585053631766778291)))) else (if Nat.ble u 69 then (if Nat.ble u 66 then (if Nat.ble u 65 then 580239173941793531852148865518010811 else 638359438765711773069972311427648006245516736) else (if Nat.ble u 67 then 619420835493300451228160456065998598603 else (if Nat.ble u 68 then 662054003136047475298931127401710538819326419 else 634041753989404871375115967753724363228))) else (if Nat.ble u 71 then (if Nat.ble u 70 then 677385780081559774423895794996838473535028702 else 647334033947254030104154038356527808512) else (if Nat.ble u 72 then 623684095312855501686094804550120 else (if Nat.ble u 73 then 696898950738852486340151912699795420634135021 else 703867940259533291186160812045500565586172405)))))))
private def pd_s2_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 251 then (if Nat.ble u 125 then (if Nat.ble u 62 then (if Nat.ble u 30 then (if Nat.ble u 14 then (if Nat.ble u 6 then (if Nat.ble u 2 then (if Nat.ble u 0 then [(0, 1, 1)] else (if Nat.ble u 1 then [(108, 1, 0), (2, 1, 1)] else [(109, 1, 0)])) else (if Nat.ble u 4 then (if Nat.ble u 3 then [(5, 1, 1)] else [(110, 1, 0), (8, 1, 1)]) else (if Nat.ble u 5 then [(112, 1, 0), (10, 1, 1)] else [(12, 1, 1)]))) else (if Nat.ble u 10 then (if Nat.ble u 8 then (if Nat.ble u 7 then [(107, 1, 0)] else [(1, 1, 1)]) else (if Nat.ble u 9 then [(3, 1, 1)] else [(4, 1, 1)])) else (if Nat.ble u 12 then (if Nat.ble u 11 then [(6, 1, 1)] else [(7, 1, 1)]) else (if Nat.ble u 13 then [(24, 1, 1)] else [(26, 1, 1)])))) else (if Nat.ble u 22 then (if Nat.ble u 18 then (if Nat.ble u 16 then (if Nat.ble u 15 then [(28, 1, 1)] else [(30, 1, 1)]) else (if Nat.ble u 17 then [(32, 1, 1)] else [(33, 1, 1)])) else (if Nat.ble u 20 then (if Nat.ble u 19 then [(34, 1, 1)] else [(25, 1, 1)]) else (if Nat.ble u 21 then [(27, 1, 1)] else [(29, 1, 1)]))) else (if Nat.ble u 26 then (if Nat.ble u 24 then (if Nat.ble u 23 then [(31, 1, 1)] else [(128, 1, 0), (39, 1, 1)]) else (if Nat.ble u 25 then [(130, 1, 0), (41, 1, 1)] else [(131, 1, 0), (42, 1, 1)])) else (if Nat.ble u 28 then (if Nat.ble u 27 then [(44, 1, 1)] else [(133, 1, 0)]) else (if Nat.ble u 29 then [(47, 1, 1)] else [(48, 1, 1)]))))) else (if Nat.ble u 46 then (if Nat.ble u 38 then (if Nat.ble u 34 then (if Nat.ble u 32 then (if Nat.ble u 31 then [(127, 1, 0)] else [(129, 1, 0), (40, 1, 1)]) else (if Nat.ble u 33 then [(132, 1, 0), (43, 1, 1)] else [(134, 1, 0), (46, 1, 1)])) else (if Nat.ble u 36 then (if Nat.ble u 35 then [(59, 1, 1)] else [(60, 1, 1)]) else (if Nat.ble u 37 then [(61, 1, 1)] else [(58, 1, 1)]))) else (if Nat.ble u 42 then (if Nat.ble u 40 then (if Nat.ble u 39 then [(141, 1, 0)] else [(143, 1, 0), (63, 1, 1)]) else (if Nat.ble u 41 then [(144, 1, 0), (64, 1, 1)] else [(146, 1, 0)])) else (if Nat.ble u 44 then (if Nat.ble u 43 then [(147, 1, 0), (67, 1, 1)] else [(148, 1, 0), (68, 1, 1)]) else (if Nat.ble u 45 then [(69, 1, 1)] else [(140, 1, 0)])))) else (if Nat.ble u 54 then (if Nat.ble u 50 then (if Nat.ble u 48 then (if Nat.ble u 47 then [(142, 1, 0), (62, 1, 1)] else [(145, 1, 0), (65, 1, 1)]) else (if Nat.ble u 49 then [(157, 1, 0), (81, 1, 1)] else [(82, 1, 1)])) else (if Nat.ble u 52 then (if Nat.ble u 51 then [(158, 1, 0)] else [(160, 1, 0), (84, 1, 1)]) else (if Nat.ble u 53 then [(85, 1, 1)] else [(86, 1, 1)]))) else (if Nat.ble u 58 then (if Nat.ble u 56 then (if Nat.ble u 55 then [(155, 1, 0)] else [(156, 1, 0), (80, 1, 1)]) else (if Nat.ble u 57 then [(159, 1, 0), (83, 1, 1)] else [(95, 1, 1)])) else (if Nat.ble u 60 then (if Nat.ble u 59 then [(96, 1, 1)] else [(94, 1, 1)]) else (if Nat.ble u 61 then [(97, 1, 1)] else [(100, 1, 0)])))))) else (if Nat.ble u 93 then (if Nat.ble u 77 then (if Nat.ble u 69 then (if Nat.ble u 65 then (if Nat.ble u 63 then [(101, 1, 0)] else (if Nat.ble u 64 then [(103, 1, 0)] else [(105, 1, 0)])) else (if Nat.ble u 67 then (if Nat.ble u 66 then [(98, 1, 0)] else [(99, 1, 0)]) else (if Nat.ble u 68 then [(102, 1, 0)] else [(104, 1, 0)]))) else (if Nat.ble u 73 then (if Nat.ble u 71 then (if Nat.ble u 70 then [(114, 1, 0), (13, 1, 1)] else [(116, 1, 0), (15, 1, 1)]) else (if Nat.ble u 72 then [(118, 1, 0)] else [(20, 1, 1)])) else (if Nat.ble u 75 then (if Nat.ble u 74 then [(22, 1, 1)] else [(23, 1, 1)]) else (if Nat.ble u 76 then [(113, 1, 0)] else [(115, 1, 0), (14, 1, 1)])))) else (if Nat.ble u 85 then (if Nat.ble u 81 then (if Nat.ble u 79 then (if Nat.ble u 78 then [(117, 1, 0), (16, 1, 1)] else [(19, 1, 1)]) else (if Nat.ble u 80 then [(123, 1, 0)] else [(124, 1, 0)])) else (if Nat.ble u 83 then (if Nat.ble u 82 then [(125, 1, 0)] else [(121, 1, 0)]) else (if Nat.ble u 84 then [(122, 1, 0), (35, 1, 1)] else [(36, 1, 1)]))) else (if Nat.ble u 89 then (if Nat.ble u 87 then (if Nat.ble u 86 then [(126, 1, 0)] else [(50, 1, 1)]) else (if Nat.ble u 88 then [(51, 1, 1)] else [(53, 1, 1)])) else (if Nat.ble u 91 then (if Nat.ble u 90 then [(56, 1, 1)] else [(57, 1, 1)]) else (if Nat.ble u 92 then [(49, 1, 1)] else [(54, 1, 1)]))))) else (if Nat.ble u 109 then (if Nat.ble u 101 then (if Nat.ble u 97 then (if Nat.ble u 95 then (if Nat.ble u 94 then [(137, 1, 0)] else [(138, 1, 0)]) else (if Nat.ble u 96 then [(139, 1, 0)] else [(136, 1, 0)])) else (if Nat.ble u 99 then (if Nat.ble u 98 then [(212, 1, 0), (165, 1, 1)] else [(214, 1, 0)]) else (if Nat.ble u 100 then [(216, 1, 0), (168, 1, 1)] else [(217, 1, 0), (170, 1, 1)]))) else (if Nat.ble u 105 then (if Nat.ble u 103 then (if Nat.ble u 102 then [(171, 1, 1)] else [(211, 1, 0)]) else (if Nat.ble u 104 then [(213, 1, 0)] else [(166, 1, 1)])) else (if Nat.ble u 107 then (if Nat.ble u 106 then [(215, 1, 0), (167, 1, 1)] else [(182, 1, 1)]) else (if Nat.ble u 108 then [(185, 1, 1)] else [(187, 1, 1)])))) else (if Nat.ble u 117 then (if Nat.ble u 113 then (if Nat.ble u 111 then (if Nat.ble u 110 then [(183, 1, 1)] else [(184, 1, 1)]) else (if Nat.ble u 112 then [(186, 1, 1)] else [(241, 1, 0)])) else (if Nat.ble u 115 then (if Nat.ble u 114 then [(243, 1, 0)] else [(244, 1, 0)]) else (if Nat.ble u 116 then [(246, 1, 0)] else [(247, 1, 0)]))) else (if Nat.ble u 121 then (if Nat.ble u 119 then (if Nat.ble u 118 then [(248, 1, 0)] else [(242, 1, 0)]) else (if Nat.ble u 120 then [(245, 1, 0)] else [(263, 1, 0)])) else (if Nat.ble u 123 then (if Nat.ble u 122 then [(265, 1, 0)] else [(266, 1, 0)]) else (if Nat.ble u 124 then [(267, 1, 0)] else [(262, 1, 0)]))))))) else (if Nat.ble u 188 then (if Nat.ble u 156 then (if Nat.ble u 140 then (if Nat.ble u 132 then (if Nat.ble u 128 then (if Nat.ble u 126 then [(264, 1, 0)] else (if Nat.ble u 127 then [(270, 1, 0), (192, 1, 1)] else [(272, 1, 0)])) else (if Nat.ble u 130 then (if Nat.ble u 129 then [(273, 1, 0)] else [(274, 1, 0), (193, 1, 1)]) else (if Nat.ble u 131 then [(276, 1, 0), (194, 1, 1)] else [(195, 1, 1)]))) else (if Nat.ble u 136 then (if Nat.ble u 134 then (if Nat.ble u 133 then [(269, 1, 0)] else [(271, 1, 0)]) else (if Nat.ble u 135 then [(275, 1, 0)] else [(201, 1, 0)])) else (if Nat.ble u 138 then (if Nat.ble u 137 then [(205, 1, 0)] else [(208, 1, 0)]) else (if Nat.ble u 139 then [(200, 1, 0)] else [(219, 1, 0), (173, 1, 1)])))) else (if Nat.ble u 148 then (if Nat.ble u 144 then (if Nat.ble u 142 then (if Nat.ble u 141 then [(221, 1, 0)] else [(223, 1, 0)]) else (if Nat.ble u 143 then [(225, 1, 0), (176, 1, 1)] else [(226, 1, 0), (178, 1, 1)])) else (if Nat.ble u 146 then (if Nat.ble u 145 then [(180, 1, 1)] else [(218, 1, 0)]) else (if Nat.ble u 147 then [(222, 1, 0), (174, 1, 1)] else [(177, 1, 1)]))) else (if Nat.ble u 152 then (if Nat.ble u 150 then (if Nat.ble u 149 then [(232, 1, 0)] else [(234, 1, 0)]) else (if Nat.ble u 151 then [(236, 1, 0)] else [(231, 1, 0)])) else (if Nat.ble u 154 then (if Nat.ble u 153 then [(235, 1, 0)] else [(238, 1, 0)]) else (if Nat.ble u 155 then [(250, 1, 0), (190, 1, 1)] else [(252, 1, 0)]))))) else (if Nat.ble u 172 then (if Nat.ble u 164 then (if Nat.ble u 160 then (if Nat.ble u 158 then (if Nat.ble u 157 then [(253, 1, 0)] else [(249, 1, 0)]) else (if Nat.ble u 159 then [(251, 1, 0)] else [(191, 1, 1)])) else (if Nat.ble u 162 then (if Nat.ble u 161 then [(258, 1, 0)] else [(259, 1, 0)]) else (if Nat.ble u 163 then [(256, 1, 0)] else [(260, 1, 0)]))) else (if Nat.ble u 168 then (if Nat.ble u 166 then (if Nat.ble u 165 then [(282, 1, 1)] else [(286, 1, 1)]) else (if Nat.ble u 167 then [(288, 1, 1)] else [(290, 1, 1)])) else (if Nat.ble u 170 then (if Nat.ble u 169 then [(292, 1, 1)] else [(283, 1, 1)]) else (if Nat.ble u 171 then [(285, 1, 1)] else [(287, 1, 1)])))) else (if Nat.ble u 180 then (if Nat.ble u 176 then (if Nat.ble u 174 then (if Nat.ble u 173 then [(302, 1, 1)] else [(306, 1, 1)]) else (if Nat.ble u 175 then [(308, 1, 1)] else [(309, 1, 1)])) else (if Nat.ble u 178 then (if Nat.ble u 177 then [(310, 1, 1)] else [(303, 1, 1)]) else (if Nat.ble u 179 then [(304, 1, 1)] else [(305, 1, 1)]))) else (if Nat.ble u 184 then (if Nat.ble u 182 then (if Nat.ble u 181 then [(307, 1, 1)] else [(316, 1, 1)]) else (if Nat.ble u 183 then [(319, 1, 1)] else [(321, 1, 1)])) else (if Nat.ble u 186 then (if Nat.ble u 185 then [(322, 1, 1)] else [(323, 1, 1)]) else (if Nat.ble u 187 then [(317, 1, 1)] else [(318, 1, 1)])))))) else (if Nat.ble u 219 then (if Nat.ble u 203 then (if Nat.ble u 195 then (if Nat.ble u 191 then (if Nat.ble u 189 then [(320, 1, 1)] else (if Nat.ble u 190 then [(337, 1, 1)] else [(338, 1, 1)])) else (if Nat.ble u 193 then (if Nat.ble u 192 then [(311, 1, 1)] else [(315, 1, 1)]) else (if Nat.ble u 194 then [(312, 1, 1)] else [(314, 1, 1)]))) else (if Nat.ble u 199 then (if Nat.ble u 197 then (if Nat.ble u 196 then [(324, 1, 1)] else [(325, 1, 1)]) else (if Nat.ble u 198 then [(328, 1, 1)] else [(326, 1, 1)])) else (if Nat.ble u 201 then (if Nat.ble u 200 then [(407, 1, 0), (340, 1, 1)] else [(342, 1, 1)]) else (if Nat.ble u 202 then [(409, 1, 0)] else [(412, 1, 0), (346, 1, 1)])))) else (if Nat.ble u 211 then (if Nat.ble u 207 then (if Nat.ble u 205 then (if Nat.ble u 204 then [(347, 1, 1)] else [(348, 1, 1)]) else (if Nat.ble u 206 then [(406, 1, 0)] else [(408, 1, 0), (341, 1, 1)])) else (if Nat.ble u 209 then (if Nat.ble u 208 then [(343, 1, 1)] else [(410, 1, 0), (344, 1, 1)]) else (if Nat.ble u 210 then [(411, 1, 0), (345, 1, 1)] else [(353, 1, 1)]))) else (if Nat.ble u 215 then (if Nat.ble u 213 then (if Nat.ble u 212 then [(354, 1, 1)] else [(356, 1, 1)]) else (if Nat.ble u 214 then [(357, 1, 1)] else [(358, 1, 1)])) else (if Nat.ble u 217 then (if Nat.ble u 216 then [(359, 1, 1)] else [(355, 1, 1)]) else (if Nat.ble u 218 then [(417, 1, 0), (360, 1, 1)] else [(418, 1, 0), (361, 1, 1)]))))) else (if Nat.ble u 235 then (if Nat.ble u 227 then (if Nat.ble u 223 then (if Nat.ble u 221 then (if Nat.ble u 220 then [(419, 1, 0), (363, 1, 1)] else [(421, 1, 0), (365, 1, 1)]) else (if Nat.ble u 222 then [(422, 1, 0)] else [(424, 1, 0), (367, 1, 1)])) else (if Nat.ble u 225 then (if Nat.ble u 224 then [(368, 1, 1)] else [(369, 1, 1)]) else (if Nat.ble u 226 then [(362, 1, 1)] else [(420, 1, 0), (364, 1, 1)]))) else (if Nat.ble u 231 then (if Nat.ble u 229 then (if Nat.ble u 228 then [(423, 1, 0), (366, 1, 1)] else [(435, 1, 0), (377, 1, 1)]) else (if Nat.ble u 230 then [(437, 1, 0), (379, 1, 1)] else [(438, 1, 0), (380, 1, 1)])) else (if Nat.ble u 233 then (if Nat.ble u 232 then [(382, 1, 1)] else [(440, 1, 0)]) else (if Nat.ble u 234 then [(441, 1, 0), (384, 1, 1)] else [(385, 1, 1)])))) else (if Nat.ble u 243 then (if Nat.ble u 239 then (if Nat.ble u 237 then (if Nat.ble u 236 then [(386, 1, 1)] else [(434, 1, 0)]) else (if Nat.ble u 238 then [(436, 1, 0), (378, 1, 1)] else [(439, 1, 0), (381, 1, 1)])) else (if Nat.ble u 241 then (if Nat.ble u 240 then [(383, 1, 1)] else [(443, 1, 0), (387, 1, 1)]) else (if Nat.ble u 242 then [(444, 1, 0), (389, 1, 1)] else [(445, 1, 0)]))) else (if Nat.ble u 247 then (if Nat.ble u 245 then (if Nat.ble u 244 then [(446, 1, 0), (390, 1, 1)] else [(391, 1, 1)]) else (if Nat.ble u 246 then [(392, 1, 1)] else [(442, 1, 0)])) else (if Nat.ble u 249 then (if Nat.ble u 248 then [(388, 1, 1)] else [(393, 1, 1)]) else (if Nat.ble u 250 then [(394, 1, 1)] else [(395, 1, 1)])))))))) else (if Nat.ble u 377 then (if Nat.ble u 314 then (if Nat.ble u 282 then (if Nat.ble u 266 then (if Nat.ble u 258 then (if Nat.ble u 254 then (if Nat.ble u 252 then [(396, 1, 1)] else (if Nat.ble u 253 then [(397, 1, 1)] else [(399, 1, 0)])) else (if Nat.ble u 256 then (if Nat.ble u 255 then [(401, 1, 0)] else [(402, 1, 0)]) else (if Nat.ble u 257 then [(404, 1, 0)] else [(405, 1, 0)]))) else (if Nat.ble u 262 then (if Nat.ble u 260 then (if Nat.ble u 259 then [(398, 1, 0)] else [(400, 1, 0)]) else (if Nat.ble u 261 then [(403, 1, 0)] else [(413, 1, 0), (349, 1, 1)])) else (if Nat.ble u 264 then (if Nat.ble u 263 then [(350, 1, 1)] else [(414, 1, 0)]) else (if Nat.ble u 265 then [(415, 1, 0)] else [(352, 1, 1)])))) else (if Nat.ble u 274 then (if Nat.ble u 270 then (if Nat.ble u 268 then (if Nat.ble u 267 then [(351, 1, 1)] else [(416, 1, 0)]) else (if Nat.ble u 269 then [(425, 1, 0), (370, 1, 1)] else [(372, 1, 1)])) else (if Nat.ble u 272 then (if Nat.ble u 271 then [(427, 1, 0)] else [(428, 1, 0), (374, 1, 1)]) else (if Nat.ble u 273 then [(375, 1, 1)] else [(376, 1, 1)]))) else (if Nat.ble u 278 then (if Nat.ble u 276 then (if Nat.ble u 275 then [(426, 1, 0), (371, 1, 1)] else [(373, 1, 1)]) else (if Nat.ble u 277 then [(429, 1, 0)] else [(431, 1, 0)])) else (if Nat.ble u 280 then (if Nat.ble u 279 then [(433, 1, 0)] else [(430, 1, 0)]) else (if Nat.ble u 281 then [(432, 1, 0)] else [(447, 1, 1)]))))) else (if Nat.ble u 298 then (if Nat.ble u 290 then (if Nat.ble u 286 then (if Nat.ble u 284 then (if Nat.ble u 283 then [(449, 1, 1)] else [(452, 1, 1)]) else (if Nat.ble u 285 then [(455, 1, 1)] else [(456, 1, 1)])) else (if Nat.ble u 288 then (if Nat.ble u 287 then [(457, 1, 1)] else [(448, 1, 1)]) else (if Nat.ble u 289 then [(450, 1, 1)] else [(451, 1, 1)]))) else (if Nat.ble u 294 then (if Nat.ble u 292 then (if Nat.ble u 291 then [(453, 1, 1)] else [(454, 1, 1)]) else (if Nat.ble u 293 then [(466, 1, 1)] else [(468, 1, 1)])) else (if Nat.ble u 296 then (if Nat.ble u 295 then [(470, 1, 1)] else [(472, 1, 1)]) else (if Nat.ble u 297 then [(473, 1, 1)] else [(474, 1, 1)])))) else (if Nat.ble u 306 then (if Nat.ble u 302 then (if Nat.ble u 300 then (if Nat.ble u 299 then [(467, 1, 1)] else [(469, 1, 1)]) else (if Nat.ble u 301 then [(471, 1, 1)] else [(477, 1, 1)])) else (if Nat.ble u 304 then (if Nat.ble u 303 then [(479, 1, 1)] else [(481, 1, 1)]) else (if Nat.ble u 305 then [(483, 1, 1)] else [(484, 1, 1)]))) else (if Nat.ble u 310 then (if Nat.ble u 308 then (if Nat.ble u 307 then [(485, 1, 1)] else [(478, 1, 1)]) else (if Nat.ble u 309 then [(480, 1, 1)] else [(482, 1, 1)])) else (if Nat.ble u 312 then (if Nat.ble u 311 then [(487, 1, 1)] else [(488, 1, 1)]) else (if Nat.ble u 313 then [(490, 1, 1)] else [(491, 1, 1)])))))) else (if Nat.ble u 345 then (if Nat.ble u 329 then (if Nat.ble u 321 then (if Nat.ble u 317 then (if Nat.ble u 315 then [(489, 1, 1)] else (if Nat.ble u 316 then [(492, 1, 1)] else [(494, 1, 1)])) else (if Nat.ble u 319 then (if Nat.ble u 318 then [(496, 1, 1)] else [(498, 1, 1)]) else (if Nat.ble u 320 then [(499, 1, 1)] else [(493, 1, 1)]))) else (if Nat.ble u 325 then (if Nat.ble u 323 then (if Nat.ble u 322 then [(495, 1, 1)] else [(497, 1, 1)]) else (if Nat.ble u 324 then [(500, 1, 1)] else [(503, 1, 1)])) else (if Nat.ble u 327 then (if Nat.ble u 326 then [(504, 1, 1)] else [(501, 1, 1)]) else (if Nat.ble u 328 then [(502, 1, 1)] else [(458, 1, 1)])))) else (if Nat.ble u 337 then (if Nat.ble u 333 then (if Nat.ble u 331 then (if Nat.ble u 330 then [(460, 1, 1)] else [(462, 1, 1)]) else (if Nat.ble u 332 then [(464, 1, 1)] else [(465, 1, 1)])) else (if Nat.ble u 335 then (if Nat.ble u 334 then [(459, 1, 1)] else [(461, 1, 1)]) else (if Nat.ble u 336 then [(463, 1, 1)] else [(475, 1, 1)]))) else (if Nat.ble u 341 then (if Nat.ble u 339 then (if Nat.ble u 338 then [(476, 1, 1)] else [(486, 1, 1)]) else (if Nat.ble u 340 then [(14, 1, 0)] else [(16, 1, 0)])) else (if Nat.ble u 343 then (if Nat.ble u 342 then [(17, 1, 0)] else [(19, 1, 0)]) else (if Nat.ble u 344 then [(21, 1, 0)] else [(13, 1, 0)]))))) else (if Nat.ble u 361 then (if Nat.ble u 353 then (if Nat.ble u 349 then (if Nat.ble u 347 then (if Nat.ble u 346 then [(15, 1, 0)] else [(18, 1, 0)]) else (if Nat.ble u 348 then [(20, 1, 0)] else [(35, 1, 0)])) else (if Nat.ble u 351 then (if Nat.ble u 350 then [(36, 1, 0)] else [(37, 1, 0)]) else (if Nat.ble u 352 then [(38, 1, 0)] else [(49, 1, 0)]))) else (if Nat.ble u 357 then (if Nat.ble u 355 then (if Nat.ble u 354 then [(52, 1, 0)] else [(54, 1, 0)]) else (if Nat.ble u 356 then [(55, 1, 0)] else [(50, 1, 0)])) else (if Nat.ble u 359 then (if Nat.ble u 358 then [(53, 1, 0)] else [(56, 1, 0)]) else (if Nat.ble u 360 then [(71, 1, 0)] else [(73, 1, 0)])))) else (if Nat.ble u 369 then (if Nat.ble u 365 then (if Nat.ble u 363 then (if Nat.ble u 362 then [(75, 1, 0)] else [(76, 1, 0)]) else (if Nat.ble u 364 then [(78, 1, 0)] else [(79, 1, 0)])) else (if Nat.ble u 367 then (if Nat.ble u 366 then [(70, 1, 0)] else [(72, 1, 0)]) else (if Nat.ble u 368 then [(74, 1, 0)] else [(77, 1, 0)]))) else (if Nat.ble u 373 then (if Nat.ble u 371 then (if Nat.ble u 370 then [(87, 1, 0)] else [(89, 1, 0)]) else (if Nat.ble u 372 then [(90, 1, 0)] else [(91, 1, 0)])) else (if Nat.ble u 375 then (if Nat.ble u 374 then [(93, 1, 0)] else [(88, 1, 0)]) else (if Nat.ble u 376 then [(92, 1, 0)] else [(1, 1, 0)]))))))) else (if Nat.ble u 440 then (if Nat.ble u 408 then (if Nat.ble u 392 then (if Nat.ble u 384 then (if Nat.ble u 380 then (if Nat.ble u 378 then [(3, 1, 0)] else (if Nat.ble u 379 then [(4, 1, 0)] else [(7, 1, 0)])) else (if Nat.ble u 382 then (if Nat.ble u 381 then [(9, 1, 0)] else [(11, 1, 0)]) else (if Nat.ble u 383 then [(0, 1, 0)] else [(2, 1, 0)]))) else (if Nat.ble u 388 then (if Nat.ble u 386 then (if Nat.ble u 385 then [(5, 1, 0)] else [(8, 1, 0)]) else (if Nat.ble u 387 then [(43, 1, 0)] else [(45, 1, 0)])) else (if Nat.ble u 390 then (if Nat.ble u 389 then [(46, 1, 0)] else [(41, 1, 0)]) else (if Nat.ble u 391 then [(44, 1, 0)] else [(47, 1, 0)])))) else (if Nat.ble u 400 then (if Nat.ble u 396 then (if Nat.ble u 394 then (if Nat.ble u 393 then [(62, 1, 0)] else [(65, 1, 0)]) else (if Nat.ble u 395 then [(66, 1, 0)] else [(63, 1, 0)])) else (if Nat.ble u 398 then (if Nat.ble u 397 then [(67, 1, 0)] else [(98, 1, 1)]) else (if Nat.ble u 399 then [(174, 1, 0), (99, 1, 1)] else [(175, 1, 0)]))) else (if Nat.ble u 404 then (if Nat.ble u 402 then (if Nat.ble u 401 then [(177, 1, 0), (102, 1, 1)] else [(179, 1, 0), (104, 1, 1)]) else (if Nat.ble u 403 then [(181, 1, 0), (106, 1, 1)] else [(173, 1, 0)])) else (if Nat.ble u 406 then (if Nat.ble u 405 then [(100, 1, 1)] else [(113, 1, 1)]) else (if Nat.ble u 407 then [(115, 1, 1)] else [(117, 1, 1)]))))) else (if Nat.ble u 424 then (if Nat.ble u 416 then (if Nat.ble u 412 then (if Nat.ble u 410 then (if Nat.ble u 409 then [(119, 1, 1)] else [(120, 1, 1)]) else (if Nat.ble u 411 then [(114, 1, 1)] else [(116, 1, 1)])) else (if Nat.ble u 414 then (if Nat.ble u 413 then [(191, 1, 0), (122, 1, 1)] else [(126, 1, 1)]) else (if Nat.ble u 415 then [(123, 1, 1)] else [(137, 1, 1)]))) else (if Nat.ble u 420 then (if Nat.ble u 418 then (if Nat.ble u 417 then [(197, 1, 0), (150, 1, 1)] else [(198, 1, 0)]) else (if Nat.ble u 419 then [(152, 1, 1)] else [(199, 1, 0), (153, 1, 1)])) else (if Nat.ble u 422 then (if Nat.ble u 421 then [(154, 1, 1)] else [(196, 1, 0)]) else (if Nat.ble u 423 then [(149, 1, 1)] else [(151, 1, 1)])))) else (if Nat.ble u 432 then (if Nat.ble u 428 then (if Nat.ble u 426 then (if Nat.ble u 425 then [(161, 1, 1)] else [(162, 1, 1)]) else (if Nat.ble u 427 then [(163, 1, 1)] else [(164, 1, 1)])) else (if Nat.ble u 430 then (if Nat.ble u 429 then [(166, 1, 0)] else [(167, 1, 0)]) else (if Nat.ble u 431 then [(169, 1, 0)] else [(172, 1, 0)]))) else (if Nat.ble u 436 then (if Nat.ble u 434 then (if Nat.ble u 433 then [(165, 1, 0)] else [(107, 1, 1)]) else (if Nat.ble u 435 then [(183, 1, 0)] else [(184, 1, 0)])) else (if Nat.ble u 438 then (if Nat.ble u 437 then [(186, 1, 0)] else [(188, 1, 0)]) else (if Nat.ble u 439 then [(189, 1, 0), (111, 1, 1)] else [(182, 1, 0)])))))) else (if Nat.ble u 472 then (if Nat.ble u 456 then (if Nat.ble u 448 then (if Nat.ble u 444 then (if Nat.ble u 442 then (if Nat.ble u 441 then [(108, 1, 1)] else [(127, 1, 1)]) else (if Nat.ble u 443 then [(132, 1, 1)] else [(134, 1, 1)])) else (if Nat.ble u 446 then (if Nat.ble u 445 then [(135, 1, 1)] else [(130, 1, 1)]) else (if Nat.ble u 447 then [(294, 1, 0), (200, 1, 1)] else [(295, 1, 0), (202, 1, 1)]))) else (if Nat.ble u 452 then (if Nat.ble u 450 then (if Nat.ble u 449 then [(296, 1, 0)] else [(298, 1, 0), (204, 1, 1)]) else (if Nat.ble u 451 then [(300, 1, 0), (207, 1, 1)] else [(301, 1, 0), (209, 1, 1)])) else (if Nat.ble u 454 then (if Nat.ble u 453 then [(210, 1, 1)] else [(293, 1, 0)]) else (if Nat.ble u 455 then [(201, 1, 1)] else [(297, 1, 0), (203, 1, 1)])))) else (if Nat.ble u 464 then (if Nat.ble u 460 then (if Nat.ble u 458 then (if Nat.ble u 457 then [(299, 1, 0), (206, 1, 1)] else [(312, 1, 0), (218, 1, 1)]) else (if Nat.ble u 459 then [(313, 1, 0), (220, 1, 1)] else [(314, 1, 0), (222, 1, 1)])) else (if Nat.ble u 462 then (if Nat.ble u 461 then [(224, 1, 1)] else [(227, 1, 1)]) else (if Nat.ble u 463 then [(228, 1, 1)] else [(219, 1, 1)]))) else (if Nat.ble u 468 then (if Nat.ble u 466 then (if Nat.ble u 465 then [(223, 1, 1)] else [(229, 1, 1)]) else (if Nat.ble u 467 then [(231, 1, 1)] else [(233, 1, 1)])) else (if Nat.ble u 470 then (if Nat.ble u 469 then [(326, 1, 0), (235, 1, 1)] else [(239, 1, 1)]) else (if Nat.ble u 471 then [(240, 1, 1)] else [(230, 1, 1)]))))) else (if Nat.ble u 488 then (if Nat.ble u 480 then (if Nat.ble u 476 then (if Nat.ble u 474 then (if Nat.ble u 473 then [(325, 1, 0), (234, 1, 1)] else [(327, 1, 0), (237, 1, 1)]) else (if Nat.ble u 475 then [(249, 1, 1)] else [(252, 1, 1)])) else (if Nat.ble u 478 then (if Nat.ble u 477 then [(330, 1, 0), (254, 1, 1)] else [(331, 1, 0), (256, 1, 1)]) else (if Nat.ble u 479 then [(332, 1, 0), (257, 1, 1)] else [(335, 1, 0), (260, 1, 1)]))) else (if Nat.ble u 484 then (if Nat.ble u 482 then (if Nat.ble u 481 then [(336, 1, 0), (261, 1, 1)] else [(329, 1, 0)]) else (if Nat.ble u 483 then [(255, 1, 1)] else [(333, 1, 0), (258, 1, 1)])) else (if Nat.ble u 486 then (if Nat.ble u 485 then [(334, 1, 0), (259, 1, 1)] else [(339, 1, 0), (268, 1, 1)]) else (if Nat.ble u 487 then [(277, 1, 1)] else [(279, 1, 1)])))) else (if Nat.ble u 496 then (if Nat.ble u 492 then (if Nat.ble u 490 then (if Nat.ble u 489 then [(280, 1, 1)] else [(281, 1, 1)]) else (if Nat.ble u 491 then [(278, 1, 1)] else [(283, 1, 0)])) else (if Nat.ble u 494 then (if Nat.ble u 493 then [(284, 1, 0)] else [(285, 1, 0)]) else (if Nat.ble u 495 then [(289, 1, 0)] else [(291, 1, 0)]))) else (if Nat.ble u 500 then (if Nat.ble u 498 then (if Nat.ble u 497 then [(282, 1, 0)] else [(286, 1, 0)]) else (if Nat.ble u 499 then [(288, 1, 0)] else [(317, 1, 0)])) else (if Nat.ble u 502 then (if Nat.ble u 501 then [(318, 1, 0)] else [(316, 1, 0)]) else (if Nat.ble u 503 then [(319, 1, 0)] else [(321, 1, 0)])))))))))
private def pd_s2_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 251 then (if Nat.ble u 125 then (if Nat.ble u 62 then (if Nat.ble u 30 then (if Nat.ble u 14 then (if Nat.ble u 6 then (if Nat.ble u 2 then (if Nat.ble u 0 then [(0, 1, 1), (383, 1, 0)] else (if Nat.ble u 1 then [(8, 1, 1), (377, 1, 0)] else [(1, 1, 1), (384, 1, 0)])) else (if Nat.ble u 4 then (if Nat.ble u 3 then [(9, 1, 1), (378, 1, 0)] else [(10, 1, 1), (379, 1, 0)]) else (if Nat.ble u 5 then [(3, 1, 1), (385, 1, 0)] else [(11, 1, 1)]))) else (if Nat.ble u 10 then (if Nat.ble u 8 then (if Nat.ble u 7 then [(12, 1, 1), (380, 1, 0)] else [(4, 1, 1), (386, 1, 0)]) else (if Nat.ble u 9 then [(381, 1, 0)] else [(5, 1, 1)])) else (if Nat.ble u 12 then (if Nat.ble u 11 then [(382, 1, 0)] else [(6, 1, 1)]) else (if Nat.ble u 13 then [(70, 1, 1), (345, 1, 0)] else [(77, 1, 1), (340, 1, 0)])))) else (if Nat.ble u 22 then (if Nat.ble u 18 then (if Nat.ble u 16 then (if Nat.ble u 15 then [(71, 1, 1), (346, 1, 0)] else [(78, 1, 1), (341, 1, 0)]) else (if Nat.ble u 17 then [(342, 1, 0)] else [(347, 1, 0)])) else (if Nat.ble u 20 then (if Nat.ble u 19 then [(79, 1, 1), (343, 1, 0)] else [(73, 1, 1), (348, 1, 0)]) else (if Nat.ble u 21 then [(344, 1, 0)] else [(74, 1, 1)]))) else (if Nat.ble u 26 then (if Nat.ble u 24 then (if Nat.ble u 23 then [(75, 1, 1)] else [(13, 1, 1)]) else (if Nat.ble u 25 then [(20, 1, 1)] else [(14, 1, 1)])) else (if Nat.ble u 28 then (if Nat.ble u 27 then [(21, 1, 1)] else [(15, 1, 1)]) else (if Nat.ble u 29 then [(22, 1, 1)] else [(16, 1, 1)]))))) else (if Nat.ble u 46 then (if Nat.ble u 38 then (if Nat.ble u 34 then (if Nat.ble u 32 then (if Nat.ble u 31 then [(23, 1, 1)] else [(17, 1, 1)]) else (if Nat.ble u 33 then [(18, 1, 1)] else [(19, 1, 1)])) else (if Nat.ble u 36 then (if Nat.ble u 35 then [(84, 1, 1), (349, 1, 0)] else [(85, 1, 1), (350, 1, 0)]) else (if Nat.ble u 37 then [(351, 1, 0)] else [(352, 1, 0)]))) else (if Nat.ble u 42 then (if Nat.ble u 40 then (if Nat.ble u 39 then [(24, 1, 1)] else [(32, 1, 1)]) else (if Nat.ble u 41 then [(25, 1, 1), (390, 1, 0)] else [(26, 1, 1)])) else (if Nat.ble u 44 then (if Nat.ble u 43 then [(33, 1, 1), (387, 1, 0)] else [(27, 1, 1), (391, 1, 0)]) else (if Nat.ble u 45 then [(388, 1, 0)] else [(34, 1, 1), (389, 1, 0)])))) else (if Nat.ble u 54 then (if Nat.ble u 50 then (if Nat.ble u 48 then (if Nat.ble u 47 then [(29, 1, 1), (392, 1, 0)] else [(30, 1, 1)]) else (if Nat.ble u 49 then [(92, 1, 1), (353, 1, 0)] else [(87, 1, 1), (357, 1, 0)])) else (if Nat.ble u 52 then (if Nat.ble u 51 then [(88, 1, 1)] else [(354, 1, 0)]) else (if Nat.ble u 53 then [(89, 1, 1), (358, 1, 0)] else [(93, 1, 1), (355, 1, 0)]))) else (if Nat.ble u 58 then (if Nat.ble u 56 then (if Nat.ble u 55 then [(356, 1, 0)] else [(90, 1, 1), (359, 1, 0)]) else (if Nat.ble u 57 then [(91, 1, 1)] else [(38, 1, 1)])) else (if Nat.ble u 60 then (if Nat.ble u 59 then [(35, 1, 1)] else [(36, 1, 1)]) else (if Nat.ble u 61 then [(37, 1, 1)] else [(47, 1, 1), (393, 1, 0)])))))) else (if Nat.ble u 93 then (if Nat.ble u 77 then (if Nat.ble u 69 then (if Nat.ble u 65 then (if Nat.ble u 63 then [(40, 1, 1), (396, 1, 0)] else (if Nat.ble u 64 then [(41, 1, 1)] else [(48, 1, 1), (394, 1, 0)])) else (if Nat.ble u 67 then (if Nat.ble u 66 then [(395, 1, 0)] else [(43, 1, 1), (397, 1, 0)]) else (if Nat.ble u 68 then [(44, 1, 1)] else [(45, 1, 1)]))) else (if Nat.ble u 73 then (if Nat.ble u 71 then (if Nat.ble u 70 then [(366, 1, 0)] else [(360, 1, 0)]) else (if Nat.ble u 72 then [(367, 1, 0)] else [(361, 1, 0)])) else (if Nat.ble u 75 then (if Nat.ble u 74 then [(368, 1, 0)] else [(362, 1, 0)]) else (if Nat.ble u 76 then [(363, 1, 0)] else [(369, 1, 0)])))) else (if Nat.ble u 85 then (if Nat.ble u 81 then (if Nat.ble u 79 then (if Nat.ble u 78 then [(364, 1, 0)] else [(365, 1, 0)]) else (if Nat.ble u 80 then [(56, 1, 1)] else [(49, 1, 1)])) else (if Nat.ble u 83 then (if Nat.ble u 82 then [(50, 1, 1)] else [(57, 1, 1)]) else (if Nat.ble u 84 then [(52, 1, 1)] else [(53, 1, 1)]))) else (if Nat.ble u 89 then (if Nat.ble u 87 then (if Nat.ble u 86 then [(54, 1, 1)] else [(370, 1, 0)]) else (if Nat.ble u 88 then [(375, 1, 0)] else [(371, 1, 0)])) else (if Nat.ble u 91 then (if Nat.ble u 90 then [(372, 1, 0)] else [(373, 1, 0)]) else (if Nat.ble u 92 then [(376, 1, 0)] else [(374, 1, 0)]))))) else (if Nat.ble u 109 then (if Nat.ble u 101 then (if Nat.ble u 97 then (if Nat.ble u 95 then (if Nat.ble u 94 then [(60, 1, 1)] else [(58, 1, 1)]) else (if Nat.ble u 96 then [(59, 1, 1)] else [(61, 1, 1)])) else (if Nat.ble u 99 then (if Nat.ble u 98 then [(66, 1, 0), (398, 1, 1)] else [(67, 1, 0), (399, 1, 1)]) else (if Nat.ble u 100 then [(62, 1, 0), (405, 1, 1)] else [(63, 1, 0)]))) else (if Nat.ble u 105 then (if Nat.ble u 103 then (if Nat.ble u 102 then [(68, 1, 0), (401, 1, 1)] else [(64, 1, 0)]) else (if Nat.ble u 104 then [(69, 1, 0), (402, 1, 1)] else [(65, 1, 0)])) else (if Nat.ble u 107 then (if Nat.ble u 106 then [(403, 1, 1)] else [(7, 1, 0), (434, 1, 1)]) else (if Nat.ble u 108 then [(1, 1, 0), (441, 1, 1)] else [(2, 1, 0)])))) else (if Nat.ble u 117 then (if Nat.ble u 113 then (if Nat.ble u 111 then (if Nat.ble u 110 then [(4, 1, 0)] else [(439, 1, 1)]) else (if Nat.ble u 112 then [(5, 1, 0)] else [(76, 1, 0), (406, 1, 1)])) else (if Nat.ble u 115 then (if Nat.ble u 114 then [(70, 1, 0), (411, 1, 1)] else [(77, 1, 0), (407, 1, 1)]) else (if Nat.ble u 116 then [(71, 1, 0), (412, 1, 1)] else [(78, 1, 0), (408, 1, 1)]))) else (if Nat.ble u 121 then (if Nat.ble u 119 then (if Nat.ble u 118 then [(72, 1, 0)] else [(409, 1, 1)]) else (if Nat.ble u 120 then [(410, 1, 1)] else [(83, 1, 0)])) else (if Nat.ble u 123 then (if Nat.ble u 122 then [(84, 1, 0), (413, 1, 1)] else [(80, 1, 0), (415, 1, 1)]) else (if Nat.ble u 124 then [(81, 1, 0)] else [(82, 1, 0)]))))))) else (if Nat.ble u 188 then (if Nat.ble u 156 then (if Nat.ble u 140 then (if Nat.ble u 132 then (if Nat.ble u 128 then (if Nat.ble u 126 then [(86, 1, 0), (414, 1, 1)] else (if Nat.ble u 127 then [(31, 1, 0), (442, 1, 1)] else [(24, 1, 0)])) else (if Nat.ble u 130 then (if Nat.ble u 129 then [(32, 1, 0)] else [(25, 1, 0), (446, 1, 1)]) else (if Nat.ble u 131 then [(26, 1, 0)] else [(33, 1, 0), (443, 1, 1)]))) else (if Nat.ble u 136 then (if Nat.ble u 134 then (if Nat.ble u 133 then [(28, 1, 0)] else [(34, 1, 0), (444, 1, 1)]) else (if Nat.ble u 135 then [(445, 1, 1)] else [(97, 1, 0)])) else (if Nat.ble u 138 then (if Nat.ble u 137 then [(94, 1, 0), (416, 1, 1)] else [(95, 1, 0)]) else (if Nat.ble u 139 then [(96, 1, 0)] else [(46, 1, 0)])))) else (if Nat.ble u 148 then (if Nat.ble u 144 then (if Nat.ble u 142 then (if Nat.ble u 141 then [(39, 1, 0)] else [(47, 1, 0)]) else (if Nat.ble u 143 then [(40, 1, 0)] else [(41, 1, 0)])) else (if Nat.ble u 146 then (if Nat.ble u 145 then [(48, 1, 0)] else [(42, 1, 0)]) else (if Nat.ble u 147 then [(43, 1, 0)] else [(44, 1, 0)]))) else (if Nat.ble u 152 then (if Nat.ble u 150 then (if Nat.ble u 149 then [(423, 1, 1)] else [(417, 1, 1)]) else (if Nat.ble u 151 then [(424, 1, 1)] else [(419, 1, 1)])) else (if Nat.ble u 154 then (if Nat.ble u 153 then [(420, 1, 1)] else [(421, 1, 1)]) else (if Nat.ble u 155 then [(55, 1, 0)] else [(56, 1, 0)]))))) else (if Nat.ble u 172 then (if Nat.ble u 164 then (if Nat.ble u 160 then (if Nat.ble u 158 then (if Nat.ble u 157 then [(49, 1, 0)] else [(51, 1, 0)]) else (if Nat.ble u 159 then [(57, 1, 0)] else [(52, 1, 0)])) else (if Nat.ble u 162 then (if Nat.ble u 161 then [(425, 1, 1)] else [(426, 1, 1)]) else (if Nat.ble u 163 then [(427, 1, 1)] else [(428, 1, 1)]))) else (if Nat.ble u 168 then (if Nat.ble u 166 then (if Nat.ble u 165 then [(98, 1, 1), (433, 1, 0)] else [(105, 1, 1), (429, 1, 0)]) else (if Nat.ble u 167 then [(106, 1, 1), (430, 1, 0)] else [(100, 1, 1)])) else (if Nat.ble u 170 then (if Nat.ble u 169 then [(431, 1, 0)] else [(101, 1, 1)]) else (if Nat.ble u 171 then [(102, 1, 1)] else [(432, 1, 0)])))) else (if Nat.ble u 180 then (if Nat.ble u 176 then (if Nat.ble u 174 then (if Nat.ble u 173 then [(140, 1, 1), (404, 1, 0)] else [(147, 1, 1), (399, 1, 0)]) else (if Nat.ble u 175 then [(400, 1, 0)] else [(143, 1, 1)])) else (if Nat.ble u 178 then (if Nat.ble u 177 then [(148, 1, 1), (401, 1, 0)] else [(144, 1, 1)]) else (if Nat.ble u 179 then [(402, 1, 0)] else [(145, 1, 1)]))) else (if Nat.ble u 184 then (if Nat.ble u 182 then (if Nat.ble u 181 then [(403, 1, 0)] else [(107, 1, 1), (440, 1, 0)]) else (if Nat.ble u 183 then [(110, 1, 1), (435, 1, 0)] else [(111, 1, 1), (436, 1, 0)])) else (if Nat.ble u 186 then (if Nat.ble u 185 then [(108, 1, 1)] else [(112, 1, 1), (437, 1, 0)]) else (if Nat.ble u 187 then [(109, 1, 1)] else [(438, 1, 0)])))))) else (if Nat.ble u 219 then (if Nat.ble u 203 then (if Nat.ble u 195 then (if Nat.ble u 191 then (if Nat.ble u 189 then [(439, 1, 0)] else (if Nat.ble u 190 then [(155, 1, 1)] else [(160, 1, 1), (413, 1, 0)])) else (if Nat.ble u 193 then (if Nat.ble u 192 then [(127, 1, 1)] else [(130, 1, 1)]) else (if Nat.ble u 194 then [(131, 1, 1)] else [(132, 1, 1)]))) else (if Nat.ble u 199 then (if Nat.ble u 197 then (if Nat.ble u 196 then [(422, 1, 0)] else [(417, 1, 0)]) else (if Nat.ble u 198 then [(418, 1, 0)] else [(420, 1, 0)])) else (if Nat.ble u 201 then (if Nat.ble u 200 then [(139, 1, 0), (447, 1, 1)] else [(136, 1, 0), (455, 1, 1)]) else (if Nat.ble u 202 then [(448, 1, 1)] else [(456, 1, 1)])))) else (if Nat.ble u 211 then (if Nat.ble u 207 then (if Nat.ble u 205 then (if Nat.ble u 204 then [(450, 1, 1)] else [(137, 1, 0)]) else (if Nat.ble u 206 then [(457, 1, 1)] else [(451, 1, 1)])) else (if Nat.ble u 209 then (if Nat.ble u 208 then [(138, 1, 0)] else [(452, 1, 1)]) else (if Nat.ble u 210 then [(453, 1, 1)] else [(103, 1, 0)]))) else (if Nat.ble u 215 then (if Nat.ble u 213 then (if Nat.ble u 212 then [(98, 1, 0)] else [(104, 1, 0)]) else (if Nat.ble u 214 then [(99, 1, 0)] else [(106, 1, 0)])) else (if Nat.ble u 217 then (if Nat.ble u 216 then [(100, 1, 0)] else [(101, 1, 0)]) else (if Nat.ble u 218 then [(146, 1, 0), (458, 1, 1)] else [(140, 1, 0), (464, 1, 1)]))))) else (if Nat.ble u 235 then (if Nat.ble u 227 then (if Nat.ble u 223 then (if Nat.ble u 221 then (if Nat.ble u 220 then [(459, 1, 1)] else [(141, 1, 0)]) else (if Nat.ble u 222 then [(147, 1, 0), (460, 1, 1)] else [(142, 1, 0), (465, 1, 1)])) else (if Nat.ble u 225 then (if Nat.ble u 224 then [(461, 1, 1)] else [(143, 1, 0)]) else (if Nat.ble u 226 then [(144, 1, 0)] else [(462, 1, 1)]))) else (if Nat.ble u 231 then (if Nat.ble u 229 then (if Nat.ble u 228 then [(463, 1, 1)] else [(466, 1, 1)]) else (if Nat.ble u 230 then [(472, 1, 1)] else [(152, 1, 0), (467, 1, 1)])) else (if Nat.ble u 233 then (if Nat.ble u 232 then [(149, 1, 0)] else [(468, 1, 1)]) else (if Nat.ble u 234 then [(150, 1, 0), (473, 1, 1)] else [(153, 1, 0), (469, 1, 1)])))) else (if Nat.ble u 243 then (if Nat.ble u 239 then (if Nat.ble u 237 then (if Nat.ble u 236 then [(151, 1, 0)] else [(474, 1, 1)]) else (if Nat.ble u 238 then [(154, 1, 0)] else [(470, 1, 1)])) else (if Nat.ble u 241 then (if Nat.ble u 240 then [(471, 1, 1)] else [(113, 1, 0)]) else (if Nat.ble u 242 then [(119, 1, 0)] else [(114, 1, 0)]))) else (if Nat.ble u 247 then (if Nat.ble u 245 then (if Nat.ble u 244 then [(115, 1, 0)] else [(120, 1, 0)]) else (if Nat.ble u 246 then [(116, 1, 0)] else [(117, 1, 0)])) else (if Nat.ble u 249 then (if Nat.ble u 248 then [(118, 1, 0)] else [(158, 1, 0), (475, 1, 1)]) else (if Nat.ble u 250 then [(155, 1, 0)] else [(159, 1, 0)])))))))) else (if Nat.ble u 377 then (if Nat.ble u 314 then (if Nat.ble u 282 then (if Nat.ble u 266 then (if Nat.ble u 258 then (if Nat.ble u 254 then (if Nat.ble u 252 then [(156, 1, 0), (476, 1, 1)] else (if Nat.ble u 253 then [(157, 1, 0)] else [(477, 1, 1)])) else (if Nat.ble u 256 then (if Nat.ble u 255 then [(483, 1, 1)] else [(163, 1, 0), (478, 1, 1)]) else (if Nat.ble u 257 then [(479, 1, 1)] else [(161, 1, 0), (484, 1, 1)]))) else (if Nat.ble u 262 then (if Nat.ble u 260 then (if Nat.ble u 259 then [(162, 1, 0), (485, 1, 1)] else [(164, 1, 0), (480, 1, 1)]) else (if Nat.ble u 261 then [(481, 1, 1)] else [(125, 1, 0)])) else (if Nat.ble u 264 then (if Nat.ble u 263 then [(121, 1, 0)] else [(126, 1, 0)]) else (if Nat.ble u 265 then [(122, 1, 0)] else [(123, 1, 0)])))) else (if Nat.ble u 274 then (if Nat.ble u 270 then (if Nat.ble u 268 then (if Nat.ble u 267 then [(124, 1, 0)] else [(486, 1, 1)]) else (if Nat.ble u 269 then [(133, 1, 0)] else [(127, 1, 0)])) else (if Nat.ble u 272 then (if Nat.ble u 271 then [(134, 1, 0)] else [(128, 1, 0)]) else (if Nat.ble u 273 then [(129, 1, 0)] else [(130, 1, 0)]))) else (if Nat.ble u 278 then (if Nat.ble u 276 then (if Nat.ble u 275 then [(135, 1, 0)] else [(131, 1, 0)]) else (if Nat.ble u 277 then [(487, 1, 1)] else [(491, 1, 1)])) else (if Nat.ble u 280 then (if Nat.ble u 279 then [(488, 1, 1)] else [(489, 1, 1)]) else (if Nat.ble u 281 then [(490, 1, 1)] else [(165, 1, 1), (497, 1, 0)]))))) else (if Nat.ble u 298 then (if Nat.ble u 290 then (if Nat.ble u 286 then (if Nat.ble u 284 then (if Nat.ble u 283 then [(170, 1, 1), (492, 1, 0)] else [(493, 1, 0)]) else (if Nat.ble u 285 then [(171, 1, 1), (494, 1, 0)] else [(166, 1, 1), (498, 1, 0)])) else (if Nat.ble u 288 then (if Nat.ble u 287 then [(172, 1, 1)] else [(167, 1, 1), (499, 1, 0)]) else (if Nat.ble u 289 then [(495, 1, 0)] else [(168, 1, 1)]))) else (if Nat.ble u 294 then (if Nat.ble u 292 then (if Nat.ble u 291 then [(496, 1, 0)] else [(169, 1, 1)]) else (if Nat.ble u 293 then [(454, 1, 0)] else [(447, 1, 0)])) else (if Nat.ble u 296 then (if Nat.ble u 295 then [(448, 1, 0)] else [(449, 1, 0)]) else (if Nat.ble u 297 then [(456, 1, 0)] else [(450, 1, 0)])))) else (if Nat.ble u 306 then (if Nat.ble u 302 then (if Nat.ble u 300 then (if Nat.ble u 299 then [(457, 1, 0)] else [(451, 1, 0)]) else (if Nat.ble u 301 then [(452, 1, 0)] else [(173, 1, 1)])) else (if Nat.ble u 304 then (if Nat.ble u 303 then [(178, 1, 1)] else [(179, 1, 1)]) else (if Nat.ble u 305 then [(180, 1, 1)] else [(174, 1, 1)]))) else (if Nat.ble u 310 then (if Nat.ble u 308 then (if Nat.ble u 307 then [(181, 1, 1)] else [(175, 1, 1)]) else (if Nat.ble u 309 then [(176, 1, 1)] else [(177, 1, 1)])) else (if Nat.ble u 312 then (if Nat.ble u 311 then [(192, 1, 1)] else [(194, 1, 1), (458, 1, 0)]) else (if Nat.ble u 313 then [(459, 1, 0)] else [(195, 1, 1), (460, 1, 0)])))))) else (if Nat.ble u 345 then (if Nat.ble u 329 then (if Nat.ble u 321 then (if Nat.ble u 317 then (if Nat.ble u 315 then [(193, 1, 1)] else (if Nat.ble u 316 then [(182, 1, 1), (502, 1, 0)] else [(187, 1, 1), (500, 1, 0)])) else (if Nat.ble u 319 then (if Nat.ble u 318 then [(188, 1, 1), (501, 1, 0)] else [(183, 1, 1), (503, 1, 0)]) else (if Nat.ble u 320 then [(189, 1, 1)] else [(184, 1, 1), (504, 1, 0)]))) else (if Nat.ble u 325 then (if Nat.ble u 323 then (if Nat.ble u 322 then [(185, 1, 1)] else [(186, 1, 1)]) else (if Nat.ble u 324 then [(196, 1, 1)] else [(197, 1, 1), (473, 1, 0)])) else (if Nat.ble u 327 then (if Nat.ble u 326 then [(199, 1, 1), (469, 1, 0)] else [(474, 1, 0)]) else (if Nat.ble u 328 then [(198, 1, 1)] else [(482, 1, 0)])))) else (if Nat.ble u 337 then (if Nat.ble u 333 then (if Nat.ble u 331 then (if Nat.ble u 330 then [(477, 1, 0)] else [(478, 1, 0)]) else (if Nat.ble u 332 then [(479, 1, 0)] else [(484, 1, 0)])) else (if Nat.ble u 335 then (if Nat.ble u 334 then [(485, 1, 0)] else [(480, 1, 0)]) else (if Nat.ble u 336 then [(481, 1, 0)] else [(190, 1, 1)]))) else (if Nat.ble u 341 then (if Nat.ble u 339 then (if Nat.ble u 338 then [(191, 1, 1)] else [(486, 1, 0)]) else (if Nat.ble u 340 then [(200, 1, 1)] else [(207, 1, 1)])) else (if Nat.ble u 343 then (if Nat.ble u 342 then [(201, 1, 1)] else [(208, 1, 1)]) else (if Nat.ble u 344 then [(209, 1, 1)] else [(210, 1, 1)]))))) else (if Nat.ble u 361 then (if Nat.ble u 353 then (if Nat.ble u 349 then (if Nat.ble u 347 then (if Nat.ble u 346 then [(203, 1, 1)] else [(204, 1, 1)]) else (if Nat.ble u 348 then [(205, 1, 1)] else [(262, 1, 1)])) else (if Nat.ble u 351 then (if Nat.ble u 350 then [(263, 1, 1)] else [(267, 1, 1)]) else (if Nat.ble u 352 then [(266, 1, 1)] else [(211, 1, 1)]))) else (if Nat.ble u 357 then (if Nat.ble u 355 then (if Nat.ble u 354 then [(212, 1, 1)] else [(217, 1, 1)]) else (if Nat.ble u 356 then [(213, 1, 1)] else [(214, 1, 1)])) else (if Nat.ble u 359 then (if Nat.ble u 358 then [(215, 1, 1)] else [(216, 1, 1)]) else (if Nat.ble u 360 then [(218, 1, 1)] else [(219, 1, 1)])))) else (if Nat.ble u 369 then (if Nat.ble u 365 then (if Nat.ble u 363 then (if Nat.ble u 362 then [(226, 1, 1)] else [(220, 1, 1)]) else (if Nat.ble u 364 then [(227, 1, 1)] else [(221, 1, 1)])) else (if Nat.ble u 367 then (if Nat.ble u 366 then [(228, 1, 1)] else [(223, 1, 1)]) else (if Nat.ble u 368 then [(224, 1, 1)] else [(225, 1, 1)]))) else (if Nat.ble u 373 then (if Nat.ble u 371 then (if Nat.ble u 370 then [(269, 1, 1)] else [(275, 1, 1)]) else (if Nat.ble u 372 then [(270, 1, 1)] else [(276, 1, 1)])) else (if Nat.ble u 375 then (if Nat.ble u 374 then [(272, 1, 1)] else [(273, 1, 1)]) else (if Nat.ble u 376 then [(274, 1, 1)] else [(229, 1, 1)]))))))) else (if Nat.ble u 440 then (if Nat.ble u 408 then (if Nat.ble u 392 then (if Nat.ble u 384 then (if Nat.ble u 380 then (if Nat.ble u 378 then [(238, 1, 1)] else (if Nat.ble u 379 then [(230, 1, 1)] else [(231, 1, 1)])) else (if Nat.ble u 382 then (if Nat.ble u 381 then [(239, 1, 1)] else [(232, 1, 1)]) else (if Nat.ble u 383 then [(240, 1, 1)] else [(234, 1, 1)]))) else (if Nat.ble u 388 then (if Nat.ble u 386 then (if Nat.ble u 385 then [(235, 1, 1)] else [(236, 1, 1)]) else (if Nat.ble u 387 then [(241, 1, 1)] else [(248, 1, 1)])) else (if Nat.ble u 390 then (if Nat.ble u 389 then [(242, 1, 1)] else [(244, 1, 1)]) else (if Nat.ble u 391 then [(245, 1, 1)] else [(246, 1, 1)])))) else (if Nat.ble u 400 then (if Nat.ble u 396 then (if Nat.ble u 394 then (if Nat.ble u 393 then [(249, 1, 1)] else [(250, 1, 1)]) else (if Nat.ble u 395 then [(251, 1, 1)] else [(252, 1, 1)])) else (if Nat.ble u 398 then (if Nat.ble u 397 then [(253, 1, 1)] else [(259, 1, 0)]) else (if Nat.ble u 399 then [(254, 1, 0)] else [(260, 1, 0)]))) else (if Nat.ble u 404 then (if Nat.ble u 402 then (if Nat.ble u 401 then [(255, 1, 0)] else [(256, 1, 0)]) else (if Nat.ble u 403 then [(261, 1, 0)] else [(257, 1, 0)])) else (if Nat.ble u 406 then (if Nat.ble u 405 then [(258, 1, 0)] else [(206, 1, 0)]) else (if Nat.ble u 407 then [(200, 1, 0)] else [(207, 1, 0)]))))) else (if Nat.ble u 424 then (if Nat.ble u 416 then (if Nat.ble u 412 then (if Nat.ble u 410 then (if Nat.ble u 409 then [(202, 1, 0)] else [(209, 1, 0)]) else (if Nat.ble u 411 then [(210, 1, 0)] else [(203, 1, 0)])) else (if Nat.ble u 414 then (if Nat.ble u 413 then [(262, 1, 0)] else [(264, 1, 0)]) else (if Nat.ble u 415 then [(265, 1, 0)] else [(268, 1, 0)]))) else (if Nat.ble u 420 then (if Nat.ble u 418 then (if Nat.ble u 417 then [(218, 1, 0)] else [(219, 1, 0)]) else (if Nat.ble u 419 then [(220, 1, 0)] else [(227, 1, 0)])) else (if Nat.ble u 422 then (if Nat.ble u 421 then [(221, 1, 0)] else [(222, 1, 0)]) else (if Nat.ble u 423 then [(228, 1, 0)] else [(223, 1, 0)])))) else (if Nat.ble u 432 then (if Nat.ble u 428 then (if Nat.ble u 426 then (if Nat.ble u 425 then [(269, 1, 0)] else [(275, 1, 0)]) else (if Nat.ble u 427 then [(271, 1, 0)] else [(272, 1, 0)])) else (if Nat.ble u 430 then (if Nat.ble u 429 then [(277, 1, 0)] else [(280, 1, 0)]) else (if Nat.ble u 431 then [(278, 1, 0)] else [(281, 1, 0)]))) else (if Nat.ble u 436 then (if Nat.ble u 434 then (if Nat.ble u 433 then [(279, 1, 0)] else [(237, 1, 0)]) else (if Nat.ble u 435 then [(229, 1, 0)] else [(238, 1, 0)])) else (if Nat.ble u 438 then (if Nat.ble u 437 then [(230, 1, 0)] else [(231, 1, 0)]) else (if Nat.ble u 439 then [(239, 1, 0)] else [(233, 1, 0)])))))) else (if Nat.ble u 472 then (if Nat.ble u 456 then (if Nat.ble u 448 then (if Nat.ble u 444 then (if Nat.ble u 442 then (if Nat.ble u 441 then [(234, 1, 0)] else [(247, 1, 0)]) else (if Nat.ble u 443 then [(241, 1, 0)] else [(242, 1, 0)])) else (if Nat.ble u 446 then (if Nat.ble u 445 then [(243, 1, 0)] else [(244, 1, 0)]) else (if Nat.ble u 447 then [(282, 1, 1)] else [(288, 1, 1)]))) else (if Nat.ble u 452 then (if Nat.ble u 450 then (if Nat.ble u 449 then [(283, 1, 1)] else [(289, 1, 1)]) else (if Nat.ble u 451 then [(290, 1, 1)] else [(284, 1, 1)])) else (if Nat.ble u 454 then (if Nat.ble u 453 then [(291, 1, 1)] else [(292, 1, 1)]) else (if Nat.ble u 455 then [(285, 1, 1)] else [(286, 1, 1)])))) else (if Nat.ble u 464 then (if Nat.ble u 460 then (if Nat.ble u 458 then (if Nat.ble u 457 then [(287, 1, 1)] else [(329, 1, 1)]) else (if Nat.ble u 459 then [(334, 1, 1)] else [(330, 1, 1)])) else (if Nat.ble u 462 then (if Nat.ble u 461 then [(335, 1, 1)] else [(331, 1, 1)]) else (if Nat.ble u 463 then [(336, 1, 1)] else [(332, 1, 1)]))) else (if Nat.ble u 468 then (if Nat.ble u 466 then (if Nat.ble u 465 then [(333, 1, 1)] else [(293, 1, 1)]) else (if Nat.ble u 467 then [(299, 1, 1)] else [(294, 1, 1)])) else (if Nat.ble u 470 then (if Nat.ble u 469 then [(300, 1, 1)] else [(295, 1, 1)]) else (if Nat.ble u 471 then [(301, 1, 1)] else [(296, 1, 1)]))))) else (if Nat.ble u 488 then (if Nat.ble u 480 then (if Nat.ble u 476 then (if Nat.ble u 474 then (if Nat.ble u 473 then [(297, 1, 1)] else [(298, 1, 1)]) else (if Nat.ble u 475 then [(337, 1, 1)] else [(338, 1, 1)])) else (if Nat.ble u 478 then (if Nat.ble u 477 then [(302, 1, 1)] else [(308, 1, 1)]) else (if Nat.ble u 479 then [(303, 1, 1)] else [(309, 1, 1)]))) else (if Nat.ble u 484 then (if Nat.ble u 482 then (if Nat.ble u 481 then [(304, 1, 1)] else [(310, 1, 1)]) else (if Nat.ble u 483 then [(305, 1, 1)] else [(306, 1, 1)])) else (if Nat.ble u 486 then (if Nat.ble u 485 then [(307, 1, 1)] else [(339, 1, 1)]) else (if Nat.ble u 487 then [(311, 1, 1)] else [(312, 1, 1)])))) else (if Nat.ble u 496 then (if Nat.ble u 492 then (if Nat.ble u 490 then (if Nat.ble u 489 then [(315, 1, 1)] else [(313, 1, 1)]) else (if Nat.ble u 491 then [(314, 1, 1)] else [(316, 1, 1)])) else (if Nat.ble u 494 then (if Nat.ble u 493 then [(321, 1, 1)] else [(317, 1, 1)]) else (if Nat.ble u 495 then [(322, 1, 1)] else [(318, 1, 1)]))) else (if Nat.ble u 500 then (if Nat.ble u 498 then (if Nat.ble u 497 then [(323, 1, 1)] else [(319, 1, 1)]) else (if Nat.ble u 499 then [(320, 1, 1)] else [(324, 1, 1)])) else (if Nat.ble u 502 then (if Nat.ble u 501 then [(327, 1, 1)] else [(328, 1, 1)]) else (if Nat.ble u 503 then [(325, 1, 1)] else [(326, 1, 1)])))))))))
private def GD_p3 : HubGraph := ⟨505, pd_s2_out, pd_s2_in⟩
private theorem pd_s2_prev_inout : checkInOutConsistent GD_p2 = true := rfl
private theorem pd_s2_peel_ok : checkAllHubsPeel GD_p2 19 18 15 10 pd_s2_row = true := rfl
private theorem pd_s2_lift_ok : checkLiftDirect GD_p2 GD_p3 19 18 15 pd_s2_row pd_s2_map = true := rfl

private def pd_ct2_isHub (u : Nat) : Bool := (if Nat.ble u 251 then (if Nat.ble u 125 then (if Nat.ble u 62 then (if Nat.ble u 30 then (if Nat.ble u 14 then (if Nat.ble u 6 then (if Nat.ble u 2 then (if Nat.ble u 0 then true else (if Nat.ble u 1 then true else true)) else (if Nat.ble u 4 then (if Nat.ble u 3 then true else true) else (if Nat.ble u 5 then true else false))) else (if Nat.ble u 10 then (if Nat.ble u 8 then (if Nat.ble u 7 then true else true) else (if Nat.ble u 9 then false else false)) else (if Nat.ble u 12 then (if Nat.ble u 11 then false else false) else (if Nat.ble u 13 then true else true)))) else (if Nat.ble u 22 then (if Nat.ble u 18 then (if Nat.ble u 16 then (if Nat.ble u 15 then true else true) else (if Nat.ble u 17 then false else false)) else (if Nat.ble u 20 then (if Nat.ble u 19 then true else true) else (if Nat.ble u 21 then false else false))) else (if Nat.ble u 26 then (if Nat.ble u 24 then (if Nat.ble u 23 then false else true) else (if Nat.ble u 25 then true else true)) else (if Nat.ble u 28 then (if Nat.ble u 27 then false else false) else (if Nat.ble u 29 then false else false))))) else (if Nat.ble u 46 then (if Nat.ble u 38 then (if Nat.ble u 34 then (if Nat.ble u 32 then (if Nat.ble u 31 then false else true) else (if Nat.ble u 33 then true else true)) else (if Nat.ble u 36 then (if Nat.ble u 35 then true else true) else (if Nat.ble u 37 then false else false))) else (if Nat.ble u 42 then (if Nat.ble u 40 then (if Nat.ble u 39 then false else true) else (if Nat.ble u 41 then true else false)) else (if Nat.ble u 44 then (if Nat.ble u 43 then true else true) else (if Nat.ble u 45 then false else true)))) else (if Nat.ble u 54 then (if Nat.ble u 50 then (if Nat.ble u 48 then (if Nat.ble u 47 then true else true) else (if Nat.ble u 49 then true else true)) else (if Nat.ble u 52 then (if Nat.ble u 51 then false else true) else (if Nat.ble u 53 then true else true))) else (if Nat.ble u 58 then (if Nat.ble u 56 then (if Nat.ble u 55 then false else true) else (if Nat.ble u 57 then true else false)) else (if Nat.ble u 60 then (if Nat.ble u 59 then false else false) else (if Nat.ble u 61 then false else true)))))) else (if Nat.ble u 93 then (if Nat.ble u 77 then (if Nat.ble u 69 then (if Nat.ble u 65 then (if Nat.ble u 63 then true else (if Nat.ble u 64 then false else true)) else (if Nat.ble u 67 then (if Nat.ble u 66 then false else true) else (if Nat.ble u 68 then false else false))) else (if Nat.ble u 73 then (if Nat.ble u 71 then (if Nat.ble u 70 then true else true) else (if Nat.ble u 72 then false else false)) else (if Nat.ble u 75 then (if Nat.ble u 74 then false else false) else (if Nat.ble u 76 then false else true)))) else (if Nat.ble u 85 then (if Nat.ble u 81 then (if Nat.ble u 79 then (if Nat.ble u 78 then true else false) else (if Nat.ble u 80 then false else false)) else (if Nat.ble u 83 then (if Nat.ble u 82 then false else false) else (if Nat.ble u 84 then true else false))) else (if Nat.ble u 89 then (if Nat.ble u 87 then (if Nat.ble u 86 then false else false) else (if Nat.ble u 88 then false else false)) else (if Nat.ble u 91 then (if Nat.ble u 90 then false else false) else (if Nat.ble u 92 then false else false))))) else (if Nat.ble u 109 then (if Nat.ble u 101 then (if Nat.ble u 97 then (if Nat.ble u 95 then (if Nat.ble u 94 then false else false) else (if Nat.ble u 96 then false else false)) else (if Nat.ble u 99 then (if Nat.ble u 98 then true else true) else (if Nat.ble u 100 then true else true))) else (if Nat.ble u 105 then (if Nat.ble u 103 then (if Nat.ble u 102 then true else false) else (if Nat.ble u 104 then true else false)) else (if Nat.ble u 107 then (if Nat.ble u 106 then true else true) else (if Nat.ble u 108 then true else false)))) else (if Nat.ble u 117 then (if Nat.ble u 113 then (if Nat.ble u 111 then (if Nat.ble u 110 then false else false) else (if Nat.ble u 112 then false else true)) else (if Nat.ble u 115 then (if Nat.ble u 114 then true else true) else (if Nat.ble u 116 then true else true))) else (if Nat.ble u 121 then (if Nat.ble u 119 then (if Nat.ble u 118 then false else false) else (if Nat.ble u 120 then false else false)) else (if Nat.ble u 123 then (if Nat.ble u 122 then true else true) else (if Nat.ble u 124 then false else false))))))) else (if Nat.ble u 188 then (if Nat.ble u 156 then (if Nat.ble u 140 then (if Nat.ble u 132 then (if Nat.ble u 128 then (if Nat.ble u 126 then true else (if Nat.ble u 127 then true else false)) else (if Nat.ble u 130 then (if Nat.ble u 129 then false else true) else (if Nat.ble u 131 then true else true))) else (if Nat.ble u 136 then (if Nat.ble u 134 then (if Nat.ble u 133 then false else true) else (if Nat.ble u 135 then false else false)) else (if Nat.ble u 138 then (if Nat.ble u 137 then true else false) else (if Nat.ble u 139 then false else true)))) else (if Nat.ble u 148 then (if Nat.ble u 144 then (if Nat.ble u 142 then (if Nat.ble u 141 then false else false) else (if Nat.ble u 143 then true else true)) else (if Nat.ble u 146 then (if Nat.ble u 145 then false else false) else (if Nat.ble u 147 then true else false))) else (if Nat.ble u 152 then (if Nat.ble u 150 then (if Nat.ble u 149 then false else false) else (if Nat.ble u 151 then false else false)) else (if Nat.ble u 154 then (if Nat.ble u 153 then false else false) else (if Nat.ble u 155 then true else false))))) else (if Nat.ble u 172 then (if Nat.ble u 164 then (if Nat.ble u 160 then (if Nat.ble u 158 then (if Nat.ble u 157 then false else false) else (if Nat.ble u 159 then false else false)) else (if Nat.ble u 162 then (if Nat.ble u 161 then false else false) else (if Nat.ble u 163 then false else false))) else (if Nat.ble u 168 then (if Nat.ble u 166 then (if Nat.ble u 165 then true else true) else (if Nat.ble u 167 then true else false)) else (if Nat.ble u 170 then (if Nat.ble u 169 then false else false) else (if Nat.ble u 171 then false else false)))) else (if Nat.ble u 180 then (if Nat.ble u 176 then (if Nat.ble u 174 then (if Nat.ble u 173 then true else true) else (if Nat.ble u 175 then false else false)) else (if Nat.ble u 178 then (if Nat.ble u 177 then true else false) else (if Nat.ble u 179 then false else false))) else (if Nat.ble u 184 then (if Nat.ble u 182 then (if Nat.ble u 181 then false else true) else (if Nat.ble u 183 then true else true)) else (if Nat.ble u 186 then (if Nat.ble u 185 then false else true) else (if Nat.ble u 187 then false else false)))))) else (if Nat.ble u 219 then (if Nat.ble u 203 then (if Nat.ble u 195 then (if Nat.ble u 191 then (if Nat.ble u 189 then false else (if Nat.ble u 190 then false else true)) else (if Nat.ble u 193 then (if Nat.ble u 192 then false else false) else (if Nat.ble u 194 then false else false))) else (if Nat.ble u 199 then (if Nat.ble u 197 then (if Nat.ble u 196 then false else false) else (if Nat.ble u 198 then false else false)) else (if Nat.ble u 201 then (if Nat.ble u 200 then true else true) else (if Nat.ble u 202 then false else true)))) else (if Nat.ble u 211 then (if Nat.ble u 207 then (if Nat.ble u 205 then (if Nat.ble u 204 then false else false) else (if Nat.ble u 206 then false else true)) else (if Nat.ble u 209 then (if Nat.ble u 208 then false else true) else (if Nat.ble u 210 then true else false))) else (if Nat.ble u 215 then (if Nat.ble u 213 then (if Nat.ble u 212 then false else false) else (if Nat.ble u 214 then false else false)) else (if Nat.ble u 217 then (if Nat.ble u 216 then false else false) else (if Nat.ble u 218 then true else true))))) else (if Nat.ble u 235 then (if Nat.ble u 227 then (if Nat.ble u 223 then (if Nat.ble u 221 then (if Nat.ble u 220 then true else true) else (if Nat.ble u 222 then true else true)) else (if Nat.ble u 225 then (if Nat.ble u 224 then false else false) else (if Nat.ble u 226 then false else true))) else (if Nat.ble u 231 then (if Nat.ble u 229 then (if Nat.ble u 228 then true else true) else (if Nat.ble u 230 then true else true)) else (if Nat.ble u 233 then (if Nat.ble u 232 then false else false) else (if Nat.ble u 234 then true else true)))) else (if Nat.ble u 243 then (if Nat.ble u 239 then (if Nat.ble u 237 then (if Nat.ble u 236 then false else false) else (if Nat.ble u 238 then true else true)) else (if Nat.ble u 241 then (if Nat.ble u 240 then false else true) else (if Nat.ble u 242 then true else false))) else (if Nat.ble u 247 then (if Nat.ble u 245 then (if Nat.ble u 244 then true else false) else (if Nat.ble u 246 then false else false)) else (if Nat.ble u 249 then (if Nat.ble u 248 then false else true) else (if Nat.ble u 250 then false else false)))))))) else (if Nat.ble u 377 then (if Nat.ble u 314 then (if Nat.ble u 282 then (if Nat.ble u 266 then (if Nat.ble u 258 then (if Nat.ble u 254 then (if Nat.ble u 252 then true else (if Nat.ble u 253 then false else false)) else (if Nat.ble u 256 then (if Nat.ble u 255 then false else true) else (if Nat.ble u 257 then false else true))) else (if Nat.ble u 262 then (if Nat.ble u 260 then (if Nat.ble u 259 then true else true) else (if Nat.ble u 261 then false else true)) else (if Nat.ble u 264 then (if Nat.ble u 263 then false else false) else (if Nat.ble u 265 then false else false)))) else (if Nat.ble u 274 then (if Nat.ble u 270 then (if Nat.ble u 268 then (if Nat.ble u 267 then false else false) else (if Nat.ble u 269 then true else false)) else (if Nat.ble u 272 then (if Nat.ble u 271 then false else true) else (if Nat.ble u 273 then false else false))) else (if Nat.ble u 278 then (if Nat.ble u 276 then (if Nat.ble u 275 then true else false) else (if Nat.ble u 277 then false else false)) else (if Nat.ble u 280 then (if Nat.ble u 279 then false else false) else (if Nat.ble u 281 then false else true))))) else (if Nat.ble u 298 then (if Nat.ble u 290 then (if Nat.ble u 286 then (if Nat.ble u 284 then (if Nat.ble u 283 then true else false) else (if Nat.ble u 285 then true else true)) else (if Nat.ble u 288 then (if Nat.ble u 287 then false else true) else (if Nat.ble u 289 then false else false))) else (if Nat.ble u 294 then (if Nat.ble u 292 then (if Nat.ble u 291 then false else false) else (if Nat.ble u 293 then false else false)) else (if Nat.ble u 296 then (if Nat.ble u 295 then false else false) else (if Nat.ble u 297 then false else false)))) else (if Nat.ble u 306 then (if Nat.ble u 302 then (if Nat.ble u 300 then (if Nat.ble u 299 then false else false) else (if Nat.ble u 301 then false else false)) else (if Nat.ble u 304 then (if Nat.ble u 303 then false else false) else (if Nat.ble u 305 then false else false))) else (if Nat.ble u 310 then (if Nat.ble u 308 then (if Nat.ble u 307 then false else false) else (if Nat.ble u 309 then false else false)) else (if Nat.ble u 312 then (if Nat.ble u 311 then false else true) else (if Nat.ble u 313 then false else true)))))) else (if Nat.ble u 345 then (if Nat.ble u 329 then (if Nat.ble u 321 then (if Nat.ble u 317 then (if Nat.ble u 315 then false else (if Nat.ble u 316 then true else true)) else (if Nat.ble u 319 then (if Nat.ble u 318 then true else true) else (if Nat.ble u 320 then false else true))) else (if Nat.ble u 325 then (if Nat.ble u 323 then (if Nat.ble u 322 then false else false) else (if Nat.ble u 324 then false else true)) else (if Nat.ble u 327 then (if Nat.ble u 326 then true else false) else (if Nat.ble u 328 then false else false)))) else (if Nat.ble u 337 then (if Nat.ble u 333 then (if Nat.ble u 331 then (if Nat.ble u 330 then false else false) else (if Nat.ble u 332 then false else false)) else (if Nat.ble u 335 then (if Nat.ble u 334 then false else false) else (if Nat.ble u 336 then false else false))) else (if Nat.ble u 341 then (if Nat.ble u 339 then (if Nat.ble u 338 then false else false) else (if Nat.ble u 340 then false else false)) else (if Nat.ble u 343 then (if Nat.ble u 342 then false else false) else (if Nat.ble u 344 then false else false))))) else (if Nat.ble u 361 then (if Nat.ble u 353 then (if Nat.ble u 349 then (if Nat.ble u 347 then (if Nat.ble u 346 then false else false) else (if Nat.ble u 348 then false else false)) else (if Nat.ble u 351 then (if Nat.ble u 350 then false else false) else (if Nat.ble u 352 then false else false))) else (if Nat.ble u 357 then (if Nat.ble u 355 then (if Nat.ble u 354 then false else false) else (if Nat.ble u 356 then false else false)) else (if Nat.ble u 359 then (if Nat.ble u 358 then false else false) else (if Nat.ble u 360 then false else false)))) else (if Nat.ble u 369 then (if Nat.ble u 365 then (if Nat.ble u 363 then (if Nat.ble u 362 then false else false) else (if Nat.ble u 364 then false else false)) else (if Nat.ble u 367 then (if Nat.ble u 366 then false else false) else (if Nat.ble u 368 then false else false))) else (if Nat.ble u 373 then (if Nat.ble u 371 then (if Nat.ble u 370 then false else false) else (if Nat.ble u 372 then false else false)) else (if Nat.ble u 375 then (if Nat.ble u 374 then false else false) else (if Nat.ble u 376 then false else false))))))) else (if Nat.ble u 440 then (if Nat.ble u 408 then (if Nat.ble u 392 then (if Nat.ble u 384 then (if Nat.ble u 380 then (if Nat.ble u 378 then false else (if Nat.ble u 379 then false else false)) else (if Nat.ble u 382 then (if Nat.ble u 381 then false else false) else (if Nat.ble u 383 then false else false))) else (if Nat.ble u 388 then (if Nat.ble u 386 then (if Nat.ble u 385 then false else false) else (if Nat.ble u 387 then false else false)) else (if Nat.ble u 390 then (if Nat.ble u 389 then false else false) else (if Nat.ble u 391 then false else false)))) else (if Nat.ble u 400 then (if Nat.ble u 396 then (if Nat.ble u 394 then (if Nat.ble u 393 then false else false) else (if Nat.ble u 395 then false else false)) else (if Nat.ble u 398 then (if Nat.ble u 397 then false else false) else (if Nat.ble u 399 then true else false))) else (if Nat.ble u 404 then (if Nat.ble u 402 then (if Nat.ble u 401 then true else true) else (if Nat.ble u 403 then true else false)) else (if Nat.ble u 406 then (if Nat.ble u 405 then false else false) else (if Nat.ble u 407 then false else false))))) else (if Nat.ble u 424 then (if Nat.ble u 416 then (if Nat.ble u 412 then (if Nat.ble u 410 then (if Nat.ble u 409 then false else false) else (if Nat.ble u 411 then false else false)) else (if Nat.ble u 414 then (if Nat.ble u 413 then true else false) else (if Nat.ble u 415 then false else false))) else (if Nat.ble u 420 then (if Nat.ble u 418 then (if Nat.ble u 417 then true else false) else (if Nat.ble u 419 then false else true)) else (if Nat.ble u 422 then (if Nat.ble u 421 then false else false) else (if Nat.ble u 423 then false else false)))) else (if Nat.ble u 432 then (if Nat.ble u 428 then (if Nat.ble u 426 then (if Nat.ble u 425 then false else false) else (if Nat.ble u 427 then false else false)) else (if Nat.ble u 430 then (if Nat.ble u 429 then false else false) else (if Nat.ble u 431 then false else false))) else (if Nat.ble u 436 then (if Nat.ble u 434 then (if Nat.ble u 433 then false else false) else (if Nat.ble u 435 then false else false)) else (if Nat.ble u 438 then (if Nat.ble u 437 then false else false) else (if Nat.ble u 439 then true else false)))))) else (if Nat.ble u 472 then (if Nat.ble u 456 then (if Nat.ble u 448 then (if Nat.ble u 444 then (if Nat.ble u 442 then (if Nat.ble u 441 then false else false) else (if Nat.ble u 443 then false else false)) else (if Nat.ble u 446 then (if Nat.ble u 445 then false else false) else (if Nat.ble u 447 then true else true))) else (if Nat.ble u 452 then (if Nat.ble u 450 then (if Nat.ble u 449 then false else true) else (if Nat.ble u 451 then true else true)) else (if Nat.ble u 454 then (if Nat.ble u 453 then false else false) else (if Nat.ble u 455 then false else true)))) else (if Nat.ble u 464 then (if Nat.ble u 460 then (if Nat.ble u 458 then (if Nat.ble u 457 then true else true) else (if Nat.ble u 459 then true else true)) else (if Nat.ble u 462 then (if Nat.ble u 461 then false else false) else (if Nat.ble u 463 then false else false))) else (if Nat.ble u 468 then (if Nat.ble u 466 then (if Nat.ble u 465 then false else false) else (if Nat.ble u 467 then false else false)) else (if Nat.ble u 470 then (if Nat.ble u 469 then true else false) else (if Nat.ble u 471 then false else false))))) else (if Nat.ble u 488 then (if Nat.ble u 480 then (if Nat.ble u 476 then (if Nat.ble u 474 then (if Nat.ble u 473 then true else true) else (if Nat.ble u 475 then false else false)) else (if Nat.ble u 478 then (if Nat.ble u 477 then true else true) else (if Nat.ble u 479 then true else true))) else (if Nat.ble u 484 then (if Nat.ble u 482 then (if Nat.ble u 481 then true else false) else (if Nat.ble u 483 then false else true)) else (if Nat.ble u 486 then (if Nat.ble u 485 then true else true) else (if Nat.ble u 487 then false else false)))) else (if Nat.ble u 496 then (if Nat.ble u 492 then (if Nat.ble u 490 then (if Nat.ble u 489 then false else false) else (if Nat.ble u 491 then false else false)) else (if Nat.ble u 494 then (if Nat.ble u 493 then false else false) else (if Nat.ble u 495 then false else false))) else (if Nat.ble u 500 then (if Nat.ble u 498 then (if Nat.ble u 497 then false else false) else (if Nat.ble u 499 then false else false)) else (if Nat.ble u 502 then (if Nat.ble u 501 then false else false) else (if Nat.ble u 503 then false else false)))))))))
private def pd_ct2_hubId (u : Nat) : Nat := (if Nat.ble u 251 then (if Nat.ble u 125 then (if Nat.ble u 62 then (if Nat.ble u 30 then (if Nat.ble u 14 then (if Nat.ble u 6 then (if Nat.ble u 2 then (if Nat.ble u 0 then 0 else (if Nat.ble u 1 then 1 else 2)) else (if Nat.ble u 4 then (if Nat.ble u 3 then 3 else 4) else (if Nat.ble u 5 then 5 else 0))) else (if Nat.ble u 10 then (if Nat.ble u 8 then (if Nat.ble u 7 then 6 else 7) else (if Nat.ble u 9 then 0 else 0)) else (if Nat.ble u 12 then (if Nat.ble u 11 then 0 else 0) else (if Nat.ble u 13 then 8 else 9)))) else (if Nat.ble u 22 then (if Nat.ble u 18 then (if Nat.ble u 16 then (if Nat.ble u 15 then 10 else 11) else (if Nat.ble u 17 then 0 else 0)) else (if Nat.ble u 20 then (if Nat.ble u 19 then 12 else 13) else (if Nat.ble u 21 then 0 else 0))) else (if Nat.ble u 26 then (if Nat.ble u 24 then (if Nat.ble u 23 then 0 else 14) else (if Nat.ble u 25 then 15 else 16)) else (if Nat.ble u 28 then (if Nat.ble u 27 then 0 else 0) else (if Nat.ble u 29 then 0 else 0))))) else (if Nat.ble u 46 then (if Nat.ble u 38 then (if Nat.ble u 34 then (if Nat.ble u 32 then (if Nat.ble u 31 then 0 else 17) else (if Nat.ble u 33 then 18 else 19)) else (if Nat.ble u 36 then (if Nat.ble u 35 then 20 else 21) else (if Nat.ble u 37 then 0 else 0))) else (if Nat.ble u 42 then (if Nat.ble u 40 then (if Nat.ble u 39 then 0 else 22) else (if Nat.ble u 41 then 23 else 0)) else (if Nat.ble u 44 then (if Nat.ble u 43 then 24 else 25) else (if Nat.ble u 45 then 0 else 26)))) else (if Nat.ble u 54 then (if Nat.ble u 50 then (if Nat.ble u 48 then (if Nat.ble u 47 then 27 else 28) else (if Nat.ble u 49 then 29 else 30)) else (if Nat.ble u 52 then (if Nat.ble u 51 then 0 else 31) else (if Nat.ble u 53 then 32 else 33))) else (if Nat.ble u 58 then (if Nat.ble u 56 then (if Nat.ble u 55 then 0 else 34) else (if Nat.ble u 57 then 35 else 0)) else (if Nat.ble u 60 then (if Nat.ble u 59 then 0 else 0) else (if Nat.ble u 61 then 0 else 36)))))) else (if Nat.ble u 93 then (if Nat.ble u 77 then (if Nat.ble u 69 then (if Nat.ble u 65 then (if Nat.ble u 63 then 37 else (if Nat.ble u 64 then 0 else 38)) else (if Nat.ble u 67 then (if Nat.ble u 66 then 0 else 39) else (if Nat.ble u 68 then 0 else 0))) else (if Nat.ble u 73 then (if Nat.ble u 71 then (if Nat.ble u 70 then 40 else 41) else (if Nat.ble u 72 then 0 else 0)) else (if Nat.ble u 75 then (if Nat.ble u 74 then 0 else 0) else (if Nat.ble u 76 then 0 else 42)))) else (if Nat.ble u 85 then (if Nat.ble u 81 then (if Nat.ble u 79 then (if Nat.ble u 78 then 43 else 0) else (if Nat.ble u 80 then 0 else 0)) else (if Nat.ble u 83 then (if Nat.ble u 82 then 0 else 0) else (if Nat.ble u 84 then 44 else 0))) else (if Nat.ble u 89 then (if Nat.ble u 87 then (if Nat.ble u 86 then 0 else 0) else (if Nat.ble u 88 then 0 else 0)) else (if Nat.ble u 91 then (if Nat.ble u 90 then 0 else 0) else (if Nat.ble u 92 then 0 else 0))))) else (if Nat.ble u 109 then (if Nat.ble u 101 then (if Nat.ble u 97 then (if Nat.ble u 95 then (if Nat.ble u 94 then 0 else 0) else (if Nat.ble u 96 then 0 else 0)) else (if Nat.ble u 99 then (if Nat.ble u 98 then 45 else 46) else (if Nat.ble u 100 then 47 else 48))) else (if Nat.ble u 105 then (if Nat.ble u 103 then (if Nat.ble u 102 then 49 else 0) else (if Nat.ble u 104 then 50 else 0)) else (if Nat.ble u 107 then (if Nat.ble u 106 then 51 else 52) else (if Nat.ble u 108 then 53 else 0)))) else (if Nat.ble u 117 then (if Nat.ble u 113 then (if Nat.ble u 111 then (if Nat.ble u 110 then 0 else 0) else (if Nat.ble u 112 then 0 else 54)) else (if Nat.ble u 115 then (if Nat.ble u 114 then 55 else 56) else (if Nat.ble u 116 then 57 else 58))) else (if Nat.ble u 121 then (if Nat.ble u 119 then (if Nat.ble u 118 then 0 else 0) else (if Nat.ble u 120 then 0 else 0)) else (if Nat.ble u 123 then (if Nat.ble u 122 then 59 else 60) else (if Nat.ble u 124 then 0 else 0))))))) else (if Nat.ble u 188 then (if Nat.ble u 156 then (if Nat.ble u 140 then (if Nat.ble u 132 then (if Nat.ble u 128 then (if Nat.ble u 126 then 61 else (if Nat.ble u 127 then 62 else 0)) else (if Nat.ble u 130 then (if Nat.ble u 129 then 0 else 63) else (if Nat.ble u 131 then 64 else 65))) else (if Nat.ble u 136 then (if Nat.ble u 134 then (if Nat.ble u 133 then 0 else 66) else (if Nat.ble u 135 then 0 else 0)) else (if Nat.ble u 138 then (if Nat.ble u 137 then 67 else 0) else (if Nat.ble u 139 then 0 else 68)))) else (if Nat.ble u 148 then (if Nat.ble u 144 then (if Nat.ble u 142 then (if Nat.ble u 141 then 0 else 0) else (if Nat.ble u 143 then 69 else 70)) else (if Nat.ble u 146 then (if Nat.ble u 145 then 0 else 0) else (if Nat.ble u 147 then 71 else 0))) else (if Nat.ble u 152 then (if Nat.ble u 150 then (if Nat.ble u 149 then 0 else 0) else (if Nat.ble u 151 then 0 else 0)) else (if Nat.ble u 154 then (if Nat.ble u 153 then 0 else 0) else (if Nat.ble u 155 then 72 else 0))))) else (if Nat.ble u 172 then (if Nat.ble u 164 then (if Nat.ble u 160 then (if Nat.ble u 158 then (if Nat.ble u 157 then 0 else 0) else (if Nat.ble u 159 then 0 else 0)) else (if Nat.ble u 162 then (if Nat.ble u 161 then 0 else 0) else (if Nat.ble u 163 then 0 else 0))) else (if Nat.ble u 168 then (if Nat.ble u 166 then (if Nat.ble u 165 then 73 else 74) else (if Nat.ble u 167 then 75 else 0)) else (if Nat.ble u 170 then (if Nat.ble u 169 then 0 else 0) else (if Nat.ble u 171 then 0 else 0)))) else (if Nat.ble u 180 then (if Nat.ble u 176 then (if Nat.ble u 174 then (if Nat.ble u 173 then 76 else 77) else (if Nat.ble u 175 then 0 else 0)) else (if Nat.ble u 178 then (if Nat.ble u 177 then 78 else 0) else (if Nat.ble u 179 then 0 else 0))) else (if Nat.ble u 184 then (if Nat.ble u 182 then (if Nat.ble u 181 then 0 else 79) else (if Nat.ble u 183 then 80 else 81)) else (if Nat.ble u 186 then (if Nat.ble u 185 then 0 else 82) else (if Nat.ble u 187 then 0 else 0)))))) else (if Nat.ble u 219 then (if Nat.ble u 203 then (if Nat.ble u 195 then (if Nat.ble u 191 then (if Nat.ble u 189 then 0 else (if Nat.ble u 190 then 0 else 83)) else (if Nat.ble u 193 then (if Nat.ble u 192 then 0 else 0) else (if Nat.ble u 194 then 0 else 0))) else (if Nat.ble u 199 then (if Nat.ble u 197 then (if Nat.ble u 196 then 0 else 0) else (if Nat.ble u 198 then 0 else 0)) else (if Nat.ble u 201 then (if Nat.ble u 200 then 84 else 85) else (if Nat.ble u 202 then 0 else 86)))) else (if Nat.ble u 211 then (if Nat.ble u 207 then (if Nat.ble u 205 then (if Nat.ble u 204 then 0 else 0) else (if Nat.ble u 206 then 0 else 87)) else (if Nat.ble u 209 then (if Nat.ble u 208 then 0 else 88) else (if Nat.ble u 210 then 89 else 0))) else (if Nat.ble u 215 then (if Nat.ble u 213 then (if Nat.ble u 212 then 0 else 0) else (if Nat.ble u 214 then 0 else 0)) else (if Nat.ble u 217 then (if Nat.ble u 216 then 0 else 0) else (if Nat.ble u 218 then 90 else 91))))) else (if Nat.ble u 235 then (if Nat.ble u 227 then (if Nat.ble u 223 then (if Nat.ble u 221 then (if Nat.ble u 220 then 92 else 93) else (if Nat.ble u 222 then 94 else 95)) else (if Nat.ble u 225 then (if Nat.ble u 224 then 0 else 0) else (if Nat.ble u 226 then 0 else 96))) else (if Nat.ble u 231 then (if Nat.ble u 229 then (if Nat.ble u 228 then 97 else 98) else (if Nat.ble u 230 then 99 else 100)) else (if Nat.ble u 233 then (if Nat.ble u 232 then 0 else 0) else (if Nat.ble u 234 then 101 else 102)))) else (if Nat.ble u 243 then (if Nat.ble u 239 then (if Nat.ble u 237 then (if Nat.ble u 236 then 0 else 0) else (if Nat.ble u 238 then 103 else 104)) else (if Nat.ble u 241 then (if Nat.ble u 240 then 0 else 105) else (if Nat.ble u 242 then 106 else 0))) else (if Nat.ble u 247 then (if Nat.ble u 245 then (if Nat.ble u 244 then 107 else 0) else (if Nat.ble u 246 then 0 else 0)) else (if Nat.ble u 249 then (if Nat.ble u 248 then 0 else 108) else (if Nat.ble u 250 then 0 else 0)))))))) else (if Nat.ble u 377 then (if Nat.ble u 314 then (if Nat.ble u 282 then (if Nat.ble u 266 then (if Nat.ble u 258 then (if Nat.ble u 254 then (if Nat.ble u 252 then 109 else (if Nat.ble u 253 then 0 else 0)) else (if Nat.ble u 256 then (if Nat.ble u 255 then 0 else 110) else (if Nat.ble u 257 then 0 else 111))) else (if Nat.ble u 262 then (if Nat.ble u 260 then (if Nat.ble u 259 then 112 else 113) else (if Nat.ble u 261 then 0 else 114)) else (if Nat.ble u 264 then (if Nat.ble u 263 then 0 else 0) else (if Nat.ble u 265 then 0 else 0)))) else (if Nat.ble u 274 then (if Nat.ble u 270 then (if Nat.ble u 268 then (if Nat.ble u 267 then 0 else 0) else (if Nat.ble u 269 then 115 else 0)) else (if Nat.ble u 272 then (if Nat.ble u 271 then 0 else 116) else (if Nat.ble u 273 then 0 else 0))) else (if Nat.ble u 278 then (if Nat.ble u 276 then (if Nat.ble u 275 then 117 else 0) else (if Nat.ble u 277 then 0 else 0)) else (if Nat.ble u 280 then (if Nat.ble u 279 then 0 else 0) else (if Nat.ble u 281 then 0 else 118))))) else (if Nat.ble u 298 then (if Nat.ble u 290 then (if Nat.ble u 286 then (if Nat.ble u 284 then (if Nat.ble u 283 then 119 else 0) else (if Nat.ble u 285 then 120 else 121)) else (if Nat.ble u 288 then (if Nat.ble u 287 then 0 else 122) else (if Nat.ble u 289 then 0 else 0))) else (if Nat.ble u 294 then (if Nat.ble u 292 then (if Nat.ble u 291 then 0 else 0) else (if Nat.ble u 293 then 0 else 0)) else (if Nat.ble u 296 then (if Nat.ble u 295 then 0 else 0) else (if Nat.ble u 297 then 0 else 0)))) else (if Nat.ble u 306 then (if Nat.ble u 302 then (if Nat.ble u 300 then (if Nat.ble u 299 then 0 else 0) else (if Nat.ble u 301 then 0 else 0)) else (if Nat.ble u 304 then (if Nat.ble u 303 then 0 else 0) else (if Nat.ble u 305 then 0 else 0))) else (if Nat.ble u 310 then (if Nat.ble u 308 then (if Nat.ble u 307 then 0 else 0) else (if Nat.ble u 309 then 0 else 0)) else (if Nat.ble u 312 then (if Nat.ble u 311 then 0 else 123) else (if Nat.ble u 313 then 0 else 124)))))) else (if Nat.ble u 345 then (if Nat.ble u 329 then (if Nat.ble u 321 then (if Nat.ble u 317 then (if Nat.ble u 315 then 0 else (if Nat.ble u 316 then 125 else 126)) else (if Nat.ble u 319 then (if Nat.ble u 318 then 127 else 128) else (if Nat.ble u 320 then 0 else 129))) else (if Nat.ble u 325 then (if Nat.ble u 323 then (if Nat.ble u 322 then 0 else 0) else (if Nat.ble u 324 then 0 else 130)) else (if Nat.ble u 327 then (if Nat.ble u 326 then 131 else 0) else (if Nat.ble u 328 then 0 else 0)))) else (if Nat.ble u 337 then (if Nat.ble u 333 then (if Nat.ble u 331 then (if Nat.ble u 330 then 0 else 0) else (if Nat.ble u 332 then 0 else 0)) else (if Nat.ble u 335 then (if Nat.ble u 334 then 0 else 0) else (if Nat.ble u 336 then 0 else 0))) else (if Nat.ble u 341 then (if Nat.ble u 339 then (if Nat.ble u 338 then 0 else 0) else (if Nat.ble u 340 then 0 else 0)) else (if Nat.ble u 343 then (if Nat.ble u 342 then 0 else 0) else (if Nat.ble u 344 then 0 else 0))))) else (if Nat.ble u 361 then (if Nat.ble u 353 then (if Nat.ble u 349 then (if Nat.ble u 347 then (if Nat.ble u 346 then 0 else 0) else (if Nat.ble u 348 then 0 else 0)) else (if Nat.ble u 351 then (if Nat.ble u 350 then 0 else 0) else (if Nat.ble u 352 then 0 else 0))) else (if Nat.ble u 357 then (if Nat.ble u 355 then (if Nat.ble u 354 then 0 else 0) else (if Nat.ble u 356 then 0 else 0)) else (if Nat.ble u 359 then (if Nat.ble u 358 then 0 else 0) else (if Nat.ble u 360 then 0 else 0)))) else (if Nat.ble u 369 then (if Nat.ble u 365 then (if Nat.ble u 363 then (if Nat.ble u 362 then 0 else 0) else (if Nat.ble u 364 then 0 else 0)) else (if Nat.ble u 367 then (if Nat.ble u 366 then 0 else 0) else (if Nat.ble u 368 then 0 else 0))) else (if Nat.ble u 373 then (if Nat.ble u 371 then (if Nat.ble u 370 then 0 else 0) else (if Nat.ble u 372 then 0 else 0)) else (if Nat.ble u 375 then (if Nat.ble u 374 then 0 else 0) else (if Nat.ble u 376 then 0 else 0))))))) else (if Nat.ble u 440 then (if Nat.ble u 408 then (if Nat.ble u 392 then (if Nat.ble u 384 then (if Nat.ble u 380 then (if Nat.ble u 378 then 0 else (if Nat.ble u 379 then 0 else 0)) else (if Nat.ble u 382 then (if Nat.ble u 381 then 0 else 0) else (if Nat.ble u 383 then 0 else 0))) else (if Nat.ble u 388 then (if Nat.ble u 386 then (if Nat.ble u 385 then 0 else 0) else (if Nat.ble u 387 then 0 else 0)) else (if Nat.ble u 390 then (if Nat.ble u 389 then 0 else 0) else (if Nat.ble u 391 then 0 else 0)))) else (if Nat.ble u 400 then (if Nat.ble u 396 then (if Nat.ble u 394 then (if Nat.ble u 393 then 0 else 0) else (if Nat.ble u 395 then 0 else 0)) else (if Nat.ble u 398 then (if Nat.ble u 397 then 0 else 0) else (if Nat.ble u 399 then 132 else 0))) else (if Nat.ble u 404 then (if Nat.ble u 402 then (if Nat.ble u 401 then 133 else 134) else (if Nat.ble u 403 then 135 else 0)) else (if Nat.ble u 406 then (if Nat.ble u 405 then 0 else 0) else (if Nat.ble u 407 then 0 else 0))))) else (if Nat.ble u 424 then (if Nat.ble u 416 then (if Nat.ble u 412 then (if Nat.ble u 410 then (if Nat.ble u 409 then 0 else 0) else (if Nat.ble u 411 then 0 else 0)) else (if Nat.ble u 414 then (if Nat.ble u 413 then 136 else 0) else (if Nat.ble u 415 then 0 else 0))) else (if Nat.ble u 420 then (if Nat.ble u 418 then (if Nat.ble u 417 then 137 else 0) else (if Nat.ble u 419 then 0 else 138)) else (if Nat.ble u 422 then (if Nat.ble u 421 then 0 else 0) else (if Nat.ble u 423 then 0 else 0)))) else (if Nat.ble u 432 then (if Nat.ble u 428 then (if Nat.ble u 426 then (if Nat.ble u 425 then 0 else 0) else (if Nat.ble u 427 then 0 else 0)) else (if Nat.ble u 430 then (if Nat.ble u 429 then 0 else 0) else (if Nat.ble u 431 then 0 else 0))) else (if Nat.ble u 436 then (if Nat.ble u 434 then (if Nat.ble u 433 then 0 else 0) else (if Nat.ble u 435 then 0 else 0)) else (if Nat.ble u 438 then (if Nat.ble u 437 then 0 else 0) else (if Nat.ble u 439 then 139 else 0)))))) else (if Nat.ble u 472 then (if Nat.ble u 456 then (if Nat.ble u 448 then (if Nat.ble u 444 then (if Nat.ble u 442 then (if Nat.ble u 441 then 0 else 0) else (if Nat.ble u 443 then 0 else 0)) else (if Nat.ble u 446 then (if Nat.ble u 445 then 0 else 0) else (if Nat.ble u 447 then 140 else 141))) else (if Nat.ble u 452 then (if Nat.ble u 450 then (if Nat.ble u 449 then 0 else 142) else (if Nat.ble u 451 then 143 else 144)) else (if Nat.ble u 454 then (if Nat.ble u 453 then 0 else 0) else (if Nat.ble u 455 then 0 else 145)))) else (if Nat.ble u 464 then (if Nat.ble u 460 then (if Nat.ble u 458 then (if Nat.ble u 457 then 146 else 147) else (if Nat.ble u 459 then 148 else 149)) else (if Nat.ble u 462 then (if Nat.ble u 461 then 0 else 0) else (if Nat.ble u 463 then 0 else 0))) else (if Nat.ble u 468 then (if Nat.ble u 466 then (if Nat.ble u 465 then 0 else 0) else (if Nat.ble u 467 then 0 else 0)) else (if Nat.ble u 470 then (if Nat.ble u 469 then 150 else 0) else (if Nat.ble u 471 then 0 else 0))))) else (if Nat.ble u 488 then (if Nat.ble u 480 then (if Nat.ble u 476 then (if Nat.ble u 474 then (if Nat.ble u 473 then 151 else 152) else (if Nat.ble u 475 then 0 else 0)) else (if Nat.ble u 478 then (if Nat.ble u 477 then 153 else 154) else (if Nat.ble u 479 then 155 else 156))) else (if Nat.ble u 484 then (if Nat.ble u 482 then (if Nat.ble u 481 then 157 else 0) else (if Nat.ble u 483 then 0 else 158)) else (if Nat.ble u 486 then (if Nat.ble u 485 then 159 else 160) else (if Nat.ble u 487 then 0 else 0)))) else (if Nat.ble u 496 then (if Nat.ble u 492 then (if Nat.ble u 490 then (if Nat.ble u 489 then 0 else 0) else (if Nat.ble u 491 then 0 else 0)) else (if Nat.ble u 494 then (if Nat.ble u 493 then 0 else 0) else (if Nat.ble u 495 then 0 else 0))) else (if Nat.ble u 500 then (if Nat.ble u 498 then (if Nat.ble u 497 then 0 else 0) else (if Nat.ble u 499 then 0 else 0)) else (if Nat.ble u 502 then (if Nat.ble u 501 then 0 else 0) else (if Nat.ble u 503 then 0 else 0)))))))))
private def pd_ct2_fdist (u : Nat) : Nat := (if Nat.ble u 251 then (if Nat.ble u 125 then (if Nat.ble u 62 then (if Nat.ble u 30 then (if Nat.ble u 14 then (if Nat.ble u 6 then (if Nat.ble u 2 then (if Nat.ble u 0 then 0 else (if Nat.ble u 1 then 0 else 0)) else (if Nat.ble u 4 then (if Nat.ble u 3 then 0 else 0) else (if Nat.ble u 5 then 0 else 2))) else (if Nat.ble u 10 then (if Nat.ble u 8 then (if Nat.ble u 7 then 0 else 0) else (if Nat.ble u 9 then 1 else 1)) else (if Nat.ble u 12 then (if Nat.ble u 11 then 3 else 1) else (if Nat.ble u 13 then 0 else 0)))) else (if Nat.ble u 22 then (if Nat.ble u 18 then (if Nat.ble u 16 then (if Nat.ble u 15 then 0 else 0) else (if Nat.ble u 17 then 1 else 1)) else (if Nat.ble u 20 then (if Nat.ble u 19 then 0 else 0) else (if Nat.ble u 21 then 2 else 2))) else (if Nat.ble u 26 then (if Nat.ble u 24 then (if Nat.ble u 23 then 2 else 0) else (if Nat.ble u 25 then 0 else 0)) else (if Nat.ble u 28 then (if Nat.ble u 27 then 1 else 2) else (if Nat.ble u 29 then 1 else 1))))) else (if Nat.ble u 46 then (if Nat.ble u 38 then (if Nat.ble u 34 then (if Nat.ble u 32 then (if Nat.ble u 31 then 1 else 0) else (if Nat.ble u 33 then 0 else 0)) else (if Nat.ble u 36 then (if Nat.ble u 35 then 0 else 0) else (if Nat.ble u 37 then 4 else 6))) else (if Nat.ble u 42 then (if Nat.ble u 40 then (if Nat.ble u 39 then 2 else 0) else (if Nat.ble u 41 then 0 else 2)) else (if Nat.ble u 44 then (if Nat.ble u 43 then 0 else 0) else (if Nat.ble u 45 then 2 else 0)))) else (if Nat.ble u 54 then (if Nat.ble u 50 then (if Nat.ble u 48 then (if Nat.ble u 47 then 0 else 0) else (if Nat.ble u 49 then 0 else 0)) else (if Nat.ble u 52 then (if Nat.ble u 51 then 2 else 0) else (if Nat.ble u 53 then 0 else 0))) else (if Nat.ble u 58 then (if Nat.ble u 56 then (if Nat.ble u 55 then 1 else 0) else (if Nat.ble u 57 then 0 else 5)) else (if Nat.ble u 60 then (if Nat.ble u 59 then 3 else 2) else (if Nat.ble u 61 then 3 else 0)))))) else (if Nat.ble u 93 then (if Nat.ble u 77 then (if Nat.ble u 69 then (if Nat.ble u 65 then (if Nat.ble u 63 then 0 else (if Nat.ble u 64 then 4 else 0)) else (if Nat.ble u 67 then (if Nat.ble u 66 then 1 else 0) else (if Nat.ble u 68 then 1 else 1))) else (if Nat.ble u 73 then (if Nat.ble u 71 then (if Nat.ble u 70 then 0 else 0) else (if Nat.ble u 72 then 6 else 1)) else (if Nat.ble u 75 then (if Nat.ble u 74 then 3 else 3) else (if Nat.ble u 76 then 1 else 0)))) else (if Nat.ble u 85 then (if Nat.ble u 81 then (if Nat.ble u 79 then (if Nat.ble u 78 then 0 else 1) else (if Nat.ble u 80 then 1 else 8)) else (if Nat.ble u 83 then (if Nat.ble u 82 then 2 else 4) else (if Nat.ble u 84 then 0 else 1))) else (if Nat.ble u 89 then (if Nat.ble u 87 then (if Nat.ble u 86 then 1 else 1) else (if Nat.ble u 88 then 3 else 1)) else (if Nat.ble u 91 then (if Nat.ble u 90 then 1 else 1) else (if Nat.ble u 92 then 1 else 1))))) else (if Nat.ble u 109 then (if Nat.ble u 101 then (if Nat.ble u 97 then (if Nat.ble u 95 then (if Nat.ble u 94 then 1 else 4) else (if Nat.ble u 96 then 2 else 2)) else (if Nat.ble u 99 then (if Nat.ble u 98 then 0 else 0) else (if Nat.ble u 100 then 0 else 0))) else (if Nat.ble u 105 then (if Nat.ble u 103 then (if Nat.ble u 102 then 0 else 3) else (if Nat.ble u 104 then 0 else 1)) else (if Nat.ble u 107 then (if Nat.ble u 106 then 0 else 0) else (if Nat.ble u 108 then 0 else 2)))) else (if Nat.ble u 117 then (if Nat.ble u 113 then (if Nat.ble u 111 then (if Nat.ble u 110 then 1 else 1) else (if Nat.ble u 112 then 1 else 0)) else (if Nat.ble u 115 then (if Nat.ble u 114 then 0 else 0) else (if Nat.ble u 116 then 0 else 0))) else (if Nat.ble u 121 then (if Nat.ble u 119 then (if Nat.ble u 118 then 5 else 1) else (if Nat.ble u 120 then 3 else 3)) else (if Nat.ble u 123 then (if Nat.ble u 122 then 0 else 0) else (if Nat.ble u 124 then 7 else 1))))))) else (if Nat.ble u 188 then (if Nat.ble u 156 then (if Nat.ble u 140 then (if Nat.ble u 132 then (if Nat.ble u 128 then (if Nat.ble u 126 then 0 else (if Nat.ble u 127 then 0 else 1)) else (if Nat.ble u 130 then (if Nat.ble u 129 then 6 else 0) else (if Nat.ble u 131 then 0 else 0))) else (if Nat.ble u 136 then (if Nat.ble u 134 then (if Nat.ble u 133 then 1 else 0) else (if Nat.ble u 135 then 1 else 1)) else (if Nat.ble u 138 then (if Nat.ble u 137 then 0 else 3) else (if Nat.ble u 139 then 1 else 0)))) else (if Nat.ble u 148 then (if Nat.ble u 144 then (if Nat.ble u 142 then (if Nat.ble u 141 then 1 else 1) else (if Nat.ble u 143 then 0 else 0)) else (if Nat.ble u 146 then (if Nat.ble u 145 then 5 else 1) else (if Nat.ble u 147 then 0 else 1))) else (if Nat.ble u 152 then (if Nat.ble u 150 then (if Nat.ble u 149 then 6 else 1) else (if Nat.ble u 151 then 3 else 1)) else (if Nat.ble u 154 then (if Nat.ble u 153 then 1 else 1) else (if Nat.ble u 155 then 0 else 1))))) else (if Nat.ble u 172 then (if Nat.ble u 164 then (if Nat.ble u 160 then (if Nat.ble u 158 then (if Nat.ble u 157 then 3 else 1) else (if Nat.ble u 159 then 4 else 1)) else (if Nat.ble u 162 then (if Nat.ble u 161 then 1 else 1) else (if Nat.ble u 163 then 1 else 1))) else (if Nat.ble u 168 then (if Nat.ble u 166 then (if Nat.ble u 165 then 0 else 0) else (if Nat.ble u 167 then 0 else 2)) else (if Nat.ble u 170 then (if Nat.ble u 169 then 5 else 1) else (if Nat.ble u 171 then 1 else 2)))) else (if Nat.ble u 180 then (if Nat.ble u 176 then (if Nat.ble u 174 then (if Nat.ble u 173 then 0 else 0) else (if Nat.ble u 175 then 2 else 2)) else (if Nat.ble u 178 then (if Nat.ble u 177 then 0 else 2) else (if Nat.ble u 179 then 2 else 4))) else (if Nat.ble u 184 then (if Nat.ble u 182 then (if Nat.ble u 181 then 2 else 0) else (if Nat.ble u 183 then 0 else 0)) else (if Nat.ble u 186 then (if Nat.ble u 185 then 4 else 0) else (if Nat.ble u 187 then 1 else 1)))))) else (if Nat.ble u 219 then (if Nat.ble u 203 then (if Nat.ble u 195 then (if Nat.ble u 191 then (if Nat.ble u 189 then 3 else (if Nat.ble u 190 then 3 else 0)) else (if Nat.ble u 193 then (if Nat.ble u 192 then 5 else 5) else (if Nat.ble u 194 then 1 else 1))) else (if Nat.ble u 199 then (if Nat.ble u 197 then (if Nat.ble u 196 then 3 else 1) else (if Nat.ble u 198 then 3 else 1)) else (if Nat.ble u 201 then (if Nat.ble u 200 then 0 else 0) else (if Nat.ble u 202 then 3 else 0)))) else (if Nat.ble u 211 then (if Nat.ble u 207 then (if Nat.ble u 205 then (if Nat.ble u 204 then 3 else 2) else (if Nat.ble u 206 then 2 else 0)) else (if Nat.ble u 209 then (if Nat.ble u 208 then 2 else 0) else (if Nat.ble u 210 then 0 else 2))) else (if Nat.ble u 215 then (if Nat.ble u 213 then (if Nat.ble u 212 then 2 else 3) else (if Nat.ble u 214 then 2 else 2)) else (if Nat.ble u 217 then (if Nat.ble u 216 then 2 else 2) else (if Nat.ble u 218 then 0 else 0))))) else (if Nat.ble u 235 then (if Nat.ble u 227 then (if Nat.ble u 223 then (if Nat.ble u 221 then (if Nat.ble u 220 then 0 else 0) else (if Nat.ble u 222 then 0 else 0)) else (if Nat.ble u 225 then (if Nat.ble u 224 then 5 else 2) else (if Nat.ble u 226 then 5 else 0))) else (if Nat.ble u 231 then (if Nat.ble u 229 then (if Nat.ble u 228 then 0 else 0) else (if Nat.ble u 230 then 0 else 0)) else (if Nat.ble u 233 then (if Nat.ble u 232 then 5 else 2) else (if Nat.ble u 234 then 0 else 0)))) else (if Nat.ble u 243 then (if Nat.ble u 239 then (if Nat.ble u 237 then (if Nat.ble u 236 then 2 else 2) else (if Nat.ble u 238 then 0 else 0)) else (if Nat.ble u 241 then (if Nat.ble u 240 then 2 else 0) else (if Nat.ble u 242 then 0 else 3))) else (if Nat.ble u 247 then (if Nat.ble u 245 then (if Nat.ble u 244 then 0 else 2) else (if Nat.ble u 246 then 2 else 2)) else (if Nat.ble u 249 then (if Nat.ble u 248 then 4 else 0) else (if Nat.ble u 250 then 2 else 3)))))))) else (if Nat.ble u 377 then (if Nat.ble u 314 then (if Nat.ble u 282 then (if Nat.ble u 266 then (if Nat.ble u 258 then (if Nat.ble u 254 then (if Nat.ble u 252 then 0 else (if Nat.ble u 253 then 2 else 1)) else (if Nat.ble u 256 then (if Nat.ble u 255 then 1 else 0) else (if Nat.ble u 257 then 2 else 0))) else (if Nat.ble u 262 then (if Nat.ble u 260 then (if Nat.ble u 259 then 0 else 0) else (if Nat.ble u 261 then 1 else 0)) else (if Nat.ble u 264 then (if Nat.ble u 263 then 2 else 2) else (if Nat.ble u 265 then 2 else 8)))) else (if Nat.ble u 274 then (if Nat.ble u 270 then (if Nat.ble u 268 then (if Nat.ble u 267 then 6 else 2) else (if Nat.ble u 269 then 0 else 3)) else (if Nat.ble u 272 then (if Nat.ble u 271 then 3 else 0) else (if Nat.ble u 273 then 5 else 3))) else (if Nat.ble u 278 then (if Nat.ble u 276 then (if Nat.ble u 275 then 0 else 3) else (if Nat.ble u 277 then 2 else 7)) else (if Nat.ble u 280 then (if Nat.ble u 279 then 2 else 2) else (if Nat.ble u 281 then 4 else 0))))) else (if Nat.ble u 298 then (if Nat.ble u 290 then (if Nat.ble u 286 then (if Nat.ble u 284 then (if Nat.ble u 283 then 0 else 1) else (if Nat.ble u 285 then 0 else 0)) else (if Nat.ble u 288 then (if Nat.ble u 287 then 1 else 0) else (if Nat.ble u 289 then 1 else 1))) else (if Nat.ble u 294 then (if Nat.ble u 292 then (if Nat.ble u 291 then 2 else 4) else (if Nat.ble u 293 then 2 else 4)) else (if Nat.ble u 296 then (if Nat.ble u 295 then 2 else 2) else (if Nat.ble u 297 then 1 else 1)))) else (if Nat.ble u 306 then (if Nat.ble u 302 then (if Nat.ble u 300 then (if Nat.ble u 299 then 2 else 1) else (if Nat.ble u 301 then 4 else 1)) else (if Nat.ble u 304 then (if Nat.ble u 303 then 1 else 1) else (if Nat.ble u 305 then 3 else 1))) else (if Nat.ble u 310 then (if Nat.ble u 308 then (if Nat.ble u 307 then 1 else 1) else (if Nat.ble u 309 then 1 else 3)) else (if Nat.ble u 312 then (if Nat.ble u 311 then 4 else 0) else (if Nat.ble u 313 then 6 else 0)))))) else (if Nat.ble u 345 then (if Nat.ble u 329 then (if Nat.ble u 321 then (if Nat.ble u 317 then (if Nat.ble u 315 then 4 else (if Nat.ble u 316 then 0 else 0)) else (if Nat.ble u 319 then (if Nat.ble u 318 then 0 else 0) else (if Nat.ble u 320 then 2 else 0))) else (if Nat.ble u 325 then (if Nat.ble u 323 then (if Nat.ble u 322 then 3 else 2) else (if Nat.ble u 324 then 2 else 0)) else (if Nat.ble u 327 then (if Nat.ble u 326 then 0 else 2) else (if Nat.ble u 328 then 2 else 1)))) else (if Nat.ble u 337 then (if Nat.ble u 333 then (if Nat.ble u 331 then (if Nat.ble u 330 then 1 else 2) else (if Nat.ble u 332 then 2 else 2)) else (if Nat.ble u 335 then (if Nat.ble u 334 then 1 else 7) else (if Nat.ble u 336 then 2 else 2))) else (if Nat.ble u 341 then (if Nat.ble u 339 then (if Nat.ble u 338 then 2 else 1) else (if Nat.ble u 340 then 1 else 1)) else (if Nat.ble u 343 then (if Nat.ble u 342 then 2 else 1) else (if Nat.ble u 344 then 3 else 1))))) else (if Nat.ble u 361 then (if Nat.ble u 353 then (if Nat.ble u 349 then (if Nat.ble u 347 then (if Nat.ble u 346 then 1 else 2) else (if Nat.ble u 348 then 1 else 1)) else (if Nat.ble u 351 then (if Nat.ble u 350 then 1 else 5) else (if Nat.ble u 352 then 7 else 1))) else (if Nat.ble u 357 then (if Nat.ble u 355 then (if Nat.ble u 354 then 1 else 1) else (if Nat.ble u 356 then 2 else 1)) else (if Nat.ble u 359 then (if Nat.ble u 358 then 1 else 1) else (if Nat.ble u 360 then 1 else 2)))) else (if Nat.ble u 369 then (if Nat.ble u 365 then (if Nat.ble u 363 then (if Nat.ble u 362 then 4 else 2) else (if Nat.ble u 364 then 1 else 2)) else (if Nat.ble u 367 then (if Nat.ble u 366 then 1 else 7) else (if Nat.ble u 368 then 4 else 1))) else (if Nat.ble u 373 then (if Nat.ble u 371 then (if Nat.ble u 370 then 2 else 2) else (if Nat.ble u 372 then 2 else 2)) else (if Nat.ble u 375 then (if Nat.ble u 374 then 2 else 4) else (if Nat.ble u 376 then 2 else 1))))))) else (if Nat.ble u 440 then (if Nat.ble u 408 then (if Nat.ble u 392 then (if Nat.ble u 384 then (if Nat.ble u 380 then (if Nat.ble u 378 then 1 else (if Nat.ble u 379 then 1 else 1)) else (if Nat.ble u 382 then (if Nat.ble u 381 then 2 else 4) else (if Nat.ble u 383 then 1 else 1))) else (if Nat.ble u 388 then (if Nat.ble u 386 then (if Nat.ble u 385 then 1 else 1) else (if Nat.ble u 387 then 1 else 3)) else (if Nat.ble u 390 then (if Nat.ble u 389 then 1 else 1) else (if Nat.ble u 391 then 1 else 1)))) else (if Nat.ble u 400 then (if Nat.ble u 396 then (if Nat.ble u 394 then (if Nat.ble u 393 then 1 else 1) else (if Nat.ble u 395 then 2 else 1)) else (if Nat.ble u 398 then (if Nat.ble u 397 then 1 else 1) else (if Nat.ble u 399 then 0 else 3))) else (if Nat.ble u 404 then (if Nat.ble u 402 then (if Nat.ble u 401 then 0 else 0) else (if Nat.ble u 403 then 0 else 1)) else (if Nat.ble u 406 then (if Nat.ble u 405 then 1 else 1) else (if Nat.ble u 407 then 1 else 1))))) else (if Nat.ble u 424 then (if Nat.ble u 416 then (if Nat.ble u 412 then (if Nat.ble u 410 then (if Nat.ble u 409 then 2 else 4) else (if Nat.ble u 411 then 1 else 1)) else (if Nat.ble u 414 then (if Nat.ble u 413 then 0 else 1) else (if Nat.ble u 415 then 1 else 1))) else (if Nat.ble u 420 then (if Nat.ble u 418 then (if Nat.ble u 417 then 0 else 4) else (if Nat.ble u 419 then 2 else 0)) else (if Nat.ble u 422 then (if Nat.ble u 421 then 2 else 4) else (if Nat.ble u 423 then 7 else 4)))) else (if Nat.ble u 432 then (if Nat.ble u 428 then (if Nat.ble u 426 then (if Nat.ble u 425 then 2 else 2) else (if Nat.ble u 427 then 2 else 2)) else (if Nat.ble u 430 then (if Nat.ble u 429 then 1 else 1) else (if Nat.ble u 431 then 6 else 3))) else (if Nat.ble u 436 then (if Nat.ble u 434 then (if Nat.ble u 433 then 1 else 1) else (if Nat.ble u 435 then 1 else 1)) else (if Nat.ble u 438 then (if Nat.ble u 437 then 1 else 2) else (if Nat.ble u 439 then 0 else 1)))))) else (if Nat.ble u 472 then (if Nat.ble u 456 then (if Nat.ble u 448 then (if Nat.ble u 444 then (if Nat.ble u 442 then (if Nat.ble u 441 then 1 else 1) else (if Nat.ble u 443 then 1 else 1)) else (if Nat.ble u 446 then (if Nat.ble u 445 then 2 else 1) else (if Nat.ble u 447 then 0 else 0))) else (if Nat.ble u 452 then (if Nat.ble u 450 then (if Nat.ble u 449 then 3 else 0) else (if Nat.ble u 451 then 0 else 0)) else (if Nat.ble u 454 then (if Nat.ble u 453 then 1 else 3) else (if Nat.ble u 455 then 1 else 0)))) else (if Nat.ble u 464 then (if Nat.ble u 460 then (if Nat.ble u 458 then (if Nat.ble u 457 then 0 else 0) else (if Nat.ble u 459 then 0 else 0)) else (if Nat.ble u 462 then (if Nat.ble u 461 then 6 else 1) else (if Nat.ble u 463 then 1 else 1))) else (if Nat.ble u 468 then (if Nat.ble u 466 then (if Nat.ble u 465 then 1 else 1) else (if Nat.ble u 467 then 1 else 3)) else (if Nat.ble u 470 then (if Nat.ble u 469 then 0 else 1) else (if Nat.ble u 471 then 3 else 1))))) else (if Nat.ble u 488 then (if Nat.ble u 480 then (if Nat.ble u 476 then (if Nat.ble u 474 then (if Nat.ble u 473 then 0 else 0) else (if Nat.ble u 475 then 1 else 1)) else (if Nat.ble u 478 then (if Nat.ble u 477 then 0 else 0) else (if Nat.ble u 479 then 0 else 0))) else (if Nat.ble u 484 then (if Nat.ble u 482 then (if Nat.ble u 481 then 0 else 2) else (if Nat.ble u 483 then 2 else 0)) else (if Nat.ble u 486 then (if Nat.ble u 485 then 0 else 0) else (if Nat.ble u 487 then 3 else 3)))) else (if Nat.ble u 496 then (if Nat.ble u 492 then (if Nat.ble u 490 then (if Nat.ble u 489 then 3 else 5) else (if Nat.ble u 491 then 8 else 1)) else (if Nat.ble u 494 then (if Nat.ble u 493 then 2 else 1) else (if Nat.ble u 495 then 2 else 3))) else (if Nat.ble u 500 then (if Nat.ble u 498 then (if Nat.ble u 497 then 1 else 1) else (if Nat.ble u 499 then 1 else 1)) else (if Nat.ble u 502 then (if Nat.ble u 501 then 1 else 1) else (if Nat.ble u 503 then 1 else 1)))))))))
private def pd_ct2_bdist (u : Nat) : Nat := (if Nat.ble u 251 then (if Nat.ble u 125 then (if Nat.ble u 62 then (if Nat.ble u 30 then (if Nat.ble u 14 then (if Nat.ble u 6 then (if Nat.ble u 2 then (if Nat.ble u 0 then 0 else (if Nat.ble u 1 then 0 else 0)) else (if Nat.ble u 4 then (if Nat.ble u 3 then 0 else 0) else (if Nat.ble u 5 then 0 else 6))) else (if Nat.ble u 10 then (if Nat.ble u 8 then (if Nat.ble u 7 then 0 else 0) else (if Nat.ble u 9 then 2 else 1)) else (if Nat.ble u 12 then (if Nat.ble u 11 then 5 else 7) else (if Nat.ble u 13 then 0 else 0)))) else (if Nat.ble u 22 then (if Nat.ble u 18 then (if Nat.ble u 16 then (if Nat.ble u 15 then 0 else 0) else (if Nat.ble u 17 then 2 else 3)) else (if Nat.ble u 20 then (if Nat.ble u 19 then 0 else 0) else (if Nat.ble u 21 then 2 else 6))) else (if Nat.ble u 26 then (if Nat.ble u 24 then (if Nat.ble u 23 then 4 else 0) else (if Nat.ble u 25 then 0 else 0)) else (if Nat.ble u 28 then (if Nat.ble u 27 then 3 else 1) else (if Nat.ble u 29 then 7 else 1))))) else (if Nat.ble u 46 then (if Nat.ble u 38 then (if Nat.ble u 34 then (if Nat.ble u 32 then (if Nat.ble u 31 then 5 else 0) else (if Nat.ble u 33 then 0 else 0)) else (if Nat.ble u 36 then (if Nat.ble u 35 then 0 else 0) else (if Nat.ble u 37 then 5 else 3))) else (if Nat.ble u 42 then (if Nat.ble u 40 then (if Nat.ble u 39 then 1 else 0) else (if Nat.ble u 41 then 0 else 1)) else (if Nat.ble u 44 then (if Nat.ble u 43 then 0 else 0) else (if Nat.ble u 45 then 6 else 0)))) else (if Nat.ble u 54 then (if Nat.ble u 50 then (if Nat.ble u 48 then (if Nat.ble u 47 then 0 else 0) else (if Nat.ble u 49 then 0 else 0)) else (if Nat.ble u 52 then (if Nat.ble u 51 then 5 else 0) else (if Nat.ble u 53 then 0 else 0))) else (if Nat.ble u 58 then (if Nat.ble u 56 then (if Nat.ble u 55 then 3 else 0) else (if Nat.ble u 57 then 0 else 4)) else (if Nat.ble u 60 then (if Nat.ble u 59 then 1 else 1) else (if Nat.ble u 61 then 6 else 0)))))) else (if Nat.ble u 93 then (if Nat.ble u 77 then (if Nat.ble u 69 then (if Nat.ble u 65 then (if Nat.ble u 63 then 0 else (if Nat.ble u 64 then 1 else 0)) else (if Nat.ble u 67 then (if Nat.ble u 66 then 4 else 0) else (if Nat.ble u 68 then 1 else 7))) else (if Nat.ble u 73 then (if Nat.ble u 71 then (if Nat.ble u 70 then 0 else 0) else (if Nat.ble u 72 then 2 else 2)) else (if Nat.ble u 75 then (if Nat.ble u 74 then 5 else 3) else (if Nat.ble u 76 then 2 else 0)))) else (if Nat.ble u 85 then (if Nat.ble u 81 then (if Nat.ble u 79 then (if Nat.ble u 78 then 0 else 2) else (if Nat.ble u 80 then 1 else 1)) else (if Nat.ble u 83 then (if Nat.ble u 82 then 1 else 1) else (if Nat.ble u 84 then 0 else 1))) else (if Nat.ble u 89 then (if Nat.ble u 87 then (if Nat.ble u 86 then 1 else 2) else (if Nat.ble u 88 then 4 else 2)) else (if Nat.ble u 91 then (if Nat.ble u 90 then 3 else 3) else (if Nat.ble u 92 then 3 else 2))))) else (if Nat.ble u 109 then (if Nat.ble u 101 then (if Nat.ble u 97 then (if Nat.ble u 95 then (if Nat.ble u 94 then 2 else 5) else (if Nat.ble u 96 then 2 else 7)) else (if Nat.ble u 99 then (if Nat.ble u 98 then 0 else 0) else (if Nat.ble u 100 then 0 else 0))) else (if Nat.ble u 105 then (if Nat.ble u 103 then (if Nat.ble u 102 then 0 else 2) else (if Nat.ble u 104 then 0 else 1)) else (if Nat.ble u 107 then (if Nat.ble u 106 then 0 else 0) else (if Nat.ble u 108 then 0 else 1)))) else (if Nat.ble u 117 then (if Nat.ble u 113 then (if Nat.ble u 111 then (if Nat.ble u 110 then 1 else 1) else (if Nat.ble u 112 then 1 else 0)) else (if Nat.ble u 115 then (if Nat.ble u 114 then 0 else 0) else (if Nat.ble u 116 then 0 else 0))) else (if Nat.ble u 121 then (if Nat.ble u 119 then (if Nat.ble u 118 then 3 else 3) else (if Nat.ble u 120 then 2 else 2)) else (if Nat.ble u 123 then (if Nat.ble u 122 then 0 else 0) else (if Nat.ble u 124 then 2 else 2))))))) else (if Nat.ble u 188 then (if Nat.ble u 156 then (if Nat.ble u 140 then (if Nat.ble u 132 then (if Nat.ble u 128 then (if Nat.ble u 126 then 0 else (if Nat.ble u 127 then 0 else 1)) else (if Nat.ble u 130 then (if Nat.ble u 129 then 1 else 0) else (if Nat.ble u 131 then 0 else 0))) else (if Nat.ble u 136 then (if Nat.ble u 134 then (if Nat.ble u 133 then 2 else 0) else (if Nat.ble u 135 then 3 else 8)) else (if Nat.ble u 138 then (if Nat.ble u 137 then 0 else 6) else (if Nat.ble u 139 then 3 else 0)))) else (if Nat.ble u 148 then (if Nat.ble u 144 then (if Nat.ble u 142 then (if Nat.ble u 141 then 2 else 1) else (if Nat.ble u 143 then 0 else 0)) else (if Nat.ble u 146 then (if Nat.ble u 145 then 1 else 2) else (if Nat.ble u 147 then 0 else 1))) else (if Nat.ble u 152 then (if Nat.ble u 150 then (if Nat.ble u 149 then 2 else 1) else (if Nat.ble u 151 then 2 else 2)) else (if Nat.ble u 154 then (if Nat.ble u 153 then 1 else 2) else (if Nat.ble u 155 then 0 else 1))))) else (if Nat.ble u 172 then (if Nat.ble u 164 then (if Nat.ble u 160 then (if Nat.ble u 158 then (if Nat.ble u 157 then 1 else 6) else (if Nat.ble u 159 then 1 else 1)) else (if Nat.ble u 162 then (if Nat.ble u 161 then 2 else 2) else (if Nat.ble u 163 then 3 else 2))) else (if Nat.ble u 168 then (if Nat.ble u 166 then (if Nat.ble u 165 then 0 else 0) else (if Nat.ble u 167 then 0 else 1)) else (if Nat.ble u 170 then (if Nat.ble u 169 then 4 else 1) else (if Nat.ble u 171 then 1 else 5)))) else (if Nat.ble u 180 then (if Nat.ble u 176 then (if Nat.ble u 174 then (if Nat.ble u 173 then 0 else 0) else (if Nat.ble u 175 then 2 else 1)) else (if Nat.ble u 178 then (if Nat.ble u 177 then 0 else 1) else (if Nat.ble u 179 then 1 else 2))) else (if Nat.ble u 184 then (if Nat.ble u 182 then (if Nat.ble u 181 then 1 else 0) else (if Nat.ble u 183 then 0 else 0)) else (if Nat.ble u 186 then (if Nat.ble u 185 then 1 else 0) else (if Nat.ble u 187 then 2 else 2)))))) else (if Nat.ble u 219 then (if Nat.ble u 203 then (if Nat.ble u 195 then (if Nat.ble u 191 then (if Nat.ble u 189 then 1 else (if Nat.ble u 190 then 1 else 0)) else (if Nat.ble u 193 then (if Nat.ble u 192 then 1 else 1) else (if Nat.ble u 194 then 1 else 1))) else (if Nat.ble u 199 then (if Nat.ble u 197 then (if Nat.ble u 196 then 2 else 1) else (if Nat.ble u 198 then 2 else 1)) else (if Nat.ble u 201 then (if Nat.ble u 200 then 0 else 0) else (if Nat.ble u 202 then 1 else 0)))) else (if Nat.ble u 211 then (if Nat.ble u 207 then (if Nat.ble u 205 then (if Nat.ble u 204 then 1 else 1) else (if Nat.ble u 206 then 1 else 0)) else (if Nat.ble u 209 then (if Nat.ble u 208 then 7 else 0) else (if Nat.ble u 210 then 0 else 3))) else (if Nat.ble u 215 then (if Nat.ble u 213 then (if Nat.ble u 212 then 1 else 1) else (if Nat.ble u 214 then 1 else 1)) else (if Nat.ble u 217 then (if Nat.ble u 216 then 1 else 1) else (if Nat.ble u 218 then 0 else 0))))) else (if Nat.ble u 235 then (if Nat.ble u 227 then (if Nat.ble u 223 then (if Nat.ble u 221 then (if Nat.ble u 220 then 0 else 0) else (if Nat.ble u 222 then 0 else 0)) else (if Nat.ble u 225 then (if Nat.ble u 224 then 3 else 1) else (if Nat.ble u 226 then 1 else 0))) else (if Nat.ble u 231 then (if Nat.ble u 229 then (if Nat.ble u 228 then 0 else 0) else (if Nat.ble u 230 then 0 else 0)) else (if Nat.ble u 233 then (if Nat.ble u 232 then 3 else 3) else (if Nat.ble u 234 then 0 else 0)))) else (if Nat.ble u 243 then (if Nat.ble u 239 then (if Nat.ble u 237 then (if Nat.ble u 236 then 3 else 1) else (if Nat.ble u 238 then 0 else 0)) else (if Nat.ble u 241 then (if Nat.ble u 240 then 3 else 0) else (if Nat.ble u 242 then 0 else 1))) else (if Nat.ble u 247 then (if Nat.ble u 245 then (if Nat.ble u 244 then 0 else 3) else (if Nat.ble u 246 then 1 else 1)) else (if Nat.ble u 249 then (if Nat.ble u 248 then 4 else 0) else (if Nat.ble u 250 then 1 else 2)))))))) else (if Nat.ble u 377 then (if Nat.ble u 314 then (if Nat.ble u 282 then (if Nat.ble u 266 then (if Nat.ble u 258 then (if Nat.ble u 254 then (if Nat.ble u 252 then 0 else (if Nat.ble u 253 then 2 else 1)) else (if Nat.ble u 256 then (if Nat.ble u 255 then 5 else 0) else (if Nat.ble u 257 then 1 else 0))) else (if Nat.ble u 262 then (if Nat.ble u 260 then (if Nat.ble u 259 then 0 else 0) else (if Nat.ble u 261 then 1 else 0)) else (if Nat.ble u 264 then (if Nat.ble u 263 then 3 else 1) else (if Nat.ble u 265 then 1 else 1)))) else (if Nat.ble u 274 then (if Nat.ble u 270 then (if Nat.ble u 268 then (if Nat.ble u 267 then 3 else 1) else (if Nat.ble u 269 then 0 else 1)) else (if Nat.ble u 272 then (if Nat.ble u 271 then 1 else 0) else (if Nat.ble u 273 then 2 else 1))) else (if Nat.ble u 278 then (if Nat.ble u 276 then (if Nat.ble u 275 then 0 else 1) else (if Nat.ble u 277 then 4 else 2)) else (if Nat.ble u 280 then (if Nat.ble u 279 then 2 else 4) else (if Nat.ble u 281 then 3 else 0))))) else (if Nat.ble u 298 then (if Nat.ble u 290 then (if Nat.ble u 286 then (if Nat.ble u 284 then (if Nat.ble u 283 then 0 else 2) else (if Nat.ble u 285 then 0 else 0)) else (if Nat.ble u 288 then (if Nat.ble u 287 then 6 else 0) else (if Nat.ble u 289 then 4 else 2))) else (if Nat.ble u 294 then (if Nat.ble u 292 then (if Nat.ble u 291 then 2 else 5) else (if Nat.ble u 293 then 7 else 1)) else (if Nat.ble u 296 then (if Nat.ble u 295 then 1 else 2) else (if Nat.ble u 297 then 1 else 1)))) else (if Nat.ble u 306 then (if Nat.ble u 302 then (if Nat.ble u 300 then (if Nat.ble u 299 then 1 else 1) else (if Nat.ble u 301 then 1 else 1)) else (if Nat.ble u 304 then (if Nat.ble u 303 then 2 else 2) else (if Nat.ble u 305 then 3 else 1))) else (if Nat.ble u 310 then (if Nat.ble u 308 then (if Nat.ble u 307 then 2 else 3) else (if Nat.ble u 309 then 2 else 1)) else (if Nat.ble u 312 then (if Nat.ble u 311 then 2 else 0) else (if Nat.ble u 313 then 1 else 0)))))) else (if Nat.ble u 345 then (if Nat.ble u 329 then (if Nat.ble u 321 then (if Nat.ble u 317 then (if Nat.ble u 315 then 2 else (if Nat.ble u 316 then 0 else 0)) else (if Nat.ble u 319 then (if Nat.ble u 318 then 0 else 0) else (if Nat.ble u 320 then 2 else 0))) else (if Nat.ble u 325 then (if Nat.ble u 323 then (if Nat.ble u 322 then 2 else 1) else (if Nat.ble u 324 then 3 else 0)) else (if Nat.ble u 327 then (if Nat.ble u 326 then 0 else 1) else (if Nat.ble u 328 then 3 else 3)))) else (if Nat.ble u 337 then (if Nat.ble u 333 then (if Nat.ble u 331 then (if Nat.ble u 330 then 1 else 1) else (if Nat.ble u 332 then 1 else 1)) else (if Nat.ble u 335 then (if Nat.ble u 334 then 1 else 1) else (if Nat.ble u 336 then 1 else 2))) else (if Nat.ble u 341 then (if Nat.ble u 339 then (if Nat.ble u 338 then 1 else 1) else (if Nat.ble u 340 then 1 else 1)) else (if Nat.ble u 343 then (if Nat.ble u 342 then 1 else 8) else (if Nat.ble u 344 then 1 else 1))))) else (if Nat.ble u 361 then (if Nat.ble u 353 then (if Nat.ble u 349 then (if Nat.ble u 347 then (if Nat.ble u 346 then 1 else 2) else (if Nat.ble u 348 then 2 else 1)) else (if Nat.ble u 351 then (if Nat.ble u 350 then 4 else 4) else (if Nat.ble u 352 then 2 else 4))) else (if Nat.ble u 357 then (if Nat.ble u 355 then (if Nat.ble u 354 then 2 else 2) else (if Nat.ble u 356 then 2 else 2)) else (if Nat.ble u 359 then (if Nat.ble u 358 then 2 else 2) else (if Nat.ble u 360 then 1 else 1)))) else (if Nat.ble u 369 then (if Nat.ble u 365 then (if Nat.ble u 363 then (if Nat.ble u 362 then 2 else 1) else (if Nat.ble u 364 then 1 else 1)) else (if Nat.ble u 367 then (if Nat.ble u 366 then 1 else 1) else (if Nat.ble u 368 then 4 else 2))) else (if Nat.ble u 373 then (if Nat.ble u 371 then (if Nat.ble u 370 then 1 else 1) else (if Nat.ble u 372 then 2 else 2)) else (if Nat.ble u 375 then (if Nat.ble u 374 then 1 else 3) else (if Nat.ble u 376 then 2 else 1))))))) else (if Nat.ble u 440 then (if Nat.ble u 408 then (if Nat.ble u 392 then (if Nat.ble u 384 then (if Nat.ble u 380 then (if Nat.ble u 378 then 1 else (if Nat.ble u 379 then 1 else 1)) else (if Nat.ble u 382 then (if Nat.ble u 381 then 1 else 4) else (if Nat.ble u 383 then 4 else 1))) else (if Nat.ble u 388 then (if Nat.ble u 386 then (if Nat.ble u 385 then 1 else 4) else (if Nat.ble u 387 then 1 else 5)) else (if Nat.ble u 390 then (if Nat.ble u 389 then 1 else 1) else (if Nat.ble u 391 then 4 else 2)))) else (if Nat.ble u 400 then (if Nat.ble u 396 then (if Nat.ble u 394 then (if Nat.ble u 393 then 1 else 2) else (if Nat.ble u 395 then 3 else 1)) else (if Nat.ble u 398 then (if Nat.ble u 397 then 3 else 1) else (if Nat.ble u 399 then 0 else 1))) else (if Nat.ble u 404 then (if Nat.ble u 402 then (if Nat.ble u 401 then 0 else 0) else (if Nat.ble u 403 then 0 else 2)) else (if Nat.ble u 406 then (if Nat.ble u 405 then 1 else 2) else (if Nat.ble u 407 then 1 else 1))))) else (if Nat.ble u 424 then (if Nat.ble u 416 then (if Nat.ble u 412 then (if Nat.ble u 410 then (if Nat.ble u 409 then 2 else 1) else (if Nat.ble u 411 then 1 else 1)) else (if Nat.ble u 414 then (if Nat.ble u 413 then 0 else 2) else (if Nat.ble u 415 then 2 else 2))) else (if Nat.ble u 420 then (if Nat.ble u 418 then (if Nat.ble u 417 then 0 else 1) else (if Nat.ble u 419 then 1 else 0)) else (if Nat.ble u 422 then (if Nat.ble u 421 then 1 else 1) else (if Nat.ble u 423 then 1 else 1)))) else (if Nat.ble u 432 then (if Nat.ble u 428 then (if Nat.ble u 426 then (if Nat.ble u 425 then 1 else 1) else (if Nat.ble u 427 then 2 else 1)) else (if Nat.ble u 430 then (if Nat.ble u 429 then 5 else 5) else (if Nat.ble u 431 then 3 else 4))) else (if Nat.ble u 436 then (if Nat.ble u 434 then (if Nat.ble u 433 then 3 else 2) else (if Nat.ble u 435 then 1 else 1)) else (if Nat.ble u 438 then (if Nat.ble u 437 then 1 else 1) else (if Nat.ble u 439 then 0 else 4)))))) else (if Nat.ble u 472 then (if Nat.ble u 456 then (if Nat.ble u 448 then (if Nat.ble u 444 then (if Nat.ble u 442 then (if Nat.ble u 441 then 1 else 2) else (if Nat.ble u 443 then 1 else 1)) else (if Nat.ble u 446 then (if Nat.ble u 445 then 2 else 1) else (if Nat.ble u 447 then 0 else 0))) else (if Nat.ble u 452 then (if Nat.ble u 450 then (if Nat.ble u 449 then 1 else 0) else (if Nat.ble u 451 then 0 else 0)) else (if Nat.ble u 454 then (if Nat.ble u 453 then 3 else 6) else (if Nat.ble u 455 then 1 else 0)))) else (if Nat.ble u 464 then (if Nat.ble u 460 then (if Nat.ble u 458 then (if Nat.ble u 457 then 0 else 0) else (if Nat.ble u 459 then 0 else 0)) else (if Nat.ble u 462 then (if Nat.ble u 461 then 2 else 2) else (if Nat.ble u 463 then 2 else 2))) else (if Nat.ble u 468 then (if Nat.ble u 466 then (if Nat.ble u 465 then 2 else 8) else (if Nat.ble u 467 then 2 else 2)) else (if Nat.ble u 470 then (if Nat.ble u 469 then 0 else 2) else (if Nat.ble u 471 then 2 else 3))))) else (if Nat.ble u 488 then (if Nat.ble u 480 then (if Nat.ble u 476 then (if Nat.ble u 474 then (if Nat.ble u 473 then 0 else 0) else (if Nat.ble u 475 then 3 else 2)) else (if Nat.ble u 478 then (if Nat.ble u 477 then 0 else 0) else (if Nat.ble u 479 then 0 else 0))) else (if Nat.ble u 484 then (if Nat.ble u 482 then (if Nat.ble u 481 then 0 else 2) else (if Nat.ble u 483 then 4 else 0)) else (if Nat.ble u 486 then (if Nat.ble u 485 then 0 else 0) else (if Nat.ble u 487 then 3 else 1)))) else (if Nat.ble u 496 then (if Nat.ble u 492 then (if Nat.ble u 490 then (if Nat.ble u 489 then 3 else 2) else (if Nat.ble u 491 then 1 else 1)) else (if Nat.ble u 494 then (if Nat.ble u 493 then 1 else 1) else (if Nat.ble u 495 then 3 else 1))) else (if Nat.ble u 500 then (if Nat.ble u 498 then (if Nat.ble u 497 then 2 else 1) else (if Nat.ble u 499 then 3 else 4)) else (if Nat.ble u 502 then (if Nat.ble u 501 then 2 else 4) else (if Nat.ble u 503 then 1 else 1)))))))))
private def pd_ct2_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 79 then (if Nat.ble u 39 then (if Nat.ble u 19 then (if Nat.ble u 9 then (if Nat.ble u 4 then (if Nat.ble u 1 then (if Nat.ble u 0 then [(0, 1, 1)] else [(53, 1, 0), (2, 1, 1)]) else (if Nat.ble u 2 then [(126, 3, 6)] else (if Nat.ble u 3 then [(5, 1, 1)] else [(80, 2, 2), (7, 1, 1)]))) else (if Nat.ble u 6 then (if Nat.ble u 5 then [(82, 2, 2), (4, 2, 3)] else [(52, 1, 0)]) else (if Nat.ble u 7 then [(1, 1, 1)] else (if Nat.ble u 8 then [(14, 1, 1)] else [(16, 1, 1)])))) else (if Nat.ble u 14 then (if Nat.ble u 11 then (if Nat.ble u 10 then [(115, 3, 1)] else [(28, 2, 3)]) else (if Nat.ble u 12 then [(19, 1, 1)] else (if Nat.ble u 13 then [(15, 1, 1)] else [(116, 2, 0), (93, 3, 1)]))) else (if Nat.ble u 16 then (if Nat.ble u 15 then [(63, 1, 0), (23, 1, 1)] else [(64, 1, 0), (90, 3, 1)]) else (if Nat.ble u 17 then [(108, 7, 20), (22, 1, 1)] else (if Nat.ble u 18 then [(65, 1, 0), (24, 1, 1)] else [(66, 1, 0), (26, 1, 1)]))))) else (if Nat.ble u 29 then (if Nat.ble u 24 then (if Nat.ble u 21 then (if Nat.ble u 20 then [(84, 4, 3)] else [(67, 3, 3)]) else (if Nat.ble u 22 then [(69, 1, 0), (37, 1, 1)] else (if Nat.ble u 23 then [(70, 1, 0), (29, 5, 9)] else [(71, 1, 0), (39, 1, 1)]))) else (if Nat.ble u 26 then (if Nat.ble u 25 then [(78, 2, 2), (49, 2, 1)] else [(68, 1, 0)]) else (if Nat.ble u 27 then [(95, 2, 0), (36, 1, 1)] else (if Nat.ble u 28 then [(133, 6, 30), (38, 1, 1)] else [(39, 4, 4), (85, 9, 105)])))) else (if Nat.ble u 34 then (if Nat.ble u 31 then (if Nat.ble u 30 then [(114, 3, 1)] else [(83, 2, 2), (44, 1, 1)]) else (if Nat.ble u 32 then [(21, 2, 3)] else (if Nat.ble u 33 then [(61, 2, 1)] else [(109, 2, 0), (60, 2, 1)]))) else (if Nat.ble u 36 then (if Nat.ble u 35 then [(45, 5, 4), (21, 5, 9)] else [(47, 1, 0)]) else (if Nat.ble u 37 then [(48, 1, 0)] else (if Nat.ble u 38 then [(74, 2, 2)] else [(46, 1, 0)])))))) else (if Nat.ble u 59 then (if Nat.ble u 49 then (if Nat.ble u 44 then (if Nat.ble u 41 then (if Nat.ble u 40 then [(55, 1, 0), (8, 1, 1)] else [(57, 1, 0), (10, 1, 1)]) else (if Nat.ble u 42 then [(56, 1, 0), (9, 1, 1)] else (if Nat.ble u 43 then [(58, 1, 0), (11, 1, 1)] else [(59, 1, 0), (20, 1, 1)]))) else (if Nat.ble u 46 then (if Nat.ble u 45 then [(31, 3, 2), (73, 1, 1)] else [(30, 3, 2)]) else (if Nat.ble u 47 then [(34, 3, 2), (143, 3, 7)] else (if Nat.ble u 48 then [(33, 3, 2), (119, 2, 3)] else [(120, 2, 3)])))) else (if Nat.ble u 54 then (if Nat.ble u 51 then (if Nat.ble u 50 then [(72, 4, 2)] else [(32, 3, 2), (75, 1, 1)]) else (if Nat.ble u 52 then [(79, 1, 1)] else (if Nat.ble u 53 then [(142, 5, 23)] else [(105, 1, 0)]))) else (if Nat.ble u 56 then (if Nat.ble u 55 then [(117, 4, 4)] else [(107, 1, 0)]) else (if Nat.ble u 57 then [(27, 3, 2)] else (if Nat.ble u 58 then [(62, 3, 4)] else [(60, 3, 4)]))))) else (if Nat.ble u 69 then (if Nat.ble u 64 then (if Nat.ble u 61 then (if Nat.ble u 60 then [(12, 9, 154)] else [(61, 3, 4)]) else (if Nat.ble u 62 then [(34, 4, 10), (74, 6, 15)] else (if Nat.ble u 63 then [(29, 4, 10), (75, 6, 15)] else [(35, 4, 10), (123, 2, 3)]))) else (if Nat.ble u 66 then (if Nat.ble u 65 then [(124, 2, 3)] else [(110, 4, 4)]) else (if Nat.ble u 67 then [(13, 3, 2)] else (if Nat.ble u 68 then [(91, 1, 0), (76, 1, 1)] else [(42, 3, 2), (156, 3, 7)])))) else (if Nat.ble u 74 then (if Nat.ble u 71 then (if Nat.ble u 70 then [(62, 6, 26), (155, 3, 7)] else [(94, 1, 0), (77, 1, 1)]) else (if Nat.ble u 72 then [(38, 3, 2), (108, 4, 15)] else (if Nat.ble u 73 then [(118, 1, 1)] else [(121, 1, 1)]))) else (if Nat.ble u 76 then (if Nat.ble u 75 then [(122, 1, 1)] else [(153, 2, 3)]) else (if Nat.ble u 77 then [(158, 2, 3)] else (if Nat.ble u 78 then [(147, 4, 11)] else [(125, 1, 1)]))))))) else (if Nat.ble u 119 then (if Nat.ble u 99 then (if Nat.ble u 89 then (if Nat.ble u 84 then (if Nat.ble u 81 then (if Nat.ble u 80 then [(128, 1, 1)] else [(129, 1, 1)]) else (if Nat.ble u 82 then [(118, 3, 3)] else (if Nat.ble u 83 then [(109, 3, 7)] else [(56, 2, 2), (9, 2, 1)]))) else (if Nat.ble u 86 then (if Nat.ble u 85 then [(17, 3, 5)] else [(57, 2, 2), (10, 2, 1)]) else (if Nat.ble u 87 then [(58, 2, 2), (11, 2, 1)] else (if Nat.ble u 88 then [(25, 5, 10), (25, 4, 13)] else [(55, 2, 2), (8, 2, 1)])))) else (if Nat.ble u 94 then (if Nat.ble u 91 then (if Nat.ble u 90 then [(137, 1, 0), (41, 2, 1)] else [(125, 5, 12), (13, 3, 5)]) else (if Nat.ble u 92 then [(100, 3, 2), (54, 3, 1)] else (if Nat.ble u 93 then [(103, 3, 2), (12, 3, 5)] else [(126, 5, 12)]))) else (if Nat.ble u 96 then (if Nat.ble u 95 then [(7, 5, 10), (50, 8, 81)] else [(138, 1, 0), (43, 2, 1)]) else (if Nat.ble u 97 then [(6, 8, 234), (40, 2, 1)] else (if Nat.ble u 98 then [(80, 2, 0), (1, 2, 1)] else [(82, 2, 0), (4, 2, 1)]))))) else (if Nat.ble u 109 then (if Nat.ble u 104 then (if Nat.ble u 101 then (if Nat.ble u 100 then [(127, 3, 4), (6, 2, 1)] else [(53, 2, 2), (2, 2, 1)]) else (if Nat.ble u 102 then [(5, 2, 1)] else (if Nat.ble u 103 then [(81, 2, 0), (3, 2, 1)] else [(139, 1, 0), (3, 3, 5)]))) else (if Nat.ble u 106 then (if Nat.ble u 105 then [(65, 2, 2), (24, 2, 1)] else [(66, 2, 2), (26, 2, 1)]) else (if Nat.ble u 107 then [(63, 2, 2), (23, 2, 1)] else (if Nat.ble u 108 then [(36, 2, 1)] else [(37, 2, 1)])))) else (if Nat.ble u 114 then (if Nat.ble u 111 then (if Nat.ble u 110 then [(134, 1, 0)] else [(47, 2, 2)]) else (if Nat.ble u 112 then [(45, 2, 2)] else (if Nat.ble u 113 then [(154, 4, 12)] else [(136, 1, 0), (20, 2, 1)]))) else (if Nat.ble u 116 then (if Nat.ble u 115 then [(111, 3, 2), (30, 3, 5)] else [(113, 3, 2), (33, 3, 5)]) else (if Nat.ble u 117 then [(112, 3, 2), (32, 3, 5)] else (if Nat.ble u 118 then [(140, 1, 1)] else [(99, 4, 13)])))))) else (if Nat.ble u 139 then (if Nat.ble u 129 then (if Nat.ble u 124 then (if Nat.ble u 121 then (if Nat.ble u 120 then [(85, 2, 3)] else [(145, 1, 1)]) else (if Nat.ble u 122 then [(141, 1, 1)] else (if Nat.ble u 123 then [(73, 4, 3)] else [(98, 9, 435)]))) else (if Nat.ble u 126 then (if Nat.ble u 125 then [(119, 2, 1)] else [(120, 2, 1)]) else (if Nat.ble u 127 then [(89, 4, 13)] else (if Nat.ble u 128 then [(121, 2, 1)] else [(144, 3, 5)])))) else (if Nat.ble u 134 then (if Nat.ble u 131 then (if Nat.ble u 130 then [(128, 2, 1)] else [(129, 2, 1)]) else (if Nat.ble u 132 then [(77, 1, 0), (46, 1, 1)] else (if Nat.ble u 133 then [(78, 1, 0), (49, 1, 1)] else [(157, 3, 6), (50, 1, 1)]))) else (if Nat.ble u 136 then (if Nat.ble u 135 then [(159, 3, 6), (51, 1, 1)] else [(83, 1, 0), (59, 1, 1)]) else (if Nat.ble u 137 then [(130, 2, 2), (101, 2, 1)] else (if Nat.ble u 138 then [(131, 2, 2), (102, 2, 1)] else [(122, 4, 6), (81, 2, 3)]))))) else (if Nat.ble u 149 then (if Nat.ble u 144 then (if Nat.ble u 141 then (if Nat.ble u 140 then [(79, 5, 6), (84, 1, 1)] else [(104, 3, 6), (106, 4, 5)]) else (if Nat.ble u 142 then [(152, 2, 2), (18, 4, 11)] else (if Nat.ble u 143 then [(150, 2, 2), (87, 1, 1)] else [(0, 5, 14), (88, 1, 1)]))) else (if Nat.ble u 146 then (if Nat.ble u 145 then [(151, 2, 2), (86, 1, 1)] else [(100, 3, 6), (54, 3, 5)]) else (if Nat.ble u 147 then [(123, 1, 0), (90, 1, 1)] else (if Nat.ble u 148 then [(146, 7, 102), (92, 1, 1)] else [(124, 1, 0), (94, 1, 1)])))) else (if Nat.ble u 154 then (if Nat.ble u 151 then (if Nat.ble u 150 then [(131, 1, 0), (102, 1, 1)] else [(130, 1, 0), (101, 1, 1)]) else (if Nat.ble u 152 then [(127, 3, 2), (52, 3, 5)] else (if Nat.ble u 153 then [(149, 2, 2), (132, 2, 1)] else [(96, 3, 6), (110, 1, 1)]))) else (if Nat.ble u 157 then (if Nat.ble u 155 then [(91, 3, 6), (76, 3, 1)] else (if Nat.ble u 156 then [(27, 8, 238), (113, 1, 1)] else [(97, 3, 6), (135, 2, 1)])) else (if Nat.ble u 158 then [(95, 3, 6), (111, 1, 1)] else (if Nat.ble u 159 then [(148, 2, 2), (112, 1, 1)] else [(160, 2, 2), (67, 3, 5)]))))))))
private def pd_ct2_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 79 then (if Nat.ble u 39 then (if Nat.ble u 19 then (if Nat.ble u 9 then (if Nat.ble u 4 then (if Nat.ble u 1 then (if Nat.ble u 0 then [(0, 1, 1), (144, 5, 14)] else [(7, 1, 1), (98, 2, 2)]) else (if Nat.ble u 2 then [(1, 1, 1), (101, 2, 2)] else (if Nat.ble u 3 then [(103, 2, 2), (104, 3, 5)] else [(5, 2, 3), (99, 2, 2)]))) else (if Nat.ble u 6 then (if Nat.ble u 5 then [(3, 1, 1), (102, 2, 2)] else [(97, 8, 87), (100, 2, 2)]) else (if Nat.ble u 7 then [(4, 1, 1), (95, 5, 10)] else (if Nat.ble u 8 then [(40, 1, 1), (89, 2, 2)] else [(42, 1, 1), (84, 2, 2)])))) else (if Nat.ble u 14 then (if Nat.ble u 11 then (if Nat.ble u 10 then [(41, 1, 1), (86, 2, 2)] else [(43, 1, 1), (87, 2, 2)]) else (if Nat.ble u 12 then [(60, 9, 178), (93, 3, 5)] else (if Nat.ble u 13 then [(67, 3, 2), (91, 3, 5)] else [(8, 1, 1)]))) else (if Nat.ble u 16 then (if Nat.ble u 15 then [(13, 1, 1)] else [(9, 1, 1)]) else (if Nat.ble u 17 then [(85, 3, 5)] else (if Nat.ble u 18 then [(142, 4, 13)] else [(12, 1, 1)]))))) else (if Nat.ble u 29 then (if Nat.ble u 24 then (if Nat.ble u 21 then (if Nat.ble u 20 then [(44, 1, 1), (114, 2, 2)] else [(32, 2, 3), (35, 5, 18)]) else (if Nat.ble u 22 then [(17, 1, 1)] else (if Nat.ble u 23 then [(15, 1, 1), (107, 2, 2)] else [(18, 1, 1), (105, 2, 2)]))) else (if Nat.ble u 26 then (if Nat.ble u 25 then [(88, 5, 10), (88, 4, 11)] else [(19, 1, 1), (106, 2, 2)]) else (if Nat.ble u 27 then [(57, 3, 2), (156, 8, 119)] else (if Nat.ble u 28 then [(11, 2, 3)] else [(23, 5, 18), (63, 4, 5)])))) else (if Nat.ble u 34 then (if Nat.ble u 31 then (if Nat.ble u 30 then [(46, 3, 2), (115, 3, 5)] else [(45, 3, 2)]) else (if Nat.ble u 32 then [(51, 3, 2), (117, 3, 5)] else (if Nat.ble u 33 then [(48, 3, 2), (116, 3, 5)] else [(47, 3, 2), (62, 4, 5)]))) else (if Nat.ble u 36 then (if Nat.ble u 35 then [(64, 4, 5)] else [(27, 1, 1), (108, 2, 2)]) else (if Nat.ble u 37 then [(22, 1, 1), (109, 2, 2)] else (if Nat.ble u 38 then [(28, 1, 1), (72, 3, 2)] else [(24, 1, 1), (29, 4, 2)])))))) else (if Nat.ble u 59 then (if Nat.ble u 49 then (if Nat.ble u 44 then (if Nat.ble u 41 then (if Nat.ble u 40 then [(97, 2, 2)] else [(90, 2, 2)]) else (if Nat.ble u 42 then [(69, 3, 2)] else (if Nat.ble u 43 then [(96, 2, 2)] else [(31, 1, 1)]))) else (if Nat.ble u 46 then (if Nat.ble u 45 then [(35, 5, 4), (112, 2, 1)] else [(39, 1, 0), (132, 1, 1)]) else (if Nat.ble u 47 then [(36, 1, 0), (111, 2, 1)] else (if Nat.ble u 48 then [(37, 1, 0)] else [(25, 2, 2), (133, 1, 1)])))) else (if Nat.ble u 54 then (if Nat.ble u 51 then (if Nat.ble u 50 then [(95, 8, 138), (134, 1, 1)] else [(135, 1, 1)]) else (if Nat.ble u 52 then [(6, 1, 0), (152, 3, 5)] else (if Nat.ble u 53 then [(1, 1, 0), (101, 2, 1)] else [(92, 3, 4), (146, 3, 5)]))) else (if Nat.ble u 56 then (if Nat.ble u 55 then [(40, 1, 0), (89, 2, 1)] else [(42, 1, 0), (84, 2, 1)]) else (if Nat.ble u 57 then [(41, 1, 0), (86, 2, 1)] else (if Nat.ble u 58 then [(43, 1, 0), (87, 2, 1)] else [(44, 1, 0), (136, 1, 1)]))))) else (if Nat.ble u 69 then (if Nat.ble u 64 then (if Nat.ble u 61 then (if Nat.ble u 60 then [(34, 2, 2), (59, 3, 1)] else [(33, 2, 2), (61, 3, 1)]) else (if Nat.ble u 62 then [(58, 3, 1), (70, 6, 22)] else (if Nat.ble u 63 then [(15, 1, 0), (107, 2, 1)] else [(16, 1, 0)]))) else (if Nat.ble u 66 then (if Nat.ble u 65 then [(18, 1, 0), (105, 2, 1)] else [(19, 1, 0), (106, 2, 1)]) else (if Nat.ble u 67 then [(21, 3, 6), (160, 3, 5)] else (if Nat.ble u 68 then [(26, 1, 0)] else [(22, 1, 0)])))) else (if Nat.ble u 74 then (if Nat.ble u 71 then (if Nat.ble u 70 then [(23, 1, 0)] else [(24, 1, 0)]) else (if Nat.ble u 72 then [(50, 4, 4)] else (if Nat.ble u 73 then [(45, 1, 1), (123, 4, 12)] else [(38, 2, 1), (62, 6, 60)]))) else (if Nat.ble u 76 then (if Nat.ble u 75 then [(51, 1, 1), (63, 6, 60)] else [(68, 1, 1), (155, 3, 4)]) else (if Nat.ble u 77 then [(71, 1, 1), (132, 1, 0)] else (if Nat.ble u 78 then [(25, 2, 1), (133, 1, 0)] else [(52, 1, 1), (140, 5, 12)]))))))) else (if Nat.ble u 119 then (if Nat.ble u 99 then (if Nat.ble u 89 then (if Nat.ble u 84 then (if Nat.ble u 81 then (if Nat.ble u 80 then [(4, 2, 1), (98, 2, 0)] else [(103, 2, 0), (139, 2, 3)]) else (if Nat.ble u 82 then [(5, 2, 1), (99, 2, 0)] else (if Nat.ble u 83 then [(31, 2, 1), (136, 1, 0)] else [(20, 4, 12), (140, 1, 1)]))) else (if Nat.ble u 86 then (if Nat.ble u 85 then [(29, 9, 300), (120, 2, 3)] else [(145, 1, 1)]) else (if Nat.ble u 87 then [(143, 1, 1)] else (if Nat.ble u 88 then [(144, 1, 1)] else [(127, 4, 11)])))) else (if Nat.ble u 94 then (if Nat.ble u 91 then (if Nat.ble u 90 then [(16, 3, 4), (147, 1, 1)] else [(68, 1, 0), (155, 3, 3)]) else (if Nat.ble u 92 then [(148, 1, 1)] else (if Nat.ble u 93 then [(14, 3, 4)] else [(71, 1, 0), (149, 1, 1)]))) else (if Nat.ble u 96 then (if Nat.ble u 95 then [(27, 2, 0), (158, 3, 3)] else [(154, 3, 3)]) else (if Nat.ble u 97 then [(157, 3, 3)] else (if Nat.ble u 98 then [(124, 9, 411)] else [(119, 4, 11)]))))) else (if Nat.ble u 109 then (if Nat.ble u 104 then (if Nat.ble u 101 then (if Nat.ble u 100 then [(92, 3, 2), (146, 3, 3)] else [(137, 2, 2), (151, 1, 1)]) else (if Nat.ble u 102 then [(138, 2, 2), (150, 1, 1)] else (if Nat.ble u 103 then [(93, 3, 2)] else [(141, 3, 3)]))) else (if Nat.ble u 106 then (if Nat.ble u 105 then [(54, 1, 0)] else [(141, 4, 10)]) else (if Nat.ble u 107 then [(56, 1, 0)] else (if Nat.ble u 108 then [(17, 7, 20), (72, 4, 15)] else [(34, 2, 0), (83, 3, 7)])))) else (if Nat.ble u 114 then (if Nat.ble u 111 then (if Nat.ble u 110 then [(66, 4, 2), (154, 1, 1)] else [(115, 3, 2), (158, 1, 1)]) else (if Nat.ble u 112 then [(117, 3, 2), (159, 1, 1)] else (if Nat.ble u 113 then [(116, 3, 2), (156, 1, 1)] else [(30, 3, 4)]))) else (if Nat.ble u 116 then (if Nat.ble u 115 then [(10, 3, 4)] else [(14, 2, 0)]) else (if Nat.ble u 117 then [(55, 4, 2)] else (if Nat.ble u 118 then [(73, 1, 1), (82, 3, 6)] else [(48, 2, 3), (125, 2, 2)])))))) else (if Nat.ble u 139 then (if Nat.ble u 129 then (if Nat.ble u 124 then (if Nat.ble u 121 then (if Nat.ble u 120 then [(49, 2, 3), (126, 2, 2)] else [(74, 1, 1), (128, 2, 2)]) else (if Nat.ble u 122 then [(75, 1, 1), (139, 4, 6)] else (if Nat.ble u 123 then [(64, 2, 3), (147, 1, 0)] else [(65, 2, 3), (149, 1, 0)]))) else (if Nat.ble u 126 then (if Nat.ble u 125 then [(79, 1, 1), (91, 5, 6)] else [(2, 3, 3), (94, 5, 6)]) else (if Nat.ble u 127 then [(100, 3, 1), (152, 3, 2)] else (if Nat.ble u 128 then [(80, 1, 1), (130, 2, 2)] else [(81, 1, 1), (131, 2, 2)])))) else (if Nat.ble u 134 then (if Nat.ble u 131 then (if Nat.ble u 130 then [(137, 2, 1), (151, 1, 0)] else [(138, 2, 1), (150, 1, 0)]) else (if Nat.ble u 132 then [(153, 2, 2)] else (if Nat.ble u 133 then [(28, 6, 30)] else [(110, 1, 0)]))) else (if Nat.ble u 136 then (if Nat.ble u 135 then [(157, 2, 2)] else [(114, 1, 0)]) else (if Nat.ble u 137 then [(90, 1, 0)] else (if Nat.ble u 138 then [(96, 1, 0)] else [(104, 1, 0)]))))) else (if Nat.ble u 149 then (if Nat.ble u 144 then (if Nat.ble u 141 then (if Nat.ble u 140 then [(118, 1, 1)] else [(122, 1, 1)]) else (if Nat.ble u 142 then [(53, 5, 29)] else (if Nat.ble u 143 then [(47, 3, 7)] else [(129, 3, 5)]))) else (if Nat.ble u 146 then (if Nat.ble u 145 then [(121, 1, 1)] else [(148, 7, 51)]) else (if Nat.ble u 147 then [(78, 4, 13)] else (if Nat.ble u 148 then [(159, 2, 1)] else [(153, 2, 1)])))) else (if Nat.ble u 154 then (if Nat.ble u 151 then (if Nat.ble u 150 then [(143, 2, 1)] else [(145, 2, 1)]) else (if Nat.ble u 152 then [(142, 2, 1)] else (if Nat.ble u 153 then [(76, 2, 3)] else [(113, 4, 3)]))) else (if Nat.ble u 157 then (if Nat.ble u 155 then [(70, 3, 7)] else (if Nat.ble u 156 then [(69, 3, 7)] else [(134, 3, 3)])) else (if Nat.ble u 158 then [(77, 2, 3)] else (if Nat.ble u 159 then [(135, 3, 3)] else [(160, 2, 1)]))))))))
private def GD_c3 : HubGraph := ⟨161, pd_ct2_out, pd_ct2_in⟩
private theorem pd_ct2_prev_inout : checkInOutConsistent GD_p3 = true := rfl
private theorem pd_ct2_contract_ok : checkContract GD_p3 GD_c3 pd_ct2_isHub pd_ct2_hubId pd_ct2_fdist pd_ct2_bdist = true := rfl

private def pd_s3_row (u : Nat) : Nat := (if Nat.ble u 79 then (if Nat.ble u 39 then (if Nat.ble u 19 then (if Nat.ble u 9 then (if Nat.ble u 4 then (if Nat.ble u 1 then (if Nat.ble u 0 then 2658579587503658590816908878305820672 else 520413734277656678878281028386892711824) else (if Nat.ble u 2 then 352920743904662883410306799436174491654 else (if Nat.ble u 3 then 598833114795312643154138507768206967949 else 778315120843247381906502152751446884369))) else (if Nat.ble u 6 then (if Nat.ble u 5 then 765672039291276388661853719235976694415 else 263208280622776236599016093863926401551) else (if Nat.ble u 7 then 682600521790052874913076690770479842834 else (if Nat.ble u 8 then 775630704615091978073788857759199806599 else 806867803674049394792011842768635233033)))) else (if Nat.ble u 14 then (if Nat.ble u 11 then (if Nat.ble u 10 then 510434139772497528783615832553930393735 else 766990719193589075690855511043516506375) else (if Nat.ble u 12 then 425368664686400566145807115052726665221 else (if Nat.ble u 13 then 945761663562211100483464723820636733461 else 597498500245371951098340096281986368649))) else (if Nat.ble u 16 then (if Nat.ble u 15 then 2025123522815568166412930734824095767 else 4000332544223839830959881048638214963211) else (if Nat.ble u 17 then 4595821507962964404325160453833270526341 else (if Nat.ble u 18 then 427362517618344006267216990672930292099 else 427367691544073377316841222199700358663))))) else (if Nat.ble u 29 then (if Nat.ble u 24 then (if Nat.ble u 21 then (if Nat.ble u 20 then 596859716819436660816699784996663705856 else 426749889991352641366191469946074219025) else (if Nat.ble u 22 then 427367693873877286831356849990456655879 else (if Nat.ble u 23 then 595515980879792651292573348250756644864 else 432685581207693249329748716287378524169))) else (if Nat.ble u 26 then (if Nat.ble u 25 then 257216287648890792065159076105204912830 else 598838273816439333781192301881759793169) else (if Nat.ble u 27 then 255233609226984943609727415435357831168 else (if Nat.ble u 28 then 597508877287904122081229289896013873929 else 513092393502000181797763535055934757032)))) else (if Nat.ble u 34 then (if Nat.ble u 31 then (if Nat.ble u 30 then 461917732376293851894992927220597559680 else 259880141006372459638629903950439089152) else (if Nat.ble u 32 then 511768518812201195536474992875155817231 else (if Nat.ble u 33 then 352256129911759662405341173899784686092 else 684563373499548380619831224682923756800))) else (if Nat.ble u 36 then (if Nat.ble u 35 then 597498494203875633133740435947242160519 else 699859674069128488811792320615155829632) else (if Nat.ble u 37 then 606149390665591710972920851417165529098 else (if Nat.ble u 38 then 528378796872265823226288752383479578642 else 531047353597669753848376097619925073920)))))) else (if Nat.ble u 59 then (if Nat.ble u 49 then (if Nat.ble u 44 then (if Nat.ble u 41 then (if Nat.ble u 40 then 257886013127772359810587680047118680965 else 264532572723804415504743379686809323781) else (if Nat.ble u 42 then 261873872382677567221981807051119153927 else (if Nat.ble u 43 then 259215241123557275683489798257541202821 else 2809349466543697380092462188662171468416))) else (if Nat.ble u 46 then (if Nat.ble u 45 then 1448251424869544855641769274901166065543 else 347603669150264946056845447955889553412) else (if Nat.ble u 47 then 1961276153098273429097795773011949944832 else (if Nat.ble u 48 then 263202884266533404736757467895482614791 else 937131943181700627718179275562423583493)))) else (if Nat.ble u 54 then (if Nat.ble u 51 then (if Nat.ble u 50 then 1448204368411090016417589818207112298496 else 1448219986500408051337485937131401642631) else (if Nat.ble u 52 then 598168501139188350126235196782148716680 else (if Nat.ble u 53 then 1617712091044436490900860920253237987083 else 2043703868886967702807365279402187358857))) else (if Nat.ble u 56 then (if Nat.ble u 55 then 854039698006012879728821387460956160905 else 3344163695604832304058172376831034509) else (if Nat.ble u 57 then 1194321910256439778464366014070307980168 else (if Nat.ble u 58 then 3333779119142156410975657451755438985 else 1619010245729002930474738143500334825513))))) else (if Nat.ble u 69 then (if Nat.ble u 64 then (if Nat.ble u 61 then (if Nat.ble u 60 then 171480877184967895714686421719597481986 else 513092636910796059597058695229924738320) else (if Nat.ble u 62 then 517838233400787055559243126562164345625 else (if Nat.ble u 63 then 521815532786996790983414151818508271641 else 271842866857928572336016987020442273466))) else (if Nat.ble u 66 then (if Nat.ble u 65 then 341674106580753630209459048149959115278 else 428022085408625750386093443303277103232) else (if Nat.ble u 67 then 348932859967591302460812187246530693509 else (if Nat.ble u 68 then 282476772411924627292303979346045045120 else 267855304243172476487087702181448615047)))) else (if Nat.ble u 74 then (if Nat.ble u 71 then (if Nat.ble u 70 then 257885973204149726719918184058937479168 else 257886134847189313096962750831212496146) else (if Nat.ble u 72 then 257221357346984666507557152695294935059 else (if Nat.ble u 73 then 427347086547934571977440904278790246283 else 1107958997234103770338505066813017296519))) else (if Nat.ble u 76 then (if Nat.ble u 75 then 597535365762671741766222461427360318601 else 1386628495186983630325629112675501184) else (if Nat.ble u 77 then 937267267423760065605498698720981649296 else (if Nat.ble u 78 then 1447560644661303007491492299697382425288 else 767660444331447629940061610715986052102))))))) else (if Nat.ble u 119 then (if Nat.ble u 99 then (if Nat.ble u 89 then (if Nat.ble u 84 then (if Nat.ble u 81 then (if Nat.ble u 80 then 1704771454776445435074276998027755702923 else 428053238286154324095136012267719706021) else (if Nat.ble u 82 then 1022218070613789203767266252495746514944 else (if Nat.ble u 83 then 426734272526383137153038934762330325760 else 1618345836764408281109197435250242410504))) else (if Nat.ble u 86 then (if Nat.ble u 85 then 767639674601679696543720417772874629652 else 2004352718629924187048591361323696143) else (if Nat.ble u 87 then 1448204409345299681371773336002608187332 else (if Nat.ble u 88 then 342286717897225659645493070694902220301 else 257216124807191130750073035059424707719)))) else (if Nat.ble u 94 then (if Nat.ble u 91 then (if Nat.ble u 90 then 427368098797256827311700702207313790080 else 262533442688451808893653193487210922510) else (if Nat.ble u 92 then 427357309179055333049040258929122118407 else (if Nat.ble u 93 then 257216530094949979826539947038810882721 else 442643390553016197741699166119292600884))) else (if Nat.ble u 96 then (if Nat.ble u 95 then 186102670721214661083814099350550775044 else 257226509673622522516371707995678131589) else (if Nat.ble u 97 then 257216125084760347836455059110664160261 else (if Nat.ble u 98 then 257216124430934730060060795857644078083 else 257216125715703719893889235576151917312))))) else (if Nat.ble u 109 then (if Nat.ble u 104 then (if Nat.ble u 101 then (if Nat.ble u 100 then 263862441903110809750643316634610107158 else 435997593161695612636844912592512156453) else (if Nat.ble u 102 then 434003618381848920886187365214638457363 else (if Nat.ble u 103 then 262533322912859125199518270916757897991 else 257226510314643349108328305162807493899))) else (if Nat.ble u 106 then (if Nat.ble u 105 then 259875478894512030932569900092619916690 else 265191572658665896440439621568524518035) else (if Nat.ble u 107 then 255223295708436323333655417755170604928 else (if Nat.ble u 108 then 2004511516722664249492480367695826965 else 7986483705891677266431905117268675840)))) else (if Nat.ble u 114 then (if Nat.ble u 111 then (if Nat.ble u 110 then 1276079888530236892526297748601145754905 else 340292751514869062022530381241894633484) else (if Nat.ble u 112 then 519074283615837677316494708210590094228 else (if Nat.ble u 113 then 2557445134419256299819859418611017876235 else 257221195025816426620844902249100532896))) else (if Nat.ble u 116 then (if Nat.ble u 115 then 257217260238234541234284868523478007812 else 258545595832870091825228358000933161363) else (if Nat.ble u 117 then 263862387074707179638151058470522191878 else (if Nat.ble u 118 then 3160317568055438387664966593588519501836 else 425363546702811790244974556580218601743)))))) else (if Nat.ble u 139 then (if Nat.ble u 129 then (if Nat.ble u 124 then (if Nat.ble u 121 then (if Nat.ble u 120 then 596859879740721269229621360408135795478 else 1971909733685537103567215127978942922763) else (if Nat.ble u 122 then 1365781888658692437741632555723285315595 else (if Nat.ble u 123 then 426760274602400871811256638275055665464 else 852082160562408389630548875092173029644))) else (if Nat.ble u 126 then (if Nat.ble u 125 then 348932856476871493308453142486222733828 else 271173018710803714985578532766193844744) else (if Nat.ble u 127 then 343616065536858905744582911054689222923 else (if Nat.ble u 128 then 601486053998608248453446199000071930655 else 516415826693762024605795012292295852624)))) else (if Nat.ble u 134 then (if Nat.ble u 131 then (if Nat.ble u 130 then 1635625434674881041457912164525497549320 else 1160426710180035223787802986837765636614) else (if Nat.ble u 132 then 263867541631726885755947936124305031173 else (if Nat.ble u 133 then 258550555010705164772028347998424580739 else 262538557710620989425492754878123298183))) else (if Nat.ble u 136 then (if Nat.ble u 135 then 262538313648326206062195745858042990981 else 267855019722455442806387116347765100327) else (if Nat.ble u 137 then 278484138734208892125440823495198146572 else (if Nat.ble u 138 then 266520802209343245110686092610404287365 else 259215240544241534173809054287722022533))))) else (if Nat.ble u 149 then (if Nat.ble u 144 then (if Nat.ble u 141 then (if Nat.ble u 140 then 2056273883267800428696650992819639434 else 1107922044613117183024687836736639731725) else (if Nat.ble u 142 then 5106245048203226837290641759554551103875 else (if Nat.ble u 143 then 2384012071460562381173119196613453024640 else 5616668596683372158666108973006625931659))) else (if Nat.ble u 146 then (if Nat.ble u 145 then 2045891155398227013969706637561167885 else 257216124468034245611818066385587044747) else (if Nat.ble u 147 then 597503687134701819090961181824282362243 else (if Nat.ble u 148 then 767655252020160112080479459672574378501 else 682579469260293077536824426169970524677)))) else (if Nat.ble u 154 then (if Nat.ble u 151 then (if Nat.ble u 150 then 852725865300010198246096817182574903941 else 852725848503775447141198803905739473563) else (if Nat.ble u 152 then 852710272880810850564367804409397199498 else (if Nat.ble u 153 then 1107922043671682219387816707296124338944 else 257226510975683987347250363434430287383))) else (if Nat.ble u 157 then (if Nat.ble u 155 then 1873557367310247477666649657799818117120 else (if Nat.ble u 156 then 597508875950483995163537909126415843337 else 257216136550715885391784035508853885345)) else (if Nat.ble u 158 then 2809344263801022515837124485651777242382 else (if Nat.ble u 159 then 257226517591699784747642236302805649581 else 1448204411189559842727106214660464018056))))))))
private def pd_s3_map (u : Nat) : Nat := (if Nat.ble u 79 then (if Nat.ble u 39 then (if Nat.ble u 19 then (if Nat.ble u 9 then (if Nat.ble u 4 then (if Nat.ble u 1 then (if Nat.ble u 0 then 18389962566908690563489993375851634275594525627626031105 else 17279963945203906347749491783644479488) else (if Nat.ble u 2 then 14336 else (if Nat.ble u 3 then 0 else 17179884544))) else (if Nat.ble u 6 then (if Nat.ble u 5 then 25441820502656358000089745567925054806170473708126208 else 0) else (if Nat.ble u 7 then 20752587082923245568 else (if Nat.ble u 8 then 0 else 29972762076954068041741683325197246005248)))) else (if Nat.ble u 14 then (if Nat.ble u 11 then (if Nat.ble u 10 then 40407597268924838442423368662782003216975138494873600 else 0) else (if Nat.ble u 12 then 47890485652059026823698344598483794915973006662594560 else (if Nat.ble u 13 then 47852207891584872838724694948194583552 else 0))) else (if Nat.ble u 16 then (if Nat.ble u 15 then 61299821634635554386173772921624086387998040238317409280 else 61327106452763032390605760113486631293461504) else (if Nat.ble u 17 then 61144487806106130205456592480203964416 else (if Nat.ble u 18 then 54187310716521807872 else 72477489750756020972386004330052179093094400))))) else (if Nat.ble u 29 then (if Nat.ble u 24 then (if Nat.ble u 21 then (if Nat.ble u 20 then 79925945653654475945725976293843123875210068021 else 68540030527372445876224) else (if Nat.ble u 22 then 79753679747094952374228423616820734976 else (if Nat.ble u 23 then 98774126657460216322354029471354991054916015219603517 else 89058275717589363484555073038783086592))) else (if Nat.ble u 26 then (if Nat.ble u 25 then 0 else 90865195024359483499359552063737856) else (if Nat.ble u 27 then 110746748070386499529802421883995245285760315401773127 else (if Nat.ble u 28 then 0 else 112752673994219865611843714373066346600956166144)))) else (if Nat.ble u 34 then (if Nat.ble u 31 then (if Nat.ble u 30 then 114445201209085471838046783623778269134928 else 85) else (if Nat.ble u 32 then 0 else (if Nat.ble u 33 then 0 else 123982412078952419896618259161478972047446))) else (if Nat.ble u 36 then (if Nat.ble u 35 then 123618203607997284794483162607911960576 else 135198267890707027400396155112767057135927390) else (if Nat.ble u 37 then 108851651250176 else (if Nat.ble u 38 then 143699882421244629366729359665077953916669952 else 152863245556477972651549272864652274987931116648)))))) else (if Nat.ble u 59 then (if Nat.ble u 49 then (if Nat.ble u 44 then (if Nat.ble u 41 then (if Nat.ble u 40 then 113246208 else 125668444002146320384) else (if Nat.ble u 42 then 126821365506753167360 else (if Nat.ble u 43 then 0 else 111))) else (if Nat.ble u 46 then (if Nat.ble u 45 then 135399691796838467567091712 else 140235527661270136460002304) else (if Nat.ble u 47 then 179764701391863224754688929976586158306845878507637 else (if Nat.ble u 48 then 154742504910672534495534514176 else 0)))) else (if Nat.ble u 54 then (if Nat.ble u 51 then (if Nat.ble u 50 then 167451573842490695930781040979868798 else 142936511610880) else (if Nat.ble u 52 then 0 else (if Nat.ble u 53 then 140660178944 else 0))) else (if Nat.ble u 56 then (if Nat.ble u 55 then 148618787703226368 else 209951889098816513681933132267987385842937301274053312512) else (if Nat.ble u 57 then 191919436673799510153158306759979823005696 else (if Nat.ble u 58 then 220679357884887308513813839353971997923160228477869752320 else 204888096511500100289362581293692680843445248))))) else (if Nat.ble u 69 then (if Nat.ble u 64 then (if Nat.ble u 61 then (if Nat.ble u 60 then 211857079386040919844767765863113614428360704 else 0) else (if Nat.ble u 62 then 207359567342447059164695282091558961152 else (if Nat.ble u 63 then 211347251329801623791705322754226156544 else 190075250935675018543104))) else (if Nat.ble u 66 then (if Nat.ble u 65 then 0 else 223225232700135632032161668680490862772386) else (if Nat.ble u 67 then 222196555615710146121519794841647579136 else (if Nat.ble u 68 then 210449806678514646914313486504 else 183609851904)))) else (if Nat.ble u 74 then (if Nat.ble u 71 then (if Nat.ble u 70 then 231285671266575361885262428674537291948 else 0) else (if Nat.ble u 72 then 231057210204799829469801889187150848 else (if Nat.ble u 73 then 261608793082231622358459585056214660518411925192704 else 243248723228859629449245347068212412416))) else (if Nat.ble u 76 then (if Nat.ble u 75 then 245907179220431878838013397920009682944 else 288109161682787105371369241104258126520322955171306930362) else (if Nat.ble u 77 then 202937204736 else (if Nat.ble u 78 then 0 else 0))))))) else (if Nat.ble u 119 then (if Nat.ble u 99 then (if Nat.ble u 89 then (if Nat.ble u 84 then (if Nat.ble u 81 then (if Nat.ble u 80 then 219055085875300925440 else 0) else (if Nat.ble u 82 then 207232368831 else (if Nat.ble u 83 then 235740534824852689067704514 else 272225893536751011580694930375482017841152))) else (if Nat.ble u 86 then (if Nat.ble u 85 then 268504055148553243625484790376301592576 else 318759072500105164566156959316252557478078168617206361088) else (if Nat.ble u 87 then 243266668593898586112 else (if Nat.ble u 88 then 0 else 0)))) else (if Nat.ble u 94 then (if Nat.ble u 91 then (if Nat.ble u 90 then 251466015212808607629524 else 294289749038784589597676586172534027714560) else (if Nat.ble u 92 then 0 else (if Nat.ble u 93 then 0 else 0))) else (if Nat.ble u 96 then (if Nat.ble u 95 then 257368973316628666122240 else 0) else (if Nat.ble u 97 then 252489809508899487744 else (if Nat.ble u 98 then 0 else 295088615064251323784893991261648715996))))) else (if Nat.ble u 109 then (if Nat.ble u 104 then (if Nat.ble u 101 then (if Nat.ble u 100 then 0 else 257101495527326875648) else (if Nat.ble u 102 then 246290604621824 else (if Nat.ble u 103 then 0 else 0))) else (if Nat.ble u 106 then (if Nat.ble u 105 then 0 else 314998026221311750166776074705998524790603776) else (if Nat.ble u 107 then 345709443621374312112450132729616664790088347713274083 else (if Nat.ble u 108 then 355538965480886215139136510298871730599547476346595704832 else 358603956562617992855853204353172348966784954590962909417)))) else (if Nat.ble u 114 then (if Nat.ble u 111 then (if Nat.ble u 110 then 354688909689818024516248238175556710126808151321739264 else 362172142045226820411285830366782060077655392851834880) else (if Nat.ble u 112 then 330754460647152186486400118423678701535232 else (if Nat.ble u 113 then 0 else 353957763990056568389657112663401478632264171520))) else (if Nat.ble u 116 then (if Nat.ble u 115 then 344700720778927524121235359175088221185024 else 0) else (if Nat.ble u 117 then 260096 else (if Nat.ble u 118 then 318150590096342730649343622144 else 389110195923332468415502054618826456428716344437899264)))))) else (if Nat.ble u 139 then (if Nat.ble u 129 then (if Nat.ble u 124 then (if Nat.ble u 121 then (if Nat.ble u 120 then 280246616064 else 393526442824012986120118705229313348821219007535104) else (if Nat.ble u 122 then 396066943716674690833198589666112698326757719422976 else (if Nat.ble u 123 then 0 else 0))) else (if Nat.ble u 126 then (if Nat.ble u 125 then 299067162755072 else 362879242849282033302739327456534069248) else (if Nat.ble u 127 then 0 else (if Nat.ble u 128 then 396774858940453001766625522461654935384748982272 else 0)))) else (if Nat.ble u 134 then (if Nat.ble u 131 then (if Nat.ble u 130 then 402484231820461105593269907105135282427879489536 else 0) else (if Nat.ble u 132 then 387921898289869848348247052472520704027648 else (if Nat.ble u 133 then 0 else 382817662786055771727185219643229863936))) else (if Nat.ble u 136 then (if Nat.ble u 135 then 303038464 else 418183573963225282820751175017746748817239179264) else (if Nat.ble u 137 then 301056 else (if Nat.ble u 138 then 0 else 0))))) else (if Nat.ble u 149 then (if Nat.ble u 144 then (if Nat.ble u 141 then (if Nat.ble u 140 then 455151175637168990932429067063641827534765844744280997888 else 370144071746328702195150618624) else (if Nat.ble u 142 then 345876451382054092800 else (if Nat.ble u 143 then 413783358175861171571463522637355805573421 else 0))) else (if Nat.ble u 146 then (if Nat.ble u 145 then 478138608750157324221194179543767079098509449736592081920 else 0) else (if Nat.ble u 147 then 0 else (if Nat.ble u 148 then 0 else 0)))) else (if Nat.ble u 154 then (if Nat.ble u 151 then (if Nat.ble u 150 then 328204288 else 373430122420990283612160) else (if Nat.ble u 152 then 0 else (if Nat.ble u 153 then 424023730655388163456314452570879820093 else 0))) else (if Nat.ble u 157 then (if Nat.ble u 155 then 354042744472896 else (if Nat.ble u 156 then 330752 else 373546567492618420224)) else (if Nat.ble u 158 then 431999098630097658693737294591111987200 else (if Nat.ble u 159 then 0 else 384872868353876084916224))))))))
private def pd_s3_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 162 then (if Nat.ble u 80 then (if Nat.ble u 39 then (if Nat.ble u 19 then (if Nat.ble u 9 then (if Nat.ble u 4 then (if Nat.ble u 1 then (if Nat.ble u 0 then [(0, 1, 1)] else [(2, 1, 1)]) else (if Nat.ble u 2 then [(4, 1, 1)] else (if Nat.ble u 3 then [(5, 1, 1)] else [(6, 1, 1)]))) else (if Nat.ble u 6 then (if Nat.ble u 5 then [(8, 1, 1)] else [(10, 1, 1)]) else (if Nat.ble u 7 then [(11, 1, 1)] else (if Nat.ble u 8 then [(1, 1, 1)] else [(3, 1, 1)])))) else (if Nat.ble u 14 then (if Nat.ble u 11 then (if Nat.ble u 10 then [(7, 1, 1)] else [(9, 1, 1)]) else (if Nat.ble u 12 then [(13, 1, 1)] else (if Nat.ble u 13 then [(272, 3, 6)] else [(189, 2, 2)]))) else (if Nat.ble u 16 then (if Nat.ble u 15 then [(17, 1, 1)] else [(191, 2, 2)]) else (if Nat.ble u 17 then [(12, 1, 1)] else (if Nat.ble u 18 then [(42, 1, 1)] else [(43, 1, 1)]))))) else (if Nat.ble u 29 then (if Nat.ble u 24 then (if Nat.ble u 21 then (if Nat.ble u 20 then [(40, 1, 1)] else [(41, 1, 1)]) else (if Nat.ble u 22 then [(249, 3, 1)] else (if Nat.ble u 23 then [(251, 3, 1)] else [(252, 3, 1)]))) else (if Nat.ble u 26 then (if Nat.ble u 25 then [(250, 3, 1)] else [(248, 3, 1)]) else (if Nat.ble u 27 then [(47, 1, 1)] else (if Nat.ble u 28 then [(48, 1, 1)] else [(50, 1, 1)])))) else (if Nat.ble u 34 then (if Nat.ble u 31 then (if Nat.ble u 30 then [(51, 1, 1)] else [(49, 1, 1)]) else (if Nat.ble u 32 then [(37, 1, 1)] else (if Nat.ble u 33 then [(38, 1, 1)] else [(39, 1, 1)]))) else (if Nat.ble u 36 then (if Nat.ble u 35 then [(36, 1, 1)] else [(157, 1, 0)]) else (if Nat.ble u 37 then [(62, 1, 1)] else (if Nat.ble u 38 then [(61, 1, 1)] else [(64, 1, 1)])))))) else (if Nat.ble u 59 then (if Nat.ble u 49 then (if Nat.ble u 44 then (if Nat.ble u 41 then (if Nat.ble u 40 then [(159, 1, 0)] else [(160, 1, 0)]) else (if Nat.ble u 42 then [(212, 3, 1)] else (if Nat.ble u 43 then [(211, 3, 1)] else [(59, 1, 1)]))) else (if Nat.ble u 46 then (if Nat.ble u 45 then [(58, 1, 1)] else [(66, 1, 1)]) else (if Nat.ble u 47 then [(68, 1, 1)] else (if Nat.ble u 48 then [(163, 1, 0)] else [(161, 1, 0)])))) else (if Nat.ble u 54 then (if Nat.ble u 51 then (if Nat.ble u 50 then [(67, 1, 1)] else [(162, 1, 0)]) else (if Nat.ble u 52 then [(195, 4, 3)] else (if Nat.ble u 53 then [(197, 4, 3)] else [(196, 4, 3)]))) else (if Nat.ble u 56 then (if Nat.ble u 55 then [(199, 4, 3)] else [(164, 3, 3)]) else (if Nat.ble u 57 then [(165, 3, 3)] else (if Nat.ble u 58 then [(170, 1, 0)] else [(97, 1, 1)]))))) else (if Nat.ble u 69 then (if Nat.ble u 64 then (if Nat.ble u 61 then (if Nat.ble u 60 then [(77, 5, 9)] else [(172, 1, 0)]) else (if Nat.ble u 62 then [(74, 5, 9)] else (if Nat.ble u 63 then [(171, 1, 0)] else [(78, 5, 9)]))) else (if Nat.ble u 66 then (if Nat.ble u 65 then [(173, 1, 0), (75, 5, 9)] else [(104, 1, 1)]) else (if Nat.ble u 67 then [(168, 1, 0)] else (if Nat.ble u 68 then [(169, 1, 0)] else [(167, 1, 0)])))) else (if Nat.ble u 74 then (if Nat.ble u 71 then (if Nat.ble u 70 then [(216, 2, 0), (93, 1, 1)] else [(217, 2, 0)]) else (if Nat.ble u 72 then [(96, 1, 1)] else (if Nat.ble u 73 then [(95, 1, 1)] else [(106, 4, 4)]))) else (if Nat.ble u 77 then (if Nat.ble u 75 then [(104, 4, 4)] else (if Nat.ble u 76 then [(200, 9, 105)] else [(105, 4, 4)])) else (if Nat.ble u 78 then [(103, 4, 4)] else (if Nat.ble u 79 then [(243, 3, 1)] else [(244, 3, 1)]))))))) else (if Nat.ble u 121 then (if Nat.ble u 100 then (if Nat.ble u 90 then (if Nat.ble u 85 then (if Nat.ble u 82 then (if Nat.ble u 81 then [(246, 3, 1)] else [(245, 3, 1)]) else (if Nat.ble u 83 then [(247, 3, 1)] else (if Nat.ble u 84 then [(110, 1, 1)] else [(147, 2, 1)]))) else (if Nat.ble u 87 then (if Nat.ble u 86 then [(232, 2, 0)] else [(149, 2, 1)]) else (if Nat.ble u 88 then [(151, 2, 1)] else (if Nat.ble u 89 then [(148, 2, 1)] else [(150, 2, 1)])))) else (if Nat.ble u 95 then (if Nat.ble u 92 then (if Nat.ble u 91 then [(57, 5, 9)] else [(56, 5, 9)]) else (if Nat.ble u 93 then [(117, 1, 0)] else (if Nat.ble u 94 then [(120, 1, 0)] else [(116, 1, 0)]))) else (if Nat.ble u 97 then (if Nat.ble u 96 then [(118, 1, 0)] else [(123, 1, 0)]) else (if Nat.ble u 98 then [(124, 1, 0)] else (if Nat.ble u 99 then [(180, 2, 2)] else [(179, 2, 2)]))))) else (if Nat.ble u 110 then (if Nat.ble u 105 then (if Nat.ble u 102 then (if Nat.ble u 101 then [(181, 2, 2)] else [(182, 2, 2)]) else (if Nat.ble u 103 then [(112, 1, 0)] else (if Nat.ble u 104 then [(113, 1, 0)] else [(114, 1, 0)]))) else (if Nat.ble u 107 then (if Nat.ble u 106 then [(115, 1, 0)] else [(131, 1, 0)]) else (if Nat.ble u 108 then [(140, 1, 0), (25, 1, 1)] else (if Nat.ble u 109 then [(134, 1, 0), (20, 1, 1)] else [(144, 1, 0), (52, 1, 1)])))) else (if Nat.ble u 115 then (if Nat.ble u 112 then (if Nat.ble u 111 then [(84, 3, 2), (178, 1, 1)] else [(83, 3, 2)]) else (if Nat.ble u 113 then [(80, 3, 2)] else (if Nat.ble u 114 then [(81, 3, 2)] else [(79, 3, 2)]))) else (if Nat.ble u 118 then (if Nat.ble u 116 then [(86, 3, 2), (300, 3, 7)] else (if Nat.ble u 117 then [(90, 3, 2)] else [(87, 3, 2), (301, 3, 7)])) else (if Nat.ble u 119 then [(85, 3, 2)] else (if Nat.ble u 120 then [(302, 3, 7)] else [(88, 3, 2)])))))) else (if Nat.ble u 141 then (if Nat.ble u 131 then (if Nat.ble u 126 then (if Nat.ble u 123 then (if Nat.ble u 122 then [(303, 3, 7)] else [(257, 2, 3)]) else (if Nat.ble u 124 then [(258, 2, 3)] else (if Nat.ble u 125 then [(177, 4, 2)] else [(176, 4, 2)]))) else (if Nat.ble u 128 then (if Nat.ble u 127 then [(174, 4, 2)] else [(175, 4, 2)]) else (if Nat.ble u 129 then [(183, 1, 1)] else (if Nat.ble u 130 then [(299, 5, 23)] else [(253, 4, 4)])))) else (if Nat.ble u 136 then (if Nat.ble u 133 then (if Nat.ble u 132 then [(230, 1, 0)] else [(226, 1, 0)]) else (if Nat.ble u 134 then [(227, 1, 0)] else (if Nat.ble u 135 then [(228, 1, 0)] else [(229, 1, 0)]))) else (if Nat.ble u 138 then (if Nat.ble u 137 then [(72, 3, 2)] else [(70, 3, 2)]) else (if Nat.ble u 139 then [(71, 3, 2)] else (if Nat.ble u 140 then [(73, 3, 2)] else [(154, 3, 4)]))))) else (if Nat.ble u 151 then (if Nat.ble u 146 then (if Nat.ble u 143 then (if Nat.ble u 142 then [(152, 3, 4)] else [(155, 3, 4)]) else (if Nat.ble u 144 then [(151, 3, 4)] else (if Nat.ble u 145 then [(147, 3, 4)] else [(148, 3, 4)]))) else (if Nat.ble u 148 then (if Nat.ble u 147 then [(31, 9, 154)] else [(29, 9, 154)]) else (if Nat.ble u 149 then [(27, 9, 154)] else (if Nat.ble u 150 then [(30, 9, 154)] else [(28, 9, 154)])))) else (if Nat.ble u 156 then (if Nat.ble u 153 then (if Nat.ble u 152 then [(89, 4, 10)] else [(86, 4, 10), (180, 6, 15)]) else (if Nat.ble u 154 then [(87, 4, 10)] else (if Nat.ble u 155 then [(182, 6, 15)] else [(74, 4, 10)]))) else (if Nat.ble u 159 then (if Nat.ble u 157 then [(76, 4, 10)] else (if Nat.ble u 158 then [(184, 6, 15)] else [(92, 4, 10)])) else (if Nat.ble u 160 then [(91, 4, 10)] else (if Nat.ble u 161 then [(234, 4, 4)] else [(236, 4, 4)])))))))) else (if Nat.ble u 243 then (if Nat.ble u 202 then (if Nat.ble u 182 then (if Nat.ble u 172 then (if Nat.ble u 167 then (if Nat.ble u 164 then (if Nat.ble u 163 then [(235, 4, 4)] else [(33, 3, 2)]) else (if Nat.ble u 165 then [(32, 3, 2)] else (if Nat.ble u 166 then [(34, 3, 2)] else [(185, 1, 1)]))) else (if Nat.ble u 169 then (if Nat.ble u 168 then [(213, 1, 0)] else [(187, 1, 1)]) else (if Nat.ble u 170 then [(109, 3, 2), (322, 3, 7)] else (if Nat.ble u 171 then [(319, 3, 7)] else [(152, 6, 26), (320, 3, 7)])))) else (if Nat.ble u 177 then (if Nat.ble u 174 then (if Nat.ble u 173 then [(153, 6, 26), (321, 3, 7)] else [(101, 3, 2)]) else (if Nat.ble u 175 then [(100, 3, 2)] else (if Nat.ble u 176 then [(102, 3, 2), (231, 4, 15)] else [(99, 3, 2)]))) else (if Nat.ble u 179 then (if Nat.ble u 178 then [(256, 1, 1)] else [(264, 1, 1)]) else (if Nat.ble u 180 then [(266, 1, 1)] else (if Nat.ble u 181 then [(268, 1, 1)] else [(261, 1, 1)]))))) else (if Nat.ble u 192 then (if Nat.ble u 187 then (if Nat.ble u 184 then (if Nat.ble u 183 then [(270, 1, 1)] else [(269, 1, 1)]) else (if Nat.ble u 185 then [(316, 2, 3)] else (if Nat.ble u 186 then [(318, 2, 3)] else [(317, 2, 3)]))) else (if Nat.ble u 189 then (if Nat.ble u 188 then [(324, 2, 3)] else [(276, 1, 1)]) else (if Nat.ble u 190 then [(254, 3, 3)] else (if Nat.ble u 191 then [(256, 3, 3)] else [(255, 3, 3)])))) else (if Nat.ble u 197 then (if Nat.ble u 194 then (if Nat.ble u 193 then [(232, 3, 7)] else [(233, 3, 7)]) else (if Nat.ble u 195 then [(135, 2, 2), (21, 2, 1)] else (if Nat.ble u 196 then [(136, 2, 2)] else [(18, 2, 1)]))) else (if Nat.ble u 199 then (if Nat.ble u 198 then [(133, 2, 2)] else [(132, 2, 2), (19, 2, 1)]) else (if Nat.ble u 200 then [(45, 3, 5)] else (if Nat.ble u 201 then [(44, 3, 5)] else [(137, 2, 2)])))))) else (if Nat.ble u 222 then (if Nat.ble u 212 then (if Nat.ble u 207 then (if Nat.ble u 204 then (if Nat.ble u 203 then [(26, 2, 1)] else [(139, 2, 2)]) else (if Nat.ble u 205 then [(22, 2, 1)] else (if Nat.ble u 206 then [(138, 2, 2), (24, 2, 1)] else [(23, 2, 1)]))) else (if Nat.ble u 209 then (if Nat.ble u 208 then [(142, 2, 2)] else [(143, 2, 2)]) else (if Nat.ble u 210 then [(141, 2, 2)] else (if Nat.ble u 211 then [(293, 1, 0)] else [(108, 2, 1)])))) else (if Nat.ble u 217 then (if Nat.ble u 214 then (if Nat.ble u 213 then [(35, 3, 5)] else [(33, 3, 5)]) else (if Nat.ble u 215 then [(271, 5, 12)] else (if Nat.ble u 216 then [(128, 8, 81)] else [(125, 8, 81)]))) else (if Nat.ble u 219 then (if Nat.ble u 218 then [(107, 2, 1)] else [(192, 2, 0), (14, 2, 1)]) else (if Nat.ble u 220 then [(190, 2, 0)] else (if Nat.ble u 221 then [(15, 2, 1)] else [(130, 2, 2)]))))) else (if Nat.ble u 232 then (if Nat.ble u 227 then (if Nat.ble u 224 then (if Nat.ble u 223 then [(16, 2, 1)] else [(161, 2, 2)]) else (if Nat.ble u 225 then [(69, 2, 1)] else (if Nat.ble u 226 then [(61, 2, 1)] else [(65, 2, 1)]))) else (if Nat.ble u 229 then (if Nat.ble u 228 then [(157, 2, 2)] else [(158, 2, 2), (63, 2, 1)]) else (if Nat.ble u 230 then [(156, 2, 2), (60, 2, 1)] else (if Nat.ble u 231 then [(94, 2, 1)] else [(97, 2, 1)])))) else (if Nat.ble u 237 then (if Nat.ble u 234 then (if Nat.ble u 233 then [(98, 2, 1)] else [(285, 1, 0)]) else (if Nat.ble u 235 then [(286, 1, 0)] else (if Nat.ble u 236 then [(287, 1, 0)] else [(118, 2, 2)]))) else (if Nat.ble u 240 then (if Nat.ble u 238 then [(119, 2, 2)] else (if Nat.ble u 239 then [(121, 2, 2)] else [(122, 2, 2)])) else (if Nat.ble u 241 then [(117, 2, 2)] else (if Nat.ble u 242 then [(111, 2, 2)] else [(290, 1, 0), (54, 2, 1)]))))))) else (if Nat.ble u 284 then (if Nat.ble u 263 then (if Nat.ble u 253 then (if Nat.ble u 248 then (if Nat.ble u 245 then (if Nat.ble u 244 then [(291, 1, 0)] else [(292, 1, 0), (53, 2, 1)]) else (if Nat.ble u 246 then [(289, 1, 0)] else (if Nat.ble u 247 then [(55, 2, 1)] else [(238, 3, 2)]))) else (if Nat.ble u 250 then (if Nat.ble u 249 then [(239, 3, 2)] else [(240, 3, 2), (82, 3, 5)]) else (if Nat.ble u 251 then [(80, 3, 5)] else (if Nat.ble u 252 then [(241, 3, 2)] else [(242, 3, 2)])))) else (if Nat.ble u 258 then (if Nat.ble u 255 then (if Nat.ble u 254 then [(294, 1, 1)] else [(295, 1, 1)]) else (if Nat.ble u 256 then [(296, 1, 1)] else (if Nat.ble u 257 then [(221, 4, 13)] else [(220, 4, 13)]))) else (if Nat.ble u 260 then (if Nat.ble u 259 then [(219, 4, 13)] else [(201, 2, 3)]) else (if Nat.ble u 261 then [(305, 1, 1)] else (if Nat.ble u 262 then [(306, 1, 1)] else [(307, 1, 1)]))))) else (if Nat.ble u 273 then (if Nat.ble u 268 then (if Nat.ble u 265 then (if Nat.ble u 264 then [(310, 1, 1)] else [(311, 1, 1)]) else (if Nat.ble u 266 then [(304, 1, 1)] else (if Nat.ble u 267 then [(308, 1, 1)] else [(309, 1, 1)]))) else (if Nat.ble u 270 then (if Nat.ble u 269 then [(297, 1, 1)] else [(298, 1, 1)]) else (if Nat.ble u 271 then [(259, 2, 1)] else (if Nat.ble u 272 then [(260, 2, 1)] else [(265, 2, 1)])))) else (if Nat.ble u 278 then (if Nat.ble u 275 then (if Nat.ble u 274 then [(262, 2, 1)] else [(264, 2, 1)]) else (if Nat.ble u 276 then [(263, 2, 1)] else (if Nat.ble u 277 then [(267, 2, 1)] else [(273, 2, 1)]))) else (if Nat.ble u 281 then (if Nat.ble u 279 then [(274, 2, 1)] else (if Nat.ble u 280 then [(275, 2, 1)] else [(277, 2, 1)])) else (if Nat.ble u 282 then [(188, 1, 0)] else (if Nat.ble u 283 then [(114, 1, 1)] else [(113, 1, 1)])))))) else (if Nat.ble u 304 then (if Nat.ble u 294 then (if Nat.ble u 289 then (if Nat.ble u 286 then (if Nat.ble u 285 then [(127, 1, 1)] else [(323, 3, 6)]) else (if Nat.ble u 287 then [(126, 1, 1)] else (if Nat.ble u 288 then [(129, 1, 1)] else [(145, 1, 1)]))) else (if Nat.ble u 291 then (if Nat.ble u 290 then [(146, 1, 1)] else [(193, 1, 0)]) else (if Nat.ble u 292 then [(194, 1, 0)] else (if Nat.ble u 293 then [(278, 2, 2)] else [(196, 1, 1)])))) else (if Nat.ble u 299 then (if Nat.ble u 296 then (if Nat.ble u 295 then [(198, 1, 1)] else [(199, 1, 1)]) else (if Nat.ble u 297 then [(225, 4, 5)] else (if Nat.ble u 298 then [(224, 4, 5)] else [(46, 4, 11)]))) else (if Nat.ble u 301 then (if Nat.ble u 300 then [(312, 2, 2)] else [(209, 1, 1)]) else (if Nat.ble u 302 then [(210, 1, 1)] else (if Nat.ble u 303 then [(208, 1, 1)] else [(314, 2, 2)]))))) else (if Nat.ble u 314 then (if Nat.ble u 309 then (if Nat.ble u 306 then (if Nat.ble u 305 then [(203, 1, 1)] else [(204, 1, 1)]) else (if Nat.ble u 307 then [(313, 2, 2), (205, 1, 1)] else (if Nat.ble u 308 then [(315, 2, 2)] else [(207, 1, 1)]))) else (if Nat.ble u 311 then (if Nat.ble u 310 then [(202, 1, 1)] else [(206, 1, 1)]) else (if Nat.ble u 312 then [(223, 1, 1)] else (if Nat.ble u 313 then [(279, 1, 0), (222, 1, 1)] else [(280, 1, 0)])))) else (if Nat.ble u 319 then (if Nat.ble u 316 then (if Nat.ble u 315 then [(281, 1, 0)] else [(282, 2, 1)]) else (if Nat.ble u 317 then [(284, 2, 1)] else (if Nat.ble u 318 then [(283, 2, 1)] else [(186, 3, 1)]))) else (if Nat.ble u 322 then (if Nat.ble u 320 then [(214, 3, 6)] else (if Nat.ble u 321 then [(215, 3, 6)] else [(71, 8, 238)])) else (if Nat.ble u 323 then [(218, 3, 6), (288, 2, 1)] else (if Nat.ble u 324 then [(237, 1, 1)] else [(325, 2, 2), (166, 3, 5)])))))))))
private def pd_s3_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 162 then (if Nat.ble u 80 then (if Nat.ble u 39 then (if Nat.ble u 19 then (if Nat.ble u 9 then (if Nat.ble u 4 then (if Nat.ble u 1 then (if Nat.ble u 0 then [(0, 1, 1)] else [(8, 1, 1)]) else (if Nat.ble u 2 then [(1, 1, 1)] else (if Nat.ble u 3 then [(9, 1, 1)] else [(2, 1, 1)]))) else (if Nat.ble u 6 then (if Nat.ble u 5 then [(3, 1, 1)] else [(4, 1, 1)]) else (if Nat.ble u 7 then [(10, 1, 1)] else (if Nat.ble u 8 then [(5, 1, 1)] else [(11, 1, 1)])))) else (if Nat.ble u 14 then (if Nat.ble u 11 then (if Nat.ble u 10 then [(6, 1, 1)] else [(7, 1, 1)]) else (if Nat.ble u 12 then [(17, 1, 1)] else (if Nat.ble u 13 then [(12, 1, 1)] else [(219, 2, 2)]))) else (if Nat.ble u 16 then (if Nat.ble u 15 then [(221, 2, 2)] else [(223, 2, 2)]) else (if Nat.ble u 17 then [(15, 1, 1)] else (if Nat.ble u 18 then [(197, 2, 2)] else [(199, 2, 2)]))))) else (if Nat.ble u 29 then (if Nat.ble u 24 then (if Nat.ble u 21 then (if Nat.ble u 20 then [(109, 1, 1)] else [(195, 2, 2)]) else (if Nat.ble u 22 then [(205, 2, 2)] else (if Nat.ble u 23 then [(207, 2, 2)] else [(206, 2, 2)]))) else (if Nat.ble u 26 then (if Nat.ble u 25 then [(108, 1, 1)] else [(203, 2, 2)]) else (if Nat.ble u 27 then [(149, 9, 178)] else (if Nat.ble u 28 then [(151, 9, 178)] else [(148, 9, 178)])))) else (if Nat.ble u 34 then (if Nat.ble u 31 then (if Nat.ble u 30 then [(150, 9, 178)] else [(147, 9, 178)]) else (if Nat.ble u 32 then [(165, 3, 2)] else (if Nat.ble u 33 then [(164, 3, 2), (214, 3, 5)] else [(166, 3, 2)]))) else (if Nat.ble u 36 then (if Nat.ble u 35 then [(213, 3, 5)] else [(35, 1, 1)]) else (if Nat.ble u 37 then [(32, 1, 1)] else (if Nat.ble u 38 then [(33, 1, 1)] else [(34, 1, 1)])))))) else (if Nat.ble u 59 then (if Nat.ble u 49 then (if Nat.ble u 44 then (if Nat.ble u 41 then (if Nat.ble u 40 then [(20, 1, 1)] else [(21, 1, 1)]) else (if Nat.ble u 42 then [(18, 1, 1)] else (if Nat.ble u 43 then [(19, 1, 1)] else [(201, 3, 5)]))) else (if Nat.ble u 46 then (if Nat.ble u 45 then [(200, 3, 5)] else [(299, 4, 13)]) else (if Nat.ble u 47 then [(27, 1, 1)] else (if Nat.ble u 48 then [(28, 1, 1)] else [(31, 1, 1)])))) else (if Nat.ble u 54 then (if Nat.ble u 51 then (if Nat.ble u 50 then [(29, 1, 1)] else [(30, 1, 1)]) else (if Nat.ble u 52 then [(110, 1, 1)] else (if Nat.ble u 53 then [(245, 2, 2)] else [(243, 2, 2)]))) else (if Nat.ble u 56 then (if Nat.ble u 55 then [(247, 2, 2)] else [(92, 5, 18)]) else (if Nat.ble u 57 then [(91, 5, 18)] else (if Nat.ble u 58 then [(45, 1, 1)] else [(44, 1, 1)]))))) else (if Nat.ble u 69 then (if Nat.ble u 64 then (if Nat.ble u 61 then (if Nat.ble u 60 then [(230, 2, 2)] else [(38, 1, 1), (226, 2, 2)]) else (if Nat.ble u 62 then [(37, 1, 1)] else (if Nat.ble u 63 then [(229, 2, 2)] else [(39, 1, 1)]))) else (if Nat.ble u 66 then (if Nat.ble u 65 then [(227, 2, 2)] else [(46, 1, 1)]) else (if Nat.ble u 67 then [(50, 1, 1)] else (if Nat.ble u 68 then [(47, 1, 1)] else [(225, 2, 2)])))) else (if Nat.ble u 74 then (if Nat.ble u 71 then (if Nat.ble u 70 then [(138, 3, 2)] else [(139, 3, 2), (322, 8, 119)]) else (if Nat.ble u 72 then [(137, 3, 2)] else (if Nat.ble u 73 then [(140, 3, 2)] else [(62, 5, 18), (156, 4, 5)]))) else (if Nat.ble u 77 then (if Nat.ble u 75 then [(65, 5, 18)] else (if Nat.ble u 76 then [(157, 4, 5)] else [(60, 5, 18)])) else (if Nat.ble u 78 then [(64, 5, 18)] else (if Nat.ble u 79 then [(115, 3, 2)] else [(113, 3, 2), (251, 3, 5)]))))))) else (if Nat.ble u 121 then (if Nat.ble u 100 then (if Nat.ble u 90 then (if Nat.ble u 85 then (if Nat.ble u 82 then (if Nat.ble u 81 then [(114, 3, 2)] else [(250, 3, 5)]) else (if Nat.ble u 83 then [(112, 3, 2)] else (if Nat.ble u 84 then [(111, 3, 2)] else [(119, 3, 2)]))) else (if Nat.ble u 87 then (if Nat.ble u 86 then [(116, 3, 2), (153, 4, 5)] else [(118, 3, 2), (154, 4, 5)]) else (if Nat.ble u 88 then [(121, 3, 2)] else (if Nat.ble u 89 then [(152, 4, 5)] else [(117, 3, 2)])))) else (if Nat.ble u 95 then (if Nat.ble u 92 then (if Nat.ble u 91 then [(160, 4, 5)] else [(159, 4, 5)]) else (if Nat.ble u 93 then [(70, 1, 1)] else (if Nat.ble u 94 then [(231, 2, 2)] else [(73, 1, 1)]))) else (if Nat.ble u 97 then (if Nat.ble u 96 then [(72, 1, 1)] else [(59, 1, 1), (232, 2, 2)]) else (if Nat.ble u 98 then [(233, 2, 2)] else (if Nat.ble u 99 then [(177, 3, 2)] else [(175, 3, 2)]))))) else (if Nat.ble u 110 then (if Nat.ble u 105 then (if Nat.ble u 102 then (if Nat.ble u 101 then [(174, 3, 2)] else [(176, 3, 2)]) else (if Nat.ble u 103 then [(78, 4, 2)] else (if Nat.ble u 104 then [(66, 1, 1), (75, 4, 2)] else [(77, 4, 2)]))) else (if Nat.ble u 107 then (if Nat.ble u 106 then [(74, 4, 2)] else [(218, 2, 2)]) else (if Nat.ble u 108 then [(212, 2, 2)] else (if Nat.ble u 109 then [(170, 3, 2)] else [(84, 1, 1)])))) else (if Nat.ble u 115 then (if Nat.ble u 112 then (if Nat.ble u 111 then [(242, 2, 1)] else [(103, 1, 0)]) else (if Nat.ble u 113 then [(104, 1, 0), (284, 1, 1)] else (if Nat.ble u 114 then [(105, 1, 0), (283, 1, 1)] else [(106, 1, 0)]))) else (if Nat.ble u 118 then (if Nat.ble u 116 then [(95, 1, 0)] else (if Nat.ble u 117 then [(93, 1, 0), (241, 2, 1)] else [(96, 1, 0), (237, 2, 1)])) else (if Nat.ble u 119 then [(238, 2, 1)] else (if Nat.ble u 120 then [(94, 1, 0)] else [(239, 2, 1)])))))) else (if Nat.ble u 141 then (if Nat.ble u 131 then (if Nat.ble u 126 then (if Nat.ble u 123 then (if Nat.ble u 122 then [(240, 2, 1)] else [(97, 1, 0)]) else (if Nat.ble u 124 then [(98, 1, 0)] else (if Nat.ble u 125 then [(217, 8, 138)] else [(287, 1, 1)]))) else (if Nat.ble u 128 then (if Nat.ble u 127 then [(285, 1, 1)] else [(216, 8, 138)]) else (if Nat.ble u 129 then [(288, 1, 1)] else (if Nat.ble u 130 then [(222, 2, 1)] else [(107, 1, 0)])))) else (if Nat.ble u 136 then (if Nat.ble u 133 then (if Nat.ble u 132 then [(199, 2, 1)] else [(198, 2, 1)]) else (if Nat.ble u 134 then [(109, 1, 0)] else (if Nat.ble u 135 then [(195, 2, 1)] else [(196, 2, 1)]))) else (if Nat.ble u 138 then (if Nat.ble u 137 then [(202, 2, 1)] else [(206, 2, 1)]) else (if Nat.ble u 139 then [(204, 2, 1)] else (if Nat.ble u 140 then [(108, 1, 0)] else [(210, 2, 1)]))))) else (if Nat.ble u 151 then (if Nat.ble u 146 then (if Nat.ble u 143 then (if Nat.ble u 142 then [(208, 2, 1)] else [(209, 2, 1)]) else (if Nat.ble u 144 then [(110, 1, 0)] else (if Nat.ble u 145 then [(289, 1, 1)] else [(290, 1, 1)]))) else (if Nat.ble u 148 then (if Nat.ble u 147 then [(85, 2, 2), (145, 3, 1)] else [(89, 2, 2), (146, 3, 1)]) else (if Nat.ble u 149 then [(87, 2, 2)] else (if Nat.ble u 150 then [(90, 2, 2)] else [(88, 2, 2), (144, 3, 1)])))) else (if Nat.ble u 156 then (if Nat.ble u 153 then (if Nat.ble u 152 then [(142, 3, 1), (172, 6, 22)] else [(173, 6, 22)]) else (if Nat.ble u 154 then [(141, 3, 1)] else (if Nat.ble u 155 then [(143, 3, 1)] else [(230, 2, 1)]))) else (if Nat.ble u 159 then (if Nat.ble u 157 then [(36, 1, 0), (228, 2, 1)] else (if Nat.ble u 158 then [(229, 2, 1)] else [(40, 1, 0)])) else (if Nat.ble u 160 then [(41, 1, 0)] else (if Nat.ble u 161 then [(49, 1, 0), (224, 2, 1)] else [(51, 1, 0)])))))))) else (if Nat.ble u 243 then (if Nat.ble u 202 then (if Nat.ble u 182 then (if Nat.ble u 172 then (if Nat.ble u 167 then (if Nat.ble u 164 then (if Nat.ble u 163 then [(48, 1, 0)] else [(56, 3, 6)]) else (if Nat.ble u 165 then [(57, 3, 6)] else (if Nat.ble u 166 then [(325, 3, 5)] else [(69, 1, 0)]))) else (if Nat.ble u 169 then (if Nat.ble u 168 then [(67, 1, 0)] else [(68, 1, 0)]) else (if Nat.ble u 170 then [(58, 1, 0)] else (if Nat.ble u 171 then [(63, 1, 0)] else [(61, 1, 0)])))) else (if Nat.ble u 177 then (if Nat.ble u 174 then (if Nat.ble u 173 then [(65, 1, 0)] else [(127, 4, 4)]) else (if Nat.ble u 175 then [(128, 4, 4)] else (if Nat.ble u 176 then [(126, 4, 4)] else [(125, 4, 4)]))) else (if Nat.ble u 179 then (if Nat.ble u 178 then [(111, 1, 1)] else [(100, 2, 1)]) else (if Nat.ble u 180 then [(99, 2, 1), (153, 6, 60)] else (if Nat.ble u 181 then [(101, 2, 1)] else [(102, 2, 1), (155, 6, 60)]))))) else (if Nat.ble u 192 then (if Nat.ble u 187 then (if Nat.ble u 184 then (if Nat.ble u 183 then [(129, 1, 1)] else [(158, 6, 60)]) else (if Nat.ble u 185 then [(167, 1, 1)] else (if Nat.ble u 186 then [(319, 3, 4)] else [(169, 1, 1)]))) else (if Nat.ble u 189 then (if Nat.ble u 188 then [(282, 1, 0)] else [(14, 2, 1)]) else (if Nat.ble u 190 then [(220, 2, 0)] else (if Nat.ble u 191 then [(16, 2, 1)] else [(219, 2, 0)])))) else (if Nat.ble u 197 then (if Nat.ble u 194 then (if Nat.ble u 193 then [(291, 1, 0)] else [(292, 1, 0)]) else (if Nat.ble u 195 then [(52, 4, 12)] else (if Nat.ble u 196 then [(54, 4, 12), (294, 1, 1)] else [(53, 4, 12)]))) else (if Nat.ble u 199 then (if Nat.ble u 198 then [(295, 1, 1)] else [(55, 4, 12), (296, 1, 1)]) else (if Nat.ble u 200 then [(76, 9, 300)] else (if Nat.ble u 201 then [(260, 2, 3)] else [(310, 1, 1)])))))) else (if Nat.ble u 222 then (if Nat.ble u 212 then (if Nat.ble u 207 then (if Nat.ble u 204 then (if Nat.ble u 203 then [(305, 1, 1)] else [(306, 1, 1)]) else (if Nat.ble u 205 then [(307, 1, 1)] else (if Nat.ble u 206 then [(311, 1, 1)] else [(309, 1, 1)]))) else (if Nat.ble u 209 then (if Nat.ble u 208 then [(303, 1, 1)] else [(301, 1, 1)]) else (if Nat.ble u 210 then [(302, 1, 1)] else (if Nat.ble u 211 then [(43, 3, 4)] else [(42, 3, 4)])))) else (if Nat.ble u 217 then (if Nat.ble u 214 then (if Nat.ble u 213 then [(168, 1, 0)] else [(320, 3, 3)]) else (if Nat.ble u 215 then [(321, 3, 3)] else (if Nat.ble u 216 then [(70, 2, 0)] else [(71, 2, 0)]))) else (if Nat.ble u 219 then (if Nat.ble u 218 then [(323, 3, 3)] else [(259, 4, 11)]) else (if Nat.ble u 220 then [(258, 4, 11)] else (if Nat.ble u 221 then [(257, 4, 11)] else [(313, 1, 1)]))))) else (if Nat.ble u 232 then (if Nat.ble u 227 then (if Nat.ble u 224 then (if Nat.ble u 223 then [(312, 1, 1)] else [(298, 4, 10)]) else (if Nat.ble u 225 then [(297, 4, 10)] else (if Nat.ble u 226 then [(133, 1, 0)] else [(134, 1, 0)]))) else (if Nat.ble u 229 then (if Nat.ble u 228 then [(135, 1, 0)] else [(136, 1, 0)]) else (if Nat.ble u 230 then [(132, 1, 0)] else (if Nat.ble u 231 then [(176, 4, 15)] else [(86, 2, 0), (193, 3, 7)])))) else (if Nat.ble u 237 then (if Nat.ble u 234 then (if Nat.ble u 233 then [(194, 3, 7)] else [(161, 4, 2)]) else (if Nat.ble u 235 then [(163, 4, 2)] else (if Nat.ble u 236 then [(162, 4, 2)] else [(324, 1, 1)]))) else (if Nat.ble u 240 then (if Nat.ble u 238 then [(248, 3, 2)] else (if Nat.ble u 239 then [(249, 3, 2)] else [(250, 3, 2)])) else (if Nat.ble u 241 then [(252, 3, 2)] else (if Nat.ble u 242 then [(253, 3, 2)] else [(79, 3, 4)]))))))) else (if Nat.ble u 284 then (if Nat.ble u 263 then (if Nat.ble u 253 then (if Nat.ble u 248 then (if Nat.ble u 245 then (if Nat.ble u 244 then [(80, 3, 4)] else [(82, 3, 4)]) else (if Nat.ble u 246 then [(81, 3, 4)] else (if Nat.ble u 247 then [(83, 3, 4)] else [(26, 3, 4)]))) else (if Nat.ble u 250 then (if Nat.ble u 249 then [(22, 3, 4)] else [(25, 3, 4)]) else (if Nat.ble u 251 then [(23, 3, 4)] else (if Nat.ble u 252 then [(24, 3, 4)] else [(131, 4, 2)])))) else (if Nat.ble u 258 then (if Nat.ble u 255 then (if Nat.ble u 254 then [(190, 3, 6)] else [(192, 3, 6)]) else (if Nat.ble u 256 then [(178, 1, 1), (191, 3, 6)] else (if Nat.ble u 257 then [(123, 2, 3)] else [(124, 2, 3)]))) else (if Nat.ble u 260 then (if Nat.ble u 259 then [(271, 2, 2)] else [(272, 2, 2)]) else (if Nat.ble u 261 then [(182, 1, 1)] else (if Nat.ble u 262 then [(274, 2, 2)] else [(276, 2, 2)]))))) else (if Nat.ble u 273 then (if Nat.ble u 268 then (if Nat.ble u 265 then (if Nat.ble u 264 then [(179, 1, 1), (275, 2, 2)] else [(273, 2, 2)]) else (if Nat.ble u 266 then [(180, 1, 1)] else (if Nat.ble u 267 then [(277, 2, 2)] else [(181, 1, 1)]))) else (if Nat.ble u 270 then (if Nat.ble u 269 then [(184, 1, 1)] else [(183, 1, 1)]) else (if Nat.ble u 271 then [(215, 5, 6)] else (if Nat.ble u 272 then [(13, 3, 3)] else [(278, 2, 2)])))) else (if Nat.ble u 278 then (if Nat.ble u 275 then (if Nat.ble u 274 then [(279, 2, 2)] else [(280, 2, 2)]) else (if Nat.ble u 276 then [(189, 1, 1)] else (if Nat.ble u 277 then [(281, 2, 2)] else [(293, 2, 1)]))) else (if Nat.ble u 281 then (if Nat.ble u 279 then [(313, 1, 0)] else (if Nat.ble u 280 then [(314, 1, 0)] else [(315, 1, 0)])) else (if Nat.ble u 282 then [(316, 2, 2)] else (if Nat.ble u 283 then [(318, 2, 2)] else [(317, 2, 2)])))))) else (if Nat.ble u 304 then (if Nat.ble u 294 then (if Nat.ble u 289 then (if Nat.ble u 286 then (if Nat.ble u 285 then [(234, 1, 0)] else [(235, 1, 0)]) else (if Nat.ble u 287 then [(236, 1, 0)] else (if Nat.ble u 288 then [(323, 2, 2)] else [(246, 1, 0)]))) else (if Nat.ble u 291 then (if Nat.ble u 290 then [(243, 1, 0)] else [(244, 1, 0)]) else (if Nat.ble u 292 then [(245, 1, 0)] else (if Nat.ble u 293 then [(211, 1, 0)] else [(254, 1, 1)])))) else (if Nat.ble u 299 then (if Nat.ble u 296 then (if Nat.ble u 295 then [(255, 1, 1)] else [(256, 1, 1)]) else (if Nat.ble u 297 then [(269, 1, 1)] else (if Nat.ble u 298 then [(270, 1, 1)] else [(130, 5, 29)]))) else (if Nat.ble u 301 then (if Nat.ble u 300 then [(116, 3, 7)] else [(118, 3, 7)]) else (if Nat.ble u 302 then [(120, 3, 7)] else (if Nat.ble u 303 then [(122, 3, 7)] else [(266, 1, 1)]))))) else (if Nat.ble u 314 then (if Nat.ble u 309 then (if Nat.ble u 306 then (if Nat.ble u 305 then [(261, 1, 1)] else [(262, 1, 1)]) else (if Nat.ble u 307 then [(263, 1, 1)] else (if Nat.ble u 308 then [(267, 1, 1)] else [(268, 1, 1)]))) else (if Nat.ble u 311 then (if Nat.ble u 310 then [(264, 1, 1)] else [(265, 1, 1)]) else (if Nat.ble u 312 then [(300, 2, 1)] else (if Nat.ble u 313 then [(307, 2, 1)] else [(304, 2, 1)])))) else (if Nat.ble u 319 then (if Nat.ble u 316 then (if Nat.ble u 315 then [(308, 2, 1)] else [(185, 2, 3)]) else (if Nat.ble u 317 then [(187, 2, 3)] else (if Nat.ble u 318 then [(186, 2, 3)] else [(171, 3, 7)]))) else (if Nat.ble u 322 then (if Nat.ble u 320 then [(172, 3, 7)] else (if Nat.ble u 321 then [(173, 3, 7)] else [(170, 3, 7)])) else (if Nat.ble u 323 then [(286, 3, 3)] else (if Nat.ble u 324 then [(188, 2, 3)] else [(325, 2, 1)])))))))))
private def GD_p4 : HubGraph := ⟨326, pd_s3_out, pd_s3_in⟩
private theorem pd_s3_prev_inout : checkInOutConsistent GD_c3 = true := rfl
private theorem pd_s3_peel_ok : checkAllHubsPeel GD_c3 23 22 19 12 pd_s3_row = true := rfl
private theorem pd_s3_lift_ok : checkLiftDirect GD_c3 GD_p4 23 22 19 pd_s3_row pd_s3_map = true := rfl

private def pd_ct3_isHub (u : Nat) : Bool := (if Nat.ble u 162 then (if Nat.ble u 80 then (if Nat.ble u 39 then (if Nat.ble u 19 then (if Nat.ble u 9 then (if Nat.ble u 4 then (if Nat.ble u 1 then (if Nat.ble u 0 then true else true) else (if Nat.ble u 2 then false else (if Nat.ble u 3 then false else false))) else (if Nat.ble u 6 then (if Nat.ble u 5 then false else false) else (if Nat.ble u 7 then false else (if Nat.ble u 8 then false else false)))) else (if Nat.ble u 14 then (if Nat.ble u 11 then (if Nat.ble u 10 then false else false) else (if Nat.ble u 12 then false else (if Nat.ble u 13 then false else false))) else (if Nat.ble u 16 then (if Nat.ble u 15 then false else false) else (if Nat.ble u 17 then false else (if Nat.ble u 18 then false else false))))) else (if Nat.ble u 29 then (if Nat.ble u 24 then (if Nat.ble u 21 then (if Nat.ble u 20 then false else false) else (if Nat.ble u 22 then false else (if Nat.ble u 23 then false else false))) else (if Nat.ble u 26 then (if Nat.ble u 25 then false else false) else (if Nat.ble u 27 then false else (if Nat.ble u 28 then false else false)))) else (if Nat.ble u 34 then (if Nat.ble u 31 then (if Nat.ble u 30 then false else false) else (if Nat.ble u 32 then false else (if Nat.ble u 33 then true else false))) else (if Nat.ble u 36 then (if Nat.ble u 35 then false else false) else (if Nat.ble u 37 then false else (if Nat.ble u 38 then false else false)))))) else (if Nat.ble u 59 then (if Nat.ble u 49 then (if Nat.ble u 44 then (if Nat.ble u 41 then (if Nat.ble u 40 then false else false) else (if Nat.ble u 42 then false else (if Nat.ble u 43 then false else false))) else (if Nat.ble u 46 then (if Nat.ble u 45 then false else false) else (if Nat.ble u 47 then false else (if Nat.ble u 48 then false else false)))) else (if Nat.ble u 54 then (if Nat.ble u 51 then (if Nat.ble u 50 then false else false) else (if Nat.ble u 52 then false else (if Nat.ble u 53 then false else false))) else (if Nat.ble u 56 then (if Nat.ble u 55 then false else false) else (if Nat.ble u 57 then false else (if Nat.ble u 58 then false else false))))) else (if Nat.ble u 69 then (if Nat.ble u 64 then (if Nat.ble u 61 then (if Nat.ble u 60 then false else true) else (if Nat.ble u 62 then false else (if Nat.ble u 63 then false else false))) else (if Nat.ble u 66 then (if Nat.ble u 65 then true else false) else (if Nat.ble u 67 then false else (if Nat.ble u 68 then false else false)))) else (if Nat.ble u 74 then (if Nat.ble u 71 then (if Nat.ble u 70 then true else true) else (if Nat.ble u 72 then false else (if Nat.ble u 73 then false else true))) else (if Nat.ble u 77 then (if Nat.ble u 75 then false else (if Nat.ble u 76 then false else false)) else (if Nat.ble u 78 then false else (if Nat.ble u 79 then false else true))))))) else (if Nat.ble u 121 then (if Nat.ble u 100 then (if Nat.ble u 90 then (if Nat.ble u 85 then (if Nat.ble u 82 then (if Nat.ble u 81 then false else false) else (if Nat.ble u 83 then false else (if Nat.ble u 84 then false else false))) else (if Nat.ble u 87 then (if Nat.ble u 86 then true else true) else (if Nat.ble u 88 then false else (if Nat.ble u 89 then false else false)))) else (if Nat.ble u 95 then (if Nat.ble u 92 then (if Nat.ble u 91 then false else false) else (if Nat.ble u 93 then false else (if Nat.ble u 94 then false else false))) else (if Nat.ble u 97 then (if Nat.ble u 96 then false else true) else (if Nat.ble u 98 then false else (if Nat.ble u 99 then false else false))))) else (if Nat.ble u 110 then (if Nat.ble u 105 then (if Nat.ble u 102 then (if Nat.ble u 101 then false else false) else (if Nat.ble u 103 then false else (if Nat.ble u 104 then true else false))) else (if Nat.ble u 107 then (if Nat.ble u 106 then false else false) else (if Nat.ble u 108 then true else (if Nat.ble u 109 then true else true)))) else (if Nat.ble u 115 then (if Nat.ble u 112 then (if Nat.ble u 111 then true else false) else (if Nat.ble u 113 then true else (if Nat.ble u 114 then true else false))) else (if Nat.ble u 118 then (if Nat.ble u 116 then true else (if Nat.ble u 117 then true else true)) else (if Nat.ble u 119 then false else (if Nat.ble u 120 then false else false)))))) else (if Nat.ble u 141 then (if Nat.ble u 131 then (if Nat.ble u 126 then (if Nat.ble u 123 then (if Nat.ble u 122 then false else false) else (if Nat.ble u 124 then false else (if Nat.ble u 125 then false else false))) else (if Nat.ble u 128 then (if Nat.ble u 127 then false else false) else (if Nat.ble u 129 then false else (if Nat.ble u 130 then false else false)))) else (if Nat.ble u 136 then (if Nat.ble u 133 then (if Nat.ble u 132 then false else false) else (if Nat.ble u 134 then false else (if Nat.ble u 135 then false else false))) else (if Nat.ble u 138 then (if Nat.ble u 137 then false else false) else (if Nat.ble u 139 then false else (if Nat.ble u 140 then false else false))))) else (if Nat.ble u 151 then (if Nat.ble u 146 then (if Nat.ble u 143 then (if Nat.ble u 142 then false else false) else (if Nat.ble u 144 then false else (if Nat.ble u 145 then false else false))) else (if Nat.ble u 148 then (if Nat.ble u 147 then true else true) else (if Nat.ble u 149 then false else (if Nat.ble u 150 then false else true)))) else (if Nat.ble u 156 then (if Nat.ble u 153 then (if Nat.ble u 152 then true else true) else (if Nat.ble u 154 then false else (if Nat.ble u 155 then false else false))) else (if Nat.ble u 159 then (if Nat.ble u 157 then true else (if Nat.ble u 158 then false else false)) else (if Nat.ble u 160 then false else (if Nat.ble u 161 then true else false)))))))) else (if Nat.ble u 243 then (if Nat.ble u 202 then (if Nat.ble u 182 then (if Nat.ble u 172 then (if Nat.ble u 167 then (if Nat.ble u 164 then (if Nat.ble u 163 then false else false) else (if Nat.ble u 165 then false else (if Nat.ble u 166 then false else false))) else (if Nat.ble u 169 then (if Nat.ble u 168 then false else false) else (if Nat.ble u 170 then true else (if Nat.ble u 171 then false else true)))) else (if Nat.ble u 177 then (if Nat.ble u 174 then (if Nat.ble u 173 then true else false) else (if Nat.ble u 175 then false else (if Nat.ble u 176 then true else false))) else (if Nat.ble u 179 then (if Nat.ble u 178 then false else false) else (if Nat.ble u 180 then true else (if Nat.ble u 181 then false else true))))) else (if Nat.ble u 192 then (if Nat.ble u 187 then (if Nat.ble u 184 then (if Nat.ble u 183 then false else false) else (if Nat.ble u 185 then false else (if Nat.ble u 186 then false else false))) else (if Nat.ble u 189 then (if Nat.ble u 188 then false else false) else (if Nat.ble u 190 then false else (if Nat.ble u 191 then false else false)))) else (if Nat.ble u 197 then (if Nat.ble u 194 then (if Nat.ble u 193 then false else false) else (if Nat.ble u 195 then true else (if Nat.ble u 196 then true else false))) else (if Nat.ble u 199 then (if Nat.ble u 198 then false else true) else (if Nat.ble u 200 then false else (if Nat.ble u 201 then false else false)))))) else (if Nat.ble u 222 then (if Nat.ble u 212 then (if Nat.ble u 207 then (if Nat.ble u 204 then (if Nat.ble u 203 then false else false) else (if Nat.ble u 205 then false else (if Nat.ble u 206 then true else false))) else (if Nat.ble u 209 then (if Nat.ble u 208 then false else false) else (if Nat.ble u 210 then false else (if Nat.ble u 211 then false else false)))) else (if Nat.ble u 217 then (if Nat.ble u 214 then (if Nat.ble u 213 then false else false) else (if Nat.ble u 215 then false else (if Nat.ble u 216 then false else false))) else (if Nat.ble u 219 then (if Nat.ble u 218 then false else true) else (if Nat.ble u 220 then false else (if Nat.ble u 221 then false else false))))) else (if Nat.ble u 232 then (if Nat.ble u 227 then (if Nat.ble u 224 then (if Nat.ble u 223 then false else false) else (if Nat.ble u 225 then false else (if Nat.ble u 226 then false else false))) else (if Nat.ble u 229 then (if Nat.ble u 228 then false else true) else (if Nat.ble u 230 then true else (if Nat.ble u 231 then false else true)))) else (if Nat.ble u 237 then (if Nat.ble u 234 then (if Nat.ble u 233 then false else false) else (if Nat.ble u 235 then false else (if Nat.ble u 236 then false else false))) else (if Nat.ble u 240 then (if Nat.ble u 238 then false else (if Nat.ble u 239 then false else false)) else (if Nat.ble u 241 then false else (if Nat.ble u 242 then false else true))))))) else (if Nat.ble u 284 then (if Nat.ble u 263 then (if Nat.ble u 253 then (if Nat.ble u 248 then (if Nat.ble u 245 then (if Nat.ble u 244 then false else true) else (if Nat.ble u 246 then false else (if Nat.ble u 247 then false else false))) else (if Nat.ble u 250 then (if Nat.ble u 249 then false else true) else (if Nat.ble u 251 then false else (if Nat.ble u 252 then false else false)))) else (if Nat.ble u 258 then (if Nat.ble u 255 then (if Nat.ble u 254 then false else false) else (if Nat.ble u 256 then true else (if Nat.ble u 257 then false else false))) else (if Nat.ble u 260 then (if Nat.ble u 259 then false else false) else (if Nat.ble u 261 then false else (if Nat.ble u 262 then false else false))))) else (if Nat.ble u 273 then (if Nat.ble u 268 then (if Nat.ble u 265 then (if Nat.ble u 264 then true else false) else (if Nat.ble u 266 then false else (if Nat.ble u 267 then true else false))) else (if Nat.ble u 270 then (if Nat.ble u 269 then false else false) else (if Nat.ble u 271 then false else (if Nat.ble u 272 then false else false)))) else (if Nat.ble u 278 then (if Nat.ble u 275 then (if Nat.ble u 274 then false else false) else (if Nat.ble u 276 then false else (if Nat.ble u 277 then false else false))) else (if Nat.ble u 281 then (if Nat.ble u 279 then false else (if Nat.ble u 280 then false else false)) else (if Nat.ble u 282 then false else (if Nat.ble u 283 then false else false)))))) else (if Nat.ble u 304 then (if Nat.ble u 294 then (if Nat.ble u 289 then (if Nat.ble u 286 then (if Nat.ble u 285 then false else false) else (if Nat.ble u 287 then false else (if Nat.ble u 288 then false else false))) else (if Nat.ble u 291 then (if Nat.ble u 290 then false else false) else (if Nat.ble u 292 then false else (if Nat.ble u 293 then false else false)))) else (if Nat.ble u 299 then (if Nat.ble u 296 then (if Nat.ble u 295 then false else false) else (if Nat.ble u 297 then false else (if Nat.ble u 298 then false else false))) else (if Nat.ble u 301 then (if Nat.ble u 300 then false else false) else (if Nat.ble u 302 then false else (if Nat.ble u 303 then false else false))))) else (if Nat.ble u 314 then (if Nat.ble u 309 then (if Nat.ble u 306 then (if Nat.ble u 305 then false else false) else (if Nat.ble u 307 then true else (if Nat.ble u 308 then false else false))) else (if Nat.ble u 311 then (if Nat.ble u 310 then false else false) else (if Nat.ble u 312 then false else (if Nat.ble u 313 then true else false)))) else (if Nat.ble u 319 then (if Nat.ble u 316 then (if Nat.ble u 315 then false else false) else (if Nat.ble u 317 then false else (if Nat.ble u 318 then false else false))) else (if Nat.ble u 322 then (if Nat.ble u 320 then false else (if Nat.ble u 321 then false else false)) else (if Nat.ble u 323 then true else (if Nat.ble u 324 then false else true)))))))))
private def pd_ct3_hubId (u : Nat) : Nat := (if Nat.ble u 162 then (if Nat.ble u 80 then (if Nat.ble u 39 then (if Nat.ble u 19 then (if Nat.ble u 9 then (if Nat.ble u 4 then (if Nat.ble u 1 then (if Nat.ble u 0 then 0 else 1) else (if Nat.ble u 2 then 0 else (if Nat.ble u 3 then 0 else 0))) else (if Nat.ble u 6 then (if Nat.ble u 5 then 0 else 0) else (if Nat.ble u 7 then 0 else (if Nat.ble u 8 then 0 else 0)))) else (if Nat.ble u 14 then (if Nat.ble u 11 then (if Nat.ble u 10 then 0 else 0) else (if Nat.ble u 12 then 0 else (if Nat.ble u 13 then 0 else 0))) else (if Nat.ble u 16 then (if Nat.ble u 15 then 0 else 0) else (if Nat.ble u 17 then 0 else (if Nat.ble u 18 then 0 else 0))))) else (if Nat.ble u 29 then (if Nat.ble u 24 then (if Nat.ble u 21 then (if Nat.ble u 20 then 0 else 0) else (if Nat.ble u 22 then 0 else (if Nat.ble u 23 then 0 else 0))) else (if Nat.ble u 26 then (if Nat.ble u 25 then 0 else 0) else (if Nat.ble u 27 then 0 else (if Nat.ble u 28 then 0 else 0)))) else (if Nat.ble u 34 then (if Nat.ble u 31 then (if Nat.ble u 30 then 0 else 0) else (if Nat.ble u 32 then 0 else (if Nat.ble u 33 then 2 else 0))) else (if Nat.ble u 36 then (if Nat.ble u 35 then 0 else 0) else (if Nat.ble u 37 then 0 else (if Nat.ble u 38 then 0 else 0)))))) else (if Nat.ble u 59 then (if Nat.ble u 49 then (if Nat.ble u 44 then (if Nat.ble u 41 then (if Nat.ble u 40 then 0 else 0) else (if Nat.ble u 42 then 0 else (if Nat.ble u 43 then 0 else 0))) else (if Nat.ble u 46 then (if Nat.ble u 45 then 0 else 0) else (if Nat.ble u 47 then 0 else (if Nat.ble u 48 then 0 else 0)))) else (if Nat.ble u 54 then (if Nat.ble u 51 then (if Nat.ble u 50 then 0 else 0) else (if Nat.ble u 52 then 0 else (if Nat.ble u 53 then 0 else 0))) else (if Nat.ble u 56 then (if Nat.ble u 55 then 0 else 0) else (if Nat.ble u 57 then 0 else (if Nat.ble u 58 then 0 else 0))))) else (if Nat.ble u 69 then (if Nat.ble u 64 then (if Nat.ble u 61 then (if Nat.ble u 60 then 0 else 3) else (if Nat.ble u 62 then 0 else (if Nat.ble u 63 then 0 else 0))) else (if Nat.ble u 66 then (if Nat.ble u 65 then 4 else 0) else (if Nat.ble u 67 then 0 else (if Nat.ble u 68 then 0 else 0)))) else (if Nat.ble u 74 then (if Nat.ble u 71 then (if Nat.ble u 70 then 5 else 6) else (if Nat.ble u 72 then 0 else (if Nat.ble u 73 then 0 else 7))) else (if Nat.ble u 77 then (if Nat.ble u 75 then 0 else (if Nat.ble u 76 then 0 else 0)) else (if Nat.ble u 78 then 0 else (if Nat.ble u 79 then 0 else 8))))))) else (if Nat.ble u 121 then (if Nat.ble u 100 then (if Nat.ble u 90 then (if Nat.ble u 85 then (if Nat.ble u 82 then (if Nat.ble u 81 then 0 else 0) else (if Nat.ble u 83 then 0 else (if Nat.ble u 84 then 0 else 0))) else (if Nat.ble u 87 then (if Nat.ble u 86 then 9 else 10) else (if Nat.ble u 88 then 0 else (if Nat.ble u 89 then 0 else 0)))) else (if Nat.ble u 95 then (if Nat.ble u 92 then (if Nat.ble u 91 then 0 else 0) else (if Nat.ble u 93 then 0 else (if Nat.ble u 94 then 0 else 0))) else (if Nat.ble u 97 then (if Nat.ble u 96 then 0 else 11) else (if Nat.ble u 98 then 0 else (if Nat.ble u 99 then 0 else 0))))) else (if Nat.ble u 110 then (if Nat.ble u 105 then (if Nat.ble u 102 then (if Nat.ble u 101 then 0 else 0) else (if Nat.ble u 103 then 0 else (if Nat.ble u 104 then 12 else 0))) else (if Nat.ble u 107 then (if Nat.ble u 106 then 0 else 0) else (if Nat.ble u 108 then 13 else (if Nat.ble u 109 then 14 else 15)))) else (if Nat.ble u 115 then (if Nat.ble u 112 then (if Nat.ble u 111 then 16 else 0) else (if Nat.ble u 113 then 17 else (if Nat.ble u 114 then 18 else 0))) else (if Nat.ble u 118 then (if Nat.ble u 116 then 19 else (if Nat.ble u 117 then 20 else 21)) else (if Nat.ble u 119 then 0 else (if Nat.ble u 120 then 0 else 0)))))) else (if Nat.ble u 141 then (if Nat.ble u 131 then (if Nat.ble u 126 then (if Nat.ble u 123 then (if Nat.ble u 122 then 0 else 0) else (if Nat.ble u 124 then 0 else (if Nat.ble u 125 then 0 else 0))) else (if Nat.ble u 128 then (if Nat.ble u 127 then 0 else 0) else (if Nat.ble u 129 then 0 else (if Nat.ble u 130 then 0 else 0)))) else (if Nat.ble u 136 then (if Nat.ble u 133 then (if Nat.ble u 132 then 0 else 0) else (if Nat.ble u 134 then 0 else (if Nat.ble u 135 then 0 else 0))) else (if Nat.ble u 138 then (if Nat.ble u 137 then 0 else 0) else (if Nat.ble u 139 then 0 else (if Nat.ble u 140 then 0 else 0))))) else (if Nat.ble u 151 then (if Nat.ble u 146 then (if Nat.ble u 143 then (if Nat.ble u 142 then 0 else 0) else (if Nat.ble u 144 then 0 else (if Nat.ble u 145 then 0 else 0))) else (if Nat.ble u 148 then (if Nat.ble u 147 then 22 else 23) else (if Nat.ble u 149 then 0 else (if Nat.ble u 150 then 0 else 24)))) else (if Nat.ble u 156 then (if Nat.ble u 153 then (if Nat.ble u 152 then 25 else 26) else (if Nat.ble u 154 then 0 else (if Nat.ble u 155 then 0 else 0))) else (if Nat.ble u 159 then (if Nat.ble u 157 then 27 else (if Nat.ble u 158 then 0 else 0)) else (if Nat.ble u 160 then 0 else (if Nat.ble u 161 then 28 else 0)))))))) else (if Nat.ble u 243 then (if Nat.ble u 202 then (if Nat.ble u 182 then (if Nat.ble u 172 then (if Nat.ble u 167 then (if Nat.ble u 164 then (if Nat.ble u 163 then 0 else 0) else (if Nat.ble u 165 then 0 else (if Nat.ble u 166 then 0 else 0))) else (if Nat.ble u 169 then (if Nat.ble u 168 then 0 else 0) else (if Nat.ble u 170 then 29 else (if Nat.ble u 171 then 0 else 30)))) else (if Nat.ble u 177 then (if Nat.ble u 174 then (if Nat.ble u 173 then 31 else 0) else (if Nat.ble u 175 then 0 else (if Nat.ble u 176 then 32 else 0))) else (if Nat.ble u 179 then (if Nat.ble u 178 then 0 else 0) else (if Nat.ble u 180 then 33 else (if Nat.ble u 181 then 0 else 34))))) else (if Nat.ble u 192 then (if Nat.ble u 187 then (if Nat.ble u 184 then (if Nat.ble u 183 then 0 else 0) else (if Nat.ble u 185 then 0 else (if Nat.ble u 186 then 0 else 0))) else (if Nat.ble u 189 then (if Nat.ble u 188 then 0 else 0) else (if Nat.ble u 190 then 0 else (if Nat.ble u 191 then 0 else 0)))) else (if Nat.ble u 197 then (if Nat.ble u 194 then (if Nat.ble u 193 then 0 else 0) else (if Nat.ble u 195 then 35 else (if Nat.ble u 196 then 36 else 0))) else (if Nat.ble u 199 then (if Nat.ble u 198 then 0 else 37) else (if Nat.ble u 200 then 0 else (if Nat.ble u 201 then 0 else 0)))))) else (if Nat.ble u 222 then (if Nat.ble u 212 then (if Nat.ble u 207 then (if Nat.ble u 204 then (if Nat.ble u 203 then 0 else 0) else (if Nat.ble u 205 then 0 else (if Nat.ble u 206 then 38 else 0))) else (if Nat.ble u 209 then (if Nat.ble u 208 then 0 else 0) else (if Nat.ble u 210 then 0 else (if Nat.ble u 211 then 0 else 0)))) else (if Nat.ble u 217 then (if Nat.ble u 214 then (if Nat.ble u 213 then 0 else 0) else (if Nat.ble u 215 then 0 else (if Nat.ble u 216 then 0 else 0))) else (if Nat.ble u 219 then (if Nat.ble u 218 then 0 else 39) else (if Nat.ble u 220 then 0 else (if Nat.ble u 221 then 0 else 0))))) else (if Nat.ble u 232 then (if Nat.ble u 227 then (if Nat.ble u 224 then (if Nat.ble u 223 then 0 else 0) else (if Nat.ble u 225 then 0 else (if Nat.ble u 226 then 0 else 0))) else (if Nat.ble u 229 then (if Nat.ble u 228 then 0 else 40) else (if Nat.ble u 230 then 41 else (if Nat.ble u 231 then 0 else 42)))) else (if Nat.ble u 237 then (if Nat.ble u 234 then (if Nat.ble u 233 then 0 else 0) else (if Nat.ble u 235 then 0 else (if Nat.ble u 236 then 0 else 0))) else (if Nat.ble u 240 then (if Nat.ble u 238 then 0 else (if Nat.ble u 239 then 0 else 0)) else (if Nat.ble u 241 then 0 else (if Nat.ble u 242 then 0 else 43))))))) else (if Nat.ble u 284 then (if Nat.ble u 263 then (if Nat.ble u 253 then (if Nat.ble u 248 then (if Nat.ble u 245 then (if Nat.ble u 244 then 0 else 44) else (if Nat.ble u 246 then 0 else (if Nat.ble u 247 then 0 else 0))) else (if Nat.ble u 250 then (if Nat.ble u 249 then 0 else 45) else (if Nat.ble u 251 then 0 else (if Nat.ble u 252 then 0 else 0)))) else (if Nat.ble u 258 then (if Nat.ble u 255 then (if Nat.ble u 254 then 0 else 0) else (if Nat.ble u 256 then 46 else (if Nat.ble u 257 then 0 else 0))) else (if Nat.ble u 260 then (if Nat.ble u 259 then 0 else 0) else (if Nat.ble u 261 then 0 else (if Nat.ble u 262 then 0 else 0))))) else (if Nat.ble u 273 then (if Nat.ble u 268 then (if Nat.ble u 265 then (if Nat.ble u 264 then 47 else 0) else (if Nat.ble u 266 then 0 else (if Nat.ble u 267 then 48 else 0))) else (if Nat.ble u 270 then (if Nat.ble u 269 then 0 else 0) else (if Nat.ble u 271 then 0 else (if Nat.ble u 272 then 0 else 0)))) else (if Nat.ble u 278 then (if Nat.ble u 275 then (if Nat.ble u 274 then 0 else 0) else (if Nat.ble u 276 then 0 else (if Nat.ble u 277 then 0 else 0))) else (if Nat.ble u 281 then (if Nat.ble u 279 then 0 else (if Nat.ble u 280 then 0 else 0)) else (if Nat.ble u 282 then 0 else (if Nat.ble u 283 then 0 else 0)))))) else (if Nat.ble u 304 then (if Nat.ble u 294 then (if Nat.ble u 289 then (if Nat.ble u 286 then (if Nat.ble u 285 then 0 else 0) else (if Nat.ble u 287 then 0 else (if Nat.ble u 288 then 0 else 0))) else (if Nat.ble u 291 then (if Nat.ble u 290 then 0 else 0) else (if Nat.ble u 292 then 0 else (if Nat.ble u 293 then 0 else 0)))) else (if Nat.ble u 299 then (if Nat.ble u 296 then (if Nat.ble u 295 then 0 else 0) else (if Nat.ble u 297 then 0 else (if Nat.ble u 298 then 0 else 0))) else (if Nat.ble u 301 then (if Nat.ble u 300 then 0 else 0) else (if Nat.ble u 302 then 0 else (if Nat.ble u 303 then 0 else 0))))) else (if Nat.ble u 314 then (if Nat.ble u 309 then (if Nat.ble u 306 then (if Nat.ble u 305 then 0 else 0) else (if Nat.ble u 307 then 49 else (if Nat.ble u 308 then 0 else 0))) else (if Nat.ble u 311 then (if Nat.ble u 310 then 0 else 0) else (if Nat.ble u 312 then 0 else (if Nat.ble u 313 then 50 else 0)))) else (if Nat.ble u 319 then (if Nat.ble u 316 then (if Nat.ble u 315 then 0 else 0) else (if Nat.ble u 317 then 0 else (if Nat.ble u 318 then 0 else 0))) else (if Nat.ble u 322 then (if Nat.ble u 320 then 0 else (if Nat.ble u 321 then 0 else 0)) else (if Nat.ble u 323 then 51 else (if Nat.ble u 324 then 0 else 52)))))))))
private def pd_ct3_fdist (u : Nat) : Nat := (if Nat.ble u 162 then (if Nat.ble u 80 then (if Nat.ble u 39 then (if Nat.ble u 19 then (if Nat.ble u 9 then (if Nat.ble u 4 then (if Nat.ble u 1 then (if Nat.ble u 0 then 0 else 0) else (if Nat.ble u 2 then 10 else (if Nat.ble u 3 then 3 else 9))) else (if Nat.ble u 6 then (if Nat.ble u 5 then 2 else 8) else (if Nat.ble u 7 then 6 else (if Nat.ble u 8 then 1 else 4)))) else (if Nat.ble u 14 then (if Nat.ble u 11 then (if Nat.ble u 10 then 7 else 5) else (if Nat.ble u 12 then 7 else (if Nat.ble u 13 then 6 else 4))) else (if Nat.ble u 16 then (if Nat.ble u 15 then 9 else 2) else (if Nat.ble u 17 then 8 else (if Nat.ble u 18 then 3 else 8))))) else (if Nat.ble u 29 then (if Nat.ble u 24 then (if Nat.ble u 21 then (if Nat.ble u 20 then 6 else 9) else (if Nat.ble u 22 then 5 else (if Nat.ble u 23 then 2 else 3))) else (if Nat.ble u 26 then (if Nat.ble u 25 then 1 else 5) else (if Nat.ble u 27 then 7 else (if Nat.ble u 28 then 5 else 7)))) else (if Nat.ble u 34 then (if Nat.ble u 31 then (if Nat.ble u 30 then 6 else 2) else (if Nat.ble u 32 then 3 else (if Nat.ble u 33 then 0 else 9))) else (if Nat.ble u 36 then (if Nat.ble u 35 then 2 else 1) else (if Nat.ble u 37 then 2 else (if Nat.ble u 38 then 1 else 8)))))) else (if Nat.ble u 59 then (if Nat.ble u 49 then (if Nat.ble u 44 then (if Nat.ble u 41 then (if Nat.ble u 40 then 5 else 8) else (if Nat.ble u 42 then 2 else (if Nat.ble u 43 then 7 else 2))) else (if Nat.ble u 46 then (if Nat.ble u 45 then 2 else 2) else (if Nat.ble u 47 then 6 else (if Nat.ble u 48 then 4 else 1)))) else (if Nat.ble u 54 then (if Nat.ble u 51 then (if Nat.ble u 50 then 6 else 5) else (if Nat.ble u 52 then 1 else (if Nat.ble u 53 then 5 else 1))) else (if Nat.ble u 56 then (if Nat.ble u 55 then 1 else 2) else (if Nat.ble u 57 then 5 else (if Nat.ble u 58 then 1 else 1))))) else (if Nat.ble u 69 then (if Nat.ble u 64 then (if Nat.ble u 61 then (if Nat.ble u 60 then 3 else 0) else (if Nat.ble u 62 then 1 else (if Nat.ble u 63 then 6 else 7))) else (if Nat.ble u 66 then (if Nat.ble u 65 then 0 else 1) else (if Nat.ble u 67 then 5 else (if Nat.ble u 68 then 5 else 8)))) else (if Nat.ble u 74 then (if Nat.ble u 71 then (if Nat.ble u 70 then 0 else 0) else (if Nat.ble u 72 then 2 else (if Nat.ble u 73 then 2 else 0))) else (if Nat.ble u 77 then (if Nat.ble u 75 then 1 else (if Nat.ble u 76 then 4 else 2)) else (if Nat.ble u 78 then 6 else (if Nat.ble u 79 then 1 else 0))))))) else (if Nat.ble u 121 then (if Nat.ble u 100 then (if Nat.ble u 90 then (if Nat.ble u 85 then (if Nat.ble u 82 then (if Nat.ble u 81 then 4 else 1) else (if Nat.ble u 83 then 3 else (if Nat.ble u 84 then 1 else 1))) else (if Nat.ble u 87 then (if Nat.ble u 86 then 0 else 0) else (if Nat.ble u 88 then 1 else (if Nat.ble u 89 then 1 else 8)))) else (if Nat.ble u 95 then (if Nat.ble u 92 then (if Nat.ble u 91 then 6 else 3) else (if Nat.ble u 93 then 1 else (if Nat.ble u 94 then 6 else 1))) else (if Nat.ble u 97 then (if Nat.ble u 96 then 1 else 0) else (if Nat.ble u 98 then 7 else (if Nat.ble u 99 then 1 else 2))))) else (if Nat.ble u 110 then (if Nat.ble u 105 then (if Nat.ble u 102 then (if Nat.ble u 101 then 7 else 1) else (if Nat.ble u 103 then 5 else (if Nat.ble u 104 then 0 else 1))) else (if Nat.ble u 107 then (if Nat.ble u 106 then 3 else 4) else (if Nat.ble u 108 then 0 else (if Nat.ble u 109 then 0 else 0)))) else (if Nat.ble u 115 then (if Nat.ble u 112 then (if Nat.ble u 111 then 0 else 4) else (if Nat.ble u 113 then 0 else (if Nat.ble u 114 then 0 else 2))) else (if Nat.ble u 118 then (if Nat.ble u 116 then 0 else (if Nat.ble u 117 then 0 else 0)) else (if Nat.ble u 119 then 2 else (if Nat.ble u 120 then 5 else 2)))))) else (if Nat.ble u 141 then (if Nat.ble u 131 then (if Nat.ble u 126 then (if Nat.ble u 123 then (if Nat.ble u 122 then 4 else 12) else (if Nat.ble u 124 then 6 else (if Nat.ble u 125 then 3 else 1))) else (if Nat.ble u 128 then (if Nat.ble u 127 then 9 else 4) else (if Nat.ble u 129 then 5 else (if Nat.ble u 130 then 4 else 3)))) else (if Nat.ble u 136 then (if Nat.ble u 133 then (if Nat.ble u 132 then 1 else 2) else (if Nat.ble u 134 then 2 else (if Nat.ble u 135 then 2 else 1))) else (if Nat.ble u 138 then (if Nat.ble u 137 then 3 else 1) else (if Nat.ble u 139 then 1 else (if Nat.ble u 140 then 3 else 2))))) else (if Nat.ble u 151 then (if Nat.ble u 146 then (if Nat.ble u 143 then (if Nat.ble u 142 then 1 else 2) else (if Nat.ble u 144 then 1 else (if Nat.ble u 145 then 1 else 1))) else (if Nat.ble u 148 then (if Nat.ble u 147 then 0 else 0) else (if Nat.ble u 149 then 8 else (if Nat.ble u 150 then 7 else 0)))) else (if Nat.ble u 156 then (if Nat.ble u 153 then (if Nat.ble u 152 then 0 else 0) else (if Nat.ble u 154 then 1 else (if Nat.ble u 155 then 1 else 1))) else (if Nat.ble u 159 then (if Nat.ble u 157 then 0 else (if Nat.ble u 158 then 13 else 4)) else (if Nat.ble u 160 then 7 else (if Nat.ble u 161 then 0 else 4)))))))) else (if Nat.ble u 243 then (if Nat.ble u 202 then (if Nat.ble u 182 then (if Nat.ble u 172 then (if Nat.ble u 167 then (if Nat.ble u 164 then (if Nat.ble u 163 then 3 else 1) else (if Nat.ble u 165 then 4 else (if Nat.ble u 166 then 10 else 7))) else (if Nat.ble u 169 then (if Nat.ble u 168 then 4 else 4) else (if Nat.ble u 170 then 0 else (if Nat.ble u 171 then 5 else 0)))) else (if Nat.ble u 177 then (if Nat.ble u 174 then (if Nat.ble u 173 then 0 else 8) else (if Nat.ble u 175 then 3 else (if Nat.ble u 176 then 0 else 2))) else (if Nat.ble u 179 then (if Nat.ble u 178 then 1 else 1) else (if Nat.ble u 180 then 0 else (if Nat.ble u 181 then 6 else 0))))) else (if Nat.ble u 192 then (if Nat.ble u 187 then (if Nat.ble u 184 then (if Nat.ble u 183 then 4 else 12) else (if Nat.ble u 185 then 6 else (if Nat.ble u 186 then 3 else 3))) else (if Nat.ble u 189 then (if Nat.ble u 188 then 3 else 3) else (if Nat.ble u 190 then 3 else (if Nat.ble u 191 then 1 else 6)))) else (if Nat.ble u 197 then (if Nat.ble u 194 then (if Nat.ble u 193 then 1 else 9) else (if Nat.ble u 195 then 0 else (if Nat.ble u 196 then 0 else 4))) else (if Nat.ble u 199 then (if Nat.ble u 198 then 3 else 0) else (if Nat.ble u 200 then 3 else (if Nat.ble u 201 then 3 else 4)))))) else (if Nat.ble u 222 then (if Nat.ble u 212 then (if Nat.ble u 207 then (if Nat.ble u 204 then (if Nat.ble u 203 then 6 else 2) else (if Nat.ble u 205 then 6 else (if Nat.ble u 206 then 0 else 3))) else (if Nat.ble u 209 then (if Nat.ble u 208 then 2 else 3) else (if Nat.ble u 210 then 3 else (if Nat.ble u 211 then 6 else 1)))) else (if Nat.ble u 217 then (if Nat.ble u 214 then (if Nat.ble u 213 then 3 else 1) else (if Nat.ble u 215 then 3 else (if Nat.ble u 216 then 5 else 4))) else (if Nat.ble u 219 then (if Nat.ble u 218 then 5 else 0) else (if Nat.ble u 220 then 4 else (if Nat.ble u 221 then 10 else 5))))) else (if Nat.ble u 232 then (if Nat.ble u 227 then (if Nat.ble u 224 then (if Nat.ble u 223 then 3 else 1) else (if Nat.ble u 225 then 9 else (if Nat.ble u 226 then 1 else 1))) else (if Nat.ble u 229 then (if Nat.ble u 228 then 1 else 0) else (if Nat.ble u 230 then 0 else (if Nat.ble u 231 then 7 else 0)))) else (if Nat.ble u 237 then (if Nat.ble u 234 then (if Nat.ble u 233 then 8 else 11) else (if Nat.ble u 235 then 2 else (if Nat.ble u 236 then 3 else 1))) else (if Nat.ble u 240 then (if Nat.ble u 238 then 3 else (if Nat.ble u 239 then 3 else 5)) else (if Nat.ble u 241 then 1 else (if Nat.ble u 242 then 1 else 0))))))) else (if Nat.ble u 284 then (if Nat.ble u 263 then (if Nat.ble u 253 then (if Nat.ble u 248 then (if Nat.ble u 245 then (if Nat.ble u 244 then 3 else 0) else (if Nat.ble u 246 then 3 else (if Nat.ble u 247 then 2 else 4))) else (if Nat.ble u 250 then (if Nat.ble u 249 then 4 else 0) else (if Nat.ble u 251 then 1 else (if Nat.ble u 252 then 2 else 2)))) else (if Nat.ble u 258 then (if Nat.ble u 255 then (if Nat.ble u 254 then 2 else 5) else (if Nat.ble u 256 then 0 else (if Nat.ble u 257 then 11 else 5))) else (if Nat.ble u 260 then (if Nat.ble u 259 then 1 else 4) else (if Nat.ble u 261 then 8 else (if Nat.ble u 262 then 4 else 1))))) else (if Nat.ble u 273 then (if Nat.ble u 268 then (if Nat.ble u 265 then (if Nat.ble u 264 then 0 else 2) else (if Nat.ble u 266 then 5 else (if Nat.ble u 267 then 0 else 5))) else (if Nat.ble u 270 then (if Nat.ble u 269 then 11 else 3) else (if Nat.ble u 271 then 2 else (if Nat.ble u 272 then 5 else 3)))) else (if Nat.ble u 278 then (if Nat.ble u 275 then (if Nat.ble u 274 then 5 else 1) else (if Nat.ble u 276 then 2 else (if Nat.ble u 277 then 1 else 4))) else (if Nat.ble u 281 then (if Nat.ble u 279 then 6 else (if Nat.ble u 280 then 2 else 2)) else (if Nat.ble u 282 then 4 else (if Nat.ble u 283 then 1 else 1)))))) else (if Nat.ble u 304 then (if Nat.ble u 294 then (if Nat.ble u 289 then (if Nat.ble u 286 then (if Nat.ble u 285 then 10 else 1) else (if Nat.ble u 287 then 2 else (if Nat.ble u 288 then 6 else 2))) else (if Nat.ble u 291 then (if Nat.ble u 290 then 2 else 2) else (if Nat.ble u 292 then 10 else (if Nat.ble u 293 then 5 else 1)))) else (if Nat.ble u 299 then (if Nat.ble u 296 then (if Nat.ble u 295 then 4 else 1) else (if Nat.ble u 297 then 10 else (if Nat.ble u 298 then 2 else 3))) else (if Nat.ble u 301 then (if Nat.ble u 300 then 5 else 4) else (if Nat.ble u 302 then 4 else (if Nat.ble u 303 then 3 else 4))))) else (if Nat.ble u 314 then (if Nat.ble u 309 then (if Nat.ble u 306 then (if Nat.ble u 305 then 7 else 3) else (if Nat.ble u 307 then 0 else (if Nat.ble u 308 then 4 else 4))) else (if Nat.ble u 311 then (if Nat.ble u 310 then 5 else 1) else (if Nat.ble u 312 then 4 else (if Nat.ble u 313 then 0 else 3)))) else (if Nat.ble u 319 then (if Nat.ble u 316 then (if Nat.ble u 315 then 3 else 5) else (if Nat.ble u 317 then 2 else (if Nat.ble u 318 then 2 else 4))) else (if Nat.ble u 322 then (if Nat.ble u 320 then 2 else (if Nat.ble u 321 then 4 else 1)) else (if Nat.ble u 323 then 0 else (if Nat.ble u 324 then 2 else 0)))))))))
private def pd_ct3_bdist (u : Nat) : Nat := (if Nat.ble u 162 then (if Nat.ble u 80 then (if Nat.ble u 39 then (if Nat.ble u 19 then (if Nat.ble u 9 then (if Nat.ble u 4 then (if Nat.ble u 1 then (if Nat.ble u 0 then 0 else 0) else (if Nat.ble u 2 then 1 else (if Nat.ble u 3 then 8 else 2))) else (if Nat.ble u 6 then (if Nat.ble u 5 then 9 else 3) else (if Nat.ble u 7 then 5 else (if Nat.ble u 8 then 10 else 7)))) else (if Nat.ble u 14 then (if Nat.ble u 11 then (if Nat.ble u 10 then 4 else 6) else (if Nat.ble u 12 then 6 else (if Nat.ble u 13 then 7 else 1))) else (if Nat.ble u 16 then (if Nat.ble u 15 then 4 else 4) else (if Nat.ble u 17 then 5 else (if Nat.ble u 18 then 3 else 1))))) else (if Nat.ble u 29 then (if Nat.ble u 24 then (if Nat.ble u 21 then (if Nat.ble u 20 then 1 else 1) else (if Nat.ble u 22 then 2 else (if Nat.ble u 23 then 10 else 1))) else (if Nat.ble u 26 then (if Nat.ble u 25 then 1 else 4) else (if Nat.ble u 27 then 2 else (if Nat.ble u 28 then 1 else 1)))) else (if Nat.ble u 34 then (if Nat.ble u 31 then (if Nat.ble u 30 then 3 else 1) else (if Nat.ble u 32 then 7 else (if Nat.ble u 33 then 0 else 2))) else (if Nat.ble u 36 then (if Nat.ble u 35 then 6 else 7) else (if Nat.ble u 37 then 8 else (if Nat.ble u 38 then 1 else 3)))))) else (if Nat.ble u 59 then (if Nat.ble u 49 then (if Nat.ble u 44 then (if Nat.ble u 41 then (if Nat.ble u 40 then 2 else 2) else (if Nat.ble u 42 then 4 else (if Nat.ble u 43 then 2 else 11))) else (if Nat.ble u 46 then (if Nat.ble u 45 then 3 else 4) else (if Nat.ble u 47 then 3 else (if Nat.ble u 48 then 2 else 2)))) else (if Nat.ble u 54 then (if Nat.ble u 51 then (if Nat.ble u 50 then 2 else 4) else (if Nat.ble u 52 then 1 else (if Nat.ble u 53 then 1 else 1))) else (if Nat.ble u 56 then (if Nat.ble u 55 then 10 else 5) else (if Nat.ble u 57 then 5 else (if Nat.ble u 58 then 4 else 12))))) else (if Nat.ble u 69 then (if Nat.ble u 64 then (if Nat.ble u 61 then (if Nat.ble u 60 then 1 else 0) else (if Nat.ble u 62 then 9 else (if Nat.ble u 63 then 1 else 4))) else (if Nat.ble u 66 then (if Nat.ble u 65 then 0 else 5) else (if Nat.ble u 67 then 3 else (if Nat.ble u 68 then 4 else 6)))) else (if Nat.ble u 74 then (if Nat.ble u 71 then (if Nat.ble u 70 then 0 else 0) else (if Nat.ble u 72 then 4 else (if Nat.ble u 73 then 2 else 0))) else (if Nat.ble u 77 then (if Nat.ble u 75 then 1 else (if Nat.ble u 76 then 1 else 2)) else (if Nat.ble u 78 then 5 else (if Nat.ble u 79 then 3 else 0))))))) else (if Nat.ble u 121 then (if Nat.ble u 100 then (if Nat.ble u 90 then (if Nat.ble u 85 then (if Nat.ble u 82 then (if Nat.ble u 81 then 1 else 1) else (if Nat.ble u 83 then 8 else (if Nat.ble u 84 then 1 else 8))) else (if Nat.ble u 87 then (if Nat.ble u 86 then 0 else 0) else (if Nat.ble u 88 then 6 else (if Nat.ble u 89 then 1 else 1)))) else (if Nat.ble u 95 then (if Nat.ble u 92 then (if Nat.ble u 91 then 4 else 4) else (if Nat.ble u 93 then 1 else (if Nat.ble u 94 then 2 else 3))) else (if Nat.ble u 97 then (if Nat.ble u 96 then 5 else 0) else (if Nat.ble u 98 then 4 else (if Nat.ble u 99 then 4 else 4))))) else (if Nat.ble u 110 then (if Nat.ble u 105 then (if Nat.ble u 102 then (if Nat.ble u 101 then 5 else 1) else (if Nat.ble u 103 then 6 else (if Nat.ble u 104 then 0 else 3))) else (if Nat.ble u 107 then (if Nat.ble u 106 then 1 else 2) else (if Nat.ble u 108 then 0 else (if Nat.ble u 109 then 0 else 0)))) else (if Nat.ble u 115 then (if Nat.ble u 112 then (if Nat.ble u 111 then 0 else 7) else (if Nat.ble u 113 then 0 else (if Nat.ble u 114 then 0 else 2))) else (if Nat.ble u 118 then (if Nat.ble u 116 then 0 else (if Nat.ble u 117 then 0 else 0)) else (if Nat.ble u 119 then 7 else (if Nat.ble u 120 then 3 else 5)))))) else (if Nat.ble u 141 then (if Nat.ble u 131 then (if Nat.ble u 126 then (if Nat.ble u 123 then (if Nat.ble u 122 then 2 else 1) else (if Nat.ble u 124 then 5 else (if Nat.ble u 125 then 2 else 8))) else (if Nat.ble u 128 then (if Nat.ble u 127 then 3 else 2) else (if Nat.ble u 129 then 2 else (if Nat.ble u 130 then 2 else 3)))) else (if Nat.ble u 136 then (if Nat.ble u 133 then (if Nat.ble u 132 then 1 else 5) else (if Nat.ble u 134 then 1 else (if Nat.ble u 135 then 1 else 1))) else (if Nat.ble u 138 then (if Nat.ble u 137 then 3 else 1) else (if Nat.ble u 139 then 6 else (if Nat.ble u 140 then 1 else 6))))) else (if Nat.ble u 151 then (if Nat.ble u 146 then (if Nat.ble u 143 then (if Nat.ble u 142 then 5 else 3) else (if Nat.ble u 144 then 1 else (if Nat.ble u 145 then 4 else 2))) else (if Nat.ble u 148 then (if Nat.ble u 147 then 0 else 0) else (if Nat.ble u 149 then 1 else (if Nat.ble u 150 then 2 else 0)))) else (if Nat.ble u 156 then (if Nat.ble u 153 then (if Nat.ble u 152 then 0 else 0) else (if Nat.ble u 154 then 7 else (if Nat.ble u 155 then 4 else 1))) else (if Nat.ble u 159 then (if Nat.ble u 157 then 0 else (if Nat.ble u 158 then 1 else 3)) else (if Nat.ble u 160 then 3 else (if Nat.ble u 161 then 0 else 5)))))))) else (if Nat.ble u 243 then (if Nat.ble u 202 then (if Nat.ble u 182 then (if Nat.ble u 172 then (if Nat.ble u 167 then (if Nat.ble u 164 then (if Nat.ble u 163 then 3 else 6) else (if Nat.ble u 165 then 6 else (if Nat.ble u 166 then 1 else 7))) else (if Nat.ble u 169 then (if Nat.ble u 168 then 4 else 5) else (if Nat.ble u 170 then 0 else (if Nat.ble u 171 then 2 else 0)))) else (if Nat.ble u 177 then (if Nat.ble u 174 then (if Nat.ble u 173 then 0 else 4) else (if Nat.ble u 175 then 3 else (if Nat.ble u 176 then 0 else 3))) else (if Nat.ble u 179 then (if Nat.ble u 178 then 1 else 5) else (if Nat.ble u 180 then 0 else (if Nat.ble u 181 then 6 else 0))))) else (if Nat.ble u 192 then (if Nat.ble u 187 then (if Nat.ble u 184 then (if Nat.ble u 183 then 3 else 2) else (if Nat.ble u 185 then 8 else (if Nat.ble u 186 then 4 else 6))) else (if Nat.ble u 189 then (if Nat.ble u 188 then 11 else 2) else (if Nat.ble u 190 then 8 else (if Nat.ble u 191 then 5 else 1)))) else (if Nat.ble u 197 then (if Nat.ble u 194 then (if Nat.ble u 193 then 3 else 2) else (if Nat.ble u 195 then 0 else (if Nat.ble u 196 then 0 else 2))) else (if Nat.ble u 199 then (if Nat.ble u 198 then 4 else 0) else (if Nat.ble u 200 then 2 else (if Nat.ble u 201 then 10 else 2)))))) else (if Nat.ble u 222 then (if Nat.ble u 212 then (if Nat.ble u 207 then (if Nat.ble u 204 then (if Nat.ble u 203 then 3 else 5) else (if Nat.ble u 205 then 1 else (if Nat.ble u 206 then 0 else 9))) else (if Nat.ble u 209 then (if Nat.ble u 208 then 4 else 2) else (if Nat.ble u 210 then 5 else (if Nat.ble u 211 then 3 else 5)))) else (if Nat.ble u 217 then (if Nat.ble u 214 then (if Nat.ble u 213 then 5 else 2) else (if Nat.ble u 215 then 2 else (if Nat.ble u 216 then 1 else 1))) else (if Nat.ble u 219 then (if Nat.ble u 218 then 1 else 0) else (if Nat.ble u 220 then 7 else (if Nat.ble u 221 then 3 else 1))))) else (if Nat.ble u 232 then (if Nat.ble u 227 then (if Nat.ble u 224 then (if Nat.ble u 223 then 3 else 6) else (if Nat.ble u 225 then 5 else (if Nat.ble u 226 then 6 else 2))) else (if Nat.ble u 229 then (if Nat.ble u 228 then 2 else 0) else (if Nat.ble u 230 then 0 else (if Nat.ble u 231 then 1 else 0)))) else (if Nat.ble u 237 then (if Nat.ble u 234 then (if Nat.ble u 233 then 3 else 1) else (if Nat.ble u 235 then 4 else (if Nat.ble u 236 then 6 else 13))) else (if Nat.ble u 240 then (if Nat.ble u 238 then 6 else (if Nat.ble u 239 then 4 else 1)) else (if Nat.ble u 241 then 3 else (if Nat.ble u 242 then 5 else 0))))))) else (if Nat.ble u 284 then (if Nat.ble u 263 then (if Nat.ble u 253 then (if Nat.ble u 248 then (if Nat.ble u 245 then (if Nat.ble u 244 then 1 else 0) else (if Nat.ble u 246 then 2 else (if Nat.ble u 247 then 9 else 5))) else (if Nat.ble u 250 then (if Nat.ble u 249 then 3 else 0) else (if Nat.ble u 251 then 11 else (if Nat.ble u 252 then 2 else 4)))) else (if Nat.ble u 258 then (if Nat.ble u 255 then (if Nat.ble u 254 then 9 else 2) else (if Nat.ble u 256 then 0 else (if Nat.ble u 257 then 2 else 6))) else (if Nat.ble u 260 then (if Nat.ble u 259 then 4 else 9) else (if Nat.ble u 261 then 1 else (if Nat.ble u 262 then 3 else 4))))) else (if Nat.ble u 273 then (if Nat.ble u 268 then (if Nat.ble u 265 then (if Nat.ble u 264 then 0 else 7) else (if Nat.ble u 266 then 1 else (if Nat.ble u 267 then 0 else 7))) else (if Nat.ble u 270 then (if Nat.ble u 269 then 3 else 4) else (if Nat.ble u 271 then 3 else (if Nat.ble u 272 then 8 else 6)))) else (if Nat.ble u 278 then (if Nat.ble u 275 then (if Nat.ble u 274 then 2 else 5) else (if Nat.ble u 276 then 3 else (if Nat.ble u 277 then 4 else 5))) else (if Nat.ble u 281 then (if Nat.ble u 279 then 1 else (if Nat.ble u 280 then 4 else 3)) else (if Nat.ble u 282 then 10 else (if Nat.ble u 283 then 6 else 8)))))) else (if Nat.ble u 304 then (if Nat.ble u 294 then (if Nat.ble u 289 then (if Nat.ble u 286 then (if Nat.ble u 285 then 2 else 5) else (if Nat.ble u 287 then 7 else (if Nat.ble u 288 then 1 else 3))) else (if Nat.ble u 291 then (if Nat.ble u 290 then 1 else 2) else (if Nat.ble u 292 then 1 else (if Nat.ble u 293 then 4 else 10)))) else (if Nat.ble u 299 then (if Nat.ble u 296 then (if Nat.ble u 295 then 3 else 1) else (if Nat.ble u 297 then 4 else (if Nat.ble u 298 then 5 else 3))) else (if Nat.ble u 301 then (if Nat.ble u 300 then 1 else 1) else (if Nat.ble u 302 then 4 else (if Nat.ble u 303 then 3 else 2))))) else (if Nat.ble u 314 then (if Nat.ble u 309 then (if Nat.ble u 306 then (if Nat.ble u 305 then 2 else 4) else (if Nat.ble u 307 then 0 else (if Nat.ble u 308 then 1 else 8))) else (if Nat.ble u 311 then (if Nat.ble u 310 then 1 else 8) else (if Nat.ble u 312 then 2 else (if Nat.ble u 313 then 0 else 3)))) else (if Nat.ble u 319 then (if Nat.ble u 316 then (if Nat.ble u 315 then 2 else 9) else (if Nat.ble u 317 then 7 else (if Nat.ble u 318 then 5 else 3))) else (if Nat.ble u 322 then (if Nat.ble u 320 then 1 else (if Nat.ble u 321 then 1 else 1)) else (if Nat.ble u 323 then 0 else (if Nat.ble u 324 then 12 else 0)))))))))
private def pd_ct3_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 25 then (if Nat.ble u 12 then (if Nat.ble u 5 then (if Nat.ble u 2 then (if Nat.ble u 0 then [(0, 1, 1)] else (if Nat.ble u 1 then [(1, 11, 2047)] else [(3, 2, 3)])) else (if Nat.ble u 3 then [(30, 1, 0)] else (if Nat.ble u 4 then [(31, 1, 0), (12, 9, 137)] else [(47, 20, 821572), (20, 2, 1)]))) else (if Nat.ble u 8 then (if Nat.ble u 6 then [(33, 19, 297284)] else (if Nat.ble u 7 then [(43, 11, 324)] else [(42, 8, 225)])) else (if Nat.ble u 10 then (if Nat.ble u 9 then [(42, 2, 0)] else [(17, 20, 776809)]) else (if Nat.ble u 11 then [(11, 24, 15658734)] else [(17, 1, 0)])))) else (if Nat.ble u 18 then (if Nat.ble u 15 then (if Nat.ble u 13 then [(19, 6, 20), (45, 4, 3)] else (if Nat.ble u 14 then [(4, 4, 4), (2, 18, 79059)] else [(24, 4, 8), (35, 5, 7)])) else (if Nat.ble u 16 then [(15, 4, 10), (46, 2, 3)] else (if Nat.ble u 17 then [(8, 3, 2)] else [(22, 11, 1162)]))) else (if Nat.ble u 21 then (if Nat.ble u 19 then [(9, 3, 2), (46, 13, 3703)] else (if Nat.ble u 20 then [(32, 26, 10769226)] else [(10, 3, 2), (34, 15, 7983)])) else (if Nat.ble u 23 then (if Nat.ble u 22 then [(28, 11, 666)] else [(27, 18, 108186)]) else (if Nat.ble u 24 then [(51, 19, 402074)] else [(23, 6, 26)]))))) else (if Nat.ble u 38 then (if Nat.ble u 31 then (if Nat.ble u 28 then (if Nat.ble u 26 then [(9, 4, 10), (33, 6, 15)] else (if Nat.ble u 27 then [(29, 18, 108186)] else [(8, 26, 43501732)])) else (if Nat.ble u 29 then [(14, 3, 2), (6, 11, 1911)] else (if Nat.ble u 30 then [(25, 6, 26), (2, 9, 375)] else [(26, 6, 26), (39, 17, 109367)]))) else (if Nat.ble u 34 then (if Nat.ble u 32 then [(34, 5, 18), (10, 20, 694175)] else (if Nat.ble u 33 then [(47, 9, 171)] else [(22, 18, 86575)])) else (if Nat.ble u 36 then (if Nat.ble u 35 then [(27, 5, 18), (7, 26, 20605349)] else [(40, 3, 2)]) else (if Nat.ble u 37 then [(41, 3, 2), (38, 15, 27405)] else [(5, 5, 10), (20, 10, 581)])))) else (if Nat.ble u 45 then (if Nat.ble u 41 then (if Nat.ble u 39 then [(3, 12, 1388), (49, 8, 185)] else (if Nat.ble u 40 then [(21, 28, 194926398), (18, 14, 11897)] else [(7, 6, 42), (18, 12, 549)])) else (if Nat.ble u 43 then (if Nat.ble u 42 then [(11, 2, 1)] else [(23, 5, 18), (36, 6, 13)]) else (if Nat.ble u 44 then [(36, 21, 1783612), (13, 14, 4941)] else [(25, 14, 9714), (44, 6, 13)]))) else (if Nat.ble u 48 then (if Nat.ble u 46 then [(37, 2, 3)] else (if Nat.ble u 47 then [(21, 9, 171)] else [(48, 8, 85)])) else (if Nat.ble u 50 then (if Nat.ble u 49 then [(50, 2, 2), (24, 16, 21643)] else [(6, 12, 1386), (12, 14, 15293)]) else (if Nat.ble u 51 then [(16, 15, 18702), (28, 12, 2429)] else [(52, 2, 2), (37, 30, 220760533)]))))))
private def pd_ct3_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 25 then (if Nat.ble u 12 then (if Nat.ble u 5 then (if Nat.ble u 2 then (if Nat.ble u 0 then [(0, 1, 1)] else (if Nat.ble u 1 then [(1, 11, 2047)] else [(14, 18, 208050), (30, 9, 477)])) else (if Nat.ble u 3 then [(2, 2, 3), (39, 12, 874)] else (if Nat.ble u 4 then [(14, 4, 2)] else [(38, 5, 10)]))) else (if Nat.ble u 8 then (if Nat.ble u 6 then [(29, 11, 1911), (50, 12, 1386)] else (if Nat.ble u 7 then [(35, 26, 43407730), (41, 6, 21)] else [(17, 3, 2), (28, 26, 9719717)])) else (if Nat.ble u 10 then (if Nat.ble u 9 then [(19, 3, 2), (26, 4, 5)] else [(21, 3, 2), (32, 20, 1023637)]) else (if Nat.ble u 11 then [(11, 24, 7829367), (42, 2, 2)] else [(4, 9, 290), (50, 14, 12151)])))) else (if Nat.ble u 18 then (if Nat.ble u 15 then (if Nat.ble u 13 then [(44, 14, 11442)] else (if Nat.ble u 14 then [(29, 3, 2)] else [(16, 4, 5)])) else (if Nat.ble u 16 then [(51, 15, 14409)] else (if Nat.ble u 17 then [(10, 20, 615869), (12, 1, 0)] else [(40, 14, 10141), (41, 12, 2628)]))) else (if Nat.ble u 21 then (if Nat.ble u 19 then [(13, 6, 10)] else (if Nat.ble u 20 then [(5, 2, 2), (38, 10, 649)] else [(40, 28, 130983837), (47, 9, 426)])) else (if Nat.ble u 23 then (if Nat.ble u 22 then [(18, 11, 649), (34, 18, 250154)] else [(25, 6, 22), (43, 5, 9)]) else (if Nat.ble u 24 then [(15, 4, 1), (49, 16, 53546)] else [(30, 6, 22), (45, 14, 5097)]))))) else (if Nat.ble u 38 then (if Nat.ble u 31 then (if Nat.ble u 28 then (if Nat.ble u 26 then [(31, 6, 22)] else (if Nat.ble u 27 then [(23, 18, 91542), (35, 5, 9)] else [(22, 11, 714), (51, 12, 3049)])) else (if Nat.ble u 29 then [(27, 18, 91542)] else (if Nat.ble u 30 then [(3, 1, 0)] else [(4, 1, 0)]))) else (if Nat.ble u 34 then (if Nat.ble u 32 then [(20, 26, 21702804)] else (if Nat.ble u 33 then [(6, 19, 70793), (26, 6, 60)] else [(21, 15, 31356), (32, 5, 9)])) else (if Nat.ble u 36 then (if Nat.ble u 35 then [(15, 5, 28)] else [(43, 6, 44), (44, 21, 499099)]) else (if Nat.ble u 37 then [(46, 2, 3), (52, 30, 719602988)] else [(37, 15, 22635)])))) else (if Nat.ble u 45 then (if Nat.ble u 41 then (if Nat.ble u 39 then [(31, 17, 121259)] else (if Nat.ble u 40 then [(36, 3, 2)] else [(37, 3, 2)])) else (if Nat.ble u 43 then (if Nat.ble u 42 then [(8, 8, 135), (9, 2, 0)] else [(7, 11, 276)]) else (if Nat.ble u 44 then [(45, 6, 44)] else [(13, 4, 12)]))) else (if Nat.ble u 48 then (if Nat.ble u 46 then [(16, 2, 3), (19, 13, 7630)] else (if Nat.ble u 47 then [(5, 20, 141587), (33, 9, 426)] else [(48, 8, 170)])) else (if Nat.ble u 50 then (if Nat.ble u 49 then [(39, 8, 157)] else [(49, 2, 1)]) else (if Nat.ble u 51 then [(24, 19, 182819)] else [(52, 2, 1)]))))))
private def GD_c4 : HubGraph := ⟨53, pd_ct3_out, pd_ct3_in⟩
private theorem pd_ct3_prev_inout : checkInOutConsistent GD_p4 = true := rfl
private theorem pd_ct3_contract_ok : checkContract GD_p4 GD_c4 pd_ct3_isHub pd_ct3_hubId pd_ct3_fdist pd_ct3_bdist = true := rfl

private def pd_q37_row (u : Nat) : Nat := (if Nat.ble u 25 then (if Nat.ble u 12 then (if Nat.ble u 5 then (if Nat.ble u 2 then (if Nat.ble u 0 then 162404758367753336362432186886318854071491424978443643041482300164096 else (if Nat.ble u 1 then 54344472279052100803843622422784977784557167836210787954524011135232 else 109324070648732707822773670172689634372814587093784995998599013811459)) else (if Nat.ble u 3 then 297206251906374565461766832926890097306789173059564023742897384981125 else (if Nat.ble u 4 then 82359200427746707013566455899246475818165882021629880606139080557451 else 81516702090475011937062717247237203591965597075741790251295208178180))) else (if Nat.ble u 8 then (if Nat.ble u 6 then 54344459423547746357753983189313704966807061443724200403167413829890 else (if Nat.ble u 7 then 162185891602984730722717394287155918803558706534667167705907360465154 else 135653776114460597805099021181575809797233577005428378088499249758982)) else (if Nat.ble u 10 then (if Nat.ble u 9 then 135861135804564935623690005296994014222834430583858297905063240237830 else 135225944929556986947866940172314229610350262835605924195469105382018) else (if Nat.ble u 11 then 54765708590221975104545655278270315213776405464946679860989800775938 else 82155170820936805906144323054567538907173320264600040916555462181638)))) else (if Nat.ble u 18 then (if Nat.ble u 15 then (if Nat.ble u 13 then 82780436635344593119920979470401673575847308621637091608193207927173 else (if Nat.ble u 14 then 82359213382109474255165197947747134400682026151668671952052130235013 else 135229249397587052471384501783906226756389329631927231170412776866437)) else (if Nat.ble u 16 then 81526562362760424552845039164966676934508019737950726540611740205699 else (if Nat.ble u 17 then 82148652973518658846294859422386741043996214803870562992724262388228 else 189356462847195477439787905704624333455805325292051036663246565245186))) else (if Nat.ble u 21 then (if Nat.ble u 19 then 81516715548581325287558611859746905433311460623964451831597590774533 else (if Nat.ble u 20 then 81304406090698386152420998298111407123384268131184617513406273978626 else 81516689536290026502379897838461929715561591453949749554221674512900)) else (if Nat.ble u 23 then (if Nat.ble u 22 then 54346117783621682722478527053585378744345245134213261710077129212675 else 54347763288179002806087424552634494954985095854624359962161151246597) else (if Nat.ble u 24 then 54344459423547746357753983167535633605561457407547691382448324690573 else 81727313818332292149628631133650929721943888067427284834970314539525))))) else (if Nat.ble u 38 then (if Nat.ble u 31 then (if Nat.ble u 28 then (if Nat.ble u 26 then 82569812452957399987757497299496523363428078893122380173700604494341 else (if Nat.ble u 27 then 54349408792748583976456506632768989673437515529889651280146732187907 else 54344459423547746360676986442197439361473013957260985301527336878338)) else (if Nat.ble u 29 then 81937939104680424257937772791289257322951968937081306036980957659651 else (if Nat.ble u 30 then 81727366144240244659324386541330266614447886503878683012372457685895 else 82780616812524852799634045182660033284342935945190232416664397432069))) else (if Nat.ble u 34 then (if Nat.ble u 32 then 81516689134537029710170454357970260174322354545122463946110748639747 else (if Nat.ble u 33 then 54346105028551051078272775614739427697821388739622962129004803424777 else 54765708590234330849889558433357420183377435160643153209255478198535)) else (if Nat.ble u 36 then (if Nat.ble u 35 then 82359187467910007132407834005617131028653281159939252508641349157380 else 81727314420952448324942143736217359303742162936498427864430319550982) else (if Nat.ble u 37 then 270242898425459293202085534342120920735333588523349827645224003928838 else 135436582770139145830012766640156350316614460713663512580346580353419)))) else (if Nat.ble u 45 then (if Nat.ble u 41 then (if Nat.ble u 39 then 189356475803924179837732122526247540099046973392005398867202967455113 else (if Nat.ble u 40 then 81306077908866423431371117132766884704382214561120358244175763768068 else 81727352384820884197971976533959417464262153190461822144529293247499)) else (if Nat.ble u 43 then (if Nat.ble u 42 then 82153512354176708610197190216887881733341432714369887896978877121284 else 81516727701050044055935282554529043599568223737490943962241172555011) else (if Nat.ble u 44 then 55399227950716731604208719826195259691692417809237825954382474166917 else 54977991533645285067542179768342163444948597771386957478468228563589))) else (if Nat.ble u 48 then (if Nat.ble u 46 then 108693868516009692318519162857635269804151185442243770185856898384773 else (if Nat.ble u 47 then 54346105229412272409408727245696558915762131225253791994341627036425 else 54555084408625502155151111484746876826905396510205289281998337147396)) else (if Nat.ble u 50 then (if Nat.ble u 49 then 135436582468844488294611481842725405579055587300046833109961577481603 else 54560021022737319673890054864965527539118242521659768758903827924484) else (if Nat.ble u 51 then 405042631560320714834787689805242465378366160950358526563020903137539 else 512882418429864280145491424346104456801844012976653578627183624226444))))))
private def pd_q37_map (u : Nat) : Nat := (if Nat.ble u 25 then (if Nat.ble u 12 then (if Nat.ble u 5 then (if Nat.ble u 2 then (if Nat.ble u 0 then 1 else (if Nat.ble u 1 then 2 else 0)) else (if Nat.ble u 3 then 0 else (if Nat.ble u 4 then 0 else 0))) else (if Nat.ble u 8 then (if Nat.ble u 6 then 0 else (if Nat.ble u 7 then 0 else 0)) else (if Nat.ble u 10 then (if Nat.ble u 9 then 0 else 0) else (if Nat.ble u 11 then 0 else 0)))) else (if Nat.ble u 18 then (if Nat.ble u 15 then (if Nat.ble u 13 then 0 else (if Nat.ble u 14 then 0 else 0)) else (if Nat.ble u 16 then 0 else (if Nat.ble u 17 then 0 else 0))) else (if Nat.ble u 21 then (if Nat.ble u 19 then 0 else (if Nat.ble u 20 then 0 else 0)) else (if Nat.ble u 23 then (if Nat.ble u 22 then 0 else 0) else (if Nat.ble u 24 then 0 else 0))))) else (if Nat.ble u 38 then (if Nat.ble u 31 then (if Nat.ble u 28 then (if Nat.ble u 26 then 0 else (if Nat.ble u 27 then 0 else 0)) else (if Nat.ble u 29 then 0 else (if Nat.ble u 30 then 0 else 0))) else (if Nat.ble u 34 then (if Nat.ble u 32 then 0 else (if Nat.ble u 33 then 0 else 0)) else (if Nat.ble u 36 then (if Nat.ble u 35 then 0 else 0) else (if Nat.ble u 37 then 0 else 0)))) else (if Nat.ble u 45 then (if Nat.ble u 41 then (if Nat.ble u 39 then 0 else (if Nat.ble u 40 then 0 else 0)) else (if Nat.ble u 43 then (if Nat.ble u 42 then 0 else 0) else (if Nat.ble u 44 then 0 else 0))) else (if Nat.ble u 48 then (if Nat.ble u 46 then 0 else (if Nat.ble u 47 then 0 else 3987683987354747618711421180841033728)) else (if Nat.ble u 50 then (if Nat.ble u 49 then 0 else 0) else (if Nat.ble u 51 then 0 else 7067388259113537318333190002971674063309935587502475832486424805170479104))))))
private def pd_q37_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 1 then (if Nat.ble u 0 then [(0, 1, 1)] else [(1, 11, 2047)]) else (if Nat.ble u 2 then [(2, 8, 85)] else [(3, 2, 2)]))
private def pd_q37_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 1 then (if Nat.ble u 0 then [(0, 1, 1)] else [(1, 11, 2047)]) else (if Nat.ble u 2 then [(2, 8, 170)] else [(3, 2, 1)]))
private def GD_final_37 : HubGraph := ⟨4, pd_q37_out, pd_q37_in⟩
private theorem pd_q37_prev_inout : checkInOutConsistent GD_c4 = true := rfl
private theorem pd_q37_peel_ok : checkAllHubsPeel GD_c4 37 36 33 19 pd_q37_row = true := rfl
private theorem pd_q37_lift_ok : checkLiftDirect GD_c4 GD_final_37 37 36 33 pd_q37_row pd_q37_map = true := rfl

private def pd_cyc_37_bitPer (u : Nat) : Nat := (if Nat.ble u 1 then (if Nat.ble u 0 then 1 else 1) else (if Nat.ble u 2 then 2 else 2))
private def pd_cyc_37_bitWord (u : Nat) : Nat := (if Nat.ble u 1 then (if Nat.ble u 0 then 1 else 1) else (if Nat.ble u 2 then 1 else 2))
private def pd_cyc_37_bitPhase (u : Nat) : Nat := (if Nat.ble u 1 then (if Nat.ble u 0 then 0 else 0) else (if Nat.ble u 2 then 0 else 0))
private def pd_cyc_37_denom (u : Nat) : Nat := (if Nat.ble u 1 then (if Nat.ble u 0 then 1 else 1) else (if Nat.ble u 2 then 3 else 3))
private theorem pd_cyc_37_cycles_ok : checkFinalCycles GD_final_37 pd_cyc_37_bitPer pd_cyc_37_bitWord pd_cyc_37_bitPhase pd_cyc_37_denom [1, 3] = true := rfl
private theorem pd_cyc_37_expanded_eq : expandedCoreSize GD_final_37 = 22 := rfl

private def pd_q53_row (u : Nat) : Nat := (if Nat.ble u 25 then (if Nat.ble u 12 then (if Nat.ble u 5 then (if Nat.ble u 2 then (if Nat.ble u 0 then 1403172822170671523184800287867272755614197098446842983947046572019026701960465169910684354040627022208 else (if Nat.ble u 1 then 283266259098609421961786001202284662762838242564496673542927257086738933000250804039220436464994140544 else 1407530486014849773747040795797229124792040231776309998916903123467204472019360378824752395518564565383)) else (if Nat.ble u 3 then 1263222939065848993040772785355165231148584439510014122388107970229428580801622415422674412766006215689 else (if Nat.ble u 4 then 427633637196019341477990306121614827013602743953965912409792625423911366993083472979840771889662314641 else 423259650957666020948889375820371482552360603447064693330351862640070171615285942683210933218953986696))) else (if Nat.ble u 8 then (if Nat.ble u 6 then 423250439505393151791326140756611902352897720902874567704047645048857016392912864323214863632101836036 else (if Nat.ble u 7 then 1123170742357401515797024737760631731215203108193747505149485997395635660430050096717186979024777413382 else 426539926811979144167514116667660438259182467166322994195861233366439702590528702023021538434678293510)) else (if Nat.ble u 10 then (if Nat.ble u 9 then 846509286860482313051033573673622481394235195192449648676733666149766887168860760382529721126424249350 else 286555882511726572638796841621130405149455047159815775878771550086287216744530061108750156351144019202) else (if Nat.ble u 11 then 422156613380916523265652784473997368589192102848814221741071996343838277473656074551533686554619838722 else 429871873134656610155444141970007858288926636740091042678264866023729368770153339944201003835827848711)))) else (if Nat.ble u 18 then (if Nat.ble u 15 then (if Nat.ble u 13 then 429820868088221094172997142280041015652326257692972688443870068554036498010277843856822662929661870473 else (if Nat.ble u 14 then 427635754401553736882928148227029253026670376954986220585792703098711283949858962507609074726158287499 else 3222973954516341384270262822064289076864950901358331946933447374204490717062496983767359267668557808517)) else (if Nat.ble u 16 then 423275942026653687416788693372467478180631850310191433713330712326488937491515494765567601753697946243 else (if Nat.ble u 17 then 428727310017434418076031447314175711047005718838003597296108218999810335532523743012536520869937218565 else 566515293664771485115452311169736339180876330142512136049666244386595233913904002314362655626257007108))) else (if Nat.ble u 21 then (if Nat.ble u 19 then 423258985030235010995201246712911273414413710511824224758399977513383437702003327913516561175653991435 else (if Nat.ble u 20 then 282172832942040609082703974242580877663892510355614026331697109560642292907309726935458842009558614794 else 423259183189022948988599951597961062746727375196936960820522853164151127646978823425220489990723666958)) else (if Nat.ble u 23 then (if Nat.ble u 22 then 283283412705666973158411519691182546652187344380944158427764171392766975535376413016801114352984916228 else 302985623621739118832889751761769835191436305768230631425080629579159428194543971650288990947830202633) else (if Nat.ble u 24 then 283283279206508804241112693496630197147578225440460822098455170855539408887725585022167443119150285062 else 430939924528851378626084045982514888417785962390340408103881606557092965847409321456789433323662442759))))) else (if Nat.ble u 38 then (if Nat.ble u 31 then (if Nat.ble u 28 then (if Nat.ble u 26 then 429820936418554870157599781605549428550520052120481160380742807241419171628089070994384422391181837706 else (if Nat.ble u 27 then 292297144494150028216117623713669001714847954464126337893551232714855083726411960423011466873464275203 else 283266194434939637907008273774500187461967207100031399878382860580207032774694611960934103452863201538)) else (if Nat.ble u 29 then 425446238395016135384477375048886199445657242003953117973869482340002368247406355732403667417606178435 else (if Nat.ble u 30 then 430915098401473847570153483184608499255399044141223746656344092816168322249837824637364248285661988103 else 432008251815349521374248495525887313740641632227677443323631753645104043656292826655286438962814634373))) else (if Nat.ble u 34 then (if Nat.ble u 32 then 424352474277882065422431378839221732574833421610661754379885135951577530769861963680712209864950088707 else (if Nat.ble u 33 then 422156680159061481431669900895438973072519897659554174288430684111906454207037678996505949844816299525 else 282172632693255995382247300197438895678028878874415686733018071374315164553207624222600201412651549446)) else (if Nat.ble u 36 then (if Nat.ble u 35 then 427633349847777257391907421257511393519418314586730070172484121223726037426678243244700108226440872583 else 436382353806073534967095514492110635619163935254047533614972902134077064486868093853520934905546115332) else (if Nat.ble u 37 then 2108569711298815658449279494735113584861040098789288317322468315085152536595048738301508168355831497609 else 423258849449353128695531549033513458320453087457553489099432582586230012937391102227725955400611185923)))) else (if Nat.ble u 45 then (if Nat.ble u 41 then (if Nat.ble u 39 then 423258853099880741737758841401398531892203698746814952411263928165609602271581610743206222701841727874 else (if Nat.ble u 40 then 422157012835524096194026630912354265809571608200530134234637570870689650710660831923770787781041784206 else 425446836505446703326395052307171694790043924491704695471700229005053648921332535943335670932742227078)) else (if Nat.ble u 43 then (if Nat.ble u 42 then 844313358166884161218775581346758520055188782776028946180270321556849749020447823327783707841770095108 else 439663229351363148893280610758127368749377554270846043260815799987594508161396988604936674696501510915) else (if Nat.ble u 44 then 427624805891548341236239545391313556744746475163536015235723818274505096555263961546201894969036309125 else 425446099697501799506503183740408544052866306933829288469786135794396596833137333594923318860719407749))) else (if Nat.ble u 48 then (if Nat.ble u 46 then 1963101115622503206309864342809684417608789538249616526427855913946578998194997672890231905864818738055 else (if Nat.ble u 47 then 982093605180132206698793298214587878645668541287452405365203378321654308473438881465021864059586249354 else 423250239264788252293790646661207540100933761489824939152658781432163366890984793235517648390498386823)) else (if Nat.ble u 50 then (if Nat.ble u 49 then 1963100447059084220714732592462177300545753373777180310142907610934740643574612118663285039289990201733 else 1123187626880187061134934919299864459453108147931788981974100027812233247378858599830755775783605748484) else (if Nat.ble u 51 then 423310112600310418036683789993460805729830227054246782469473260328312274557386681865666754263558177155 else 1543361908169544320562689520819427220093748330332564163459415021422584895830880040554556001826896234647))))))
private def pd_q53_map (u : Nat) : Nat := (if Nat.ble u 25 then (if Nat.ble u 12 then (if Nat.ble u 5 then (if Nat.ble u 2 then (if Nat.ble u 0 then 1 else (if Nat.ble u 1 then 2 else 5575186299632655785383929568165388911378432)) else (if Nat.ble u 3 then 8769009823985417509222108996297698117940963966976 else (if Nat.ble u 4 then 0 else 0))) else (if Nat.ble u 8 then (if Nat.ble u 6 then 0 else (if Nat.ble u 7 then 0 else 0)) else (if Nat.ble u 10 then (if Nat.ble u 9 then 0 else 0) else (if Nat.ble u 11 then 7516192768 else 0)))) else (if Nat.ble u 18 then (if Nat.ble u 15 then (if Nat.ble u 13 then 8796093022208 else (if Nat.ble u 14 then 9895604649984 else 0)) else (if Nat.ble u 16 then 0 else (if Nat.ble u 17 then 0 else 0))) else (if Nat.ble u 21 then (if Nat.ble u 19 then 0 else (if Nat.ble u 20 then 0 else 0)) else (if Nat.ble u 23 then (if Nat.ble u 22 then 0 else 21872507247830119243725022271176213653531694308932124364257706064099529991993759232235131770230538240) else (if Nat.ble u 24 then 0 else 24059757972613131168097524498293835018884863739825336800683476670509482991193135155458644947253592064))))) else (if Nat.ble u 38 then (if Nat.ble u 31 then (if Nat.ble u 28 then (if Nat.ble u 26 then 0 else (if Nat.ble u 27 then 26247008697396143092470026725411456384238033170718549237109247276919435990392511078682158124276645888 else 0)) else (if Nat.ble u 29 then 28434259422179155016842528952529077749591202601611761673535017883329388989591887001905671301299699712 else (if Nat.ble u 30 then 32808760871745178865587533406764320480297541463398186546386559096149294987990655376635387699104055296 else 0))) else (if Nat.ble u 34 then (if Nat.ble u 32 then 0 else (if Nat.ble u 33 then 0 else 0)) else (if Nat.ble u 36 then (if Nat.ble u 35 then 0 else 0) else (if Nat.ble u 37 then 0 else 0)))) else (if Nat.ble u 45 then (if Nat.ble u 41 then (if Nat.ble u 39 then 0 else (if Nat.ble u 40 then 0 else 0)) else (if Nat.ble u 43 then (if Nat.ble u 42 then 0 else 0) else (if Nat.ble u 44 then 22300745198530623141535718272648361505980416 else 23694541773438787087881700664688884100104192))) else (if Nat.ble u 48 then (if Nat.ble u 46 then 0 else (if Nat.ble u 47 then 0 else 41282975087821287208994776115437564934338169805029060227276599108964611769592726545260333955982262357983232)) else (if Nat.ble u 50 then (if Nat.ble u 49 then 0 else 0) else (if Nat.ble u 51 then 0 else 28434975855910047176570892105328002430425823556141056))))))
private def pd_q53_out (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 8 then (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then [(0, 1, 1)] else [(1, 11, 2047)]) else (if Nat.ble u 2 then [(5, 2, 3)] else [(4, 2, 3)])) else (if Nat.ble u 5 then (if Nat.ble u 4 then [(13, 1, 0)] else [(14, 1, 0)]) else (if Nat.ble u 6 then [(6, 24, 15658734)] else (if Nat.ble u 7 then [(16, 4, 3)] else [(2, 18, 79059)])))) else (if Nat.ble u 13 then (if Nat.ble u 10 then (if Nat.ble u 9 then [(11, 18, 108186)] else [(9, 6, 26)]) else (if Nat.ble u 11 then [(12, 18, 108186)] else (if Nat.ble u 12 then [(8, 3, 2)] else [(3, 9, 375)]))) else (if Nat.ble u 15 then (if Nat.ble u 14 then [(10, 6, 26)] else [(7, 14, 4941)]) else (if Nat.ble u 16 then [(15, 6, 13)] else (if Nat.ble u 17 then [(17, 8, 85)] else [(18, 2, 2)])))))
private def pd_q53_in (u : Nat) : List (Nat × Nat × Nat) := (if Nat.ble u 8 then (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then [(0, 1, 1)] else [(1, 11, 2047)]) else (if Nat.ble u 2 then [(8, 18, 208050)] else [(13, 9, 477)])) else (if Nat.ble u 5 then (if Nat.ble u 4 then [(3, 2, 3)] else [(2, 2, 3)]) else (if Nat.ble u 6 then [(6, 24, 7829367)] else (if Nat.ble u 7 then [(15, 14, 11442)] else [(12, 3, 2)])))) else (if Nat.ble u 13 then (if Nat.ble u 10 then (if Nat.ble u 9 then [(10, 6, 22)] else [(14, 6, 22)]) else (if Nat.ble u 11 then [(9, 18, 91542)] else (if Nat.ble u 12 then [(11, 18, 91542)] else [(4, 1, 0)]))) else (if Nat.ble u 15 then (if Nat.ble u 14 then [(5, 1, 0)] else [(16, 6, 44)]) else (if Nat.ble u 16 then [(7, 4, 12)] else (if Nat.ble u 17 then [(17, 8, 170)] else [(18, 2, 1)])))))
private def GD_final_53 : HubGraph := ⟨19, pd_q53_out, pd_q53_in⟩
private theorem pd_q53_peel_ok : checkAllHubsPeel GD_c4 53 52 49 27 pd_q53_row = true := rfl
private theorem pd_q53_lift_ok : checkLiftDirect GD_c4 GD_final_53 53 52 49 pd_q53_row pd_q53_map = true := rfl

private def pd_cyc_53_bitPer (u : Nat) : Nat := (if Nat.ble u 8 then (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then 1 else 1) else (if Nat.ble u 2 then 6 else 4)) else (if Nat.ble u 5 then (if Nat.ble u 4 then 4 else 6) else (if Nat.ble u 6 then 4 else (if Nat.ble u 7 then 6 else 6)))) else (if Nat.ble u 13 then (if Nat.ble u 10 then (if Nat.ble u 9 then 6 else 6) else (if Nat.ble u 11 then 6 else (if Nat.ble u 12 then 6 else 4))) else (if Nat.ble u 15 then (if Nat.ble u 14 then 6 else 6) else (if Nat.ble u 16 then 6 else (if Nat.ble u 17 then 2 else 2)))))
private def pd_cyc_53_bitWord (u : Nat) : Nat := (if Nat.ble u 8 then (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then 1 else 1) else (if Nat.ble u 2 then 19 else 11)) else (if Nat.ble u 5 then (if Nat.ble u 4 then 11 else 19) else (if Nat.ble u 6 then 14 else (if Nat.ble u 7 then 19 else 19)))) else (if Nat.ble u 13 then (if Nat.ble u 10 then (if Nat.ble u 9 then 19 else 19) else (if Nat.ble u 11 then 19 else (if Nat.ble u 12 then 19 else 11))) else (if Nat.ble u 15 then (if Nat.ble u 14 then 19 else 19) else (if Nat.ble u 16 then 19 else (if Nat.ble u 17 then 1 else 2)))))
private def pd_cyc_53_bitPhase (u : Nat) : Nat := (if Nat.ble u 8 then (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then 0 else 0) else (if Nat.ble u 2 then 0 else 0)) else (if Nat.ble u 5 then (if Nat.ble u 4 then 2 else 2) else (if Nat.ble u 6 then 0 else (if Nat.ble u 7 then 0 else 0)))) else (if Nat.ble u 13 then (if Nat.ble u 10 then (if Nat.ble u 9 then 3 else 3) else (if Nat.ble u 11 then 3 else (if Nat.ble u 12 then 3 else 3))) else (if Nat.ble u 15 then (if Nat.ble u 14 then 3 else 4) else (if Nat.ble u 16 then 4 else (if Nat.ble u 17 then 0 else 0)))))
private def pd_cyc_53_denom (u : Nat) : Nat := (if Nat.ble u 8 then (if Nat.ble u 3 then (if Nat.ble u 1 then (if Nat.ble u 0 then 1 else 1) else (if Nat.ble u 2 then 63 else 15)) else (if Nat.ble u 5 then (if Nat.ble u 4 then 15 else 63) else (if Nat.ble u 6 then 15 else (if Nat.ble u 7 then 63 else 63)))) else (if Nat.ble u 13 then (if Nat.ble u 10 then (if Nat.ble u 9 then 63 else 63) else (if Nat.ble u 11 then 63 else (if Nat.ble u 12 then 63 else 15))) else (if Nat.ble u 15 then (if Nat.ble u 14 then 63 else 63) else (if Nat.ble u 16 then 63 else (if Nat.ble u 17 then 3 else 3)))))
private theorem pd_cyc_53_cycles_ok : checkFinalCycles GD_final_53 pd_cyc_53_bitPer pd_cyc_53_bitWord pd_cyc_53_bitPhase pd_cyc_53_denom [1, 3, 15, 63] = true := rfl
private theorem pd_cyc_53_expanded_eq : expandedCoreSize GD_final_53 = 154 := rfl





-- ============================================================================
-- Section 5b: Part B (W3-A2-single) & Part D (W3-B-new13) Top-Level Theorems
-- ============================================================================

-- Part B: G_{11, 13, 17, 19} impossible for odd u ≥ 3 coprime to {11, 13, 17, 19}
theorem partB_G11_13_17_19_impossible {u : Nat} {K : Nat → Prop}
    (hu : u ≥ 3) (hodd : u % 2 = 1)
    (hcop : ∀ q ∈ [11, 13, 17, 19], Nat.Coprime u q)
    (hnonempty : ∃ x₀ : Nat, K x₀)
    (hunit : ∀ x : Nat, K x → IsUnit u x)
    (hinv : ∀ x : Nat, K x → K ((2 * x) % u))
    (hforb : SatisfiesQForbidden u K [11, 13, 17, 19]) :
    False := by
  rcases hnonempty with ⟨x0, hx0K⟩
  have hx0 : IsUnit u x0 := hunit x0 hx0K
  rcases exists_pow_mod_eq_one (by omega : u ≥ 2) (coprime_two_of_odd hodd) with ⟨T, hT, h2T⟩
  have ⟨hunits, hper, hstep⟩ := makeOrbit_props hu hT h2T hx0
  have mkRq : ∀ q ∈ [11, 13, 17, 19], q ≥ 5 →
      ∃ rq : Int → Nat, (∀ t : Int, 1 ≤ rq t ∧ rq t ≤ q - 4) ∧
        (∀ t : Int, rq (t + 1) = (2 * rq t + (if makeBit u T x0 t then q - 1 else 0)) % q) :=
    fun q hq hq5 => makeOrbit_rq_props hu hT h2T hq5 (hcop q hq) hx0 hx0K hinv (hforb q hq)
  rcases mkRq 11 (by simp) (by omega) with ⟨r11, h11b, h11s⟩
  rcases mkRq 13 (by simp) (by omega) with ⟨r13, h13b, h13s⟩
  rcases mkRq 17 (by simp) (by omega) with ⟨r17, h17b, h17s⟩
  rcases mkRq 19 (by simp) (by omega) with ⟨r19, h19b, h19s⟩
  have h0 : HubOrbit G0 (makeBit u T x0) := hubOrbit_base _
  have h1 : HubOrbit GB_1 (makeBit u T x0) :=
    lift_peel_direct (by omega) (by decide) (by decide) (by rfl) pb_s0_peel_ok pb_s0_lift_ok h11b h11s h0
  have h2 : HubOrbit GB_2 (makeBit u T x0) :=
    lift_peel_direct (by omega) (by decide) (by decide) pb_s1_prev_inout pb_s1_peel_ok pb_s1_lift_ok h13b h13s h1
  have h3 : HubOrbit GB_3 (makeBit u T x0) :=
    lift_peel_direct (by omega) (by decide) (by decide) pb_s2_prev_inout pb_s2_peel_ok pb_s2_lift_ok h17b h17s h2
  have h4 : HubOrbit GB_4 (makeBit u T x0) :=
    lift_peel_direct (by omega) (by decide) (by decide) pb_s3_prev_inout pb_s3_peel_ok pb_s3_lift_ok h19b h19s h3
  rcases final_cycles_periodic_bits (by decide) pb_final_cycles_ok h4 with ⟨t0, L0, W, d, hL0, hdmem, hd, hbits⟩
  have hdu : u ∣ d := periodic_bit_denom_coprime hu hT hper hstep (fun t => (hunits t).2.2) hL0 hd hbits
  simp only [List.mem_singleton] at hdmem
  rw [hdmem] at hdu
  have := Nat.le_of_dvd (by omega) hdu
  omega

-- Part B finite mod-105 & q0-elimination decidable facts
private theorem pb_two_pow_avoids_11_13_17_19 :
    ∀ k : Fin 12,
      2 ^ k.val % 105 ≠ 11 ∧ 2 ^ k.val % 105 ≠ 13 ∧
      2 ^ k.val % 105 ≠ 17 ∧ 2 ^ k.val % 105 ≠ 19 := by decide

private theorem pb_q0_coset_avoids :
    ∀ k : Fin 12,
      (11 * 2 ^ k.val) % 105 ≠ 13 ∧ (13 * 2 ^ k.val) % 105 ≠ 11 ∧
      (17 * 2 ^ k.val) % 105 ≠ 11 ∧ (19 * 2 ^ k.val) % 105 ≠ 11 := by decide

private theorem pb_no_survive_13 :
    ∀ r : Fin 13, 1 ≤ r.val →
      ∃ k : Fin 8, (r.val * 2 ^ k.val) % 13 = 0 ∨ (r.val * 2 ^ k.val) % 13 ≥ 10 := by decide

private theorem pb_no_survive_11 :
    ∀ r : Fin 11, 1 ≤ r.val →
      ∃ k : Fin 7, (r.val * 2 ^ k.val) % 11 = 0 ∨ (r.val * 2 ^ k.val) % 11 ≥ 8 := by decide

private theorem pow_two_mod_105_period (k : Nat) : 2 ^ k % 105 = 2 ^ (k % 12) % 105 := by
  have hdiv : k = 12 * (k / 12) + k % 12 := (Nat.div_add_mod k 12).symm
  have hmul : 2 ^ k % 105 = (2 ^ (12 * (k / 12)) % 105 * (2 ^ (k % 12) % 105)) % 105 := by
    rw [← Nat.mul_mod, ← Nat.pow_add, ← hdiv]
  have hp1 : 2 ^ (12 * (k / 12)) % 105 = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, show 2 ^ 12 % 105 = 1 by decide,
        Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < 105)]
  rw [hmul, hp1, Nat.one_mul, Nat.mod_mod]

private theorem q_in_pow2_mod105_of_coset {u d₀ q a b : Nat}
    (hcop_d : Nat.Coprime d₀ 105) (hdvd105 : 105 ∣ u)
    (heq : (d₀ * 2 ^ a) % u = (q * ((d₀ * 2 ^ b) % u)) % u) :
    ∃ k : Fin 12, 2 ^ k.val % 105 = q % 105 := by
  have h105 : (d₀ * 2 ^ a) % 105 = (q * (d₀ * 2 ^ b)) % 105 := by
    have hL := Nat.mod_mod_of_dvd (d₀ * 2 ^ a) hdvd105
    have hR := Nat.mod_mod_of_dvd (q * ((d₀ * 2 ^ b) % u)) hdvd105
    rw [heq] at hL
    rw [hL, mul_mod_of_dvd hdvd105] at hR
    exact hR
  let k := (a + 11 * b) % 12
  refine ⟨⟨k, Nat.mod_lt _ (by omega)⟩, ?_⟩
  have h2b_cop : Nat.Coprime (2 ^ b) 105 := Nat.Coprime.pow_left b (coprime_two_of_odd (by decide))
  have hmul : (d₀ * 2 ^ b * (2 ^ k)) % 105 = (d₀ * 2 ^ b * q) % 105 := by
    have hbk : (2 ^ b * 2 ^ k) % 105 = 2 ^ a % 105 := by
      rw [← Nat.pow_add, pow_two_mod_105_period (b + k)]
      have hmod12 : (b + k) % 12 = a % 12 := by
        dsimp only [k]; rw [Nat.add_mod_mod]; omega
      rw [hmod12, ← pow_two_mod_105_period a]
    rw [Nat.mul_assoc, ← Nat.mul_mod_mod d₀ (2 ^ b * 2 ^ k) 105, hbk, Nat.mul_mod_mod, h105]
    congr 1; rw [Nat.mul_comm q (d₀ * 2 ^ b)]
  have hcancel : Nat.Coprime (d₀ * 2 ^ b) 105 := Nat.Coprime.mul_left hcop_d h2b_cop
  rcases exists_mod_inv (by omega : 105 ≥ 2) hcancel with ⟨inv, _, hinv⟩
  have hfin := congrArg (fun x => (inv * x) % 105) hmul
  rw [Nat.mul_mod_mod, Nat.mul_mod_mod,
      ← Nat.mul_assoc inv (d₀ * 2 ^ b) (2 ^ k),
      ← Nat.mul_assoc inv (d₀ * 2 ^ b) q,
      Nat.mul_comm inv (d₀ * 2 ^ b),
      ← Nat.mod_mul_mod (d₀ * 2 ^ b * inv) (2 ^ k) 105,
      ← Nat.mod_mul_mod (d₀ * 2 ^ b * inv) q 105,
      hinv, Nat.one_mul, Nat.one_mul] at hfin
  exact hfin

private theorem pb_elim_q0_direct {p : Nat} {g : Nat → Bool} {d₀ q₀ q₁ : Nat}
    (hp : IsPrime p) (hgt : p > 19)
    (hg : ValidColoring (105 * p) g)
    (hd₀_u : IsUnit (105 * p) d₀)
    (hiff : ∀ x : Nat, IsUnit (105 * p) x → (g x = false ↔ TwoCoset (105 * p) d₀ x))
    (hq₀_u : IsUnit (105 * p) q₀)
    (hq₁_u : IsUnit (105 * p) q₁) (hq₁_ge : q₁ ≥ 11) (hq₁_lt : q₁ < 105)
    (hq₀_K : TwoCoset (105 * p) d₀ q₀)
    (havoid_q₁ : ∀ k : Fin 12, (q₀ * 2 ^ k.val) % 105 ≠ q₁)
    (havoid_2  : ∀ k : Fin 12, 2 ^ k.val % 105 ≠ q₁)
    (hno_surv  : ∀ r : Nat, 1 ≤ r → r < q₁ →
      ∃ k : Nat, k ≤ 7 ∧ q₀ * 2 ^ k < 105 * p ∧
        ((r * 2 ^ k) % q₁ = 0 ∨ (r * 2 ^ k) % q₁ ≥ q₁ - 3)) :
    False := by
  let u := 105 * p
  have hdvd105 : 105 ∣ u := ⟨p, rfl⟩
  have hcop_d₀ : Nat.Coprime d₀ 105 := ((coprime_mul_right_iff d₀ 105 p).mp hd₀_u.2.2).1
  have hq₁_not_K : ¬ TwoCoset u d₀ q₁ := by
    rintro ⟨k, hk⟩
    rcases hq₀_K with ⟨k0, hk0⟩
    have h105_q1 : (d₀ * 2 ^ k) % 105 = q₁ % 105 := by
      have := Nat.mod_mod_of_dvd (d₀ * 2 ^ k) hdvd105; rw [← hk] at this; exact this.symm
    have h105_q0 : (d₀ * 2 ^ k0) % 105 = q₀ % 105 := by
      have := Nat.mod_mod_of_dvd (d₀ * 2 ^ k0) hdvd105; rw [← hk0] at this; exact this.symm
    let m := (k + 11 * k0) % 12
    have h2k : (2 ^ k0 * 2 ^ m) % 105 = 2 ^ k % 105 := by
      rw [← Nat.pow_add, pow_two_mod_105_period (k0 + m)]
      have hm12 : (k0 + m) % 12 = k % 12 := by dsimp only [m]; rw [Nat.add_mod_mod]; omega
      rw [hm12, ← pow_two_mod_105_period k]
    have hrel : (q₀ * 2 ^ m) % 105 = q₁ % 105 := by
      rw [Nat.mul_mod, ← h105_q0, ← Nat.mul_mod, Nat.mul_assoc,
          ← Nat.mul_mod_mod d₀ (2 ^ k0 * 2 ^ m) 105, h2k, Nat.mul_mod_mod, h105_q1]
    rw [Nat.mod_eq_of_lt hq₁_lt] at hrel
    exact havoid_q₁ ⟨m, Nat.mod_lt _ (by omega)⟩ hrel
  have hq₁_clean : g q₁ = true := by
    rcases Bool.eq_false_or_eq_true (g q₁) with h | h
    · exact h
    · exact absurd ((hiff q₁ hq₁_u).mp h) hq₁_not_K
  have hodd : u % 2 = 1 := by
    by_cases he : u % 2 = 0
    · have h2p : 2 ∣ p :=
        Nat.Coprime.dvd_of_dvd_mul_left (coprime_two_of_odd (by decide)) (Nat.dvd_of_mod_eq_zero he)
      rcases hp.2 2 h2p with h | h <;> omega
    · omega
  have hq₁_forb : ∀ k j : Nat, q₀ * 2 ^ k < u → j ≤ 3 → ¬ (q₁ ∣ (q₀ * 2 ^ k + j * u)) := by
    intro k j hlt hj ⟨y, hy⟩
    let x := q₀ * 2 ^ k
    have hx_eq_mod : x = (q₀ * 2 ^ k) % u := (Nat.mod_eq_of_lt hlt).symm
    have h2u : IsUnit u 2 := ⟨by omega, by omega, coprime_two_of_odd hodd⟩
    have hx_u : IsUnit u x := by
      rw [hx_eq_mod, ← Nat.mul_mod_mod]
      exact isUnit_mul_mod hq₀_u (isUnit_pow_mod (by omega) h2u k)
    rcases hq₀_K with ⟨k0, hk0⟩
    have hx_K : TwoCoset u d₀ x := ⟨k0 + k, by
      rw [hx_eq_mod, hk0, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]⟩
    have hx_false : g x = false := (hiff x hx_u).mpr hx_K
    have hy_pos : 1 ≤ y := by
      by_cases hz : y = 0; · rw [hz, Nat.mul_zero] at hy; have := hx_u.1; omega
      · omega
    have hy_lt : y < u := by
      have hj_mul : j * u ≤ 3 * u := Nat.mul_le_mul_right u hj
      have : q₁ * y < 4 * u := by rw [← hy]; omega
      have : 11 * y ≤ q₁ * y := Nat.mul_le_mul_right y hq₁_ge
      omega
    have hy_cop : Nat.Coprime y u := by
      have hsum_cop : Nat.Coprime (x + j * u) u := by
        rw [← coprime_mod_left (x + j * u) u, Nat.add_mul_mod_self_right, coprime_mod_left]
        exact hx_u.2.2
      rw [hy] at hsum_cop
      exact coprime_of_mul_coprime_right q₁ y u hsum_cop
    have hy_u : IsUnit u y := ⟨hy_pos, hy_lt, hy_cop⟩
    have hy_false : g y = false := by
      rcases Bool.eq_false_or_eq_true (g y) with hyc | hyf
      · exfalso
        have hj_mul : j * u ≤ 3 * u := Nat.mul_le_mul_right u hj
        have hmul_c : g (q₁ * y) = true :=
          hg.mul_clean q₁ y (by omega) hy_pos (by rw [← hy]; omega) hq₁_clean hyc
        rw [← hy] at hmul_c
        have hp_mod := period_mod hg (n := x + j * u) (by have := hx_u.1; omega) (by omega)
          (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx_u.2.1]; exact hx_u.1)
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx_u.2.1, hmul_c] at hp_mod
        rw [hp_mod] at hx_false; cases hx_false
      · exact hyf
    rcases (hiff y hy_u).mp hy_false with ⟨ky, hky⟩
    have hmod_eq : (d₀ * 2 ^ (k0 + k)) % u = (q₁ * ((d₀ * 2 ^ ky) % u)) % u := by
      have hL : (d₀ * 2 ^ (k0 + k)) % u = x := by
        rw [hx_eq_mod, hk0, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]
      have hR : (q₁ * ((d₀ * 2 ^ ky) % u)) % u = x := by
        rw [← hky, ← hy, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx_u.2.1]
      rw [hL, hR]
    rcases q_in_pow2_mod105_of_coset hcop_d₀ hdvd105 hmod_eq with ⟨m, hm⟩
    rw [Nat.mod_eq_of_lt hq₁_lt] at hm
    exact havoid_2 m hm
  have hcop_uq1 : Nat.Coprime u q₁ := hq₁_u.2.2.symm
  rcases exists_mod_inv (by omega : q₁ ≥ 2) hcop_uq1 with ⟨uInv, _, huInv⟩
  let r := (q₀ * uInv) % q₁
  have hr_pos : 1 ≤ r := by
    by_cases hz : r = 0
    · exfalso; apply hq₁_forb 0 0 (by rw [Nat.pow_zero, Nat.mul_one]; exact hq₀_u.2.1) (by omega)
      rw [Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
      apply Nat.dvd_of_mod_eq_zero
      dsimp only [r] at hz
      have hmul : ((q₀ * uInv) * u) % q₁ = 0 := by rw [← Nat.mod_mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
      rw [Nat.mul_assoc, Nat.mul_comm uInv u, ← Nat.mul_mod_mod, huInv, Nat.mul_one] at hmul
      exact hmul
    · omega
  rcases hno_surv r hr_pos (Nat.mod_lt _ (by omega)) with ⟨k, _, hlt, hbad⟩
  have hrk_eq : (r * 2 ^ k) % q₁ = ((q₀ * 2 ^ k) * uInv) % q₁ := by
    dsimp only [r]
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm uInv (2 ^ k), ← Nat.mul_assoc]
  rw [hrk_eq] at hbad
  rcases hbad with hz0 | hge
  · apply hq₁_forb k 0 hlt (by omega)
    rw [Nat.zero_mul, Nat.add_zero]
    apply Nat.dvd_of_mod_eq_zero
    have hmul : (((q₀ * 2 ^ k) * uInv) * u) % q₁ = 0 := by
      rw [← Nat.mod_mul_mod, hz0, Nat.zero_mul, Nat.zero_mod]
    rw [Nat.mul_assoc, Nat.mul_comm uInv u, ← Nat.mul_mod_mod, huInv, Nat.mul_one] at hmul
    exact hmul
  · let j := q₁ - ((q₀ * 2 ^ k) * uInv) % q₁
    have hlt_q1 : ((q₀ * 2 ^ k) * uInv) % q₁ < q₁ := Nat.mod_lt _ (by omega)
    have hj3 : j ≤ 3 := by omega
    apply hq₁_forb k j hlt hj3
    apply Nat.dvd_of_mod_eq_zero
    have hsum : ((q₀ * 2 ^ k + j * u) * uInv) % q₁ = 0 := by
      rw [Nat.add_mul, Nat.add_mod]
      have h2 : (j * u * uInv) % q₁ = j % q₁ := by
        rw [Nat.mul_assoc, ← Nat.mul_mod_mod j (u * uInv) q₁, huInv, Nat.mul_one]
      rw [h2, Nat.mod_eq_of_lt (by omega : j < q₁),
          Nat.add_sub_cancel' (by omega : ((q₀ * 2 ^ k) * uInv) % q₁ ≤ q₁), Nat.mod_self]
    have hmul : (((q₀ * 2 ^ k + j * u) * uInv) * u) % q₁ = 0 := by
      rw [← Nat.mod_mul_mod, hsum, Nat.zero_mul, Nat.zero_mod]
    rw [Nat.mul_assoc, Nat.mul_comm uInv u, ← Nat.mul_mod_mod, huInv, Nat.mul_one] at hmul
    exact hmul

-- TOP-LEVEL PART B THEOREM: No single ⟨2⟩-coset dirty set for u = 105 * p (all primes p > 19, zero exceptions!)
theorem partB_no_single_coset_105p {p d₀ : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hgt : p > 19)
    (hg : ValidColoring (105 * p) g)
    (hd₀ : IsUnit (105 * p) d₀)
    (hiff : ∀ x : Nat, IsUnit (105 * p) x → (g x = false ↔ TwoCoset (105 * p) d₀ x)) :
    False := by
  let u := 105 * p
  have hp_ge23 : p ≥ 23 := by
    by_cases h1 : p = 20
    · subst h1; have := hp.2 2 (by decide); omega
    · by_cases h2 : p = 21
      · subst h2; have := hp.2 3 (by decide); omega
      · by_cases h3 : p = 22
        · subst h3; have := hp.2 2 (by decide); omega
        · omega
  have hu_ge : u ≥ 2415 := by omega
  have hodd : u % 2 = 1 := by
    by_cases he : u % 2 = 0
    · have h2p : 2 ∣ p :=
        Nat.Coprime.dvd_of_dvd_mul_left (coprime_two_of_odd (by decide)) (Nat.dvd_of_mod_eq_zero he)
      rcases hp.2 2 h2p with h | h <;> omega
    · omega
  have hcop_u_q : ∀ q : Nat, q ∈ [11, 13, 17, 19] → Nat.Coprime u q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hc105 : Nat.Coprime 105 q := by
      rcases hq with rfl | rfl | rfl | rfl <;> decide
    have hcp : Nat.Coprime p q := by
      rcases hq with rfl | rfl | rfl | rfl <;>
        exact (prime_coprime_of_lt hp (by omega) (by omega)).symm
    exact Nat.Coprime.mul_left hc105 hcp
  have hq_unit : ∀ q : Nat, q ∈ [11, 13, 17, 19] → IsUnit u q := by
    intro q hq
    have hbd : 1 ≤ q ∧ q < u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> omega
    exact ⟨hbd.1, hbd.2, (hcop_u_q q hq).symm⟩
  by_cases d11 : g 11 = false
  · have hK : TwoCoset u d₀ 11 := (hiff 11 (hq_unit 11 (by simp))).mp d11
    exact pb_elim_q0_direct hp hgt hg hd₀ hiff (hq_unit 11 (by simp))
      (hq_unit 13 (by simp)) (by omega) (by omega) hK
      (fun k => (pb_q0_coset_avoids k).1)
      (fun k => (pb_two_pow_avoids_11_13_17_19 k).2.1)
      (fun r hr1 hr2 => by
        rcases pb_no_survive_13 ⟨r, hr2⟩ hr1 with ⟨k, hk⟩
        have hlt : 11 * 2 ^ k.val < 105 * p := by
          have : 2 ^ k.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact ⟨k.val, by omega, hlt, hk⟩)
  · by_cases d13 : g 13 = false
    · have hK : TwoCoset u d₀ 13 := (hiff 13 (hq_unit 13 (by simp))).mp d13
      exact pb_elim_q0_direct hp hgt hg hd₀ hiff (hq_unit 13 (by simp))
        (hq_unit 11 (by simp)) (by omega) (by omega) hK
        (fun k => (pb_q0_coset_avoids k).2.1)
        (fun k => (pb_two_pow_avoids_11_13_17_19 k).1)
        (fun r hr1 hr2 => by
          rcases pb_no_survive_11 ⟨r, hr2⟩ hr1 with ⟨k, hk⟩
          have hlt : 13 * 2 ^ k.val < 105 * p := by
            have : 2 ^ k.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          exact ⟨k.val, by omega, hlt, hk⟩)
    · by_cases d17 : g 17 = false
      · have hK : TwoCoset u d₀ 17 := (hiff 17 (hq_unit 17 (by simp))).mp d17
        exact pb_elim_q0_direct hp hgt hg hd₀ hiff (hq_unit 17 (by simp))
          (hq_unit 11 (by simp)) (by omega) (by omega) hK
          (fun k => (pb_q0_coset_avoids k).2.2.1)
          (fun k => (pb_two_pow_avoids_11_13_17_19 k).1)
          (fun r hr1 hr2 => by
            rcases pb_no_survive_11 ⟨r, hr2⟩ hr1 with ⟨k, hk⟩
            have hlt : 17 * 2 ^ k.val < 105 * p := by
              have : 2 ^ k.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            exact ⟨k.val, by omega, hlt, hk⟩)
      · by_cases d19 : g 19 = false
        · have hK : TwoCoset u d₀ 19 := (hiff 19 (hq_unit 19 (by simp))).mp d19
          exact pb_elim_q0_direct hp hgt hg hd₀ hiff (hq_unit 19 (by simp))
            (hq_unit 11 (by simp)) (by omega) (by omega) hK
            (fun k => (pb_q0_coset_avoids k).2.2.2)
            (fun k => (pb_two_pow_avoids_11_13_17_19 k).1)
            (fun r hr1 hr2 => by
              rcases pb_no_survive_11 ⟨r, hr2⟩ hr1 with ⟨k, hk⟩
              have hlt : 19 * 2 ^ k.val < 105 * p := by
                have : 2 ^ k.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              exact ⟨k.val, by omega, hlt, hk⟩)
        · have hclean_q : ∀ q ∈ [11, 13, 17, 19], g q = true := by
            intro q hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · cases h : g 11 <;> simp_all
            · cases h : g 13 <;> simp_all
            · cases h : g 17 <;> simp_all
            · cases h : g 19 <;> simp_all
          let K : Nat → Prop := fun x => IsUnit u x ∧ TwoCoset u d₀ x
          have hinvK : ∀ x : Nat, K x → K ((2 * x) % u) := by
            rintro x ⟨hxu, k, hxk⟩
            have h2u : IsUnit u 2 := ⟨by omega, by omega, coprime_two_of_odd hodd⟩
            refine ⟨isUnit_mul_mod h2u hxu, k + 1, ?_⟩
            rw [hxk, Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2,
                ← Nat.mul_assoc 2 d₀ (2 ^ k), Nat.mul_comm 2 d₀, Nat.mul_assoc]
          have hcop_d₀ : Nat.Coprime d₀ 105 := ((coprime_mul_right_iff d₀ 105 p).mp hd₀.2.2).1
          have hdvd105 : 105 ∣ u := ⟨p, rfl⟩
          have hforb : SatisfiesQForbidden u K [11, 13, 17, 19] := by
            intro q hq x ⟨hxu, kx, hkx⟩ j hj ⟨y, hy⟩
            have hx_false : g x = false := (hiff x hxu).mpr ⟨kx, hkx⟩
            have hq_ge11 : q ≥ 11 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl <;> omega
            have hq_lt105 : q < 105 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl <;> omega
            have hy_pos : 1 ≤ y := by
              by_cases hz : y = 0; · rw [hz, Nat.mul_zero] at hy; have := hxu.1; omega
              · omega
            have hy_lt : y < u := by
              have hj_mul : j * u ≤ 3 * u := Nat.mul_le_mul_right u hj
              have : q * y < 4 * u := by rw [← hy]; have := hxu.2.1; omega
              have : 11 * y ≤ q * y := Nat.mul_le_mul_right y hq_ge11
              omega
            have hy_cop : Nat.Coprime y u := by
              have hsum_cop : Nat.Coprime (x + j * u) u := by
                rw [← coprime_mod_left (x + j * u) u, Nat.add_mul_mod_self_right, coprime_mod_left]
                exact hxu.2.2
              rw [hy] at hsum_cop
              exact coprime_of_mul_coprime_right q y u hsum_cop
            have hy_u : IsUnit u y := ⟨hy_pos, hy_lt, hy_cop⟩
            have hy_false : g y = false := by
              rcases Bool.eq_false_or_eq_true (g y) with hyc | hyf
              · exfalso
                have hj_mul : j * u ≤ 3 * u := Nat.mul_le_mul_right u hj
                have hmul_c : g (q * y) = true :=
                  hg.mul_clean q y (by omega) hy_pos (by rw [← hy]; have := hxu.2.1; omega) (hclean_q q hq) hyc
                rw [← hy] at hmul_c
                have hp_mod := period_mod hg (n := x + j * u) (by have := hxu.1; omega) (by have := hxu.2.1; omega)
                  (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxu.2.1]; exact hxu.1)
                rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxu.2.1, hmul_c] at hp_mod
                rw [hp_mod] at hx_false; cases hx_false
              · exact hyf
            rcases (hiff y hy_u).mp hy_false with ⟨ky, hky⟩
            have hmod_eq : (d₀ * 2 ^ kx) % u = (q * ((d₀ * 2 ^ ky) % u)) % u := by
              rw [← hkx, ← hky, ← hy, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxu.2.1]
            rcases q_in_pow2_mod105_of_coset hcop_d₀ hdvd105 hmod_eq with ⟨m, hm⟩
            rw [Nat.mod_eq_of_lt hq_lt105] at hm
            have hav := pb_two_pow_avoids_11_13_17_19 m
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · exact hav.1 hm
            · exact hav.2.1 hm
            · exact hav.2.2.1 hm
            · exact hav.2.2.2 hm
          exact partB_G11_13_17_19_impossible (by omega) hodd hcop_u_q
            ⟨d₀, hd₀, 0, by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hd₀.2.1]⟩
            (fun _ hx => hx.1) hinvK hforb

-- Part D shared prefix theorem: [13, 17, 19, 23] -> HubOrbit GD_c4
private theorem partD_prefix_c4_hubOrbit {u T x0 : Nat} {K : Nat → Prop}
    (hu : u ≥ 3) (hT : T ≥ 1) (h2T : 2 ^ T % u = 1)
    (hcop : ∀ q ∈ [13, 17, 19, 23], Nat.Coprime u q)
    (hx0 : IsUnit u x0) (hx0K : K x0)
    (hinv : ∀ x : Nat, K x → K ((2 * x) % u))
    (hforb : ∀ q ∈ [13, 17, 19, 23], ∀ x : Nat, K x → ∀ j : Nat, j ≤ 3 → ¬ (q ∣ (x + j * u))) :
    HubOrbit GD_c4 (makeBit u T x0) := by
  have mkRq : ∀ q ∈ [13, 17, 19, 23], q ≥ 5 →
      ∃ rq : Int → Nat, (∀ t : Int, 1 ≤ rq t ∧ rq t ≤ q - 4) ∧
        (∀ t : Int, rq (t + 1) = (2 * rq t + (if makeBit u T x0 t then q - 1 else 0)) % q) :=
    fun q hq hq5 => makeOrbit_rq_props hu hT h2T hq5 (hcop q hq) hx0 hx0K hinv (hforb q hq)
  rcases mkRq 13 (by simp) (by omega) with ⟨r13, h13b, h13s⟩
  rcases mkRq 17 (by simp) (by omega) with ⟨r17, h17b, h17s⟩
  rcases mkRq 19 (by simp) (by omega) with ⟨r19, h19b, h19s⟩
  rcases mkRq 23 (by simp) (by omega) with ⟨r23, h23b, h23s⟩
  have h0 : HubOrbit G0 (makeBit u T x0) := hubOrbit_base _
  have h1 : HubOrbit GD_p1 (makeBit u T x0) :=
    lift_peel_direct (by omega) (by decide) (by decide) (by rfl) pd_s0_peel_ok pd_s0_lift_ok h13b h13s h0
  have h2 : HubOrbit GD_p2 (makeBit u T x0) :=
    lift_peel_direct (by omega) (by decide) (by decide) pd_s1_prev_inout pd_s1_peel_ok pd_s1_lift_ok h17b h17s h1
  have h3 : HubOrbit GD_p3 (makeBit u T x0) :=
    lift_peel_direct (by omega) (by decide) (by decide) pd_s2_prev_inout pd_s2_peel_ok pd_s2_lift_ok h19b h19s h2
  have h3c : HubOrbit GD_c3 (makeBit u T x0) :=
    contract_hub_graph_clean (by decide) pd_ct2_prev_inout pd_ct2_contract_ok h3
  have h4 : HubOrbit GD_p4 (makeBit u T x0) :=
    lift_peel_direct (by omega) (by decide) (by decide) pd_s3_prev_inout pd_s3_peel_ok pd_s3_lift_ok h23b h23s h3c
  exact contract_hub_graph_clean (by decide) pd_ct3_prev_inout pd_ct3_contract_ok h4

private theorem mem_prefix_of_mem_ext {q q5 : Nat} (hq : q ∈ [13, 17, 19, 23]) :
    q ∈ [13, 17, 19, 23, q5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
  rcases hq with rfl | rfl | rfl | rfl <;> simp

-- Part D: Q_{1, alt37} = (13, 17, 19, 23, 37) — 22 states, 4 cycles, D_cyc = {1, 3}
theorem partD_Q1_alt37_core_stats :
    GD_final_37.numHubs = 4 ∧ expandedCoreSize GD_final_37 = 22 :=
  ⟨rfl, pd_cyc_37_expanded_eq⟩

theorem partD_Q1_alt37_zero_entropy {u : Nat} {K : Nat → Prop}
    (hu : u ≥ 3) (hodd : u % 2 = 1)
    (hcop : ∀ q ∈ [13, 17, 19, 23, 37], Nat.Coprime u q)
    (hnonempty : ∃ x₀ : Nat, K x₀)
    (hunit : ∀ x : Nat, K x → IsUnit u x)
    (hinv : ∀ x : Nat, K x → K ((2 * x) % u))
    (hforb : SatisfiesQForbidden u K [13, 17, 19, 23, 37]) :
    u ∣ 1 ∨ u ∣ 3 := by
  rcases hnonempty with ⟨x0, hx0K⟩
  have hx0 : IsUnit u x0 := hunit x0 hx0K
  rcases exists_pow_mod_eq_one (by omega : u ≥ 2) (coprime_two_of_odd hodd) with ⟨T, hT, h2T⟩
  have ⟨hunits, hper, hstep⟩ := makeOrbit_props hu hT h2T hx0
  have hc4 := partD_prefix_c4_hubOrbit hu hT h2T
    (fun q hq => hcop q (mem_prefix_of_mem_ext hq)) hx0 hx0K hinv
    (fun q hq => hforb q (mem_prefix_of_mem_ext hq))
  rcases makeOrbit_rq_props hu hT h2T (by omega : 37 ≥ 5) (hcop 37 (by simp)) hx0 hx0K hinv (hforb 37 (by simp))
    with ⟨r37, h37b, h37s⟩
  have hfin : HubOrbit GD_final_37 (makeBit u T x0) :=
    lift_peel_direct (by omega) (by decide) (by decide) pd_q37_prev_inout pd_q37_peel_ok pd_q37_lift_ok h37b h37s hc4
  rcases final_cycles_periodic_bits (by decide) pd_cyc_37_cycles_ok hfin with ⟨t0, L0, W, d, hL0, hdmem, hd, hbits⟩
  have hdu : u ∣ d := periodic_bit_denom_coprime hu hT hper hstep (fun t => (hunits t).2.2) hL0 hd hbits
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
  rcases hdmem with rfl | rfl
  · left; exact hdu
  · right; exact hdu

theorem partD_Q1_alt37_no_solution_gt_3 {u : Nat} {K : Nat → Prop}
    (hu : u > 3) (hodd : u % 2 = 1)
    (hcop : ∀ q ∈ [13, 17, 19, 23, 37], Nat.Coprime u q)
    (hnonempty : ∃ x₀ : Nat, K x₀)
    (hunit : ∀ x : Nat, K x → IsUnit u x)
    (hinv : ∀ x : Nat, K x → K ((2 * x) % u))
    (hforb : SatisfiesQForbidden u K [13, 17, 19, 23, 37]) :
    False := by
  rcases partD_Q1_alt37_zero_entropy (by omega) hodd hcop hnonempty hunit hinv hforb with h1 | h3
  · have := Nat.le_of_dvd (by omega) h1; omega
  · have := Nat.le_of_dvd (by omega) h3; omega

-- Part D: Subcritical (13, 17, 19, 23, 53) — 154 states, 8 cycles, D_cyc = {1, 3, 15, 63}
theorem partD_subcrit53_core_stats :
    GD_final_53.numHubs = 19 ∧ expandedCoreSize GD_final_53 = 154 :=
  ⟨rfl, pd_cyc_53_expanded_eq⟩

theorem partD_subcrit53_zero_entropy {u : Nat} {K : Nat → Prop}
    (hu : u ≥ 3) (hodd : u % 2 = 1)
    (hcop : ∀ q ∈ [13, 17, 19, 23, 53], Nat.Coprime u q)
    (hnonempty : ∃ x₀ : Nat, K x₀)
    (hunit : ∀ x : Nat, K x → IsUnit u x)
    (hinv : ∀ x : Nat, K x → K ((2 * x) % u))
    (hforb : SatisfiesQForbidden u K [13, 17, 19, 23, 53]) :
    u ∣ 1 ∨ u ∣ 3 ∨ u ∣ 15 ∨ u ∣ 63 := by
  rcases hnonempty with ⟨x0, hx0K⟩
  have hx0 : IsUnit u x0 := hunit x0 hx0K
  rcases exists_pow_mod_eq_one (by omega : u ≥ 2) (coprime_two_of_odd hodd) with ⟨T, hT, h2T⟩
  have ⟨hunits, hper, hstep⟩ := makeOrbit_props hu hT h2T hx0
  have hc4 := partD_prefix_c4_hubOrbit hu hT h2T
    (fun q hq => hcop q (mem_prefix_of_mem_ext hq)) hx0 hx0K hinv
    (fun q hq => hforb q (mem_prefix_of_mem_ext hq))
  rcases makeOrbit_rq_props hu hT h2T (by omega : 53 ≥ 5) (hcop 53 (by simp)) hx0 hx0K hinv (hforb 53 (by simp))
    with ⟨r53, h53b, h53s⟩
  have hfin : HubOrbit GD_final_53 (makeBit u T x0) :=
    lift_peel_direct (by omega) (by decide) (by decide) pd_q37_prev_inout pd_q53_peel_ok pd_q53_lift_ok h53b h53s hc4
  rcases final_cycles_periodic_bits (by decide) pd_cyc_53_cycles_ok hfin with ⟨t0, L0, W, d, hL0, hdmem, hd, hbits⟩
  have hdu : u ∣ d := periodic_bit_denom_coprime hu hT hper hstep (fun t => (hunits t).2.2) hL0 hd hbits
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
  rcases hdmem with rfl | rfl | rfl | rfl
  · exact Or.inl hdu
  · exact Or.inr (Or.inl hdu)
  · exact Or.inr (Or.inr (Or.inl hdu))
  · exact Or.inr (Or.inr (Or.inr hdu))

theorem partD_subcrit53_no_solution_gt_63 {u : Nat} {K : Nat → Prop}
    (hu : u > 63) (hodd : u % 2 = 1)
    (hcop : ∀ q ∈ [13, 17, 19, 23, 53], Nat.Coprime u q)
    (hnonempty : ∃ x₀ : Nat, K x₀)
    (hunit : ∀ x : Nat, K x → IsUnit u x)
    (hinv : ∀ x : Nat, K x → K ((2 * x) % u))
    (hforb : SatisfiesQForbidden u K [13, 17, 19, 23, 53]) :
    False := by
  rcases partD_subcrit53_zero_entropy (by omega) hodd hcop hnonempty hunit hinv hforb with h | h | h | h
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; omega

-- ============================================================================
-- Section 6: #print axioms Audit of All Top-Level Theorems
-- ============================================================================

#print axioms partA_five_cand_mod105_cover
#print axioms partA_six_cand_mod105_cover
#print axioms partA_coset_rep_le_3p_sub_2
#print axioms partA_full_kernel_absorb_140
#print axioms partA_HasColdStart105_130
#print axioms partA_six_cand_coset_rep_bound
#print axioms partA_six_cand_absorb_168
#print axioms partB_G11_13_17_19_impossible
#print axioms partB_no_single_coset_105p
#print axioms partC_extremal_coset_kill
#print axioms partC_extremal_coset_kill_direct
#print axioms partC_j0_redundancy
#print axioms partD_Q1_alt37_core_stats
#print axioms partD_Q1_alt37_zero_entropy
#print axioms partD_Q1_alt37_no_solution_gt_3
#print axioms partD_subcrit53_core_stats
#print axioms partD_subcrit53_zero_entropy
#print axioms partD_subcrit53_no_solution_gt_63
