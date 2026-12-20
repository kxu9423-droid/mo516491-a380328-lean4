/-!
# CoupledAutomatonClosure.lean
Pure Lean 4.36.0 core formalization (zero `import`, zero `native_decide`, zero `sorry`)
of the coupled doubling automaton closure for MathOverflow #516491 (OEIS A380328):
- Block 1: `t2_preserves_dirty`, `not_all_eps_one`, `mod_q_safe_state_and_step`
- Block 2: `no_dirty_of_not_dvd_3`, `no_dirty_of_not_dvd_5`, `no_dirty_of_not_dvd_7`,
           `not_dvd_3_pmin_bound`, `not_dvd_5_pmin_bound`, `not_dvd_7_pmin_bound`,
           `not_dvd_105_pmin_bound`
- Block 3: `no_dirty_of_coprime_46189` (12,285-state pure-core `outRank` certificate for `G_{11,13,17,19}`)
- Block 4: `u105p_pmin_le_four_elevenths`
-/

namespace CoupledAutomatonClosure

/-! ## Section 1: Core Definitions -/

/-- Primality predicate in pure Lean 4 core. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Valid coloring on `[1, 4u)` for odd `u ≥ 3` with minimum dirty threshold `p_min`. -/
structure IsValidColoring (u : Nat) (g : Nat → Bool) (p_min : Nat) : Prop where
  u_ge_3 : 3 ≤ u
  u_odd : u % 2 = 1
  periodic : ∀ n, g (n + u) = g n
  mult_window : ∀ a b, 1 ≤ a → 1 ≤ b → a * b < 4 * u →
    Nat.gcd a u = 1 → Nat.gcd b u = 1 → g (a * b) = (g a && g b)
  clean_below : ∀ n, 1 ≤ n → n < p_min → Nat.gcd n u = 1 → g n = true
  exists_dirty : ∃ x, 1 ≤ x ∧ x < u ∧ Nat.gcd x u = 1 ∧ g x = false

/-- Doubling map on `[1, u)`. -/
def T2 (u x : Nat) : Nat :=
  if 2 * x < u then 2 * x else 2 * x - u

/-- Iterated doubling map `T2^k(u, x)`. -/
def iterT2 (u : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => T2 u (iterT2 u k x)

/-- Bounded-search modular inverse of `r` modulo `q`. -/
def modInv (q r : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => if (r * (k + 1)) % q == 1 then k + 1 else go k
  go q

/-- Projection `s_q(u, x) := (x * u^{-1}) % q`. -/
def sProj (q u x : Nat) : Nat :=
  (x * modInv q (u % q)) % q

/-! ## Section 2: Self-Contained Arithmetic & Coprimality Helpers -/

private theorem gcd_add_mul_right (x j u : Nat) :
    Nat.gcd (x + j * u) u = Nat.gcd x u := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : x + (j + 1) * u = (x + j * u) + u := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [h1, Nat.gcd_add_self_left, ih]

private theorem gcd_sub_right {a u : Nat} (h : u ≤ a) :
    Nat.gcd (a - u) u = Nat.gcd a u := by
  have h1 : (a - u) + u = a := by omega
  calc
    Nat.gcd (a - u) u = Nat.gcd ((a - u) + u) u := (Nat.gcd_add_self_left u (a - u)).symm
    _ = Nat.gcd a u := by rw [h1]

private theorem gcd_two_of_odd {u : Nat} (hodd : u % 2 = 1) :
    Nat.gcd 2 u = 1 := by
  have hdvd : Nat.gcd 2 u ∣ 2 := Nat.gcd_dvd_left 2 u
  have hdvd_u : Nat.gcd 2 u ∣ u := Nat.gcd_dvd_right 2 u
  have hle : Nat.gcd 2 u ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < Nat.gcd 2 u := Nat.gcd_pos_of_pos_left u (by decide)
  have hne2 : Nat.gcd 2 u ≠ 2 := by
    intro h2
    rw [h2] at hdvd_u
    rcases hdvd_u with ⟨k, hk⟩
    omega
  omega

/-- Extended Euclidean algorithm producing `(x, y : Int)` with `a * x + b * y = gcd a b`. -/
private def egcd (a b : Nat) : Int × Int :=
  match b with
  | 0 => (1, 0)
  | b' + 1 =>
    let (x', y') := egcd (b' + 1) (a % (b' + 1))
    (y', x' - ((a / (b' + 1) : Nat) : Int) * y')
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b')

private theorem egcd_spec (a b : Nat) :
    (a : Int) * (egcd a b).1 + (b : Int) * (egcd a b).2 = (Nat.gcd a b : Int) := by
  match b with
  | 0 =>
    unfold egcd
    simp
  | b' + 1 =>
    have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
    have ih := egcd_spec (b' + 1) (a % (b' + 1))
    have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    have hdiv : (a : Int) = ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) +
        ((a % (b' + 1) : Nat) : Int) := by
      have hn : (b' + 1) * (a / (b' + 1)) + a % (b' + 1) = a := Nat.div_add_mod a (b' + 1)
      have hi : (((b' + 1) * (a / (b' + 1)) + a % (b' + 1) : Nat) : Int) = (a : Int) :=
        congrArg Int.ofNat hn
      rw [Int.natCast_add, Int.natCast_mul] at hi
      exact hi.symm
    have hegcd : egcd a (b' + 1) = ((egcd (b' + 1) (a % (b' + 1))).2,
        (egcd (b' + 1) (a % (b' + 1))).1 -
          ((a / (b' + 1) : Nat) : Int) * (egcd (b' + 1) (a % (b' + 1))).2) := by
      conv => lhs; unfold egcd
    rw [hegcd, hgcd]
    dsimp only
    calc
      (a : Int) * (egcd (b' + 1) (a % (b' + 1))).2 +
          ((b' + 1 : Nat) : Int) * ((egcd (b' + 1) (a % (b' + 1))).1 -
            ((a / (b' + 1) : Nat) : Int) * (egcd (b' + 1) (a % (b' + 1))).2)
        = (((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) +
            ((a % (b' + 1) : Nat) : Int)) * (egcd (b' + 1) (a % (b' + 1))).2 +
          ((b' + 1 : Nat) : Int) * ((egcd (b' + 1) (a % (b' + 1))).1 -
            ((a / (b' + 1) : Nat) : Int) * (egcd (b' + 1) (a % (b' + 1))).2) := by
            rw [← hdiv]
      _ = ((b' + 1 : Nat) : Int) * (egcd (b' + 1) (a % (b' + 1))).1 +
          ((a % (b' + 1) : Nat) : Int) * (egcd (b' + 1) (a % (b' + 1))).2 := by
            rw [Int.add_mul, Int.mul_sub, Int.mul_assoc]
            omega
      _ = (Nat.gcd (b' + 1) (a % (b' + 1)) : Int) := ih
termination_by b

private theorem dvd_of_dvd_mul_left_coprime {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  rcases hdvd with ⟨k, hk⟩
  have hbez := egcd_spec a b
  rw [hcop] at hbez
  let x := (egcd a b).1
  let y := (egcd a b).2
  have h1 : (a : Int) * x + (b : Int) * y = 1 := hbez
  have h2 : (c : Int) = (a : Int) * (x * (c : Int) + (k : Int) * y) := by
    have hkc : (b : Int) * (c : Int) = (a : Int) * (k : Int) := by
      have : ((b * c : Nat) : Int) = ((a * k : Nat) : Int) := congrArg Int.ofNat hk
      simpa [Int.natCast_mul] using this
    calc
      (c : Int) = ((a : Int) * x + (b : Int) * y) * (c : Int) := by rw [h1, Int.one_mul]
      _ = (a : Int) * x * (c : Int) + (b : Int) * (c : Int) * y := by
            rw [Int.add_mul]
            have : (b : Int) * y * (c : Int) = (b : Int) * (c : Int) * y := by
              rw [Int.mul_assoc, Int.mul_comm y (c : Int), ← Int.mul_assoc]
            rw [this]
      _ = (a : Int) * x * (c : Int) + (a : Int) * (k : Int) * y := by rw [hkc]
      _ = (a : Int) * (x * (c : Int) + (k : Int) * y) := by
            rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  have hdvd_int : (a : Int) ∣ (c : Int) := ⟨x * (c : Int) + (k : Int) * y, h2⟩
  exact Int.ofNat_dvd.mp hdvd_int

private theorem gcd_mul_left_eq_one {a b u : Nat}
    (ha : Nat.gcd a u = 1) (hb : Nat.gcd b u = 1) : Nat.gcd (a * b) u = 1 := by
  have hd_ab : Nat.gcd (a * b) u ∣ a * b := Nat.gcd_dvd_left (a * b) u
  have hd_u : Nat.gcd (a * b) u ∣ u := Nat.gcd_dvd_right (a * b) u
  have hcop_a : Nat.gcd (Nat.gcd (a * b) u) a = 1 := by
    have h1 : Nat.gcd (Nat.gcd (a * b) u) a ∣ a := Nat.gcd_dvd_right _ _
    have h2 : Nat.gcd (Nat.gcd (a * b) u) a ∣ u := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd_u
    have h3 : Nat.gcd (Nat.gcd (a * b) u) a ∣ Nat.gcd a u := Nat.dvd_gcd h1 h2
    rw [ha] at h3
    exact Nat.dvd_one.mp h3
  have hd_b : Nat.gcd (a * b) u ∣ b := dvd_of_dvd_mul_left_coprime hcop_a hd_ab
  have h4 : Nat.gcd (a * b) u ∣ Nat.gcd b u := Nat.dvd_gcd hd_b hd_u
  rw [hb] at h4
  exact Nat.dvd_one.mp h4

private theorem gcd_of_mul_eq_one_right {a b u : Nat}
    (h : Nat.gcd (a * b) u = 1) : Nat.gcd b u = 1 := by
  have h1 : Nat.gcd b u ∣ a * b := Nat.dvd_trans (Nat.gcd_dvd_left b u) (Nat.dvd_mul_left b a)
  have h2 : Nat.gcd b u ∣ u := Nat.gcd_dvd_right b u
  have h3 : Nat.gcd b u ∣ Nat.gcd (a * b) u := Nat.dvd_gcd h1 h2
  rw [h] at h3
  exact Nat.dvd_one.mp h3

private theorem modInv_go_spec (q r : Nat) :
    ∀ k, (∃ m, 1 ≤ m ∧ m ≤ k ∧ (r * m) % q = 1) →
      (r * modInv.go q r k) % q = 1 := by
  intro k
  induction k with
  | zero =>
    intro ⟨m, hm1, hm0, _⟩
    omega
  | succ k ih =>
    intro ⟨m, hm1, hmk, hrm⟩
    unfold modInv.go
    by_cases htop : (r * (k + 1)) % q == 1
    · simp [htop]
      exact eq_of_beq htop
    · simp [htop]
      apply ih
      refine ⟨m, hm1, ?_, hrm⟩
      have hne : m ≠ k + 1 := by
        intro heq
        subst heq
        exact htop (beq_iff_eq.mpr hrm)
      omega

private theorem modInv_spec {q u : Nat} (hq : 2 ≤ q) (hcop : Nat.gcd q u = 1) :
    (u * modInv q (u % q)) % q = 1 := by
  have hcop' : Nat.gcd (u % q) q = 1 := by
    rw [Nat.gcd_comm]
    have : Nat.gcd q (u % q) = Nat.gcd q u := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    rw [this, hcop]
  have hbez := egcd_spec (u % q) q
  rw [hcop'] at hbez
  let x := (egcd (u % q) q).1
  let y := (egcd (u % q) q).2
  have hqpos : (0 : Int) < (q : Int) := by omega
  let mInt : Int := x % (q : Int)
  have hm_nonneg : 0 ≤ mInt := Int.emod_nonneg x (by omega)
  have hm_lt : mInt < (q : Int) := Int.emod_lt_of_pos x hqpos
  let m : Nat := mInt.toNat
  have hm_eq : (m : Int) = mInt := Int.toNat_of_nonneg hm_nonneg
  have hmod1 : ((u % q) * m) % q = 1 := by
    have h1 : (((u % q : Nat) : Int) * mInt) % (q : Int) = (1 : Int) % (q : Int) := by
      calc
        (((u % q : Nat) : Int) * mInt) % (q : Int)
          = (((u % q : Nat) : Int) * (x % (q : Int))) % (q : Int) := rfl
        _ = (((u % q : Nat) : Int) * x) % (q : Int) := by
              rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        _ = (((u % q : Nat) : Int) * x + (q : Int) * y) % (q : Int) := by
              rw [Int.add_mul_emod_self_left]
        _ = (1 : Int) % (q : Int) := by rw [hbez]; rfl
    have h2 : ((((u % q) * m) % q : Nat) : Int) = ((1 % q : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_mul, hm_eq, Int.natCast_emod]
      exact h1
    have h3 : ((u % q) * m) % q = 1 % q := Int.ofNat.inj h2
    have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h3, h1mod]
  have hm1 : 1 ≤ m := by
    apply Classical.byContradiction
    intro h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hmod1
    simp at hmod1
  have hmq : m ≤ q := by omega
  have hgo : ((u % q) * modInv q (u % q)) % q = 1 := by
    unfold modInv
    exact modInv_go_spec q (u % q) q ⟨m, hm1, hmq, hmod1⟩
  calc
    (u * modInv q (u % q)) % q
      = ((u % q) * (modInv q (u % q) % q)) % q := Nat.mul_mod u _ q
    _ = ((u % q % q) * (modInv q (u % q) % q)) % q := by rw [Nat.mod_mod]
    _ = ((u % q) * modInv q (u % q)) % q := (Nat.mul_mod (u % q) _ q).symm
    _ = 1 := hgo

private theorem periodic_mul {u : Nat} {g : Nat → Bool}
    (hper : ∀ n, g (n + u) = g n) (x j : Nat) :
    g (x + j * u) = g x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : x + (j + 1) * u = (x + j * u) + u := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [h1, hper, ih]

private theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hd := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  rcases hd with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_right p a

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (dvd_of_dvd_mul_left_coprime (prime_coprime_of_not_dvd hp ha) h)

/-! ## Section 3: Block 1 — Universal Doubling Projection & Safe-State Lemma -/

/-- Block 1.1: For `p_min ≥ 3`, `T2 u` maps dirty elements in `[1, u)` to dirty elements in `[1, u)`. -/
theorem t2_preserves_dirty {u p_min x : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min) (hp : 3 ≤ p_min)
    (hx1 : 1 ≤ x) (hxu : x < u) (hcop : Nat.gcd x u = 1) (hdirty : g x = false) :
    1 ≤ T2 u x ∧ T2 u x < u ∧ Nat.gcd (T2 u x) u = 1 ∧ g (T2 u x) = false := by
  have hcop2 : Nat.gcd 2 u = 1 := gcd_two_of_odd h.u_odd
  have hg2 : g 2 = true := h.clean_below 2 (by decide) (by omega) hcop2
  have hg2x : g (2 * x) = false := by
    have hmul := h.mult_window 2 x (by decide) hx1 (by omega) hcop2 hcop
    rw [hg2, hdirty] at hmul
    exact hmul
  have hcop2x : Nat.gcd (2 * x) u = 1 := gcd_mul_left_eq_one hcop2 hcop
  unfold T2
  split
  · next hlt =>
    exact ⟨by omega, hlt, hcop2x, hg2x⟩
  · next hge =>
    have hle : u ≤ 2 * x := by omega
    have hge1 : 1 ≤ 2 * x - u := by
      apply Classical.byContradiction
      intro h0
      have heq : 2 * x = u := by omega
      have : u % 2 = 0 := by omega
      have := h.u_odd
      omega
    have hlt : 2 * x - u < u := by omega
    have hcop' : Nat.gcd (2 * x - u) u = 1 := by
      rw [gcd_sub_right hle, hcop2x]
    have hg' : g (2 * x - u) = false := by
      have hper := h.periodic (2 * x - u)
      have hadd : (2 * x - u) + u = 2 * x := by omega
      rw [hadd, hg2x] at hper
      exact hper.symm
    exact ⟨hge1, hlt, hcop', hg'⟩

private theorem iterT2_preserves_dirty {u p_min x : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min) (hp : 3 ≤ p_min)
    (hx1 : 1 ≤ x) (hxu : x < u) (hcop : Nat.gcd x u = 1) (hdirty : g x = false) :
    ∀ k, 1 ≤ iterT2 u k x ∧ iterT2 u k x < u ∧
      Nat.gcd (iterT2 u k x) u = 1 ∧ g (iterT2 u k x) = false := by
  intro k
  induction k with
  | zero => exact ⟨hx1, hxu, hcop, hdirty⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    exact t2_preserves_dirty h hp h1 h2 h3 h4

/-- Block 1.2: Positive-integer doubling contradiction: no orbit in `[1, u)` stays in `eps = 1` forever. -/
theorem not_all_eps_one {u x : Nat} (hx1 : 1 ≤ x) (hxu : x < u)
    (hall : ∀ k, u ≤ 2 * iterT2 u k x) : False := by
  have hinv : ∀ k, iterT2 u k x < u ∧ u - iterT2 u k x = 2 ^ k * (u - x) := by
    intro k
    induction k with
    | zero =>
      simp [iterT2, hxu]
    | succ k ih =>
      rcases ih with ⟨hlt, hdiff⟩
      have hge := hall k
      have hstep : iterT2 u (k + 1) x = 2 * iterT2 u k x - u := by
        simp [iterT2, T2]
        omega
      rw [hstep]
      constructor
      · omega
      · rw [Nat.pow_succ]
        have hmul : 2 ^ k * 2 * (u - x) = 2 * (2 ^ k * (u - x)) := by
          rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        rw [hmul, ← hdiff]
        omega
  have hu := (hinv u).2
  have hpow : u < 2 ^ u := lt_two_pow u
  have hdiff_ge : 1 ≤ u - x := by omega
  have hge_pow : 2 ^ u ≤ 2 ^ u * (u - x) := Nat.le_mul_of_pos_right (2 ^ u) hdiff_ge
  omega

/-- Block 1.3: For any `q ≥ 2` with `gcd q u = 1`, `q < p_min`, and `4 * u < q * p_min`,
    every dirty `x ∈ [1, u)` projects into `1 ≤ s_q(u, x)` and `s_q(u, x) + 3 < q`,
    and obeys the exact `eps = 0 / 1` doubling transition (with no `q ∉ H` assumption). -/
theorem mod_q_safe_state_and_step {u p_min q x : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min)
    (hq2 : 2 ≤ q) (hcop_q : Nat.gcd q u = 1)
    (hqp : q < p_min) (h4u : 4 * u < q * p_min)
    (hx1 : 1 ≤ x) (hxu : x < u) (hcop_x : Nat.gcd x u = 1) (hdirty : g x = false) :
    (1 ≤ sProj q u x ∧ sProj q u x + 3 < q) ∧
    (2 * x < u → sProj q u (T2 u x) = (2 * sProj q u x) % q) ∧
    (u ≤ 2 * x → sProj q u (T2 u x) = (2 * sProj q u x + q - 1) % q) := by
  have hinv : (u * modInv q (u % q)) % q = 1 := modInv_spec hq2 hcop_q
  have hgq : g q = true := h.clean_below q (by omega) hqp hcop_q
  -- No j ∈ {0, 1, 2, 3} has q ∣ (x + j * u)
  have hndvd : ∀ j, j ≤ 3 → ¬ (q ∣ x + j * u) := by
    intro j hj ⟨y, hy⟩
    have hy1 : 1 ≤ y := by
      apply Classical.byContradiction
      intro h0
      have hy0 : y = 0 := by omega
      rw [hy0] at hy
      omega
    have hqy_lt : q * y < 4 * u := by
      rw [← hy]
      have : j * u ≤ 3 * u := Nat.mul_le_mul_right u hj
      omega
    have hy_lt : y < p_min := by
      have : q * y < q * p_min := Nat.lt_trans hqy_lt h4u
      exact Nat.lt_of_mul_lt_mul_left this
    have hcop_qy : Nat.gcd (q * y) u = 1 := by
      rw [← hy, gcd_add_mul_right, hcop_x]
    have hcop_y : Nat.gcd y u = 1 := gcd_of_mul_eq_one_right hcop_qy
    have hgy : g y = true := h.clean_below y hy1 hy_lt hcop_y
    have hgqy : g (q * y) = true := by
      rw [h.mult_window q y (by omega) hy1 hqy_lt hcop_q hcop_y, hgq, hgy]
      rfl
    have hgxj : g (x + j * u) = false := by
      rw [periodic_mul h.periodic x j, hdirty]
    rw [hy, hgqy] at hgxj
    cases hgxj
  -- Hence (sProj q u x + j) % q ≠ 0 for j ≤ 3
  have hs_lt : sProj q u x < q := Nat.mod_lt _ (by omega)
  have hs_ne : ∀ j, j ≤ 3 → (sProj q u x + j) % q ≠ 0 := by
    intro j hj hzero
    apply hndvd j hj
    have hmul_mod : ((x + j * u) * modInv q (u % q)) % q = 0 := by
      calc
        ((x + j * u) * modInv q (u % q)) % q
          = (x * modInv q (u % q) + j * (u * modInv q (u % q))) % q := by
              rw [Nat.add_mul, Nat.mul_assoc]
        _ = ((x * modInv q (u % q)) % q + (j * (u * modInv q (u % q))) % q) % q :=
              Nat.add_mod _ _ _
        _ = (sProj q u x + (j % q * ((u * modInv q (u % q)) % q)) % q) % q := by
              unfold sProj
              rw [Nat.mul_mod j (u * modInv q (u % q)) q]
        _ = (sProj q u x + (j % q * 1) % q) % q := by rw [hinv]
        _ = (sProj q u x + j % q) % q := by rw [Nat.mul_one, Nat.mod_mod]
        _ = (sProj q u x + j) % q := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = 0 := hzero
    have hdvd_prod : q ∣ (x + j * u) * modInv q (u % q) := Nat.dvd_of_mod_eq_zero hmul_mod
    have hcop_inv : Nat.gcd q (modInv q (u % q)) = 1 := by
      have hd1 : Nat.gcd q (modInv q (u % q)) ∣ q := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd q (modInv q (u % q)) ∣ modInv q (u % q) := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd q (modInv q (u % q)) ∣ u * modInv q (u % q) :=
        Nat.dvd_trans hd2 (Nat.dvd_mul_left _ u)
      have hdiv_eq : u * modInv q (u % q) = q * (u * modInv q (u % q) / q) + 1 := by
        have := Nat.div_add_mod (u * modInv q (u % q)) q
        rw [hinv] at this
        omega
      have hd4 : Nat.gcd q (modInv q (u % q)) ∣ q * (u * modInv q (u % q) / q) :=
        Nat.dvd_trans hd1 (Nat.dvd_mul_right q _)
      have hd_one : Nat.gcd q (modInv q (u % q)) ∣ 1 := by
        have hsub := (Nat.dvd_add_right hd4).mp (hdiv_eq ▸ hd3)
        exact hsub
      exact Nat.dvd_one.mp hd_one
    rw [Nat.mul_comm] at hdvd_prod
    exact dvd_of_dvd_mul_left_coprime hcop_inv hdvd_prod
  have hsafe : 1 ≤ sProj q u x ∧ sProj q u x + 3 < q := by
    have h0 := hs_ne 0 (by decide)
    have h1 := hs_ne 1 (by decide)
    have h2 := hs_ne 2 (by decide)
    have h3 := hs_ne 3 (by decide)
    have hs0 : sProj q u x ≠ 0 := by
      intro hz
      apply h0
      simp [hz]
    have hlt3 : sProj q u x + 3 < q := by
      apply Classical.byContradiction
      intro hge
      have hcases : sProj q u x + 1 = q ∨ sProj q u x + 2 = q ∨ sProj q u x + 3 = q := by omega
      rcases hcases with hc | hc | hc
      · apply h1; rw [hc, Nat.mod_self]
      · apply h2; rw [hc, Nat.mod_self]
      · apply h3; rw [hc, Nat.mod_self]
    exact ⟨by omega, hlt3⟩
  refine ⟨hsafe, ?_, ?_⟩
  · -- eps = 0: 2 * x < u
    intro hlt
    have ht2 : T2 u x = 2 * x := by simp [T2, hlt]
    rw [ht2]
    unfold sProj
    calc
      (2 * x * modInv q (u % q)) % q
        = (2 * (x * modInv q (u % q))) % q := by rw [Nat.mul_assoc]
      _ = (2 % q * ((x * modInv q (u % q)) % q)) % q := Nat.mul_mod 2 _ q
      _ = (2 * ((x * modInv q (u % q)) % q)) % q := by
            rw [Nat.mul_mod 2 ((x * modInv q (u % q)) % q) q, Nat.mod_mod]
  · -- eps = 1: u ≤ 2 * x
    intro hge
    have ht2 : T2 u x = 2 * x - u := by
      simp [T2]
      omega
    rw [ht2]
    have hadd_eq : (2 * x - u) + u = 2 * x := by omega
    have hcong : (sProj q u (2 * x - u) + 1) % q = (2 * sProj q u x) % q := by
      calc
        (sProj q u (2 * x - u) + 1) % q
          = (((2 * x - u) * modInv q (u % q)) % q + (u * modInv q (u % q)) % q) % q := by
              unfold sProj; rw [hinv]
        _ = ((2 * x - u) * modInv q (u % q) + u * modInv q (u % q)) % q :=
              (Nat.add_mod _ _ q).symm
        _ = (((2 * x - u) + u) * modInv q (u % q)) % q := by rw [← Nat.add_mul]
        _ = (2 * x * modInv q (u % q)) % q := by rw [hadd_eq]
        _ = (2 * (x * modInv q (u % q))) % q := by rw [Nat.mul_assoc]
        _ = (2 % q * ((x * modInv q (u % q)) % q)) % q := Nat.mul_mod 2 _ q
        _ = (2 * sProj q u x) % q := by
              unfold sProj
              rw [Nat.mul_mod 2 ((x * modInv q (u % q)) % q) q, Nat.mod_mod]
    have hlt_lhs : sProj q u (2 * x - u) < q := Nat.mod_lt _ (by omega)
    have hstep_mod :
        ((sProj q u (2 * x - u) + 1) + (q - 1)) % q = (2 * sProj q u x + q - 1) % q := by
      have hL : ((sProj q u (2 * x - u) + 1) + (q - 1)) % q =
          (((sProj q u (2 * x - u) + 1) % q) + (q - 1) % q) % q := Nat.add_mod _ _ q
      have hR : (2 * sProj q u x + q - 1) % q =
          (((2 * sProj q u x) % q) + (q - 1) % q) % q := by
        have hrew : 2 * sProj q u x + q - 1 = 2 * sProj q u x + (q - 1) := by omega
        rw [hrew, Nat.add_mod]
      rw [hL, hR, hcong]
    have hsimp : ((sProj q u (2 * x - u) + 1) + (q - 1)) % q = sProj q u (2 * x - u) := by
      have hrew : (sProj q u (2 * x - u) + 1) + (q - 1) = sProj q u (2 * x - u) + q := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_lhs]
    rw [← hsimp, hstep_mod]

/-! ## Section 4: Block 2 — Single-Prime `q ∈ {3, 5, 7}` Unconditional Zero-Window Closures -/

private theorem gcd_prime_of_not_dvd {q u : Nat} (hq : IsPrime q) (hnd : ¬ (q ∣ u)) :
    Nat.gcd q u = 1 := prime_coprime_of_not_dvd hq hnd

private theorem prime_3 : IsPrime 3 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exact Or.inr rfl

private theorem prime_5 : IsPrime 5 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exact Or.inr rfl

private theorem prime_7 : IsPrime 7 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exact Or.inr rfl

/-- Block 2.1: No valid coloring when `3 ∤ u`, `3 < p_min`, and `4 * u < 3 * p_min`. -/
theorem no_dirty_of_not_dvd_3 {u p_min : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min)
    (hnd : ¬ (3 ∣ u)) (hp : 3 < p_min) (h4u : 4 * u < 3 * p_min) : False := by
  rcases h.exists_dirty with ⟨x, hx1, hxu, hcop, hdirty⟩
  have hstep := mod_q_safe_state_and_step h (by decide) (gcd_prime_of_not_dvd prime_3 hnd)
    hp h4u hx1 hxu hcop hdirty
  omega

/-- Block 2.2: No valid coloring when `5 ∤ u`, `5 < p_min`, and `4 * u < 5 * p_min`. -/
theorem no_dirty_of_not_dvd_5 {u p_min : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min)
    (hnd : ¬ (5 ∣ u)) (hp : 5 < p_min) (h4u : 4 * u < 5 * p_min) : False := by
  have hcop5 : Nat.gcd 5 u = 1 := gcd_prime_of_not_dvd prime_5 hnd
  rcases h.exists_dirty with ⟨x0, hx1, hxu, hcop, hdirty⟩
  have horb := iterT2_preserves_dirty h (by omega) hx1 hxu hcop hdirty
  apply not_all_eps_one hx1 hxu
  intro k
  rcases horb k with ⟨hk1, hku, hkcop, hkdirty⟩
  have hsk := mod_q_safe_state_and_step h (by decide) hcop5 hp h4u hk1 hku hkcop hkdirty
  have hs1 : sProj 5 u (iterT2 u k x0) = 1 := by omega
  apply Classical.byContradiction
  intro hlt
  have hlt' : 2 * iterT2 u k x0 < u := by omega
  have hnext_s : sProj 5 u (T2 u (iterT2 u k x0)) = 2 := by
    rw [hsk.2.1 hlt', hs1]
  rcases t2_preserves_dirty h (by omega) hk1 hku hkcop hkdirty with ⟨hn1, hnu, hncop, hndirty⟩
  have hsn := mod_q_safe_state_and_step h (by decide) hcop5 hp h4u hn1 hnu hncop hndirty
  omega

/-- Block 2.3: No valid coloring when `7 ∤ u`, `7 < p_min`, and `4 * u < 7 * p_min`. -/
theorem no_dirty_of_not_dvd_7 {u p_min : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min)
    (hnd : ¬ (7 ∣ u)) (hp : 7 < p_min) (h4u : 4 * u < 7 * p_min) : False := by
  have hcop7 : Nat.gcd 7 u = 1 := gcd_prime_of_not_dvd prime_7 hnd
  -- Step 1: No dirty element has s_7 = 3
  have hne3 : ∀ y, 1 ≤ y → y < u → Nat.gcd y u = 1 → g y = false → sProj 7 u y ≠ 3 := by
    intro y hy1 hyu hycop hydirty hs3
    have hsy := mod_q_safe_state_and_step h (by decide) hcop7 hp h4u hy1 hyu hycop hydirty
    rcases t2_preserves_dirty h (by omega) hy1 hyu hycop hydirty with ⟨hn1, hnu, hncop, hndirty⟩
    have hsn := mod_q_safe_state_and_step h (by decide) hcop7 hp h4u hn1 hnu hncop hndirty
    by_cases hlt : 2 * y < u
    · have := hsy.2.1 hlt; rw [hs3] at this; omega
    · have := hsy.2.2 (by omega); rw [hs3] at this; omega
  -- Step 2: No dirty element has s_7 = 2
  have hne2 : ∀ y, 1 ≤ y → y < u → Nat.gcd y u = 1 → g y = false → sProj 7 u y ≠ 2 := by
    intro y hy1 hyu hycop hydirty hs2
    have hsy := mod_q_safe_state_and_step h (by decide) hcop7 hp h4u hy1 hyu hycop hydirty
    rcases t2_preserves_dirty h (by omega) hy1 hyu hycop hydirty with ⟨hn1, hnu, hncop, hndirty⟩
    have hsn := mod_q_safe_state_and_step h (by decide) hcop7 hp h4u hn1 hnu hncop hndirty
    by_cases hlt : 2 * y < u
    · have := hsy.2.1 hlt; rw [hs2] at this; omega
    · have h3 := hsy.2.2 (by omega); rw [hs2] at h3
      exact hne3 (T2 u y) hn1 hnu hncop hndirty h3
  -- Step 3: Every dirty element has s_7 = 1, hence forced eps = 1 forever
  rcases h.exists_dirty with ⟨x0, hx1, hxu, hcop, hdirty⟩
  have horb := iterT2_preserves_dirty h (by omega) hx1 hxu hcop hdirty
  apply not_all_eps_one hx1 hxu
  intro k
  rcases horb k with ⟨hk1, hku, hkcop, hkdirty⟩
  have hsk := mod_q_safe_state_and_step h (by decide) hcop7 hp h4u hk1 hku hkcop hkdirty
  have h3 := hne3 _ hk1 hku hkcop hkdirty
  have h2 := hne2 _ hk1 hku hkcop hkdirty
  have hs1 : sProj 7 u (iterT2 u k x0) = 1 := by omega
  apply Classical.byContradiction
  intro hlt
  have hlt' : 2 * iterT2 u k x0 < u := by omega
  have hnext2 : sProj 7 u (T2 u (iterT2 u k x0)) = 2 := by
    rw [hsk.2.1 hlt', hs1]
  rcases t2_preserves_dirty h (by omega) hk1 hku hkcop hkdirty with ⟨hn1, hnu, hncop, hndirty⟩
  exact hne2 _ hn1 hnu hncop hndirty hnext2

/-- Block 2.4a: Multiplicative bound for `3 ∤ u`. -/
theorem not_dvd_3_pmin_bound {u p_min : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min) (hnd : ¬ (3 ∣ u)) :
    p_min ≤ 3 ∨ 3 * p_min ≤ 4 * u := by
  apply Classical.byContradiction
  intro hneg
  exact no_dirty_of_not_dvd_3 h hnd (by omega) (by omega)

/-- Block 2.4b: Multiplicative bound for `5 ∤ u`. -/
theorem not_dvd_5_pmin_bound {u p_min : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min) (hnd : ¬ (5 ∣ u)) :
    p_min ≤ 5 ∨ 5 * p_min ≤ 4 * u := by
  apply Classical.byContradiction
  intro hneg
  exact no_dirty_of_not_dvd_5 h hnd (by omega) (by omega)

/-- Block 2.4c: Multiplicative bound for `7 ∤ u`. -/
theorem not_dvd_7_pmin_bound {u p_min : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min) (hnd : ¬ (7 ∣ u)) :
    p_min ≤ 7 ∨ 7 * p_min ≤ 4 * u := by
  apply Classical.byContradiction
  intro hneg
  exact no_dirty_of_not_dvd_7 h hnd (by omega) (by omega)

/-- Block 2.4: Combined `105 ∤ u` bound in truncation-free multiplicative `Nat` form. -/
theorem not_dvd_105_pmin_bound {u p_min : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min) (hnd : ¬ (105 ∣ u)) :
    p_min ≤ 7 ∨ 3 * p_min ≤ 4 * u := by
  by_cases h3 : 3 ∣ u
  · by_cases h5 : 5 ∣ u
    · by_cases h7 : 7 ∣ u
      · exfalso
        apply hnd
        rcases h3 with ⟨k3, hk3⟩
        have h5k3 : 5 ∣ k3 := dvd_of_dvd_mul_left_coprime (by decide) (hk3 ▸ h5)
        rcases h5k3 with ⟨k15, hk15⟩
        have h15 : u = 15 * k15 := by omega
        have h7k15 : 7 ∣ k15 := dvd_of_dvd_mul_left_coprime (by decide) (h15 ▸ h7)
        rcases h7k15 with ⟨k105, hk105⟩
        exact ⟨k105, by omega⟩
      · rcases not_dvd_7_pmin_bound h h7 with hb | hb <;> omega
    · rcases not_dvd_5_pmin_bound h h5 with hb | hb <;> omega
  · rcases not_dvd_3_pmin_bound h h3 with hb | hb <;> omega

/-! ## Section 5: Block 3 — Four-Prime Coupled `G_{11,13,17,19}` Certificate & Closure -/
private def pow128 : Nat → Nat
  | 0 => 1
  | 1 => 128
  | 2 => 16384
  | 3 => 2097152
  | 4 => 268435456
  | 5 => 34359738368
  | 6 => 4398046511104
  | 7 => 562949953421312
  | 8 => 72057594037927936
  | 9 => 9223372036854775808
  | 10 => 1180591620717411303424
  | 11 => 151115727451828646838272
  | 12 => 19342813113834066795298816
  | 13 => 2475880078570760549798248448
  | 14 => 316912650057057350374175801344
  | _ => 1

private def rankRowA1 (b c : Nat) : Nat :=
  match b with
  | 1 =>
    match c with
    | 1 => 1282662292588789302433532674691
    | 2 => 1968712441976355640086133574408
    | 3 => 3523371560354523416767215519367
    | 4 => 336875045926813157545262220295
    | 5 => 7925370128563260455974061935110
    | 6 => 4761292568530636605791313955337
    | 7 => 2223417992304598517147834106630
    | 8 => 0
    | 9 => 4122398671000409304569215010437
    | 10 => 4469409511614671657266109826441
    | 11 => 1607021173676255426791635763848
    | 12 => 2869759469100868825453038928778
    | 13 => 1904010118230601797028867556101
    | _ => 0
  | 2 =>
    match c with
    | 1 => 1917092108868459822564707025561
    | 2 => 648797548899401358858042507654
    | 3 => 1906621416014215546973584704139
    | 4 => 324398775630292863096385995139
    | 5 => 2854786762301366796294484477957
    | 6 => 2859971411864569217078207286548
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 2537912791967577884566671705095
    | 10 => 2867476405717649522621803513233
    | 11 => 1911573465148826363600604136074
    | 12 => 1911593888415410741765759779375
    | 13 => 1904048803856829465162458170118
    | _ => 0
  | 3 =>
    match c with
    | 1 => 386625669130549122368142344600
    | 2 => 342139324033648085849029509520
    | 3 => 329389526006301895136366330245
    | 4 => 324398775630293426046339416451
    | 5 => 319408025254284956956312486017
    | 6 => 324534780965591714776670568842
    | 7 => 321903400433065819464471183618
    | 8 => 0
    | 9 => 319408025254284394006359064705
    | 10 => 337031757658545542127171961232
    | 11 => 337090090690523500569805488531
    | 12 => 329389374890574443307719491973
    | 13 => 319408025254284956956312486017
    | _ => 0
  | 4 =>
    match c with
    | 1 => 4756310278430985707013097965717
    | 2 => 6023897084007480463500305876105
    | 3 => 2221019941649487902057512977419
    | 4 => 319408025254284956956312486017
    | 5 => 1904223500712092968223798150797
    | 6 => 3488632914024693385727580490140
    | 7 => 1904029459807786052083270140807
    | 8 => 0
    | 9 => 2221270968447721492027478919821
    | 10 => 4439388996902562392533589328521
    | 11 => 3488708780022825529529866814480
    | 12 => 3488652279444289825858044954146
    | 13 => 1270436281761293291417541756944
    | _ => 0
  | 5 =>
    match c with
    | 1 => 1310264070125730812441911133079
    | 2 => 1287729817990814520797005120783
    | 3 => 1290572611778005912753585293199
    | 4 => 332039352083863671942544393746
    | 5 => 1270204460744534058027630756356
    | 6 => 1275156220901675579127225156100
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 0
    | 10 => 1290186048302453429484885411085
    | 11 => 653769111101350442320672096649
    | 12 => 1300185849405178578132204029714
    | 13 => 319408025245061584919457710209
    | _ => 0
  | 6 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 7 =>
    match c with
    | 1 => 4439350042166006548855813046800
    | 2 => 953272164489984209090565423491
    | 3 => 2537893455158879250889878667784
    | 4 => 319408025254284394006359064705
    | 5 => 1270204158549970386286341587460
    | 6 => 2854786759940182433356474139142
    | 7 => 0
    | 8 => 0
    | 9 => 1587155496603662018266324369926
    | 10 => 2854786764699442404374079488521
    | 11 => 4122456705351932277994140500507
    | 12 => 6023913277158942463620356424257
    | 13 => 1270242846546604663494093668870
    | _ => 0
  | 8 =>
    match c with
    | 1 => 5712053309976930442685773350170
    | 2 => 12684012834270414885027045296908
    | 3 => 2542806987620997004729165972230
    | 4 => 324398775630293426046339416451
    | 5 => 2537855520250576867221913617416
    | 6 => 3493564569850228298721555236235
    | 7 => 2223417992304598525943927128967
    | 8 => 0
    | 9 => 953272164489984209090565423491
    | 10 => 958302052658811652828762784135
    | 11 => 641330920806006496552946794884
    | 12 => 2543021583759894861942232384405
    | 13 => 636340170429998590412871205122
    | _ => 0
  | 9 =>
    match c with
    | 1 => 8280119285510871654585382048278
    | 2 => 3817924357613614632980755662092
    | 3 => 1918962575531844170992895280910
    | 4 => 331923286950262694144410420232
    | 5 => 2537855535598267435960966023438
    | 6 => 2542808035986357349783353642385
    | 7 => 1906505354053456305428627638033
    | 8 => 0
    | 9 => 953272164489984209090296988035
    | 10 => 1292700310622879381620271399946
    | 11 => 955748044568556091141955568003
    | 12 => 2572731380859966461243230864925
    | 13 => 319408025254284956956312486017
    | _ => 0
  | _ => 0

private def rankRowA2 (b c : Nat) : Nat :=
  match b with
  | 1 =>
    match c with
    | 1 => 1589612031507937963977784509060
    | 2 => 4758719199881529806265583749005
    | 3 => 3491203993451336052797916546058
    | 4 => 321903400442289191501325959426
    | 5 => 3805524711273504999898544803079
    | 6 => 2540427356473349783737654772625
    | 7 => 6343359827285324688821972246547
    | 8 => 0
    | 9 => 1587136150248773330910761271940
    | 10 => 955748044568556658489955500419
    | 11 => 955748044568556091141955568003
    | 12 => 3174155943684033994051276669574
    | 13 => 319408025254284956956312486017
    | _ => 0
  | 2 =>
    match c with
    | 1 => 1272699390941729300398785806854
    | 2 => 638816050508569913912356536578
    | 3 => 1272699392122320921116192965133
    | 4 => 321903400442289191501325959426
    | 5 => 1270204158549971507821756350980
    | 6 => 1272680038628542268371554599428
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 1270223502552899208742912999941
    | 10 => 1272699405191839097339429274121
    | 11 => 1272699383821286087946886283782
    | 12 => 1272699393339806029946682802695
    | 13 => 319408025254284956956312486017
    | _ => 0
  | 3 =>
    match c with
    | 1 => 321903400442289191501325959426
    | 2 => 321903400442289191501325959426
    | 3 => 321903400442289191501325959426
    | 4 => 321903400442289191501325959426
    | 5 => 319408025254284956956312486017
    | 6 => 321903400442289191501325959426
    | 7 => 321903400433065819464471183618
    | 8 => 0
    | 9 => 319408025254284394006359064705
    | 10 => 321903400442289191501325959426
    | 11 => 321903400442289191501325959426
    | 12 => 321903400442289191501325959426
    | 13 => 319408025254284956956312486017
    | _ => 0
  | 4 =>
    match c with
    | 1 => 1904048805046646727410473616134
    | 2 => 2220942109901743083088715220752
    | 3 => 2537951477621489192905056944782
    | 4 => 319408025254284956956312486017
    | 5 => 1904048802667016755199153947785
    | 6 => 4439524088441502879921442456870
    | 7 => 2537932131174360038716368951072
    | 8 => 0
    | 9 => 1587136152609956567947541561989
    | 10 => 1270223506122345884651685609990
    | 11 => 1270223506122345312905624420870
    | 12 => 1587136156197851109431905305222
    | 13 => 319408025254284956956312486017
    | _ => 0
  | 5 =>
    match c with
    | 1 => 638816050490123169838646984962
    | 2 => 638816050490123169838646984962
    | 3 => 638816050490123169838646984962
    | 4 => 321903400433065819464471183618
    | 5 => 636340170411552409288848736514
    | 6 => 638816050490123169838646984962
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 0
    | 10 => 638816050490123169838646984962
    | 11 => 638816050490123169838646984962
    | 12 => 638816050490123169838646984962
    | 13 => 319408025245061584919457710209
    | _ => 0
  | 6 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 7 =>
    match c with
    | 1 => 4756552803705942580452697523206
    | 2 => 1270204157369378770000531227140
    | 3 => 1587136159785740012620586582663
    | 4 => 319408025254284394006359064705
    | 5 => 5390204009066523176465040852740
    | 6 => 1904068144308759512504051270404
    | 7 => 0
    | 8 => 0
    | 9 => 2537932131238916883039436014597
    | 10 => 2537932144271541571115251074055
    | 11 => 1270223506122344187005717578246
    | 12 => 1270223528590478473147678212615
    | 13 => 319408025254284394006359064705
    | _ => 0
  | 8 =>
    match c with
    | 1 => 6977533283979050910732924716550
    | 2 => 3174155949596218294045684140568
    | 3 => 2857262642361497023291135771654
    | 4 => 321903400442289191501325959426
    | 5 => 7925505216588090567816980449158
    | 6 => 2223476019627911453167346418954
    | 7 => 4124913239001832451957185794201
    | 8 => 0
    | 9 => 4756456078987378707688899921796
    | 10 => 3808135980436990850895836268036
    | 11 => 638816050508569913912356536578
    | 12 => 3174155946045217239884145787526
    | 13 => 319408025254284956956312486017
    | _ => 0
  | 9 =>
    match c with
    | 1 => 3808135984024883681540056482822
    | 2 => 1906505343465025167365129765768
    | 3 => 1906505343465025167365129765896
    | 4 => 321903400442289191501325959426
    | 5 => 5390165328199558290250001599881
    | 6 => 3491126622235770295192780065293
    | 7 => 1906505343428131781506649999021
    | 8 => 0
    | 9 => 3171776771823408924925880321028
    | 10 => 2540408008965529463006766957572
    | 11 => 1272680037447950647654143296004
    | 12 => 1589592689856969569504644383365
    | 13 => 319408025254284956956312486017
    | _ => 0
  | _ => 0

private def rankRowA3 (b c : Nat) : Nat :=
  match b with
  | 1 =>
    match c with
    | 1 => 953272315605712219471383413123
    | 2 => 636340170429998590412871205122
    | 3 => 18383471859725017706073008866828
    | 4 => 319408025254284956956312486017
    | 5 => 3488575032006375628122089440137
    | 6 => 2854748071971218826414998487941
    | 7 => 319408025245061584919457710209
    | 8 => 0
    | 9 => 2854748533600988708081471210886
    | 10 => 4122399738384362200285082519565
    | 11 => 6340788276848720237277852304144
    | 12 => 319408025254284956956312486017
    | 13 => 11728306089333176516074999367826
    | _ => 0
  | 2 =>
    match c with
    | 1 => 1270223653668627223488218874501
    | 2 => 636340170429998590412871205122
    | 3 => 4439350489564114499127038232087
    | 4 => 319408025254284956956312486017
    | 5 => 3805525169370718874176172705285
    | 6 => 2854767414784332660481793787013
    | 7 => 319408025245061584919457710209
    | 8 => 0
    | 9 => 2854787228791853178434269447301
    | 10 => 2854787215703888821087027479687
    | 11 => 1587136608318322718989944504969
    | 12 => 319408025254284956956312486017
    | 13 => 2537874614041864548093887251608
    | _ => 0
  | 3 =>
    match c with
    | 1 => 319408025254284956956312486017
    | 2 => 319408025254284956956312486017
    | 3 => 319408025254284956956312486017
    | 4 => 319408025254284956956312486017
    | 5 => 319408025254284956956312486017
    | 6 => 319408025254284956956312486017
    | 7 => 319408025245061584919457710209
    | 8 => 0
    | 9 => 319408025254284394006359064705
    | 10 => 319408025254284956956312486017
    | 11 => 319408025254284956956312486017
    | 12 => 319408025254284956956312486017
    | 13 => 319408025254284956956312486017
    | _ => 0
  | 4 =>
    match c with
    | 1 => 1270223653668627223488218874501
    | 2 => 636340170429998590412871205122
    | 3 => 1270262341656038133057168966535
    | 4 => 319408025254284956956312486017
    | 5 => 1270262341656038133057168982919
    | 6 => 1270204158549970944838242206212
    | 7 => 319408025245061584919457710209
    | 8 => 0
    | 9 => 1270359073430481051205314708360
    | 10 => 1270223661932768568511977112204
    | 11 => 1270320383081887463152032203660
    | 12 => 319408025254284956956312486017
    | 13 => 1270707265317179800273134224300
    | _ => 0
  | 5 =>
    match c with
    | 1 => 319408025245061584919457710209
    | 2 => 319408025245061584919457710209
    | 3 => 319408025245061584919457710209
    | 4 => 319408025245061584919457710209
    | 5 => 319408025245061584919457710209
    | 6 => 319408025245061584919457710209
    | 7 => 319408025245061584919457710209
    | 8 => 0
    | 9 => 0
    | 10 => 319408025245061584919457710209
    | 11 => 319408025245061584919457710209
    | 12 => 319408025245061584919457710209
    | 13 => 319408025245061584919457710209
    | _ => 0
  | 6 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 7 =>
    match c with
    | 1 => 1270223653668626660538265453061
    | 2 => 636340170429998027462917783810
    | 3 => 4756286985183056420721182065167
    | 4 => 319408025254284394006359064705
    | 5 => 7291550404355692397317045944845
    | 6 => 1270204158549970381888288784900
    | 7 => 0
    | 8 => 0
    | 9 => 1270281836765470476754697191944
    | 10 => 2537875173789866158094194721298
    | 11 => 2854847064615508906896538092069
    | 12 => 319408025254284394006359064705
    | 13 => 3488672657461005313137753932319
    | _ => 0
  | 8 =>
    match c with
    | 1 => 636340170429998590412871205122
    | 2 => 636340170429998590412871205122
    | 3 => 636340170429998590412871205122
    | 4 => 319408025254284956956312486017
    | 5 => 636340170429998590412871205122
    | 6 => 636340170429998590412871205122
    | 7 => 319408025245061584919457710209
    | 8 => 0
    | 9 => 636340170429998027462917783810
    | 10 => 636340170429998590412871205122
    | 11 => 636340170429998590412871205122
    | 12 => 319408025254284956956312486017
    | 13 => 636340170429998590412871205122
    | _ => 0
  | 9 =>
    match c with
    | 1 => 319408025254284956956312486017
    | 2 => 319408025254284956956312486017
    | 3 => 319408025254284956956312486017
    | 4 => 319408025254284956956312486017
    | 5 => 319408025254284956956312486017
    | 6 => 319408025254284956956312486017
    | 7 => 319408025245061584919457710209
    | 8 => 0
    | 9 => 319408025254284394006359064705
    | 10 => 319408025254284956956312486017
    | 11 => 319408025254284956956312486017
    | 12 => 319408025254284956956312486017
    | 13 => 319408025254284956956312486017
    | _ => 0
  | _ => 0

private def rankRowA4 (b c : Nat) : Nat :=
  match b with
  | 1 =>
    match c with
    | 1 => 1285098883731145209245270606342
    | 2 => 2253322745221366907070553703051
    | 3 => 2869681476829550298920011416331
    | 4 => 324398775621070054009484640643
    | 5 => 2220961601432502559623832781447
    | 6 => 2225952199512197013921287275278
    | 7 => 2223476016021584232836927750923
    | 8 => 0
    | 9 => 0
    | 10 => 983118744907564906362351698316
    | 11 => 688682455494696285486379467157
    | 12 => 963214674995465772019216335237
    | 13 => 319408025245061584919457710209
    | _ => 0
  | 2 =>
    match c with
    | 1 => 643806800866130513028767056260
    | 2 => 643806800866130513028767056260
    | 3 => 638816050490123169838646984962
    | 4 => 324398775621069491059531219331
    | 5 => 636340170411552409288848736514
    | 6 => 641330920787559752478968807812
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 0
    | 10 => 643806800866130513028767056260
    | 11 => 643806800866130513028767056260
    | 12 => 643806800866130513028767056260
    | 13 => 319408025245061584919457710209
    | _ => 0
  | 3 =>
    match c with
    | 1 => 351731392463251273980481405320
    | 2 => 364150091209386760980637188491
    | 3 => 346721600324991686484259012998
    | 4 => 324398775621070054009484640643
    | 5 => 319408025245061584919457710209
    | 6 => 324418270730502965054746427780
    | 7 => 321903400433065819464471183618
    | 8 => 0
    | 9 => 0
    | 10 => 336914641779955922925160268170
    | 11 => 336918139872926002122372186543
    | 12 => 331865256140514019920436035974
    | 13 => 319408025245061584919457710209
    | _ => 0
  | 4 =>
    match c with
    | 1 => 1270204308448214985481570550276
    | 2 => 2220942258619390977322491495049
    | 3 => 4756378858767650559776736527378
    | 4 => 319408025245061584919457710209
    | 5 => 1587136301318386732906854826629
    | 6 => 3488805629791871427757115377161
    | 7 => 2537912786000066319439634842381
    | 8 => 0
    | 9 => 0
    | 10 => 953272315578043233658239762819
    | 11 => 636340170411552409288848736514
    | 12 => 953272315578043233658239762819
    | 13 => 319408025245061584919457710209
    | _ => 0
  | 5 =>
    match c with
    | 1 => 970720295668911945217061454216
    | 2 => 970682065751048761401545884043
    | 3 => 968205425371474241109243232647
    | 4 => 324398775621070054009484640643
    | 5 => 953272315578043233658239746435
    | 6 => 958224075735184754757836243331
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 0
    | 10 => 975691255787582882392194449808
    | 11 => 658721198282370925473470382498
    | 12 => 965787275042566625672225128840
    | 13 => 319408025245061584919457710209
    | _ => 0
  | 6 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 7 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 8 =>
    match c with
    | 1 => 1275156220901675579127227286020
    | 2 => 1908981368719472333298145002118
    | 3 => 4444301911989049474129772790407
    | 4 => 324398775621070054009484640643
    | 5 => 2220961601432502559623832781447
    | 6 => 2859738814000078979986467439241
    | 7 => 3174175280566527490338274263689
    | 8 => 0
    | 9 => 0
    | 10 => 958243570844617665803098046852
    | 11 => 641330920787559752478968807812
    | 12 => 958243570844617665803098046852
    | 13 => 319408025245061584919457710209
    | _ => 0
  | 9 =>
    match c with
    | 1 => 1310013966513240856728879301128
    | 2 => 1314810811799095639310109573638
    | 3 => 1292546323668929681796766958087
    | 4 => 324398775621070054009484640643
    | 5 => 1270204308448214985481570550276
    | 6 => 1275156068605356506581167047172
    | 7 => 1272680037411058294202721960452
    | 8 => 0
    | 9 => 0
    | 10 => 968321488153120978596605772169
    | 11 => 638816050490123169838646984962
    | 12 => 965787275042566625672225145224
    | 13 => 319408025245061584919457710209
    | _ => 0
  | _ => 0

private def rankRowA5 (b c : Nat) : Nat :=
  match b with
  | 1 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 2 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 3 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 4 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 5 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 6 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 7 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 8 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 9 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | _ => 0

private def rankRowA6 (b c : Nat) : Nat :=
  match b with
  | 1 =>
    match c with
    | 1 => 1587174987009175203812057662340
    | 2 => 1270204157369378770000797565444
    | 3 => 9827176052769300735160758814875
    | 4 => 319408025254284394006359064705
    | 5 => 5073583017131931167685232333324
    | 6 => 9510087814750116754458379650821
    | 7 => 0
    | 8 => 0
    | 9 => 16482360143674145952883647090438
    | 10 => 6974613293666962267315848152582
    | 11 => 4439312527612879651702036300433
    | 12 => 953272164489984209090296988035
    | 13 => 2854749128591495433511038419849
    | _ => 0
  | 2 =>
    match c with
    | 1 => 1904106985809974586544815850122
    | 2 => 636340170429998027462919880962
    | 3 => 3805583193281384143640177395220
    | 4 => 319408025254284394006359064705
    | 5 => 3488612825105337470769648715654
    | 6 => 9826903801387140775706510968205
    | 7 => 0
    | 8 => 0
    | 9 => 8242341130652435961288839530642
    | 10 => 3805545109600085716520356905993
    | 11 => 4122496450024183962004229325454
    | 12 => 1904106834675800389920091144712
    | 13 => 10143760190156822024722353030038
    | _ => 0
  | 3 =>
    match c with
    | 1 => 319408025254284394006359064705
    | 2 => 319408025254284394006359064705
    | 3 => 319408025254284394006359064705
    | 4 => 319408025254284394006359064705
    | 5 => 319408025254284394006359064705
    | 6 => 319408025254284394006359064705
    | 7 => 0
    | 8 => 0
    | 9 => 319408025254284394006359064705
    | 10 => 319408025254284394006359064705
    | 11 => 319408025254284394006359064705
    | 12 => 319408025254284394006359064705
    | 13 => 319408025254284394006359064705
    | _ => 0
  | 4 =>
    match c with
    | 1 => 2221097007147157397714869010967
    | 2 => 1270204157369378770000799662596
    | 3 => 2221097007137934025506215363340
    | 4 => 319408025254284394006359064705
    | 5 => 1587194331012104017473609761796
    | 6 => 8876397912907399594302035725064
    | 7 => 0
    | 8 => 0
    | 9 => 2221657947675994174068964019083
    | 10 => 5707039447195653711187419578887
    | 11 => 3171776931203277690956526289417
    | 12 => 2537912791976801260999698153992
    | 13 => 1270204309665697833716935623172
    | _ => 0
  | 5 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 6 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 7 =>
    match c with
    | 1 => 4756398206386131197190413337495
    | 2 => 2537893443260729349803115430665
    | 3 => 9510070578942557759028091602325
    | 4 => 319408025254284394006359064705
    | 5 => 7608806843900964447467864327820
    | 6 => 6974767274681054227372901385736
    | 7 => 0
    | 8 => 0
    | 9 => 2221058469011871984085773714822
    | 10 => 6974671170953682886808775754510
    | 11 => 6023916134070760758949905072789
    | 12 => 2537874106341350220829252780551
    | 13 => 2854768922372161637555242074638
    | _ => 0
  | 8 =>
    match c with
    | 1 => 5390668235437557048922735985540
    | 2 => 1270204157369378770000799662596
    | 3 => 1587213521556568895104374457732
    | 4 => 319408025254284394006359064705
    | 5 => 3805737471703107440746135045508
    | 6 => 1904068143128167891786908402436
    | 7 => 0
    | 8 => 0
    | 9 => 2855250978176202296507197150596
    | 10 => 1904068143128167891821268140804
    | 11 => 636340170429998027462919880962
    | 12 => 953272164489984209090296988035
    | 13 => 636340170429998027462917783810
    | _ => 0
  | 9 =>
    match c with
    | 1 => 5073272015043430465530069518475
    | 2 => 5073194643818645236405560985997
    | 3 => 1587136150248773326512718955013
    | 4 => 319408025254284394006359064705
    | 5 => 3805582729170526656155405698443
    | 6 => 9193059094560390822056176043663
    | 7 => 0
    | 8 => 0
    | 9 => 12045969286392121879742325785864
    | 10 => 6340845244019204535020203412496
    | 11 => 1587136150248773317716625932933
    | 12 => 953272164489984209090296988035
    | 13 => 319408025254284394006359064705
    | _ => 0
  | _ => 0

private def rankRowA7 (b c : Nat) : Nat :=
  match b with
  | 1 =>
    match c with
    | 1 => 1913971969188013961385053569797
    | 2 => 1933837041788476442324372588427
    | 3 => 3196710895159496738056603502218
    | 4 => 414304395295812264856236625044
    | 5 => 4439371165255947583556967023370
    | 6 => 1275156220920122323201203143172
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 1904010722693511041427863306502
    | 10 => 10923896042274678107572080284430
    | 11 => 5395002089186650143931636990349
    | 12 => 1956100618501906134807770859154
    | 13 => 7925352444444472914475497898250
    | _ => 0
  | 2 =>
    match c with
    | 1 => 958224075762854307918984036739
    | 2 => 641311425696573585507685007747
    | 3 => 1589573800409483132885851504901
    | 4 => 324398775630292863096385995139
    | 5 => 4122400335689935869875157270790
    | 6 => 641311425696573585507685007747
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 1904010722693511041427863306502
    | 10 => 2542788086395261662022181388680
    | 11 => 2542788087575853282739592692104
    | 12 => 641311425696573585507416572291
    | 13 => 7291527762988037585687413850376
    | _ => 0
  | 3 =>
    match c with
    | 1 => 324398775630293426046339416451
    | 2 => 324398775630293426046339416451
    | 3 => 324398775630293426046339416451
    | 4 => 324398775630293426046339416451
    | 5 => 319408025254284956956312486017
    | 6 => 324398775630293426046339416451
    | 7 => 321903400433065819464471183618
    | 8 => 0
    | 9 => 319408025254284394006359064705
    | 10 => 324398775630293426046339416451
    | 11 => 324398775630292863096385995139
    | 12 => 324398775630293426046339416451
    | 13 => 319408025254284956956312486017
    | _ => 0
  | 4 =>
    match c with
    | 1 => 4122516391295801498360663297799
    | 2 => 5073197367286720280389360846216
    | 3 => 4439409101160386017700532504069
    | 4 => 319408025254284956956312486017
    | 5 => 2537952536547600945508432004230
    | 6 => 2854787810620610839817771582599
    | 7 => 636340170411552409288848736514
    | 8 => 0
    | 9 => 953272315605711656521432088835
    | 10 => 1587136605938694998473763242629
    | 11 => 953272315605712782421338931459
    | 12 => 2220981553449339441073998562181
    | 13 => 953272315605712219471383412995
    | _ => 0
  | 5 =>
    match c with
    | 1 => 4134972558450528989710743799431
    | 2 => 1599593382278701630320193602697
    | 3 => 5719749357689948770714775489034
    | 4 => 332580949670459404786193174062
    | 5 => 3171797481678615398099007341829
    | 6 => 1592088366068166403462254330501
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 0
    | 10 => 1599593381098110009602782299273
    | 11 => 641311425678126841433707020675
    | 12 => 3184370475485434996279197338126
    | 13 => 319408025245061584919457710209
    | _ => 0
  | 6 =>
    match c with
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 0
    | 9 => 0
    | 10 => 0
    | 11 => 0
    | 12 => 0
    | 13 => 0
    | _ => 0
  | 7 =>
    match c with
    | 1 => 953272315605711656521432088835
    | 2 => 636340170429998027462919880962
    | 3 => 3171661926204058629488456565000
    | 4 => 319408025254284394006359064705
    | 5 => 5390053661913439754221961462033
    | 6 => 636340170429998027462919880962
    | 7 => 0
    | 8 => 0
    | 9 => 1270185117968311451513148997892
    | 10 => 4756229268484466393059592044813
    | 11 => 2537837234131522086732571001096
    | 12 => 636340170429998027462651445506
    | 13 => 5390050803636562392971087003916
    | _ => 0
  | 8 =>
    match c with
    | 1 => 3493565475354776869117745988615
    | 2 => 3493565173123321965494812050830
    | 3 => 1592088366086613147570592055941
    | 4 => 324398775630293426046339416451
    | 5 => 1904049407102256433106224448262
    | 6 => 2225913968432182756443003323271
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 636340170429998027462919880962
    | 10 => 958224075753631498831814230403
    | 11 => 641311425696573585507685007747
    | 12 => 1592088366086613147570323620485
    | 13 => 636340170429998590412871205122
    | _ => 0
  | 9 =>
    match c with
    | 1 => 2550293097828091875797640446983
    | 2 => 3548073221658700255661314312079
    | 3 => 1916525376347911183847254951178
    | 4 => 349351207608901539798112571041
    | 5 => 1904068751095962450840120230662
    | 6 => 2859739570777752360917099644039
    | 7 => 638816050490123169838646984962
    | 8 => 0
    | 9 => 636340170429998027462651445506
    | 10 => 1626828070244977027593023822225
    | 11 => 638816050508569913912356536578
    | 12 => 1929117548865613325230451755687
    | 13 => 319408025254284956956312486017
    | _ => 0
  | _ => 0

private def rankRow (a b c : Nat) : Nat :=
  match a with
  | 1 => rankRowA1 b c
  | 2 => rankRowA2 b c
  | 3 => rankRowA3 b c
  | 4 => rankRowA4 b c
  | 5 => rankRowA5 b c
  | 6 => rankRowA6 b c
  | 7 => rankRowA7 b c
  | _ => 0

private def rank4 (a b c d : Nat) : Nat :=
  (rankRow a b c / pow128 (d - 1)) % 128

private def isSafe4 (a b c d : Nat) : Bool :=
  (1 ≤ a && a ≤ 7) && (1 ≤ b && b ≤ 9) && (1 ≤ c && c ≤ 13) && (1 ≤ d && d ≤ 15)

private def checkState (a b c d : Nat) : Bool :=
  let r := rank4 a b c d
  let a0 := (2 * a) % 11
  let b0 := (2 * b) % 13
  let c0 := (2 * c) % 17
  let d0 := (2 * d) % 19
  let ok0 := if isSafe4 a0 b0 c0 d0 then decide (rank4 a0 b0 c0 d0 < r) else true
  let a1 := (2 * a + 10) % 11
  let b1 := (2 * b + 12) % 13
  let c1 := (2 * c + 16) % 17
  let d1 := (2 * d + 18) % 19
  let ok1 :=
    if a == 1 && b == 1 && c == 1 && d == 1 then true
    else if isSafe4 a1 b1 c1 d1 then decide (rank4 a1 b1 c1 d1 < r) else true
  ok0 && ok1

private def checkRangeD (a b c : Nat) : Nat → Bool
  | 0 => true
  | d + 1 => checkState a b c (d + 1) && checkRangeD a b c d

private def checkRangeC (a b : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => checkRangeD a b (c + 1) 15 && checkRangeC a b c

private def checkRangeB (a : Nat) : Nat → Bool
  | 0 => true
  | b + 1 => checkRangeC a (b + 1) 13 && checkRangeB a b

private theorem check_a1 : checkRangeB 1 9 = true := by decide
private theorem check_a2 : checkRangeB 2 9 = true := by decide
private theorem check_a3 : checkRangeB 3 9 = true := by decide
private theorem check_a4 : checkRangeB 4 9 = true := by decide
private theorem check_a5 : checkRangeB 5 9 = true := by decide
private theorem check_a6 : checkRangeB 6 9 = true := by decide
private theorem check_a7 : checkRangeB 7 9 = true := by decide

private theorem checkRangeD_spec {a b c n d : Nat}
    (h : checkRangeD a b c n = true) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    checkState a b c d = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold checkRangeD at h
    have ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp h
    by_cases heq : d = n + 1
    · rw [heq]; exact hhead
    · exact ih htail (by omega)

private theorem checkRangeC_spec {a b n c d : Nat}
    (h : checkRangeC a b n = true)
    (hc1 : 1 ≤ c) (hcn : c ≤ n) (hd1 : 1 ≤ d) (hd15 : d ≤ 15) :
    checkState a b c d = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold checkRangeC at h
    have ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp h
    by_cases heq : c = n + 1
    · rw [heq]; exact checkRangeD_spec hhead hd1 hd15
    · exact ih htail (by omega)

private theorem checkRangeB_spec {a n b c d : Nat}
    (h : checkRangeB a n = true)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hc1 : 1 ≤ c) (hc13 : c ≤ 13) (hd1 : 1 ≤ d) (hd15 : d ≤ 15) :
    checkState a b c d = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold checkRangeB at h
    have ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp h
    by_cases heq : b = n + 1
    · rw [heq]; exact checkRangeC_spec hhead hc1 hc13 hd1 hd15
    · exact ih htail (by omega)

private theorem checkState_all {a b c d : Nat}
    (ha1 : 1 ≤ a) (ha7 : a ≤ 7)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (hc1 : 1 ≤ c) (hc13 : c ≤ 13)
    (hd1 : 1 ≤ d) (hd15 : d ≤ 15) :
    checkState a b c d = true := by
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRangeB_spec check_a1 hb1 hb9 hc1 hc13 hd1 hd15
  · exact checkRangeB_spec check_a2 hb1 hb9 hc1 hc13 hd1 hd15
  · exact checkRangeB_spec check_a3 hb1 hb9 hc1 hc13 hd1 hd15
  · exact checkRangeB_spec check_a4 hb1 hb9 hc1 hc13 hd1 hd15
  · exact checkRangeB_spec check_a5 hb1 hb9 hc1 hc13 hd1 hd15
  · exact checkRangeB_spec check_a6 hb1 hb9 hc1 hc13 hd1 hd15
  · exact checkRangeB_spec check_a7 hb1 hb9 hc1 hc13 hd1 hd15

private theorem isSafe4_of_bounds {a b c d : Nat}
    (ha1 : 1 ≤ a) (ha7 : a ≤ 7)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (hc1 : 1 ≤ c) (hc13 : c ≤ 13)
    (hd1 : 1 ≤ d) (hd15 : d ≤ 15) :
    isSafe4 a b c d = true := by
  unfold isSafe4
  simp [ha1, ha7, hb1, hb9, hc1, hc13, hd1, hd15]

private theorem rank4_step0_lt {a b c d : Nat}
    (ha1 : 1 ≤ a) (ha7 : a ≤ 7)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (hc1 : 1 ≤ c) (hc13 : c ≤ 13)
    (hd1 : 1 ≤ d) (hd15 : d ≤ 15)
    (hsafe0 : isSafe4 ((2 * a) % 11) ((2 * b) % 13) ((2 * c) % 17) ((2 * d) % 19) = true) :
    rank4 ((2 * a) % 11) ((2 * b) % 13) ((2 * c) % 17) ((2 * d) % 19) < rank4 a b c d := by
  have hchk := checkState_all ha1 ha7 hb1 hb9 hc1 hc13 hd1 hd15
  unfold checkState at hchk
  have hok0 := (Bool.and_eq_true_iff.mp hchk).1
  simp only [hsafe0, ↓reduceIte] at hok0
  exact of_decide_eq_true hok0

private theorem rank4_step1_le {a b c d : Nat}
    (ha1 : 1 ≤ a) (ha7 : a ≤ 7)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (hc1 : 1 ≤ c) (hc13 : c ≤ 13)
    (hd1 : 1 ≤ d) (hd15 : d ≤ 15)
    (hsafe1 : isSafe4 ((2 * a + 10) % 11) ((2 * b + 12) % 13)
                      ((2 * c + 16) % 17) ((2 * d + 18) % 19) = true) :
    rank4 ((2 * a + 10) % 11) ((2 * b + 12) % 13)
          ((2 * c + 16) % 17) ((2 * d + 18) % 19) ≤ rank4 a b c d := by
  by_cases h1 : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1
  · rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
    decide
  · have hchk := checkState_all ha1 ha7 hb1 hb9 hc1 hc13 hd1 hd15
    unfold checkState at hchk
    have hok1 := (Bool.and_eq_true_iff.mp hchk).2
    have hcond : (a == 1 && b == 1 && c == 1 && d == 1) = false := by
      cases hbool : (a == 1 && b == 1 && c == 1 && d == 1)
      · rfl
      · exfalso
        apply h1
        have h123 := Bool.and_eq_true_iff.mp hbool
        have h12 := Bool.and_eq_true_iff.mp h123.1
        have h11 := Bool.and_eq_true_iff.mp h12.1
        exact ⟨eq_of_beq h11.1, eq_of_beq h11.2, eq_of_beq h12.2, eq_of_beq h123.2⟩
    rw [hcond] at hok1
    simp only [Bool.false_eq_true, ↓reduceIte, hsafe1] at hok1
    have hlt : rank4 ((2 * a + 10) % 11) ((2 * b + 12) % 13)
                     ((2 * c + 16) % 17) ((2 * d + 18) % 19) < rank4 a b c d :=
      of_decide_eq_true hok1
    omega

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ k, P k ∧ ∀ j, j < k → ¬ P j := by
  rcases h with ⟨n, hn⟩
  suffices ∀ m, P m → ∃ k, P k ∧ ∀ j, j < k → ¬ P j from this n hn
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hex : ∃ j, j < m ∧ P j
    · rcases hex with ⟨j, hjm, hj⟩
      exact ih j hjm hj
    · refine ⟨m, hm, ?_⟩
      intro j hjm hj
      exact hex ⟨j, hjm, hj⟩

private theorem gcd_factor_of_gcd_46189 {u q : Nat}
    (hcop : Nat.gcd u 46189 = 1) (hdvd : q ∣ 46189) : Nat.gcd q u = 1 := by
  have h1 : Nat.gcd q u ∣ u := Nat.gcd_dvd_right q u
  have h2 : Nat.gcd q u ∣ 46189 := Nat.dvd_trans (Nat.gcd_dvd_left q u) hdvd
  have h3 : Nat.gcd q u ∣ Nat.gcd u 46189 := Nat.dvd_gcd h1 h2
  rw [hcop] at h3
  exact Nat.dvd_one.mp h3

/-- Block 3: Four-prime coupled automaton closure for `G_{11,13,17,19}` (`46189 = 11*13*17*19`). -/
theorem no_dirty_of_coprime_46189 {u p_min : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g p_min)
    (hcop : Nat.gcd u 46189 = 1) (hp : 19 < p_min) (h4u : 4 * u < 11 * p_min) : False := by
  have hcop11 : Nat.gcd 11 u = 1 := gcd_factor_of_gcd_46189 hcop ⟨4199, by decide⟩
  have hcop13 : Nat.gcd 13 u = 1 := gcd_factor_of_gcd_46189 hcop ⟨3553, by decide⟩
  have hcop17 : Nat.gcd 17 u = 1 := gcd_factor_of_gcd_46189 hcop ⟨2717, by decide⟩
  have hcop19 : Nat.gcd 19 u = 1 := gcd_factor_of_gcd_46189 hcop ⟨2431, by decide⟩
  have h4u13 : 4 * u < 13 * p_min := by omega
  have h4u17 : 4 * u < 17 * p_min := by omega
  have h4u19 : 4 * u < 19 * p_min := by omega
  let r4 (x : Nat) : Nat := rank4 (sProj 11 u x) (sProj 13 u x) (sProj 17 u x) (sProj 19 u x)
  -- Strong induction on the forward-exit rank bound R
  have hno : ∀ R x, 1 ≤ x → x < u → Nat.gcd x u = 1 → g x = false → r4 x ≤ R → False := by
    intro R
    induction R using Nat.strongRecOn with
    | ind R ih =>
      intro x hx1 hxu hxcop hxdirty hrx
      -- By not_all_eps_one, some iterate hits eps = 0
      have hex : ∃ k, 2 * iterT2 u k x < u := by
        apply Classical.byContradiction
        intro hnone
        apply not_all_eps_one hx1 hxu
        intro k
        apply Classical.byContradiction
        intro hlt
        exact hnone ⟨k, by omega⟩
      rcases exists_min_nat (fun k => 2 * iterT2 u k x < u) hex with ⟨k, hk_lt, hk_min⟩
      have horb := iterT2_preserves_dirty h (by omega) hx1 hxu hxcop hxdirty
      -- Along j ≤ k (all prior steps have eps = 1), rank never increases
      have hmono : ∀ j, j ≤ k → r4 (iterT2 u j x) ≤ r4 x := by
        intro j
        induction j with
        | zero =>
          intro _
          simp [iterT2]
        | succ j ihj =>
          intro hjk
          have hj_le : j ≤ k := by omega
          have hj_lt : j < k := by omega
          have hge : u ≤ 2 * iterT2 u j x := by
            have hnot := hk_min j hj_lt
            omega
          rcases horb j with ⟨h1, h2, h3, h4⟩
          rcases horb (j + 1) with ⟨n1, n2, n3, n4⟩
          have s11 := mod_q_safe_state_and_step h (by decide) hcop11 (by omega) h4u h1 h2 h3 h4
          have s13 := mod_q_safe_state_and_step h (by decide) hcop13 (by omega) h4u13 h1 h2 h3 h4
          have s17 := mod_q_safe_state_and_step h (by decide) hcop17 (by omega) h4u17 h1 h2 h3 h4
          have s19 := mod_q_safe_state_and_step h (by decide) hcop19 (by omega) h4u19 h1 h2 h3 h4
          have t11 := mod_q_safe_state_and_step h (by decide) hcop11 (by omega) h4u n1 n2 n3 n4
          have t13 := mod_q_safe_state_and_step h (by decide) hcop13 (by omega) h4u13 n1 n2 n3 n4
          have t17 := mod_q_safe_state_and_step h (by decide) hcop17 (by omega) h4u17 n1 n2 n3 n4
          have t19 := mod_q_safe_state_and_step h (by decide) hcop19 (by omega) h4u19 n1 n2 n3 n4
          have e11 : sProj 11 u (iterT2 u (j + 1) x) = (2 * sProj 11 u (iterT2 u j x) + 10) % 11 := by
            simpa [iterT2] using s11.2.2 hge
          have e13 : sProj 13 u (iterT2 u (j + 1) x) = (2 * sProj 13 u (iterT2 u j x) + 12) % 13 := by
            simpa [iterT2] using s13.2.2 hge
          have e17 : sProj 17 u (iterT2 u (j + 1) x) = (2 * sProj 17 u (iterT2 u j x) + 16) % 17 := by
            simpa [iterT2] using s17.2.2 hge
          have e19 : sProj 19 u (iterT2 u (j + 1) x) = (2 * sProj 19 u (iterT2 u j x) + 18) % 19 := by
            simpa [iterT2] using s19.2.2 hge
          have hsafe_next :
              isSafe4 ((2 * sProj 11 u (iterT2 u j x) + 10) % 11)
                      ((2 * sProj 13 u (iterT2 u j x) + 12) % 13)
                      ((2 * sProj 17 u (iterT2 u j x) + 16) % 17)
                      ((2 * sProj 19 u (iterT2 u j x) + 18) % 19) = true := by
            rw [← e11, ← e13, ← e17, ← e19]
            exact isSafe4_of_bounds t11.1.1 (by omega) t13.1.1 (by omega)
              t17.1.1 (by omega) t19.1.1 (by omega)
          have hstep_le : r4 (iterT2 u (j + 1) x) ≤ r4 (iterT2 u j x) := by
            dsimp only [r4]
            rw [e11, e13, e17, e19]
            exact rank4_step1_le s11.1.1 (by omega) s13.1.1 (by omega)
              s17.1.1 (by omega) s19.1.1 (by omega) hsafe_next
          exact Nat.le_trans hstep_le (ihj hj_le)
      -- Now at y := iterT2 u k x, eps = 0 strictly drops the rank
      rcases horb k with ⟨y1, y2, y3, y4⟩
      rcases horb (k + 1) with ⟨z1, z2, z3, z4⟩
      have s11 := mod_q_safe_state_and_step h (by decide) hcop11 (by omega) h4u y1 y2 y3 y4
      have s13 := mod_q_safe_state_and_step h (by decide) hcop13 (by omega) h4u13 y1 y2 y3 y4
      have s17 := mod_q_safe_state_and_step h (by decide) hcop17 (by omega) h4u17 y1 y2 y3 y4
      have s19 := mod_q_safe_state_and_step h (by decide) hcop19 (by omega) h4u19 y1 y2 y3 y4
      have t11 := mod_q_safe_state_and_step h (by decide) hcop11 (by omega) h4u z1 z2 z3 z4
      have t13 := mod_q_safe_state_and_step h (by decide) hcop13 (by omega) h4u13 z1 z2 z3 z4
      have t17 := mod_q_safe_state_and_step h (by decide) hcop17 (by omega) h4u17 z1 z2 z3 z4
      have t19 := mod_q_safe_state_and_step h (by decide) hcop19 (by omega) h4u19 z1 z2 z3 z4
      have e11 : sProj 11 u (iterT2 u (k + 1) x) = (2 * sProj 11 u (iterT2 u k x)) % 11 := by
        simpa [iterT2] using s11.2.1 hk_lt
      have e13 : sProj 13 u (iterT2 u (k + 1) x) = (2 * sProj 13 u (iterT2 u k x)) % 13 := by
        simpa [iterT2] using s13.2.1 hk_lt
      have e17 : sProj 17 u (iterT2 u (k + 1) x) = (2 * sProj 17 u (iterT2 u k x)) % 17 := by
        simpa [iterT2] using s17.2.1 hk_lt
      have e19 : sProj 19 u (iterT2 u (k + 1) x) = (2 * sProj 19 u (iterT2 u k x)) % 19 := by
        simpa [iterT2] using s19.2.1 hk_lt
      have hsafe_z :
          isSafe4 ((2 * sProj 11 u (iterT2 u k x)) % 11)
                  ((2 * sProj 13 u (iterT2 u k x)) % 13)
                  ((2 * sProj 17 u (iterT2 u k x)) % 17)
                  ((2 * sProj 19 u (iterT2 u k x)) % 19) = true := by
        rw [← e11, ← e13, ← e17, ← e19]
        exact isSafe4_of_bounds t11.1.1 (by omega) t13.1.1 (by omega)
          t17.1.1 (by omega) t19.1.1 (by omega)
      have hdrop : r4 (iterT2 u (k + 1) x) < r4 (iterT2 u k x) := by
        dsimp only [r4]
        rw [e11, e13, e17, e19]
        exact rank4_step0_lt s11.1.1 (by omega) s13.1.1 (by omega)
          s17.1.1 (by omega) s19.1.1 (by omega) hsafe_z
      have hle_R : r4 (iterT2 u k x) ≤ R := Nat.le_trans (hmono k (Nat.le_refl k)) hrx
      have hz_lt_R : r4 (iterT2 u (k + 1) x) < R := Nat.lt_of_lt_of_le hdrop hle_R
      exact ih (r4 (iterT2 u (k + 1) x)) hz_lt_R (iterT2 u (k + 1) x) z1 z2 z3 z4 (Nat.le_refl _)
  rcases h.exists_dirty with ⟨x0, hx1, hxu, hxcop, hxdirty⟩
  exact hno (r4 x0) x0 hx1 hxu hxcop hxdirty (Nat.le_refl _)

/-! ## Section 6: Block 4 — Corollary for `u = 105 * p` (`p ≥ 23` prime) -/

/-- Block 4: For any prime `p ≥ 23` and `u = 105 * p`, any valid coloring satisfies
    `p_min ≤ 19 ∨ 11 * p_min ≤ 4 * (105 * p)`. -/
theorem u105p_pmin_le_four_elevenths {p p_min : Nat} {g : Nat → Bool}
    (hp_prime : IsPrime p) (hp_ge : 23 ≤ p)
    (h : IsValidColoring (105 * p) g p_min) :
    p_min ≤ 19 ∨ 11 * p_min ≤ 4 * (105 * p) := by
  apply Classical.byContradiction
  intro hneg
  have hp19 : 19 < p_min := by omega
  have h4u : 4 * (105 * p) < 11 * p_min := by omega
  have hcop105 : Nat.gcd 105 46189 = 1 := by decide
  have hnd_p : ¬ (p ∣ 46189) := by
    intro hdvd
    have hfac : 46189 = 11 * (13 * (17 * 19)) := by decide
    rw [hfac] at hdvd
    rcases prime_dvd_mul hp_prime hdvd with h11 | hrest1
    · have := Nat.le_of_dvd (by decide) h11; omega
    · rcases prime_dvd_mul hp_prime hrest1 with h13 | hrest2
      · have := Nat.le_of_dvd (by decide) h13; omega
      · rcases prime_dvd_mul hp_prime hrest2 with h17 | h19
        · have := Nat.le_of_dvd (by decide) h17; omega
        · have := Nat.le_of_dvd (by decide) h19; omega
  have hcop_p : Nat.gcd p 46189 = 1 := prime_coprime_of_not_dvd hp_prime hnd_p
  have hcop : Nat.gcd (105 * p) 46189 = 1 := gcd_mul_left_eq_one hcop105 hcop_p
  exact no_dirty_of_coprime_46189 h hcop hp19 h4u

end CoupledAutomatonClosure

/-! ## Section 7: Mandatory Axiom Audit for All Top-Level Theorems -/

#print axioms CoupledAutomatonClosure.t2_preserves_dirty
#print axioms CoupledAutomatonClosure.not_all_eps_one
#print axioms CoupledAutomatonClosure.mod_q_safe_state_and_step
#print axioms CoupledAutomatonClosure.no_dirty_of_not_dvd_3
#print axioms CoupledAutomatonClosure.no_dirty_of_not_dvd_5
#print axioms CoupledAutomatonClosure.no_dirty_of_not_dvd_7
#print axioms CoupledAutomatonClosure.not_dvd_3_pmin_bound
#print axioms CoupledAutomatonClosure.not_dvd_5_pmin_bound
#print axioms CoupledAutomatonClosure.not_dvd_7_pmin_bound
#print axioms CoupledAutomatonClosure.not_dvd_105_pmin_bound
#print axioms CoupledAutomatonClosure.no_dirty_of_coprime_46189
#print axioms CoupledAutomatonClosure.u105p_pmin_le_four_elevenths
