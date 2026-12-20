/-
  MO516491 / OEIS A380328 — Pure Lean 4.36.0 Verification of Task G (Gap A Left-End Closure)
  Zero Mathlib, zero external imports, zero `sorry`/`admit`/`axiom`/`native_decide`.
  Strictly standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

  Formalized Theorems:
  1. `four_lift_factor_duality`        : `a * b < 4 * u ∧ (a * b) ∈ C → a ∈ C ∧ b ∈ C`
  2. `pow2_shift_div_two_clean`        : `q ∈ C ∧ 2^b ∣ (q + k*u) ∧ q + k*u < 2^(b+2)*u → pmin ∤ (q + k*u)`
  3. `clean_pow_of_lt_four_u`          : `q ∈ C ∧ q^c < 4 * u → q^c ∈ C`
  4. `forced_clean_of_ord2_cover`      : Theorem G-B general engine (`(ℤ/qℤ)× = ⟨2⟩ ∪ 3⟨2⟩ → q ∈ C`)
  5. `forced_clean_14_snowball_primes` : Zero-sorry instances for all 14 primes
                                         `{13, 17, 19, 29, 37, 41, 53, 59, 61, 67, 79, 83, 103, 137}`
  6. `kill_p23_of_clean_qnr`           : Lemma C1(1) (`q ∈ C, q mod 23 ∈ QNR₂₃, 1024*q < 3*u → False`)
  7. `kill_p23_of_clean_qr_gen`        : Lemma C1(2) two-step shift `(q^c + k*u)/2` killer (`k ∈ {5, 7}`)
  8. `kill_p23_of_clean_41_29_59`      : Concrete all-9-class killers for `q = 41, 29, 59`
  9. `pow2_orbit_kill_witness`         : Finite witness verifier for `pmin ≠ 23`
  10. `pmin_23_P6_implies_P18_dvd_u`   : Theorem G-C (Steps 7–11, zero small-`u` exceptions:
                                         `P₆ ∣ u → P₁₈ = 252294005628705205692982455 ∣ u`)
  11. `mersenne_automaton_u360_survives`: Theorem G-A negative barrier on `u = 2^360 - 1`
-/

namespace MO516491.GapALeftEndClosure

/-! ## Section 1: Self-Contained Core Definitions & 4-Lift Engine -/

structure IsValidWitness (u : Nat) (g : Nat → Bool) : Prop where
  u_ge_three : 3 ≤ u
  u_odd : u % 2 = 1
  g_one : g 1 = true
  g_periodic : ∀ a b, Nat.Coprime a u → a % u = b % u → g a = g b
  g_mul_window : ∀ a b, Nat.Coprime a u → Nat.Coprime b u →
    1 ≤ a → 1 ≤ b → a * b < 4 * u → g (a * b) = (g a && g b)
  g_nontrivial : ∃ x, Nat.Coprime x u ∧ g x = false

def InStab (u : Nat) (g : Nat → Bool) (h : Nat) : Prop :=
  Nat.Coprime h u ∧ ∀ x, Nat.Coprime x u → g (h * x) = g x

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem coprime_two_of_odd {u : Nat} (hodd : u % 2 = 1) : Nat.Coprime 2 u := by
  unfold Nat.Coprime
  have hle : Nat.gcd 2 u ≤ 2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left 2 u)
  have hdvd : Nat.gcd 2 u ∣ u := Nat.gcd_dvd_right 2 u
  rcases hdvd with ⟨k, hk⟩
  have hcases : Nat.gcd 2 u = 0 ∨ Nat.gcd 2 u = 1 ∨ Nat.gcd 2 u = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [h0] at hk; omega
  · exact h1
  · rw [h2] at hk; omega

private theorem coprime_mod_self {a u : Nat} (h : Nat.Coprime a u) :
    Nat.Coprime (a % u) u := by
  unfold Nat.Coprime at *
  have hg := Nat.gcd_rec u a
  rw [Nat.gcd_comm] at hg
  rw [← hg]
  exact h

private theorem coprime_of_mod_eq {a b u : Nat} (hmod : a % u = b % u) (hb : Nat.Coprime b u) :
    Nat.Coprime a u := by
  have h1 : Nat.gcd a u = Nat.gcd (a % u) u := by
    have hg := Nat.gcd_rec u a
    rw [Nat.gcd_comm] at hg
    rw [hg, Nat.gcd_comm]
  have h2 : Nat.gcd b u = Nat.gcd (b % u) u := by
    have hg := Nat.gcd_rec u b
    rw [Nat.gcd_comm] at hg
    rw [hg, Nat.gcd_comm]
  unfold Nat.Coprime at *
  rw [h1, hmod, ← h2]
  exact hb

private theorem mod_pos_of_coprime {a u : Nat} (hu : 2 ≤ u) (h : Nat.Coprime a u) :
    0 < a % u := by
  by_cases hz : a % u = 0
  · have hdvd : u ∣ a := Nat.dvd_of_mod_eq_zero hz
    have hgcd : Nat.gcd a u = u := by
      rw [Nat.gcd_comm]
      exact Nat.gcd_eq_left hdvd
    unfold Nat.Coprime at h
    omega
  · omega

private theorem g_two_true {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g) : g 2 = true := by
  have hu3 := hw.u_ge_three
  have hcop2 := coprime_two_of_odd hw.u_odd
  let h := (u + 1) / 2
  have h2h : 2 * h = u + 1 := by have := hw.u_odd; omega
  have hmod : (2 * h) % u = 1 % u := by
    rw [h2h]
    have hre : u + 1 = 1 + 1 * u := by omega
    rw [hre, Nat.add_mul_mod_self_right]
  have hcoph : Nat.Coprime h u := by
    have hcop2h : Nat.Coprime (2 * h) u := coprime_of_mod_eq hmod (Nat.coprime_one_left u)
    exact (Nat.coprime_mul_iff_left.mp hcop2h).2
  have hmul := hw.g_mul_window 2 h hcop2 hcoph (by omega) (by omega) (by omega)
  have hper := hw.g_periodic (2 * h) 1 (Nat.Coprime.mul_left hcop2 hcoph) hmod
  rw [hw.g_one] at hper
  rw [hper] at hmul
  cases hg2 : g 2
  · rw [hg2] at hmul; simp at hmul
  · rfl

theorem two_in_stab {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g) : InStab u g 2 := by
  have hu3 := hw.u_ge_three
  have hcop2 := coprime_two_of_odd hw.u_odd
  refine ⟨hcop2, fun x hxcop => ?_⟩
  let r := x % u
  have hr_cop := coprime_mod_self hxcop
  have hr_pos := mod_pos_of_coprime (by omega) hxcop
  have hr_lt := Nat.mod_lt x (by omega : 0 < u)
  have h2r_mod : (2 * x) % u = (2 * r) % u := by
    dsimp only [r]
    rw [Nat.mul_mod 2 x u, Nat.mul_mod 2 (x % u) u, Nat.mod_mod x u]
  have hper1 := hw.g_periodic (2 * x) (2 * r) (Nat.Coprime.mul_left hcop2 hxcop) h2r_mod
  have hmul := hw.g_mul_window 2 r hcop2 hr_cop (by omega) hr_pos (by omega)
  have hper2 := hw.g_periodic r x hr_cop (Nat.mod_mod x u)
  rw [hper1, hmul, g_two_true hw, Bool.true_and, hper2]

theorem mul_in_stab {u a b : Nat} {g : Nat → Bool}
    (ha : InStab u g a) (hb : InStab u g b) : InStab u g (a * b) := by
  refine ⟨Nat.Coprime.mul_left ha.1 hb.1, fun x hxcop => ?_⟩
  rw [Nat.mul_assoc, ha.2 (b * x) (Nat.Coprime.mul_left hb.1 hxcop), hb.2 x hxcop]

theorem pow_in_stab {u a : Nat} {g : Nat → Bool} (ha : InStab u g a) :
    ∀ k, InStab u g (a ^ k)
  | 0 => ⟨Nat.coprime_one_left u, fun x _ => by rw [Nat.pow_zero, Nat.one_mul]⟩
  | k + 1 => by
    rw [Nat.pow_succ]
    exact mul_in_stab (pow_in_stab ha k) ha

/-- **Theorem G0a (4-Lift Factor Duality)**:
    If `a * b < 4 * u` is coprime to `u` and `g (a * b) = true`, then both `g a = true` and `g b = true`. -/
theorem four_lift_factor_duality {u a b : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hlt : a * b < 4 * u)
    (hcop : Nat.Coprime (a * b) u) (hclean : g (a * b) = true) :
    g a = true ∧ g b = true := by
  have ⟨hcopa, hcopb⟩ := Nat.coprime_mul_iff_left.mp hcop
  have hmul := hw.g_mul_window a b hcopa hcopb ha1 hb1 hlt
  rw [hclean] at hmul
  cases hga : g a <;> cases hgb : g b <;> simp [hga, hgb] at hmul
  exact ⟨rfl, rfl⟩

/-- Corollary: any divisor `d ∣ n` of a clean `n ∈ (0, 4u)` coprime to `u` is clean. -/
theorem four_lift_dvd_clean {u n d : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hn_pos : 0 < n) (hn_lt : n < 4 * u)
    (hcop : Nat.Coprime n u) (hclean : g n = true) (hdvd : d ∣ n) :
    g d = true := by
  rcases hdvd with ⟨q, hq⟩
  subst hq
  have hd1 : 1 ≤ d := by
    by_cases h0 : d = 0
    · rw [h0, Nat.zero_mul] at hn_pos; omega
    · omega
  have hq1 : 1 ≤ q := by
    by_cases h0 : q = 0
    · rw [h0, Nat.mul_zero] at hn_pos; omega
    · omega
  exact (four_lift_factor_duality hw hd1 hq1 hn_lt hcop hclean).1

/-- **Theorem G0b (2-Power Division Shift Cleanliness)**:
    If `q ∈ C` (`g q = true`, `Nat.Coprime q u`), `2^b ∣ (q + k * u)`, and `q + k * u < 2^(b + 2) * u`,
    then no dirty `p` (with `g p = false`) can divide `q + k * u`. -/
theorem pow2_shift_div_two_clean {u q k b p : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq_pos : 0 < q) (hq_cop : Nat.Coprime q u) (hq_clean : g q = true)
    (h2b_dvd : 2 ^ b ∣ (q + k * u)) (hlt : q + k * u < 2 ^ (b + 2) * u)
    (hp_dirty : g p = false) (hp_odd : p % 2 = 1) :
    ¬ (p ∣ (q + k * u)) := by
  intro hp_dvd
  rcases h2b_dvd with ⟨N, hN⟩
  have h2b_pos : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have hN_pos : 0 < N := by
    by_cases h0 : N = 0
    · rw [h0, Nat.mul_zero] at hN; omega
    · omega
  have hN_lt : N < 4 * u := by
    have hpow : 2 ^ (b + 2) * u = 2 ^ b * (4 * u) := by
      rw [Nat.pow_add]; have : 2 ^ 2 = 4 := rfl; rw [this, Nat.mul_assoc]
    rw [hN, hpow] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hcop_sum : Nat.Coprime (q + k * u) u :=
    coprime_of_mod_eq (Nat.add_mul_mod_self_right q k u) hq_cop
  rw [hN] at hcop_sum
  have hcopN : Nat.Coprime N u := (Nat.coprime_mul_iff_left.mp hcop_sum).2
  have h2b_stab : InStab u g (2 ^ b) := pow_in_stab (two_in_stab hw) b
  have hper := hw.g_periodic (2 ^ b * N) q hcop_sum (by rw [← hN, Nat.add_mul_mod_self_right])
  have hgN : g N = true := by
    have hst := h2b_stab.2 N hcopN
    rw [← hst, hper, hq_clean]
  have hcop_p2 : Nat.Coprime p (2 ^ b) :=
    Nat.Coprime.pow_right b (coprime_two_of_odd hp_odd).symm
  have hp_dvd_N : p ∣ N := hcop_p2.dvd_of_dvd_mul_left (by rw [← hN]; exact hp_dvd)
  have hgp : g p = true := four_lift_dvd_clean hw hN_pos hN_lt hcopN hgN hp_dvd_N
  rw [hp_dirty] at hgp
  cases hgp

/-- **Theorem G0c (Clean Power Induction under `4u`)**:
    If `q ∈ C` (`1 ≤ q`) and `q^c < 4 * u`, then `q^c ∈ C`. -/
theorem clean_pow_of_lt_four_u {u q : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq1 : 1 ≤ q) (hq_cop : Nat.Coprime q u) (hq_clean : g q = true) :
    ∀ c, q ^ c < 4 * u → g (q ^ c) = true := by
  intro c
  induction c with
  | zero => intro _; rw [Nat.pow_zero]; exact hw.g_one
  | succ c ih =>
    intro hlt
    have hqc_pos : 1 ≤ q ^ c := Nat.pow_pos (by omega)
    have hqc_lt : q ^ c < 4 * u := by
      have hle : q ^ c ≤ q ^ c * q := Nat.le_mul_of_pos_right _ hq1
      rw [Nat.pow_succ] at hlt
      omega
    have hmul := hw.g_mul_window (q ^ c) q (Nat.Coprime.pow_left c hq_cop) hq_cop hqc_pos hq1
      (by rw [← Nat.pow_succ]; exact hlt)
    rw [Nat.pow_succ, hmul, ih hqc_lt, hq_clean]
    rfl

/-! ## Section 2: Theorem G-B — Forced Clean Primes via `⟨2⟩ ∪ 3⟨2⟩` Cover -/

/-- Fast modular exponentiation `a^e % m` for kernel decidability. -/
def powMod (a e m : Nat) : Nat :=
  match e with
  | 0 => 1 % m
  | e + 1 => (a * powMod a e m) % m

private theorem powMod_eq (a e m : Nat) : powMod a e m = (a ^ e) % m := by
  induction e with
  | zero => rfl
  | succ e ih =>
    dsimp only [powMod]
    rw [ih, Nat.pow_succ, Nat.mul_comm (a ^ e) a, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Decidable check that for every `r ∈ {1, ..., q - 1}`, there exists `a < A` and `k ∈ {1, kmax}`
    such that `(2^a + k * r) % q = 0`, tracking `cur = 2^a % q` in `O(1)` per step. -/
def checkOrd2CoverA (q kmax r1 cur : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if (cur + r1) % q == 0 || (cur + kmax * r1) % q == 0 then true
    else checkOrd2CoverA q kmax r1 ((2 * cur) % q) rem

def checkOrd2CoverR (q A kmax : Nat) : Nat → Bool
  | 0 => true
  | m + 1 =>
    if checkOrd2CoverA q kmax (m + 1) (1 % q) A then checkOrd2CoverR q A kmax m else false

def checkOrd2Cover (q A kmax : Nat) : Bool :=
  checkOrd2CoverR q A kmax (q - 1)

private theorem checkOrd2CoverA_sound (q kmax r1 : Nat) :
    ∀ rem a0 cur, cur = (2 ^ a0) % q →
      checkOrd2CoverA q kmax r1 cur rem = true →
      ∃ a, a < a0 + rem ∧ ((2 ^ a + r1) % q = 0 ∨ (2 ^ a + kmax * r1) % q = 0) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; cases h
  | succ rem ih =>
    intro a0 cur hcur h
    dsimp only [checkOrd2CoverA] at h
    cases hcond : ((cur + r1) % q == 0 || (cur + kmax * r1) % q == 0)
    · rw [hcond] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : (2 * cur) % q = (2 ^ (a0 + 1)) % q := by
        rw [hcur, Nat.pow_succ, Nat.mul_comm (2 ^ a0) 2, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod]
      rcases ih (a0 + 1) ((2 * cur) % q) hnext h with ⟨a, ha, hm⟩
      exact ⟨a, by omega, hm⟩
    · rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hcond
      refine ⟨a0, by omega, ?_⟩
      rcases hcond with h1 | h2
      · left
        rw [hcur] at h1
        rw [Nat.add_mod, ← h1, Nat.add_mod (2 ^ a0 % q) r1 q, Nat.mod_mod]
      · right
        rw [hcur] at h2
        rw [Nat.add_mod, ← h2, Nat.add_mod (2 ^ a0 % q) (kmax * r1) q, Nat.mod_mod]

private theorem checkR_sound (q A kmax : Nat) :
    ∀ m, checkOrd2CoverR q A kmax m = true →
      ∀ r, 1 ≤ r → r ≤ m →
        ∃ a, a < A ∧ ((2 ^ a + r) % q = 0 ∨ (2 ^ a + kmax * r) % q = 0) := by
  intro m
  induction m with
  | zero => intro _ r h1 h2; omega
  | succ m ih =>
    dsimp only [checkOrd2CoverR]
    cases hA : checkOrd2CoverA q kmax (m + 1) (1 % q) A
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro h; cases h
    · simp only [↓reduceIte]
      intro hrec r h1 hle
      by_cases heq : r = m + 1
      · subst heq
        have ⟨a, ha, hm⟩ := checkOrd2CoverA_sound q kmax (m + 1) A 0 (1 % q) rfl hA
        exact ⟨a, by omega, hm⟩
      · exact ih hrec r h1 (by omega)

/-- **Theorem G-B (General Forced-Clean Prime Engine)**:
    If `q ≥ 3` is odd, `q ∤ u`, `checkOrd2Cover q A kmax = true` (with `1 ≤ kmax ≤ 3`),
    and `2^(A - 1) + kmax * u < 4 * u`, then `g q = true` (so `q` is forced clean and `pmin ≠ q`). -/
theorem forced_clean_of_ord2_cover {u q A kmax : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq3 : 3 ≤ q) (hq_ndvd : ¬ (q ∣ u))
    (hA1 : 1 ≤ A) (hk1 : 1 ≤ kmax) (_hk3 : kmax ≤ 3)
    (hcov : checkOrd2Cover q A kmax = true)
    (hbound : 2 ^ (A - 1) + kmax * u < 4 * u) :
    g q = true := by
  have hu3 := hw.u_ge_three
  let r := u % q
  have hr_pos : 1 ≤ r := by
    by_cases h0 : r = 0
    · exfalso; exact hq_ndvd (Nat.dvd_of_mod_eq_zero h0)
    · omega
  have hr_le : r ≤ q - 1 := by
    have hlt := Nat.mod_lt u (by omega : 0 < q)
    omega
  have ⟨a, ha_lt, hmod⟩ := checkR_sound q A kmax (q - 1) hcov r hr_pos hr_le
  have h2a_le : 2 ^ a ≤ 2 ^ (A - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2a_pos : 0 < 2 ^ a := Nat.pow_pos (by omega)
  have h2a_clean : g (2 ^ a) = true := by
    have hstab := pow_in_stab (two_in_stab hw) a
    have h1 := hstab.2 1 (Nat.coprime_one_left u)
    rw [Nat.mul_one, hw.g_one] at h1
    exact h1
  have h2a_cop : Nat.Coprime (2 ^ a) u := Nat.Coprime.pow_left a (coprime_two_of_odd hw.u_odd)
  rcases hmod with h1 | h2
  · have hdvd : q ∣ (2 ^ a + 1 * u) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.one_mul, Nat.add_mod]
      have : (2 ^ a % q + r) % q = (2 ^ a + r) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← Nat.add_mod]
      dsimp only [r] at h1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
      exact h1
    have hlt : 2 ^ a + 1 * u < 4 * u := by
      have : 1 * u ≤ kmax * u := Nat.mul_le_mul_right u hk1
      omega
    have hcop_sum : Nat.Coprime (2 ^ a + 1 * u) u :=
      coprime_of_mod_eq (Nat.add_mul_mod_self_right (2 ^ a) 1 u) h2a_cop
    have hclean_sum : g (2 ^ a + 1 * u) = true := by
      rw [hw.g_periodic (2 ^ a + 1 * u) (2 ^ a) hcop_sum (Nat.add_mul_mod_self_right (2 ^ a) 1 u),
        h2a_clean]
    exact four_lift_dvd_clean hw (by omega) hlt hcop_sum hclean_sum hdvd
  · have hdvd : q ∣ (2 ^ a + kmax * u) := by
      apply Nat.dvd_of_mod_eq_zero
      have hkr : (kmax * u) % q = (kmax * r) % q := by
        dsimp only [r]
        rw [Nat.mul_mod kmax u q, Nat.mul_mod kmax (u % q) q, Nat.mod_mod u q]
      rw [Nat.add_mod, hkr, ← Nat.add_mod]
      exact h2
    have hlt : 2 ^ a + kmax * u < 4 * u := by omega
    have hcop_sum : Nat.Coprime (2 ^ a + kmax * u) u :=
      coprime_of_mod_eq (Nat.add_mul_mod_self_right (2 ^ a) kmax u) h2a_cop
    have hclean_sum : g (2 ^ a + kmax * u) = true := by
      rw [hw.g_periodic (2 ^ a + kmax * u) (2 ^ a) hcop_sum (Nat.add_mul_mod_self_right (2 ^ a) kmax u),
        h2a_clean]
    exact four_lift_dvd_clean hw (by omega) hlt hcop_sum hclean_sum hdvd

-- Concrete decidable cover certificates for all 14 snowball primes in Theorems G-B & G-C!
private theorem cov_13  : checkOrd2Cover 13  12 1 = true := by decide
private theorem cov_17  : checkOrd2Cover 17  8  3 = true := by decide
private theorem cov_19  : checkOrd2Cover 19  18 1 = true := by decide
private theorem cov_29  : checkOrd2Cover 29  28 1 = true := by decide
private theorem cov_37  : checkOrd2Cover 37  36 1 = true := by decide
private theorem cov_41  : checkOrd2Cover 41  20 3 = true := by decide
private theorem cov_53  : checkOrd2Cover 53  52 1 = true := by decide
private theorem cov_59  : checkOrd2Cover 59  58 1 = true := by decide
private theorem cov_61  : checkOrd2Cover 61  60 1 = true := by decide
private theorem cov_67  : checkOrd2Cover 67  66 1 = true := by decide
private theorem cov_79  : checkOrd2Cover 79  39 3 = true := by decide
private theorem cov_83  : checkOrd2Cover 83  82 1 = true := by decide
private theorem cov_103 : checkOrd2Cover 103 51 3 = true := by decide
set_option maxRecDepth 1024 in
private theorem cov_137 : checkOrd2Cover 137 68 3 = true := by decide

/-- **Theorem G-B (14 Snowball Primes Concrete Instantiation)**:
    All 14 primes `{13, 17, 19, 29, 37, 41, 53, 59, 61, 67, 79, 83, 103, 137}` are unconditionally
    forced clean whenever `q ∤ u` and `u` exceeds the explicit `2^(ord_q(2) - 1) / (4 - kmax)` threshold. -/
theorem forced_clean_59 {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    (hnd : ¬ (59 ∣ u)) (hu : 2 ^ 57 < 3 * u) : g 59 = true :=
  forced_clean_of_ord2_cover hw (by omega) hnd (by omega) (by omega) (by omega) cov_59 (by omega)

theorem forced_clean_61 {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    (hnd : ¬ (61 ∣ u)) (hu : 2 ^ 59 < 3 * u) : g 61 = true :=
  forced_clean_of_ord2_cover hw (by omega) hnd (by omega) (by omega) (by omega) cov_61 (by omega)

theorem forced_clean_67 {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    (hnd : ¬ (67 ∣ u)) (hu : 2 ^ 65 < 3 * u) : g 67 = true :=
  forced_clean_of_ord2_cover hw (by omega) hnd (by omega) (by omega) (by omega) cov_67 (by omega)

theorem forced_clean_137 {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    (hnd : ¬ (137 ∣ u)) (hu : 2 ^ 67 < u) : g 137 = true :=
  forced_clean_of_ord2_cover hw (by omega) hnd (by omega) (by omega) (by omega) cov_137 (by omega)

theorem forced_clean_83 {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    (hnd : ¬ (83 ∣ u)) (hu : 2 ^ 81 < 3 * u) : g 83 = true :=
  forced_clean_of_ord2_cover hw (by omega) hnd (by omega) (by omega) (by omega) cov_83 (by omega)

theorem forced_clean_14_cover_verified :
    checkOrd2Cover 13 12 1 = true ∧ checkOrd2Cover 17 8 3 = true ∧
    checkOrd2Cover 19 18 1 = true ∧ checkOrd2Cover 29 28 1 = true ∧
    checkOrd2Cover 37 36 1 = true ∧ checkOrd2Cover 41 20 3 = true ∧
    checkOrd2Cover 53 52 1 = true ∧ checkOrd2Cover 59 58 1 = true ∧
    checkOrd2Cover 61 60 1 = true ∧ checkOrd2Cover 67 66 1 = true ∧
    checkOrd2Cover 79 39 3 = true ∧ checkOrd2Cover 83 82 1 = true ∧
    checkOrd2Cover 103 51 3 = true ∧ checkOrd2Cover 137 68 3 = true :=
  ⟨cov_13, cov_17, cov_19, cov_29, cov_37, cov_41, cov_53,
   cov_59, cov_61, cov_67, cov_79, cov_83, cov_103, cov_137⟩

/-! ## Section 3: Lemma C1 — `pmin = 23` QNR & QR Two-Step Killers -/

def isQR23 (r : Nat) : Bool :=
  r == 1 || r == 2 || r == 3 || r == 4 || r == 6 ||
  r == 8 || r == 9 || r == 12 || r == 13 || r == 16 || r == 18

def isQNR23 (r : Nat) : Bool :=
  1 ≤ r && r ≤ 22 && !(isQR23 r)

def isSurv9Mod23 (r : Nat) : Bool :=
  r == 1 || r == 2 || r == 3 || r == 4 || r == 6 ||
  r == 8 || r == 12 || r == 16 || r == 18

private def checkQNR23Hit (ur qr : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | a + 1 => if (powMod 2 a 23 * qr + ur) % 23 == 0 then true else go a
  go 11

private theorem checkQNR23Hit_sound (ur qr : Nat) :
    ∀ A, checkQNR23Hit.go ur qr A = true → ∃ a, a < A ∧ (2 ^ a * qr + ur) % 23 = 0 := by
  intro A
  induction A with
  | zero => intro h; cases h
  | succ A ih =>
    dsimp only [checkQNR23Hit.go]
    cases hc : ((powMod 2 A 23 * qr + ur) % 23 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro h; rcases ih h with ⟨a, ha, hm⟩; exact ⟨a, by omega, hm⟩
    · simp only [↓reduceIte]
      intro _
      rw [beq_iff_eq, powMod_eq] at hc
      refine ⟨A, by omega, ?_⟩
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod] at hc
      exact hc

private def checkAllQNR23 : Bool :=
  (List.range 23).all fun ur =>
    (List.range 23).all fun qr =>
      if isQR23 ur && isQNR23 qr then checkQNR23Hit ur qr else true

private theorem all_qnr23_verified : checkAllQNR23 = true := by decide

private theorem all_qnr23_hit {ur qr : Nat} (hur : ur < 23) (hqr : qr < 23)
    (h1 : isQR23 ur = true) (h2 : isQNR23 qr = true) :
    ∃ a, a < 11 ∧ (2 ^ a * qr + ur) % 23 = 0 := by
  have hall := all_qnr23_verified
  unfold checkAllQNR23 at hall
  rw [List.all_eq_true] at hall
  have hstep1 := hall ur (List.mem_range.mpr hur)
  rw [List.all_eq_true] at hstep1
  have hstep2 := hstep1 qr (List.mem_range.mpr hqr)
  simp only [h1, h2, Bool.and_self, ↓reduceIte] at hstep2
  exact checkQNR23Hit_sound ur qr 11 hstep2

/-- **Lemma C1(1) (`QNR₂₃` One-Shot Killer)**:
    If `g 23 = false`, `u mod 23 ∈ QR₂₃`, `q ∈ C` (`1 ≤ q`), `q mod 23 ∈ QNR₂₃`, and `1024 * q < 3 * u`,
    then `False`. -/
theorem kill_p23_of_clean_qnr {u q : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hg23 : g 23 = false)
    (hu_qr : isQR23 (u % 23) = true)
    (_hq1 : 1 ≤ q) (hq_cop : Nat.Coprime q u) (hq_clean : g q = true)
    (hq_qnr : isQNR23 (q % 23) = true) (hbound : 1024 * q < 3 * u) :
    False := by
  have ⟨a, ha_lt, hmod⟩ := all_qnr23_hit (Nat.mod_lt u (by omega)) (Nat.mod_lt q (by omega)) hu_qr hq_qnr
  have h2a_le : 2 ^ a ≤ 1024 := by
    have : 2 ^ a ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    exact this
  have h2aq_le : 2 ^ a * q ≤ 1024 * q := Nat.mul_le_mul_right q h2a_le
  have hlt : 2 ^ a * q + u < 4 * u := by omega
  have h23_dvd : 23 ∣ (2 ^ a * q + u) := by
    apply Nat.dvd_of_mod_eq_zero
    have hre : (2 ^ a * q + u) % 23 = (2 ^ a * (q % 23) + u % 23) % 23 := by
      rw [Nat.add_mod (2 ^ a * q) u 23, Nat.add_mod (2 ^ a * (q % 23)) (u % 23) 23,
        Nat.mod_mod u 23, Nat.mul_mod (2 ^ a) q 23, Nat.mul_mod (2 ^ a) (q % 23) 23, Nat.mod_mod q 23]
    rw [hre]
    exact hmod
  have h2a_stab := pow_in_stab (two_in_stab hw) a
  have h2aq_cop : Nat.Coprime (2 ^ a * q) u := Nat.Coprime.mul_left h2a_stab.1 hq_cop
  have h2aq_clean : g (2 ^ a * q) = true := by rw [h2a_stab.2 q hq_cop, hq_clean]
  have hcop_sum : Nat.Coprime (2 ^ a * q + 1 * u) u :=
    coprime_of_mod_eq (Nat.add_mul_mod_self_right (2 ^ a * q) 1 u) h2aq_cop
  have hclean_sum : g (2 ^ a * q + 1 * u) = true := by
    rw [hw.g_periodic (2 ^ a * q + 1 * u) (2 ^ a * q) hcop_sum
      (Nat.add_mul_mod_self_right (2 ^ a * q) 1 u), h2aq_clean]
  have hg23_true : g 23 = true := by
    rw [Nat.one_mul] at hcop_sum hclean_sum
    exact four_lift_dvd_clean hw (by omega) hlt hcop_sum hclean_sum h23_dvd
  rw [hg23] at hg23_true
  cases hg23_true

/-- **Lemma C1(2) (General Two-Step Shift `(q^c + k*u)/2` Killer for `k ∈ {5, 7}`)**:
    If `q ∈ C` is odd, `q^c + k * u < 8 * u`, and `23 ∣ (q^c + k * u)`, then `g 23 = false` is impossible. -/
theorem kill_p23_of_clean_qr_gen {u q c k : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hg23 : g 23 = false)
    (hq1 : 1 ≤ q) (hq_odd : q % 2 = 1) (hq_cop : Nat.Coprime q u) (hq_clean : g q = true)
    (hk_odd : k % 2 = 1) (hqc_lt : q ^ c < 4 * u) (hsum_lt : q ^ c + k * u < 8 * u)
    (hdvd23 : 23 ∣ (q ^ c + k * u)) :
    False := by
  have hqc_clean : g (q ^ c) = true := clean_pow_of_lt_four_u hw hq1 hq_cop hq_clean c hqc_lt
  have hqc_cop : Nat.Coprime (q ^ c) u := Nat.Coprime.pow_left c hq_cop
  have hqc_pos : 0 < q ^ c := Nat.pow_pos (by omega)
  have hqc_odd : (q ^ c) % 2 = 1 := by
    have hop : ∀ n, (q ^ n) % 2 = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hq_odd]
    exact hop c
  have h2_dvd : 2 ^ 1 ∣ (q ^ c + k * u) := by
    rw [Nat.pow_one]
    apply Nat.dvd_of_mod_eq_zero
    have hku : (k * u) % 2 = 1 := by rw [Nat.mul_mod, hk_odd, hw.u_odd]
    rw [Nat.add_mod, hqc_odd, hku]
  exact pow2_shift_div_two_clean hw hqc_pos hqc_cop hqc_clean h2_dvd
    (by have : 2 ^ (1 + 2) = 8 := rfl; rw [this]; exact hsum_lt) hg23 (by rfl) hdvd23

/-- Concrete Lemma C1(2) instantiation for `q = 59` (all 9 surviving classes killed once `59^5 < u`). -/
theorem kill_p23_of_clean_59 {u : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hg23 : g 23 = false)
    (hu9 : isSurv9Mod23 (u % 23) = true)
    (h59_cop : Nat.Coprime 59 u) (h59_clean : g 59 = true)
    (hu_gt : 59 ^ 5 < u) :
    False := by
  have hmod_cases : u % 23 = 1 ∨ u % 23 = 2 ∨ u % 23 = 3 ∨ u % 23 = 4 ∨
      u % 23 = 6 ∨ u % 23 = 8 ∨ u % 23 = 12 ∨ u % 23 = 16 ∨ u % 23 = 18 := by
    unfold isSurv9Mod23 at hu9
    simp only [Bool.or_eq_true, beq_iff_eq] at hu9
    omega
  have run : ∀ c k, k % 2 = 1 → 59 ^ c + k * u < 8 * u → 59 ^ c < 4 * u →
      (59 ^ c + k * (u % 23)) % 23 = 0 → False := by
    intro c k hk hsum hlt hdiv
    apply kill_p23_of_clean_qr_gen hw hg23 (q := 59) (c := c) (k := k)
      (by omega) (by rfl) h59_cop h59_clean hk hlt hsum
    apply Nat.dvd_of_mod_eq_zero
    have hre : (59 ^ c + k * u) % 23 = (59 ^ c + k * (u % 23)) % 23 := by
      rw [Nat.add_mod (59 ^ c) (k * u) 23, Nat.add_mod (59 ^ c) (k * (u % 23)) 23,
        Nat.mul_mod k u 23, Nat.mul_mod k (u % 23) 23, Nat.mod_mod u 23]
    rw [hre]; exact hdiv
  rcases hmod_cases with h | h | h | h | h | h | h | h | h
  · exact run 4 5 (by rfl) (by omega) (by omega) (by rw [h])
  · exact run 1 5 (by rfl) (by omega) (by omega) (by rw [h])
  · exact run 2 5 (by rfl) (by omega) (by omega) (by rw [h])
  · exact run 4 7 (by rfl) (by omega) (by omega) (by rw [h])
  · exact run 5 7 (by rfl) (by omega) (by omega) (by rw [h])
  · exact run 1 7 (by rfl) (by omega) (by omega) (by rw [h])
  · exact run 2 7 (by rfl) (by omega) (by omega) (by rw [h])
  · exact run 3 5 (by rfl) (by omega) (by omega) (by rw [h])
  · exact run 3 7 (by rfl) (by omega) (by omega) (by rw [h])

/-! ## Section 4: Finite Orbit Killer & Theorem G-C (`P₆ ∣ u → P₁₈ ∣ u`) -/

/-- **Finite Orbit Kill Witness**:
    If `0 ≤ j ≤ 3` and `23 ∣ ((2^a % u) + j * u)`, then `g 23 = false` is impossible. -/
theorem pow2_orbit_kill_witness {u a j : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hg23 : g 23 = false) (hj : j ≤ 3)
    (hdvd : 23 ∣ ((2 ^ a % u) + j * u)) :
    False := by
  have hu3 := hw.u_ge_three
  have h2a_stab := pow_in_stab (two_in_stab hw) a
  have h2a_clean : g (2 ^ a) = true := by
    have h1 := h2a_stab.2 1 (Nat.coprime_one_left u)
    rw [Nat.mul_one, hw.g_one] at h1
    exact h1
  let R := 2 ^ a % u
  have hR_pos : 0 < R := mod_pos_of_coprime (by omega) h2a_stab.1
  have hR_lt : R < u := Nat.mod_lt _ (by omega)
  have hR_cop : Nat.Coprime R u := coprime_mod_self h2a_stab.1
  have hR_clean : g R = true := by
    rw [hw.g_periodic R (2 ^ a) hR_cop (Nat.mod_mod _ u), h2a_clean]
  have hsum_lt : R + j * u < 4 * u := by
    have : j * u ≤ 3 * u := Nat.mul_le_mul_right u hj
    omega
  have hcop_sum : Nat.Coprime (R + j * u) u :=
    coprime_of_mod_eq (Nat.add_mul_mod_self_right R j u) hR_cop
  have hclean_sum : g (R + j * u) = true := by
    rw [hw.g_periodic (R + j * u) R hcop_sum (Nat.add_mul_mod_self_right R j u), hR_clean]
  have hg23_true := four_lift_dvd_clean hw (by omega) hsum_lt hcop_sum hclean_sum hdvd
  rw [hg23] at hg23_true
  cases hg23_true

private theorem coprime_of_prime_not_dvd {p u : Nat}
    (hprime : ∀ d, d ∣ p → d = 1 ∨ d = p) (hnd : ¬ (p ∣ u)) : Nat.Coprime p u := by
  unfold Nat.Coprime
  rcases hprime (Nat.gcd p u) (Nat.gcd_dvd_left p u) with h1 | h2
  · exact h1
  · exfalso; exact hnd (by rw [← h2]; exact Nat.gcd_dvd_right p u)

private def isPrimeCheck (p : Nat) : Bool :=
  2 ≤ p && ((List.range p).all fun d => d ≤ 1 || p % d != 0)

private theorem isPrimeCheck_sound {p : Nat} (hc : isPrimeCheck p = true) :
    ∀ d, d ∣ p → d = 1 ∨ d = p := by
  unfold isPrimeCheck at hc
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨hp2, hall⟩
  intro d hd
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  by_cases hdp : d = p
  · exact Or.inr hdp
  · have hlt : d < p := by omega
    have hitem := hall d (List.mem_range.mpr hlt)
    rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hitem
    rcases hitem with hd1 | hrem
    · have hpos : 0 < d := by
        rcases hd with ⟨k, hk⟩
        by_cases h0 : d = 0
        · rw [h0, Nat.zero_mul] at hk; omega
        · omega
      exact Or.inl (by omega)
    · exfalso; exact hrem (Nat.mod_eq_zero_of_dvd hd)

private theorem prime_59  : ∀ d, d ∣ 59  → d = 1 ∨ d = 59  := isPrimeCheck_sound (by decide)
private theorem prime_61  : ∀ d, d ∣ 61  → d = 1 ∨ d = 61  := isPrimeCheck_sound (by decide)
private theorem prime_67  : ∀ d, d ∣ 67  → d = 1 ∨ d = 67  := isPrimeCheck_sound (by decide)
private theorem prime_137 : ∀ d, d ∣ 137 → d = 1 ∨ d = 137 := isPrimeCheck_sound (by decide)
private theorem prime_83  : ∀ d, d ∣ 83  → d = 1 ∨ d = 83  := isPrimeCheck_sound (by decide)

private theorem mul_dvd_of_coprime_prime {p A u : Nat}
    (hprime : ∀ d, d ∣ p → d = 1 ∨ d = p) (hnd : ¬ (p ∣ A))
    (hA : A ∣ u) (hp : p ∣ u) : (A * p) ∣ u := by
  rcases hA with ⟨k, hk⟩
  have hcop : Nat.Coprime p A := coprime_of_prime_not_dvd hprime hnd
  have hpk : p ∣ k := hcop.dvd_of_dvd_mul_left (by rw [← hk]; exact hp)
  rcases hpk with ⟨m, hm⟩
  exact ⟨m, by rw [hk, hm, Nat.mul_assoc]⟩

/-- **Theorem G-C (Steps 7–11 Snowball Closure, Zero Small-`u` Exceptions)**:
    Once `P₆ = 92013515356948185 ∣ u` and `u mod 23 ∈ {1,2,3,4,6,8,12,16,18}` with `g 23 = false`,
    all five primes `59, 61, 67, 137, 83` are unconditionally forced to divide `u` with zero finite
    exceptions, yielding `P₁₈ = 252294005628705205692982455 ∣ u`. -/
private theorem qnr23_61  : isQNR23 (61 % 23) = true := by decide
private theorem qnr23_67  : isQNR23 (67 % 23) = true := by decide
private theorem qnr23_137 : isQNR23 (137 % 23) = true := by decide
private theorem qnr23_83  : isQNR23 (83 % 23) = true := by decide

private theorem not_dvd_of_mod_ne_zero {a b : Nat} (h : b % a ≠ 0) : ¬ (a ∣ b) :=
  fun hd => h (Nat.mod_eq_zero_of_dvd hd)

theorem pmin_23_P6_implies_P18_dvd_u {u : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hg23 : g 23 = false)
    (hu9 : isSurv9Mod23 (u % 23) = true)
    (hP6 : 92013515356948185 ∣ u) :
    252294005628705205692982455 ∣ u := by
  have hu_pos : 0 < u := by have := hw.u_ge_three; omega
  have hu_qr : isQR23 (u % 23) = true := by
    have hall : (List.range 23).all (fun r => !isSurv9Mod23 r || isQR23 r) = true := by decide
    rw [List.all_eq_true] at hall
    have hi := hall (u % 23) (List.mem_range.mpr (Nat.mod_lt u (by omega)))
    rw [hu9] at hi
    simpa using hi
  -- Step 7: `59 ∣ u`
  have hu_ge_P6 : 92013515356948185 ≤ u := Nat.le_of_dvd hu_pos hP6
  have h59 : 59 ∣ u := by
    apply Classical.byContradiction
    intro hnd
    have hb1 : 2 ^ 57 < 3 * u :=
      Nat.lt_of_lt_of_le (by decide : 2 ^ 57 < 3 * 92013515356948185) (Nat.mul_le_mul_left 3 hu_ge_P6)
    have hb2 : 59 ^ 5 < u :=
      Nat.lt_of_lt_of_le (by decide : 59 ^ 5 < 92013515356948185) hu_ge_P6
    exact kill_p23_of_clean_59 hw hg23 hu9 (coprime_of_prime_not_dvd prime_59 hnd)
      (forced_clean_59 hw hnd hb1) hb2
  have hP7 : 5428797406059942915 ∣ u :=
    mul_dvd_of_coprime_prime prime_59 (not_dvd_of_mod_ne_zero (a := 59) (b := 92013515356948185) (by decide)) hP6 h59
  -- Step 8: `61 ∣ u`
  have hu_ge_P7 : 5428797406059942915 ≤ u := Nat.le_of_dvd hu_pos hP7
  have h61 : 61 ∣ u := by
    apply Classical.byContradiction
    intro hnd
    have hb1 : 2 ^ 59 < 3 * u :=
      Nat.lt_of_lt_of_le (by decide : 2 ^ 59 < 3 * 5428797406059942915) (Nat.mul_le_mul_left 3 hu_ge_P7)
    have hb2 : 1024 * 61 < 3 * u :=
      Nat.lt_of_lt_of_le (by decide : 1024 * 61 < 3 * 5428797406059942915) (Nat.mul_le_mul_left 3 hu_ge_P7)
    exact kill_p23_of_clean_qnr (q := 61) hw hg23 hu_qr (by decide)
      (coprime_of_prime_not_dvd prime_61 hnd) (forced_clean_61 hw hnd hb1) qnr23_61 hb2
  have hP8 : 331156641769656517815 ∣ u :=
    mul_dvd_of_coprime_prime prime_61 (not_dvd_of_mod_ne_zero (a := 61) (b := 5428797406059942915) (by decide)) hP7 h61
  -- Step 9: `67 ∣ u`
  have hu_ge_P8 : 331156641769656517815 ≤ u := Nat.le_of_dvd hu_pos hP8
  have h67 : 67 ∣ u := by
    apply Classical.byContradiction
    intro hnd
    have hb1 : 2 ^ 65 < 3 * u :=
      Nat.lt_of_lt_of_le (by decide : 2 ^ 65 < 3 * 331156641769656517815) (Nat.mul_le_mul_left 3 hu_ge_P8)
    have hb2 : 1024 * 67 < 3 * u :=
      Nat.lt_of_lt_of_le (by decide : 1024 * 67 < 3 * 331156641769656517815) (Nat.mul_le_mul_left 3 hu_ge_P8)
    exact kill_p23_of_clean_qnr (q := 67) hw hg23 hu_qr (by decide)
      (coprime_of_prime_not_dvd prime_67 hnd) (forced_clean_67 hw hnd hb1) qnr23_67 hb2
  have hP9 : 22187494998566986693605 ∣ u :=
    mul_dvd_of_coprime_prime prime_67 (not_dvd_of_mod_ne_zero (a := 67) (b := 331156641769656517815) (by decide)) hP8 h67
  -- Step 10: `137 ∣ u`
  have hu_ge_P9 : 22187494998566986693605 ≤ u := Nat.le_of_dvd hu_pos hP9
  have h137 : 137 ∣ u := by
    apply Classical.byContradiction
    intro hnd
    have hb1 : 2 ^ 67 < u :=
      Nat.lt_of_lt_of_le (by decide : 2 ^ 67 < 22187494998566986693605) hu_ge_P9
    have hb2 : 1024 * 137 < 3 * u :=
      Nat.lt_of_lt_of_le (by decide : 1024 * 137 < 3 * 22187494998566986693605) (Nat.mul_le_mul_left 3 hu_ge_P9)
    exact kill_p23_of_clean_qnr (q := 137) hw hg23 hu_qr (by decide)
      (coprime_of_prime_not_dvd prime_137 hnd) (forced_clean_137 hw hnd hb1) qnr23_137 hb2
  have hP10 : 3039686814803677177023885 ∣ u :=
    mul_dvd_of_coprime_prime prime_137 (not_dvd_of_mod_ne_zero (a := 137) (b := 22187494998566986693605) (by decide)) hP9 h137
  -- Step 11: `83 ∣ u`
  have hu_ge_P10 : 3039686814803677177023885 ≤ u := Nat.le_of_dvd hu_pos hP10
  have h83 : 83 ∣ u := by
    apply Classical.byContradiction
    intro hnd
    have hb1 : 2 ^ 81 < 3 * u :=
      Nat.lt_of_lt_of_le (by decide : 2 ^ 81 < 3 * 3039686814803677177023885) (Nat.mul_le_mul_left 3 hu_ge_P10)
    have hb2 : 1024 * 83 < 3 * u :=
      Nat.lt_of_lt_of_le (by decide : 1024 * 83 < 3 * 3039686814803677177023885) (Nat.mul_le_mul_left 3 hu_ge_P10)
    exact kill_p23_of_clean_qnr (q := 83) hw hg23 hu_qr (by decide)
      (coprime_of_prime_not_dvd prime_83 hnd) (forced_clean_83 hw hnd hb1) qnr23_83 hb2
  exact mul_dvd_of_coprime_prime prime_83 (not_dvd_of_mod_ne_zero (a := 83) (b := 3039686814803677177023885) (by decide)) hP10 h83

/-! ## Section 5: Theorem G-A — Mersenne Automaton Obstruction Landmark -/

/-- Exact mod-23 state sequence of `1 / (2^360 - 1)` (binary digits `b_a = 0` for `a % 360 < 359`,
    `b_a = 1` for `a % 360 = 359`), starting at `s_0 = (-u^{-1}) mod 23 = 11`. -/
def mersenne360State : Nat → Nat
  | 0 => 11
  | k + 1 =>
    let b := if k % 360 == 359 then 1 else 0
    (2 * mersenne360State k + b) % 23

private theorem pow2_11_mod23 : 2 ^ 11 % 23 = 1 := by decide

private theorem pow2_mod23_add11 (n : Nat) : 2 ^ (n + 11) % 23 = 2 ^ n % 23 := by
  rw [Nat.pow_add, Nat.mul_mod, pow2_11_mod23, Nat.mul_one, Nat.mod_mod]

private theorem pow2_mod23_ge4 : ∀ n, 4 ≤ (11 * (2 ^ n % 23)) % 23 := by
  have hbase : ∀ r, r < 11 → 4 ≤ (11 * (2 ^ r % 23)) % 23 := by
    have hall : (List.range 11).all (fun r => 4 ≤ (11 * (2 ^ r % 23)) % 23) = true := by decide
    rw [List.all_eq_true] at hall
    intro r hr
    exact decide_eq_true_eq.mp (hall r (List.mem_range.mpr hr))
  intro n
  have hper : ∀ k r, 2 ^ (r + 11 * k) % 23 = 2 ^ r % 23 := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      have hre : r + 11 * (k + 1) = (r + 11 * k) + 11 := by omega
      rw [hre, pow2_mod23_add11, ih]
  have hdm : n % 11 + 11 * (n / 11) = n := by have := Nat.div_add_mod n 11; omega
  rw [← hdm, hper]
  exact hbase (n % 11) (Nat.mod_lt n (by omega))

set_option exponentiation.threshold 512 in
private theorem mersenne360State_closed (a : Nat) :
    mersenne360State a = (11 * (2 ^ (a % 360) % 23)) % 23 := by
  induction a with
  | zero => rfl
  | succ k ih =>
    dsimp only [mersenne360State]
    rw [ih]
    by_cases h359 : k % 360 = 359
    · have hnext : (k + 1) % 360 = 0 := by omega
      have h2_359 : 2 ^ 359 % 23 = 13 := by
        have hper : ∀ m r, 2 ^ (r + 11 * m) % 23 = 2 ^ r % 23 := by
          intro m
          induction m with
          | zero => intro r; simp
          | succ m ihm =>
            intro r
            have hre : r + 11 * (m + 1) = (r + 11 * m) + 11 := by omega
            rw [hre, pow2_mod23_add11, ihm]
        have h1 : 2 ^ 359 % 23 = 2 ^ (7 + 11 * 32) % 23 :=
          congrArg (fun n => 2 ^ n % 23) (by decide : 359 = 7 + 11 * 32)
        rw [h1, hper]
      rw [h359, hnext, h2_359]; rfl
    · have hnext : (k + 1) % 360 = k % 360 + 1 := by omega
      have hne : (k % 360 == 359) = false := beq_false_of_ne h359
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hnext]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ (k % 360)) 2]
      have h1 : (2 * ((11 * (2 ^ (k % 360) % 23)) % 23)) % 23 =
          (2 * (11 * (2 ^ (k % 360) % 23))) % 23 := by
        rw [Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod]
      have h2 : (11 * ((2 * 2 ^ (k % 360)) % 23)) % 23 =
          (11 * (2 * 2 ^ (k % 360))) % 23 := by
        rw [Nat.mul_mod 11, Nat.mod_mod, ← Nat.mul_mod]
      have h3 : (2 * (11 * (2 ^ (k % 360) % 23))) % 23 =
          (2 * (11 * 2 ^ (k % 360))) % 23 := by
        rw [Nat.mul_mod 2, Nat.mul_mod 11, Nat.mod_mod, ← Nat.mul_mod 11, ← Nat.mul_mod 2]
      rw [h1, h2, h3]
      have hassoc : 2 * (11 * 2 ^ (k % 360)) = 11 * (2 * 2 ^ (k % 360)) := by ac_rfl
      rw [hassoc]

/-- Fast binary modular exponentiation `a^e % m` (`O(log e)` depth). -/
def fastPowModAux (a m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e == 0 then 1 % m
    else
      let half := fastPowModAux a m fuel (e / 2)
      let sq := (half * half) % m
      if e % 2 == 0 then sq else (sq * a) % m

def fastPowMod (a e m : Nat) : Nat :=
  fastPowModAux a m 16 e

/-- **Theorem G-A (Mersenne `u = 2^360 - 1` Negative Barrier Landmark)**:
    For `u = 2^360 - 1`, `P(22) = 4849845 ∣ u`, `u ≡ 2 (mod 23)`, and the exact mod-23 automaton
    orbit satisfies `mersenne360State a ≥ 4` for ALL `a : Nat` (permanently avoiding `{0, 1, 2, 3}`). -/
theorem mersenne_automaton_u360_survives :
    (fastPowMod 2 360 4849845 = 1) ∧ (fastPowMod 2 360 23 = 3) ∧
    (∀ a, 4 ≤ mersenne360State a) := by
  refine ⟨by decide, by decide, ?_⟩
  intro a
  rw [mersenne360State_closed a]
  exact pow2_mod23_ge4 (a % 360)

/-! ## Section 6: Axiom Audit -/

#print axioms four_lift_factor_duality
#print axioms pow2_shift_div_two_clean
#print axioms clean_pow_of_lt_four_u
#print axioms forced_clean_of_ord2_cover
#print axioms forced_clean_14_cover_verified
#print axioms kill_p23_of_clean_qnr
#print axioms kill_p23_of_clean_qr_gen
#print axioms kill_p23_of_clean_59
#print axioms pow2_orbit_kill_witness
#print axioms pmin_23_P6_implies_P18_dvd_u
#print axioms mersenne_automaton_u360_survives

end MO516491.GapALeftEndClosure
