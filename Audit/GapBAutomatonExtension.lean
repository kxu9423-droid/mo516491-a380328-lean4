/-
  MO #516491 — Task I Pure Lean 4.36.0 Formalization:
  Gap B Automaton Extension (Mod-17, Mod-19, Mod-13 T₂-Automata pushing
  the right-end bottleneck from 1155 | u to P(19) = 4,849,845 | u),
  F3 1-to-1 Residue Injection & Zero-2^ω(u) Bound, Odd-m Prime-in-Range,
  2-to-1 Twin Gap 2u Bound, and q-Smooth Modulus Exclusion.

  Zero Mathlib, zero external imports, zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

namespace MO516491.GapBAutomatonExtension

/-! ## Section 1: Self-Contained Core Definitions & Stabilizer Bootstrap -/

structure IsValidWitness (u : Nat) (g : Nat → Bool) : Prop where
  u_ge_three : 3 ≤ u
  u_odd : u % 2 = 1
  g_one : g 1 = true
  g_periodic : ∀ n m, Nat.Coprime n u → n % u = m % u → g n = g m
  g_mul_window : ∀ a b, Nat.Coprime a u → Nat.Coprime b u →
    1 ≤ a → 1 ≤ b → a * b ≤ 4 * u → g (a * b) = (g a && g b)
  g_nontrivial : ∃ x, Nat.Coprime x u ∧ g x = false

def InStab (u : Nat) (g : Nat → Bool) (a : Nat) : Prop :=
  Nat.Coprime a u ∧ ∀ x, Nat.Coprime x u → g (a * x) = g x

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def IsMinDirtyBound (u : Nat) (g : Nat → Bool) (pmin : Nat) : Prop :=
  ∀ n, 1 ≤ n → n < pmin → Nat.Coprime n u → g n = true

def IsSmoothLt (q N : Nat) : Prop :=
  1 ≤ N ∧ ∀ p, IsPrime p → p ∣ N → p < q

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

private theorem two_pow_gt_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_gt_self n
    rw [Nat.pow_succ]
    omega

private def iterateNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | j + 1, x => f (iterateNat f j x)

private theorem nat_pow_cast_int (a n : Nat) : ((a ^ n : Nat) : Int) = (a : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Int.pow_succ, ← ih]; rfl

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

private theorem exists_prime_factor : ∀ n : Nat, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hcomp : ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n
    · rcases hcomp with ⟨d, hd2, hdlt, hddvd⟩
      rcases ih d hdlt hd2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hddvd⟩
    · refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl n⟩
      intro d hd
      have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
      by_cases h1 : d = 1
      · left; exact h1
      · by_cases heq : d = n
        · right; exact heq
        · exfalso
          have h0 : d ≠ 0 := by intro hz; subst hz; rcases hd with ⟨k, hk⟩; simp at hk; omega
          exact hcomp ⟨d, by omega, by omega, hd⟩

private theorem g_true_of_smooth {u q : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g q) :
    ∀ n, IsSmoothLt q n → n ≤ 4 * u → Nat.Coprime n u → g n = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ⟨hn1, hsm⟩ hle hcop
    by_cases h1 : n = 1
    · subst h1; exact hw.g_one
    · rcases exists_prime_factor n (by omega) with ⟨p, hp, hpd⟩
      have hp_lt : p < q := hsm p hp hpd
      rcases hpd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_cases hz : k = 0
        · rw [hz, Nat.mul_zero] at hk; omega
        · omega
      have hk_lt : k < n := by
        have hp2 := hp.1
        have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk1
        omega
      have hk_sm : IsSmoothLt q k := ⟨hk1, fun r hr hrd => hsm r hr (Nat.dvd_trans hrd ⟨p, by rw [hk]; ac_rfl⟩)⟩
      have hcop_pk : Nat.Coprime (p * k) u := by rw [← hk]; exact hcop
      have hcop_p := (Nat.coprime_mul_iff_left.mp hcop_pk).1
      have hcop_k := (Nat.coprime_mul_iff_left.mp hcop_pk).2
      have hmul := hw.g_mul_window p k hcop_p hcop_k (by have := hp.1; omega) hk1 (by rw [← hk]; exact hle)
      rw [← hk] at hmul
      have hgp : g p = true := hpmin p (by have := hp.1; omega) hp_lt hcop_p
      have hgk : g k = true := ih k hk_lt hk_sm (by omega) hcop_k
      rw [hmul, hgp, hgk]; rfl

private theorem exists_dirty_prime_factor {u q : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g q)
    {n : Nat} (hn1 : 1 ≤ n) (hle : n ≤ 4 * u) (hcop : Nat.Coprime n u) (hd : g n = false) :
    ∃ p, IsPrime p ∧ p ∣ n ∧ q ≤ p ∧ Nat.Coprime p u ∧ g p = false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; rw [hw.g_one] at hd; cases hd
    · rcases exists_prime_factor n (by omega) with ⟨p, hp, hpd⟩
      rcases hpd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_cases hz : k = 0
        · rw [hz, Nat.mul_zero] at hk; omega
        · omega
      have hcop_pk : Nat.Coprime (p * k) u := by rw [← hk]; exact hcop
      have hcop_p := (Nat.coprime_mul_iff_left.mp hcop_pk).1
      have hcop_k := (Nat.coprime_mul_iff_left.mp hcop_pk).2
      have hmul := hw.g_mul_window p k hcop_p hcop_k (by have := hp.1; omega) hk1 (by rw [← hk]; exact hle)
      rw [← hk, hd] at hmul
      cases hgp : g p
      · have hqle : q ≤ p := by
          by_cases hlt : p < q
          · have := hpmin p (by have := hp.1; omega) hlt hcop_p
            rw [this] at hgp; cases hgp
          · omega
        exact ⟨p, hp, ⟨k, hk⟩, hqle, hcop_p, hgp⟩
      · rw [hgp, Bool.true_and] at hmul
        have hk_lt : k < n := by
          have hp2 := hp.1
          have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk1
          omega
        rcases ih k hk_lt hk1 (by omega) hcop_k hmul.symm with ⟨r, hrp, hrk, hqr, hcopr, hgr⟩
        exact ⟨r, hrp, Nat.dvd_trans hrk ⟨p, by rw [hk]; ac_rfl⟩, hqr, hcopr, hgr⟩

private theorem coprime_prime_of_not_dvd {p u : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ u)) :
    Nat.Coprime p u := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p u) (Nat.gcd_dvd_left p u) with h1 | h2
  · exact h1
  · exfalso; exact hnd (by rw [← h2]; exact Nat.gcd_dvd_right p u)

private theorem nat_dvd_diff_of_mod_eq {a b u : Nat} (h : a % u = b % u) (hle : a ≤ b) :
    u ∣ (b - a) := by
  have ha := Nat.div_add_mod a u
  have hb := Nat.div_add_mod b u
  refine ⟨b / u - a / u, ?_⟩
  rw [Nat.mul_sub]
  omega

private theorem mod_u_ne_of_odd_lt_two_u {a b u : Nat} (hodd : u % 2 = 1)
    (ha_odd : a % 2 = 1) (hb_odd : b % 2 = 1)
    (hab : a < b) (hb_lt : b < 2 * u) :
    a % u ≠ b % u := by
  intro heq
  rcases nat_dvd_diff_of_mod_eq heq (Nat.le_of_lt hab) with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_cases hz : k = 0
    · rw [hz, Nat.mul_zero] at hk; omega
    · omega
  have hk_lt : k < 2 := by
    by_cases h2 : 2 ≤ k
    · have := Nat.mul_le_mul_left u h2; omega
    · omega
  have hk1 : k = 1 := by omega
  rw [hk1, Nat.mul_one] at hk
  omega

private theorem odd_of_prime_gt_two {p : Nat} (hp : IsPrime p) (hgt : 2 < p) : p % 2 = 1 := by
  by_cases h : p % 2 = 0
  · have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.2 2 hd with h1 | h2 <;> omega
  · omega

/-! ## Section 2: F3 Core Uniqueness & Theorems F5, F6, F7, F8 (I2-A & I2-B) -/

private theorem f3_uniqueness {u q q' m1 m2 k1 k2 : Nat}
    (hq_sq : 4 * u < q * q) (hq'_prime : IsPrime q') (hq'_gt : q < q')
    (hk1 : 1 ≤ k1 ∧ k1 ≤ 3) (hk2 : 1 ≤ k2 ∧ k2 ≤ 3)
    (hm1 : 1 ≤ m1 ∧ m1 * q < u) (hm2 : 1 ≤ m2 ∧ m2 * q < u)
    (hd1 : q' ∣ m1 * q + k1 * u) (hd2 : q' ∣ m2 * q + k2 * u) :
    k2 * m1 = k1 * m2 := by
  have hq_pos : 0 < q := by
    by_cases hz : q = 0
    · subst hz; simp at hq_sq
    · omega
  have hcop_q'q : Nat.Coprime q' q := by
    apply coprime_prime_of_not_dvd hq'_prime
    intro hd
    have := Nat.le_of_dvd hq_pos hd
    omega
  have h1 : q' ∣ k2 * (m1 * q + k1 * u) := Nat.dvd_mul_left_of_dvd hd1 k2
  have h2 : q' ∣ k1 * (m2 * q + k2 * u) := Nat.dvd_mul_left_of_dvd hd2 k1
  have hk1m2_lt : k1 * m2 * q < 3 * u := by
    rw [Nat.mul_assoc]
    have : k1 * (m2 * q) ≤ 3 * (m2 * q) := Nat.mul_le_mul_right _ hk1.2
    omega
  have hk2m1_lt : k2 * m1 * q < 3 * u := by
    rw [Nat.mul_assoc]
    have : k2 * (m1 * q) ≤ 3 * (m1 * q) := Nat.mul_le_mul_right _ hk2.2
    omega
  by_cases hle : k1 * m2 ≤ k2 * m1
  · have heq : k2 * (m1 * q + k1 * u) = k1 * (m2 * q + k2 * u) + (k2 * m1 - k1 * m2) * q := by
      have hsub : (k2 * m1 - k1 * m2) * q + k1 * m2 * q = k2 * m1 * q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      have hL : k2 * (m1 * q + k1 * u) = k2 * m1 * q + k1 * k2 * u := by
        rw [Nat.mul_add]; ac_rfl
      have hR : k1 * (m2 * q + k2 * u) = k1 * m2 * q + k1 * k2 * u := by
        rw [Nat.mul_add]; ac_rfl
      rw [hL, hR]; omega
    have hd_diff : q' ∣ (k2 * m1 - k1 * m2) * q :=
      (Nat.dvd_add_right h2).mp (by rw [← heq]; exact h1)
    have hd_d : q' ∣ k2 * m1 - k1 * m2 := hcop_q'q.dvd_of_dvd_mul_right hd_diff
    have hsub_lt : (k2 * m1 - k1 * m2) * q < q * q := by
      rw [Nat.sub_mul]; omega
    have hd_lt_q : k2 * m1 - k1 * m2 < q := Nat.lt_of_mul_lt_mul_right hsub_lt
    by_cases h0 : k2 * m1 - k1 * m2 = 0
    · omega
    · exfalso
      have := Nat.le_of_dvd (by omega) hd_d
      omega
  · have hle' : k2 * m1 ≤ k1 * m2 := by omega
    have heq : k1 * (m2 * q + k2 * u) = k2 * (m1 * q + k1 * u) + (k1 * m2 - k2 * m1) * q := by
      have hsub : (k1 * m2 - k2 * m1) * q + k2 * m1 * q = k1 * m2 * q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle']
      have hL : k2 * (m1 * q + k1 * u) = k2 * m1 * q + k1 * k2 * u := by
        rw [Nat.mul_add]; ac_rfl
      have hR : k1 * (m2 * q + k2 * u) = k1 * m2 * q + k1 * k2 * u := by
        rw [Nat.mul_add]; ac_rfl
      rw [hL, hR]; omega
    have hd_diff : q' ∣ (k1 * m2 - k2 * m1) * q :=
      (Nat.dvd_add_right h1).mp (by rw [← heq]; exact h2)
    have hd_d : q' ∣ k1 * m2 - k2 * m1 := hcop_q'q.dvd_of_dvd_mul_right hd_diff
    have hsub_lt : (k1 * m2 - k2 * m1) * q < q * q := by
      rw [Nat.sub_mul]; omega
    have hd_lt_q : k1 * m2 - k2 * m1 < q := Nat.lt_of_mul_lt_mul_right hsub_lt
    by_cases h0 : k1 * m2 - k2 * m1 = 0
    · omega
    · exfalso
      have := Nat.le_of_dvd (by omega) hd_d
      omega

/-- **Theorem F5 (I2-A: F3 1-to-1 Residue Injection)**. -/
theorem F5_F3_ResidueInjection {u q : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g q)
    (_hq_prime : IsPrime q) (hq_dirty : g q = false) (hq_cop : Nat.Coprime q u)
    (hq_sq : 4 * u < q * q) :
    (∀ m, 1 ≤ m → m * q < u → Nat.Coprime m u →
      ∃ q', IsPrime q' ∧ q' ∣ m * q + u ∧ q < q' ∧ q' < 2 * u ∧
        Nat.Coprime q' u ∧ g q' = false) ∧
    (∀ m1 m2 q1' q2',
      1 ≤ m1 → m1 * q < u → 1 ≤ m2 → m2 * q < u →
      IsPrime q1' → q1' ∣ m1 * q + u → q ≤ q1' → q1' < 2 * u → Nat.Coprime q1' u →
      IsPrime q2' → q2' ∣ m2 * q + u → q ≤ q2' → q2' < 2 * u → Nat.Coprime q2' u →
      q1' % u = q2' % u → m1 = m2) := by
  have hu3 := hw.u_ge_three
  have hodd := hw.u_odd
  have hq_gt2 : 2 < q := by
    by_cases hle : q ≤ 2
    · have : q * q ≤ 4 := Nat.mul_le_mul hle hle; omega
    · omega
  constructor
  · intro m hm1 hmq hm_cop
    have hcop_mq : Nat.Coprime (m * q) u := Nat.Coprime.mul_left hm_cop hq_cop
    have hcop_add : Nat.Coprime (m * q + u) u :=
      coprime_of_mod_eq (Nat.add_mod_right (m * q) u).symm hcop_mq
    have hmul := hw.g_mul_window m q hm_cop hq_cop hm1 (by omega) (by omega)
    rw [hq_dirty, Bool.and_false] at hmul
    have hper := hw.g_periodic (m * q + u) (m * q) hcop_add (Nat.add_mod_right (m * q) u)
    rw [hmul] at hper
    rcases exists_dirty_prime_factor hw hpmin (n := m * q + u) (by omega) (by omega) hcop_add hper with
      ⟨q', hq'p, hq'd, hqq', hq'cop, hq'g⟩
    have hq'_ne : q' ≠ q := by
      intro heq; rw [heq] at hq'd
      have hu_d : q ∣ u := (Nat.dvd_add_right (Nat.dvd_mul_left q m)).mp hq'd
      have hgcd : Nat.gcd q u = q := Nat.gcd_eq_left hu_d
      unfold Nat.Coprime at hq_cop
      omega
    have hq'_lt : q' < 2 * u := by
      have hle := Nat.le_of_dvd (by omega) hq'd
      omega
    exact ⟨q', hq'p, hq'd, by omega, hq'_lt, hq'cop, hq'g⟩
  · intro m1 m2 q1' q2' hm1 hmq1 hm2 hmq2 hq1p hq1d hq1ge hq1lt hq1cop hq2p hq2d hq2ge hq2lt hq2cop hmod
    have hq1_odd := odd_of_prime_gt_two hq1p (by omega)
    have hq2_odd := odd_of_prime_gt_two hq2p (by omega)
    have hq_eq : q1' = q2' := by
      by_cases hlt : q1' < q2'
      · exact absurd hmod (mod_u_ne_of_odd_lt_two_u hodd hq1_odd hq2_odd hlt hq2lt)
      · by_cases hgt : q2' < q1'
        · exact absurd hmod.symm (mod_u_ne_of_odd_lt_two_u hodd hq2_odd hq1_odd hgt hq1lt)
        · omega
    subst hq_eq
    have hq1_ne : q1' ≠ q := by
      intro heq; rw [heq] at hq1d
      have hu_d : q ∣ u := (Nat.dvd_add_right (Nat.dvd_mul_left q m1)).mp hq1d
      have hgcd : Nat.gcd q u = q := Nat.gcd_eq_left hu_d
      unfold Nat.Coprime at hq_cop
      omega
    have huniq := f3_uniqueness (k1 := 1) (k2 := 1) hq_sq hq1p (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨hm1, hmq1⟩ ⟨hm2, hmq2⟩ (by simpa using hq1d) (by simpa using hq2d)
    omega

/-- **Theorem F6 (I2-A Corollary: Odd `m` Yields Dirty Prime Strictly Inside `(q, u)`)**. -/
theorem F6_F3_OddPrimeInRange {u q m : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g q)
    (hq_prime : IsPrime q) (hq_dirty : g q = false) (hq_cop : Nat.Coprime q u)
    (hm1 : 1 ≤ m) (hmq : m * q < u) (hm_cop : Nat.Coprime m u) (hm_odd : m % 2 = 1) :
    ∃ q', IsPrime q' ∧ q' ∣ (m * q + u) / 2 ∧ q < q' ∧ q' < u ∧
      Nat.Coprime q' u ∧ g q' = false := by
  have hu3 := hw.u_ge_three
  have hodd := hw.u_odd
  have hq_gt2 : 2 < q := by
    by_cases hle : q ≤ 2
    · by_cases h2 : q = 2
      · subst h2; have := g_two_true hw; rw [this] at hq_dirty; cases hq_dirty
      · have := hq_prime.1; omega
    · omega
  have hq_odd := odd_of_prime_gt_two hq_prime hq_gt2
  have hcop_mq : Nat.Coprime (m * q) u := Nat.Coprime.mul_left hm_cop hq_cop
  have hcop_add : Nat.Coprime (m * q + u) u :=
    coprime_of_mod_eq (Nat.add_mod_right (m * q) u).symm hcop_mq
  have hmul := hw.g_mul_window m q hm_cop hq_cop hm1 (by omega) (by omega)
  rw [hq_dirty, Bool.and_false] at hmul
  have hper := hw.g_periodic (m * q + u) (m * q) hcop_add (Nat.add_mod_right (m * q) u)
  rw [hmul] at hper
  rcases exists_dirty_prime_factor hw hpmin (n := m * q + u) (by omega) (by omega) hcop_add hper with
    ⟨q', hq'p, hq'd, hqq', hq'cop, hq'g⟩
  have hq'_ne : q' ≠ q := by
    intro heq; rw [heq] at hq'd
    have hu_d : q ∣ u := (Nat.dvd_add_right (Nat.dvd_mul_left q m)).mp hq'd
    have hgcd : Nat.gcd q u = q := Nat.gcd_eq_left hu_d
    unfold Nat.Coprime at hq_cop
    omega
  have hq'_odd := odd_of_prime_gt_two hq'p (by omega)
  have heven : m * q + u = 2 * ((m * q + u) / 2) := by
    have : (m * q) % 2 = 1 := by rw [Nat.mul_mod, hm_odd, hq_odd]
    omega
  have hcop_q'2 : Nat.Coprime q' 2 := by
    unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec, hq'_odd]; rfl
  have hq'_d_half : q' ∣ (m * q + u) / 2 :=
    hcop_q'2.dvd_of_dvd_mul_left (by rw [← heven]; exact hq'd)
  have hq'_lt : q' < u := by
    have hle := Nat.le_of_dvd (by omega) hq'_d_half
    omega
  exact ⟨q', hq'p, hq'_d_half, by omega, hq'_lt, hq'cop, hq'g⟩

/-- **Theorem F7 (I2-B(1): 2-to-1 Twin Gap `2u` Constraint)**. -/
theorem F7_F3_TwoToOneTwinGap {u a b c : Nat} (hodd : u % 2 = 1)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hab : a < b) (hbc : b < c) (hc_lt : c < 4 * u) :
    (a % u = b % u → b - a = 2 * u) ∧
    ¬ (a % u = b % u ∧ b % u = c % u) := by
  have hdiff : ∀ x y, x % 2 = 1 → y % 2 = 1 → x < y → y < 4 * u → x % u = y % u → y - x = 2 * u := by
    intro x y hx hy hxy hy_lt hmod
    rcases nat_dvd_diff_of_mod_eq hmod (Nat.le_of_lt hxy) with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_cases hz : k = 0
      · rw [hz, Nat.mul_zero] at hk; omega
      · omega
    have hk_lt : k < 4 := by
      by_cases h4 : 4 ≤ k
      · have := Nat.mul_le_mul_left u h4; omega
      · omega
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl <;> omega
  refine ⟨fun h => hdiff a b ha hb hab (by omega) h, ?_⟩
  rintro ⟨h1, h2⟩
  have d1 := hdiff a b ha hb hab (by omega) h1
  have d2 := hdiff b c hb hc hbc hc_lt h2
  omega

/-- **Theorem F8 (I2-B(2): `q`-Smooth Modulus Exclusion)**. -/
theorem F8_SmoothModulusExclusion {u q m k N : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g q)
    (hq_dirty : g q = false) (hq_cop : Nat.Coprime q u)
    (hk : 1 ≤ k ∧ k ≤ 3) (hm1 : 1 ≤ m) (hmq : m * q < u) (hm_cop : Nat.Coprime m u)
    (hN_sm : IsSmoothLt q N) (hN_ge : (k + 1) * u ≤ N * q) :
    ¬ (N ∣ m * q + k * u) := by
  rintro ⟨y, hy⟩
  have hu3 := hw.u_ge_three
  have hq_pos : 0 < q := by
    by_cases h0 : q = 0
    · subst h0; simp at hN_ge; have : 1 * u ≤ (k + 1) * u := Nat.mul_le_mul_right u (by omega); omega
    · omega
  have hcop_mq : Nat.Coprime (m * q) u := Nat.Coprime.mul_left hm_cop hq_cop
  have hcop_add : Nat.Coprime (m * q + k * u) u :=
    coprime_of_mod_eq (Nat.add_mul_mod_self_right (m * q) k u).symm hcop_mq
  have hcop_Ny : Nat.Coprime (N * y) u := by rw [← hy]; exact hcop_add
  have hcop_N := (Nat.coprime_mul_iff_left.mp hcop_Ny).1
  have hcop_y := (Nat.coprime_mul_iff_left.mp hcop_Ny).2
  have hsum_lt : m * q + k * u < (k + 1) * u := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hy_pos : 1 ≤ y := by
    by_cases hz : y = 0
    · rw [hz, Nat.mul_zero] at hy; have : 1 * u ≤ k * u := Nat.mul_le_mul_right u hk.1; omega
    · omega
  have hy_lt_q : y < q := by
    have h1 : N * y < N * q := by omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have h4u_le : (k + 1) * u ≤ 4 * u := Nat.mul_le_mul_right u (by omega)
  have hN_le : N ≤ 4 * u := by
    have : N * 1 ≤ N * y := Nat.mul_le_mul_left N hy_pos
    omega
  have hgN : g N = true := g_true_of_smooth hw hpmin N hN_sm hN_le hcop_N
  have hgy : g y = true := hpmin y hy_pos hy_lt_q hcop_y
  have hsum_le : N * y ≤ 4 * u := by omega
  have hmul_Ny := hw.g_mul_window N y hcop_N hcop_y hN_sm.1 hy_pos hsum_le
  rw [← hy, hgN, hgy] at hmul_Ny
  have hmul_mq := hw.g_mul_window m q hm_cop hq_cop hm1 hq_pos (by omega)
  rw [hq_dirty, Bool.and_false] at hmul_mq
  have hper := hw.g_periodic (m * q + k * u) (m * q) hcop_add (Nat.add_mul_mod_self_right (m * q) k u)
  rw [hmul_Ny, hmul_mq] at hper
  cases hper

/-! ## Section 3: Parametric Mod-`q` `T₂`-Automaton Engine (I1-A) -/

private def invModOf (q r : Nat) : Nat :=
  match (List.range q).find? (fun i => (r * i) % q == 1) with
  | some i => i
  | none => 0

private def isExcluded (excl : List (Nat × Nat)) (t w : Nat) : Bool :=
  excl.any (fun p => p.1 == t && p.2 == w)

private def checkDeadCert (q L a : Nat) (excl : List (Nat × Nat)) (rank : Nat → Nat → Nat) : Bool :=
  let half := 1 <<< (L - 1)
  (List.range (q - 4)).all fun t =>
    (List.range ((1 <<< L) - a)).all fun dw =>
      let w := a + dw
      if isExcluded excl t w then true
      else
        let r := rank t w
        if r == 0 then false
        else
          let b := w / half
          let t' := (2 * t + (1 - b)) % q
          let wbase := (w % half) * 2
          [0, 1].all fun bn =>
            let w' := wbase + bn
            if w' < a then true
            else if t' < q - 4 then
              isExcluded excl t' w' || (0 < rank t' w' && rank t' w' < r)
            else true

private def checkStage1Cert (q L a : Nat) (rank : Nat → Nat → Nat) : Bool :=
  let half := 1 <<< (L - 1)
  (List.range (q - 4)).all fun t =>
    (List.range ((1 <<< L) - a)).all fun dw =>
      let w := a + dw
      let r := rank t w
      if r == 0 then true
      else
        let b := w / half
        let t' := (2 * t + (1 - b)) % q
        let wbase := (w % half) * 2
        [0, 1].all fun bn =>
          let w' := wbase + bn
          if w' < a then true
          else if t' < q - 4 then
            0 < rank t' w' && rank t' w' < r
          else true

private theorem pow2_window_step {u x L : Nat} (hodd : u % 2 = 1) (hxu : x < u) (hL : 1 ≤ L) :
    let w := (2 ^ L * x) / u
    let b := w / 2 ^ (L - 1)
    let x' := (2 * x) % u
    let w' := (2 ^ L * x') / u
    (b = 0 ↔ 2 * x < u) ∧
    (b = 1 ↔ u < 2 * x) ∧
    (w' = (w % 2 ^ (L - 1)) * 2 ∨ w' = (w % 2 ^ (L - 1)) * 2 + 1) := by
  intro w b x' w'
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    have hL' : L = (L - 1) + 1 := by omega
    conv => lhs; rw [hL', Nat.pow_succ, Nat.mul_comm]
  have hpow_pos : 0 < 2 ^ (L - 1) := Nat.pos_of_ne_zero (by
    intro hz; have := two_pow_gt_self (L - 1); rw [hz] at this; omega)
  have hu_pos : 0 < u := by
    by_cases hz : u = 0
    · subst hz; simp at hodd
    · omega
  have hb_eq : b = (2 * x) / u := by
    dsimp only [b, w]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm u (2 ^ (L - 1)), ← Nat.div_div_eq_div_mul]
    rw [hpow, Nat.mul_assoc, Nat.mul_comm (2 ^ (L - 1)) x, ← Nat.mul_assoc]
    rw [Nat.mul_div_cancel _ hpow_pos]
  have h0 : b = 0 ↔ 2 * x < u := by
    rw [hb_eq]
    constructor
    · intro h
      by_cases hlt : 2 * x < u
      · exact hlt
      · have hge : 1 ≤ (2 * x) / u := Nat.div_pos (by omega) hu_pos; omega
    · intro h; exact Nat.div_eq_of_lt h
  have h1 : b = 1 ↔ u < 2 * x := by
    rw [hb_eq]
    constructor
    · intro h
      by_cases hgt : u < 2 * x
      · exact hgt
      · have := Nat.div_eq_of_lt (by omega : 2 * x < u); omega
    · intro h
      have hre : 2 * x = (2 * x - u) + u := by omega
      rw [hre, Nat.add_div_right _ hu_pos, Nat.div_eq_of_lt (by omega)]
  refine ⟨h0, h1, ?_⟩
  have hnum : 2 ^ L * x' = 2 * (2 ^ L * x - b * (2 ^ (L - 1) * u)) := by
    dsimp only [x']
    by_cases hlt : 2 * x < u
    · have hb0 : b = 0 := h0.mpr hlt
      rw [Nat.mod_eq_of_lt hlt, hb0, Nat.zero_mul, Nat.sub_zero]; ac_rfl
    · have hgt : u < 2 * x := by omega
      have hb1 : b = 1 := h1.mpr hgt
      have hmod : (2 * x) % u = 2 * x - u := by
        have hre' : 2 * x = (2 * x - u) + u * 1 := by omega
        conv => lhs; rw [hre']
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hb1, Nat.one_mul, hpow]
      have hle_sub : 2 ^ (L - 1) * u ≤ 2 * 2 ^ (L - 1) * x := by
        have : 2 ^ (L - 1) * u ≤ 2 ^ (L - 1) * (2 * x) := Nat.mul_le_mul_left _ (by omega)
        have hre2 : 2 ^ (L - 1) * (2 * x) = 2 * 2 ^ (L - 1) * x := by ac_rfl
        omega
      rw [Nat.mul_sub]
      have hreA : 2 * 2 ^ (L - 1) * (2 * x) = 2 * (2 * 2 ^ (L - 1) * x) := by ac_rfl
      have hreB : 2 * 2 ^ (L - 1) * u = 2 * (2 ^ (L - 1) * u) := by ac_rfl
      omega
  have hw_div : w = b * 2 ^ (L - 1) + w % 2 ^ (L - 1) := by
    have := Nat.div_add_mod w (2 ^ (L - 1))
    dsimp only [b]; rw [Nat.mul_comm] at this; exact this.symm
  have hrem : 2 ^ L * x = w * u + (2 ^ L * x) % u := by
    have := Nat.div_add_mod (2 ^ L * x) u
    dsimp only [w]; rw [Nat.mul_comm] at this; exact this.symm
  have hrem_lt : (2 ^ L * x) % u < u := Nat.mod_lt _ hu_pos
  have hdiff : 2 ^ L * x - b * (2 ^ (L - 1) * u) = (w % 2 ^ (L - 1)) * u + (2 ^ L * x) % u := by
    have hw_u : w * u = b * (2 ^ (L - 1) * u) + (w % 2 ^ (L - 1)) * u := by
      conv => lhs; rw [hw_div]
      rw [Nat.add_mul, Nat.mul_assoc]
    have hrem' : 2 ^ L * x = b * (2 ^ (L - 1) * u) + ((w % 2 ^ (L - 1)) * u + (2 ^ L * x) % u) := by
      conv => lhs; rw [hrem]
      rw [hw_u, Nat.add_assoc]
    omega
  rw [hdiff] at hnum
  have hw'_eq : w' = (w % 2 ^ (L - 1)) * 2 + (2 * ((2 ^ L * x) % u)) / u := by
    dsimp only [w']
    rw [hnum, Nat.mul_add, show 2 * ((w % 2 ^ (L - 1)) * u) = (w % 2 ^ (L - 1)) * 2 * u by ac_rfl]
    rw [Nat.mul_comm ((w % 2 ^ (L - 1)) * 2) u, Nat.mul_add_div hu_pos]
  rw [hw'_eq]
  by_cases hlt2 : 2 * ((2 ^ L * x) % u) < u
  · left; rw [Nat.div_eq_of_lt hlt2, Nat.add_zero]
  · right
    have hre : 2 * ((2 ^ L * x) % u) = (2 * ((2 ^ L * x) % u) - u) + u := by omega
    rw [hre, Nat.add_div_right _ hu_pos, Nat.div_eq_of_lt (by omega)]

private theorem mul_invModOf_gen {u q : Nat} (hq_prime : IsPrime q) (hq_ndvd : ¬ (q ∣ u)) :
    (u * invModOf q u) % q = 1 := by
  have hq_ge2 : 2 ≤ q := hq_prime.1
  have hcop : Nat.Coprime u q := (coprime_prime_of_not_dvd hq_prime hq_ndvd).symm
  have hex : ∃ i, i < q ∧ (u * i) % q = 1 := by
    have hmul_inj : ∀ i j, i < q → j < q → (u * i) % q = (u * j) % q → i = j := by
      intro i j hi hj heq
      by_cases hle : i ≤ j
      · rcases nat_dvd_diff_of_mod_eq heq (Nat.mul_le_mul_left u hle) with ⟨k, hk⟩
        rw [← Nat.mul_sub] at hk
        have hd' : q ∣ j - i := hcop.symm.dvd_of_dvd_mul_left ⟨k, hk⟩
        by_cases hz : j - i = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hd'; omega
      · rcases nat_dvd_diff_of_mod_eq heq.symm (Nat.mul_le_mul_left u (by omega)) with ⟨k, hk⟩
        rw [← Nat.mul_sub] at hk
        have hd' : q ∣ i - j := hcop.symm.dvd_of_dvd_mul_left ⟨k, hk⟩
        by_cases hz : i - j = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hd'; omega
    let f (i : Nat) : Nat := (u * i) % q
    apply Classical.byContradiction
    intro hno
    have hnot_mem : ∀ i, i < q → f i ≠ 1 := fun i hi heq => hno ⟨i, hi, heq⟩
    have hnodup_aux : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, a < q) → (l.map f).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a as ih =>
        intro hnd hlt
        rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
        refine List.nodup_cons.mpr ⟨?_, ih hnd' (fun b hb => hlt b (List.mem_cons_of_mem a hb))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
        have hab := hmul_inj b a (hlt b (List.mem_cons_of_mem a hb)) (hlt a List.mem_cons_self) hfb
        exact hnot (hab ▸ hb)
    have hnodup : ((List.range q).map f).Nodup :=
      hnodup_aux (List.range q) List.nodup_range (fun a ha => List.mem_range.mp ha)
    have hsub : ∀ z ∈ (List.range q).map f, z ∈ (List.range q).erase 1 := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨i, hi, rfl⟩
      exact (List.mem_erase_of_ne (hnot_mem i (List.mem_range.mp hi))).mpr
        (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have hle := hnodup.length_le_of_subset hsub
    have hlen1 : ((List.range q).map f).length = q := by simp
    have hlen2 : ((List.range q).erase 1).length = q - 1 := by
      rw [List.length_erase_of_mem (List.mem_range.mpr (by omega)), List.length_range]
    omega
  dsimp only [invModOf]
  cases hf : (List.range q).find? (fun i => (u * i) % q == 1) with
  | some i => exact beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hf).1
  | none =>
    exfalso
    rcases hex with ⟨i, hi, h1⟩
    have hnone := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
    simp [h1] at hnone

private theorem state_invariants {u q L a pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g pmin)
    (hq_prime : IsPrime q) (hq_ge5 : 5 ≤ q) (hq_ndvd : ¬ (q ∣ u)) (hq_lt : q < pmin)
    (h4u : 4 * u < q * pmin) (hL : 1 ≤ L) (ha_bound : a * u < 2 ^ L * pmin) :
    let uInv := invModOf q u
    let st (x : Nat) : Nat := (x * uInv + (q - 1)) % q
    let win (x : Nat) : Nat := (2 ^ L * x) / u
    (∀ x, 0 < x → x < u → Nat.Coprime x u → g x = false →
      st x < q - 4 ∧ a ≤ win x ∧ win x < 2 ^ L ∧
      0 < (2 * x) % u ∧ (2 * x) % u < u ∧ Nat.Coprime ((2 * x) % u) u ∧ g ((2 * x) % u) = false ∧
      st ((2 * x) % u) = (2 * st x + (1 - win x / 2 ^ (L - 1))) % q) := by
  intro uInv st win x hx0 hxu hxcop hgx
  have hu3 := hw.u_ge_three
  have hodd := hw.u_odd
  have hu_pos : 0 < u := by omega
  have hq_ge2 : 2 ≤ q := hq_prime.1
  have huInv : (u * uInv) % q = 1 := mul_invModOf_gen hq_prime hq_ndvd
  have hst_lt : st x < q - 4 := by
    have hltq : st x < q := Nat.mod_lt _ (by omega)
    have hnot : ∀ k, k < 4 → ¬ (q ∣ x + k * u) := by
      intro k hk ⟨m, hm⟩
      have hk_le : k * u ≤ 3 * u := Nat.mul_le_mul_right u (by omega)
      have hm_lt : m < pmin := by
        have hqm_lt : q * m < q * pmin := by omega
        exact Nat.lt_of_mul_lt_mul_left hqm_lt
      have hm_ge1 : 1 ≤ m := by
        by_cases hz : m = 0
        · subst hz; rw [Nat.mul_zero] at hm; omega
        · omega
      have hcop_q : Nat.Coprime q u := coprime_prime_of_not_dvd hq_prime hq_ndvd
      have hcop_lift : Nat.Coprime (x + k * u) u :=
        coprime_of_mod_eq (Nat.add_mul_mod_self_right x k u).symm hxcop
      rw [hm] at hcop_lift
      have hcopm := (Nat.coprime_mul_iff_left.mp hcop_lift).2
      have hmul := hw.g_mul_window q m hcop_q hcopm (by omega) hm_ge1 (by omega)
      rw [hpmin q (by omega) hq_lt hcop_q, hpmin m hm_ge1 hm_lt hcopm] at hmul
      have hper := hw.g_periodic (x + k * u) x (by rw [hm]; exact hcop_lift) (Nat.add_mul_mod_self_right x k u)
      rw [hm, hmul, hgx] at hper
      cases hper
    have hbad : ∀ k, k < 4 → st x ≠ q - 1 - k := by
      intro k hk heq
      apply hnot k hk
      have hzero : ((x + k * u) * uInv) % q = 0 := by
        have h1 : ((x + k * u) * uInv) % q = (x * uInv + k) % q := by
          rw [Nat.add_mul, Nat.add_mod, Nat.mul_assoc, Nat.mul_mod k (u * uInv), huInv,
            Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : (st x + (k + 1)) % q = (x * uInv + k) % q := by
          dsimp only [st]
          rw [Nat.add_mod ((x * uInv + (q - 1)) % q) (k + 1) q, Nat.mod_mod, ← Nat.add_mod]
          have hre : x * uInv + (q - 1) + (k + 1) = (x * uInv + k) + q := by omega
          rw [hre, Nat.add_mod_right]
        rw [← h2, heq]
        have hre : q - 1 - k + (k + 1) = q := by
          have hq5 : 5 ≤ q := by omega
          omega
        rw [hre, Nat.mod_self]
      have hd : q ∣ (x + k * u) * uInv := Nat.dvd_of_mod_eq_zero hzero
      have hcop_inv : Nat.Coprime q uInv := by
        unfold Nat.Coprime
        rcases hq_prime.2 (Nat.gcd q uInv) (Nat.gcd_dvd_left q uInv) with h1 | h2
        · exact h1
        · exfalso
          rcases (show q ∣ uInv by rw [← h2]; exact Nat.gcd_dvd_right q uInv) with ⟨r, hr⟩
          rw [hr] at huInv
          have : (u * (q * r)) % q = 0 := by
            rw [show u * (q * r) = q * (u * r) by ac_rfl, Nat.mul_mod_right]
          omega
      exact hcop_inv.dvd_of_dvd_mul_right hd
    have h0 := hbad 0 (by omega)
    have h1 := hbad 1 (by omega)
    have h2 := hbad 2 (by omega)
    have h3 := hbad 3 (by omega)
    omega
  have hpmin_le : pmin ≤ x := by
    by_cases hlt : x < pmin
    · have := hpmin x hx0 hlt hxcop; rw [this] at hgx; cases hgx
    · omega
  have hwa : a ≤ win x := (Nat.le_div_iff_mul_le hu_pos).mpr (by
    have := Nat.mul_le_mul_left (2 ^ L) hpmin_le; omega)
  have hwl : win x < 2 ^ L := (Nat.div_lt_iff_lt_mul hu_pos).mpr (Nat.mul_lt_mul_of_pos_left hxu (by
    have := two_pow_gt_self L; omega))
  have hcop2x := Nat.Coprime.mul_left (coprime_two_of_odd hodd) hxcop
  have hper := hw.g_periodic ((2 * x) % u) (2 * x) (coprime_mod_self hcop2x) (Nat.mod_mod (2 * x) u)
  have hstab := (two_in_stab hw).2 x hxcop
  have ⟨h0, h1, _⟩ := pow2_window_step (L := L) hodd hxu hL
  have hst_tr : st ((2 * x) % u) = (2 * st x + (1 - win x / 2 ^ (L - 1))) % q := by
    let b := win x / 2 ^ (L - 1)
    by_cases hlt : 2 * x < u
    · have hb0 : b = 0 := h0.mpr hlt
      change ((2 * x) % u * uInv + (q - 1)) % q = (2 * ((x * uInv + (q - 1)) % q) + (1 - b)) % q
      rw [Nat.mod_eq_of_lt hlt, hb0]
      rw [Nat.add_mod (2 * ((x * uInv + (q - 1)) % q)) 1 q, Nat.mul_mod 2 ((x * uInv + (q - 1)) % q) q,
        Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hre : 2 * (x * uInv + (q - 1)) + 1 = (2 * x * uInv + (q - 1)) + q := by
        rw [Nat.mul_add, Nat.mul_assoc]; omega
      rw [hre, Nat.add_mod_right]
    · have hgt : u < 2 * x := by omega
      have hb1 : b = 1 := h1.mpr hgt
      change ((2 * x) % u * uInv + (q - 1)) % q = (2 * ((x * uInv + (q - 1)) % q) + (1 - b)) % q
      have hre_mod : (2 * x) % u = 2 * x - u := by
        have : 2 * x = (2 * x - u) + 1 * u := by omega
        conv => lhs; rw [this]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hre_mod, hb1]
      simp only [Nat.sub_self, Nat.add_zero]
      rw [Nat.mul_mod 2 ((x * uInv + (q - 1)) % q) q, Nat.mod_mod, ← Nat.mul_mod]
      have hadd : (2 * x - u) * uInv + u * uInv = 2 * (x * uInv) := by
        rw [← Nat.add_mul, show 2 * x - u + u = 2 * x by omega, Nat.mul_assoc]
      have hL1 : (((2 * x - u) * uInv + (q - 1)) % q) = ((2 * x - u) * uInv + (u * uInv) + (q - 2)) % q := by
        have hreA : (2 * x - u) * uInv + (u * uInv) + (q - 2) = (2 * x - u) * uInv + (q - 2) + u * uInv := by ac_rfl
        have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
        conv => rhs; rw [hreA, Nat.add_mod _ _ q, huInv, ← h1mod, ← Nat.add_mod]
        have hreB : (2 * x - u) * uInv + (q - 2) + 1 = (2 * x - u) * uInv + (q - 1) := by omega
        rw [hreB]
      rw [hL1, hadd]
      have hre2 : 2 * (x * uInv + (q - 1)) = (2 * (x * uInv) + (q - 2)) + q := by
        rw [Nat.mul_add]; omega
      rw [hre2, Nat.add_mod_right]
  exact ⟨hst_lt, hwa, hwl, mod_pos_of_coprime (by omega) hcop2x, Nat.mod_lt _ hu_pos,
    coprime_mod_self hcop2x, by rw [hper, hstab, hgx], hst_tr⟩

private theorem stage1_dead_elim {u q L a pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g pmin)
    (hq_prime : IsPrime q) (hq_ge5 : 5 ≤ q) (hq_ndvd : ¬ (q ∣ u)) (hq_lt : q < pmin)
    (h4u : 4 * u < q * pmin) (hL : 1 ≤ L) (ha_bound : a * u < 2 ^ L * pmin)
    (rank : Nat → Nat → Nat)
    (hcert : checkStage1Cert q L a rank = true) :
    ∀ x, 0 < x → x < u → Nat.Coprime x u → g x = false →
      rank ((x * invModOf q u + (q - 1)) % q) ((2 ^ L * x) / u) = 0 := by
  let st (x : Nat) : Nat := (x * invModOf q u + (q - 1)) % q
  let win (x : Nat) : Nat := (2 ^ L * x) / u
  have hinv := state_invariants hw hpmin hq_prime hq_ge5 hq_ndvd hq_lt h4u hL ha_bound
  have hcert_at : ∀ t w, t < q - 4 → a ≤ w → w < 2 ^ L → 0 < rank t w →
      ∀ bn, bn < 2 →
        let b := w / 2 ^ (L - 1)
        let t' := (2 * t + (1 - b)) % q
        let w' := (w % 2 ^ (L - 1)) * 2 + bn
        a ≤ w' → t' < q - 4 →
        0 < rank t' w' ∧ rank t' w' < rank t w := by
    intro t w ht hwa hwl hrpos bn hbn b t' w' hwa' ht'
    dsimp only [checkStage1Cert] at hcert
    have hshift : 1 <<< L = 2 ^ L := by simp [Nat.shiftLeft_eq]
    have hshift' : 1 <<< (L - 1) = 2 ^ (L - 1) := by simp [Nat.shiftLeft_eq]
    rw [hshift, hshift'] at hcert
    have hrow := List.all_eq_true.mp hcert t (List.mem_range.mpr ht)
    have hcell := List.all_eq_true.mp hrow (w - a) (List.mem_range.mpr (by omega))
    simp only [show a + (w - a) = w by omega, show (rank t w == 0) = false from by simp; omega] at hcell
    have hbn_mem : bn ∈ [0, 1] := by
      have : bn = 0 ∨ bn = 1 := by omega
      rcases this with rfl | rfl <;> simp
    have htr := List.all_eq_true.mp hcell bn hbn_mem
    change (if (w % 2 ^ (L - 1)) * 2 + bn < a then true else if (2 * t + (1 - w / 2 ^ (L - 1))) % q < q - 4 then decide (0 < rank ((2 * t + (1 - w / 2 ^ (L - 1))) % q) ((w % 2 ^ (L - 1)) * 2 + bn)) && decide (rank ((2 * t + (1 - w / 2 ^ (L - 1))) % q) ((w % 2 ^ (L - 1)) * 2 + bn) < rank t w) else true) = true at htr
    have hnotlt : ¬ ((w % 2 ^ (L - 1)) * 2 + bn < a) := Nat.not_lt_of_ge hwa'
    rw [ite_eq_right hnotlt, ite_eq_left ht'] at htr
    have hp := Bool.and_eq_true _ _ |>.mp htr
    exact ⟨of_decide_eq_true hp.1, of_decide_eq_true hp.2⟩
  have hmain : ∀ k, 1 ≤ k → ∀ x, 0 < x → x < u → Nat.Coprime x u → g x = false →
      rank (st x) (win x) = k → False := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk x hx0 hxu hxcop hgx hrk
      have ⟨hst_lt, hwa, hwl, hx0', hxu', hxcop', hgx', hst'⟩ := hinv x hx0 hxu hxcop hgx
      have ⟨hst_lt', hwa', _, _, _, _, _, _⟩ := hinv _ hx0' hxu' hxcop' hgx'
      have ⟨_, _, hww⟩ := pow2_window_step (L := L) hw.u_odd hxu hL
      rcases hww with hw0 | hw1
      · have ⟨hr', hlt'⟩ := hcert_at (st x) (win x) hst_lt hwa hwl (by omega) 0 (by omega)
          (by rw [← hw0]; exact hwa') (by rw [← hst']; exact hst_lt')
        rw [← hst', ← hw0] at hr' hlt'
        have hlt_k : rank (st ((2 * x) % u)) (win ((2 * x) % u)) < k := by rw [← hrk]; exact hlt'
        exact ih _ hlt_k hr' _ hx0' hxu' hxcop' hgx' rfl
      · have ⟨hr', hlt'⟩ := hcert_at (st x) (win x) hst_lt hwa hwl (by omega) 1 (by omega)
          (by rw [← hw1]; exact hwa') (by rw [← hst']; exact hst_lt')
        rw [← hst', ← hw1] at hr' hlt'
        have hlt_k : rank (st ((2 * x) % u)) (win ((2 * x) % u)) < k := by rw [← hrk]; exact hlt'
        exact ih _ hlt_k hr' _ hx0' hxu' hxcop' hgx' rfl
  intro x hx0 hxu hxcop hgx
  by_cases hz : rank (st x) (win x) = 0
  · exact hz
  · exact absurd (hmain (rank (st x) (win x)) (by omega) x hx0 hxu hxcop hgx rfl) False.elim

private theorem dead_cert_elim {u q L a pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g pmin)
    (hq_prime : IsPrime q) (hq_ge5 : 5 ≤ q) (hq_ndvd : ¬ (q ∣ u)) (hq_lt : q < pmin)
    (h4u : 4 * u < q * pmin) (hL : 1 ≤ L) (ha_bound : a * u < 2 ^ L * pmin)
    (excl : List (Nat × Nat)) (rank : Nat → Nat → Nat)
    (hcert : checkDeadCert q L a excl rank = true)
    (hno_excl : ∀ x, 0 < x → x < u → Nat.Coprime x u → g x = false →
      isExcluded excl ((x * invModOf q u + (q - 1)) % q) ((2 ^ L * x) / u) = false) :
    ∀ x, 0 < x → x < u → Nat.Coprime x u → g x = false →
      rank ((x * invModOf q u + (q - 1)) % q) ((2 ^ L * x) / u) = 0 := by
  let st (x : Nat) : Nat := (x * invModOf q u + (q - 1)) % q
  let win (x : Nat) : Nat := (2 ^ L * x) / u
  have hinv := state_invariants hw hpmin hq_prime hq_ge5 hq_ndvd hq_lt h4u hL ha_bound
  have hcert_at : ∀ t w, t < q - 4 → a ≤ w → w < 2 ^ L → isExcluded excl t w = false →
      0 < rank t w ∧
      ∀ bn, bn < 2 →
        let b := w / 2 ^ (L - 1)
        let t' := (2 * t + (1 - b)) % q
        let w' := (w % 2 ^ (L - 1)) * 2 + bn
        a ≤ w' → t' < q - 4 → isExcluded excl t' w' = false →
        0 < rank t' w' ∧ rank t' w' < rank t w := by
    intro t w ht hwa hwl hex
    dsimp only [checkDeadCert] at hcert
    have hshift : 1 <<< L = 2 ^ L := by simp [Nat.shiftLeft_eq]
    have hshift' : 1 <<< (L - 1) = 2 ^ (L - 1) := by simp [Nat.shiftLeft_eq]
    rw [hshift, hshift'] at hcert
    have hrow := List.all_eq_true.mp hcert t (List.mem_range.mpr ht)
    have hcell := List.all_eq_true.mp hrow (w - a) (List.mem_range.mpr (by omega))
    simp only [show a + (w - a) = w by omega, hex] at hcell
    by_cases hr0 : rank t w = 0
    · simp [hr0] at hcell
    · simp only [show (rank t w == 0) = false from by simp [hr0]] at hcell
      refine ⟨by omega, ?_⟩
      intro bn hbn b t' w' hwa' ht' hex'
      have hbn_mem : bn ∈ [0, 1] := by
        have : bn = 0 ∨ bn = 1 := by omega
        rcases this with rfl | rfl <;> simp
      have htr := List.all_eq_true.mp hcell bn hbn_mem
      change (if (w % 2 ^ (L - 1)) * 2 + bn < a then true else if (2 * t + (1 - w / 2 ^ (L - 1))) % q < q - 4 then isExcluded excl ((2 * t + (1 - w / 2 ^ (L - 1))) % q) ((w % 2 ^ (L - 1)) * 2 + bn) || (decide (0 < rank ((2 * t + (1 - w / 2 ^ (L - 1))) % q) ((w % 2 ^ (L - 1)) * 2 + bn)) && decide (rank ((2 * t + (1 - w / 2 ^ (L - 1))) % q) ((w % 2 ^ (L - 1)) * 2 + bn) < rank t w)) else true) = true at htr
      have hnotlt : ¬ ((w % 2 ^ (L - 1)) * 2 + bn < a) := Nat.not_lt_of_ge hwa'
      rw [ite_eq_right hnotlt, ite_eq_left ht', hex', Bool.false_or] at htr
      have hp := Bool.and_eq_true _ _ |>.mp htr
      exact ⟨of_decide_eq_true hp.1, of_decide_eq_true hp.2⟩
  have hmain : ∀ k, 1 ≤ k → ∀ x, 0 < x → x < u → Nat.Coprime x u → g x = false →
      rank (st x) (win x) = k → False := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk x hx0 hxu hxcop hgx hrk
      have ⟨hst_lt, hwa, hwl, hx0', hxu', hxcop', hgx', hst'⟩ := hinv x hx0 hxu hxcop hgx
      have ⟨hst_lt', hwa', _, _, _, _, _, _⟩ := hinv _ hx0' hxu' hxcop' hgx'
      have ⟨_, _, hww⟩ := pow2_window_step (L := L) hw.u_odd hxu hL
      have hex := hno_excl x hx0 hxu hxcop hgx
      have hex' := hno_excl _ hx0' hxu' hxcop' hgx'
      have ⟨_, hstep⟩ := hcert_at (st x) (win x) hst_lt hwa hwl hex
      rcases hww with hw0 | hw1
      · have ⟨hr', hlt'⟩ := hstep 0 (by omega) (by rw [← hw0]; exact hwa') (by rw [← hst']; exact hst_lt')
          (by rw [← hst', ← hw0]; exact hex')
        rw [← hst', ← hw0] at hr' hlt'
        have hlt_k : rank (st ((2 * x) % u)) (win ((2 * x) % u)) < k := by rw [← hrk]; exact hlt'
        exact ih _ hlt_k hr' _ hx0' hxu' hxcop' hgx' rfl
      · have ⟨hr', hlt'⟩ := hstep 1 (by omega) (by rw [← hw1]; exact hwa') (by rw [← hst']; exact hst_lt')
          (by rw [← hst', ← hw1]; exact hex')
        rw [← hst', ← hw1] at hr' hlt'
        have hlt_k : rank (st ((2 * x) % u)) (win ((2 * x) % u)) < k := by rw [← hrk]; exact hlt'
        exact ih _ hlt_k hr' _ hx0' hxu' hxcop' hgx' rfl
  intro x hx0 hxu hxcop hgx
  by_cases hz : rank (st x) (win x) = 0
  · exact hz
  · exact absurd (hmain (rank (st x) (win x)) (by omega) x hx0 hxu hxcop hgx rfl) False.elim

/-- If `checkDeadCert q L a excl rank = true` and no dirty element lies in `excl`,
    then NO valid witness can exist at all! -/
private theorem dead_cert_contradiction {u q L a pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g pmin)
    (hq_prime : IsPrime q) (hq_ge5 : 5 ≤ q) (hq_ndvd : ¬ (q ∣ u)) (hq_lt : q < pmin)
    (h4u : 4 * u < q * pmin) (hL : 1 ≤ L) (ha_bound : a * u < 2 ^ L * pmin)
    (excl : List (Nat × Nat)) (rank : Nat → Nat → Nat)
    (hcert : checkDeadCert q L a excl rank = true)
    (hno_excl : ∀ x, 0 < x → x < u → Nat.Coprime x u → g x = false →
      isExcluded excl ((x * invModOf q u + (q - 1)) % q) ((2 ^ L * x) / u) = false) :
    False := by
  have hzero := dead_cert_elim hw hpmin hq_prime hq_ge5 hq_ndvd hq_lt h4u hL ha_bound excl rank hcert hno_excl
  have hinv := state_invariants hw hpmin hq_prime hq_ge5 hq_ndvd hq_lt h4u hL ha_bound
  rcases hw.g_nontrivial with ⟨xr, hrcop, hrg⟩
  let x0 := xr % u
  have hu3 := hw.u_ge_three
  have hx0 : 0 < x0 := mod_pos_of_coprime (by omega) hrcop
  have hxu : x0 < u := Nat.mod_lt _ (by omega)
  have hxcop : Nat.Coprime x0 u := coprime_mod_self hrcop
  have hgx : g x0 = false := by
    rw [hw.g_periodic x0 xr hxcop (Nat.mod_mod xr u), hrg]
  have ⟨hst_lt, hwa, hwl, _, _, _, _, _⟩ := hinv x0 hx0 hxu hxcop hgx
  have hex := hno_excl x0 hx0 hxu hxcop hgx
  have hr0 := hzero x0 hx0 hxu hxcop hgx
  dsimp only [checkDeadCert] at hcert
  have hshift : 1 <<< L = 2 ^ L := by simp [Nat.shiftLeft_eq]
  rw [hshift] at hcert
  have hrow := List.all_eq_true.mp hcert ((x0 * invModOf q u + (q - 1)) % q) (List.mem_range.mpr hst_lt)
  have hcell := List.all_eq_true.mp hrow ((2 ^ L * x0) / u - a) (List.mem_range.mpr (Nat.sub_lt_sub_right hwa hwl))
  have hadd_w : a + ((2 ^ L * x0) / u - a) = (2 ^ L * x0) / u := Nat.add_sub_cancel' hwa
  simp only [hadd_w, hex, hr0] at hcell
  simp at hcell

/-- Helper: one `T2` step with known bit `b ∈ {0, 1}`. -/
private theorem t2_step_of_bit {u L x : Nat} (hodd : u % 2 = 1) (hxu : x < u) (hL : 1 ≤ L) :
    ((2 ^ L * x) / u / 2 ^ (L - 1) = 0 → (2 * x) % u = 2 * x ∧ 2 * x < u) ∧
    ((2 ^ L * x) / u / 2 ^ (L - 1) = 1 → (2 * x) % u = 2 * x - u ∧ u < 2 * x) := by
  have ⟨h0, h1, _⟩ := pow2_window_step (L := L) hodd hxu hL
  refine ⟨fun hb => ⟨Nat.mod_eq_of_lt (h0.mp hb), h0.mp hb⟩, fun hb => ?_⟩
  have hgt := h1.mp hb
  refine ⟨?_, hgt⟩
  have hre : 2 * x = (2 * x - u) + 1 * u := by omega
  conv => lhs; rw [hre]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Eliminate a single fixed-point top window `w = 2^L - 1` (i.e. `t = 0, w = 2^L - 1`). -/
private theorem not_top_window_cycle {u q L a pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g pmin)
    (hq_prime : IsPrime q) (hq_ge5 : 5 ≤ q) (hq_ndvd : ¬ (q ∣ u)) (hq_lt : q < pmin)
    (h4u : 4 * u < q * pmin) (hL : 1 ≤ L) (ha_bound : a * u < 2 ^ L * pmin)
    (rank : Nat → Nat → Nat) (hcert : checkStage1Cert q L a rank = true)
    (hdead0_m2 : rank 0 (2 ^ L - 2) ≠ 0) :
    ∀ x, 0 < x → x < u → Nat.Coprime x u → g x = false →
      (x * invModOf q u + (q - 1)) % q = 0 → (2 ^ L * x) / u ≠ 2 ^ L - 1 := by
  have hzero := stage1_dead_elim hw hpmin hq_prime hq_ge5 hq_ndvd hq_lt h4u hL ha_bound rank hcert
  have hinv := state_invariants hw hpmin hq_prime hq_ge5 hq_ndvd hq_lt h4u hL ha_bound
  have hpow_half : 2 ^ L = 2 * 2 ^ (L - 1) := by
    have hL' : L = (L - 1) + 1 := by omega
    conv => lhs; rw [hL', Nat.pow_succ, Nat.mul_comm]
  have hpow_pos : 0 < 2 ^ (L - 1) := Nat.pos_of_ne_zero (by
    intro hz; have := two_pow_gt_self (L - 1); rw [hz] at this; omega)
  have hclosed : ∀ x, 0 < x → x < u → Nat.Coprime x u → g x = false →
      (x * invModOf q u + (q - 1)) % q = 0 → (2 ^ L * x) / u = 2 ^ L - 1 →
      (((2 * x) % u) * invModOf q u + (q - 1)) % q = 0 ∧ (2 ^ L * ((2 * x) % u)) / u = 2 ^ L - 1 := by
    intro x hx0 hxu hxcop hgx hst0 hwx
    have ⟨_, _, _, hx0', hxu', hxcop', hgx', hst_tr⟩ := hinv x hx0 hxu hxcop hgx
    have ⟨_, _, hww⟩ := pow2_window_step (L := L) hw.u_odd hxu hL
    have hb1 : ((2 ^ L * x) / u) / 2 ^ (L - 1) = 1 := by
      rw [hwx]
      have hre : 2 ^ L - 1 = (2 ^ (L - 1) - 1) + 2 ^ (L - 1) := by omega
      rw [hre, Nat.add_div_right _ hpow_pos, Nat.div_eq_of_lt (by omega)]
    have hst0' : (((2 * x) % u) * invModOf q u + (q - 1)) % q = 0 := by
      dsimp only at hst_tr
      rw [hst_tr, hst0, hb1]; simp
    have hmod_top : (2 ^ L - 1) % 2 ^ (L - 1) = 2 ^ (L - 1) - 1 := by
      have hre : 2 ^ L - 1 = (2 ^ (L - 1) - 1) + 2 ^ (L - 1) := by omega
      rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨hst0', ?_⟩
    rcases hww with hw0 | hw1
    · exfalso
      have h2 : (2 ^ L * ((2 * x) % u)) / u = 2 ^ L - 2 := by
        rw [hw0, hwx, hmod_top]; omega
      have hr0 := hzero _ hx0' hxu' hxcop' hgx'
      rw [hst0', h2] at hr0
      exact hdead0_m2 hr0
    · rw [hw1, hwx, hmod_top]; omega
  intro x hx0 hxu hxcop hgx hst0 hwx
  have hiter : ∀ j, 0 < iterateNat (fun y => (2 * y) % u) j x ∧
      iterateNat (fun y => (2 * y) % u) j x < u ∧
      Nat.Coprime (iterateNat (fun y => (2 * y) % u) j x) u ∧
      g (iterateNat (fun y => (2 * y) % u) j x) = false ∧
      (iterateNat (fun y => (2 * y) % u) j x * invModOf q u + (q - 1)) % q = 0 ∧
      (2 ^ L * iterateNat (fun y => (2 * y) % u) j x) / u = 2 ^ L - 1 ∧
      u - iterateNat (fun y => (2 * y) % u) j x = 2 ^ j * (u - x) := by
    intro j
    induction j with
    | zero => exact ⟨hx0, hxu, hxcop, hgx, hst0, hwx, by simp [iterateNat]⟩
    | succ j ih =>
      rcases ih with ⟨h0, hu, hc, hg, hs0, hwy, hsub⟩
      have ⟨_, _, _, h0', hu', hc', hg', _⟩ := hinv _ h0 hu hc hg
      have hb1 : ((2 ^ L * iterateNat (fun y => (2 * y) % u) j x) / u) / 2 ^ (L - 1) = 1 := by
        rw [hwy]
        have hre : 2 ^ L - 1 = (2 ^ (L - 1) - 1) + 2 ^ (L - 1) := by omega
        rw [hre, Nat.add_div_right _ hpow_pos, Nat.div_eq_of_lt (by omega)]
      have ⟨hT2, hgt⟩ := (t2_step_of_bit (L := L) hw.u_odd hu hL).2 hb1
      have ⟨hs0', hwy'⟩ := hclosed _ h0 hu hc hg hs0 hwy
      refine ⟨h0', hu', hc', hg', hs0', hwy', ?_⟩
      change u - (2 * iterateNat (fun y => (2 * y) % u) j x) % u = 2 ^ (j + 1) * (u - x)
      rw [hT2, Nat.pow_succ]
      have hre : 2 ^ j * 2 * (u - x) = 2 * (2 ^ j * (u - x)) := by ac_rfl
      omega
  have ⟨_, _, _, _, _, _, hsub_u⟩ := hiter u
  have hux_ge1 : 1 ≤ u - x := by omega
  have h2u_gt : u < 2 ^ u := two_pow_gt_self u
  have hprod_ge : 2 ^ u ≤ 2 ^ u * (u - x) := Nat.le_mul_of_pos_right (2 ^ u) hux_ge1
  omega

/-! ## Section 4: Generated Dead-Rank Certificates for q ∈ {17, 13, 19} -/

private def dead1_17 (t w : Nat) : Nat :=
  match t with
  | 0 => match w with
    | 15 => 5
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 6
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 7
    | 28 => 3
    | 29 => 8
    | 30 => 9
    | _ => 0
  | 1 => match w with
    | 15 => 5
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 8
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 28 => 3
    | 30 => 4
    | 31 => 4
    | _ => 0
  | 2 => match w with
    | 15 => 7
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 28 => 3
    | 29 => 3
    | 30 => 3
    | 31 => 3
    | _ => 0
  | 3 => match w with
    | 15 => 2
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 4
    | 28 => 3
    | 29 => 4
    | 30 => 4
    | 31 => 4
    | _ => 0
  | 4 => match w with
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | _ => 0
  | 5 => match w with
    | 15 => 8
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 4
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 4
    | 28 => 3
    | 29 => 4
    | 30 => 6
    | 31 => 6
    | _ => 0
  | 6 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 3
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 3
    | 28 => 3
    | 29 => 3
    | 30 => 3
    | 31 => 3
    | _ => 0
  | 7 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 8 => match w with
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 9 => match w with
    | 15 => 4
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 6
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 9
    | 28 => 3
    | 31 => 5
    | _ => 0
  | 10 => match w with
    | 15 => 3
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 3
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 3
    | 28 => 3
    | 29 => 5
    | 30 => 5
    | 31 => 5
    | _ => 0
  | 11 => match w with
    | 15 => 4
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 9
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 5
    | 28 => 3
    | 29 => 5
    | 30 => 5
    | 31 => 7
    | _ => 0
  | 12 => match w with
    | 15 => 2
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | _ => 0
  | _ => 0

private def dead2_17 (t w : Nat) : Nat :=
  match t with
  | 0 => match w with
    | 15 => 5
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 6
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 7
    | 28 => 3
    | 29 => 8
    | 30 => 9
    | _ => 0
  | 1 => match w with
    | 15 => 5
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 8
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 17
    | 28 => 3
    | 29 => 13
    | 30 => 4
    | 31 => 4
    | _ => 0
  | 2 => match w with
    | 15 => 7
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 16
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 12
    | 28 => 3
    | 29 => 3
    | 30 => 3
    | 31 => 3
    | _ => 0
  | 3 => match w with
    | 15 => 2
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 4
    | 28 => 3
    | 29 => 4
    | 30 => 4
    | 31 => 4
    | _ => 0
  | 4 => match w with
    | 15 => 15
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 11
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | _ => 0
  | 5 => match w with
    | 15 => 8
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 4
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 4
    | 28 => 3
    | 29 => 4
    | 30 => 6
    | 31 => 6
    | _ => 0
  | 6 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 3
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 3
    | 28 => 3
    | 29 => 3
    | 30 => 3
    | 31 => 3
    | _ => 0
  | 7 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 8 => match w with
    | 15 => 10
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 9 => match w with
    | 15 => 4
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 6
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 9
    | 28 => 3
    | 29 => 18
    | 30 => 14
    | 31 => 5
    | _ => 0
  | 10 => match w with
    | 15 => 3
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 3
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 3
    | 28 => 3
    | 29 => 5
    | 30 => 5
    | 31 => 5
    | _ => 0
  | 11 => match w with
    | 15 => 4
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 9
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 5
    | 28 => 3
    | 29 => 5
    | 30 => 5
    | 31 => 7
    | _ => 0
  | 12 => match w with
    | 15 => 2
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | _ => 0
  | _ => 0

private def dead1_13 (t w : Nat) : Nat :=
  match t with
  | 0 => match w with
    | 63 => 7
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 8
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 9
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 119 => 10
    | 120 => 4
    | 121 => 4
    | 122 => 4
    | 123 => 11
    | 124 => 5
    | 125 => 12
    | 126 => 13
    | _ => 0
  | 1 => match w with
    | 63 => 3
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 3
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 3
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 119 => 8
    | 120 => 4
    | 121 => 4
    | 122 => 4
    | 124 => 5
    | 126 => 6
    | 127 => 6
    | _ => 0
  | 2 => match w with
    | 63 => 2
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 2
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 7
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 120 => 4
    | 121 => 4
    | 122 => 4
    | 124 => 5
    | 125 => 5
    | 126 => 5
    | 127 => 5
    | _ => 0
  | 3 => match w with
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 2
    | 112 => 2
    | 113 => 2
    | 114 => 2
    | 115 => 2
    | 116 => 2
    | 117 => 2
    | 118 => 2
    | 119 => 2
    | 120 => 2
    | 121 => 2
    | 122 => 2
    | 123 => 2
    | 124 => 2
    | 125 => 2
    | 126 => 2
    | 127 => 2
    | _ => 0
  | 4 => match w with
    | 63 => 1
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 6
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 120 => 4
    | 121 => 4
    | 122 => 4
    | 123 => 4
    | 124 => 4
    | 125 => 4
    | 126 => 4
    | 127 => 4
    | _ => 0
  | 5 => match w with
    | 63 => 1
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 1
    | 96 => 1
    | 97 => 1
    | 98 => 1
    | 99 => 1
    | 100 => 1
    | 101 => 1
    | 102 => 1
    | 103 => 1
    | 104 => 1
    | 105 => 1
    | 106 => 1
    | 107 => 1
    | 108 => 1
    | 109 => 1
    | 110 => 1
    | 111 => 1
    | 112 => 1
    | 113 => 1
    | 114 => 1
    | 115 => 1
    | 116 => 1
    | 117 => 1
    | 118 => 1
    | 119 => 1
    | 120 => 1
    | 121 => 1
    | 122 => 1
    | 123 => 1
    | 124 => 1
    | 125 => 1
    | 126 => 1
    | 127 => 1
    | _ => 0
  | 6 => match w with
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 1
    | 96 => 1
    | 97 => 1
    | 98 => 1
    | 99 => 1
    | 100 => 1
    | 101 => 1
    | 102 => 1
    | 103 => 1
    | 104 => 1
    | 105 => 1
    | 106 => 1
    | 107 => 1
    | 108 => 1
    | 109 => 1
    | 110 => 1
    | 111 => 1
    | 112 => 1
    | 113 => 1
    | 114 => 1
    | 115 => 1
    | 116 => 1
    | 117 => 1
    | 118 => 1
    | 119 => 1
    | 120 => 1
    | 121 => 1
    | 122 => 1
    | 123 => 1
    | 124 => 1
    | 125 => 1
    | 126 => 1
    | 127 => 1
    | _ => 0
  | 7 => match w with
    | 63 => 6
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 4
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 4
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 119 => 4
    | 120 => 4
    | 121 => 4
    | 122 => 4
    | 123 => 9
    | 124 => 5
    | 127 => 7
    | _ => 0
  | 8 => match w with
    | 63 => 5
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 119 => 3
    | 120 => 3
    | 121 => 3
    | 122 => 3
    | 123 => 3
    | 124 => 3
    | 125 => 3
    | 126 => 3
    | 127 => 3
    | _ => 0
  | _ => 0

private def dead2_13 (t w : Nat) : Nat :=
  match t with
  | 0 => match w with
    | 63 => 7
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 8
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 9
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 119 => 10
    | 120 => 4
    | 121 => 4
    | 122 => 4
    | 123 => 11
    | 124 => 5
    | 125 => 12
    | 126 => 13
    | _ => 0
  | 1 => match w with
    | 63 => 3
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 3
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 3
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 119 => 8
    | 120 => 4
    | 121 => 4
    | 122 => 4
    | 123 => 25
    | 124 => 5
    | 125 => 19
    | 126 => 6
    | 127 => 6
    | _ => 0
  | 2 => match w with
    | 63 => 2
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 2
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 7
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 119 => 24
    | 120 => 4
    | 121 => 4
    | 122 => 4
    | 123 => 18
    | 124 => 5
    | 125 => 5
    | 126 => 5
    | 127 => 5
    | _ => 0
  | 3 => match w with
    | 63 => 21
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 15
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 2
    | 112 => 2
    | 113 => 2
    | 114 => 2
    | 115 => 2
    | 116 => 2
    | 117 => 2
    | 118 => 2
    | 119 => 2
    | 120 => 2
    | 121 => 2
    | 122 => 2
    | 123 => 2
    | 124 => 2
    | 125 => 2
    | 126 => 2
    | 127 => 2
    | _ => 0
  | 4 => match w with
    | 63 => 1
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 6
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 23
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 119 => 17
    | 120 => 4
    | 121 => 4
    | 122 => 4
    | 123 => 4
    | 124 => 4
    | 125 => 4
    | 126 => 4
    | 127 => 4
    | _ => 0
  | 5 => match w with
    | 63 => 1
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 1
    | 96 => 1
    | 97 => 1
    | 98 => 1
    | 99 => 1
    | 100 => 1
    | 101 => 1
    | 102 => 1
    | 103 => 1
    | 104 => 1
    | 105 => 1
    | 106 => 1
    | 107 => 1
    | 108 => 1
    | 109 => 1
    | 110 => 1
    | 111 => 1
    | 112 => 1
    | 113 => 1
    | 114 => 1
    | 115 => 1
    | 116 => 1
    | 117 => 1
    | 118 => 1
    | 119 => 1
    | 120 => 1
    | 121 => 1
    | 122 => 1
    | 123 => 1
    | 124 => 1
    | 125 => 1
    | 126 => 1
    | 127 => 1
    | _ => 0
  | 6 => match w with
    | 63 => 14
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 1
    | 96 => 1
    | 97 => 1
    | 98 => 1
    | 99 => 1
    | 100 => 1
    | 101 => 1
    | 102 => 1
    | 103 => 1
    | 104 => 1
    | 105 => 1
    | 106 => 1
    | 107 => 1
    | 108 => 1
    | 109 => 1
    | 110 => 1
    | 111 => 1
    | 112 => 1
    | 113 => 1
    | 114 => 1
    | 115 => 1
    | 116 => 1
    | 117 => 1
    | 118 => 1
    | 119 => 1
    | 120 => 1
    | 121 => 1
    | 122 => 1
    | 123 => 1
    | 124 => 1
    | 125 => 1
    | 126 => 1
    | 127 => 1
    | _ => 0
  | 7 => match w with
    | 63 => 6
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 4
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 4
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 119 => 4
    | 120 => 4
    | 121 => 4
    | 122 => 4
    | 123 => 9
    | 124 => 5
    | 125 => 26
    | 126 => 20
    | 127 => 7
    | _ => 0
  | 8 => match w with
    | 63 => 5
    | 64 => 1
    | 65 => 1
    | 66 => 1
    | 67 => 1
    | 68 => 1
    | 69 => 1
    | 70 => 1
    | 71 => 1
    | 72 => 1
    | 73 => 1
    | 74 => 1
    | 75 => 1
    | 76 => 1
    | 77 => 1
    | 78 => 1
    | 79 => 1
    | 80 => 1
    | 81 => 1
    | 82 => 1
    | 83 => 1
    | 84 => 1
    | 85 => 1
    | 86 => 1
    | 87 => 1
    | 88 => 1
    | 89 => 1
    | 90 => 1
    | 91 => 1
    | 92 => 1
    | 93 => 1
    | 94 => 1
    | 95 => 22
    | 96 => 2
    | 97 => 2
    | 98 => 2
    | 99 => 2
    | 100 => 2
    | 101 => 2
    | 102 => 2
    | 103 => 2
    | 104 => 2
    | 105 => 2
    | 106 => 2
    | 107 => 2
    | 108 => 2
    | 109 => 2
    | 110 => 2
    | 111 => 16
    | 112 => 3
    | 113 => 3
    | 114 => 3
    | 115 => 3
    | 116 => 3
    | 117 => 3
    | 118 => 3
    | 119 => 3
    | 120 => 3
    | 121 => 3
    | 122 => 3
    | 123 => 3
    | 124 => 3
    | 125 => 3
    | 126 => 3
    | 127 => 3
    | _ => 0
  | _ => 0

private def dead1_19 (t w : Nat) : Nat :=
  match t with
  | 0 => match w with
    | 15 => 5
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 6
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 7
    | 28 => 3
    | 29 => 8
    | 30 => 9
    | _ => 0
  | 1 => match w with
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 8
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 4
    | 28 => 3
    | 29 => 4
    | 30 => 4
    | 31 => 4
    | _ => 0
  | 2 => match w with
    | 15 => 7
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 3
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 3
    | 28 => 3
    | 29 => 3
    | 30 => 3
    | 31 => 3
    | _ => 0
  | 3 => match w with
    | 15 => 4
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 6
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 28 => 3
    | 30 => 8
    | _ => 0
  | 4 => match w with
    | 15 => 2
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | _ => 0
  | 5 => match w with
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 5
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 28 => 3
    | 29 => 10
    | 30 => 6
    | 31 => 6
    | _ => 0
  | 6 => match w with
    | 15 => 5
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 28 => 3
    | 29 => 7
    | 31 => 12
    | _ => 0
  | 7 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 7
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 28 => 3
    | 29 => 3
    | 30 => 3
    | 31 => 3
    | _ => 0
  | 8 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 9 => match w with
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 10 => match w with
    | 15 => 4
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 9
    | 28 => 3
    | 29 => 5
    | 30 => 5
    | 31 => 5
    | _ => 0
  | 11 => match w with
    | 15 => 3
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 5
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 7
    | 28 => 3
    | _ => 0
  | 12 => match w with
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 6
    | 28 => 3
    | 30 => 11
    | 31 => 7
    | _ => 0
  | 13 => match w with
    | 15 => 2
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 8
    | 28 => 3
    | 30 => 4
    | 31 => 4
    | _ => 0
  | 14 => match w with
    | 15 => 6
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | _ => 0
  | _ => 0

private def dead2_19 (t w : Nat) : Nat :=
  match t with
  | 0 => match w with
    | 15 => 5
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 6
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 7
    | 28 => 3
    | 29 => 8
    | 30 => 9
    | _ => 0
  | 1 => match w with
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 8
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 4
    | 28 => 3
    | 29 => 4
    | 30 => 4
    | 31 => 4
    | _ => 0
  | 2 => match w with
    | 15 => 7
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 3
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 3
    | 28 => 3
    | 29 => 3
    | 30 => 3
    | 31 => 3
    | _ => 0
  | 3 => match w with
    | 15 => 4
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 6
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 15
    | 28 => 3
    | 30 => 8
    | _ => 0
  | 4 => match w with
    | 15 => 2
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | _ => 0
  | 5 => match w with
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 5
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 28 => 3
    | 29 => 10
    | 30 => 6
    | 31 => 6
    | _ => 0
  | 6 => match w with
    | 15 => 5
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 14
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 28 => 3
    | 29 => 7
    | 31 => 12
    | _ => 0
  | 7 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 7
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 12
    | 28 => 3
    | 29 => 3
    | 30 => 3
    | 31 => 3
    | _ => 0
  | 8 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 9 => match w with
    | 15 => 10
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 10 => match w with
    | 15 => 4
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 9
    | 28 => 3
    | 29 => 5
    | 30 => 5
    | 31 => 5
    | _ => 0
  | 11 => match w with
    | 15 => 3
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 5
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 7
    | 28 => 3
    | 29 => 16
    | 31 => 9
    | _ => 0
  | 12 => match w with
    | 15 => 13
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 6
    | 28 => 3
    | 30 => 11
    | 31 => 7
    | _ => 0
  | 13 => match w with
    | 15 => 2
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 8
    | 28 => 3
    | 29 => 13
    | 30 => 4
    | 31 => 4
    | _ => 0
  | 14 => match w with
    | 15 => 6
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 11
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | _ => 0
  | _ => 0

private theorem cert17_stage1_ok : checkStage1Cert 17 5 15 dead1_17 = true := by decide
private theorem cert17_stage2_ok : checkDeadCert 17 5 15 [(0, 31)] dead2_17 = true := by decide
private theorem cert13_stage1_ok : checkStage1Cert 13 7 63 dead1_13 = true := by decide
private theorem cert13_stage2_ok : checkDeadCert 13 7 63 [(0, 127)] dead2_13 = true := by decide
private theorem cert19_stage1_ok : checkStage1Cert 19 5 15 dead1_19 = true := by decide
private theorem cert19_stage2_ok :
    checkDeadCert 19 5 15
      [(0, 31), (1, 15), (3, 31), (6, 30), (12, 29), (5, 27), (10, 23),
       (5, 15), (11, 30), (3, 29), (6, 27), (12, 23)]
      dead2_19 = true := by decide

private theorem isPrime_13 : IsPrime 13 := ⟨by omega, fun d hd => by
  have hle : d ≤ 13 := Nat.le_of_dvd (by omega) hd
  have : (List.range 14).all (fun x => !(13 % x == 0) || (x == 1 || x == 13)) = true := by decide
  have h := List.all_eq_true.mp this d (List.mem_range.mpr (by omega))
  have hmod : 13 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [hmod] at h; exact h⟩

private theorem isPrime_17 : IsPrime 17 := ⟨by omega, fun d hd => by
  have hle : d ≤ 17 := Nat.le_of_dvd (by omega) hd
  have : (List.range 18).all (fun x => !(17 % x == 0) || (x == 1 || x == 17)) = true := by decide
  have h := List.all_eq_true.mp this d (List.mem_range.mpr (by omega))
  have hmod : 17 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [hmod] at h; exact h⟩

private theorem isPrime_19 : IsPrime 19 := ⟨by omega, fun d hd => by
  have hle : d ≤ 19 := Nat.le_of_dvd (by omega) hd
  have : (List.range 20).all (fun x => !(19 % x == 0) || (x == 1 || x == 19)) = true := by decide
  have h := List.all_eq_true.mp this d (List.mem_range.mpr (by omega))
  have hmod : 19 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [hmod] at h; exact h⟩

/-! ## Section 5: Theorems F9 (Mod-17, Mod-13, Mod-19 & P(19) = 4,849,845 | u) -/

/-- **Theorem F9a (I1-A: Mod-17 `T₂`-Automaton Bound)**: `17 ∤ u ∧ u > 37 → 32 * pmin ≤ 15 * u`. -/
theorem F9_Mod17_Automaton_Bound {u pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hu37 : 37 < u) (h17 : ¬ (17 ∣ u))
    (hpmin : IsMinDirtyBound u g pmin) :
    32 * pmin ≤ 15 * u := by
  apply Classical.byContradiction
  intro hgt
  have h15 : 15 * u < 32 * pmin := by omega
  have hpmin_gt17 : 17 < pmin := by omega
  have h4u : 4 * u < 17 * pmin := by omega
  have hno31 := not_top_window_cycle (q := 17) (L := 5) (a := 15) hw hpmin isPrime_17 (by decide) h17 hpmin_gt17 h4u
    (by omega) (by simpa using h15) dead1_17 cert17_stage1_ok (by decide)
  exact dead_cert_contradiction (q := 17) (L := 5) (a := 15) hw hpmin isPrime_17 (by decide) h17 hpmin_gt17 h4u
    (by omega) (by simpa using h15) [(0, 31)] dead2_17 cert17_stage2_ok
    (fun x hx0 hxu hxcop hgx => by
      simp only [isExcluded, List.any_cons, List.any_nil, Bool.or_false]
      cases h : ((0 == (x * invModOf 17 u + 16) % 17) && (31 == (2 ^ 5 * x) / u))
      · rfl
      · exfalso
        have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
        exact hno31 x hx0 hxu hxcop hgx (beq_iff_eq.mp h1).symm (beq_iff_eq.mp h2).symm)

/-- **Theorem F9b (I1-A: Mod-13 `T₂`-Automaton Bound)**: `13 ∤ u ∧ u > 27 → 128 * pmin ≤ 63 * u`. -/
theorem F9_Mod13_Automaton_Bound {u pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hu27 : 27 < u) (h13 : ¬ (13 ∣ u))
    (hpmin : IsMinDirtyBound u g pmin) :
    128 * pmin ≤ 63 * u := by
  apply Classical.byContradiction
  intro hgt
  have h63 : 63 * u < 128 * pmin := by omega
  have hpmin_gt13 : 13 < pmin := by omega
  have h4u : 4 * u < 13 * pmin := by omega
  have hno127 := not_top_window_cycle (q := 13) (L := 7) (a := 63) hw hpmin isPrime_13 (by decide) h13 hpmin_gt13 h4u
    (by omega) (by simpa using h63) dead1_13 cert13_stage1_ok (by decide)
  exact dead_cert_contradiction (q := 13) (L := 7) (a := 63) hw hpmin isPrime_13 (by decide) h13 hpmin_gt13 h4u
    (by omega) (by simpa using h63) [(0, 127)] dead2_13 cert13_stage2_ok
    (fun x hx0 hxu hxcop hgx => by
      simp only [isExcluded, List.any_cons, List.any_nil, Bool.or_false]
      cases h : ((0 == (x * invModOf 13 u + 12) % 13) && (127 == (2 ^ 7 * x) / u))
      · rfl
      · exfalso
        have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
        exact hno127 x hx0 hxu hxcop hgx (beq_iff_eq.mp h1).symm (beq_iff_eq.mp h2).symm)

/-- **Theorem F9c (I1-A: Mod-19 `T₂`-Automaton Bound)**: `19 ∤ u ∧ u > 63 → 32 * pmin ≤ 15 * u`. -/
theorem F9_Mod19_Automaton_Bound {u pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hu63 : 63 < u) (h19 : ¬ (19 ∣ u))
    (hpmin : IsMinDirtyBound u g pmin) :
    32 * pmin ≤ 15 * u := by
  apply Classical.byContradiction
  intro hgt
  have h15 : 15 * u < 32 * pmin := by omega
  have hpmin_gt19 : 19 < pmin := by omega
  have h4u : 4 * u < 19 * pmin := by omega
  let st (x : Nat) : Nat := (x * invModOf 19 u + 18) % 19
  let win (x : Nat) : Nat := (2 ^ 5 * x) / u
  let Dirty (x : Nat) : Prop := 0 < x ∧ x < u ∧ Nat.Coprime x u ∧ g x = false
  have hinv := state_invariants (q := 19) (L := 5) (a := 15) hw hpmin isPrime_19 (by decide) h19 hpmin_gt19 h4u
    (by omega) (by simpa using h15)
  have hzero := stage1_dead_elim (q := 19) (L := 5) (a := 15) hw hpmin isPrime_19 (by decide) h19 hpmin_gt19 h4u
    (by omega) (by simpa using h15) dead1_19 cert19_stage1_ok
  -- Helper: forced transition on `(t, w)` when the alternative window bit is dead in `dead1_19`.
  have hstep19 : ∀ x, Dirty x → ∀ t w b t' w',
      st x = t → win x = w → b = w / 16 →
      t' = (2 * t + (1 - b)) % 19 →
      (∀ bn ∈ ([0, 1] : List Nat), 15 ≤ (w % 16) * 2 + bn → (w % 16) * 2 + bn ≠ w' → dead1_19 t' ((w % 16) * 2 + bn) ≠ 0) →
      Dirty ((2 * x) % u) ∧ st ((2 * x) % u) = t' ∧ win ((2 * x) % u) = w' ∧
      (b = 0 → (2 * x) % u = 2 * x) ∧ (b = 1 → (2 * x) % u = 2 * x - u) := by
    intro x ⟨hx0, hxu, hxcop, hgx⟩ t w b t' w' hst hwin hb ht' hdead_alt
    have ⟨_, _, _, hx0', hxu', hxcop', hgx', hst_tr⟩ := hinv x hx0 hxu hxcop hgx
    have hst_eq : st ((2 * x) % u) = t' := by
      dsimp only [st]
      refine hst_tr.trans ?_
      change (2 * st x + (1 - win x / 2 ^ (5 - 1))) % 19 = t'
      rw [hst, hwin, show 2 ^ (5 - 1) = 16 by decide, ← hb, ht']
    have ⟨_, _, hww⟩ := pow2_window_step (L := 5) hw.u_odd hxu (by omega)
    have hwin_eq : win ((2 * x) % u) = w' := by
      have hz := hzero _ hx0' hxu' hxcop' hgx'
      change dead1_19 (st ((2 * x) % u)) (win ((2 * x) % u)) = 0 at hz
      rw [hst_eq] at hz
      dsimp only [win] at hwin
      rcases hww with hw0 | hw1
      · have hw0' : win ((2 * x) % u) = (w % 16) * 2 + 0 := by
          dsimp only [win]; rw [hw0, hwin]; simp
        by_cases heq : (w % 16) * 2 + 0 = w'
        · rw [hw0', heq]
        · exfalso
          have hwa' := (hinv _ hx0' hxu' hxcop' hgx').2.1
          change 15 ≤ win ((2 * x) % u) at hwa'
          rw [hw0'] at hz hwa'; exact hdead_alt 0 (by decide) hwa' heq hz
      · have hw1' : win ((2 * x) % u) = (w % 16) * 2 + 1 := by
          dsimp only [win]; rw [hw1, hwin]
        by_cases heq : (w % 16) * 2 + 1 = w'
        · rw [hw1', heq]
        · exfalso
          have hwa' := (hinv _ hx0' hxu' hxcop' hgx').2.1
          change 15 ≤ win ((2 * x) % u) at hwa'
          rw [hw1'] at hz hwa'; exact hdead_alt 1 (by decide) hwa' heq hz
    have htb := t2_step_of_bit (L := 5) hw.u_odd hxu (by omega)
    refine ⟨⟨hx0', hxu', hxcop', hgx'⟩, hst_eq, hwin_eq,
      fun hb0 => (htb.1 (by dsimp only [win] at hwin; rw [hwin, ← hb]; exact hb0)).1,
      fun hb1 => (htb.2 (by dsimp only [win] at hwin; rw [hwin, ← hb]; exact hb1)).1⟩
  -- Eliminate cyc0 = {(0, 31)}
  have hno_cyc0 : ∀ x, Dirty x → ¬ (st x = 0 ∧ win x = 31) := by
    intro x hx ⟨hs, hw'⟩
    exact not_top_window_cycle (q := 19) (L := 5) (a := 15) hw hpmin isPrime_19 (by decide) h19 hpmin_gt19 h4u
      (by omega) (by simpa using h15) dead1_19 cert19_stage1_ok (by decide)
      x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hs hw'
  -- Eliminate cyc1: (1,15) -> (3,31) -> (6,30) -> (12,29) -> (5,27) -> (10,23) -> (1,15)
  -- Bit word: 0 1 1 1 1 1  =>  x_{n+6} = 64*x_n - 31*u  =>  63*x = 31*u  =>  u | 63
  let step6 (y : Nat) : Nat := iterateNat (fun z => (2 * z) % u) 6 y
  have hcyc1_step : ∀ x, Dirty x → st x = 1 → win x = 15 →
      Dirty (step6 x) ∧ st (step6 x) = 1 ∧ win (step6 x) = 15 ∧
      63 * (step6 x : Int) - 31 * (u : Int) = 64 * (63 * (x : Int) - 31 * (u : Int)) := by
    intro x hx hs hw0
    have ⟨hd1, hs1, hw1, he1, _⟩ := hstep19 x hx 1 15 0 3 31 hs hw0 (by decide) (by decide) (by decide)
    have h1eq := he1 rfl
    have ⟨hd2, hs2, hw2, _, he2⟩ := hstep19 _ hd1 3 31 1 6 30 hs1 hw1 (by decide) (by decide) (by decide)
    have h2eq := he2 rfl
    have ⟨hd3, hs3, hw3, _, he3⟩ := hstep19 _ hd2 6 30 1 12 29 hs2 hw2 (by decide) (by decide) (by decide)
    have h3eq := he3 rfl
    have ⟨hd4, hs4, hw4, _, he4⟩ := hstep19 _ hd3 12 29 1 5 27 hs3 hw3 (by decide) (by decide) (by decide)
    have h4eq := he4 rfl
    have ⟨hd5, hs5, hw5, _, he5⟩ := hstep19 _ hd4 5 27 1 10 23 hs4 hw4 (by decide) (by decide) (by decide)
    have h5eq := he5 rfl
    have ⟨hd6, hs6, hw6, _, he6⟩ := hstep19 _ hd5 10 23 1 1 15 hs5 hw5 (by decide) (by decide) (by decide)
    have h6eq := he6 rfl
    refine ⟨hd6, hs6, hw6, ?_⟩
    have hs1_eq : (2 * x) % u = 2 * x := h1eq
    have hstep_nat : step6 x = 64 * x - 31 * u := by
      dsimp only [step6, iterateNat]
      rw [h6eq, h5eq, h4eq, h3eq, h2eq, h1eq]
      have hlt_x : u < 2 * (2 * x) := by
        have := (t2_step_of_bit (L := 5) hw.u_odd hd1.2.1 (by omega)).2 (by change win ((2 * x) % u) / 16 = 1; rw [hw1])
        rw [h1eq] at this; exact this.2
      have hlt_2 : u < 2 * (2 * (2 * x) - u) := by
        have := (t2_step_of_bit (L := 5) hw.u_odd hd2.2.1 (by omega)).2 (by change win _ / 16 = 1; rw [hw2])
        rw [h2eq, h1eq] at this; exact this.2
      have hlt_3 : u < 2 * (2 * (2 * (2 * x) - u) - u) := by
        have := (t2_step_of_bit (L := 5) hw.u_odd hd3.2.1 (by omega)).2 (by change win _ / 16 = 1; rw [hw3])
        rw [h3eq, h2eq, h1eq] at this; exact this.2
      have hlt_4 : u < 2 * (2 * (2 * (2 * (2 * x) - u) - u) - u) := by
        have := (t2_step_of_bit (L := 5) hw.u_odd hd4.2.1 (by omega)).2 (by change win _ / 16 = 1; rw [hw4])
        rw [h4eq, h3eq, h2eq, h1eq] at this; exact this.2
      have hlt_5 : u < 2 * (2 * (2 * (2 * (2 * (2 * x) - u) - u) - u) - u) := by
        have := (t2_step_of_bit (L := 5) hw.u_odd hd5.2.1 (by omega)).2 (by change win _ / 16 = 1; rw [hw5])
        rw [h5eq, h4eq, h3eq, h2eq, h1eq] at this; exact this.2
      omega
    rw [hstep_nat]; omega
  have hno_cyc1_0 : ∀ x, Dirty x → ¬ (st x = 1 ∧ win x = 15) := by
    intro x hx ⟨hs, hw0⟩
    let seq (j : Nat) : Nat := iterateNat step6 j x
    have hseq : ∀ j, Dirty (seq j) ∧ st (seq j) = 1 ∧ win (seq j) = 15 ∧
        63 * (seq j : Int) - 31 * (u : Int) = (64 : Int) ^ j * (63 * (x : Int) - 31 * (u : Int)) := by
      intro j
      induction j with
      | zero => exact ⟨hx, hs, hw0, by simp [seq, iterateNat]⟩
      | succ j ih =>
        rcases ih with ⟨hdj, hsj, hwj, heq⟩
        have ⟨hdn, hsn, hwn, hrel⟩ := hcyc1_step (seq j) hdj hsj hwj
        refine ⟨hdn, hsn, hwn, ?_⟩
        change 63 * (step6 (seq j) : Int) - 31 * (u : Int) = (64 : Int) ^ (j + 1) * (63 * (x : Int) - 31 * (u : Int))
        rw [hrel, heq, Int.pow_succ]
        rw [Int.mul_comm ((64 : Int) ^ j) 64, Int.mul_assoc]
    have ⟨hdu, _, _, hequ⟩ := hseq u
    have h64u : ∀ n : Nat, 1 ≤ n → 64 * n ≤ 64 ^ n := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _
        by_cases h0 : n = 0
        · subst h0; decide
        · have ih' := ih (by omega); rw [Nat.pow_succ]; omega
    have hpow_ge : (64 * u : Int) ≤ (64 : Int) ^ u := by
      have h : ((64 * u : Nat) : Int) ≤ ((64 ^ u : Nat) : Int) := Int.ofNat_le.mpr (h64u u (by omega))
      rw [nat_pow_cast_int 64 u] at h; simpa using h
    have hlt_u : seq u < u := hdu.2.1
    let d : Int := 63 * (x : Int) - 31 * (u : Int)
    have hd0 : d = 0 := by
      by_cases hpos : 0 < d
      · have hpos64 : (0 : Int) ≤ (64 : Int) ^ u := Int.pow_nonneg (by omega)
        have hmul_ge : (64 : Int) ^ u * 1 ≤ (64 : Int) ^ u * d :=
          Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ d by omega) hpos64
        rw [Int.mul_one] at hmul_ge
        have hequ' : 63 * (seq u : Int) - 31 * (u : Int) = (64 : Int) ^ u * d := hequ
        omega
      · by_cases hneg : d < 0
        · have hpos64 : (0 : Int) ≤ (64 : Int) ^ u := Int.pow_nonneg (by omega)
          have hmul_le : (64 : Int) ^ u * d ≤ (64 : Int) ^ u * (-1) :=
            Int.mul_le_mul_of_nonneg_left (show d ≤ (-1 : Int) by omega) hpos64
          rw [Int.mul_neg, Int.mul_one] at hmul_le
          have hequ' : 63 * (seq u : Int) - 31 * (u : Int) = (64 : Int) ^ u * d := hequ
          omega
        · omega
    have hnat : 63 * x = 31 * u := by omega
    have hu_d : u ∣ 63 := hx.2.2.1.symm.dvd_of_dvd_mul_right ⟨31, by rw [hnat, Nat.mul_comm]⟩
    have := Nat.le_of_dvd (by omega) hu_d
    omega
  -- Eliminate cyc6: (5,15) -> (11,30) -> (3,29) -> (6,27) -> (12,23) -> (5,15)
  -- Bit word: 0 1 1 1 1  =>  x_{n+5} = 32*x_n - 15*u  =>  31*x = 15*u  =>  u | 31
  let step5 (y : Nat) : Nat := iterateNat (fun z => (2 * z) % u) 5 y
  have hno_3_31 : ∀ x, Dirty x → ¬ (st x = 3 ∧ win x = 31) := by
    intro x hx ⟨h0, h1⟩
    have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 3 31 1 6 30 h0 h1 (by decide) (by decide) (by decide)
    have ⟨d2, s2, w2, _, _⟩ := hstep19 _ d1 6 30 1 12 29 s1 w1 (by decide) (by decide) (by decide)
    have ⟨d3, s3, w3, _, _⟩ := hstep19 _ d2 12 29 1 5 27 s2 w2 (by decide) (by decide) (by decide)
    have ⟨d4, s4, w4, _, _⟩ := hstep19 _ d3 5 27 1 10 23 s3 w3 (by decide) (by decide) (by decide)
    have ⟨d5, s5, w5, _, _⟩ := hstep19 _ d4 10 23 1 1 15 s4 w4 (by decide) (by decide) (by decide)
    exact hno_cyc1_0 _ d5 ⟨s5, w5⟩
  have hno_11_31 : ∀ x, Dirty x → ¬ (st x = 11 ∧ win x = 31) := by
    intro x hx ⟨h0, h1⟩
    have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 11 31 1 3 31 h0 h1 (by decide) (by decide) (by decide)
    exact hno_3_31 _ d1 ⟨s1, w1⟩
  have h5_15_to_11_30 : ∀ x, Dirty x → st x = 5 → win x = 15 →
      Dirty ((2 * x) % u) ∧ st ((2 * x) % u) = 11 ∧ win ((2 * x) % u) = 30 ∧ (2 * x) % u = 2 * x := by
    intro x ⟨hx0, hxu, hxcop, hgx⟩ hst hwin
    have ⟨_, _, _, hx0', hxu', hxcop', hgx', hst_tr⟩ := hinv x hx0 hxu hxcop hgx
    have hst_eq : st ((2 * x) % u) = 11 := by
      dsimp only [st]
      refine hst_tr.trans ?_
      change (2 * st x + (1 - win x / 2 ^ (5 - 1))) % 19 = 11
      rw [hst, hwin]
    have ⟨_, _, hww⟩ := pow2_window_step (L := 5) hw.u_odd hxu (by omega)
    have hwin_eq : win ((2 * x) % u) = 30 := by
      dsimp only [win] at hwin
      rcases hww with hw0 | hw1
      · dsimp only [win]; rw [hw0, hwin]
      · exfalso
        have hw31 : win ((2 * x) % u) = 31 := by dsimp only [win]; rw [hw1, hwin]
        exact hno_11_31 _ ⟨hx0', hxu', hxcop', hgx'⟩ ⟨hst_eq, hw31⟩
    have heq := (t2_step_of_bit (L := 5) hw.u_odd hxu (by omega)).1 (by dsimp only [win] at hwin; rw [hwin])
    exact ⟨⟨hx0', hxu', hxcop', hgx'⟩, hst_eq, hwin_eq, heq.1⟩
  have hcyc6_step : ∀ x, Dirty x → st x = 5 → win x = 15 →
      Dirty (step5 x) ∧ st (step5 x) = 5 ∧ win (step5 x) = 15 ∧
      31 * (step5 x : Int) - 15 * (u : Int) = 32 * (31 * (x : Int) - 15 * (u : Int)) := by
    intro x hx hs hw0
    have ⟨hd1, hs1, hw1, h1eq⟩ := h5_15_to_11_30 x hx hs hw0
    have ⟨hd2, hs2, hw2, _, he2⟩ := hstep19 _ hd1 11 30 1 3 29 hs1 hw1 (by decide) (by decide) (by decide)
    have h2eq := he2 rfl
    have ⟨hd3, hs3, hw3, _, he3⟩ := hstep19 _ hd2 3 29 1 6 27 hs2 hw2 (by decide) (by decide) (by decide)
    have h3eq := he3 rfl
    have ⟨hd4, hs4, hw4, _, he4⟩ := hstep19 _ hd3 6 27 1 12 23 hs3 hw3 (by decide) (by decide) (by decide)
    have h4eq := he4 rfl
    have ⟨hd5, hs5, hw5, _, he5⟩ := hstep19 _ hd4 12 23 1 5 15 hs4 hw4 (by decide) (by decide) (by decide)
    have h5eq := he5 rfl
    refine ⟨hd5, hs5, hw5, ?_⟩
    have hstep_nat : step5 x = 32 * x - 15 * u := by
      dsimp only [step5, iterateNat]
      rw [h5eq, h4eq, h3eq, h2eq, h1eq]
      have hlt_1 : u < 2 * (2 * x) := by
        have := (t2_step_of_bit (L := 5) hw.u_odd hd1.2.1 (by omega)).2 (by change win _ / 16 = 1; rw [hw1])
        rw [h1eq] at this; exact this.2
      have hlt_2 : u < 2 * (2 * (2 * x) - u) := by
        have := (t2_step_of_bit (L := 5) hw.u_odd hd2.2.1 (by omega)).2 (by change win _ / 16 = 1; rw [hw2])
        rw [h2eq, h1eq] at this; exact this.2
      have hlt_3 : u < 2 * (2 * (2 * (2 * x) - u) - u) := by
        have := (t2_step_of_bit (L := 5) hw.u_odd hd3.2.1 (by omega)).2 (by change win _ / 16 = 1; rw [hw3])
        rw [h3eq, h2eq, h1eq] at this; exact this.2
      have hlt_4 : u < 2 * (2 * (2 * (2 * (2 * x) - u) - u) - u) := by
        have := (t2_step_of_bit (L := 5) hw.u_odd hd4.2.1 (by omega)).2 (by change win _ / 16 = 1; rw [hw4])
        rw [h4eq, h3eq, h2eq, h1eq] at this; exact this.2
      omega
    rw [hstep_nat]; omega
  have hno_cyc6_0 : ∀ x, Dirty x → ¬ (st x = 5 ∧ win x = 15) := by
    intro x hx ⟨hs, hw0⟩
    let seq (j : Nat) : Nat := iterateNat step5 j x
    have hseq : ∀ j, Dirty (seq j) ∧ st (seq j) = 5 ∧ win (seq j) = 15 ∧
        31 * (seq j : Int) - 15 * (u : Int) = (32 : Int) ^ j * (31 * (x : Int) - 15 * (u : Int)) := by
      intro j
      induction j with
      | zero => exact ⟨hx, hs, hw0, by simp [seq, iterateNat]⟩
      | succ j ih =>
        rcases ih with ⟨hdj, hsj, hwj, heq⟩
        have ⟨hdn, hsn, hwn, hrel⟩ := hcyc6_step (seq j) hdj hsj hwj
        refine ⟨hdn, hsn, hwn, ?_⟩
        change 31 * (step5 (seq j) : Int) - 15 * (u : Int) = (32 : Int) ^ (j + 1) * (31 * (x : Int) - 15 * (u : Int))
        rw [hrel, heq, Int.pow_succ]
        rw [Int.mul_comm ((32 : Int) ^ j) 32, Int.mul_assoc]
    have ⟨hdu, _, _, hequ⟩ := hseq u
    have h32u : ∀ n : Nat, 1 ≤ n → 32 * n ≤ 32 ^ n := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _
        by_cases h0 : n = 0
        · subst h0; decide
        · have ih' := ih (by omega); rw [Nat.pow_succ]; omega
    have hpow_ge : (32 * u : Int) ≤ (32 : Int) ^ u := by
      have h : ((32 * u : Nat) : Int) ≤ ((32 ^ u : Nat) : Int) := Int.ofNat_le.mpr (h32u u (by omega))
      rw [nat_pow_cast_int 32 u] at h; simpa using h
    have hlt_u : seq u < u := hdu.2.1
    let d : Int := 31 * (x : Int) - 15 * (u : Int)
    have hd0 : d = 0 := by
      by_cases hpos : 0 < d
      · have hpos32 : (0 : Int) ≤ (32 : Int) ^ u := Int.pow_nonneg (by omega)
        have hmul_ge : (32 : Int) ^ u * 1 ≤ (32 : Int) ^ u * d :=
          Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ d by omega) hpos32
        rw [Int.mul_one] at hmul_ge
        have hequ' : 31 * (seq u : Int) - 15 * (u : Int) = (32 : Int) ^ u * d := hequ
        omega
      · by_cases hneg : d < 0
        · have hpos32 : (0 : Int) ≤ (32 : Int) ^ u := Int.pow_nonneg (by omega)
          have hmul_le : (32 : Int) ^ u * d ≤ (32 : Int) ^ u * (-1) :=
            Int.mul_le_mul_of_nonneg_left (show d ≤ (-1 : Int) by omega) hpos32
          rw [Int.mul_neg, Int.mul_one] at hmul_le
          have hequ' : 31 * (seq u : Int) - 15 * (u : Int) = (32 : Int) ^ u * d := hequ
          omega
        · omega
    have hnat : 31 * x = 15 * u := by omega
    have hu_d : u ∣ 31 := hx.2.2.1.symm.dvd_of_dvd_mul_right ⟨15, by rw [hnat, Nat.mul_comm]⟩
    have := Nat.le_of_dvd (by omega) hu_d
    omega
  -- Propagate absence forward around cyc1 and cyc6 so every excluded state is impossible.
  have hno_any : ∀ x, Dirty x →
      isExcluded
        [(0, 31), (1, 15), (3, 31), (6, 30), (12, 29), (5, 27), (10, 23),
         (5, 15), (11, 30), (3, 29), (6, 27), (12, 23)]
        (st x) (win x) = false := by
    intro x hx
    cases he : isExcluded
      [(0, 31), (1, 15), (3, 31), (6, 30), (12, 29), (5, 27), (10, 23),
       (5, 15), (11, 30), (3, 29), (6, 27), (12, 23)]
      (st x) (win x)
    · rfl
    · exfalso
      simp only [isExcluded, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ |
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact hno_cyc0 x hx ⟨h0.symm, h1.symm⟩
      · exact hno_cyc1_0 x hx ⟨h0.symm, h1.symm⟩
      · have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 3 31 1 6 30 h0.symm h1.symm (by decide) (by decide) (by decide)
        have ⟨d2, s2, w2, _, _⟩ := hstep19 _ d1 6 30 1 12 29 s1 w1 (by decide) (by decide) (by decide)
        have ⟨d3, s3, w3, _, _⟩ := hstep19 _ d2 12 29 1 5 27 s2 w2 (by decide) (by decide) (by decide)
        have ⟨d4, s4, w4, _, _⟩ := hstep19 _ d3 5 27 1 10 23 s3 w3 (by decide) (by decide) (by decide)
        have ⟨d5, s5, w5, _, _⟩ := hstep19 _ d4 10 23 1 1 15 s4 w4 (by decide) (by decide) (by decide)
        exact hno_cyc1_0 _ d5 ⟨s5, w5⟩
      · have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 6 30 1 12 29 h0.symm h1.symm (by decide) (by decide) (by decide)
        have ⟨d2, s2, w2, _, _⟩ := hstep19 _ d1 12 29 1 5 27 s1 w1 (by decide) (by decide) (by decide)
        have ⟨d3, s3, w3, _, _⟩ := hstep19 _ d2 5 27 1 10 23 s2 w2 (by decide) (by decide) (by decide)
        have ⟨d4, s4, w4, _, _⟩ := hstep19 _ d3 10 23 1 1 15 s3 w3 (by decide) (by decide) (by decide)
        exact hno_cyc1_0 _ d4 ⟨s4, w4⟩
      · have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 12 29 1 5 27 h0.symm h1.symm (by decide) (by decide) (by decide)
        have ⟨d2, s2, w2, _, _⟩ := hstep19 _ d1 5 27 1 10 23 s1 w1 (by decide) (by decide) (by decide)
        have ⟨d3, s3, w3, _, _⟩ := hstep19 _ d2 10 23 1 1 15 s2 w2 (by decide) (by decide) (by decide)
        exact hno_cyc1_0 _ d3 ⟨s3, w3⟩
      · have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 5 27 1 10 23 h0.symm h1.symm (by decide) (by decide) (by decide)
        have ⟨d2, s2, w2, _, _⟩ := hstep19 _ d1 10 23 1 1 15 s1 w1 (by decide) (by decide) (by decide)
        exact hno_cyc1_0 _ d2 ⟨s2, w2⟩
      · have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 10 23 1 1 15 h0.symm h1.symm (by decide) (by decide) (by decide)
        exact hno_cyc1_0 _ d1 ⟨s1, w1⟩
      · exact hno_cyc6_0 x hx ⟨h0.symm, h1.symm⟩
      · have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 11 30 1 3 29 h0.symm h1.symm (by decide) (by decide) (by decide)
        have ⟨d2, s2, w2, _, _⟩ := hstep19 _ d1 3 29 1 6 27 s1 w1 (by decide) (by decide) (by decide)
        have ⟨d3, s3, w3, _, _⟩ := hstep19 _ d2 6 27 1 12 23 s2 w2 (by decide) (by decide) (by decide)
        have ⟨d4, s4, w4, _, _⟩ := hstep19 _ d3 12 23 1 5 15 s3 w3 (by decide) (by decide) (by decide)
        exact hno_cyc6_0 _ d4 ⟨s4, w4⟩
      · have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 3 29 1 6 27 h0.symm h1.symm (by decide) (by decide) (by decide)
        have ⟨d2, s2, w2, _, _⟩ := hstep19 _ d1 6 27 1 12 23 s1 w1 (by decide) (by decide) (by decide)
        have ⟨d3, s3, w3, _, _⟩ := hstep19 _ d2 12 23 1 5 15 s2 w2 (by decide) (by decide) (by decide)
        exact hno_cyc6_0 _ d3 ⟨s3, w3⟩
      · have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 6 27 1 12 23 h0.symm h1.symm (by decide) (by decide) (by decide)
        have ⟨d2, s2, w2, _, _⟩ := hstep19 _ d1 12 23 1 5 15 s1 w1 (by decide) (by decide) (by decide)
        exact hno_cyc6_0 _ d2 ⟨s2, w2⟩
      · have ⟨d1, s1, w1, _, _⟩ := hstep19 x hx 12 23 1 5 15 h0.symm h1.symm (by decide) (by decide) (by decide)
        exact hno_cyc6_0 _ d1 ⟨s1, w1⟩
  exact dead_cert_contradiction (q := 19) (L := 5) (a := 15) hw hpmin isPrime_19 (by decide) h19 hpmin_gt19 h4u
    (by omega) (by simpa using h15)
    [(0, 31), (1, 15), (3, 31), (6, 30), (12, 29), (5, 27), (10, 23),
     (5, 15), (11, 30), (3, 29), (6, 27), (12, 23)]
    dead2_19 cert19_stage2_ok
    (fun x hx0 hxu hxcop hgx => hno_any x ⟨hx0, hxu, hxcop, hgx⟩)


private def dead1_11 (t w : Nat) : Nat :=
  match t with
  | 0 => match w with
    | 15 => 4
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 5
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 6
    | 28 => 3
    | 29 => 7
    | 30 => 8
    | _ => 0
  | 1 => match w with
    | 15 => 6
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 3
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 3
    | 28 => 3
    | 29 => 3
    | 30 => 3
    | 31 => 3
    | _ => 0
  | 2 => match w with
    | 15 => 2
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | _ => 0
  | 3 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 4
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 8
    | 28 => 3
    | 29 => 5
    | 30 => 5
    | 31 => 5
    | _ => 0
  | 4 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 5 => match w with
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 6 => match w with
    | 15 => 3
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 7
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 4
    | 28 => 3
    | 29 => 4
    | 30 => 4
    | 31 => 4
    | _ => 0
  | _ => 0

private def dead2_11 (t w : Nat) : Nat :=
  match t with
  | 0 => match w with
    | 15 => 4
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 5
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 6
    | 28 => 3
    | 29 => 7
    | 30 => 8
    | _ => 0
  | 1 => match w with
    | 15 => 6
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 3
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 3
    | 28 => 3
    | 29 => 3
    | 30 => 3
    | 31 => 3
    | _ => 0
  | 2 => match w with
    | 15 => 2
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 2
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 2
    | 28 => 2
    | 29 => 2
    | 30 => 2
    | 31 => 2
    | _ => 0
  | 3 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 4
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 8
    | 28 => 3
    | 29 => 5
    | 30 => 5
    | 31 => 5
    | _ => 0
  | 4 => match w with
    | 15 => 1
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 5 => match w with
    | 15 => 9
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 1
    | 24 => 1
    | 25 => 1
    | 26 => 1
    | 27 => 1
    | 28 => 1
    | 29 => 1
    | 30 => 1
    | 31 => 1
    | _ => 0
  | 6 => match w with
    | 15 => 3
    | 16 => 1
    | 17 => 1
    | 18 => 1
    | 19 => 1
    | 20 => 1
    | 21 => 1
    | 22 => 1
    | 23 => 7
    | 24 => 2
    | 25 => 2
    | 26 => 2
    | 27 => 4
    | 28 => 3
    | 29 => 4
    | 30 => 4
    | 31 => 4
    | _ => 0
  | _ => 0

private theorem cert11_stage1_ok : checkStage1Cert 11 5 15 dead1_11 = true := by decide
private theorem cert11_stage2_ok : checkDeadCert 11 5 15 [(0, 31)] dead2_11 = true := by decide

private theorem isPrime_3 : IsPrime 3 := ⟨by omega, fun d hd => by
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  have : (List.range 4).all (fun x => !(3 % x == 0) || (x == 1 || x == 3)) = true := by decide
  have h := List.all_eq_true.mp this d (List.mem_range.mpr (by omega))
  have hmod : 3 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [hmod] at h; exact h⟩

private theorem isPrime_5 : IsPrime 5 := ⟨by omega, fun d hd => by
  have hle : d ≤ 5 := Nat.le_of_dvd (by omega) hd
  have : (List.range 6).all (fun x => !(5 % x == 0) || (x == 1 || x == 5)) = true := by decide
  have h := List.all_eq_true.mp this d (List.mem_range.mpr (by omega))
  have hmod : 5 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [hmod] at h; exact h⟩

private theorem isPrime_7 : IsPrime 7 := ⟨by omega, fun d hd => by
  have hle : d ≤ 7 := Nat.le_of_dvd (by omega) hd
  have : (List.range 8).all (fun x => !(7 % x == 0) || (x == 1 || x == 7)) = true := by decide
  have h := List.all_eq_true.mp this d (List.mem_range.mpr (by omega))
  have hmod : 7 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [hmod] at h; exact h⟩

private theorem isPrime_11 : IsPrime 11 := ⟨by omega, fun d hd => by
  have hle : d ≤ 11 := Nat.le_of_dvd (by omega) hd
  have : (List.range 12).all (fun x => !(11 % x == 0) || (x == 1 || x == 11)) = true := by decide
  have h := List.all_eq_true.mp this d (List.mem_range.mpr (by omega))
  have hmod : 11 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [hmod] at h; exact h⟩

private theorem bezout_int : ∀ b a : Nat,
    ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases hb0 : b = 0
    · subst hb0; exact ⟨1, 0, by simp⟩
    · have hmod_lt : a % b < b := Nat.mod_lt a (by omega)
      have ⟨x, y, hxy⟩ := ih (a % b) hmod_lt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd]
      refine ⟨y, x - ((a / b : Nat) : Int) * y, ?_⟩
      have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        have := Nat.div_add_mod a b; omega
      have h1 : (a : Int) * y + (b : Int) * (x - ((a / b : Nat) : Int) * y) =
          (b : Int) * x + ((a % b : Nat) : Int) * y := by
        rw [hdiv, Int.add_mul, Int.mul_sub, Int.mul_assoc]; omega
      rw [h1, hxy]

private theorem exists_mod_inv {a u : Nat} (hu : 2 ≤ u) (ha : Nat.Coprime a u) :
    ∃ aInv, Nat.Coprime aInv u ∧ (a * aInv) % u = 1 := by
  have ⟨c, d, hbez⟩ := bezout_int u a
  have hg : Nat.gcd a u = 1 := ha
  rw [hg] at hbez
  let ui : Int := (u : Int)
  have hui_pos : (0 : Int) < ui := by omega
  let r : Int := (c % ui + ui) % ui
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg (c % ui + ui) (by omega)
  have hr_lt : r < ui := Int.emod_lt_of_pos (c % ui + ui) hui_pos
  let aInv : Nat := r.toNat
  have haInv_eq : (aInv : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hmod_int : ((a : Int) * (aInv : Int)) % ui = 1 := by
    have hrc : r % ui = c % ui := by
      dsimp only [r]; rw [Int.emod_emod, Int.add_emod_right, Int.emod_emod]
    have h1 : ((a : Int) * r) % ui = ((a : Int) * c) % ui := by
      rw [Int.mul_emod, hrc, ← Int.mul_emod]
    rw [haInv_eq, h1]
    have h2 : (a : Int) * c = 1 + (-d) * ui := by
      dsimp only [ui]; rw [Int.neg_mul, Int.mul_comm d (u : Int)]; omega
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
  rw [Nat.mul_one, hw.g_one] at h; exact h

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
    have : a * ((u - 1) / 2) ≤ 8 * ((u - 1) / 2) := Nat.mul_le_mul_right _ ha_le
    omega
  have hga : g a = true := by
    have ⟨aInv, haInv_cop, haInv_mod⟩ := exists_mod_inv (by omega) ha_cop
    have ⟨h, hh_stab, hr_pos, hr_le⟩ := hM aInv haInv_cop
    let r := (h * aInv) % u
    have hr_cop : Nat.Coprime r u := coprime_mod_self (Nat.Coprime.mul_left hh_stab.1 haInv_cop)
    have har_le : a * r ≤ 4 * u := by
      have : a * r ≤ a * ((u - 1) / 2) := Nat.mul_le_mul_left a hr_le; omega
    have hmul := hw.g_mul_window a r ha_cop hr_cop ha_pos hr_pos har_le
    have har_mod : (a * r) % u = h % u := by
      dsimp only [r]; rw [mul_mod_right_eq]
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
    have : a * r ≤ a * ((u - 1) / 2) := Nat.mul_le_mul_left a hr_le; omega
  have hmul := hw.g_mul_window a r ha_cop hr_cop ha_pos hr_pos har_le
  rw [hga, Bool.true_and] at hmul
  have har_mod : (a * r) % u = (h * (a * x)) % u := by
    dsimp only [r]; rw [mul_mod_right_eq]
    have hre : a * (h * x) = h * (a * x) := by ac_rfl
    rw [hre]
  have h1 := hw.g_periodic (a * r) (h * (a * x)) (Nat.Coprime.mul_left ha_cop hr_cop) har_mod
  have h2 := hh_stab.2 (a * x) (Nat.Coprime.mul_left ha_cop hx)
  have h3 := hw.g_periodic r (h * x) hr_cop (Nat.mod_mod (h * x) u)
  have h4 := hh_stab.2 x hx
  rw [← h2, ← h1, hmul, h3, h4]

private theorem exists_min_dirty {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g) :
    ∃ xmin, 0 < xmin ∧ xmin < u ∧ Nat.Coprime xmin u ∧ g xmin = false ∧
      ∀ y, 0 < y → y < xmin → Nat.Coprime y u → g y = true := by
  have hu3 := hw.u_ge_three
  have hfind : ∀ k, (∃ x, 0 < x ∧ x ≤ k ∧ x < u ∧ Nat.Coprime x u ∧ g x = false) →
      ∃ xmin, 0 < xmin ∧ xmin < u ∧ Nat.Coprime xmin u ∧ g xmin = false ∧
        ∀ y, 0 < y → y < xmin → Nat.Coprime y u → g y = true := by
    intro k
    induction k with
    | zero => rintro ⟨x, hx0, hxk, _⟩; omega
    | succ k ih =>
      intro hex
      by_cases hprev : ∃ x, 0 < x ∧ x ≤ k ∧ x < u ∧ Nat.Coprime x u ∧ g x = false
      · exact ih hprev
      · rcases hex with ⟨x, hx0, hxk, hxu, hxcop, hgx⟩
        have hx_eq : x = k + 1 := by
          by_cases hle : x ≤ k
          · exact absurd ⟨x, hx0, hle, hxu, hxcop, hgx⟩ hprev
          · omega
        refine ⟨x, hx0, hxu, hxcop, hgx, ?_⟩
        intro y hy0 hyx hycop
        cases hgy : g y
        · exact absurd ⟨y, hy0, by omega, by omega, hycop, hgy⟩ hprev
        · rfl
  rcases hw.g_nontrivial with ⟨xr, hrcop, hrg⟩
  let x0 := xr % u
  have hx0_cop := coprime_mod_self hrcop
  have hx0_g : g x0 = false := by
    rw [hw.g_periodic x0 xr hx0_cop (Nat.mod_mod xr u), hrg]
  exact hfind u ⟨x0, mod_pos_of_coprime (by omega) hrcop, Nat.le_of_lt (Nat.mod_lt _ (by omega)),
    Nat.mod_lt _ (by omega), hx0_cop, hx0_g⟩

private theorem xmin_open_exclusion {u xmin N t : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g)
    (_hxm0 : 0 < xmin) (hxmu : xmin < u) (hxm_cop : Nat.Coprime xmin u)
    (hxm_dirty : g xmin = false)
    (hxm_min : ∀ y, 0 < y → y < xmin → Nat.Coprime y u → g y = true)
    (hN : InStab u g N) (hlo : t * u < N * xmin) (hhi : (N - 1) * xmin < t * u) : False := by
  have hN1 : 1 ≤ N := by
    by_cases h0 : N = 0
    · rw [h0, Nat.zero_mul] at hlo; omega
    · omega
  have hNsub : (N - 1) * xmin + xmin = N * xmin := by
    rw [Nat.sub_mul, Nat.one_mul]
    have : xmin ≤ N * xmin := Nat.le_mul_of_pos_left xmin hN1
    omega
  let y := N * xmin - t * u
  have hy_pos : 0 < y := by omega
  have hy_lt : y < xmin := by omega
  have hmod : (N * xmin) % u = y := by
    have hre : N * xmin = y + t * u := by omega
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hy_cop : Nat.Coprime y u := by
    rw [← hmod]; exact coprime_mod_self (Nat.Coprime.mul_left hN.1 hxm_cop)
  have hper := hw.g_periodic y (N * xmin) hy_cop (by rw [← hmod, Nat.mod_mod])
  rw [hxm_min y hy_pos hy_lt hy_cop, hN.2 xmin hxm_cop, hxm_dirty] at hper
  cases hper

private theorem endpoint_ne_u {u xmin a b : Nat} (hu3 : 3 ≤ u)
    (hxm_cop : Nat.Coprime xmin u) (ha_cop : Nat.Coprime a u) : a * xmin ≠ b * u := by
  intro heq
  have hu_dvd : u ∣ a := hxm_cop.symm.dvd_of_dvd_mul_right ⟨b, by rw [heq, Nat.mul_comm]⟩
  have hgcd : Nat.gcd a u = u := by rw [Nat.gcd_comm]; exact Nat.gcd_eq_left hu_dvd
  unfold Nat.Coprime at ha_cop; omega

private theorem small_prime_not_dvd_bound {u pmin q t : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsMinDirtyBound u g pmin)
    (hq_prime : IsPrime q) (hq_ndvd : ¬ (q ∣ u)) (hq_le : q ≤ 8) (ht : q = 2 * t + 1) :
    q * pmin < t * u := by
  have hu3 := hw.u_ge_three
  have hcop2 := coprime_two_of_odd hw.u_odd
  have hcopq := coprime_prime_of_not_dvd hq_prime hq_ndvd
  have h2H := two_in_stab hw
  have hqH := small_coprime_in_stab hw hcopq (by have := hq_prime.1; omega) hq_le
  rcases exists_min_dirty hw with ⟨xm, hxm0, hxmu, hxm_cop, hxm_dirty, hxm_min⟩
  have hpmin_le : pmin ≤ xm := by
    by_cases hlt : xm < pmin
    · have := hpmin xm hxm0 hlt hxm_cop; rw [this] at hxm_dirty; cases hxm_dirty
    · omega
  have hlt_half : 2 * xm < u := by
    by_cases h : u < 2 * xm
    · exfalso; exact xmin_open_exclusion (t := 1) hw hxm0 hxmu hxm_cop hxm_dirty hxm_min h2H (by omega) (by omega)
    · have := endpoint_ne_u hu3 hxm_cop hcop2 (b := 1); omega
  have hne := endpoint_ne_u hu3 hxm_cop hcopq (b := t)
  have hqxm : q * xm < t * u := by
    by_cases h : t * u < q * xm
    · exfalso
      have hhi : (q - 1) * xm < t * u := by
        have hq1 : q - 1 = 2 * t := by omega
        rw [hq1, show 2 * t * xm = (2 * xm) * t by ac_rfl, show t * u = u * t by ac_rfl]
        exact Nat.mul_lt_mul_of_pos_right hlt_half (by have := hq_prime.1; omega)
      exact xmin_open_exclusion (t := t) hw hxm0 hxmu hxm_cop hxm_dirty hxm_min hqH h hhi
    · omega
  have : q * pmin ≤ q * xm := Nat.mul_le_mul_left q hpmin_le
  omega

private theorem mod11_automaton_32_15 {u pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hu23 : 23 < u) (h11 : ¬ (11 ∣ u))
    (hpmin : IsMinDirtyBound u g pmin) :
    32 * pmin ≤ 15 * u := by
  apply Classical.byContradiction
  intro hgt
  have h15 : 15 * u < 32 * pmin := by omega
  have hpmin_gt11 : 11 < pmin := by omega
  have h4u : 4 * u < 11 * pmin := by omega
  have hno31 := not_top_window_cycle (q := 11) (L := 5) (a := 15) hw hpmin isPrime_11 (by decide) h11 hpmin_gt11 h4u
    (by omega) (by simpa using h15) dead1_11 cert11_stage1_ok (by decide)
  exact dead_cert_contradiction (q := 11) (L := 5) (a := 15) hw hpmin isPrime_11 (by decide) h11 hpmin_gt11 h4u
    (by omega) (by simpa using h15) [(0, 31)] dead2_11 cert11_stage2_ok
    (fun x hx0 hxu hxcop hgx => by
      simp only [isExcluded, List.any_cons, List.any_nil, Bool.or_false]
      cases h : ((0 == (x * invModOf 11 u + 10) % 11) && (31 == (2 ^ 5 * x) / u))
      · rfl
      · exfalso
        have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
        exact hno31 x hx0 hxu hxcop hgx (beq_iff_eq.mp h1).symm (beq_iff_eq.mp h2).symm)

/-- **Theorem F9d (I1-A: Unconditional `P(19) = 4,849,845 | u` Bottleneck — Zero External Prerequisite)**:
    For any odd `u > 63` with `4,849,845 ∤ u`, every valid witness satisfies `128 * pmin ≤ 63 * u`. -/
theorem F9_NotDvd_P19_Bound {u pmin : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hu63 : 63 < u) (hnd : ¬ (4849845 ∣ u))
    (hpmin : IsMinDirtyBound u g pmin) :
    128 * pmin ≤ 63 * u := by
  apply Classical.byContradiction
  intro hgt
  have hbig : 63 * u < 128 * pmin := Nat.lt_of_not_ge hgt
  have hle_of_32_15 : 32 * pmin ≤ 15 * u → False := by
    intro hle
    have h1 : 128 * pmin ≤ 60 * u := by
      have := Nat.mul_le_mul_left 4 hle
      have ha : 4 * (32 * pmin) = 128 * pmin := by ac_rfl
      have hb : 4 * (15 * u) = 60 * u := by ac_rfl
      rw [ha, hb] at this; exact this
    have h2 : 60 * u ≤ 63 * u := Nat.mul_le_mul_right u (by decide)
    exact Nat.not_lt_of_ge (Nat.le_trans h1 h2) hbig
  have h3 : 3 ∣ u := by
    apply Classical.byContradiction; intro h
    have hlt := small_prime_not_dvd_bound (q := 3) (t := 1) hw hpmin isPrime_3 h (by decide) (by decide)
    have h1 : 3 * (128 * pmin) < 3 * (63 * u) := by
      have ha : 128 * (3 * pmin) < 128 * (1 * u) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      have hb : 128 * (1 * u) ≤ 189 * u := by rw [Nat.one_mul]; exact Nat.mul_le_mul_right u (by decide)
      have hc : 3 * (128 * pmin) = 128 * (3 * pmin) := by ac_rfl
      have hd : 3 * (63 * u) = 189 * u := by ac_rfl
      rw [hc, hd]; exact Nat.lt_of_lt_of_le ha hb
    exact Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h1)) hbig
  have h5 : 5 ∣ u := by
    apply Classical.byContradiction; intro h
    have hlt := small_prime_not_dvd_bound (q := 5) (t := 2) hw hpmin isPrime_5 h (by decide) (by decide)
    have h1 : 5 * (128 * pmin) < 5 * (63 * u) := by
      have ha : 128 * (5 * pmin) < 128 * (2 * u) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      have hb : 128 * (2 * u) ≤ 315 * u := by
        have : 128 * (2 * u) = 256 * u := by ac_rfl
        rw [this]; exact Nat.mul_le_mul_right u (by decide)
      have hc : 5 * (128 * pmin) = 128 * (5 * pmin) := by ac_rfl
      have hd : 5 * (63 * u) = 315 * u := by ac_rfl
      rw [hc, hd]; exact Nat.lt_of_lt_of_le ha hb
    exact Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h1)) hbig
  have h7 : 7 ∣ u := by
    apply Classical.byContradiction; intro h
    have hlt := small_prime_not_dvd_bound (q := 7) (t := 3) hw hpmin isPrime_7 h (by decide) (by decide)
    have h1 : 7 * (128 * pmin) < 7 * (63 * u) := by
      have ha : 128 * (7 * pmin) < 128 * (3 * u) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      have hb : 128 * (3 * u) ≤ 441 * u := by
        have : 128 * (3 * u) = 384 * u := by ac_rfl
        rw [this]; exact Nat.mul_le_mul_right u (by decide)
      have hc : 7 * (128 * pmin) = 128 * (7 * pmin) := by ac_rfl
      have hd : 7 * (63 * u) = 441 * u := by ac_rfl
      rw [hc, hd]; exact Nat.lt_of_lt_of_le ha hb
    exact Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h1)) hbig
  have h11 : 11 ∣ u := by
    apply Classical.byContradiction; intro h
    exact hle_of_32_15 (mod11_automaton_32_15 hw (Nat.lt_trans (by decide) hu63) h hpmin)
  have h13 : 13 ∣ u := by
    apply Classical.byContradiction; intro h
    exact Nat.not_lt_of_ge (F9_Mod13_Automaton_Bound hw (Nat.lt_trans (by decide) hu63) h hpmin) hbig
  have h17 : 17 ∣ u := by
    apply Classical.byContradiction; intro h
    exact hle_of_32_15 (F9_Mod17_Automaton_Bound hw (Nat.lt_trans (by decide) hu63) h hpmin)
  have h19 : 19 ∣ u := by
    apply Classical.byContradiction; intro h
    exact hle_of_32_15 (F9_Mod19_Automaton_Bound hw hu63 h hpmin)
  have dvd_mul_bezout : ∀ {a b : Nat}, a ∣ u → b ∣ u → ∀ c d : Nat, a * c - b * d = 1 → (a * b) ∣ u := by
    intro a b ⟨k1, hk1⟩ ⟨k2, hk2⟩ c d hbez
    refine ⟨c * k2 - d * k1, ?_⟩
    have hmul : (a * b) * (c * k2) = (a * c) * u := by rw [hk2]; ac_rfl
    have hmul2 : (a * b) * (d * k1) = (b * d) * u := by rw [hk1]; ac_rfl
    rw [Nat.mul_sub, hmul, hmul2, ← Nat.sub_mul, hbez, Nat.one_mul]
  have h15 : 15 ∣ u := dvd_mul_bezout h3 h5 2 1 (by decide)
  have h105 : 105 ∣ u := dvd_mul_bezout h15 h7 1 2 (by decide)
  have h1155 : 1155 ∣ u := dvd_mul_bezout h105 h11 2 19 (by decide)
  have h15015 : 15015 ∣ u := dvd_mul_bezout h1155 h13 6 533 (by decide)
  have h255255 : 255255 ∣ u := dvd_mul_bezout h15015 h17 13 11482 (by decide)
  exact hnd (dvd_mul_bezout h255255 h19 17 228386 (by decide))

/-! ## Section 6: Theorem F10 — Exact Spectral Obstruction `c*(q) = 1/2` (I1-B Quadratic Reef) -/

/-- One step of the Mod-`q` `T₂`-automaton on state `t` with input bit `b ∈ {0, 1}`:
    `b = 1` gives `2 * t % q`, `b = 0` gives `(2 * t + 1) % q`. -/
def autoStep (q t b : Nat) : Nat :=
  (2 * t + (1 - b)) % q

/-- Iterated `m` consecutive `1`-transitions from state `t` modulo `q`. -/
def autoOnes (q : Nat) : Nat → Nat → Nat
  | 0, t => t % q
  | m + 1, t => autoStep q (autoOnes q m t) 1

private theorem autoOnes_eq (q : Nat) : ∀ m t, autoOnes q m t = (2 ^ m * t) % q := by
  intro m
  induction m with
  | zero => intro t; simp [autoOnes]
  | succ m ih =>
    intro t
    simp only [autoOnes, autoStep, Nat.sub_self, Nat.add_zero]
    rw [ih t, Nat.mul_mod 2 ((2 ^ m * t) % q) q, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.pow_succ, show 2 * (2 ^ m * t) = 2 ^ m * 2 * t by ac_rfl]

/-- **Theorem F10a (I1-B: General `c*(q) = 1/2` Positive-Entropy Reef Obstruction)**:
    If `q ≥ 5`, `1 ≤ d`, `2^d ≡ 1 (mod q)`, `t0 < q`, every state in the `<2>`-coset
    `{(2^k * t0) % q}` lies in the allowed set `T_ok = {0, ..., q - 5}`, and there exists
    `r < d` with `(2^r * (2 * t0 + 1)) % q = t0`, then for EVERY `M ≥ 1` there exist TWO
    distinct valid closed loops `0 1^{m1}` and `0 1^{m2}` (`M ≤ m1 < m2`) starting and
    ending at `t0` whose every intermediate state remains strictly inside `T_ok`. -/
theorem F10_QuadraticReef_Obstruction {q d t0 r : Nat}
    (hd : 1 ≤ d) (hord : 2 ^ d % q = 1)
    (ht0_lt : t0 < q)
    (hcoset_ok : ∀ k, (2 ^ k * t0) % q < q - 4)
    (hret : (2 ^ r * (2 * t0 + 1)) % q = t0) :
    ∀ M : Nat, ∃ m1 m2, M ≤ m1 ∧ m1 < m2 ∧
      autoOnes q m1 (autoStep q t0 0) = t0 ∧
      autoOnes q m2 (autoStep q t0 0) = t0 ∧
      (∀ j, j ≤ m1 → autoOnes q j (autoStep q t0 0) < q - 4) ∧
      (∀ j, j ≤ m2 → autoOnes q j (autoStep q t0 0) < q - 4) := by
  have h2pow_mul_d : ∀ a : Nat, 2 ^ (a * d) % q = 1 := by
    intro a
    induction a with
    | zero =>
      simp only [Nat.zero_mul, Nat.pow_zero]
      have hq2 : 2 ≤ q := by
        have := hcoset_ok 0; omega
      exact Nat.mod_eq_of_lt (by omega)
    | succ a ih =>
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_mod, ih, hord]
      have hq2 : 2 ≤ q := by have := hcoset_ok 0; omega
      exact Nat.mod_eq_of_lt (by omega)
  have hloop_ok : ∀ a : Nat,
      let m := r + a * d
      autoOnes q m (autoStep q t0 0) = t0 ∧
      ∀ j, j ≤ m → autoOnes q j (autoStep q t0 0) < q - 4 := by
    intro a m
    have hstep0 : autoStep q t0 0 = (2 * t0 + 1) % q := by simp [autoStep]
    have hval : ∀ j, autoOnes q j (autoStep q t0 0) = (2 ^ j * (2 * t0 + 1)) % q := by
      intro j
      rw [autoOnes_eq, hstep0, Nat.mul_mod (2 ^ j) ((2 * t0 + 1) % q) q, Nat.mod_mod, ← Nat.mul_mod]
    have hret_m : autoOnes q m (autoStep q t0 0) = t0 := by
      rw [hval m]
      dsimp only [m]
      rw [Nat.pow_add, show 2 ^ r * 2 ^ (a * d) * (2 * t0 + 1) = 2 ^ (a * d) * (2 ^ r * (2 * t0 + 1)) by ac_rfl,
        Nat.mul_mod (2 ^ (a * d)) (2 ^ r * (2 * t0 + 1)) q, h2pow_mul_d a, hret, Nat.one_mul, Nat.mod_eq_of_lt ht0_lt]
    refine ⟨hret_m, ?_⟩
    intro j hj
    -- Write `j` using `2^j * (2*t0 + 1) ≡ 2^(j + (m - j) * ...)`; simpler: multiply by `2^(m - j)`
    -- Actually `2^j * (2*t0 + 1) ≡ 2^((a+1)*d - r + j) * t0 (mod q)` since `2^r * (2*t0+1) ≡ t0`!
    -- Even cleaner: find `k` such that `(j + (a + 1) * d - r)` works:
    -- `2^j * (2*t0 + 1) ≡ 2^(j + (r_inv)) * (2^r * (2*t0 + 1))` where `r_inv = (r + 1) * d - r`!
    let k := j + (r + 1) * d - r
    have hkd : r + k = j + (r + 1) * d := by
      have : r ≤ (r + 1) * d := by
        have : (r + 1) * 1 ≤ (r + 1) * d := Nat.mul_le_mul_left (r + 1) hd
        omega
      omega
    have heq_coset : autoOnes q j (autoStep q t0 0) = (2 ^ k * t0) % q := by
      rw [hval j]
      have h1 : (2 ^ k * t0) % q = (2 ^ k * (2 ^ r * (2 * t0 + 1))) % q := by
        conv => lhs; rw [Nat.mul_mod (2 ^ k) t0 q, ← hret, Nat.mod_mod, ← Nat.mul_mod]
      rw [h1, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm k r, hkd, Nat.pow_add,
        Nat.mul_comm (2 ^ j) (2 ^ ((r + 1) * d)), Nat.mul_assoc,
        Nat.mul_mod (2 ^ ((r + 1) * d)) (2 ^ j * (2 * t0 + 1)) q,
        h2pow_mul_d (r + 1), Nat.one_mul, Nat.mod_mod]
    rw [heq_coset]
    exact hcoset_ok k
  intro M
  let a1 := M + 1
  let a2 := M + 2
  have hm1_ge : M ≤ r + a1 * d := by
    have : a1 * 1 ≤ a1 * d := Nat.mul_le_mul_left a1 hd
    omega
  have hm1_lt : r + a1 * d < r + a2 * d := by
    have hstep : a2 * d = a1 * d + d := by
      change (M + 2) * d = (M + 1) * d + d
      rw [show M + 2 = (M + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have ⟨h1_end, h1_ok⟩ := hloop_ok a1
  have ⟨h2_end, h2_ok⟩ := hloop_ok a2
  exact ⟨r + a1 * d, r + a2 * d, hm1_ge, hm1_lt, h1_end, h2_end, h1_ok, h2_ok⟩

private def checkCosetOk (q d : Nat) : Bool :=
  (List.range d).all (fun k => (2 ^ k) % q < q - 4)

private theorem coset_ok_of_check {q d : Nat} (hd : 1 ≤ d) (hord : 2 ^ d % q = 1)
    (hchk : checkCosetOk q d = true) :
    ∀ k, (2 ^ k * 1) % q < q - 4 := by
  have h2pow_mul : ∀ a : Nat, 2 ^ (a * d) % q = 1 := by
    intro a
    induction a with
    | zero =>
      have h0 := List.all_eq_true.mp hchk 0 (List.mem_range.mpr (by omega))
      have hlt : 1 % q < q - 4 := by simpa using of_decide_eq_true h0
      simp [Nat.mod_eq_of_lt (by omega : 1 < q)]
    | succ a ih =>
      have h0 := List.all_eq_true.mp hchk 0 (List.mem_range.mpr (by omega))
      have hlt : 1 % q < q - 4 := by simpa using of_decide_eq_true h0
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_mod, ih, hord, Nat.one_mul,
        Nat.mod_eq_of_lt (by omega : 1 < q)]
  intro k
  rw [Nat.mul_one]
  have hdiv : k = (k / d) * d + k % d := by
    have := Nat.div_add_mod k d; rw [Nat.mul_comm] at this; exact this.symm
  have hmod_lt : k % d < d := Nat.mod_lt k (by omega)
  have hred : 2 ^ k % q = 2 ^ (k % d) % q := by
    conv => lhs; rw [hdiv, Nat.pow_add, Nat.mul_mod, h2pow_mul (k / d), Nat.one_mul, Nat.mod_mod]
  rw [hred]
  exact of_decide_eq_true (List.all_eq_true.mp hchk (k % d) (List.mem_range.mpr hmod_lt))

/-- **Theorem F10b (I1-B Concrete Reef Verification for `q ∈ {23, 47, 71}`)**:
    All three primes `q = 23, 47, 71` unconditionally satisfy the `c*(q) = 1/2`
    positive-entropy reef obstruction with `t0 = 1`, `2*t0 + 1 = 3`. -/
theorem F10_Mod23_47_71_Reef_Verified :
    (∀ M : Nat, ∃ m1 m2, M ≤ m1 ∧ m1 < m2 ∧
      autoOnes 23 m1 (autoStep 23 1 0) = 1 ∧ autoOnes 23 m2 (autoStep 23 1 0) = 1 ∧
      (∀ j, j ≤ m1 → autoOnes 23 j (autoStep 23 1 0) < 19) ∧
      (∀ j, j ≤ m2 → autoOnes 23 j (autoStep 23 1 0) < 19)) ∧
    (∀ M : Nat, ∃ m1 m2, M ≤ m1 ∧ m1 < m2 ∧
      autoOnes 47 m1 (autoStep 47 1 0) = 1 ∧ autoOnes 47 m2 (autoStep 47 1 0) = 1 ∧
      (∀ j, j ≤ m1 → autoOnes 47 j (autoStep 47 1 0) < 43) ∧
      (∀ j, j ≤ m2 → autoOnes 47 j (autoStep 47 1 0) < 43)) ∧
    (∀ M : Nat, ∃ m1 m2, M ≤ m1 ∧ m1 < m2 ∧
      autoOnes 71 m1 (autoStep 71 1 0) = 1 ∧ autoOnes 71 m2 (autoStep 71 1 0) = 1 ∧
      (∀ j, j ≤ m1 → autoOnes 71 j (autoStep 71 1 0) < 67) ∧
      (∀ j, j ≤ m2 → autoOnes 71 j (autoStep 71 1 0) < 67)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact F10_QuadraticReef_Obstruction (q := 23) (d := 11) (t0 := 1) (r := 3)
      (by decide) (by decide) (by decide)
      (coset_ok_of_check (q := 23) (d := 11) (by decide) (by decide) (by decide))
      (by decide)
  · exact F10_QuadraticReef_Obstruction (q := 47) (d := 23) (t0 := 1) (r := 4)
      (by decide) (by decide) (by decide)
      (coset_ok_of_check (q := 47) (d := 23) (by decide) (by decide) (by decide))
      (by decide)
  · exact F10_QuadraticReef_Obstruction (q := 71) (d := 35) (t0 := 1) (r := 19)
      (by decide) (by decide) (by decide)
      (coset_ok_of_check (q := 71) (d := 35) (by decide) (by decide) (by decide))
      (by decide)

/-! ## Section 7: Axiom Audits -/

#print axioms F5_F3_ResidueInjection
#print axioms F6_F3_OddPrimeInRange
#print axioms F7_F3_TwoToOneTwinGap
#print axioms F8_SmoothModulusExclusion
#print axioms F9_Mod17_Automaton_Bound
#print axioms F9_Mod13_Automaton_Bound
#print axioms F9_Mod19_Automaton_Bound
#print axioms F9_NotDvd_P19_Bound
#print axioms F10_QuadraticReef_Obstruction
#print axioms F10_Mod23_47_71_Reef_Verified

end MO516491.GapBAutomatonExtension
