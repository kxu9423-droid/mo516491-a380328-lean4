/-
TaskP2CRTStabilizerUpgrade.lean
Pure Lean 4.36.0 (zero imports, zero sorry/admit/axiom/native_decide).

Block 1: CRT Mod-105 Stabilizer Upgrade Theorems for u = 105 * p (p > 420 prime)
  - Core upgrade lemma: s ∈ C ∧ s * M(H) < 4u → s ∈ H
  - Unconditional 2 ∈ C → 2 ∈ H
  - CRT kernel subgroup cyclic gap lemma: M(H) ≤ G_max * p - 1
  - Paired CRT coset gap lemma (d = 2 breakthrough): M(H) ≤ G_pair * p - 1
  - d = gcd(12, ord_p(2)) = 1 → 11, 13 ∈ H (unconditional from [1, 130] ⊆ C)
  - d = gcd(12, ord_p(2)) = 2 → 11, 13 ∈ H (unconditional bonus breakthrough!)
  - d = 1 ∧ p ≡ 3 (mod 4) → 17, 19 ∈ H (covers all Mersenne primes p = 2^q - 1 > 420)
  - Full kernel (Z/105Z)* → ∀ s ∈ [1, 83], gcd(s, 105p) = 1 → s ∈ H

Block 2: Explicit Pigeonhole Exclusion for ω(u) ≤ 5, 3 ∤ u
  - Self-contained 5-line modular inverse involution pigeonhole theorem:
    P^2 < 3u → 2 * phiU u (P - 1) ≤ P - 1
  - Exact 5-prime recursive one-sided inclusion-exclusion bound (-15 error)
  - Unconditional exclusion of minimal dirty prime P ∈ [362, √(3u)) for all odd u
    with ω(u) ≤ 5 and 3 ∤ u.
-/

namespace TaskP2CRTStabilizerUpgrade

/-! =========================================================================
    SECTION 1: CORE DEFINITIONS & ELEMENTARY ARITHMETIC
    ========================================================================= -/

structure ValidColoring (u : Nat) (g : Nat → Bool) : Prop where
  u_ge_3 : 3 ≤ u
  u_odd : u % 2 = 1
  one_clean : g 1 = true
  period_u : ∀ x, 1 ≤ x → x < 3 * u → g (x + u) = g x
  mul_clean : ∀ a b, 1 ≤ a → 1 ≤ b → Nat.gcd a u = 1 → Nat.gcd b u = 1 →
    a * b < 4 * u → g (a * b) = (g a && g b)

def InCleanClosure (u : Nat) (g : Nat → Bool) (a : Nat) : Prop :=
  Nat.gcd a u = 1 ∧ g (a % u) = true

def IsStabilizer (u : Nat) (g : Nat → Bool) (h : Nat) : Prop :=
  Nat.gcd h u = 1 ∧
    ∀ a, Nat.gcd a u = 1 → (InCleanClosure u g a ↔ InCleanClosure u g ((h * a) % u))

def HasCoveringRadius (u : Nat) (g : Nat → Bool) (M : Nat) : Prop :=
  ∀ a, Nat.gcd a u = 1 → ∃ h, IsStabilizer u g h ∧ 1 ≤ (a * h) % u ∧ (a * h) % u ≤ M

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-! --- Basic gcd and divisibility lemmas --- -/

theorem gcd_mod_left (a u : Nat) : Nat.gcd (a % u) u = Nat.gcd a u := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem coprime_mul {a b u : Nat} (ha : Nat.gcd a u = 1) (hb : Nat.gcd b u = 1) :
    Nat.gcd (a * b) u = 1 :=
  Nat.Coprime.mul_left ha hb

theorem coprime_pow {a u : Nat} (ha : Nat.gcd a u = 1) : ∀ n, Nat.gcd (a ^ n) u = 1
  | 0 => Nat.gcd_one_left u
  | n + 1 => by
    rw [Nat.pow_succ]
    exact coprime_mul (coprime_pow ha n) ha

theorem coprime_of_mul_left {a b u : Nat} (h : Nat.gcd (a * b) u = 1) : Nat.gcd a u = 1 :=
  Nat.Coprime.coprime_mul_right h

theorem coprime_of_mul_right {a b u : Nat} (h : Nat.gcd (a * b) u = 1) : Nat.gcd b u = 1 :=
  Nat.Coprime.coprime_mul_left h

theorem coprime_add_self_right {a u : Nat} (ha : Nat.gcd a u = 1) : Nat.gcd (a + u) u = 1 := by
  rw [← gcd_mod_left, Nat.add_mod_right, gcd_mod_left]
  exact ha

theorem mod_pos_of_coprime {a u : Nat} (hu : 2 ≤ u) (ha : Nat.gcd a u = 1) : 1 ≤ a % u := by
  cases h : a % u with
  | zero =>
    have h0 : Nat.gcd 0 u = 1 := by
      have := gcd_mod_left a u
      rw [h, ha] at this
      exact this
    rw [Nat.gcd_zero_left] at h0
    omega
  | succ k => omega

theorem coprime_of_mod_eq {a b u : Nat} (h : a % u = b % u) (ha : Nat.gcd a u = 1) :
    Nat.gcd b u = 1 := by
  rw [← gcd_mod_left, ← h, gcd_mod_left]
  exact ha

theorem mul_mod_congr {a b c d m : Nat} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a * b) % m = (c * d) % m := by
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

theorem pow_mod_congr {a b m : Nat} (h : a % m = b % m) : ∀ n, (a ^ n) % m = (b ^ n) % m
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact mul_mod_congr (pow_mod_congr h n) h

theorem pow_mod_mul_eq {a m : Nat} (k n : Nat) : (a ^ (k * n)) % m = ((a ^ k % m) ^ n) % m := by
  rw [Nat.pow_mul]
  exact pow_mod_congr (Nat.mod_mod _ _).symm n

theorem pow_mod_of_pow_eq_one {a m k : Nat} (_hk : 1 ≤ k) (h1 : a ^ k % m = 1) (e : Nat) :
    a ^ e % m = a ^ (e % k) % m := by
  have hdiv : e = k * (e / k) + e % k := (Nat.div_add_mod e k).symm
  conv => lhs; rw [hdiv, Nat.pow_add, Nat.mul_mod, pow_mod_mul_eq]
  rw [h1, Nat.one_pow]
  cases hm : m with
  | zero =>
    rw [hm] at h1
    simp [Nat.one_mul]
  | succ m' =>
    cases m' with
    | zero => simp [Nat.mod_one]
    | succ m'' =>
      have : 1 % (m'' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.one_mul, Nat.mod_mod]

/-! --- Periodicity of g on [1, 4u) --- -/

theorem g_eq_g_mod_of_lt_4u {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    {x : Nat} (hx_pos : 1 ≤ x % u) (hx_lt : x < 4 * u) : g x = g (x % u) := by
  have hu : 3 ≤ u := hg.u_ge_3
  have hdiv : x = (x / u) * u + x % u := by
    have := Nat.div_add_mod x u
    rw [Nat.mul_comm] at this
    exact this.symm
  have hmod_lt : x % u < u := Nat.mod_lt x (by omega)
  have hq : x / u < 4 := by
    apply Nat.div_lt_of_lt_mul
    omega
  generalize hq_eq : x / u = q at hdiv hq
  generalize hr_eq : x % u = r at hdiv hx_pos hmod_lt ⊢
  match q, hq with
  | 0, _ =>
    have : x = r := by omega
    rw [this]
  | 1, _ =>
    have : x = r + u := by omega
    rw [this]
    exact hg.period_u r hx_pos (by omega)
  | 2, _ =>
    have h1 : x = (r + u) + u := by omega
    rw [h1]
    rw [hg.period_u (r + u) (by omega) (by omega)]
    exact hg.period_u r hx_pos (by omega)
  | 3, _ =>
    have h1 : x = ((r + u) + u) + u := by omega
    rw [h1]
    rw [hg.period_u ((r + u) + u) (by omega) (by omega)]
    rw [hg.period_u (r + u) (by omega) (by omega)]
    exact hg.period_u r hx_pos (by omega)

/-! --- Subgroup properties of IsStabilizer --- -/

theorem inCleanClosure_mod_iff {u : Nat} {g : Nat → Bool} (a : Nat) :
    InCleanClosure u g (a % u) ↔ InCleanClosure u g a := by
  unfold InCleanClosure
  rw [gcd_mod_left, Nat.mod_mod]

theorem isStabilizer_of_mod_eq {u : Nat} {g : Nat → Bool} {h1 h2 : Nat}
    (hmod : h1 % u = h2 % u) (hh1 : IsStabilizer u g h1) : IsStabilizer u g h2 := by
  refine ⟨coprime_of_mod_eq hmod hh1.1, fun a ha => ?_⟩
  have hm : (h2 * a) % u = (h1 * a) % u := by
    rw [Nat.mul_mod, ← hmod, ← Nat.mul_mod]
  rw [hm]
  exact hh1.2 a ha

theorem isStabilizer_one {u : Nat} {g : Nat → Bool} : IsStabilizer u g 1 := by
  refine ⟨Nat.gcd_one_left u, fun a _ => ?_⟩
  rw [Nat.one_mul]
  exact (inCleanClosure_mod_iff a).symm

theorem isStabilizer_mul {u : Nat} {g : Nat → Bool} {h1 h2 : Nat}
    (hh1 : IsStabilizer u g h1) (hh2 : IsStabilizer u g h2) : IsStabilizer u g (h1 * h2) := by
  refine ⟨coprime_mul hh1.1 hh2.1, fun a ha => ?_⟩
  have hstep1 := hh2.2 a ha
  have ha2 : Nat.gcd ((h2 * a) % u) u = 1 := by
    rw [gcd_mod_left]
    exact coprime_mul hh2.1 ha
  have hstep2 := hh1.2 ((h2 * a) % u) ha2
  have hmul : (h1 * ((h2 * a) % u)) % u = ((h1 * h2) * a) % u := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
  rw [hmul] at hstep2
  exact Iff.trans hstep1 hstep2

theorem isStabilizer_pow {u : Nat} {g : Nat → Bool} {h : Nat}
    (hh : IsStabilizer u g h) : ∀ n, IsStabilizer u g (h ^ n)
  | 0 => isStabilizer_one
  | n + 1 => by
    rw [Nat.pow_succ]
    exact isStabilizer_mul (isStabilizer_pow hh n) hh

/-! --- Core Upgrade Lemma: s ∈ C ∧ s * M(H) < 4u → s ∈ H --- -/

theorem isStabilizer_of_clean_mul_cover {u M s : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g)
    (hcov : HasCoveringRadius u g M)
    (hs_clean : InCleanClosure u g s)
    (hs_pos : 1 ≤ s)
    (hbound : s * M < 4 * u) :
    IsStabilizer u g s := by
  have hu : 3 ≤ u := hg.u_ge_3
  have hs_cop : Nat.gcd s u = 1 := hs_clean.1
  have hs_gmod : g (s % u) = true := hs_clean.2
  refine ⟨hs_cop, fun a ha => ?_⟩
  obtain ⟨h, hh, ha'_pos, ha'_le⟩ := hcov a ha
  let a' := (a * h) % u
  have ha'_cop : Nat.gcd a' u = 1 := by
    show Nat.gcd ((a * h) % u) u = 1
    rw [gcd_mod_left]
    exact coprime_mul ha hh.1
  have ha'_lt_u : a' < u := Nat.mod_lt (a * h) (by omega)
  have hsa'_lt : s * a' < 4 * u := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left s ha'_le) hbound
  have hs_lt : s < 4 * u := by
    have : s * 1 ≤ s * a' := Nat.mul_le_mul_left s ha'_pos
    omega
  have hs_g : g s = true := by
    rw [g_eq_g_mod_of_lt_4u hg (mod_pos_of_coprime (by omega) hs_cop) hs_lt]
    exact hs_gmod
  have hsa'_cop : Nat.gcd (s * a') u = 1 := coprime_mul hs_cop ha'_cop
  have hmul_eq : g (s * a') = g a' := by
    rw [hg.mul_clean s a' hs_pos ha'_pos hs_cop ha'_cop hsa'_lt, hs_g, Bool.true_and]
  have hg_sa' : g ((s * a') % u) = g (a' % u) := by
    rw [← g_eq_g_mod_of_lt_4u hg (mod_pos_of_coprime (by omega) hsa'_cop) hsa'_lt]
    rw [hmul_eq, Nat.mod_eq_of_lt ha'_lt_u]
  have h_a'_iff_sa' : InCleanClosure u g a' ↔ InCleanClosure u g ((s * a') % u) := by
    have hcop_mod : Nat.gcd ((s * a') % u) u = 1 := by rw [gcd_mod_left]; exact hsa'_cop
    unfold InCleanClosure
    rw [hcop_mod, ha'_cop, Nat.mod_mod (s * a') u, hg_sa']
  have h_a_iff_a' : InCleanClosure u g a ↔ InCleanClosure u g a' := by
    have hcomm : (h * a) % u = a' := by
      show (h * a) % u = (a * h) % u
      rw [Nat.mul_comm]
    rw [← hcomm]
    exact hh.2 a ha
  have hsa_cop : Nat.gcd ((s * a) % u) u = 1 := by
    rw [gcd_mod_left]
    exact coprime_mul hs_cop ha
  have h_sa_iff_hsa : InCleanClosure u g ((s * a) % u) ↔ InCleanClosure u g ((s * a') % u) := by
    have heq : (h * ((s * a) % u)) % u = (s * a') % u := by
      show (h * ((s * a) % u)) % u = (s * ((a * h) % u)) % u
      rw [Nat.mul_mod h ((s * a) % u), Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_mod s ((a * h) % u), Nat.mod_mod, ← Nat.mul_mod]
      have : h * (s * a) = s * (a * h) := by ac_rfl
      rw [this]
    rw [← heq]
    exact hh.2 ((s * a) % u) hsa_cop
  exact Iff.trans (Iff.trans h_a_iff_a' h_a'_iff_sa') h_sa_iff_hsa.symm

theorem hasCoveringRadius_trivial {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g) :
    HasCoveringRadius u g (u - 1) := by
  intro a ha
  refine ⟨1, isStabilizer_one, ?_, ?_⟩
  · rw [Nat.mul_one]
    exact mod_pos_of_coprime (by have := hg.u_ge_3; omega) ha
  · rw [Nat.mul_one]
    have := Nat.mod_lt a (by have := hg.u_ge_3; omega : 0 < u)
    omega

theorem two_isStabilizer_of_clean {u : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (h2 : InCleanClosure u g 2) : IsStabilizer u g 2 := by
  apply isStabilizer_of_clean_mul_cover hg (hasCoveringRadius_trivial hg) h2 (by omega)
  have := hg.u_ge_3
  omega

/-! =========================================================================
    SECTION 2: CRT MOD-105 KERNEL GAP LEMMA & PAIRED GAP LEMMA
    ========================================================================= -/

def InKernel105 (p : Nat) (g : Nat → Bool) (r : Nat) : Prop :=
  ∃ h, IsStabilizer (105 * p) g h ∧ h % 105 = r % 105 ∧ h % p = 1

def CosetGapBound (K : Nat → Prop) (G : Nat) : Prop :=
  ∀ a, Nat.gcd a 105 = 1 → ∀ s, s < 105 →
    ∃ k, k < G ∧ ∃ r, K r ∧ (a * r) % 105 = (s + k) % 105

def PairedCosetGapBound (K : Nat → Prop) (G : Nat) : Prop :=
  ∀ a, Nat.gcd a 105 = 1 →
    (∀ s, s < 105 → ∃ k, k < G ∧ ∃ r, K r ∧ (a * r) % 105 = (s + k) % 105) ∨
    (∀ s, s < 105 → ∃ k, k < G ∧ ∃ r, K r ∧ (2 * a * r) % 105 = (s + k) % 105)

theorem crt_unique {m n x y : Nat} (hcop : Nat.gcd m n = 1)
    (hx : x < m * n) (hy : y < m * n)
    (hm : x % m = y % m) (hn : x % n = y % n) : x = y := by
  have hle : ∀ a b, a ≤ b → b < m * n → a % m = b % m → a % n = b % n → a = b := by
    intro a b hab hb ham han
    have hdm : m ∣ (b - a) := by
      have : (b - a) % m = 0 := by
        have h1 := Nat.div_add_mod a m
        have h2 := Nat.div_add_mod b m
        have hq : a / m ≤ b / m := Nat.div_le_div_right hab
        have hdiff : b - a = m * (b / m - a / m) := by
          rw [Nat.mul_sub_left_distrib]
          omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hdn : n ∣ (b - a) := by
      have : (b - a) % n = 0 := by
        have h1 := Nat.div_add_mod a n
        have h2 := Nat.div_add_mod b n
        have hq : a / n ≤ b / n := Nat.div_le_div_right hab
        have hdiff : b - a = n * (b / n - a / n) := by
          rw [Nat.mul_sub_left_distrib]
          omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have hdmn : m * n ∣ (b - a) := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdm hdn
    obtain ⟨t, ht⟩ := hdmn
    cases t with
    | zero => omega
    | succ t' =>
      have : m * n ≤ b - a := by
        rw [ht]
        exact Nat.le_mul_of_pos_right (m * n) (Nat.succ_pos t')
      omega
  by_cases h : x ≤ y
  · exact hle x y h hy hm hn
  · exact (hle y x (by omega) hx hm.symm hn.symm).symm

def findInv105 (a : Nat) : Nat :=
  (List.range 105).find? (fun x => (a * x) % 105 == 1) |>.getD 0

def checkAllInv105 : Bool :=
  (List.range 105).all fun a =>
    if Nat.gcd a 105 != 1 then true
    else (a * findInv105 a) % 105 == 1

theorem checkAllInv105_true : checkAllInv105 = true := by decide

theorem exists_inv_mod_105 {p : Nat} (hp : Nat.gcd p 105 = 1) :
    ∃ pinv, (p * pinv) % 105 = 1 ∧ Nat.gcd pinv 105 = 1 := by
  have hmod_lt : p % 105 < 105 := Nat.mod_lt p (by omega)
  have hmod_cop : Nat.gcd (p % 105) 105 = 1 := by
    rw [gcd_mod_left]; exact hp
  have hall := checkAllInv105_true
  unfold checkAllInv105 at hall
  rw [List.all_eq_true] at hall
  have hmem : p % 105 ∈ List.range 105 := List.mem_range.mpr hmod_lt
  have hspec := hall (p % 105) hmem
  simp [hmod_cop] at hspec
  refine ⟨findInv105 (p % 105), hspec, ?_⟩
  have hcop_prod : Nat.gcd (p * findInv105 (p % 105)) 105 = 1 := by
    rw [← gcd_mod_left, hspec]
    exact Nat.gcd_one_left 105
  exact coprime_of_mul_right hcop_prod

theorem crt_step_from_kernel {p G a : Nat} {g : Nat → Bool} {K : Nat → Prop}
    (hp_ge : 2 ≤ p)
    (hp_cop : Nat.gcd 105 p = 1)
    (hG_le : G ≤ 105)
    (hK_sub : ∀ r, K r → InKernel105 p g r)
    (ha : Nat.gcd a (105 * p) = 1)
    (hgap : ∀ pinv, (p * pinv) % 105 = 1 → Nat.gcd pinv 105 = 1 →
      ∀ s, s < 105 → ∃ k, k < G ∧ ∃ r, K r ∧ (pinv * a * r) % 105 = (s + k) % 105) :
    ∃ h, IsStabilizer (105 * p) g h ∧ 1 ≤ (a * h) % (105 * p) ∧ (a * h) % (105 * p) ≤ G * p - 1 := by
  have hp_cop' : Nat.gcd p 105 = 1 := by rw [Nat.gcd_comm]; exact hp_cop
  obtain ⟨pinv, hpinv, hpinv_cop⟩ := exists_inv_mod_105 hp_cop'
  have ha_p : Nat.gcd a p = 1 := Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left p 105) ha
  let b := a % p
  have hb_pos : 1 ≤ b := mod_pos_of_coprime hp_ge ha_p
  have hb_lt : b < p := Nat.mod_lt a (by omega)
  let s := (pinv * b) % 105
  have hs_lt : s < 105 := Nat.mod_lt _ (by omega)
  obtain ⟨k, hk_lt, r, hrK, hcong⟩ := hgap pinv hpinv hpinv_cop s hs_lt
  obtain ⟨h, hh_stab, hh_105, hh_p⟩ := hK_sub r hrK
  refine ⟨h, hh_stab, ?_⟩
  let x := k * p + b
  have hx_pos : 1 ≤ x := by omega
  have hx_le : x ≤ G * p - 1 := by
    have h1 : k + 1 ≤ G := hk_lt
    have h2 : (k + 1) * p ≤ G * p := Nat.mul_le_mul_right p h1
    have h3 : (k + 1) * p = k * p + p := Nat.succ_mul k p
    omega
  have hx_lt_u : x < 105 * p := by
    have : G * p ≤ 105 * p := Nat.mul_le_mul_right p hG_le
    omega
  have hx_mod_p : x % p = ((a * h) % (105 * p)) % p := by
    have h1 : ((a * h) % (105 * p)) % p = (a * h) % p :=
      Nat.mod_mod_of_dvd (a * h) (Nat.dvd_mul_left p 105)
    rw [h1, Nat.mul_mod, hh_p, Nat.mul_one, Nat.mod_mod]
    show (k * p + a % p) % p = a % p
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]
  have hx_mod_105 : x % 105 = ((a * h) % (105 * p)) % 105 := by
    have h1 : ((a * h) % (105 * p)) % 105 = (a * h) % 105 :=
      Nat.mod_mod_of_dvd (a * h) (Nat.dvd_mul_right 105 p)
    rw [h1]
    have h2 : (a * h) % 105 = (a * r) % 105 := by
      rw [Nat.mul_mod, hh_105, ← Nat.mul_mod]
    rw [h2]
    have h3 : (p * (pinv * a * r)) % 105 = (p * (s + k)) % 105 := by
      rw [Nat.mul_mod, hcong, ← Nat.mul_mod]
    have hlhs : (p * (pinv * a * r)) % 105 = (a * r) % 105 := by
      have : p * (pinv * a * r) = (p * pinv) * (a * r) := by ac_rfl
      rw [this, Nat.mul_mod, hpinv, Nat.one_mul, Nat.mod_mod]
    have hrhs : (p * (s + k)) % 105 = (k * p + b) % 105 := by
      rw [Nat.mul_add, Nat.add_mod, Nat.mul_mod p s]
      show ((p % 105 * ((pinv * b) % 105 % 105)) % 105 + (p * k) % 105) % 105 = (k * p + b) % 105
      rw [Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
      rw [Nat.mul_mod (p * pinv) b, hpinv, Nat.one_mul, Nat.mod_mod]
      rw [Nat.mul_comm p k, Nat.add_comm (b % 105), ← Nat.add_mod]
    rw [← hlhs, h3, hrhs]
  have hxeq : (a * h) % (105 * p) = x :=
    (crt_unique hp_cop hx_lt_u (Nat.mod_lt _ (by omega)) hx_mod_105 hx_mod_p).symm
  rw [hxeq]
  exact ⟨hx_pos, hx_le⟩

theorem crt_coveringRadius_of_gapBound {p G : Nat} {g : Nat → Bool} {K : Nat → Prop}
    (hp_ge : 2 ≤ p)
    (hp_cop : Nat.gcd 105 p = 1)
    (hG_le : G ≤ 105)
    (hK_sub : ∀ r, K r → InKernel105 p g r)
    (hgap : CosetGapBound K G) :
    HasCoveringRadius (105 * p) g (G * p - 1) := by
  intro a ha
  have ha_105 : Nat.gcd a 105 = 1 := Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right 105 p) ha
  exact crt_step_from_kernel hp_ge hp_cop hG_le hK_sub ha fun pinv _ hpinv_cop s hs =>
    hgap (pinv * a) (coprime_mul hpinv_cop ha_105) s hs

theorem crt_coveringRadius_of_pairedGapBound {p G : Nat} {g : Nat → Bool} {K : Nat → Prop}
    (hp_ge : 2 ≤ p)
    (hp_cop : Nat.gcd 105 p = 1)
    (hG_le : G ≤ 105)
    (h2_stab : IsStabilizer (105 * p) g 2)
    (hK_sub : ∀ r, K r → InKernel105 p g r)
    (hgap : PairedCosetGapBound K G) :
    HasCoveringRadius (105 * p) g (G * p - 1) := by
  intro a ha
  have ha_105 : Nat.gcd a 105 = 1 := Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right 105 p) ha
  have hp_cop' : Nat.gcd p 105 = 1 := by rw [Nat.gcd_comm]; exact hp_cop
  obtain ⟨pinv, hpinv, hpinv_cop⟩ := exists_inv_mod_105 hp_cop'
  cases hgap (pinv * a) (coprime_mul hpinv_cop ha_105) with
  | inl h1 =>
    exact crt_step_from_kernel hp_ge hp_cop hG_le hK_sub ha fun pinv' hpinv' _ s hs => by
      have hpinv_eq : pinv' % 105 = pinv % 105 := by
        have hmul1 : (pinv * (p * pinv')) % 105 = pinv % 105 := by
          rw [Nat.mul_mod, hpinv', Nat.mul_one, Nat.mod_mod]
        have hmul2 : (pinv * (p * pinv')) % 105 = pinv' % 105 := by
          rw [← Nat.mul_assoc, Nat.mul_comm pinv p, Nat.mul_mod, hpinv, Nat.one_mul, Nat.mod_mod]
        omega
      obtain ⟨k, hk, r, hrK, hcong⟩ := h1 s hs
      refine ⟨k, hk, r, hrK, ?_⟩
      have heq : (pinv' * a * r) % 105 = (pinv * a * r) % 105 :=
        mul_mod_congr (mul_mod_congr hpinv_eq rfl) rfl
      rw [heq]; exact hcong
  | inr h2 =>
    have h2a_cop : Nat.gcd (2 * a) (105 * p) = 1 := coprime_mul h2_stab.1 ha
    obtain ⟨h, hh_stab, hpos, hle⟩ :=
      crt_step_from_kernel hp_ge hp_cop hG_le hK_sub h2a_cop fun pinv' hpinv' _ s hs => by
        have hpinv_eq : pinv' % 105 = pinv % 105 := by
          have hmul1 : (pinv * (p * pinv')) % 105 = pinv % 105 := by
            rw [Nat.mul_mod, hpinv', Nat.mul_one, Nat.mod_mod]
          have hmul2 : (pinv * (p * pinv')) % 105 = pinv' % 105 := by
            rw [← Nat.mul_assoc, Nat.mul_comm pinv p, Nat.mul_mod, hpinv, Nat.one_mul, Nat.mod_mod]
          omega
        obtain ⟨k, hk, r, hrK, hcong⟩ := h2 s hs
        refine ⟨k, hk, r, hrK, ?_⟩
        have heq : (pinv' * (2 * a) * r) % 105 = (2 * (pinv * a) * r) % 105 := by
          have h1' : (pinv' * (2 * a) * r) % 105 = (pinv * (2 * a) * r) % 105 :=
            mul_mod_congr (mul_mod_congr hpinv_eq rfl) rfl
          have h2' : pinv * (2 * a) * r = 2 * (pinv * a) * r := by ac_rfl
          rw [h1', h2']
        rw [heq]; exact hcong
    refine ⟨2 * h, isStabilizer_mul h2_stab hh_stab, ?_, ?_⟩
    · have : a * (2 * h) = (2 * a) * h := by ac_rfl
      rw [this]; exact hpos
    · have : a * (2 * h) = (2 * a) * h := by ac_rfl
      rw [this]; exact hle

/-! =========================================================================
    SECTION 3: FAST KERNEL-VERIFIED MOD-105 GAP CERTIFICATES (ZERO native_decide)
    ========================================================================= -/

def isSortedGapBounded (G : Nat) : List Nat → Bool
  | [] => false
  | [c] => c < 105 && 105 ≤ G
  | c0 :: c1 :: rest =>
    let rec go (prev : Nat) : List Nat → Bool
      | [] => prev < 105 && 105 + c0 - prev ≤ G
      | x :: xs => prev < x && x - prev ≤ G && go x xs
    c0 < c1 && c1 - c0 ≤ G && go c1 rest

theorem sorted_go_covers {G c0 : Nat} :
    ∀ (prev : Nat) (xs : List Nat),
      isSortedGapBounded.go G c0 prev xs = true →
      ∀ s, prev < s → s < 105 →
        (∃ x ∈ xs, s ≤ x ∧ x - s < G) ∨ (105 + c0 - s < G)
  | prev, [], h, s, hlt, _ => by
    unfold isSortedGapBounded.go at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    right; omega
  | prev, x :: xs, h, s, hlt, hs105 => by
    unfold isSortedGapBounded.go at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpx, hgap⟩, hrest⟩ := h
    by_cases hsx : s ≤ x
    · left
      exact ⟨x, List.mem_cons_self .., hsx, by omega⟩
    · cases sorted_go_covers x xs hrest s (by omega) hs105 with
      | inl hmem =>
        obtain ⟨y, hy, hsy, hyG⟩ := hmem
        exact Or.inl ⟨y, List.mem_cons_of_mem x hy, hsy, hyG⟩
      | inr hwrap => exact Or.inr hwrap

theorem sorted_gap_covers {G : Nat} (cs : List Nat) (h : isSortedGapBounded G cs = true)
    (s : Nat) (hs : s < 105) :
    ∃ k, k < G ∧ ∃ c ∈ cs, (s + k) % 105 = c := by
  cases cs with
  | nil => simp [isSortedGapBounded] at h
  | cons c0 rest =>
    cases rest with
    | nil =>
      simp only [isSortedGapBounded, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hsc : s ≤ c0
      · refine ⟨c0 - s, by omega, c0, List.mem_cons_self .., ?_⟩
        rw [Nat.add_sub_of_le hsc, Nat.mod_eq_of_lt h.1]
      · refine ⟨105 + c0 - s, by omega, c0, List.mem_cons_self .., ?_⟩
        have : s + (105 + c0 - s) = 105 + c0 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h.1]
    | cons c1 xs =>
      simp only [isSortedGapBounded, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hc01, hgap01⟩, hgo⟩ := h
      have hlast : ∀ prev ys, isSortedGapBounded.go G c0 prev ys = true →
          ∃ last, prev ≤ last ∧ last < 105 ∧ 105 + c0 - last ≤ G := by
        intro prev ys
        induction ys generalizing prev with
        | nil =>
          intro hg; unfold isSortedGapBounded.go at hg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
          exact ⟨prev, Nat.le_refl _, hg.1, hg.2⟩
        | cons y ys ih =>
          intro hg; unfold isSortedGapBounded.go at hg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
          obtain ⟨last, hle, hlt, hw⟩ := ih y hg.2
          exact ⟨last, by omega, hlt, hw⟩
      obtain ⟨last, hc1_le_last, hlast_lt, hlast_wrap⟩ := hlast c1 xs hgo
      have hc1_lt : c1 < 105 := by omega
      have hc0_lt : c0 < 105 := by omega
      by_cases hsc0 : s ≤ c0
      · refine ⟨c0 - s, by omega, c0, List.mem_cons_self .., ?_⟩
        rw [Nat.add_sub_of_le hsc0, Nat.mod_eq_of_lt hc0_lt]
      · by_cases hsc1 : s ≤ c1
        · refine ⟨c1 - s, by omega, c1, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
          rw [Nat.add_sub_of_le hsc1, Nat.mod_eq_of_lt hc1_lt]
        · cases sorted_go_covers c1 xs hgo s (by omega) hs with
          | inl hmem =>
            obtain ⟨x, hx, hsx, hxG⟩ := hmem
            have hmem_lt : ∀ prev ys, isSortedGapBounded.go G c0 prev ys = true →
                ∀ y ∈ ys, y < 105 := by
              intro prev ys
              induction ys generalizing prev with
              | nil => intro _ _ hy; cases hy
              | cons y ys ih =>
                intro hg z hz
                unfold isSortedGapBounded.go at hg
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                cases hz with
                | head =>
                  obtain ⟨l, hyl, hlt, _⟩ := hlast y ys hg.2
                  omega
                | tail _ hzt => exact ih y hg.2 z hzt
            have hx_lt : x < 105 := hmem_lt c1 xs hgo x hx
            refine ⟨x - s, hxG, x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), ?_⟩
            rw [Nat.add_sub_of_le hsx, Nat.mod_eq_of_lt hx_lt]
          | inr hwrap =>
            refine ⟨105 + c0 - s, hwrap, c0, List.mem_cons_self .., ?_⟩
            have : s + (105 + c0 - s) = 105 + c0 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hc0_lt]

def checkCosetTable (L : List Nat) (G : Nat) (cosets : List (Nat × List Nat)) : Bool :=
  cosets.all (fun (rep, cs) =>
    isSortedGapBounded G cs &&
    cs.all (fun c => L.any (fun r => (rep * r) % 105 == c))) &&
  (List.range 105).all (fun a =>
    if Nat.gcd a 105 != 1 then true
    else cosets.any (fun (rep, _) => L.any (fun r => (rep * r) % 105 == a)))

theorem cosetGapBound_of_table {K : Nat → Prop} {L : List Nat} {G : Nat}
    {cosets : List (Nat × List Nat)}
    (hL_in_K : ∀ r ∈ L, K r)
    (hK_mul : ∀ x y, K x → K y → K ((x * y) % 105))
    (hL_inv : ∀ r ∈ L, ∃ r' ∈ L, (r * r') % 105 = 1)
    (htab : checkCosetTable L G cosets = true) :
    CosetGapBound K G := by
  unfold checkCosetTable at htab
  simp only [Bool.and_eq_true, List.all_eq_true] at htab
  obtain ⟨hcos, hunits⟩ := htab
  intro a ha s hs
  have ha_mod_lt : a % 105 < 105 := Nat.mod_lt a (by omega)
  have ha_mod_cop : Nat.gcd (a % 105) 105 = 1 := by rw [gcd_mod_left]; exact ha
  have hu := hunits (a % 105) (List.mem_range.mpr ha_mod_lt)
  simp only [ha_mod_cop, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hu
  obtain ⟨⟨rep, cs⟩, hcs_mem, r1, hr1L, hrep_r1⟩ := hu
  simp only [beq_iff_eq] at hrep_r1
  have hcs_ok := hcos (rep, cs) hcs_mem
  obtain ⟨hgap_cs, hcs_elem⟩ := hcs_ok
  obtain ⟨k, hk, c, hc_mem, hsk⟩ := sorted_gap_covers cs hgap_cs s hs
  have hc_hit := hcs_elem c hc_mem
  rw [List.any_eq_true] at hc_hit
  obtain ⟨r2, hr2L, hrep_r2⟩ := hc_hit
  simp only [beq_iff_eq] at hrep_r2
  obtain ⟨r1', hr1'L, hr1_inv⟩ := hL_inv r1 hr1L
  refine ⟨k, hk, (r1' * r2) % 105, hK_mul r1' r2 (hL_in_K r1' hr1'L) (hL_in_K r2 hr2L), ?_⟩
  rw [hsk, ← hrep_r2]
  calc
    (a * ((r1' * r2) % 105)) % 105
      = (a % 105 * (r1' * r2)) % 105 := mul_mod_congr (Nat.mod_mod a 105).symm (Nat.mod_mod _ 105)
    _ = ((rep * r1) % 105 * (r1' * r2)) % 105 := by rw [hrep_r1]
    _ = ((rep * r1) * (r1' * r2)) % 105 := mul_mod_congr (Nat.mod_mod _ 105) rfl
    _ = ((rep * r2) * (r1 * r1')) % 105 := by congr 1; ac_rfl
    _ = (rep * r2) % 105 := by rw [Nat.mul_mod, hr1_inv, Nat.mul_one, Nat.mod_mod]

def sub2 : List Nat := [1, 2, 4, 8, 16, 23, 32, 46, 53, 64, 79, 92]
def sub2_11 : List Nat :=
  [1, 2, 4, 8, 11, 16, 22, 23, 29, 32, 37, 43, 44, 46, 53, 58, 64, 67, 71, 74, 79, 86, 88, 92]
def sub2_13 : List Nat :=
  [1, 2, 4, 8, 13, 16, 23, 26, 32, 41, 46, 52, 53, 59, 64, 73, 79, 82, 89, 92, 97, 101, 103, 104]
def sub2_38 : List Nat :=
  [1, 2, 4, 8, 16, 17, 19, 23, 31, 32, 34, 38, 46, 47, 53, 61, 62, 64, 68, 76, 79, 83, 92, 94]
def subFull : List Nat :=
  [1, 2, 4, 8, 11, 13, 16, 17, 19, 22, 23, 26, 29, 31, 32, 34, 37, 38, 41, 43, 44, 46, 47, 52,
   53, 58, 59, 61, 62, 64, 67, 68, 71, 73, 74, 76, 79, 82, 83, 86, 88, 89, 92, 94, 97, 101, 103, 104]
def sub4 : List Nat := [1, 4, 16, 46, 64, 79]

def cosets_sub2 : List (Nat × List Nat) := [
  (1,  [1, 2, 4, 8, 16, 23, 32, 46, 53, 64, 79, 92]),
  (11, [11, 22, 29, 37, 43, 44, 58, 67, 71, 74, 86, 88]),
  (13, [13, 26, 41, 52, 59, 73, 82, 89, 97, 101, 103, 104]),
  (17, [17, 19, 31, 34, 38, 47, 61, 62, 68, 76, 83, 94])
]

def cosets_sub2_11 : List (Nat × List Nat) := [
  (1,  sub2_11),
  (13, [13, 17, 19, 26, 31, 34, 38, 41, 47, 52, 59, 61, 62, 68, 73, 76, 82, 83, 89, 94, 97, 101, 103, 104])
]

def cosets_sub2_13 : List (Nat × List Nat) := [
  (1,  sub2_13),
  (11, [11, 17, 19, 22, 29, 31, 34, 37, 38, 43, 44, 47, 58, 61, 62, 67, 68, 71, 74, 76, 83, 86, 88, 94])
]

def cosets_sub2_38 : List (Nat × List Nat) := [
  (1,  sub2_38),
  (11, [11, 13, 22, 26, 29, 37, 41, 43, 44, 52, 58, 59, 67, 71, 73, 74, 82, 86, 88, 89, 97, 101, 103, 104])
]

def cosets_subFull : List (Nat × List Nat) := [(1, subFull)]

def checkHasInv (L : List Nat) : Bool :=
  L.all fun r => L.any fun r' => (r * r') % 105 == 1

theorem tab_sub2_ok : checkCosetTable sub2 28 cosets_sub2 = true := by decide
theorem tab_sub2_11_ok : checkCosetTable sub2_11 14 cosets_sub2_11 = true := by decide
theorem tab_sub2_13_ok : checkCosetTable sub2_13 22 cosets_sub2_13 = true := by decide
theorem tab_sub2_38_ok : checkCosetTable sub2_38 12 cosets_sub2_38 = true := by decide
theorem tab_subFull_ok : checkCosetTable subFull 5 cosets_subFull = true := by decide

theorem inv_sub2_ok : checkHasInv sub2 = true := by decide
theorem inv_sub2_11_ok : checkHasInv sub2_11 = true := by decide
theorem inv_sub2_13_ok : checkHasInv sub2_13 = true := by decide
theorem inv_sub2_38_ok : checkHasInv sub2_38 = true := by decide
theorem inv_subFull_ok : checkHasInv subFull = true := by decide
theorem inv_sub4_ok : checkHasInv sub4 = true := by decide

theorem hasInv_of_check {L : List Nat} (h : checkHasInv L = true) :
    ∀ r ∈ L, ∃ r' ∈ L, (r * r') % 105 = 1 := by
  unfold checkHasInv at h
  rw [List.all_eq_true] at h
  intro r hr
  have h1 := h r hr
  rw [List.any_eq_true] at h1
  obtain ⟨r', hr', heq⟩ := h1
  exact ⟨r', hr', beq_iff_eq.mp heq⟩

def goodCosets_sub4 : List (Nat × List Nat) := [
  (1,  [1, 4, 16, 46, 64, 79]),
  (11, [11, 29, 44, 71, 74, 86]),
  (26, [26, 41, 59, 89, 101, 104]),
  (19, [19, 31, 34, 61, 76, 94])
]

def checkPairedTable (L : List Nat) (G : Nat) (goodCosets : List (Nat × List Nat)) : Bool :=
  goodCosets.all (fun (rep, cs) =>
    isSortedGapBounded G cs &&
    cs.all (fun c => L.any (fun r => (rep * r) % 105 == c))) &&
  (List.range 105).all (fun a =>
    if Nat.gcd a 105 != 1 then true
    else
      goodCosets.any (fun (rep, _) => L.any (fun r => (rep * r) % 105 == a)) ||
      goodCosets.any (fun (rep, _) => L.any (fun r => (rep * r) % 105 == (2 * a) % 105)))

theorem tab_sub4_paired_ok : checkPairedTable sub4 30 goodCosets_sub4 = true := by decide

theorem pairedCosetGapBound_of_table {K : Nat → Prop} {L : List Nat} {G : Nat}
    {goodCosets : List (Nat × List Nat)}
    (hL_in_K : ∀ r ∈ L, K r)
    (hK_mul : ∀ x y, K x → K y → K ((x * y) % 105))
    (hL_inv : ∀ r ∈ L, ∃ r' ∈ L, (r * r') % 105 = 1)
    (htab : checkPairedTable L G goodCosets = true) :
    PairedCosetGapBound K G := by
  unfold checkPairedTable at htab
  simp only [Bool.and_eq_true, List.all_eq_true] at htab
  obtain ⟨hcos, hunits⟩ := htab
  have huse : ∀ (b : Nat), (∃ x ∈ goodCosets, ∃ r1 ∈ L, (x.1 * r1) % 105 = b % 105) →
      ∀ s, s < 105 → ∃ k, k < G ∧ ∃ r, K r ∧ (b * r) % 105 = (s + k) % 105 := by
    intro b ⟨⟨rep, cs⟩, hcs_mem, r1, hr1L, hrep_r1⟩ s hs
    have hcs_ok := hcos (rep, cs) hcs_mem
    obtain ⟨hgap_cs, hcs_elem⟩ := hcs_ok
    obtain ⟨k, hk, c, hc_mem, hsk⟩ := sorted_gap_covers cs hgap_cs s hs
    have hc_hit := hcs_elem c hc_mem
    rw [List.any_eq_true] at hc_hit
    obtain ⟨r2, hr2L, hrep_r2⟩ := hc_hit
    simp only [beq_iff_eq] at hrep_r2
    obtain ⟨r1', hr1'L, hr1_inv⟩ := hL_inv r1 hr1L
    refine ⟨k, hk, (r1' * r2) % 105, hK_mul r1' r2 (hL_in_K r1' hr1'L) (hL_in_K r2 hr2L), ?_⟩
    rw [hsk, ← hrep_r2]
    calc
      (b * ((r1' * r2) % 105)) % 105
        = (b % 105 * (r1' * r2)) % 105 := mul_mod_congr (Nat.mod_mod b 105).symm (Nat.mod_mod _ 105)
      _ = ((rep * r1) % 105 * (r1' * r2)) % 105 := by rw [← hrep_r1]
      _ = ((rep * r1) * (r1' * r2)) % 105 := mul_mod_congr (Nat.mod_mod _ 105) rfl
      _ = ((rep * r2) * (r1 * r1')) % 105 := by congr 1; ac_rfl
      _ = (rep * r2) % 105 := by rw [Nat.mul_mod, hr1_inv, Nat.mul_one, Nat.mod_mod]
  intro a ha
  have ha_mod_lt : a % 105 < 105 := Nat.mod_lt a (by omega)
  have ha_mod_cop : Nat.gcd (a % 105) 105 = 1 := by rw [gcd_mod_left]; exact ha
  have hu := hunits (a % 105) (List.mem_range.mpr ha_mod_lt)
  simp only [ha_mod_cop, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hu
  cases hu with
  | inl h1 =>
    left
    obtain ⟨x, hx, r1, hr1, heq⟩ := h1
    exact huse a ⟨x, hx, r1, hr1, heq⟩
  | inr h2 =>
    right
    obtain ⟨x, hx, r1, hr1, heq⟩ := h2
    have heq' : (x.1 * r1) % 105 = (2 * a) % 105 := by
      rw [heq]
      exact mul_mod_congr rfl (Nat.mod_mod a 105)
    exact huse (2 * a) ⟨x, hx, r1, hr1, heq'⟩

/-! =========================================================================
    SECTION 4: SELF-CONTAINED FERMAT'S LITTLE THEOREM & EULER'S CRITERION
    ========================================================================= -/

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  cases hp.2 (Nat.gcd a p) hd with
  | inl h1 => exact h1
  | inr hp_eq =>
    have hda : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
    rw [hp_eq] at hda
    exact absurd hda hnd

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime a p := prime_coprime_of_not_dvd hp ha
    exact hcop.symm.dvd_of_dvd_mul_left h

theorem prime_dvd_of_prime_gt {p q : Nat} (hp : IsPrime p) (hgt : q < p) (hq : 1 ≤ q) :
    Nat.gcd q p = 1 := by
  apply prime_coprime_of_not_dvd hp
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ m k, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k' => rfl
      | succ m' ih =>
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
          show binom m' k' + binom m' (k' + 1) = 0
          rw [ih k' (by omega), ih (k' + 1) (by omega)]
    show binom n n + binom n (n + 1) = 1
    rw [binom_self n, hgt n (n + 1) (by omega)]

theorem binom_mul_eq : ∀ n k, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by
    show 1 * (binom (n + 1) 0 + binom (n + 1) 1) = (n + 2) * 1
    have h1 : ∀ m, binom m 1 = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ih =>
        show binom m' 0 + binom m' 1 = m' + 1
        rw [ih]; simp [binom]; omega
    rw [h1 (n + 1)]
    simp [binom]; omega
  | n + 1, k + 1 => by
    have ih1 := binom_mul_eq n k
    have ih2 := binom_mul_eq n (k + 1)
    show (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) =
      (n + 2) * (binom n k + binom n (k + 1))
    rw [Nat.mul_add, ih2]
    have hsplit : (k + 2) * binom (n + 1) (k + 1) =
        binom (n + 1) (k + 1) + (k + 1) * binom (n + 1) (k + 1) := by
      rw [Nat.succ_mul]; omega
    rw [hsplit, ih1]
    show (binom n k + binom n (k + 1)) + (n + 1) * binom n k + (n + 1) * binom n (k + 1) =
      (n + 2) * (binom n k + binom n (k + 1))
    rw [Nat.mul_add (n + 2), Nat.succ_mul (n + 1), Nat.succ_mul (n + 1)]
    omega

theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hk2 : k < p) :
    p ∣ binom p k := by
  cases p with
  | zero => exact absurd hp.1 (by omega)
  | succ n =>
    cases k with
    | zero => omega
    | succ k' =>
      have hmul := binom_mul_eq n k'
      have hdvd : (n + 1) ∣ (k' + 1) * binom (n + 1) (k' + 1) := ⟨binom n k', hmul⟩
      cases prime_dvd_mul hp hdvd with
      | inl hbad =>
        have := Nat.le_of_dvd (by omega) hbad
        omega
      | inr hgood => exact hgood

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumRange f n + f n = sumRange g n + g n
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumRange (fun i => f i + g i) n + (f n + g n) =
      (sumRange f n + f n) + (sumRange g n + g n)
    rw [ih]; omega

theorem sumRange_dvd {p : Nat} {f : Nat → Nat} {n : Nat} (h : ∀ i, i < n → p ∣ f i) :
    p ∣ sumRange f n := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ n ih =>
    exact Nat.dvd_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem succ_pow_expand (a : Nat) :
    ∀ n, (a + 1) ^ n = sumRange (fun k => binom n k * a ^ k) (n + 1)
  | 0 => by simp [sumRange, binom]
  | n + 1 => by
    rw [Nat.pow_succ, succ_pow_expand a n, Nat.mul_add, Nat.mul_one]
    have hshift : sumRange (fun k => binom n k * a ^ k) (n + 1) * a =
        sumRange (fun k => if k = 0 then 0 else binom n (k - 1) * a ^ k) (n + 2) := by
      have haux : ∀ m, sumRange (fun k => binom n k * a ^ k) m * a =
          sumRange (fun k => if k = 0 then 0 else binom n (k - 1) * a ^ k) (m + 1) := by
        intro m
        induction m with
        | zero => simp [sumRange]
        | succ m ih =>
          show (sumRange (fun k => binom n k * a ^ k) m + binom n m * a ^ m) * a =
            sumRange (fun k => if k = 0 then 0 else binom n (k - 1) * a ^ k) (m + 1) +
            (if m + 1 = 0 then 0 else binom n (m + 1 - 1) * a ^ (m + 1))
          rw [Nat.add_mul, ih]
          simp [Nat.pow_succ, Nat.mul_assoc]
      exact haux (n + 1)
    have hpad : sumRange (fun k => binom n k * a ^ k) (n + 1) =
        sumRange (fun k => binom n k * a ^ k) (n + 2) := by
      show sumRange (fun k => binom n k * a ^ k) (n + 1) =
        sumRange (fun k => binom n k * a ^ k) (n + 1) + binom n (n + 1) * a ^ (n + 1)
      have h0 : ∀ m k, m < k → binom m k = 0 := by
        intro m
        induction m with
        | zero => intro k hk; cases k with | zero => omega | succ k' => rfl
        | succ m' ih =>
          intro k hk
          cases k with
          | zero => omega
          | succ k' =>
            show binom m' k' + binom m' (k' + 1) = 0
            rw [ih k' (by omega), ih (k' + 1) (by omega)]
      simp [h0 n (n + 1) (by omega)]
    rw [hshift, hpad, ← sumRange_add]
    apply sumRange_congr
    intro k _
    cases k with
    | zero => simp [binom]
    | succ k' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      show binom n k' * a ^ (k' + 1) + binom n (k' + 1) * a ^ (k' + 1) =
        (binom n k' + binom n (k' + 1)) * a ^ (k' + 1)
      rw [Nat.add_mul]

theorem freshmans_dream_succ {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  rw [succ_pow_expand a p]
  have hp_pos : 1 ≤ p := by have := hp.1; omega
  have hsplit : sumRange (fun k => binom p k * a ^ k) (p + 1) =
      (1 + sumRange (fun j => binom p (j + 1) * a ^ (j + 1)) (p - 1)) + a ^ p := by
    have h1 : sumRange (fun k => binom p k * a ^ k) (p + 1) =
        sumRange (fun k => binom p k * a ^ k) p + binom p p * a ^ p := rfl
    rw [h1, binom_self p, Nat.one_mul]
    congr 1
    have hshift : ∀ m, sumRange (fun k => binom p k * a ^ k) (m + 1) =
        1 + sumRange (fun j => binom p (j + 1) * a ^ (j + 1)) m := by
      intro m
      induction m with
      | zero => simp [sumRange, binom]
      | succ m ih =>
        show sumRange (fun k => binom p k * a ^ k) (m + 1) + binom p (m + 1) * a ^ (m + 1) =
          1 + (sumRange (fun j => binom p (j + 1) * a ^ (j + 1)) m + binom p (m + 1) * a ^ (m + 1))
        rw [ih]; omega
    have hp_eq : p = (p - 1) + 1 := by omega
    conv => lhs; arg 2; rw [hp_eq]
    exact hshift (p - 1)
  rw [hsplit]
  have hdvd : p ∣ sumRange (fun j => binom p (j + 1) * a ^ (j + 1)) (p - 1) := by
    apply sumRange_dvd
    intro j hj
    exact Nat.dvd_mul_right_of_dvd (prime_dvd_binom hp (by omega) (by omega)) _
  obtain ⟨t, ht⟩ := hdvd
  rw [ht]
  have : 1 + p * t + a ^ p = (a ^ p + 1) + p * t := by omega
  rw [this, Nat.add_mul_mod_self_left]

theorem fermat_little_pow_p {p : Nat} (hp : IsPrime p) : ∀ a, a ^ p % p = a % p
  | 0 => by
    have : p ≠ 0 := by have := hp.1; omega
    rw [Nat.zero_pow (by omega)]
  | a + 1 => by
    rw [freshmans_dream_succ hp a, Nat.add_mod, fermat_little_pow_p hp a, ← Nat.add_mod]

theorem fermat_little {p a : Nat} (hp : IsPrime p) (hcop : Nat.gcd a p = 1) :
    a ^ (p - 1) % p = 1 := by
  have hp_ge : 2 ≤ p := hp.1
  have h1 : (a * a ^ (p - 1)) % p = a % p := by
    have : a * a ^ (p - 1) = a ^ p := by
      have hp_eq : p = (p - 1) + 1 := by omega
      conv => rhs; rw [hp_eq, Nat.pow_succ, Nat.mul_comm]
    rw [this]
    exact fermat_little_pow_p hp a
  let x := a ^ (p - 1) % p
  have hx_lt : x < p := Nat.mod_lt _ (by omega)
  have hx_pos : 1 ≤ x := mod_pos_of_coprime hp_ge (coprime_pow hcop (p - 1))
  have hdvd : p ∣ a * (x - 1) := by
    have hax : (a * x) % p = a % p := by
      show (a * (a ^ (p - 1) % p)) % p = a % p
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h1]
    have hdiff : a * (x - 1) = a * x - a := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hale : a ≤ a * x := Nat.le_mul_of_pos_right a hx_pos
    have hmod0 : (a * x - a) % p = 0 := by
      have hq : a / p ≤ (a * x) / p := Nat.div_le_div_right hale
      have hd1 := Nat.div_add_mod a p
      have hd2 := Nat.div_add_mod (a * x) p
      have : a * x - a = p * ((a * x) / p - a / p) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [this, Nat.mul_mod_right]
    rw [hdiff]
    exact Nat.dvd_of_mod_eq_zero hmod0
  cases prime_dvd_mul hp hdvd with
  | inl ha_dvd =>
    have : Nat.gcd a p = p := Nat.gcd_eq_right ha_dvd
    omega
  | inr hx_dvd =>
    cases hx1 : x - 1 with
    | zero => omega
    | succ k =>
      rw [hx1] at hx_dvd
      have := Nat.le_of_dvd (Nat.succ_pos k) hx_dvd
      omega

theorem euler_dichotomy {p a : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (hcop : Nat.gcd a p = 1) :
    a ^ ((p - 1) / 2) % p = 1 ∨ a ^ ((p - 1) / 2) % p = p - 1 := by
  have hp_ge : 3 ≤ p := by have := hp.1; omega
  let r := (p - 1) / 2
  let x := a ^ r % p
  have hx_lt : x < p := Nat.mod_lt _ (by omega)
  have hx_pos : 1 ≤ x := mod_pos_of_coprime (by omega) (coprime_pow hcop r)
  have hr_eq : r + r = p - 1 := by dsimp [r]; omega
  have hx2 : (x * x) % p = 1 := by
    show ((a ^ r % p) * (a ^ r % p)) % p = 1
    rw [← Nat.mul_mod, ← Nat.pow_add, hr_eq]
    exact fermat_little hp hcop
  have hdvd : p ∣ (x - 1) * (x + 1) := by
    have hprod : (x - 1) * (x + 1) = x * x - 1 := by
      have hx_le : x ≤ x * x := Nat.le_mul_of_pos_right x hx_pos
      have h1 : (x - 1) * (x + 1) + 1 = x * x := by
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
        omega
      omega
    rw [hprod]
    have hmod0 : (x * x - 1) % p = 0 := by
      have hd := Nat.div_add_mod (x * x) p
      rw [hx2] at hd
      have : x * x - 1 = p * ((x * x) / p) := by omega
      rw [this, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hmod0
  cases prime_dvd_mul hp hdvd with
  | inl h1 =>
    left
    change x = 1
    cases hsub : x - 1 with
    | zero => omega
    | succ k =>
      rw [hsub] at h1
      have := Nat.le_of_dvd (Nat.succ_pos k) h1
      omega
  | inr h2 =>
    right
    change x = p - 1
    have := Nat.le_of_dvd (by omega) h2
    omega

theorem qr_among_11_13_143 {p : Nat} (hp : IsPrime p) (hp_gt : 13 < p) :
    11 ^ ((p - 1) / 2) % p = 1 ∨
    13 ^ ((p - 1) / 2) % p = 1 ∨
    143 ^ ((p - 1) / 2) % p = 1 := by
  have hp_odd : p % 2 = 1 := by
    cases h : p % 2 with
    | zero =>
      have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
      cases hp.2 2 h2 with
      | inl h1 => omega
      | inr h2' => omega
    | succ k => omega
  have h11 : Nat.gcd 11 p = 1 := prime_dvd_of_prime_gt hp (by omega) (by omega)
  have h13 : Nat.gcd 13 p = 1 := prime_dvd_of_prime_gt hp (by omega) (by omega)
  cases euler_dichotomy hp hp_odd h11 with
  | inl h1 => exact Or.inl h1
  | inr h11_neg =>
    cases euler_dichotomy hp hp_odd h13 with
    | inl h2 => exact Or.inr (Or.inl h2)
    | inr h13_neg =>
      right; right
      have h143 : (143 : Nat) = 11 * 13 := rfl
      rw [h143, Nat.mul_pow, Nat.mul_mod, h11_neg, h13_neg]
      have hsq : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
        rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.one_mul, Nat.mul_one]
        have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
        have : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hsq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)

/-! =========================================================================
    SECTION 5: BLOCK 1 — CRT MOD-105 STABILIZER UPGRADE THEOREMS
    ========================================================================= -/

theorem inKernel105_mul {p x y : Nat} {g : Nat → Bool}
    (hx : InKernel105 p g x) (hy : InKernel105 p g y) :
    InKernel105 p g ((x * y) % 105) := by
  obtain ⟨h1, hs1, h1_105, h1_p⟩ := hx
  obtain ⟨h2, hs2, h2_105, h2_p⟩ := hy
  refine ⟨h1 * h2, isStabilizer_mul hs1 hs2, ?_, ?_⟩
  · rw [Nat.mul_mod, h1_105, h2_105, ← Nat.mul_mod, Nat.mod_mod]
  · rw [Nat.mul_mod, h1_p, h2_p, Nat.mul_one]
    cases hp : p with
    | zero => rfl
    | succ p' =>
      cases p' with
      | zero => rw [hp, Nat.mod_one] at h1_p; omega
      | succ p'' => exact Nat.mod_eq_of_lt (by omega)

theorem inKernel105_mod {p x y : Nat} {g : Nat → Bool}
    (hmod : x % 105 = y % 105) (hx : InKernel105 p g x) :
    InKernel105 p g y := by
  obtain ⟨h, hs, h105, hp⟩ := hx
  exact ⟨h, hs, by rw [h105, hmod], hp⟩

theorem inKernel105_pow {p x : Nat} {g : Nat → Bool} (hp_ge : 2 ≤ p)
    (hx : InKernel105 p g x) : ∀ n, InKernel105 p g (x ^ n)
  | 0 => ⟨1, isStabilizer_one, rfl, Nat.mod_eq_of_lt (by omega)⟩
  | n + 1 => by
    have h1 := inKernel105_mul (inKernel105_pow hp_ge hx n) hx
    apply inKernel105_mod _ h1
    rw [Nat.pow_succ, Nat.mod_mod]

theorem sq_mod_12_of_coprime {m : Nat} (hm : Nat.gcd 12 m = 1) : (m * m) % 12 = 1 := by
  have hmod : Nat.gcd 12 (m % 12) = 1 := by
    rw [Nat.gcd_comm, gcd_mod_left, Nat.gcd_comm]; exact hm
  have hlt : m % 12 < 12 := Nat.mod_lt m (by omega)
  have hcheck : (List.range 12).all (fun r => if Nat.gcd 12 r == 1 then (r * r) % 12 == 1 else true) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck (m % 12) (List.mem_range.mpr hlt)
  simp [hmod] at h1
  exact h1

theorem sq_mod_6_of_coprime {m : Nat} (hm : Nat.gcd 6 m = 1) : (m * m) % 6 = 1 := by
  have hmod : Nat.gcd 6 (m % 6) = 1 := by
    rw [Nat.gcd_comm, gcd_mod_left, Nat.gcd_comm]; exact hm
  have hlt : m % 6 < 6 := Nat.mod_lt m (by omega)
  have hcheck : (List.range 6).all (fun r => if Nat.gcd 6 r == 1 then (r * r) % 6 == 1 else true) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck (m % 6) (List.mem_range.mpr hlt)
  simp [hmod] at h1
  exact h1

theorem two_inKernel105_of_d1 {p m : Nat} {g : Nat → Bool}
    (h2_stab : IsStabilizer (105 * p) g 2)
    (hm_pow : 2 ^ m % p = 1)
    (hm_cop : Nat.gcd 12 m = 1) :
    InKernel105 p g 2 := by
  have hm2 : (m * m) % 12 = 1 := sq_mod_12_of_coprime hm_cop
  refine ⟨2 ^ (m * m), isStabilizer_pow h2_stab (m * m), ?_, ?_⟩
  · have h2_12 : 2 ^ 12 % 105 = 1 := by decide
    rw [pow_mod_of_pow_eq_one (by omega) h2_12 (m * m), hm2]
  · rw [pow_mod_mul_eq, hm_pow, Nat.one_pow]
    cases hp : p with
    | zero => rfl
    | succ p' =>
      cases p' with
      | zero => rw [hp, Nat.mod_one] at hm_pow; omega
      | succ p'' => exact Nat.mod_eq_of_lt (by omega)

theorem four_inKernel105_of_d2 {p m : Nat} {g : Nat → Bool}
    (h2_stab : IsStabilizer (105 * p) g 2)
    (hm_pow : 4 ^ m % p = 1)
    (hm_cop : Nat.gcd 6 m = 1) :
    InKernel105 p g 4 := by
  have hm2 : (m * m) % 6 = 1 := sq_mod_6_of_coprime hm_cop
  have h4_stab : IsStabilizer (105 * p) g 4 := by
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this]; exact isStabilizer_mul h2_stab h2_stab
  refine ⟨4 ^ (m * m), isStabilizer_pow h4_stab (m * m), ?_, ?_⟩
  · have h4_6 : 4 ^ 6 % 105 = 1 := by decide
    rw [pow_mod_of_pow_eq_one (by omega) h4_6 (m * m), hm2]
  · rw [pow_mod_mul_eq, hm_pow, Nat.one_pow]
    cases hp : p with
    | zero => rfl
    | succ p' =>
      cases p' with
      | zero => rw [hp, Nat.mod_one] at hm_pow; omega
      | succ p'' => exact Nat.mod_eq_of_lt (by omega)

theorem sub2_in_kernel {p : Nat} {g : Nat → Bool} (hp_ge : 2 ≤ p)
    (h2K : InKernel105 p g 2) : ∀ r ∈ sub2, InKernel105 p g r := by
  have hpows : ∀ n, InKernel105 p g (2 ^ n % 105) := fun n =>
    inKernel105_mod (Nat.mod_mod _ _).symm (inKernel105_pow hp_ge h2K n)
  intro r hr
  simp only [sub2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpows 0
  · exact hpows 1
  · exact hpows 2
  · exact hpows 3
  · exact hpows 4
  · exact hpows 7
  · exact hpows 5
  · exact hpows 8
  · exact hpows 11
  · exact hpows 6
  · exact hpows 10
  · exact hpows 9

theorem sub4_in_kernel {p : Nat} {g : Nat → Bool} (hp_ge : 2 ≤ p)
    (h4K : InKernel105 p g 4) : ∀ r ∈ sub4, InKernel105 p g r := by
  have hpows : ∀ n, InKernel105 p g (4 ^ n % 105) := fun n =>
    inKernel105_mod (Nat.mod_mod _ _).symm (inKernel105_pow hp_ge h4K n)
  intro r hr
  simp only [sub4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpows 0
  · exact hpows 1
  · exact hpows 2
  · exact hpows 4
  · exact hpows 3
  · exact hpows 5

theorem sub2_ext_in_kernel {p s : Nat} {g : Nat → Bool} {L : List Nat} (hp_ge : 2 ≤ p)
    (h2K : InKernel105 p g 2) (hsK : InKernel105 p g s)
    (hcheck : L.all (fun r => sub2.any (fun a => a == r || (a * s) % 105 == r)) = true) :
    ∀ r ∈ L, InKernel105 p g r := by
  rw [List.all_eq_true] at hcheck
  intro r hr
  have h1 := hcheck r hr
  rw [List.any_eq_true] at h1
  obtain ⟨a, ha, hor⟩ := h1
  simp only [Bool.or_eq_true, beq_iff_eq] at hor
  cases hor with
  | inl heq => rw [← heq]; exact sub2_in_kernel hp_ge h2K a ha
  | inr heq =>
    rw [← heq]
    exact inKernel105_mul (sub2_in_kernel hp_ge h2K a ha) hsK

theorem sub2_11_gen_ok :
    sub2_11.all (fun r => sub2.any (fun a => a == r || (a * 11) % 105 == r)) = true := by decide
theorem sub2_13_gen_ok :
    sub2_13.all (fun r => sub2.any (fun a => a == r || (a * 13) % 105 == r)) = true := by decide
theorem sub2_38_gen_ok :
    sub2_38.all (fun r => sub2.any (fun a => a == r || (a * 38) % 105 == r)) = true := by decide

theorem coprime_105_of_prime_gt_420 {p : Nat} (hp : IsPrime p) (hp_gt : 420 < p) :
    Nat.gcd 105 p = 1 :=
  prime_dvd_of_prime_gt hp (by omega) (by omega)

theorem coprime_105p_of_le_130 {p s : Nat} (hp : IsPrime p) (hp_gt : 420 < p)
    (hs_pos : 1 ≤ s) (hs_le : s ≤ 130) (hs_105 : Nat.gcd s 105 = 1) :
    Nat.gcd s (105 * p) = 1 := by
  have hs_p : Nat.gcd s p = 1 := prime_dvd_of_prime_gt hp (by omega) hs_pos
  exact Nat.Coprime.mul_right hs_105 hs_p

/-- **Theorem 1A (d = 1 CRT Upgrade)**:
    For any prime `p > 420` with `d = gcd(12, ord_p(2)) = 1`, if `[1, 130] ⊆ C`, then `11, 13 ∈ H`. -/
theorem crt_d1_upgrade_11_13 {p m : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hp_gt : 420 < p)
    (hg : ValidColoring (105 * p) g)
    (hclean130 : ∀ s, 1 ≤ s → s ≤ 130 → Nat.gcd s (105 * p) = 1 → InCleanClosure (105 * p) g s)
    (hm_pow : 2 ^ m % p = 1) (hm_cop : Nat.gcd 12 m = 1) :
    IsStabilizer (105 * p) g 11 ∧ IsStabilizer (105 * p) g 13 := by
  have h2_clean : InCleanClosure (105 * p) g 2 :=
    hclean130 2 (by omega) (by omega) (coprime_105p_of_le_130 hp hp_gt (by omega) (by omega) (by decide))
  have h2_stab : IsStabilizer (105 * p) g 2 := two_isStabilizer_of_clean hg h2_clean
  have h2K : InKernel105 p g 2 := two_inKernel105_of_d1 h2_stab hm_pow hm_cop
  have hgap : CosetGapBound (InKernel105 p g) 28 :=
    cosetGapBound_of_table (sub2_in_kernel (by omega) h2K)
      (fun _ _ => inKernel105_mul) (hasInv_of_check inv_sub2_ok) tab_sub2_ok
  have hcov : HasCoveringRadius (105 * p) g (28 * p - 1) :=
    crt_coveringRadius_of_gapBound (by omega) (coprime_105_of_prime_gt_420 hp hp_gt)
      (by omega) (fun _ h => h) hgap
  have h11_clean : InCleanClosure (105 * p) g 11 :=
    hclean130 11 (by omega) (by omega) (coprime_105p_of_le_130 hp hp_gt (by omega) (by omega) (by decide))
  have h13_clean : InCleanClosure (105 * p) g 13 :=
    hclean130 13 (by omega) (by omega) (coprime_105p_of_le_130 hp hp_gt (by omega) (by omega) (by decide))
  refine ⟨?_, ?_⟩
  · exact isStabilizer_of_clean_mul_cover hg hcov h11_clean (by omega) (by omega)
  · exact isStabilizer_of_clean_mul_cover hg hcov h13_clean (by omega) (by omega)

/-- **Theorem 1B (d = 2 Paired-Coset Breakthrough)**:
    For any prime `p > 420` with `d = gcd(12, ord_p(2)) = 2`, if `[1, 130] ⊆ C`, then `11, 13 ∈ H`. -/
theorem crt_d2_upgrade_11_13 {p m : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hp_gt : 420 < p)
    (hg : ValidColoring (105 * p) g)
    (hclean130 : ∀ s, 1 ≤ s → s ≤ 130 → Nat.gcd s (105 * p) = 1 → InCleanClosure (105 * p) g s)
    (hm_pow : 4 ^ m % p = 1) (hm_cop : Nat.gcd 6 m = 1) :
    IsStabilizer (105 * p) g 11 ∧ IsStabilizer (105 * p) g 13 := by
  have h2_clean : InCleanClosure (105 * p) g 2 :=
    hclean130 2 (by omega) (by omega) (coprime_105p_of_le_130 hp hp_gt (by omega) (by omega) (by decide))
  have h2_stab : IsStabilizer (105 * p) g 2 := two_isStabilizer_of_clean hg h2_clean
  have h4K : InKernel105 p g 4 := four_inKernel105_of_d2 h2_stab hm_pow hm_cop
  have hgap : PairedCosetGapBound (InKernel105 p g) 30 :=
    pairedCosetGapBound_of_table (sub4_in_kernel (by omega) h4K)
      (fun _ _ => inKernel105_mul) (hasInv_of_check inv_sub4_ok) tab_sub4_paired_ok
  have hcov : HasCoveringRadius (105 * p) g (30 * p - 1) :=
    crt_coveringRadius_of_pairedGapBound (by omega) (coprime_105_of_prime_gt_420 hp hp_gt)
      (by omega) h2_stab (fun _ h => h) hgap
  have h11_clean : InCleanClosure (105 * p) g 11 :=
    hclean130 11 (by omega) (by omega) (coprime_105p_of_le_130 hp hp_gt (by omega) (by omega) (by decide))
  have h13_clean : InCleanClosure (105 * p) g 13 :=
    hclean130 13 (by omega) (by omega) (coprime_105p_of_le_130 hp hp_gt (by omega) (by omega) (by decide))
  refine ⟨?_, ?_⟩
  · exact isStabilizer_of_clean_mul_cover hg hcov h11_clean (by omega) (by omega)
  · exact isStabilizer_of_clean_mul_cover hg hcov h13_clean (by omega) (by omega)

theorem odd_qr_lifts_to_kernel {p r s : Nat} {g : Nat → Bool}
    (hp_ge : 2 ≤ p)
    (h2K : InKernel105 p g 2)
    (hs_stab : IsStabilizer (105 * p) g s)
    (hr_odd : r % 2 = 1)
    (hs_qr : s ^ r % p = 1)
    (hs2_in_sub2 : ∃ j, (s * s) % 105 = 2 ^ j % 105) :
    InKernel105 p g (s % 105) := by
  obtain ⟨j, hj⟩ := hs2_in_sub2
  have hsr_K : InKernel105 p g (s ^ r) :=
    ⟨s ^ r, isStabilizer_pow hs_stab r, rfl, hs_qr⟩
  let t := r / 2
  have hr_eq : r = 2 * t + 1 := by omega
  have hsr_mod : s ^ r % 105 = (s * (2 ^ (j * t))) % 105 := by
    rw [hr_eq, Nat.pow_succ, Nat.mul_comm _ s]
    rw [Nat.mul_mod, pow_mod_mul_eq 2 t, show s ^ 2 = s * s by rw [Nat.pow_succ, Nat.pow_one],
        hj, ← pow_mod_mul_eq j t, ← Nat.mul_mod]
  let e := 12 - (j * t) % 12
  have h2e_K : InKernel105 p g (2 ^ e) := inKernel105_pow hp_ge h2K e
  have hprod_K : InKernel105 p g ((s ^ r * 2 ^ e) % 105) := inKernel105_mul hsr_K h2e_K
  apply inKernel105_mod _ hprod_K
  rw [Nat.mod_mod, Nat.mul_mod, hsr_mod, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_add]
  have h2_12 : 2 ^ 12 % 105 = 1 := by decide
  have hmod12 : (j * t + e) % 12 = 0 := by
    have hlt : (j * t) % 12 < 12 := Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod (j * t) 12
    have : j * t + e = 12 * ((j * t) / 12 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]
  rw [Nat.mul_mod s, pow_mod_of_pow_eq_one (by omega) h2_12 (j * t + e), hmod12,
      Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < 105), Nat.mul_one, Nat.mod_mod]

/-- **Theorem 1C (d = 1 ∧ p ≡ 3 (mod 4) Upgrade to 17, 19 ∈ H)**:
    Covers all Mersenne primes `p = 2^q - 1 > 420`. -/
theorem crt_d1_p3mod4_upgrade_17_19 {p m : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hp_gt : 420 < p) (hp3 : p % 4 = 3)
    (hg : ValidColoring (105 * p) g)
    (hclean130 : ∀ s, 1 ≤ s → s ≤ 130 → Nat.gcd s (105 * p) = 1 → InCleanClosure (105 * p) g s)
    (hm_pow : 2 ^ m % p = 1) (hm_cop : Nat.gcd 12 m = 1) :
    IsStabilizer (105 * p) g 17 ∧ IsStabilizer (105 * p) g 19 := by
  have ⟨h11_stab, h13_stab⟩ := crt_d1_upgrade_11_13 hp hp_gt hg hclean130 hm_pow hm_cop
  have h143_stab : IsStabilizer (105 * p) g 143 := by
    have : (143 : Nat) = 11 * 13 := rfl
    rw [this]; exact isStabilizer_mul h11_stab h13_stab
  have h2_clean : InCleanClosure (105 * p) g 2 :=
    hclean130 2 (by omega) (by omega) (coprime_105p_of_le_130 hp hp_gt (by omega) (by omega) (by decide))
  have h2_stab : IsStabilizer (105 * p) g 2 := two_isStabilizer_of_clean hg h2_clean
  have h2K : InKernel105 p g 2 := two_inKernel105_of_d1 h2_stab hm_pow hm_cop
  have hr_odd : ((p - 1) / 2) % 2 = 1 := by omega
  have hcov22 : HasCoveringRadius (105 * p) g (22 * p - 1) := by
    have hcov_mono : ∀ G, G ≤ 22 → HasCoveringRadius (105 * p) g (G * p - 1) →
        HasCoveringRadius (105 * p) g (22 * p - 1) := by
      intro G hGle hcov a ha
      obtain ⟨h, hh, hpos, hle⟩ := hcov a ha
      refine ⟨h, hh, hpos, ?_⟩
      have : G * p ≤ 22 * p := Nat.mul_le_mul_right p hGle
      omega
    rcases qr_among_11_13_143 hp (by omega) with h11_qr | h13_qr | h143_qr
    · have h11K : InKernel105 p g 11 :=
        odd_qr_lifts_to_kernel (by omega) h2K h11_stab hr_odd h11_qr ⟨4, by decide⟩
      have hgap : CosetGapBound (InKernel105 p g) 14 :=
        cosetGapBound_of_table (sub2_ext_in_kernel (by omega) h2K h11K sub2_11_gen_ok)
          (fun _ _ => inKernel105_mul) (hasInv_of_check inv_sub2_11_ok) tab_sub2_11_ok
      exact hcov_mono 14 (by omega)
        (crt_coveringRadius_of_gapBound (by omega) (coprime_105_of_prime_gt_420 hp hp_gt)
          (by omega) (fun _ h => h) hgap)
    · have h13K : InKernel105 p g 13 :=
        odd_qr_lifts_to_kernel (by omega) h2K h13_stab hr_odd h13_qr ⟨6, by decide⟩
      have hgap : CosetGapBound (InKernel105 p g) 22 :=
        cosetGapBound_of_table (sub2_ext_in_kernel (by omega) h2K h13K sub2_13_gen_ok)
          (fun _ _ => inKernel105_mul) (hasInv_of_check inv_sub2_13_ok) tab_sub2_13_ok
      exact crt_coveringRadius_of_gapBound (by omega) (coprime_105_of_prime_gt_420 hp hp_gt)
        (by omega) (fun _ h => h) hgap
    · have h38K : InKernel105 p g 38 :=
        odd_qr_lifts_to_kernel (by omega) h2K h143_stab hr_odd h143_qr ⟨10, by decide⟩
      have hgap : CosetGapBound (InKernel105 p g) 12 :=
        cosetGapBound_of_table (sub2_ext_in_kernel (by omega) h2K h38K sub2_38_gen_ok)
          (fun _ _ => inKernel105_mul) (hasInv_of_check inv_sub2_38_ok) tab_sub2_38_ok
      exact hcov_mono 12 (by omega)
        (crt_coveringRadius_of_gapBound (by omega) (coprime_105_of_prime_gt_420 hp hp_gt)
          (by omega) (fun _ h => h) hgap)
  have h17_clean : InCleanClosure (105 * p) g 17 :=
    hclean130 17 (by omega) (by omega) (coprime_105p_of_le_130 hp hp_gt (by omega) (by omega) (by decide))
  have h19_clean : InCleanClosure (105 * p) g 19 :=
    hclean130 19 (by omega) (by omega) (coprime_105p_of_le_130 hp hp_gt (by omega) (by omega) (by decide))
  refine ⟨?_, ?_⟩
  · exact isStabilizer_of_clean_mul_cover hg hcov22 h17_clean (by omega) (by omega)
  · exact isStabilizer_of_clean_mul_cover hg hcov22 h19_clean (by omega) (by omega)

/-- **Theorem 1D (Full Kernel Upgrade to `[1, 83] ⊆ H`)**:
    If `ker(H → (Z/pZ)*) = (Z/105Z)*`, then `M(H) ≤ 5p - 1` and all coprime `s ∈ [1, 83]` are in `H`. -/
theorem crt_fullKernel_upgrade_83 {p : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hp_gt : 420 < p)
    (hg : ValidColoring (105 * p) g)
    (hclean130 : ∀ s, 1 ≤ s → s ≤ 130 → Nat.gcd s (105 * p) = 1 → InCleanClosure (105 * p) g s)
    (hfull : ∀ r, Nat.gcd r 105 = 1 → InKernel105 p g r) :
    ∀ s, 1 ≤ s → s ≤ 83 → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) g s := by
  have hsub_cop : subFull.all (fun r => Nat.gcd r 105 == 1) = true := by decide
  have hsub_in_K : ∀ r ∈ subFull, InKernel105 p g r := by
    rw [List.all_eq_true] at hsub_cop
    intro r hr
    exact hfull r (beq_iff_eq.mp (hsub_cop r hr))
  have hgap : CosetGapBound (InKernel105 p g) 5 :=
    cosetGapBound_of_table hsub_in_K
      (fun _ _ => inKernel105_mul) (hasInv_of_check inv_subFull_ok) tab_subFull_ok
  have hcov : HasCoveringRadius (105 * p) g (5 * p - 1) :=
    crt_coveringRadius_of_gapBound (by omega) (coprime_105_of_prime_gt_420 hp hp_gt)
      (by omega) (fun _ h => h) hgap
  intro s hs_pos hs_le hs_cop
  have hs_clean : InCleanClosure (105 * p) g s := hclean130 s hs_pos (by omega) hs_cop
  have hmul : s * (5 * p - 1) ≤ 83 * (5 * p - 1) := Nat.mul_le_mul_right (5 * p - 1) hs_le
  exact isStabilizer_of_clean_mul_cover hg hcov hs_clean hs_pos (by omega)

/-! =========================================================================
    SECTION 6: BLOCK 2 — 5-LINE INVOLUTION PIGEONHOLE & ω(u) ≤ 5 EXCLUSION
    ========================================================================= -/

def count1 (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count1 P n + if P (n + 1) then 1 else 0

def phiU (u N : Nat) : Nat :=
  count1 (fun x => Nat.gcd x u == 1) N

theorem count1_le (P Q : Nat → Bool) (h : ∀ x, 1 ≤ x → P x = true → Q x = true) :
    ∀ N, count1 P N ≤ count1 Q N
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show count1 P n + (if P (n + 1) then 1 else 0) ≤ count1 Q n + (if Q (n + 1) then 1 else 0)
    have ih := count1_le P Q h n
    cases hp : P (n + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    · have hq := h (n + 1) (by omega) hp
      rw [hq]; simp only [↓reduceIte]; omega

theorem count1_disjoint_add_le (P Q : Nat → Bool)
    (hdisj : ∀ x, 1 ≤ x → x ≤ N → ¬(P x = true ∧ Q x = true)) :
    ∀ M, M ≤ N → count1 P M + count1 Q M ≤ M
  | 0, _ => Nat.le_refl 0
  | m + 1, hm => by
    show (count1 P m + if P (m + 1) then 1 else 0) + (count1 Q m + if Q (m + 1) then 1 else 0) ≤ m + 1
    have ih := count1_disjoint_add_le P Q hdisj m (by omega)
    have hnot := hdisj (m + 1) (by omega) hm
    cases hp : P (m + 1) <;> cases hq : Q (m + 1)
    · simp; omega
    · simp; omega
    · simp; omega
    · exact absurd ⟨hp, hq⟩ hnot

theorem count1_eq_of_involution (N : Nat) (f : Nat → Nat) (P : Nat → Bool)
    (hf_range : ∀ x, 1 ≤ x → x ≤ N → 1 ≤ f x ∧ f x ≤ N)
    (hf_inv : ∀ x, 1 ≤ x → x ≤ N → f (f x) = x) :
    count1 (fun x => P (f x)) N = count1 P N := by
  have hcount_eq_filter : ∀ (Q : Nat → Bool) (M : Nat),
      count1 Q M = ((List.range M).map (· + 1) |>.filter Q).length := by
    intro Q M
    induction M with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.filter_append, List.length_append]
      show count1 Q m + (if Q (m + 1) then 1 else 0) = _
      rw [ih]
      simp only [List.map_cons, List.map_nil]
      cases hq : Q (m + 1) <;> simp [hq]
  rw [hcount_eq_filter, hcount_eq_filter]
  have hnodup_range : ∀ M, ((List.range M).map (· + 1)).Nodup := by
    intro M
    induction M with
    | zero => exact List.nodup_nil
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨ih, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy => ?_⟩
      rw [List.mem_singleton] at hy
      rw [List.mem_map] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [List.mem_range] at hk
      omega
  have hmem_range1 : ∀ x, x ∈ (List.range N).map (· + 1) ↔ 1 ≤ x ∧ x ≤ N := by
    intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; rw [List.mem_range] at hk; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩
  have hsub_len : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro l2 hnd hsub
      rw [List.nodup_cons] at hnd
      have ha_mem : a ∈ l2 := hsub a (List.mem_cons_self ..)
      have hlen_erase : (l2.erase a).length + 1 = l2.length := by
        have := List.length_erase_of_mem ha_mem
        have hpos : 0 < l2.length := List.length_pos_of_mem ha_mem
        omega
      have ht_sub : ∀ x ∈ t, x ∈ l2.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
      have hih := ih (l2.erase a) hnd.2 ht_sub
      simp only [List.length_cons]
      omega
  have hinj_nodup : ∀ (l : List Nat), l.Nodup →
      (∀ x ∈ l, 1 ≤ x ∧ x ≤ N) → (l.map f).Nodup := by
    intro l hnd hr
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun x hx => hr x (List.mem_cons_of_mem a hx))⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      have ha_r := hr a (List.mem_cons_self ..)
      have hb_r := hr b (List.mem_cons_of_mem a hb)
      have hab : b = a := by
        have := congrArg f hfb
        rw [hf_inv b hb_r.1 hb_r.2, hf_inv a ha_r.1 ha_r.2] at this
        exact this
      exact hnd.1 (hab ▸ hb)
  have hnodup_filter : ∀ (Q : Nat → Bool) (l : List Nat), l.Nodup → (l.filter Q).Nodup := by
    intro Q l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.filter_cons]
      cases hq : Q a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hnd.2
      · simp only [↓reduceIte]
        rw [List.nodup_cons]
        refine ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩
  let l1 := ((List.range N).map (· + 1)).filter (fun x => P (f x))
  let l2 := ((List.range N).map (· + 1)).filter P
  have hl1_nd : l1.Nodup := hnodup_filter _ _ (hnodup_range N)
  have hl2_nd : l2.Nodup := hnodup_filter _ _ (hnodup_range N)
  have hl1_le : l1.length ≤ l2.length := by
    rw [← List.length_map (f := f)]
    apply hsub_len (l1.map f) l2
    · exact hinj_nodup l1 hl1_nd (fun x hx => (hmem_range1 x).mp (List.mem_filter.mp hx).1)
    · intro y hy
      rw [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hx_mem := List.mem_filter.mp hx
      have hxr := (hmem_range1 x).mp hx_mem.1
      rw [List.mem_filter]
      exact ⟨(hmem_range1 (f x)).mpr (hf_range x hxr.1 hxr.2), hx_mem.2⟩
  have hl2_le : l2.length ≤ l1.length := by
    rw [← List.length_map (f := f)]
    apply hsub_len (l2.map f) l1
    · exact hinj_nodup l2 hl2_nd (fun x hx => (hmem_range1 x).mp (List.mem_filter.mp hx).1)
    · intro y hy
      rw [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hx_mem := List.mem_filter.mp hx
      have hxr := (hmem_range1 x).mp hx_mem.1
      rw [List.mem_filter]
      refine ⟨(hmem_range1 (f x)).mpr (hf_range x hxr.1 hxr.2), ?_⟩
      rw [hf_inv x hxr.1 hxr.2]
      exact hx_mem.2
  exact Nat.le_antisymm hl1_le hl2_le

/-- **Theorem 2A (5-Line Modular Inverse Involution Pigeonhole Theorem)**:
    For any `ValidColoring u g` and minimal dirty prime `P` with `P * P < 3 * u`,
    we have `2 * phiU u (P - 1) ≤ P - 1`. -/
theorem involution_pigeonhole_bound {u P : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g)
    (hP_prime : IsPrime P)
    (hP_cop : Nat.gcd P u = 1)
    (hP_dirty : g (P % u) = false)
    (hP_min : ∀ x, 1 ≤ x → x < P → Nat.gcd x u = 1 → g x = true)
    (hP_sq : P * P < 3 * u) :
    2 * phiU u (P - 1) ≤ P - 1 := by
  have hP_ge : 2 ≤ P := hP_prime.1
  have hu_ge : 3 ≤ u := hg.u_ge_3
  have hP_lt_u : P < u := by
    by_cases h2 : P = 2
    · omega
    · have : 3 * P ≤ P * P := Nat.mul_le_mul_right P (by omega)
      omega
  have hP_g : g P = false := by
    rw [← Nat.mod_eq_of_lt hP_lt_u]; exact hP_dirty
  have hu_mod_pos : 1 ≤ u % P := mod_pos_of_coprime hP_ge (by rw [Nat.gcd_comm]; exact hP_cop)
  have hu_mod_lt : u % P < P := Nat.mod_lt u (by omega)
  let c := P - u % P
  have hc_pos : 1 ≤ c := by omega
  have hc_lt : c < P := by omega
  have hc_cop : Nat.gcd c P = 1 := prime_dvd_of_prime_gt hP_prime hc_lt hc_pos
  let f : Nat → Nat := fun x => (c * x ^ (P - 2)) % P
  have hxf_cong : ∀ x, 1 ≤ x → x ≤ P - 1 → (x * f x + u) % P = 0 := by
    intro x hx1 hx2
    have hx_cop : Nat.gcd x P = 1 := prime_dvd_of_prime_gt hP_prime (by omega) hx1
    have hpow : (x * x ^ (P - 2)) % P = 1 := by
      have : x * x ^ (P - 2) = x ^ (P - 1) := by
        have h1 : P - 1 = (P - 2) + 1 := by omega
        conv => rhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
      rw [this]
      exact fermat_little hP_prime hx_cop
    have h1 : (x * f x) % P = c % P := by
      show (x * ((c * x ^ (P - 2)) % P)) % P = c % P
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_left_comm, Nat.mul_mod c, hpow,
          Nat.mul_one, Nat.mod_mod]
    rw [Nat.add_mod, h1, Nat.mod_eq_of_lt hc_lt]
    have : c + u % P = P := by omega
    rw [this, Nat.mod_self]
  have hf_range : ∀ x, 1 ≤ x → x ≤ P - 1 → 1 ≤ f x ∧ f x ≤ P - 1 := by
    intro x hx1 hx2
    have hx_cop : Nat.gcd x P = 1 := prime_dvd_of_prime_gt hP_prime (by omega) hx1
    have hfx_cop : Nat.gcd (c * x ^ (P - 2)) P = 1 := coprime_mul hc_cop (coprime_pow hx_cop (P - 2))
    have hpos : 1 ≤ f x := mod_pos_of_coprime hP_ge hfx_cop
    have hlt : f x < P := Nat.mod_lt _ (by omega)
    exact ⟨hpos, by omega⟩
  have hf_inv : ∀ x, 1 ≤ x → x ≤ P - 1 → f (f x) = x := by
    intro x hx1 hx2
    have hfx_r := hf_range x hx1 hx2
    have hfx_cop : Nat.gcd (f x) P = 1 := prime_dvd_of_prime_gt hP_prime (by omega) hfx_r.1
    have h1 := hxf_cong x hx1 hx2
    have h2 := hxf_cong (f x) hfx_r.1 hfx_r.2
    have hdiff : (f x * f (f x)) % P = (f x * x) % P := by
      have ha : (f x * f (f x) + u) % P = 0 := h2
      have hb : (f x * x + u) % P = 0 := by rw [Nat.mul_comm]; exact h1
      have hsub : ∀ a b, (a + u) % P = 0 → (b + u) % P = 0 → a % P = b % P := by
        intro a b ha' hb'
        have h1' : (a % P + u % P) % P = 0 := by rw [← Nat.add_mod]; exact ha'
        have h2' : (b % P + u % P) % P = 0 := by rw [← Nat.add_mod]; exact hb'
        have ha_lt : a % P < P := Nat.mod_lt a (by omega)
        have hb_lt : b % P < P := Nat.mod_lt b (by omega)
        have hsum_eq : ∀ z, z < P → (z + u % P) % P = 0 → z + u % P = P := by
          intro z hz hzm
          by_cases hge : P ≤ z + u % P
          · have hd := Nat.div_add_mod (z + u % P) P
            rw [hzm, Nat.add_zero] at hd
            have hq_ge : 1 ≤ (z + u % P) / P := Nat.div_pos hge (by omega)
            have hq_lt : (z + u % P) / P < 2 := Nat.div_lt_of_lt_mul (by omega)
            have hq : (z + u % P) / P = 1 := by omega
            rw [hq, Nat.mul_one] at hd
            exact hd.symm
          · rw [Nat.mod_eq_of_lt (by omega)] at hzm; omega
        have hza := hsum_eq (a % P) ha_lt h1'
        have hzb := hsum_eq (b % P) hb_lt h2'
        omega
      exact hsub _ _ ha hb
    have hmul_inv : ((f x) ^ (P - 2) * (f x * f (f x))) % P = ((f x) ^ (P - 2) * (f x * x)) % P := by
      rw [Nat.mul_mod, hdiff, ← Nat.mul_mod]
    have hpow_fx : ((f x) ^ (P - 2) * f x) % P = 1 := by
      rw [← Nat.pow_succ, show (P - 2).succ = P - 1 by omega]
      exact fermat_little hP_prime hfx_cop
    rw [← Nat.mul_assoc, Nat.mul_mod ((f x) ^ (P - 2) * f x), hpow_fx, Nat.one_mul, Nat.mod_mod] at hmul_inv
    rw [← Nat.mul_assoc, Nat.mul_mod ((f x) ^ (P - 2) * f x), hpow_fx, Nat.one_mul, Nat.mod_mod] at hmul_inv
    have hff_eq : f (f x) = c * f x ^ (P - 2) % P := rfl
    rw [← hff_eq, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : x < P)] at hmul_inv
    exact hmul_inv
  have hdisj : ∀ x, 1 ≤ x → x ≤ P - 1 →
      ¬((Nat.gcd x u == 1) = true ∧ (Nat.gcd (f x) u == 1) = true) := by
    intro x hx1 hx2 ⟨hx_cop_b, hfx_cop_b⟩
    have hx_cop : Nat.gcd x u = 1 := beq_iff_eq.mp hx_cop_b
    have hfx_cop : Nat.gcd (f x) u = 1 := beq_iff_eq.mp hfx_cop_b
    have hfx_r := hf_range x hx1 hx2
    have hgx : g x = true := hP_min x hx1 (by omega) hx_cop
    have hgfx : g (f x) = true := hP_min (f x) hfx_r.1 (by omega) hfx_cop
    have hxy_lt_3u : x * f x < 3 * u := by
      have : x * f x < P * P := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      omega
    have hdiv : P ∣ x * f x + u := Nat.dvd_of_mod_eq_zero (hxf_cong x hx1 hx2)
    obtain ⟨k, hk_eq⟩ := hdiv
    have hk_pos : 1 ≤ k := by
      cases k with
      | zero => simp at hk_eq; omega
      | succ _ => omega
    have hkP_lt : k * P < 4 * u := by
      rw [Nat.mul_comm, ← hk_eq]; omega
    have hkP_cop : Nat.gcd (k * P) u = 1 := by
      rw [Nat.mul_comm, ← hk_eq]
      exact coprime_add_self_right (coprime_mul hx_cop hfx_cop)
    have hk_cop : Nat.gcd k u = 1 := coprime_of_mul_left hkP_cop
    have hg_xy : g (x * f x) = true := by
      rw [hg.mul_clean x (f x) hx1 hfx_r.1 hx_cop hfx_cop (by omega), hgx, hgfx]; rfl
    have hg_xyu : g (x * f x + u) = true := by
      have hxy_pos : 1 ≤ x * f x := Nat.mul_pos hx1 hfx_r.1
      rw [hg.period_u (x * f x) hxy_pos hxy_lt_3u, hg_xy]
    have hg_kP : g (k * P) = false := by
      rw [hg.mul_clean k P hk_pos (by omega) hk_cop hP_cop hkP_lt, hP_g, Bool.and_false]
    rw [Nat.mul_comm, ← hk_eq] at hg_kP
    rw [hg_xyu] at hg_kP
    exact Bool.noConfusion hg_kP
  have hsum := count1_disjoint_add_le
    (fun x => Nat.gcd x u == 1) (fun x => Nat.gcd (f x) u == 1)
    hdisj (P - 1) (Nat.le_refl _)
  have heq := count1_eq_of_involution (P - 1) f (fun x => Nat.gcd x u == 1) hf_range hf_inv
  unfold phiU
  omega

/-! --- Recursive Exact Inclusion-Exclusion (Simultaneous Upper & Lower Bounds) --- -/

def notDivAny (ps : List Nat) (x : Nat) : Bool :=
  ps.all (fun q => x % q != 0)

def phiList (ps : List Nat) (N : Nat) : Nat :=
  count1 (notDivAny ps) N

def prodList : List Nat → Nat
  | [] => 1
  | q :: ps => q * prodList ps

def phiProd : List Nat → Nat
  | [] => 1
  | q :: ps => (q - 1) * phiProd ps

def posCnt : List Nat → Nat
  | [] => 1
  | _ :: ps => posCnt ps + negCnt ps
where
  negCnt : List Nat → Nat
  | [] => 0
  | _ :: ps => negCnt ps + posCnt ps

theorem prodList_pos : ∀ ps, (∀ q ∈ ps, 1 ≤ q) → 1 ≤ prodList ps
  | [], _ => Nat.le_refl 1
  | q :: ps, h => by
    unfold prodList
    exact Nat.mul_pos (h q (List.mem_cons_self ..)) (prodList_pos ps (fun r hr => h r (List.mem_cons_of_mem q hr)))

theorem phiProd_le_prodList : ∀ ps, phiProd ps ≤ prodList ps
  | [] => Nat.le_refl 1
  | q :: ps => by
    unfold phiProd prodList
    exact Nat.mul_le_mul (by omega) (phiProd_le_prodList ps)

theorem posCnt_pos : ∀ ps, 1 ≤ posCnt ps
  | [] => Nat.le_refl 1
  | _ :: ps => by
    unfold posCnt
    have := posCnt_pos ps
    omega

theorem phiList_cons (q : Nat) (ps : List Nat)
    (hq_pos : 1 ≤ q)
    (hcop : ∀ r ∈ ps, Nat.gcd q r = 1) :
    ∀ N, phiList (q :: ps) N + phiList ps (N / q) = phiList ps N := by
  intro N
  induction N with
  | zero =>
    unfold phiList count1
    rw [Nat.zero_div]; rfl
  | succ n ih =>
    have hnotdiv_cons : notDivAny (q :: ps) (n + 1) = ((n + 1) % q != 0 && notDivAny ps (n + 1)) := rfl
    have hstep_l : phiList (q :: ps) (n + 1) =
        phiList (q :: ps) n + if notDivAny (q :: ps) (n + 1) then 1 else 0 := rfl
    have hstep_r : phiList ps (n + 1) =
        phiList ps n + if notDivAny ps (n + 1) then 1 else 0 := rfl
    rw [hstep_l, hstep_r, hnotdiv_cons]
    by_cases hdvd : (n + 1) % q = 0
    · have hdiv_step : (n + 1) / q = n / q + 1 := by
        have h1 := Nat.div_add_mod (n + 1) q
        rw [hdvd, Nat.add_zero] at h1
        have hpos : 1 ≤ (n + 1) / q := by
          cases hq' : (n + 1) / q with
          | zero => rw [hq', Nat.mul_zero] at h1; omega
          | succ _ => omega
        have hn_eq : n = q * ((n + 1) / q - 1) + (q - 1) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : q ≤ q * ((n + 1) / q) := Nat.le_mul_of_pos_right q hpos
          omega
        have hndiv : n / q = (n + 1) / q - 1 := by
          calc
            n / q = (q * ((n + 1) / q - 1) + (q - 1)) / q := by conv => lhs; rw [hn_eq]
            _ = ((n + 1) / q - 1) + (q - 1) / q := by
              rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < q), Nat.add_comm]
            _ = (n + 1) / q - 1 := by rw [Nat.div_eq_of_lt (by omega : q - 1 < q), Nat.add_zero]
        omega
      rw [hdiv_step]
      have hstep_q : phiList ps (n / q + 1) =
          phiList ps (n / q) + if notDivAny ps (n / q + 1) then 1 else 0 := rfl
      rw [hstep_q]
      simp only [hdvd, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have heq_pred : notDivAny ps (n / q + 1) = notDivAny ps (n + 1) := by
        have hmul : q * (n / q + 1) = n + 1 := by
          have := Nat.div_add_mod (n + 1) q
          rw [hdiv_step, hdvd, Nat.add_zero] at this
          exact this
        unfold notDivAny
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, bne_iff_ne, ne_eq]
        constructor
        · intro h r hr hdiv_r
          have hr_dvd : r ∣ q * (n / q + 1) := by rw [hmul]; exact Nat.dvd_of_mod_eq_zero hdiv_r
          have hrcop : Nat.Coprime r q := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop r hr
          have hr_dvd2 : r ∣ (n / q + 1) := hrcop.dvd_of_dvd_mul_left hr_dvd
          exact h r hr (Nat.mod_eq_zero_of_dvd hr_dvd2)
        · intro h r hr hdiv_r
          have hr_dvd : r ∣ (n / q + 1) := Nat.dvd_of_mod_eq_zero hdiv_r
          have hr_dvd2 : r ∣ n + 1 := by rw [← hmul]; exact Nat.dvd_mul_left_of_dvd hr_dvd q
          exact h r hr (Nat.mod_eq_zero_of_dvd hr_dvd2)
      rw [heq_pred]
      omega
    · have hdiv_same : (n + 1) / q = n / q := by
        have h1 := Nat.div_add_mod n q
        have hlt : n % q < q := Nat.mod_lt n (by omega)
        have hne : n % q + 1 ≠ q := by
          intro heq
          have : n + 1 = q * (n / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          have : (n + 1) % q = 0 := by rw [this, Nat.mul_mod_right]
          exact hdvd this
        have hn1 : n + 1 = q * (n / q) + (n % q + 1) := by omega
        calc
          (n + 1) / q = (q * (n / q) + (n % q + 1)) / q := by rw [hn1]
          _ = n / q + (n % q + 1) / q := by
            rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < q), Nat.add_comm]
          _ = n / q := by rw [Nat.div_eq_of_lt (by omega : n % q + 1 < q), Nat.add_zero]
      rw [hdiv_same]
      have hne_b : ((n + 1) % q != 0) = true := bne_iff_ne.mpr hdvd
      rw [hne_b, Bool.true_and]
      omega

theorem phiList_ie_bounds : ∀ (ps : List Nat),
    (∀ q ∈ ps, 2 ≤ q) →
    (ps.Pairwise fun a b => Nat.gcd a b = 1) →
    ∀ N,
      (N * phiProd ps ≤ prodList ps * (phiList ps N + (posCnt ps - 1))) ∧
      (2 ≤ ps.length → N * phiProd ps < prodList ps * (phiList ps N + (posCnt ps - 1))) ∧
      (prodList ps * phiList ps N ≤ N * phiProd ps + posCnt.negCnt ps * prodList ps) ∧
      (1 ≤ ps.length → prodList ps * phiList ps N < N * phiProd ps + posCnt.negCnt ps * prodList ps)
  | [], _, _, N => by
    have hcount_all : ∀ M, count1 (fun _ => true) M = M := by
      intro M; induction M with | zero => rfl | succ m ih => unfold count1; simp [ih]
    unfold phiList notDivAny prodList phiProd posCnt posCnt.negCnt
    simp [hcount_all]
  | q :: ps, hge2, hpw, N => by
    rw [List.pairwise_cons] at hpw
    have hq2 : 2 ≤ q := hge2 q (List.mem_cons_self ..)
    have hps2 : ∀ r ∈ ps, 2 ≤ r := fun r hr => hge2 r (List.mem_cons_of_mem q hr)
    have hP_pos : 1 ≤ prodList ps := prodList_pos ps (fun r hr => by have := hps2 r hr; omega)
    have hPhi_le : phiProd ps ≤ prodList ps := phiProd_le_prodList ps
    have hpos_ge1 : 1 ≤ posCnt ps := posCnt_pos ps
    have hstep := phiList_cons q ps (by omega) hpw.1 N
    have ihN := phiList_ie_bounds ps hps2 hpw.2 N
    have ihQ := phiList_ie_bounds ps hps2 hpw.2 (N / q)
    let P := prodList ps
    let Φ := phiProd ps
    let cP := posCnt ps
    let cN := posCnt.negCnt ps
    have hq_div_le : q * (N / q) ≤ N := Nat.mul_div_le N q
    have hq_div_ge : N ≤ q * (N / q) + (q - 1) := by
      have := Nat.div_add_mod N q
      have := Nat.mod_lt N (by omega : 0 < q)
      omega
    have hmul_step : q * P * phiList (q :: ps) N + q * (P * phiList ps (N / q)) = q * (P * phiList ps N) := by
      have h1 : q * P * (phiList (q :: ps) N + phiList ps (N / q)) = q * P * phiList ps N := by
        rw [hstep]
      rw [Nat.mul_add] at h1
      simpa [Nat.mul_assoc] using h1
    have hP_cons : prodList (q :: ps) = q * P := rfl
    have hPhi_cons : phiProd (q :: ps) = (q - 1) * Φ := rfl
    have hcP_cons : posCnt (q :: ps) - 1 = (cP - 1) + cN := by
      show (cP + cN) - 1 = (cP - 1) + cN
      omega
    have hcN_cons : posCnt.negCnt (q :: ps) = cN + cP := rfl
    rw [hP_cons, hPhi_cons, hcP_cons, hcN_cons]
    have hN_phi : N * ((q - 1) * Φ) + N * Φ = q * (N * Φ) := by
      have h1 : N * ((q - 1) * Φ) = (q - 1) * (N * Φ) := by ac_rfl
      rw [h1]
      have h2 : (q - 1) * (N * Φ) + N * Φ = ((q - 1) + 1) * (N * Φ) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h2, show q - 1 + 1 = q by omega]
    have hdiv_phi_le : q * ((N / q) * Φ) ≤ N * Φ := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right Φ hq_div_le
    have hdiv_phi_ge : N * Φ < q * ((N / q) * Φ) + q * P := by
      have h1 : N * Φ ≤ (q * (N / q) + (q - 1)) * Φ := Nat.mul_le_mul_right Φ hq_div_ge
      rw [Nat.add_mul, Nat.mul_assoc] at h1
      have h2 : (q - 1) * Φ < q * P := by
        have ha : (q - 1) * Φ ≤ (q - 1) * P := Nat.mul_le_mul_left (q - 1) hPhi_le
        have hb : (q - 1) * P + P = q * P := by
          have : (q - 1 + 1) * P = q * P := by rw [show q - 1 + 1 = q by omega]
          rw [Nat.add_mul, Nat.one_mul] at this
          exact this
        omega
      omega
    have hq_ihN_lo : q * (N * Φ) ≤ q * (P * (phiList ps N + (cP - 1))) :=
      Nat.mul_le_mul_left q ihN.1
    have hq_ihN_hi : q * (P * phiList ps N) ≤ q * (N * Φ + cN * P) :=
      Nat.mul_le_mul_left q ihN.2.2.1
    have hq_ihQ_lo : q * ((N / q) * Φ) ≤ q * (P * (phiList ps (N / q) + (cP - 1))) :=
      Nat.mul_le_mul_left q ihQ.1
    have hq_ihQ_hi : q * (P * phiList ps (N / q)) ≤ q * ((N / q) * Φ + cN * P) :=
      Nat.mul_le_mul_left q ihQ.2.2.1
    have hexp1 : q * P * (phiList (q :: ps) N + (cP - 1 + cN)) =
        q * P * phiList (q :: ps) N + q * (P * (cP - 1)) + q * (cN * P) := by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc]
      have h1 : q * P * (cP - 1) = q * (P * (cP - 1)) := by ac_rfl
      have h2 : q * P * cN = q * (cN * P) := by ac_rfl
      rw [h1, h2]
    have hexp2 : q * (P * (phiList ps N + (cP - 1))) =
        q * (P * phiList ps N) + q * (P * (cP - 1)) := by
      rw [Nat.mul_add P, Nat.mul_add]
    have hexp3 : q * ((N / q) * Φ + cN * P) = q * ((N / q) * Φ) + q * (cN * P) := Nat.mul_add ..
    have hexp4 : q * (N * Φ + cN * P) = q * (N * Φ) + q * (cN * P) := Nat.mul_add ..
    have hexp5 : q * (P * (phiList ps (N / q) + (cP - 1))) =
        q * (P * phiList ps (N / q)) + q * (P * (cP - 1)) := by
      rw [Nat.mul_add P, Nat.mul_add]
    have hexp6 : (cN + cP) * (q * P) = q * (cN * P) + q * (P * (cP - 1)) + q * P := by
      have hcP_eq : cP = (cP - 1) + 1 := by omega
      rw [Nat.add_mul]
      conv => lhs; arg 2; rw [hcP_eq, Nat.add_mul, Nat.one_mul]
      have h1 : cN * (q * P) = q * (cN * P) := by ac_rfl
      have h2 : (cP - 1) * (q * P) = q * (P * (cP - 1)) := by ac_rfl
      rw [h1, h2, ← Nat.add_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hexp1]; rw [hexp2] at hq_ihN_lo; rw [hexp3] at hq_ihQ_hi
      omega
    · intro hlen
      have hps_len : 1 ≤ ps.length := by simp at hlen; omega
      have hq_ihQ_hi_lt : q * (P * phiList ps (N / q)) < q * ((N / q) * Φ + cN * P) :=
        Nat.mul_lt_mul_of_pos_left (ihQ.2.2.2 hps_len) (by omega)
      rw [hexp1]; rw [hexp2] at hq_ihN_lo; rw [hexp3] at hq_ihQ_hi_lt
      omega
    · rw [hexp6]; rw [hexp4] at hq_ihN_hi; rw [hexp5] at hq_ihQ_lo
      omega
    · intro _
      rw [hexp6]; rw [hexp4] at hq_ihN_hi; rw [hexp5] at hq_ihQ_lo
      omega

theorem phi_ratio_ge_5primes {q1 q2 q3 q4 q5 : Nat}
    (h1 : 5 ≤ q1) (h2 : 7 ≤ q2) (h3 : 11 ≤ q3) (h4 : 13 ≤ q4) (h5 : 17 ≤ q5) :
    9216 * (q1 * q2 * q3 * q4 * q5) ≤
      17017 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1)) := by
  have step : ∀ a b, a ≤ b → 1 ≤ a → (a - 1) * b ≤ a * (b - 1) := by
    intro a b hab ha
    have : (a - 1) * b + b = a * b := by
      have : (a - 1 + 1) * b = a * b := by rw [show a - 1 + 1 = a by omega]
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have : a * (b - 1) + a = a * b := by
      have : a * (b - 1 + 1) = a * b := by rw [show b - 1 + 1 = b by omega]
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    omega
  have m1 := step 5 q1 h1 (by omega)
  have m2 := step 7 q2 h2 (by omega)
  have m3 := step 11 q3 h3 (by omega)
  have m4 := step 13 q4 h4 (by omega)
  have m5 := step 17 q5 h5 (by omega)
  have c1 := Nat.mul_le_mul m1 m2
  have c2 := Nat.mul_le_mul c1 m3
  have c3 := Nat.mul_le_mul c2 m4
  have c4 := Nat.mul_le_mul c3 m5
  have hlhs : 4 * q1 * (6 * q2) * (10 * q3) * (12 * q4) * (16 * q5) =
      5 * (9216 * (q1 * q2 * q3 * q4 * q5)) := by
    have hnum : 4 * (6 * (10 * (12 * 16))) = 5 * 9216 := rfl
    calc
      4 * q1 * (6 * q2) * (10 * q3) * (12 * q4) * (16 * q5)
        = (4 * (6 * (10 * (12 * 16)))) * (q1 * q2 * q3 * q4 * q5) := by ac_rfl
      _ = (5 * 9216) * (q1 * q2 * q3 * q4 * q5) := by rw [hnum]
      _ = 5 * (9216 * (q1 * q2 * q3 * q4 * q5)) := by ac_rfl
  have hrhs : 5 * (q1 - 1) * (7 * (q2 - 1)) * (11 * (q3 - 1)) * (13 * (q4 - 1)) * (17 * (q5 - 1)) =
      5 * (17017 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1))) := by
    have hnum : 7 * (11 * (13 * 17)) = 17017 := rfl
    calc
      5 * (q1 - 1) * (7 * (q2 - 1)) * (11 * (q3 - 1)) * (13 * (q4 - 1)) * (17 * (q5 - 1))
        = 5 * ((7 * (11 * (13 * 17))) * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1))) := by ac_rfl
      _ = 5 * (17017 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1))) := by rw [hnum]
  rw [hlhs, hrhs] at c4
  exact Nat.le_of_mul_le_mul_left c4 (by omega)

theorem phiList_le_phiU {u : Nat} {ps : List Nat}
    (hcover : ∀ x, (∀ q ∈ ps, ¬ q ∣ x) → Nat.gcd x u = 1) (N : Nat) :
    phiList ps N ≤ phiU u N := by
  unfold phiList phiU
  apply count1_le
  intro x _ hx
  unfold notDivAny at hx
  rw [List.all_eq_true] at hx
  apply beq_iff_eq.mpr
  apply hcover x
  intro q hq hdvd
  have h1 := hx q hq
  rw [bne_iff_ne] at h1
  exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

/-- **Theorem 2B (Explicit Pigeonhole Exclusion for `ω(u) ≤ 5, 3 ∤ u`)**:
    For any odd `u ≥ 3` whose prime factors are covered by 5 pairwise-coprime integers
    `q1 ≥ 5, q2 ≥ 7, q3 ≥ 11, q4 ≥ 13, q5 ≥ 17`, NO minimal dirty prime `P` can lie in `[362, √(3u))`. -/
theorem omega5_pigeonhole_exclusion {u P q1 q2 q3 q4 q5 : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g)
    (h1 : 5 ≤ q1) (h2 : 7 ≤ q2) (h3 : 11 ≤ q3) (h4 : 13 ≤ q4) (h5 : 17 ≤ q5)
    (hpw : ([q1, q2, q3, q4, q5] : List Nat).Pairwise fun a b => Nat.gcd a b = 1)
    (hcover : ∀ x, (∀ q ∈ ([q1, q2, q3, q4, q5] : List Nat), ¬ q ∣ x) → Nat.gcd x u = 1)
    (hP_prime : IsPrime P)
    (hP_cop : Nat.gcd P u = 1)
    (hP_dirty : g (P % u) = false)
    (hP_min : ∀ x, 1 ≤ x → x < P → Nat.gcd x u = 1 → g x = true)
    (hP_ge : 362 ≤ P)
    (hP_sq : P * P < 3 * u) :
    False := by
  have hpig : 2 * phiU u (P - 1) ≤ P - 1 :=
    involution_pigeonhole_bound hg hP_prime hP_cop hP_dirty hP_min hP_sq
  have hphi_le : phiList [q1, q2, q3, q4, q5] (P - 1) ≤ phiU u (P - 1) :=
    phiList_le_phiU hcover (P - 1)
  have hie := (phiList_ie_bounds [q1, q2, q3, q4, q5]
    (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> omega)
    hpw (P - 1)).2.1 (by simp)
  have hpos5 : posCnt [q1, q2, q3, q4, q5] - 1 = 15 := by simp [posCnt, posCnt.negCnt]
  rw [hpos5] at hie
  let Q := q1 * q2 * q3 * q4 * q5
  let Φ := (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1)
  have hQ_eq : prodList [q1, q2, q3, q4, q5] = Q := by
    simp [prodList, Q, Nat.mul_assoc]
  have hPhi_eq : phiProd [q1, q2, q3, q4, q5] = Φ := by
    simp [phiProd, Φ, Nat.mul_assoc]
  rw [hQ_eq, hPhi_eq] at hie
  have hratio : 9216 * Q ≤ 17017 * Φ := phi_ratio_ge_5primes h1 h2 h3 h4 h5
  let N := P - 1
  have hN_ge : 361 ≤ N := by omega
  have hQ_pos : 1 ≤ Q := by
    rw [← hQ_eq]
    exact prodList_pos _ (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> omega)
  have hstep1 : 18432 * N * Q ≤ 34034 * (N * Φ) := by
    have := Nat.mul_le_mul_left (2 * N) hratio
    have hl : 2 * N * (9216 * Q) = 18432 * N * Q := by
      have : 2 * 9216 = 18432 := rfl
      rw [← this]; ac_rfl
    have hr : 2 * N * (17017 * Φ) = 34034 * (N * Φ) := by
      have : 2 * 17017 = 34034 := rfl
      rw [← this]; ac_rfl
    rw [hl, hr] at this
    exact this
  have hstep2 : 34034 * (N * Φ) < 34034 * (Q * (phiList [q1, q2, q3, q4, q5] N + 15)) :=
    Nat.mul_lt_mul_of_pos_left hie (by omega)
  have hstep3 : 34034 * (Q * (phiList [q1, q2, q3, q4, q5] N + 15)) ≤ 17017 * (N + 30) * Q := by
    have h2phi : 2 * (phiList [q1, q2, q3, q4, q5] N + 15) ≤ N + 30 := by dsimp [N]; omega
    have hmul := Nat.mul_le_mul_left (17017 * Q) h2phi
    have hl : 17017 * Q * (2 * (phiList [q1, q2, q3, q4, q5] N + 15)) =
        34034 * (Q * (phiList [q1, q2, q3, q4, q5] N + 15)) := by
      have : 17017 * 2 = 34034 := rfl
      rw [← this]; ac_rfl
    have hr : 17017 * Q * (N + 30) = 17017 * (N + 30) * Q := by ac_rfl
    rw [hl, hr] at hmul
    exact hmul
  have hcontra : 18432 * N * Q < 17017 * (N + 30) * Q :=
    Nat.lt_of_le_of_lt hstep1 (Nat.lt_of_lt_of_le hstep2 hstep3)
  have hcancel : 18432 * N < 17017 * (N + 30) :=
    Nat.lt_of_mul_lt_mul_right hcontra
  omega

end TaskP2CRTStabilizerUpgrade

/-! =========================================================================
    AXIOM AUDIT FOR ALL TOP-LEVEL THEOREMS
    ========================================================================= -/
#print axioms TaskP2CRTStabilizerUpgrade.isStabilizer_of_clean_mul_cover
#print axioms TaskP2CRTStabilizerUpgrade.two_isStabilizer_of_clean
#print axioms TaskP2CRTStabilizerUpgrade.crt_coveringRadius_of_gapBound
#print axioms TaskP2CRTStabilizerUpgrade.crt_coveringRadius_of_pairedGapBound
#print axioms TaskP2CRTStabilizerUpgrade.crt_d1_upgrade_11_13
#print axioms TaskP2CRTStabilizerUpgrade.crt_d2_upgrade_11_13
#print axioms TaskP2CRTStabilizerUpgrade.crt_d1_p3mod4_upgrade_17_19
#print axioms TaskP2CRTStabilizerUpgrade.crt_fullKernel_upgrade_83
#print axioms TaskP2CRTStabilizerUpgrade.involution_pigeonhole_bound
#print axioms TaskP2CRTStabilizerUpgrade.omega5_pigeonhole_exclusion
