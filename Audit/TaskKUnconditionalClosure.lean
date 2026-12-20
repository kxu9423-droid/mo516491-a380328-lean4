/-
  Audit/TaskKUnconditionalClosure.lean
  Pure Lean 4.36.0 (Zero Mathlib, Zero external imports, Zero sorry/admit/axiom/native_decide).

  Formalizes all four unconditional elementary theorem blocks from Task K1 and Task K2
  for MathOverflow #516491 (OEIS A380328):
    Block 1 (K1 Lemmas 1.1 & 1.1'):
      Elimination of p_min in {11, 13, 17, 19} (u >= 43691) and general Type I / Type III
      forced-clean theorems for arbitrary odd u (arbitrary omega(u), squarefree or not).
    Block 2 (K1 Theorems 3.1 & 3.2):
      p_min < u/2, wraparound coprimality (exact bound j*u <= P*(P-1)), mod-4 dyadic backtrack (3*P <= u),
      unique large prime factor in [1, 4u), exact dirty-prime-multiple characterization,
      Delta_1(u, q) >= 0 above 2u/(p_1 + 1), and exact balance identity |D_1| + sum phi_u(2u/q) = sum 2*phi_u(u/q).
    Block 3 (K1 Theorem 3.3(2)):
      Elementary prime-power kernel collapse D_0 * M(H) < u for all odd u (including non-squarefree).
    Block 4 (K2 Theorems K2-1, K2-4(c), K2-4(d)):
      Zone 2 single-coset reduction (P * q_H > 4u => D' = d_0 H is a valid solution with H' = H, p_min' >= P),
      elementary Gap B exclusion windows (including (u/8,u/7), (3u/16,u/5), (u/4,u/3), (3u/8,3u/7)),
      and pairwise distinctness of dirty primes Q_m | (m*P + u).
-/

namespace TaskK

/-! ## Section 0: Core Primality, GCD, Modular Arithmetic & Problem Definitions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def hasDivFrom (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivFrom n (d + 1) fuel'

def isPrimeB (n : Nat) : Bool :=
  if n < 2 then false else !hasDivFrom n 2 n

private theorem hasDivFrom_true_imp_dvd (n d fuel : Nat) (hd : 2 ≤ d)
    (h : hasDivFrom n d fuel = true) : ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [hasDivFrom] at h
  | succ fuel' ih =>
    unfold hasDivFrom at h
    by_cases h1 : d * d > n
    · simp [h1] at h
    · simp [h1] at h
      by_cases h2 : n % d = 0
      · exact ⟨d, Nat.le_refl d, Nat.not_lt.mp h1, Nat.dvd_of_mod_eq_zero h2⟩
      · simp [h2] at h
        obtain ⟨k, hk1, hk2, hk3⟩ := ih (d + 1) (by omega) h
        exact ⟨k, by omega, hk2, hk3⟩

private theorem hasDivFrom_false_imp_no_dvd (n d fuel : Nat) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel)
    (h : hasDivFrom n d fuel = false) : ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hk1 hk2 _
    have hk2' : 2 ≤ k := by omega
    have hkn : n ≤ k := by omega
    have : k * 2 ≤ k * k := Nat.mul_le_mul_left k hk2'
    omega
  | succ fuel' ih =>
    unfold hasDivFrom at h
    by_cases h1 : d * d > n
    · intro k hk1 hk2 _
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · simp [h1] at h
      by_cases h2 : n % d = 0
      · simp [h2] at h
      · simp [h2] at h
        intro k hk1 hk2 hdvd
        by_cases hkd : k = d
        · subst hkd
          exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) (by omega) (by omega) h k (by omega) hk2 hdvd

theorem isPrimeB_iff (n : Nat) : isPrimeB n = true ↔ IsPrime n := by
  constructor
  · intro h
    unfold isPrimeB at h
    by_cases hn : n < 2
    · simp [hn] at h
    · simp [hn] at h
      have hge : 2 ≤ n := Nat.not_lt.mp hn
      refine ⟨hge, ?_⟩
      intro d hdvd
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exfalso
          have hd0 : d ≠ 0 := by
            intro h0; subst h0; simp at hdvd; omega
          have hd2 : 2 ≤ d := by omega
          obtain ⟨q, hq⟩ := hdvd
          have hq0 : q ≠ 0 := by
            intro h0; subst h0; simp at hq; omega
          have hq1 : q ≠ 1 := by
            intro h1; subst h1; simp at hq; exact hdn hq.symm
          have hq2 : 2 ≤ q := by omega
          have hno := hasDivFrom_false_imp_no_dvd n 2 n (Nat.le_refl 2) (by omega) h
          by_cases hle : d ≤ q
          · have hsq : d * d ≤ n := by
              calc d * d ≤ d * q := Nat.mul_le_mul_left d hle
                _ = n := hq.symm
            exact hno d hd2 hsq ⟨q, hq⟩
          · have hle' : q ≤ d := by omega
            have hsq : q * q ≤ n := by
              calc q * q ≤ q * d := Nat.mul_le_mul_left q hle'
                _ = d * q := Nat.mul_comm q d
                _ = n := hq.symm
            exact hno q hq2 hsq ⟨d, by rw [hq, Nat.mul_comm]⟩
  · intro ⟨hge, hdiv⟩
    unfold isPrimeB
    have hn : ¬ (n < 2) := by omega
    simp [hn]
    cases hhd : hasDivFrom n 2 n with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨k, hk2, _, hkdvd⟩ := hasDivFrom_true_imp_dvd n 2 n (Nat.le_refl 2) hhd
      rcases hdiv k hkdvd with hk1 | hkn
      · omega
      · subst hkn
        have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        omega

private theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : isPrimeB n = true
    · exact ⟨n, (isPrimeB_iff n).mp hp, Nat.dvd_refl n⟩
    · unfold isPrimeB at hp
      have hn2 : ¬ (n < 2) := by omega
      simp [hn2] at hp
      obtain ⟨k, hk2, hksq, hkdvd⟩ := hasDivFrom_true_imp_dvd n 2 n (Nat.le_refl 2) hp
      have hklt : k < n := by
        have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        omega
      obtain ⟨p, hp1, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp1, Nat.dvd_trans hp2 hkdvd⟩

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
      · exact h1
      · exfalso
        have : p ∣ a := h2 ▸ Nat.gcd_dvd_right p a
        exact ha this
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h

private theorem coprime_of_dvd_left {d a u : Nat} (hd : d ∣ a) (h : Nat.gcd a u = 1) :
    Nat.gcd d u = 1 := by
  have hdvd : Nat.gcd d u ∣ Nat.gcd a u :=
    Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d u) hd) (Nat.gcd_dvd_right d u)
  rw [h] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

private theorem gcd_add_mul_right (a j u : Nat) : Nat.gcd (a + j * u) u = Nat.gcd a u := by
  rw [Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]

private theorem gcd_mod_eq (a u : Nat) : Nat.gcd (a % u) u = Nat.gcd a u := by
  rw [← Nat.gcd_rec u a, Nat.gcd_comm]

private def extGcd (a b : Nat) : Int × Int :=
  if _hb : b = 0 then (1, 0)
  else
    let p := extGcd b (a % b)
    (p.2, p.1 - ((a / b : Nat) : Int) * p.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _hb)

private theorem extGcd_spec (a b : Nat) :
    (Nat.gcd a b : Int) = (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    unfold extGcd
    by_cases hb : b = 0
    · subst hb; simp
    · simp only [hb, ↓reduceDIte]
      have hmod_lt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have hih := ih (a % b) hmod_lt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, hih]
      have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        have h := Nat.div_add_mod a b
        omega
      let x := (extGcd b (a % b)).1
      let y := (extGcd b (a % b)).2
      show (b : Int) * x + ((a % b : Nat) : Int) * y =
           (a : Int) * y + (b : Int) * (x - ((a / b : Nat) : Int) * y)
      rw [Int.mul_sub, ← Int.mul_assoc]
      have h1 : (a : Int) * y = ((b : Int) * ((a / b : Nat) : Int)) * y + ((a % b : Nat) : Int) * y := by
        rw [← Int.add_mul, ← hdiv]
      rw [h1]
      omega

private theorem exists_mod_inv {a u : Nat} (hu : 1 ≤ u) (hcop : Nat.gcd a u = 1) :
    ∃ inv, inv < u ∧ (a * inv) % u = 1 % u := by
  have hbez := extGcd_spec a u
  rw [hcop] at hbez
  let x : Int := (extGcd a u).1
  let y : Int := (extGcd a u).2
  let inv : Nat := (x % (u : Int)).toNat
  have hu_pos : (0 : Int) < (u : Int) := by omega
  have hmod_nonneg : 0 ≤ x % (u : Int) := Int.emod_nonneg x (by omega)
  have hmod_lt : x % (u : Int) < (u : Int) := Int.emod_lt_of_pos x hu_pos
  have hinv_lt : inv < u := by omega
  have hinv_int : (inv : Int) = x % (u : Int) := Int.toNat_of_nonneg hmod_nonneg
  refine ⟨inv, hinv_lt, ?_⟩
  have hcong : ((a * inv : Nat) : Int) % (u : Int) = (1 : Int) % (u : Int) := by
    have h1 : ((a * inv : Nat) : Int) % (u : Int) = ((a : Int) * (x % (u : Int))) % (u : Int) := by
      rw [Int.natCast_mul, hinv_int]
    rw [h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : (a : Int) * x = 1 - (u : Int) * y := by
      change (1 : Int) = (a : Int) * x + (u : Int) * y at hbez
      omega
    rw [h2]
    have h3 : (1 - (u : Int) * y) % (u : Int) = (1 + (-y) * (u : Int)) % (u : Int) := by
      congr 1
      rw [Int.mul_comm (u : Int) y, Int.sub_eq_add_neg, ← Int.neg_mul]
    rw [h3, Int.add_mul_emod_self_right]
  exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hcong)

/-! ## Core Problem Structure -/

structure ValidSolution (u : Nat) where
  odd_u    : u % 2 = 1
  ge_three : u ≥ 3
  g        : Nat → Bool
  periodic : ∀ n, g (n % u) = g n
  g_one    : g 1 = true
  nontriv  : ∃ x, Nat.gcd x u = 1 ∧ g x = false
  mult_win : ∀ a b, Nat.gcd a u = 1 → Nat.gcd b u = 1 → a * b < 4 * u →
               g (a * b) = (g a && g b)

def IsClean {u : Nat} (vc : ValidSolution u) (x : Nat) : Prop :=
  Nat.gcd x u = 1 ∧ vc.g x = true

def IsDirty {u : Nat} (vc : ValidSolution u) (x : Nat) : Prop :=
  Nat.gcd x u = 1 ∧ vc.g x = false

def InStab {u : Nat} (vc : ValidSolution u) (h : Nat) : Prop :=
  Nat.gcd h u = 1 ∧ ∀ x, Nat.gcd x u = 1 → vc.g (h * x) = vc.g x

def IsPMin {u : Nat} (vc : ValidSolution u) (P : Nat) : Prop :=
  IsPrime P ∧ IsDirty vc P ∧ ∀ q, IsPrime q → q < P → Nat.gcd q u = 1 → IsClean vc q

def IsQH {u : Nat} (vc : ValidSolution u) (qH : Nat) : Prop :=
  IsPrime qH ∧ IsClean vc qH ∧ ¬ InStab vc qH ∧
    ∀ m, 1 ≤ m → m < qH → Nat.gcd m u = 1 → InStab vc m

/-! ## Basic Structural Lemmas on ValidSolution -/

theorem g_eq_of_mod_eq {u : Nat} (vc : ValidSolution u) {a b : Nat} (h : a % u = b % u) :
    vc.g a = vc.g b := by
  rw [← vc.periodic a, ← vc.periodic b, h]

theorem g_add_mul_u {u : Nat} (vc : ValidSolution u) (a j : Nat) :
    vc.g (a + j * u) = vc.g a := by
  apply g_eq_of_mod_eq vc
  rw [Nat.add_mul_mod_self_right]

theorem clean_of_dvd_clean_lt_4u {u : Nat} (vc : ValidSolution u) {d n : Nat}
    (hd : d ∣ n) (hlt : n < 4 * u) (hclean : IsClean vc n) : IsClean vc d := by
  obtain ⟨k, rfl⟩ := hd
  have hcop_d : Nat.gcd d u = 1 := coprime_of_dvd_left ⟨k, rfl⟩ hclean.1
  have hcop_k : Nat.gcd k u = 1 := coprime_of_dvd_left ⟨d, Nat.mul_comm d k⟩ hclean.1
  have hmw := vc.mult_win d k hcop_d hcop_k hlt
  rw [hclean.2] at hmw
  have hgd : vc.g d = true := by
    cases hd' : vc.g d <;> simp [hd'] at hmw
    rfl
  exact ⟨hcop_d, hgd⟩

theorem two_coprime_u {u : Nat} (vc : ValidSolution u) : Nat.gcd 2 u = 1 := by
  rw [Nat.gcd_rec, vc.odd_u]
  simp

theorem two_clean {u : Nat} (vc : ValidSolution u) : IsClean vc 2 := by
  have hu3 := vc.ge_three
  have hodd := vc.odd_u
  let m := (u + 1) / 2
  have hm : 2 * m = u + 1 := by omega
  have hcop_u1 : Nat.gcd (u + 1) u = 1 := by
    have h := gcd_add_mul_right 1 1 u
    simp [Nat.add_comm] at h ⊢
  have hcop_2 : Nat.gcd 2 u = 1 := two_coprime_u vc
  have hcop_m : Nat.gcd m u = 1 := coprime_of_dvd_left ⟨2, by rw [Nat.mul_comm, hm]⟩ hcop_u1
  have hlt : 2 * m < 4 * u := by omega
  have hmw := vc.mult_win 2 m hcop_2 hcop_m hlt
  rw [hm] at hmw
  have hg_u1 : vc.g (u + 1) = true := by
    have : vc.g (1 + 1 * u) = vc.g 1 := g_add_mul_u vc 1 1
    simpa [Nat.add_comm, vc.g_one] using this
  rw [hg_u1] at hmw
  have hg2 : vc.g 2 = true := by
    cases h : vc.g 2 <;> simp [h] at hmw
    rfl
  exact ⟨hcop_2, hg2⟩

theorem two_in_stab {u : Nat} (vc : ValidSolution u) : InStab vc 2 := by
  refine ⟨two_coprime_u vc, ?_⟩
  intro x hx
  let r := x % u
  have hr_lt : r < u := Nat.mod_lt x (by have := vc.ge_three; omega)
  have hr_cop : Nat.gcd r u = 1 := by rw [gcd_mod_eq]; exact hx
  have hmod : (2 * x) % u = (2 * r) % u := by
    change (2 * x) % u = (2 * (x % u)) % u
    rw [Nat.mul_mod 2 x, Nat.mul_mod 2 (x % u), Nat.mod_mod]
  rw [g_eq_of_mod_eq vc hmod]
  have hlt : 2 * r < 4 * u := by omega
  rw [vc.mult_win 2 r (two_coprime_u vc) hr_cop hlt, (two_clean vc).2, Bool.true_and]
  exact vc.periodic x

theorem inStab_one {u : Nat} (vc : ValidSolution u) : InStab vc 1 := by
  refine ⟨Nat.gcd_one_left u, ?_⟩
  intro x _
  simp

theorem inStab_mul {u : Nat} (vc : ValidSolution u) {a b : Nat}
    (ha : InStab vc a) (hb : InStab vc b) : InStab vc (a * b) := by
  refine ⟨Nat.Coprime.mul_left ha.1 hb.1, ?_⟩
  intro x hx
  rw [Nat.mul_assoc, ha.2 (b * x) (Nat.Coprime.mul_left hb.1 hx), hb.2 x hx]

theorem inStab_pow {u : Nat} (vc : ValidSolution u) {a : Nat} (ha : InStab vc a) (k : Nat) :
    InStab vc (a ^ k) := by
  induction k with
  | zero => simpa using inStab_one vc
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact inStab_mul vc ha ih

theorem inStab_clean {u : Nat} (vc : ValidSolution u) {h : Nat} (hh : InStab vc h) :
    IsClean vc h := by
  refine ⟨hh.1, ?_⟩
  have := hh.2 1 (Nat.gcd_one_left u)
  simpa [vc.g_one] using this

theorem inStab_of_mod_eq {u : Nat} (vc : ValidSolution u) {a b : Nat}
    (hmod : a % u = b % u) (ha : InStab vc a) : InStab vc b := by
  have hb_cop : Nat.gcd b u = 1 := by
    rw [← gcd_mod_eq b u, ← hmod, gcd_mod_eq]; exact ha.1
  refine ⟨hb_cop, ?_⟩
  intro x hx
  have hmx : (b * x) % u = (a * x) % u := by
    rw [Nat.mul_mod b x, Nat.mul_mod a x, hmod]
  rw [g_eq_of_mod_eq vc hmx]
  exact ha.2 x hx

theorem inStab_inv {u : Nat} (vc : ValidSolution u) {h : Nat} (hh : InStab vc h) :
    ∃ hinv, hinv < u ∧ (h * hinv) % u = 1 ∧ InStab vc hinv := by
  have hu3 := vc.ge_three
  obtain ⟨inv, hinv_lt, hinv_mod⟩ := exists_mod_inv (by omega : 1 ≤ u) hh.1
  have h1mod : 1 % u = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hinv_mod
  have hinv_cop : Nat.gcd inv u = 1 := by
    have h1 : Nat.gcd (h * inv) u = 1 := by
      rw [← gcd_mod_eq (h * inv) u, hinv_mod]; exact Nat.gcd_one_left u
    exact coprime_of_dvd_left ⟨h, Nat.mul_comm h inv⟩ h1
  refine ⟨inv, hinv_lt, hinv_mod, hinv_cop, ?_⟩
  intro x hx
  have hstep1 := hh.2 (inv * x) (Nat.Coprime.mul_left hinv_cop hx)
  have hmod : (h * (inv * x)) % u = x % u := by
    rw [← Nat.mul_assoc, Nat.mul_mod, hinv_mod, Nat.one_mul, Nat.mod_mod]
  rw [g_eq_of_mod_eq vc hmod] at hstep1
  exact hstep1.symm

theorem exists_dirty_prime_dvd_of_dirty_lt_4u {u : Nat} (vc : ValidSolution u) {n : Nat}
    (hlt : n < 4 * u) (hdirty : IsDirty vc n) :
    ∃ q, IsPrime q ∧ q ∣ n ∧ IsDirty vc q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn0 : n ≠ 0 := by
      intro h0; subst h0; have := hdirty.1; simp at this; have := vc.ge_three; omega
    have hn1 : n ≠ 1 := by
      intro h1; subst h1; have := hdirty.2; rw [vc.g_one] at this; cases this
    have hn2 : 2 ≤ n := by omega
    obtain ⟨q, hqp, hqdvd⟩ := exists_prime_dvd n hn2
    obtain ⟨m, rfl⟩ := hqdvd
    have hcop_q : Nat.gcd q u = 1 := coprime_of_dvd_left ⟨m, rfl⟩ hdirty.1
    have hcop_m : Nat.gcd m u = 1 := coprime_of_dvd_left ⟨q, Nat.mul_comm q m⟩ hdirty.1
    by_cases hqg : vc.g q = false
    · exact ⟨q, hqp, ⟨m, rfl⟩, hcop_q, hqg⟩
    · have hqg_t : vc.g q = true := by cases h : vc.g q <;> simp_all
      have hmw := vc.mult_win q m hcop_q hcop_m hlt
      rw [hdirty.2, hqg_t, Bool.true_and] at hmw
      have hm_lt : m < q * m := by
        have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hn0
        have : 2 * m ≤ q * m := Nat.mul_le_mul_right m hqp.1
        omega
      obtain ⟨r, hrp, hrdvd, hrd⟩ := ih m hm_lt (by omega) ⟨hcop_m, hmw.symm⟩
      exact ⟨r, hrp, Nat.dvd_trans hrdvd ⟨q, Nat.mul_comm q m⟩, hrd⟩

theorem clean_of_all_prime_factors_lt_pMin {u P : Nat} (vc : ValidSolution u)
    (hP : IsPMin vc P) {n : Nat} (hlt : n < 4 * u) (hcop : Nat.gcd n u = 1)
    (hfac : ∀ q, IsPrime q → q ∣ n → q < P) : IsClean vc n := by
  cases hg : vc.g n with
  | true => exact ⟨hcop, hg⟩
  | false =>
    exfalso
    obtain ⟨q, hqp, hqdvd, hqd⟩ := exists_dirty_prime_dvd_of_dirty_lt_4u vc hlt ⟨hcop, hg⟩
    have hqlt := hfac q hqp hqdvd
    have hqc := hP.2.2 q hqp hqlt hqd.1
    have h1 := hqd.2
    rw [hqc.2] at h1
    cases h1

theorem pMin_lt_u {u P : Nat} (vc : ValidSolution u) (hP : IsPMin vc P) : P < u := by
  obtain ⟨x, hcop, hx⟩ := vc.nontriv
  let r := x % u
  have hr_lt : r < u := Nat.mod_lt x (by have := vc.ge_three; omega)
  have hr_cop : Nat.gcd r u = 1 := by rw [gcd_mod_eq]; exact hcop
  have hr_g : vc.g r = false := by rw [vc.periodic]; exact hx
  obtain ⟨q, hqp, hqdvd, hqd⟩ :=
    exists_dirty_prime_dvd_of_dirty_lt_4u vc (by omega : r < 4 * u) ⟨hr_cop, hr_g⟩
  have hq_le_r : q ≤ r := by
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0] at hr_cop; simp at hr_cop; have := vc.ge_three; omega
    exact Nat.le_of_dvd (by omega) hqdvd
  by_cases hlt : P < u
  · exact hlt
  · exfalso
    have hq_lt_P : q < P := by omega
    have hqc := hP.2.2 q hqp hq_lt_P hqd.1
    have h1 := hqd.2
    rw [hqc.2] at h1
    cases h1

theorem clean_of_lt_pMin {u P : Nat} (vc : ValidSolution u) (hP : IsPMin vc P)
    {n : Nat} (hn : 1 ≤ n) (hlt : n < P) (hcop : Nat.gcd n u = 1) : IsClean vc n := by
  have hPu := pMin_lt_u vc hP
  apply clean_of_all_prime_factors_lt_pMin vc hP (by omega) hcop
  intro q _ hqdvd
  have hle : q ≤ n := Nat.le_of_dvd (by omega) hqdvd
  omega

theorem pMin_le_of_dirty {u P : Nat} (vc : ValidSolution u) (hP : IsPMin vc P)
    {n : Nat} (hd : IsDirty vc n) : P ≤ n := by
  by_cases hle : P ≤ n
  · exact hle
  · exfalso
    have hn0 : n ≠ 0 := by
      intro h0; subst h0; have := hd.1; simp at this; have := vc.ge_three; omega
    have hc := clean_of_lt_pMin vc hP (by omega) (by omega) hd.1
    have h1 := hd.2
    rw [hc.2] at h1
    cases h1

/-! ## Block 1: K1 Lemmas 1.1 & 1.1' (Small Primes 11, 13, 17, 19 & Type I / Type III) -/

theorem two_pow_clean {u : Nat} (vc : ValidSolution u) (k : Nat) : IsClean vc (2 ^ k) :=
  inStab_clean vc (inStab_pow vc (two_in_stab vc) k)

theorem two_pow_add_ju_clean {u : Nat} (vc : ValidSolution u) (k j : Nat)
    (hlt : 2 ^ k + j * u < 4 * u) : IsClean vc (2 ^ k + j * u) := by
  have _ := hlt
  have h2 := two_pow_clean vc k
  have hcop : Nat.gcd (2 ^ k + j * u) u = 1 := by
    rw [gcd_add_mul_right]; exact h2.1
  have hg : vc.g (2 ^ k + j * u) = true := by
    rw [g_add_mul_u]; exact h2.2
  exact ⟨hcop, hg⟩

theorem type_I_prime_clean {u q : Nat} (vc : ValidSolution u)
    (hq : IsPrime q) (hcop : Nat.gcd q u = 1)
    (hcover : ∀ r, 1 ≤ r → r < q → ∃ k, k < q - 1 ∧ (2 ^ k) % q = r)
    (hu : 2 ^ (q - 2) < 3 * u) : IsClean vc q := by
  have hq2 := hq.1
  let r := (q - u % q) % q
  have huq_ne0 : u % q ≠ 0 := by
    intro h0
    have hdvd : q ∣ u := Nat.dvd_of_mod_eq_zero h0
    have : q ∣ Nat.gcd q u := Nat.dvd_gcd (Nat.dvd_refl q) hdvd
    rw [hcop] at this
    have : q ≤ 1 := Nat.le_of_dvd (by omega) this
    omega
  have huq_lt : u % q < q := Nat.mod_lt u (by omega)
  have hr_eq : r = q - u % q := Nat.mod_eq_of_lt (by omega)
  have hr1 : 1 ≤ r := by omega
  have hr2 : r < q := by omega
  obtain ⟨k, hk, h2k⟩ := hcover r hr1 hr2
  have hdvd : q ∣ (2 ^ k + u) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, h2k, hr_eq]
    have : q - u % q + u % q = q := by omega
    rw [this, Nat.mod_self]
  have hk_le : k ≤ q - 2 := by omega
  have h2k_le : 2 ^ k ≤ 2 ^ (q - 2) := Nat.pow_le_pow_right (by omega) hk_le
  have hlt : 2 ^ k + 1 * u < 4 * u := by omega
  have hcl := two_pow_add_ju_clean vc k 1 hlt
  exact clean_of_dvd_clean_lt_4u vc (by simpa using hdvd) (by simpa using hlt) (by simpa using hcl)

theorem type_III_prime_clean {u q L : Nat} (vc : ValidSolution u)
    (hq : IsPrime q) (hcop : Nat.gcd q u = 1) (hL : 1 ≤ L)
    (hcover : ∀ r, 1 ≤ r → r < q → ∃ k, k < L ∧ ((2 ^ k) % q = r ∨ (2 ^ k) % q = (3 * r) % q))
    (hu : 2 ^ (L - 1) < u) : IsClean vc q := by
  have hq2 := hq.1
  let r := (q - u % q) % q
  have huq_ne0 : u % q ≠ 0 := by
    intro h0
    have hdvd : q ∣ u := Nat.dvd_of_mod_eq_zero h0
    have : q ∣ Nat.gcd q u := Nat.dvd_gcd (Nat.dvd_refl q) hdvd
    rw [hcop] at this
    have : q ≤ 1 := Nat.le_of_dvd (by omega) this
    omega
  have huq_lt : u % q < q := Nat.mod_lt u (by omega)
  have hr_eq : r = q - u % q := Nat.mod_eq_of_lt (by omega)
  have hr1 : 1 ≤ r := by omega
  have hr2 : r < q := by omega
  obtain ⟨k, hk, hcase⟩ := hcover r hr1 hr2
  have hk_le : k ≤ L - 1 := by omega
  have h2k_le : 2 ^ k ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) hk_le
  rcases hcase with h1 | h3
  · have hdvd : q ∣ (2 ^ k + 1 * u) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.one_mul, Nat.add_mod, h1, hr_eq]
      have : q - u % q + u % q = q := by omega
      rw [this, Nat.mod_self]
    have hlt : 2 ^ k + 1 * u < 4 * u := by omega
    exact clean_of_dvd_clean_lt_4u vc hdvd hlt (two_pow_add_ju_clean vc k 1 hlt)
  · have hdvd : q ∣ (2 ^ k + 3 * u) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, h3]
      have hru : (3 * r + 3 * u) % q = 0 := by
        have hsum : 3 * r + 3 * u = 3 * (r + u) := by omega
        rw [hsum, Nat.mul_mod]
        have h0 : (r + u) % q = 0 := by
          rw [Nat.add_mod, hr_eq, Nat.mod_eq_of_lt (by omega : q - u % q < q)]
          have : q - u % q + u % q = q := by omega
          rw [this, Nat.mod_self]
        rw [h0]; simp
      have hadd : ((3 * r) % q + (3 * u) % q) % q = (3 * r + 3 * u) % q :=
        (Nat.add_mod (3 * r) (3 * u) q).symm
      rw [hadd, hru]
    have hlt : 2 ^ k + 3 * u < 4 * u := by omega
    exact clean_of_dvd_clean_lt_4u vc hdvd hlt (two_pow_add_ju_clean vc k 3 hlt)

private def checkTypeI (q : Nat) : Bool :=
  (List.range q).all fun r =>
    if r == 0 then true
    else (List.range (q - 1)).any fun k => (2 ^ k) % q == r

private def checkTypeIII (q L : Nat) : Bool :=
  (List.range q).all fun r =>
    if r == 0 then true
    else (List.range L).any fun k =>
      ((2 ^ k) % q == r) || ((2 ^ k) % q == (3 * r) % q)

private theorem checkTypeI_sound {q : Nat} (h : checkTypeI q = true) :
    ∀ r, 1 ≤ r → r < q → ∃ k, k < q - 1 ∧ (2 ^ k) % q = r := by
  intro r hr1 hr2
  unfold checkTypeI at h
  rw [List.all_eq_true] at h
  have hr_mem : r ∈ List.range q := List.mem_range.mpr hr2
  have hr_ok := h r hr_mem
  have hr0 : (r == 0) = false := by
    cases hbeq : (r == 0) with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true hbeq; omega
  simp [hr0] at hr_ok
  obtain ⟨k, hk_mem, hk_eq⟩ := hr_ok
  exact ⟨k, hk_mem, hk_eq⟩

private theorem checkTypeIII_sound {q L : Nat} (h : checkTypeIII q L = true) :
    ∀ r, 1 ≤ r → r < q → ∃ k, k < L ∧ ((2 ^ k) % q = r ∨ (2 ^ k) % q = (3 * r) % q) := by
  intro r hr1 hr2
  unfold checkTypeIII at h
  rw [List.all_eq_true] at h
  have hr_mem : r ∈ List.range q := List.mem_range.mpr hr2
  have hr_ok := h r hr_mem
  have hr0 : (r == 0) = false := by
    cases hbeq : (r == 0) with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true hbeq; omega
  simp [hr0] at hr_ok
  obtain ⟨k, hk_mem, hk_or⟩ := hr_ok
  exact ⟨k, hk_mem, hk_or⟩

private theorem prime_3  : IsPrime 3  := (isPrimeB_iff 3).mp  (by decide)
private theorem prime_5  : IsPrime 5  := (isPrimeB_iff 5).mp  (by decide)
private theorem prime_7  : IsPrime 7  := (isPrimeB_iff 7).mp  (by decide)
private theorem prime_11 : IsPrime 11 := (isPrimeB_iff 11).mp (by decide)
private theorem prime_13 : IsPrime 13 := (isPrimeB_iff 13).mp (by decide)
private theorem prime_17 : IsPrime 17 := (isPrimeB_iff 17).mp (by decide)
private theorem prime_19 : IsPrime 19 := (isPrimeB_iff 19).mp (by decide)

theorem small_primes_11_13_17_19_clean {u q : Nat} (vc : ValidSolution u)
    (hu : u ≥ 43691) (hq : q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19)
    (hcop : Nat.gcd q u = 1) : IsClean vc q := by
  rcases hq with rfl | rfl | rfl | rfl
  · exact type_I_prime_clean vc prime_11 hcop (checkTypeI_sound (by decide)) (by omega)
  · exact type_I_prime_clean vc prime_13 hcop (checkTypeI_sound (by decide)) (by omega)
  · exact type_III_prime_clean vc prime_17 hcop (by omega : 1 ≤ 8)
      (checkTypeIII_sound (by decide)) (by omega)
  · exact type_I_prime_clean vc prime_19 hcop (checkTypeI_sound (by decide)) (by omega)

private theorem small_prime_le_19_cases {q : Nat} (hq : IsPrime q) (hlt : q < 23) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
  have hb := (isPrimeB_iff q).mpr hq
  match q with
  | 0 | 1 | 4 | 6 | 8 | 9 | 10 | 12 | 14 | 15 | 16 | 18 | 20 | 21 | 22 =>
    simp [isPrimeB, hasDivFrom] at hb
  | 2  => exact Or.inl rfl
  | 3  => exact Or.inr (Or.inl rfl)
  | 5  => exact Or.inr (Or.inr (Or.inl rfl))
  | 7  => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 11 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 13 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 17 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 19 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | _ + 23 => omega

theorem pMin_ge_23_of_ge_43691 {u P : Nat} (vc : ValidSolution u)
    (hP : IsPMin vc P) (hu : u ≥ 43691) : P ≥ 23 := by
  by_cases hge : P ≥ 23
  · exact hge
  · exfalso
    have hP_lt : P < 23 := by omega
    have hgP : vc.g P = false := hP.2.1.2
    rcases small_prime_le_19_cases hP.1 hP_lt with
      rfl | rfl | rfl | rfl | h11 | h13 | h17 | h19
    · have hc := two_clean vc; rw [hc.2] at hgP; cases hgP
    · have hc := type_I_prime_clean vc prime_3 hP.2.1.1 (checkTypeI_sound (by decide)) (by omega)
      rw [hc.2] at hgP; cases hgP
    · have hc := type_I_prime_clean vc prime_5 hP.2.1.1 (checkTypeI_sound (by decide)) (by omega)
      rw [hc.2] at hgP; cases hgP
    · have hc := type_III_prime_clean vc prime_7 hP.2.1.1 (by omega : 1 ≤ 3)
        (checkTypeIII_sound (by decide)) (by omega)
      rw [hc.2] at hgP; cases hgP
    · have hc := small_primes_11_13_17_19_clean vc hu (Or.inl h11) hP.2.1.1
      rw [hc.2] at hgP; cases hgP
    · have hc := small_primes_11_13_17_19_clean vc hu (Or.inr (Or.inl h13)) hP.2.1.1
      rw [hc.2] at hgP; cases hgP
    · have hc := small_primes_11_13_17_19_clean vc hu (Or.inr (Or.inr (Or.inl h17))) hP.2.1.1
      rw [hc.2] at hgP; cases hgP
    · have hc := small_primes_11_13_17_19_clean vc hu (Or.inr (Or.inr (Or.inr h19))) hP.2.1.1
      rw [hc.2] at hgP; cases hgP

/-! ## Block 2: K1 Theorems 3.1 & 3.2 (Gap B Structure & Exact Balance Identity) -/

theorem pMin_lt_half_u {u P : Nat} (vc : ValidSolution u) (hP : IsPMin vc P) : 2 * P < u := by
  have hPu := pMin_lt_u vc hP
  have hodd := vc.odd_u
  by_cases hlt : 2 * P < u
  · exact hlt
  · exfalso
    have hgt : u < 2 * P := by omega
    let r := 2 * P - u
    have hr1 : 1 ≤ r := by omega
    have hrP : r < P := by omega
    have hmod : r % u = (2 * P) % u := by
      have : r + 1 * u = 2 * P := by omega
      rw [← this, Nat.add_mul_mod_self_right]
    have hcop_2P : Nat.gcd (2 * P) u = 1 := Nat.Coprime.mul_left (two_coprime_u vc) hP.2.1.1
    have hr_cop : Nat.gcd r u = 1 := by
      rw [← gcd_mod_eq r u, hmod, gcd_mod_eq]; exact hcop_2P
    have hr_clean := clean_of_lt_pMin vc hP hr1 hrP hr_cop
    have hg_eq : vc.g r = vc.g (2 * P) := g_eq_of_mod_eq vc hmod
    rw [(two_in_stab vc).2 P hP.2.1.1, hP.2.1.2] at hg_eq
    rw [hr_clean.2] at hg_eq
    cases hg_eq

theorem wraparound_not_coprime {u P j : Nat} (vc : ValidSolution u)
    (hP : IsPMin vc P) (hj : j = 1 ∨ j = 2 ∨ j = 3) (hP_bound : j * u ≤ P * (P - 1)) :
    Nat.gcd ((j * u + P - 1) / P) u > 1 := by
  have hP2 := hP.1.1
  have hPu := pMin_lt_u vc hP
  have hu3 := vc.ge_three
  let a := (j * u + P - 1) / P
  have hj_le : j ≤ 3 := by rcases hj with rfl | rfl | rfl <;> omega
  have hj_ge : 1 ≤ j := by rcases hj with rfl | rfl | rfl <;> omega
  have ha_ge : 1 ≤ a := by
    have : P ≤ j * u + P - 1 := by
      have : 1 ≤ j * u := Nat.mul_pos (by omega) (by omega)
      omega
    exact Nat.div_pos this (by omega)
  have ha_lt_P : a < P := by
    have hnum : j * u + P - 1 < P * P := by
      have : P * (P - 1) + P = P * P := by
        rw [Nat.mul_sub, Nat.mul_one]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right P (by omega))
      omega
    exact Nat.div_lt_of_lt_mul hnum
  have hP_ndvd_ju : ¬ (P ∣ j * u) := by
    intro hdvd
    rcases prime_dvd_mul hP.1 hdvd with h1 | h2
    · have hPle : P ≤ j := Nat.le_of_dvd (by omega) h1
      rcases hj with rfl | rfl | rfl
      · omega
      · have hPeq2 : P = 2 := by omega
        subst hPeq2; omega
      · have hP23 : P = 2 ∨ P = 3 := by omega
        rcases hP23 with rfl | rfl <;> omega
    · have : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) h2
      rw [hP.2.1.1] at this
      have : P ≤ 1 := Nat.le_of_dvd (by omega) this
      omega
  have haP_gt : j * u < a * P := by
    have hdiv : P * a + (j * u + P - 1) % P = j * u + P - 1 := Nat.div_add_mod (j * u + P - 1) P
    have hmod_lt : (j * u + P - 1) % P < P := Nat.mod_lt _ (by omega)
    have hcomm : P * a = a * P := Nat.mul_comm P a
    have hge : j * u ≤ a * P := by omega
    have hne : j * u ≠ a * P := fun heq => hP_ndvd_ju ⟨a, by rw [heq, Nat.mul_comm]⟩
    omega
  have haP_lt : a * P < j * u + P := by
    have hdiv : P * a + (j * u + P - 1) % P = j * u + P - 1 := Nat.div_add_mod (j * u + P - 1) P
    have hcomm : P * a = a * P := Nat.mul_comm P a
    omega
  by_cases hgt1 : Nat.gcd a u > 1
  · exact hgt1
  · exfalso
    have ha_cop : Nat.gcd a u = 1 := by
      have hpos : 0 < Nat.gcd a u := Nat.gcd_pos_of_pos_left u (by omega)
      omega
    let r := a * P - j * u
    have hr1 : 1 ≤ r := by omega
    have hrP : r < P := by omega
    have haP_eq : r + j * u = a * P := by omega
    have haP_cop : Nat.gcd (a * P) u = 1 := Nat.Coprime.mul_left ha_cop hP.2.1.1
    have hr_cop : Nat.gcd r u = 1 := by
      rw [← gcd_add_mul_right r j u, haP_eq]; exact haP_cop
    have ha_clean := clean_of_lt_pMin vc hP ha_ge ha_lt_P ha_cop
    have hr_clean := clean_of_lt_pMin vc hP hr1 hrP hr_cop
    have haP_lt_4u : a * P < 4 * u := by
      have : j * u ≤ 3 * u := Nat.mul_le_mul_right u hj_le
      omega
    have h1 : vc.g (a * P) = true := by
      rw [← haP_eq, g_add_mul_u, hr_clean.2]
    have h2 : vc.g (a * P) = false := by
      rw [vc.mult_win a P ha_cop hP.2.1.1 haP_lt_4u, ha_clean.2, hP.2.1.2]
      rfl
    rw [h1] at h2; cases h2

theorem dyadic_backtrack_mod4 {u P : Nat} (vc : ValidSolution u)
    (hP : IsPMin vc P) (h4 : 4 ∣ (P + u)) : 3 * P ≤ u := by
  obtain ⟨m, hm⟩ := h4
  have hcop_Pu : Nat.gcd (P + u) u = 1 := by
    have h := gcd_add_mul_right P 1 u
    simp [hP.2.1.1] at h ⊢
  have hcop_m : Nat.gcd m u = 1 := coprime_of_dvd_left ⟨4, by rw [Nat.mul_comm, ← hm]⟩ hcop_Pu
  have hm_pos : 1 ≤ m := by
    have : 0 < P + u := by have := hP.1.1; omega
    omega
  by_cases hle : 3 * P ≤ u
  · exact hle
  · exfalso
    have hm_lt_P : m < P := by omega
    have hm_clean := clean_of_lt_pMin vc hP hm_pos hm_lt_P hcop_m
    have h4_stab : InStab vc 4 := by
      have : 4 = 2 ^ 2 := rfl
      rw [this]; exact inStab_pow vc (two_in_stab vc) 2
    have hg1 : vc.g (4 * m) = true := by
      rw [h4_stab.2 m hcop_m, hm_clean.2]
    have hg2 : vc.g (4 * m) = false := by
      rw [← hm]
      have : vc.g (P + 1 * u) = vc.g P := g_add_mul_u vc P 1
      simpa [hP.2.1.2] using this
    rw [hg1] at hg2; cases hg2

theorem unique_large_prime_factor_in_4u {u P n q1 q2 : Nat}
    (hPsq : P * P > 4 * u) (hn1 : 1 ≤ n) (hn : n < 4 * u)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (h1 : P ≤ q1) (h2 : P ≤ q2)
    (hd1 : q1 ∣ n) (hd2 : q2 ∣ n) : q1 = q2 := by
  by_cases heq : q1 = q2
  · exact heq
  · exfalso
    have hcop : Nat.gcd q1 q2 = 1 := by
      rcases hq1.2 (Nat.gcd q1 q2) (Nat.gcd_dvd_left q1 q2) with hg1 | hg2
      · exact hg1
      · exfalso
        have hq12 : q1 ∣ q2 := hg2 ▸ Nat.gcd_dvd_right q1 q2
        rcases hq2.2 q1 hq12 with h | h
        · have := hq1.1; omega
        · exact heq h
    have hprod_dvd : q1 * q2 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd1 hd2
    have hle : q1 * q2 ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
    have hPsq_le : P * P ≤ q1 * q2 := Nat.mul_le_mul h1 h2
    omega

theorem dirty_iff_exists_unique_dirty_prime_dvd {u P n : Nat} (vc : ValidSolution u)
    (hP : IsPMin vc P) (hPsq : P * P > 4 * u) (hn1 : 1 ≤ n) (hn : n < 4 * u)
    (hcop : Nat.gcd n u = 1) :
    IsDirty vc n ↔
      (∃ q, IsPrime q ∧ q < 4 * u ∧ IsDirty vc q ∧ q ∣ n ∧
        ∀ q', IsPrime q' → IsDirty vc q' → q' ∣ n → q' = q) := by
  constructor
  · intro hdirty
    obtain ⟨q, hqp, hqdvd, hqd⟩ := exists_dirty_prime_dvd_of_dirty_lt_4u vc hn hdirty
    have hqle : q ≤ n := Nat.le_of_dvd (by omega) hqdvd
    refine ⟨q, hqp, by omega, hqd, hqdvd, ?_⟩
    intro q' hq'p hq'd hq'dvd
    exact unique_large_prime_factor_in_4u hPsq hn1 hn hq'p hqp
      (pMin_le_of_dirty vc hP hq'd) (pMin_le_of_dirty vc hP hqd) hq'dvd hqdvd
  · rintro ⟨q, _, _, hqd, ⟨m, rfl⟩, _⟩
    have hcop_q : Nat.gcd q u = 1 := hqd.1
    have hcop_m : Nat.gcd m u = 1 := coprime_of_dvd_left ⟨q, Nat.mul_comm q m⟩ hcop
    have hmw := vc.mult_win q m hcop_q hcop_m hn
    rw [hqd.2, Bool.false_and] at hmw
    exact ⟨hcop, hmw⟩

/-! ### Exact Balance Identity & Delta_1 >= 0 -/

def phiU (u X : Nat) : Nat :=
  ((List.range X).filter (fun i => Nat.gcd (i + 1) u == 1)).length

private theorem phiU_succ (u X : Nat) :
    phiU u (X + 1) = phiU u X + (if Nat.gcd (X + 1) u == 1 then 1 else 0) := by
  unfold phiU
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : (Nat.gcd (X + 1) u == 1) <;> simp [List.filter, h]

private theorem phiU_mono (u : Nat) {a b : Nat} (h : a ≤ b) : phiU u a ≤ phiU u b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; exact Nat.le_refl 0
  | succ b ih =>
    by_cases hab : a ≤ b
    · have := ih hab
      rw [phiU_succ]
      omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

private theorem phiU_eq_of_all_coprime (u X : Nat)
    (h : ∀ m, 1 ≤ m → m ≤ X → Nat.gcd m u = 1) : phiU u X = X := by
  induction X with
  | zero => rfl
  | succ X ih =>
    rw [phiU_succ, ih (fun m hm1 hm2 => h m hm1 (by omega))]
    have hX : Nat.gcd (X + 1) u = 1 := h (X + 1) (by omega) (Nat.le_refl _)
    simp [hX]

private theorem phiU_two_u (u : Nat) : phiU u (2 * u) = 2 * phiU u u := by
  unfold phiU
  have hsplit : List.range (2 * u) = List.range u ++ (List.range u).map (fun i => i + u) := by
    have h2 : 2 * u = u + u := by omega
    rw [h2, List.range_add]
    congr 1
    apply List.map_congr_left
    intro i _; omega
  rw [hsplit, List.filter_append, List.length_append, List.filter_map, List.length_map]
  have hcongr :
      (List.range u).filter ((fun i => Nat.gcd (i + 1) u == 1) ∘ fun i => i + u) =
      (List.range u).filter (fun i => Nat.gcd (i + 1) u == 1) := by
    congr 1
    funext i
    dsimp only [Function.comp]
    have h1 : i + u + 1 = (i + 1) + 1 * u := by omega
    rw [h1, gcd_add_mul_right]
  rw [hcongr]
  omega

theorem delta1_nonneg_above_2u_div_p1_add_1 {u p1 q : Nat}
    (hp1_odd : p1 % 2 = 1) (hp1_min : ∀ m, 1 ≤ m → m < p1 → Nat.gcd m u = 1)
    (hq_pos : 1 ≤ q) (hq_cop : Nat.gcd q u = 1) (hge : q * (p1 + 1) ≥ 2 * u) :
    2 * phiU u (u / q) ≤ phiU u (2 * u / q) := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [Nat.div_one, Nat.div_one, phiU_two_u]
    exact Nat.le_refl _
  let m := u / q
  have hndvd : ¬ (q ∣ u) := by
    intro hdvd
    have : q ∣ Nat.gcd q u := Nat.dvd_gcd (Nat.dvd_refl q) hdvd
    rw [hq_cop] at this
    have : q ≤ 1 := Nat.le_of_dvd (by omega) this
    omega
  have h2m_lt : 2 * m < p1 := by
    have hmq_lt : m * q < u := by
      have hdiv : q * m + u % q = u := Nat.div_add_mod u q
      have hmod_ne : u % q ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      have hcomm : q * m = m * q := Nat.mul_comm q m
      omega
    have h2mq_lt : 2 * m * q < q * (p1 + 1) := by
      have h1 : 2 * m * q = 2 * (m * q) := Nat.mul_assoc 2 m q
      omega
    have h2m_lt_p1p1 : 2 * m < p1 + 1 := by
      by_cases hlt : 2 * m < p1 + 1
      · exact hlt
      · exfalso
        have hle : p1 + 1 ≤ 2 * m := by omega
        have hmul : q * (p1 + 1) ≤ q * (2 * m) := Nat.mul_le_mul_left q hle
        have hcomm : q * (2 * m) = 2 * m * q := Nat.mul_comm q (2 * m)
        omega
    omega
  have hm_eq : phiU u m = m :=
    phiU_eq_of_all_coprime u m (fun x hx1 hx2 => hp1_min x hx1 (by omega))
  have h2m_eq : phiU u (2 * m) = 2 * m :=
    phiU_eq_of_all_coprime u (2 * m) (fun x hx1 hx2 => hp1_min x hx1 (by omega))
  have h2m_le_div : 2 * m ≤ 2 * u / q := by
    have hmq_le : q * m ≤ u := Nat.mul_div_le u q
    have h2 : q * (2 * m) ≤ 2 * u := by
      have : q * (2 * m) = 2 * (q * m) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h2)
  calc 2 * phiU u m = 2 * m := by rw [hm_eq]
    _ = phiU u (2 * m) := h2m_eq.symm
    _ ≤ phiU u (2 * u / q) := phiU_mono u h2m_le_div

/-! ### Exact Balance Identity for P^2 > 4u -/

def dirtyPrimesIn {u : Nat} (vc : ValidSolution u) (lo hi : Nat) : List Nat :=
  (List.range (hi - lo)).filterMap fun k =>
    let q := lo + k
    if isPrimeB q && (Nat.gcd q u == 1) && !vc.g q then some q else none

def dirtyCount {u : Nat} (vc : ValidSolution u) (N : Nat) : Nat :=
  ((List.range N).filter (fun i => (Nat.gcd (i + 1) u == 1) && !vc.g (i + 1))).length

private theorem dirtyCount_two_u {u : Nat} (vc : ValidSolution u) :
    dirtyCount vc (2 * u) = 2 * dirtyCount vc u := by
  unfold dirtyCount
  have hsplit : List.range (2 * u) = List.range u ++ (List.range u).map (fun i => i + u) := by
    have h2 : 2 * u = u + u := by omega
    rw [h2, List.range_add]
    congr 1
    apply List.map_congr_left
    intro i _; omega
  rw [hsplit, List.filter_append, List.length_append, List.filter_map, List.length_map]
  have hcongr :
      (List.range u).filter ((fun i => (Nat.gcd (i + 1) u == 1) && !vc.g (i + 1)) ∘ fun i => i + u) =
      (List.range u).filter (fun i => (Nat.gcd (i + 1) u == 1) && !vc.g (i + 1)) := by
    congr 1
    funext i
    dsimp only [Function.comp]
    have h1 : i + u + 1 = (i + 1) + 1 * u := by omega
    rw [h1, gcd_add_mul_right, g_add_mul_u]
  rw [hcongr]
  omega

private theorem list_sum_map_zero {α : Type} (ys : List α) :
    (ys.map (fun _ => (0 : Nat))).sum = 0 := by
  induction ys with
  | nil => rfl
  | cons _ ys ih => simp [ih]

private theorem list_sum_map_add {α : Type} (ys : List α) (f g : α → Nat) :
    (ys.map (fun y => f y + g y)).sum = (ys.map f).sum + (ys.map g).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp [List.map, List.sum_cons, ih]
    omega

private theorem list_sum_map_indicator_of_not_mem (ys : List Nat) (a : Nat) (h : a ∉ ys) :
    (ys.map (fun y => if a == y then 1 else 0)).sum = 0 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hne : a ≠ y := fun heq => h (heq ▸ List.mem_cons_self)
    have hnm : a ∉ ys := fun hm => h (List.mem_cons_of_mem y hm)
    have hbeq : (a == y) = false := by
      cases hb : (a == y) with
      | false => rfl
      | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    rw [List.map_cons, List.sum_cons, hbeq, ih hnm]
    rfl

private theorem list_sum_map_indicator (ys : List Nat) (a : Nat)
    (hmem : a ∈ ys) (hpw : ys.Pairwise (· ≠ ·)) :
    (ys.map (fun y => if a == y then 1 else 0)).sum = 1 := by
  induction ys with
  | nil => cases hmem
  | cons y ys ih =>
    have ⟨hforall, hpw'⟩ := List.pairwise_cons.mp hpw
    by_cases hay : a = y
    · subst hay
      have hnm : a ∉ ys := fun hm => hforall a hm rfl
      rw [List.map_cons, List.sum_cons, beq_self_eq_true, list_sum_map_indicator_of_not_mem ys a hnm]
      rfl
    · have hmem' : a ∈ ys := by
        cases hmem with
        | head => exact False.elim (hay rfl)
        | tail _ hm => exact hm
      have hbeq : (a == y) = false := by
        cases hb : (a == y) with
        | false => rfl
        | true => exact False.elim (hay (Nat.eq_of_beq_eq_true hb))
      rw [List.map_cons, List.sum_cons, hbeq, ih hmem' hpw']
      rfl

private theorem list_filter_length_sum_partition {α : Type} (xs : List α) (ys : List Nat)
    (f : α → Nat) (hf_mem : ∀ x ∈ xs, f x ∈ ys) (hpw : ys.Pairwise (· ≠ ·)) :
    xs.length = (ys.map (fun y => (xs.filter (fun x => f x == y)).length)).sum := by
  induction xs with
  | nil =>
    simp [list_sum_map_zero]
  | cons x xs ih =>
    have hfx : f x ∈ ys := hf_mem x List.mem_cons_self
    have hxs : ∀ a ∈ xs, f a ∈ ys := fun a ha => hf_mem a (List.mem_cons_of_mem x ha)
    have hstep : (ys.map (fun y => ((x :: xs).filter (fun a => f a == y)).length)) =
                 (ys.map (fun y => (if f x == y then 1 else 0) + (xs.filter (fun a => f a == y)).length)) := by
      apply List.map_congr_left
      intro y _
      cases hb : (f x == y) with
      | true => simp [List.filter, hb]; omega
      | false => simp [List.filter, hb]
    rw [hstep, list_sum_map_add, list_sum_map_indicator ys (f x) hfx hpw, ← ih hxs]
    simp [Nat.add_comm]

private theorem mem_dirtyPrimesIn_iff {u lo hi q : Nat} (vc : ValidSolution u) :
    q ∈ dirtyPrimesIn vc lo hi ↔ lo ≤ q ∧ q < hi ∧ IsPrime q ∧ IsDirty vc q := by
  unfold dirtyPrimesIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hsome⟩
    have hk_lt : k < hi - lo := List.mem_range.mp hk
    dsimp only at hsome
    split at hsome
    · rename_i hcond
      injection hsome with hqeq
      subst hqeq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨hp, hcop⟩, hg⟩
      exact ⟨by omega, by omega, (isPrimeB_iff _).mp hp, Nat.eq_of_beq_eq_true hcop, hg⟩
    · cases hsome
  · rintro ⟨hlo, hhi, hqp, hcop, hg⟩
    refine ⟨q - lo, List.mem_range.mpr (by omega), ?_⟩
    have hadd : lo + (q - lo) = q := by omega
    have hpb : isPrimeB q = true := (isPrimeB_iff q).mpr hqp
    have hcb : (Nat.gcd q u == 1) = true := beq_iff_eq.mpr hcop
    simp [hadd, hpb, hcb, hg]

private theorem pairwise_ne_of_filterMap_add {n lo : Nat} (p : Nat → Bool) :
    ((List.range n).filterMap (fun k => if p (lo + k) then some (lo + k) else none)).Pairwise (· ≠ ·) := by
  induction n generalizing lo with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.filterMap_cons]
    have htail : ((List.range n).map Nat.succ).filterMap
        (fun k => if p (lo + k) then some (lo + k) else none) =
        (List.range n).filterMap (fun k => if p ((lo + 1) + k) then some ((lo + 1) + k) else none) := by
      rw [List.filterMap_map]
      congr 1
      funext k
      have h : lo + (k + 1) = (lo + 1) + k := by omega
      simp [h]
    rw [htail]
    cases hp0 : p (lo + 0) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (lo := lo + 1)
    | true =>
      simp only [↓reduceIte]
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih (lo := lo + 1)⟩
      intro z hz
      rw [List.mem_filterMap] at hz
      obtain ⟨k, _, hk⟩ := hz
      split at hk
      · injection hk with hzeq
        omega
      · cases hk

private theorem dirtyPrimesIn_pairwise_ne {u lo hi : Nat} (vc : ValidSolution u) :
    (dirtyPrimesIn vc lo hi).Pairwise (· ≠ ·) :=
  pairwise_ne_of_filterMap_add (fun q => isPrimeB q && (Nat.gcd q u == 1) && !vc.g q)

private theorem dirtyPrimesIn_split {u : Nat} (vc : ValidSolution u) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) :
    dirtyPrimesIn vc a c = dirtyPrimesIn vc a b ++ dirtyPrimesIn vc b c := by
  unfold dirtyPrimesIn
  have hlen : c - a = (b - a) + (c - b) := by omega
  rw [hlen, List.range_add, List.filterMap_append, List.filterMap_map]
  congr 1
  congr 1
  funext k
  have h : a + ((b - a) + k) = b + k := by omega
  simp [h]

private theorem count_coprime_multiples_eq_phiU (u q N : Nat) (hq : 1 ≤ q) (hq_cop : Nat.gcd q u = 1) :
    ((List.range N).filter (fun i => (Nat.gcd (i + 1) u == 1) && ((i + 1) % q == 0))).length =
    phiU u (N / q) := by
  induction N with
  | zero => simp [phiU]
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hdvd : (N + 1) % q = 0
    · have hdiv_eq : (N + 1) / q = N / q + 1 := by
        have h1 := Nat.div_add_mod (N + 1) q
        have h2 := Nat.div_add_mod N q
        have hmod2 : N % q < q := Nat.mod_lt N (by omega)
        have hge : q * (N / q + 1) = q * (N / q) + q := by rw [Nat.mul_add, Nat.mul_one]
        have hgt : q * (N / q) < q * ((N + 1) / q) := by omega
        have hle : q * ((N + 1) / q) ≤ q * (N / q + 1) := by omega
        have hlt2 : N / q < (N + 1) / q := by
          by_cases h : N / q < (N + 1) / q
          · exact h
          · exfalso
            have : (N + 1) / q ≤ N / q := by omega
            have := Nat.mul_le_mul_left q this
            omega
        have hle2 : (N + 1) / q ≤ N / q + 1 := by
          by_cases h : (N + 1) / q ≤ N / q + 1
          · exact h
          · exfalso
            have : N / q + 2 ≤ (N + 1) / q := by omega
            have : q * (N / q + 2) ≤ q * ((N + 1) / q) := Nat.mul_le_mul_left q this
            have : q * (N / q + 2) = q * (N / q + 1) + q := by rw [Nat.mul_add, Nat.mul_add]; omega
            omega
        omega
      rw [hdiv_eq, phiU_succ]
      have hN1_eq : N + 1 = q * (N / q + 1) := by
        have h1 := Nat.div_add_mod (N + 1) q
        rw [hdvd, hdiv_eq] at h1
        omega
      have hcop_iff : (Nat.gcd (N + 1) u == 1) = (Nat.gcd (N / q + 1) u == 1) := by
        rw [hN1_eq]
        cases h1 : (Nat.gcd (N / q + 1) u == 1) with
        | true =>
          have hc := Nat.eq_of_beq_eq_true h1
          exact beq_iff_eq.mpr (Nat.Coprime.mul_left hq_cop hc)
        | false =>
          cases h2 : (Nat.gcd (q * (N / q + 1)) u == 1) with
          | false => rfl
          | true =>
            have hc := Nat.eq_of_beq_eq_true h2
            have hc' : Nat.gcd (N / q + 1) u = 1 :=
              coprime_of_dvd_left ⟨q, Nat.mul_comm q (N / q + 1)⟩ hc
            rw [beq_iff_eq.mpr hc'] at h1
            cases h1
      have hmb : ((N + 1) % q == 0) = true := beq_iff_eq.mpr hdvd
      cases hcb : (Nat.gcd (N / q + 1) u == 1) with
      | true =>
        have hcb' : (Nat.gcd (N + 1) u == 1) = true := hcop_iff.trans hcb
        simp [List.filter, hmb, hcb']
      | false =>
        have hcb' : (Nat.gcd (N + 1) u == 1) = false := hcop_iff.trans hcb
        simp [List.filter, hmb, hcb']
    · have hdiv_eq : (N + 1) / q = N / q := by
        have h1 := Nat.div_add_mod (N + 1) q
        have h2 := Nat.div_add_mod N q
        have hmod1 : (N + 1) % q < q := Nat.mod_lt (N + 1) (by omega)
        have hmod2 : N % q < q := Nat.mod_lt N (by omega)
        have hle1 : N / q ≤ (N + 1) / q := Nat.div_le_div_right (by omega)
        have hle2 : (N + 1) / q ≤ N / q := by
          by_cases h : (N + 1) / q ≤ N / q
          · exact h
          · exfalso
            have : N / q + 1 ≤ (N + 1) / q := by omega
            have := Nat.mul_le_mul_left q this
            have : q * (N / q + 1) = q * (N / q) + q := by rw [Nat.mul_add, Nat.mul_one]
            omega
        omega
      have hbeq : ((N + 1) % q == 0) = false := by
        cases hb : ((N + 1) % q == 0) with
        | false => rfl
        | true => exact False.elim (hdvd (Nat.eq_of_beq_eq_true hb))
      rw [hdiv_eq]
      simp [List.filter, hbeq]

private theorem dirtyCount_eq_sum_phiU {u P N : Nat} (vc : ValidSolution u)
    (hP : IsPMin vc P) (hPsq : P * P > 4 * u) (hN : N < 4 * u) :
    dirtyCount vc N =
      ((dirtyPrimesIn vc 0 (N + 1)).map (fun q => phiU u (N / q))).sum := by
  let ys := dirtyPrimesIn vc 0 (N + 1)
  let xs := (List.range N).filter (fun i => (Nat.gcd (i + 1) u == 1) && !vc.g (i + 1))
  let f : Nat → Nat := fun i => (ys.find? (fun q => (i + 1) % q == 0)).getD 0
  have hfx_spec : ∀ i ∈ xs, f i ∈ ys ∧ f i ∣ (i + 1) := by
    intro i hi
    have hi' := List.mem_filter.mp hi
    have hi_lt : i < N := List.mem_range.mp hi'.1
    have hcond := hi'.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have hdirty : IsDirty vc (i + 1) := ⟨Nat.eq_of_beq_eq_true hcond.1, hcond.2⟩
    obtain ⟨q, hqp, _, hqd, hqdvd, _⟩ :=
      (dirty_iff_exists_unique_dirty_prime_dvd vc hP hPsq (by omega) (by omega) hdirty.1).mp hdirty
    have hqle : q ≤ i + 1 := Nat.le_of_dvd (by omega) hqdvd
    have hq_mem : q ∈ ys := (mem_dirtyPrimesIn_iff vc).mpr ⟨Nat.zero_le q, by omega, hqp, hqd⟩
    have hfind_some : (ys.find? (fun r => (i + 1) % r == 0)).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨q, hq_mem, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hqdvd)⟩
    cases hfind : ys.find? (fun r => (i + 1) % r == 0) with
    | none => simp [hfind] at hfind_some
    | some r =>
      have hr_mem : r ∈ ys := List.mem_of_find?_eq_some hfind
      have hr_mod := List.find?_some hfind
      have hr_dvd : r ∣ (i + 1) := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hr_mod)
      simp only [f, hfind, Option.getD_some]
      exact ⟨hr_mem, hr_dvd⟩
  have hpart := list_filter_length_sum_partition xs ys f (fun i hi => (hfx_spec i hi).1)
    (dirtyPrimesIn_pairwise_ne vc)
  change xs.length = (ys.map (fun q => phiU u (N / q))).sum
  rw [hpart]
  congr 1
  apply List.map_congr_left
  intro q hq_mem
  have ⟨_, _, hqp, hqd⟩ := (mem_dirtyPrimesIn_iff vc).mp hq_mem
  have hfilter_eq :
      xs.filter (fun i => f i == q) =
      (List.range N).filter (fun i => (Nat.gcd (i + 1) u == 1) && ((i + 1) % q == 0)) := by
    simp only [xs, List.filter_filter]
    apply List.filter_congr
    intro i hi
    have hi_lt : i < N := List.mem_range.mp hi
    by_cases hcop : Nat.gcd (i + 1) u = 1
    · have hcb : (Nat.gcd (i + 1) u == 1) = true := beq_iff_eq.mpr hcop
      by_cases hdvd : q ∣ (i + 1)
      · have hmb : ((i + 1) % q == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
        have hdirty_i : IsDirty vc (i + 1) := by
          obtain ⟨m, hm⟩ := hdvd
          have hcop_m : Nat.gcd m u = 1 := coprime_of_dvd_left ⟨q, by rw [Nat.mul_comm, ← hm]⟩ hcop
          have hmw := vc.mult_win q m hqd.1 hcop_m (by omega)
          rw [← hm, hqd.2, Bool.false_and] at hmw
          exact ⟨hcop, hmw⟩
        have hi_in_xs : i ∈ xs := List.mem_filter.mpr ⟨hi, by simp [hcb, hdirty_i.2]⟩
        have ⟨hf_mem, hf_dvd⟩ := hfx_spec i hi_in_xs
        have ⟨_, _, hfp, hfd⟩ := (mem_dirtyPrimesIn_iff vc).mp hf_mem
        have hfeq : f i = q :=
          unique_large_prime_factor_in_4u hPsq (by omega) (by omega) hfp hqp
            (pMin_le_of_dirty vc hP hfd) (pMin_le_of_dirty vc hP hqd) hf_dvd hdvd
        simp [hcb, hdirty_i.2, hfeq, hmb]
      · have hmb : ((i + 1) % q == 0) = false := by
          cases hb : ((i + 1) % q == 0) with
          | false => rfl
          | true => exact False.elim (hdvd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))
        by_cases hgi : vc.g (i + 1) = false
        · have hi_in_xs : i ∈ xs := List.mem_filter.mpr ⟨hi, by simp [hcb, hgi]⟩
          have ⟨_, hf_dvd⟩ := hfx_spec i hi_in_xs
          have hfne : f i ≠ q := fun heq => hdvd (heq ▸ hf_dvd)
          have hfb : (f i == q) = false := by
            cases hb : (f i == q) with
            | false => rfl
            | true => exact False.elim (hfne (Nat.eq_of_beq_eq_true hb))
          simp [hcb, hgi, hfb, hmb]
        · have hgi_t : vc.g (i + 1) = true := by cases h : vc.g (i + 1) <;> simp_all
          simp [hcb, hgi_t, hmb]
    · have hcb : (Nat.gcd (i + 1) u == 1) = false := by
        cases hb : (Nat.gcd (i + 1) u == 1) with
        | false => rfl
        | true => exact False.elim (hcop (Nat.eq_of_beq_eq_true hb))
      simp [hcb]
  rw [hfilter_eq]
  exact count_coprime_multiples_eq_phiU u q N (by have := hqp.1; omega) hqd.1

theorem balance_identity_D1_D0 {u P : Nat} (vc : ValidSolution u)
    (hP : IsPMin vc P) (hPsq : P * P > 4 * u) :
    (dirtyPrimesIn vc u (2 * u)).length +
      ((dirtyPrimesIn vc 0 u).map (fun q => phiU u (2 * u / q))).sum =
    ((dirtyPrimesIn vc 0 u).map (fun q => 2 * phiU u (u / q))).sum := by
  have hu3 := vc.ge_three
  have h1 := dirtyCount_eq_sum_phiU vc hP hPsq (by omega : u < 4 * u)
  have h2 := dirtyCount_eq_sum_phiU vc hP hPsq (by omega : 2 * u < 4 * u)
  have hdup := dirtyCount_two_u vc
  have hdp_u : dirtyPrimesIn vc 0 (u + 1) = dirtyPrimesIn vc 0 u := by
    rw [dirtyPrimesIn_split vc 0 u (u + 1) (Nat.zero_le u) (by omega)]
    have hempty : dirtyPrimesIn vc u (u + 1) = [] := by
      unfold dirtyPrimesIn
      have h1' : u + 1 - u = 1 := by omega
      rw [h1']
      simp [List.range_succ]
      intro _ hu1
      omega
    rw [hempty, List.append_nil]
  have hdp_2u : dirtyPrimesIn vc 0 (2 * u + 1) = dirtyPrimesIn vc 0 (2 * u) := by
    rw [dirtyPrimesIn_split vc 0 (2 * u) (2 * u + 1) (Nat.zero_le _) (by omega)]
    have hempty : dirtyPrimesIn vc (2 * u) (2 * u + 1) = [] := by
      unfold dirtyPrimesIn
      have h1' : 2 * u + 1 - 2 * u = 1 := by omega
      rw [h1']
      have hgcd : Nat.gcd (2 * u) u = u := by
        have : 2 * u = 0 + 2 * u := by omega
        rw [this, gcd_add_mul_right, Nat.gcd_zero_left]
      simp [List.range_succ]
      intro _ hu1
      omega
    rw [hempty, List.append_nil]
  rw [hdp_u] at h1
  rw [hdp_2u, dirtyPrimesIn_split vc 0 u (2 * u) (Nat.zero_le u) (by omega),
      List.map_append, List.sum_append] at h2
  have hD1_sum : ((dirtyPrimesIn vc u (2 * u)).map (fun q => phiU u (2 * u / q))).sum =
                 (dirtyPrimesIn vc u (2 * u)).length := by
    have hmap : (dirtyPrimesIn vc u (2 * u)).map (fun q => phiU u (2 * u / q)) =
                (dirtyPrimesIn vc u (2 * u)).map (fun _ => 1) := by
      apply List.map_congr_left
      intro q hq_mem
      have ⟨hlo, hhi, _, hqd⟩ := (mem_dirtyPrimesIn_iff vc).mp hq_mem
      have hq_ne_u : q ≠ u := by
        intro heq; subst heq
        have := hqd.1; rw [Nat.gcd_self] at this; omega
      have hdiv1 : 2 * u / q = 1 := by
        have hle : 1 ≤ 2 * u / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hlt : 2 * u / q < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      rw [hdiv1]
      exact phiU_eq_of_all_coprime u 1 (fun m hm1 hm2 => by
        have : m = 1 := by omega
        subst this; exact Nat.gcd_one_left u)
    rw [hmap]
    clear hmap
    induction dirtyPrimesIn vc u (2 * u) with
    | nil => rfl
    | cons _ tl ih => simp [List.sum_cons, ih]; omega
  rw [hD1_sum] at h2
  have hmul2 : ∀ (ls : List Nat) (f : Nat → Nat),
      2 * (ls.map f).sum = (ls.map (fun x => 2 * f x)).sum := by
    intro ls f
    induction ls with
    | nil => simp
    | cons x tl ih =>
      simp [List.sum_cons, Nat.mul_add, ih]
  rw [h2, h1, hmul2] at hdup
  omega

/-! ## Block 3: K1 Theorem 3.3(2) (Elementary Prime-Power Kernel Collapse) -/

theorem prime_power_kernel_collapse {u m D0 : Nat} (vc : ValidSolution u)
    (hu_eq : u = m * D0)
    (h_same_primes : ∀ p, IsPrime p → (p ∣ m ↔ p ∣ u))
    (hH0 : ∀ h, 1 ≤ h → h < u → h % m = 1 → InStab vc h) :
    ∀ a, Nat.gcd a u = 1 →
      let a0 := a % m
      1 ≤ a0 ∧ a0 < m ∧ Nat.gcd a0 u = 1 ∧ D0 * a0 < u ∧
      ∃ h, 1 ≤ h ∧ h < u ∧ h % m = 1 ∧ InStab vc h ∧ (a * h) % u = a0 := by
  have hu3 := vc.ge_three
  obtain ⟨pu, hpu_prime, hpu_dvd_u⟩ := exists_prime_dvd u (by omega)
  have hpu_dvd_m : pu ∣ m := (h_same_primes pu hpu_prime).mpr hpu_dvd_u
  have hm_ge2 : 2 ≤ m := by
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hu_eq; omega
    have : pu ≤ m := Nat.le_of_dvd (by omega) hpu_dvd_m
    have := hpu_prime.1
    omega
  have hD0_ge1 : 1 ≤ D0 := by
    by_cases h1 : 1 ≤ D0
    · exact h1
    · exfalso
      have : D0 = 0 := by omega
      subst this; simp at hu_eq; omega
  have hm_le_u : m ≤ u := by
    calc m = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * D0 := Nat.mul_le_mul_left m hD0_ge1
      _ = u := hu_eq.symm
  intro a ha_cop
  dsimp only
  let a0 := a % m
  have ha0_lt_m : a0 < m := Nat.mod_lt a (by omega)
  have ha0_cop_m : Nat.gcd a0 m = 1 := by
    rw [gcd_mod_eq]
    exact Nat.Coprime.coprime_dvd_right ⟨D0, hu_eq⟩ ha_cop
  have ha0_cop_u : Nat.gcd a0 u = 1 := by
    by_cases hc : Nat.gcd a0 u = 1
    · exact hc
    · exfalso
      have hg_pos : 0 < Nat.gcd a0 u := Nat.gcd_pos_of_pos_right a0 (by omega)
      have hg_ge2 : 2 ≤ Nat.gcd a0 u := by omega
      obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd (Nat.gcd a0 u) hg_ge2
      have hp_a0 : p ∣ a0 := Nat.dvd_trans hpdvd (Nat.gcd_dvd_left a0 u)
      have hp_u : p ∣ u := Nat.dvd_trans hpdvd (Nat.gcd_dvd_right a0 u)
      have hp_m : p ∣ m := (h_same_primes p hp).mpr hp_u
      have hp_gcd : p ∣ Nat.gcd a0 m := Nat.dvd_gcd hp_a0 hp_m
      rw [ha0_cop_m] at hp_gcd
      have : p ≤ 1 := Nat.le_of_dvd (by omega) hp_gcd
      have := hp.1
      omega
  have ha0_ge1 : 1 ≤ a0 := by
    by_cases h1 : 1 ≤ a0
    · exact h1
    · exfalso
      have ha0_eq0 : a0 = 0 := by omega
      rw [ha0_eq0, Nat.gcd_zero_left] at ha0_cop_u
      omega
  have hD0a0_lt : D0 * a0 < u := by
    have : D0 * a0 < D0 * m := Nat.mul_lt_mul_of_pos_left ha0_lt_m (by omega)
    rw [Nat.mul_comm D0 m] at this
    omega
  obtain ⟨ainv, _, hainv_mod⟩ := exists_mod_inv (by omega : 1 ≤ u) ha_cop
  have h1mod_u : 1 % u = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod_u] at hainv_mod
  let h := (a0 * ainv) % u
  have hh_lt : h < u := Nat.mod_lt _ (by omega)
  have hmod_m_u : ∀ x, (x % u) % m = x % m := by
    intro x
    rw [hu_eq, Nat.mod_mul_right_mod]
  have hh_mod_m : h % m = 1 := by
    change ((a0 * ainv) % u) % m = 1
    rw [hmod_m_u, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have : (a * ainv) % m = ((a * ainv) % u) % m := (hmod_m_u (a * ainv)).symm
    rw [this, hainv_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hh_ge1 : 1 ≤ h := by
    by_cases h1 : 1 ≤ h
    · exact h1
    · exfalso
      have heq : h = 0 := by omega
      rw [heq, Nat.zero_mod] at hh_mod_m
      omega
  have hh_stab : InStab vc h := hH0 h hh_ge1 hh_lt hh_mod_m
  have hah_eq : (a * h) % u = a0 := by
    change (a * ((a0 * ainv) % u)) % u = a0
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hcomm : a * (a0 * ainv) = a0 * (a * ainv) := by
      rw [← Nat.mul_assoc, Nat.mul_comm a a0, Nat.mul_assoc]
    rw [hcomm, Nat.mul_mod, hainv_mod, Nat.mul_one, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨ha0_ge1, ha0_lt_m, ha0_cop_u, hD0a0_lt, h, hh_ge1, hh_lt, hh_mod_m, hh_stab, hah_eq⟩

/-! ## Block 4: K2 Theorems K2-1, K2-4(c), K2-4(d) -/

/-! ### K2-1: Zone 2 Single-Coset Reduction -/

def inStabB {u : Nat} (vc : ValidSolution u) (h : Nat) : Bool :=
  (Nat.gcd h u == 1) &&
    (List.range u).all (fun x => if Nat.gcd x u == 1 then vc.g (h * x) == vc.g x else true)

theorem inStabB_iff {u : Nat} (vc : ValidSolution u) (h : Nat) :
    inStabB vc h = true ↔ InStab vc h := by
  unfold inStabB InStab
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hcop, hall⟩
    refine ⟨hcop, ?_⟩
    intro x hx
    let r := x % u
    have hr_mem : r ∈ List.range u := List.mem_range.mpr (Nat.mod_lt x (by have := vc.ge_three; omega))
    have hr_cop : Nat.gcd r u = 1 := by rw [gcd_mod_eq]; exact hx
    have hr_eq := hall r hr_mem
    simp [hr_cop] at hr_eq
    have hmod : (h * x) % u = (h * r) % u := by
      change (h * x) % u = (h * (x % u)) % u
      rw [Nat.mul_mod h x, Nat.mul_mod h (x % u), Nat.mod_mod]
    rw [g_eq_of_mod_eq vc hmod, hr_eq, vc.periodic]
  · rintro ⟨hcop, hall⟩
    refine ⟨hcop, ?_⟩
    intro x _
    by_cases hx : Nat.gcd x u = 1
    · simp [hx, hall x hx]
    · simp [hx]

def inCosetB {u : Nat} (vc : ValidSolution u) (d0 n : Nat) : Bool :=
  (Nat.gcd n u == 1) &&
    (List.range u).any (fun h => inStabB vc h && (n % u == (d0 * h) % u))

theorem inCosetB_iff {u : Nat} (vc : ValidSolution u) (d0 n : Nat) :
    inCosetB vc d0 n = true ↔ (Nat.gcd n u = 1 ∧ ∃ h, InStab vc h ∧ n % u = (d0 * h) % u) := by
  unfold inCosetB
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  constructor
  · rintro ⟨hcop, h, _, hs, hmod⟩
    exact ⟨hcop, h, (inStabB_iff vc h).mp hs, hmod⟩
  · rintro ⟨hcop, h, hs, hmod⟩
    let h' := h % u
    have hh'_mem : h' ∈ List.range u :=
      List.mem_range.mpr (Nat.mod_lt h (by have := vc.ge_three; omega))
    have hh'_stab : InStab vc h' := inStab_of_mod_eq vc (Nat.mod_mod h u).symm hs
    have hh'_mod : n % u = (d0 * h') % u := by
      rw [hmod, Nat.mul_mod d0 h, Nat.mul_mod d0 h', Nat.mod_mod]
    exact ⟨hcop, h', hh'_mem, (inStabB_iff vc h').mpr hh'_stab, hh'_mod⟩

theorem zone2_single_coset_reduction {u P qH d0 : Nat} (vc : ValidSolution u)
    (hP : IsPMin vc P) (hqH : IsQH vc qH) (hPqH : P * qH > 4 * u) (hd0 : IsDirty vc d0) :
    ∃ vc' : ValidSolution u,
      (∀ n, vc'.g n = !inCosetB vc d0 n) ∧
      (∀ h, InStab vc' h ↔ InStab vc h) ∧
      (∀ q, IsPrime q → q < P → Nat.gcd q u = 1 → IsClean vc' q) := by
  have hu3 := vc.ge_three
  have h_coset_dirty : ∀ n, inCosetB vc d0 n = true → IsDirty vc n := by
    intro n hn
    obtain ⟨hcop, h, hh, hmod⟩ := (inCosetB_iff vc d0 n).mp hn
    refine ⟨hcop, ?_⟩
    rw [g_eq_of_mod_eq vc hmod, Nat.mul_comm, hh.2 d0 hd0.1, hd0.2]
  have h_periodic : ∀ n, (!inCosetB vc d0 (n % u)) = (!inCosetB vc d0 n) := by
    intro n
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [inCosetB_iff, inCosetB_iff, gcd_mod_eq, Nat.mod_mod]
  have h_g_one : (!inCosetB vc d0 1) = true := by
    cases h : inCosetB vc d0 1 with
    | false => rfl
    | true =>
      exfalso
      have hd1 := h_coset_dirty 1 h
      have h1 := hd1.2
      rw [vc.g_one] at h1
      cases h1
  have h_nontriv : ∃ x, Nat.gcd x u = 1 ∧ (!inCosetB vc d0 x) = false := by
    refine ⟨d0, hd0.1, ?_⟩
    have hc : inCosetB vc d0 d0 = true := by
      rw [inCosetB_iff]
      exact ⟨hd0.1, 1, inStab_one vc, by simp⟩
    simp [hc]
  have h_mult_win : ∀ a b, Nat.gcd a u = 1 → Nat.gcd b u = 1 → a * b < 4 * u →
      (!inCosetB vc d0 (a * b)) = ((!inCosetB vc d0 a) && (!inCosetB vc d0 b)) := by
    intro a b ha_cop hb_cop hab_lt
    have hab_cop : Nat.gcd (a * b) u = 1 := Nat.Coprime.mul_left ha_cop hb_cop
    have ha_pos : 1 ≤ a := by
      by_cases h1 : 1 ≤ a
      · exact h1
      · exfalso
        have : a = 0 := by omega
        subst this; simp at ha_cop; omega
    have hb_pos : 1 ≤ b := by
      by_cases h1 : 1 ≤ b
      · exact h1
      · exfalso
        have : b = 0 := by omega
        subst this; simp at hb_cop; omega
    have hiff : inCosetB vc d0 (a * b) = true ↔
                inCosetB vc d0 a = true ∨ inCosetB vc d0 b = true := by
      constructor
      · intro hab_in
        have hab_dirty := h_coset_dirty (a * b) hab_in
        have hmw := vc.mult_win a b ha_cop hb_cop hab_lt
        rw [hab_dirty.2] at hmw
        obtain ⟨_, h, hh, hmod_ab⟩ := (inCosetB_iff vc d0 (a * b)).mp hab_in
        have hor : vc.g a = false ∨ vc.g b = false := by
          cases hga : vc.g a with
          | false => exact Or.inl rfl
          | true =>
            cases hgb : vc.g b with
            | false => exact Or.inr rfl
            | true => rw [hga, hgb] at hmw; cases hmw
        rcases hor with hga | hgb
        · left
          have ha_ge_P : P ≤ a := pMin_le_of_dirty vc hP ⟨ha_cop, hga⟩
          have hb_lt_qH : b < qH := by
            by_cases hlt : b < qH
            · exact hlt
            · exfalso
              have : P * qH ≤ a * b := Nat.mul_le_mul ha_ge_P (by omega)
              omega
          have hb_stab : InStab vc b := hqH.2.2.2 b hb_pos hb_lt_qH hb_cop
          obtain ⟨binv, _, hbinv_mod, hbinv_stab⟩ := inStab_inv vc hb_stab
          rw [inCosetB_iff]
          refine ⟨ha_cop, h * binv, inStab_mul vc hh hbinv_stab, ?_⟩
          have h1 : (a * b * binv) % u = a % u := by
            rw [Nat.mul_assoc, Nat.mul_mod, hbinv_mod, Nat.mul_one, Nat.mod_mod]
          have h2 : (a * b * binv) % u = (d0 * (h * binv)) % u := by
            rw [Nat.mul_mod (a * b) binv, hmod_ab, ← Nat.mul_mod, Nat.mul_assoc]
          exact h1.symm.trans h2
        · right
          have hb_ge_P : P ≤ b := pMin_le_of_dirty vc hP ⟨hb_cop, hgb⟩
          have ha_lt_qH : a < qH := by
            by_cases hlt : a < qH
            · exact hlt
            · exfalso
              have : P * qH ≤ b * a := Nat.mul_le_mul hb_ge_P (by omega)
              rw [Nat.mul_comm b a] at this
              omega
          have ha_stab : InStab vc a := hqH.2.2.2 a ha_pos ha_lt_qH ha_cop
          obtain ⟨ainv, _, hainv_mod, hainv_stab⟩ := inStab_inv vc ha_stab
          rw [inCosetB_iff]
          refine ⟨hb_cop, h * ainv, inStab_mul vc hh hainv_stab, ?_⟩
          have h1 : (b * a * ainv) % u = b % u := by
            rw [Nat.mul_assoc, Nat.mul_mod, hainv_mod, Nat.mul_one, Nat.mod_mod]
          have h2 : (b * a * ainv) % u = (d0 * (h * ainv)) % u := by
            rw [Nat.mul_comm b a, Nat.mul_mod (a * b) ainv, hmod_ab, ← Nat.mul_mod, Nat.mul_assoc]
          exact h1.symm.trans h2
      · rintro (ha_in | hb_in)
        · have ha_dirty := h_coset_dirty a ha_in
          have ha_ge_P : P ≤ a := pMin_le_of_dirty vc hP ha_dirty
          have hb_lt_qH : b < qH := by
            by_cases hlt : b < qH
            · exact hlt
            · exfalso
              have : P * qH ≤ a * b := Nat.mul_le_mul ha_ge_P (by omega)
              omega
          have hb_stab : InStab vc b := hqH.2.2.2 b hb_pos hb_lt_qH hb_cop
          obtain ⟨_, h, hh, hmod_a⟩ := (inCosetB_iff vc d0 a).mp ha_in
          rw [inCosetB_iff]
          refine ⟨hab_cop, h * b, inStab_mul vc hh hb_stab, ?_⟩
          rw [Nat.mul_mod, hmod_a, ← Nat.mul_mod, Nat.mul_assoc]
        · have hb_dirty := h_coset_dirty b hb_in
          have hb_ge_P : P ≤ b := pMin_le_of_dirty vc hP hb_dirty
          have ha_lt_qH : a < qH := by
            by_cases hlt : a < qH
            · exact hlt
            · exfalso
              have : P * qH ≤ b * a := Nat.mul_le_mul hb_ge_P (by omega)
              rw [Nat.mul_comm b a] at this
              omega
          have ha_stab : InStab vc a := hqH.2.2.2 a ha_pos ha_lt_qH ha_cop
          obtain ⟨_, h, hh, hmod_b⟩ := (inCosetB_iff vc d0 b).mp hb_in
          rw [inCosetB_iff]
          refine ⟨hab_cop, h * a, inStab_mul vc hh ha_stab, ?_⟩
          rw [Nat.mul_comm a b, Nat.mul_mod, hmod_b, ← Nat.mul_mod, Nat.mul_assoc]
    cases hab_b : inCosetB vc d0 (a * b) <;>
    cases ha_b : inCosetB vc d0 a <;>
    cases hb_b : inCosetB vc d0 b <;> simp_all
  let vc' : ValidSolution u := {
    odd_u    := vc.odd_u
    ge_three := vc.ge_three
    g        := fun n => !inCosetB vc d0 n
    periodic := h_periodic
    g_one    := h_g_one
    nontriv  := h_nontriv
    mult_win := h_mult_win
  }
  refine ⟨vc', fun _ => rfl, ?_, ?_⟩
  · intro h
    constructor
    · rintro ⟨_, hstab'⟩
      have hd0_in : inCosetB vc d0 d0 = true :=
        (inCosetB_iff vc d0 d0).mpr ⟨hd0.1, 1, inStab_one vc, by simp⟩
      have hhd0_eq : (!inCosetB vc d0 (h * d0)) = (!inCosetB vc d0 d0) := hstab' d0 hd0.1
      rw [hd0_in] at hhd0_eq
      have hhd0_in : inCosetB vc d0 (h * d0) = true := by
        cases hb : inCosetB vc d0 (h * d0) <;> simp [hb] at hhd0_eq ⊢
      obtain ⟨_, h0, hh0, hmod⟩ := (inCosetB_iff vc d0 (h * d0)).mp hhd0_in
      obtain ⟨d0inv, _, hd0inv_mod⟩ := exists_mod_inv (by omega : 1 ≤ u) hd0.1
      have h1mod : 1 % u = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod] at hd0inv_mod
      have hh_eq_h0 : h0 % u = h % u := by
        have h1 : (h * d0 * d0inv) % u = h % u := by
          rw [Nat.mul_assoc, Nat.mul_mod, hd0inv_mod, Nat.mul_one, Nat.mod_mod]
        have h2 : (d0 * h0 * d0inv) % u = h0 % u := by
          rw [Nat.mul_comm d0 h0, Nat.mul_assoc, Nat.mul_mod, hd0inv_mod, Nat.mul_one, Nat.mod_mod]
        have h3 : (h * d0 * d0inv) % u = (d0 * h0 * d0inv) % u := by
          rw [Nat.mul_mod (h * d0), hmod, ← Nat.mul_mod]
        exact h2.symm.trans (h3.symm.trans h1)
      exact inStab_of_mod_eq vc hh_eq_h0 hh0
    · intro hh
      refine ⟨hh.1, ?_⟩
      intro x hx
      show (!inCosetB vc d0 (h * x)) = (!inCosetB vc d0 x)
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [inCosetB_iff, inCosetB_iff]
      constructor
      · rintro ⟨_, h1, hh1, hmod⟩
        obtain ⟨hinv, _, hhinv_mod, hhinv_stab⟩ := inStab_inv vc hh
        refine ⟨hx, h1 * hinv, inStab_mul vc hh1 hhinv_stab, ?_⟩
        have h1' : (h * x * hinv) % u = x % u := by
          rw [Nat.mul_comm h x, Nat.mul_assoc, Nat.mul_mod, hhinv_mod, Nat.mul_one, Nat.mod_mod]
        have h2' : (h * x * hinv) % u = (d0 * (h1 * hinv)) % u := by
          rw [Nat.mul_mod (h * x), hmod, ← Nat.mul_mod, Nat.mul_assoc]
        exact h1'.symm.trans h2'
      · rintro ⟨_, h1, hh1, hmod⟩
        refine ⟨Nat.Coprime.mul_left hh.1 hx, h1 * h, inStab_mul vc hh1 hh, ?_⟩
        rw [Nat.mul_comm h x, Nat.mul_mod, hmod, ← Nat.mul_mod, Nat.mul_assoc]
  · intro q hqp hqlt hqcop
    refine ⟨hqcop, ?_⟩
    show (!inCosetB vc d0 q) = true
    cases hb : inCosetB vc d0 q with
    | false => rfl
    | true =>
      exfalso
      have hqd := h_coset_dirty q hb
      have hqc := hP.2.2 q hqp hqlt hqcop
      have h1 := hqd.2
      rw [hqc.2] at h1
      cases h1

/-! ### K2-4(c): Elementary Gap B Exclusion Windows -/

theorem gapb_elementary_exclusion_window {u P j m : Nat} (vc : ValidSolution u)
    (hP : IsPMin vc P) (hm : 2 ≤ m)
    (hm_ok : InStab vc m ∨ (IsClean vc m ∧ m * P < 4 * u)) :
    ¬ (j * u < m * P ∧ (m - 1) * P < j * u) := by
  rintro ⟨hlt1, hlt2⟩
  let r := m * P - j * u
  have hr1 : 1 ≤ r := by omega
  have hrP : r < P := by
    have : (m - 1) * P + P = m * P := by
      rw [Nat.sub_mul, Nat.one_mul]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left P (by omega))
    omega
  have hm_cop : Nat.gcd m u = 1 := by
    rcases hm_ok with hs | ⟨hc, _⟩
    · exact hs.1
    · exact hc.1
  have hmP_eq : r + j * u = m * P := by omega
  have hr_cop : Nat.gcd r u = 1 := by
    rw [← gcd_add_mul_right r j u, hmP_eq]
    exact Nat.Coprime.mul_left hm_cop hP.2.1.1
  have hr_clean := clean_of_lt_pMin vc hP hr1 hrP hr_cop
  have hg_true : vc.g (m * P) = true := by
    rw [← hmP_eq, g_add_mul_u, hr_clean.2]
  have hg_false : vc.g (m * P) = false := by
    rcases hm_ok with hs | ⟨hc, hlt4u⟩
    · rw [hs.2 P hP.2.1.1, hP.2.1.2]
    · rw [vc.mult_win m P hm_cop hP.2.1.1 hlt4u, hc.2, hP.2.1.2]; rfl
  rw [hg_true] at hg_false
  cases hg_false

theorem gapb_explicit_dyadic_windows {u P : Nat} (vc : ValidSolution u) (hP : IsPMin vc P) :
    ¬ (u < 8 * P ∧ 7 * P < u) ∧
    ¬ (3 * u < 16 * P ∧ 5 * P < u) ∧
    ¬ (u < 4 * P ∧ 3 * P < u) ∧
    ¬ (3 * u < 8 * P ∧ 7 * P < 3 * u) := by
  have h4 : InStab vc 4 := by
    have : 4 = 2 ^ 2 := rfl; rw [this]; exact inStab_pow vc (two_in_stab vc) 2
  have h8 : InStab vc 8 := by
    have : 8 = 2 ^ 3 := rfl; rw [this]; exact inStab_pow vc (two_in_stab vc) 3
  have h16 : InStab vc 16 := by
    have : 16 = 2 ^ 4 := rfl; rw [this]; exact inStab_pow vc (two_in_stab vc) 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using gapb_elementary_exclusion_window vc hP (j := 1) (m := 8) (by omega) (Or.inl h8)
  · intro ⟨h1, h2⟩
    exact gapb_elementary_exclusion_window vc hP (j := 3) (m := 16) (by omega) (Or.inl h16)
      ⟨h1, by omega⟩
  · simpa using gapb_elementary_exclusion_window vc hP (j := 1) (m := 4) (by omega) (Or.inl h4)
  · simpa using gapb_elementary_exclusion_window vc hP (j := 3) (m := 8) (by omega) (Or.inl h8)

/-! ### K2-4(d): Pairwise Distinctness of Dirty Primes Q_m | (m*P + u) -/

theorem dirty_primes_pairwise_distinct {u P m1 m2 Q1 Q2 : Nat} (vc : ValidSolution u)
    (hP : IsPMin vc P) (hm1 : 1 ≤ m1) (hm12 : m1 < m2) (hm2 : m2 < P)
    (hQ1p : IsPrime Q1) (hQ1d : IsDirty vc Q1)
    (hQ1dvd : Q1 ∣ (m1 * P + u)) (hQ2dvd : Q2 ∣ (m2 * P + u)) :
    Q1 ≠ Q2 := by
  intro heq
  subst heq
  have hle : m1 * P + u ≤ m2 * P + u := by
    have := Nat.mul_le_mul_right P (Nat.le_of_lt hm12)
    omega
  have hsub : (m2 * P + u) - (m1 * P + u) = (m2 - m1) * P := by
    rw [Nat.sub_mul]
    omega
  have hdvd_diff : Q1 ∣ (m2 - m1) * P := by
    rw [← hsub]
    exact Nat.dvd_sub hQ2dvd hQ1dvd
  have hQ1_ge_P : P ≤ Q1 := pMin_le_of_dirty vc hP hQ1d
  rcases prime_dvd_mul hQ1p hdvd_diff with h1 | h2
  · have hpos : 0 < m2 - m1 := by omega
    have hle' : Q1 ≤ m2 - m1 := Nat.le_of_dvd hpos h1
    omega
  · rcases hP.1.2 Q1 h2 with hQ1_1 | hQ1_P
    · have := hQ1p.1; omega
    · rw [hQ1_P] at hQ1dvd
      have hP_dvd_u : P ∣ u := by
        have h1 : P ∣ m1 * P := ⟨m1, Nat.mul_comm m1 P⟩
        have hsub' : (m1 * P + u) - m1 * P = u := by omega
        rw [← hsub']
        exact Nat.dvd_sub hQ1dvd h1
      have hP_gcd : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hP_dvd_u
      rw [hP.2.1.1] at hP_gcd
      have : P ≤ 1 := Nat.le_of_dvd (by omega) hP_gcd
      have := hP.1.1
      omega

end TaskK

/-! ## Axiom Audit (All Top-Level Theorems in Blocks 1–4) -/

#print axioms TaskK.two_pow_clean
#print axioms TaskK.two_pow_add_ju_clean
#print axioms TaskK.type_I_prime_clean
#print axioms TaskK.type_III_prime_clean
#print axioms TaskK.small_primes_11_13_17_19_clean
#print axioms TaskK.pMin_ge_23_of_ge_43691

#print axioms TaskK.pMin_lt_half_u
#print axioms TaskK.wraparound_not_coprime
#print axioms TaskK.dyadic_backtrack_mod4
#print axioms TaskK.unique_large_prime_factor_in_4u
#print axioms TaskK.dirty_iff_exists_unique_dirty_prime_dvd
#print axioms TaskK.delta1_nonneg_above_2u_div_p1_add_1
#print axioms TaskK.balance_identity_D1_D0

#print axioms TaskK.prime_power_kernel_collapse

#print axioms TaskK.zone2_single_coset_reduction
#print axioms TaskK.gapb_elementary_exclusion_window
#print axioms TaskK.gapb_explicit_dyadic_windows
#print axioms TaskK.dirty_primes_pairwise_distinct
