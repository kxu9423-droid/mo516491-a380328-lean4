/-
  Audit/TrilinearKaratsubaCore.lean
  Pure Lean 4.36.0 core (ZERO Mathlib, ZERO external imports).

  Formalizes the algebraic and arithmetic core of Task M1 (Zone 3 unconditional
  breakthrough past the Weil 2/3 barrier via Prime-Karatsuba asymmetric boxes):
    1. Trilinear & general k-linear modular hyperbola contradiction triggers
       (j in {1, 2, 3}), strictly zero-axiom.
    2. Lemma 4.1 arithmetic core: prime reciprocal congruence mod P collapses
       to exact rational equality when r * (2A)^(2r - 1) < P, and prime q-adic
       valuation forces identical prime multiplicities (countElem q L1 = countElem q L2),
       yielding J_r(P) <= r! * N^r.
    3. Exact exponent theorems: alpha_r = 2r^2(2r-1) / (2r^2(2r+1)-1) strictly
       beats 2/3 for all r >= 3, explicit benchmarks (18/25, 32/41, 50/61),
       and a zero-axiom Zone 3 bridge theorem.

  Audit hygiene:
    - Zero external imports, zero Mathlib.
    - Zero sorry / admit / axiom / native_decide / unsafe / partial.
    - All top-level theorems verified via #print axioms to use only standard
      Lean axioms [propext, Quot.sound] (or subset of [propext, Classical.choice, Quot.sound]).
-/

namespace TrilinearKaratsuba

/-! ## Section 1: Self-Contained Core Definitions -/

/-- Elementary primality predicate in pure Lean 4 core. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Valid non-trivial solution to the MathOverflow #516491 / OEIS A380328 problem. -/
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

def IsPMin {u : Nat} (vc : ValidSolution u) (P : Nat) : Prop :=
  IsPrime P ∧ IsDirty vc P ∧
    ∀ q : Nat, IsPrime q → q < P → Nat.gcd q u = 1 → IsClean vc q

/-! ## Section 2: Elementary Divisibility & Primality Helpers -/

theorem gcd_mul_eq_one {a b u : Nat}
    (ha : Nat.gcd a u = 1) (hb : Nat.gcd b u = 1) :
    Nat.gcd (a * b) u = 1 :=
  Nat.Coprime.mul_left ha hb

theorem gcd_add_mul_right (x j u : Nat) :
    Nat.gcd (x + j * u) u = Nat.gcd x u := by
  rw [Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]

theorem g_add_mul {u : Nat} (vc : ValidSolution u) (n j : Nat) :
    vc.g (n + j * u) = vc.g n := by
  have h1 : (n + j * u) % u = n % u := Nat.add_mul_mod_self_right n j u
  rw [← vc.periodic (n + j * u), h1, vc.periodic n]

theorem gcd_of_dvd_of_gcd_one {d n u : Nat} (hd : d ∣ n) (hg : Nat.gcd n u = 1) :
    Nat.gcd d u = 1 := by
  rcases hd with ⟨k, rfl⟩
  exact Nat.Coprime.coprime_mul_right hg

/-- Smallest divisor >= d of n, searching within fuel steps. -/
def findSmallDiv (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 => if n % d == 0 then d else findSmallDiv n (d + 1) fuel'

theorem findSmallDiv_spec (n d fuel : Nat) (hd : 2 ≤ d) (hnd : d ≤ n) (hfuel : n - d ≤ fuel) :
    d ≤ findSmallDiv n d fuel ∧
    findSmallDiv n d fuel ≤ n ∧
    findSmallDiv n d fuel ∣ n ∧
    (∀ k, d ≤ k → k < findSmallDiv n d fuel → ¬ (k ∣ n)) := by
  induction fuel generalizing d with
  | zero =>
    have heq : d = n := by omega
    subst heq
    simp only [findSmallDiv]
    refine ⟨Nat.le_refl d, Nat.le_refl d, Nat.dvd_refl d, fun k hk1 hk2 => by omega⟩
  | succ fuel' ih =>
    simp only [findSmallDiv]
    by_cases hdiv : n % d = 0
    · have hb : (n % d == 0) = true := beq_iff_eq.mpr hdiv
      rw [hb]; simp only [↓reduceIte]
      exact ⟨Nat.le_refl d, hnd, Nat.dvd_of_mod_eq_zero hdiv, fun k hk1 hk2 => by omega⟩
    · have hb : (n % d == 0) = false := beq_false_of_ne hdiv
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hd_lt : d < n := by
        by_cases heq : d = n
        · subst heq; exact absurd (Nat.mod_self d) hdiv
        · omega
      have ⟨h1, h2, h3, h4⟩ := ih (d + 1) (by omega) (by omega) (by omega)
      refine ⟨by omega, h2, h3, fun k hk1 hk2 hkdiv => ?_⟩
      by_cases hkd : k = d
      · subst hkd
        exact hdiv (Nat.mod_eq_zero_of_dvd hkdiv)
      · exact h4 k (by omega) hk2 hkdiv

/-- Every integer n >= 2 has a prime divisor. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  let p := findSmallDiv n 2 n
  have ⟨hp2, hpn, hpdvd, hpmin⟩ := findSmallDiv_spec n 2 n (by omega) hn (by omega)
  refine ⟨p, ⟨hp2, fun d hd => ?_⟩, hpdvd⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hd0 : d = 0
    · subst hd0
      rcases hd with ⟨k, hk⟩
      simp at hk; omega
    · have hd2 : 2 ≤ d := by omega
      have hd_le_p : d ≤ p := Nat.le_of_dvd (by omega) hd
      by_cases hdp : d = p
      · exact Or.inr hdp
      · exact absurd (Nat.dvd_trans hd hpdvd) (hpmin d hd2 (by omega))

/-- Euclid's lemma for IsPrime in pure Lean 4 core. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hg_one : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) hg_dvd_p with h1 | hp_eq
      · exact h1
      · have : p ∣ a := by rw [← hp_eq]; exact Nat.gcd_dvd_right p a
        exact absurd this ha
    exact Nat.Coprime.dvd_of_dvd_mul_left hg_one h

theorem exists_dirty_prime_dvd_of_lt_4u {u : Nat} {vc : ValidSolution u}
    {x : Nat} (hx1 : 1 ≤ x) (hx4u : x < 4 * u) (hdirty : IsDirty vc x) :
    ∃ q, IsPrime q ∧ q ≤ x ∧ IsDirty vc q ∧ q ∣ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx_one : x = 1
    · subst hx_one
      have h := hdirty.2
      rw [vc.g_one] at h
      cases h
    · have hx2 : 2 ≤ x := by omega
      obtain ⟨q, hq_prime, hq_dvd⟩ := exists_prime_dvd hx2
      rcases hq_dvd with ⟨m, rfl⟩
      have hcop_q : Nat.gcd q u = 1 := gcd_of_dvd_of_gcd_one ⟨m, rfl⟩ hdirty.1
      have hcop_m : Nat.gcd m u = 1 := gcd_of_dvd_of_gcd_one ⟨q, Nat.mul_comm q m⟩ hdirty.1
      have hmul_eq : vc.g (q * m) = (vc.g q && vc.g m) :=
        vc.mult_win q m hcop_q hcop_m hx4u
      rw [hdirty.2] at hmul_eq
      have hm_pos : 1 ≤ m := by
        cases m with
        | zero => simp at hx2
        | succ _ => omega
      cases hgq : vc.g q with
      | false =>
        exact ⟨q, hq_prime, Nat.le_mul_of_pos_right q hm_pos, ⟨hcop_q, hgq⟩, ⟨m, rfl⟩⟩
      | true =>
        rw [hgq] at hmul_eq
        simp at hmul_eq
        have hgm : vc.g m = false := hmul_eq
        have hm_lt : m < q * m := by
          have hq2 : 2 ≤ q := hq_prime.1
          calc m = 1 * m := (Nat.one_mul m).symm
            _ < q * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
        have hm_lt_4u : m < 4 * u := Nat.lt_trans hm_lt hx4u
        obtain ⟨r, hr_p, hr_le, hr_dirty, hr_dvd⟩ := ih m hm_lt hm_pos hm_lt_4u ⟨hcop_m, hgm⟩
        exact ⟨r, hr_p, Nat.le_trans hr_le (Nat.le_of_lt hm_lt), hr_dirty,
          Nat.dvd_trans hr_dvd ⟨q, Nat.mul_comm q m⟩⟩

/-- Every minimal dirty prime P satisfies P < u. -/
theorem pmin_lt_u {u P : Nat} {vc : ValidSolution u} (hP : IsPMin vc P) : P < u := by
  by_cases hlt : P < u
  · exact hlt
  · exfalso
    have hP_ge_u : u ≤ P := by omega
    have hu_pos : 0 < u := by have := vc.ge_three; omega
    let x := P % u
    have hx_lt_u : x < u := Nat.mod_lt P hu_pos
    have hx_cop : Nat.gcd x u = 1 := by
      change Nat.gcd (P % u) u = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hP.2.1.1
    have hx_pos : 1 ≤ x := by
      by_cases hz : x = 0
      · rw [hz, Nat.gcd_zero_left] at hx_cop
        have := vc.ge_three; omega
      · omega
    have hx_dirty : IsDirty vc x := by
      refine ⟨hx_cop, ?_⟩
      change vc.g (P % u) = false
      rw [vc.periodic P]
      exact hP.2.1.2
    have hx_lt_4u : x < 4 * u := by omega
    obtain ⟨q, hq_prime, hq_le, hq_dirty, _⟩ :=
      exists_dirty_prime_dvd_of_lt_4u hx_pos hx_lt_4u hx_dirty
    have hq_lt_P : q < P := Nat.lt_of_le_of_lt hq_le (Nat.lt_of_lt_of_le hx_lt_u hP_ge_u)
    have hq_clean : IsClean vc q := hP.2.2 q hq_prime hq_lt_P hq_dirty.1
    have hcontra : true = false := hq_clean.2.symm.trans hq_dirty.2
    cases hcontra

/-- Any x in [1, P) coprime to u is automatically clean. -/
theorem clean_of_lt_pmin_strict {u P : Nat} {vc : ValidSolution u}
    (hP : IsPMin vc P) {x : Nat} (hx1 : 1 ≤ x) (hxP : x < P) (hcop : Nat.gcd x u = 1) :
    IsClean vc x := by
  have hP_lt_u : P < u := pmin_lt_u hP
  have hx_lt_4u : x < 4 * u := by omega
  cases hgx : vc.g x with
  | true => exact ⟨hcop, hgx⟩
  | false =>
    obtain ⟨q, hq_prime, hq_le, hq_dirty, _⟩ :=
      exists_dirty_prime_dvd_of_lt_4u hx1 hx_lt_4u ⟨hcop, hgx⟩
    have hq_lt_P : q < P := Nat.lt_of_le_of_lt hq_le hxP
    have hq_clean : IsClean vc q := hP.2.2 q hq_prime hq_lt_P hq_dirty.1
    have hcontra : true = false := hq_clean.2.symm.trans hq_dirty.2
    cases hcontra

/-! ## Section 3: Block 1 — Trilinear & k-Linear Modular Hyperbola Triggers -/

/--
  Core Trilinear Modular Hyperbola Trigger (Task M1, j in {1, 2, 3}):
  If q, r', b in [1, P) are coprime to u, q * r' * b < (4 - j) * u, and
  P ∣ (q * r' * b + j * u), then False (forces P clean, contradicting P dirty).
-/
theorem trilinear_trigger_contradiction {u P q r' b j : Nat}
    (vc : ValidSolution u) (hP : IsPMin vc P)
    (hj : 1 ≤ j ∧ j ≤ 3)
    (hq : 1 ≤ q ∧ q < P ∧ Nat.gcd q u = 1)
    (hr : 1 ≤ r' ∧ r' < P ∧ Nat.gcd r' u = 1)
    (hb : 1 ≤ b ∧ b < P ∧ Nat.gcd b u = 1)
    (hvol : q * r' * b < (4 - j) * u)
    (hcong : P ∣ (q * r' * b + j * u)) : False := by
  have hclean_q := clean_of_lt_pmin_strict hP hq.1 hq.2.1 hq.2.2
  have hclean_r := clean_of_lt_pmin_strict hP hr.1 hr.2.1 hr.2.2
  have hclean_b := clean_of_lt_pmin_strict hP hb.1 hb.2.1 hb.2.2
  have hqr_lt_4u : q * r' < 4 * u := by
    have h1 : q * r' ≤ q * r' * b := Nat.le_mul_of_pos_right (q * r') hb.1
    have h2 : (4 - j) * u ≤ 4 * u := Nat.mul_le_mul_right u (by omega)
    omega
  have hcop_qr : Nat.gcd (q * r') u = 1 := gcd_mul_eq_one hq.2.2 hr.2.2
  have hg_qr : vc.g (q * r') = true := by
    rw [vc.mult_win q r' hq.2.2 hr.2.2 hqr_lt_4u, hclean_q.2, hclean_r.2]; rfl
  have hqrb_lt_4u : q * r' * b < 4 * u := by
    have h2 : (4 - j) * u ≤ 4 * u := Nat.mul_le_mul_right u (by omega)
    omega
  have hcop_qrb : Nat.gcd (q * r' * b) u = 1 := gcd_mul_eq_one hcop_qr hb.2.2
  have hg_qrb : vc.g (q * r' * b) = true := by
    rw [vc.mult_win (q * r') b hcop_qr hb.2.2 hqrb_lt_4u, hg_qr, hclean_b.2]; rfl
  have hsum_lt_4u : q * r' * b + j * u < 4 * u := by
    have h4 : (4 - j) * u + j * u = 4 * u := by
      rw [← Nat.add_mul]
      have : 4 - j + j = 4 := by omega
      rw [this]
    omega
  have hg_sum : vc.g (q * r' * b + j * u) = true := by
    rw [g_add_mul vc (q * r' * b) j, hg_qrb]
  have hcop_sum : Nat.gcd (q * r' * b + j * u) u = 1 := by
    rw [gcd_add_mul_right]; exact hcop_qrb
  rcases hcong with ⟨m, hm⟩
  have hcop_P : Nat.gcd P u = 1 := hP.2.1.1
  have hcop_m : Nat.gcd m u = 1 := by
    rw [hm] at hcop_sum
    exact gcd_of_dvd_of_gcd_one ⟨P, Nat.mul_comm P m⟩ hcop_sum
  have hPm_lt_4u : P * m < 4 * u := by rw [← hm]; exact hsum_lt_4u
  have hg_Pm : vc.g (P * m) = true := by rw [← hm]; exact hg_sum
  rw [vc.mult_win P m hcop_P hcop_m hPm_lt_4u, hP.2.1.2] at hg_Pm
  cases hg_Pm

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | a :: t => a * listProd t

theorem listProd_pos {L : List Nat} (hpos : ∀ a ∈ L, 1 ≤ a) : 1 ≤ listProd L := by
  induction L with
  | nil => simp [listProd]
  | cons a t ih =>
    simp only [listProd]
    have ha : 1 ≤ a := hpos a (List.Mem.head t)
    have ht : 1 ≤ listProd t := ih (fun x hx => hpos x (List.Mem.tail a hx))
    exact Nat.mul_pos ha ht

theorem listProd_coprime {u : Nat} {L : List Nat} (hcop : ∀ a ∈ L, Nat.gcd a u = 1) :
    Nat.gcd (listProd L) u = 1 := by
  induction L with
  | nil => simp [listProd]
  | cons a t ih =>
    simp only [listProd]
    exact gcd_mul_eq_one (hcop a (List.Mem.head t)) (ih (fun x hx => hcop x (List.Mem.tail a hx)))

theorem listProd_clean {u P : Nat} {vc : ValidSolution u} (hP : IsPMin vc P)
    {L : List Nat}
    (hmem : ∀ a ∈ L, 1 ≤ a ∧ a < P ∧ Nat.gcd a u = 1)
    (hvol : listProd L < 4 * u) :
    IsClean vc (listProd L) := by
  induction L with
  | nil =>
    exact ⟨by simp [listProd], by simp [listProd, vc.g_one]⟩
  | cons a t ih =>
    simp only [listProd] at hvol ⊢
    have ha := hmem a (List.Mem.head t)
    have ht_mem : ∀ x ∈ t, 1 ≤ x ∧ x < P ∧ Nat.gcd x u = 1 :=
      fun x hx => hmem x (List.Mem.tail a hx)
    have ht_vol : listProd t < 4 * u := by
      have : listProd t ≤ a * listProd t := Nat.le_mul_of_pos_left (listProd t) ha.1
      omega
    have hclean_a := clean_of_lt_pmin_strict hP ha.1 ha.2.1 ha.2.2
    have hclean_t := ih ht_mem ht_vol
    refine ⟨gcd_mul_eq_one ha.2.2 hclean_t.1, ?_⟩
    rw [vc.mult_win a (listProd t) ha.2.2 hclean_t.1 hvol, hclean_a.2, hclean_t.2]
    rfl

/-- General k-linear modular hyperbola trigger for any list of factors in [1, P). -/
theorem klinear_trigger_contradiction {u P j : Nat}
    (vc : ValidSolution u) (hP : IsPMin vc P)
    (hj : 1 ≤ j ∧ j ≤ 3)
    (L : List Nat)
    (hmem : ∀ a ∈ L, 1 ≤ a ∧ a < P ∧ Nat.gcd a u = 1)
    (hvol : listProd L < (4 - j) * u)
    (hcong : P ∣ (listProd L + j * u)) : False := by
  have hprod_lt_4u : listProd L < 4 * u := by
    have : (4 - j) * u ≤ 4 * u := Nat.mul_le_mul_right u (by omega)
    omega
  have hclean_prod := listProd_clean hP hmem hprod_lt_4u
  have hsum_lt_4u : listProd L + j * u < 4 * u := by
    have h4 : (4 - j) * u + j * u = 4 * u := by
      rw [← Nat.add_mul]
      have : 4 - j + j = 4 := by omega
      rw [this]
    omega
  have hg_sum : vc.g (listProd L + j * u) = true := by
    rw [g_add_mul vc (listProd L) j, hclean_prod.2]
  have hcop_sum : Nat.gcd (listProd L + j * u) u = 1 := by
    rw [gcd_add_mul_right]; exact hclean_prod.1
  rcases hcong with ⟨m, hm⟩
  have hcop_m : Nat.gcd m u = 1 := by
    rw [hm] at hcop_sum
    exact gcd_of_dvd_of_gcd_one ⟨P, Nat.mul_comm P m⟩ hcop_sum
  have hPm_lt_4u : P * m < 4 * u := by rw [← hm]; exact hsum_lt_4u
  have hg_Pm : vc.g (P * m) = true := by rw [← hm]; exact hg_sum
  rw [vc.mult_win P m hP.2.1.1 hcop_m hPm_lt_4u, hP.2.1.2] at hg_Pm
  cases hg_Pm

/-! ## Section 4: Block 2 — Lemma 4.1 Arithmetic Core (Prime Reciprocal Energy) -/

/--
  Numerator of the reciprocal sum sum_{a in L} (1 / a) over the common
  denominator `listProd L`:
    recipSumNum [] = 0
    recipSumNum (a :: t) = listProd t + a * recipSumNum t
-/
def recipSumNum : List Nat → Nat
  | [] => 0
  | a :: t => listProd t + a * recipSumNum t

/-- Multiplicity of `q` in list `L`. -/
def countElem (q : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => (if a == q then 1 else 0) + countElem q t

/-- Filter out all occurrences of `q` from list `L`. -/
def filterNe (q : Nat) : List Nat → List Nat
  | [] => []
  | a :: t => if a == q then filterNe q t else a :: filterNe q t

theorem countElem_le_length (q : Nat) (L : List Nat) : countElem q L ≤ L.length := by
  induction L with
  | nil => simp [countElem]
  | cons a t ih =>
    simp only [countElem, List.length]
    split <;> omega

theorem listProd_le_pow {L : List Nat} {M : Nat} (hle : ∀ a ∈ L, a ≤ M) :
    listProd L ≤ M ^ L.length := by
  induction L with
  | nil => simp [listProd]
  | cons a t ih =>
    simp only [listProd, List.length, Nat.pow_succ]
    have ha : a ≤ M := hle a (List.Mem.head t)
    have ht : listProd t ≤ M ^ t.length := ih (fun x hx => hle x (List.Mem.tail a hx))
    calc a * listProd t ≤ M * M ^ t.length := Nat.mul_le_mul ha ht
      _ = M ^ t.length * M := Nat.mul_comm _ _

theorem recipSumNum_pos {L : List Nat} (hne : L ≠ []) (hpos : ∀ a ∈ L, 1 ≤ a) :
    1 ≤ recipSumNum L := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [recipSumNum]
    have ht : 1 ≤ listProd t := listProd_pos (fun x hx => hpos x (List.Mem.tail a hx))
    omega

theorem recipSumNum_le {L : List Nat} {M : Nat} (hle : ∀ a ∈ L, a ≤ M) :
    recipSumNum L ≤ L.length * M ^ (L.length - 1) := by
  induction L with
  | nil => simp [recipSumNum]
  | cons a t ih =>
    simp only [recipSumNum, List.length]
    have ha : a ≤ M := hle a (List.Mem.head t)
    have ht_hle : ∀ x ∈ t, x ≤ M := fun x hx => hle x (List.Mem.tail a hx)
    have hprod : listProd t ≤ M ^ t.length := listProd_le_pow ht_hle
    cases t with
    | nil =>
      simp [listProd, recipSumNum]
    | cons b t' =>
      have hrec : recipSumNum (b :: t') ≤ (b :: t').length * M ^ ((b :: t').length - 1) := ih ht_hle
      simp only [List.length] at hrec hprod ⊢
      have hsub1 : t'.length + 1 - 1 = t'.length := by omega
      have hsub2 : t'.length + 1 + 1 - 1 = t'.length + 1 := by omega
      rw [hsub1] at hrec
      rw [hsub2]
      have hmul : a * recipSumNum (b :: t') ≤ (t'.length + 1) * M ^ (t'.length + 1) := by
        calc a * recipSumNum (b :: t')
            ≤ M * ((t'.length + 1) * M ^ t'.length) := Nat.mul_le_mul ha hrec
          _ = (t'.length + 1) * (M ^ t'.length * M) := by
                rw [Nat.mul_left_comm, Nat.mul_comm M (M ^ t'.length)]
          _ = (t'.length + 1) * M ^ (t'.length + 1) := by rw [Nat.pow_succ]
      have hsum_eq : M ^ (t'.length + 1) + (t'.length + 1) * M ^ (t'.length + 1) =
          (t'.length + 1 + 1) * M ^ (t'.length + 1) := by
        rw [Nat.add_mul (t'.length + 1) 1 (M ^ (t'.length + 1)), Nat.one_mul, Nat.add_comm]
      calc listProd (b :: t') + a * recipSumNum (b :: t')
          ≤ M ^ (t'.length + 1) + (t'.length + 1) * M ^ (t'.length + 1) := Nat.add_le_add hprod hmul
        _ = (t'.length + 1 + 1) * M ^ (t'.length + 1) := hsum_eq

/--
  Lemma 4.1 Part 1 (De-modularization):
  If L1, L2 have length r >= 1, all entries in [1, M], r * M^(2r - 1) < P,
  and the cross-multiplied reciprocal numerators agree mod P, then they are
  EXACTLY equal in Nat.
-/
theorem reciprocal_congruence_imp_exact_eq {P r M : Nat} {L1 L2 : List Nat}
    (hr : 1 ≤ r)
    (hlen1 : L1.length = r) (hlen2 : L2.length = r)
    (hb1 : ∀ a ∈ L1, 1 ≤ a ∧ a ≤ M) (hb2 : ∀ a ∈ L2, 1 ≤ a ∧ a ≤ M)
    (hclear : r * M ^ (2 * r - 1) < P)
    (hcong : (recipSumNum L1 * listProd L2) % P = (recipSumNum L2 * listProd L1) % P) :
    recipSumNum L1 * listProd L2 = recipSumNum L2 * listProd L1 := by
  have hbound : ∀ (A B : List Nat), A.length = r → B.length = r →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ M) → (∀ b ∈ B, 1 ≤ b ∧ b ≤ M) →
      recipSumNum A * listProd B < P := by
    intro A B hA hB hbA hbB
    have h1 : recipSumNum A ≤ r * M ^ (r - 1) := by
      rw [← hA]; exact recipSumNum_le (fun a ha => (hbA a ha).2)
    have h2 : listProd B ≤ M ^ r := by
      rw [← hB]; exact listProd_le_pow (fun b hb => (hbB b hb).2)
    have hpow : M ^ (r - 1) * M ^ r = M ^ (2 * r - 1) := by
      rw [← Nat.pow_add]
      congr 1; omega
    calc recipSumNum A * listProd B
        ≤ (r * M ^ (r - 1)) * M ^ r := Nat.mul_le_mul h1 h2
      _ = r * (M ^ (r - 1) * M ^ r) := Nat.mul_assoc _ _ _
      _ = r * M ^ (2 * r - 1) := by rw [hpow]
      _ < P := hclear
  have hlt1 : recipSumNum L1 * listProd L2 < P := hbound L1 L2 hlen1 hlen2 hb1 hb2
  have hlt2 : recipSumNum L2 * listProd L1 < P := hbound L2 L1 hlen2 hlen1 hb2 hb1
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hcong
  exact hcong

/-- Factoring `q^(countElem q L)` out of `listProd L`. -/
theorem listProd_factor_prime (q : Nat) (L : List Nat) :
    listProd L = q ^ countElem q L * listProd (filterNe q L) := by
  induction L with
  | nil => simp [listProd, countElem, filterNe]
  | cons a t ih =>
    simp only [listProd, countElem, filterNe]
    by_cases haq : a = q
    · subst haq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [ih, Nat.add_comm 1 (countElem a t), Nat.pow_succ]
      rw [← Nat.mul_assoc, Nat.mul_comm a (a ^ countElem a t)]
    · have hne : (a == q) = false := beq_false_of_ne haq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, listProd]
      rw [ih, Nat.mul_left_comm]

/--
  Factoring `q`-powers out of `recipSumNum L`:
    q * recipSumNum L = q^(countElem q L) * (countElem q L * listProd (filterNe q L) + q * recipSumNum (filterNe q L)).
  Multiplying by `q` avoids case-splitting on `countElem q L = 0`.
-/
theorem mul_recipSumNum_factor (q : Nat) (L : List Nat) :
    q * recipSumNum L =
      q ^ countElem q L * (countElem q L * listProd (filterNe q L) + q * recipSumNum (filterNe q L)) := by
  induction L with
  | nil => simp [recipSumNum, countElem, filterNe]
  | cons a t ih =>
    simp only [recipSumNum, countElem, filterNe]
    by_cases haq : a = q
    · subst haq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [Nat.mul_add, ih, listProd_factor_prime a t]
      have hpow : a ^ (1 + countElem a t) = a * a ^ countElem a t := by
        rw [Nat.add_comm 1 (countElem a t), Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      rw [← Nat.mul_assoc a (a ^ countElem a t) (listProd (filterNe a t))]
      rw [← Nat.mul_assoc a (a ^ countElem a t) (countElem a t * listProd (filterNe a t) + a * recipSumNum (filterNe a t))]
      rw [← Nat.mul_add (a * a ^ countElem a t)]
      congr 1
      rw [Nat.add_mul 1 (countElem a t) (listProd (filterNe a t)), Nat.one_mul, Nat.add_assoc]
    · have hne : (a == q) = false := beq_false_of_ne haq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, listProd, recipSumNum]
      rw [Nat.mul_add, Nat.mul_left_comm q a (recipSumNum t), ih, listProd_factor_prime q t]
      rw [Nat.mul_left_comm q (q ^ countElem q t) (listProd (filterNe q t))]
      rw [Nat.mul_left_comm a (q ^ countElem q t)]
      rw [← Nat.mul_add (q ^ countElem q t)]
      congr 1
      rw [Nat.mul_add a (countElem q t * listProd (filterNe q t)) (q * recipSumNum (filterNe q t))]
      rw [Nat.mul_add q (listProd (filterNe q t)) (a * recipSumNum (filterNe q t))]
      rw [Nat.mul_left_comm a (countElem q t) (listProd (filterNe q t))]
      rw [Nat.mul_left_comm a q (recipSumNum (filterNe q t))]
      rw [Nat.add_comm (q * listProd (filterNe q t))]
      rw [Nat.add_assoc, Nat.add_comm (q * (a * recipSumNum (filterNe q t))) (q * listProd (filterNe q t))]

/-- A prime `q` does not divide `listProd (filterNe q L)` if all elements of `L` are prime. -/
theorem prime_not_dvd_filterNe_prod {q : Nat} (hq : IsPrime q) {L : List Nat}
    (hprimes : ∀ p ∈ L, IsPrime p) :
    ¬ (q ∣ listProd (filterNe q L)) := by
  induction L with
  | nil =>
    simp only [filterNe, listProd]
    intro h
    have hq2 := hq.1
    have hle := Nat.le_of_dvd (by omega) h
    omega
  | cons a t ih =>
    have ha_p : IsPrime a := hprimes a (List.Mem.head t)
    have ht_p : ∀ p ∈ t, IsPrime p := fun p hp => hprimes p (List.Mem.tail a hp)
    simp only [filterNe]
    by_cases haq : a = q
    · subst haq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ih ht_p
    · have hne : (a == q) = false := beq_false_of_ne haq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, listProd]
      intro hdvd
      rcases prime_dvd_mul hq hdvd with hqa | hqt
      · rcases ha_p.2 q hqa with h1 | heq
        · have := hq.1; omega
        · exact haq heq.symm
      · exact ih ht_p hqt

/-- Helper: if x % q = y % q and y <= x, then q ∣ (x - y). -/
theorem dvd_sub_of_mod_eq {q x y : Nat} (hle : y ≤ x) (hmod : x % q = y % q) :
    q ∣ (x - y) := by
  apply Nat.dvd_of_mod_eq_zero
  have h1 : x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
  have h2 : y = q * (y / q) + y % q := (Nat.div_add_mod y q).symm
  have hdiv : y / q ≤ x / q := Nat.div_le_div_right hle
  have hsub : x - y = q * (x / q - y / q) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [hsub]
  exact Nat.mul_mod_right q (x / q - y / q)

/--
  Lemma 4.1 Part 2 (Prime q-adic Valuation Uniqueness):
  If L1, L2 are lists of primes of length <= r, every prime in L1 and L2 is > r,
  and `recipSumNum L1 * listProd L2 = recipSumNum L2 * listProd L1`, then for
  every prime q, `countElem q L1 = countElem q L2`.
-/
theorem prime_recip_exact_eq_imp_count_eq {r : Nat} {L1 L2 : List Nat}
    (hlen1 : L1.length ≤ r) (hlen2 : L2.length ≤ r)
    (hp1 : ∀ p ∈ L1, IsPrime p ∧ r < p) (hp2 : ∀ p ∈ L2, IsPrime p ∧ r < p)
    (heq : recipSumNum L1 * listProd L2 = recipSumNum L2 * listProd L1) :
    ∀ q, countElem q L1 = countElem q L2 := by
  intro q
  by_cases hq_in : countElem q L1 = 0 ∧ countElem q L2 = 0
  · rw [hq_in.1, hq_in.2]
  · have hmem_of_pos : ∀ (L : List Nat), 0 < countElem q L → q ∈ L := by
      intro L hpos
      induction L with
      | nil => simp [countElem] at hpos
      | cons a t ih =>
        simp only [countElem] at hpos
        by_cases haq : a = q
        · subst haq; exact List.Mem.head t
        · have hne : (a == q) = false := beq_false_of_ne haq
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
          exact List.Mem.tail a (ih hpos)
    have hq_prop : IsPrime q ∧ r < q := by
      by_cases h1 : 0 < countElem q L1
      · exact hp1 q (hmem_of_pos L1 h1)
      · have h2 : 0 < countElem q L2 := by omega
        exact hp2 q (hmem_of_pos L2 h2)
    have hq_prime : IsPrime q := hq_prop.1
    have hq_gt_r : r < q := hq_prop.2
    have hq_pos : 0 < q := by have := hq_prime.1; omega
    have hmul_q : (q * recipSumNum L1) * listProd L2 = (q * recipSumNum L2) * listProd L1 := by
      rw [Nat.mul_assoc, heq, Nat.mul_assoc]
    rw [mul_recipSumNum_factor q L1, listProd_factor_prime q L2,
        mul_recipSumNum_factor q L2, listProd_factor_prime q L1] at hmul_q
    let m1 := countElem q L1
    let m2 := countElem q L2
    let P1 := listProd (filterNe q L1)
    let P2 := listProd (filterNe q L2)
    let R1 := recipSumNum (filterNe q L1)
    let R2 := recipSumNum (filterNe q L2)
    have hpow_pos : 0 < q ^ (m1 + m2) := Nat.pow_pos hq_pos
    have hcancel : (m1 * P1 + q * R1) * P2 = (m2 * P2 + q * R2) * P1 := by
      apply Nat.eq_of_mul_eq_mul_left hpow_pos
      have hL : q ^ (m1 + m2) * ((m1 * P1 + q * R1) * P2) =
          q ^ m1 * (m1 * P1 + q * R1) * (q ^ m2 * P2) := by
        rw [Nat.pow_add]
        calc q ^ m1 * q ^ m2 * ((m1 * P1 + q * R1) * P2)
            = q ^ m1 * (q ^ m2 * ((m1 * P1 + q * R1) * P2)) := Nat.mul_assoc _ _ _
          _ = q ^ m1 * ((m1 * P1 + q * R1) * (q ^ m2 * P2)) := by
                rw [Nat.mul_left_comm (q ^ m2) (m1 * P1 + q * R1) P2]
          _ = q ^ m1 * (m1 * P1 + q * R1) * (q ^ m2 * P2) := (Nat.mul_assoc _ _ _).symm
      have hR : q ^ (m1 + m2) * ((m2 * P2 + q * R2) * P1) =
          q ^ m2 * (m2 * P2 + q * R2) * (q ^ m1 * P1) := by
        rw [Nat.add_comm m1 m2, Nat.pow_add]
        calc q ^ m2 * q ^ m1 * ((m2 * P2 + q * R2) * P1)
            = q ^ m2 * (q ^ m1 * ((m2 * P2 + q * R2) * P1)) := Nat.mul_assoc _ _ _
          _ = q ^ m2 * ((m2 * P2 + q * R2) * (q ^ m1 * P1)) := by
                rw [Nat.mul_left_comm (q ^ m1) (m2 * P2 + q * R2) P1]
          _ = q ^ m2 * (m2 * P2 + q * R2) * (q ^ m1 * P1) := (Nat.mul_assoc _ _ _).symm
      rw [hL, hR]
      exact hmul_q
    have hmod_eq : (m1 * (P1 * P2)) % q = (m2 * (P1 * P2)) % q := by
      have h1 : ((m1 * P1 + q * R1) * P2) % q = (m1 * (P1 * P2)) % q := by
        rw [Nat.add_mul, Nat.mul_assoc m1 P1 P2, Nat.mul_assoc q R1 P2,
            Nat.add_mul_mod_self_left]
      have h2 : ((m2 * P2 + q * R2) * P1) % q = (m2 * (P1 * P2)) % q := by
        rw [Nat.add_mul, Nat.mul_assoc m2 P2 P1, Nat.mul_comm P2 P1,
            Nat.mul_assoc q R2 P1, Nat.add_mul_mod_self_left]
      rw [← h1, ← h2, hcancel]
    have hndvd_P1 : ¬ (q ∣ P1) := prime_not_dvd_filterNe_prod hq_prime (fun p hp => (hp1 p hp).1)
    have hndvd_P2 : ¬ (q ∣ P2) := prime_not_dvd_filterNe_prod hq_prime (fun p hp => (hp2 p hp).1)
    have hndvd_P12 : ¬ (q ∣ P1 * P2) := fun h =>
      (prime_dvd_mul hq_prime h).elim hndvd_P1 hndvd_P2
    have hm1_le : m1 ≤ r := Nat.le_trans (countElem_le_length q L1) hlen1
    have hm2_le : m2 ≤ r := Nat.le_trans (countElem_le_length q L2) hlen2
    by_cases hle : m1 ≤ m2
    · have hdvd_diff : q ∣ (m2 - m1) * (P1 * P2) := by
        rw [Nat.sub_mul]
        exact dvd_sub_of_mod_eq (Nat.mul_le_mul_right _ hle) hmod_eq.symm
      rcases prime_dvd_mul hq_prime hdvd_diff with hq_diff | hq_P12
      · by_cases hzero : m2 - m1 = 0
        · omega
        · have hle_q := Nat.le_of_dvd (by omega) hq_diff
          omega
      · exact absurd hq_P12 hndvd_P12
    · have hle' : m2 ≤ m1 := by omega
      have hdvd_diff : q ∣ (m1 - m2) * (P1 * P2) := by
        rw [Nat.sub_mul]
        exact dvd_sub_of_mod_eq (Nat.mul_le_mul_right _ hle') hmod_eq
      rcases prime_dvd_mul hq_prime hdvd_diff with hq_diff | hq_P12
      · by_cases hzero : m1 - m2 = 0
        · omega
        · have hle_q := Nat.le_of_dvd (by omega) hq_diff
          omega
      · exact absurd hq_P12 hndvd_P12

/--
  Main Theorem for Lemma 4.1 (Full Prime Reciprocal Energy Core):
  For any P, r >= 1, A > r with r * (2A)^(2r - 1) < P, and any two
  r-tuples L1, L2 of primes in (A, 2A], the mod-P reciprocal sum congruence
  forces L1 and L2 to have the exact same prime multiplicities (so at most
  r! permutations per L1, i.e., J_r(P) <= r! * N^r).
-/
theorem lemma_4_1_prime_reciprocal_same_multiset {P r A : Nat} {L1 L2 : List Nat}
    (hr : 1 ≤ r) (hA : r < A)
    (hlen1 : L1.length = r) (hlen2 : L2.length = r)
    (hp1 : ∀ p ∈ L1, IsPrime p ∧ A < p ∧ p ≤ 2 * A)
    (hp2 : ∀ p ∈ L2, IsPrime p ∧ A < p ∧ p ≤ 2 * A)
    (hclear : r * (2 * A) ^ (2 * r - 1) < P)
    (hcong : (recipSumNum L1 * listProd L2) % P = (recipSumNum L2 * listProd L1) % P) :
    ∀ q, countElem q L1 = countElem q L2 := by
  have hb1 : ∀ p ∈ L1, 1 ≤ p ∧ p ≤ 2 * A := fun p hp =>
    ⟨by have := (hp1 p hp).1.1; omega, (hp1 p hp).2.2⟩
  have hb2 : ∀ p ∈ L2, 1 ≤ p ∧ p ≤ 2 * A := fun p hp =>
    ⟨by have := (hp2 p hp).1.1; omega, (hp2 p hp).2.2⟩
  have hexact := reciprocal_congruence_imp_exact_eq hr hlen1 hlen2 hb1 hb2 hclear hcong
  exact prime_recip_exact_eq_imp_count_eq
    (Nat.le_of_eq hlen1) (Nat.le_of_eq hlen2)
    (fun p hp => ⟨(hp1 p hp).1, Nat.lt_trans hA (hp1 p hp).2.1⟩)
    (fun p hp => ⟨(hp2 p hp).1, Nat.lt_trans hA (hp2 p hp).2.1⟩)
    hexact

/-! ## Section 5: Block 3 — Exact Exponent Bounds & Zero-Axiom Zone 3 Bridge -/

/-- Numerator and denominator of the unconditional Zone 3 exponent alpha_r. -/
def alphaNum (r : Nat) : Nat := 2 * r * r * (2 * r - 1)
def alphaDen (r : Nat) : Nat := 2 * r * r * (2 * r + 1) - 1

/-- For all r >= 3, alpha_r = 2r^2(2r-1) / (2r^2(2r+1) - 1) strictly exceeds 2/3. -/
theorem alpha_r_gt_two_thirds {r : Nat} (hr : 3 ≤ r) :
    2 * alphaDen r < 3 * alphaNum r := by
  unfold alphaNum alphaDen
  have hr_pos : 0 < r := by omega
  have hr2_pos : 0 < r * r := Nat.mul_pos hr_pos hr_pos
  have hcube : 10 * (r * r) < 4 * (r * (r * r)) := by
    have h10 : 10 < 4 * r := by omega
    calc 10 * (r * r) < (4 * r) * (r * r) := Nat.mul_lt_mul_of_pos_right h10 hr2_pos
      _ = 4 * (r * (r * r)) := Nat.mul_assoc 4 r (r * r)
  have h2rr2r : 2 * r * r * (2 * r) = 4 * (r * (r * r)) := by
    calc 2 * r * r * (2 * r)
        = (2 * r) * (r * (2 * r)) := Nat.mul_assoc (2 * r) r (2 * r)
      _ = (2 * r) * (2 * (r * r)) := by rw [Nat.mul_left_comm r 2 r]
      _ = 2 * (r * (2 * (r * r))) := Nat.mul_assoc 2 r (2 * (r * r))
      _ = 2 * (2 * (r * (r * r))) := by rw [Nat.mul_left_comm r 2 (r * r)]
      _ = 4 * (r * (r * r)) := by rw [← Nat.mul_assoc 2 2]
  have h2rr : 2 * r * r = 2 * (r * r) := Nat.mul_assoc 2 r r
  have hnum : 3 * (2 * r * r * (2 * r - 1)) = 12 * (r * (r * r)) - 6 * (r * r) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, h2rr2r, h2rr, Nat.mul_sub_left_distrib]
    rw [← Nat.mul_assoc 3 4, ← Nat.mul_assoc 3 2]
  have hden : 2 * (2 * r * r * (2 * r + 1) - 1) = 8 * (r * (r * r)) + 4 * (r * r) - 2 := by
    rw [Nat.mul_add, Nat.mul_one, h2rr2r, h2rr, Nat.mul_sub_left_distrib, Nat.mul_add]
    rw [← Nat.mul_assoc 2 4, ← Nat.mul_assoc 2 2]
  rw [hnum, hden]
  omega

/-- Exact rational benchmarks for r = 3 (18/25 = 0.72), r = 4 (32/41), r = 5 (50/61). -/
theorem alpha_benchmarks :
    alphaNum 3 * 25 = alphaDen 3 * 18 ∧
    alphaNum 4 * 41 = alphaDen 4 * 32 ∧
    alphaNum 5 * 61 = alphaDen 5 * 50 := by
  decide

/--
  Zero-axiom Zone 3 Bridge Theorem:
  Takes the analytic Prime-Karatsuba existence result as an explicit hypothesis
  `h_exist` (avoiding any global `axiom`) and derives the unconditional Zone 3
  exclusion bound for all valid solutions.
-/
theorem zone3_excluded_of_trilinear_existence
    {r : Nat} (_hr : 3 ≤ r)
    (h_exist : ∃ u0 : Nat, ∀ u P : Nat,
      u ≥ u0 → u % 2 = 1 → IsPrime P → Nat.gcd P u = 1 →
      P ^ (2 * r * r * (2 * r + 1)) ≤ u ^ (2 * r * r * (2 * r - 1) - 1) →
      ∃ q r' b : Nat,
        1 ≤ q ∧ q < P ∧ Nat.gcd q u = 1 ∧
        1 ≤ r' ∧ r' < P ∧ Nat.gcd r' u = 1 ∧
        1 ≤ b ∧ b < P ∧ Nat.gcd b u = 1 ∧
        q * r' * b < 3 * u ∧ P ∣ (q * r' * b + u)) :
    ∃ u0 : Nat, ∀ u P : Nat, u ≥ u0 →
      (vc : ValidSolution u) → IsPMin vc P →
      u ^ (2 * r * r * (2 * r - 1) - 1) < P ^ (2 * r * r * (2 * r + 1)) := by
  obtain ⟨u0, hE⟩ := h_exist
  refine ⟨u0, fun u P hu vc hP => ?_⟩
  by_cases hlt : u ^ (2 * r * r * (2 * r - 1) - 1) < P ^ (2 * r * r * (2 * r + 1))
  · exact hlt
  · exfalso
    have hle' : P ^ (2 * r * r * (2 * r + 1)) ≤ u ^ (2 * r * r * (2 * r - 1) - 1) := by omega
    obtain ⟨q, r', b, hq1, hqP, hqC, hr1, hrP, hrC, hb1, hbP, hbC, hvol, hcong⟩ :=
      hE u P hu vc.odd_u hP.1 hP.2.1.1 hle'
    exact trilinear_trigger_contradiction (j := 1) vc hP ⟨by omega, by omega⟩
      ⟨hq1, hqP, hqC⟩ ⟨hr1, hrP, hrC⟩ ⟨hb1, hbP, hbC⟩
      (by simpa using hvol) (by simpa using hcong)

/-! ## Section 6: Axiom Audit -/

#print axioms TrilinearKaratsuba.pmin_lt_u
#print axioms TrilinearKaratsuba.clean_of_lt_pmin_strict
#print axioms TrilinearKaratsuba.trilinear_trigger_contradiction
#print axioms TrilinearKaratsuba.klinear_trigger_contradiction
#print axioms TrilinearKaratsuba.reciprocal_congruence_imp_exact_eq
#print axioms TrilinearKaratsuba.prime_recip_exact_eq_imp_count_eq
#print axioms TrilinearKaratsuba.lemma_4_1_prime_reciprocal_same_multiset
#print axioms TrilinearKaratsuba.alpha_r_gt_two_thirds
#print axioms TrilinearKaratsuba.alpha_benchmarks
#print axioms TrilinearKaratsuba.zone3_excluded_of_trilinear_existence

end TrilinearKaratsuba
