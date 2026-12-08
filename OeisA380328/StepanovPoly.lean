import OeisA380328.BurgessFourthMoment

namespace OeisA380328

/-!
### Section 33: Stepanov's Elementary Polynomial Method over `𝔽_p[X]` (Zero Mathlib, All Characteristics)

To attack the 4th-moment coset-discrepancy energy `W₄` (`cosetDiscrepancyEnergy`) without
algebraic geometry, cohomology, or Mathlib, we formalize the **two algebraic pillars of
Stepanov's 1969 Elementary Polynomial Method** over `𝔽_p[X]` in pure Lean 4:

1. **Gaussian Elimination over `𝔽_p` (`fp_homog_linear_nontrivial_sol`)**:
   For ANY prime `p`, ANY `m < n`, and ANY `m × n` matrix `A` over `𝔽_p`, there exists a
   non-zero vector `v : [0, n) → [0, p)` satisfying `(∑_{j < n} A i j * v j) % p = 0` for
   all `i < m`. (Proved by elementary pivot elimination on `m`.)

2. **Hasse Hyperderivative Root-Multiplicity Bound (`poly_hasse_root_multiplicity_bound`)**:
   Representing a polynomial `f(X) = ∑_{i ≤ D} a_i X^i` over `𝔽_p[X]` with Hasse `k`-th
   hyperderivative `(E^(k) f)(x) = ∑_{i=k}^{D} C(i, k) a_i x^(i - k)`:
   If `f` is non-zero mod `p` and vanishes to Hasse order `≥ m` at `N` pairwise distinct
   points `x₀, ..., x_{N-1} ∈ [0, p)`, then **`N * m ≤ D`** — valid in **ALL** characteristics
   `p` (including `m ≥ p`, where ordinary derivatives fail!).

3. **Master Stepanov Auxiliary Polynomial Root Bound (`stepanov_auxiliary_poly_root_bound`)**:
   Combining Pillars 1 & 2: given `L` linearly independent basis polynomials of degree `≤ D`
   over `𝔽_p[X]` and `E < L` homogeneous linear constraints over `𝔽_p` whose solutions vanish
   to Hasse order `≥ m` on a set `S` of `N` distinct points in `𝔽_p`, we conclude **`N * m ≤ D`**!
-/

/-! #### Part 1: Pure `Int`-Mod-`p` Arithmetic & Gaussian Elimination over `𝔽_p` -/

/-- Self-contained binomial coefficient `C(n, k)` (zero Mathlib). -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_eq_zero_of_lt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [natChoose, ih (by omega : n' < k'), ih (by omega : n' < k' + 1)]

theorem sumInt_peel_zero (m : Nat) (g : Nat → Int) :
    sumInt (m + 1) g = g 0 + sumInt m (fun r => g (r + 1)) := by
  induction m with
  | zero => simp [sumInt]
  | succ t iht =>
    rw [sumInt, iht, sumInt]; omega

theorem fp_dvd_mul_cancel {p : Nat} (hp : IsPrime p) {a b : Nat}
    (ha : a % p ≠ 0) (hab : (a * b) % p = 0) : b % p = 0 := by
  have hd : p ∣ a * b := Nat.dvd_of_mod_eq_zero hab
  rcases prime_dvd_mul hp hd with hpa | hpb
  · exact absurd (Nat.mod_eq_zero_of_dvd hpa) ha
  · exact Nat.mod_eq_zero_of_dvd hpb

private theorem fp_inv_exists {p : Nat} (hp : IsPrime p) {a : Nat} (ha : a % p ≠ 0) :
    ∃ ai, ai < p ∧ (a * ai) % p = 1 := by
  have hp2 := hp.1
  have hmod_lt : a % p < p := Nat.mod_lt a (by omega)
  have hmod_pos : 1 ≤ a % p := by omega
  rcases (mul_mod_p_bijection hp hmod_pos hmod_lt).2.2 1 (by omega) with ⟨ai, hai_lt, hai⟩
  refine ⟨ai, hai_lt, ?_⟩
  rw [Nat.mul_mod a ai p, ← Nat.mod_mod a p, ← Nat.mul_mod (a % p) ai p, hai]

theorem sumInt_mod_eq_zero_of_congr {n p : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i % (p : Int) = g i % (p : Int)) :
    sumInt n f % (p : Int) = sumInt n g % (p : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [Int.add_emod, ih (fun i hi => h i (by omega)), h k (by omega), ← Int.add_emod]

private theorem sumInt_mul_left_emod (n p : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => (c * f i) % (p : Int)) % (p : Int) = (c * sumInt n f) % (p : Int) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    rw [Int.add_emod, ih, Int.emod_emod, ← Int.add_emod, Int.mul_add]

theorem sumInt_of_mod_zero {n p : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i % (p : Int) = 0) :
    sumInt n f % (p : Int) = 0 := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    rw [Int.add_emod, ih (fun i hi => h i (by omega)), h k (by omega)]
    simp

/-- **Fundamental Linear Algebra Lemma of Stepanov's Method (`𝔽_p` Gaussian Elimination)**:
For ANY prime `p`, ANY `m < n`, and ANY `m × n` integer matrix `A`, there exists a vector
`v : Nat → Int` with `0 ≤ v j < p` (`∀ j < n`), at least one non-zero entry (`∃ j < n, v j ≠ 0`),
and `(∑_{j < n} A i j * v j) % p = 0` for every row `i < m`! -/
theorem fp_homog_linear_nontrivial_sol {p : Nat} (hp : IsPrime p) :
    ∀ (m n : Nat) (A : Nat → Nat → Int), m < n →
      ∃ v : Nat → Int,
        (∀ j, j < n → 0 ≤ v j ∧ v j < (p : Int)) ∧
        (∃ j, j < n ∧ v j ≠ 0) ∧
        (∀ i, i < m → sumInt n (fun j => A i j * v j) % (p : Int) = 0) := by
  have hp2 : 2 ≤ p := hp.1
  intro m
  induction m with
  | zero =>
    intro n A hn
    refine ⟨fun j => if j = 0 then 1 else 0, ?_, ⟨0, hn, by decide⟩, fun i hi => by omega⟩
    intro j _
    dsimp only
    by_cases h0 : j = 0
    · rw [ite_eq_left h0]; omega
    · rw [ite_eq_right h0]; omega
  | succ k ih =>
    intro n A hkn
    by_cases hall0 : ∀ j, j < n → A k j % (p : Int) = 0
    · -- Last row is identically 0 mod p: apply IH to first k rows!
      rcases ih n A (by omega) with ⟨v, hv_range, hv_nz, hv_rows⟩
      refine ⟨v, hv_range, hv_nz, ?_⟩
      intro i hi
      by_cases hik : i = k
      · subst hik
        apply sumInt_of_mod_zero
        intro j hj
        rw [Int.mul_emod, hall0 j hj, Int.zero_mul, Int.zero_emod]
      · exact hv_rows i (by omega)
    · -- There is a pivot column c < n with A k c % p ≠ 0!
      have hpiv : ∃ c, c < n ∧ A k c % (p : Int) ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        exact hall0 (fun j hj => Classical.byContradiction (fun hne => hno ⟨j, hj, hne⟩))
      rcases hpiv with ⟨c, hcn, hAc_nz⟩
      have hAc_nat_pos : 0 < (A k c % (p : Int)).toNat := by
        have h1 : 0 ≤ A k c % (p : Int) := Int.emod_nonneg (A k c) (by omega)
        have h2 : A k c % (p : Int) < (p : Int) := Int.emod_lt_of_pos (A k c) (by omega)
        omega
      have hAc_nat_lt : (A k c % (p : Int)).toNat < p := by
        have h2 : A k c % (p : Int) < (p : Int) := Int.emod_lt_of_pos (A k c) (by omega)
        omega
      have hAc_nat_nz : (A k c % (p : Int)).toNat % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt hAc_nat_lt]; omega
      rcases fp_inv_exists hp hAc_nat_nz with ⟨ai, hai_lt, hai_eq⟩
      have hai_int : (A k c * (ai : Int)) % (p : Int) = 1 := by
        have hcast : ((A k c % (p : Int)).toNat : Int) = A k c % (p : Int) :=
          Int.toNat_of_nonneg (Int.emod_nonneg (A k c) (by omega))
        have h1 : (((A k c % (p : Int)).toNat * ai % p : Nat) : Int) = 1 := by rw [hai_eq]; rfl
        rw [Int.natCast_emod, Int.natCast_mul, hcast] at h1
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod] at h1
        exact h1
      -- Skip-column map: skip j' = if j' < c then j' else j' + 1
      let skip : Nat → Nat := fun j' => if j' < c then j' else j' + 1
      -- Reduced k × (n - 1) matrix A' obtained by eliminating column c using row k
      let A' : Nat → Nat → Int := fun i j' =>
        A i (skip j') - A i c * (ai : Int) * A k (skip j')
      have hkn1 : k < n - 1 := by omega
      rcases ih (n - 1) A' hkn1 with ⟨v', hv'_range, ⟨j0, hj0, hv'0⟩, hv'_rows⟩
      -- Lift v' to v on [0, n): v c = (-ai * ∑_{j' < n-1} A k (skip j') * v' j') % p
      let S_k : Int := sumInt (n - 1) (fun j' => A k (skip j') * v' j')
      let vc : Int := (-(ai : Int) * S_k) % (p : Int)
      let v : Nat → Int := fun j =>
        if j < c then v' j
        else if j = c then vc
        else v' (j - 1)
      have hv_skip : ∀ j', j' < n - 1 → v (skip j') = v' j' := by
        intro j' _
        dsimp only [v, skip]
        by_cases hlt : j' < c
        · rw [ite_eq_left hlt, ite_eq_left hlt]
        · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ j' + 1 < c), ite_eq_right (by omega : ¬ j' + 1 = c)]
          simp
      have hv_c : v c = vc := by
        dsimp only [v]; rw [ite_eq_right (by omega : ¬ c < c), ite_eq_left rfl]
      -- Helper: for any f : Nat → Int, sumInt n f = f c + sumInt (n - 1) (fun j' => f (skip j'))
      have hsum_split_skip : ∀ f : Nat → Int,
          sumInt n f = f c + sumInt (n - 1) (fun j' => f (skip j')) := by
        intro f
        have hgo : ∀ m, c < m → sumInt m f = f c + sumInt (m - 1) (fun j' => f (skip j')) := by
          intro m hm
          induction m with
          | zero => omega
          | succ t iht =>
            by_cases hct : c < t
            · have ht1 : t + 1 - 1 = (t - 1) + 1 := by omega
              simp only [sumInt]
              rw [ht1, sumInt, iht hct]
              have hsk : skip (t - 1) = t := by dsimp only [skip]; rw [ite_eq_right (by omega)]; omega
              rw [hsk]; omega
            · have heq : t = c := by omega
              subst t
              simp only [sumInt, Nat.add_sub_cancel]
              have hcongr : sumInt c f = sumInt c (fun j' => f (skip j')) :=
                sumInt_congr (fun j' hj' => by dsimp only [skip]; rw [ite_eq_left hj'])
              rw [hcongr]; omega
        exact hgo n hcn
      refine ⟨v, ?_, ⟨skip j0, by dsimp only [skip]; split <;> omega, by rw [hv_skip j0 hj0]; exact hv'0⟩, ?_⟩
      · intro j hj
        dsimp only [v]
        by_cases hlt : j < c
        · rw [ite_eq_left hlt]; exact hv'_range j (by omega)
        · rw [ite_eq_right hlt]
          by_cases heq : j = c
          · rw [ite_eq_left heq]
            exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
          · rw [ite_eq_right heq]; exact hv'_range (j - 1) (by omega)
      · intro i hi
        rw [hsum_split_skip (fun j => A i j * v j), hv_c]
        rw [sumInt_congr (fun j' hj' => by rw [hv_skip j' hj'])]
        by_cases hik : i = k
        · subst i
          change (A k c * vc + S_k) % (p : Int) = 0
          dsimp only [vc]
          rw [Int.add_emod, Int.mul_emod (A k c), Int.emod_emod, ← Int.mul_emod (A k c)]
          have h1 : A k c * (-(ai : Int) * S_k) = -((A k c * (ai : Int)) * S_k) := by
            rw [Int.neg_mul, Int.mul_neg, Int.mul_assoc]
          rw [h1, ← Int.add_emod]
          have h2 : (-((A k c * (ai : Int)) * S_k) + S_k) % (p : Int) = 0 := by
            have hfac : -((A k c * (ai : Int)) * S_k) + S_k = (1 - A k c * (ai : Int)) * S_k := by
              rw [Int.sub_mul, Int.one_mul]; omega
            have h0 : (1 - A k c * (ai : Int)) % (p : Int) = 0 := by
              rw [Int.sub_emod, hai_int, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < (p : Int))]
              simp
            rw [hfac, Int.mul_emod, h0, Int.zero_mul, Int.zero_emod]
          exact h2
        · -- Row i < k: rewrite via A' i j' = A i (skip j') - A i c * ai * A k (skip j')!
          have hrow' := hv'_rows i (by omega)
          dsimp only [A'] at hrow'
          have hexp : sumInt (n - 1) (fun j' => (A i (skip j') - A i c * (ai : Int) * A k (skip j')) * v' j') =
              sumInt (n - 1) (fun j' => A i (skip j') * v' j') - A i c * (ai : Int) * S_k := by
            have hterm : ∀ j', (A i (skip j') - A i c * (ai : Int) * A k (skip j')) * v' j' =
                A i (skip j') * v' j' - (A i c * (ai : Int)) * (A k (skip j') * v' j') := by
              intro j'; rw [Int.sub_mul, Int.mul_assoc]
            rw [sumInt_congr (fun j' _ => hterm j'), sumInt_sub, sumInt_mul_left]
          rw [hexp] at hrow'
          dsimp only [vc]
          rw [Int.add_emod, Int.mul_emod (A i c), Int.emod_emod, ← Int.mul_emod (A i c), ← Int.add_emod]
          have hmatch : A i c * (-(ai : Int) * S_k) + sumInt (n - 1) (fun j' => A i (skip j') * v' j') =
              sumInt (n - 1) (fun j' => A i (skip j') * v' j') - A i c * (ai : Int) * S_k := by
            rw [Int.neg_mul, Int.mul_neg, Int.mul_assoc]; omega
          rw [hmatch]; exact hrow'

/-! #### Part 2: Polynomials over `𝔽_p[X]`, Hasse Hyperderivatives, & Root-Multiplicity Bound -/

/-- Evaluation of polynomial `f(X) = ∑_{i ≤ D} a_i X^i` at `x` in `ℤ`. -/
def polyEvalInt (D : Nat) (a : Nat → Int) (x : Int) : Int :=
  sumInt (D + 1) (fun i => a i * x ^ i)

/-- `k`-th Hasse hyperderivative `(E^(k) f)(x) = ∑_{i=k}^{D} C(i, k) * a_i * x^(i - k)` in `ℤ`. -/
def hasseEvalInt (D k : Nat) (a : Nat → Int) (x : Int) : Int :=
  sumInt (D + 1) (fun i => if k ≤ i then ((natChoose i k : Nat) : Int) * a i * x ^ (i - k) else 0)

/-- Non-zero polynomial mod `p` of degree `≤ D`. -/
def PolyNonZeroMod (p D : Nat) (a : Nat → Int) : Prop :=
  ∃ i, i ≤ D ∧ a i % (p : Int) ≠ 0

/-- Hasse vanishing to order `≥ m` at `x` mod `p`. -/
def HasseVanishesTo (p D m : Nat) (a : Nat → Int) (x : Int) : Prop :=
  ∀ k, k < m → hasseEvalInt D k a x % (p : Int) = 0

private theorem hasseEvalInt_zero (D : Nat) (a : Nat → Int) (x : Int) :
    hasseEvalInt D 0 a x = polyEvalInt D a x := by
  dsimp only [hasseEvalInt, polyEvalInt]
  apply sumInt_congr; intro i _
  simp [natChoose]

/-- **Explicit Division by `(X - x₀)` over `𝔽_p[X]` & Exact Hasse-Leibniz Rule**:
If `f` of degree `≤ D` (`D ≥ 1`) is non-zero mod `p` and `f(x₀) ≡ 0 (mod p)`, then the explicit
Horner quotient `q` of degree `≤ D - 1` is non-zero mod `p`, drops Hasse multiplicity at `x₀` by
at most 1, and preserves Hasse multiplicity at every `x ≢ x₀ (mod p)`! -/
private theorem poly_div_linear_hasse {p D : Nat} (_hp : IsPrime p) (hD1 : 1 ≤ D)
    (a : Nat → Int) (x0 : Int)
    (h_nz : PolyNonZeroMod p D a)
    (h_root : polyEvalInt D a x0 % (p : Int) = 0) :
    ∃ b : Nat → Int,
      PolyNonZeroMod p (D - 1) b ∧
      (∀ x : Int, polyEvalInt D a x % (p : Int) = ((x - x0) * polyEvalInt (D - 1) b x) % (p : Int)) ∧
      (∀ k : Nat, ∀ x : Int,
        hasseEvalInt D (k + 1) a x % (p : Int) =
        ((x - x0) * hasseEvalInt (D - 1) (k + 1) b x + hasseEvalInt (D - 1) k b x) % (p : Int)) := by
  -- Explicit Horner quotient: b j = ∑_{r = 0}^{D - 1 - j} a (j + 1 + r) * x0^r (for j < D), 0 for j ≥ D
  let b : Nat → Int := fun j =>
    if j < D then sumInt (D - j) (fun r => a (j + 1 + r) * x0 ^ r) else 0
  -- Key telescoping identity:
  -- (1) For 1 ≤ i ≤ D - 1: b (i - 1) - x0 * b i = a i
  -- (2) b (D - 1) = a D
  -- (3) a 0 + x0 * b 0 = polyEvalInt D a x0 ≡ 0 (mod p)
  have hb_top : b (D - 1) = a D := by
    dsimp only [b]
    rw [ite_eq_left (by omega : D - 1 < D)]
    have hsub : D - (D - 1) = 1 := by omega
    rw [hsub]
    simp only [sumInt, Int.zero_add, Nat.add_zero, Int.pow_zero, Int.mul_one]
    congr 1; omega
  have hb_step : ∀ i, 1 ≤ i → i < D → b (i - 1) - x0 * b i = a i := by
    intro i hi1 hiD
    dsimp only [b]
    rw [ite_eq_left (by omega : i - 1 < D), ite_eq_left hiD]
    have hsub : D - (i - 1) = (D - i) + 1 := by omega
    rw [hsub]
    rw [sumInt_peel_zero (D - i) (fun r => a (i - 1 + 1 + r) * x0 ^ r)]
    have hr0 : a (i - 1 + 1 + 0) * x0 ^ 0 = a i := by
      have : i - 1 + 1 + 0 = i := by omega
      rw [this, Int.pow_zero, Int.mul_one]
    have htail : sumInt (D - i) (fun r => a (i - 1 + 1 + (r + 1)) * x0 ^ (r + 1)) =
        x0 * sumInt (D - i) (fun r => a (i + 1 + r) * x0 ^ r) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro r _
      have hidx : i - 1 + 1 + (r + 1) = i + 1 + r := by omega
      rw [hidx, Int.pow_succ]; ac_rfl
    rw [hr0, htail]; omega
  have hb_bot : a 0 + x0 * b 0 = polyEvalInt D a x0 := by
    dsimp only [b, polyEvalInt]
    rw [ite_eq_left (by omega : 0 < D)]
    rw [sumInt_peel_zero D (fun i => a i * x0 ^ i), Int.pow_zero, Int.mul_one, ← sumInt_mul_left]
    congr 1
    apply sumInt_congr; intro r _
    have hidx : 0 + 1 + r = r + 1 := by omega
    rw [hidx, Int.pow_succ]; ac_rfl
  -- Unified coefficient identity mod p: for all i ≤ D,
  -- a i ≡ (if 1 ≤ i then b (i - 1) else 0) - x0 * (if i < D then b i else 0) (mod p)
  have hcoeff_mod : ∀ i, i ≤ D →
      a i % (p : Int) = ((if 1 ≤ i then b (i - 1) else 0) - x0 * (if i < D then b i else 0)) % (p : Int) := by
    intro i hiD
    by_cases h0 : i = 0
    · subst h0
      simp only [Nat.not_le.mpr (by decide : 0 < 1), ↓reduceIte, ite_eq_left (by omega : 0 < D), Int.zero_sub]
      -- a 0 + x0 * b 0 = polyEvalInt D a x0 ≡ 0 (mod p) => a 0 ≡ -(x0 * b 0) (mod p)
      have h1 : (a 0 + x0 * b 0) % (p : Int) = 0 := by rw [hb_bot]; exact h_root
      have h2 : a 0 = (a 0 + x0 * b 0) + (-(x0 * b 0)) := by omega
      rw [h2, Int.add_emod, h1, Int.zero_add, Int.emod_emod]
    · rw [ite_eq_left (by omega : 1 ≤ i)]
      by_cases htop : i = D
      · subst i
        rw [ite_eq_right (by omega : ¬ D < D), Int.mul_zero, Int.sub_zero, hb_top]
      · rw [ite_eq_left (by omega : i < D), hb_step i (by omega) (by omega)]
  -- 1. Non-zero check for b
  have hb_nz : PolyNonZeroMod p (D - 1) b := by
    apply Classical.byContradiction
    intro hall0
    rcases h_nz with ⟨i, hiD, hai⟩
    have hb0 : ∀ j, j < D → b j % (p : Int) = 0 := fun j hj =>
      Classical.byContradiction (fun hne => hall0 ⟨j, by omega, hne⟩)
    have hcm := hcoeff_mod i hiD
    rw [hcm] at hai
    apply hai
    rw [Int.sub_emod]
    have h1 : (if 1 ≤ i then b (i - 1) else 0) % (p : Int) = 0 := by
      by_cases h1' : 1 ≤ i
      · rw [ite_eq_left h1']; exact hb0 (i - 1) (by omega)
      · rw [ite_eq_right h1']; simp
    have h2 : (x0 * if i < D then b i else 0) % (p : Int) = 0 := by
      by_cases h2' : i < D
      · rw [ite_eq_left h2', Int.mul_emod, hb0 i h2', Int.mul_zero, Int.zero_emod]
      · rw [ite_eq_right h2', Int.mul_zero, Int.zero_emod]
    rw [h1, h2]; simp
  -- 2. Exact algebraic shift identity: for any g : Nat → Int,
  -- sumInt (D + 1) (fun i => (if 1 ≤ i then g (i - 1) else 0)) = sumInt D g
  have hshift_sum : ∀ g : Nat → Int, sumInt (D + 1) (fun i => if 1 ≤ i then g (i - 1) else 0) = sumInt D g := by
    intro g
    rw [sumInt_peel_zero D]
    simp only [Nat.not_le.mpr (by decide : 0 < 1), ↓reduceIte, Int.zero_add]
    apply sumInt_congr; intro r _
    rw [ite_eq_left (by omega : 1 ≤ r + 1)]
    simp
  have htrunc_sum : ∀ g : Nat → Int, sumInt (D + 1) (fun i => if i < D then g i else 0) = sumInt D g := by
    intro g
    simp only [sumInt, Nat.lt_irrefl, ↓reduceIte, Int.add_zero]
    exact sumInt_congr (fun i hi => ite_eq_left hi)
  -- 3. Evaluation identity: polyEvalInt D a x ≡ (x - x0) * polyEvalInt (D - 1) b x (mod p)
  have heval : ∀ x : Int, polyEvalInt D a x % (p : Int) = ((x - x0) * polyEvalInt (D - 1) b x) % (p : Int) := by
    intro x
    dsimp only [polyEvalInt]
    have hDm1 : D - 1 + 1 = D := by omega
    rw [hDm1]
    have hcongr : sumInt (D + 1) (fun i => a i * x ^ i) % (p : Int) =
        sumInt (D + 1) (fun i => ((if 1 ≤ i then b (i - 1) else 0) - x0 * (if i < D then b i else 0)) * x ^ i) % (p : Int) :=
      sumInt_mod_eq_zero_of_congr (fun i hi => by rw [Int.mul_emod, hcoeff_mod i (by omega), ← Int.mul_emod])
    rw [hcongr]
    have hsplit : sumInt (D + 1) (fun i => ((if 1 ≤ i then b (i - 1) else 0) - x0 * (if i < D then b i else 0)) * x ^ i) =
        (x - x0) * sumInt D (fun j => b j * x ^ j) := by
      have hterm : ∀ i, ((if 1 ≤ i then b (i - 1) else 0) - x0 * (if i < D then b i else 0)) * x ^ i =
          (if 1 ≤ i then x * (b (i - 1) * x ^ (i - 1)) else 0) -
          (if i < D then x0 * (b i * x ^ i) else 0) := by
        intro i
        rw [Int.sub_mul]
        congr 1
        · by_cases h1 : 1 ≤ i
          · rw [ite_eq_left h1, ite_eq_left h1]
            have hpow : x ^ i = x ^ (i - 1 + 1) := by congr 1; omega
            rw [hpow, Int.pow_succ]; ac_rfl
          · rw [ite_eq_right h1, ite_eq_right h1, Int.zero_mul]
        · by_cases h2 : i < D
          · rw [ite_eq_left h2, ite_eq_left h2, Int.mul_assoc]
          · rw [ite_eq_right h2, ite_eq_right h2, Int.mul_zero, Int.zero_mul]
      rw [sumInt_congr (fun i _ => hterm i), sumInt_sub]
      rw [hshift_sum (fun j => x * (b j * x ^ j)), htrunc_sum (fun j => x0 * (b j * x ^ j))]
      rw [sumInt_mul_left, sumInt_mul_left, Int.sub_mul]
    rw [hsplit]
  -- 4. Hasse-Leibniz identity for k + 1:
  have hhasse : ∀ k : Nat, ∀ x : Int,
      hasseEvalInt D (k + 1) a x % (p : Int) =
      ((x - x0) * hasseEvalInt (D - 1) (k + 1) b x + hasseEvalInt (D - 1) k b x) % (p : Int) := by
    intro k x
    dsimp only [hasseEvalInt]
    have hDm1 : D - 1 + 1 = D := by omega
    rw [hDm1]
    have hcongr : sumInt (D + 1) (fun i => if k + 1 ≤ i then ((natChoose i (k + 1) : Nat) : Int) * a i * x ^ (i - (k + 1)) else 0) % (p : Int) =
        sumInt (D + 1) (fun i => if k + 1 ≤ i then
          ((natChoose i (k + 1) : Nat) : Int) * ((if 1 ≤ i then b (i - 1) else 0) - x0 * (if i < D then b i else 0)) * x ^ (i - (k + 1))
          else 0) % (p : Int) := by
      apply sumInt_mod_eq_zero_of_congr; intro i hi
      by_cases hki : k + 1 ≤ i
      · rw [ite_eq_left hki, ite_eq_left hki]
        rw [Int.mul_emod _ (x ^ (i - (k + 1))), Int.mul_emod ((natChoose i (k + 1) : Nat) : Int),
            hcoeff_mod i (by omega), ← Int.mul_emod ((natChoose i (k + 1) : Nat) : Int),
            ← Int.mul_emod _ (x ^ (i - (k + 1)))]
      · rw [ite_eq_right hki, ite_eq_right hki]
    rw [hcongr]
    have hexact : sumInt (D + 1) (fun i => if k + 1 ≤ i then
          ((natChoose i (k + 1) : Nat) : Int) * ((if 1 ≤ i then b (i - 1) else 0) - x0 * (if i < D then b i else 0)) * x ^ (i - (k + 1))
          else 0) =
        (x - x0) * sumInt D (fun j => if k + 1 ≤ j then ((natChoose j (k + 1) : Nat) : Int) * b j * x ^ (j - (k + 1)) else 0) +
        sumInt D (fun j => if k ≤ j then ((natChoose j k : Nat) : Int) * b j * x ^ (j - k) else 0) := by
      have hterm : ∀ i, (if k + 1 ≤ i then
          ((natChoose i (k + 1) : Nat) : Int) * ((if 1 ≤ i then b (i - 1) else 0) - x0 * (if i < D then b i else 0)) * x ^ (i - (k + 1))
          else 0) =
          (if 1 ≤ i then
            (if k + 1 ≤ i - 1 then x * (((natChoose (i - 1) (k + 1) : Nat) : Int) * b (i - 1) * x ^ (i - 1 - (k + 1))) else 0) +
            (if k ≤ i - 1 then ((natChoose (i - 1) k : Nat) : Int) * b (i - 1) * x ^ (i - 1 - k) else 0)
           else 0) -
          (if i < D then
            (if k + 1 ≤ i then x0 * (((natChoose i (k + 1) : Nat) : Int) * b i * x ^ (i - (k + 1))) else 0)
           else 0) := by
        intro i
        by_cases hki : k + 1 ≤ i
        · have hi1 : 1 ≤ i := by omega
          rw [ite_eq_left hki, ite_eq_left hi1, ite_eq_left hi1, ite_eq_left (by omega : k ≤ i - 1)]
          -- Pascal's identity: C(i, k + 1) = C(i - 1, k) + C(i - 1, k + 1)!
          have hpascal : natChoose i (k + 1) = natChoose (i - 1) k + natChoose (i - 1) (k + 1) := by
            have heq : i = (i - 1) + 1 := by omega
            rw [heq]; rfl
          have hsub_eq : i - (k + 1) = i - 1 - k := by omega
          have hfirst : ((natChoose i (k + 1) : Nat) : Int) * b (i - 1) * x ^ (i - (k + 1)) =
              (if k + 1 ≤ i - 1 then x * (((natChoose (i - 1) (k + 1) : Nat) : Int) * b (i - 1) * x ^ (i - 1 - (k + 1))) else 0) +
              ((natChoose (i - 1) k : Nat) : Int) * b (i - 1) * x ^ (i - 1 - k) := by
            by_cases hki2 : k + 1 ≤ i - 1
            · rw [ite_eq_left hki2, hpascal]
              push_cast
              have hpow : x ^ (i - (k + 1)) = x * x ^ (i - 1 - (k + 1)) := by
                have heq : i - (k + 1) = (i - 1 - (k + 1)) + 1 := by omega
                rw [heq, Int.pow_succ]; ac_rfl
              rw [Int.add_mul, Int.add_mul, hsub_eq]
              have hA : ((natChoose (i - 1) (k + 1) : Nat) : Int) * b (i - 1) * x ^ (i - 1 - k) =
                  x * (((natChoose (i - 1) (k + 1) : Nat) : Int) * b (i - 1) * x ^ (i - 1 - (k + 1))) := by
                rw [← hsub_eq, hpow]; ac_rfl
              rw [hA]; omega
            · rw [ite_eq_right hki2, Int.zero_add, hpascal]
              have hc0 : natChoose (i - 1) (k + 1) = 0 := natChoose_eq_zero_of_lt (by omega)
              rw [hc0, Nat.add_zero, hsub_eq]
          rw [Int.mul_sub, Int.sub_mul, hfirst]
          congr 1
          by_cases hiD : i < D
          · rw [ite_eq_left hiD, ite_eq_left hiD, ite_eq_left hki]; ac_rfl
          · rw [ite_eq_right hiD, ite_eq_right hiD, Int.mul_zero, Int.mul_zero, Int.zero_mul]
        · rw [ite_eq_right hki]
          have h1 : (if 1 ≤ i then
              (if k + 1 ≤ i - 1 then x * (((natChoose (i - 1) (k + 1) : Nat) : Int) * b (i - 1) * x ^ (i - 1 - (k + 1))) else 0) +
              (if k ≤ i - 1 then ((natChoose (i - 1) k : Nat) : Int) * b (i - 1) * x ^ (i - 1 - k) else 0)
            else 0) = 0 := by
            by_cases hi1 : 1 ≤ i
            · rw [ite_eq_left hi1, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
            · rw [ite_eq_right hi1]
          have h2 : (if i < D then
              (if k + 1 ≤ i then x0 * (((natChoose i (k + 1) : Nat) : Int) * b i * x ^ (i - (k + 1))) else 0)
            else 0) = 0 := by
            by_cases hiD : i < D
            · rw [ite_eq_left hiD, ite_eq_right hki]
            · rw [ite_eq_right hiD]
          rw [h1, h2]; simp
      rw [sumInt_congr (fun i _ => hterm i), sumInt_sub]
      rw [hshift_sum (fun j =>
            (if k + 1 ≤ j then x * (((natChoose j (k + 1) : Nat) : Int) * b j * x ^ (j - (k + 1))) else 0) +
            (if k ≤ j then ((natChoose j k : Nat) : Int) * b j * x ^ (j - k) else 0)),
          htrunc_sum (fun j =>
            if k + 1 ≤ j then x0 * (((natChoose j (k + 1) : Nat) : Int) * b j * x ^ (j - (k + 1))) else 0)]
      rw [sumInt_add]
      have hmul_x : sumInt D (fun j => if k + 1 ≤ j then x * (((natChoose j (k + 1) : Nat) : Int) * b j * x ^ (j - (k + 1))) else 0) =
          x * sumInt D (fun j => if k + 1 ≤ j then ((natChoose j (k + 1) : Nat) : Int) * b j * x ^ (j - (k + 1)) else 0) := by
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro j _; split <;> simp
      have hmul_x0 : sumInt D (fun j => if k + 1 ≤ j then x0 * (((natChoose j (k + 1) : Nat) : Int) * b j * x ^ (j - (k + 1))) else 0) =
          x0 * sumInt D (fun j => if k + 1 ≤ j then ((natChoose j (k + 1) : Nat) : Int) * b j * x ^ (j - (k + 1)) else 0) := by
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro j _; split <;> simp
      rw [hmul_x, hmul_x0, Int.sub_mul]; omega
    rw [hexact]
  exact ⟨b, hb_nz, heval, hhasse⟩

/-- Helper: peeling off `m` copies of `(X - x₀)` drops degree by `m` while preserving Hasse
vanishing at all other points `x ≢ x₀ (mod p)`. -/
private theorem poly_div_pow_hasse {p : Nat} (hp : IsPrime p) :
    ∀ (m D : Nat) (a : Nat → Int) (x0 : Int),
      PolyNonZeroMod p D a →
      HasseVanishesTo p D m a x0 →
      m ≤ D ∧ ∃ b : Nat → Int,
        PolyNonZeroMod p (D - m) b ∧
        ∀ (x : Int) (m' : Nat), (x - x0) % (p : Int) ≠ 0 →
          HasseVanishesTo p D m' a x →
          HasseVanishesTo p (D - m) m' b x := by
  intro m
  induction m with
  | zero =>
    intro D a x0 hnz _
    exact ⟨by omega, a, by simpa using hnz, fun x m' _ hv => by simpa using hv⟩
  | succ k ih =>
    intro D a x0 hnz hv
    have hD1 : 1 ≤ D := by
      by_cases h0 : D = 0
      · subst h0
        exfalso
        rcases hnz with ⟨i, hi0, hai⟩
        have hi : i = 0 := by omega
        subst hi
        have hroot := hv 0 (by omega)
        rw [hasseEvalInt_zero] at hroot
        dsimp only [polyEvalInt] at hroot
        simp only [sumInt, Int.zero_add, Int.pow_zero, Int.mul_one] at hroot
        exact hai hroot
      · omega
    have hroot : polyEvalInt D a x0 % (p : Int) = 0 := by
      have := hv 0 (by omega); rwa [hasseEvalInt_zero] at this
    rcases poly_div_linear_hasse hp hD1 a x0 hnz hroot with ⟨q, hq_nz, hq_eval, hq_hasse⟩
    have hq_van0 : HasseVanishesTo p (D - 1) k q x0 := by
      intro j hj
      have h1 := hq_hasse j x0
      have h2 := hv (j + 1) (by omega)
      rw [h2, Int.sub_self, Int.zero_mul, Int.zero_add] at h1
      exact h1.symm
    rcases ih (D - 1) q x0 hq_nz hq_van0 with ⟨hk_le, b, hb_nz, hb_pres⟩
    have hsub : D - 1 - k = D - (k + 1) := by omega
    rw [hsub] at hb_nz hb_pres
    refine ⟨by omega, b, hb_nz, ?_⟩
    intro x m' hne hvx
    -- First show q vanishes to order m' at x (since x - x0 ≢ 0 mod p)!
    have hq_vx : HasseVanishesTo p (D - 1) m' q x := by
      intro j hj
      induction j with
      | zero =>
        rw [hasseEvalInt_zero]
        have h1 := hq_eval x
        have h2 := hvx 0 hj
        rw [hasseEvalInt_zero] at h2
        rw [h2] at h1
        have hprod0 : ((x - x0) * polyEvalInt (D - 1) q x) % (p : Int) = 0 := h1.symm
        -- Cancel (x - x0) mod p via prime_dvd_mul!
        have hp2 := hp.1
        have hnat1 : ((x - x0) % (p : Int)).toNat % p ≠ 0 := by
          have hnn := Int.emod_nonneg (x - x0) (by omega : (p : Int) ≠ 0)
          have hlt := Int.emod_lt_of_pos (x - x0) (by omega : 0 < (p : Int))
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hnat2 : (((x - x0) % (p : Int)).toNat * (polyEvalInt (D - 1) q x % (p : Int)).toNat) % p = 0 := by
          have h1' : (((((x - x0) % (p : Int)).toNat * (polyEvalInt (D - 1) q x % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
            rw [Int.natCast_emod, Int.natCast_mul,
                Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
                Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
                ← Int.mul_emod]
            exact hprod0
          omega
        have hres := fp_dvd_mul_cancel hp hnat1 hnat2
        have hnn := Int.emod_nonneg (polyEvalInt (D - 1) q x) (by omega : (p : Int) ≠ 0)
        have hlt := Int.emod_lt_of_pos (polyEvalInt (D - 1) q x) (by omega : 0 < (p : Int))
        rw [Nat.mod_eq_of_lt (by omega)] at hres
        omega
      | succ j0 ihj =>
        have hprev := ihj (by omega)
        have h1 := hq_hasse j0 x
        have h2 := hvx (j0 + 1) hj
        rw [h2] at h1
        have hprod0 : ((x - x0) * hasseEvalInt (D - 1) (j0 + 1) q x) % (p : Int) = 0 := by
          rw [Int.add_emod, hprev, Int.add_zero, Int.emod_emod] at h1
          exact h1.symm
        have hp2 := hp.1
        have hnat1 : ((x - x0) % (p : Int)).toNat % p ≠ 0 := by
          have hnn := Int.emod_nonneg (x - x0) (by omega : (p : Int) ≠ 0)
          have hlt := Int.emod_lt_of_pos (x - x0) (by omega : 0 < (p : Int))
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hnat2 : (((x - x0) % (p : Int)).toNat * (hasseEvalInt (D - 1) (j0 + 1) q x % (p : Int)).toNat) % p = 0 := by
          have h1' : (((((x - x0) % (p : Int)).toNat * (hasseEvalInt (D - 1) (j0 + 1) q x % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
            rw [Int.natCast_emod, Int.natCast_mul,
                Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
                Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
                ← Int.mul_emod]
            exact hprod0
          omega
        have hres := fp_dvd_mul_cancel hp hnat1 hnat2
        have hnn := Int.emod_nonneg (hasseEvalInt (D - 1) (j0 + 1) q x) (by omega : (p : Int) ≠ 0)
        have hlt := Int.emod_lt_of_pos (hasseEvalInt (D - 1) (j0 + 1) q x) (by omega : 0 < (p : Int))
        rw [Nat.mod_eq_of_lt (by omega)] at hres
        omega
    exact hb_pres x m' hne hq_vx

/-- **Stepanov Hasse-Multiplicity Root Bound over `𝔽_p[X]` (All Characteristics `p`)**:
If `f(X) = ∑_{i ≤ D} a_i X^i` is non-zero mod `p` and vanishes to Hasse order `≥ m` at `N`
pairwise distinct points `pts 0, ..., pts (N - 1) ∈ [0, p)`, then **`N * m ≤ D`**! -/
theorem poly_hasse_root_multiplicity_bound {p : Nat} (hp : IsPrime p) :
    ∀ (N D m : Nat) (a : Nat → Int) (pts : Nat → Nat),
      PolyNonZeroMod p D a →
      (∀ r, r < N → pts r < p) →
      (∀ r1 r2, r1 < N → r2 < N → pts r1 = pts r2 → r1 = r2) →
      (∀ r, r < N → HasseVanishesTo p D m a (pts r : Int)) →
      N * m ≤ D := by
  intro N
  induction N with
  | zero => intro D m a pts _ _ _ _; simp
  | succ k ih =>
    intro D m a pts hnz hpts_lt hpts_inj hvan
    rcases poly_div_pow_hasse hp m D a (pts k : Int) hnz (hvan k (by omega)) with
      ⟨hm_le, b, hb_nz, hb_pres⟩
    have hvan_b : ∀ r, r < k → HasseVanishesTo p (D - m) m b (pts r : Int) := by
      intro r hr
      have hne : ((pts r : Int) - (pts k : Int)) % (p : Int) ≠ 0 := by
        intro h0
        have hr_lt := hpts_lt r (by omega)
        have hk_lt := hpts_lt k (by omega)
        have hne_pt : pts r ≠ pts k := fun heq => by have := hpts_inj r k (by omega) (by omega) heq; omega
        have hp2 := hp.1
        rcases Int.dvd_of_emod_eq_zero h0 with ⟨q0, hq0⟩
        by_cases hq_zero : q0 = 0
        · rw [hq_zero, Int.mul_zero] at hq0; omega
        · by_cases hq_pos : 1 ≤ q0
          · have : (p : Int) * 1 ≤ (p : Int) * q0 := Int.mul_le_mul_of_nonneg_left hq_pos (by omega); omega
          · have : (p : Int) * q0 ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
      exact hb_pres (pts r : Int) m hne (hvan r (by omega))
    have hih := ih (D - m) m b pts hb_nz (fun r hr => hpts_lt r (by omega))
      (fun r1 r2 h1 h2 heq => hpts_inj r1 r2 (by omega) (by omega) heq) hvan_b
    rw [Nat.succ_mul]; omega

/-! #### Part 3: Master Stepanov Auxiliary Polynomial Root-Count Theorem -/

/-- **Master Stepanov Auxiliary Polynomial Method Theorem over `𝔽_p[X]`**:
Given:
- `L` basis polynomials `B 0, ..., B (L - 1)` of degree `≤ D` over `𝔽_p[X]` that are
  **linearly independent mod `p`** (any non-zero `v : [0, L) → [0, p)` yields a non-zero
  linear combination `Φ(X) = ∑_{j < L} v_j B_j(X)` mod `p`),
- `E < L` homogeneous linear equations `A` over `𝔽_p` such that every solution `v` makes
  `Φ(X)` vanish to Hasse order `≥ m` at all `N` distinct points `pts 0, ..., pts (N - 1) ∈ [0, p)`.
Then **`N * m ≤ D`**! -/
theorem stepanov_auxiliary_poly_root_bound {p D L E N m : Nat} (hp : IsPrime p)
    (hEL : E < L)
    (B : Nat → Nat → Int)
    (A : Nat → Nat → Int)
    (pts : Nat → Nat)
    (hpts_lt : ∀ r, r < N → pts r < p)
    (hpts_inj : ∀ r1 r2, r1 < N → r2 < N → pts r1 = pts r2 → r1 = r2)
    (hB_indep : ∀ v : Nat → Int,
      (∀ j, j < L → 0 ≤ v j ∧ v j < (p : Int)) →
      (∃ j, j < L ∧ v j ≠ 0) →
      PolyNonZeroMod p D (fun i => sumInt L (fun j => v j * B j i)))
    (hvanish : ∀ v : Nat → Int,
      (∀ j, j < L → 0 ≤ v j ∧ v j < (p : Int)) →
      (∀ e, e < E → sumInt L (fun j => A e j * v j) % (p : Int) = 0) →
      ∀ r, r < N → HasseVanishesTo p D m (fun i => sumInt L (fun j => v j * B j i)) (pts r : Int)) :
    N * m ≤ D := by
  rcases fp_homog_linear_nontrivial_sol hp E L A hEL with ⟨v, hv_range, hv_nz, hv_eqs⟩
  have hPhi_nz := hB_indep v hv_range hv_nz
  have hPhi_van := hvanish v hv_range hv_eqs
  exact poly_hasse_root_multiplicity_bound hp N D m (fun i => sumInt L (fun j => v j * B j i))
    pts hPhi_nz hpts_lt hpts_inj hPhi_van

end OeisA380328
