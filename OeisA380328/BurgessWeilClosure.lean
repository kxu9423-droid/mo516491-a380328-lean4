import OeisA380328.StepanovWeil

namespace OeisA380328

/-!
### Section 35: Möbius Degree Reduction (`4 → 3`), Unconditional Weil Quartic Character-Sum Bound, & Closing the Burgess 4th-Moment Loop (`W₄`)

Using Section 34's unconditional `stepanov_weil_hyperelliptic_bound` (`s = 3`), we close the
analytic loop for the quadratic Burgess 4th moment in **100% pure Lean 4.36.0** (zero Mathlib,
zero complex numbers, zero `sorry`):

1. **Pure-Integer Legendre Symbol (`legendreInt`) & Exact Zero-Sum (`legendreInt_sum_zero`)**:
   Defined via Euler's criterion `x^((p - 1) / 2) % p`. Using `poly_hasse_root_multiplicity_bound`
   on `X^((p - 1) / 2) ± 1`, we prove `N₊ = N₋ = (p - 1) / 2` and `∑_{z < p} χ₂(z) = 0`.

2. **Möbius Reciprocal Reduction (`4 → 3`) & Unconditional Weil Quartic Bound (`weil_quartic_legendre_sum_bound`)**:
   For ANY odd prime `p ≥ 576` and ANY pairwise distinct `b₁, b₂, b₃, b₄ ∈ [0, p)`:
   Substituting `y = -b₁ + t⁻¹` maps `g(y) = ∏ (y + bᵢ)` to `t⁻⁴ * h(t)` where
   `h(t) = (1 + c₂ t)(1 + c₃ t)(1 + c₄ t)` has **exact odd degree `s = 3`**!
   Applying `stepanov_weil_hyperelliptic_bound` (`s = 3`) for both `λ = 1` and `λ = -1` yields:
     **`|∑_{y < p} χ₂((y + b₁)(y + b₂)(y + b₃)(y + b₄))| ≤ 32 * (Nat.sqrt p + 1) + 4`**!

3. **Unconditional Burgess 4th-Moment Legendre Bound (`burgess_fourth_moment_legendre_bound`)**:
   For **EVERY** odd prime `p ≥ 576` and **EVERY** `M ≤ p`:
     **`∑_{y < p} (∑_{t < M} χ₂(y + t))⁴ ≤ 3 * M² * p + 36 * M⁴ * (Nat.sqrt p + 1)`**!

4. **End-to-End Closure of Section 32's `cosetDiscrepancyEnergy` (`burgess_fourth_moment_coset_energy_d2`)**:
   For the quadratic subgroup `H = (𝔽_pˣ)²` (`d = 2`), directly bounding `W₄ = cosetDiscrepancyEnergy`:
     **`W₄ ≤ 24 * M² * p + 288 * M⁴ * (Nat.sqrt p + 1) + 8 * p`**!
-/

/-! #### Part 1: Pure-Integer Legendre Symbol, Euler's Criterion, & Exact Zero-Sum -/

/-- Pure-integer Legendre symbol `χ₂(x) ∈ {-1, 0, 1}` mod odd prime `p`. -/
def legendreInt (p : Nat) (x : Int) : Int :=
  if x % (p : Int) = 0 then 0
  else if (x ^ ((p - 1) / 2)) % (p : Int) = 1 then 1
  else -1

private theorem legendreInt_mod (p : Nat) (x : Int) :
    legendreInt p (x % (p : Int)) = legendreInt p x := by
  dsimp only [legendreInt]
  rw [Int.emod_emod]
  have hpow : ∀ k : Nat, ((x % (p : Int)) ^ k) % (p : Int) = (x ^ k) % (p : Int) := by
    intro k
    induction k with
    | zero => simp
    | succ t iht =>
      rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, iht, Int.emod_emod, ← Int.mul_emod]
  rw [hpow]

private theorem legendreInt_zero_of_mod_zero (p : Nat) {x : Int} (h : x % (p : Int) = 0) :
    legendreInt p x = 0 := by
  dsimp only [legendreInt]; rw [ite_eq_left h]

private theorem legendreInt_abs_le_one (p : Nat) (x : Int) :
    -1 ≤ legendreInt p x ∧ legendreInt p x ≤ 1 := by
  dsimp only [legendreInt]
  split
  · omega
  · split <;> omega

theorem fermat_little_int_nz {p : Nat} (hp : IsPrime p) {x : Int} (hx : x % (p : Int) ≠ 0) :
    (x ^ (p - 1)) % (p : Int) = 1 := by
  have hp2 := hp.1
  have hflt : (x ^ p) % (p : Int) = x % (p : Int) := fermat_little_int hp x
  -- Cancel x from x * (x^(p - 1) - 1) ≡ 0 (mod p)!
  have hprod0 : (x * (x ^ (p - 1) - 1)) % (p : Int) = 0 := by
    have heq : x * (x ^ (p - 1) - 1) = x ^ p - x := by
      have hp1 : p = (p - 1) + 1 := by omega
      rw [Int.mul_sub, Int.mul_one]
      have hpow : x ^ p = x * x ^ (p - 1) := by
        have hgo : ∀ n, n = p - 1 + 1 → x ^ n = x * x ^ (p - 1) := fun n hn => by rw [hn, Int.pow_succ]; ac_rfl
        exact hgo p hp1
      omega
    rw [heq, Int.sub_emod, hflt, Int.sub_self, Int.zero_emod]
  have hn1 : (x % (p : Int)).toNat % p ≠ 0 := by
    have hnn := Int.emod_nonneg x (by omega : (p : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos x (by omega : 0 < (p : Int))
    have hto : (x % (p : Int)).toNat < p := by omega
    have hpos : 0 < (x % (p : Int)).toNat := by omega
    rw [Nat.mod_eq_of_lt hto]; exact Nat.ne_of_gt hpos
  have hn2 : ((x % (p : Int)).toNat * ((x ^ (p - 1) - 1) % (p : Int)).toNat) % p = 0 := by
    have hc : ((((x % (p : Int)).toNat * ((x ^ (p - 1) - 1) % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
      rw [Int.natCast_emod, Int.natCast_mul,
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
          ← Int.mul_emod]
      exact hprod0
    omega
  have hres := fp_dvd_mul_cancel hp hn1 hn2
  have hnn := Int.emod_nonneg (x ^ (p - 1) - 1) (by omega : (p : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos (x ^ (p - 1) - 1) (by omega : 0 < (p : Int))
  rw [Nat.mod_eq_of_lt (by omega)] at hres
  have hsub0 : (x ^ (p - 1) - 1) % (p : Int) = 0 := by omega
  have h1 := Int.emod_lt_of_pos (x ^ (p - 1)) (by omega : 0 < (p : Int))
  have h2 := Int.emod_nonneg (x ^ (p - 1)) (by omega : (p : Int) ≠ 0)
  rw [Int.sub_emod, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)] at hsub0
  by_cases heq1 : x ^ (p - 1) % (p : Int) = 1
  · exact heq1
  · exfalso
    by_cases h0 : x ^ (p - 1) % (p : Int) = 0
    · rw [h0] at hsub0
      rcases Int.dvd_of_emod_eq_zero hsub0 with ⟨q, hq⟩
      by_cases hq0 : q = 0; · rw [hq0, Int.mul_zero] at hq; omega
      · by_cases hqp : 1 ≤ q
        · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
        · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
    · have : 0 < x ^ (p - 1) % (p : Int) - 1 := by omega
      have : x ^ (p - 1) % (p : Int) - 1 < (p : Int) := by omega
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsub0; omega

private theorem legendreInt_euler_dichotomy {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1)
    {x : Int} (hx : x % (p : Int) ≠ 0) :
    (x ^ ((p - 1) / 2)) % (p : Int) = 1 ∨ (x ^ ((p - 1) / 2)) % (p : Int) = (p : Int) - 1 := by
  have hp2 := hp.1
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by omega
  have hsq : ((x ^ h) * (x ^ h)) % (p : Int) = 1 := by
    rw [← Int.pow_add]
    have : h + h = p - 1 := by omega
    rw [this]; exact fermat_little_int_nz hp hx
  -- (x^h - 1) * (x^h + 1) ≡ 0 (mod p)!
  have hprod : ((x ^ h - 1) * (x ^ h + 1)) % (p : Int) = 0 := by
    have heq : (x ^ h - 1) * (x ^ h + 1) = x ^ h * x ^ h - 1 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
    rw [heq, Int.sub_emod, hsq, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)]
    simp
  have hnn1 := Int.emod_nonneg (x ^ h - 1) (by omega : (p : Int) ≠ 0)
  have hlt1 := Int.emod_lt_of_pos (x ^ h - 1) (by omega : 0 < (p : Int))
  have hnn2 := Int.emod_nonneg (x ^ h + 1) (by omega : (p : Int) ≠ 0)
  have hlt2 := Int.emod_lt_of_pos (x ^ h + 1) (by omega : 0 < (p : Int))
  have hnat : (((x ^ h - 1) % (p : Int)).toNat * ((x ^ h + 1) % (p : Int)).toNat) % p = 0 := by
    have hc : (((((x ^ h - 1) % (p : Int)).toNat * ((x ^ h + 1) % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
      rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, ← Int.mul_emod]
      exact hprod
    omega
  rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hnat) with hd1 | hd2
  · left
    have h0 : ((x ^ h - 1) % (p : Int)).toNat = 0 := by
      by_cases h' : ((x ^ h - 1) % (p : Int)).toNat = 0; · exact h'
      · have := Nat.le_of_dvd (by omega) hd1; omega
    have hsub0 : (x ^ h - 1) % (p : Int) = 0 := by omega
    have hnn := Int.emod_nonneg (x ^ h) (by omega : (p : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos (x ^ h) (by omega : 0 < (p : Int))
    rw [Int.sub_emod, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)] at hsub0
    by_cases heq1 : x ^ h % (p : Int) = 1
    · exact heq1
    · exfalso
      by_cases hz : x ^ h % (p : Int) = 0
      · rw [hz] at hsub0
        rcases Int.dvd_of_emod_eq_zero hsub0 with ⟨q, hq⟩
        by_cases hq0 : q = 0; · rw [hq0, Int.mul_zero] at hq; omega
        · by_cases hqp : 1 ≤ q
          · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
          · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsub0; omega
  · right
    have h0 : ((x ^ h + 1) % (p : Int)).toNat = 0 := by
      by_cases h' : ((x ^ h + 1) % (p : Int)).toNat = 0; · exact h'
      · have hlt2' : ((x ^ h + 1) % (p : Int)).toNat < p := by omega
        have := Nat.le_of_dvd (by omega) hd2; omega
    have hadd0 : (x ^ h + 1) % (p : Int) = 0 := by omega
    have hnn := Int.emod_nonneg (x ^ h) (by omega : (p : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos (x ^ h) (by omega : 0 < (p : Int))
    rw [Int.add_emod, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)] at hadd0
    by_cases heq : x ^ h % (p : Int) = (p : Int) - 1
    · exact heq
    · exfalso
      have hpos' : (0 : Int) ≤ x ^ h % (p : Int) + 1 := by omega
      have hlt' : x ^ h % (p : Int) + 1 < (p : Int) := by omega
      rw [Int.emod_eq_of_lt hpos' hlt'] at hadd0; omega

private theorem legendreInt_eq_mod {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) (x : Int) :
    legendreInt p x % (p : Int) = (x ^ ((p - 1) / 2)) % (p : Int) := by
  have hp2 := hp.1
  dsimp only [legendreInt]
  by_cases h0 : x % (p : Int) = 0
  · rw [ite_eq_left h0, Int.zero_emod]
    have hh1 : 1 ≤ (p - 1) / 2 := by omega
    have heq : (p - 1) / 2 = ((p - 1) / 2 - 1) + 1 := by omega
    rw [heq, Int.pow_succ, Int.mul_emod, h0, Int.mul_zero, Int.zero_emod]
  · rw [ite_eq_right h0]
    rcases legendreInt_euler_dichotomy hp hp_odd h0 with h1 | hm1
    · rw [ite_eq_left h1, h1, Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [ite_eq_right (by omega : ¬ (x ^ ((p - 1) / 2)) % (p : Int) = 1), hm1]
      have : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
        have h1 : (-1 : Int) = -1 * (p : Int) + ((p : Int) - 1) := by omega
        have hnn_pm : (0 : Int) ≤ (p : Int) - 1 := by omega
        have hlt_pm : (p : Int) - 1 < (p : Int) := by omega
        rw [h1, Int.add_emod, Int.neg_mul, Int.one_mul, Int.neg_emod_self, Int.zero_add,
            Int.emod_eq_of_lt hnn_pm hlt_pm, Int.emod_eq_of_lt hnn_pm hlt_pm]
      exact this

private theorem legendreInt_mul {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) (a b : Int) :
    legendreInt p (a * b) = legendreInt p a * legendreInt p b := by
  have hp2 := hp.1
  have hmod : legendreInt p (a * b) % (p : Int) = (legendreInt p a * legendreInt p b) % (p : Int) := by
    rw [legendreInt_eq_mod hp hp_odd (a * b), Int.mul_emod,
        legendreInt_eq_mod hp hp_odd a, legendreInt_eq_mod hp hp_odd b, ← Int.mul_emod, Int.mul_pow]
  have hr1 := legendreInt_abs_le_one p (a * b)
  have hr2 := legendreInt_abs_le_one p a
  have hr3 := legendreInt_abs_le_one p b
  have hp3 : 3 ≤ p := by omega
  -- Both sides lie in {-1, 0, 1} and are congruent mod p ≥ 3 => equal!
  have hprod_range : -1 ≤ legendreInt p a * legendreInt p b ∧ legendreInt p a * legendreInt p b ≤ 1 := by
    have : legendreInt p a = -1 ∨ legendreInt p a = 0 ∨ legendreInt p a = 1 := by omega
    have : legendreInt p b = -1 ∨ legendreInt p b = 0 ∨ legendreInt p b = 1 := by omega
    rcases ‹legendreInt p a = -1 ∨ _› with h1 | h1 | h1 <;>
    rcases ‹legendreInt p b = -1 ∨ _› with h2 | h2 | h2 <;>
    (rw [h1, h2]; decide)
  have hdiff0 : (legendreInt p (a * b) - legendreInt p a * legendreInt p b) % (p : Int) = 0 := by
    rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
  rcases Int.dvd_of_emod_eq_zero hdiff0 with ⟨q, hq⟩
  by_cases hq0 : q = 0
  · rw [hq0, Int.mul_zero] at hq; omega
  · by_cases hqp : 1 ≤ q
    · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
    · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega

private theorem legendreInt_sq_of_nz {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1)
    {a : Int} (ha : a % (p : Int) ≠ 0) :
    legendreInt p (a * a) = 1 := by
  rw [legendreInt_mul hp hp_odd]
  have hne : legendreInt p a ≠ 0 := by
    dsimp only [legendreInt]; rw [ite_eq_right ha]; split <;> omega
  have hr := legendreInt_abs_le_one p a
  have : legendreInt p a = 1 ∨ legendreInt p a = -1 := by omega
  rcases this with h | h <;> (rw [h]; decide)

/-- Helper: extract a list/array of distinct points in `[0, p)` satisfying a `Bool` predicate `P`
with length equal to `sumInt p (fun x => if P x then 1 else 0)`. -/
theorem extract_bool_points (p : Nat) (P : Nat → Bool) :
    ∃ (N : Nat) (pts : Nat → Nat),
      (N : Int) = sumInt p (fun x => if P x then 1 else 0) ∧
      (∀ r, r < N → pts r < p) ∧
      (∀ r1 r2, r1 < N → r2 < N → pts r1 = pts r2 → r1 = r2) ∧
      (∀ r, r < N → P (pts r) = true) := by
  induction p with
  | zero =>
    exact ⟨0, fun _ => 0, rfl, fun _ h => by omega, fun _ _ h => by omega, fun _ h => by omega⟩
  | succ k ih =>
    rcases ih with ⟨N, pts, hcnt, hlt, hinj, hP⟩
    simp only [sumInt]
    cases hPk : P k
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      exact ⟨N, pts, hcnt, fun r hr => by have := hlt r hr; omega, hinj, hP⟩
    · simp only [↓reduceIte]
      refine ⟨N + 1, fun r => if r = N then k else pts r, by omega, ?_, ?_, ?_⟩
      · intro r hr; dsimp only
        by_cases h : r = N
        · rw [ite_eq_left h]; omega
        · rw [ite_eq_right h]; have := hlt r (by omega); omega
      · intro r1 r2 h1 h2 heq; dsimp only at heq
        by_cases e1 : r1 = N
        · by_cases e2 : r2 = N
          · omega
          · rw [ite_eq_left e1, ite_eq_right e2] at heq; have := hlt r2 (by omega); omega
        · by_cases e2 : r2 = N
          · rw [ite_eq_right e1, ite_eq_left e2] at heq; have := hlt r1 (by omega); omega
          · rw [ite_eq_right e1, ite_eq_right e2] at heq; exact hinj r1 r2 (by omega) (by omega) heq
      · intro r hr; dsimp only
        by_cases h : r = N
        · rw [ite_eq_left h]; exact hPk
        · rw [ite_eq_right h]; exact hP r (by omega)

/-- **Exact Zero-Sum of the Legendre Symbol**: `∑_{z < p} χ₂(z) = 0` for every odd prime `p`.
Proved in 20 lines via `poly_hasse_root_multiplicity_bound` (`m = 1`) on `X^((p - 1) / 2) ± 1`! -/
theorem legendreInt_sum_zero {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    sumInt p (fun z => legendreInt p (z : Int)) = 0 := by
  have hp2 := hp.1
  let h := (p - 1) / 2
  have hh1 : 1 ≤ h := by omega
  let Ppos : Nat → Bool := fun z => decide (1 ≤ z ∧ legendreInt p (z : Int) = 1)
  let Pneg : Nat → Bool := fun z => decide (1 ≤ z ∧ legendreInt p (z : Int) = -1)
  rcases extract_bool_points p Ppos with ⟨Np, ptsP, hNp_cnt, hNp_lt, hNp_inj, hNp_P⟩
  rcases extract_bool_points p Pneg with ⟨Nm, ptsM, hNm_cnt, hNm_lt, hNm_inj, hNm_P⟩
  -- Both X^h - 1 and X^h + 1 have degree h, so Np ≤ h and Nm ≤ h via poly_hasse_root_multiplicity_bound!
  have hNp_le : Np ≤ h := by
    let f : Nat → Int := fun i => if i = h then 1 else if i = 0 then -1 else 0
    have hnz : PolyNonZeroMod p h f := ⟨h, Nat.le_refl h, by
      dsimp only [f]; rw [ite_eq_left rfl, Int.emod_eq_of_lt (by omega) (by omega)]; omega⟩
    have hvan : ∀ r, r < Np → HasseVanishesTo p h 1 f (ptsP r : Int) := by
      intro r hr k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hpr := of_decide_eq_true (hNp_P r hr)
      have hpr_lt := hNp_lt r hr
      have h1 : ((ptsP r : Int) ^ h) % (p : Int) = 1 := by
        have hle := legendreInt_eq_mod hp hp_odd (ptsP r : Int)
        rw [hpr.2, Int.emod_eq_of_lt (by omega) (by omega)] at hle
        exact hle.symm
      have heval : hasseEvalInt h 0 f (ptsP r : Int) = (ptsP r : Int) ^ h - 1 := by
        dsimp only [hasseEvalInt]
        rw [sumInt_split_at (by omega : h < h + 1), ite_eq_left (by omega : 0 ≤ h)]
        have h0c : natChoose h 0 = 1 := by cases h <;> rfl
        have hfh : f h = 1 := by dsimp only [f]; rw [ite_eq_left rfl]
        rw [h0c, hfh, Nat.sub_zero]
        have hrest : sumInt (h + 1) (fun i => if i = h then 0 else if 0 ≤ i then ((natChoose i 0 : Nat) : Int) * f i * (ptsP r : Int) ^ (i - 0) else 0) = -1 := by
          rw [sumInt_split_at (by omega : 0 < h + 1), ite_eq_right (by omega : ¬ 0 = h), ite_eq_left (Nat.le_refl 0)]
          have hf0 : f 0 = -1 := by dsimp only [f]; rw [ite_eq_right (by omega), ite_eq_left rfl]
          rw [hf0]
          have hz : sumInt (h + 1) (fun i => if i = 0 then 0 else if i = h then 0 else if 0 ≤ i then ((natChoose i 0 : Nat) : Int) * f i * (ptsP r : Int) ^ (i - 0) else 0) = 0 := by
            rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i _ => by
              by_cases h0' : i = 0; · rw [ite_eq_left h0']
              · rw [ite_eq_right h0']
                by_cases hh' : i = h; · rw [ite_eq_left hh']
                · rw [ite_eq_right hh', ite_eq_left (Nat.zero_le i)]
                  dsimp only [f]; rw [ite_eq_right hh', ite_eq_right h0', Int.mul_zero, Int.zero_mul]), sumInt_const]; simp
          rw [hz]; simp [natChoose]
        rw [hrest]; simp; omega
      rw [heval, Int.sub_emod, h1, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < (p : Int))]; simp
    have hbd := poly_hasse_root_multiplicity_bound hp Np h 1 f ptsP hnz hNp_lt hNp_inj hvan
    omega
  have hNm_le : Nm ≤ h := by
    let f : Nat → Int := fun i => if i = h then 1 else if i = 0 then 1 else 0
    have hnz : PolyNonZeroMod p h f := ⟨h, Nat.le_refl h, by
      dsimp only [f]; rw [ite_eq_left rfl, Int.emod_eq_of_lt (by omega) (by omega)]; omega⟩
    have hvan : ∀ r, r < Nm → HasseVanishesTo p h 1 f (ptsM r : Int) := by
      intro r hr k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hmr := of_decide_eq_true (hNm_P r hr)
      have hmr_lt := hNm_lt r hr
      have hm1 : ((ptsM r : Int) ^ h) % (p : Int) = (p : Int) - 1 := by
        have hle := legendreInt_eq_mod hp hp_odd (ptsM r : Int)
        rw [hmr.2] at hle
        have hneg1 : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
          have h1 : (-1 : Int) = -1 * (p : Int) + ((p : Int) - 1) := by omega
          have hnn_pm : (0 : Int) ≤ (p : Int) - 1 := by omega
          have hlt_pm : (p : Int) - 1 < (p : Int) := by omega
          rw [h1, Int.add_emod, Int.neg_mul, Int.one_mul, Int.neg_emod_self, Int.zero_add,
              Int.emod_eq_of_lt hnn_pm hlt_pm, Int.emod_eq_of_lt hnn_pm hlt_pm]
        rw [hneg1] at hle; exact hle.symm
      have heval : hasseEvalInt h 0 f (ptsM r : Int) = (ptsM r : Int) ^ h + 1 := by
        dsimp only [hasseEvalInt]
        rw [sumInt_split_at (by omega : h < h + 1), ite_eq_left (by omega : 0 ≤ h)]
        have h0c : natChoose h 0 = 1 := by cases h <;> rfl
        have hfh : f h = 1 := by dsimp only [f]; rw [ite_eq_left rfl]
        rw [h0c, hfh, Nat.sub_zero]
        have hrest : sumInt (h + 1) (fun i => if i = h then 0 else if 0 ≤ i then ((natChoose i 0 : Nat) : Int) * f i * (ptsM r : Int) ^ (i - 0) else 0) = 1 := by
          rw [sumInt_split_at (by omega : 0 < h + 1), ite_eq_right (by omega : ¬ 0 = h), ite_eq_left (Nat.le_refl 0)]
          have hf0 : f 0 = 1 := by dsimp only [f]; rw [ite_eq_right (by omega), ite_eq_left rfl]
          rw [hf0]
          have hz : sumInt (h + 1) (fun i => if i = 0 then 0 else if i = h then 0 else if 0 ≤ i then ((natChoose i 0 : Nat) : Int) * f i * (ptsM r : Int) ^ (i - 0) else 0) = 0 := by
            rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i _ => by
              by_cases h0' : i = 0; · rw [ite_eq_left h0']
              · rw [ite_eq_right h0']
                by_cases hh' : i = h; · rw [ite_eq_left hh']
                · rw [ite_eq_right hh', ite_eq_left (Nat.zero_le i)]
                  dsimp only [f]; rw [ite_eq_right hh', ite_eq_right h0', Int.mul_zero, Int.zero_mul]), sumInt_const]; simp
          rw [hz]; simp [natChoose]
        rw [hrest]; simp; omega
      rw [heval, Int.add_emod, hm1, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < (p : Int))]
      have hp_eq : (p : Int) - 1 + 1 = (p : Int) := by omega
      rw [hp_eq, Int.emod_self]
    have hbd := poly_hasse_root_multiplicity_bound hp Nm h 1 f ptsM hnz hNm_lt hNm_inj hvan
    omega
  -- Np + Nm = p - 1 and sum = Np - Nm!
  have hsum_eq : sumInt p (fun z => legendreInt p (z : Int)) = (Np : Int) - (Nm : Int) := by
    rw [hNp_cnt, hNm_cnt, ← sumInt_sub]
    apply sumInt_congr; intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [legendreInt, Ppos, Pneg]
    · have hne : (z : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      have hne0 : legendreInt p (z : Int) ≠ 0 := by dsimp only [legendreInt]; rw [ite_eq_right hne]; split <;> omega
      have hr := legendreInt_abs_le_one p (z : Int)
      have h2 : legendreInt p (z : Int) = 1 ∨ legendreInt p (z : Int) = -1 := by omega
      rcases h2 with hl | hl
      · simp [Ppos, Pneg, hl, show 1 ≤ z by omega]
      · simp [Ppos, Pneg, hl, show 1 ≤ z by omega]
  have htot : (Np : Int) + (Nm : Int) = (p : Int) - 1 := by
    rw [hNp_cnt, hNm_cnt, ← sumInt_add]
    have hcongr : sumInt p (fun z => (if Ppos z then (1 : Int) else 0) + (if Pneg z then 1 else 0)) =
        sumInt p (fun z => if z = 0 then (0 : Int) else 1) := by
      apply sumInt_congr; intro z hz
      by_cases hz0 : z = 0
      · subst hz0; simp [Ppos, Pneg]
      · rw [ite_eq_right hz0]
        have hne : (z : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        have hne0 : legendreInt p (z : Int) ≠ 0 := by dsimp only [legendreInt]; rw [ite_eq_right hne]; split <;> omega
        have hr := legendreInt_abs_le_one p (z : Int)
        have h2 : legendreInt p (z : Int) = 1 ∨ legendreInt p (z : Int) = -1 := by omega
        rcases h2 with hl | hl
        · simp [Ppos, Pneg, hl, show 1 ≤ z by omega]
        · simp [Ppos, Pneg, hl, show 1 ≤ z by omega]
    rw [hcongr]
    have hgo : ∀ n, 1 ≤ n → sumInt n (fun z => if z = 0 then (0 : Int) else 1) = (n : Int) - 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ t iht =>
        by_cases ht0 : t = 0
        · subst ht0; simp [sumInt]
        · rw [sumInt, iht (by omega), ite_eq_right ht0]; omega
    exact hgo p (by omega)
  omega

/-! #### Part 2: Möbius Reciprocal Reduction (`2 → 1` and `4 → 3`) & Weil Quartic Bound -/

/-- Quadratic character-sum bound: for `u ≠ v` in `[0, p)`,
`|∑_{y < p} χ₂((y + u)(y + v))| ≤ 1` (via `y = -u + t⁻¹`). -/
private theorem weil_quadratic_legendre_sum_bound {p u v : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hu : u < p) (hv : v < p) (huv : u ≠ v) :
    -1 ≤ sumInt p (fun y => legendreInt p (((y : Int) + u) * ((y : Int) + v))) ∧
    sumInt p (fun y => legendreInt p (((y : Int) + u) * ((y : Int) + v))) ≤ 1 := by
  have hp2 := hp.1
  -- Bijection on [1, p): t ↦ ((-u + inv(t)) % p) maps [1, p) bijectively onto [0, p) \ {(-u) % p}!
  -- Equivalently, shift y' = (y + u) % p: ∑_{y < p} χ₂((y+u)(y+v)) = ∑_{w < p} χ₂(w * (w + c)) where c = (v + p - u) % p ≠ 0!
  let c : Nat := (v + (p - u)) % p
  have hc_pos : 1 ≤ c := by
    dsimp only [c]
    by_cases h0 : (v + (p - u)) % p = 0
    · exfalso
      rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
      by_cases hq0 : q = 0; · rw [hq0, Nat.mul_zero] at hq; omega
      · by_cases hq1 : q = 1; · rw [hq1, Nat.mul_one] at hq; omega
        · have : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega); omega
    · omega
  have hc_lt : c < p := Nat.mod_lt _ (by omega)
  have hshift : sumInt p (fun y => legendreInt p (((y : Int) + u) * ((y : Int) + v))) =
      sumInt p (fun w => legendreInt p ((w : Int) * ((w : Int) + c))) := by
    rcases add_mod_p_bijection p u (by omega) with ⟨a1, a2, a3⟩
    rw [← sumInt_bijection (fun w => legendreInt p ((w : Int) * ((w : Int) + c))) a1 a2 a3]
    apply sumInt_congr; intro y _
    rw [← legendreInt_mod p (((y : Int) + u) * ((y : Int) + v)),
        ← legendreInt_mod p ((((y + u) % p : Nat) : Int) * ((((y + u) % p : Nat) : Int) + c))]
    congr 1
    have h1 : (((y + u) % p : Nat) : Int) % (p : Int) = ((y : Int) + u) % (p : Int) := by
      rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl
    have h2 : ((((y + u) % p : Nat) : Int) + (c : Int)) % (p : Int) = ((y : Int) + v) % (p : Int) := by
      rw [Int.add_emod, h1]
      have hc_int : (c : Int) % (p : Int) = ((v : Int) - u) % (p : Int) := by
        dsimp only [c]
        rw [Int.natCast_emod, Int.emod_emod]
        have hsub : ((v + (p - u) : Nat) : Int) = ((v : Int) - u) + 1 * (p : Int) := by omega
        rw [hsub, Int.add_mul_emod_self_right]
      rw [hc_int, ← Int.add_emod]; congr 1; omega
    rw [Int.mul_emod (((y + u) % p : Nat) : Int), h1, h2, ← Int.mul_emod]
  rw [hshift]
  -- Split off w = 0 (gives 0); on w ∈ [1, p), map w ↦ inv(w) * (1 + c * inv(w))!
  -- Actually even simpler: for w ∈ [1, p), let t = inv(w) ∈ [1, p):
  -- χ₂(w * (w + c)) = χ₂(w^2 * (1 + c * t)) = χ₂(1 + c * t)!
  -- As t runs bijectively over [1, p), (1 + c * t) % p runs bijectively over [0, p) \ {1}!
  -- Build inverse map invMap : Nat → Nat on [0, p) with invMap 0 = 0 and (w * invMap w) % p = 1 for 1 ≤ w < p!
  have hinv_ex : ∀ w, 1 ≤ w → w < p → ∃ t, t < p ∧ (w * t) % p = 1 :=
    fun w hw1 hwp => (mul_mod_p_bijection hp hw1 hwp).2.2 1 (by omega)
  let invMap : Nat → Nat := fun w => if h : 1 ≤ w ∧ w < p then (hinv_ex w h.1 h.2).choose else 0
  have hinv_spec : ∀ w, 1 ≤ w → w < p → invMap w < p ∧ (w * invMap w) % p = 1 := by
    intro w h1 h2; dsimp only [invMap]; rw [dite_eq_left ⟨h1, h2⟩]; exact (hinv_ex w h1 h2).choose_spec
  have hinv_pos : ∀ w, 1 ≤ w → w < p → 1 ≤ invMap w := by
    intro w h1 h2
    have hs := (hinv_spec w h1 h2).2
    by_cases h0 : invMap w = 0; · rw [h0, Nat.mul_zero, Nat.zero_mod] at hs; omega
    · omega
  have hinv_bij : (∀ w, w < p → invMap w < p) ∧
      (∀ w1 w2, w1 < p → w2 < p → invMap w1 = invMap w2 → w1 = w2) ∧
      (∀ t, t < p → ∃ w, w < p ∧ invMap w = t) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      by_cases h0 : w = 0; · subst h0; dsimp only [invMap]; simp; omega
      · exact (hinv_spec w (by omega) hw).1
    · intro w1 w2 h1 h2 heq
      by_cases z1 : w1 = 0
      · subst z1
        by_cases z2 : w2 = 0; · exact z2.symm
        · have hpos := hinv_pos w2 (by omega) h2
          have hz0 : invMap 0 = 0 := by dsimp only [invMap]; simp
          rw [hz0] at heq; omega
      · by_cases z2 : w2 = 0
        · subst z2
          have hpos := hinv_pos w1 (by omega) h1
          have hz0 : invMap 0 = 0 := by dsimp only [invMap]; simp
          rw [hz0] at heq; omega
        · have s1 := (hinv_spec w1 (by omega) h1).2
          have s2 := (hinv_spec w2 (by omega) h2).2
          rw [heq] at s1
          have hpos := hinv_pos w2 (by omega) h2
          have hlt := (hinv_spec w2 (by omega) h2).1
          exact (mul_mod_p_bijection hp hpos hlt).2.1 w1 w2 h1 h2 (by rw [Nat.mul_comm _ w1, Nat.mul_comm _ w2, s1, s2])
    · intro t ht
      by_cases zt : t = 0
      · subst zt; refine ⟨0, by omega, ?_⟩; dsimp only [invMap]; simp
      · refine ⟨invMap t, (hinv_spec t (by omega) ht).1, ?_⟩
        have hs1 := hinv_spec t (by omega) ht
        have hpos := hinv_pos t (by omega) ht
        have hs2 := hinv_spec (invMap t) hpos hs1.1
        exact (mul_mod_p_bijection hp hpos hs1.1).2.1 (invMap (invMap t)) t hs2.1 ht (by rw [hs2.2, Nat.mul_comm, hs1.2])
  -- Rewrite sum via w ↦ if w = 0 then 0 else legendreInt p (1 + c * invMap w):
  have hrew_w : sumInt p (fun w => legendreInt p ((w : Int) * ((w : Int) + c))) =
      sumInt p (fun w => if w = 0 then 0 else legendreInt p (1 + (c : Int) * (invMap w : Int))) := by
    apply sumInt_congr; intro w hw
    by_cases hw0 : w = 0
    · subst hw0; rw [ite_eq_left rfl]; simp [legendreInt]
    · rw [ite_eq_right hw0]
      have hs := hinv_spec w (by omega) hw
      have hsq : legendreInt p ((w : Int) * (w : Int)) = 1 :=
        legendreInt_sq_of_nz hp hp_odd (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
      have hmul_eq : ((w : Int) * ((w : Int) + c)) % (p : Int) =
          (((w : Int) * (w : Int)) * (1 + (c : Int) * (invMap w : Int))) % (p : Int) := by
        have hinv_int : ((w : Int) * (invMap w : Int)) % (p : Int) = 1 := by
          have : ((w * invMap w % p : Nat) : Int) = 1 := by rw [hs.2]; rfl
          rw [Int.natCast_emod, Int.natCast_mul] at this; exact this
        have hexp : ((w : Int) * (w : Int)) * (1 + (c : Int) * (invMap w : Int)) =
            (w : Int) * (w : Int) + (w : Int) * (c : Int) * ((w : Int) * (invMap w : Int)) := by
          rw [Int.mul_add, Int.mul_one]; congr 1; ac_rfl
        rw [hexp, Int.add_emod, Int.mul_emod ((w : Int) * c), hinv_int, Int.mul_one, Int.emod_emod, ← Int.add_emod]
        congr 1; rw [Int.mul_add]
      rw [← legendreInt_mod p ((w : Int) * ((w : Int) + c)), hmul_eq, legendreInt_mod,
          legendreInt_mul hp hp_odd, hsq, Int.one_mul]
  rw [hrew_w]
  -- Apply invMap bijection: sumInt p (fun w => if w = 0 then 0 else f (invMap w)) = sumInt p (fun t => if t = 0 then 0 else f t)!
  have hbij_step : sumInt p (fun w => if w = 0 then 0 else legendreInt p (1 + (c : Int) * (invMap w : Int))) =
      sumInt p (fun t => if t = 0 then 0 else legendreInt p (1 + (c : Int) * (t : Int))) := by
    rw [← sumInt_bijection (fun t => if t = 0 then 0 else legendreInt p (1 + (c : Int) * (t : Int)))
          hinv_bij.1 hinv_bij.2.1 hinv_bij.2.2]
    apply sumInt_congr; intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [invMap]
    · have hpos := hinv_pos w (by omega) hw
      rw [ite_eq_right hw0, ite_eq_right (by omega : ¬ invMap w = 0)]
  rw [hbij_step]
  -- Sum over ALL t ∈ [0, p) is ∑_{z < p} legendreInt p z = 0 (via bijection t ↦ (1 + c * t) % p)!
  have hfull : sumInt p (fun t => legendreInt p (1 + (c : Int) * (t : Int))) = 0 := by
    rcases mul_mod_p_bijection hp hc_pos hc_lt with ⟨m1, m2, m3⟩
    rcases add_mod_p_bijection p 1 (by omega) with ⟨a1, a2, a3⟩
    have hcomp1 : ∀ t, t < p → (c * t + 1) % p < p := fun t _ => Nat.mod_lt _ (by omega)
    have hcomp2 : ∀ t1 t2, t1 < p → t2 < p → (c * t1 + 1) % p = (c * t2 + 1) % p → t1 = t2 := by
      intro t1 t2 h1 h2 heq
      have h1' : ((c * t1) % p + 1) % p = ((c * t2) % p + 1) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((c * t2) % p), Nat.mod_mod, ← Nat.add_mod]; exact heq
      exact m2 t1 t2 h1 h2 (a2 _ _ (m1 t1 h1) (m1 t2 h2) h1')
    have hcomp3 : ∀ z, z < p → ∃ t, t < p ∧ (c * t + 1) % p = z := by
      intro z hz
      rcases a3 z hz with ⟨w, hw, haw⟩
      rcases m3 w hw with ⟨t, ht, hmt⟩
      refine ⟨t, ht, ?_⟩
      rw [Nat.add_mod, hmt, ← Nat.mod_eq_of_lt hw, ← Nat.add_mod, haw]
    have hcongr : sumInt p (fun t => legendreInt p (1 + (c : Int) * (t : Int))) =
        sumInt p (fun t => legendreInt p ((((c * t + 1) % p : Nat) : Int))) := by
      apply sumInt_congr; intro t _
      rw [← legendreInt_mod p (1 + (c : Int) * t), ← legendreInt_mod p (((c * t + 1) % p : Nat) : Int)]
      congr 1; rw [Int.natCast_emod (c * t + 1) p, Int.emod_emod]; push_cast; congr 1; omega
    rw [hcongr, sumInt_bijection (fun z => legendreInt p (z : Int)) hcomp1 hcomp2 hcomp3]
    exact legendreInt_sum_zero hp hp_odd
  have hsp := sumInt_split_at (by omega : 0 < p) (fun t => legendreInt p (1 + (c : Int) * (t : Int)))
  rw [hfull] at hsp
  have h0_val : legendreInt p (1 + (c : Int) * ((0 : Nat) : Int)) = 1 := by
    simp only [Int.ofNat_zero, Int.mul_zero, Int.add_zero]
    dsimp only [legendreInt]
    rw [ite_eq_right (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)]
    rw [Int.one_pow, Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left rfl]
  rw [h0_val] at hsp
  omega

/-- **Unconditional Weil Quartic Character-Sum Bound (via Möbius `4 → 3` + Stepanov–Weil)**:
For **EVERY** odd prime `p ≥ 576` and **EVERY** pairwise distinct `b₁, b₂, b₃, b₄ ∈ [0, p)`:
  **`|∑_{y < p} χ₂((y + b₁)(y + b₂)(y + b₃)(y + b₄))| ≤ 32 * (Nat.sqrt p + 1) + 4`**! -/
theorem weil_quartic_legendre_sum_bound {p b1 b2 b3 b4 : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hp576 : 576 ≤ p)
    (hb1 : b1 < p) (hb2 : b2 < p) (hb3 : b3 < p) (hb4 : b4 < p)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h14 : b1 ≠ b4) :
    -(32 * (Nat.sqrt p + 1 : Int) + 4) ≤
      sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4))) ∧
    sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4))) ≤
      32 * (Nat.sqrt p + 1 : Int) + 4 := by
  have hp2 := hp.1
  let c2 : Nat := (b2 + (p - b1)) % p
  let c3 : Nat := (b3 + (p - b1)) % p
  let c4 : Nat := (b4 + (p - b1)) % p
  have hc_pos : ∀ (b : Nat), b < p → b1 ≠ b → 1 ≤ (b + (p - b1)) % p := by
    intro b hb hne
    by_cases h0 : (b + (p - b1)) % p = 0
    · exfalso; rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
      by_cases hq0 : q = 0; · rw [hq0, Nat.mul_zero] at hq; omega
      · by_cases hq1 : q = 1; · rw [hq1, Nat.mul_one] at hq; omega
        · have : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega); omega
    · omega
  have hc2_pos : 1 ≤ c2 := hc_pos b2 hb2 h12
  have hc3_pos : 1 ≤ c3 := hc_pos b3 hb3 h13
  have hc4_pos : 1 ≤ c4 := hc_pos b4 hb4 h14
  have hc2_lt : c2 < p := Nat.mod_lt _ (by omega)
  have hc3_lt : c3 < p := Nat.mod_lt _ (by omega)
  have hc4_lt : c4 < p := Nat.mod_lt _ (by omega)
  -- Define exact cubic polynomial h(t) = (1 + c2*t)(1 + c3*t)(1 + c4*t) = 1 + e1*t + e2*t^2 + e3*t^3!
  let e1 : Int := (c2 : Int) + c3 + c4
  let e2 : Int := (c2 : Int) * c3 + (c2 : Int) * c4 + (c3 : Int) * c4
  let e3 : Int := (c2 : Int) * c3 * c4
  let hpoly : Nat → Int := fun i =>
    if i = 0 then 1 else if i = 1 then e1 else if i = 2 then e2 else if i = 3 then e3 else 0
  have hh_deg : ∀ i, 3 < i → hpoly i = 0 := by
    intro i hi; dsimp only [hpoly]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hh_lead : hpoly 3 % (p : Int) ≠ 0 := by
    dsimp only [hpoly, e3]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    intro h0
    have hnat : (c2 * c3 * c4) % p = 0 := by
      have : ((c2 * c3 * c4 % p : Nat) : Int) = 0 := by rw [Int.natCast_emod]; push_cast; exact h0
      omega
    rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hnat) with h23 | h4'
    · rcases prime_dvd_mul hp h23 with h2' | h3'
      · have := Nat.le_of_dvd (by omega) h2'; omega
      · have := Nat.le_of_dvd (by omega) h3'; omega
    · have := Nat.le_of_dvd (by omega) h4'; omega
  have hh_eval : ∀ t : Int, polyEvalInt 3 hpoly t = (1 + (c2 : Int) * t) * (1 + (c3 : Int) * t) * (1 + (c4 : Int) * t) := by
    intro t
    dsimp only [polyEvalInt, hpoly, e1, e2, e3]
    simp only [sumInt, Nat.reduceEqDiff, ↓reduceIte, Int.zero_add, Int.pow_zero, Int.pow_one, Int.mul_one]
    have hpow2 : t ^ 2 = t * t := by rw [Int.pow_succ, Int.pow_one]
    have hpow3 : t ^ 3 = t * t * t := by rw [Int.pow_succ, hpow2]
    rw [hpow2, hpow3]
    have hR1 : (1 + (c2 : Int) * t) * (1 + (c3 : Int) * t) = 1 + (c2 : Int) * t + (c3 : Int) * t + (c2 : Int) * c3 * (t * t) := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
      have : (c2 : Int) * t * ((c3 : Int) * t) = (c2 : Int) * c3 * (t * t) := by ac_rfl
      omega
    rw [hR1, Int.mul_add, Int.mul_one]
    have hR2 : (1 + (c2 : Int) * t + (c3 : Int) * t + (c2 : Int) * c3 * (t * t)) * ((c4 : Int) * t) =
        (c4 : Int) * t + (c2 : Int) * c4 * (t * t) + (c3 : Int) * c4 * (t * t) + (c2 : Int) * c3 * c4 * (t * t * t) := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
      have hB : (c2 : Int) * t * ((c4 : Int) * t) = (c2 : Int) * c4 * (t * t) := by ac_rfl
      have hC : (c3 : Int) * t * ((c4 : Int) * t) = (c3 : Int) * c4 * (t * t) := by ac_rfl
      have hD : (c2 : Int) * c3 * (t * t) * ((c4 : Int) * t) = (c2 : Int) * c3 * c4 * (t * t * t) := by ac_rfl
      rw [hB, hC, hD]
    rw [hR2]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]; omega
  -- Step 1: Möbius bijection reduces ∑_{y < p} χ₂(∏ (y + bᵢ)) to ∑_{t = 1}^{p-1} χ₂(hpoly(t))!
  have hmobius : sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4))) =
      sumInt p (fun t => if t = 0 then 0 else legendreInt p (polyEvalInt 3 hpoly (t : Int))) := by
    -- Shift w = (y + b1) % p first!
    have hshift : sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4))) =
        sumInt p (fun w => legendreInt p ((w : Int) * ((w : Int) + c2) * ((w : Int) + c3) * ((w : Int) + c4))) := by
      rcases add_mod_p_bijection p b1 (by omega) with ⟨a1, a2, a3⟩
      rw [← sumInt_bijection (fun w => legendreInt p ((w : Int) * ((w : Int) + c2) * ((w : Int) + c3) * ((w : Int) + c4))) a1 a2 a3]
      apply sumInt_congr; intro y _
      rw [← legendreInt_mod p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4)),
          ← legendreInt_mod p ((((y + b1) % p : Nat) : Int) * ((((y + b1) % p : Nat) : Int) + c2) *
            ((((y + b1) % p : Nat) : Int) + c3) * ((((y + b1) % p : Nat) : Int) + c4))]
      congr 1
      have h1 : (((y + b1) % p : Nat) : Int) % (p : Int) = ((y : Int) + b1) % (p : Int) := by
        rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl
      have hc_mod : ∀ (b : Nat), b < p →
          ((((y + b1) % p : Nat) : Int) + (((b + (p - b1)) % p : Nat) : Int)) % (p : Int) = ((y : Int) + b) % (p : Int) := by
        intro b _
        rw [Int.add_emod, h1, Int.natCast_emod, Int.emod_emod]
        have hsub : ((b + (p - b1) : Nat) : Int) = ((b : Int) - b1) + 1 * (p : Int) := by omega
        rw [hsub, Int.add_mul_emod_self_right, ← Int.add_emod]; congr 1; omega
      have h2 := hc_mod b2 hb2
      have h3 := hc_mod b3 hb3
      have h4 := hc_mod b4 hb4
      rw [Int.mul_emod _ ((((y + b1) % p : Nat) : Int) + c4), h4,
          Int.mul_emod _ ((((y + b1) % p : Nat) : Int) + c3), h3,
          Int.mul_emod ((((y + b1) % p : Nat) : Int)) ((((y + b1) % p : Nat) : Int) + c2), h1, h2,
          ← Int.mul_emod ((y : Int) + b1), ← Int.mul_emod _ ((y : Int) + b3), ← Int.mul_emod _ ((y : Int) + b4)]
    rw [hshift]
    -- Invert w ∈ [1, p) via invMap!
    have hinv_ex : ∀ w, 1 ≤ w → w < p → ∃ t, t < p ∧ (w * t) % p = 1 :=
      fun w hw1 hwp => (mul_mod_p_bijection hp hw1 hwp).2.2 1 (by omega)
    let invMap : Nat → Nat := fun w => if h : 1 ≤ w ∧ w < p then (hinv_ex w h.1 h.2).choose else 0
    have hinv_spec : ∀ w, 1 ≤ w → w < p → invMap w < p ∧ (w * invMap w) % p = 1 := by
      intro w h1 h2; dsimp only [invMap]; rw [dite_eq_left ⟨h1, h2⟩]; exact (hinv_ex w h1 h2).choose_spec
    have hinv_pos : ∀ w, 1 ≤ w → w < p → 1 ≤ invMap w := by
      intro w h1 h2; have hs := (hinv_spec w h1 h2).2
      by_cases h0 : invMap w = 0; · rw [h0, Nat.mul_zero, Nat.zero_mod] at hs; omega
      · omega
    have hinv_bij : (∀ w, w < p → invMap w < p) ∧
        (∀ w1 w2, w1 < p → w2 < p → invMap w1 = invMap w2 → w1 = w2) ∧
        (∀ t, t < p → ∃ w, w < p ∧ invMap w = t) := by
      refine ⟨?_, ?_, ?_⟩
      · intro w hw; by_cases h0 : w = 0; · subst h0; dsimp only [invMap]; simp; omega
        · exact (hinv_spec w (by omega) hw).1
      · intro w1 w2 h1 h2 heq
        by_cases z1 : w1 = 0
        · subst z1; by_cases z2 : w2 = 0; · exact z2.symm
          · have hpos := hinv_pos w2 (by omega) h2
            have hz0 : invMap 0 = 0 := by dsimp only [invMap]; simp
            rw [hz0] at heq; omega
        · by_cases z2 : w2 = 0
          · subst z2
            have hpos := hinv_pos w1 (by omega) h1
            have hz0 : invMap 0 = 0 := by dsimp only [invMap]; simp
            rw [hz0] at heq; omega
          · have s1 := (hinv_spec w1 (by omega) h1).2; have s2 := (hinv_spec w2 (by omega) h2).2
            rw [heq] at s1
            exact (mul_mod_p_bijection hp (hinv_pos w2 (by omega) h2) (hinv_spec w2 (by omega) h2).1).2.1 w1 w2 h1 h2
              (by rw [Nat.mul_comm _ w1, Nat.mul_comm _ w2, s1, s2])
      · intro t ht; by_cases zt : t = 0; · subst zt; refine ⟨0, by omega, ?_⟩; dsimp only [invMap]; simp
        · refine ⟨invMap t, (hinv_spec t (by omega) ht).1, ?_⟩
          have hs1 := hinv_spec t (by omega) ht; have hpos := hinv_pos t (by omega) ht
          have hs2 := hinv_spec (invMap t) hpos hs1.1
          exact (mul_mod_p_bijection hp hpos hs1.1).2.1 (invMap (invMap t)) t hs2.1 ht (by rw [hs2.2, Nat.mul_comm, hs1.2])
    have hrew_w : sumInt p (fun w => legendreInt p ((w : Int) * ((w : Int) + c2) * ((w : Int) + c3) * ((w : Int) + c4))) =
        sumInt p (fun w => if w = 0 then 0 else legendreInt p (polyEvalInt 3 hpoly (invMap w : Int))) := by
      apply sumInt_congr; intro w hw
      by_cases hw0 : w = 0
      · subst hw0; rw [ite_eq_left rfl]; simp [legendreInt]
      · rw [ite_eq_right hw0, hh_eval]
        have hs := hinv_spec w (by omega) hw
        have hsq : legendreInt p ((w : Int) * (w : Int)) = 1 :=
          legendreInt_sq_of_nz hp hp_odd (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
        have hinv_int : ((w : Int) * (invMap w : Int)) % (p : Int) = 1 := by
          have : ((w * invMap w % p : Nat) : Int) = 1 := by rw [hs.2]; rfl
          rw [Int.natCast_emod, Int.natCast_mul] at this; exact this
        have hlin_c : ∀ c : Nat, ((w : Int) * (1 + (c : Int) * (invMap w : Int))) % (p : Int) = ((w : Int) + c) % (p : Int) := by
          intro c
          have heq : (w : Int) * (1 + (c : Int) * (invMap w : Int)) = (w : Int) + (c : Int) * ((w : Int) * (invMap w : Int)) := by
            rw [Int.mul_add, Int.mul_one]; congr 1; ac_rfl
          rw [heq, Int.add_emod, Int.mul_emod (c : Int), hinv_int, Int.mul_one, Int.emod_emod, ← Int.add_emod]
        have hmul_eq : ((w : Int) * ((w : Int) + c2) * ((w : Int) + c3) * ((w : Int) + c4)) % (p : Int) =
            (((w : Int) * (w : Int)) * ((w : Int) * (w : Int)) *
              ((1 + (c2 : Int) * (invMap w : Int)) * (1 + (c3 : Int) * (invMap w : Int)) * (1 + (c4 : Int) * (invMap w : Int)))) % (p : Int) := by
          have hrearr : ((w : Int) * (w : Int)) * ((w : Int) * (w : Int)) *
              ((1 + (c2 : Int) * (invMap w : Int)) * (1 + (c3 : Int) * (invMap w : Int)) * (1 + (c4 : Int) * (invMap w : Int))) =
              (w : Int) * ((w : Int) * (1 + (c2 : Int) * (invMap w : Int))) *
              ((w : Int) * (1 + (c3 : Int) * (invMap w : Int))) * ((w : Int) * (1 + (c4 : Int) * (invMap w : Int))) := by ac_rfl
          rw [hrearr]
          rw [Int.mul_emod _ ((w : Int) * (1 + (c4 : Int) * (invMap w : Int))), hlin_c c4,
              Int.mul_emod _ ((w : Int) * (1 + (c3 : Int) * (invMap w : Int))), hlin_c c3,
              Int.mul_emod (w : Int) ((w : Int) * (1 + (c2 : Int) * (invMap w : Int))), hlin_c c2,
              ← Int.mul_emod (w : Int), ← Int.mul_emod _ ((w : Int) + c3), ← Int.mul_emod _ ((w : Int) + c4)]
        rw [← legendreInt_mod p ((w : Int) * ((w : Int) + c2) * ((w : Int) + c3) * ((w : Int) + c4)), hmul_eq,
            legendreInt_mod, legendreInt_mul hp hp_odd, legendreInt_mul hp hp_odd, hsq, Int.mul_one, Int.one_mul]
    rw [hrew_w, ← sumInt_bijection (fun t => if t = 0 then 0 else legendreInt p (polyEvalInt 3 hpoly (t : Int)))
          hinv_bij.1 hinv_bij.2.1 hinv_bij.2.2]
    apply sumInt_congr; intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [invMap]
    · rw [ite_eq_right hw0, ite_eq_right (by have := hinv_pos w (by omega) hw; omega)]
  rw [hmobius]
  -- Step 2: Apply stepanov_weil_hyperelliptic_bound (s = 3) to hpoly for λ = 1 and λ = -1!
  let Ppos : Nat → Bool := fun t => decide (legendreInt p (polyEvalInt 3 hpoly (t : Int)) = 1)
  let Pneg : Nat → Bool := fun t => decide (legendreInt p (polyEvalInt 3 hpoly (t : Int)) = -1)
  let Pzer : Nat → Bool := fun t => decide (polyEvalInt 3 hpoly (t : Int) % (p : Int) = 0)
  rcases extract_bool_points p Ppos with ⟨Np, ptsP, hNp_cnt, hNp_lt, hNp_inj, hNp_P⟩
  rcases extract_bool_points p Pneg with ⟨Nm, ptsM, hNm_cnt, hNm_lt, hNm_inj, hNm_P⟩
  rcases extract_bool_points p Pzer with ⟨Nz, ptsZ, hNz_cnt, hNz_lt, hNz_inj, hNz_P⟩
  have hNp_bd : 2 * Np ≤ p + 32 * (Nat.sqrt p + 1) := by
    have hbd := stepanov_weil_hyperelliptic_bound hp hp_odd (by decide : 1 ≤ 3) (by decide : 3 % 2 = 1)
      (by omega : (6 * 3 + 6) * (6 * 3 + 6) ≤ p) hpoly hh_deg hh_lead 1 ptsP hNp_lt hNp_inj
      (fun r hr => by
        have h1 := of_decide_eq_true (hNp_P r hr)
        intro h0; rw [legendreInt_zero_of_mod_zero p h0] at h1; omega)
      (fun r hr => by
        have h1 := of_decide_eq_true (hNp_P r hr)
        have hle := legendreInt_eq_mod hp hp_odd (polyEvalInt 3 hpoly (ptsP r : Int))
        rw [h1] at hle; exact hle.symm)
    exact hbd
  have hNm_bd : 2 * Nm ≤ p + 32 * (Nat.sqrt p + 1) := by
    have hbd := stepanov_weil_hyperelliptic_bound hp hp_odd (by decide : 1 ≤ 3) (by decide : 3 % 2 = 1)
      (by omega : (6 * 3 + 6) * (6 * 3 + 6) ≤ p) hpoly hh_deg hh_lead (-1) ptsM hNm_lt hNm_inj
      (fun r hr => by
        have h1 := of_decide_eq_true (hNm_P r hr)
        intro h0; rw [legendreInt_zero_of_mod_zero p h0] at h1; omega)
      (fun r hr => by
        have h1 := of_decide_eq_true (hNm_P r hr)
        have hle := legendreInt_eq_mod hp hp_odd (polyEvalInt 3 hpoly (ptsM r : Int))
        rw [h1] at hle; exact hle.symm)
    exact hbd
  have hNz_bd : Nz ≤ 3 := by
    have hnz : PolyNonZeroMod p 3 hpoly := ⟨3, Nat.le_refl 3, hh_lead⟩
    have hvan : ∀ r, r < Nz → HasseVanishesTo p 3 1 hpoly (ptsZ r : Int) := by
      intro r hr k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have h1 := of_decide_eq_true (hNz_P r hr)
      have heq : hasseEvalInt 3 0 hpoly (ptsZ r : Int) = polyEvalInt 3 hpoly (ptsZ r : Int) := by
        dsimp only [hasseEvalInt, polyEvalInt]
        exact sumInt_congr (fun i _ => by simp [natChoose])
      rw [heq]; exact h1
    have hbd := poly_hasse_root_multiplicity_bound hp Nz 3 1 hpoly ptsZ hnz hNz_lt hNz_inj hvan
    omega
  -- Np + Nm + Nz = p and ∑_{t < p} χ₂(hpoly t) = Np - Nm!
  have htot : (Np : Int) + (Nm : Int) + (Nz : Int) = (p : Int) := by
    rw [hNp_cnt, hNm_cnt, hNz_cnt, ← sumInt_add, ← sumInt_add]
    have h1 : sumInt p (fun t => (if Ppos t then (1 : Int) else 0) + (if Pneg t then 1 else 0) + (if Pzer t then 1 else 0)) =
        sumInt p (fun _ => (1 : Int)) := by
      apply sumInt_congr; intro t _
      by_cases h0 : polyEvalInt 3 hpoly (t : Int) % (p : Int) = 0
      · have hl0 : legendreInt p (polyEvalInt 3 hpoly (t : Int)) = 0 := legendreInt_zero_of_mod_zero p h0
        simp [Ppos, Pneg, Pzer, h0, hl0]
      · have hne0 : legendreInt p (polyEvalInt 3 hpoly (t : Int)) ≠ 0 := by
          dsimp only [legendreInt]; rw [ite_eq_right h0]; split <;> omega
        have hr := legendreInt_abs_le_one p (polyEvalInt 3 hpoly (t : Int))
        have h2 : legendreInt p (polyEvalInt 3 hpoly (t : Int)) = 1 ∨ legendreInt p (polyEvalInt 3 hpoly (t : Int)) = -1 := by omega
        rcases h2 with hl | hl <;> simp [Ppos, Pneg, Pzer, h0, hl]
    rw [h1, sumInt_const, Int.mul_one]
  have hfull_sum : sumInt p (fun t => legendreInt p (polyEvalInt 3 hpoly (t : Int))) = (Np : Int) - (Nm : Int) := by
    rw [hNp_cnt, hNm_cnt, ← sumInt_sub]
    apply sumInt_congr; intro t _
    have hr := legendreInt_abs_le_one p (polyEvalInt 3 hpoly (t : Int))
    have h3 : legendreInt p (polyEvalInt 3 hpoly (t : Int)) = -1 ∨
              legendreInt p (polyEvalInt 3 hpoly (t : Int)) = 0 ∨
              legendreInt p (polyEvalInt 3 hpoly (t : Int)) = 1 := by omega
    rcases h3 with hl | hl | hl <;> simp [Ppos, Pneg, hl]
  -- Subtract the t = 0 term (value ∈ [-1, 1])!
  have hsp := sumInt_split_at (by omega : 0 < p) (fun t => legendreInt p (polyEvalInt 3 hpoly (t : Int)))
  have h0r := legendreInt_abs_le_one p (polyEvalInt 3 hpoly ((0 : Nat) : Int))
  have hbd_diff : -(32 * (Nat.sqrt p + 1 : Int) + 3) ≤ (Np : Int) - (Nm : Int) ∧
      (Np : Int) - (Nm : Int) ≤ 32 * (Nat.sqrt p + 1 : Int) + 3 := by
    have hNp_i : 2 * (Np : Int) ≤ (p : Int) + 32 * (Nat.sqrt p + 1 : Int) := by
      have := Int.ofNat_le.mpr hNp_bd; push_cast at this; exact this
    have hNm_i : 2 * (Nm : Int) ≤ (p : Int) + 32 * (Nat.sqrt p + 1 : Int) := by
      have := Int.ofNat_le.mpr hNm_bd; push_cast at this; exact this
    omega
  omega

/-! #### Part 3: Unconditional Burgess 4th-Moment Bound & Closing `cosetDiscrepancyEnergy` (`d = 2`) -/

/-- **Unconditional Burgess 4th-Moment Legendre Character-Sum Bound**:
For **EVERY** odd prime `p ≥ 576` and **EVERY** `M ≤ p`:
  **`∑_{y < p} (∑_{t < M} χ₂(y + t))⁴ ≤ 3 * M² * p + 36 * M⁴ * (Nat.sqrt p + 1)`**! -/
theorem burgess_fourth_moment_legendre_bound {p M : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hp576 : 576 ≤ p) (hMp : M ≤ p) :
    let S : Nat → Int := fun y => sumInt M (fun t => legendreInt p ((y : Int) + t))
    sumInt p (fun y => S y * S y * (S y * S y)) ≤
      3 * (M : Int) * M * p + 36 * (M : Int) * M * M * M * (Nat.sqrt p + 1) := by
  intro S
  -- Step 1: Expand ∑_{y < p} S(y)^4 into a 4-fold sum over (b1, b2, b3, b4) ∈ [0, M)^4!
  have hexpand : sumInt p (fun y => S y * S y * (S y * S y)) =
      sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
        sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4))))))) := by
    have h4 : ∀ y, S y * S y * (S y * S y) =
        sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
          legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4)))))) := by
      intro y
      have h2 : ∀ f g : Nat → Int,
          sumInt M f * sumInt M g = sumInt M (fun a => sumInt M (fun b => f a * g b)) := by
        intro f g
        rw [← sumInt_mul_right]
        exact sumInt_congr (fun a _ => (sumInt_mul_left M (f a) g).symm)
      dsimp only [S]
      rw [h2, h2]
      apply sumInt_congr; intro b1 _
      apply sumInt_congr; intro b2 _
      rw [h2]
      apply sumInt_congr; intro b3 _
      apply sumInt_congr; intro b4 _
      rw [legendreInt_mul hp hp_odd, legendreInt_mul hp hp_odd, legendreInt_mul hp hp_odd]
      ac_rfl
    rw [sumInt_congr (fun y _ => h4 y)]
    rw [sumInt_comm p M]; apply sumInt_congr; intro b1 _
    rw [sumInt_comm p M]; apply sumInt_congr; intro b2 _
    rw [sumInt_comm p M]; apply sumInt_congr; intro b3 _
    rw [sumInt_comm p M]
  rw [hexpand]
  -- Step 2: Classify every quadruple (b1, b2, b3, b4) as diagonal vs non-diagonal!
  let isDiag : Nat → Nat → Nat → Nat → Prop := fun b1 b2 b3 b4 =>
    (b1 = b2 ∧ b3 = b4) ∨ (b1 = b3 ∧ b2 = b4) ∨ (b1 = b4 ∧ b2 = b3)
  -- For every non-diagonal quadruple, the inner sum over y < p is ≤ 36 * (Nat.sqrt p + 1)!
  have hnon_diag : ∀ b1 b2 b3 b4, b1 < M → b2 < M → b3 < M → b4 < M → ¬ isDiag b1 b2 b3 b4 →
      sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4))) ≤
      36 * (Nat.sqrt p + 1 : Int) := by
    intro b1 b2 b3 b4 h1 h2 h3 h4 hnd
    -- Helper for 1 repeated factor (y + u)^2 * (y + v) * (y + w) with v ≠ w: sum ≤ 2!
    have hpair : ∀ u v w, u < p → v < p → w < p → v ≠ w →
        sumInt p (fun y => legendreInt p (((y : Int) + u) * ((y : Int) + u) * ((y : Int) + v) * ((y : Int) + w))) ≤ 2 := by
      intro u v w hu hv hw hvw
      have hq := (weil_quadratic_legendre_sum_bound hp hp_odd hv hw hvw).2
      -- Compare termwise with χ₂((y + v)(y + w)): they agree for every y ≠ (p - u) % p!
      let y0 := (p - u) % p
      have hy0_lt : y0 < p := Nat.mod_lt _ (by have := hp.1; omega)
      have hsp1 := sumInt_split_at hy0_lt (fun y => legendreInt p (((y : Int) + u) * ((y : Int) + u) * ((y : Int) + v) * ((y : Int) + w)))
      have hsp2 := sumInt_split_at hy0_lt (fun y => legendreInt p (((y : Int) + v) * ((y : Int) + w)))
      have hsame : sumInt p (fun y => if y = y0 then 0 else legendreInt p (((y : Int) + u) * ((y : Int) + u) * ((y : Int) + v) * ((y : Int) + w))) =
          sumInt p (fun y => if y = y0 then 0 else legendreInt p (((y : Int) + v) * ((y : Int) + w))) := by
        apply sumInt_congr; intro y hy
        by_cases hy0 : y = y0
        · rw [ite_eq_left hy0, ite_eq_left hy0]
        · rw [ite_eq_right hy0, ite_eq_right hy0]
          have hne_mod : ((y : Int) + u) % (p : Int) ≠ 0 := by
            intro h0
            rcases Int.dvd_of_emod_eq_zero h0 with ⟨q, hq'⟩
            by_cases hq0 : q = 0
            · rw [hq0, Int.mul_zero] at hq'
              have hu0 : u = 0 := by omega
              have hyz : y = 0 := by omega
              have hy0z : y0 = 0 := by dsimp only [y0]; rw [hu0, Nat.sub_zero, Nat.mod_self]
              omega
            · by_cases hq1 : q = 1
              · rw [hq1, Int.mul_one] at hq'
                have hu_pos : 1 ≤ u := by omega
                have hy_eq : y = p - u := by omega
                have hy0_eq : y0 = p - u := by dsimp only [y0]; rw [Nat.mod_eq_of_lt (by omega)]
                omega
              · by_cases hqp : 2 ≤ q
                · have : (p : Int) * 2 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
                · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
          have hsq := legendreInt_sq_of_nz hp hp_odd hne_mod
          have hrew : ((y : Int) + u) * ((y : Int) + u) * ((y : Int) + v) * ((y : Int) + w) =
              (((y : Int) + u) * ((y : Int) + u)) * (((y : Int) + v) * ((y : Int) + w)) := by ac_rfl
          rw [hrew, legendreInt_mul hp hp_odd, hsq, Int.one_mul]
      have hr1 : legendreInt p (((y0 : Int) + u) * ((y0 : Int) + u) * ((y0 : Int) + v) * ((y0 : Int) + w)) = 0 := by
        apply legendreInt_zero_of_mod_zero
        have hy0u : ((y0 : Int) + u) % (p : Int) = 0 := by
          dsimp only [y0]
          by_cases hu0 : u = 0
          · rw [hu0, Nat.sub_zero, Nat.mod_self]; simp
          · rw [Nat.mod_eq_of_lt (by omega : p - u < p)]
            have : ((p - u : Nat) : Int) + u = (p : Int) := by omega
            rw [this, Int.emod_self]
        rw [Int.mul_emod _ ((y0 : Int) + w), Int.mul_emod _ ((y0 : Int) + v), Int.mul_emod ((y0 : Int) + u), hy0u, Int.zero_mul, Int.zero_emod, Int.zero_mul, Int.zero_emod, Int.zero_mul, Int.zero_emod]
      have hr2 := legendreInt_abs_le_one p (((y0 : Int) + v) * ((y0 : Int) + w))
      omega
    -- Case split on equalities among b1, b2, b3, b4!
    by_cases e12 : b1 = b2
    · subst e12
      have h34 : b3 ≠ b4 := fun h => hnd (Or.inl ⟨rfl, h⟩)
      have hle := hpair b1 b3 b4 (by omega) (by omega) (by omega) h34
      omega
    · by_cases e13 : b1 = b3
      · subst e13
        have h24 : b2 ≠ b4 := fun h => hnd (Or.inr (Or.inl ⟨rfl, h⟩))
        have hcongr : sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b1) * ((y : Int) + b4))) =
            sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b4))) :=
          sumInt_congr (fun y _ => by congr 1; ac_rfl)
        rw [hcongr]
        have hle := hpair b1 b2 b4 (by omega) (by omega) (by omega) h24
        omega
      · by_cases e14 : b1 = b4
        · subst e14
          have h23 : b2 ≠ b3 := fun h => hnd (Or.inr (Or.inr ⟨rfl, h⟩))
          have hcongr : sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b1))) =
              sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3))) :=
            sumInt_congr (fun y _ => by congr 1; ac_rfl)
          rw [hcongr]
          have hle := hpair b1 b2 b3 (by omega) (by omega) (by omega) h23
          omega
        · -- b1 ≠ b2, b1 ≠ b3, b1 ≠ b4: directly apply weil_quartic_legendre_sum_bound!!
          have hbd := (weil_quartic_legendre_sum_bound hp hp_odd hp576 (by omega) (by omega) (by omega) (by omega) e12 e13 e14).2
          have hq1 : 1 ≤ Nat.sqrt p := by
            by_cases h0 : Nat.sqrt p = 0
            · exfalso; have := Nat.lt_succ_sqrt p; rw [h0] at this; omega
            · omega
          omega
  -- Step 3: Bound every quadruple by (if isDiag then p else 36 * (√p + 1)) and sum!
  have hdiag_triv : ∀ b1 b2 b3 b4,
      sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4))) ≤ (p : Int) := by
    intro b1 b2 b3 b4
    have hle := sumInt_le_sumInt (n := p) (g := fun _ => (1 : Int)) (fun y _ => (legendreInt_abs_le_one p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4))).2)
    rw [sumInt_const, Int.mul_one] at hle; exact hle
  have hbound_all : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
        sumInt p (fun y => legendreInt p (((y : Int) + b1) * ((y : Int) + b2) * ((y : Int) + b3) * ((y : Int) + b4))))))) ≤
      sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
        ((if b1 = b2 ∧ b3 = b4 then (p : Int) else 0) +
         (if b1 = b3 ∧ b2 = b4 then (p : Int) else 0) +
         (if b1 = b4 ∧ b2 = b3 then (p : Int) else 0)) +
        36 * (Nat.sqrt p + 1 : Int))))) := by
    apply sumInt_le_sumInt; intro b1 h1
    apply sumInt_le_sumInt; intro b2 h2
    apply sumInt_le_sumInt; intro b3 h3
    apply sumInt_le_sumInt; intro b4 h4
    by_cases hd : isDiag b1 b2 b3 b4
    · have htr := hdiag_triv b1 b2 b3 b4
      rcases hd with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> (split <;> split <;> split <;> omega)
    · have hnd := hnon_diag b1 b2 b3 b4 h1 h2 h3 h4 hd
      split <;> split <;> split <;> omega
  -- Evaluate the 4-fold sum of the RHS: exactly 3 * M^2 * p + 36 * M^4 * (√p + 1)!
  have hconst_4 : sumInt M (fun _ => sumInt M (fun _ => sumInt M (fun _ => sumInt M (fun _ => 36 * (Nat.sqrt p + 1 : Int))))) =
      36 * (M : Int) * M * M * M * (Nat.sqrt p + 1) := by
    rw [sumInt_const, sumInt_const, sumInt_const, sumInt_const]; ac_rfl
  have hpair_eq_cnt : ∀ (P : Nat → Nat → Nat → Nat → Prop) [∀ a b c d, Decidable (P a b c d)],
      (∀ b1 b2 b3 b4, b1 < M → b2 < M → b3 < M → b4 < M →
        (P b1 b2 b3 b4 ↔ (b1 = b2 ∧ b3 = b4))) →
      sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
        if P b1 b2 b3 b4 then (p : Int) else 0)))) = (M : Int) * M * p := by
    intro P _ hP
    have h1 : ∀ b1 b2 b3, b1 < M → b2 < M → b3 < M →
        sumInt M (fun b4 => if P b1 b2 b3 b4 then (p : Int) else 0) = if b1 = b2 then (p : Int) else 0 := by
      intro b1 b2 b3 h1 h2 h3
      by_cases h12 : b1 = b2
      · rw [ite_eq_left h12]
        have hcongr : sumInt M (fun b4 => if P b1 b2 b3 b4 then (p : Int) else 0) =
            sumInt M (fun b4 => (p : Int) * if b3 = b4 then (1 : Int) else 0) :=
          sumInt_congr (fun b4 h4 => by
            by_cases h34 : b3 = b4
            · rw [ite_eq_left ((hP b1 b2 b3 b4 h1 h2 h3 h4).mpr ⟨h12, h34⟩), ite_eq_left h34, Int.mul_one]
            · rw [ite_eq_right (fun h => h34 ((hP b1 b2 b3 b4 h1 h2 h3 h4).mp h).2), ite_eq_right h34, Int.mul_zero])
        rw [hcongr, sumInt_mul_left]
        have h1' : sumInt M (fun b4 => if b3 = b4 then (1 : Int) else 0) = 1 := by
          rw [sumInt_split_at h3, ite_eq_left rfl]
          have hz : sumInt M (fun i => if i = b3 then 0 else if b3 = i then (1 : Int) else 0) = 0 := by
            rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i _ => by
              by_cases h : i = b3; · rw [ite_eq_left h]
              · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]), sumInt_const]; simp
          rw [hz, Int.zero_add]
        rw [h1', Int.mul_one]
      · rw [ite_eq_right h12]
        rw [sumInt_congr (g := fun _ => (0 : Int)) (fun b4 h4 =>
          ite_eq_right (fun h => h12 ((hP b1 b2 b3 b4 h1 h2 h3 h4).mp h).1)), sumInt_const]; simp
    have h2 : ∀ b1 b2, b1 < M → b2 < M →
        sumInt M (fun b3 => sumInt M (fun b4 => if P b1 b2 b3 b4 then (p : Int) else 0)) =
        if b1 = b2 then (M : Int) * p else 0 := by
      intro b1 b2 hb1 hb2
      rw [sumInt_congr (fun b3 hb3 => h1 b1 b2 b3 hb1 hb2 hb3), sumInt_const]
      split <;> simp
    have h3 : ∀ b1, b1 < M →
        sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 => if P b1 b2 b3 b4 then (p : Int) else 0))) =
        (M : Int) * p := by
      intro b1 hb1
      rw [sumInt_congr (fun b2 hb2 => h2 b1 b2 hb1 hb2)]
      rw [sumInt_split_at hb1, ite_eq_left rfl]
      have hz : sumInt M (fun i => if i = b1 then 0 else if b1 = i then (M : Int) * p else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i _ => by
          by_cases h : i = b1; · rw [ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]), sumInt_const]; simp
      rw [hz, Int.zero_add]
    rw [sumInt_congr h3, sumInt_const]; ac_rfl
  have hD1 : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
      if b1 = b2 ∧ b3 = b4 then (p : Int) else 0)))) = (M : Int) * M * p :=
    hpair_eq_cnt (fun b1 b2 b3 b4 => b1 = b2 ∧ b3 = b4) (fun _ _ _ _ _ _ _ _ => Iff.rfl)
  have hD2 : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
      if b1 = b3 ∧ b2 = b4 then (p : Int) else 0)))) = (M : Int) * M * p := by
    have hswap : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
        if b1 = b3 ∧ b2 = b4 then (p : Int) else 0)))) =
        sumInt M (fun b1 => sumInt M (fun b3 => sumInt M (fun b2 => sumInt M (fun b4 =>
        if b1 = b3 ∧ b2 = b4 then (p : Int) else 0)))) :=
      sumInt_congr (fun b1 _ => sumInt_comm M M _)
    rw [hswap]; exact hD1
  have hD3 : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
      if b1 = b4 ∧ b2 = b3 then (p : Int) else 0)))) = (M : Int) * M * p := by
    have hswap1 : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
        if b1 = b4 ∧ b2 = b3 then (p : Int) else 0)))) =
        sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b4 => sumInt M (fun b3 =>
        if b1 = b4 ∧ b2 = b3 then (p : Int) else 0)))) :=
      sumInt_congr (fun b1 _ => sumInt_congr (fun b2 _ => sumInt_comm M M _))
    have hswap2 : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b4 => sumInt M (fun b3 =>
        if b1 = b4 ∧ b2 = b3 then (p : Int) else 0)))) =
        sumInt M (fun b1 => sumInt M (fun b4 => sumInt M (fun b2 => sumInt M (fun b3 =>
        if b1 = b4 ∧ b2 = b3 then (p : Int) else 0)))) :=
      sumInt_congr (fun b1 _ => sumInt_comm M M _)
    rw [hswap1, hswap2]; exact hD1
  -- Split the 4-fold sum of the RHS into hD1 + hD2 + hD3 + hconst_4!
  have hRHS_eq : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
        ((if b1 = b2 ∧ b3 = b4 then (p : Int) else 0) +
         (if b1 = b3 ∧ b2 = b4 then (p : Int) else 0) +
         (if b1 = b4 ∧ b2 = b3 then (p : Int) else 0)) +
        36 * (Nat.sqrt p + 1 : Int))))) =
      3 * (M : Int) * M * p + 36 * (M : Int) * M * M * M * (Nat.sqrt p + 1) := by
    simp only [sumInt_add]
    rw [hD1, hD2, hD3, hconst_4]
    have h3 : (M : Int) * M * p + (M : Int) * M * p + (M : Int) * M * p = 3 * (M : Int) * M * p := by
      have : (3 : Int) = 1 + 1 + 1 := rfl
      rw [this, Int.add_mul, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
    omega
  rw [hRHS_eq] at hbound_all
  exact hbound_all

/-- **End-to-End Closure of Section 32's `cosetDiscrepancyEnergy` (`W₄`) for `d = 2`**:
For **EVERY** odd prime `p ≥ 576`, **EVERY** `M ≤ p`, and the quadratic subgroup `H = (𝔽_pˣ)²`
(`k = (p - 1) / 2`, `d = 2`, `rep 0 = 1` representing squares, `rep 1` a non-residue):
  **`cosetDiscrepancyEnergy p k 2 M h rep ≤ 24 * M² * p + 288 * M⁴ * (Nat.sqrt p + 1) + 8 * p`**! -/
theorem burgess_fourth_moment_coset_energy_d2 {p k M : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hp576 : 576 ≤ p) (hMp : M ≤ p)
    (h rep : Nat → Nat)
    (hcoset0 : ∀ z, z < p → (inCosetBool (rep 0) h p k z = true ↔ legendreInt p (z : Int) = 1))
    (hcoset1 : ∀ z, z < p → (inCosetBool (rep 1) h p k z = true ↔ legendreInt p (z : Int) = -1)) :
    cosetDiscrepancyEnergy p k 2 M h rep ≤
      24 * (M : Int) * M * p + 288 * (M : Int) * M * M * M * (Nat.sqrt p + 1) + 8 * (p : Int) := by
  let S : Nat → Int := fun y => sumInt M (fun t => legendreInt p ((y : Int) + t))
  -- For every y < p, F(y) = N(y, 0)^2 + N(y, 1)^2 ≤ 2 * S(y)^2 + 2, hence F(y)^2 ≤ 8 * S(y)^4 + 8!
  have hpointwise : ∀ y, y < p →
      let N : Nat → Int := fun j =>
        (2 : Int) * sumInt M (fun t => if inCosetBool (rep j) h p k ((y + t) % p) then 1 else 0) - M
      let F := sumInt 2 (fun j => N j * N j)
      F * F ≤ 8 * (S y * S y * (S y * S y)) + 8 := by
    intro y _ N F
    let c0 : Int := sumInt M (fun t => if inCosetBool (rep 0) h p k ((y + t) % p) then 1 else 0)
    let c1 : Int := sumInt M (fun t => if inCosetBool (rep 1) h p k ((y + t) % p) then 1 else 0)
    let eps : Int := sumInt M (fun t => if (y + t) % p = 0 then (1 : Int) else 0)
    have hdiff : c0 - c1 = S y := by
      dsimp only [c0, c1, S]
      rw [← sumInt_sub]
      apply sumInt_congr; intro t _
      have hlt : (y + t) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
      have hleg_eq : legendreInt p ((y : Int) + t) = legendreInt p (((y + t) % p : Nat) : Int) := by
        rw [← legendreInt_mod p ((y : Int) + t), ← legendreInt_mod p (((y + t) % p : Nat) : Int)]
        congr 1; rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl
      rw [hleg_eq]
      have h0 := hcoset0 ((y + t) % p) hlt
      have h1 := hcoset1 ((y + t) % p) hlt
      have hr := legendreInt_abs_le_one p (((y + t) % p : Nat) : Int)
      have h3 : legendreInt p (((y + t) % p : Nat) : Int) = -1 ∨
                legendreInt p (((y + t) % p : Nat) : Int) = 0 ∨
                legendreInt p (((y + t) % p : Nat) : Int) = 1 := by omega
      rcases h3 with hl | hl | hl
      · rw [hl] at h0 h1 ⊢
        rw [ite_eq_right (fun hc => by have := h0.mp hc; omega), ite_eq_left (h1.mpr rfl)]; omega
      · rw [hl] at h0 h1 ⊢
        rw [ite_eq_right (fun hc => by have := h0.mp hc; omega), ite_eq_right (fun hc => by have := h1.mp hc; omega)]; omega
      · rw [hl] at h0 h1 ⊢
        rw [ite_eq_left (h0.mpr rfl), ite_eq_right (fun hc => by have := h1.mp hc; omega)]; omega
    have hsum : c0 + c1 + eps = (M : Int) := by
      dsimp only [c0, c1, eps]
      rw [← sumInt_add, ← sumInt_add]
      have h1 : sumInt M (fun t =>
          (if inCosetBool (rep 0) h p k ((y + t) % p) then (1 : Int) else 0) +
          (if inCosetBool (rep 1) h p k ((y + t) % p) then 1 else 0) +
          (if (y + t) % p = 0 then 1 else 0)) = sumInt M (fun _ => (1 : Int)) := by
        apply sumInt_congr; intro t _
        have hlt : (y + t) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
        have h0 := hcoset0 ((y + t) % p) hlt
        have h1' := hcoset1 ((y + t) % p) hlt
        by_cases hz : (y + t) % p = 0
        · have hl0 : legendreInt p (((y + t) % p : Nat) : Int) = 0 := by rw [hz]; simp [legendreInt]
          rw [hl0] at h0 h1'
          rw [ite_eq_right (fun hc => by have := h0.mp hc; omega),
              ite_eq_right (fun hc => by have := h1'.mp hc; omega), ite_eq_left hz]; omega
        · rw [ite_eq_right hz]
          have hne : (((y + t) % p : Nat) : Int) % (p : Int) ≠ 0 := by
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hne0 : legendreInt p (((y + t) % p : Nat) : Int) ≠ 0 := by
            dsimp only [legendreInt]; rw [ite_eq_right hne]; split <;> omega
          have hr := legendreInt_abs_le_one p (((y + t) % p : Nat) : Int)
          have h2 : legendreInt p (((y + t) % p : Nat) : Int) = 1 ∨ legendreInt p (((y + t) % p : Nat) : Int) = -1 := by omega
          rcases h2 with hl | hl
          · rw [hl] at h0 h1'
            rw [ite_eq_left (h0.mpr rfl), ite_eq_right (fun hc => by have := h1'.mp hc; omega)]; omega
          · rw [hl] at h0 h1'
            rw [ite_eq_right (fun hc => by have := h0.mp hc; omega), ite_eq_left (h1'.mpr rfl)]; omega
      rw [h1, sumInt_const, Int.mul_one]
    have heps_le : 0 ≤ eps ∧ eps ≤ 1 := by
      refine ⟨sumInt_nonneg (fun _ _ => by split <;> omega), ?_⟩
      -- At most ONE t < M satisfies (y + t) % p = 0 since M ≤ p!
      by_cases hex : ∃ t0, t0 < M ∧ (y + t0) % p = 0
      · rcases hex with ⟨t0, ht0, hzt0⟩
        have hle : eps ≤ sumInt M (fun t => if t0 = t then (1 : Int) else 0) := by
          apply sumInt_le_sumInt; intro t ht
          by_cases hzt : (y + t) % p = 0
          · have heq : t0 = t :=
              (add_mod_p_bijection p y (by have := hp.1; omega)).2.1 t0 t (by omega) (by omega)
                (by rw [Nat.add_comm t0, Nat.add_comm t, hzt0, hzt])
            rw [ite_eq_left hzt, ite_eq_left heq]; exact Int.le_refl 1
          · rw [ite_eq_right hzt]; split <;> omega
        have h1 : sumInt M (fun t => if t0 = t then (1 : Int) else 0) = 1 := by
          rw [sumInt_split_at ht0, ite_eq_left rfl]
          have hz : sumInt M (fun i => if i = t0 then 0 else if t0 = i then (1 : Int) else 0) = 0 := by
            rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i _ => by
              by_cases h : i = t0; · rw [ite_eq_left h]
              · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]), sumInt_const]; simp
          rw [hz, Int.zero_add]
        omega
      · have hz : eps = 0 := by
          dsimp only [eps]
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun t ht => ite_eq_right (fun h => hex ⟨t, ht, h⟩)), sumInt_const]; simp
        omega
    -- F = (S y - eps)^2 + (-S y - eps)^2 = 2 * S y^2 + 2 * eps^2!
    have hF_eq : F = 2 * (S y * S y) + 2 * (eps * eps) := by
      dsimp only [F, N]
      simp only [sumInt, Int.zero_add]
      have hN0 : (2 : Int) * c0 - M = S y - eps := by omega
      have hN1 : (2 : Int) * c1 - M = -S y - eps := by omega
      change ((2 : Int) * c0 - M) * ((2 : Int) * c0 - M) + ((2 : Int) * c1 - M) * ((2 : Int) * c1 - M) =
          2 * (S y * S y) + 2 * (eps * eps)
      rw [hN0, hN1]
      have h1 : (S y - eps) * (S y - eps) = S y * S y - 2 * (S y * eps) + eps * eps := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm eps (S y)]
        have : 2 * (S y * eps) = S y * eps + S y * eps := by omega
        omega
      have h2 : (-S y - eps) * (-S y - eps) = S y * S y + 2 * (S y * eps) + eps * eps := by
        have : -S y - eps = -(S y + eps) := by omega
        rw [this, Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm eps (S y)]
        have : 2 * (S y * eps) = S y * eps + S y * eps := by omega
        omega
      rw [h1, h2]; omega
    rw [hF_eq]
    have heps_sq : eps * eps ≤ 1 := by
      have : eps = 0 ∨ eps = 1 := by omega
      rcases this with h | h <;> (rw [h]; decide)
    -- (2 A + 2 B)^2 ≤ 8 A^2 + 8 B^2 since 4 (A - B)^2 ≥ 0!
    let A := S y * S y
    let B := eps * eps
    have hsq_nn : 0 ≤ (A - B) * (A - B) := by
      by_cases h : 0 ≤ A - B; · exact Int.mul_nonneg h h
      · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
    have hid : 8 * (A * A) + 8 * (B * B) - (2 * A + 2 * B) * (2 * A + 2 * B) = 4 * ((A - B) * (A - B)) := by
      have h1 : (2 * A + 2 * B) * (2 * A + 2 * B) = 4 * (A * A) + 8 * (A * B) + 4 * (B * B) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have hA : (2 * A) * (2 * A) = 4 * (A * A) := by
          calc (2 * A) * (2 * A) = (2 * 2) * (A * A) := by ac_rfl
            _ = 4 * (A * A) := rfl
        have hB : (2 * B) * (2 * B) = 4 * (B * B) := by
          calc (2 * B) * (2 * B) = (2 * 2) * (B * B) := by ac_rfl
            _ = 4 * (B * B) := rfl
        have hAB : (2 * A) * (2 * B) = 4 * (A * B) := by
          calc (2 * A) * (2 * B) = (2 * 2) * (A * B) := by ac_rfl
            _ = 4 * (A * B) := rfl
        have hBA : (2 * B) * (2 * A) = 4 * (A * B) := by
          calc (2 * B) * (2 * A) = (2 * 2) * (A * B) := by ac_rfl
            _ = 4 * (A * B) := rfl
        rw [hA, hB, hAB, hBA]; omega
      have h2 : 4 * ((A - B) * (A - B)) = 4 * (A * A) - 8 * (A * B) + 4 * (B * B) := by
        have hsq : (A - B) * (A - B) = A * A - (A * B + A * B) + B * B := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm B A]; omega
        rw [hsq, Int.mul_add, Int.mul_sub, Int.mul_add]
        have : 8 * (A * B) = 4 * (A * B) + 4 * (A * B) := by omega
        omega
      rw [h1, h2]; omega
    have hB_sq : B * B ≤ 1 := by
      have : B = 0 ∨ B = 1 := by
        have : eps = 0 ∨ eps = 1 := by omega
        rcases this with h | h <;> (dsimp only [B]; rw [h]; decide)
      rcases this with h | h <;> (rw [h]; decide)
    have h4nn : 0 ≤ 4 * ((A - B) * (A - B)) := Int.mul_nonneg (by decide) hsq_nn
    dsimp only [A, B] at hid h4nn hB_sq
    omega
  dsimp only [cosetDiscrepancyEnergy]
  have hsum_le := sumInt_le_sumInt (n := p) hpointwise
  rw [sumInt_add, sumInt_mul_left, sumInt_const] at hsum_le
  have h4 := burgess_fourth_moment_legendre_bound hp hp_odd hp576 hMp
  have h8 : 8 * (3 * (M : Int) * M * p + 36 * (M : Int) * M * M * M * (Nat.sqrt p + 1)) =
      24 * (M : Int) * M * p + 288 * (M : Int) * M * M * M * (Nat.sqrt p + 1) := by
    rw [Int.mul_add]
    congr 1
    · calc 8 * (3 * (M : Int) * M * p) = (8 * 3) * (M : Int) * M * p := by ac_rfl
        _ = 24 * (M : Int) * M * p := rfl
    · calc 8 * (36 * (M : Int) * M * M * M * (Nat.sqrt p + 1)) = (8 * 36) * (M : Int) * M * M * M * (Nat.sqrt p + 1) := by ac_rfl
        _ = 288 * (M : Int) * M * M * M * (Nat.sqrt p + 1) := rfl
  have h8p : (p : Int) * 8 = 8 * (p : Int) := Int.mul_comm _ _
  have hcast2 : ((2 : Nat) : Int) = 2 := rfl
  simp only [hcast2] at hsum_le ⊢
  dsimp only [S] at h4 hsum_le
  omega

end OeisA380328
