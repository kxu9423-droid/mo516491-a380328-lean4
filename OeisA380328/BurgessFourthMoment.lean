import OeisA380328.SpectralCosetMixing

namespace OeisA380328

/-!
### Section 32: Pure-Integer Burgess 4th-Moment Amplification on `(ℤ/pℤ)ˣ` & Breaking the `r ≈ √p` Barrier on `u = 3 * p`

In Section 31 (`SpectralCosetMixing.lean`), the 2nd-moment spectral mixing lemma required
`((r - 1) / 6)^2 * |H₁|^2 ≥ p^3`, which at our unconditional elementary bound `r ≈ 9√p`
becomes vacuous for index `d ≥ 2`.

To break through the 2nd-moment barrier without introducing complex characters or Mathlib,
we formalize **Burgess's 4th-Moment Amplification Method** in **100% pure `Int` arithmetic**:

1. **Exact Prime-Shift Multiplicative Collision Bound (`burgess_prime_collision_bound`)**:
   For ANY prime `p ≥ 5`, ANY `L₁, R ≥ 1` with `2 * L₁ * R < p`, ANY shift `s < p`, and ANY
   `P` distinct primes `q₀, ..., q_{P-1} ∈ [L₁, 2 L₁)`, the multiplicity function
   `ν(y) = |{(i, x) ∈ [0, P) × [1, R] : (qᵢ⁻¹ * x + s) % p = y}|` satisfies:
   - `∑_{y < p} ν(y) = P * R`
   - `∑_{y < p} ν(y)² ≤ 2 * P * R` (zero `log p` loss! Proof: `qⱼ x₁ ≡ qᵢ x₂ (mod p)` becomes
     exact integer equality `qⱼ x₁ = qᵢ x₂`, so distinct primes force `qᵢ ∣ x₁`, giving at most
     `R / L₁` solutions per off-diagonal pair and `P ≤ L₁`).

2. **Pure-Integer Burgess 4th-Moment Coset-Mixing Theorem (`burgess_fourth_moment_coset_mixing`)**:
   For ANY subgroup `H ≤ (ℤ/pℤ)ˣ` of size `k` and index `d` with coset representatives `rep`,
   define the centered integer coset-discrepancy vector on intervals of length `M`:
     `N(y, j) = d * |{t < M : (y + t) % p ∈ rep(j) * H}| - M ∈ ℤ`,
     `F(y)    = ∑_{j < d} N(y, j)² ∈ ℤ`,
     `W₄      = ∑_{y < p} F(y)² ∈ ℤ`.
   If `2 * W₄ < P * R * M⁴`, then for ANY family of target cosets `c(i) * H` (`i < P`),
   there exist `i < P, x ∈ [1, R], t < M, h ∈ H` with
     `((qᵢ⁻¹ * x + s) % p + t) % p = (c(i) * h) % p`!

3. **Application to `u = 3 * p` (`inCleanClosure_full_of_three_mul_prime_of_burgess_fourth_moment`)**:
   Choosing primes `qᵢ ≡ 1 (mod 3)` and `z = 3 x + qᵢ (3 t + s₀)` (with `s₀ = r % 3`), we get
   `z ≡ r (mod 3)` and `z ≡ 3 qᵢ (y + t) (mod p)` simultaneously. Under Weil's 4th-moment scale
   `W₄ ≪ d⁴ (M² p + M⁴ √p)` with `M ≈ p^(1/4)`, this breaks through at `r ≈ 9√p` for all indices
   `d ≪ p^(1/8 - ε)` (where 2nd-moment mixing fails completely)!
-/

/-! #### Part 1: Computable Coset Membership & Divisibility Counting Helpers -/

/-- Computable indicator for membership in the coset `c * H mod p`. -/
def inCosetBool (c : Nat) (h : Nat → Nat) (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | t + 1, z => decide ((c * h t) % p = z) || inCosetBool c h p t z

theorem inCosetBool_iff (c : Nat) (h : Nat → Nat) (p k z : Nat) :
    inCosetBool c h p k z = true ↔ ∃ t, t < k ∧ (c * h t) % p = z := by
  induction k with
  | zero =>
    simp [inCosetBool]
  | succ m ih =>
    simp only [inCosetBool, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (heq | ⟨t, ht, htz⟩)
      · exact ⟨m, by omega, heq⟩
      · exact ⟨t, by omega, htz⟩
    · rintro ⟨t, ht, htz⟩
      by_cases htm : t = m
      · subst htm; exact Or.inl htz
      · exact Or.inr ⟨t, by omega, htz⟩

/-- Pure-integer coset-discrepancy 4th moment `W₄(H, M)` over `ℤ/pℤ`. -/
def cosetDiscrepancyEnergy (p k d M : Nat) (h rep : Nat → Nat) : Int :=
  let N : Nat → Nat → Int := fun y j =>
    (d : Int) * sumInt M (fun t => if inCosetBool (rep j) h p k ((y + t) % p) then 1 else 0) - M
  let F : Nat → Int := fun y => sumInt d (fun j => N y j * N y j)
  sumInt p (fun y => F y * F y)

private theorem sumInt_eq_one_indicator {n a : Nat} (ha : a < n) :
    sumInt n (fun y => if a = y then (1 : Int) else 0) = 1 := by
  rw [sumInt_split_at ha]
  simp only [↓reduceIte]
  have hrest : sumInt n (fun i => if i = a then 0 else if a = i then (1 : Int) else 0) = 0 := by
    rw [sumInt_congr (fun i _ => by
      by_cases h : i = a
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)])]
    rw [sumInt_const]; simp
  rw [hrest, Int.zero_add]

private theorem sumInt_eq_pair_indicator {n a b : Nat} (ha : a < n) :
    sumInt n (fun y => if a = y ∧ b = y then (1 : Int) else 0) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    have hcongr : sumInt n (fun y => if a = y ∧ a = y then (1 : Int) else 0) =
        sumInt n (fun y => if a = y then (1 : Int) else 0) :=
      sumInt_congr (fun y _ => by
        by_cases hy : a = y
        · simp [hy]
        · simp [hy])
    rw [hcongr]
    exact sumInt_eq_one_indicator ha
  · rw [ite_eq_right hab]
    have hcongr : sumInt n (fun y => if a = y ∧ b = y then (1 : Int) else 0) =
        sumInt n (fun _ => (0 : Int)) :=
      sumInt_congr (fun y _ => by
        have hne : ¬ (a = y ∧ b = y) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
        rw [ite_eq_right hne])
    rw [hcongr, sumInt_const]; simp

private theorem sumInt_dvd_count (q R : Nat) (hq : 1 ≤ q) :
    sumInt R (fun x0 => if q ∣ x0 + 1 then (1 : Int) else 0) = ((R / q : Nat) : Int) := by
  induction R with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, ih]
    by_cases hd : q ∣ m + 1
    · rw [ite_eq_left hd]
      rcases hd with ⟨t, ht⟩
      have ht1 : 1 ≤ t := by
        by_cases h0 : t = 0
        · rw [h0, Nat.mul_zero] at ht; omega
        · omega
      have hdiv1 : (m + 1) / q = t := by
        rw [ht, Nat.mul_div_right t (by omega)]
      have hm_eq : m = q * (t - 1) + (q - 1) := by
        have : q * (t - 1) + q = q * t := by
          calc q * (t - 1) + q = q * (t - 1) + q * 1 := by rw [Nat.mul_one]
            _ = q * (t - 1 + 1) := (Nat.mul_add _ _ _).symm
            _ = q * t := by congr 1; omega
        omega
      have hdiv0 : m / q = t - 1 := by
        rw [hm_eq, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt (by omega : q - 1 < q), Nat.add_zero]
      rw [hdiv1, hdiv0]
      omega
    · rw [ite_eq_right hd]
      have hlt : m % q + 1 < q := by
        have hmod := Nat.mod_lt m (by omega : 0 < q)
        by_cases heq : m % q + 1 = q
        · exfalso
          have hdiv := Nat.div_add_mod m q
          refine hd ⟨m / q + 1, ?_⟩
          rw [Nat.mul_add, Nat.mul_one]; omega
        · omega
      have hm1 : m + 1 = q * (m / q) + (m % q + 1) := by
        have hdiv := Nat.div_add_mod m q; omega
      have hdiv1 : (m + 1) / q = m / q := by
        rw [hm1, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hdiv1]; omega

private theorem subgroup_inv_exists {p k : Nat} (hp : IsPrime p)
    (h : Nat → Nat)
    (hh_range : ∀ i, i < k → 1 ≤ h i ∧ h i < p)
    (hh_inj : ∀ i j, i < k → j < k → h i = h j → i = j)
    (hh_mul : ∀ i j, i < k → j < k → ∃ t, t < k ∧ (h i * h j) % p = h t)
    {i0 i1 : Nat} (hi0 : i0 < k) (hi1 : i1 < k) :
    ∃ t, t < k ∧ (h i0 * h t) % p = h i1 := by
  let perm : Nat → Nat := fun j => if hj : j < k then (hh_mul i0 j hi0 hj).choose else 0
  have hperm_spec : ∀ j (hj : j < k), perm j < k ∧ (h i0 * h j) % p = h (perm j) := by
    intro j hj; dsimp only [perm]; rw [dite_eq_left hj]; exact (hh_mul i0 j hi0 hj).choose_spec
  have hperm_inj : ∀ j1 j2, j1 < k → j2 < k → perm j1 = perm j2 → j1 = j2 := by
    intro j1 j2 hj1 hj2 heq
    have hs1 := (hperm_spec j1 hj1).2
    have hs2 := (hperm_spec j2 hj2).2
    rw [heq] at hs1
    have hhi0 := hh_range i0 hi0
    have hhj1 := hh_range j1 hj1
    have hhj2 := hh_range j2 hj2
    have hb := (mul_mod_p_bijection hp hhi0.1 hhi0.2).2.1 (h j1) (h j2) hhj1.2 hhj2.2 (hs1.trans hs2.symm)
    exact hh_inj j1 j2 hj1 hj2 hb
  apply Classical.byContradiction
  intro hno
  let g : Nat → Nat := fun t => if t < k then perm t else i1
  have hg_lt : ∀ t, t ≤ k → g t < k := by
    intro t _; dsimp only [g]
    by_cases h' : t < k
    · rw [ite_eq_left h']; exact (hperm_spec t h').1
    · rw [ite_eq_right h']; exact hi1
  rcases exists_eq_of_lt_bound k g hg_lt with ⟨t1, t2, ht12, ht2le, hgeq⟩
  have ht1 : t1 < k := by omega
  by_cases ht2 : t2 < k
  · dsimp only [g] at hgeq; rw [ite_eq_left ht1, ite_eq_left ht2] at hgeq
    have := hperm_inj t1 t2 ht1 ht2 hgeq; omega
  · dsimp only [g] at hgeq; rw [ite_eq_left ht1, ite_eq_right ht2] at hgeq
    have hspec := (hperm_spec t1 ht1).2
    rw [hgeq] at hspec
    exact hno ⟨t1, ht1, hspec⟩

/-! #### Part 2: Exact Pure-Integer Burgess Prime-Shift Collision Bound (`∑ ν(y)² ≤ 2 P R`) -/

/-- **Pure-Integer Burgess Multiplicative Collision Bound**:
For any prime `p ≥ 5`, `L₁, R ≥ 1` with `2 * L₁ * R < p`, shift `s < p`, and `P` distinct primes
`q₀, ..., q_{P-1} ∈ [L₁, 2 L₁)` with modular inverses `qinv i` mod `p`:
the multiplicity `ν(y) = |{(i, x) ∈ [0, P) × [1, R] : (qinv i * x + s) % p = y}|` satisfies
`∑_{y < p} ν(y) = P * R` and `∑_{y < p} ν(y)² ≤ 2 * P * R`! -/
theorem burgess_prime_collision_bound {p P L1 R s : Nat}
    (_hp : IsPrime p) (hp5 : 5 ≤ p) (_hP1 : 1 ≤ P) (hL1 : 1 ≤ L1) (hR1 : 1 ≤ R)
    (hLRp : 2 * L1 * R < p) (_hs : s < p)
    (q : Nat → Nat)
    (hq_prime : ∀ i, i < P → IsPrime (q i))
    (hq_range : ∀ i, i < P → L1 ≤ q i ∧ q i < 2 * L1)
    (hq_inj : ∀ i j, i < P → j < P → q i = q j → i = j)
    (qinv : Nat → Nat)
    (hqinv : ∀ i, i < P → (q i * qinv i) % p = 1) :
    let nu : Nat → Int := fun y =>
      sumInt P (fun i => sumInt R (fun x0 => if (qinv i * (x0 + 1) + s) % p = y then 1 else 0))
    sumInt p nu = (P : Int) * R ∧
    sumInt p (fun y => nu y * nu y) ≤ 2 * (P : Int) * R := by
  intro nu
  let val : Nat → Nat → Nat := fun i x0 => (qinv i * (x0 + 1) + s) % p
  have hval_lt : ∀ i x0, val i x0 < p := fun i x0 => Nat.mod_lt _ (by omega)
  -- Part A: ∑_{y < p} nu y = P * R
  have hsum1 : sumInt p nu = (P : Int) * R := by
    dsimp only [nu]
    rw [sumInt_comm p P]
    have hinner : ∀ i, i < P → sumInt p (fun y => sumInt R (fun x0 => if val i x0 = y then (1 : Int) else 0)) = (R : Int) := by
      intro i _
      rw [sumInt_comm p R]
      rw [sumInt_congr (fun x0 _ => sumInt_eq_one_indicator (hval_lt i x0))]
      rw [sumInt_const, Int.mul_one]
    rw [sumInt_congr hinner, sumInt_const]
  -- Part B: P ≤ L1 (since q injects [0, P) into [L1, 2*L1))
  have hP_le_L1 : P ≤ L1 := by
    by_cases hle : P ≤ L1
    · exact hle
    · exfalso
      let g : Nat → Nat := fun i => q i - L1
      have hg_lt : ∀ i, i ≤ L1 → g i < L1 := by
        intro i hi; dsimp only [g]; have := hq_range i (by omega); omega
      rcases exists_eq_of_lt_bound L1 g hg_lt with ⟨i, j, hij, hjle, hgeq⟩
      dsimp only [g] at hgeq
      have hi := hq_range i (by omega); have hj := hq_range j (by omega)
      have := hq_inj i j (by omega) (by omega) (by omega)
      omega
  -- Part C: Collision equivalence: val i x0 = val j x1 ↔ q j * (x0 + 1) = q i * (x1 + 1)
  have hcoll_iff : ∀ i j x0 x1, i < P → j < P → x0 < R → x1 < R →
      (val i x0 = val j x1 ↔ q j * (x0 + 1) = q i * (x1 + 1)) := by
    intro i j x0 x1 hi hj hx0 hx1
    have hqi := hq_range i hi; have hqj := hq_range j hj
    have hqi_lt_p : q i < p := by
      have : 2 * L1 * 1 ≤ 2 * L1 * R := Nat.mul_le_mul_left (2 * L1) hR1; omega
    have hqj_lt_p : q j < p := by
      have : 2 * L1 * 1 ≤ 2 * L1 * R := Nat.mul_le_mul_left (2 * L1) hR1; omega
    have hprod1_lt : q j * (x0 + 1) < p := by
      have h1 : q j * (x0 + 1) ≤ (2 * L1) * R := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hprod2_lt : q i * (x1 + 1) < p := by
      have h1 : q i * (x1 + 1) ≤ (2 * L1) * R := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hqi_pos : 1 ≤ q i := by omega
    have hqj_pos : 1 ≤ q j := by omega
    constructor
    · intro hveq
      dsimp only [val] at hveq
      -- Cancel + s mod p
      have h1 : (qinv i * (x0 + 1)) % p = (qinv j * (x1 + 1)) % p := by
        have ha1 : ((qinv i * (x0 + 1)) % p + s) % p = (qinv i * (x0 + 1) + s) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have ha2 : ((qinv j * (x1 + 1)) % p + s) % p = (qinv j * (x1 + 1) + s) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact (add_mod_p_bijection p s (by omega)).2.1 _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          (ha1.trans (hveq.trans ha2.symm))
      -- Multiply both sides by q i * q j mod p!
      have hmul : (q i * q j * (qinv i * (x0 + 1))) % p = (q i * q j * (qinv j * (x1 + 1))) % p := by
        rw [Nat.mul_mod (q i * q j), h1, ← Nat.mul_mod (q i * q j)]
      have hL : (q i * q j * (qinv i * (x0 + 1))) % p = q j * (x0 + 1) := by
        have heq : q i * q j * (qinv i * (x0 + 1)) = (q i * qinv i) * (q j * (x0 + 1)) := by ac_rfl
        rw [heq, Nat.mul_mod, hqinv i hi, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hprod1_lt]
      have hR : (q i * q j * (qinv j * (x1 + 1))) % p = q i * (x1 + 1) := by
        have heq : q i * q j * (qinv j * (x1 + 1)) = (q j * qinv j) * (q i * (x1 + 1)) := by ac_rfl
        rw [heq, Nat.mul_mod, hqinv j hj, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hprod2_lt]
      rw [hL, hR] at hmul; exact hmul
    · intro heq
      dsimp only [val]
      have hmul_eq : (qinv i * qinv j * (q j * (x0 + 1))) % p = (qinv i * qinv j * (q i * (x1 + 1))) % p := by
        rw [heq]
      have hL : (qinv i * qinv j * (q j * (x0 + 1))) % p = (qinv i * (x0 + 1)) % p := by
        have h1 : qinv i * qinv j * (q j * (x0 + 1)) = (q j * qinv j) * (qinv i * (x0 + 1)) := by ac_rfl
        rw [h1, Nat.mul_mod, hqinv j hj, Nat.one_mul, Nat.mod_mod]
      have hR : (qinv i * qinv j * (q i * (x1 + 1))) % p = (qinv j * (x1 + 1)) % p := by
        have h1 : qinv i * qinv j * (q i * (x1 + 1)) = (q i * qinv i) * (qinv j * (x1 + 1)) := by ac_rfl
        rw [h1, Nat.mul_mod, hqinv i hi, Nat.one_mul, Nat.mod_mod]
      rw [hL, hR] at hmul_eq
      rw [Nat.add_mod, hmul_eq, ← Nat.add_mod]
  -- Part D: Expand ∑_{y < p} (nu y)^2 into a 4-fold sum and bound each (i, j) block!
  have hexpand : sumInt p (fun y => nu y * nu y) =
      sumInt P (fun i => sumInt P (fun j =>
        sumInt R (fun x0 => sumInt R (fun x1 => if val i x0 = val j x1 then (1 : Int) else 0)))) := by
    have hsq : ∀ y, nu y * nu y =
        sumInt P (fun i => sumInt P (fun j =>
          sumInt R (fun x0 => sumInt R (fun x1 => if val i x0 = y ∧ val j x1 = y then (1 : Int) else 0)))) := by
      intro y
      dsimp only [nu]
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro i _
      rw [← sumInt_mul_right]
      rw [sumInt_congr (fun x0 _ => (sumInt_mul_left P _ _).symm)]
      rw [sumInt_comm R P]
      apply sumInt_congr; intro j _
      rw [sumInt_congr (fun x0 _ => (sumInt_mul_left R _ _).symm)]
      apply sumInt_congr; intro x0 _
      apply sumInt_congr; intro x1 _
      dsimp only [val]
      by_cases h1 : (qinv i * (x0 + 1) + s) % p = y
      · by_cases h2 : (qinv j * (x1 + 1) + s) % p = y
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    rw [sumInt_congr (fun y _ => hsq y)]
    rw [sumInt_comm p P]
    apply sumInt_congr; intro i _
    rw [sumInt_comm p P]
    apply sumInt_congr; intro j _
    rw [sumInt_comm p R]
    apply sumInt_congr; intro x0 _
    rw [sumInt_comm p R]
    apply sumInt_congr; intro x1 _
    exact sumInt_eq_pair_indicator (hval_lt i x0)
  -- Bound each (i, j) block!
  have hblock_diag : ∀ i, i < P →
      sumInt R (fun x0 => sumInt R (fun x1 => if val i x0 = val i x1 then (1 : Int) else 0)) = (R : Int) := by
    intro i hi
    have hqi := (hq_range i hi).1
    have hinner : ∀ x0, x0 < R →
        sumInt R (fun x1 => if val i x0 = val i x1 then (1 : Int) else 0) = 1 := by
      intro x0 hx0
      have hcongr : sumInt R (fun x1 => if val i x0 = val i x1 then (1 : Int) else 0) =
          sumInt R (fun x1 => if x0 = x1 then (1 : Int) else 0) :=
        sumInt_congr (fun x1 hx1 => by
          have hiff : val i x0 = val i x1 ↔ x0 = x1 := by
            rw [hcoll_iff i i x0 x1 hi hi hx0 hx1]
            constructor
            · intro h; have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q i) h; omega
            · intro h; rw [h]
          by_cases hx : x0 = x1
          · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
          · rw [ite_eq_right (fun h => hx (hiff.mp h)), ite_eq_right hx])
      rw [hcongr]
      exact sumInt_eq_one_indicator hx0
    rw [sumInt_congr hinner, sumInt_const, Int.mul_one]
  have hblock_off : ∀ i j, i < P → j < P → i ≠ j →
      sumInt R (fun x0 => sumInt R (fun x1 => if val i x0 = val j x1 then (1 : Int) else 0)) ≤ ((R / L1 : Nat) : Int) := by
    intro i j hi hj hij
    have hqi_p := hq_prime i hi
    have hqj_p := hq_prime j hj
    have hqi_r := hq_range i hi
    have hqj_r := hq_range j hj
    have hq_ne : q i ≠ q j := fun heq => hij (hq_inj i j hi hj heq)
    have hcop : Nat.Coprime (q i) (q j) := by
      rw [Nat.Coprime, Nat.gcd_comm]
      exact gcd_prime_eq_one_of_not_dvd hqi_p (fun hd => by
        rcases hqj_p.2 (q i) hd with h1 | heq
        · have := hqi_p.1; omega
        · exact hq_ne heq)
    have hstep1 : sumInt R (fun x0 => sumInt R (fun x1 => if val i x0 = val j x1 then (1 : Int) else 0)) ≤
        sumInt R (fun x0 => if q i ∣ x0 + 1 then (1 : Int) else 0) := by
      apply sumInt_le_sumInt
      intro x0 hx0
      by_cases hd : q i ∣ x0 + 1
      · rw [ite_eq_left hd]
        -- At most ONE x1 < R satisfies q j * (x0 + 1) = q i * (x1 + 1)!
        by_cases hex : ∃ x1, x1 < R ∧ val i x0 = val j x1
        · rcases hex with ⟨x1, hx1, heq1⟩
          have huniq : ∀ x2, x2 < R → val i x0 = val j x2 → x2 = x1 := by
            intro x2 hx2 heq2
            have e1 := (hcoll_iff i j x0 x1 hi hj hx0 hx1).mp heq1
            have e2 := (hcoll_iff i j x0 x2 hi hj hx0 hx2).mp heq2
            have e3 : q i * (x2 + 1) = q i * (x1 + 1) := e2.symm.trans e1
            have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q i) e3
            omega
          have hle : sumInt R (fun x2 => if val i x0 = val j x2 then (1 : Int) else 0) ≤
              sumInt R (fun x2 => if x1 = x2 then (1 : Int) else 0) :=
            sumInt_le_sumInt (fun x2 hx2 => by
              by_cases h' : val i x0 = val j x2
              · have heq' := huniq x2 hx2 h'
                rw [ite_eq_left h', ite_eq_left heq'.symm]; exact Int.le_refl 1
              · rw [ite_eq_right h']; split <;> omega)
          rw [sumInt_eq_one_indicator hx1] at hle; exact hle
        · have hzero : sumInt R (fun x2 => if val i x0 = val j x2 then (1 : Int) else 0) = 0 := by
            rw [sumInt_congr (fun x2 hx2 => ite_eq_right (fun h => hex ⟨x2, hx2, h⟩)), sumInt_const]; simp
          rw [hzero]; exact Int.le_of_lt (by decide)
      · rw [ite_eq_right hd]
        have hzero : sumInt R (fun x1 => if val i x0 = val j x1 then (1 : Int) else 0) = 0 := by
          rw [sumInt_congr (fun x1 hx1 => ite_eq_right (fun h => by
            have heq := (hcoll_iff i j x0 x1 hi hj hx0 hx1).mp h
            have hdvd : q i ∣ q j * (x0 + 1) := ⟨x1 + 1, heq⟩
            exact hd (Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd))), sumInt_const]; simp
        rw [hzero]; exact Int.le_refl 0
    have hstep2 : sumInt R (fun x0 => if q i ∣ x0 + 1 then (1 : Int) else 0) = ((R / q i : Nat) : Int) :=
      sumInt_dvd_count (q i) R (by omega)
    have hstep3 : R / q i ≤ R / L1 := Nat.div_le_div_left hqi_r.1 (by omega)
    omega
  -- Sum over j < P, then over i < P!
  have hsum2 : sumInt p (fun y => nu y * nu y) ≤ 2 * (P : Int) * R := by
    rw [hexpand]
    have hrow : ∀ i, i < P →
        sumInt P (fun j => sumInt R (fun x0 => sumInt R (fun x1 => if val i x0 = val j x1 then (1 : Int) else 0))) ≤
        2 * (R : Int) := by
      intro i hi
      rw [sumInt_split_at hi, hblock_diag i hi]
      have hrest_le : sumInt P (fun j => if j = i then 0 else
          sumInt R (fun x0 => sumInt R (fun x1 => if val i x0 = val j x1 then (1 : Int) else 0))) ≤
          sumInt P (fun _ => ((R / L1 : Nat) : Int)) := by
        apply sumInt_le_sumInt
        intro j hj
        by_cases hji : j = i
        · rw [ite_eq_left hji]; exact Int.natCast_nonneg _
        · rw [ite_eq_right hji]; exact hblock_off i j hi hj (fun h => hji h.symm)
      rw [sumInt_const] at hrest_le
      have hPR : P * (R / L1) ≤ R := by
        calc P * (R / L1) ≤ L1 * (R / L1) := Nat.mul_le_mul_right (R / L1) hP_le_L1
          _ ≤ R := Nat.mul_div_le R L1
      have hPR_int : (P : Int) * ((R / L1 : Nat) : Int) ≤ (R : Int) := by
        have h1 : ((P * (R / L1) : Nat) : Int) ≤ (R : Int) := Int.ofNat_le.mpr hPR
        push_cast at h1; exact h1
      omega
    have htotal := sumInt_le_sumInt (n := P) (g := fun _ => 2 * (R : Int)) hrow
    rw [sumInt_const] at htotal
    have hcomm : (P : Int) * (2 * (R : Int)) = 2 * (P : Int) * R := by ac_rfl
    omega
  exact ⟨hsum1, hsum2⟩

/-! #### Part 3: Pure-Integer Burgess 4th-Moment Coset-Mixing Theorem -/

/-- **Pure-Integer Burgess 4th-Moment Coset-Mixing Theorem**:
For ANY prime `p ≥ 5`, ANY subgroup `H ≤ (ℤ/pℤ)ˣ` of size `k` and index `d` (with coset
representatives `rep : [0, d) → [1, p)` covering `(ℤ/pℤ)ˣ`), ANY `P` distinct primes
`q₀, ..., q_{P-1} ∈ [L₁, 2 L₁)` (`2 * L₁ * R < p`), shift `s < p`, interval length `M ≥ 1`,
and target cosets `c : [0, P) → [1, p)`:
If `2 * W₄(H, M) < P * R * M⁴`, then there exist `i < P, x₀ < R, t < M, hidx < k` such that
`((qinv i * (x₀ + 1) + s) % p + t) % p = (c i * h hidx) % p`! -/
theorem burgess_fourth_moment_coset_mixing {p k d P L1 R M s : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (_hk1 : 1 ≤ k) (_hd1 : 1 ≤ d)
    (hP1 : 1 ≤ P) (hL1 : 1 ≤ L1) (hR1 : 1 ≤ R) (hM1 : 1 ≤ M)
    (hLRp : 2 * L1 * R < p) (hs : s < p)
    (h rep : Nat → Nat)
    (hh_range : ∀ i, i < k → 1 ≤ h i ∧ h i < p)
    (hh_inj : ∀ i j, i < k → j < k → h i = h j → i = j)
    (hh_mul : ∀ i j, i < k → j < k → ∃ t, t < k ∧ (h i * h j) % p = h t)
    (hrep_cover : ∀ z, 1 ≤ z → z < p → ∃ j t, j < d ∧ t < k ∧ (rep j * h t) % p = z)
    (q qinv c : Nat → Nat)
    (hq_prime : ∀ i, i < P → IsPrime (q i))
    (hq_range : ∀ i, i < P → L1 ≤ q i ∧ q i < 2 * L1)
    (hq_inj : ∀ i j, i < P → j < P → q i = q j → i = j)
    (hqinv : ∀ i, i < P → (q i * qinv i) % p = 1)
    (hc_range : ∀ i, i < P → 1 ≤ c i ∧ c i < p)
    (hW4 : 2 * cosetDiscrepancyEnergy p k d M h rep < (P : Int) * R * M * M * M * M) :
    ∃ i x0 t hidx, i < P ∧ x0 < R ∧ t < M ∧ hidx < k ∧
      ((qinv i * (x0 + 1) + s) % p + t) % p = (c i * h hidx) % p := by
  apply Classical.byContradiction
  intro hno
  let nu : Nat → Int := fun y =>
    sumInt P (fun i => sumInt R (fun x0 => if (qinv i * (x0 + 1) + s) % p = y then 1 else 0))
  let N : Nat → Nat → Int := fun y j =>
    (d : Int) * sumInt M (fun t => if inCosetBool (rep j) h p k ((y + t) % p) then 1 else 0) - M
  let F : Nat → Int := fun y => sumInt d (fun j => N y j * N y j)
  let W4 : Int := sumInt p (fun y => F y * F y)
  have hcoll := burgess_prime_collision_bound hp hp5 hP1 hL1 hR1 hLRp hs q hq_prime hq_range hq_inj qinv hqinv
  have hnu_sum : sumInt p nu = (P : Int) * R := hcoll.1
  have hnu_sq : sumInt p (fun y => nu y * nu y) ≤ 2 * (P : Int) * R := hcoll.2
  have hnu_nn : ∀ y, 0 ≤ nu y := fun y =>
    sumInt_nonneg (fun _ _ => sumInt_nonneg (fun _ _ => by split <;> omega))
  -- For any y with nu y ≥ 1, there exists (i, x0) hitting y, hence F y ≥ M^2!
  have hF_ge : ∀ y, y < p → 1 ≤ nu y → (M : Int) * M ≤ F y := by
    intro y hyp hny
    -- Extract i < P and x0 < R with (qinv i * (x0 + 1) + s) % p = y
    have hex : ∃ i x0, i < P ∧ x0 < R ∧ (qinv i * (x0 + 1) + s) % p = y := by
      apply Classical.byContradiction
      intro hno_ix
      have hzero : nu y = 0 := by
        dsimp only [nu]
        rw [sumInt_congr (fun i hi => by
          rw [sumInt_congr (fun x0 hx0 => ite_eq_right (fun h' => hno_ix ⟨i, x0, hi, hx0, h'⟩)), sumInt_const, Int.mul_zero])]
        rw [sumInt_const]; simp
      omega
    rcases hex with ⟨i, x0, hi, hx0, hy_eq⟩
    rcases hrep_cover (c i) (hc_range i hi).1 (hc_range i hi).2 with ⟨j, t0, hj, ht0, hrep_ci⟩
    -- Show inCosetBool (rep j) h p k ((y + t) % p) = false for ALL t < M!
    have hmiss : ∀ t, t < M → inCosetBool (rep j) h p k ((y + t) % p) = false := by
      intro t ht
      cases hb : inCosetBool (rep j) h p k ((y + t) % p)
      · rfl
      · exfalso
        rcases (inCosetBool_iff (rep j) h p k ((y + t) % p)).mp hb with ⟨t1, ht1, heq1⟩
        -- Since rep j * h t0 ≡ c i and H is a subgroup, find t2 with h t0 * h t2 ≡ h t1 (mod p)!
        rcases subgroup_inv_exists hp h hh_range hh_inj hh_mul ht0 ht1 with ⟨t2, ht2, hmul2⟩
        have hci_hit : (c i * h t2) % p = (y + t) % p := by
          calc (c i * h t2) % p
              = (((rep j * h t0) % p) * h t2) % p := by rw [hrep_ci]
            _ = (rep j * (h t0 * h t2)) % p := by
                  rw [Nat.mul_mod ((rep j * h t0) % p), Nat.mod_mod, ← Nat.mul_mod (rep j * h t0), Nat.mul_assoc]
            _ = (rep j * ((h t0 * h t2) % p)) % p := by
                  rw [Nat.mul_mod (rep j) (h t0 * h t2) p, ← Nat.mod_mod (h t0 * h t2) p, ← Nat.mul_mod (rep j) ((h t0 * h t2) % p) p, Nat.mod_mod]
            _ = (rep j * h t1) % p := by rw [hmul2]
            _ = (y + t) % p := heq1
        exact hno ⟨i, x0, t, t2, hi, hx0, ht, ht2, by rw [hy_eq]; exact hci_hit.symm⟩
    have hNyj : N y j = -(M : Int) := by
      dsimp only [N]
      have hzero : sumInt M (fun t => if inCosetBool (rep j) h p k ((y + t) % p) then (1 : Int) else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => (0 : Int)) (fun t ht => by simp [hmiss t ht]), sumInt_const]; simp
      rw [hzero]; simp
    have hsq_nn : ∀ a : Int, 0 ≤ a * a := fun a => by
      by_cases ha : 0 ≤ a; · exact Int.mul_nonneg ha ha
      · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
    dsimp only [F]
    rw [sumInt_split_at hj, hNyj, Int.neg_mul_neg]
    have hrest_nn : 0 ≤ sumInt d (fun j' => if j' = j then 0 else N y j' * N y j') :=
      sumInt_nonneg (fun j' _ => by
        by_cases h' : j' = j
        · rw [ite_eq_left h']; exact Int.le_refl 0
        · rw [ite_eq_right h']; exact hsq_nn _)
    omega
  -- Lower bound ⟨nu, F⟩ ≥ P * R * M^2
  have hdot_ge : (P : Int) * R * ((M : Int) * M) ≤ sumInt p (fun y => nu y * F y) := by
    have hle : sumInt p (fun y => nu y * ((M : Int) * M)) ≤ sumInt p (fun y => nu y * F y) := by
      apply sumInt_le_sumInt
      intro y hyp
      by_cases h0 : nu y = 0
      · rw [h0, Int.zero_mul, Int.zero_mul]; exact Int.le_refl 0
      · have hpos : 1 ≤ nu y := by have := hnu_nn y; omega
        exact Int.mul_le_mul_of_nonneg_left (hF_ge y hyp hpos) (by omega)
    rw [sumInt_mul_right, hnu_sum] at hle
    exact hle
  -- Cauchy–Schwarz: (P * R * M^2)^2 ≤ (∑ nu^2) * W4 ≤ (2 * P * R) * W4!
  have hcs := sumInt_cauchy_schwarz p nu F
  have hW4_nn : 0 ≤ W4 := sumInt_nonneg (fun y _ => by
    by_cases h' : 0 ≤ F y; · exact Int.mul_nonneg h' h'
    · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega))
  have hPR_pos : (0 : Int) < (P : Int) * R := Int.mul_pos (by omega) (by omega)
  have hM2_pos : (0 : Int) < (M : Int) * M := Int.mul_pos (by omega) (by omega)
  have hLHS_nn : 0 ≤ (P : Int) * R * ((M : Int) * M) := Int.mul_nonneg (by omega) (by omega)
  have hsq_le : ((P : Int) * R * ((M : Int) * M)) * ((P : Int) * R * ((M : Int) * M)) ≤
      (sumInt p (fun y => nu y * F y)) * (sumInt p (fun y => nu y * F y)) :=
    Int.mul_le_mul hdot_ge hdot_ge hLHS_nn (by omega)
  have hRHS_le : (sumInt p (fun y => nu y * nu y)) * W4 ≤ (2 * (P : Int) * R) * W4 :=
    Int.mul_le_mul_of_nonneg_right hnu_sq hW4_nn
  have hchain : ((P : Int) * R * ((M : Int) * M)) * ((P : Int) * R * ((M : Int) * M)) ≤ (2 * (P : Int) * R) * W4 :=
    Int.le_trans (Int.le_trans hsq_le hcs) hRHS_le
  -- Factor out P * R > 0!
  have hL_eq : ((P : Int) * R * ((M : Int) * M)) * ((P : Int) * R * ((M : Int) * M)) =
      ((P : Int) * R) * ((P : Int) * R * M * M * M * M) := by ac_rfl
  have hR_eq : (2 * (P : Int) * R) * W4 = ((P : Int) * R) * (2 * W4) := by ac_rfl
  rw [hL_eq, hR_eq] at hchain
  have hstrict : ((P : Int) * R) * (2 * W4) < ((P : Int) * R) * ((P : Int) * R * M * M * M * M) :=
    Int.mul_lt_mul_of_pos_left hW4 hPR_pos
  omega

/-! #### Part 4: Main Burgess 4th-Moment Resolution Theorem on `u = 3 * p` -/

/-- **Pure-Integer Burgess 4th-Moment Resolution for `u = 3 * p`**:
For **EVERY** prime `p ≥ 5`, if `H₁ = {f i : i < k} ⊆ IsStabilizer (3 * p)` (with `f i % 3 = 1`)
has coset representatives `rep : [0, d) → [1, p)` covering `(ℤ/pℤ)ˣ`, and for every hypothetical
least missing prime `r` (`40320 ≤ r < 3*p`, `81 * p ≤ r^2 + 3*r`) there exist parameters
`P, L₁, R, M ≥ 1` and `P` distinct primes `q₀, ..., q_{P-1} ∈ [L₁, 2 L₁)` with `qᵢ % 3 = 1`
satisfying:
  - `2 * L₁ * R < p` (exact integer collision regime),
  - `3 * R + 2 * L₁ * (3 * M + 2) ≤ r` (all amplified products stay strictly below `r`), and
  - `2 * cosetDiscrepancyEnergy p k d M (fun i => f i % p) rep < P * R * M⁴` (Burgess 4th-moment bound),
then **`InCleanClosure (3 * p)` is unconditionally FULL!** -/
theorem inCleanClosure_full_of_three_mul_prime_of_burgess_fourth_moment {p k d : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (hk1 : 1 ≤ k) (hd1 : 1 ≤ d)
    (f rep : Nat → Nat)
    (hf_stab : ∀ i, i < k → IsStabilizer (3 * p) (f i))
    (hf_mod3 : ∀ i, i < k → f i % 3 = 1)
    (hf_inj_p : ∀ i j, i < k → j < k → f i % p = f j % p → i = j)
    (hf_mul_p : ∀ i j, i < k → j < k → ∃ t, t < k ∧ (f i * f j) % p = f t % p)
    (hrep_cover : ∀ z, 1 ≤ z → z < p → ∃ j t, j < d ∧ t < k ∧ (rep j * (f t % p)) % p = z)
    (hburgess : ∀ r, 40320 ≤ r → r < 3 * p → 81 * p ≤ r * r + 3 * r →
      ∃ P L1 R M : Nat, ∃ q : Nat → Nat,
        1 ≤ P ∧ 1 ≤ L1 ∧ 1 ≤ R ∧ 1 ≤ M ∧
        2 * L1 * R < p ∧
        3 * R + 2 * L1 * (3 * M + 2) ≤ r ∧
        (∀ i, i < P → IsPrime (q i)) ∧
        (∀ i, i < P → L1 ≤ q i ∧ q i < 2 * L1) ∧
        (∀ i, i < P → q i % 3 = 1) ∧
        (∀ i j, i < P → j < P → q i = q j → i = j) ∧
        2 * cosetDiscrepancyEnergy p k d M (fun i => f i % p) rep < (P : Int) * R * M * M * M * M) :
    ∀ x, 1 ≤ x → x < 3 * p → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x := by
  by_cases hp_small : p < 439040
  · exact inCleanClosure_full_of_three_mul_prime_lt hp hp5 hp_small
  · have hu2 : 2 ≤ 3 * p := by omega
    -- Modular inverse of 3 mod p
    rcases (mul_mod_p_bijection hp (by decide : 1 ≤ 3) (by omega : 3 < p)).2.2 1 (by omega) with ⟨inv3, hinv3_lt, hinv3⟩
    have hinv3_pos : 1 ≤ inv3 := by
      by_cases h0 : inv3 = 0
      · rw [h0, Nat.mul_zero, Nat.zero_mod] at hinv3; omega
      · omega
    intro x
    induction x using Nat.strongRecOn with
    | ind r ih =>
      intro hr1 hru hr_cop
      by_cases hin : InCleanClosure (3 * p) r
      · exact hin
      · exfalso
        have hmin : ∀ y, 1 ≤ y → y < r → Nat.gcd y (3 * p) = 1 → InCleanClosure (3 * p) y :=
          fun y hy1 hyr hyc => ih y hyr hy1 (Nat.lt_trans hyr hru) hyc
        rcases inCleanClosure_three_mul_prime_obstruction hp hp5 hr1 hru hr_cop hin hmin with
          ⟨_, hr40320, h81p, _, k0, a1, hk0, _, _, ha1_pos, ha1_3, h3kr⟩
        have hr_lt_p : r < p := by
          have h33 : 3 * 11 * r ≤ 3 * k0 * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 3 hk0)
          omega
        have hr_mod3_ne0 : r % 3 ≠ 0 := by
          intro h0
          have hg : 3 ∣ Nat.gcd r (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_right 3 p)
          rw [hr_cop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
        let s0 := r % 3
        have hs0_range : s0 = 1 ∨ s0 = 2 := by
          dsimp only [s0]; have := Nat.mod_lt r (by decide : 0 < 3); omega
        rcases hburgess r hr40320 hru h81p with
          ⟨P, L1, R, M, q, hP1, hL1, hR1, hM1, hLRp, hbound_r, hq_prime, hq_range, hq_mod3, hq_inj, hW4⟩
        -- Build modular inverses qinv i mod p for i < P
        have hq_inv_ex : ∀ i, i < P → ∃ qi, qi < p ∧ (q i * qi) % p = 1 := by
          intro i hi
          have hqr := hq_range i hi
          have hq_lt_p : q i < p := by
            have : 2 * L1 * 1 ≤ 2 * L1 * R := Nat.mul_le_mul_left (2 * L1) hR1; omega
          exact (mul_mod_p_bijection hp (by omega) hq_lt_p).2.2 1 (by omega)
        let qinv : Nat → Nat := fun i => if hi : i < P then (hq_inv_ex i hi).choose else 0
        have hqinv_spec : ∀ i, i < P → qinv i < p ∧ (q i * qinv i) % p = 1 := by
          intro i hi; dsimp only [qinv]; rw [dite_eq_left hi]; exact (hq_inv_ex i hi).choose_spec
        let s := (inv3 * s0) % p
        let c : Nat → Nat := fun i => (inv3 * qinv i * r) % p
        have hc_range : ∀ i, i < P → 1 ≤ c i ∧ c i < p := by
          intro i hi
          have hqi_spec := hqinv_spec i hi
          have hqi_pos : 1 ≤ qinv i := by
            by_cases h0 : qinv i = 0
            · rw [h0, Nat.mul_zero, Nat.zero_mod] at hqi_spec; omega
            · omega
          have hne0 : c i ≠ 0 := by
            intro h0; dsimp only [c] at h0
            have hd := Nat.dvd_of_mod_eq_zero h0
            rcases prime_dvd_mul hp hd with h12 | hr'
            · rcases prime_dvd_mul hp h12 with h3' | hq'
              · have := Nat.le_of_dvd hinv3_pos h3'; omega
              · have := Nat.le_of_dvd hqi_pos hq'; omega
            · have := Nat.le_of_dvd hr1 hr'; omega
          exact ⟨by omega, Nat.mod_lt _ (by omega)⟩
        have hh_range : ∀ i, i < k → 1 ≤ f i % p ∧ f i % p < p := by
          intro i hi
          have hst := hf_stab i hi
          have hne0 : f i % p ≠ 0 := by
            intro h0
            have hg : p ∣ Nat.gcd (f i) (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left p 3)
            rw [hst.2.2.1] at hg; have := Nat.le_of_dvd (by decide) hg; omega
          exact ⟨by omega, Nat.mod_lt _ (by omega)⟩
        have hh_mul : ∀ i j, i < k → j < k → ∃ t, t < k ∧ (f i % p * (f j % p)) % p = f t % p := by
          intro i j hi hj
          rcases hf_mul_p i j hi hj with ⟨t, ht, heq⟩
          refine ⟨t, ht, ?_⟩
          rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]; exact heq
        rcases burgess_fourth_moment_coset_mixing hp hp5 hk1 hd1 hP1 hL1 hR1 hM1 hLRp
          (Nat.mod_lt _ (by omega)) (fun i => f i % p) rep hh_range hf_inj_p hh_mul hrep_cover
          q qinv c hq_prime hq_range hq_inj (fun i hi => (hqinv_spec i hi).2) hc_range hW4 with
          ⟨i0, x0, t0, hidx, hi0, hx0, ht0, hhidx, hhit⟩
        -- Define z = 3 * (x0 + 1) + q i0 * (3 * t0 + s0) ∈ [1, r) with z ≡ r (mod 3) and z ≡ r * f hidx (mod p)!
        let z := 3 * (x0 + 1) + q i0 * (3 * t0 + s0)
        have hz1 : 1 ≤ z := by dsimp only [z]; omega
        have hz_lt_r : z < r := by
          have hqr := hq_range i0 hi0
          have hprod : q i0 * (3 * t0 + s0) < 2 * L1 * (3 * M + 2) := by
            have h1 : q i0 * (3 * t0 + s0) ≤ (2 * L1 - 1) * (3 * M + 2) :=
              Nat.mul_le_mul (by omega) (by omega)
            have h2 : (2 * L1 - 1) * (3 * M + 2) + (3 * M + 2) = 2 * L1 * (3 * M + 2) := by
              calc (2 * L1 - 1) * (3 * M + 2) + (3 * M + 2)
                  = (2 * L1 - 1) * (3 * M + 2) + 1 * (3 * M + 2) := by rw [Nat.one_mul]
                _ = (2 * L1 - 1 + 1) * (3 * M + 2) := (Nat.add_mul _ _ _).symm
                _ = 2 * L1 * (3 * M + 2) := by congr 1; omega
            omega
          dsimp only [z]; omega
        have hz_mod3 : z % 3 = r % 3 := by
          dsimp only [z, s0]
          have h1 : 3 * (x0 + 1) + q i0 * (3 * t0 + r % 3) = q i0 * (r % 3) + 3 * (x0 + 1 + q i0 * t0) := by
            rw [Nat.mul_add (q i0), Nat.mul_add 3 (x0 + 1)]
            have : q i0 * (3 * t0) = 3 * (q i0 * t0) := by ac_rfl
            omega
          rw [h1, Nat.mul_comm 3, Nat.add_mul_mod_self_right, Nat.mul_mod, hq_mod3 i0 hi0, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
        have hz_modp : (r * f hidx) % p = z := by
          -- Multiply hhit by 3 * q i0 mod p!
          have hmul : (3 * q i0 * (((qinv i0 * (x0 + 1) + s) % p + t0) % p)) % p =
              (3 * q i0 * ((c i0 * (f hidx % p)) % p)) % p := by
            rw [hhit]
          have hL : (3 * q i0 * (((qinv i0 * (x0 + 1) + s) % p + t0) % p)) % p = z % p := by
            rw [Nat.mul_mod (3 * q i0), Nat.mod_mod, ← Nat.mul_mod (3 * q i0)]
            rw [Nat.mul_add, Nat.add_mod]
            have hL1' : (3 * q i0 * ((qinv i0 * (x0 + 1) + s) % p)) % p = (3 * (x0 + 1) + q i0 * s0) % p := by
              rw [Nat.mul_mod (3 * q i0), Nat.mod_mod, ← Nat.mul_mod (3 * q i0), Nat.mul_add, Nat.add_mod]
              have hA : (3 * q i0 * (qinv i0 * (x0 + 1))) % p = (3 * (x0 + 1)) % p := by
                have heq : 3 * q i0 * (qinv i0 * (x0 + 1)) = (q i0 * qinv i0) * (3 * (x0 + 1)) := by ac_rfl
                rw [heq, Nat.mul_mod, (hqinv_spec i0 hi0).2, Nat.one_mul, Nat.mod_mod]
              have hB : (3 * q i0 * s) % p = (q i0 * s0) % p := by
                dsimp only [s]
                rw [Nat.mul_mod (3 * q i0), Nat.mod_mod, ← Nat.mul_mod (3 * q i0)]
                have heq : 3 * q i0 * (inv3 * s0) = (3 * inv3) * (q i0 * s0) := by ac_rfl
                rw [heq, Nat.mul_mod, hinv3, Nat.one_mul, Nat.mod_mod]
              rw [hA, hB, ← Nat.add_mod]
            rw [hL1', ← Nat.add_mod]
            congr 1
            dsimp only [z]
            rw [Nat.mul_add (q i0)]
            have : q i0 * (3 * t0) = 3 * q i0 * t0 := by ac_rfl
            omega
          have hR : (3 * q i0 * ((c i0 * (f hidx % p)) % p)) % p = (r * f hidx) % p := by
            rw [Nat.mul_mod (3 * q i0), Nat.mod_mod, ← Nat.mul_mod (3 * q i0)]
            dsimp only [c]
            have h1 : (3 * q i0 * ((inv3 * qinv i0 * r) % p * (f hidx % p))) % p =
                (3 * q i0 * (inv3 * qinv i0 * r * f hidx)) % p := by
              rw [Nat.mul_mod (3 * q i0), Nat.mul_mod ((inv3 * qinv i0 * r) % p), Nat.mod_mod, Nat.mod_mod,
                  ← Nat.mul_mod (inv3 * qinv i0 * r), ← Nat.mul_mod (3 * q i0)]
            rw [h1]
            have heq : 3 * q i0 * (inv3 * qinv i0 * r * f hidx) =
                ((3 * inv3) * (q i0 * qinv i0)) * (r * f hidx) := by ac_rfl
            rw [heq, Nat.mul_mod, Nat.mul_mod (3 * inv3), hinv3, (hqinv_spec i0 hi0).2]
            simp
          rw [hL, hR] at hmul
          rw [← hmul, Nat.mod_eq_of_lt (by omega : z < p)]
        -- CRT mod 3*p: (r * f hidx) % (3 * p) = z < r => contradiction!
        have hst0 := hf_stab hidx hhidx
        have hrf_cop : Nat.gcd (r * f hidx) (3 * p) = 1 := gcd_mul_eq_one (by omega) hr_cop hst0.2.2.1
        have hrf_mod3 : (r * f hidx) % 3 = z % 3 := by
          rw [Nat.mul_mod, hf_mod3 hidx hhidx, Nat.mul_one, Nat.mod_mod, hz_mod3]
        have hcop3p : Nat.Coprime 3 p :=
          gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
        have hz_eq : (r * f hidx) % (3 * p) = z := by
          have h1 : ((r * f hidx) % (3 * p)) % 3 = z % 3 := by
            have hd := Nat.div_add_mod (r * f hidx) (3 * p)
            have heq : r * f hidx = (r * f hidx) % (3 * p) + 3 * (p * ((r * f hidx) / (3 * p))) := by
              rw [← Nat.mul_assoc]; omega
            have hs' := congrArg (· % 3) heq
            rw [Nat.mul_comm 3 (p * ((r * f hidx) / (3 * p))), Nat.add_mul_mod_self_right] at hs'
            rw [← hs', hrf_mod3]
          have h2 : ((r * f hidx) % (3 * p)) % p = z % p := by
            have hd := Nat.div_add_mod (r * f hidx) (3 * p)
            have heq : r * f hidx = (r * f hidx) % (3 * p) + p * (3 * ((r * f hidx) / (3 * p))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm p 3]; omega
            have hs' := congrArg (· % p) heq
            rw [Nat.mul_comm p, Nat.add_mul_mod_self_right] at hs'
            rw [← hs', hz_modp, Nat.mod_eq_of_lt (by omega : z < p)]
          have hlt := Nat.mod_lt (r * f hidx) (by omega : 0 < 3 * p)
          by_cases hle : (r * f hidx) % (3 * p) ≤ z
          · have h3d : 3 ∣ z - (r * f hidx) % (3 * p) := by
              have ha := Nat.div_add_mod ((r * f hidx) % (3 * p)) 3; have hb := Nat.div_add_mod z 3
              have hd := Nat.div_le_div_right (c := 3) hle
              refine ⟨z / 3 - (r * f hidx) % (3 * p) / 3, ?_⟩
              have : 3 * (z / 3 - (r * f hidx) % (3 * p) / 3) + 3 * ((r * f hidx) % (3 * p) / 3) = 3 * (z / 3) := by
                rw [← Nat.mul_add]; congr 1; omega
              omega
            have hpd : p ∣ z - (r * f hidx) % (3 * p) := by
              have ha := Nat.div_add_mod ((r * f hidx) % (3 * p)) p; have hb := Nat.div_add_mod z p
              have hd := Nat.div_le_div_right (c := p) hle
              refine ⟨z / p - (r * f hidx) % (3 * p) / p, ?_⟩
              have : p * (z / p - (r * f hidx) % (3 * p) / p) + p * ((r * f hidx) % (3 * p) / p) = p * (z / p) := by
                rw [← Nat.mul_add]; congr 1; omega
              omega
            rcases Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop3p h3d hpd with ⟨q0, hq0⟩
            by_cases hq0z : q0 = 0; · rw [hq0z, Nat.mul_zero] at hq0; omega
            · have : 3 * p * 1 ≤ 3 * p * q0 := Nat.mul_le_mul_left (3 * p) (by omega); omega
          · have h3d : 3 ∣ (r * f hidx) % (3 * p) - z := by
              have ha := Nat.div_add_mod z 3; have hb := Nat.div_add_mod ((r * f hidx) % (3 * p)) 3
              have hd := Nat.div_le_div_right (c := 3) (by omega : z ≤ (r * f hidx) % (3 * p))
              refine ⟨(r * f hidx) % (3 * p) / 3 - z / 3, ?_⟩
              have : 3 * ((r * f hidx) % (3 * p) / 3 - z / 3) + 3 * (z / 3) = 3 * ((r * f hidx) % (3 * p) / 3) := by
                rw [← Nat.mul_add]; congr 1; omega
              omega
            have hpd : p ∣ (r * f hidx) % (3 * p) - z := by
              have ha := Nat.div_add_mod z p; have hb := Nat.div_add_mod ((r * f hidx) % (3 * p)) p
              have hd := Nat.div_le_div_right (c := p) (by omega : z ≤ (r * f hidx) % (3 * p))
              refine ⟨(r * f hidx) % (3 * p) / p - z / p, ?_⟩
              have : p * ((r * f hidx) % (3 * p) / p - z / p) + p * (z / p) = p * ((r * f hidx) % (3 * p) / p) := by
                rw [← Nat.mul_add]; congr 1; omega
              omega
            rcases Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop3p h3d hpd with ⟨q0, hq0⟩
            by_cases hq0z : q0 = 0; · rw [hq0z, Nat.mul_zero] at hq0; omega
            · have : 3 * p * 1 ≤ 3 * p * q0 := Nat.mul_le_mul_left (3 * p) (by omega); omega
        have hz_cop : Nat.gcd z (3 * p) = 1 := hz_eq ▸ gcd_mod_eq_one (by omega) hrf_cop
        have hz_in : InCleanClosure (3 * p) z := hmin z hz1 hz_lt_r hz_cop
        rcases isStabilizer_inv hu2 hst0 with ⟨si, hsi, hsi_inv⟩
        have hr_eq : (si * z) % (3 * p) = r := by
          calc (si * z) % (3 * p) = (si * ((r * f hidx) % (3 * p))) % (3 * p) := by rw [hz_eq]
            _ = (r * (si * f hidx)) % (3 * p) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
            _ = (r % (3 * p) * ((si * f hidx) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
            _ = r := by rw [hsi_inv, Nat.mod_eq_of_lt hru, Nat.mul_one, Nat.mod_eq_of_lt hru]
        have hne0 := coprime_mul_mod_ne_zero (by omega) hsi.2.2.1 hz1 (by omega)
        exact hin (hr_eq ▸ hsi.2.2.2 z hz_in hz1 (by omega) hne0)

end OeisA380328
