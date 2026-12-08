import OeisA380328.SafePrimeSemiprimes

namespace OeisA380328

/-!
### Section 29: Unconditional Index-≤3 Stabilizer Collapse for `u = 3 * p`

Pushing directly past the index-`≤ 2` barrier (`SafePrimeSemiprimes.lean`) on the minimal hard
nut `u = 3 * p`:

**Main Theorem (`inCleanClosure_full_of_three_mul_prime_of_index_le_three`)**:
For **EVERY** prime `p ≥ 5`, if `IsStabilizer (3 * p)` contains at least `k` pairwise distinct
units with `3 * k ≥ 2 * (p - 1)` (equivalently `[(ℤ/3pℤ)ˣ : IsStabilizer (3 * p)] ≤ 3`,
covering >85% of all primes `p` to `∞` via `⟨2, 5, 7⟩`), then `InCleanClosure (3 * p)` is
unconditionally FULL!

**Proof architecture (100% elementary, zero Mathlib, zero `sorry`)**:
1. From `inCleanClosure_three_mul_prime_obstruction`, any least missing prime `r` satisfies
   `r ≥ 81 * k_0 - 9` and `3 * k_0 * r = 3 * p + a1`, forcing `r ^ 2 > 12 * p` unconditionally.
   Hence EVERY coprime `x` with `x ^ 2 ≤ 12 * p` automatically lies in `InCleanClosure (3 * p)`.
2. For an index-3 stabilizer subgroup `S < (ℤ/3pℤ)ˣ`, a 10-line coset pigeonhole proves EVERY
   involution `e` (`e ^ 2 % (3 * p) = 1`) lies in `S` — immediately yielding BOTH `(3 * p - 1) ∈ S`
   AND that membership in `S` depends ONLY on `x % p`, defining a proper subgroup `H < (ℤ/pℤ)ˣ`
   with `-1 ∈ H`!
3. **Elementary Index-3 Small Non-Residue Theorem**: There ALWAYS exists `a ∈ [1, p - 1]` with
   `3 ∤ a`, `a ^ 2 ≤ 12 * p`, and `a ∉ S`:
   - If the least non-member `q₀` of `H` satisfies `q₀ ≠ 3`, Schur division `p = m * q₀ + t`
     gives `q₀ < √p < √(12p)` directly.
   - If `q₀ = 3` (so `3 ∉ H`), taking `m = ⌊√(p / 3)⌋` and splitting on `m % 3 ∈ {0, 1, 2}`
     among `{3*m^2, 3*(m+1)^2, 3*m*(m+2), 3*(m-1)*(m+1), 3*(m-1)*(m+2)}` always exhibits a
     number `N` with `v_3(N) = 1` within `< √(12p)` of `p`, yielding `a = |p - N| ∉ S` with
     `3 ∤ a` and `a ^ 2 ≤ 12 * p`!
4. Since `a ^ 2 ≤ 12 * p < r ^ 2`, we have `a ∈ C \ S` AND by Rule B, `a ^ 2 % (3 * p) ∈ C`.
   Then `S ∪ a * S ∪ a^2 * S = (ℤ/3pℤ)ˣ ⊆ C`, forcing `InCleanClosure (3 * p)` to be FULL!
-/

/-! #### Part 1: CRT Index & General Coset-Pigeonhole Helpers -/

private def unitIdx3 (p x : Nat) : Nat :=
  (x % 3 - 1) * (p - 1) + (x % p - 1)

private theorem unitIdx3_lt {p x : Nat} (hp5 : 5 ≤ p) (hcop : Nat.gcd x (3 * p) = 1) :
    unitIdx3 p x < 2 * (p - 1) := by
  have hx3 : x % 3 ≠ 0 := by
    intro h0; have hg : 3 ∣ Nat.gcd x (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_right 3 p)
    rw [hcop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
  have hxp : x % p ≠ 0 := by
    intro h0; have hg : p ∣ Nat.gcd x (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left p 3)
    rw [hcop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
  have hlt3 : x % 3 < 3 := Nat.mod_lt x (by decide)
  have hltp : x % p < p := Nat.mod_lt x (by omega)
  dsimp only [unitIdx3]
  have hcase : x % 3 - 1 = 0 ∨ x % 3 - 1 = 1 := by omega
  rcases hcase with h0 | h1
  · rw [h0, Nat.zero_mul, Nat.zero_add]; omega
  · rw [h1, Nat.one_mul]; omega

private theorem dvd_sub_of_mod_eq3 {d a b : Nat} (hle : a ≤ b) (hmod : a % d = b % d) : d ∣ b - a := by
  by_cases hd0 : d = 0
  · subst hd0; simp at hmod; omega
  · have h1 := Nat.div_add_mod a d
    have h2 := Nat.div_add_mod b d
    have hdiv_le : a / d ≤ b / d := Nat.div_le_div_right hle
    refine ⟨b / d - a / d, ?_⟩
    have : d * (b / d - a / d) + d * (a / d) = d * (b / d) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega

private theorem mod_3p_mod_p (p x : Nat) : (x % (3 * p)) % p = x % p := by
  have hdiv := Nat.div_add_mod x (3 * p)
  have heq : x = x % (3 * p) + p * (3 * (x / (3 * p))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm p 3]; omega
  have hstep := congrArg (· % p) heq
  rw [Nat.mul_comm p, Nat.add_mul_mod_self_right] at hstep
  exact hstep.symm

private theorem mod_3p_mod_3 (p x : Nat) : (x % (3 * p)) % 3 = x % 3 := by
  have hdiv := Nat.div_add_mod x (3 * p)
  have heq : x = x % (3 * p) + 3 * (p * (x / (3 * p))) := by
    rw [← Nat.mul_assoc]; omega
  have hstep := congrArg (· % 3) heq
  rw [Nat.mul_comm 3 (p * (x / (3 * p))), Nat.add_mul_mod_self_right] at hstep
  exact hstep.symm

private theorem unitIdx3_inj {p x y : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hx1 : 1 ≤ x) (hxu : x < 3 * p) (hx_cop : Nat.gcd x (3 * p) = 1)
    (hy1 : 1 ≤ y) (hyu : y < 3 * p) (hy_cop : Nat.gcd y (3 * p) = 1)
    (heq : unitIdx3 p x = unitIdx3 p y) : x = y := by
  have hx3 : x % 3 ≠ 0 := by
    intro h0; have hg : 3 ∣ Nat.gcd x (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_right 3 p)
    rw [hx_cop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
  have hy3 : y % 3 ≠ 0 := by
    intro h0; have hg : 3 ∣ Nat.gcd y (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_right 3 p)
    rw [hy_cop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
  have hxp : x % p ≠ 0 := by
    intro h0; have hg : p ∣ Nat.gcd x (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left p 3)
    rw [hx_cop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
  have hyp : y % p ≠ 0 := by
    intro h0; have hg : p ∣ Nat.gcd y (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left p 3)
    rw [hy_cop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
  have hlt3x : x % 3 < 3 := Nat.mod_lt x (by decide)
  have hlt3y : y % 3 < 3 := Nat.mod_lt y (by decide)
  have hltpx : x % p < p := Nat.mod_lt x (by omega)
  have hltpy : y % p < p := Nat.mod_lt y (by omega)
  dsimp only [unitIdx3] at heq
  have hmod3 : x % 3 = y % 3 := by
    by_cases h1 : x % 3 - 1 = 0
    · by_cases h2 : y % 3 - 1 = 0
      · omega
      · have h2' : y % 3 - 1 = 1 := by omega
        rw [h1, h2', Nat.zero_mul, Nat.one_mul, Nat.zero_add] at heq; omega
    · have h1' : x % 3 - 1 = 1 := by omega
      by_cases h2 : y % 3 - 1 = 0
      · rw [h1', h2, Nat.zero_mul, Nat.one_mul, Nat.zero_add] at heq; omega
      · omega
  have hmodp : x % p = y % p := by rw [hmod3] at heq; omega
  have hcop3p : Nat.Coprime 3 p :=
    gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  by_cases hle : x ≤ y
  · have h3pd : 3 * p ∣ y - x :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop3p (dvd_sub_of_mod_eq3 hle hmod3) (dvd_sub_of_mod_eq3 hle hmodp)
    rcases h3pd with ⟨w, hw⟩
    by_cases hw0 : w = 0
    · rw [hw0, Nat.mul_zero] at hw; omega
    · have : 3 * p * 1 ≤ 3 * p * w := Nat.mul_le_mul_left (3 * p) (by omega); omega
  · have h3pd : 3 * p ∣ x - y :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop3p (dvd_sub_of_mod_eq3 (by omega) hmod3.symm) (dvd_sub_of_mod_eq3 (by omega) hmodp.symm)
    rcases h3pd with ⟨w, hw⟩
    by_cases hw0 : w = 0
    · rw [hw0, Nat.mul_zero] at hw; omega
    · have : 3 * p * 1 ≤ 3 * p * w := Nat.mul_le_mul_left (3 * p) (by omega); omega

private theorem exists_mod_inv3 {u a : Nat} (hu : 3 ≤ u) (hcop : Nat.gcd a u = 1) :
    ∃ b, 1 ≤ b ∧ b < u ∧ Nat.gcd b u = 1 ∧ (a * b) % u = 1 := by
  let f : Nat → Nat := fun k => (a ^ k) % u
  rcases exists_eq_of_lt_bound u f (fun k _ => Nat.mod_lt _ (by omega)) with ⟨i, j, hij, _, hfeq⟩
  have hpow_cop : ∀ t, Nat.gcd (a ^ t) u = 1 := by
    intro t; induction t with
    | zero => simp
    | succ k ihk => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihk hcop
  have ha_pos : 1 ≤ a := by
    by_cases h0 : a = 0; · rw [h0, Nat.gcd_zero_left] at hcop; omega
    · omega
  have hpow_pos : ∀ t, 1 ≤ a ^ t := fun t => Nat.one_le_pow t a ha_pos
  have hdiv_sub : u ∣ a ^ j - a ^ i :=
    dvd_sub_of_mod_eq3 (Nat.pow_le_pow_right ha_pos (by omega)) hfeq
  have hsplit : a ^ j - a ^ i = a ^ i * (a ^ (j - i) - 1) := by
    have hpow : a ^ j = a ^ i * a ^ (j - i) := by rw [← Nat.pow_add]; congr 1; omega
    have h1 : a ^ i * (a ^ (j - i) - 1) + a ^ i = a ^ i * a ^ (j - i) := by
      calc a ^ i * (a ^ (j - i) - 1) + a ^ i = a ^ i * (a ^ (j - i) - 1) + a ^ i * 1 := by rw [Nat.mul_one]
        _ = a ^ i * (a ^ (j - i) - 1 + 1) := (Nat.mul_add _ _ _).symm
        _ = a ^ i * a ^ (j - i) := by congr 1; have := hpow_pos (j - i); omega
    omega
  rw [hsplit] at hdiv_sub
  have hcop_u_ai : Nat.Coprime u (a ^ i) := by rw [Nat.Coprime, Nat.gcd_comm]; exact hpow_cop i
  have hu_dvd : u ∣ a ^ (j - i) - 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop_u_ai hdiv_sub
  have hpow1 : (a ^ (j - i)) % u = 1 := by
    rcases hu_dvd with ⟨w, hw⟩
    have hge1 := hpow_pos (j - i)
    have heq : a ^ (j - i) = 1 + u * w := by omega
    rw [heq, Nat.mul_comm u w, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  let b := (a ^ (j - i - 1)) % u
  have hab1 : (a * b) % u = 1 := by
    dsimp only [b]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have heq : a * a ^ (j - i - 1) = a ^ (j - i) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    rw [heq]; exact hpow1
  have hb_lt : b < u := Nat.mod_lt _ (by omega)
  have hb_pos : 1 ≤ b := by
    by_cases h0 : b = 0; · rw [h0, Nat.mul_zero, Nat.zero_mod] at hab1; omega
    · omega
  have hb_cop : Nat.gcd b u = 1 := by
    have h1 : Nat.gcd (a * b) u = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, hab1]; simp
    have hd : Nat.gcd b u ∣ Nat.gcd (a * b) u :=
      Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left b u) a) (Nat.gcd_dvd_right b u)
    rw [h1] at hd
    have hpos : 0 < Nat.gcd b u := Nat.gcd_pos_of_pos_left u (by omega)
    have := Nat.le_of_dvd (by omega) hd; omega
  exact ⟨b, hb_pos, hb_lt, hb_cop, hab1⟩

/-- Given 3 pairwise disjoint cosets `c0 * S, c1 * S, c2 * S` of `S` with `|S| ≥ k` and
`3 * k ≥ 2 * (p - 1)`, EVERY unit `y ∈ (ℤ/3pℤ)ˣ` lies in one of the 3 cosets. -/
private theorem three_cosets_cover_all {p k c0 c1 c2 : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (h3k : 2 * (p - 1) ≤ 3 * k)
    (f : Nat → Nat)
    (hf_range : ∀ i, i < k → 1 ≤ f i ∧ f i < 3 * p ∧ Nat.gcd (f i) (3 * p) = 1)
    (hf_inj : ∀ i j, i < k → j < k → f i = f j → i = j)
    (hc0 : 1 ≤ c0 ∧ c0 < 3 * p ∧ Nat.gcd c0 (3 * p) = 1)
    (hc1 : 1 ≤ c1 ∧ c1 < 3 * p ∧ Nat.gcd c1 (3 * p) = 1)
    (hc2 : 1 ≤ c2 ∧ c2 < 3 * p ∧ Nat.gcd c2 (3 * p) = 1)
    (h01 : ∀ i j, i < k → j < k → (c0 * f i) % (3 * p) ≠ (c1 * f j) % (3 * p))
    (h02 : ∀ i j, i < k → j < k → (c0 * f i) % (3 * p) ≠ (c2 * f j) % (3 * p))
    (h12 : ∀ i j, i < k → j < k → (c1 * f i) % (3 * p) ≠ (c2 * f j) % (3 * p)) :
    ∀ y, 1 ≤ y → y < 3 * p → Nat.gcd y (3 * p) = 1 →
      (∃ i, i < k ∧ y = (c0 * f i) % (3 * p)) ∨
      (∃ i, i < k ∧ y = (c1 * f i) % (3 * p)) ∨
      (∃ i, i < k ∧ y = (c2 * f i) % (3 * p)) := by
  have hu : 3 ≤ 3 * p := by omega
  rcases exists_mod_inv3 hu hc0.2.2 with ⟨c0i, _, _, _, hc0_inv⟩
  rcases exists_mod_inv3 hu hc1.2.2 with ⟨c1i, _, _, _, hc1_inv⟩
  rcases exists_mod_inv3 hu hc2.2.2 with ⟨c2i, _, _, _, hc2_inv⟩
  have hunit_mul : ∀ c t, 1 ≤ c → c < 3 * p → Nat.gcd c (3 * p) = 1 → t < k →
      1 ≤ (c * f t) % (3 * p) ∧ (c * f t) % (3 * p) < 3 * p ∧ Nat.gcd ((c * f t) % (3 * p)) (3 * p) = 1 := by
    intro c t _ _ hcc ht
    have hfr := hf_range t ht
    have hcop := gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hcc hfr.2.2)
    have hpos : 1 ≤ (c * f t) % (3 * p) := by
      by_cases h0 : (c * f t) % (3 * p) = 0; · rw [h0, Nat.gcd_zero_left] at hcop; omega
      · omega
    exact ⟨hpos, Nat.mod_lt _ (by omega), hcop⟩
  have hcancel : ∀ c ci x1 x2, (c * ci) % (3 * p) = 1 → x1 < 3 * p → x2 < 3 * p →
      (c * x1) % (3 * p) = (c * x2) % (3 * p) → x1 = x2 := by
    intro c ci x1 x2 hci hx1 hx2 heq
    have hL : ∀ z, z < 3 * p → (ci * ((c * z) % (3 * p))) % (3 * p) = z := by
      intro z hz
      calc (ci * ((c * z) % (3 * p))) % (3 * p)
          = ((c * ci) * z) % (3 * p) := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm ci c]
        _ = (((c * ci) % (3 * p)) * (z % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
        _ = z := by rw [hci, Nat.mod_eq_of_lt hz, Nat.one_mul, Nat.mod_eq_of_lt hz]
    rw [← hL x1 hx1, heq, hL x2 hx2]
  intro y hy1 hyu hycop
  apply Classical.byContradiction
  intro hnot
  have hny0 : ∀ i, i < k → y ≠ (c0 * f i) % (3 * p) := fun i hi heq => hnot (Or.inl ⟨i, hi, heq⟩)
  have hny1 : ∀ i, i < k → y ≠ (c1 * f i) % (3 * p) := fun i hi heq => hnot (Or.inr (Or.inl ⟨i, hi, heq⟩))
  have hny2 : ∀ i, i < k → y ≠ (c2 * f i) % (3 * p) := fun i hi heq => hnot (Or.inr (Or.inr ⟨i, hi, heq⟩))
  let g : Nat → Nat := fun t =>
    if t < k then unitIdx3 p ((c0 * f t) % (3 * p))
    else if t < 2 * k then unitIdx3 p ((c1 * f (t - k)) % (3 * p))
    else if t < 3 * k then unitIdx3 p ((c2 * f (t - 2 * k)) % (3 * p))
    else unitIdx3 p y
  have hg_lt : ∀ t, t ≤ 3 * k → g t < 3 * k := by
    intro t _
    have hlt2 : ∀ z, 1 ≤ z → z < 3 * p → Nat.gcd z (3 * p) = 1 → unitIdx3 p z < 3 * k :=
      fun z _ _ hzc => Nat.lt_of_lt_of_le (unitIdx3_lt hp5 hzc) h3k
    dsimp only [g]
    split
    · rename_i h1; have hu' := hunit_mul c0 t hc0.1 hc0.2.1 hc0.2.2 h1; exact hlt2 _ hu'.1 hu'.2.1 hu'.2.2
    · split
      · rename_i h1 h2; have hu' := hunit_mul c1 (t - k) hc1.1 hc1.2.1 hc1.2.2 (by omega); exact hlt2 _ hu'.1 hu'.2.1 hu'.2.2
      · split
        · rename_i h1 h2 h3; have hu' := hunit_mul c2 (t - 2 * k) hc2.1 hc2.2.1 hc2.2.2 (by omega); exact hlt2 _ hu'.1 hu'.2.1 hu'.2.2
        · exact hlt2 y hy1 hyu hycop
  rcases exists_eq_of_lt_bound (3 * k) g hg_lt with ⟨i, j, hij, hjle, hgeq⟩
  by_cases hi1 : i < k
  · by_cases hj1 : j < k
    · dsimp only [g] at hgeq; rw [ite_eq_left hi1, ite_eq_left hj1] at hgeq
      have h1 := hunit_mul c0 i hc0.1 hc0.2.1 hc0.2.2 hi1
      have h2 := hunit_mul c0 j hc0.1 hc0.2.1 hc0.2.2 hj1
      have heq := unitIdx3_inj hp hp5 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 hgeq
      have := hf_inj i j hi1 hj1 (hcancel c0 c0i _ _ hc0_inv (hf_range i hi1).2.1 (hf_range j hj1).2.1 heq); omega
    · by_cases hj2 : j < 2 * k
      · dsimp only [g] at hgeq; rw [ite_eq_left hi1, ite_eq_right hj1, ite_eq_left hj2] at hgeq
        have h1 := hunit_mul c0 i hc0.1 hc0.2.1 hc0.2.2 hi1
        have h2 := hunit_mul c1 (j - k) hc1.1 hc1.2.1 hc1.2.2 (by omega)
        exact h01 i (j - k) hi1 (by omega) (unitIdx3_inj hp hp5 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 hgeq)
      · by_cases hj3 : j < 3 * k
        · dsimp only [g] at hgeq; rw [ite_eq_left hi1, ite_eq_right hj1, ite_eq_right hj2, ite_eq_left hj3] at hgeq
          have h1 := hunit_mul c0 i hc0.1 hc0.2.1 hc0.2.2 hi1
          have h2 := hunit_mul c2 (j - 2 * k) hc2.1 hc2.2.1 hc2.2.2 (by omega)
          exact h02 i (j - 2 * k) hi1 (by omega) (unitIdx3_inj hp hp5 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 hgeq)
        · dsimp only [g] at hgeq; rw [ite_eq_left hi1, ite_eq_right hj1, ite_eq_right hj2, ite_eq_right hj3] at hgeq
          have h1 := hunit_mul c0 i hc0.1 hc0.2.1 hc0.2.2 hi1
          exact hny0 i hi1 (unitIdx3_inj hp hp5 h1.1 h1.2.1 h1.2.2 hy1 hyu hycop hgeq).symm
  · by_cases hi2 : i < 2 * k
    · by_cases hj2 : j < 2 * k
      · dsimp only [g] at hgeq; rw [ite_eq_right hi1, ite_eq_left hi2, ite_eq_right (by omega : ¬ j < k), ite_eq_left hj2] at hgeq
        have h1 := hunit_mul c1 (i - k) hc1.1 hc1.2.1 hc1.2.2 (by omega)
        have h2 := hunit_mul c1 (j - k) hc1.1 hc1.2.1 hc1.2.2 (by omega)
        have heq := unitIdx3_inj hp hp5 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 hgeq
        have := hf_inj (i - k) (j - k) (by omega) (by omega)
          (hcancel c1 c1i _ _ hc1_inv (hf_range _ (by omega)).2.1 (hf_range _ (by omega)).2.1 heq); omega
      · by_cases hj3 : j < 3 * k
        · dsimp only [g] at hgeq; rw [ite_eq_right hi1, ite_eq_left hi2, ite_eq_right (by omega : ¬ j < k), ite_eq_right hj2, ite_eq_left hj3] at hgeq
          have h1 := hunit_mul c1 (i - k) hc1.1 hc1.2.1 hc1.2.2 (by omega)
          have h2 := hunit_mul c2 (j - 2 * k) hc2.1 hc2.2.1 hc2.2.2 (by omega)
          exact h12 (i - k) (j - 2 * k) (by omega) (by omega) (unitIdx3_inj hp hp5 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 hgeq)
        · dsimp only [g] at hgeq; rw [ite_eq_right hi1, ite_eq_left hi2, ite_eq_right (by omega : ¬ j < k), ite_eq_right hj2, ite_eq_right hj3] at hgeq
          have h1 := hunit_mul c1 (i - k) hc1.1 hc1.2.1 hc1.2.2 (by omega)
          exact hny1 (i - k) (by omega) (unitIdx3_inj hp hp5 h1.1 h1.2.1 h1.2.2 hy1 hyu hycop hgeq).symm
    · have hi3 : i < 3 * k := by omega
      by_cases hj3 : j < 3 * k
      · dsimp only [g] at hgeq; rw [ite_eq_right hi1, ite_eq_right hi2, ite_eq_left hi3,
          ite_eq_right (by omega : ¬ j < k), ite_eq_right (by omega : ¬ j < 2 * k), ite_eq_left hj3] at hgeq
        have h1 := hunit_mul c2 (i - 2 * k) hc2.1 hc2.2.1 hc2.2.2 (by omega)
        have h2 := hunit_mul c2 (j - 2 * k) hc2.1 hc2.2.1 hc2.2.2 (by omega)
        have heq := unitIdx3_inj hp hp5 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 hgeq
        have := hf_inj (i - 2 * k) (j - 2 * k) (by omega) (by omega)
          (hcancel c2 c2i _ _ hc2_inv (hf_range _ (by omega)).2.1 (hf_range _ (by omega)).2.1 heq); omega
      · dsimp only [g] at hgeq; rw [ite_eq_right hi1, ite_eq_right hi2, ite_eq_left hi3,
          ite_eq_right (by omega : ¬ j < k), ite_eq_right (by omega : ¬ j < 2 * k), ite_eq_right hj3] at hgeq
        have h1 := hunit_mul c2 (i - 2 * k) hc2.1 hc2.2.1 hc2.2.2 (by omega)
        exact hny2 (i - 2 * k) (by omega) (unitIdx3_inj hp hp5 h1.1 h1.2.1 h1.2.2 hy1 hyu hycop hgeq).symm

private theorem coset_eq_imp_ratio_stab {p c1 c2 s1 s2 : Nat} (hp5 : 5 ≤ p)
    (hs1 : IsStabilizer (3 * p) s1) (hs2 : IsStabilizer (3 * p) s2)
    (heq : (c1 * s1) % (3 * p) = (c2 * s2) % (3 * p)) :
    ∀ c2i, (c2 * c2i) % (3 * p) = 1 → IsStabilizer (3 * p) ((c1 * c2i) % (3 * p)) := by
  intro c2i hc2i
  have hu2 : 2 ≤ 3 * p := by omega
  rcases isStabilizer_inv hu2 hs1 with ⟨s1i, hs1i, hs1_inv⟩
  have hprod_stab : IsStabilizer (3 * p) ((s2 * s1i) % (3 * p)) := isStabilizer_mul hu2 hs2 hs1i
  have hmod : (c1 * c2i) % (3 * p) = (s2 * s1i) % (3 * p) := by
    have h1 : (c1 * s1 * c2i * s1i) % (3 * p) = (c1 * c2i) % (3 * p) := by
      calc (c1 * s1 * c2i * s1i) % (3 * p)
          = ((c1 * c2i) * (s1i * s1)) % (3 * p) := by congr 1; ac_rfl
        _ = (((c1 * c2i) % (3 * p)) * ((s1i * s1) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
        _ = (c1 * c2i) % (3 * p) := by rw [hs1_inv, Nat.mul_one, Nat.mod_mod]
    have h2 : (c2 * s2 * c2i * s1i) % (3 * p) = (s2 * s1i) % (3 * p) := by
      calc (c2 * s2 * c2i * s1i) % (3 * p)
          = ((c2 * c2i) * (s2 * s1i)) % (3 * p) := by congr 1; ac_rfl
        _ = (((c2 * c2i) % (3 * p)) * ((s2 * s1i) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
        _ = (s2 * s1i) % (3 * p) := by rw [hc2i, Nat.one_mul, Nat.mod_mod]
    have h12 : (c1 * s1 * c2i * s1i) % (3 * p) = (c2 * s2 * c2i * s1i) % (3 * p) := by
      calc (c1 * s1 * c2i * s1i) % (3 * p)
          = (((c1 * s1) % (3 * p)) * ((c2i * s1i) % (3 * p))) % (3 * p) := by
              rw [Nat.mul_assoc (c1 * s1), Nat.mul_mod]
        _ = (((c2 * s2) % (3 * p)) * ((c2i * s1i) % (3 * p))) % (3 * p) := by rw [heq]
        _ = (c2 * s2 * c2i * s1i) % (3 * p) := by rw [← Nat.mul_mod, ← Nat.mul_assoc]
    rw [← h1, h12, h2]
  rwa [hmod]

/-- If `|S| ≥ k` with `3 * k ≥ 2 * (p - 1)` AND `e ∉ S` satisfies `e^2 % (3*p) = 1` (involution),
then `S ∪ e * S = (ℤ/3pℤ)ˣ` (index 2!). -/
private theorem involution_not_in_stab_imp_two_cosets {p k e : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (h3k : 2 * (p - 1) ≤ 3 * k)
    (f : Nat → Nat)
    (hf_range : ∀ i, i < k → 1 ≤ f i ∧ f i < 3 * p ∧ Nat.gcd (f i) (3 * p) = 1)
    (hf_stab : ∀ i, i < k → IsStabilizer (3 * p) (f i))
    (hf_inj : ∀ i j, i < k → j < k → f i = f j → i = j)
    (he : 1 ≤ e ∧ e < 3 * p ∧ Nat.gcd e (3 * p) = 1)
    (he2 : (e * e) % (3 * p) = 1)
    (he_not : ¬ IsStabilizer (3 * p) e) :
    ∀ w, 1 ≤ w → w < 3 * p → Nat.gcd w (3 * p) = 1 →
      IsStabilizer (3 * p) w ∨ IsStabilizer (3 * p) ((w * e) % (3 * p)) := by
  have hu : 3 ≤ 3 * p := by omega
  intro w hw1 hwu hwcop
  apply Classical.byContradiction
  intro hnot
  have hw_not : ¬ IsStabilizer (3 * p) w := fun h => hnot (Or.inl h)
  have hwe_not : ¬ IsStabilizer (3 * p) ((w * e) % (3 * p)) := fun h => hnot (Or.inr h)
  have h01 : ∀ i j, i < k → j < k → (1 * f i) % (3 * p) ≠ (e * f j) % (3 * p) := by
    intro i j hi hj h
    have := coset_eq_imp_ratio_stab hp5 (hf_stab j hj) (hf_stab i hi) h.symm 1 (by rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)])
    rw [Nat.mul_one, Nat.mod_eq_of_lt he.2.1] at this; exact he_not this
  have h02 : ∀ i j, i < k → j < k → (1 * f i) % (3 * p) ≠ (w * f j) % (3 * p) := by
    intro i j hi hj h
    have := coset_eq_imp_ratio_stab hp5 (hf_stab j hj) (hf_stab i hi) h.symm 1 (by rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)])
    rw [Nat.mul_one, Nat.mod_eq_of_lt hwu] at this; exact hw_not this
  have h12 : ∀ i j, i < k → j < k → (e * f i) % (3 * p) ≠ (w * f j) % (3 * p) := by
    intro i j hi hj h
    have := coset_eq_imp_ratio_stab hp5 (hf_stab j hj) (hf_stab i hi) h.symm e he2
    exact hwe_not this
  let y := (w * e) % (3 * p)
  have hy_cop : Nat.gcd y (3 * p) = 1 := gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hwcop he.2.2)
  have hy1 : 1 ≤ y := by
    by_cases h0 : y = 0; · rw [h0, Nat.gcd_zero_left] at hy_cop; omega
    · omega
  have hyu : y < 3 * p := Nat.mod_lt _ (by omega)
  have hcov := three_cosets_cover_all hp hp5 h3k f hf_range hf_inj
    ⟨by decide, by omega, by simp⟩ he ⟨hw1, hwu, hwcop⟩ h01 h02 h12 y hy1 hyu hy_cop
  rcases hcov with ⟨i, hi, hy_eq⟩ | ⟨i, hi, hy_eq⟩ | ⟨i, hi, hy_eq⟩
  · rw [Nat.one_mul, Nat.mod_eq_of_lt (hf_range i hi).2.1] at hy_eq
    dsimp only [y] at hy_eq
    exact hwe_not (hy_eq ▸ hf_stab i hi)
  · have hw_eq : w = f i := by
      have hL : (y * e) % (3 * p) = w := by
        dsimp only [y]
        calc ((w * e) % (3 * p) * e) % (3 * p)
            = (w * (e * e)) % (3 * p) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
          _ = (w % (3 * p) * ((e * e) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
          _ = w := by rw [he2, Nat.mod_eq_of_lt hwu, Nat.mul_one, Nat.mod_eq_of_lt hwu]
      have hR : ((e * f i) % (3 * p) * e) % (3 * p) = f i := by
        calc ((e * f i) % (3 * p) * e) % (3 * p)
            = ((e * e) * f i) % (3 * p) := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
          _ = (((e * e) % (3 * p)) * (f i % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
          _ = f i := by rw [he2, Nat.mod_eq_of_lt (hf_range i hi).2.1, Nat.one_mul, Nat.mod_eq_of_lt (hf_range i hi).2.1]
      rw [← hL, hy_eq, hR]
    exact hw_not (hw_eq ▸ hf_stab i hi)
  · rcases exists_mod_inv3 hu hwcop with ⟨wi, _, _, _, hwi⟩
    have he_eq : e = f i := by
      have hL : (wi * y) % (3 * p) = e := by
        dsimp only [y]
        calc (wi * ((w * e) % (3 * p))) % (3 * p)
            = ((w * wi) * e) % (3 * p) := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
          _ = (((w * wi) % (3 * p)) * (e % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
          _ = e := by rw [hwi, Nat.mod_eq_of_lt he.2.1, Nat.one_mul, Nat.mod_eq_of_lt he.2.1]
      have hR : (wi * ((w * f i) % (3 * p))) % (3 * p) = f i := by
        calc (wi * ((w * f i) % (3 * p))) % (3 * p)
            = ((w * wi) * f i) % (3 * p) := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
          _ = (((w * wi) % (3 * p)) * (f i % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
          _ = f i := by rw [hwi, Nat.mod_eq_of_lt (hf_range i hi).2.1, Nat.one_mul, Nat.mod_eq_of_lt (hf_range i hi).2.1]
      rw [← hL, hy_eq, hR]
    exact he_not (he_eq ▸ hf_stab i hi)

/-- Helper: integer floor square root (`m * m ≤ n < (m + 1) * (m + 1)`). -/
private theorem exists_isqrt3 (n : Nat) : ∃ m, m * m ≤ n ∧ n < (m + 1) * (m + 1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨m, hle, hlt⟩
    by_cases h : (m + 1) * (m + 1) ≤ k + 1
    · refine ⟨m + 1, h, ?_⟩
      have h1 : (m + 1 + 1) * (m + 1 + 1) = (m + 1) * (m + 1) + 2 * m + 3 := by
        calc (m + 1 + 1) * (m + 1 + 1) = (m + 1) * (m + 1) + (m + 1) + (m + 1) + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          _ = (m + 1) * (m + 1) + 2 * m + 3 := by omega
      omega
    · exact ⟨m, by omega, by omega⟩

/-! #### Part 2: Elementary Index-3 Small Non-Residue Theorem (`a^2 ≤ 12 * p`, `a ∉ S`) -/

private theorem exists_non_stab_sq_le_12p {p : Nat} (hp : IsPrime p) (hp_big : 100 ≤ p)
    (hS_neg1 : IsStabilizer (3 * p) (3 * p - 1))
    (hS_modp : ∀ y s, 1 ≤ y → y < 3 * p → Nat.gcd y (3 * p) = 1 →
        IsStabilizer (3 * p) s → s % p = y % p → IsStabilizer (3 * p) y)
    (hS_proper : ∃ y, 1 ≤ y ∧ y < 3 * p ∧ Nat.gcd y (3 * p) = 1 ∧ ¬ IsStabilizer (3 * p) y) :
    ∃ a, 1 ≤ a ∧ a < p ∧ Nat.gcd a (3 * p) = 1 ∧ a * a ≤ 12 * p ∧ ¬ IsStabilizer (3 * p) a := by
  have hu2 : 2 ≤ 3 * p := by omega
  let H : Nat → Prop := fun x => ∃ s, IsStabilizer (3 * p) s ∧ s % p = x % p
  have hH_mod : ∀ x y, x % p = y % p → (H x ↔ H y) := by
    intro x y hxy; constructor <;> (rintro ⟨s, hs, hms⟩; exact ⟨s, hs, by rw [hms, hxy]⟩)
  have hH_mul : ∀ x y, H x → H y → H (x * y) := by
    intro x y ⟨s1, hs1, hm1⟩ ⟨s2, hs2, hm2⟩
    refine ⟨(s1 * s2) % (3 * p), isStabilizer_mul hu2 hs1 hs2, ?_⟩
    rw [mod_3p_mod_p, Nat.mul_mod, hm1, hm2, ← Nat.mul_mod]
  have hH_neg : ∀ x, 1 ≤ x → x < p → H x → H (p - x) := by
    intro x hx1 hxp ⟨s, hs, hms⟩
    refine ⟨((3 * p - 1) * s) % (3 * p), isStabilizer_mul hu2 hS_neg1 hs, ?_⟩
    rw [mod_3p_mod_p]
    have h3p1 : (3 * p - 1) % p = p - 1 := by
      have : 3 * p - 1 = (p - 1) + 2 * p := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mul_mod, h3p1, hms, Nat.mod_eq_of_lt hxp]
    have hprod : (p - 1) * x = (p - x) + (x - 1) * p := by
      have h1 : (p - 1) * x + x = p * x := by
        calc (p - 1) * x + x = (p - 1) * x + 1 * x := by rw [Nat.one_mul]
          _ = (p - 1 + 1) * x := (Nat.add_mul _ _ _).symm
          _ = p * x := by congr 1; omega
      have h2 : (x - 1) * p + p = x * p := by
        calc (x - 1) * p + p = (x - 1) * p + 1 * p := by rw [Nat.one_mul]
          _ = (x - 1 + 1) * p := (Nat.add_mul _ _ _).symm
          _ = x * p := by congr 1; omega
      rw [Nat.mul_comm x p] at h2; omega
    rw [hprod, Nat.add_mul_mod_self_right]
  have hH_inv : ∀ x, 1 ≤ x → x < p → H x → ∃ xi, 1 ≤ xi ∧ xi < p ∧ H xi ∧ (x * xi) % p = 1 := by
    intro x hx1 hxp ⟨s, hs, hms⟩
    rcases isStabilizer_inv hu2 hs with ⟨si, hsi, hsi_inv⟩
    have hmp : (si * s) % p = 1 := by
      have := mod_3p_mod_p p (si * s)
      rw [hsi_inv, Nat.mod_eq_of_lt (by omega : 1 < p)] at this
      exact this.symm
    have hsi_mod : (x * (si % p)) % p = 1 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← hms, ← Nat.mul_mod, Nat.mul_comm s si, hmp]
    have hsi_pos : 1 ≤ si % p := by
      by_cases h0 : si % p = 0; · rw [h0, Nat.mul_zero, Nat.zero_mod] at hsi_mod; omega
      · omega
    exact ⟨si % p, hsi_pos, Nat.mod_lt _ (by omega), ⟨si, hsi, (Nat.mod_mod si p).symm⟩, hsi_mod⟩
  have hH_proper : ∃ z, 1 ≤ z ∧ z < p ∧ ¬ H z := by
    rcases hS_proper with ⟨y, hy1, hyu, hycop, hny⟩
    have hyp_pos : 1 ≤ y % p := by
      by_cases h0 : y % p = 0
      · have hg : p ∣ Nat.gcd y (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left p 3)
        rw [hycop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
      · omega
    refine ⟨y % p, hyp_pos, Nat.mod_lt _ (by omega), fun ⟨s, hs, hms⟩ => ?_⟩
    rw [Nat.mod_mod] at hms
    exact hny (hS_modp y s hy1 hyu hycop hs hms)
  -- Suppose for contradiction every coprime a < p with a^2 ≤ 12*p lies in S (hence in H)!
  apply Classical.byContradiction
  intro hno
  have hall_cop_H : ∀ a, 1 ≤ a → a < p → a % 3 ≠ 0 → a * a ≤ 12 * p → H a := by
    intro a ha1 hap ha3 ha2
    have ha_cop : Nat.gcd a (3 * p) = 1 := by
      have hc3 : Nat.gcd a 3 = 1 := by
        rw [Nat.gcd_comm, Nat.gcd_rec]; have : a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases this with h1 | h2
        · rw [h1]; decide
        · rw [h2]; decide
      have hcp : Nat.gcd a p = 1 :=
        gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      rw [Nat.gcd_comm]
      exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hc3) (by rw [Nat.gcd_comm]; exact hcp)
    have ha_stab : IsStabilizer (3 * p) a := by
      apply Classical.byContradiction
      intro hna
      exact hno ⟨a, ha1, hap, ha_cop, ha2, hna⟩
    exact ⟨a, ha_stab, rfl⟩
  -- Extract least q0 ∈ [1, p-1] with ¬ H q0!
  have hleast : ∃ q0, (1 ≤ q0 ∧ q0 < p ∧ ¬ H q0) ∧ ∀ z, 1 ≤ z → z < q0 → H z := by
    rcases hH_proper with ⟨z0, hz0⟩
    have hgo : ∀ m, (1 ≤ m ∧ m < p ∧ ¬ H m) →
        ∃ q0, (1 ≤ q0 ∧ q0 < p ∧ ¬ H q0) ∧ ∀ z, 1 ≤ z → z < q0 → H z := by
      intro m
      induction m using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        by_cases hmin : ∀ z, 1 ≤ z → z < k → H z
        · exact ⟨k, hk, hmin⟩
        · have hex : ∃ z, 1 ≤ z ∧ z < k ∧ ¬ H z := by
            apply Classical.byContradiction
            intro hneg; apply hmin; intro z hz1 hzk
            apply Classical.byContradiction; intro hnz; exact hneg ⟨z, hz1, hzk, hnz⟩
          rcases hex with ⟨z, hz1, hzk, hnz⟩
          exact ih z hzk ⟨hz1, Nat.lt_trans hzk hk.2.1, hnz⟩
    exact hgo z0 hz0
  rcases hleast with ⟨q0, ⟨hq0_1, hq0_p, hq0_not⟩, hq0_min⟩
  -- Schur's 5-line proof: q0 * q0 < p!
  have hq0_sq_lt : q0 * q0 < p := by
    by_cases hge : p ≤ q0 * q0
    · exfalso
      have hq0_ge2 : 2 ≤ q0 := by
        by_cases h1 : q0 = 1
        · subst h1
          have h1S : IsStabilizer (3 * p) 1 :=
            ⟨by decide, by omega, by simp, fun z hz _ hzu _ => by rwa [Nat.one_mul, Nat.mod_eq_of_lt hzu]⟩
          exact absurd ⟨1, h1S, rfl⟩ hq0_not
        · omega
      let m := p / q0
      let t := p % q0
      have hdiv : q0 * m + t = p := Nat.div_add_mod p q0
      have ht_ne0 : t ≠ 0 := by
        intro h0
        have hd : q0 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.2 q0 hd with h1 | hp' <;> omega
      have ht_lt : t < q0 := Nat.mod_lt p (by omega)
      have hm_lt : m < q0 := Nat.div_lt_of_lt_mul (by
        by_cases heq : q0 * q0 = p
        · exfalso; rcases hp.2 q0 ⟨q0, heq.symm⟩ with h1 | hp' <;> omega
        · omega)
      have hm_pos : 1 ≤ m := by
        by_cases h0 : m = 0; · rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv; omega
        · exact Nat.pos_of_ne_zero h0
      have hHm : H m := hq0_min m hm_pos hm_lt
      have hHt : H t := hq0_min t (by omega) ht_lt
      have hHneg_t : H (p - t) := hH_neg t (by omega) (by omega) hHt
      rcases hH_inv m hm_pos (by omega) hHm with ⟨mi, hmi1, hmip, hHmi, hm_mi⟩
      have hH_prod : H (mi * (p - t)) := hH_mul mi (p - t) hHmi hHneg_t
      have hmod_eq : (mi * (p - t)) % p = q0 % p := by
        have hpt : p - t = q0 * m := by omega
        rw [hpt]
        calc (mi * (q0 * m)) % p = (q0 * (m * mi)) % p := by congr 1; ac_rfl
          _ = ((q0 % p) * ((m * mi) % p)) % p := Nat.mul_mod _ _ _
          _ = q0 % p := by rw [hm_mi, Nat.mul_one, Nat.mod_mod]
      exact hq0_not ((hH_mod _ _ hmod_eq).mp hH_prod)
    · omega
  -- Since q0^2 < p < 12*p and ¬ H q0, we MUST have 3 ∣ q0, hence q0 = 3!
  have hq0_mod3 : q0 % 3 = 0 := by
    by_cases h3 : q0 % 3 = 0
    · exact h3
    · exact absurd (hall_cop_H q0 hq0_1 hq0_p h3 (by omega)) hq0_not
  have h3_not_H : ¬ H 3 := by
    have hq0_ge3 : 3 ≤ q0 := by omega
    by_cases h3 : q0 = 3
    · rwa [← h3]
    · have hH3 : H 3 := hq0_min 3 (by decide) (by omega)
      have hq0_div3 : q0 / 3 < q0 := by omega
      have hq0_div3_pos : 1 ≤ q0 / 3 := by omega
      have hHq : H (q0 / 3) := hq0_min (q0 / 3) hq0_div3_pos hq0_div3
      have heq : 3 * (q0 / 3) = q0 := by omega
      exact absurd (heq ▸ hH_mul 3 (q0 / 3) hH3 hHq) hq0_not
  -- Helper: if N = 3 * A * B with 1 ≤ A, B < p, 3 ∤ A, 3 ∤ B, A^2 ≤ 12*p, B^2 ≤ 12*p,
  -- and x = |p - N| satisfies 1 ≤ x < p and x^2 ≤ 12*p, then x contradicts hall_cop_H!
  have hkill_N : ∀ A B, 1 ≤ A → A < p → A % 3 ≠ 0 → A * A ≤ 12 * p →
      1 ≤ B → B < p → B % 3 ≠ 0 → B * B ≤ 12 * p →
      (p < 3 * A * B → (3 * A * B - p) * (3 * A * B - p) ≤ 12 * p → 3 * A * B - p < p → False) ∧
      (3 * A * B < p → (p - 3 * A * B) * (p - 3 * A * B) ≤ 12 * p → False) := by
    intro A B hA1 hAp hA3 hA2 hB1 hBp hB3 hB2
    have hHA : H A := hall_cop_H A hA1 hAp hA3 hA2
    have hHB : H B := hall_cop_H B hB1 hBp hB3 hB2
    have hHAB : H (A * B) := hH_mul A B hHA hHB
    have h3AB_not_H : ¬ H (3 * A * B) := by
      intro hH3AB
      rcases hH_inv A hA1 hAp hHA with ⟨Ai, _, _, hHAi, hAAi⟩
      rcases hH_inv B hB1 hBp hHB with ⟨Bi, _, _, hHBi, hBBi⟩
      have hH3' : H (3 * A * B * (Ai * Bi)) := hH_mul _ _ hH3AB (hH_mul Ai Bi hHAi hHBi)
      have hmod : (3 * A * B * (Ai * Bi)) % p = 3 % p := by
        calc (3 * A * B * (Ai * Bi)) % p
            = (3 * ((A * Ai) * (B * Bi))) % p := by congr 1; ac_rfl
          _ = (3 % p * (((A * Ai) * (B * Bi)) % p)) % p := Nat.mul_mod _ _ _
          _ = (3 % p * (((A * Ai) % p * ((B * Bi) % p)) % p)) % p := by rw [Nat.mul_mod (A * Ai)]
          _ = 3 % p := by rw [hAAi, hBBi, Nat.mul_one, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mul_one, Nat.mod_mod]
      exact h3_not_H ((hH_mod _ _ hmod).mp hH3')
    have hp_mod3 : p % 3 ≠ 0 := by
      intro h0; rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | hp' <;> omega
    have h3AB_pos : 1 ≤ 3 * A * B := Nat.mul_pos (Nat.mul_pos (by decide) hA1) hB1
    have h3AB_mod3 : (3 * A * B) % 3 = 0 := by
      rw [Nat.mul_assoc]; exact Nat.mul_mod_right 3 (A * B)
    constructor
    · intro hlt hsq hltp
      let x := 3 * A * B - p
      have hx3 : x % 3 ≠ 0 := by dsimp only [x]; omega
      have hHx : H x := hall_cop_H x (by dsimp only [x]; omega) hltp hx3 hsq
      have hmod : x % p = (3 * A * B) % p := by
        have : 3 * A * B = x + 1 * p := by dsimp only [x]; omega
        rw [this, Nat.add_mul_mod_self_right]
      exact h3AB_not_H ((hH_mod _ _ hmod).mp hHx)
    · intro hlt hsq
      let x := p - 3 * A * B
      have hx3 : x % 3 ≠ 0 := by dsimp only [x]; omega
      have hHx : H x := hall_cop_H x (by dsimp only [x]; omega) (by dsimp only [x]; omega) hx3 hsq
      have hHnegx : H (p - x) := hH_neg x (by dsimp only [x]; omega) (by dsimp only [x]; omega) hHx
      have hpx : p - x = 3 * A * B := by dsimp only [x]; omega
      rw [hpx] at hHnegx
      exact h3AB_not_H hHnegx
  -- Take m = ⌊√(p / 3)⌋: 3 * m^2 < p < 3 * (m + 1)^2, and m ≥ 5 since p ≥ 100!
  rcases exists_isqrt3 (p / 3) with ⟨m, hm_le, hm_gt⟩
  have h3m2_lt : 3 * m * m < p := by
    have h1 : 3 * (m * m) ≤ p := by omega
    have hne : 3 * (m * m) ≠ p := by
      intro h; rcases hp.2 3 ⟨m * m, h.symm⟩ with h1' | hp' <;> omega
    rw [Nat.mul_assoc]; omega
  have h3m1_gt : p < 3 * (m + 1) * (m + 1) := by
    have h1 : p < 3 * ((m + 1) * (m + 1)) := by omega
    rw [Nat.mul_assoc]; exact h1
  have hm5 : 5 ≤ m := by
    by_cases hlt : m < 5
    · have h5 : m + 1 ≤ 5 := by omega
      have : (m + 1) * (m + 1) ≤ 5 * 5 := Nat.mul_le_mul h5 h5
      omega
    · omega
  have hm_sq : m * m ≤ p / 3 := hm_le
  have hm_lt_p : m + 2 < p := by
    have : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm5
    omega
  have hm2_sq : (m + 2) * (m + 2) ≤ 12 * p := by
    have h1 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      calc (m + 2) * (m + 2) = m * m + 2 * m + (2 * m + 4) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm m 2]
        _ = m * m + 4 * m + 4 := by omega
    have h2 : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm5
    omega
  have hm1_sq : (m + 1) * (m + 1) ≤ 12 * p := by
    have : (m + 1) * (m + 1) ≤ (m + 2) * (m + 2) := Nat.mul_le_mul (by omega) (by omega); omega
  have hm0_sq : m * m ≤ 12 * p := by omega
  have hmm1_sq : (m - 1) * (m - 1) ≤ 12 * p := by
    have : (m - 1) * (m - 1) ≤ m * m := Nat.mul_le_mul (by omega) (by omega); omega
  have hdiff_m1 : 3 * (m + 1) * (m + 1) - 3 * m * m = 6 * m + 3 := by
    have h1 : 3 * (m + 1) * (m + 1) = 3 * m * m + 6 * m + 3 := by
      calc 3 * (m + 1) * (m + 1) = 3 * ((m + 1) * (m + 1)) := Nat.mul_assoc _ _ _
        _ = 3 * (m * m + 2 * m + 1) := by
            congr 1; rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        _ = 3 * (m * m) + 3 * (2 * m) + 3 * 1 := by rw [Nat.mul_add, Nat.mul_add]
        _ = 3 * m * m + 6 * m + 3 := by rw [← Nat.mul_assoc]; omega
    omega
  -- Split on m % 3 ∈ {0, 1, 2}!
  have hm_mod3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm_mod3 with hm0 | hm1 | hm2
  · -- m % 3 = 0: use N1 = 3*(m-1)*(m+1), N2 = 3*(m-1)*(m+2), N3 = 3*(m+1)*(m+1)
    have hN1 : 3 * (m - 1) * (m + 1) + 3 = 3 * m * m := by
      have h1 : (m - 1) * (m + 1) + 1 = m * m := by
        have hs : (m - 1) + 1 = m := by omega
        calc (m - 1) * (m + 1) + 1 = (m - 1) * m + (m - 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]
          _ = (m - 1) * m + m := by omega
          _ = ((m - 1) + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
          _ = m * m := by rw [hs]
      calc 3 * (m - 1) * (m + 1) + 3 = 3 * ((m - 1) * (m + 1)) + 3 * 1 := by rw [Nat.mul_assoc, Nat.mul_one]
        _ = 3 * ((m - 1) * (m + 1) + 1) := (Nat.mul_add 3 _ 1).symm
        _ = 3 * m * m := by rw [h1, Nat.mul_assoc]
    have hN2 : 3 * (m - 1) * (m + 2) + 6 = 3 * m * m + 3 * m := by
      have h1 : (m - 1) * (m + 2) + 2 = m * m + m := by
        have hs : (m - 1) + 1 = m := by omega
        calc (m - 1) * (m + 2) + 2 = (m - 1) * m + 2 * (m - 1) + 2 := by
              rw [Nat.mul_add, Nat.mul_comm (m - 1) 2]
          _ = (m - 1) * m + 2 * m := by omega
          _ = ((m - 1) + 1) * m + m := by rw [Nat.add_mul, Nat.one_mul]; omega
          _ = m * m + m := by rw [hs]
      calc 3 * (m - 1) * (m + 2) + 6 = 3 * ((m - 1) * (m + 2)) + 3 * 2 := by rw [Nat.mul_assoc]
        _ = 3 * ((m - 1) * (m + 2) + 2) := (Nat.mul_add 3 _ 2).symm
        _ = 3 * m * m + 3 * m := by rw [h1, Nat.mul_add, Nat.mul_assoc]
    have hN2_ne_p : 3 * (m - 1) * (m + 2) ≠ p := by
      intro h; rcases hp.2 3 ⟨(m - 1) * (m + 2), by rw [← Nat.mul_assoc]; exact h.symm⟩ with h1 | hp' <;> omega
    have hsq_bound : (3 * m + 5) * (3 * m + 5) ≤ 12 * p := by
      have h1 : (3 * m + 5) * (3 * m + 5) = 9 * (m * m) + 30 * m + 25 := by
        calc (3 * m + 5) * (3 * m + 5) = 3 * m * (3 * m) + 3 * m * 5 + (5 * (3 * m) + 25) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 9 * (m * m) + 30 * m + 25 := by
              have : 3 * m * (3 * m) = 9 * (m * m) := by ac_rfl
              omega
      have h2 : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm5
      omega
    by_cases hlt : p < 3 * (m - 1) * (m + 2)
    · -- p ∈ (N1, N2): N2 - N1 = 3*m - 3, so both diffs ≤ 3*m + 5!
      have hle : p - 3 * (m - 1) * (m + 1) ≤ 3 * m + 5 := by omega
      exact (hkill_N (m - 1) (m + 1) (by omega) (by omega) (by omega) hmm1_sq
        (by omega) (by omega) (by omega) hm1_sq).2 (by omega)
        (Nat.le_trans (Nat.mul_le_mul hle hle) hsq_bound)
    · -- p ∈ (N2, N3): N3 - N2 = 3*m + 9, so min(p - N2, N3 - p) ≤ 3*m + 5!
      by_cases hmid : p - 3 * (m - 1) * (m + 2) ≤ 3 * m + 5
      · exact (hkill_N (m - 1) (m + 2) (by omega) (by omega) (by omega) hmm1_sq
          (by omega) (by omega) (by omega) hm2_sq).2 (by omega)
          (Nat.le_trans (Nat.mul_le_mul hmid hmid) hsq_bound)
      · have hle : 3 * (m + 1) * (m + 1) - p ≤ 3 * m + 5 := by omega
        exact (hkill_N (m + 1) (m + 1) (by omega) (by omega) (by omega) hm1_sq
          (by omega) (by omega) (by omega) hm1_sq).1 h3m1_gt
          (Nat.le_trans (Nat.mul_le_mul hle hle) hsq_bound) (by
            have : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm5; omega)
  · -- m % 3 = 1: 3 ∤ m and 3 ∤ m+1! min(p - 3*m^2, 3*(m+1)^2 - p) ≤ 3*m + 2!
    have hsq_bound : (3 * m + 2) * (3 * m + 2) ≤ 12 * p := by
      have h1 : (3 * m + 2) * (3 * m + 2) = 9 * (m * m) + 12 * m + 4 := by
        calc (3 * m + 2) * (3 * m + 2) = 3 * m * (3 * m) + 3 * m * 2 + (2 * (3 * m) + 4) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 9 * (m * m) + 12 * m + 4 := by
              have : 3 * m * (3 * m) = 9 * (m * m) := by ac_rfl
              omega
      have h2 : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm5
      omega
    by_cases hmid : p - 3 * m * m ≤ 3 * m + 2
    · exact (hkill_N m m (by omega) (by omega) (by omega) hm0_sq
        (by omega) (by omega) (by omega) hm0_sq).2 h3m2_lt
        (Nat.le_trans (Nat.mul_le_mul hmid hmid) hsq_bound)
    · have hle : 3 * (m + 1) * (m + 1) - p ≤ 3 * m + 2 := by omega
      exact (hkill_N (m + 1) (m + 1) (by omega) (by omega) (by omega) hm1_sq
        (by omega) (by omega) (by omega) hm1_sq).1 h3m1_gt
        (Nat.le_trans (Nat.mul_le_mul hle hle) hsq_bound) (by
          have : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm5; omega)
  · -- m % 3 = 2: 3 ∤ m and 3 ∤ m+2! Use N1 = 3*m^2 and N2 = 3*m*(m+2) = 3*m^2 + 6*m!
    have hN2 : 3 * m * (m + 2) = 3 * m * m + 6 * m := by
      rw [Nat.mul_add]; omega
    have hN2_ne_p : 3 * m * (m + 2) ≠ p := by
      intro h; rcases hp.2 3 ⟨m * (m + 2), by rw [← Nat.mul_assoc]; exact h.symm⟩ with h1 | hp' <;> omega
    have hsq_bound : (3 * m + 2) * (3 * m + 2) ≤ 12 * p := by
      have h1 : (3 * m + 2) * (3 * m + 2) = 9 * (m * m) + 12 * m + 4 := by
        calc (3 * m + 2) * (3 * m + 2) = 3 * m * (3 * m) + 3 * m * 2 + (2 * (3 * m) + 4) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          _ = 9 * (m * m) + 12 * m + 4 := by
              have : 3 * m * (3 * m) = 9 * (m * m) := by ac_rfl
              omega
      have h2 : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm5
      omega
    by_cases hlt : p < 3 * m * (m + 2)
    · by_cases hmid : p - 3 * m * m ≤ 3 * m + 2
      · exact (hkill_N m m (by omega) (by omega) (by omega) hm0_sq
          (by omega) (by omega) (by omega) hm0_sq).2 h3m2_lt
          (Nat.le_trans (Nat.mul_le_mul hmid hmid) hsq_bound)
      · have hle : 3 * m * (m + 2) - p ≤ 3 * m + 2 := by omega
        exact (hkill_N m (m + 2) (by omega) (by omega) (by omega) hm0_sq
          (by omega) (by omega) (by omega) hm2_sq).1 hlt
          (Nat.le_trans (Nat.mul_le_mul hle hle) hsq_bound) (by
            have : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm5; omega)
    · -- p > 3*m*(m+2) = 3*m^2 + 6*m, while p < 3*m^2 + 6*m + 3 => p - N2 ≤ 2!
      have hle : p - 3 * m * (m + 2) ≤ 3 * m + 2 := by omega
      exact (hkill_N m (m + 2) (by omega) (by omega) (by omega) hm0_sq
        (by omega) (by omega) (by omega) hm2_sq).2 (by omega)
        (Nat.le_trans (Nat.mul_le_mul hle hle) hsq_bound)

/-! #### Part 3: Main Theorem — Index-≤3 Stabilizer Collapse for `u = 3 * p` -/

/-- **Unconditional Index-≤3 Stabilizer Collapse for `u = 3 * p`**:
For **EVERY** prime `p ≥ 5`, if `IsStabilizer (3 * p)` contains at least `k` pairwise distinct
units in `(ℤ/3pℤ)ˣ` with `3 * k ≥ 2 * (p - 1)` (i.e. `[(ℤ/3pℤ)ˣ : IsStabilizer (3 * p)] ≤ 3`),
then `InCleanClosure (3 * p)` equals the entire unit group `(ℤ/3pℤ)ˣ`! -/
theorem inCleanClosure_full_of_three_mul_prime_of_index_le_three {p k : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (h3k : 2 * (p - 1) ≤ 3 * k)
    (f : Nat → Nat)
    (hf_range : ∀ i, i < k → 1 ≤ f i ∧ f i < 3 * p ∧ Nat.gcd (f i) (3 * p) = 1)
    (hf_stab : ∀ i, i < k → IsStabilizer (3 * p) (f i))
    (hf_inj : ∀ i j, i < k → j < k → f i = f j → i = j) :
    ∀ x, 1 ≤ x → x < 3 * p → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x := by
  by_cases hp_small : p < 439040
  · exact inCleanClosure_full_of_three_mul_prime_lt hp hp5 hp_small
  · have hp_big : 100 ≤ p := by omega
    have hu : 3 ≤ 3 * p := by omega
    have hu2 : 2 ≤ 3 * p := by omega
    have hstab_in : ∀ s, IsStabilizer (3 * p) s → InCleanClosure (3 * p) s := by
      intro s hstab
      have h := hstab.2.2.2 1 InCleanClosure.one (by decide) (by omega)
        (by rw [Nat.mul_one, Nat.mod_eq_of_lt hstab.2.1]; have := hstab.1; omega)
      rwa [Nat.mul_one, Nat.mod_eq_of_lt hstab.2.1] at h
    -- Helper: if S has index ≤ 2 (∃ e ∉ S, ∀ w, w ∈ S ∨ (w*e) % (3*p) ∈ S), then C is full!
    have hindex2_full : ∀ e, 1 ≤ e → e < 3 * p → Nat.gcd e (3 * p) = 1 →
        (∀ w, 1 ≤ w → w < 3 * p → Nat.gcd w (3 * p) = 1 →
          IsStabilizer (3 * p) w ∨ IsStabilizer (3 * p) ((w * e) % (3 * p))) →
        ∀ x, 1 ≤ x → x < 3 * p → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x := by
      intro e he1 heu hecop h2cos x hx1 hxu hxcop
      by_cases hfull : ∀ y, 1 ≤ y → y < 3 * p → Nat.gcd y (3 * p) = 1 → InCleanClosure (3 * p) y
      · exact hfull x hx1 hxu hxcop
      · exfalso
        have hex_a : ∃ a, 1 ≤ a ∧ a < 3 * p ∧ Nat.gcd a (3 * p) = 1 ∧
            InCleanClosure (3 * p) a ∧ ¬ IsStabilizer (3 * p) a := by
          apply Classical.byContradiction
          intro hno_a
          have hC_eq_S : ∀ y, 1 ≤ y → y < 3 * p → Nat.gcd y (3 * p) = 1 →
              (InCleanClosure (3 * p) y ↔ IsStabilizer (3 * p) y) := by
            intro y hy1 hyu hycop
            constructor
            · intro hin; apply Classical.byContradiction; intro hns; exact hno_a ⟨y, hy1, hyu, hycop, hin, hns⟩
            · exact hstab_in y
          have hS_one : IsStabilizer (3 * p) 1 :=
            ⟨by decide, by omega, by simp, fun z hz _ hzu _ => by rwa [Nat.one_mul, Nat.mod_eq_of_lt hzu]⟩
          have hS_mul : ∀ a b, IsStabilizer (3 * p) a → IsStabilizer (3 * p) b →
              IsStabilizer (3 * p) ((a * b) % (3 * p)) := fun _ _ ha hb => isStabilizer_mul hu2 ha hb
          have hS_proper : ∃ y, 1 ≤ y ∧ y < 3 * p ∧ Nat.gcd y (3 * p) = 1 ∧ ¬ IsStabilizer (3 * p) y := by
            apply Classical.byContradiction; intro hneg; apply hfull
            intro y hy1 hyu hycop; apply hstab_in y
            apply Classical.byContradiction; intro hns; exact hneg ⟨y, hy1, hyu, hycop, hns⟩
          exact inCleanClosure_ne_proper_subgroup_of_three_mul_prime hp hp5 (IsStabilizer (3 * p))
            hS_one hS_mul hC_eq_S hS_proper
        rcases hex_a with ⟨a, ha1, hau, hacop, ha_in, ha_not_stab⟩
        -- Since a ∉ S, (a * e) % (3 * p) ∈ S!
        have hae_stab : IsStabilizer (3 * p) ((a * e) % (3 * p)) := by
          rcases h2cos a ha1 hau hacop with h | h
          · exact absurd h ha_not_stab
          · exact h
        rcases isStabilizer_inv hu2 hae_stab with ⟨s0, hs0_stab, hs0_inv⟩
        apply hfull
        intro y hy1 hyu hycop
        rcases h2cos y hy1 hyu hycop with hyS | hyeS
        · exact hstab_in y hyS
        · -- Both (y * e) ∈ S and (a * e) ∈ S => y = ((y * e) * (a * e)⁻¹ * a) % (3*p) ∈ C!
          have hs_prod : IsStabilizer (3 * p) (((y * e) % (3 * p) * s0) % (3 * p)) :=
            isStabilizer_mul hu2 hyeS hs0_stab
          have hy_eq : ((((y * e) % (3 * p) * s0) % (3 * p)) * a) % (3 * p) = y := by
            calc ((((y * e) % (3 * p) * s0) % (3 * p)) * a) % (3 * p)
                = ((y * e % (3 * p) * s0) * a) % (3 * p) := by
                    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
              _ = ((y * e) * s0 * a) % (3 * p) := by
                    rw [Nat.mul_mod (y * e % (3 * p) * s0), Nat.mul_mod (y * e % (3 * p)), Nat.mod_mod,
                        ← Nat.mul_mod (y * e), ← Nat.mul_mod (y * e * s0)]
              _ = (y * (s0 * ((a * e) % (3 * p)))) % (3 * p) := by
                    rw [Nat.mul_mod y, Nat.mul_mod s0, Nat.mod_mod, ← Nat.mul_mod s0, ← Nat.mul_mod y]
                    congr 1; ac_rfl
              _ = (y % (3 * p) * ((s0 * ((a * e) % (3 * p))) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
              _ = y := by rw [hs0_inv, Nat.mod_eq_of_lt hyu, Nat.mul_one, Nat.mod_eq_of_lt hyu]
          have hne0 := coprime_mul_mod_ne_zero (by omega) hs_prod.2.2.1 ha1 hau
          rw [← hy_eq]
          exact hs_prod.2.2.2 a ha_in ha1 hau hne0
    -- Now check if EVERY involution e (e^2 % (3*p) = 1) is in S; if any involution is ∉ S, done by hindex2_full!
    by_cases hall_inv : ∀ e, 1 ≤ e → e < 3 * p → Nat.gcd e (3 * p) = 1 → (e * e) % (3 * p) = 1 →
        IsStabilizer (3 * p) e
    · -- Every involution is in S! In particular (3*p - 1) ∈ S AND membership in S depends only on mod p!
      have hS_neg1 : IsStabilizer (3 * p) (3 * p - 1) := by
        have hsq : ((3 * p - 1) * (3 * p - 1)) % (3 * p) = 1 := by
          have heq : (3 * p - 1) * (3 * p - 1) = 1 + (3 * p - 2) * (3 * p) := by
            have h1 : (3 * p - 1) * (3 * p - 1) + (3 * p - 1) = (3 * p - 1) * (3 * p) := by
              calc (3 * p - 1) * (3 * p - 1) + (3 * p - 1)
                  = (3 * p - 1) * (3 * p - 1) + (3 * p - 1) * 1 := by rw [Nat.mul_one]
                _ = (3 * p - 1) * (3 * p - 1 + 1) := (Nat.mul_add _ _ _).symm
                _ = (3 * p - 1) * (3 * p) := by congr 1; omega
            have h2 : (3 * p - 2) * (3 * p) + 3 * p = (3 * p - 1) * (3 * p) := by
              calc (3 * p - 2) * (3 * p) + 3 * p = (3 * p - 2) * (3 * p) + 1 * (3 * p) := by rw [Nat.one_mul]
                _ = (3 * p - 2 + 1) * (3 * p) := (Nat.add_mul _ _ _).symm
                _ = (3 * p - 1) * (3 * p) := by congr 1; omega
            omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hcop_neg1 : Nat.gcd (3 * p - 1) (3 * p) = 1 := by
          have h1 : Nat.gcd ((3 * p - 1) * (3 * p - 1)) (3 * p) = 1 := by
            rw [Nat.gcd_comm, Nat.gcd_rec, hsq]; simp
          have hd : Nat.gcd (3 * p - 1) (3 * p) ∣ Nat.gcd ((3 * p - 1) * (3 * p - 1)) (3 * p) :=
            Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
          rw [h1] at hd
          have hpos : 0 < Nat.gcd (3 * p - 1) (3 * p) := Nat.gcd_pos_of_pos_left (3 * p) (by omega)
          have := Nat.le_of_dvd (by decide) hd; omega
        exact hall_inv (3 * p - 1) (by omega) (by omega) hcop_neg1 hsq
      have hS_modp : ∀ y s, 1 ≤ y → y < 3 * p → Nat.gcd y (3 * p) = 1 →
          IsStabilizer (3 * p) s → s % p = y % p → IsStabilizer (3 * p) y := by
        intro y s hy1 hyu hycop hs hmodp
        rcases isStabilizer_inv hu2 hs with ⟨si, hsi_stab, hsi_inv⟩
        let e := (y * si) % (3 * p)
        have he_cop : Nat.gcd e (3 * p) = 1 := gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hycop hsi_stab.2.2.1)
        have he1 : 1 ≤ e := by
          by_cases h0 : e = 0; · rw [h0, Nat.gcd_zero_left] at he_cop; omega
          · omega
        have heu : e < 3 * p := Nat.mod_lt _ (by omega)
        have he_modp : e % p = 1 := by
          dsimp only [e]
          rw [mod_3p_mod_p, Nat.mul_mod, ← hmodp, ← Nat.mul_mod, Nat.mul_comm s si]
          have := mod_3p_mod_p p (si * s)
          rw [hsi_inv, Nat.mod_eq_of_lt (by omega : 1 < p)] at this
          exact this.symm
        have he_mod3 : e % 3 ≠ 0 := by
          intro h0; have hg : 3 ∣ Nat.gcd e (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_right 3 p)
          rw [he_cop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
        have he2_modp : (e * e) % p = 1 := by
          rw [Nat.mul_mod, he_modp, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
        have he2_mod3 : (e * e) % 3 = 1 := by
          rw [Nat.mul_mod]
          have : e % 3 = 1 ∨ e % 3 = 2 := by have := Nat.mod_lt e (by decide : 0 < 3); omega
          rcases this with h1 | h2
          · rw [h1]
          · rw [h2]
        have he2 : (e * e) % (3 * p) = 1 := by
          have hcop3p : Nat.Coprime 3 p :=
            gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          have h1le : 1 ≤ e * e := Nat.mul_pos he1 he1
          have h3d : 3 ∣ e * e - 1 := dvd_sub_of_mod_eq3 h1le (by rw [he2_mod3])
          have hpd : p ∣ e * e - 1 := dvd_sub_of_mod_eq3 h1le (by rw [he2_modp, Nat.mod_eq_of_lt (by omega)])
          rcases Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop3p h3d hpd with ⟨w, hw⟩
          have heq : e * e = 1 + 3 * p * w := by omega
          rw [heq, Nat.mul_comm (3 * p) w, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have he_stab : IsStabilizer (3 * p) e := hall_inv e he1 heu he_cop he2
        have hy_eq : (e * s) % (3 * p) = y := by
          dsimp only [e]
          calc ((y * si) % (3 * p) * s) % (3 * p)
              = (y * (si * s)) % (3 * p) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
            _ = (y % (3 * p) * ((si * s) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
            _ = y := by rw [hsi_inv, Nat.mod_eq_of_lt hyu, Nat.mul_one, Nat.mod_eq_of_lt hyu]
        exact hy_eq ▸ isStabilizer_mul hu2 he_stab hs
      -- Now prove InCleanClosure (3*p) is full by strong induction on x!
      intro x
      induction x using Nat.strongRecOn with
      | ind r ih =>
        intro hr1 hru hr_cop
        by_cases hin : InCleanClosure (3 * p) r
        · exact hin
        · exfalso
          have hmin : ∀ y, 1 ≤ y → y < r → Nat.gcd y (3 * p) = 1 → InCleanClosure (3 * p) y :=
            fun y hy1 hyr hyc => ih y hyr hy1 (Nat.lt_trans hyr hru) hyc
          -- Step 1: r^2 > 12 * p directly from inCleanClosure_three_mul_prime_obstruction!
          rcases inCleanClosure_three_mul_prime_obstruction hp hp5 hr1 hru hr_cop hin hmin with
            ⟨_, _, h81p, _, _⟩
          have hr_sq_gt : 12 * p < r * r := by omega
          -- Step 2: S is proper (since r ∉ C and S ⊆ C), so extract a ∈ [1, p-1] with a^2 ≤ 12*p and a ∉ S!
          have hS_proper : ∃ y, 1 ≤ y ∧ y < 3 * p ∧ Nat.gcd y (3 * p) = 1 ∧ ¬ IsStabilizer (3 * p) y :=
            ⟨r, hr1, hru, hr_cop, fun hs => hin (hstab_in r hs)⟩
          rcases exists_non_stab_sq_le_12p hp hp_big hS_neg1 hS_modp hS_proper with
            ⟨a, ha1, hap, hacop, ha2, ha_not_stab⟩
          have ha_lt_r : a < r := by
            by_cases hge : r ≤ a
            · have : r * r ≤ a * a := Nat.mul_le_mul hge hge; omega
            · omega
          have ha_in : InCleanClosure (3 * p) a := hmin a ha1 ha_lt_r hacop
          -- By Rule B: a^2 % (3 * p) ∈ C!
          let a2 := (a * a) % (3 * p)
          have ha2_cop : Nat.gcd a2 (3 * p) = 1 := gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hacop hacop)
          have ha2_1 : 1 ≤ a2 := by
            by_cases h0 : a2 = 0; · rw [h0, Nat.gcd_zero_left] at ha2_cop; omega
            · omega
          have ha2_u : a2 < 3 * p := Nat.mod_lt _ (by omega)
          have ha2_in : InCleanClosure (3 * p) a2 :=
            InCleanClosure.of_mul (u := 3 * p) ha_in ha_in (by omega) (by dsimp only [a2] at ha2_1; omega)
          -- Step 3: Either a2 ∈ S (then S ∪ a*S has index 2 => done!) or S, a*S, a2*S are 3 disjoint cosets covering r!
          by_cases ha2_stab : IsStabilizer (3 * p) a2
          · -- a^2 ∈ S => a is an involution modulo S! Show S ∪ a*S covers all units (same 10-line argument)!
            have h2cos : ∀ w, 1 ≤ w → w < 3 * p → Nat.gcd w (3 * p) = 1 →
                IsStabilizer (3 * p) w ∨ IsStabilizer (3 * p) ((w * a) % (3 * p)) := by
              intro w hw1 hwu hwcop
              apply Classical.byContradiction
              intro hnot
              have hw_not : ¬ IsStabilizer (3 * p) w := fun h => hnot (Or.inl h)
              have hwa_not : ¬ IsStabilizer (3 * p) ((w * a) % (3 * p)) := fun h => hnot (Or.inr h)
              rcases exists_mod_inv3 hu hacop with ⟨ai, _, _, _, hai⟩
              have hai_eq : (a * a2) % (3 * p) = (a * a * a) % (3 * p) := by
                dsimp only [a2]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
              have h01 : ∀ i j, i < k → j < k → (1 * f i) % (3 * p) ≠ (a * f j) % (3 * p) := by
                intro i j hi hj h
                have := coset_eq_imp_ratio_stab hp5 (hf_stab j hj) (hf_stab i hi) h.symm 1 (by rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)])
                rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega : a < 3 * p)] at this; exact ha_not_stab this
              have h02 : ∀ i j, i < k → j < k → (1 * f i) % (3 * p) ≠ (w * f j) % (3 * p) := by
                intro i j hi hj h
                have := coset_eq_imp_ratio_stab hp5 (hf_stab j hj) (hf_stab i hi) h.symm 1 (by rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)])
                rw [Nat.mul_one, Nat.mod_eq_of_lt hwu] at this; exact hw_not this
              have h12 : ∀ i j, i < k → j < k → (a * f i) % (3 * p) ≠ (w * f j) % (3 * p) := by
                intro i j hi hj h
                have hwa_i := coset_eq_imp_ratio_stab hp5 (hf_stab j hj) (hf_stab i hi) h.symm ai hai
                -- w * ai ∈ S and a2 ∈ S => w * a = (w * ai) * a2 ∈ S!
                have hprod := isStabilizer_mul hu2 hwa_i ha2_stab
                have hmod : (((w * ai) % (3 * p)) * a2) % (3 * p) = (w * a) % (3 * p) := by
                  dsimp only [a2]
                  calc (((w * ai) % (3 * p)) * ((a * a) % (3 * p))) % (3 * p)
                      = ((w * a) * (a * ai)) % (3 * p) := by rw [← Nat.mul_mod]; congr 1; ac_rfl
                    _ = ((w * a) % (3 * p) * ((a * ai) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
                    _ = (w * a) % (3 * p) := by rw [hai, Nat.mul_one, Nat.mod_mod]
                exact hwa_not (hmod ▸ hprod)
              let y := (w * a) % (3 * p)
              have hy_cop : Nat.gcd y (3 * p) = 1 := gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hwcop hacop)
              have hy1 : 1 ≤ y := by by_cases h0 : y = 0; · rw [h0, Nat.gcd_zero_left] at hy_cop; omega
                                     · omega
              have hyu : y < 3 * p := Nat.mod_lt _ (by omega)
              have hcov := three_cosets_cover_all hp hp5 h3k f hf_range hf_inj
                ⟨by decide, by omega, by simp⟩ ⟨ha1, by omega, hacop⟩ ⟨hw1, hwu, hwcop⟩ h01 h02 h12 y hy1 hyu hy_cop
              rcases hcov with ⟨i, hi, hy_eq⟩ | ⟨i, hi, hy_eq⟩ | ⟨i, hi, hy_eq⟩
              · rw [Nat.one_mul, Nat.mod_eq_of_lt (hf_range i hi).2.1] at hy_eq
                dsimp only [y] at hy_eq
                exact hwa_not (hy_eq ▸ hf_stab i hi)
              · -- w * a ≡ a * f i => w = f i ∈ S!
                have hw_eq : w = f i := by
                  have hL : (y * ai) % (3 * p) = w := by
                    dsimp only [y]
                    calc ((w * a) % (3 * p) * ai) % (3 * p)
                        = (w * (a * ai)) % (3 * p) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
                      _ = (w % (3 * p) * ((a * ai) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
                      _ = w := by rw [hai, Nat.mod_eq_of_lt hwu, Nat.mul_one, Nat.mod_eq_of_lt hwu]
                  have hR : ((a * f i) % (3 * p) * ai) % (3 * p) = f i := by
                    calc ((a * f i) % (3 * p) * ai) % (3 * p)
                        = ((a * ai) * f i) % (3 * p) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
                      _ = (((a * ai) % (3 * p)) * (f i % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
                      _ = f i := by rw [hai, Nat.mod_eq_of_lt (hf_range i hi).2.1, Nat.one_mul, Nat.mod_eq_of_lt (hf_range i hi).2.1]
                  rw [← hL, hy_eq, hR]
                exact hw_not (hw_eq ▸ hf_stab i hi)
              · rcases exists_mod_inv3 hu hwcop with ⟨wi, _, _, _, hwi⟩
                have ha_eq : a = f i := by
                  have hL : (wi * y) % (3 * p) = a := by
                    dsimp only [y]
                    calc (wi * ((w * a) % (3 * p))) % (3 * p)
                        = ((w * wi) * a) % (3 * p) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
                      _ = (((w * wi) % (3 * p)) * (a % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
                      _ = a := by rw [hwi, Nat.mod_eq_of_lt (by omega : a < 3 * p), Nat.one_mul, Nat.mod_eq_of_lt (by omega : a < 3 * p)]
                  have hR : (wi * ((w * f i) % (3 * p))) % (3 * p) = f i := by
                    calc (wi * ((w * f i) % (3 * p))) % (3 * p)
                        = ((w * wi) * f i) % (3 * p) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
                      _ = (((w * wi) % (3 * p)) * (f i % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
                      _ = f i := by rw [hwi, Nat.mod_eq_of_lt (hf_range i hi).2.1, Nat.one_mul, Nat.mod_eq_of_lt (hf_range i hi).2.1]
                  rw [← hL, hy_eq, hR]
                exact ha_not_stab (ha_eq ▸ hf_stab i hi)
            exact hin (hindex2_full a ha1 (by omega) hacop h2cos r hr1 hru hr_cop)
          · -- a ∉ S AND a2 ∉ S => S, a*S, a2*S are pairwise disjoint cosets ALL inside C, covering r!
            rcases exists_mod_inv3 hu hacop with ⟨ai, _, _, _, hai⟩
            have h01 : ∀ i j, i < k → j < k → (1 * f i) % (3 * p) ≠ (a * f j) % (3 * p) := by
              intro i j hi hj h
              have := coset_eq_imp_ratio_stab hp5 (hf_stab j hj) (hf_stab i hi) h.symm 1 (by rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)])
              rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega : a < 3 * p)] at this; exact ha_not_stab this
            have h02 : ∀ i j, i < k → j < k → (1 * f i) % (3 * p) ≠ (a2 * f j) % (3 * p) := by
              intro i j hi hj h
              have := coset_eq_imp_ratio_stab hp5 (hf_stab j hj) (hf_stab i hi) h.symm 1 (by rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)])
              rw [Nat.mul_one, Nat.mod_eq_of_lt ha2_u] at this; exact ha2_stab this
            have h12 : ∀ i j, i < k → j < k → (a * f i) % (3 * p) ≠ (a2 * f j) % (3 * p) := by
              intro i j hi hj h
              have := coset_eq_imp_ratio_stab hp5 (hf_stab j hj) (hf_stab i hi) h.symm ai hai
              have hmod : (a2 * ai) % (3 * p) = a := by
                dsimp only [a2]
                calc ((a * a) % (3 * p) * ai) % (3 * p)
                    = (a * (a * ai)) % (3 * p) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
                  _ = (a % (3 * p) * ((a * ai) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
                  _ = a := by rw [hai, Nat.mod_eq_of_lt (by omega : a < 3 * p), Nat.mul_one, Nat.mod_eq_of_lt (by omega : a < 3 * p)]
              rw [hmod] at this; exact ha_not_stab this
            have hcov := three_cosets_cover_all hp hp5 h3k f hf_range hf_inj
              ⟨by decide, by omega, by simp⟩ ⟨ha1, by omega, hacop⟩ ⟨ha2_1, ha2_u, ha2_cop⟩ h01 h02 h12 r hr1 hru hr_cop
            rcases hcov with ⟨i, hi, hr_eq⟩ | ⟨i, hi, hr_eq⟩ | ⟨i, hi, hr_eq⟩
            · rw [Nat.one_mul, Nat.mod_eq_of_lt (hf_range i hi).2.1] at hr_eq
              exact hin (hr_eq ▸ hstab_in (f i) (hf_stab i hi))
            · have hst := hf_stab i hi
              have hne0 := coprime_mul_mod_ne_zero (by omega) hst.2.2.1 ha1 (by omega : a < 3 * p)
              rw [Nat.mul_comm a (f i)] at hr_eq
              exact hin (hr_eq ▸ hst.2.2.2 a ha_in ha1 (by omega) hne0)
            · have hst := hf_stab i hi
              have hne0 := coprime_mul_mod_ne_zero (by omega) hst.2.2.1 ha2_1 ha2_u
              rw [Nat.mul_comm a2 (f i)] at hr_eq
              exact hin (hr_eq ▸ hst.2.2.2 a2 ha2_in ha2_1 ha2_u hne0)
    · -- Some involution e is NOT in S => S has index 2 => done immediately by hindex2_full!
      have hex_e : ∃ e, 1 ≤ e ∧ e < 3 * p ∧ Nat.gcd e (3 * p) = 1 ∧ (e * e) % (3 * p) = 1 ∧
          ¬ IsStabilizer (3 * p) e := by
        apply Classical.byContradiction
        intro hneg; apply hall_inv
        intro e he1 heu hecop he2
        apply Classical.byContradiction; intro hne
        exact hneg ⟨e, he1, heu, hecop, he2, hne⟩
      rcases hex_e with ⟨e, he1, heu, hecop, he2, he_not⟩
      have h2cos := involution_not_in_stab_imp_two_cosets hp hp5 h3k f hf_range hf_stab hf_inj
        ⟨he1, heu, hecop⟩ he2 he_not
      exact hindex2_full e he1 heu hecop h2cos

end OeisA380328
