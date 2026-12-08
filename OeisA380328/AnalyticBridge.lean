import OeisA380328.IndexThreeCollapse

namespace OeisA380328

/-!
### Section 30: General Index-`d` Analytic-to-Combinatorial Bridges for `u = 3 * p`

Decoupling the combinatorial closure reduction on `u = 3 * p` from future analytic number
theory inputs (Burgess's character-sum bound `a ≪ p^(1/(4√e)+ε)` for `d ≤ 7`, Pólya–Vinogradov,
and GRH for `d ≪ log p / log log p`), with ZERO Mathlib and ZERO `sorry`:

1. **`inCleanClosure_full_of_three_mul_prime_of_small_coset_generator`**:
   For **EVERY** prime `p ≥ 5` and **EVERY** index `d ≥ 1`, if there exists a unit
   `a ∈ (ℤ/3pℤ)ˣ` with `a ^ (d - 1) ≤ 12 * p` whose powers `1, a, ..., a^(d-1)` generate
   `(ℤ/3pℤ)ˣ / IsStabilizer (3 * p)`, then `InCleanClosure (3 * p)` is unconditionally FULL!
   (Plugging in Burgess's bound `a ≪ p^0.1516` immediately unlocks ALL indices `d ≤ 7` for
   all large primes `p`.)

2. **`inCleanClosure_full_of_three_mul_prime_of_half_cosets_small`**:
   **General Half-Coset Sumset Bridge (Any Index `d`, Cyclic or Non-Cyclic)**:
   If `m` pairwise-disjoint cosets `a_0 * S, ..., a_{m-1} * S` of `S = IsStabilizer (3 * p)`
   satisfy `a_i ^ 2 ≤ 12 * p` and `m * |S| > p - 1` (covering strictly more than half of
   `(ℤ/3pℤ)ˣ`), then `A + A = (ℤ/3pℤ)ˣ / S` via `a_i * a_j ≤ 12 * p` (Rule B) + CRT pigeonhole,
   so `InCleanClosure (3 * p)` is unconditionally FULL!

3. **`inCleanClosure_full_of_three_mul_prime_of_klein_four`**:
   Immediate index-4 (`4 * |S| ≥ 2 * (p - 1)`) corollary: whenever two distinct non-trivial
   cosets of `S` have representatives `a_1, a_2` with `a_1 ^ 2 ≤ 12 * p` and `a_2 ^ 2 ≤ 12 * p`
   (covering the Klein 4-group `ℤ/2ℤ × ℤ/2ℤ` case via `m = 3` cosets `{S, a_1 S, a_2 S}`),
   `InCleanClosure (3 * p)` is unconditionally FULL!
-/

/-! #### Part 1: General Index-`d` Cyclic-Generator Bridge -/

private theorem isSmooth_pow {r a : Nat} (ha_sm : IsSmooth r a) (j : Nat) : IsSmooth r (a ^ j) := by
  induction j with
  | zero =>
    intro q hq hq1
    rw [Nat.pow_zero] at hq1; have := Nat.le_of_dvd (by decide) hq1; have := hq.1; omega
  | succ k ihk =>
    intro q hq hqd
    rw [Nat.pow_succ] at hqd
    rcases prime_dvd_mul hq hqd with hk | ha
    · exact ihk q hq hk
    · exact ha_sm q hq ha

private theorem gcd_pow_eq_one_ab {a u : Nat} (hu : 1 ≤ u) (hcop : Nat.gcd a u = 1) (j : Nat) :
    Nat.gcd (a ^ j) u = 1 := by
  induction j with
  | zero => simp
  | succ k ihk => rw [Nat.pow_succ]; exact gcd_mul_eq_one hu ihk hcop

/-- **General Index-`d` Cyclic-Generator Bridge for `u = 3 * p`**:
For EVERY prime `p ≥ 5` and EVERY `d ≥ 1`, if there exists a unit `a ∈ (ℤ/3pℤ)ˣ` with
`a ^ (d - 1) ≤ 12 * p` such that every unit `x ∈ (ℤ/3pℤ)ˣ` has the form `(a ^ j * s) % (3 * p)`
for some `j < d` and `s ∈ IsStabilizer (3 * p)`, then `InCleanClosure (3 * p)` is FULL! -/
theorem inCleanClosure_full_of_three_mul_prime_of_small_coset_generator {p d a : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (hd1 : 1 ≤ d)
    (ha1 : 1 ≤ a) (hau : a < 3 * p) (hacop : Nat.gcd a (3 * p) = 1)
    (ha_pow : a ^ (d - 1) ≤ 12 * p)
    (hgen : ∀ x, 1 ≤ x → x < 3 * p → Nat.gcd x (3 * p) = 1 →
      ∃ j s, j < d ∧ IsStabilizer (3 * p) s ∧ x = (a ^ j * s) % (3 * p)) :
    ∀ x, 1 ≤ x → x < 3 * p → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x := by
  have hu : 3 ≤ 3 * p := by omega
  have hu2 : 2 ≤ 3 * p := by omega
  have hstab_in : ∀ s, IsStabilizer (3 * p) s → InCleanClosure (3 * p) s := by
    intro s hstab
    have h := hstab.2.2.2 1 InCleanClosure.one (by decide) (by omega)
      (by rw [Nat.mul_one, Nat.mod_eq_of_lt hstab.2.1]; have := hstab.1; omega)
    rwa [Nat.mul_one, Nat.mod_eq_of_lt hstab.2.1] at h
  by_cases hd_eq1 : d = 1
  · subst hd_eq1
    intro x hx1 hxu hxcop
    rcases hgen x hx1 hxu hxcop with ⟨j, s, hj, hs, hxeq⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hs.2.1] at hxeq
    exact hxeq ▸ hstab_in s hs
  · by_cases hd_eq2 : d = 2
    · subst hd_eq2
      -- Index ≤ 2: C ≠ S by Theorem 74, so ∃ b ∈ C \ S; then b ≡ a * s0, so a ∈ C, so all x = a^j * s ∈ C!
      intro x hx1 hxu hxcop
      by_cases hfull : ∀ y, 1 ≤ y → y < 3 * p → Nat.gcd y (3 * p) = 1 → InCleanClosure (3 * p) y
      · exact hfull x hx1 hxu hxcop
      · exfalso
        have hex_b : ∃ b, 1 ≤ b ∧ b < 3 * p ∧ Nat.gcd b (3 * p) = 1 ∧
            InCleanClosure (3 * p) b ∧ ¬ IsStabilizer (3 * p) b := by
          apply Classical.byContradiction
          intro hno_b
          have hC_eq_S : ∀ y, 1 ≤ y → y < 3 * p → Nat.gcd y (3 * p) = 1 →
              (InCleanClosure (3 * p) y ↔ IsStabilizer (3 * p) y) := by
            intro y hy1 hyu hycop
            constructor
            · intro hin; apply Classical.byContradiction; intro hns; exact hno_b ⟨y, hy1, hyu, hycop, hin, hns⟩
            · exact hstab_in y
          have hS_one : IsStabilizer (3 * p) 1 :=
            ⟨by decide, by omega, by simp, fun z hz _ hzu _ => by rwa [Nat.one_mul, Nat.mod_eq_of_lt hzu]⟩
          have hS_mul : ∀ u1 u2, IsStabilizer (3 * p) u1 → IsStabilizer (3 * p) u2 →
              IsStabilizer (3 * p) ((u1 * u2) % (3 * p)) := fun _ _ h1 h2 => isStabilizer_mul hu2 h1 h2
          have hS_proper : ∃ y, 1 ≤ y ∧ y < 3 * p ∧ Nat.gcd y (3 * p) = 1 ∧ ¬ IsStabilizer (3 * p) y := by
            apply Classical.byContradiction; intro hneg; apply hfull
            intro y hy1 hyu hycop; apply hstab_in y
            apply Classical.byContradiction; intro hns; exact hneg ⟨y, hy1, hyu, hycop, hns⟩
          exact inCleanClosure_ne_proper_subgroup_of_three_mul_prime hp hp5 (IsStabilizer (3 * p))
            hS_one hS_mul hC_eq_S hS_proper
        rcases hex_b with ⟨b, hb1, hbu, hbcop, hb_in, hb_not_stab⟩
        rcases hgen b hb1 hbu hbcop with ⟨jb, sb, hjb, hsb, hbeq⟩
        have hjb1 : jb = 1 := by
          by_cases h0 : jb = 0
          · subst h0; rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hsb.2.1] at hbeq
            exact absurd (hbeq ▸ hsb) hb_not_stab
          · omega
        subst hjb1
        rw [Nat.pow_one] at hbeq
        rcases isStabilizer_inv hu2 hsb with ⟨sbi, hsbi, hsb_inv⟩
        have ha_eq : (sbi * b) % (3 * p) = a := by
          calc (sbi * b) % (3 * p)
              = (sbi * ((a * sb) % (3 * p))) % (3 * p) := by rw [hbeq]
            _ = (a * (sbi * sb)) % (3 * p) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
            _ = (a % (3 * p) * ((sbi * sb) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
            _ = a := by rw [hsb_inv, Nat.mod_eq_of_lt hau, Nat.mul_one, Nat.mod_eq_of_lt hau]
        have ha_in : InCleanClosure (3 * p) a := by
          have hne0 := coprime_mul_mod_ne_zero (by omega) hsbi.2.2.1 hb1 hbu
          exact ha_eq ▸ hsbi.2.2.2 b hb_in hb1 hbu hne0
        apply hfull
        intro y hy1 hyu hycop
        rcases hgen y hy1 hyu hycop with ⟨jy, sy, hjy, hsy, hyeq⟩
        by_cases h0 : jy = 0
        · subst h0; rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hsy.2.1] at hyeq
          exact hyeq ▸ hstab_in sy hsy
        · have hjy1 : jy = 1 := by omega
          subst hjy1; rw [Nat.pow_one, Nat.mul_comm a sy] at hyeq
          have hne0 := coprime_mul_mod_ne_zero (by omega) hsy.2.2.1 ha1 hau
          exact hyeq ▸ hsy.2.2.2 a ha_in ha1 hau hne0
    · -- General case d ≥ 3: a^2 ≤ a^(d-1) ≤ 12*p < r^2 => a < r => a^j is r-smooth and ≤ 12*p!
      have hd3 : 3 ≤ d := by omega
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
            ⟨_, _, h81p, _, _⟩
          have hr_sq_gt : 12 * p < r * r := by omega
          have ha_sq_le : a * a ≤ 12 * p := by
            calc a * a = a ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
              _ ≤ a ^ (d - 1) := Nat.pow_le_pow_right ha1 (by omega)
              _ ≤ 12 * p := ha_pow
          have ha_lt_r : a < r := by
            by_cases hge : r ≤ a
            · have : r * r ≤ a * a := Nat.mul_le_mul hge hge; omega
            · omega
          have ha_sm : IsSmooth r a := fun q _ hqd => Nat.lt_of_le_of_lt (Nat.le_of_dvd (by omega) hqd) ha_lt_r
          rcases hgen r hr1 hru hr_cop with ⟨j, s, hj, hs, hreq⟩
          have haj_le : a ^ j ≤ 4 * (3 * p) := by
            have : a ^ j ≤ a ^ (d - 1) := Nat.pow_le_pow_right ha1 (by omega)
            omega
          have haj_pos : 1 ≤ a ^ j := Nat.one_le_pow j a ha1
          have haj_cop : Nat.gcd (a ^ j) (3 * p) = 1 := gcd_pow_eq_one_ab (by omega) hacop j
          have haj_in : InCleanClosure (3 * p) ((a ^ j) % (3 * p)) :=
            inCleanClosure_of_r_smooth hu hru hmin (a ^ j) haj_pos haj_le haj_cop (isSmooth_pow ha_sm j)
          have haj_mod_cop : Nat.gcd ((a ^ j) % (3 * p)) (3 * p) = 1 := gcd_mod_eq_one (by omega) haj_cop
          have haj_mod_pos : 1 ≤ (a ^ j) % (3 * p) := by
            by_cases h0 : (a ^ j) % (3 * p) = 0; · rw [h0, Nat.gcd_zero_left] at haj_mod_cop; omega
            · omega
          have haj_mod_lt : (a ^ j) % (3 * p) < 3 * p := Nat.mod_lt _ (by omega)
          have hr_eq' : (s * ((a ^ j) % (3 * p))) % (3 * p) = r := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm s (a ^ j), ← hreq]
          have hne0 := coprime_mul_mod_ne_zero (by omega) hs.2.2.1 haj_mod_pos haj_mod_lt
          exact hin (hr_eq' ▸ hs.2.2.2 ((a ^ j) % (3 * p)) haj_in haj_mod_pos haj_mod_lt hne0)

/-! #### Part 2: General Half-Coset Pigeonhole Sumset Bridge (`m * |S| > p - 1`) & Klein 4-Group -/

private def unitIdxAB (p x : Nat) : Nat :=
  (x % 3 - 1) * (p - 1) + (x % p - 1)

private theorem unitIdxAB_lt {p x : Nat} (hp5 : 5 ≤ p) (hcop : Nat.gcd x (3 * p) = 1) :
    unitIdxAB p x < 2 * (p - 1) := by
  have hx3 : x % 3 ≠ 0 := by
    intro h0; have hg : 3 ∣ Nat.gcd x (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_right 3 p)
    rw [hcop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
  have hxp : x % p ≠ 0 := by
    intro h0; have hg : p ∣ Nat.gcd x (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left p 3)
    rw [hcop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
  have hlt3 : x % 3 < 3 := Nat.mod_lt x (by decide)
  have hltp : x % p < p := Nat.mod_lt x (by omega)
  dsimp only [unitIdxAB]
  have hcase : x % 3 - 1 = 0 ∨ x % 3 - 1 = 1 := by omega
  rcases hcase with h0 | h1
  · rw [h0, Nat.zero_mul, Nat.zero_add]; omega
  · rw [h1, Nat.one_mul]; omega

private theorem dvd_sub_of_mod_eq_ab {d a b : Nat} (hle : a ≤ b) (hmod : a % d = b % d) : d ∣ b - a := by
  by_cases hd0 : d = 0
  · subst hd0; simp at hmod; omega
  · have h1 := Nat.div_add_mod a d
    have h2 := Nat.div_add_mod b d
    have hdiv_le : a / d ≤ b / d := Nat.div_le_div_right hle
    refine ⟨b / d - a / d, ?_⟩
    have : d * (b / d - a / d) + d * (a / d) = d * (b / d) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega

private theorem unitIdxAB_inj {p x y : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hx1 : 1 ≤ x) (hxu : x < 3 * p) (hx_cop : Nat.gcd x (3 * p) = 1)
    (hy1 : 1 ≤ y) (hyu : y < 3 * p) (hy_cop : Nat.gcd y (3 * p) = 1)
    (heq : unitIdxAB p x = unitIdxAB p y) : x = y := by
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
  dsimp only [unitIdxAB] at heq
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
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop3p (dvd_sub_of_mod_eq_ab hle hmod3) (dvd_sub_of_mod_eq_ab hle hmodp)
    rcases h3pd with ⟨w, hw⟩
    by_cases hw0 : w = 0; · rw [hw0, Nat.mul_zero] at hw; omega
    · have : 3 * p * 1 ≤ 3 * p * w := Nat.mul_le_mul_left (3 * p) (by omega); omega
  · have h3pd : 3 * p ∣ x - y :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop3p (dvd_sub_of_mod_eq_ab (by omega) hmod3.symm) (dvd_sub_of_mod_eq_ab (by omega) hmodp.symm)
    rcases h3pd with ⟨w, hw⟩
    by_cases hw0 : w = 0; · rw [hw0, Nat.mul_zero] at hw; omega
    · have : 3 * p * 1 ≤ 3 * p * w := Nat.mul_le_mul_left (3 * p) (by omega); omega

private theorem exists_mod_inv_ab {u a : Nat} (hu : 3 ≤ u) (hcop : Nat.gcd a u = 1) :
    ∃ b, 1 ≤ b ∧ b < u ∧ Nat.gcd b u = 1 ∧ (a * b) % u = 1 := by
  let f : Nat → Nat := fun k => (a ^ k) % u
  rcases exists_eq_of_lt_bound u f (fun k _ => Nat.mod_lt _ (by omega)) with ⟨i, j, hij, _, hfeq⟩
  have hpow_cop := gcd_pow_eq_one_ab (by omega) hcop
  have ha_pos : 1 ≤ a := by
    by_cases h0 : a = 0; · rw [h0, Nat.gcd_zero_left] at hcop; omega
    · omega
  have hpow_pos : ∀ t, 1 ≤ a ^ t := fun t => Nat.one_le_pow t a ha_pos
  have hdiv_sub : u ∣ a ^ j - a ^ i :=
    dvd_sub_of_mod_eq_ab (Nat.pow_le_pow_right ha_pos (by omega)) hfeq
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

/-- **General Half-Coset Pigeonhole Sumset Bridge (`m * |S| > p - 1`) for `u = 3 * p`**:
For EVERY prime `p ≥ 5` and ANY index `d` (cyclic OR non-cyclic!), if `m` pairwise-disjoint
cosets `a_0 * S, ..., a_{m-1} * S` of `S = IsStabilizer (3 * p)` have `a_i ^ 2 ≤ 12 * p` and
total size `m * k > p - 1` (strictly more than half of `(ℤ/3pℤ)ˣ`), then `InCleanClosure (3 * p)`
is unconditionally FULL! -/
theorem inCleanClosure_full_of_three_mul_prime_of_half_cosets_small {p m k : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (hmk : p - 1 < m * k)
    (a : Nat → Nat) (f : Nat → Nat)
    (ha_range : ∀ i, i < m → 1 ≤ a i ∧ a i < 3 * p ∧ Nat.gcd (a i) (3 * p) = 1 ∧ a i * a i ≤ 12 * p)
    (hf_range : ∀ j, j < k → 1 ≤ f j ∧ f j < 3 * p ∧ Nat.gcd (f j) (3 * p) = 1)
    (hf_stab : ∀ j, j < k → IsStabilizer (3 * p) (f j))
    (hf_inj : ∀ j1 j2, j1 < k → j2 < k → f j1 = f j2 → j1 = j2)
    (hdisj : ∀ i1 i2 j1 j2, i1 < m → i2 < m → j1 < k → j2 < k → i1 ≠ i2 →
      (a i1 * f j1) % (3 * p) ≠ (a i2 * f j2) % (3 * p)) :
    ∀ x, 1 ≤ x → x < 3 * p → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x := by
  have hu : 3 ≤ 3 * p := by omega
  have hu2 : 2 ≤ 3 * p := by omega
  have hk_pos : 1 ≤ k := by
    by_cases h0 : k = 0; · rw [h0, Nat.mul_zero] at hmk; omega
    · omega
  -- Helper: U(t) = (a (t / k) * f (t % k)) % (3 * p) is injective on t < m * k!
  let U : Nat → Nat := fun t => (a (t / k) * f (t % k)) % (3 * p)
  have hU_unit : ∀ t, t < m * k → 1 ≤ U t ∧ U t < 3 * p ∧ Nat.gcd (U t) (3 * p) = 1 := by
    intro t ht
    have hdiv_lt : t / k < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k m]; exact ht)
    have hmod_lt : t % k < k := Nat.mod_lt t (by omega)
    have har := ha_range (t / k) hdiv_lt
    have hfr := hf_range (t % k) hmod_lt
    have hcop := gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) har.2.2.1 hfr.2.2)
    have hpos : 1 ≤ U t := by
      by_cases h0 : U t = 0; · dsimp only [U] at h0; rw [h0, Nat.gcd_zero_left] at hcop; omega
      · omega
    exact ⟨hpos, Nat.mod_lt _ (by omega), hcop⟩
  have hU_inj : ∀ t1 t2, t1 < m * k → t2 < m * k → U t1 = U t2 → t1 = t2 := by
    intro t1 t2 ht1 ht2 heq
    have hd1 : t1 / k < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k m]; exact ht1)
    have hd2 : t2 / k < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k m]; exact ht2)
    have hm1 : t1 % k < k := Nat.mod_lt t1 (by omega)
    have hm2 : t2 % k < k := Nat.mod_lt t2 (by omega)
    have hq_eq : t1 / k = t2 / k := by
      by_cases hne : t1 / k = t2 / k
      · exact hne
      · exact absurd heq (hdisj _ _ _ _ hd1 hd2 hm1 hm2 hne)
    have har := ha_range (t1 / k) hd1
    rcases exists_mod_inv_ab hu har.2.2.1 with ⟨ai, _, _, _, hai⟩
    have hcancel : ∀ z, z < 3 * p → (ai * ((a (t1 / k) * z) % (3 * p))) % (3 * p) = z := by
      intro z hz
      calc (ai * ((a (t1 / k) * z) % (3 * p))) % (3 * p)
          = ((a (t1 / k) * ai) * z) % (3 * p) := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm ai]
        _ = (((a (t1 / k) * ai) % (3 * p)) * (z % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
        _ = z := by rw [hai, Nat.mod_eq_of_lt hz, Nat.one_mul, Nat.mod_eq_of_lt hz]
    dsimp only [U] at heq
    rw [← hq_eq] at heq
    have hf_eq : f (t1 % k) = f (t2 % k) := by
      rw [← hcancel _ (hf_range _ hm1).2.1, heq, hcancel _ (hf_range _ hm2).2.1]
    have hr_eq : t1 % k = t2 % k := hf_inj _ _ hm1 hm2 hf_eq
    have h1 := Nat.div_add_mod t1 k
    have h2 := Nat.div_add_mod t2 k
    rw [hq_eq, hr_eq] at h1; omega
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
        ⟨_, _, h81p, _, _⟩
      have hr_sq_gt : 12 * p < r * r := by omega
      -- Choose modular inverse Uinv(t) for each t < m * k, and set V(t) = (r * Uinv(t)) % (3 * p)!
      let Uinv : Nat → Nat := fun t =>
        if h : t < m * k then (exists_mod_inv_ab hu (hU_unit t h).2.2).choose else 1
      have hUinv_spec : ∀ t (ht : t < m * k),
          1 ≤ Uinv t ∧ Uinv t < 3 * p ∧ Nat.gcd (Uinv t) (3 * p) = 1 ∧ (U t * Uinv t) % (3 * p) = 1 := by
        intro t ht
        dsimp only [Uinv]
        rw [dite_eq_left ht]
        exact (exists_mod_inv_ab hu (hU_unit t ht).2.2).choose_spec
      let V : Nat → Nat := fun t => (r * Uinv t) % (3 * p)
      have hV_unit : ∀ t, t < m * k → 1 ≤ V t ∧ V t < 3 * p ∧ Nat.gcd (V t) (3 * p) = 1 := by
        intro t ht
        have hi := hUinv_spec t ht
        have hcop := gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hr_cop hi.2.2.1)
        have hpos : 1 ≤ V t := by
          by_cases h0 : V t = 0; · dsimp only [V] at h0; rw [h0, Nat.gcd_zero_left] at hcop; omega
          · omega
        exact ⟨hpos, Nat.mod_lt _ (by omega), hcop⟩
      have hV_inj : ∀ t1 t2, t1 < m * k → t2 < m * k → V t1 = V t2 → t1 = t2 := by
        intro t1 t2 ht1 ht2 heq
        rcases exists_mod_inv_ab hu hr_cop with ⟨ri, _, _, _, hri⟩
        have hUinv_eq : Uinv t1 = Uinv t2 := by
          have hL : ∀ t (ht : t < m * k), (ri * V t) % (3 * p) = Uinv t := by
            intro t ht
            dsimp only [V]
            calc (ri * ((r * Uinv t) % (3 * p))) % (3 * p)
                = ((r * ri) * Uinv t) % (3 * p) := by
                    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm ri r]
              _ = (((r * ri) % (3 * p)) * (Uinv t % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
              _ = Uinv t := by rw [hri, Nat.mod_eq_of_lt (hUinv_spec t ht).2.1, Nat.one_mul, Nat.mod_eq_of_lt (hUinv_spec t ht).2.1]
          rw [← hL t1 ht1, heq, hL t2 ht2]
        have hU_eq : U t1 = U t2 := by
          have h1 := (hUinv_spec t1 ht1).2.2.2
          have h2 := (hUinv_spec t2 ht2).2.2.2
          calc U t1 = (U t1 * 1) % (3 * p) := by rw [Nat.mul_one, Nat.mod_eq_of_lt (hU_unit t1 ht1).2.1]
            _ = (U t1 * ((U t2 * Uinv t2) % (3 * p))) % (3 * p) := by rw [h2]
            _ = (U t2 * (U t1 * Uinv t1)) % (3 * p) := by
                  rw [Nat.mul_mod (U t1), Nat.mod_mod (U t2 * Uinv t2), ← Nat.mul_mod (U t1), ← hUinv_eq]; congr 1; ac_rfl
            _ = (U t2 % (3 * p) * ((U t1 * Uinv t1) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
            _ = U t2 := by rw [h1, Nat.mod_eq_of_lt (hU_unit t2 ht2).2.1, Nat.mul_one, Nat.mod_eq_of_lt (hU_unit t2 ht2).2.1]
        exact hU_inj t1 t2 ht1 ht2 hU_eq
      -- Pigeonhole: 2 * (m * k) ≥ 2 * (p - 1) + 1 elements in [0, 2*(p-1)) => ∃ t1, t2 < m*k, U t1 = V t2!
      let g : Nat → Nat := fun s =>
        if s < m * k then unitIdxAB p (U s) else unitIdxAB p (V (s - m * k))
      have hg_lt : ∀ s, s ≤ 2 * (p - 1) → g s < 2 * (p - 1) := by
        intro s hs
        dsimp only [g]
        split
        · rename_i h1; exact unitIdxAB_lt hp5 (hU_unit s h1).2.2
        · rename_i h1; exact unitIdxAB_lt hp5 (hV_unit (s - m * k) (by omega)).2.2
      rcases exists_eq_of_lt_bound (2 * (p - 1)) g hg_lt with ⟨s1, s2, hs12, hs2le, hgeq⟩
      have hhit : ∃ t1 t2, t1 < m * k ∧ t2 < m * k ∧ U t1 = V t2 := by
        by_cases h1 : s1 < m * k
        · by_cases h2 : s2 < m * k
          · exfalso
            dsimp only [g] at hgeq; rw [ite_eq_left h1, ite_eq_left h2] at hgeq
            have hu1 := hU_unit s1 h1; have hu2' := hU_unit s2 h2
            have := hU_inj s1 s2 h1 h2 (unitIdxAB_inj hp hp5 hu1.1 hu1.2.1 hu1.2.2 hu2'.1 hu2'.2.1 hu2'.2.2 hgeq); omega
          · dsimp only [g] at hgeq; rw [ite_eq_left h1, ite_eq_right h2] at hgeq
            have hu1 := hU_unit s1 h1; have hv2 := hV_unit (s2 - m * k) (by omega)
            exact ⟨s1, s2 - m * k, h1, by omega, unitIdxAB_inj hp hp5 hu1.1 hu1.2.1 hu1.2.2 hv2.1 hv2.2.1 hv2.2.2 hgeq⟩
        · exfalso
          have h2 : ¬ s2 < m * k := by omega
          dsimp only [g] at hgeq; rw [ite_eq_right h1, ite_eq_right h2] at hgeq
          have hv1 := hV_unit (s1 - m * k) (by omega); have hv2 := hV_unit (s2 - m * k) (by omega)
          have := hV_inj (s1 - m * k) (s2 - m * k) (by omega) (by omega)
            (unitIdxAB_inj hp hp5 hv1.1 hv1.2.1 hv1.2.2 hv2.1 hv2.2.1 hv2.2.2 hgeq); omega
      -- Now U t1 = V t2 => r ≡ U t1 * U t2 ≡ (a i1 * a i2) * (f j1 * f j2) (mod 3 * p)!
      rcases hhit with ⟨t1, t2, ht1, ht2, hUV⟩
      have hr_prod : (U t1 * U t2) % (3 * p) = r := by
        calc (U t1 * U t2) % (3 * p)
            = (V t2 * U t2) % (3 * p) := by rw [hUV]
          _ = (((r * Uinv t2) % (3 * p)) * U t2) % (3 * p) := rfl
          _ = (r * (U t2 * Uinv t2)) % (3 * p) := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
          _ = (r % (3 * p) * ((U t2 * Uinv t2) % (3 * p))) % (3 * p) := Nat.mul_mod _ _ _
          _ = r := by rw [(hUinv_spec t2 ht2).2.2.2, Nat.mod_eq_of_lt hru, Nat.mul_one, Nat.mod_eq_of_lt hru]
      let i1 := t1 / k; let j1 := t1 % k
      let i2 := t2 / k; let j2 := t2 % k
      have hi1 : i1 < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k m]; exact ht1)
      have hi2 : i2 < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k m]; exact ht2)
      have hj1 : j1 < k := Nat.mod_lt t1 (by omega)
      have hj2 : j2 < k := Nat.mod_lt t2 (by omega)
      have ha1r := ha_range i1 hi1
      have ha2r := ha_range i2 hi2
      have ha1_lt_r : a i1 < r := by
        by_cases hge : r ≤ a i1; · have : r * r ≤ a i1 * a i1 := Nat.mul_le_mul hge hge; omega
        · omega
      have ha2_lt_r : a i2 < r := by
        by_cases hge : r ≤ a i2; · have : r * r ≤ a i2 * a i2 := Nat.mul_le_mul hge hge; omega
        · omega
      have ha1_in : InCleanClosure (3 * p) (a i1) := hmin (a i1) ha1r.1 ha1_lt_r ha1r.2.2.1
      have ha2_in : InCleanClosure (3 * p) (a i2) := hmin (a i2) ha2r.1 ha2_lt_r ha2r.2.2.1
      have ha12_le : a i1 * a i2 ≤ 4 * (3 * p) := by
        by_cases hgt : 12 * p < a i1 * a i2
        · have h1 : (12 * p) * (12 * p) < (a i1 * a i2) * (a i1 * a i2) := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
          have h2 : (a i1 * a i2) * (a i1 * a i2) = (a i1 * a i1) * (a i2 * a i2) := by ac_rfl
          have h3 : (a i1 * a i1) * (a i2 * a i2) ≤ (12 * p) * (12 * p) := Nat.mul_le_mul ha1r.2.2.2 ha2r.2.2.2
          omega
        · omega
      have ha12_cop : Nat.gcd ((a i1 * a i2) % (3 * p)) (3 * p) = 1 :=
        gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) ha1r.2.2.1 ha2r.2.2.1)
      have ha12_pos : 1 ≤ (a i1 * a i2) % (3 * p) := by
        by_cases h0 : (a i1 * a i2) % (3 * p) = 0; · rw [h0, Nat.gcd_zero_left] at ha12_cop; omega
        · omega
      have ha12_in : InCleanClosure (3 * p) ((a i1 * a i2) % (3 * p)) :=
        InCleanClosure.of_mul (u := 3 * p) ha1_in ha2_in ha12_le (by omega)
      have hf12_stab : IsStabilizer (3 * p) ((f j1 * f j2) % (3 * p)) :=
        isStabilizer_mul hu2 (hf_stab j1 hj1) (hf_stab j2 hj2)
      have hr_final : (((f j1 * f j2) % (3 * p)) * ((a i1 * a i2) % (3 * p))) % (3 * p) = r := by
        rw [← Nat.mul_mod, ← hr_prod]
        dsimp only [U, i1, j1, i2, j2]
        rw [← Nat.mul_mod]
        congr 1; ac_rfl
      have hne0 := coprime_mul_mod_ne_zero (by omega) hf12_stab.2.2.1 ha12_pos (Nat.mod_lt _ (by omega))
      exact hin (hr_final ▸ hf12_stab.2.2.2 ((a i1 * a i2) % (3 * p)) ha12_in ha12_pos (Nat.mod_lt _ (by omega)) hne0)

/-- **Index-4 Klein-Four / Two-Small-Cosets Collapse for `u = 3 * p`**:
For EVERY prime `p ≥ 5`, if `IsStabilizer (3 * p)` has index `≤ 4` (`2 * (p - 1) ≤ 4 * k`) AND
there exist two units `a1, a2` with `a1^2 ≤ 12 * p`, `a2^2 ≤ 12 * p` lying in two distinct
non-trivial cosets of `S` (automatically satisfied in the Klein 4-group case `ℤ/2ℤ × ℤ/2ℤ`),
then `InCleanClosure (3 * p)` is unconditionally FULL! -/
theorem inCleanClosure_full_of_three_mul_prime_of_klein_four {p k a1 a2 : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (h4k : 2 * (p - 1) ≤ 4 * k)
    (f : Nat → Nat)
    (hf_range : ∀ j, j < k → 1 ≤ f j ∧ f j < 3 * p ∧ Nat.gcd (f j) (3 * p) = 1)
    (hf_stab : ∀ j, j < k → IsStabilizer (3 * p) (f j))
    (hf_inj : ∀ j1 j2, j1 < k → j2 < k → f j1 = f j2 → j1 = j2)
    (ha1 : 1 ≤ a1 ∧ a1 < 3 * p ∧ Nat.gcd a1 (3 * p) = 1 ∧ a1 * a1 ≤ 12 * p)
    (ha2 : 1 ≤ a2 ∧ a2 < 3 * p ∧ Nat.gcd a2 (3 * p) = 1 ∧ a2 * a2 ≤ 12 * p)
    (h01 : ∀ j1 j2, j1 < k → j2 < k → (1 * f j1) % (3 * p) ≠ (a1 * f j2) % (3 * p))
    (h02 : ∀ j1 j2, j1 < k → j2 < k → (1 * f j1) % (3 * p) ≠ (a2 * f j2) % (3 * p))
    (h12 : ∀ j1 j2, j1 < k → j2 < k → (a1 * f j1) % (3 * p) ≠ (a2 * f j2) % (3 * p)) :
    ∀ x, 1 ≤ x → x < 3 * p → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x := by
  let a : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then a1 else a2
  apply inCleanClosure_full_of_three_mul_prime_of_half_cosets_small hp hp5 (by omega : p - 1 < 3 * k) a f
  · intro i hi
    dsimp only [a]
    by_cases h0 : i = 0
    · rw [ite_eq_left h0]; exact ⟨by decide, by omega, by simp, by omega⟩
    · by_cases h1 : i = 1
      · rw [ite_eq_right h0, ite_eq_left h1]; exact ha1
      · rw [ite_eq_right h0, ite_eq_right h1]; exact ha2
  · exact hf_range
  · exact hf_stab
  · exact hf_inj
  · intro i1 i2 j1 j2 hi1 hi2 hj1 hj2 hne
    dsimp only [a]
    by_cases h10 : i1 = 0
    · rw [ite_eq_left h10]
      by_cases h21 : i2 = 1
      · rw [ite_eq_right (by omega : ¬ i2 = 0), ite_eq_left h21]; exact h01 j1 j2 hj1 hj2
      · rw [ite_eq_right (by omega : ¬ i2 = 0), ite_eq_right h21]; exact h02 j1 j2 hj1 hj2
    · by_cases h11 : i1 = 1
      · rw [ite_eq_right h10, ite_eq_left h11]
        by_cases h20 : i2 = 0
        · rw [ite_eq_left h20]; exact fun h => h01 j2 j1 hj2 hj1 h.symm
        · rw [ite_eq_right h20, ite_eq_right (by omega : ¬ i2 = 1)]; exact h12 j1 j2 hj1 hj2
      · rw [ite_eq_right h10, ite_eq_right h11]
        by_cases h20 : i2 = 0
        · rw [ite_eq_left h20]; exact fun h => h02 j2 j1 hj2 hj1 h.symm
        · rw [ite_eq_right h20, ite_eq_left (by omega : i2 = 1)]; exact fun h => h12 j2 j1 hj2 hj1 h.symm

end OeisA380328
