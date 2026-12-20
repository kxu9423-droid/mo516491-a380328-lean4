/-
  MO516491 / OEIS A380328 — Pure Lean 4.36.0 Verification of:
    Part A: Task H Theorem U1 (Reverse Absorption) & Unconditional Corollaries
    Part B: Task J Gap A Left-End External NQR Lockout, Roughness Obstruction & (2-adic, mod q) Coupling
  Zero Mathlib, zero external imports, zero `sorry`/`admit`/`axiom`/`native_decide`.
  Strictly standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

  Formalized Theorems:
  1.  `two_in_stab`                        : `InStab u g 2`
  2.  `coset_min_le_half_u`                : Every unit coset `xH` has a representative `r ≤ u / 2` (`2 * r < u`)
  3.  `u1_reverse_absorption`              : Task H U1: `r_a ∈ aH ∧ r_a * M < 4 * u → InStab u g a` (no `a ∈ C` needed)
  4.  `u1_nonstab_mul_M_ge_four_u`         : `¬ InStab u g a → 4 * u ≤ a * M` (hence `q_H * M ≥ 4u` and `pmin * M ≥ 4u`)
  5.  `u1_M_sq_ge_four_u`                  : `4 * u ≤ M * M` (i.e. `M(H) ≥ 2√u`)
  6.  `u1_le_eight_in_stab`                : `∀ a ≤ 8, Nat.Coprime a u → InStab u g a` (100% unconditional)
  7.  `general_reef_u_is_qr`               : For any quadratic-reef prime `q` with `g q = false` and `2^(L-1) ≤ 3*u`, `IsQR q (u % q)`
  8.  `general_reef_external_nqr_lockout`  : Every clean `c` with `2^(L-1) * c ≤ 3 * u` satisfies `IsQR q (c % q)`
  9.  `general_reef_roughness_lock`        : Any `N = c + j*u < 4*u` (`c ∈ C`, `N ∈ -Q_q`) has a prime factor `R > 3*u / 2^(L-1)` with `g R = true` and cofactor `3*(N/R) < 4*2^(L-1)`
  10. `general_reef_2adic_modq_coupling`   : `c ∈ C ∧ c + j*u < 4*u ∧ 2^L ∣ (c + j*u) → IsQR q ((c + j*u) % q)`
  11. `reef_q23_47_71_hypotheses_verified` : Machine-checked verification that `q ∈ {23, 47, 71}` satisfy `IsQuadraticReefPrime`
  12. `reef_q23_combined_squeeze`          : Combined `q = 23` squeeze: `4 * u ≤ 23 * M`, `1024 * c ≤ 3 * u → IsQR 23 (c % 23)`, roughness cofactor `≤ 1365`, and `2^11 ∣ (c + j*u) → IsQR 23 ((c + j*u) % 23)`
-/

namespace MO516491.TaskHAndReefLockout

/-! ## Section 1: Self-Contained Core Definitions & Arithmetic Helpers -/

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

private theorem one_in_stab {u : Nat} {g : Nat → Bool} : InStab u g 1 := by
  refine ⟨Nat.coprime_one_left u, fun x _ => ?_⟩
  rw [Nat.one_mul]

private theorem stab_mul {u : Nat} {g : Nat → Bool} {a b : Nat}
    (ha : InStab u g a) (hb : InStab u g b) : InStab u g (a * b) := by
  refine ⟨Nat.Coprime.mul_left ha.1 hb.1, fun x hx => ?_⟩
  rw [Nat.mul_assoc, ha.2 (b * x) (Nat.Coprime.mul_left hb.1 hx), hb.2 x hx]

private theorem stab_pow {u : Nat} {g : Nat → Bool} {a : Nat}
    (ha : InStab u g a) : ∀ k : Nat, InStab u g (a ^ k)
  | 0 => by simpa using one_in_stab
  | k + 1 => by
      rw [Nat.pow_succ]
      exact stab_mul (stab_pow ha k) ha

private theorem stab_of_mod_eq {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {a b : Nat} (hmod : a % u = b % u) (hb : InStab u g b) : InStab u g a := by
  have ha_cop : Nat.Coprime a u := coprime_of_mod_eq hmod hb.1
  refine ⟨ha_cop, fun x hx => ?_⟩
  have hax_mod : (a * x) % u = (b * x) % u := by
    rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  rw [hw.g_periodic (a * x) (b * x) (Nat.Coprime.mul_left ha_cop hx) hax_mod]
  exact hb.2 x hx

/-! ### Modular Inverse via Pigeonhole on `(ℤ/uℤ)` -/

private theorem pigeonhole_fin : ∀ (n : Nat) (f : Nat → Nat), (∀ i ≤ n, f i < n) →
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
      intro f hbound
      have := hbound 0 (Nat.le_refl 0)
      omega
  | succ m ih =>
      intro f hbound
      by_cases hex : ∃ i ≤ m, f i = m
      · rcases hex with ⟨i0, hi0, hfi0⟩
        by_cases hex2 : ∃ j ≤ m + 1, j ≠ i0 ∧ f j = m
        · rcases hex2 with ⟨j0, hj0, hne, hfj0⟩
          by_cases hlt : i0 < j0
          · exact ⟨i0, j0, hlt, hj0, by rw [hfi0, hfj0]⟩
          · exact ⟨j0, i0, by omega, by omega, by rw [hfj0, hfi0]⟩
        · let f' : Nat → Nat := fun k => if k = i0 then f (m + 1) else f k
          have hf'_bound : ∀ k ≤ m, f' k < m := by
            intro k hk
            dsimp only [f']
            split
            · have hlt := hbound (m + 1) (Nat.le_refl (m + 1))
              have hne : f (m + 1) ≠ m := fun heq =>
                hex2 ⟨m + 1, Nat.le_refl (m + 1), by omega, heq⟩
              omega
            · rename_i hki
              have hlt := hbound k (by omega)
              have hne : f k ≠ m := fun heq =>
                hex2 ⟨k, by omega, hki, heq⟩
              omega
          rcases ih f' hf'_bound with ⟨i, j, hij, hjm, hfeq⟩
          dsimp only [f'] at hfeq
          by_cases hi : i = i0
          · have h1 : (if i = i0 then f (m + 1) else f i) = f (m + 1) := by simp [hi]
            have hj : j ≠ i0 := by omega
            have h2 : (if j = i0 then f (m + 1) else f j) = f j := by simp [hj]
            rw [h1, h2] at hfeq
            exact ⟨j, m + 1, by omega, Nat.le_refl (m + 1), hfeq.symm⟩
          · have h1 : (if i = i0 then f (m + 1) else f i) = f i := by simp [hi]
            rw [h1] at hfeq
            by_cases hj : j = i0
            · have h2 : (if j = i0 then f (m + 1) else f j) = f (m + 1) := by simp [hj]
              rw [h2] at hfeq
              exact ⟨i, m + 1, by omega, Nat.le_refl (m + 1), hfeq⟩
            · have h2 : (if j = i0 then f (m + 1) else f j) = f j := by simp [hj]
              rw [h2] at hfeq
              exact ⟨i, j, hij, by omega, hfeq⟩
      · have hf_bound : ∀ i ≤ m, f i < m := by
          intro i hi
          have hlt := hbound i (by omega)
          have hne : f i ≠ m := fun heq => hex ⟨i, hi, heq⟩
          omega
        rcases ih f hf_bound with ⟨i, j, hij, hjm, hfeq⟩
        exact ⟨i, j, hij, by omega, hfeq⟩

private theorem exists_mod_inv {a u : Nat} (hu : 2 ≤ u) (hcop : Nat.Coprime a u) :
    ∃ x, Nat.Coprime x u ∧ (a * x) % u = 1 := by
  let f : Nat → Nat := fun k => (a ^ k) % u
  have hbound : ∀ k ≤ u, f k < u := fun k _ => Nat.mod_lt _ (by omega)
  rcases pigeonhole_fin u f hbound with ⟨i, j, hij, _, hfeq⟩
  dsimp only [f] at hfeq
  have ha_pos : 1 ≤ a := by
    by_cases h0 : a = 0
    · rw [h0] at hcop; unfold Nat.Coprime at hcop; simp at hcop; omega
    · omega
  have hdvd : u ∣ (a ^ j - a ^ i) := by
    have hle : a ^ i ≤ a ^ j := Nat.pow_le_pow_right ha_pos (Nat.le_of_lt hij)
    have hmod_sub : (a ^ j - a ^ i) % u = 0 := by
      have h1 : a ^ j = u * (a ^ j / u) + a ^ j % u := (Nat.div_add_mod (a ^ j) u).symm
      have h2 : a ^ i = u * (a ^ i / u) + a ^ i % u := (Nat.div_add_mod (a ^ i) u).symm
      have hq : a ^ i / u ≤ a ^ j / u := Nat.div_le_div_right hle
      have hdiff : a ^ j - a ^ i = u * (a ^ j / u - a ^ i / u) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hdiff, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hmod_sub
  have hfact : a ^ j - a ^ i = a ^ i * (a ^ (j - i) - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add]
    have : i + (j - i) = j := by omega
    rw [this]
  rw [hfact] at hdvd
  have hcop_ai : Nat.Coprime u (a ^ i) := (Nat.Coprime.pow_left i hcop).symm
  have hdvd_sub : u ∣ (a ^ (j - i) - 1) := hcop_ai.dvd_of_dvd_mul_left hdvd
  have hpow_ge : 1 ≤ a ^ (j - i) := Nat.one_le_pow (j - i) a ha_pos
  have hmod1 : (a ^ (j - i)) % u = 1 := by
    rcases hdvd_sub with ⟨k, hk⟩
    have hre : a ^ (j - i) = 1 + u * k := by omega
    rw [hre, Nat.mul_comm u k, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  let x := a ^ (j - i - 1)
  have hax : a * x = a ^ (j - i) := by
    dsimp only [x]
    have hji : j - i = (j - i - 1) + 1 := by omega
    have hstep : a * a ^ (j - i - 1) = a ^ ((j - i - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [← hji] at hstep
    exact hstep
  refine ⟨x, Nat.Coprime.pow_left _ hcop, ?_⟩
  rw [hax, hmod1]

private theorem stab_inv_exists {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {h : Nat} (hh : InStab u g h) : ∃ hinv, InStab u g hinv ∧ (h * hinv) % u = 1 := by
  have hu2 : 2 ≤ u := by have := hw.u_ge_three; omega
  rcases exists_mod_inv hu2 hh.1 with ⟨hinv, hcop_inv, hmul1⟩
  refine ⟨hinv, ⟨hcop_inv, fun x hx => ?_⟩, hmul1⟩
  have hstep1 := hh.2 (hinv * x) (Nat.Coprime.mul_left hcop_inv hx)
  have hmod : (h * (hinv * x)) % u = x % u := by
    rw [← Nat.mul_assoc, Nat.mul_mod, hmul1, Nat.one_mul, Nat.mod_mod]
  have hper := hw.g_periodic (h * (hinv * x)) x
    (Nat.Coprime.mul_left hh.1 (Nat.Coprime.mul_left hcop_inv hx)) hmod
  rw [← hstep1, hper]

/-! ## Section 2: Task H Theorem U1 (Reverse Absorption) & Corollaries -/

/-- Every unit coset `xH` contains a representative `r ≤ u / 2` (in fact `2 * r < u`). -/
theorem coset_min_le_half_u {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    (x : Nat) (hx : Nat.Coprime x u) :
    ∃ h, InStab u g h ∧ 1 ≤ (h * x) % u ∧ (h * x) % u ≤ u / 2 := by
  have hu3 := hw.u_ge_three
  have hodd := hw.u_odd
  suffices hrec : ∀ r, 1 ≤ r → r < u →
      (∃ h, InStab u g h ∧ (h * x) % u = r) →
      ∃ h, InStab u g h ∧ 1 ≤ (h * x) % u ∧ (h * x) % u ≤ u / 2 by
    have hr0_pos := mod_pos_of_coprime (by omega) hx
    have hr0_lt := Nat.mod_lt x (by omega : 0 < u)
    exact hrec (x % u) hr0_pos hr0_lt ⟨1, one_in_stab, by rw [Nat.one_mul]⟩
  intro r
  refine Nat.strongRecOn r (fun r ih => ?_)
  intro hr_pos hr_lt ⟨h, hh, hmod⟩
  by_cases hle : r ≤ u / 2
  · exact ⟨h, hh, by omega, by omega⟩
  · let r' := 2 * r - u
    have hr'_pos : 1 ≤ r' := by omega
    have hr'_lt_r : r' < r := by omega
    have hr'_lt_u : r' < u := by omega
    have h2h : InStab u g (2 * h) := stab_mul (two_in_stab hw) hh
    have h2mod : ((2 * h) * x) % u = r' := by
      rw [Nat.mul_assoc, Nat.mul_mod, hmod, ← Nat.mod_eq_of_lt hr_lt, ← Nat.mul_mod]
      have hre : 2 * r = r' + 1 * u := by omega
      rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr'_lt_u]
    exact ih r' hr'_lt_r hr'_pos hr'_lt_u ⟨2 * h, h2h, h2mod⟩

/-- Predicate: `M` is an upper bound on `M(H)`, i.e. every unit coset `xH` has a
    representative in `[1, M]`. -/
def CosetMinBounded (u : Nat) (g : Nat → Bool) (M : Nat) : Prop :=
  ∀ x, Nat.Coprime x u → ∃ h, InStab u g h ∧ 1 ≤ (h * x) % u ∧ (h * x) % u ≤ M

theorem cosetMinBounded_half_u {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g) :
    CosetMinBounded u g (u / 2) :=
  fun x hx => coset_min_le_half_u hw x hx

/-- **Task H — Theorem U1 (Reverse Absorption, 100% Unconditional)**:
    If every coset `xH` has a representative `≤ M`, and `a` has a coset representative
    `r_a ∈ aH` (`1 ≤ r_a`, `(h0 * a) % u = r_a % u` for some `h0 ∈ H`) with `r_a * M < 4 * u`,
    then `a ∈ H` (with NO assumption that `a ∈ C`). -/
theorem u1_reverse_absorption {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {M a r_a h0 : Nat}
    (hM : CosetMinBounded u g M)
    (ha : Nat.Coprime a u)
    (hh0 : InStab u g h0)
    (hr_pos : 1 ≤ r_a)
    (hr_mod : (h0 * a) % u = r_a % u)
    (hbound : r_a * M < 4 * u) :
    InStab u g a := by
  have hu2 : 2 ≤ u := by have := hw.u_ge_three; omega
  have hr_cop : Nat.Coprime r_a u :=
    coprime_of_mod_eq hr_mod.symm (Nat.Coprime.mul_left hh0.1 ha)
  have hgra : g r_a = true := by
    rcases exists_mod_inv hu2 hr_cop with ⟨y, hy_cop, hray⟩
    rcases hM y hy_cop with ⟨h, hh, hry_pos, hry_le⟩
    let ry := (h * y) % u
    have hry_cop : Nat.Coprime ry u := coprime_mod_self (Nat.Coprime.mul_left hh.1 hy_cop)
    have hprod_lt : r_a * ry < 4 * u :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left r_a hry_le) hbound
    have hmul := hw.g_mul_window r_a ry hr_cop hry_cop hr_pos hry_pos hprod_lt
    have hmod_h : (r_a * ry) % u = h % u := by
      dsimp only [ry]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hcomm : r_a * (h * y) = h * (r_a * y) := by
        rw [← Nat.mul_assoc, Nat.mul_comm r_a h, Nat.mul_assoc]
      rw [hcomm, Nat.mul_mod, hray, Nat.mul_one, Nat.mod_mod]
    have hper := hw.g_periodic (r_a * ry) h (Nat.Coprime.mul_left hr_cop hry_cop) hmod_h
    have hgh : g h = true := by
      have := hh.2 1 (Nat.coprime_one_left u)
      rw [Nat.mul_one, hw.g_one] at this
      exact this
    rw [hper, hgh] at hmul
    cases hval : g r_a
    · rw [hval] at hmul; simp at hmul
    · rfl
  have hr_stab : InStab u g r_a := by
    refine ⟨hr_cop, fun x hx => ?_⟩
    rcases hM x hx with ⟨h, hh, hrx_pos, hrx_le⟩
    let rx := (h * x) % u
    have hrx_cop : Nat.Coprime rx u := coprime_mod_self (Nat.Coprime.mul_left hh.1 hx)
    have hprod_lt : r_a * rx < 4 * u :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left r_a hrx_le) hbound
    have hmul := hw.g_mul_window r_a rx hr_cop hrx_cop hr_pos hrx_pos hprod_lt
    rw [hgra, Bool.true_and] at hmul
    have hmod1 : (r_a * rx) % u = (h * (r_a * x)) % u := by
      dsimp only [rx]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hcomm : r_a * (h * x) = h * (r_a * x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm r_a h, Nat.mul_assoc]
      rw [hcomm]
    have hper1 := hw.g_periodic (r_a * rx) (h * (r_a * x))
      (Nat.Coprime.mul_left hr_cop hrx_cop) hmod1
    rw [hper1, hh.2 (r_a * x) (Nat.Coprime.mul_left hr_cop hx)] at hmul
    have hper2 := hw.g_periodic rx (h * x) hrx_cop (Nat.mod_mod (h * x) u)
    rw [hper2, hh.2 x hx] at hmul
    exact hmul
  rcases stab_inv_exists hw hh0 with ⟨h0inv, hh0inv, hmul1⟩
  have hprod_stab : InStab u g (h0inv * r_a) := stab_mul hh0inv hr_stab
  have ha_mod : a % u = (h0inv * r_a) % u := by
    rw [Nat.mul_mod, ← hr_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm h0inv h0,
      Nat.mul_mod, hmul1, Nat.one_mul, Nat.mod_mod]
  exact stab_of_mod_eq hw ha_mod hprod_stab

/-- **Corollary U1.1**: Any unit `a ∉ H` satisfies `4 * u ≤ a * M` (hence `q_H * M(H) ≥ 4u`
    and `pmin * M(H) ≥ 4u`). -/
theorem u1_nonstab_mul_M_ge_four_u {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {M a : Nat} (hM : CosetMinBounded u g M)
    (ha : Nat.Coprime a u) (ha_pos : 1 ≤ a) (hnot : ¬ InStab u g a) :
    4 * u ≤ a * M := by
  by_cases hlt : a * M < 4 * u
  · exfalso
    exact hnot (u1_reverse_absorption hw hM ha one_in_stab ha_pos (by rw [Nat.one_mul]) hlt)
  · omega

/-- **Corollary U1.2**: `4 * u ≤ M * M` (i.e. `M(H) ≥ 2√u` unconditionally). -/
theorem u1_M_sq_ge_four_u {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {M : Nat} (hM : CosetMinBounded u g M) :
    4 * u ≤ M * M := by
  by_cases hlt : M * M < 4 * u
  · exfalso
    rcases hw.g_nontrivial with ⟨x, hx_cop, hgx⟩
    rcases hM x hx_cop with ⟨h, hh, hrx_pos, hrx_le⟩
    have hbound : ((h * x) % u) * M < 4 * u :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right M hrx_le) hlt
    have hx_stab : InStab u g x :=
      u1_reverse_absorption hw hM hx_cop hh hrx_pos (Nat.mod_mod _ u).symm hbound
    have hg1 := hx_stab.2 1 (Nat.coprime_one_left u)
    rw [Nat.mul_one, hw.g_one] at hg1
    rw [hg1] at hgx
    contradiction
  · omega

/-- **Corollary U1.3**: Every unit `a ≤ 8` lies unconditionally in the stabilizer `H`. -/
theorem u1_le_eight_in_stab {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {a : Nat} (ha_pos : 1 ≤ a) (ha_le : a ≤ 8) (ha_cop : Nat.Coprime a u) :
    InStab u g a := by
  have hM := cosetMinBounded_half_u hw
  have hodd := hw.u_odd
  have hbound : a * (u / 2) < 4 * u := by
    have h8 : 8 * (u / 2) < 4 * u := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (u / 2) ha_le) h8
  exact u1_reverse_absorption hw hM ha_cop one_in_stab ha_pos (by rw [Nat.one_mul]) hbound

/-! ## Section 3: Task J — General Quadratic-Reef External NQR Lockout & Roughness Obstruction -/

/-- Quadratic residue predicate modulo `q` (for nonzero residue `r % q ≠ 0`). -/
def IsQR (q r : Nat) : Prop :=
  r % q ≠ 0 ∧ ∃ x, x < q ∧ (x * x) % q = r % q

/-- Structure capturing a quadratic-reef prime `q ≥ 7` (such as `q ∈ {23, 47, 71}`):
    `q` is an odd prime `≥ 7` with `L = (q - 1) / 2`, `-1` is a non-residue mod `q`,
    `⟨2⟩ mod q` equals the full quadratic residue subgroup `Q_q`, and `IsQR q` is multiplicative. -/
structure IsQuadraticReefPrime (q : Nat) : Prop where
  q_prime : IsPrime q
  q_ge_seven : 7 ≤ q
  q_odd : q % 2 = 1
  neg_one_nqr : ¬ IsQR q (q - 1)
  qr_iff_pow2 : ∀ r, 1 ≤ r → r < q →
    (IsQR q r ↔ ∃ t, t < (q - 1) / 2 ∧ (2 ^ t) % q = r)
  qr_mul : ∀ a b, a % q ≠ 0 → b % q ≠ 0 →
    (IsQR q (a * b) ↔ (IsQR q a ↔ IsQR q b))

private theorem g_pow2_mul {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {c : Nat} (hc_cop : Nat.Coprime c u) (hgc : g c = true) (t : Nat) :
    g (2 ^ t * c) = true := by
  have h2t : InStab u g (2 ^ t) := stab_pow (two_in_stab hw) t
  rw [h2t.2 c hc_cop, hgc]

private theorem g_of_dvd_clean {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {d N : Nat} (hd_pos : 1 ≤ d) (hdvd : d ∣ N)
    (hN_pos : 1 ≤ N) (hN_lt : N < 4 * u) (hN_cop : Nat.Coprime N u) (hgN : g N = true) :
    g d = true := by
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_cases h0 : k = 0
    · rw [h0, Nat.mul_zero] at hk; omega
    · omega
  rw [hk] at hN_cop hN_lt hgN
  have hcop_pair := Nat.coprime_mul_iff_left.mp hN_cop
  have hmul := hw.g_mul_window d k hcop_pair.1 hcop_pair.2 hd_pos hk_pos hN_lt
  rw [hgN] at hmul
  cases hgd : g d
  · rw [hgd] at hmul; simp at hmul
  · rfl

/-- **Theorem J1**: On any quadratic-reef prime `q` with `g q = false`, `q ∤ u`, and
    `2^((q-1)/2 - 1) < 3 * u`, we necessarily have `IsQR q (u % q)` (equivalently `-u ∈ -Q_q`). -/
theorem general_reef_u_is_qr {u q : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq : IsQuadraticReefPrime q)
    (hq_not_dvd : u % q ≠ 0) (hgq : g q = false)
    (hpow_lt : 2 ^ ((q - 1) / 2 - 1) < 3 * u) :
    IsQR q (u % q) := by
  have hq7 := hq.q_ge_seven
  have hq_odd := hq.q_odd
  let r := q - (u % q)
  have hr_pos : 1 ≤ r := by
    have := Nat.mod_lt u (by omega : 0 < q)
    omega
  have hr_lt : r < q := by omega
  have hr_nqr : ¬ IsQR q r := by
    intro hqr
    rcases (hq.qr_iff_pow2 r hr_pos hr_lt).mp hqr with ⟨t, ht_lt, ht_mod⟩
    have ht_le : t ≤ (q - 1) / 2 - 1 := by omega
    have h2t_lt : 2 ^ t < 3 * u :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) ht_le) hpow_lt
    have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
    have hcop2t : Nat.Coprime (2 ^ t) u := Nat.Coprime.pow_left t (coprime_two_of_odd hw.u_odd)
    have hg2t : g (2 ^ t) = true := by
      have := g_pow2_mul hw (Nat.coprime_one_left u) hw.g_one t
      simpa using this
    let N := 2 ^ t + u
    have hN_lt : N < 4 * u := by dsimp only [N]; omega
    have hN_mod_u : N % u = (2 ^ t) % u := by
      dsimp only [N]
      have hre : 2 ^ t + u = 2 ^ t + 1 * u := by omega
      rw [hre, Nat.add_mul_mod_self_right]
    have hN_cop : Nat.Coprime N u := coprime_of_mod_eq hN_mod_u hcop2t
    have hgN : g N = true := by
      rw [hw.g_periodic N (2 ^ t) hN_cop hN_mod_u, hg2t]
    have hq_dvd_N : q ∣ N := by
      apply Nat.dvd_of_mod_eq_zero
      dsimp only [N]
      rw [Nat.add_mod, ht_mod]
      have hsum : r + u % q = q := by omega
      rw [hsum, Nat.mod_self]
    have hgq_true := g_of_dvd_clean hw (by omega) hq_dvd_N (by omega) hN_lt hN_cop hgN
    rw [hgq_true] at hgq
    contradiction
  have hprod_mod : ((q - 1) * (u % q)) % q = r % q := by
    have hu_lt : u % q < q := Nat.mod_lt u (by omega)
    have hre : (q - 1) * (u % q) = r + (u % q - 1) * q := by
      have : (q - 1) * (u % q) + u % q = q * (u % q) := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : u % q ≤ q * (u % q) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have : (u % q - 1) * q + q = q * (u % q) := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
        have : q ≤ q * (u % q) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      omega
    rw [hre, Nat.add_mul_mod_self_right]
  have hprod_nqr : ¬ IsQR q ((q - 1) * (u % q)) := by
    intro h
    apply hr_nqr
    rcases h with ⟨hne, x, hx, hxx⟩
    exact ⟨by rw [← hprod_mod]; exact hne, x, hx, by rw [← hprod_mod]; exact hxx⟩
  have hq1_ne : (q - 1) % q ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hu_mod_ne : (u % q) % q ≠ 0 := by
    rw [Nat.mod_mod]; exact hq_not_dvd
  have hiff := hq.qr_mul (q - 1) (u % q) hq1_ne hu_mod_ne
  exact Classical.byContradiction fun hnot_qr =>
    hprod_nqr (hiff.mpr ⟨fun h => absurd h hq.neg_one_nqr, fun h => absurd h hnot_qr⟩)

/-- **Theorem J2 (External NQR Lockout Lemma)**:
    On any quadratic-reef prime `q` with `g q = false` and `q ∤ u`,
    EVERY clean integer `c` (`g c = true`, `1 ≤ c`, `Nat.Coprime c u`) with
    `2^((q-1)/2 - 1) * c < 3 * u` MUST satisfy `IsQR q (c % q)` (in particular `c % q ≠ 0`). -/
theorem general_reef_external_nqr_lockout {u q c : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq : IsQuadraticReefPrime q)
    (hq_not_dvd : u % q ≠ 0) (hgq : g q = false)
    (hc_cop : Nat.Coprime c u) (hc_pos : 1 ≤ c) (hgc : g c = true)
    (hc_bound : 2 ^ ((q - 1) / 2 - 1) * c < 3 * u) :
    IsQR q (c % q) := by
  have hq7 := hq.q_ge_seven
  have hq_odd := hq.q_odd
  have hpow_lt : 2 ^ ((q - 1) / 2 - 1) < 3 * u := by
    calc 2 ^ ((q - 1) / 2 - 1) = 2 ^ ((q - 1) / 2 - 1) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ ((q - 1) / 2 - 1) * c := Nat.mul_le_mul_left _ hc_pos
      _ < 3 * u := hc_bound
  have hu_qr : IsQR q (u % q) := general_reef_u_is_qr hw hq hq_not_dvd hgq hpow_lt
  have hc_ne : c % q ≠ 0 := by
    intro h0
    have hdvd : q ∣ c := Nat.dvd_of_mod_eq_zero h0
    have hc_lt : c < 4 * u := by
      have h1 : 1 ≤ 2 ^ ((q - 1) / 2 - 1) := Nat.one_le_pow _ 2 (by omega)
      have hclt : c < 3 * u := by
        calc c = 1 * c := (Nat.one_mul c).symm
          _ ≤ 2 ^ ((q - 1) / 2 - 1) * c := Nat.mul_le_mul_right c h1
          _ < 3 * u := hc_bound
      omega
    have hgq_true := g_of_dvd_clean hw (by omega) hdvd hc_pos hc_lt hc_cop hgc
    rw [hgq_true] at hgq
    contradiction
  refine Classical.byContradiction fun hc_nqr => ?_
  have hc_cop_q : Nat.Coprime c q := by
    unfold Nat.Coprime
    have hdvd := Nat.gcd_dvd_right c q
    rcases hq.q_prime.2 (Nat.gcd c q) hdvd with h1 | hqeq
    · exact h1
    · have hdvd_c : q ∣ c := by rw [← hqeq]; exact Nat.gcd_dvd_left c q
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd_c) hc_ne
  rcases exists_mod_inv (by omega : 2 ≤ q) hc_cop_q with ⟨cinv, _, hccinv⟩
  have hcinv_ne : cinv % q ≠ 0 := by
    intro h0
    have : (c * cinv) % q = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    rw [hccinv] at this
    omega
  have hcc_qr : IsQR q (c * cinv) :=
    ⟨by rw [hccinv]; omega, 1, by omega, by rw [Nat.mul_one, hccinv, Nat.mod_eq_of_lt (by omega)]⟩
  have hcinv_nqr : ¬ IsQR q cinv := by
    intro hqr_inv
    have hiff := hq.qr_mul c cinv hc_ne hcinv_ne
    have hc_qr : IsQR q c := (hiff.mp hcc_qr).mpr hqr_inv
    apply hc_nqr
    rcases hc_qr with ⟨hne, x, hx, hxx⟩
    exact ⟨by rw [Nat.mod_mod]; exact hne, x, hx, by rw [Nat.mod_mod]; exact hxx⟩
  let neg_u := q - (u % q)
  have hnegu_pos : 1 ≤ neg_u := by have := Nat.mod_lt u (by omega : 0 < q); omega
  have hnegu_lt : neg_u < q := by omega
  have hnegu_ne : neg_u % q ≠ 0 := by rw [Nat.mod_eq_of_lt hnegu_lt]; omega
  have hnegu_nqr : ¬ IsQR q neg_u := by
    intro hqr
    have hprod_mod : ((q - 1) * (u % q)) % q = neg_u % q := by
      have hu_lt : u % q < q := Nat.mod_lt u (by omega)
      have hre : (q - 1) * (u % q) = neg_u + (u % q - 1) * q := by
        have : (q - 1) * (u % q) + u % q = q * (u % q) := by
          rw [Nat.sub_mul, Nat.one_mul]
          have : u % q ≤ q * (u % q) := Nat.le_mul_of_pos_left _ (by omega)
          omega
        have : (u % q - 1) * q + q = q * (u % q) := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
          have : q ≤ q * (u % q) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        omega
      rw [hre, Nat.add_mul_mod_self_right]
    have hprod_qr : IsQR q ((q - 1) * (u % q)) := by
      rcases hqr with ⟨hne, x, hx, hxx⟩
      exact ⟨by rw [hprod_mod]; exact hne, x, hx, by rw [hprod_mod]; exact hxx⟩
    have hq1_ne : (q - 1) % q ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hu_mod_ne : (u % q) % q ≠ 0 := by rw [Nat.mod_mod]; exact hq_not_dvd
    have hiff := hq.qr_mul (q - 1) (u % q) hq1_ne hu_mod_ne
    exact hq.neg_one_nqr ((hiff.mp hprod_qr).mpr hu_qr)
  have hs_qr_raw : IsQR q (neg_u * cinv) :=
    (hq.qr_mul neg_u cinv hnegu_ne hcinv_ne).mpr ⟨fun h => absurd h hnegu_nqr, fun h => absurd h hcinv_nqr⟩
  let s := (neg_u * cinv) % q
  have hs_pos : 1 ≤ s := by have hne := hs_qr_raw.1; omega
  have hs_lt : s < q := Nat.mod_lt _ (by omega)
  have hs_qr : IsQR q s := by
    rcases hs_qr_raw with ⟨hne, x, hx, hxx⟩
    exact ⟨by dsimp only [s]; rw [Nat.mod_mod]; exact hne, x, hx, by dsimp only [s]; rw [Nat.mod_mod]; exact hxx⟩
  rcases (hq.qr_iff_pow2 s hs_pos hs_lt).mp hs_qr with ⟨t, ht_lt, ht_mod⟩
  have ht_le : t ≤ (q - 1) / 2 - 1 := by omega
  have h2tc_lt : 2 ^ t * c < 3 * u :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by omega) ht_le)) hc_bound
  have h2tc_pos : 1 ≤ 2 ^ t * c := Nat.mul_pos (Nat.one_le_pow t 2 (by omega)) hc_pos
  have hcop2tc : Nat.Coprime (2 ^ t * c) u :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left t (coprime_two_of_odd hw.u_odd)) hc_cop
  have hg2tc : g (2 ^ t * c) = true := g_pow2_mul hw hc_cop hgc t
  let N := 2 ^ t * c + u
  have hN_lt : N < 4 * u := by dsimp only [N]; omega
  have hN_mod_u : N % u = (2 ^ t * c) % u := by
    dsimp only [N]
    have hre : 2 ^ t * c + u = 2 ^ t * c + 1 * u := by omega
    rw [hre, Nat.add_mul_mod_self_right]
  have hN_cop : Nat.Coprime N u := coprime_of_mod_eq hN_mod_u hcop2tc
  have hgN : g N = true := by
    rw [hw.g_periodic N (2 ^ t * c) hN_cop hN_mod_u, hg2tc]
  have h2tc_mod_q : (2 ^ t * c) % q = neg_u := by
    rw [Nat.mul_mod, ht_mod]
    dsimp only [s]
    rw [← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm cinv c,
      Nat.mul_mod, hccinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hnegu_lt]
  have hq_dvd_N : q ∣ N := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp only [N]
    rw [Nat.add_mod, h2tc_mod_q]
    have hsum : neg_u + u % q = q := by omega
    rw [hsum, Nat.mod_self]
  have hgq_true := g_of_dvd_clean hw (by omega) hq_dvd_N (by omega) hN_lt hN_cop hgN
  rw [hgq_true] at hgq
  contradiction

private theorem exists_prime_nqr_factor {q : Nat} (hq : IsQuadraticReefPrime q) :
    ∀ N, 1 ≤ N → N % q ≠ 0 → ¬ IsQR q (N % q) →
      ∃ R, IsPrime R ∧ R ∣ N ∧ R % q ≠ 0 ∧ ¬ IsQR q (R % q) := by
  intro N
  refine Nat.strongRecOn N (fun N ih => ?_)
  intro hN_pos hN_ne hN_nqr
  have hN_ge2 : 2 ≤ N := by
    by_cases h1 : N = 1
    · exfalso
      rw [h1] at hN_nqr
      apply hN_nqr
      have hq7 := hq.q_ge_seven
      exact ⟨by rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]; omega,
             1, by omega, by rw [Nat.mul_one, Nat.mod_mod]⟩
    · omega
  by_cases hprime : IsPrime N
  · exact ⟨N, hprime, Nat.dvd_refl N, hN_ne, hN_nqr⟩
  · have hex : ∃ d, d ∣ N ∧ d ≠ 1 ∧ d ≠ N := Classical.byContradiction fun hall => by
      apply hprime
      refine ⟨hN_ge2, fun d hd => ?_⟩
      exact Classical.byContradiction fun hne =>
        hall ⟨d, hd, fun h1 => hne (Or.inl h1), fun hN => hne (Or.inr hN)⟩
    rcases hex with ⟨a, ha_dvd, ha1, haN⟩
    rcases ha_dvd with ⟨b, hNb⟩
    have ha_ge2 : 2 ≤ a := by
      by_cases h0 : a = 0
      · rw [h0, Nat.zero_mul] at hNb; omega
      · by_cases h1 : a = 1
        · exact absurd h1 ha1
        · omega
    have hb_ge2 : 2 ≤ b := by
      by_cases h0 : b = 0
      · rw [h0, Nat.mul_zero] at hNb; omega
      · by_cases h1 : b = 1
        · rw [h1, Nat.mul_one] at hNb; exact absurd hNb.symm haN
        · omega
    have ha_lt : a < N := by
      have : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb_ge2
      omega
    have hb_lt : b < N := by
      have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha_ge2
      omega
    have ha_ne : a % q ≠ 0 := by
      intro h0
      have : N % q = 0 := by rw [hNb, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
      exact hN_ne this
    have hb_ne : b % q ≠ 0 := by
      intro h0
      have : N % q = 0 := by rw [hNb, Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
      exact hN_ne this
    have hnot_both : ¬ (IsQR q (a % q) ∧ IsQR q (b % q)) := by
      intro ⟨ha_qr, hb_qr⟩
      have ha_qr' : IsQR q a := by
        rcases ha_qr with ⟨hne, x, hx, hxx⟩
        exact ⟨by rw [Nat.mod_mod] at hne; exact hne, x, hx, by rw [Nat.mod_mod] at hxx; exact hxx⟩
      have hb_qr' : IsQR q b := by
        rcases hb_qr with ⟨hne, x, hx, hxx⟩
        exact ⟨by rw [Nat.mod_mod] at hne; exact hne, x, hx, by rw [Nat.mod_mod] at hxx; exact hxx⟩
      have hab_qr : IsQR q (a * b) :=
        (hq.qr_mul a b ha_ne hb_ne).mpr ⟨fun _ => hb_qr', fun _ => ha_qr'⟩
      rw [← hNb] at hab_qr
      apply hN_nqr
      rcases hab_qr with ⟨hne, x, hx, hxx⟩
      exact ⟨by rw [Nat.mod_mod]; exact hne, x, hx, by rw [Nat.mod_mod]; exact hxx⟩
    by_cases ha_qr : IsQR q (a % q)
    · have hb_nqr : ¬ IsQR q (b % q) := fun hb_qr => hnot_both ⟨ha_qr, hb_qr⟩
      rcases ih b hb_lt (by omega) hb_ne hb_nqr with ⟨R, hRp, hRdvd, hRne, hRnqr⟩
      exact ⟨R, hRp, Nat.dvd_trans hRdvd ⟨a, by rw [hNb, Nat.mul_comm]⟩, hRne, hRnqr⟩
    · rcases ih a ha_lt (by omega) ha_ne ha_qr with ⟨R, hRp, hRdvd, hRne, hRnqr⟩
      exact ⟨R, hRp, Nat.dvd_trans hRdvd ⟨b, hNb⟩, hRne, hRnqr⟩

/-- **Theorem J3 (Roughness Lock)**:
    For any clean `c` and shift `N = c + j * u < 4 * u` with `N % q ≠ 0` and `¬ IsQR q (N % q)`,
    `N` MUST contain a clean prime factor `R` with `2^((q-1)/2 - 1) * R ≥ 3 * u`, and its cofactor
    `m = N / R` satisfies `3 * m < 4 * 2^((q-1)/2 - 1)`. -/
theorem general_reef_roughness_lock {u q c j : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq : IsQuadraticReefPrime q)
    (hq_not_dvd : u % q ≠ 0) (hgq : g q = false)
    (hc_cop : Nat.Coprime c u) (hc_pos : 1 ≤ c) (hgc : g c = true)
    (hN_lt : c + j * u < 4 * u)
    (hN_ne : (c + j * u) % q ≠ 0) (hN_nqr : ¬ IsQR q ((c + j * u) % q)) :
    ∃ R, IsPrime R ∧ R ∣ (c + j * u) ∧ g R = true ∧
      3 * u ≤ 2 ^ ((q - 1) / 2 - 1) * R ∧
      3 * ((c + j * u) / R) < 4 * 2 ^ ((q - 1) / 2 - 1) := by
  let N := c + j * u
  have hN_pos : 1 ≤ N := by omega
  have hN_mod_u : N % u = c % u := Nat.add_mul_mod_self_right c j u
  have hN_cop : Nat.Coprime N u := coprime_of_mod_eq hN_mod_u hc_cop
  have hgN : g N = true := by
    rw [hw.g_periodic N c hN_cop hN_mod_u, hgc]
  rcases exists_prime_nqr_factor hq N hN_pos hN_ne hN_nqr with ⟨R, hRp, hRdvd, _, hRnqr⟩
  have hR_pos : 1 ≤ R := by have := hRp.1; omega
  have hR_cop : Nat.Coprime R u := by
    rcases hRdvd with ⟨m, hm⟩
    rw [hm] at hN_cop
    exact (Nat.coprime_mul_iff_left.mp hN_cop).1
  have hgR : g R = true := g_of_dvd_clean hw hR_pos hRdvd hN_pos hN_lt hN_cop hgN
  have hR_large : 3 * u ≤ 2 ^ ((q - 1) / 2 - 1) * R := by
    by_cases hlt : 2 ^ ((q - 1) / 2 - 1) * R < 3 * u
    · exfalso
      exact hRnqr (general_reef_external_nqr_lockout hw hq hq_not_dvd hgq hR_cop hR_pos hgR hlt)
    · omega
  have hcof : 3 * (N / R) < 4 * 2 ^ ((q - 1) / 2 - 1) := by
    rcases hRdvd with ⟨m, hm⟩
    have hm_eq : N / R = m := by
      rw [hm, Nat.mul_div_cancel_left m hR_pos]
    rw [hm_eq]
    have h1 : 3 * u * m ≤ (2 ^ ((q - 1) / 2 - 1) * R) * m :=
      Nat.mul_le_mul_right m hR_large
    have h2 : (2 ^ ((q - 1) / 2 - 1) * R) * m = 2 ^ ((q - 1) / 2 - 1) * N := by
      rw [Nat.mul_assoc, ← hm]
    have h3 : 2 ^ ((q - 1) / 2 - 1) * N < 2 ^ ((q - 1) / 2 - 1) * (4 * u) :=
      Nat.mul_lt_mul_of_pos_left hN_lt (Nat.one_le_pow _ 2 (by omega))
    have h4 : 3 * u * m < 2 ^ ((q - 1) / 2 - 1) * (4 * u) := by omega
    have h5 : (3 * m) * u < (4 * 2 ^ ((q - 1) / 2 - 1)) * u := by
      have ha : (3 * m) * u = 3 * u * m := by
        rw [Nat.mul_assoc, Nat.mul_comm m u, ← Nat.mul_assoc]
      have hb : (4 * 2 ^ ((q - 1) / 2 - 1)) * u = 2 ^ ((q - 1) / 2 - 1) * (4 * u) := by
        rw [Nat.mul_assoc, Nat.mul_comm 4 (2 ^ ((q - 1) / 2 - 1) * u)]
        rw [Nat.mul_assoc, Nat.mul_comm u 4]
      rw [ha, hb]
      exact h4
    exact Nat.lt_of_mul_lt_mul_right h5
  exact ⟨R, hRp, hRdvd, hgR, hR_large, hcof⟩

/-- **Theorem J4 (`(2-adic, mod q)` Coupled Transfer)**:
    If `c` is clean, `c + j * u < 4 * u`, and `2^((q-1)/2) ∣ (c + j * u)`, then
    `IsQR q ((c + j * u) % q)` (forcing `c mod q ∈ Q_q ∩ (Q_q - j*u)`). -/
theorem general_reef_2adic_modq_coupling {u q c j : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq : IsQuadraticReefPrime q)
    (hq_not_dvd : u % q ≠ 0) (hgq : g q = false)
    (hc_cop : Nat.Coprime c u) (hc_pos : 1 ≤ c) (hgc : g c = true)
    (hN_lt : c + j * u < 4 * u)
    (h2dvd : 2 ^ ((q - 1) / 2) ∣ (c + j * u)) :
    IsQR q ((c + j * u) % q) := by
  have hq7 := hq.q_ge_seven
  have hq_odd := hq.q_odd
  let L := (q - 1) / 2
  let N := c + j * u
  rcases h2dvd with ⟨d, hd⟩
  have hd_pos : 1 ≤ d := by
    by_cases h0 : d = 0
    · rw [h0, Nat.mul_zero] at hd; omega
    · omega
  have hN_mod_u : N % u = c % u := Nat.add_mul_mod_self_right c j u
  have hN_cop : Nat.Coprime N u := coprime_of_mod_eq hN_mod_u hc_cop
  have hgN : g N = true := by
    rw [hw.g_periodic N c hN_cop hN_mod_u, hgc]
  have hd_cop : Nat.Coprime d u := by
    dsimp only [N] at hN_cop
    rw [hd] at hN_cop
    exact (Nat.coprime_mul_iff_left.mp hN_cop).2
  have hgd : g d = true :=
    g_of_dvd_clean hw hd_pos ⟨2 ^ L, by rw [hd, Nat.mul_comm]⟩ (by omega) hN_lt hN_cop hgN
  have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
    have hL : L = (L - 1) + 1 := by omega
    have hstep : 2 ^ ((L - 1) + 1) = 2 * 2 ^ (L - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [← hL] at hstep
    exact hstep
  have hd_bound : 2 ^ (L - 1) * d < 3 * u := by
    have hlt : 2 * (2 ^ (L - 1) * d) < 4 * u := by
      rw [← Nat.mul_assoc, ← h2L, ← hd]
      exact hN_lt
    have := hw.u_ge_three
    omega
  have hd_qr : IsQR q (d % q) :=
    general_reef_external_nqr_lockout hw hq hq_not_dvd hgq hd_cop hd_pos hgd hd_bound
  have h2_qr : IsQR q 2 :=
    (hq.qr_iff_pow2 2 (by omega) (by omega)).mpr ⟨1, by omega, by rw [Nat.pow_one, Nat.mod_eq_of_lt (by omega)]⟩
  have h2_pow_qr : ∀ k, IsQR q (2 ^ k) := by
    intro k
    induction k with
    | zero =>
        exact ⟨by rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega)]; omega,
               1, by omega, by rw [Nat.pow_zero, Nat.mul_one]⟩
    | succ k ih =>
        rw [Nat.pow_succ]
        exact (hq.qr_mul (2 ^ k) 2 ih.1 h2_qr.1).mpr ⟨fun _ => h2_qr, fun _ => ih⟩
  have h2L_qr := h2_pow_qr L
  have hd_qr' : IsQR q d := by
    rcases hd_qr with ⟨hne, x, hx, hxx⟩
    exact ⟨by rw [Nat.mod_mod] at hne; exact hne, x, hx, by rw [Nat.mod_mod] at hxx; exact hxx⟩
  have hN_qr : IsQR q N := by
    dsimp only [N]
    rw [hd]
    exact (hq.qr_mul (2 ^ L) d h2L_qr.1 hd_qr'.1).mpr ⟨fun _ => hd_qr', fun _ => h2L_qr⟩
  rcases hN_qr with ⟨hne, x, hx, hxx⟩
  exact ⟨by rw [Nat.mod_mod]; exact hne, x, hx, by rw [Nat.mod_mod]; exact hxx⟩

/-! ## Section 4: Fast O(q²) Bitmask Verification for `q ∈ {23, 47, 71}` & Combined `q = 23` Squeeze -/

private def isQRBool (q r : Nat) : Bool :=
  (r % q != 0) && (List.range q).any (fun x => (x * x) % q == r % q)

private def isPow2ModBool (q r : Nat) : Bool :=
  (List.range ((q - 1) / 2)).any (fun t => (2 ^ t) % q == r)

private def buildQRMask (q : Nat) : Nat :=
  (List.range q).foldl (fun acc r => if isQRBool q r then acc ||| (1 <<< r) else acc) 0

private def checkMaskMatchesQR (q mask : Nat) : Bool :=
  (List.range q).all fun r => mask.testBit r == isQRBool q r

private def checkMaskMatchesPow2 (q mask : Nat) : Bool :=
  (List.range q).all fun r =>
    if r == 0 then true else mask.testBit r == isPow2ModBool q r

private def checkMaskMul (q mask : Nat) : Bool :=
  (List.range q).all fun a =>
    if a == 0 then true
    else (List.range q).all fun b =>
      if b == 0 then true
      else mask.testBit ((a * b) % q) == (mask.testBit a == mask.testBit b)

private def checkIsPrimeBool (q : Nat) : Bool :=
  (2 ≤ q) && (List.range (q + 1)).all fun d =>
    if d == 0 || d == 1 || d == q then true else q % d != 0

private theorem isQRBool_iff (q r : Nat) : isQRBool q r = true ↔ IsQR q r := by
  unfold isQRBool IsQR
  rw [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  constructor
  · rintro ⟨hne, x, hx, hxx⟩
    rw [List.mem_range] at hx
    exact ⟨hne, x, hx, beq_iff_eq.mp hxx⟩
  · rintro ⟨hne, x, hx, hxx⟩
    exact ⟨hne, x, List.mem_range.mpr hx, beq_iff_eq.mpr hxx⟩

private theorem isPow2ModBool_iff (q r : Nat) :
    isPow2ModBool q r = true ↔ ∃ t, t < (q - 1) / 2 ∧ (2 ^ t) % q = r := by
  unfold isPow2ModBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, heq⟩
    rw [List.mem_range] at ht
    exact ⟨t, ht, beq_iff_eq.mp heq⟩
  · rintro ⟨t, ht, heq⟩
    exact ⟨t, List.mem_range.mpr ht, beq_iff_eq.mpr heq⟩

private theorem isPrime_of_bool {q : Nat} (hb : checkIsPrimeBool q = true) : IsPrime q := by
  unfold checkIsPrimeBool at hb
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  refine ⟨hb.1, fun d hd => ?_⟩
  have hle : d ≤ q := Nat.le_of_dvd (by omega) hd
  have hmem : d ∈ List.range (q + 1) := List.mem_range.mpr (by omega)
  have hcheck := hb.2 d hmem
  by_cases h0 : d = 0
  · subst h0; rcases hd with ⟨k, hk⟩; omega
  · by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hq : d = q
      · exact Or.inr hq
      · have hcond : (d == 0 || d == 1 || d == q) = false := by
          simp [h0, h1, hq]
        rw [hcond] at hcheck
        simp at hcheck
        exact absurd (Nat.mod_eq_zero_of_dvd hd) hcheck

private theorem isQuadraticReefPrime_of_mask {q mask : Nat}
    (hp : checkIsPrimeBool q = true)
    (hge : 7 ≤ q) (hodd : q % 2 = 1)
    (hneg : mask.testBit (q - 1) = false)
    (hqr : checkMaskMatchesQR q mask = true)
    (hpow2 : checkMaskMatchesPow2 q mask = true)
    (hmul : checkMaskMul q mask = true) :
    IsQuadraticReefPrime q := by
  have hmask_qr : ∀ r, r < q → mask.testBit r = isQRBool q r := by
    intro r hr
    unfold checkMaskMatchesQR at hqr
    rw [List.all_eq_true] at hqr
    exact beq_iff_eq.mp (hqr r (List.mem_range.mpr hr))
  refine ⟨isPrime_of_bool hp, hge, hodd, ?_, ?_, ?_⟩
  · intro h
    have h1 := (isQRBool_iff q (q - 1)).mpr h
    have h2 := hmask_qr (q - 1) (by omega)
    rw [hneg, h1] at h2
    contradiction
  · intro r hr_pos hr_lt
    unfold checkMaskMatchesPow2 at hpow2
    rw [List.all_eq_true] at hpow2
    have hcheck := hpow2 r (List.mem_range.mpr hr_lt)
    have hr0 : (r == 0) = false := by simp; omega
    rw [hr0] at hcheck
    have hEq : mask.testBit r = isPow2ModBool q r := by
      simpa using hcheck
    rw [← isQRBool_iff q r, ← isPow2ModBool_iff q r, ← hmask_qr r hr_lt, hEq]
  · intro a b ha hb
    have hmod_a : isQRBool q a = isQRBool q (a % q) := by unfold isQRBool; simp
    have hmod_b : isQRBool q b = isQRBool q (b % q) := by unfold isQRBool; simp
    have hmod_ab : isQRBool q (a * b) = isQRBool q ((a * b) % q) := by unfold isQRBool; simp
    unfold checkMaskMul at hmul
    rw [List.all_eq_true] at hmul
    have ha_lt : a % q < q := Nat.mod_lt a (by omega)
    have hb_lt : b % q < q := Nat.mod_lt b (by omega)
    have hab_lt : (a * b) % q < q := Nat.mod_lt (a * b) (by omega)
    have h1 := hmul (a % q) (List.mem_range.mpr ha_lt)
    have ha0 : ((a % q) == 0) = false := by simp [ha]
    rw [ha0] at h1
    have h1' : ∀ x, x ∈ List.range q →
        (if (x == 0) = true then true
         else mask.testBit ((a % q * x) % q) == (mask.testBit (a % q) == mask.testBit x)) = true := by
      rw [← List.all_eq_true]
      simpa using h1
    have h2 := h1' (b % q) (List.mem_range.mpr hb_lt)
    have hb0 : ((b % q) == 0) = false := by simp [hb]
    rw [hb0] at h2
    have hEq : mask.testBit (((a % q) * (b % q)) % q) =
        (mask.testBit (a % q) == mask.testBit (b % q)) := by
      simpa using h2
    have hmul_mod : ((a % q) * (b % q)) % q = (a * b) % q := (Nat.mul_mod a b q).symm
    rw [hmul_mod] at hEq
    rw [← isQRBool_iff q (a * b), ← isQRBool_iff q a, ← isQRBool_iff q b,
        hmod_ab, hmod_a, hmod_b,
        ← hmask_qr ((a * b) % q) hab_lt, ← hmask_qr (a % q) ha_lt, ← hmask_qr (b % q) hb_lt,
        hEq]
    cases mask.testBit (a % q) <;> cases mask.testBit (b % q) <;> simp

set_option exponentiation.threshold 512 in
/-- **Theorem J5**: Machine-checked verification that `q = 23`, `q = 47`, and `q = 71` all
    satisfy `IsQuadraticReefPrime q`. -/
theorem reef_q23_47_71_hypotheses_verified :
    IsQuadraticReefPrime 23 ∧ IsQuadraticReefPrime 47 ∧ IsQuadraticReefPrime 71 := by
  refine ⟨?_, ?_, ?_⟩
  · exact isQuadraticReefPrime_of_mask (mask := buildQRMask 23)
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isQuadraticReefPrime_of_mask (mask := buildQRMask 47)
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isQuadraticReefPrime_of_mask (mask := buildQRMask 71)
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Theorem J6 (Combined `q = 23` Squeeze)**:
    Whenever `u` has a valid witness `g` with `23 ∤ u` and `g 23 = false`, and `M` bounds `M(H)`:
    1. Linear `M(H)` lower bound (from Task H U1): `4 * u ≤ 23 * M`;
    2. External NQR lockout: every clean `c` with `1024 * c < 3 * u` has `IsQR 23 (c % 23)`;
    3. Roughness lock: every NQR shift `c + j * u < 4 * u` (`c ∈ C`) has a clean prime factor
       `R` with `1024 * R ≥ 3 * u` and cofactor `(c + j * u) / R ≤ 1365`;
    4. `(2-adic, mod 23)` coupling: if `2048 ∣ (c + j * u)` with `c ∈ C` and `c + j * u < 4 * u`,
       then `IsQR 23 ((c + j * u) % 23)`. -/
theorem reef_q23_combined_squeeze {u M : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hM : CosetMinBounded u g M)
    (h23_not_dvd : u % 23 ≠ 0) (hg23 : g 23 = false) :
    (4 * u ≤ 23 * M) ∧
    (∀ c, Nat.Coprime c u → 1 ≤ c → g c = true → 1024 * c < 3 * u → IsQR 23 (c % 23)) ∧
    (∀ c j, Nat.Coprime c u → 1 ≤ c → g c = true → c + j * u < 4 * u →
      (c + j * u) % 23 ≠ 0 → ¬ IsQR 23 ((c + j * u) % 23) →
      ∃ R, IsPrime R ∧ R ∣ (c + j * u) ∧ g R = true ∧
        3 * u ≤ 1024 * R ∧ (c + j * u) / R ≤ 1365) ∧
    (∀ c j, Nat.Coprime c u → 1 ≤ c → g c = true → c + j * u < 4 * u →
      2048 ∣ (c + j * u) → IsQR 23 ((c + j * u) % 23)) := by
  have hq23 : IsQuadraticReefPrime 23 := reef_q23_47_71_hypotheses_verified.1
  have hcop23 : Nat.Coprime 23 u := by
    unfold Nat.Coprime
    have hdvd := Nat.gcd_dvd_left 23 u
    rcases hq23.q_prime.2 (Nat.gcd 23 u) hdvd with h1 | h23eq
    · exact h1
    · have hdvd_u : 23 ∣ u := by rw [← h23eq]; exact Nat.gcd_dvd_right 23 u
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd_u) h23_not_dvd
  have hnot_stab23 : ¬ InStab u g 23 := by
    intro hstab
    have h1 := hstab.2 1 (Nat.coprime_one_left u)
    rw [Nat.mul_one, hw.g_one] at h1
    rw [h1] at hg23
    contradiction
  refine ⟨u1_nonstab_mul_M_ge_four_u hw hM hcop23 (by omega) hnot_stab23, ?_, ?_, ?_⟩
  · intro c hc_cop hc_pos hgc hbound
    exact general_reef_external_nqr_lockout hw hq23 h23_not_dvd hg23 hc_cop hc_pos hgc hbound
  · intro c j hc_cop hc_pos hgc hN_lt hN_ne hN_nqr
    rcases general_reef_roughness_lock hw hq23 h23_not_dvd hg23 hc_cop hc_pos hgc hN_lt hN_ne hN_nqr with
      ⟨R, hRp, hRdvd, hgR, hR_large, hcof⟩
    exact ⟨R, hRp, hRdvd, hgR, hR_large, by omega⟩
  · intro c j hc_cop hc_pos hgc hN_lt h2048
    exact general_reef_2adic_modq_coupling hw hq23 h23_not_dvd hg23 hc_cop hc_pos hgc hN_lt h2048

#print axioms two_in_stab
#print axioms coset_min_le_half_u
#print axioms u1_reverse_absorption
#print axioms u1_nonstab_mul_M_ge_four_u
#print axioms u1_M_sq_ge_four_u
#print axioms u1_le_eight_in_stab
#print axioms general_reef_u_is_qr
#print axioms general_reef_external_nqr_lockout
#print axioms general_reef_roughness_lock
#print axioms general_reef_2adic_modq_coupling
#print axioms reef_q23_47_71_hypotheses_verified
#print axioms reef_q23_combined_squeeze

end MO516491.TaskHAndReefLockout
