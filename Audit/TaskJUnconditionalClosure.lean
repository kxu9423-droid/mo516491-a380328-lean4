/-
  MO516491 / OEIS A380328 — Task K3: Pure Lean 4.36.0 Unconditional Closure Suite
  Target module: `Audit/TaskJUnconditionalClosure.lean`
  Zero Mathlib, zero external dependencies, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`.
  Strictly standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

  Formalized Theorem Blocks:
  - Block 1 (J3 Theorem A1):
      1.  `reef_mod24_eq_23`
      2.  `reef_qnr_prime_dvd_u`
      3.  `reef_q23_qnr_primorial_dvd_u`
  - Block 2 (J3 Theorem B2-Mersenne):
      4.  `dvd_two_pow_add_one_of_odd_dvd`
      5.  `j2_2_mersenne_family_killed`
      6.  `mersenne_23_no_solution`
      7.  `mersenne_23_pmin_impossible_ge_6486`
  - Block 3 (J2 Theorem 3(a)-(b)):
      8.  `upper_tail_ratio_le_32_27`
      9.  `step12_inside_F_ball`
      10. `finite_orbit_max_dist_contradiction`
      11. `two_three_M_lt_u_div_6`
      12. `pmin_ge_29_of_not_three_dvd_u`
      13. `pmin_eq_23_imp_three_dvd_u`
      14. `pmin_eq_23_u_ge_6486_imp_373065_dvd_u`
  - Block 4 (J1-D / J3-B2-Force & J3-B1.1):
      15. `forced_divisor_of_cover`
      16. `q23_forced_divisors_37_53_67_79_103`
      17. `reef_dyadic_shift_escape`
  - Block 5 (Task H U5):
      18. `u5_upper_tail_ratio_le_28_25`
      19. `u5_step8_inside_F_ball`
      20. `task_h_u5_M_lt_u_div_8`
      21. `task_h_u5_le_32_in_stab`
-/

set_option maxRecDepth 4096

namespace MO516491.TaskJUnconditionalClosure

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

def CosetMinBounded (u : Nat) (g : Nat → Bool) (M : Nat) : Prop :=
  ∀ x, Nat.Coprime x u → ∃ h, InStab u g h ∧ 1 ≤ (h * x) % u ∧ (h * x) % u ≤ M

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def IsPMin (u : Nat) (g : Nat → Bool) (q : Nat) : Prop :=
  Nat.Coprime q u ∧ g q = false ∧ ∀ a, 1 ≤ a → a < q → Nat.Coprime a u → g a = true

def IsQR (q r : Nat) : Prop :=
  r % q ≠ 0 ∧ ∃ x, x < q ∧ (x * x) % q = r % q

structure IsQuadraticReefPrime (q : Nat) : Prop where
  q_ge_seven : 7 ≤ q
  q_prime : IsPrime q
  q_mod8 : q % 8 = 7
  neg_one_nqr : ¬ IsQR q (q - 1)
  pow2_half : (2 ^ ((q - 1) / 2)) % q = 1
  pow2_order : ∀ t, 0 < t → t < (q - 1) / 2 → (2 ^ t) % q ≠ 1
  qr_iff_pow2 : ∀ r, 1 ≤ r → r < q →
    (IsQR q r ↔ ∃ t, t < (q - 1) / 2 ∧ (2 ^ t) % q = r)
  qr_mul : ∀ a b, a % q ≠ 0 → b % q ≠ 0 →
    (IsQR q (a * b) ↔ (IsQR q a ↔ IsQR q b))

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

private theorem coprime_of_prime_not_dvd {p u : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ u) :
    Nat.Coprime p u := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p u) (Nat.gcd_dvd_left p u) with h1 | hpeq
  · exact h1
  · exfalso; apply hndvd
    rw [← hpeq]; exact Nat.gcd_dvd_right p u

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    exact (coprime_of_prime_not_dvd hp ha).dvd_of_dvd_mul_left hdvd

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

private theorem two_in_stab {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g) : InStab u g 2 := by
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

private theorem one_in_stab {u : Nat} {g : Nat → Bool} : InStab u g 1 :=
  ⟨Nat.coprime_one_left u, fun x _ => by rw [Nat.one_mul]⟩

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

private theorem coset_min_le_half_u {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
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

private theorem u1_reverse_absorption {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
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
      have hcomm : r_a * (h * y) = h * (r_a * y) := by ac_rfl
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
      have hcomm : r_a * (h * x) = h * (r_a * x) := by ac_rfl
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

private theorem u1_nonstab_mul_M_ge_four_u {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {M a : Nat} (hM : CosetMinBounded u g M)
    (ha : Nat.Coprime a u) (ha_pos : 1 ≤ a) (hnot : ¬ InStab u g a) :
    4 * u ≤ a * M := by
  by_cases hlt : a * M < 4 * u
  · exfalso
    exact hnot (u1_reverse_absorption hw hM ha one_in_stab ha_pos (by rw [Nat.one_mul]) hlt)
  · omega

private theorem u1_le_eight_in_stab {u : Nat} {g : Nat → Bool} (hw : IsValidWitness u g)
    {a : Nat} (ha_pos : 1 ≤ a) (ha_le : a ≤ 8) (ha_cop : Nat.Coprime a u) :
    InStab u g a := by
  have hM : CosetMinBounded u g (u / 2) := fun x hx => coset_min_le_half_u hw x hx
  have hodd := hw.u_odd
  have hbound : a * (u / 2) < 4 * u := by
    have h8 : 8 * (u / 2) < 4 * u := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (u / 2) ha_le) h8
  exact u1_reverse_absorption hw hM ha_cop one_in_stab ha_pos (by rw [Nat.one_mul]) hbound

private theorem general_reef_u_is_qr {u q : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq : IsQuadraticReefPrime q)
    (hq_not_dvd : u % q ≠ 0) (hgq : g q = false)
    (hpow_lt : 2 ^ ((q - 1) / 2 - 1) < 3 * u) :
    IsQR q (u % q) := by
  have hq7 := hq.q_ge_seven
  have hq8 := hq.q_mod8
  let r := q - (u % q)
  have hr_pos : 1 ≤ r := by have := Nat.mod_lt u (by omega : 0 < q); omega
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
    have hgN : g N = true := by rw [hw.g_periodic N (2 ^ t) hN_cop hN_mod_u, hg2t]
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
  have hq1_ne : (q - 1) % q ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hu_mod_ne : (u % q) % q ≠ 0 := by rw [Nat.mod_mod]; exact hq_not_dvd
  have hiff := hq.qr_mul (q - 1) (u % q) hq1_ne hu_mod_ne
  exact Classical.byContradiction fun hnot_qr =>
    hprod_nqr (hiff.mpr ⟨fun h => absurd h hq.neg_one_nqr, fun h => absurd h hnot_qr⟩)

private theorem general_reef_external_nqr_lockout {u q c : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq : IsQuadraticReefPrime q)
    (hq_not_dvd : u % q ≠ 0) (hgq : g q = false)
    (hc_cop : Nat.Coprime c u) (hc_pos : 1 ≤ c) (hgc : g c = true)
    (hc_bound : 2 ^ ((q - 1) / 2 - 1) * c < 3 * u) :
    IsQR q (c % q) := by
  have hq7 := hq.q_ge_seven
  have hq8 := hq.q_mod8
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
  have hc_cop_q : Nat.Coprime c q :=
    (coprime_of_prime_not_dvd hq.q_prime (fun hd => hc_ne (Nat.mod_eq_zero_of_dvd hd))).symm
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
  have hgN : g N = true := by rw [hw.g_periodic N (2 ^ t * c) hN_cop hN_mod_u, hg2tc]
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

/-! ### Decidable Primality & `q = 23` Quadratic Reef Verification -/

private def powMod (base exp mod : Nat) : Nat :=
  match exp with
  | 0 => 1 % mod
  | k + 1 => (base * powMod base k mod) % mod

private theorem powMod_eq (base exp mod : Nat) : powMod base exp mod = (base ^ exp) % mod := by
  induction exp with
  | zero => simp [powMod]
  | succ k ih =>
    simp only [powMod, ih, Nat.pow_succ]
    rw [Nat.mul_comm (base ^ k) base, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def checkIsPrime (p : Nat) : Bool :=
  2 ≤ p && (List.range (p - 2)).all fun k => p % (k + 2) != 0

private theorem isPrime_of_check {p : Nat} (h : checkIsPrime p = true) : IsPrime p := by
  unfold checkIsPrime at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun d hdvd => ?_⟩
  have hd_pos : 1 ≤ d := by
    rcases hdvd with ⟨k, hk⟩
    by_cases h0 : d = 0
    · rw [h0, Nat.zero_mul] at hk; omega
    · omega
  have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdvd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp : d = p
    · exact Or.inr hp
    · exfalso
      have hmod0 : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hne := h.2 (d - 2) (by omega)
      have hre : d - 2 + 2 = d := by omega
      rw [hre] at hne
      exact hne hmod0

private def isQRBool (q r : Nat) : Bool :=
  (r % q != 0) && (List.range q).any fun x => (x * x) % q == r % q

private theorem isQRBool_iff (q r : Nat) : isQRBool q r = true ↔ IsQR q r := by
  unfold isQRBool IsQR
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, List.mem_range, beq_iff_eq]

private def checkReefPrime (q : Nat) : Bool :=
  let L := (q - 1) / 2
  7 ≤ q && checkIsPrime q && (q % 8 == 7) &&
  !isQRBool q (q - 1) &&
  (powMod 2 L q == 1) &&
  (List.range (L - 1)).all (fun t => powMod 2 (t + 1) q != 1) &&
  (List.range (q - 1)).all (fun i =>
    let r := i + 1
    isQRBool q r == (List.range L).any (fun t => powMod 2 t q == r)) &&
  (List.range (q - 1)).all (fun i =>
    (List.range (q - 1)).all (fun j =>
      let a := i + 1
      let b := j + 1
      isQRBool q (a * b) == (isQRBool q a == isQRBool q b)))

private theorem isQuadraticReefPrime_of_check {q : Nat} (h : checkReefPrime q = true) :
    IsQuadraticReefPrime q := by
  unfold checkReefPrime at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hq7, hprime⟩, hmod8⟩, hneg1⟩, hpowL⟩, hord⟩, hiff⟩, hmul⟩
  refine ⟨hq7, isPrime_of_check hprime, hmod8, ?_, ?_, ?_, ?_, ?_⟩
  · intro hqr; rw [(isQRBool_iff q (q - 1)).mpr hqr] at hneg1; contradiction
  · rw [← powMod_eq]; exact hpowL
  · intro t ht0 htL
    have := hord (t - 1) (by omega)
    have hre : t - 1 + 1 = t := by omega
    rw [hre, powMod_eq] at this
    exact this
  · intro r hr1 hrq
    have hstep := hiff (r - 1) (by omega)
    have hre : r - 1 + 1 = r := by omega
    rw [hre] at hstep
    rw [← isQRBool_iff, hstep]
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq, powMod_eq]
  · intro a b ha hb
    have hstep := hmul (a % q - 1) (by have := Nat.mod_lt a (by omega : 0 < q); omega)
                       (b % q - 1) (by have := Nat.mod_lt b (by omega : 0 < q); omega)
    have hra : a % q - 1 + 1 = a % q := by omega
    have hrb : b % q - 1 + 1 = b % q := by omega
    rw [hra, hrb] at hstep
    have hqr_mod : ∀ x, isQRBool q (x % q) = isQRBool q x := by
      intro x; unfold isQRBool; simp only [Nat.mod_mod]
    have hqr_ab : isQRBool q ((a % q) * (b % q)) = isQRBool q (a * b) := by
      unfold isQRBool; simp only [← Nat.mul_mod]
    rw [hqr_ab, hqr_mod a, hqr_mod b] at hstep
    rw [← isQRBool_iff, ← isQRBool_iff, ← isQRBool_iff, hstep]
    cases isQRBool q a <;> cases isQRBool q b <;> simp

private theorem reef_q23_verified : IsQuadraticReefPrime 23 :=
  isQuadraticReefPrime_of_check (by decide)

/-! ## Section 2: Block 1 — J3 Theorem A1 (Mod-24 Filter + QNR Prime Forced Divisibility) -/

/-- **Block 1.1 (J3 Theorem A1 — Unconditional Mod-24 Filter, no `3 ∤ u` needed)**:
    For any quadratic reef prime `q` with `q ∤ u`, `g q = false`, and `2^((q-1)/2 - 1) < u`,
    we necessarily have `q % 24 = 23`. -/
theorem reef_mod24_eq_23 {u q : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq : IsQuadraticReefPrime q)
    (hq_not_dvd : u % q ≠ 0) (hgq : g q = false)
    (hu_gt : 2 ^ ((q - 1) / 2 - 1) < u) :
    q % 24 = 23 := by
  have hq7 := hq.q_ge_seven
  have hq8 := hq.q_mod8
  have hq3_ne0 : q % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases hq.q_prime.2 3 hdvd with h1 | hqeq <;> omega
  by_cases hq3 : q % 3 = 2
  · omega
  · exfalso
    have hq3_1 : q % 3 = 1 := by omega
    let L := (q - 1) / 2
    let m := L / 3
    have hL_ge : 3 ≤ L := by omega
    have h3m : 3 * m = L := by omega
    have hm_pos : 0 < m := by omega
    have hm_lt : m < L := by omega
    let w := (2 ^ m) % q
    have hw_lt : w < q := Nat.mod_lt _ (by omega)
    have hw_ne1 : w ≠ 1 := hq.pow2_order m hm_pos hm_lt
    have hw_pos : 1 ≤ w := by
      by_cases h0 : w = 0
      · have hdvd : q ∣ 2 ^ m := Nat.dvd_of_mod_eq_zero h0
        have hcop : Nat.Coprime q (2 ^ m) :=
          Nat.Coprime.pow_right m (coprime_two_of_odd (by omega : q % 2 = 1)).symm
        have := hcop.dvd_of_dvd_mul_left (show q ∣ 2 ^ m * 1 by simpa using hdvd)
        have hle := Nat.le_of_dvd (by omega) this
        omega
      · omega
    have hw_ge2 : 2 ≤ w := by omega
    have hw3_mod : (w ^ 3) % q = 1 := by
      have h1 : (w ^ 3) % q = ((2 ^ m) ^ 3) % q := by
        dsimp only [w]
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        simp only [Nat.mul_mod, Nat.mod_mod]
      rw [h1, ← Nat.pow_mul, Nat.mul_comm m 3, h3m]
      exact hq.pow2_half
    have hq_dvd_w3 : q ∣ (w ^ 3 - 1) := by
      apply Nat.dvd_of_mod_eq_zero
      have hge1 : 1 ≤ w ^ 3 := Nat.one_le_pow 3 w (by omega)
      have h1 : w ^ 3 = q * (w ^ 3 / q) + 1 := by
        have := (Nat.div_add_mod (w ^ 3) q).symm
        rw [hw3_mod] at this
        exact this
      have h2 : w ^ 3 - 1 = q * (w ^ 3 / q) := by omega
      rw [h2, Nat.mul_mod_right]
    have hfact : w ^ 3 - 1 = (w - 1) * (w * w + w + 1) := by
      have hcube : w ^ 3 = w * (w * w) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]
      rw [hcube, Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have hle : 1 ≤ w * (w * w) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
      omega
    rw [hfact] at hq_dvd_w3
    have hq_ndvd_wm1 : ¬ q ∣ (w - 1) := by
      intro hd
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    have hq_dvd_cyc : q ∣ (w * w + w + 1) := by
      rcases prime_dvd_mul hq.q_prime hq_dvd_w3 with h | h
      · exact absurd h hq_ndvd_wm1
      · exact h
    have hneg3_qr : IsQR q (q - 3) := by
      refine ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega, (2 * w + 1) % q, Nat.mod_lt _ (by omega), ?_⟩
      have hsq : ((2 * w + 1) % q * ((2 * w + 1) % q)) % q = ((2 * w + 1) * (2 * w + 1)) % q := by
        rw [← Nat.mul_mod]
      rw [hsq]
      rcases hq_dvd_cyc with ⟨c, hc⟩
      have hc_pos : 1 ≤ c := by
        by_cases h0 : c = 0
        · rw [h0, Nat.mul_zero] at hc; omega
        · omega
      have hident : (2 * w + 1) * (2 * w + 1) + 3 = 4 * (w * w + w + 1) := by
        have h1 : (2 * w + 1) * (2 * w + 1) = 4 * (w * w) + 4 * w + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have : 2 * w * (2 * w) = 4 * (w * w) := by
            have : 2 * w * (2 * w) = (2 * 2) * (w * w) := by ac_rfl
            simpa using this
          omega
        omega
      have hre : (2 * w + 1) * (2 * w + 1) = (q - 3) + (4 * c - 1) * q := by
        have h4c : 4 * (w * w + w + 1) = (4 * c) * q := by rw [hc]; ac_rfl
        have hmul_sub : (4 * c - 1) * q + q = 4 * c * q := by
          rw [Nat.sub_mul, Nat.one_mul]
          have : q ≤ 4 * c * q := Nat.le_mul_of_pos_left q (by omega)
          omega
        omega
      rw [hre, Nat.add_mul_mod_self_right]
    have hu_qr : IsQR q (u % q) := general_reef_u_is_qr hw hq hq_not_dvd hgq (by omega)
    have hneg3_ne : (q - 3) % q ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hu_ne : (u % q) % q ≠ 0 := by rw [Nat.mod_mod]; exact hq_not_dvd
    have hprod_qr : IsQR q ((q - 3) * (u % q)) :=
      (hq.qr_mul (q - 3) (u % q) hneg3_ne hu_ne).mpr ⟨fun _ => hu_qr, fun _ => hneg3_qr⟩
    let s := ((q - 3) * (u % q)) % q
    have hs_pos : 1 ≤ s := by have hne := hprod_qr.1; omega
    have hs_lt : s < q := Nat.mod_lt _ (by omega)
    have hs_qr : IsQR q s := by
      rcases hprod_qr with ⟨hne, x, hx, hxx⟩
      exact ⟨by dsimp only [s]; rw [Nat.mod_mod]; exact hne, x, hx, by dsimp only [s]; rw [Nat.mod_mod]; exact hxx⟩
    rcases (hq.qr_iff_pow2 s hs_pos hs_lt).mp hs_qr with ⟨k, hk_lt, hk_mod⟩
    have hk_le : k ≤ L - 1 := by omega
    have h2k_lt : 2 ^ k < u :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hk_le) hu_gt
    let N := 2 ^ k + 3 * u
    have hN_pos : 1 ≤ N := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      dsimp only [N]; omega
    have hN_lt : N < 4 * u := by dsimp only [N]; omega
    have hN_mod_u : N % u = (2 ^ k) % u := by
      dsimp only [N]
      rw [Nat.add_mul_mod_self_right]
    have hcop2k : Nat.Coprime (2 ^ k) u := Nat.Coprime.pow_left k (coprime_two_of_odd hw.u_odd)
    have hN_cop : Nat.Coprime N u := coprime_of_mod_eq hN_mod_u hcop2k
    have hg2k : g (2 ^ k) = true := by
      have := g_pow2_mul hw (Nat.coprime_one_left u) hw.g_one k
      simpa using this
    have hgN : g N = true := by rw [hw.g_periodic N (2 ^ k) hN_cop hN_mod_u, hg2k]
    have hq_dvd_N : q ∣ N := by
      apply Nat.dvd_of_mod_eq_zero
      dsimp only [N]
      rw [Nat.add_mod, hk_mod]
      dsimp only [s]
      rw [Nat.mul_mod 3 u q, ← Nat.add_mod]
      have hsum : (q - 3) * (u % q) + (3 % q) * (u % q) = q * (u % q) := by
        rw [Nat.mod_eq_of_lt (by omega : 3 < q), ← Nat.add_mul]
        have : q - 3 + 3 = q := by omega
        rw [this]
      rw [hsum, Nat.mul_mod_right]
    have hgq_true := g_of_dvd_clean hw (by omega) hq_dvd_N hN_pos hN_lt hN_cop hgN
    rw [hgq_true] at hgq
    contradiction

/-- **Block 1.2 (J3 Theorem A1 — QNR Prime Forced Divisibility)**:
    For any quadratic reef prime `q = p_min`, any prime `p < q` with `p < T_q(u)`
    (i.e. `2^((q-1)/2 - 1) * p < 3 * u`) and `¬ IsQR q (p % q)` must divide `u`. -/
theorem reef_qnr_prime_dvd_u {u q p : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq : IsQuadraticReefPrime q)
    (hpmin : IsPMin u g q) (hp_prime : IsPrime p)
    (hp_lt : p < q) (hp_bound : 2 ^ ((q - 1) / 2 - 1) * p < 3 * u)
    (hp_nqr : ¬ IsQR q (p % q)) :
    p ∣ u := by
  refine Classical.byContradiction fun hndvd => ?_
  have hp_cop : Nat.Coprime p u := coprime_of_prime_not_dvd hp_prime hndvd
  have hp_pos : 1 ≤ p := by have := hp_prime.1; omega
  have hgp : g p = true := hpmin.2.2 p hp_pos hp_lt hp_cop
  have hq_not_dvd : u % q ≠ 0 := by
    intro h0
    have hdvd : q ∣ u := Nat.dvd_of_mod_eq_zero h0
    have hgcd : Nat.gcd q u = q := Nat.gcd_eq_left hdvd
    have hcop := hpmin.1
    unfold Nat.Coprime at hcop
    have := hq.q_ge_seven
    omega
  exact hp_nqr (general_reef_external_nqr_lockout hw hq hq_not_dvd hpmin.2.1 hp_cop hp_pos hgp hp_bound)

/-- **Block 1.3 (Concrete `q = 23` QNR Primorial Corollary)**:
    For `q = 23 = p_min` and `u ≥ 6486`, `124355 = 5 * 7 * 11 * 17 * 19` divides `u`. -/
private theorem q23_nqr_5  : ¬ IsQR 23 (5 % 23)  := by rw [← isQRBool_iff]; decide
private theorem q23_nqr_7  : ¬ IsQR 23 (7 % 23)  := by rw [← isQRBool_iff]; decide
private theorem q23_nqr_11 : ¬ IsQR 23 (11 % 23) := by rw [← isQRBool_iff]; decide
private theorem q23_nqr_17 : ¬ IsQR 23 (17 % 23) := by rw [← isQRBool_iff]; decide
private theorem q23_nqr_19 : ¬ IsQR 23 (19 % 23) := by rw [← isQRBool_iff]; decide

private theorem isPrime_5  : IsPrime 5  := isPrime_of_check (by decide)
private theorem isPrime_7  : IsPrime 7  := isPrime_of_check (by decide)
private theorem isPrime_11 : IsPrime 11 := isPrime_of_check (by decide)
private theorem isPrime_17 : IsPrime 17 := isPrime_of_check (by decide)
private theorem isPrime_19 : IsPrime 19 := isPrime_of_check (by decide)

theorem reef_q23_qnr_primorial_dvd_u {u : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsPMin u g 23) (hu : 6486 ≤ u) :
    124355 ∣ u := by
  have hq := reef_q23_verified
  have h3u : 19458 ≤ 3 * u := Nat.mul_le_mul_left 3 hu
  have hd5  : 5 ∣ u  := reef_qnr_prime_dvd_u hw hq hpmin isPrime_5  (by decide) (Nat.lt_of_lt_of_le (by decide) h3u) q23_nqr_5
  have hd7  : 7 ∣ u  := reef_qnr_prime_dvd_u hw hq hpmin isPrime_7  (by decide) (Nat.lt_of_lt_of_le (by decide) h3u) q23_nqr_7
  have hd11 : 11 ∣ u := reef_qnr_prime_dvd_u hw hq hpmin isPrime_11 (by decide) (Nat.lt_of_lt_of_le (by decide) h3u) q23_nqr_11
  have hd17 : 17 ∣ u := reef_qnr_prime_dvd_u hw hq hpmin isPrime_17 (by decide) (Nat.lt_of_lt_of_le (by decide) h3u) q23_nqr_17
  have hd19 : 19 ∣ u := reef_qnr_prime_dvd_u hw hq hpmin isPrime_19 (by decide) (Nat.lt_of_lt_of_le (by decide) h3u) q23_nqr_19
  have hc1 : Nat.Coprime 5 7 := (coprime_of_prime_not_dvd isPrime_7 (fun h => absurd (Nat.mod_eq_zero_of_dvd h) (by decide))).symm
  have hc2 : Nat.Coprime 35 11 := (coprime_of_prime_not_dvd isPrime_11 (fun h => absurd (Nat.mod_eq_zero_of_dvd h) (by decide))).symm
  have hc3 : Nat.Coprime 385 17 := (coprime_of_prime_not_dvd isPrime_17 (fun h => absurd (Nat.mod_eq_zero_of_dvd h) (by decide))).symm
  have hc4 : Nat.Coprime 6545 19 := (coprime_of_prime_not_dvd isPrime_19 (fun h => absurd (Nat.mod_eq_zero_of_dvd h) (by decide))).symm
  have h1 : 35 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc1 hd5 hd7
  have h2 : 385 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc2 h1 hd11
  have h3 : 6545 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc3 h2 hd17
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc4 h3 hd19

/-! ## Section 3: Block 2 — J3 Theorem B2-Mersenne (Complete Closure for `q = 23`) -/

private theorem dvd_two_pow_mul_odd_add_one (m : Nat) :
    ∀ k : Nat, (2 ^ m + 1) ∣ (2 ^ (m * (2 * k + 1)) + 1)
  | 0 => by simp
  | k + 1 => by
    rcases dvd_two_pow_mul_odd_add_one m k with ⟨c, hc⟩
    have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hdiff_sq : (2 ^ m + 1) * (2 ^ m - 1) + 1 = 2 ^ (2 * m) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
      have h2m : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by
        have : 2 * m = m + m := by omega
        rw [this, Nat.pow_add]
      rw [h2m]
      have hle1 : 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hexp : m * (2 * (k + 1) + 1) = 2 * m + m * (2 * k + 1) := by
      have h1 : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
      rw [h1, Nat.mul_add, Nat.mul_comm m 2]
    rw [hexp, Nat.pow_add]
    have hstep : 2 ^ (2 * m) * 2 ^ (m * (2 * k + 1)) + 1 + (2 ^ m + 1) * (2 ^ m - 1) =
                 2 ^ (2 * m) * (2 ^ (m * (2 * k + 1)) + 1) := by
      calc 2 ^ (2 * m) * 2 ^ (m * (2 * k + 1)) + 1 + (2 ^ m + 1) * (2 ^ m - 1)
          = 2 ^ (2 * m) * 2 ^ (m * (2 * k + 1)) + ((2 ^ m + 1) * (2 ^ m - 1) + 1) := by omega
        _ = 2 ^ (2 * m) * 2 ^ (m * (2 * k + 1)) + 2 ^ (2 * m) := by rw [hdiff_sq]
        _ = 2 ^ (2 * m) * (2 ^ (m * (2 * k + 1)) + 1) := by rw [Nat.mul_add (2 ^ (2 * m)), Nat.mul_one]
    rw [hc] at hstep
    have hle : 2 ^ m - 1 ≤ 2 ^ (2 * m) * c := by
      have hc_pos : 1 ≤ c := by
        by_cases h0 : c = 0
        · subst h0; simp at hc
        · omega
      have h2m_ge : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 ^ m - 1 ≤ 2 ^ m := by omega
        _ ≤ 2 ^ (2 * m) := h2m_ge
        _ = 2 ^ (2 * m) * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ (2 * m) * c := Nat.mul_le_mul_left _ hc_pos
    refine ⟨2 ^ (2 * m) * c - (2 ^ m - 1), ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hcomm : (2 ^ m + 1) * (2 ^ (2 * m) * c) = 2 ^ (2 * m) * ((2 ^ m + 1) * c) := by ac_rfl
    rw [hcomm]
    omega

/-- **Block 2.1 (Pure `Nat` Odd-Divisor Factorization)**:
    For every odd `d ∣ n`, `(2 ^ (n / d) + 1) ∣ (2 ^ n + 1)`. -/
theorem dvd_two_pow_add_one_of_odd_dvd {d n : Nat} (hodd : d % 2 = 1) (hdvd : d ∣ n) :
    (2 ^ (n / d) + 1) ∣ (2 ^ n + 1) := by
  have hd_pos : 0 < d := by omega
  have hmul : (n / d) * d = n := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' hdvd
  have hd_eq : d = 2 * (d / 2) + 1 := by omega
  have h := dvd_two_pow_mul_odd_add_one (n / d) (d / 2)
  rw [← hd_eq, hmul] at h
  exact h

private theorem pow2_mod23_period (e : Nat) : (2 ^ e) % 23 = (2 ^ (e % 11)) % 23 := by
  have hdiv : e = 11 * (e / 11) + e % 11 := (Nat.div_add_mod e 11).symm
  conv => lhs; rw [hdiv, Nat.pow_add, Nat.mul_mod, Nat.pow_mul]
  have h211 : ∀ k, ((2 ^ 11) ^ k) % 23 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
  rw [h211, Nat.one_mul, Nat.mod_mod]

private theorem mersenne_odd_factor_kills_23 {n d : Nat} {g : Nat → Bool}
    (hw : IsValidWitness (2 ^ n - 1) g)
    (hnot23 : (2 ^ n - 1) % 23 ≠ 0) (hg23 : g 23 = false)
    (hodd : d % 2 = 1) (hdvd : d ∣ n)
    (hsize : 1024 * (2 ^ (n / d) + 1) < 3 * (2 ^ n - 1))
    (hnqr : ¬ IsQR 23 ((2 ^ (n / d) + 1) % 23)) : False := by
  let u := 2 ^ n - 1
  have hu3 : 3 ≤ u := hw.u_ge_three
  have h2n_ge : 4 ≤ 2 ^ n := by dsimp only [u] at hu3; omega
  let D := 2 ^ (n / d) + 1
  have hD_dvd : D ∣ (2 + u) := by
    have h2u : 2 + u = 2 ^ n + 1 := by dsimp only [u]; omega
    rw [h2u]
    exact dvd_two_pow_add_one_of_odd_dvd hodd hdvd
  have h2u_mod : (2 + u) % u = 2 % u := by
    have : 2 + u = 2 + 1 * u := by omega
    rw [this, Nat.add_mul_mod_self_right]
  have h2u_cop : Nat.Coprime (2 + u) u := coprime_of_mod_eq h2u_mod (coprime_two_of_odd hw.u_odd)
  have hg2u : g (2 + u) = true := by
    rw [hw.g_periodic (2 + u) 2 h2u_cop h2u_mod, g_two_true hw]
  have hD_cop : Nat.Coprime D u := by
    rcases hD_dvd with ⟨k, hk⟩
    rw [hk] at h2u_cop
    exact (Nat.coprime_mul_iff_left.mp h2u_cop).1
  have hD_pos : 1 ≤ D := Nat.succ_pos _
  have h2u_pos : 1 ≤ 2 + u := by dsimp only [u]; omega
  have h2u_lt : 2 + u < 4 * u := by dsimp only [u]; omega
  have hgD : g D = true :=
    g_of_dvd_clean hw hD_pos hD_dvd h2u_pos h2u_lt h2u_cop hg2u
  exact hnqr (general_reef_external_nqr_lockout hw reef_q23_verified hnot23 hg23 hD_cop hD_pos hgD hsize)

/-- **Block 2.2 (J3 Theorem B2-Mersenne — J2-2 Infinite Family Killed)**:
    For every `t : Nat`, `u(t) = 2^(360 * (11 * t + 1)) - 1` has NO valid witness `g`
    with `q = 23` dirty (`u % 23 ≠ 0 ∧ g 23 = false`). -/
theorem j2_2_mersenne_family_killed (t : Nat) {g : Nat → Bool}
    (hw : IsValidWitness (2 ^ (360 * (11 * t + 1)) - 1) g)
    (hnot23 : (2 ^ (360 * (11 * t + 1)) - 1) % 23 ≠ 0) (hg23 : g 23 = false) :
    False := by
  let n := 360 * (11 * t + 1)
  let m := 72 * (11 * t + 1)
  have hdvd : 5 ∣ n := ⟨m, by dsimp only [n, m]; omega⟩
  have hnd : n / 5 = m := by dsimp only [n, m]; omega
  have hm_ge : 72 ≤ m := by dsimp only [m]; omega
  have hsize : 1024 * (2 ^ (n / 5) + 1) < 3 * (2 ^ n - 1) := by
    rw [hnd]
    have h5m : n = m + 4 * m := by dsimp only [n, m]; omega
    rw [h5m, Nat.pow_add]
    have h4m_ge : 2 ^ 12 ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2m_ge : 2 ^ 12 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 2 ^ m * 2 ^ 12 ≤ 2 ^ m * 2 ^ (4 * m) := Nat.mul_le_mul_left _ h4m_ge
    have h12 : 2 ^ 12 = 4096 := by decide
    rw [h12] at hmul h2m_ge
    omega
  have hm_mod11 : m % 11 = 6 := by
    dsimp only [m]
    have hre : 72 * (11 * t + 1) = 6 + (72 * t + 6) * 11 := by omega
    rw [hre, Nat.add_mul_mod_self_right]
  have hmod23 : (2 ^ (n / 5) + 1) % 23 = 19 := by
    rw [hnd, Nat.add_mod, pow2_mod23_period m, hm_mod11]
  have hnqr : ¬ IsQR 23 ((2 ^ (n / 5) + 1) % 23) := by
    rw [hmod23, ← isQRBool_iff]
    decide
  exact mersenne_odd_factor_kills_23 hw hnot23 hg23 (by decide) hdvd hsize hnqr

private def mersenneChooseD (r : Nat) : Nat :=
  if r == 2 || r == 3 || r == 8 || r == 9 then 5 else 3

private theorem mersenne_mod11_nqr_check :
    (List.range 10).all (fun i =>
      let r := i + 1
      let d := mersenneChooseD r
      let invd := if d == 3 then 4 else 9
      let m := (r * invd) % 11
      !isQRBool 23 ((powMod 2 m 23 + 1) % 23)) = true := by decide

/-- **Block 2.3 (J3 Theorem B2-Mersenne — Complete Closure for All `n ≥ 14`, `3 ∣ n`, `5 ∣ n`)**:
    For every `n ≥ 14` with `3 ∣ n` and `5 ∣ n`, `u = 2^n - 1` has NO valid witness `g`
    with `Nat.Coprime 23 u ∧ g 23 = false`. -/
theorem mersenne_23_no_solution {n : Nat} {g : Nat → Bool}
    (hn : 14 ≤ n) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hw : IsValidWitness (2 ^ n - 1) g)
    (hcop23 : Nat.Coprime 23 (2 ^ n - 1)) (hg23 : g 23 = false) :
    False := by
  have hnot23 : (2 ^ n - 1) % 23 ≠ 0 := by
    intro h0
    have hdvd : 23 ∣ (2 ^ n - 1) := Nat.dvd_of_mod_eq_zero h0
    have hgcd : Nat.gcd 23 (2 ^ n - 1) = 23 := Nat.gcd_eq_left hdvd
    unfold Nat.Coprime at hcop23
    omega
  have hn11_ne0 : n % 11 ≠ 0 := by
    intro h0
    have h2n_mod : (2 ^ n) % 23 = 1 := by
      rw [pow2_mod23_period n, h0]
    have h2n_ge : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hsub0 : (2 ^ n - 1) % 23 = 0 := by
      have h1 : 2 ^ n = 23 * (2 ^ n / 23) + 1 := by
        have := (Nat.div_add_mod (2 ^ n) 23).symm
        rw [h2n_mod] at this; exact this
      have h2 : 2 ^ n - 1 = 23 * (2 ^ n / 23) := by omega
      rw [h2, Nat.mul_mod_right]
    exact hnot23 hsub0
  let r := n % 11
  have hr_pos : 1 ≤ r := by dsimp only [r]; omega
  have hr_lt : r < 11 := Nat.mod_lt n (by omega)
  let d := mersenneChooseD r
  have hd_cases : d = 3 ∨ d = 5 := by
    dsimp only [d, mersenneChooseD]
    split <;> simp
  have hd_odd : d % 2 = 1 := by rcases hd_cases with h | h <;> rw [h]
  have hd_dvd : d ∣ n := by rcases hd_cases with h | h <;> rw [h] <;> assumption
  have h15_dvd : 15 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h5
  have hn_ge15 : 15 ≤ n := by
    rcases h15_dvd with ⟨k, hk⟩
    have : 1 ≤ k := by omega
    omega
  have hsize : 1024 * (2 ^ (n / d) + 1) < 3 * (2 ^ n - 1) := by
    have hdiff : 10 ≤ n - n / d := by
      rcases hd_cases with h | h <;> rw [h] <;> omega
    have hsum : n = n / d + (n - n / d) := by
      rcases hd_cases with h | h <;> rw [h] <;> omega
    conv => rhs; rw [hsum, Nat.pow_add]
    have hge10 : 1024 ≤ 2 ^ (n - n / d) := by
      have : 2 ^ 10 = 1024 := by decide
      rw [← this]
      exact Nat.pow_le_pow_right (by omega) hdiff
    have hmul : 2 ^ (n / d) * 1024 ≤ 2 ^ (n / d) * 2 ^ (n - n / d) :=
      Nat.mul_le_mul_left _ hge10
    have h2nd_ge : 8 ≤ 2 ^ (n / d) := by
      have h3le : 3 ≤ n / d := by rcases hd_cases with h | h <;> rw [h] <;> omega
      have : 2 ^ 3 = 8 := by decide
      rw [← this]
      exact Nat.pow_le_pow_right (by omega) h3le
    omega
  have hm_mod11 : (n / d) % 11 = (r * (if d == 3 then 4 else 9)) % 11 := by
    have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    rcases hd_cases with hd3 | hd5
    · rw [hd3] at hmul_eq ⊢
      have h1 : (4 * (3 * (n / 3))) % 11 = (4 * n) % 11 := by rw [hmul_eq]
      have h2 : (4 * (3 * (n / 3))) % 11 = (n / 3) % 11 := by
        have hre : 4 * (3 * (n / 3)) = (n / 3) + (n / 3) * 11 := by omega
        rw [hre, Nat.add_mul_mod_self_right]
      rw [← h2, h1]
      dsimp only [r]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [Nat.mul_comm (n % 11) 4, Nat.mul_mod 4 (n % 11) 11, Nat.mod_mod, ← Nat.mul_mod]
    · rw [hd5] at hmul_eq ⊢
      have h1 : (9 * (5 * (n / 5))) % 11 = (9 * n) % 11 := by rw [hmul_eq]
      have h2 : (9 * (5 * (n / 5))) % 11 = (n / 5) % 11 := by
        have hre : 9 * (5 * (n / 5)) = (n / 5) + (4 * (n / 5)) * 11 := by omega
        rw [hre, Nat.add_mul_mod_self_right]
      rw [← h2, h1]
      dsimp only [r]
      have hne : (5 == 3) = false := by decide
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mul_comm (n % 11) 9, Nat.mul_mod 9 (n % 11) 11, Nat.mod_mod, ← Nat.mul_mod]
  have hnqr : ¬ IsQR 23 ((2 ^ (n / d) + 1) % 23) := by
    rw [← isQRBool_iff]
    have hchk := mersenne_mod11_nqr_check
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hchk
    have hstep := hchk (r - 1) (by omega)
    have hre : r - 1 + 1 = r := by omega
    rw [hre] at hstep
    have hmod_eq : (2 ^ (n / d) + 1) % 23 = (powMod 2 ((r * (if d == 3 then 4 else 9)) % 11) 23 + 1) % 23 := by
      rw [Nat.add_mod, pow2_mod23_period (n / d), hm_mod11, powMod_eq, Nat.add_mod, Nat.mod_mod]
    rw [hmod_eq]
    intro htrue
    dsimp only [d] at htrue
    rw [htrue] at hstep
    contradiction
  exact mersenne_odd_factor_kills_23 hw hnot23 hg23 hd_odd hd_dvd hsize hnqr

/-- **Block 2.4 (Unconditional Mersenne Closure for `q = 23`, all `2^n - 1 ≥ 6486`)**:
    Combines Block 1 (`7 ∣ u → 3 ∣ n` and `11 ∣ u → 5 ∣ n`) with `mersenne_23_no_solution`
    to eliminate EVERY Mersenne modulus `u = 2^n - 1 ≥ 6486` under `p_min = 23`. -/
theorem mersenne_23_pmin_impossible_ge_6486 {n : Nat} {g : Nat → Bool}
    (hu : 6486 ≤ 2 ^ n - 1)
    (hw : IsValidWitness (2 ^ n - 1) g)
    (hpmin : IsPMin (2 ^ n - 1) g 23) :
    False := by
  have hprim := reef_q23_qnr_primorial_dvd_u hw hpmin hu
  have hd7 : 7 ∣ (2 ^ n - 1) := Nat.dvd_trans (by decide : 7 ∣ 124355) hprim
  have hd11 : 11 ∣ (2 ^ n - 1) := Nat.dvd_trans (by decide : 11 ∣ 124355) hprim
  have h2n_ge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have h3_dvd : 3 ∣ n := by
    have hmod7 : (2 ^ n) % 7 = 1 := by
      rcases hd7 with ⟨k, hk⟩
      have hre : 2 ^ n = 1 + k * 7 := by omega
      rw [hre, Nat.add_mul_mod_self_right]
    have hper7 : (2 ^ n) % 7 = (2 ^ (n % 3)) % 7 := by
      have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
      conv => lhs; rw [hdiv, Nat.pow_add, Nat.mul_mod, Nat.pow_mul]
      have h23 : ∀ k, ((2 ^ 3) ^ k) % 7 = 1 := by
        intro k; induction k with
        | zero => decide
        | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
      rw [h23, Nat.one_mul, Nat.mod_mod]
    rw [hper7] at hmod7
    have hlt3 : n % 3 < 3 := Nat.mod_lt n (by omega)
    have h0 : n % 3 = 0 := by
      by_cases h1 : n % 3 = 1
      · rw [h1] at hmod7; exact absurd hmod7 (by decide)
      · by_cases h2 : n % 3 = 2
        · rw [h2] at hmod7; exact absurd hmod7 (by decide)
        · omega
    exact Nat.dvd_of_mod_eq_zero h0
  have h5_dvd : 5 ∣ n := by
    have hmod11 : (2 ^ n) % 11 = 1 := by
      rcases hd11 with ⟨k, hk⟩
      have hre : 2 ^ n = 1 + k * 11 := by omega
      rw [hre, Nat.add_mul_mod_self_right]
    have hper11 : (2 ^ n) % 11 = (2 ^ (n % 10)) % 11 := by
      have hdiv : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
      conv => lhs; rw [hdiv, Nat.pow_add, Nat.mul_mod, Nat.pow_mul]
      have h210 : ∀ k, ((2 ^ 10) ^ k) % 11 = 1 := by
        intro k; induction k with
        | zero => decide
        | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
      rw [h210, Nat.one_mul, Nat.mod_mod]
    rw [hper11] at hmod11
    have hlt10 : n % 10 < 10 := Nat.mod_lt n (by omega)
    have hmod5 : n % 5 = 0 := by
      have h05 : n % 10 = 0 ∨ n % 10 = 5 := by
        by_cases c0 : n % 10 = 0; · exact Or.inl c0
        by_cases c1 : n % 10 = 1; · rw [c1] at hmod11; exact absurd hmod11 (by decide)
        by_cases c2 : n % 10 = 2; · rw [c2] at hmod11; exact absurd hmod11 (by decide)
        by_cases c3 : n % 10 = 3; · rw [c3] at hmod11; exact absurd hmod11 (by decide)
        by_cases c4 : n % 10 = 4; · rw [c4] at hmod11; exact absurd hmod11 (by decide)
        by_cases c5 : n % 10 = 5; · exact Or.inr c5
        by_cases c6 : n % 10 = 6; · rw [c6] at hmod11; exact absurd hmod11 (by decide)
        by_cases c7 : n % 10 = 7; · rw [c7] at hmod11; exact absurd hmod11 (by decide)
        by_cases c8 : n % 10 = 8; · rw [c8] at hmod11; exact absurd hmod11 (by decide)
        have c9 : n % 10 = 9 := by omega
        rw [c9] at hmod11; exact absurd hmod11 (by decide)
      omega
    exact Nat.dvd_of_mod_eq_zero hmod5
  have hn14 : 14 ≤ n := by
    have h15 : 15 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3_dvd h5_dvd
    rcases h15 with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · rw [hk0, Nat.mul_zero] at hk; rw [hk] at hu; exact absurd hu (by decide)
    · omega
  exact mersenne_23_no_solution hn14 h3_dvd h5_dvd hw hpmin.1 hpmin.2.1

/-! ## Section 4: Exact Rational Interval Contraction & Finite-Orbit `T₂`-Doubling Engine -/

abbrev Rat01 := Nat × Nat
abbrev Interval := Rat01 × Rat01

inductive GapTag where
  | gap (m d gIdx : Nat)
  | wrap (m d : Nat)
  deriving Repr

private def ratLe (a b : Rat01) : Bool := a.1 * b.2 ≤ b.1 * a.2
private def ratLt (a b : Rat01) : Bool := a.1 * b.2 < b.1 * a.2

def InInterval (iv : Interval) (r u : Nat) : Prop :=
  iv.1.1 * u ≤ r * iv.1.2 ∧ r * iv.2.2 ≤ iv.2.1 * u

def InIntervals (K : List Interval) (r u : Nat) : Prop :=
  ∃ iv ∈ K, InInterval iv r u

private def validInterval (iv : Interval) : Bool :=
  0 < iv.1.2 && 0 < iv.2.2 && ratLe iv.1 iv.2

private def sortedIntervalsAux : List Interval → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => ratLt a.2 b.1 && sortedIntervalsAux (b :: rest)

private def validK (K : List Interval) : Bool :=
  match K with
  | [] => false
  | first :: _ =>
    K.all validInterval && sortedIntervalsAux K &&
    ratLt (0, 1) first.1 &&
    match K.getLast? with
    | none => false
    | some last => ratLt last.2 (1, 1)

private def gapsOfAux (prevHi : Rat01) : List Interval → List Interval
  | [] => [(prevHi, (1, 1))]
  | iv :: rest => (prevHi, iv.1) :: gapsOfAux iv.2 rest

private def gapsOf (K : List Interval) : List Interval :=
  gapsOfAux (0, 1) K

private def scaleShift (x : Rat01) (m d : Nat) : Rat01 :=
  (x.1 + d * x.2, m * x.2)

private def pieceBounds (Kprev : List Interval) (tag : GapTag) : Option Interval :=
  let gaps := gapsOf Kprev
  match tag with
  | .gap m d gIdx =>
    if m == 0 || d ≥ m then none
    else match gaps[gIdx]? with
    | none => none
    | some (glo, ghi) => some (scaleShift glo m d, scaleShift ghi m d)
  | .wrap m d =>
    if m ≤ 1 || d == 0 || d ≥ m then none
    else match Kprev.head?, Kprev.getLast? with
    | some first, some last =>
      some (scaleShift last.2 m (d - 1), scaleShift first.1 m d)
    | _, _ => none

private def tagMult : GapTag → Nat
  | .gap m _ _ => m
  | .wrap m _ => m

private def checkCoverAux (mults : List Nat) (Kprev : List Interval) (curHi hi : Rat01) :
    List GapTag → Bool
  | [] => ratLe hi curHi
  | t :: rest =>
    if !(mults.contains (tagMult t)) then false
    else match pieceBounds Kprev t with
    | none => false
    | some (plo, phi) =>
      if ratLt plo curHi then
        checkCoverAux mults Kprev (if ratLt curHi phi then phi else curHi) hi rest
      else false

private def checkCover (mults : List Nat) (Kprev : List Interval) (lo hi : Rat01) :
    List GapTag → Bool
  | [] => false
  | t :: rest =>
    if !(mults.contains (tagMult t)) then false
    else match pieceBounds Kprev t with
    | none => false
    | some (plo, phi) =>
      if ratLe plo lo && ratLt lo phi then
        checkCoverAux mults Kprev phi hi rest
      else false

private def checkGapList (mults : List Nat) (Kprev : List Interval) :
    List Interval → List (List GapTag) → Bool
  | [], [] => true
  | (lo, hi) :: gs, ts :: cs =>
    checkCover mults Kprev lo hi ts && checkGapList mults Kprev gs cs
  | _, _ => false

private def checkStep (mults : List Nat) (Kprev Knext : List Interval)
    (cert : List (List GapTag)) : Bool :=
  validK Kprev && validK Knext && checkGapList mults Kprev (gapsOf Knext) cert

private def distLt (x f : Rat01) (D : Nat) : Bool :=
  let lhs := x.1 * f.2
  let rhs := f.1 * x.2
  let diff := if lhs ≥ rhs then lhs - rhs else rhs - lhs
  D * diff < x.2 * f.2

private def checkInBall (K : List Interval) (F : List Rat01) (D : Nat) : Bool :=
  K.all fun iv => F.any fun f => distLt iv.1 f D && distLt iv.2 f D

/-! ### Soundness of the Interval Contraction Checker -/

private theorem ratLe_trans_point {a b : Rat01} {r u : Nat}
    (ha : 0 < a.2) (h : ratLe a b = true) (hr : b.1 * u < r * b.2) :
    a.1 * u < r * a.2 := by
  unfold ratLe at h
  simp only [decide_eq_true_eq] at h
  have h1 : a.1 * u * b.2 ≤ b.1 * u * a.2 := by
    have : a.1 * b.2 * u ≤ b.1 * a.2 * u := Nat.mul_le_mul_right u h
    have l1 : a.1 * u * b.2 = a.1 * b.2 * u := by ac_rfl
    have r1 : b.1 * u * a.2 = b.1 * a.2 * u := by ac_rfl
    omega
  have h2 : b.1 * u * a.2 < r * b.2 * a.2 := Nat.mul_lt_mul_of_pos_right hr ha
  have h3 : a.1 * u * b.2 < r * a.2 * b.2 := by
    have : r * b.2 * a.2 = r * a.2 * b.2 := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_right h3

private theorem ratLe_trans_point_hi {a b : Rat01} {r u : Nat}
    (hb : 0 < b.2) (h : ratLe a b = true) (hr : r * a.2 < a.1 * u) :
    r * b.2 < b.1 * u := by
  unfold ratLe at h
  simp only [decide_eq_true_eq] at h
  have h1 : r * a.2 * b.2 < a.1 * u * b.2 := Nat.mul_lt_mul_of_pos_right hr hb
  have h2 : a.1 * u * b.2 ≤ b.1 * u * a.2 := by
    have : a.1 * b.2 * u ≤ b.1 * a.2 * u := Nat.mul_le_mul_right u h
    have l1 : a.1 * u * b.2 = a.1 * b.2 * u := by ac_rfl
    have r1 : b.1 * u * a.2 = b.1 * a.2 * u := by ac_rfl
    omega
  have h3 : r * b.2 * a.2 < b.1 * u * a.2 := by
    have : r * a.2 * b.2 = r * b.2 * a.2 := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_right h3

private theorem ratLt_dichotomy {a b : Rat01} {r u : Nat}
    (hu : 0 < u) (h : ratLt a b = true) :
    a.1 * u < r * a.2 ∨ r * b.2 < b.1 * u := by
  unfold ratLt at h
  simp only [decide_eq_true_eq] at h
  by_cases h1 : a.1 * u < r * a.2
  · exact Or.inl h1
  · right
    have hge : r * a.2 ≤ a.1 * u := by omega
    have h2 : r * a.2 * b.2 ≤ a.1 * u * b.2 := Nat.mul_le_mul_right b.2 hge
    have h3 : a.1 * b.2 * u < b.1 * a.2 * u := Nat.mul_lt_mul_of_pos_right h hu
    have h4 : r * b.2 * a.2 < b.1 * u * a.2 := by
      have l1 : r * a.2 * b.2 = r * b.2 * a.2 := by ac_rfl
      have l2 : a.1 * u * b.2 = a.1 * b.2 * u := by ac_rfl
      have r2 : b.1 * u * a.2 = b.1 * a.2 * u := by ac_rfl
      omega
    exact Nat.lt_of_mul_lt_mul_right h4

private theorem validK_denoms {K : List Interval} (hK : validK K = true) :
    ∀ iv ∈ K, 0 < iv.1.2 ∧ 0 < iv.2.2 ∧ ratLe iv.1 iv.2 = true := by
  cases K with
  | nil => simp [validK] at hK
  | cons first rest =>
    unfold validK at hK
    simp only [Bool.and_eq_true, List.all_eq_true] at hK
    intro iv hiv
    have := hK.1.1.1 iv hiv
    unfold validInterval at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

private theorem validK_head_last_le_one {K : List Interval} (hK : validK K = true) :
    ∀ iv ∈ K, iv.1.1 ≤ iv.1.2 ∧ iv.2.1 ≤ iv.2.2 := by
  cases K with
  | nil => simp [validK] at hK
  | cons first rest =>
    unfold validK at hK
    simp only [Bool.and_eq_true] at hK
    rcases hK with ⟨⟨⟨hall, hsort⟩, _⟩, hlast⟩
    cases hgl : (first :: rest).getLast? with
    | none => rw [hgl] at hlast; contradiction
    | some last =>
      rw [hgl] at hlast
      have haux : ∀ L : List Interval,
          (∀ iv ∈ L, validInterval iv = true) → sortedIntervalsAux L = true →
          ∀ x, L.getLast? = some x → ratLt x.2 (1, 1) = true →
          ∀ iv ∈ L, iv.1.1 ≤ iv.1.2 ∧ iv.2.1 ≤ iv.2.2 := by
        intro L
        induction L with
        | nil => intro _ _ _ h; simp at h
        | cons a tl ih =>
          intro ha hs x hx hlt1 iv hiv
          cases tl with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hx
            simp only [List.mem_singleton] at hiv
            subst hx; subst hiv
            have ha0 := ha iv (by simp)
            unfold validInterval ratLe at ha0
            unfold ratLt at hlt1
            simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.mul_one, Nat.one_mul] at ha0 hlt1
            have h1 : iv.1.1 * iv.2.2 ≤ iv.2.1 * iv.1.2 := ha0.2
            have h2 : iv.2.1 < iv.2.2 := hlt1
            have h3 : iv.1.1 * iv.2.2 ≤ iv.2.2 * iv.1.2 :=
              Nat.le_trans h1 (Nat.mul_le_mul_right iv.1.2 (Nat.le_of_lt h2))
            have h4 : iv.1.1 ≤ iv.1.2 := by
              rw [Nat.mul_comm iv.2.2 iv.1.2] at h3
              exact Nat.le_of_mul_le_mul_right h3 ha0.1.2
            exact ⟨h4, Nat.le_of_lt h2⟩
          | cons b tl2 =>
            simp only [sortedIntervalsAux, Bool.and_eq_true] at hs
            have hgl2 : (b :: tl2).getLast? = some x := by simpa using hx
            have ihtl := ih (fun w hw => ha w (by simp [hw])) hs.2 x hgl2 hlt1
            simp only [List.mem_cons] at hiv
            rcases hiv with rfl | hmem
            · have hb := ihtl b (by simp)
              have ha_v := ha iv (by simp)
              unfold validInterval ratLe at ha_v
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ha_v
              have hltab := hs.1
              unfold ratLt at hltab
              simp only [decide_eq_true_eq] at hltab
              have hb_v : 0 < b.1.2 := by
                have := ha b (by simp)
                unfold validInterval at this
                simp only [Bool.and_eq_true, decide_eq_true_eq] at this
                exact this.1.1
              have ha2 : iv.2.1 ≤ iv.2.2 := by
                have h1 : iv.2.1 * b.1.2 < b.1.1 * iv.2.2 := hltab
                have h2 : b.1.1 * iv.2.2 ≤ b.1.2 * iv.2.2 := Nat.mul_le_mul_right iv.2.2 hb.1
                have h3 : iv.2.1 * b.1.2 < iv.2.2 * b.1.2 := by rw [Nat.mul_comm b.1.2 iv.2.2] at h2; omega
                exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right h3)
              have ha1 : iv.1.1 ≤ iv.1.2 := by
                have h1 : iv.1.1 * iv.2.2 ≤ iv.2.1 * iv.1.2 := ha_v.2
                have h2 : iv.2.1 * iv.1.2 ≤ iv.2.2 * iv.1.2 := Nat.mul_le_mul_right iv.1.2 ha2
                have h3 : iv.1.1 * iv.2.2 ≤ iv.1.2 * iv.2.2 := by rw [Nat.mul_comm iv.2.2 iv.1.2] at h2; omega
                exact Nat.le_of_mul_le_mul_right h3 ha_v.1.2
              exact ⟨ha1, ha2⟩
            · exact ihtl iv (by simp [hmem])
      exact haux (first :: rest) (by rw [← List.all_eq_true]; exact hall) hsort last hgl hlast

private theorem gapsOfAux_bounds_valid :
    ∀ (prevHi : Rat01) (K : List Interval),
      0 < prevHi.2 → prevHi.1 ≤ prevHi.2 →
      (∀ iv ∈ K, 0 < iv.1.2 ∧ 0 < iv.2.2 ∧ iv.1.1 ≤ iv.1.2 ∧ iv.2.1 ≤ iv.2.2) →
      ∀ g ∈ gapsOfAux prevHi K, 0 < g.1.2 ∧ 0 < g.2.2 ∧ g.1.1 ≤ g.1.2 ∧ g.2.1 ≤ g.2.2 := by
  intro prevHi K
  induction K generalizing prevHi with
  | nil =>
    intro h1 h2 _ g hg
    simp only [gapsOfAux, List.mem_singleton] at hg
    subst hg
    exact ⟨h1, by dsimp; omega, h2, by dsimp; omega⟩
  | cons iv rest ih =>
    intro h1 h2 hall g hg
    simp only [gapsOfAux, List.mem_cons] at hg
    have hiv := hall iv (by simp)
    rcases hg with rfl | hmem
    · exact ⟨h1, hiv.1, h2, hiv.2.2.1⟩
    · exact ih iv.2 hiv.2.1 hiv.2.2.2 (fun x hx => hall x (by simp [hx])) g hmem

private def HeadGt (p : Rat01) : List Interval → Prop
  | [] => True
  | first :: _ => ratLt p first.1 = true

private theorem not_in_intervals_of_in_gapAux :
    ∀ (prevHi : Rat01) (K : List Interval) (r u : Nat),
      0 < prevHi.2 → 0 < u →
      (∀ iv ∈ K, 0 < iv.1.2 ∧ 0 < iv.2.2 ∧ ratLe iv.1 iv.2 = true) →
      sortedIntervalsAux K = true →
      HeadGt prevHi K →
      ∀ g ∈ gapsOfAux prevHi K,
        g.1.1 * u < r * g.1.2 → r * g.2.2 < g.2.1 * u →
        ¬ InIntervals K r u := by
  intro prevHi K
  induction K generalizing prevHi with
  | nil =>
    intro r u _ _ _ _ _ _ _ _ _ ⟨_, hmem, _⟩
    simp at hmem
  | cons a rest ih =>
    intro r u hprev hu hall hsort hlt0 g hg hlo hhi ⟨iv, hiv, hinv⟩
    simp only [gapsOfAux, List.mem_cons] at hg
    have ha := hall a (by simp)
    rcases hg with rfl | hmem
    · -- g = (prevHi, a.1): r/u < a.1, and every iv in (a :: rest) has iv.1 >= a.1
      have hge_a1 : ∀ (L : List Interval),
          (∀ x ∈ L, 0 < x.1.2 ∧ 0 < x.2.2 ∧ ratLe x.1 x.2 = true) →
          sortedIntervalsAux L = true →
          ∀ x tl y, L = x :: tl → y ∈ L → ratLe x.1 y.1 = true := by
        intro L
        induction L with
        | nil => intro _ _ _ _ _ h; cases h
        | cons x tl ihtl =>
          intro h1 h2 x' tl' y heq hy
          injection heq with hxx _; subst hxx
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hytl
          · unfold ratLe; simp
          · cases tl with
            | nil => simp at hytl
            | cons z tl2 =>
              simp only [sortedIntervalsAux, Bool.and_eq_true] at h2
              have hxz : ratLe x.1 z.1 = true := by
                have hx := h1 x (by simp)
                have hz := h1 z (by simp)
                unfold ratLe at hx ⊢; unfold ratLt at h2
                simp only [decide_eq_true_eq] at hx h2 ⊢
                have h1' : x.1.1 * x.2.2 * z.1.2 ≤ x.2.1 * x.1.2 * z.1.2 := Nat.mul_le_mul_right z.1.2 hx.2.2
                have h2' : x.2.1 * z.1.2 * x.1.2 < z.1.1 * x.2.2 * x.1.2 := Nat.mul_lt_mul_of_pos_right h2.1 hx.1
                have h3' : x.1.1 * z.1.2 * x.2.2 < z.1.1 * x.1.2 * x.2.2 := by
                  have a1 : x.1.1 * x.2.2 * z.1.2 = x.1.1 * z.1.2 * x.2.2 := by ac_rfl
                  have a2 : x.2.1 * x.1.2 * z.1.2 = x.2.1 * z.1.2 * x.1.2 := by ac_rfl
                  have a3 : z.1.1 * x.2.2 * x.1.2 = z.1.1 * x.1.2 * x.2.2 := by ac_rfl
                  omega
                exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right h3')
              have hzy := ihtl (fun w hw => h1 w (by simp [hw])) h2.2 z tl2 y rfl hytl
              have hz := h1 z (by simp)
              unfold ratLe at hxz hzy ⊢
              simp only [decide_eq_true_eq] at hxz hzy ⊢
              have m1 : x.1.1 * z.1.2 * y.1.2 ≤ z.1.1 * x.1.2 * y.1.2 := Nat.mul_le_mul_right y.1.2 hxz
              have m2 : z.1.1 * y.1.2 * x.1.2 ≤ y.1.1 * z.1.2 * x.1.2 := Nat.mul_le_mul_right x.1.2 hzy
              have m3 : x.1.1 * y.1.2 * z.1.2 ≤ y.1.1 * x.1.2 * z.1.2 := by
                have e1 : x.1.1 * z.1.2 * y.1.2 = x.1.1 * y.1.2 * z.1.2 := by ac_rfl
                have e2 : z.1.1 * x.1.2 * y.1.2 = z.1.1 * y.1.2 * x.1.2 := by ac_rfl
                have e3 : y.1.1 * z.1.2 * x.1.2 = y.1.1 * x.1.2 * z.1.2 := by ac_rfl
                omega
              exact Nat.le_of_mul_le_mul_right m3 hz.1
      have hle_iv := hge_a1 (a :: rest) hall hsort a rest iv rfl hiv
      have hiv_v := hall iv hiv
      have hlt_iv := ratLe_trans_point_hi hiv_v.1 hle_iv hhi
      have := hinv.1
      omega
    · have hsort_rest : sortedIntervalsAux rest = true := by
        cases rest with
        | nil => rfl
        | cons b tl => simp [sortedIntervalsAux] at hsort; exact hsort.2
      have hlt_rest : HeadGt a.2 rest := by
        cases rest with
        | nil => trivial
        | cons b tl => simp [sortedIntervalsAux] at hsort; exact hsort.1
      simp only [List.mem_cons] at hiv
      rcases hiv with rfl | hiv_rest
      · have hg1_ge_a2 : ∀ (p : Rat01) (L : List Interval),
            0 < p.2 →
            (∀ x ∈ L, 0 < x.1.2 ∧ 0 < x.2.2 ∧ ratLe x.1 x.2 = true) →
            sortedIntervalsAux L = true →
            HeadGt p L →
            ∀ g' ∈ gapsOfAux p L, 0 < g'.1.2 ∧ ratLe p g'.1 = true := by
          intro p L
          induction L generalizing p with
          | nil =>
            intro hp _ _ _ g' hg'
            simp only [gapsOfAux, List.mem_singleton] at hg'
            subst hg'
            exact ⟨hp, by unfold ratLe; simp⟩
          | cons b tl ihL =>
            intro hp h1 h2 hltb g' hg'
            simp only [gapsOfAux, List.mem_cons] at hg'
            rcases hg' with rfl | hg'_tl
            · exact ⟨hp, by unfold ratLe; simp⟩
            · have hb := h1 b (by simp)
              have h2' : sortedIntervalsAux tl = true := by
                cases tl with | nil => rfl | cons c _ => simp [sortedIntervalsAux] at h2; exact h2.2
              have hlt' : HeadGt b.2 tl := by
                cases tl with | nil => trivial | cons c _ => simp [sortedIntervalsAux] at h2; exact h2.1
              have hrec := ihL b.2 hb.2.1 (fun x hx => h1 x (by simp [hx])) h2' hlt' g' hg'_tl
              have hpb2 : ratLe p b.2 = true := by
                unfold HeadGt ratLt at hltb; unfold ratLe at hb ⊢
                simp only [decide_eq_true_eq] at hltb hb ⊢
                have m1 : p.1 * b.1.2 * b.2.2 < b.1.1 * p.2 * b.2.2 := Nat.mul_lt_mul_of_pos_right hltb hb.2.1
                have m2 : b.1.1 * b.2.2 * p.2 ≤ b.2.1 * b.1.2 * p.2 := Nat.mul_le_mul_right p.2 hb.2.2
                have m3 : p.1 * b.2.2 * b.1.2 < b.2.1 * p.2 * b.1.2 := by
                  have e1 : p.1 * b.1.2 * b.2.2 = p.1 * b.2.2 * b.1.2 := by ac_rfl
                  have e2 : b.1.1 * p.2 * b.2.2 = b.1.1 * b.2.2 * p.2 := by ac_rfl
                  have e3 : b.2.1 * b.1.2 * p.2 = b.2.1 * p.2 * b.1.2 := by ac_rfl
                  omega
                exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right m3)
              refine ⟨hrec.1, ?_⟩
              have hbg := hrec.2
              unfold ratLe at hpb2 hbg ⊢
              simp only [decide_eq_true_eq] at hpb2 hbg ⊢
              have m1 : p.1 * b.2.2 * g'.1.2 ≤ b.2.1 * p.2 * g'.1.2 := Nat.mul_le_mul_right g'.1.2 hpb2
              have m2 : b.2.1 * g'.1.2 * p.2 ≤ g'.1.1 * b.2.2 * p.2 := Nat.mul_le_mul_right p.2 hbg
              have m3 : p.1 * g'.1.2 * b.2.2 ≤ g'.1.1 * p.2 * b.2.2 := by
                have e1 : p.1 * b.2.2 * g'.1.2 = p.1 * g'.1.2 * b.2.2 := by ac_rfl
                have e2 : b.2.1 * p.2 * g'.1.2 = b.2.1 * g'.1.2 * p.2 := by ac_rfl
                have e3 : g'.1.1 * b.2.2 * p.2 = g'.1.1 * p.2 * b.2.2 := by ac_rfl
                omega
              exact Nat.le_of_mul_le_mul_right m3 hb.2.1
        have hga := hg1_ge_a2 iv.2 rest ha.2.1 (fun x hx => hall x (by simp [hx])) hsort_rest hlt_rest g hmem
        have hlt_a2 := ratLe_trans_point ha.2.1 hga.2 hlo
        have := hinv.2
        omega
      · exact ih a.2 r u ha.2.1 hu (fun x hx => hall x (by simp [hx])) hsort_rest hlt_rest g hmem hlo hhi ⟨iv, hiv_rest, hinv⟩

private theorem not_in_intervals_of_in_gap {K : List Interval} {r u : Nat}
    (hK : validK K = true) (hu : 0 < u)
    {g : Interval} (hg : g ∈ gapsOf K)
    (hlo : g.1.1 * u < r * g.1.2) (hhi : r * g.2.2 < g.2.1 * u) :
    ¬ InIntervals K r u := by
  cases K with
  | nil => simp [validK] at hK
  | cons first rest =>
    have hden := validK_denoms hK
    unfold validK at hK
    simp only [Bool.and_eq_true] at hK
    exact not_in_intervals_of_in_gapAux (0, 1) (first :: rest) r u (by omega) hu hden hK.1.1.2 hK.1.2 g hg hlo hhi

private theorem exists_gap_of_not_inIntervals {K : List Interval} {r u : Nat}
    (_hr0 : 0 < r) (hru : r < u)
    (hnot : ¬ InIntervals K r u) :
    ∃ g ∈ gapsOf K, g.1.1 * u < r * g.1.2 ∧ r * g.2.2 < g.2.1 * u := by
  suffices haux : ∀ (prevHi : Rat01) (L : List Interval),
      prevHi.1 * u < r * prevHi.2 → ¬ InIntervals L r u →
      ∃ g ∈ gapsOfAux prevHi L, g.1.1 * u < r * g.1.2 ∧ r * g.2.2 < g.2.1 * u by
    exact haux (0, 1) K (by omega) hnot
  intro prevHi L
  induction L generalizing prevHi with
  | nil =>
    intro hlo _
    exact ⟨(prevHi, (1, 1)), by simp [gapsOfAux], hlo, by dsimp; omega⟩
  | cons iv rest ih =>
    intro hlo hnotL
    by_cases hlt : r * iv.1.2 < iv.1.1 * u
    · exact ⟨(prevHi, iv.1), by simp [gapsOfAux], hlo, hlt⟩
    · have hge : iv.1.1 * u ≤ r * iv.1.2 := by omega
      have hgt : iv.2.1 * u < r * iv.2.2 := by
        by_cases hle : r * iv.2.2 ≤ iv.2.1 * u
        · exfalso; exact hnotL ⟨iv, by simp, hge, hle⟩
        · omega
      have hnot_rest : ¬ InIntervals rest r u := fun ⟨x, hx, hinx⟩ =>
        hnotL ⟨x, by simp [hx], hinx⟩
      rcases ih iv.2 hgt hnot_rest with ⟨g, hg, h1, h2⟩
      exact ⟨g, by simp [gapsOfAux, hg], h1, h2⟩

private theorem piece_sound {Kprev : List Interval} {tag : GapTag} {plo phi : Rat01} {r u : Nat}
    (hK : validK Kprev = true) (hu : 0 < u)
    (hb : pieceBounds Kprev tag = some (plo, phi))
    (hlo : plo.1 * u < r * plo.2) (hhi : r * phi.2 < phi.1 * u) :
    ¬ InIntervals Kprev ((tagMult tag * r) % u) u := by
  have hden := validK_denoms hK
  have hle1 := validK_head_last_le_one hK
  have hgval : ∀ g ∈ gapsOf Kprev, 0 < g.1.2 ∧ 0 < g.2.2 ∧ g.1.1 ≤ g.1.2 ∧ g.2.1 ≤ g.2.2 :=
    gapsOfAux_bounds_valid (0, 1) Kprev (by omega) (by omega)
      (fun iv hiv => ⟨(hden iv hiv).1, (hden iv hiv).2.1, (hle1 iv hiv).1, (hle1 iv hiv).2⟩)
  cases tag with
  | gap m d gIdx =>
    unfold pieceBounds at hb
    dsimp only at hb
    split at hb
    · contradiction
    · rename_i hm_ok
      have hm_pos : 0 < m := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm_ok; omega
      cases hget : (gapsOf Kprev)[gIdx]? with
      | none => rw [hget] at hb; contradiction
      | some g =>
        rw [hget] at hb
        injection hb with hpair
        injection hpair with hplo hphi
        subst hplo; subst hphi
        dsimp only [scaleShift] at hlo hhi
        have hg_mem : g ∈ gapsOf Kprev := List.mem_of_getElem? hget
        have hgv := hgval g hg_mem
        have hdu_lt : d * u < m * r := by
          have h1 : d * u * g.1.2 < (m * r) * g.1.2 := by
            have e1 : (g.1.1 + d * g.1.2) * u = g.1.1 * u + d * u * g.1.2 := by
              rw [Nat.add_mul]; have : d * g.1.2 * u = d * u * g.1.2 := by ac_rfl
              rw [this]
            have e2 : r * (m * g.1.2) = (m * r) * g.1.2 := by ac_rfl
            omega
          exact Nat.lt_of_mul_lt_mul_right h1
        have hmr_lt : m * r < (d + 1) * u := by
          have h1 : (m * r) * g.2.2 < (d + 1) * u * g.2.2 := by
            have e1 : (g.2.1 + d * g.2.2) * u = g.2.1 * u + d * u * g.2.2 := by
              rw [Nat.add_mul]; have : d * g.2.2 * u = d * u * g.2.2 := by ac_rfl
              rw [this]
            have e2 : r * (m * g.2.2) = (m * r) * g.2.2 := by ac_rfl
            have e3 : g.2.1 * u ≤ g.2.2 * u := Nat.mul_le_mul_right u hgv.2.2.2
            have e4 : g.2.2 * u + d * u * g.2.2 = (d + 1) * u * g.2.2 := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm u g.2.2]
              omega
            omega
          exact Nat.lt_of_mul_lt_mul_right h1
        have hmod_eq : (m * r) % u = m * r - d * u := by
          have hre : m * r = (m * r - d * u) + d * u := by omega
          have hlt_u : m * r - d * u < u := by
            have : (d + 1) * u = d * u + u := by rw [Nat.add_mul, Nat.one_mul]
            omega
          conv => lhs; rw [hre]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_u]
        dsimp only [tagMult]
        rw [hmod_eq]
        have hlo' : g.1.1 * u < (m * r - d * u) * g.1.2 := by
          rw [Nat.sub_mul]
          have e1 : (g.1.1 + d * g.1.2) * u = g.1.1 * u + d * u * g.1.2 := by
            rw [Nat.add_mul]; have : d * g.1.2 * u = d * u * g.1.2 := by ac_rfl
            rw [this]
          have e2 : r * (m * g.1.2) = (m * r) * g.1.2 := by ac_rfl
          omega
        have hhi' : (m * r - d * u) * g.2.2 < g.2.1 * u := by
          rw [Nat.sub_mul]
          have e1 : (g.2.1 + d * g.2.2) * u = g.2.1 * u + d * u * g.2.2 := by
            rw [Nat.add_mul]; have : d * g.2.2 * u = d * u * g.2.2 := by ac_rfl
            rw [this]
          have e2 : r * (m * g.2.2) = (m * r) * g.2.2 := by ac_rfl
          have hle_sub : d * u * g.2.2 ≤ (m * r) * g.2.2 := Nat.mul_le_mul_right g.2.2 (Nat.le_of_lt hdu_lt)
          omega
        exact not_in_intervals_of_in_gap hK hu hg_mem hlo' hhi'
  | wrap m d =>
    unfold pieceBounds at hb
    dsimp only at hb
    split at hb
    · contradiction
    · rename_i hm_ok
      have hd_pos : 1 ≤ d := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm_ok; omega
      cases hhead : Kprev.head? with
      | none => rw [hhead] at hb; contradiction
      | some first =>
        cases hlast : Kprev.getLast? with
        | none => rw [hhead, hlast] at hb; contradiction
        | some last =>
          rw [hhead, hlast] at hb
          injection hb with hpair
          injection hpair with hplo hphi
          subst hplo; subst hphi
          dsimp only [scaleShift] at hlo hhi
          have hfirst_mem : first ∈ Kprev := List.mem_of_head? hhead
          have hlast_mem : last ∈ Kprev := List.mem_of_getLast? hlast
          have hf_den := (hden first hfirst_mem).1
          have hl_den := (hden last hlast_mem).2.1
          have hf_le1 := (hle1 first hfirst_mem).1
          have hdm1_lt : (d - 1) * u < m * r := by
            have h1 : (d - 1) * u * last.2.2 < (m * r) * last.2.2 := by
              have e1 : (last.2.1 + (d - 1) * last.2.2) * u = last.2.1 * u + (d - 1) * u * last.2.2 := by
                rw [Nat.add_mul]; have : (d - 1) * last.2.2 * u = (d - 1) * u * last.2.2 := by ac_rfl
                rw [this]
              have e2 : r * (m * last.2.2) = (m * r) * last.2.2 := by ac_rfl
              omega
            exact Nat.lt_of_mul_lt_mul_right h1
          have hmr_lt : m * r < (d + 1) * u := by
            have h1 : (m * r) * first.1.2 < (d + 1) * u * first.1.2 := by
              have e1 : (first.1.1 + d * first.1.2) * u = first.1.1 * u + d * u * first.1.2 := by
                rw [Nat.add_mul]; have : d * first.1.2 * u = d * u * first.1.2 := by ac_rfl
                rw [this]
              have e2 : r * (m * first.1.2) = (m * r) * first.1.2 := by ac_rfl
              have e3 : first.1.1 * u ≤ first.1.2 * u := Nat.mul_le_mul_right u hf_le1
              have e4 : first.1.2 * u + d * u * first.1.2 = (d + 1) * u * first.1.2 := by
                rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm u first.1.2]
                omega
              omega
            exact Nat.lt_of_mul_lt_mul_right h1
          dsimp only [tagMult]
          by_cases hcmp : m * r < d * u
          · have hmod_eq : (m * r) % u = m * r - (d - 1) * u := by
              have hre : m * r = (m * r - (d - 1) * u) + (d - 1) * u := by omega
              have hdu_step : (d - 1) * u + u = d * u := by
                rw [Nat.sub_mul, Nat.one_mul]
                have : u ≤ d * u := Nat.le_mul_of_pos_left u hd_pos
                omega
              conv => lhs; rw [hre]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod_eq]
            have hlast_gap : (last.2, (1, 1)) ∈ gapsOf Kprev := by
              have haux_last : ∀ (p : Rat01) (L : List Interval) (x : Interval),
                  L.getLast? = some x → (x.2, (1, 1)) ∈ gapsOfAux p L := by
                intro p L
                induction L generalizing p with
                | nil => intro x hx; simp at hx
                | cons a tl ihL =>
                  intro x hx
                  cases tl with
                  | nil =>
                    simp only [List.getLast?_singleton, Option.some.injEq] at hx
                    subst hx; simp [gapsOfAux]
                  | cons b tl2 =>
                    have hrec := ihL a.2 x (by simpa using hx)
                    simp only [gapsOfAux, List.mem_cons] at hrec ⊢
                    exact Or.inr hrec
              exact haux_last (0, 1) Kprev last hlast
            have hlo' : last.2.1 * u < (m * r - (d - 1) * u) * last.2.2 := by
              rw [Nat.sub_mul]
              have e1 : (last.2.1 + (d - 1) * last.2.2) * u = last.2.1 * u + (d - 1) * u * last.2.2 := by
                rw [Nat.add_mul]; have : (d - 1) * last.2.2 * u = (d - 1) * u * last.2.2 := by ac_rfl
                rw [this]
              have e2 : r * (m * last.2.2) = (m * r) * last.2.2 := by ac_rfl
              omega
            have hhi' : (m * r - (d - 1) * u) * 1 < 1 * u := by
              have : (d - 1) * u + u = d * u := by
                rw [Nat.sub_mul, Nat.one_mul]
                have : u ≤ d * u := Nat.le_mul_of_pos_left u hd_pos
                omega
              omega
            exact not_in_intervals_of_in_gap hK hu hlast_gap hlo' hhi'
          · have hge : d * u ≤ m * r := by omega
            have hmod_eq : (m * r) % u = m * r - d * u := by
              have hre : m * r = (m * r - d * u) + d * u := by omega
              have hdu_step : (d + 1) * u = d * u + u := by rw [Nat.add_mul, Nat.one_mul]
              conv => lhs; rw [hre]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod_eq]
            by_cases heq0 : m * r - d * u = 0
            · rw [heq0]
              intro ⟨iv, hiv, hinv⟩
              cases Kprev with
              | nil => simp at hhead
              | cons a tl =>
                simp only [List.head?_cons, Option.some.injEq] at hhead
                subst hhead
                unfold validK at hK
                simp only [Bool.and_eq_true] at hK
                have ha_gt0 := hK.1.2
                unfold ratLt at ha_gt0; simp only [decide_eq_true_eq, Nat.zero_mul, Nat.mul_one] at ha_gt0
                have hiv_pos : 0 < iv.1.1 := by
                  have hlt0_all : ∀ (L : List Interval),
                      (∀ x ∈ L, 0 < x.1.2 ∧ 0 < x.2.2 ∧ ratLe x.1 x.2 = true) →
                      sortedIntervalsAux L = true →
                      (match L with | [] => True | x :: _ => 0 < x.1.1) →
                      ∀ x ∈ L, 0 < x.1.1 := by
                    intro L
                    induction L with
                    | nil => intro _ _ _ _ hx; simp at hx
                    | cons x tl ihL =>
                      intro h1 h2 hx0 y hy
                      simp only [List.mem_cons] at hy
                      rcases hy with rfl | hytl
                      · exact hx0
                      · cases tl with
                        | nil => simp at hytl
                        | cons z tl2 =>
                          simp only [sortedIntervalsAux, Bool.and_eq_true] at h2
                          have hx_v := h1 x (by simp)
                          unfold ratLe at hx_v; unfold ratLt at h2
                          simp only [decide_eq_true_eq] at hx_v h2
                          have hx2_pos : 0 < x.2.1 := by
                            have : 0 < x.1.1 * x.2.2 := Nat.mul_pos hx0 hx_v.2.1
                            have : 0 < x.2.1 * x.1.2 := by omega
                            by_cases h0 : x.2.1 = 0
                            · rw [h0, Nat.zero_mul] at this; omega
                            · omega
                          have hz1_pos : 0 < z.1.1 := by
                            have : 0 < x.2.1 * z.1.2 := Nat.mul_pos hx2_pos (h1 z (by simp)).1
                            have : 0 < z.1.1 * x.2.2 := by omega
                            by_cases h0 : z.1.1 = 0
                            · rw [h0, Nat.zero_mul] at this; omega
                            · omega
                          exact ihL (fun w hw => h1 w (by simp [hw])) h2.2 hz1_pos y hytl
                  exact hlt0_all (a :: tl) hden hK.1.1.2 ha_gt0 iv hiv
                have := hinv.1
                have : 0 < iv.1.1 * u := Nat.mul_pos hiv_pos hu
                omega
            · have hfirst_gap : ((0, 1), first.1) ∈ gapsOf Kprev := by
                cases Kprev with
                | nil => simp at hhead
                | cons a tl =>
                  simp only [List.head?_cons, Option.some.injEq] at hhead
                  subst hhead; simp [gapsOf, gapsOfAux]
              have hlo' : 0 * u < (m * r - d * u) * 1 := by omega
              have hhi' : (m * r - d * u) * first.1.2 < first.1.1 * u := by
                rw [Nat.sub_mul]
                have e1 : (first.1.1 + d * first.1.2) * u = first.1.1 * u + d * u * first.1.2 := by
                  rw [Nat.add_mul]; have : d * first.1.2 * u = d * u * first.1.2 := by ac_rfl
                  rw [this]
                have e2 : r * (m * first.1.2) = (m * r) * first.1.2 := by ac_rfl
                have hle_sub : d * u * first.1.2 ≤ (m * r) * first.1.2 := Nat.mul_le_mul_right first.1.2 hge
                omega
              exact not_in_intervals_of_in_gap hK hu hfirst_gap hlo' hhi'

private theorem pieceBounds_denoms {Kprev : List Interval} {tag : GapTag} {plo phi : Rat01}
    (hK : validK Kprev = true) (hb : pieceBounds Kprev tag = some (plo, phi)) :
    0 < plo.2 ∧ 0 < phi.2 := by
  have hden := validK_denoms hK
  have hle1 := validK_head_last_le_one hK
  have hgval := gapsOfAux_bounds_valid (0, 1) Kprev (by omega) (by omega)
    (fun iv hiv => ⟨(hden iv hiv).1, (hden iv hiv).2.1, (hle1 iv hiv).1, (hle1 iv hiv).2⟩)
  cases tag with
  | gap m d gIdx =>
    unfold pieceBounds at hb; dsimp only at hb
    split at hb
    · contradiction
    · rename_i hm
      have hm_pos : 0 < m := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm; omega
      cases hget : (gapsOf Kprev)[gIdx]? with
      | none => rw [hget] at hb; contradiction
      | some g =>
        rw [hget] at hb; injection hb with hpair; injection hpair with h1 h2
        subst h1; subst h2
        have hgv := hgval g (List.mem_of_getElem? hget)
        dsimp only [scaleShift]
        exact ⟨Nat.mul_pos hm_pos hgv.1, Nat.mul_pos hm_pos hgv.2.1⟩
  | wrap m d =>
    unfold pieceBounds at hb; dsimp only at hb
    split at hb
    · contradiction
    · rename_i hm
      have hm_pos : 0 < m := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm; omega
      cases hh : Kprev.head? with
      | none => rw [hh] at hb; contradiction
      | some first =>
        cases hl : Kprev.getLast? with
        | none => rw [hh, hl] at hb; contradiction
        | some last =>
          rw [hh, hl] at hb; injection hb with hpair; injection hpair with h1 h2
          subst h1; subst h2
          dsimp only [scaleShift]
          exact ⟨Nat.mul_pos hm_pos (hden last (List.mem_of_getLast? hl)).2.1,
                 Nat.mul_pos hm_pos (hden first (List.mem_of_head? hh)).1⟩

private theorem mem_of_not_not_contains {l : List Nat} {x : Nat}
    (h : ¬ (!l.contains x) = true) : x ∈ l := by
  have h1 : l.contains x = true := by
    cases hc : l.contains x
    · rw [hc] at h; simp at h
    · rfl
  exact List.contains_iff_mem.mp h1

private theorem checkCoverAux_sound {mults : List Nat} {Kprev : List Interval}
    {curHi hi : Rat01} {ts : List GapTag} {r u : Nat}
    (hK : validK Kprev = true) (hu : 0 < u)
    (hcur_pos : 0 < curHi.2)
    (hchk : checkCoverAux mults Kprev curHi hi ts = true)
    (hinv : ∀ m ∈ mults, InIntervals Kprev ((m * r) % u) u)
    (hhi : r * hi.2 < hi.1 * u) :
    r * curHi.2 < curHi.1 * u := by
  induction ts generalizing curHi with
  | nil =>
    unfold checkCoverAux at hchk
    exact ratLe_trans_point_hi hcur_pos hchk hhi
  | cons t rest ih =>
    unfold checkCoverAux at hchk
    split at hchk
    · contradiction
    · rename_i hmem_m
      have hm : tagMult t ∈ mults := mem_of_not_not_contains hmem_m
      cases hb : pieceBounds Kprev t with
      | none => rw [hb] at hchk; simp at hchk
      | some p =>
        rcases p with ⟨plo, phi⟩
        rw [hb] at hchk
        dsimp only at hchk
        split at hchk
        · rename_i hlt_ov
          have hp_den := pieceBounds_denoms hK hb
          have hnew_pos : 0 < (if ratLt curHi phi = true then phi else curHi).2 := by
            split
            · exact hp_den.2
            · exact hcur_pos
          have hrec := ih hnew_pos hchk
          by_cases hlt_cur : r * curHi.2 < curHi.1 * u
          · exact hlt_cur
          · exfalso
            have hp1_lt : plo.1 * u < r * plo.2 := by
              rcases ratLt_dichotomy hu hlt_ov with h | h
              · exact h
              · exact absurd h hlt_cur
            have hp2_gt : r * phi.2 < phi.1 * u := by
              by_cases hcmp : ratLt curHi phi = true
              · simp [hcmp] at hrec; exact hrec
              · simp [hcmp] at hrec; exact absurd hrec hlt_cur
            exact piece_sound hK hu hb hp1_lt hp2_gt (hinv (tagMult t) hm)
        · contradiction

private theorem checkCover_sound {mults : List Nat} {Kprev : List Interval}
    {lo hi : Rat01} {ts : List GapTag} {r u : Nat}
    (hK : validK Kprev = true) (hu : 0 < u)
    (hchk : checkCover mults Kprev lo hi ts = true)
    (hinv : ∀ m ∈ mults, InIntervals Kprev ((m * r) % u) u)
    (hlo : lo.1 * u < r * lo.2) (hhi : r * hi.2 < hi.1 * u) :
    False := by
  cases ts with
  | nil => simp [checkCover] at hchk
  | cons t rest =>
    simp only [checkCover] at hchk
    split at hchk
    · contradiction
    · rename_i hmem_m
      have hm : tagMult t ∈ mults := mem_of_not_not_contains hmem_m
      cases hb : pieceBounds Kprev t with
      | none => rw [hb] at hchk; simp at hchk
      | some p =>
        rcases p with ⟨plo, phi⟩
        rw [hb] at hchk
        dsimp only at hchk
        split at hchk
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          have hp_den := pieceBounds_denoms hK hb
          have hp2_gt := checkCoverAux_sound hK hu hp_den.2 hchk hinv hhi
          have hp1_lt := ratLe_trans_point hp_den.1 hcond.1 hlo
          exact piece_sound hK hu hb hp1_lt hp2_gt (hinv (tagMult t) hm)
        · contradiction

private theorem step_cert_sound {mults : List Nat} {Kprev Knext : List Interval}
    {cert : List (List GapTag)} {r u : Nat}
    (hchk : checkStep mults Kprev Knext cert = true)
    (hr0 : 0 < r) (hru : r < u)
    (hinv : ∀ m ∈ mults, InIntervals Kprev ((m * r) % u) u) :
    InIntervals Knext r u := by
  unfold checkStep at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hKprev, _⟩, hgl⟩
  refine Classical.byContradiction fun hnot => ?_
  rcases exists_gap_of_not_inIntervals hr0 hru hnot with ⟨g, hg_mem, hlo, hhi⟩
  have haux : ∀ (gs : List Interval) (cs : List (List GapTag)),
      checkGapList mults Kprev gs cs = true →
      g ∈ gs →
      False := by
    intro gs
    induction gs with
    | nil => intro _ _ hmem; simp at hmem
    | cons g0 gtl ih =>
      intro cs hc hmem
      cases cs with
      | nil => simp [checkGapList] at hc
      | cons t0 ctl =>
        simp only [checkGapList, Bool.and_eq_true] at hc
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem_tl
        · exact checkCover_sound hKprev (by omega) hc.1 hinv hlo hhi
        · exact ih ctl hc.2 hmem_tl
  exact haux (gapsOf Knext) cert hgl hg_mem

private def ratAbsDiff (r u : Nat) (f : Rat01) : Nat :=
  if r * f.2 ≥ f.1 * u then r * f.2 - f.1 * u else f.1 * u - r * f.2

private theorem inBall_sound {K : List Interval} {F : List Rat01} {D r u : Nat}
    (hK : validK K = true) (hchk : checkInBall K F D = true)
    (hu : 0 < u) (hin : InIntervals K r u) :
    ∃ f ∈ F, D * ratAbsDiff r u f < u * f.2 := by
  rcases hin with ⟨iv, hiv, hlo, hhi⟩
  have hiv_den := validK_denoms hK iv hiv
  unfold checkInBall at hchk
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at hchk
  rcases hchk iv hiv with ⟨f, hf_mem, h1, h2⟩
  refine ⟨f, hf_mem, ?_⟩
  unfold distLt at h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  unfold ratAbsDiff
  by_cases hcmp : r * f.2 ≥ f.1 * u
  · simp only [hcmp, ↓reduceIte]
    have hle_iv2 : (r * f.2 - f.1 * u) * iv.2.2 ≤ (iv.2.1 * f.2 - f.1 * iv.2.2) * u := by
      have h1' : r * iv.2.2 * f.2 ≤ iv.2.1 * u * f.2 := Nat.mul_le_mul_right f.2 hhi
      have h2' : f.1 * u * iv.2.2 ≤ r * f.2 * iv.2.2 := Nat.mul_le_mul_right iv.2.2 hcmp
      have e1 : r * iv.2.2 * f.2 = r * f.2 * iv.2.2 := by ac_rfl
      have e2 : iv.2.1 * u * f.2 = iv.2.1 * f.2 * u := by ac_rfl
      have e3 : f.1 * u * iv.2.2 = f.1 * iv.2.2 * u := by ac_rfl
      rw [Nat.sub_mul, Nat.sub_mul]
      omega
    have hiv2_ge : iv.2.1 * f.2 ≥ f.1 * iv.2.2 := by
      have h1' : r * iv.2.2 * f.2 ≤ iv.2.1 * u * f.2 := Nat.mul_le_mul_right f.2 hhi
      have h2' : f.1 * u * iv.2.2 ≤ r * f.2 * iv.2.2 := Nat.mul_le_mul_right iv.2.2 hcmp
      have e1 : r * iv.2.2 * f.2 = r * f.2 * iv.2.2 := by ac_rfl
      have e2 : iv.2.1 * u * f.2 = iv.2.1 * f.2 * u := by ac_rfl
      have e3 : f.1 * u * iv.2.2 = f.1 * iv.2.2 * u := by ac_rfl
      exact Nat.le_of_mul_le_mul_right (by omega : f.1 * iv.2.2 * u ≤ iv.2.1 * f.2 * u) hu
    simp only [hiv2_ge, ↓reduceIte] at h2
    have hmul : D * (r * f.2 - f.1 * u) * iv.2.2 < u * f.2 * iv.2.2 := by
      have m1 : D * ((r * f.2 - f.1 * u) * iv.2.2) ≤ D * ((iv.2.1 * f.2 - f.1 * iv.2.2) * u) :=
        Nat.mul_le_mul_left D hle_iv2
      have m2 : D * (iv.2.1 * f.2 - f.1 * iv.2.2) * u < iv.2.2 * f.2 * u :=
        Nat.mul_lt_mul_of_pos_right h2 hu
      have e1 : D * ((r * f.2 - f.1 * u) * iv.2.2) = D * (r * f.2 - f.1 * u) * iv.2.2 := by ac_rfl
      have e2 : D * ((iv.2.1 * f.2 - f.1 * iv.2.2) * u) = D * (iv.2.1 * f.2 - f.1 * iv.2.2) * u := by ac_rfl
      have e3 : iv.2.2 * f.2 * u = u * f.2 * iv.2.2 := by ac_rfl
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  · simp only [hcmp, ↓reduceIte]
    have hlt_r : r * f.2 < f.1 * u := by omega
    have hle_iv1 : (f.1 * u - r * f.2) * iv.1.2 ≤ (f.1 * iv.1.2 - iv.1.1 * f.2) * u := by
      have h1' : iv.1.1 * u * f.2 ≤ r * iv.1.2 * f.2 := Nat.mul_le_mul_right f.2 hlo
      have e1 : r * iv.1.2 * f.2 = r * f.2 * iv.1.2 := by ac_rfl
      have e2 : iv.1.1 * u * f.2 = iv.1.1 * f.2 * u := by ac_rfl
      have e3 : f.1 * u * iv.1.2 = f.1 * iv.1.2 * u := by ac_rfl
      rw [Nat.sub_mul, Nat.sub_mul]
      omega
    have hiv1_lt : ¬ (iv.1.1 * f.2 ≥ f.1 * iv.1.2) := by
      intro hge
      have h1' : iv.1.1 * u * f.2 ≤ r * iv.1.2 * f.2 := Nat.mul_le_mul_right f.2 hlo
      have h2' : f.1 * iv.1.2 * u ≤ iv.1.1 * f.2 * u := Nat.mul_le_mul_right u hge
      have h3' : r * f.2 * iv.1.2 < f.1 * u * iv.1.2 := Nat.mul_lt_mul_of_pos_right hlt_r hiv_den.1
      have e1 : r * iv.1.2 * f.2 = r * f.2 * iv.1.2 := by ac_rfl
      have e2 : iv.1.1 * u * f.2 = iv.1.1 * f.2 * u := by ac_rfl
      have e3 : f.1 * u * iv.1.2 = f.1 * iv.1.2 * u := by ac_rfl
      omega
    simp only [hiv1_lt, ↓reduceIte] at h1
    have hmul : D * (f.1 * u - r * f.2) * iv.1.2 < u * f.2 * iv.1.2 := by
      have m1 : D * ((f.1 * u - r * f.2) * iv.1.2) ≤ D * ((f.1 * iv.1.2 - iv.1.1 * f.2) * u) :=
        Nat.mul_le_mul_left D hle_iv1
      have m2 : D * (f.1 * iv.1.2 - iv.1.1 * f.2) * u < iv.1.2 * f.2 * u :=
        Nat.mul_lt_mul_of_pos_right h1 hu
      have e1 : D * ((f.1 * u - r * f.2) * iv.1.2) = D * (f.1 * u - r * f.2) * iv.1.2 := by ac_rfl
      have e2 : D * ((f.1 * iv.1.2 - iv.1.1 * f.2) * u) = D * (f.1 * iv.1.2 - iv.1.1 * f.2) * u := by ac_rfl
      have e3 : iv.1.2 * f.2 * u = u * f.2 * iv.1.2 := by ac_rfl
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul

/-! ### Reusable Finite-Orbit `T₂`-Doubling Max-Distance Contradiction -/

/-- **Block 3.3 (General Finite-Orbit `T₂`-Doubling Max-Distance Zeroing Theorem)**:
    If a nonempty set `S ⊆ {1, ..., u-1}` is closed under `r ↦ (2 * r) % u` and every `r ∈ S`
    lies within `< 1 / (4 * Dsep)` of a finite `T₂`-invariant rational set `F` with separation
    `≥ 1 / Dsep` staying `≥ 1 / (4 * Dsep)` away from `1/2`, then every `r ∈ S` lies *exactly* in `F`. -/
theorem finite_orbit_max_dist_contradiction {u Dsep : Nat} {F : List Rat01} {S : Nat → Prop}
    (hu : 2 ≤ u) (_hDpos : 0 < Dsep)
    (hF_den : ∀ f ∈ F, 0 < f.2 ∧ 0 < f.1 ∧ f.1 < f.2)
    (hF_T2 : ∀ f ∈ F, ∃ f' ∈ F, ((2 * f.1) % f.2) * f'.2 = f'.1 * f.2)
    (hF_sep : ∀ f1 ∈ F, ∀ f2 ∈ F, f1.1 * f2.2 ≠ f2.1 * f1.2 →
      f1.2 * f2.2 ≤ Dsep * (if f1.1 * f2.2 ≥ f2.1 * f1.2 then f1.1 * f2.2 - f2.1 * f1.2 else f2.1 * f1.2 - f1.1 * f2.2))
    (hF_half : ∀ f ∈ F, f.2 ≤ 2 * Dsep * (if 2 * f.1 ≥ f.2 then 2 * f.1 - f.2 else f.2 - 2 * f.1))
    (hS_bound : ∀ r, S r → 0 < r ∧ r < u)
    (hS_T2 : ∀ r, S r → S ((2 * r) % u))
    (hS_ball : ∀ r, S r → ∃ f ∈ F, (4 * Dsep) * ratAbsDiff r u f < u * f.2) :
    ∀ r, S r → ∃ f ∈ F, r * f.2 = f.1 * u := by
  let Q := F.foldl (fun acc f => acc * f.2) 1
  have hQ_pos : 0 < Q := by
    have haux : ∀ (L : List Rat01) (a : Nat), 0 < a → (∀ f ∈ L, 0 < f.2) →
        0 < L.foldl (fun acc f => acc * f.2) a := by
      intro L
      induction L with
      | nil => intro a ha _; exact ha
      | cons f tl ih =>
        intro a ha hden
        exact ih (a * f.2) (Nat.mul_pos ha (hden f (by simp))) (fun x hx => hden x (by simp [hx]))
    exact haux F 1 (by omega) (fun f hf => (hF_den f hf).1)
  have hQ_dvd : ∀ f ∈ F, f.2 ∣ Q := by
    have haux : ∀ (L : List Rat01) (a : Nat),
        (∀ d, d ∣ a → d ∣ L.foldl (fun acc f => acc * f.2) a) ∧
        (∀ f ∈ L, f.2 ∣ L.foldl (fun acc f => acc * f.2) a) := by
      intro L
      induction L with
      | nil => intro a; exact ⟨fun _ h => h, fun _ h => by simp at h⟩
      | cons x tl ih =>
        intro a
        have hrec := ih (a * x.2)
        refine ⟨fun d hd => hrec.1 d (Nat.dvd_trans hd (Nat.dvd_mul_right a x.2)), fun f hf => ?_⟩
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hftl
        · exact hrec.1 f.2 (Nat.dvd_mul_left f.2 a)
        · exact hrec.2 f hftl
    exact (haux F 1).2
  intro r0 hr0
  refine Classical.byContradiction fun hne0 => ?_
  have hex_max : ∃ rM, S rM ∧ ∃ fM ∈ F,
      (4 * Dsep) * ratAbsDiff rM u fM < u * fM.2 ∧
      0 < ratAbsDiff rM u fM ∧
      ∀ r, S r → ∃ f ∈ F, (4 * Dsep) * ratAbsDiff r u f < u * f.2 ∧
        ratAbsDiff r u f * (Q / f.2) ≤ ratAbsDiff rM u fM * (Q / fM.2) := by
    have hfin : ∀ N : Nat, (∃ r < N, S r) →
        ∃ rM < N, S rM ∧ ∃ fM ∈ F,
          (4 * Dsep) * ratAbsDiff rM u fM < u * fM.2 ∧
          ∀ r < N, S r → ∃ f ∈ F, (4 * Dsep) * ratAbsDiff r u f < u * f.2 ∧
            ratAbsDiff r u f * (Q / f.2) ≤ ratAbsDiff rM u fM * (Q / fM.2) := by
      intro N
      induction N with
      | zero => intro ⟨r, hr, _⟩; omega
      | succ k ih =>
        intro ⟨r1, hr1, hSr1⟩
        by_cases hex_k : ∃ r < k, S r
        · rcases ih hex_k with ⟨rM, hrM_lt, hSrM, fM, hfM_mem, hfM_ball, hmax⟩
          by_cases hSk : S k
          · rcases hS_ball k hSk with ⟨fk, hfk_mem, hfk_ball⟩
            by_cases hcmp : ratAbsDiff rM u fM * (Q / fM.2) ≤ ratAbsDiff k u fk * (Q / fk.2)
            · refine ⟨k, by omega, hSk, fk, hfk_mem, hfk_ball, fun r hr hSr => ?_⟩
              by_cases hrk : r = k
              · subst hrk; exact ⟨fk, hfk_mem, hfk_ball, Nat.le_refl _⟩
              · rcases hmax r (by omega) hSr with ⟨f, hf_mem, hf_ball, hle⟩
                exact ⟨f, hf_mem, hf_ball, Nat.le_trans hle hcmp⟩
            · refine ⟨rM, by omega, hSrM, fM, hfM_mem, hfM_ball, fun r hr hSr => ?_⟩
              by_cases hrk : r = k
              · subst hrk; exact ⟨fk, hfk_mem, hfk_ball, by omega⟩
              · exact hmax r (by omega) hSr
          · refine ⟨rM, by omega, hSrM, fM, hfM_mem, hfM_ball, fun r hr hSr => ?_⟩
            by_cases hrk : r = k
            · subst hrk; exact absurd hSr hSk
            · exact hmax r (by omega) hSr
        · have hr1_eq : r1 = k := by
            by_cases hlt : r1 < k
            · exact absurd ⟨r1, hlt, hSr1⟩ hex_k
            · omega
          subst hr1_eq
          rcases hS_ball r1 hSr1 with ⟨fk, hfk_mem, hfk_ball⟩
          refine ⟨r1, by omega, hSr1, fk, hfk_mem, hfk_ball, fun r hr hSr => ?_⟩
          have heq : r = r1 := by
            by_cases hlt : r < r1
            · exact absurd ⟨r, hlt, hSr⟩ hex_k
            · omega
          subst heq
          exact ⟨fk, hfk_mem, hfk_ball, Nat.le_refl _⟩
    have hr0_lt := (hS_bound r0 hr0).2
    rcases hfin u ⟨r0, hr0_lt, hr0⟩ with ⟨rM, _, hSrM, fM, hfM_mem, hfM_ball, hmax⟩
    have hpos_M : 0 < ratAbsDiff rM u fM := by
      rcases hmax r0 hr0_lt hr0 with ⟨f0, hf0_mem, _, hle0⟩
      have hpos0 : 0 < ratAbsDiff r0 u f0 := by
        unfold ratAbsDiff
        have hne : r0 * f0.2 ≠ f0.1 * u := fun heq => hne0 ⟨f0, hf0_mem, heq⟩
        split <;> omega
      have hq0_pos : 0 < Q / f0.2 := by
        rcases hQ_dvd f0 hf0_mem with ⟨c, hc⟩
        have hc_pos : 0 < c := by
          by_cases h0 : c = 0
          · rw [h0, Nat.mul_zero] at hc; omega
          · omega
        rw [hc, Nat.mul_div_cancel_left c (hF_den f0 hf0_mem).1]
        exact hc_pos
      have hprod_pos : 0 < ratAbsDiff r0 u f0 * (Q / f0.2) := Nat.mul_pos hpos0 hq0_pos
      by_cases h0 : ratAbsDiff rM u fM = 0
      · rw [h0, Nat.zero_mul] at hle0; omega
      · omega
    exact ⟨rM, hSrM, fM, hfM_mem, hfM_ball, hpos_M, fun r hSr => hmax r (hS_bound r hSr).2 hSr⟩
  rcases hex_max with ⟨rM, hSrM, fM, hfM_mem, hfM_ball, hposM, hmax⟩
  have hfM_v := hF_den fM hfM_mem
  have hrM_b := hS_bound rM hSrM
  have hhalf_M := hF_half fM hfM_mem
  let r2 := (2 * rM) % u
  have hSr2 : S r2 := hS_T2 rM hSrM
  rcases hF_T2 fM hfM_mem with ⟨f2, hf2_mem, hf2_eq⟩
  have hf2_v := hF_den f2 hf2_mem
  have hdouble : ratAbsDiff r2 u f2 * fM.2 = 2 * ratAbsDiff rM u fM * f2.2 := by
    by_cases hside : 2 * fM.1 ≥ fM.2
    · simp only [hside, ↓reduceIte] at hhalf_M
      have hrM_gt_half : u < 2 * rM := by
        by_cases hle : 2 * rM ≤ u
        · exfalso
          have h2f_gt : 0 < 2 * fM.1 - fM.2 := by
            by_cases h0 : 2 * fM.1 - fM.2 = 0
            · rw [h0, Nat.mul_zero] at hhalf_M; omega
            · omega
          have hgt : fM.1 * u > rM * fM.2 := by
            have h1 : 2 * (rM * fM.2) ≤ u * fM.2 := by
              have : 2 * rM * fM.2 ≤ u * fM.2 := Nat.mul_le_mul_right fM.2 hle
              rw [Nat.mul_assoc] at this; exact this
            have h2 : u * fM.2 < 2 * (fM.1 * u) := by
              have : fM.2 * u < (2 * fM.1) * u := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              rw [Nat.mul_comm fM.2 u, Nat.mul_assoc] at this; exact this
            omega
          have hdiff_ge : (2 * fM.1 - fM.2) * u ≤ 2 * ratAbsDiff rM u fM := by
            unfold ratAbsDiff
            have hcmp : ¬ (rM * fM.2 ≥ fM.1 * u) := by omega
            simp only [hcmp, ↓reduceIte]
            rw [Nat.sub_mul, Nat.mul_sub_left_distrib]
            have h1 : 2 * (rM * fM.2) ≤ fM.2 * u := by
              have : 2 * rM * fM.2 ≤ u * fM.2 := Nat.mul_le_mul_right fM.2 hle
              rw [Nat.mul_comm u fM.2, Nat.mul_assoc] at this; exact this
            have e2 : 2 * (fM.1 * u) = 2 * fM.1 * u := by ac_rfl
            omega
          have hmul1 : fM.2 * u ≤ (2 * Dsep) * ((2 * fM.1 - fM.2) * u) := by
            have := Nat.mul_le_mul_right u hhalf_M
            rw [Nat.mul_assoc] at this; exact this
          have hmul2 : (2 * Dsep) * ((2 * fM.1 - fM.2) * u) ≤ (2 * Dsep) * (2 * ratAbsDiff rM u fM) :=
            Nat.mul_le_mul_left _ hdiff_ge
          have e3 : (2 * Dsep) * (2 * ratAbsDiff rM u fM) = (4 * Dsep) * ratAbsDiff rM u fM := by
            have : (2 * Dsep) * (2 * ratAbsDiff rM u fM) = ((2 * 2) * Dsep) * ratAbsDiff rM u fM := by ac_rfl
            simpa using this
          rw [Nat.mul_comm fM.2 u] at hmul1
          omega
        · omega
      have hr2_eq : r2 = 2 * rM - u := by
        dsimp only [r2]
        have hre : 2 * rM = (2 * rM - u) + 1 * u := by omega
        conv => lhs; rw [hre]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hf2_mod : (2 * fM.1) % fM.2 = 2 * fM.1 - fM.2 := by
        have hre : 2 * fM.1 = (2 * fM.1 - fM.2) + 1 * fM.2 := by omega
        conv => lhs; rw [hre]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hf2_mod] at hf2_eq
      have hterm1 : r2 * f2.2 * fM.2 = (2 * rM - u) * fM.2 * f2.2 := by rw [hr2_eq]; ac_rfl
      have hterm2 : f2.1 * u * fM.2 = (2 * fM.1 - fM.2) * u * f2.2 := by
        have e1 : f2.1 * u * fM.2 = (f2.1 * fM.2) * u := by ac_rfl
        rw [e1, ← hf2_eq]; ac_rfl
      have hident_pos : (2 * rM - u) * fM.2 + 2 * (fM.1 * u) = (2 * fM.1 - fM.2) * u + 2 * (rM * fM.2) := by
        rw [Nat.sub_mul, Nat.sub_mul]
        have h1 : u * fM.2 ≤ 2 * rM * fM.2 := Nat.mul_le_mul_right fM.2 (Nat.le_of_lt hrM_gt_half)
        have h2 : fM.2 * u ≤ 2 * fM.1 * u := Nat.mul_le_mul_right u hside
        have e1 : 2 * rM * fM.2 = 2 * (rM * fM.2) := by ac_rfl
        have e2 : 2 * fM.1 * u = 2 * (fM.1 * u) := by ac_rfl
        have e3 : u * fM.2 = fM.2 * u := by ac_rfl
        omega
      unfold ratAbsDiff
      by_cases hcmp : rM * fM.2 ≥ fM.1 * u
      · have hcmp2 : r2 * f2.2 ≥ f2.1 * u := by
          have : f2.1 * u * fM.2 ≤ r2 * f2.2 * fM.2 := by
            rw [hterm1, hterm2]
            exact Nat.mul_le_mul_right f2.2 (by omega)
          exact Nat.le_of_mul_le_mul_right this hfM_v.1
        simp only [hcmp, hcmp2, ↓reduceIte]
        rw [Nat.sub_mul, hterm1, hterm2, ← Nat.sub_mul]
        have : (2 * rM - u) * fM.2 - (2 * fM.1 - fM.2) * u = 2 * (rM * fM.2 - fM.1 * u) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [this]
      · have hcmp2 : ¬ (r2 * f2.2 ≥ f2.1 * u) := by
          intro hge
          have : f2.1 * u * fM.2 ≤ r2 * f2.2 * fM.2 := Nat.mul_le_mul_right fM.2 hge
          rw [hterm1, hterm2] at this
          have := Nat.le_of_mul_le_mul_right this hf2_v.1
          omega
        simp only [hcmp, hcmp2, ↓reduceIte]
        rw [Nat.sub_mul, hterm1, hterm2, ← Nat.sub_mul]
        have : (2 * fM.1 - fM.2) * u - (2 * rM - u) * fM.2 = 2 * (fM.1 * u - rM * fM.2) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [this]
    · simp only [hside, ↓reduceIte] at hhalf_M
      have hrM_lt_half : 2 * rM < u := by
        by_cases hge : u ≤ 2 * rM
        · exfalso
          have hdiff_ge : (fM.2 - 2 * fM.1) * u ≤ 2 * ratAbsDiff rM u fM := by
            unfold ratAbsDiff
            have hcmp : rM * fM.2 ≥ fM.1 * u := by
              have h1 : u * fM.2 ≤ 2 * (rM * fM.2) := by
                have : u * fM.2 ≤ 2 * rM * fM.2 := Nat.mul_le_mul_right fM.2 hge
                rw [Nat.mul_assoc] at this; exact this
              have h2 : 2 * (fM.1 * u) < u * fM.2 := by
                have : (2 * fM.1) * u < fM.2 * u := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
                rw [Nat.mul_comm fM.2 u, Nat.mul_assoc] at this; exact this
              omega
            simp only [hcmp, ↓reduceIte]
            rw [Nat.sub_mul, Nat.mul_sub_left_distrib]
            have h1 : fM.2 * u ≤ 2 * (rM * fM.2) := by
              have : u * fM.2 ≤ 2 * rM * fM.2 := Nat.mul_le_mul_right fM.2 hge
              rw [Nat.mul_comm u fM.2, Nat.mul_assoc] at this; exact this
            have e2 : 2 * (fM.1 * u) = 2 * fM.1 * u := by ac_rfl
            omega
          have hmul1 : fM.2 * u ≤ (2 * Dsep) * ((fM.2 - 2 * fM.1) * u) := by
            have := Nat.mul_le_mul_right u hhalf_M
            rw [Nat.mul_assoc] at this; exact this
          have hmul2 : (2 * Dsep) * ((fM.2 - 2 * fM.1) * u) ≤ (2 * Dsep) * (2 * ratAbsDiff rM u fM) :=
            Nat.mul_le_mul_left _ hdiff_ge
          have e3 : (2 * Dsep) * (2 * ratAbsDiff rM u fM) = (4 * Dsep) * ratAbsDiff rM u fM := by
            have : (2 * Dsep) * (2 * ratAbsDiff rM u fM) = ((2 * 2) * Dsep) * ratAbsDiff rM u fM := by ac_rfl
            simpa using this
          rw [Nat.mul_comm fM.2 u] at hmul1
          omega
        · omega
      have hr2_eq : r2 = 2 * rM := Nat.mod_eq_of_lt hrM_lt_half
      have hf2_mod : (2 * fM.1) % fM.2 = 2 * fM.1 := Nat.mod_eq_of_lt (by omega)
      rw [hf2_mod] at hf2_eq
      have hterm1 : r2 * f2.2 * fM.2 = (2 * (rM * fM.2)) * f2.2 := by rw [hr2_eq]; ac_rfl
      have hterm2 : f2.1 * u * fM.2 = (2 * (fM.1 * u)) * f2.2 := by
        have e1 : f2.1 * u * fM.2 = (f2.1 * fM.2) * u := by ac_rfl
        rw [e1, ← hf2_eq]; ac_rfl
      unfold ratAbsDiff
      by_cases hcmp : rM * fM.2 ≥ fM.1 * u
      · have hcmp2 : r2 * f2.2 ≥ f2.1 * u := by
          have : f2.1 * u * fM.2 ≤ r2 * f2.2 * fM.2 := by
            rw [hterm1, hterm2]
            exact Nat.mul_le_mul_right f2.2 (by omega)
          exact Nat.le_of_mul_le_mul_right this hfM_v.1
        simp only [hcmp, hcmp2, ↓reduceIte]
        rw [Nat.sub_mul, hterm1, hterm2, ← Nat.sub_mul, ← Nat.mul_sub_left_distrib]
      · have hcmp2 : ¬ (r2 * f2.2 ≥ f2.1 * u) := by
          intro hge
          have : f2.1 * u * fM.2 ≤ r2 * f2.2 * fM.2 := Nat.mul_le_mul_right fM.2 hge
          rw [hterm1, hterm2] at this
          have := Nat.le_of_mul_le_mul_right this hf2_v.1
          omega
        simp only [hcmp, hcmp2, ↓reduceIte]
        rw [Nat.sub_mul, hterm1, hterm2, ← Nat.sub_mul, ← Nat.mul_sub_left_distrib]
  rcases hmax r2 hSr2 with ⟨f', hf'_mem, hf'_ball, hle_max⟩
  have hf'_v := hF_den f' hf'_mem
  by_cases hsame : f'.1 * f2.2 = f2.1 * f'.2
  · have hdiff_eq : ratAbsDiff r2 u f' * f2.2 = ratAbsDiff r2 u f2 * f'.2 := by
      unfold ratAbsDiff
      have e1 : r2 * f'.2 * f2.2 = r2 * f2.2 * f'.2 := by ac_rfl
      have e2 : f'.1 * u * f2.2 = f2.1 * u * f'.2 := by
        have a1 : f'.1 * u * f2.2 = (f'.1 * f2.2) * u := by ac_rfl
        have a2 : f2.1 * u * f'.2 = (f2.1 * f'.2) * u := by ac_rfl
        rw [a1, a2, hsame]
      by_cases c1 : r2 * f'.2 ≥ f'.1 * u
      · have c2 : r2 * f2.2 ≥ f2.1 * u :=
          Nat.le_of_mul_le_mul_right (by rw [← e1, ← e2]; exact Nat.mul_le_mul_right f2.2 c1) hf'_v.1
        simp only [c1, c2, ↓reduceIte]; rw [Nat.sub_mul, Nat.sub_mul, e1, e2]
      · have c2 : ¬ (r2 * f2.2 ≥ f2.1 * u) := by
          intro hge; apply c1
          exact Nat.le_of_mul_le_mul_right (by rw [e1, e2]; exact Nat.mul_le_mul_right f'.2 hge) hf2_v.1
        simp only [c1, c2, ↓reduceIte]; rw [Nat.sub_mul, Nat.sub_mul, e1, e2]
    have hq_f' : f'.2 * (Q / f'.2) = Q := Nat.mul_div_cancel' (hQ_dvd f' hf'_mem)
    have hq_fM : fM.2 * (Q / fM.2) = Q := Nat.mul_div_cancel' (hQ_dvd fM hfM_mem)
    have hmul_le : ratAbsDiff r2 u f' * Q * fM.2 ≤ ratAbsDiff rM u fM * Q * f'.2 := by
      have m1 : ratAbsDiff r2 u f' * (Q / f'.2) * (f'.2 * fM.2) ≤
                ratAbsDiff rM u fM * (Q / fM.2) * (f'.2 * fM.2) :=
        Nat.mul_le_mul_right _ hle_max
      have l1 : ratAbsDiff r2 u f' * (Q / f'.2) * (f'.2 * fM.2) = ratAbsDiff r2 u f' * Q * fM.2 := by
        calc ratAbsDiff r2 u f' * (Q / f'.2) * (f'.2 * fM.2)
            = ratAbsDiff r2 u f' * (f'.2 * (Q / f'.2)) * fM.2 := by ac_rfl
          _ = ratAbsDiff r2 u f' * Q * fM.2 := by rw [hq_f']
      have r1 : ratAbsDiff rM u fM * (Q / fM.2) * (f'.2 * fM.2) = ratAbsDiff rM u fM * Q * f'.2 := by
        calc ratAbsDiff rM u fM * (Q / fM.2) * (f'.2 * fM.2)
            = ratAbsDiff rM u fM * (fM.2 * (Q / fM.2)) * f'.2 := by ac_rfl
          _ = ratAbsDiff rM u fM * Q * f'.2 := by rw [hq_fM]
      omega
    have hmul_le2 : ratAbsDiff r2 u f' * fM.2 ≤ ratAbsDiff rM u fM * f'.2 := by
      have l1 : ratAbsDiff r2 u f' * Q * fM.2 = (ratAbsDiff r2 u f' * fM.2) * Q := by ac_rfl
      have r1 : ratAbsDiff rM u fM * Q * f'.2 = (ratAbsDiff rM u fM * f'.2) * Q := by ac_rfl
      exact Nat.le_of_mul_le_mul_right (by omega) hQ_pos
    have h2le1 : 2 * ratAbsDiff rM u fM * f2.2 * f'.2 ≤ ratAbsDiff rM u fM * f'.2 * f2.2 := by
      calc 2 * ratAbsDiff rM u fM * f2.2 * f'.2
          = ratAbsDiff r2 u f2 * fM.2 * f'.2 := by rw [← hdouble]
        _ = (ratAbsDiff r2 u f2 * f'.2) * fM.2 := by ac_rfl
        _ = (ratAbsDiff r2 u f' * f2.2) * fM.2 := by rw [← hdiff_eq]
        _ = (ratAbsDiff r2 u f' * fM.2) * f2.2 := by ac_rfl
        _ ≤ (ratAbsDiff rM u fM * f'.2) * f2.2 := Nat.mul_le_mul_right f2.2 hmul_le2
    have e1 : 2 * ratAbsDiff rM u fM * f2.2 * f'.2 = 2 * (ratAbsDiff rM u fM * f'.2 * f2.2) := by ac_rfl
    have hpos_prod : 0 < ratAbsDiff rM u fM * f'.2 * f2.2 :=
      Nat.mul_pos (Nat.mul_pos hposM hf'_v.1) hf2_v.1
    omega
  · have hsep := hF_sep f' hf'_mem f2 hf2_mem hsame
    have htri_nat : ∀ a b c : Nat,
        (if a ≥ c then a - c else c - a) ≤ (if b ≥ a then b - a else a - b) + (if b ≥ c then b - c else c - b) := by
      intro a b c; split <;> split <;> split <;> omega
    have htri : (if f'.1 * f2.2 ≥ f2.1 * f'.2 then f'.1 * f2.2 - f2.1 * f'.2 else f2.1 * f'.2 - f'.1 * f2.2) * u ≤
                ratAbsDiff r2 u f' * f2.2 + ratAbsDiff r2 u f2 * f'.2 := by
      have hbase := htri_nat (f'.1 * f2.2 * u) (r2 * f'.2 * f2.2) (f2.1 * f'.2 * u)
      have h1 : (if f'.1 * f2.2 ≥ f2.1 * f'.2 then f'.1 * f2.2 - f2.1 * f'.2 else f2.1 * f'.2 - f'.1 * f2.2) * u =
                (if f'.1 * f2.2 * u ≥ f2.1 * f'.2 * u then f'.1 * f2.2 * u - f2.1 * f'.2 * u else f2.1 * f'.2 * u - f'.1 * f2.2 * u) := by
        by_cases hc : f'.1 * f2.2 ≥ f2.1 * f'.2
        · have hc' : f'.1 * f2.2 * u ≥ f2.1 * f'.2 * u := Nat.mul_le_mul_right u hc
          simp only [hc, hc', ↓reduceIte, Nat.sub_mul]
        · have hc' : ¬ (f'.1 * f2.2 * u ≥ f2.1 * f'.2 * u) := by
            intro hge; exact hc (Nat.le_of_mul_le_mul_right hge (by omega))
          simp only [hc, hc', ↓reduceIte, Nat.sub_mul]
      have h2 : ratAbsDiff r2 u f' * f2.2 =
                (if r2 * f'.2 * f2.2 ≥ f'.1 * f2.2 * u then r2 * f'.2 * f2.2 - f'.1 * f2.2 * u else f'.1 * f2.2 * u - r2 * f'.2 * f2.2) := by
        unfold ratAbsDiff
        have e2 : f'.1 * u * f2.2 = f'.1 * f2.2 * u := by ac_rfl
        by_cases hc : r2 * f'.2 ≥ f'.1 * u
        · have hc' : r2 * f'.2 * f2.2 ≥ f'.1 * f2.2 * u := by rw [← e2]; exact Nat.mul_le_mul_right f2.2 hc
          simp only [hc, hc', ↓reduceIte, Nat.sub_mul, e2]
        · have hc' : ¬ (r2 * f'.2 * f2.2 ≥ f'.1 * f2.2 * u) := by
            intro hge; rw [← e2] at hge; exact hc (Nat.le_of_mul_le_mul_right hge hf2_v.1)
          simp only [hc, hc', ↓reduceIte, Nat.sub_mul, e2]
      have h3 : ratAbsDiff r2 u f2 * f'.2 =
                (if r2 * f'.2 * f2.2 ≥ f2.1 * f'.2 * u then r2 * f'.2 * f2.2 - f2.1 * f'.2 * u else f2.1 * f'.2 * u - r2 * f'.2 * f2.2) := by
        unfold ratAbsDiff
        have e1 : r2 * f2.2 * f'.2 = r2 * f'.2 * f2.2 := by ac_rfl
        have e2 : f2.1 * u * f'.2 = f2.1 * f'.2 * u := by ac_rfl
        by_cases hc : r2 * f2.2 ≥ f2.1 * u
        · have hc' : r2 * f'.2 * f2.2 ≥ f2.1 * f'.2 * u := by rw [← e1, ← e2]; exact Nat.mul_le_mul_right f'.2 hc
          simp only [hc, hc', ↓reduceIte, Nat.sub_mul, e1, e2]
        · have hc' : ¬ (r2 * f'.2 * f2.2 ≥ f2.1 * f'.2 * u) := by
            intro hge; rw [← e1, ← e2] at hge; exact hc (Nat.le_of_mul_le_mul_right hge hf'_v.1)
          simp only [hc, hc', ↓reduceIte, Nat.sub_mul, e1, e2]
      rw [h1, h2, h3]; exact hbase
    have hlhs : 4 * (u * f'.2 * f2.2 * fM.2) ≤
                4 * Dsep * ((if f'.1 * f2.2 ≥ f2.1 * f'.2 then f'.1 * f2.2 - f2.1 * f'.2 else f2.1 * f'.2 - f'.1 * f2.2) * u) * fM.2 := by
      have m1 := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right u hsep)
      have m2 := Nat.mul_le_mul_right fM.2 m1
      have l1 : 4 * (f'.2 * f2.2 * u) * fM.2 = 4 * (u * f'.2 * f2.2 * fM.2) := by ac_rfl
      have r1 : 4 * (Dsep * (if f'.1 * f2.2 ≥ f2.1 * f'.2 then f'.1 * f2.2 - f2.1 * f'.2 else f2.1 * f'.2 - f'.1 * f2.2) * u) * fM.2 =
                4 * Dsep * ((if f'.1 * f2.2 ≥ f2.1 * f'.2 then f'.1 * f2.2 - f2.1 * f'.2 else f2.1 * f'.2 - f'.1 * f2.2) * u) * fM.2 := by ac_rfl
      omega
    have hrhs1 : 4 * Dsep * (ratAbsDiff r2 u f' * f2.2) * fM.2 < u * f'.2 * f2.2 * fM.2 := by
      have m1 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hf'_ball hf2_v.1) hfM_v.1
      have e1 : 4 * Dsep * ratAbsDiff r2 u f' * f2.2 * fM.2 = 4 * Dsep * (ratAbsDiff r2 u f' * f2.2) * fM.2 := by ac_rfl
      omega
    have hrhs2 : 4 * Dsep * (ratAbsDiff r2 u f2 * f'.2) * fM.2 < 2 * (u * f'.2 * f2.2 * fM.2) := by
      have e1 : 4 * Dsep * (ratAbsDiff r2 u f2 * f'.2) * fM.2 =
                2 * (4 * Dsep * ratAbsDiff rM u fM) * f2.2 * f'.2 := by
        calc 4 * Dsep * (ratAbsDiff r2 u f2 * f'.2) * fM.2
            = 4 * Dsep * (ratAbsDiff r2 u f2 * fM.2) * f'.2 := by ac_rfl
          _ = 4 * Dsep * (2 * ratAbsDiff rM u fM * f2.2) * f'.2 := by rw [hdouble]
          _ = 2 * (4 * Dsep * ratAbsDiff rM u fM) * f2.2 * f'.2 := by ac_rfl
      rw [e1]
      have m1 : 2 * (4 * Dsep * ratAbsDiff rM u fM) * f2.2 * f'.2 < 2 * (u * fM.2) * f2.2 * f'.2 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hfM_ball (by omega)) hf2_v.1) hf'_v.1
      have e2 : 2 * (u * fM.2) * f2.2 * f'.2 = 2 * (u * f'.2 * f2.2 * fM.2) := by ac_rfl
      omega
    have hcomb : 4 * Dsep * ((if f'.1 * f2.2 ≥ f2.1 * f'.2 then f'.1 * f2.2 - f2.1 * f'.2 else f2.1 * f'.2 - f'.1 * f2.2) * u) * fM.2 ≤
                 4 * Dsep * (ratAbsDiff r2 u f' * f2.2) * fM.2 + 4 * Dsep * (ratAbsDiff r2 u f2 * f'.2) * fM.2 := by
      have m1 := Nat.mul_le_mul_right fM.2 (Nat.mul_le_mul_left (4 * Dsep) htri)
      rw [Nat.mul_add, Nat.add_mul] at m1
      exact m1
    omega

/-! ## Section 5: Exact Rational Certificates (Block 3: 12 Steps, Block 5: 8 Steps) -/

private def b3K0 : List Interval := [((1, 6), (47, 48))]
private def b3K1 : List Interval := [((1, 6), (47, 144)), ((7, 18), (47, 96)), ((7, 12), (95, 144)), ((13, 18), (47, 48))]
private def b3K2 : List Interval := [((7, 36), (95, 432)), ((13, 54), (47, 192)), ((7, 24), (47, 144)), ((7, 18), (191, 432)), ((25, 54), (47, 96)), ((7, 12), (95, 144)), ((13, 18), (143, 192)), ((43, 54), (239, 288)), ((31, 36), (383, 432)), ((49, 54), (47, 48))]
private def b3K3 : List Interval := [((7, 36), (95, 432)), ((13, 54), (47, 192)), ((7, 24), (383, 1296)), ((49, 162), (47, 144)), ((43, 108), (527, 1296)), ((67, 162), (239, 576)), ((31, 72), (191, 432)), ((25, 54), (623, 1296)), ((79, 162), (47, 96)), ((97, 162), (527, 864)), ((67, 108), (239, 384)), ((31, 48), (95, 144)), ((79, 108), (959, 1296)), ((43, 54), (1055, 1296)), ((133, 162), (239, 288)), ((31, 36), (335, 384)), ((49, 54), (527, 576)), ((151, 162), (815, 864)), ((103, 108), (1247, 1296)), ((157, 162), (47, 48))]
private def b3K4 : List Interval := [((97, 486), (527, 2592)), ((67, 324), (239, 1152)), ((31, 144), (95, 432)), ((79, 324), (47, 192)), ((49, 162), (527, 1728)), ((151, 486), (239, 768)), ((157, 486), (47, 144)), ((43, 108), (527, 1296)), ((67, 162), (239, 576)), ((31, 72), (1679, 3888)), ((211, 486), (335, 768)), ((151, 324), (1823, 3888)), ((229, 486), (815, 1728)), ((103, 216), (623, 1296)), ((79, 162), (47, 96)), ((97, 162), (2351, 3888)), ((295, 486), (527, 864)), ((67, 108), (239, 384)), ((31, 48), (1679, 2592)), ((211, 324), (2543, 3888)), ((319, 486), (95, 144)), ((79, 108), (959, 1296)), ((259, 324), (3119, 3888)), ((391, 486), (1391, 1728)), ((175, 216), (623, 768)), ((79, 96), (3215, 3888)), ((403, 486), (239, 288)), ((421, 486), (2255, 2592)), ((295, 324), (3551, 3888)), ((151, 162), (719, 768)), ((103, 108), (1103, 1152)), ((157, 162), (1679, 1728)), ((475, 486), (47, 48))]
private def b3K5 : List Interval := [((97, 486), (2351, 11664)), ((295, 1458), (527, 2592)), ((67, 324), (239, 1152)), ((31, 144), (1679, 7776)), ((211, 972), (2543, 11664)), ((79, 324), (47, 192)), ((295, 972), (3551, 11664)), ((151, 486), (239, 768)), ((157, 486), (1679, 5184)), ((475, 1458), (47, 144)), ((583, 1458), (3119, 7776)), ((391, 972), (1391, 3456)), ((175, 432), (623, 1536)), ((403, 972), (239, 576)), ((211, 486), (2255, 5184)), ((151, 324), (719, 1536)), ((103, 216), (5567, 11664)), ((697, 1458), (1103, 2304)), ((475, 972), (47, 96)), ((583, 972), (7007, 11664)), ((877, 1458), (3119, 5184)), ((391, 648), (1391, 2304)), ((175, 288), (7103, 11664)), ((889, 1458), (527, 864)), ((907, 1458), (239, 384)), ((211, 324), (2255, 3456)), ((1069, 1458), (5711, 7776)), ((715, 972), (2543, 3456)), ((319, 432), (959, 1296)), ((259, 324), (3119, 3888)), ((391, 486), (1391, 1728)), ((175, 216), (9455, 11664)), ((79, 96), (9599, 11664)), ((1201, 1458), (4271, 5184)), ((535, 648), (3215, 3888)), ((403, 486), (239, 288)), ((421, 486), (10127, 11664)), ((1267, 1458), (2255, 2592)), ((175, 192), (3551, 3888)), ((907, 972), (10895, 11664)), ((1363, 1458), (4847, 5184)), ((1393, 1458), (7439, 7776)), ((475, 486), (2255, 2304))]
private def b3K6 : List Interval := [((583, 2916), (7007, 34992)), ((877, 4374), (3119, 15552)), ((391, 1944), (1391, 6912)), ((175, 864), (623, 3072)), ((907, 4374), (239, 1152)), ((211, 972), (2255, 10368)), ((1069, 4374), (47, 192)), ((175, 576), (3551, 11664)), ((907, 2916), (239, 768)), ((475, 1458), (2255, 6912)), ((583, 1458), (14015, 34992)), ((1753, 4374), (3119, 7776)), ((391, 972), (1391, 3456)), ((175, 432), (9455, 23328)), ((403, 972), (239, 576)), ((1267, 2916), (15215, 34992)), ((2041, 4374), (10895, 23328)), ((1363, 2916), (4847, 10368)), ((697, 1458), (7439, 15552)), ((475, 972), (2255, 4608)), ((583, 972), (7007, 11664)), ((877, 1458), (3119, 5184)), ((391, 648), (21119, 34992)), ((175, 288), (21263, 34992)), ((2659, 4374), (9455, 15552)), ((1183, 1944), (7103, 11664)), ((907, 1458), (239, 384)), ((2851, 4374), (15215, 23328)), ((1069, 1458), (25679, 34992)), ((319, 432), (17231, 23328)), ((2155, 2916), (25871, 34992)), ((3499, 4374), (18671, 23328)), ((2335, 2916), (8303, 10368)), ((1039, 1296), (3695, 4608)), ((2347, 2916), (1391, 1728)), ((535, 648), (28895, 34992)), ((3613, 4374), (5711, 6912)), ((2527, 2916), (30335, 34992)), ((3793, 4374), (13487, 15552)), ((1687, 1944), (5999, 6912)), ((751, 864), (30431, 34992)), ((3805, 4374), (2255, 2592)), ((175, 192), (21263, 23328)), ((2659, 2916), (9455, 10368)), ((1183, 1296), (3551, 3888)), ((907, 972), (10895, 11664)), ((1363, 1458), (4847, 5184)), ((367, 384), (33455, 34992)), ((4183, 4374), (7439, 7776)), ((2851, 2916), (34223, 34992)), ((4279, 4374), (15215, 15552))]
private def b3K7 : List Interval := [((583, 2916), (7007, 34992)), ((877, 4374), (3119, 15552)), ((391, 1944), (21119, 104976)), ((175, 864), (21263, 104976)), ((2659, 13122), (9455, 46656)), ((907, 4374), (239, 1152)), ((2851, 13122), (15215, 69984)), ((1069, 4374), (25679, 104976)), ((175, 576), (21263, 69984)), ((2659, 8748), (9455, 31104)), ((1183, 3888), (3551, 11664)), ((907, 2916), (239, 768)), ((2851, 8748), (34223, 104976)), ((4279, 13122), (15215, 46656)), ((3499, 8748), (41999, 104976)), ((5251, 13122), (18671, 46656)), ((2335, 5832), (8303, 20736)), ((1039, 2592), (3695, 9216)), ((5281, 13122), (1391, 3456)), ((751, 1728), (15215, 34992)), ((2041, 4374), (49007, 104976)), ((6127, 13122), (10895, 23328)), ((1363, 2916), (4847, 10368)), ((4183, 8748), (50207, 104976)), ((6415, 13122), (34223, 69984)), ((4279, 8748), (15215, 31104)), ((7873, 13122), (41999, 69984)), ((5251, 8748), (18671, 31104)), ((2335, 3888), (8303, 13824)), ((1183, 1944), (63887, 104976)), ((7987, 13122), (12623, 20736)), ((5443, 8748), (65327, 104976)), ((8167, 13122), (239, 384)), ((751, 1152), (68447, 104976)), ((8557, 13122), (15215, 23328)), ((6415, 8748), (76991, 104976)), ((9625, 13122), (34223, 46656)), ((4279, 5832), (15215, 20736)), ((2155, 2916), (22991, 31104)), ((3499, 4374), (83999, 104976)), ((10501, 13122), (18671, 23328)), ((2335, 2916), (8303, 10368)), ((1039, 1296), (56111, 69984)), ((3613, 4374), (38543, 46656)), ((2527, 2916), (30335, 34992)), ((751, 864), (91247, 104976)), ((11407, 13122), (40559, 46656)), ((5071, 5832), (30431, 34992)), ((1183, 1296), (63887, 69984)), ((7987, 8748), (95855, 104976)), ((12247, 13122), (65327, 69984)), ((8167, 8748), (29039, 31104)), ((3631, 3888), (12911, 13824)), ((8179, 8748), (4847, 5184)), ((367, 384), (44591, 46656)), ((5575, 5832), (19823, 20736)), ((2479, 2592), (100415, 104976)), ((12553, 13122), (7439, 7776)), ((751, 768), (34223, 34992)), ((4279, 4374), (15215, 15552))]
private def b3K8 : List Interval := [((7873, 39366), (41999, 209952)), ((5251, 26244), (18671, 93312)), ((2335, 11664), (8303, 41472)), ((751, 3456), (68447, 314928)), ((8557, 39366), (15215, 69984)), ((6415, 26244), (76991, 314928)), ((9625, 39366), (34223, 139968)), ((4279, 17496), (15215, 62208)), ((1183, 3888), (63887, 209952)), ((7987, 26244), (95855, 314928)), ((12247, 39366), (65327, 209952)), ((8167, 26244), (239, 768)), ((751, 2304), (34223, 104976)), ((4279, 13122), (15215, 46656)), ((3499, 8748), (41999, 104976)), ((5251, 13122), (18671, 46656)), ((2335, 5832), (126095, 314928)), ((1039, 2592), (126239, 314928)), ((15781, 39366), (56111, 139968)), ((751, 1728), (91247, 209952)), ((11407, 26244), (40559, 93312)), ((5071, 11664), (15215, 34992)), ((12247, 26244), (146975, 314928)), ((18373, 39366), (65327, 139968)), ((8167, 17496), (29039, 62208)), ((3631, 7776), (12911, 27648)), ((18403, 39366), (4847, 10368)), ((2479, 5184), (50207, 104976)), ((751, 1536), (153983, 314928)), ((19249, 39366), (34223, 69984)), ((4279, 8748), (15215, 31104)), ((7873, 13122), (188975, 314928)), ((23623, 39366), (41999, 69984)), ((5251, 8748), (18671, 31104)), ((2335, 3888), (126095, 209952)), ((7987, 13122), (85199, 139968)), ((5443, 8748), (65327, 104976)), ((751, 1152), (91247, 139968)), ((11407, 17496), (40559, 62208)), ((5071, 7776), (205391, 314928)), ((25675, 39366), (15215, 23328)), ((6415, 8748), (76991, 104976)), ((9625, 13122), (34223, 46656)), ((4279, 5832), (231071, 314928)), ((29095, 39366), (155183, 209952)), ((20995, 26244), (251951, 314928)), ((31495, 39366), (111983, 139968)), ((13999, 17496), (49775, 62208)), ((6223, 7776), (22127, 27648)), ((21679, 26244), (260159, 314928)), ((34117, 39366), (181967, 209952)), ((22747, 26244), (80879, 93312)), ((10111, 11664), (35951, 41472)), ((5071, 5832), (273839, 314928)), ((34231, 39366), (54095, 62208)), ((7987, 8748), (85199, 93312)), ((12247, 13122), (293951, 314928)), ((36745, 39366), (65327, 69984)), ((2479, 2592), (301199, 314928)), ((37651, 39366), (133871, 139968)), ((16735, 17496), (100415, 104976)), ((751, 768), (91247, 93312)), ((11407, 11664), (40559, 41472)), ((25675, 26244), (15215, 15552))]
private def b3K9 : List Interval := [((7873, 39366), (188975, 944784)), ((23623, 118098), (41999, 209952)), ((5251, 26244), (18671, 93312)), ((2335, 11664), (126095, 629856)), ((751, 3456), (91247, 419904)), ((11407, 52488), (40559, 186624)), ((5071, 23328), (205391, 944784)), ((25675, 118098), (15215, 69984)), ((751, 3072), (76991, 314928)), ((9625, 39366), (34223, 139968)), ((4279, 17496), (231071, 944784)), ((7987, 26244), (85199, 279936)), ((12247, 39366), (293951, 944784)), ((36745, 118098), (65327, 209952)), ((751, 2304), (91247, 279936)), ((11407, 34992), (40559, 124416)), ((25675, 78732), (15215, 46656)), ((47239, 118098), (251951, 629856)), ((31495, 78732), (111983, 279936)), ((13999, 34992), (49775, 124416)), ((5071, 11664), (273839, 629856)), ((34231, 78732), (410783, 944784)), ((12247, 26244), (146975, 314928)), ((18373, 39366), (65327, 139968)), ((2479, 5184), (301199, 629856)), ((37651, 78732), (133871, 279936)), ((16735, 34992), (50207, 104976)), ((751, 1536), (91247, 186624)), ((11407, 23328), (40559, 82944)), ((57769, 118098), (15215, 31104)), ((47239, 78732), (566879, 944784)), ((70861, 118098), (251951, 419904)), ((31495, 52488), (111983, 186624)), ((13999, 23328), (49775, 82944)), ((47923, 78732), (575087, 944784)), ((73483, 118098), (391919, 629856)), ((48991, 78732), (174191, 279936)), ((21775, 34992), (77423, 124416)), ((5071, 7776), (616127, 944784)), ((77017, 118098), (273839, 419904)), ((34231, 52488), (205391, 314928)), ((86605, 118098), (461903, 629856)), ((57739, 78732), (205295, 279936)), ((25663, 34992), (91247, 124416)), ((7663, 10368), (698303, 944784)), ((87289, 118098), (155183, 209952)), ((20995, 26244), (251951, 314928)), ((31495, 39366), (111983, 139968)), ((13999, 17496), (755951, 944784)), ((6223, 7776), (756095, 944784)), ((94513, 118098), (336047, 419904)), ((12847, 15552), (260159, 314928)), ((34117, 39366), (818831, 944784)), ((102355, 118098), (181967, 209952)), ((22747, 26244), (80879, 93312)), ((10111, 11664), (545999, 629856)), ((34231, 39366), (365135, 419904)), ((107827, 118098), (575087, 629856)), ((73483, 78732), (881807, 944784)), ((110227, 118098), (391919, 419904)), ((48991, 52488), (174191, 186624)), ((21775, 23328), (77423, 82944)), ((16735, 17496), (903695, 944784)), ((112963, 118098), (178511, 186624))]
private def b3K10 : List Interval := [((47239, 236196), (566879, 2834352)), ((70861, 354294), (251951, 1259712)), ((31495, 157464), (111983, 559872)), ((13999, 69984), (49775, 248832)), ((5071, 23328), (616127, 2834352)), ((77017, 354294), (273839, 1259712)), ((34231, 157464), (205391, 944784)), ((751, 3072), (91247, 373248)), ((107827, 354294), (575087, 1889568)), ((73483, 236196), (881807, 2834352)), ((110227, 354294), (391919, 1259712)), ((48991, 157464), (174191, 559872)), ((21775, 69984), (77423, 248832)), ((47239, 118098), (1133759, 2834352)), ((141721, 354294), (251951, 629856)), ((31495, 78732), (111983, 279936)), ((13999, 34992), (755951, 1889568)), ((34231, 78732), (365135, 839808)), ((165337, 354294), (881807, 1889568)), ((110227, 236196), (391919, 839808)), ((48991, 104976), (174191, 373248)), ((16735, 34992), (903695, 1889568)), ((112963, 236196), (1355567, 2834352)), ((47239, 78732), (566879, 944784)), ((70861, 118098), (251951, 419904)), ((31495, 52488), (1700735, 2834352)), ((13999, 23328), (1700879, 2834352)), ((212611, 354294), (755951, 1259712)), ((28399, 46656), (575087, 944784)), ((3823, 6144), (391919, 629856)), ((48991, 78732), (174191, 279936)), ((21775, 34992), (1175855, 1889568)), ((34231, 52488), (1848479, 2834352)), ((231061, 354294), (365135, 559872)), ((86605, 118098), (2078543, 2834352)), ((259819, 354294), (461903, 629856)), ((57739, 78732), (205295, 279936)), ((7663, 10368), (931055, 1259712)), ((116383, 157464), (413807, 559872)), ((51727, 69984), (2094959, 2834352)), ((261871, 354294), (155183, 209952)), ((283435, 354294), (1511663, 1889568)), ((188959, 236196), (671855, 839808)), ((83983, 104976), (298607, 373248)), ((12847, 15552), (1560911, 1889568)), ((195115, 236196), (693743, 839808)), ((86719, 104976), (260159, 314928)), ((204703, 236196), (2456447, 2834352)), ((307057, 354294), (1091759, 1259712)), ((136471, 157464), (485231, 559872)), ((60655, 69984), (215663, 248832)), ((205387, 236196), (2464655, 2834352)), ((28399, 31104), (2587871, 2834352)), ((323485, 354294), (575087, 629856)), ((73483, 78732), (881807, 944784)), ((110227, 118098), (391919, 419904)), ((48991, 52488), (2645519, 2834352)), ((21775, 23328), (2645663, 2834352)), ((330709, 354294), (1175855, 1259712)), ((112963, 118098), (1204943, 1259712))]
private def b3K11 : List Interval := [((47239, 236196), (566879, 2834352)), ((70861, 354294), (251951, 1259712)), ((31495, 157464), (1700735, 8503056)), ((13999, 69984), (1700879, 8503056)), ((212611, 1062882), (755951, 3779136)), ((34231, 157464), (1848479, 8503056)), ((231061, 1062882), (365135, 1679616)), ((28399, 93312), (2587871, 8503056)), ((323485, 1062882), (575087, 1889568)), ((110227, 354294), (391919, 1259712)), ((48991, 157464), (2645519, 8503056)), ((21775, 69984), (2645663, 8503056)), ((330709, 1062882), (1175855, 3779136)), ((283435, 708588), (3401231, 8503056)), ((425155, 1062882), (1511663, 3779136)), ((188959, 472392), (671855, 1679616)), ((83983, 209952), (298607, 746496)), ((462121, 1062882), (2464655, 5668704)), ((165337, 354294), (3968111, 8503056)), ((496015, 1062882), (881807, 1889568)), ((110227, 236196), (391919, 839808)), ((48991, 104976), (2645519, 5668704)), ((112963, 236196), (1204943, 2519424)), ((637729, 1062882), (3401231, 5668704)), ((425155, 708588), (1511663, 2519424)), ((188959, 314928), (671855, 1119744)), ((28399, 46656), (3450479, 5668704)), ((431311, 708588), (1533551, 2519424)), ((191695, 314928), (575087, 944784)), ((3823, 6144), (464495, 746496)), ((231061, 354294), (2464655, 3779136)), ((519631, 708588), (6235583, 8503056)), ((779449, 1062882), (2771375, 3779136)), ((346423, 472392), (1231727, 1679616)), ((153967, 209952), (547439, 746496)), ((51727, 69984), (6284831, 8503056)), ((785605, 1062882), (2793263, 3779136)), ((349159, 472392), (2094959, 2834352)), ((283435, 354294), (6802463, 8503056)), ((850309, 1062882), (1511663, 1889568)), ((188959, 236196), (671855, 839808)), ((83983, 104976), (4535087, 5668704)), ((86719, 104976), (4682831, 5668704)), ((585355, 708588), (7024271, 8503056)), ((204703, 236196), (2456447, 2834352)), ((307057, 354294), (1091759, 1259712)), ((136471, 157464), (7369439, 8503056)), ((121711, 139968), (2464655, 2834352)), ((28399, 31104), (3450479, 3779136)), ((431311, 472392), (1533551, 1679616)), ((191695, 209952), (7763663, 8503056)), ((970459, 1062882), (575087, 629856)), ((992023, 1062882), (5290799, 5668704)), ((661351, 708588), (2351471, 2519424)), ((293935, 314928), (1045103, 1119744)), ((677779, 708588), (8133359, 8503056))]
private def b3K12 : List Interval := [((637729, 3188646), (3401231, 17006112)), ((425155, 2125764), (1511663, 7558272)), ((188959, 944784), (671855, 3359232)), ((231061, 1062882), (2464655, 11337408)), ((28399, 93312), (3450479, 11337408)), ((431311, 1417176), (1533551, 5038848)), ((191695, 629856), (7763663, 25509168)), ((970459, 3188646), (575087, 1889568)), ((283435, 708588), (3401231, 8503056)), ((425155, 1062882), (1511663, 3779136)), ((188959, 472392), (10203791, 25509168)), ((83983, 209952), (10203935, 25509168)), ((1275493, 3188646), (4535087, 11337408)), ((121711, 279936), (11090927, 25509168)), ((1386367, 3188646), (2464655, 5668704)), ((992023, 2125764), (11904287, 25509168)), ((1488037, 3188646), (5290799, 11337408)), ((661351, 1417176), (2351471, 5038848)), ((293935, 629856), (1045103, 2239488)), ((1525003, 3188646), (8133359, 17006112)), ((637729, 1062882), (15305519, 25509168)), ((1913191, 3188646), (3401231, 5668704)), ((425155, 708588), (1511663, 2519424)), ((188959, 314928), (10203791, 17006112)), ((191695, 314928), (10351535, 17006112)), ((1293943, 2125764), (15527327, 25509168)), ((1386367, 2125764), (16636415, 25509168)), ((519631, 708588), (6235583, 8503056)), ((779449, 1062882), (2771375, 3779136)), ((346423, 472392), (18706847, 25509168)), ((153967, 209952), (18706991, 25509168)), ((2338375, 3188646), (8314223, 11337408)), ((349159, 472392), (18854591, 25509168)), ((2356825, 3188646), (3724367, 5038848)), ((1700611, 2125764), (20407343, 25509168)), ((2550919, 3188646), (9069935, 11337408)), ((1133743, 1417176), (4031087, 5038848)), ((503887, 629856), (1791599, 2239488)), ((585355, 708588), (6243791, 7558272)), ((2763493, 3188646), (14738639, 17006112)), ((1842331, 2125764), (6550511, 7558272)), ((818815, 944784), (2911343, 3359232)), ((121711, 139968), (14787887, 17006112)), ((1848487, 2125764), (6572399, 7558272)), ((821551, 944784), (2464655, 2834352)), ((191695, 209952), (23290943, 25509168)), ((2911369, 3188646), (10351535, 11337408)), ((1293943, 1417176), (7763663, 8503056)), ((992023, 1062882), (23808575, 25509168)), ((2976073, 3188646), (5290799, 5668704)), ((661351, 708588), (2351471, 2519424)), ((293935, 314928), (15872495, 17006112)), ((401647, 419904), (8133359, 8503056))]
private def b3C0 : List (List GapTag) := [[.gap 1 0 0], [.wrap 3 1], [.wrap 2 1], [.wrap 3 2], [.gap 1 0 1]]
private def b3C1 : List (List GapTag) := [[.gap 1 0 0, .gap 2 0 1], [.gap 3 0 3], [.gap 2 0 2], [.gap 1 0 1], [.gap 3 1 1], [.gap 1 0 2], [.gap 1 0 3], [.gap 2 1 2, .gap 3 2 1], [.gap 2 1 3], [.gap 3 2 3], [.gap 1 0 4]]
private def b3C2 : List (List GapTag) := [[.gap 1 0 0], [.gap 1 0 1], [.gap 1 0 2], [.gap 3 0 9], [.wrap 3 1], [.gap 3 1 1], [.gap 2 0 8], [.gap 1 0 4], [.gap 3 1 4], [.wrap 2 1, .gap 3 1 7], [.gap 2 1 1], [.gap 2 1 2], [.wrap 3 2], [.gap 3 2 1, .gap 1 0 7], [.gap 3 2 4], [.gap 1 0 8], [.gap 2 1 7, .gap 1 0 9], [.gap 3 2 7], [.gap 2 1 9], [.gap 3 2 9], [.gap 1 0 10]]
private def b3C3 : List (List GapTag) := [[.gap 1 0 0, .gap 3 0 9], [.gap 2 0 5], [.gap 2 0 6], [.gap 3 0 12], [.gap 2 0 9, .gap 1 0 3], [.gap 3 0 17], [.gap 2 0 11, .gap 3 0 19], [.gap 1 0 4], [.gap 1 0 5], [.gap 1 0 6], [.gap 3 1 3], [.gap 2 0 16, .gap 3 1 4], [.gap 3 1 5], [.gap 2 0 18], [.gap 1 0 8], [.gap 1 0 9], [.gap 3 1 14], [.gap 1 0 10], [.gap 1 0 11], [.gap 2 1 3], [.gap 3 1 19], [.gap 1 0 12], [.gap 1 0 13, .gap 2 1 9], [.gap 3 2 5], [.gap 2 1 10], [.gap 2 1 11], [.gap 3 2 8], [.gap 3 2 9], [.gap 2 1 13, .gap 3 2 12], [.gap 3 2 13], [.gap 2 1 16], [.gap 3 2 16], [.gap 3 2 17], [.gap 1 0 20]]
private def b3C4 : List (List GapTag) := [[.gap 1 0 0], [.gap 3 0 16], [.gap 1 0 1], [.gap 1 0 2], [.gap 2 0 10], [.gap 3 0 20, .gap 2 0 11, .gap 1 0 3], [.gap 1 0 4, .gap 2 0 16], [.gap 3 0 29], [.gap 1 0 6], [.gap 3 0 32], [.wrap 3 1], [.gap 2 0 23], [.gap 2 0 24], [.gap 2 0 25, .gap 3 1 3], [.gap 3 1 4], [.gap 2 0 28, .gap 1 0 11], [.gap 2 0 30], [.gap 3 1 10], [.gap 3 1 11], [.wrap 2 1], [.gap 3 1 23], [.gap 2 1 1], [.gap 2 1 2], [.gap 3 1 26], [.gap 3 1 27], [.gap 2 1 4], [.gap 3 1 31, .gap 2 1 6, .wrap 3 2], [.gap 2 1 12], [.gap 2 1 13], [.gap 1 0 22], [.gap 1 0 23], [.gap 1 0 24], [.gap 3 2 10, .gap 1 0 25], [.gap 3 2 12], [.gap 2 1 19], [.gap 1 0 26], [.gap 1 0 27], [.gap 3 2 16], [.gap 1 0 28, .gap 2 1 25], [.gap 3 2 22], [.gap 3 2 23], [.gap 2 1 28, .gap 3 2 27], [.gap 3 2 28, .gap 2 1 30, .gap 1 0 32], [.gap 2 1 31, .gap 1 0 33]]
private def b3C5 : List (List GapTag) := [[.gap 1 0 0, .gap 2 0 10], [.gap 3 0 20], [.gap 2 0 11], [.gap 2 0 12], [.gap 2 0 13, .gap 3 0 24], [.gap 2 0 14], [.gap 3 0 26], [.gap 1 0 6, .gap 2 0 22], [.gap 3 0 39], [.gap 2 0 25, .gap 1 0 9], [.wrap 3 1], [.gap 3 1 1], [.gap 1 0 11], [.gap 1 0 12], [.gap 2 0 32, .gap 1 0 13], [.gap 3 1 6], [.gap 3 1 7, .gap 1 0 15, .gap 3 1 10], [.gap 2 0 40], [.gap 2 0 41, .gap 1 0 17], [.gap 2 0 42], [.wrap 2 1], [.gap 1 0 20], [.gap 1 0 21], [.gap 3 1 32], [.gap 3 1 33], [.gap 2 1 4], [.gap 1 0 23, .gap 2 1 5, .gap 1 0 24], [.gap 2 1 6, .gap 3 1 41], [.gap 3 1 42, .gap 1 0 26], [.gap 3 2 1, .gap 2 1 16], [.gap 2 1 17], [.gap 3 2 5, .gap 2 1 19, .gap 3 2 10], [.gap 2 1 20], [.gap 2 1 21], [.gap 3 2 13], [.gap 3 2 14, .gap 2 1 25], [.gap 3 2 17], [.gap 2 1 26], [.gap 3 2 20], [.gap 2 1 27], [.gap 2 1 28], [.gap 3 2 23], [.gap 1 0 38], [.gap 2 1 33], [.gap 2 1 34], [.gap 1 0 39], [.gap 1 0 40], [.gap 2 1 38], [.gap 3 2 37], [.gap 1 0 42, .gap 2 1 41], [.gap 3 2 40], [.gap 2 1 42, .gap 1 0 43]]
private def b3C6 : List (List GapTag) := [[.gap 1 0 0], [.gap 1 0 1], [.gap 1 0 2], [.gap 3 0 23], [.gap 3 0 24], [.gap 2 0 14, .gap 1 0 4], [.gap 3 0 27], [.gap 3 0 28], [.gap 3 0 29, .gap 1 0 7], [.gap 2 0 24], [.gap 2 0 25], [.gap 1 0 8], [.gap 2 0 27], [.gap 3 0 50], [.wrap 3 1], [.gap 3 1 1], [.gap 2 0 32], [.gap 2 0 33], [.gap 3 1 4], [.gap 2 0 35, .gap 3 1 6, .gap 2 0 37, .gap 3 1 7], [.gap 1 0 16], [.gap 3 1 11], [.gap 1 0 17], [.gap 1 0 18, .gap 2 0 48], [.gap 3 1 16], [.gap 2 0 50], [.wrap 2 1, .gap 3 1 31], [.gap 2 1 1], [.gap 2 1 2], [.gap 3 1 34, .gap 2 1 4, .gap 3 1 35], [.gap 3 1 36], [.gap 2 1 6], [.gap 3 1 38], [.gap 2 1 7], [.gap 3 1 48], [.gap 1 0 28, .gap 2 1 16], [.gap 3 2 1], [.gap 2 1 17], [.gap 2 1 18], [.gap 3 2 6, .gap 1 0 31], [.gap 3 2 11], [.gap 1 0 32], [.gap 1 0 33], [.gap 3 2 14, .gap 2 1 26, .gap 1 0 35, .gap 3 2 18], [.gap 2 1 28], [.gap 1 0 38, .gap 2 1 29], [.gap 3 2 24], [.gap 2 1 30], [.gap 3 2 26, .gap 1 0 42, .gap 2 1 35], [.gap 2 1 36], [.gap 3 2 31], [.gap 2 1 38], [.gap 2 1 39], [.gap 3 2 34], [.gap 1 0 47], [.gap 2 1 43], [.gap 2 1 44], [.gap 3 2 41], [.gap 1 0 49, .gap 2 1 47], [.gap 1 0 50], [.gap 1 0 51]]
private def b3C7 : List (List GapTag) := [[.gap 1 0 0, .gap 3 0 26], [.gap 2 0 15], [.gap 2 0 16], [.gap 3 0 29, .gap 2 0 19], [.gap 3 0 34], [.gap 3 0 35], [.gap 3 0 36], [.gap 2 0 25], [.gap 2 0 26, .gap 3 0 48], [.gap 2 0 30], [.gap 3 0 50], [.gap 2 0 32], [.gap 2 0 33], [.gap 1 0 13], [.gap 1 0 14], [.gap 1 0 15], [.gap 1 0 16], [.gap 3 1 3], [.gap 3 1 4], [.gap 2 0 43, .gap 1 0 19], [.gap 2 0 46], [.gap 2 0 47], [.gap 1 0 20, .gap 2 0 50], [.gap 3 1 15], [.gap 2 0 51], [.gap 2 0 52], [.gap 3 1 18], [.gap 3 1 19], [.gap 1 0 24, .gap 2 0 58], [.gap 3 1 21], [.gap 1 0 25], [.gap 1 0 26], [.gap 3 1 40], [.gap 1 0 27], [.gap 1 0 28], [.gap 3 1 43], [.gap 2 1 7], [.gap 3 1 45, .gap 1 0 33], [.gap 2 1 9], [.gap 2 1 10], [.gap 3 1 57], [.gap 1 0 35], [.gap 1 0 36], [.gap 1 0 37], [.gap 3 2 3, .gap 2 1 23, .gap 3 2 6], [.gap 3 2 7, .gap 2 1 26], [.gap 3 2 15], [.gap 2 1 27], [.gap 2 1 28], [.gap 2 1 29, .gap 1 0 43, .gap 2 1 34], [.gap 3 2 24, .gap 2 1 35, .gap 3 2 26], [.gap 2 1 36], [.gap 2 1 37], [.gap 2 1 38], [.gap 3 2 30], [.gap 2 1 39, .gap 1 0 48, .gap 2 1 43], [.gap 3 2 39], [.gap 3 2 40], [.gap 2 1 45, .gap 3 2 43, .gap 2 1 48], [.gap 3 2 46], [.gap 2 1 49], [.gap 3 2 48, .gap 1 0 58], [.gap 2 1 55], [.gap 3 2 53], [.gap 1 0 60]]
private def b3C8 : List (List GapTag) := [[.gap 1 0 0], [.gap 3 0 32], [.gap 1 0 1], [.gap 1 0 2], [.gap 3 0 35, .gap 1 0 3], [.gap 2 0 20], [.gap 2 0 21], [.gap 3 0 40], [.gap 1 0 5, .gap 2 0 28], [.gap 1 0 6], [.gap 1 0 7], [.gap 3 0 44, .gap 1 0 8, .gap 2 0 35], [.gap 3 0 56], [.gap 3 0 57], [.gap 2 0 37], [.gap 2 0 38], [.gap 3 0 63], [.wrap 3 1], [.gap 2 0 46], [.gap 2 0 47], [.gap 3 1 3, .gap 1 0 19, .gap 2 0 53], [.gap 2 0 54], [.gap 3 1 10, .gap 1 0 22], [.gap 1 0 23], [.gap 2 0 58], [.gap 2 0 59], [.gap 2 0 60], [.gap 1 0 28], [.gap 2 0 62], [.gap 3 1 26], [.wrap 2 1], [.gap 3 1 46], [.gap 2 1 1], [.gap 2 1 2], [.gap 3 1 49], [.gap 3 1 50], [.gap 2 1 6], [.gap 2 1 7], [.gap 2 1 8], [.gap 3 1 59], [.gap 2 1 9], [.gap 3 1 61, .gap 1 0 41, .gap 3 2 0], [.gap 2 1 23], [.gap 2 1 24], [.gap 3 2 3], [.gap 3 2 4], [.gap 1 0 45], [.gap 1 0 46], [.gap 1 0 47], [.gap 3 2 17], [.gap 3 2 18], [.gap 3 2 19, .gap 1 0 49, .gap 2 1 39], [.gap 1 0 50], [.gap 3 2 32], [.gap 1 0 51], [.gap 1 0 52], [.gap 3 2 35], [.gap 2 1 45, .gap 1 0 55, .gap 3 2 44], [.gap 2 1 50], [.gap 3 2 46], [.gap 2 1 51], [.gap 2 1 52], [.gap 3 2 49, .gap 2 1 55], [.gap 3 2 54], [.gap 3 2 55, .gap 2 1 58, .gap 3 2 58, .gap 1 0 64]]
private def b3C9 : List (List GapTag) := [[.gap 1 0 0, .gap 2 0 17], [.gap 3 0 31], [.gap 2 0 18], [.gap 2 0 19], [.gap 2 0 20], [.gap 3 0 39], [.gap 2 0 21], [.gap 3 0 41, .gap 1 0 8], [.gap 3 0 44, .gap 1 0 11, .gap 3 0 57], [.gap 2 0 35], [.gap 3 0 59], [.gap 2 0 36], [.gap 2 0 37], [.gap 2 0 38, .wrap 3 1], [.gap 3 1 1], [.gap 1 0 18], [.gap 1 0 19], [.gap 3 1 4, .gap 1 0 20, .gap 2 0 56], [.gap 2 0 57, .gap 3 1 17], [.gap 2 0 59], [.gap 2 0 60], [.gap 3 1 20], [.gap 2 0 63], [.gap 3 1 22, .wrap 2 1], [.gap 1 0 31], [.gap 1 0 32], [.gap 3 1 49], [.gap 3 1 50], [.gap 3 1 51], [.gap 1 0 35, .gap 2 1 8], [.gap 1 0 36], [.gap 1 0 37], [.gap 2 1 11], [.gap 3 1 63], [.wrap 3 2], [.gap 3 2 1], [.gap 1 0 42], [.gap 2 1 24], [.gap 2 1 25], [.gap 2 1 26], [.gap 3 2 7], [.gap 1 0 46, .gap 3 2 17], [.gap 2 1 31], [.gap 2 1 32], [.gap 3 2 20, .gap 1 0 51], [.gap 2 1 39], [.gap 2 1 40], [.gap 1 0 52, .gap 2 1 41], [.gap 3 2 31], [.gap 2 1 42], [.gap 2 1 43], [.gap 3 2 34], [.gap 3 2 35, .gap 1 0 57, .gap 2 1 51], [.gap 3 2 45], [.gap 1 0 58], [.gap 1 0 59], [.gap 1 0 60], [.gap 3 2 49], [.gap 3 2 50], [.gap 3 2 51, .gap 2 1 57, .gap 1 0 63], [.gap 3 2 57, .gap 1 0 64]]
private def b3C10 : List (List GapTag) := [[.gap 1 0 0], [.gap 1 0 1], [.gap 1 0 2], [.gap 3 0 26], [.gap 3 0 27], [.gap 2 0 17], [.gap 3 0 33], [.gap 3 0 34, .gap 2 0 23, .gap 3 0 52], [.gap 3 0 53], [.gap 2 0 29, .gap 1 0 10], [.gap 1 0 11], [.gap 3 0 57], [.gap 3 0 58], [.gap 2 0 32, .wrap 3 1], [.gap 3 1 1], [.gap 2 0 42], [.gap 2 0 43], [.gap 2 0 44, .gap 1 0 17, .gap 3 1 8], [.gap 2 0 52, .gap 1 0 18], [.gap 3 1 14], [.gap 1 0 19], [.gap 1 0 20], [.gap 3 1 17], [.wrap 2 1, .gap 3 1 41], [.gap 2 1 1], [.gap 2 1 2], [.gap 3 1 44], [.gap 2 1 5], [.gap 2 1 6], [.gap 1 0 29], [.gap 2 1 8, .gap 1 0 33], [.wrap 3 2], [.gap 3 2 1], [.gap 2 1 19], [.gap 2 1 20], [.gap 2 1 21], [.gap 3 2 5], [.gap 2 1 22], [.gap 3 2 7, .gap 1 0 41], [.gap 3 2 14], [.gap 1 0 42], [.gap 1 0 43], [.gap 3 2 17, .gap 2 1 32], [.gap 2 1 33], [.gap 3 2 23], [.gap 1 0 48], [.gap 1 0 49], [.gap 3 2 26, .gap 2 1 37, .gap 3 2 28], [.gap 1 0 52], [.gap 2 1 45], [.gap 2 1 46], [.gap 3 2 40], [.gap 3 2 41], [.gap 2 1 48], [.gap 2 1 49], [.gap 3 2 44, .gap 1 0 59, .gap 2 1 53], [.gap 3 2 52, .gap 1 0 60]]
private def b3C11 : List (List GapTag) := [[.gap 1 0 0, .gap 3 0 23], [.gap 2 0 14], [.gap 2 0 15], [.gap 3 0 26, .gap 2 0 17, .gap 1 0 6], [.gap 3 0 31, .gap 1 0 7], [.gap 2 0 27], [.gap 2 0 28], [.gap 3 0 51], [.gap 1 0 9, .gap 2 0 30, .gap 1 0 13], [.gap 1 0 14], [.gap 1 0 15], [.gap 3 1 3], [.gap 3 1 4], [.gap 2 0 42, .gap 3 1 7], [.gap 3 1 8], [.gap 1 0 18, .gap 2 0 52], [.gap 3 1 14], [.gap 2 0 53], [.gap 2 0 54], [.gap 3 1 17], [.wrap 2 1, .gap 1 0 23], [.gap 3 1 39], [.gap 1 0 24], [.gap 1 0 25], [.gap 3 1 42], [.gap 2 1 6], [.gap 3 1 44, .gap 2 1 7, .gap 3 1 55], [.wrap 3 2], [.gap 1 0 32], [.gap 1 0 33], [.gap 3 2 3], [.gap 3 2 4], [.gap 2 1 22], [.gap 3 2 6], [.gap 2 1 23], [.gap 3 2 14], [.gap 2 1 24], [.gap 2 1 25], [.gap 3 2 17, .gap 2 1 30], [.gap 3 2 23], [.gap 2 1 32], [.gap 2 1 33], [.gap 3 2 26], [.gap 2 1 36], [.gap 2 1 37], [.gap 1 0 48, .gap 2 1 42], [.gap 3 2 36], [.gap 2 1 43], [.gap 3 2 38], [.gap 3 2 39], [.gap 1 0 53], [.gap 1 0 54], [.gap 3 2 42, .gap 1 0 55, .gap 2 1 50], [.gap 1 0 56]]

private def b5K0 : List Interval := [((1, 8), (560, 561))]
private def b5K1 : List Interval := [((1, 8), (80, 561)), ((9, 56), (112, 561)), ((9, 40), (1121, 3927)), ((17, 56), (1121, 2805)), ((17, 40), (1682, 3927)), ((25, 56), (280, 561)), ((9, 16), (2243, 3927)), ((33, 56), (1682, 2805)), ((5, 8), (2804, 3927)), ((41, 56), (2243, 2805)), ((33, 40), (3365, 3927)), ((7, 8), (560, 561))]
private def b5K2 : List Interval := [((1, 8), (80, 561)), ((65, 392), (673, 3927)), ((7, 40), (5048, 27489)), ((73, 392), (112, 561)), ((89, 392), (641, 2805)), ((13, 56), (673, 2805)), ((97, 392), (140, 561)), ((57, 200), (1121, 3927)), ((5, 16), (1234, 3927)), ((89, 280), (4487, 14025)), ((13, 40), (8975, 27489)), ((129, 392), (6731, 19635)), ((97, 280), (9536, 27489)), ((137, 392), (1402, 3927)), ((41, 112), (10097, 27489)), ((145, 392), (7292, 19635)), ((3, 8), (10658, 27489)), ((153, 392), (1121, 2805)), ((17, 40), (1682, 3927)), ((25, 56), (1763, 3927)), ((177, 392), (1795, 3927)), ((129, 280), (12902, 27489)), ((185, 392), (6731, 14025)), ((97, 200), (9536, 19635)), ((137, 280), (13463, 27489)), ((193, 392), (280, 561)), ((113, 200), (2243, 3927)), ((33, 56), (332, 561)), ((233, 392), (1682, 2805)), ((5, 8), (1763, 2805)), ((177, 280), (17390, 27489)), ((249, 392), (359, 561)), ((73, 112), (17951, 27489)), ((257, 392), (12902, 19635)), ((37, 56), (18512, 27489)), ((265, 392), (9536, 14025)), ((137, 200), (13463, 19635)), ((193, 280), (19073, 27489)), ((39, 56), (1963, 2805)), ((57, 80), (2804, 3927)), ((41, 56), (2885, 3927)), ((289, 392), (2917, 3927)), ((209, 280), (841, 1122)), ((25, 32), (3085, 3927)), ((89, 112), (21878, 27489)), ((313, 392), (2243, 2805)), ((33, 40), (2324, 2805)), ((233, 280), (23000, 27489)), ((47, 56), (2356, 2805)), ((169, 200), (3365, 3927)), ((7, 8), (3446, 3927)), ((177, 200), (3478, 3927)), ((249, 280), (24683, 27489)), ((73, 80), (17951, 19635)), ((257, 280), (25244, 27489)), ((37, 40), (3646, 3927)), ((15, 16), (25805, 27489)), ((369, 392), (18512, 19635)), ((53, 56), (26366, 27489)), ((193, 200), (19073, 19635)), ((39, 40), (26927, 27489)), ((55, 56), (560, 561))]
private def b5K3 : List Interval := [((57, 400), (80, 561)), ((457, 2744), (4600, 27489)), ((47, 280), (2356, 14025)), ((169, 1000), (32537, 192423)), ((465, 2744), (673, 3927)), ((481, 2744), (3446, 19635)), ((177, 1000), (3478, 19635)), ((489, 2744), (701, 3927)), ((257, 1400), (5048, 27489)), ((3, 16), (5161, 27489)), ((369, 1960), (18512, 98175)), ((53, 280), (36464, 192423)), ((521, 2744), (26366, 137445)), ((193, 1000), (5329, 27489)), ((153, 784), (37586, 192423)), ((537, 2744), (26927, 137445)), ((11, 56), (38147, 192423)), ((545, 2744), (112, 561)), ((89, 392), (893, 3927)), ((625, 2744), (641, 2805)), ((457, 1960), (44879, 192423)), ((641, 2744), (920, 3927)), ((185, 784), (45440, 192423)), ((649, 2744), (32537, 137445)), ((93, 392), (46001, 192423)), ((657, 2744), (673, 2805)), ((97, 392), (6812, 27489)), ((489, 1960), (140, 561)), ((57, 200), (1121, 3927)), ((313, 1000), (1234, 3927)), ((873, 2744), (893, 2805)), ((125, 392), (4487, 14025)), ((457, 1400), (8975, 27489)), ((37, 112), (9088, 27489)), ((649, 1960), (32537, 98175)), ((93, 280), (63953, 192423)), ((913, 2744), (46001, 137445)), ((657, 1960), (64514, 192423)), ((921, 2744), (23561, 70125)), ((265, 784), (65075, 192423)), ((929, 2744), (46562, 137445)), ((19, 56), (4768, 14025)), ((137, 400), (6731, 19635)), ((97, 280), (9536, 27489)), ((137, 392), (9617, 27489)), ((57, 160), (1402, 3927)), ((513, 1400), (10097, 27489)), ((145, 392), (1454, 3927)), ((1017, 2744), (7292, 19635)), ((25, 64), (10739, 27489)), ((1073, 2744), (10771, 27489)), ((89, 224), (10939, 27489)), ((313, 784), (76856, 192423)), ((17, 40), (81905, 192423)), ((167, 392), (1682, 3927)), ((25, 56), (6283, 14025)), ((457, 1000), (1795, 3927)), ((37, 80), (9088, 19635)), ((1273, 2744), (32537, 70125)), ((657, 1400), (12902, 27489)), ((53, 112), (13015, 27489)), ((929, 1960), (46562, 98175)), ((19, 40), (91442, 192423)), ((1305, 2744), (65636, 137445)), ((937, 1960), (92003, 192423)), ((1313, 2744), (13183, 27489)), ((97, 200), (9536, 19635)), ((137, 280), (13463, 27489)), ((193, 392), (13544, 27489)), ((1353, 2744), (13576, 27489)), ((969, 1960), (95369, 192423)), ((497, 1000), (48806, 98175)), ((697, 1400), (68441, 137445)), ((977, 1960), (95930, 192423)), ((1369, 2744), (280, 561)), ((113, 200), (108833, 192423)), ((793, 1400), (77978, 137445)), ((159, 280), (7966, 14025)), ((569, 1000), (2243, 3927)), ((33, 56), (332, 561)), ((1633, 2744), (16381, 27489)), ((167, 280), (115004, 192423)), ((1641, 2744), (1682, 2805)), ((657, 1000), (12902, 19635)), ((53, 80), (2603, 3927)), ((1825, 2744), (91442, 137445)), ((261, 392), (128468, 192423)), ((1833, 2744), (65636, 98175)), ((937, 1400), (92003, 137445)), ((1313, 1960), (129029, 192423)), ((263, 392), (13183, 19635)), ((377, 560), (18512, 27489)), ((265, 392), (18593, 27489)), ((1857, 2744), (18625, 27489)), ((1329, 1960), (5329, 7854)), ((137, 200), (131834, 192423)), ((1881, 2744), (13463, 19635)), ((193, 280), (13544, 19635)), ((1353, 1960), (132956, 192423)), ((271, 392), (13576, 19635)), ((969, 1400), (19073, 27489)), ((977, 1400), (19186, 27489)), ((1369, 1960), (134639, 192423)), ((713, 1000), (2804, 3927)), ((41, 56), (2885, 3927)), ((2025, 2744), (20308, 27489)), ((207, 280), (10378, 14025)), ((297, 400), (2917, 3927)), ((2049, 2744), (14666, 19635)), ((293, 392), (14698, 19635)), ((313, 400), (76856, 98175)), ((1097, 1400), (107711, 137445)), ((157, 200), (3085, 3927)), ((159, 200), (21878, 27489)), ((313, 392), (3137, 3927)), ((2193, 2744), (2243, 2805)), ((185, 224), (22720, 27489)), ((649, 784), (159323, 192423)), ((2273, 2744), (2324, 2805)), ((1633, 1960), (160445, 192423)), ((327, 392), (16381, 19635)), ((167, 200), (23000, 27489)), ((47, 56), (23081, 27489)), ((1657, 1960), (162689, 192423)), ((237, 280), (23281, 27489)), ((333, 392), (2384, 2805)), ((57, 64), (17503, 19635)), ((2449, 2744), (3506, 3927)), ((1257, 1400), (24683, 27489)), ((913, 1000), (17951, 19635)), ((257, 280), (25244, 27489)), ((37, 40), (12983, 14025)), ((1297, 1400), (127346, 137445)), ((1817, 1960), (178397, 192423)), ((2545, 2744), (2603, 2805)), ((1313, 1400), (25805, 27489)), ((377, 400), (18512, 19635)), ((53, 56), (18593, 19635)), ((1857, 1960), (182324, 192423)), ((2601, 2744), (3725, 3927)), ((153, 160), (184007, 192423)), ((375, 392), (18793, 19635)), ((537, 560), (26366, 27489)), ((969, 1000), (26647, 27489)), ((761, 784), (186812, 192423)), ((2665, 2744), (19073, 19635)), ((39, 40), (19154, 19635)), ((383, 392), (19186, 19635)), ((1369, 1400), (26927, 27489)), ((393, 400), (27008, 27489)), ((1377, 1400), (27040, 27489)), ((197, 200), (189617, 192423)), ((79, 80), (135761, 137445)), ((1937, 1960), (190178, 192423)), ((277, 280), (27208, 27489)), ((111, 112), (190739, 192423)), ((2721, 2744), (136322, 137445)), ((993, 1000), (191300, 192423)), ((199, 200), (136883, 137445)), ((279, 280), (191861, 192423)), ((391, 392), (560, 561))]
private def b5K4 : List Interval := [((713, 5000), (80, 561)), ((3201, 19208), (32089, 192423)), ((327, 1960), (16381, 98175)), ((167, 1000), (224960, 1346961)), ((3209, 19208), (4600, 27489)), ((3225, 19208), (23081, 137445)), ((1657, 9800), (32537, 192423)), ((333, 1960), (228887, 1346961)), ((3265, 19208), (2384, 14025)), ((489, 2744), (34301, 192423)), ((2449, 13720), (701, 3927)), ((257, 1400), (5048, 27489)), ((537, 2744), (5381, 27489)), ((3761, 19208), (26927, 137445)), ((89, 448), (38228, 192423)), ((3817, 19208), (38260, 192423)), ((313, 1568), (112, 561)), ((457, 2000), (641, 2805)), ((1657, 7000), (32537, 137445)), ((19, 80), (6530, 27489)), ((4569, 19208), (228887, 962115)), ((653, 2744), (320891, 1346961)), ((4577, 19208), (163811, 687225)), ((1193, 5000), (321452, 1346961)), ((655, 2744), (32818, 137445)), ((937, 3920), (46001, 192423)), ((657, 2744), (46082, 192423)), ((4601, 19208), (46114, 192423)), ((3289, 13720), (13183, 54978)), ((97, 392), (6812, 27489)), ((4793, 19208), (140, 561)), ((57, 200), (274328, 962115)), ((559, 1960), (384284, 1346961)), ((783, 2744), (1121, 3927)), ((1657, 5000), (32537, 98175)), ((4569, 13720), (228887, 687225)), ((653, 1960), (448799, 1346961)), ((6401, 19208), (320891, 962115)), ((4577, 13720), (449360, 1346961)), ((6409, 19208), (163811, 490875)), ((1833, 5488), (449921, 1346961)), ((6417, 19208), (321452, 962115)), ((131, 392), (32818, 98175)), ((937, 2800), (46001, 137445)), ((657, 1960), (64514, 192423)), ((921, 2744), (64595, 192423)), ((3313, 9800), (65075, 192423)), ((929, 2744), (9308, 27489)), ((6505, 19208), (46562, 137445)), ((1881, 5488), (461702, 1346961)), ((97, 280), (466751, 1346961)), ((951, 2744), (9536, 27489)), ((137, 392), (34333, 98175)), ((713, 2000), (480215, 1346961)), ((2497, 7000), (245156, 687225)), ((357, 1000), (1402, 3927)), ((3593, 9800), (352868, 962115)), ((719, 1960), (36016, 98175)), ((367, 1000), (10097, 27489)), ((145, 392), (5189, 14025)), ((313, 800), (75286, 192423)), ((767, 1960), (38428, 98175)), ((1097, 2800), (10771, 27489)), ((159, 400), (273206, 687225)), ((3897, 9800), (382601, 962115)), ((557, 1400), (10939, 27489)), ((559, 1400), (76856, 192423)), ((457, 1000), (1795, 3927)), ((2313, 5000), (623270, 1346961)), ((8889, 19208), (9088, 19635)), ((1273, 2744), (89279, 192423)), ((657, 1400), (12902, 27489)), ((3313, 7000), (13015, 27489)), ((9105, 19208), (9308, 19635)), ((1301, 2744), (46562, 98175)), ((153, 320), (92003, 192423)), ((537, 1120), (13183, 27489)), ((761, 1568), (93406, 192423)), ((2665, 5488), (654125, 1346961)), ((137, 280), (659174, 1346961)), ((1343, 2744), (34333, 70125)), ((197, 400), (48358, 98175)), ((3457, 7000), (13576, 27489)), ((277, 560), (67993, 137445)), ((9505, 19208), (242912, 490875)), ((4857, 9800), (95369, 192423)), ((497, 1000), (95650, 192423)), ((697, 1400), (68441, 137445)), ((977, 1960), (95930, 192423)), ((1369, 2744), (96011, 192423)), ((9585, 19208), (280, 561)), ((1657, 2800), (332, 561)), ((1167, 1960), (58456, 98175)), ((4169, 7000), (802229, 1346961)), ((11441, 19208), (16381, 27489)), ((1193, 2000), (81986, 137445)), ((4177, 7000), (82018, 137445)), ((5857, 9800), (115004, 192423)), ((67, 112), (115117, 192423)), ((8209, 13720), (411212, 687225)), ((2993, 5000), (576146, 962115)), ((599, 1000), (115285, 192423)), ((3289, 5488), (807278, 1346961)), ((11513, 19208), (576707, 962115)), ((235, 392), (1682, 2805)), ((657, 1000), (12902, 19635)), ((4657, 7000), (91442, 137445)), ((373, 560), (18311, 27489)), ((12801, 19208), (641222, 962115)), ((1829, 2744), (898160, 1346961)), ((12809, 19208), (458336, 687225)), ((6537, 9800), (641783, 962115)), ((9153, 13720), (233936, 350625)), ((2617, 3920), (128468, 192423)), ((937, 1400), (901526, 1346961)), ((12857, 19208), (92003, 137445)), ((1313, 1960), (92084, 137445)), ((537, 800), (904331, 1346961)), ((4713, 7000), (18512, 27489)), ((217, 320), (93206, 137445)), ((1861, 2744), (93238, 137445)), ((137, 200), (131834, 192423)), ((1881, 2744), (18845, 27489)), ((13169, 19208), (13463, 19635)), ((313, 448), (96043, 137445)), ((13425, 19208), (19214, 27489)), ((6857, 9800), (134639, 192423)), ((559, 784), (960431, 1346961)), ((13697, 19208), (686102, 962115)), ((4993, 7000), (960992, 1346961)), ((999, 1400), (50041, 70125)), ((3569, 5000), (961553, 1346961)), ((1959, 2744), (2804, 3927)), ((2057, 2800), (2885, 3927)), ((14177, 19208), (142045, 192423)), ((1447, 1960), (72481, 98175)), ((5169, 7000), (994652, 1346961)), ((14185, 19208), (20308, 27489)), ((5177, 7000), (101653, 137445)), ((14209, 19208), (20336, 27489)), ((3713, 5000), (1000262, 1346961)), ((14265, 19208), (2917, 3927)), ((2049, 2744), (20528, 27489)), ((14345, 19208), (14666, 19635)), ((10257, 13720), (1006994, 1346961)), ((14361, 19208), (20555, 27489)), ((1497, 2000), (14698, 19635)), ((15033, 19208), (150628, 192423)), ((1097, 1400), (107711, 137445)), ((157, 200), (1057484, 1346961)), ((5497, 7000), (539681, 687225)), ((7697, 9800), (755666, 962115)), ((10777, 13720), (1058045, 1346961)), ((15089, 19208), (3085, 3927)), ((159, 200), (1070948, 1346961)), ((1559, 1960), (78091, 98175)), ((5569, 7000), (21878, 27489)), ((3993, 5000), (3137, 3927)), ((15353, 19208), (153826, 192423)), ((1567, 1960), (2243, 2805)), ((1657, 2000), (2324, 2805)), ((11433, 13720), (1122560, 1346961)), ((2287, 2744), (114556, 137445)), ((1167, 1400), (58456, 70125)), ((4169, 5000), (160445, 192423)), ((327, 392), (160526, 192423)), ((11457, 13720), (1124804, 1346961)), ((2293, 2744), (16409, 19635)), ((1657, 1960), (162689, 192423)), ((8297, 9800), (814571, 962115)), ((11617, 13720), (1140512, 1346961)), ((16265, 19208), (16628, 19635)), ((333, 392), (116768, 137445)), ((4457, 5000), (17503, 19635)), ((357, 400), (171746, 192423)), ((12249, 13720), (3506, 3927)), ((1257, 1400), (24683, 27489)), ((17537, 19208), (175705, 192423)), ((1433, 1568), (175873, 192423)), ((5017, 5488), (1231394, 1346961)), ((257, 280), (1236443, 1346961)), ((2519, 2744), (25244, 27489)), ((957, 1000), (1289177, 1346961)), ((959, 1000), (26366, 27489)), ((9497, 9800), (932381, 962115)), ((1357, 1400), (26647, 27489)), ((313, 320), (188215, 192423)), ((2685, 2744), (19214, 19635)), ((9657, 9800), (189617, 192423)), ((6913, 7000), (135761, 137445)), ((277, 280), (97133, 98175)), ((9697, 9800), (952016, 962115)), ((13577, 13720), (1332935, 1346961)), ((19009, 19208), (19433, 19635)), ((2777, 2800), (136322, 137445)), ((2727, 2744), (136603, 137445)), ((3897, 3920), (191300, 192423)), ((6969, 7000), (191581, 192423)), ((5465, 5488), (1341350, 1346961)), ((19129, 19208), (136883, 137445)), ((1993, 2000), (136964, 137445)), ((2735, 2744), (136996, 137445)), ((997, 1000), (191861, 192423)), ((399, 400), (191942, 192423)), ((9777, 9800), (191974, 192423)), ((1397, 1400), (1344155, 1346961)), ((559, 560), (560, 561))]
private def b5K5 : List Interval := [((559, 3920), (80, 561)), ((22409, 134456), (224512, 1346961)), ((2287, 13720), (114556, 687225)), ((1167, 7000), (1571921, 9428727)), ((4169, 25000), (32089, 192423)), ((22433, 134456), (160526, 962115)), ((11457, 68600), (224960, 1346961)), ((2293, 13720), (1575848, 9428727)), ((22473, 134456), (16409, 98175)), ((1657, 9800), (32537, 192423)), ((24001, 134456), (701, 3927)), ((257, 1400), (1236443, 6734805)), ((2519, 13720), (1731245, 9428727)), ((3527, 19208), (5048, 27489)), ((537, 2744), (19214, 98175)), ((2727, 13720), (136603, 687225)), ((3897, 19600), (38260, 192423)), ((559, 2800), (112, 561)), ((5713, 25000), (641, 2805)), ((1657, 7000), (32537, 137445)), ((537, 2240), (230651, 962115)), ((4605, 19208), (230683, 962115)), ((4857, 19600), (6812, 27489)), ((4793, 19208), (48017, 192423)), ((33553, 134456), (140, 561)), ((11657, 35000), (228887, 687225)), ((32009, 96040), (1603337, 4810575)), ((4573, 13720), (3142721, 9428727)), ((44817, 134456), (2245121, 6734805)), ((32017, 96040), (3143282, 9428727)), ((44825, 134456), (1145561, 3436125)), ((12809, 38416), (3143843, 9428727)), ((6537, 19600), (320891, 962115)), ((12857, 38416), (3155624, 9428727)), ((921, 2744), (230683, 687225)), ((8569, 25000), (461702, 1346961)), ((2497, 7000), (480496, 1346961)), ((48001, 134456), (1402, 3927)), ((1959, 5000), (3694184, 9428727)), ((52681, 134456), (10771, 27489)), ((53449, 134456), (535474, 1346961)), ((557, 1400), (3751406, 9428727)), ((19497, 49000), (1914131, 4810575)), ((27297, 68600), (2679896, 6734805)), ((38217, 96040), (3751967, 9428727)), ((53505, 134456), (10939, 27489)), ((5479, 13720), (274441, 687225)), ((1997, 5000), (76856, 192423)), ((5017, 10976), (1795, 3927)), ((959, 2000), (4521098, 9428727)), ((23497, 49000), (2306831, 4810575)), ((3357, 7000), (13183, 27489)), ((3457, 7000), (13576, 27489)), ((17313, 35000), (4664153, 9428727)), ((66513, 134456), (67993, 137445)), ((9505, 19208), (666548, 1346961)), ((3897, 7840), (95650, 192423)), ((5465, 10976), (670675, 1346961)), ((997, 2000), (244708, 490875)), ((1397, 2800), (342883, 687225)), ((2959, 5000), (332, 561)), ((80593, 134456), (576707, 962115)), ((89633, 134456), (4489682, 6734805)), ((12805, 19208), (6286004, 9428727)), ((89641, 134456), (3207236, 4810575)), ((45737, 68600), (4490243, 6734805)), ((64033, 96040), (1636436, 2454375)), ((18297, 27440), (898160, 1346961)), ((6537, 9800), (6289370, 9428727)), ((89689, 134456), (641783, 962115)), ((9153, 13720), (641864, 962115)), ((32713, 49000), (128468, 192423)), ((937, 1400), (901526, 1346961)), ((12857, 19208), (128801, 192423)), ((90001, 134456), (92003, 137445)), ((32993, 49000), (6348836, 9428727)), ((6599, 9800), (330541, 490875)), ((3367, 5000), (6349397, 9428727)), ((12935, 19208), (18512, 27489)), ((2713, 4000), (130511, 192423)), ((9497, 14000), (93238, 137445)), ((24457, 35000), (96043, 137445)), ((1957, 2800), (941438, 1346961)), ((67129, 96040), (19214, 27489)), ((6857, 9800), (134639, 192423)), ((25713, 35000), (2885, 3927)), ((14209, 19208), (996416, 1346961)), ((71049, 96040), (20336, 27489)), ((2329, 3136), (1000343, 1346961)), ((99857, 134456), (1000375, 1346961)), ((8153, 10976), (2917, 3927)), ((10457, 14000), (14666, 19635)), ((18713, 25000), (1008229, 1346961)), ((71889, 96040), (288073, 384846)), ((15657, 19600), (3137, 3927)), ((10967, 13720), (549331, 687225)), ((3997, 5000), (153826, 192423)), ((1599, 2000), (769211, 962115)), ((39177, 49000), (769243, 962115)), ((20713, 25000), (2324, 2805)), ((80033, 96040), (7857365, 9428727)), ((16007, 19208), (801781, 962115)), ((8167, 9800), (409081, 490875)), ((4167, 5000), (1122560, 1346961)), ((2287, 2744), (1122641, 1346961)), ((80057, 96040), (7859609, 9428727)), ((2293, 2744), (803993, 962115)), ((22313, 25000), (171746, 192423)), ((120041, 134456), (3506, 3927)), ((1257, 1400), (6047018, 6734805)), ((12319, 13720), (8466050, 9428727)), ((17247, 19208), (314833, 350625)), ((65657, 68600), (1289177, 1346961)), ((5263, 5488), (9042197, 9428727)), ((128945, 134456), (6458792, 6734805)), ((9399, 9800), (470791, 490875)), ((33569, 35000), (9043319, 9428727)), ((18423, 19208), (26366, 27489)), ((1957, 2000), (941438, 962115)), ((6957, 7000), (9370943, 9428727)), ((68457, 68600), (1344155, 1346961))]
private def b5K6 : List Interval := [((156865, 941192), (1571473, 9428727)), ((16007, 96040), (801781, 4810575)), ((8167, 49000), (11000648, 66001089)), ((4167, 25000), (224512, 1346961)), ((156889, 941192), (1122641, 6734805)), ((80057, 480200), (1571921, 9428727)), ((24001, 134456), (240440, 1346961)), ((168009, 941192), (701, 3927)), ((23497, 98000), (230683, 962115)), ((224089, 672280), (11224487, 33674025)), ((32013, 96040), (22000175, 66001089)), ((313729, 941192), (15714731, 47143635)), ((224097, 672280), (22000736, 66001089)), ((313737, 941192), (8017811, 24052875)), ((89641, 268912), (22001297, 66001089)), ((45737, 137200), (2245121, 6734805)), ((89689, 268912), (22013078, 66001089)), ((8367, 25000), (3155624, 9428727)), ((451369, 941192), (13183, 27489)), ((16239, 27440), (332, 561)), ((627457, 941192), (31428902, 47143635)), ((89637, 134456), (44000912, 66001089)), ((627465, 941192), (22449536, 33674025)), ((320137, 480200), (31429463, 47143635)), ((448193, 672280), (11453936, 17180625)), ((128057, 192080), (6286004, 9428727)), ((16959, 25000), (6396073, 9428727)), ((456049, 672280), (1827457, 2693922)), ((122313, 175000), (941438, 1346961)), ((657865, 941192), (19214, 27489)), ((94079, 134456), (1717333, 2454375)), ((696281, 941192), (20336, 27489)), ((130713, 175000), (14666, 19635)), ((11737, 15680), (5041226, 6734805)), ((100645, 134456), (5041258, 6734805)), ((560233, 672280), (55001000, 66001089)), ((112047, 134456), (5612356, 6734805)), ((57167, 68600), (2863456, 3436125)), ((29167, 35000), (7857365, 9428727)), ((560257, 672280), (55003244, 66001089))]
private def b5K7 : List Interval := [((1098057, 6588344), (11000200, 66001089)), ((112047, 672280), (5612356, 33674025)), ((57167, 343000), (77001737, 462007623)), ((29167, 175000), (1571473, 9428727)), ((560257, 3361400), (11000648, 66001089)), ((1568649, 4705960), (78572537, 235718175)), ((224093, 672280), (154002353, 462007623)), ((2196113, 6588344), (110002001, 330005445)), ((1568657, 4705960), (154002914, 462007623)), ((2196121, 6588344), (56123561, 168370125)), ((627465, 1882384), (154003475, 462007623)), ((320137, 960400), (15714731, 47143635)), ((4392225, 6588344), (220003442, 330005445)), ((627461, 941192), (308005268, 462007623)), ((4392233, 6588344), (157145636, 235718175)), ((2240937, 3361400), (220004003, 330005445)), ((3137313, 4705960), (80176436, 120264375)), ((896377, 1344560), (44000912, 66001089)), ((696281, 941192), (6975245, 9428727)), ((4873969, 6588344), (20336, 27489)), ((3921633, 4705960), (385006445, 462007623)), ((784327, 941192), (39286381, 47143635)), ((400167, 480200), (20044081, 24052875)), ((204167, 245000), (55001000, 66001089)), ((3921657, 4705960), (385008689, 462007623))]
private def b5K8 : List Interval := [((7686401, 46118408), (77001289, 462007623)), ((784327, 4705960), (39286381, 235718175)), ((400167, 2401000), (539009360, 3234053361)), ((204167, 1225000), (11000200, 66001089)), ((3921657, 23529800), (77001737, 462007623)), ((10980569, 32941720), (550008887, 1650027225)), ((1568653, 4705960), (1078017599, 3234053361)), ((15372801, 46118408), (770012891, 2310038115)), ((10980577, 32941720), (1078018160, 3234053361)), ((15372809, 46118408), (392863811, 1178590875)), ((4392233, 13176688), (1078018721, 3234053361)), ((2240937, 6722800), (110002001, 330005445)), ((30745601, 46118408), (1540025222, 2310038115)), ((4392229, 6588344), (2156035760, 3234053361)), ((30745609, 46118408), (1100018336, 1650027225)), ((15686537, 23529800), (1540025783, 2310038115)), ((21961153, 32941720), (561233936, 841850625)), ((6274617, 9411920), (308005268, 462007623)), ((27451433, 32941720), (2695044560, 3234053361)), ((5490287, 6588344), (275004556, 330005445)), ((2801167, 3361400), (140308456, 168370125)), ((1429167, 1715000), (385006445, 462007623))]
private def b5C0 : List (List GapTag) := [[.gap 1 0 0], [.wrap 7 1], [.wrap 5 1], [.wrap 7 2], [.wrap 5 2], [.wrap 7 3], [.wrap 2 1], [.wrap 7 4], [.wrap 5 3], [.wrap 7 5], [.wrap 5 4], [.wrap 7 6], [.gap 1 0 1]]
private def b5C1 : List (List GapTag) := [[.gap 1 0 0], [.gap 1 0 1, .gap 5 0 10, .gap 7 1 1], [.gap 5 0 11], [.gap 7 1 3], [.gap 1 0 2, .gap 7 1 7], [.gap 5 1 1], [.gap 5 1 2, .gap 7 1 9], [.gap 2 0 6, .gap 5 1 4], [.gap 1 0 3, .gap 2 0 8], [.gap 5 1 7], [.gap 5 1 8], [.gap 7 2 3], [.gap 5 1 9], [.gap 7 2 5], [.gap 2 0 9], [.gap 7 2 7], [.gap 5 1 11], [.gap 7 2 9], [.gap 1 0 4], [.gap 1 0 5], [.gap 7 3 1], [.gap 5 2 3], [.gap 7 3 3], [.gap 5 2 4], [.gap 5 2 5], [.gap 7 3 5], [.gap 1 0 6, .gap 5 2 10], [.gap 1 0 7], [.gap 7 4 1], [.gap 1 0 8], [.gap 5 3 1], [.gap 7 4 5], [.gap 5 3 2, .gap 2 1 3], [.gap 7 4 7], [.gap 5 3 3], [.gap 7 4 9], [.gap 5 3 4], [.gap 5 3 5], [.gap 7 4 11], [.gap 2 1 4], [.gap 1 0 9], [.gap 7 5 1], [.gap 5 3 9], [.gap 2 1 6], [.gap 2 1 7], [.gap 7 5 7], [.gap 1 0 10], [.gap 5 4 1], [.gap 7 5 11], [.gap 5 4 2], [.gap 1 0 11], [.gap 7 6 1, .gap 5 4 4], [.gap 5 4 5], [.gap 7 6 3, .gap 2 1 10], [.gap 5 4 7], [.gap 7 6 5, .gap 5 4 8], [.gap 2 1 11], [.gap 7 6 7], [.gap 5 4 9], [.gap 7 6 9, .gap 5 4 10], [.gap 5 4 11], [.gap 7 6 11], [.gap 1 0 12]]
private def b5C2 : List (List GapTag) := [[.gap 1 0 0, .gap 2 0 7], [.gap 1 0 1, .gap 7 1 1], [.gap 5 0 48], [.gap 5 0 49], [.gap 7 1 3], [.gap 7 1 4], [.gap 5 0 51], [.gap 7 1 6], [.gap 7 1 7], [.gap 7 1 8], [.gap 5 0 57], [.gap 5 0 58], [.gap 7 1 11], [.gap 5 0 59], [.gap 2 0 17], [.gap 7 1 15], [.gap 5 0 61], [.gap 7 1 17], [.gap 1 0 4], [.gap 7 1 28], [.gap 5 1 1], [.gap 7 1 31], [.gap 7 1 32], [.gap 7 1 33], [.gap 5 1 3], [.gap 7 1 35], [.gap 1 0 6], [.gap 7 1 41, .gap 5 1 6], [.gap 1 0 7], [.gap 1 0 8, .gap 5 1 26], [.gap 7 2 4], [.gap 5 1 28], [.gap 1 0 10, .gap 7 2 7], [.gap 7 2 8], [.gap 5 1 33], [.gap 5 1 34], [.gap 7 2 11], [.gap 5 1 35], [.gap 7 2 13], [.gap 5 1 36, .gap 2 0 35], [.gap 7 2 15], [.gap 5 1 38], [.gap 2 0 36], [.gap 1 0 12], [.gap 1 0 13], [.gap 7 2 20, .gap 2 0 39], [.gap 7 2 26], [.gap 1 0 15], [.gap 7 2 28], [.gap 1 0 16, .gap 2 0 43], [.gap 7 2 41], [.gap 5 1 59, .gap 2 0 44], [.gap 2 0 45], [.gap 7 2 45, .gap 1 0 18], [.gap 7 2 61], [.gap 1 0 19], [.gap 5 2 6, .gap 2 0 53, .gap 5 2 7], [.gap 5 2 8], [.gap 7 3 6], [.gap 5 2 10, .gap 7 3 7], [.gap 7 3 8], [.gap 5 2 15], [.gap 5 2 16], [.gap 7 3 11], [.gap 5 2 17], [.gap 7 3 13], [.gap 2 0 59, .gap 1 0 23], [.gap 1 0 24], [.gap 1 0 25], [.gap 7 3 20], [.gap 5 2 22], [.gap 7 3 22, .gap 5 2 23], [.gap 5 2 24], [.gap 5 2 25], [.gap 7 3 25], [.gap 1 0 26], [.gap 7 3 59], [.gap 5 2 48], [.gap 5 2 49], [.gap 1 0 27], [.gap 7 4 1], [.gap 5 2 61], [.gap 7 4 3], [.gap 1 0 29, .gap 2 1 7, .gap 1 0 32, .gap 5 3 7], [.gap 5 3 8], [.gap 7 4 32, .gap 5 3 10, .gap 7 4 33], [.gap 5 3 11], [.gap 7 4 35], [.gap 5 3 12], [.gap 5 3 13], [.gap 7 4 38], [.gap 2 1 12], [.gap 1 0 35], [.gap 7 4 41], [.gap 5 3 17], [.gap 2 1 14, .gap 1 0 36], [.gap 7 4 45], [.gap 1 0 37], [.gap 5 3 20], [.gap 7 4 48], [.gap 5 3 21], [.gap 1 0 38, .gap 5 3 23, .gap 7 4 51], [.gap 5 3 25], [.gap 7 4 53, .gap 5 3 26], [.gap 1 0 40], [.gap 7 5 1], [.gap 5 3 38], [.gap 2 1 23], [.gap 7 5 4], [.gap 5 3 41], [.gap 7 5 6, .gap 2 1 26], [.gap 5 3 54], [.gap 5 3 55], [.gap 7 5 26], [.gap 1 0 45], [.gap 7 5 28], [.gap 1 0 46, .gap 2 1 32], [.gap 2 1 33], [.gap 7 5 45], [.gap 5 4 1], [.gap 7 5 48], [.gap 5 4 2], [.gap 1 0 48], [.gap 7 5 51, .gap 5 4 4], [.gap 7 5 55], [.gap 2 1 38, .gap 5 4 6], [.gap 5 4 7, .gap 1 0 50, .gap 2 1 43], [.gap 7 6 6], [.gap 7 6 7], [.gap 1 0 53, .gap 5 4 26], [.gap 1 0 54], [.gap 1 0 55], [.gap 5 4 30], [.gap 5 4 31], [.gap 7 6 25], [.gap 5 4 32, .gap 7 6 26], [.gap 1 0 57, .gap 2 1 51], [.gap 1 0 58], [.gap 5 4 41], [.gap 7 6 31], [.gap 7 6 32, .gap 2 1 53], [.gap 7 6 38], [.gap 2 1 54], [.gap 1 0 59, .gap 2 1 56, .gap 5 4 49], [.gap 2 1 57], [.gap 7 6 45], [.gap 1 0 60], [.gap 5 4 51, .gap 7 6 48], [.gap 5 4 52], [.gap 1 0 61, .gap 2 1 59], [.gap 7 6 51], [.gap 5 4 55], [.gap 7 6 53], [.gap 5 4 57], [.gap 7 6 55], [.gap 2 1 61], [.gap 7 6 57], [.gap 5 4 59], [.gap 7 6 59], [.gap 5 4 61], [.gap 7 6 61], [.gap 1 0 62]]
private def b5C3 : List (List GapTag) := [[.gap 1 0 0, .gap 5 0 103], [.gap 1 0 1, .gap 7 1 1], [.gap 5 0 120], [.gap 5 0 121], [.gap 7 1 4], [.gap 7 1 5], [.gap 5 0 123], [.gap 7 1 9, .gap 5 0 125], [.gap 7 1 12], [.gap 5 0 126, .gap 1 0 7], [.gap 7 1 27], [.gap 1 0 8], [.gap 7 1 29, .gap 2 0 49, .gap 5 0 147, .gap 1 0 15], [.gap 7 1 48], [.gap 7 1 49], [.gap 7 1 50], [.gap 7 1 51], [.wrap 5 1], [.gap 7 1 83], [.gap 5 1 9], [.gap 7 1 85], [.gap 5 1 12], [.gap 7 1 87], [.gap 5 1 13], [.gap 7 1 90], [.gap 2 0 64], [.gap 1 0 25], [.gap 7 1 93], [.gap 5 1 17], [.gap 2 0 66, .gap 1 0 26], [.gap 1 0 27, .gap 7 1 108], [.gap 1 0 28], [.gap 5 1 54], [.gap 7 1 160], [.gap 1 0 29, .gap 2 0 83, .gap 5 1 83], [.gap 5 1 84, .gap 7 2 33, .gap 5 1 85], [.gap 5 1 86], [.gap 7 2 36], [.gap 5 1 87], [.gap 7 2 38], [.gap 7 2 39], [.gap 7 2 40], [.gap 5 1 90], [.gap 2 0 88], [.gap 1 0 37], [.gap 1 0 38], [.gap 7 2 45, .gap 1 0 39, .gap 5 1 98], [.gap 1 0 40], [.gap 7 2 48], [.gap 7 2 49, .gap 5 1 103, .gap 2 0 96], [.gap 7 2 53], [.gap 7 2 54], [.gap 1 0 44], [.gap 5 1 110], [.gap 7 2 71], [.gap 5 1 112], [.gap 1 0 46, .gap 5 1 119], [.gap 5 1 120], [.gap 5 1 121], [.gap 1 0 47], [.gap 5 1 126, .gap 2 0 110], [.gap 5 1 141], [.gap 2 0 111], [.gap 1 0 51, .gap 2 0 113], [.gap 5 1 153], [.gap 5 1 154], [.gap 7 2 113], [.gap 1 0 53, .gap 2 0 126, .gap 7 3 0, .gap 1 0 56], [.gap 5 2 29], [.gap 7 3 25], [.gap 1 0 58], [.gap 7 3 27, .gap 1 0 59], [.gap 7 3 29], [.gap 7 3 30], [.gap 5 2 48], [.gap 5 2 49], [.gap 1 0 65, .gap 5 2 51], [.gap 1 0 66, .gap 2 0 144], [.gap 2 0 145], [.gap 7 3 53], [.gap 7 3 54], [.gap 5 2 56, .gap 1 0 68, .gap 2 0 151], [.gap 7 3 56], [.gap 5 2 60], [.gap 7 3 58], [.gap 7 3 59], [.gap 1 0 71], [.gap 7 3 66], [.gap 1 0 73], [.gap 1 0 74], [.gap 7 3 69], [.wrap 2 1, .wrap 7 4], [.gap 7 4 1, .gap 5 2 147], [.gap 5 2 148], [.gap 7 4 4], [.gap 5 2 149], [.gap 5 2 150], [.gap 5 2 151, .gap 7 4 8], [.gap 7 4 9], [.gap 5 2 156], [.gap 5 2 157], [.gap 5 2 158], [.gap 2 1 17], [.gap 7 4 15], [.gap 5 2 160], [.gap 1 0 83], [.gap 7 4 83], [.gap 5 3 33], [.gap 7 4 85], [.gap 5 3 36], [.gap 7 4 87], [.gap 5 3 37], [.gap 5 3 38], [.gap 5 3 39], [.gap 1 0 87, .gap 2 1 39, .gap 1 0 88], [.gap 7 4 96], [.gap 1 0 89], [.gap 5 3 45], [.gap 7 4 103], [.gap 1 0 92, .gap 2 1 45], [.gap 5 3 50], [.gap 7 4 110, .gap 1 0 95], [.gap 1 0 96], [.gap 7 4 115], [.gap 7 4 116, .gap 2 1 49, .gap 7 4 126], [.gap 7 4 127], [.gap 7 4 128], [.gap 1 0 103, .gap 2 1 54], [.gap 7 4 156], [.gap 5 3 76], [.gap 7 4 158], [.gap 5 3 78], [.gap 7 4 160], [.wrap 7 5], [.gap 7 5 1], [.gap 5 3 99], [.gap 5 3 100], [.gap 7 5 4], [.gap 5 3 101], [.gap 7 5 7], [.gap 2 1 66, .gap 5 3 103], [.gap 7 5 17], [.gap 1 0 108], [.gap 7 5 19], [.gap 5 3 105], [.gap 7 5 21], [.gap 7 5 22, .gap 2 1 71], [.gap 1 0 110, .gap 5 3 129, .gap 7 5 65], [.gap 7 5 66], [.gap 1 0 112], [.gap 7 5 71], [.gap 5 3 133], [.gap 5 3 134], [.gap 7 5 74], [.gap 1 0 113], [.gap 7 5 76, .gap 5 3 147], [.gap 5 3 148], [.gap 1 0 114, .gap 5 3 157], [.gap 7 5 80], [.gap 5 3 160], [.wrap 5 4], [.gap 5 4 1], [.gap 7 5 120], [.gap 5 4 2], [.gap 5 4 3], [.gap 1 0 120], [.gap 7 5 123], [.gap 7 5 124, .gap 5 4 6, .gap 7 5 125], [.gap 7 5 126, .gap 1 0 123], [.gap 1 0 124, .gap 5 4 20], [.gap 5 4 21], [.gap 7 5 134], [.gap 7 5 135, .gap 1 0 125], [.gap 5 4 27, .gap 2 1 103, .gap 1 0 126, .gap 5 4 56], [.gap 5 4 57], [.gap 7 6 27], [.gap 1 0 128], [.gap 1 0 129, .gap 7 6 50], [.gap 7 6 51], [.gap 2 1 118], [.gap 7 6 53], [.gap 7 6 54], [.gap 1 0 131, .gap 2 1 126, .gap 7 6 83, .gap 2 1 129, .gap 7 6 101, .gap 5 4 112], [.gap 7 6 103], [.gap 1 0 143, .gap 5 4 123], [.gap 5 4 124], [.gap 2 1 136, .gap 5 4 126], [.gap 7 6 125], [.gap 7 6 126, .gap 1 0 151, .gap 7 6 128], [.gap 7 6 129], [.gap 5 4 136, .gap 1 0 154], [.gap 5 4 138], [.gap 5 4 139], [.gap 7 6 134], [.gap 5 4 140, .gap 7 6 136], [.gap 5 4 143, .gap 7 6 141], [.gap 2 1 153], [.gap 7 6 143], [.gap 2 1 156], [.gap 7 6 145], [.gap 5 4 149], [.gap 7 6 147], [.gap 5 4 151], [.gap 7 6 149], [.gap 7 6 150], [.gap 5 4 154], [.gap 7 6 152], [.gap 1 0 161]]
private def b5C4 : List (List GapTag) := [[.gap 1 0 0, .gap 2 0 32], [.gap 1 0 1, .gap 7 1 1], [.gap 5 0 162], [.gap 5 0 163], [.gap 7 1 4, .gap 5 0 164], [.gap 7 1 5], [.gap 5 0 166], [.gap 7 1 7], [.gap 7 1 8], [.gap 5 0 168], [.gap 7 1 12, .gap 5 0 173, .gap 7 1 30], [.gap 1 0 11], [.gap 5 0 181], [.gap 7 1 33], [.gap 1 0 12], [.gap 7 1 60, .gap 5 0 195], [.gap 2 0 64], [.gap 7 1 63], [.wrap 5 1], [.gap 1 0 18], [.gap 5 1 12, .gap 2 0 76], [.gap 5 1 15], [.gap 7 1 121, .gap 1 0 29, .gap 2 0 85], [.gap 1 0 30], [.gap 7 1 143], [.gap 2 0 91, .gap 1 0 34, .gap 7 2 34], [.gap 7 2 35], [.gap 5 1 109], [.gap 7 2 37], [.gap 5 1 110], [.gap 7 2 39], [.gap 7 2 40], [.gap 7 2 41, .gap 5 1 113], [.gap 5 1 114, .gap 2 0 114, .gap 7 2 49], [.gap 7 2 50, .gap 2 0 117, .gap 1 0 45], [.gap 5 1 121, .gap 2 0 119, .gap 1 0 49, .gap 5 1 131], [.gap 7 2 67, .gap 5 1 147, .gap 1 0 54], [.gap 7 2 87, .gap 1 0 55, .gap 7 2 90], [.gap 7 2 91, .gap 1 0 60, .gap 5 1 182, .gap 7 2 140], [.gap 7 2 141], [.gap 1 0 63, .gap 7 2 147], [.gap 2 0 155, .gap 1 0 65], [.gap 7 2 150], [.gap 5 1 192], [.gap 5 1 193], [.gap 7 2 153], [.gap 2 0 157, .gap 7 2 155], [.gap 5 1 202], [.gap 1 0 67, .gap 2 0 179], [.gap 5 2 34, .gap 2 0 182, .gap 5 2 63], [.gap 7 3 54], [.gap 5 2 65], [.gap 1 0 77, .gap 5 2 67, .gap 7 3 67], [.gap 5 2 72], [.gap 7 3 69], [.gap 1 0 84], [.gap 7 3 71, .gap 2 0 194, .gap 1 0 86, .gap 2 0 196], [.gap 7 3 77], [.gap 2 0 199, .gap 5 2 81], [.gap 7 3 81], [.gap 7 3 82, .gap 1 0 91, .gap 5 2 183], [.gap 1 0 92, .gap 2 1 12, .gap 7 4 12, .gap 5 2 202, .gap 7 4 13], [.gap 7 4 14, .gap 1 0 105, .gap 2 1 34, .gap 7 4 106, .gap 5 3 35, .gap 7 4 108], [.gap 5 3 37], [.gap 7 4 110], [.gap 5 3 38], [.gap 5 3 39], [.gap 5 3 40], [.gap 7 4 114], [.gap 7 4 115], [.gap 1 0 112], [.gap 5 3 46], [.gap 1 0 114], [.gap 1 0 115], [.gap 7 4 123], [.gap 7 4 124, .gap 2 1 49, .gap 5 3 55, .gap 7 4 127, .gap 5 3 56], [.gap 7 4 130], [.gap 5 3 58], [.gap 7 4 132], [.gap 1 0 119, .gap 2 1 53], [.gap 7 4 146], [.gap 1 0 121, .gap 2 1 60, .gap 7 4 173], [.gap 5 3 83], [.gap 7 4 175], [.gap 1 0 126], [.gap 1 0 127, .gap 2 1 67, .gap 7 5 0], [.gap 7 5 1, .gap 5 3 124, .gap 1 0 139], [.gap 7 5 10], [.gap 2 1 77], [.gap 7 5 15], [.gap 7 5 16], [.gap 5 3 133], [.gap 7 5 18, .gap 5 3 140], [.gap 5 3 141], [.gap 7 5 29, .gap 2 1 91, .gap 7 5 91], [.gap 7 5 92], [.gap 5 3 202], [.gap 5 3 203], [.gap 5 3 204], [.gap 7 5 97, .wrap 5 4], [.gap 5 4 1], [.gap 7 5 162], [.gap 5 4 2], [.gap 5 4 3], [.gap 1 0 162], [.gap 7 5 166], [.gap 7 5 167, .gap 5 4 6, .gap 7 5 168, .gap 5 4 9], [.gap 7 5 173, .gap 5 4 17, .gap 7 5 182, .gap 1 0 173, .gap 7 6 29, .gap 5 4 68], [.gap 7 6 30], [.gap 1 0 176], [.gap 5 4 80], [.gap 7 6 33], [.gap 5 4 81, .gap 1 0 177, .gap 5 4 91, .gap 1 0 182, .gap 7 6 126], [.gap 7 6 127], [.gap 7 6 128], [.gap 5 4 155], [.gap 5 4 156], [.gap 7 6 132], [.gap 1 0 184, .gap 2 1 182], [.gap 7 6 173, .gap 5 4 182, .gap 7 6 182], [.gap 7 6 183, .gap 5 4 186, .gap 7 6 186, .gap 5 4 188, .gap 7 6 188], [.gap 7 6 189, .gap 1 0 207]]
private def b5C5 : List (List GapTag) := [[.gap 1 0 0, .gap 2 0 25, .gap 7 1 1], [.gap 5 0 101], [.gap 5 0 102], [.gap 7 1 4], [.gap 7 1 5], [.gap 5 0 105], [.gap 1 0 4, .gap 5 0 106, .gap 7 1 10, .gap 5 0 107, .gap 1 0 10], [.gap 7 1 24], [.gap 2 0 38, .gap 7 1 38, .gap 5 0 120, .gap 2 0 46, .wrap 5 1, .gap 7 1 62, .gap 2 0 49, .gap 5 1 15, .gap 2 0 50], [.gap 1 0 22, .gap 2 0 56, .gap 5 1 22, .gap 1 0 25, .gap 5 1 62], [.gap 5 1 63], [.gap 7 2 28], [.gap 5 1 64], [.gap 7 2 30], [.gap 7 2 31], [.gap 7 2 32], [.gap 7 2 33], [.gap 7 2 34, .gap 1 0 33, .gap 5 1 77], [.gap 7 2 36, .gap 1 0 35, .gap 2 0 81, .gap 1 0 36, .gap 2 0 85, .gap 1 0 38, .gap 2 0 94, .gap 1 0 48, .gap 2 0 112, .gap 7 3 36, .gap 5 2 41, .gap 7 3 37], [.gap 1 0 52, .gap 2 0 119, .gap 5 2 52, .gap 7 3 52, .gap 1 0 60, .gap 2 1 12], [.gap 1 0 61, .gap 7 4 15, .gap 1 0 62, .gap 7 4 62], [.gap 5 3 28], [.gap 7 4 64], [.gap 5 3 29], [.gap 5 3 30], [.gap 5 3 31], [.gap 7 4 68, .gap 5 3 33, .gap 2 1 33, .gap 5 3 35, .gap 2 1 35, .gap 1 0 75, .gap 5 3 38], [.gap 5 3 39], [.gap 7 4 94, .gap 1 0 81, .gap 7 4 107], [.gap 7 4 108], [.gap 1 0 84, .gap 2 1 47, .gap 7 4 111], [.gap 7 4 112, .gap 1 0 85, .gap 2 1 49, .gap 7 5 10], [.gap 2 1 52, .gap 5 3 85], [.gap 1 0 92, .gap 2 1 56], [.gap 5 3 89], [.gap 7 5 22, .gap 1 0 94, .gap 2 1 61, .wrap 5 4, .gap 2 1 62, .gap 5 4 1], [.gap 7 5 101], [.gap 5 4 2], [.gap 5 4 3], [.gap 1 0 101, .gap 5 4 4, .gap 7 5 105], [.gap 7 5 106, .gap 1 0 106, .gap 7 5 107, .gap 1 0 107, .gap 2 1 94, .gap 1 0 112, .gap 2 1 112, .gap 1 0 119, .gap 2 1 119, .gap 5 4 119, .gap 1 0 121]]
private def b5C6 : List (List GapTag) := [[.gap 1 0 0, .gap 7 1 0], [.gap 5 0 36], [.gap 5 0 37], [.gap 7 1 3], [.gap 5 0 39], [.gap 7 1 6, .gap 2 0 18, .gap 1 0 9, .gap 5 1 20], [.gap 5 1 21], [.gap 7 2 11], [.gap 5 1 22], [.gap 7 2 13], [.gap 7 2 14], [.gap 7 2 15], [.gap 5 1 26, .gap 1 0 18, .wrap 2 1, .wrap 5 3, .gap 2 1 9, .gap 7 4 20], [.gap 5 3 11], [.gap 7 4 22], [.gap 5 3 12], [.gap 5 3 13], [.gap 5 3 14], [.gap 7 4 26, .gap 2 1 18, .gap 1 0 31], [.gap 7 5 7], [.gap 2 1 19, .wrap 5 4], [.gap 7 5 36], [.gap 5 4 1], [.gap 5 4 2], [.gap 7 5 39], [.wrap 7 6, .gap 1 0 40]]
private def b5C7 : List (List GapTag) := [[.gap 1 0 0, .gap 7 1 0], [.gap 5 0 21], [.gap 5 0 22], [.gap 7 1 3], [.gap 5 0 24], [.gap 7 1 5, .gap 2 0 12, .gap 5 1 12], [.gap 5 1 13], [.gap 7 2 7], [.gap 5 1 14], [.gap 7 2 9], [.gap 7 2 10], [.gap 7 2 11], [.gap 7 2 12, .gap 1 0 12, .gap 7 4 12], [.gap 5 3 7], [.gap 7 4 14], [.gap 5 3 8], [.gap 5 3 9], [.gap 5 3 10], [.gap 7 4 18, .gap 2 1 12, .gap 5 4 0], [.gap 7 5 21], [.gap 5 4 1], [.gap 5 4 2], [.gap 7 5 24, .gap 5 4 4, .wrap 7 6, .gap 1 0 25]]

/-! ## Section 6: Block 3 — J2 Theorem 3(a)-(b) (Zero-Threshold `⟨2, 3⟩` Escape) -/

/-- **Block 3.1 (Upper-Tail 3-Smooth Ratio Bound `≤ 32/27`)**:
    For every 3-smooth integer `m = 2^a * 3^b ≥ 48`, there exists a strictly larger
    3-smooth integer `m' = 2^a' * 3^b' > m` with `27 * m' ≤ 32 * m`. -/
theorem upper_tail_ratio_le_32_27 (a b : Nat) (hge : 48 ≤ 2 ^ a * 3 ^ b) :
    ∃ a' b', 2 ^ a * 3 ^ b < 2 ^ a' * 3 ^ b' ∧ 27 * (2 ^ a' * 3 ^ b') ≤ 32 * (2 ^ a * 3 ^ b) := by
  by_cases hb3 : 3 ≤ b
  · refine ⟨a + 5, b - 3, ?_, ?_⟩
    · have h3 : 3 ^ b = 27 * 3 ^ (b - 3) := by
        have : b = 3 + (b - 3) := by omega
        conv => lhs; rw [this, Nat.pow_add]
      have h2 : 2 ^ (a + 5) = 32 * 2 ^ a := by rw [Nat.pow_add, Nat.mul_comm]
      rw [h2, h3]
      have hpos : 0 < 2 ^ a * 3 ^ (b - 3) := Nat.mul_pos (Nat.one_le_pow a 2 (by omega)) (Nat.one_le_pow _ 3 (by omega))
      have e1 : 2 ^ a * (27 * 3 ^ (b - 3)) = 27 * (2 ^ a * 3 ^ (b - 3)) := by ac_rfl
      have e2 : 32 * 2 ^ a * 3 ^ (b - 3) = 32 * (2 ^ a * 3 ^ (b - 3)) := by ac_rfl
      omega
    · have h3 : 3 ^ b = 27 * 3 ^ (b - 3) := by
        have : b = 3 + (b - 3) := by omega
        conv => lhs; rw [this, Nat.pow_add]
      have h2 : 2 ^ (a + 5) = 32 * 2 ^ a := by rw [Nat.pow_add, Nat.mul_comm]
      rw [h2, h3]
      have e1 : 27 * (32 * 2 ^ a * 3 ^ (b - 3)) = 32 * (2 ^ a * (27 * 3 ^ (b - 3))) := by ac_rfl
      omega
  · have ha3 : 3 ≤ a := by
      by_cases hlt : a < 3
      · exfalso
        have h2le : 2 ^ a ≤ 4 := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : a ≤ 2)) (by decide)
        have h3le : 3 ^ b ≤ 9 := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : b ≤ 2)) (by decide)
        have := Nat.mul_le_mul h2le h3le
        omega
      · omega
    refine ⟨a - 3, b + 2, ?_, ?_⟩
    · have h2 : 2 ^ a = 8 * 2 ^ (a - 3) := by
        have : a = 3 + (a - 3) := by omega
        conv => lhs; rw [this, Nat.pow_add]
      have h3 : 3 ^ (b + 2) = 9 * 3 ^ b := by rw [Nat.pow_add, Nat.mul_comm]
      rw [h2, h3]
      have hpos : 0 < 2 ^ (a - 3) * 3 ^ b := Nat.mul_pos (Nat.one_le_pow _ 2 (by omega)) (Nat.one_le_pow b 3 (by omega))
      have e1 : 8 * 2 ^ (a - 3) * 3 ^ b = 8 * (2 ^ (a - 3) * 3 ^ b) := by ac_rfl
      have e2 : 2 ^ (a - 3) * (9 * 3 ^ b) = 9 * (2 ^ (a - 3) * 3 ^ b) := by ac_rfl
      omega
    · have h2 : 2 ^ a = 8 * 2 ^ (a - 3) := by
        have : a = 3 + (a - 3) := by omega
        conv => lhs; rw [this, Nat.pow_add]
      have h3 : 3 ^ (b + 2) = 9 * 3 ^ b := by rw [Nat.pow_add, Nat.mul_comm]
      rw [h2, h3]
      have e1 : 27 * (2 ^ (a - 3) * (9 * 3 ^ b)) = (27 * 9) * (2 ^ (a - 3) * 3 ^ b) := by ac_rfl
      have e2 : 32 * (8 * 2 ^ (a - 3) * 3 ^ b) = (32 * 8) * (2 ^ (a - 3) * 3 ^ b) := by ac_rfl
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by decide)

private theorem upper_tail_escape_48 {u r : Nat} (_hr0 : 0 < r) (hru : r < u)
    (hclose : 47 * u < 48 * r) :
    ∃ a b, 6 * ((2 ^ a * 3 ^ b * r) % u) < u := by
  let d := u - r
  have hd_pos : 0 < d := by omega
  have h48d : 48 * d < u := by omega
  have hex_max : ∃ a b, 48 ≤ 2 ^ a * 3 ^ b ∧ (2 ^ a * 3 ^ b) * d < u ∧
      ∀ a' b', 2 ^ a * 3 ^ b < 2 ^ a' * 3 ^ b' → u ≤ (2 ^ a' * 3 ^ b') * d := by
    suffices hrec : ∀ k a b, u - (2 ^ a * 3 ^ b) * d = k → 48 ≤ 2 ^ a * 3 ^ b → (2 ^ a * 3 ^ b) * d < u →
        ∃ a0 b0, 48 ≤ 2 ^ a0 * 3 ^ b0 ∧ (2 ^ a0 * 3 ^ b0) * d < u ∧
        ∀ a' b', 2 ^ a0 * 3 ^ b0 < 2 ^ a' * 3 ^ b' → u ≤ (2 ^ a' * 3 ^ b') * d by
      exact hrec (u - 48 * d) 4 1 (by rfl) (by decide) h48d
    intro k
    refine Nat.strongRecOn k (fun k ih => ?_)
    intro a b hk h48 hlt
    by_cases hex : ∃ a' b', 2 ^ a * 3 ^ b < 2 ^ a' * 3 ^ b' ∧ (2 ^ a' * 3 ^ b') * d < u
    · rcases hex with ⟨a', b', hgt, hlt'⟩
      have hmul_gt : (2 ^ a * 3 ^ b) * d < (2 ^ a' * 3 ^ b') * d := Nat.mul_lt_mul_of_pos_right hgt hd_pos
      exact ih (u - (2 ^ a' * 3 ^ b') * d) (by omega) a' b' rfl (by omega) hlt'
    · refine ⟨a, b, h48, hlt, fun a' b' hgt => ?_⟩
      by_cases hlt' : (2 ^ a' * 3 ^ b') * d < u
      · exact absurd ⟨a', b', hgt, hlt'⟩ hex
      · omega
  rcases hex_max with ⟨a, b, h48, hlt, hmax⟩
  rcases upper_tail_ratio_le_32_27 a b h48 with ⟨a', b', hgt, hrat⟩
  have hge_u : u ≤ (2 ^ a' * 3 ^ b') * d := hmax a' b' hgt
  have h5u : 5 * u < 6 * ((2 ^ a * 3 ^ b) * d) := by
    have h1 : 27 * u ≤ 27 * ((2 ^ a' * 3 ^ b') * d) := Nat.mul_le_mul_left 27 hge_u
    have h2 : 27 * ((2 ^ a' * 3 ^ b') * d) ≤ 32 * ((2 ^ a * 3 ^ b) * d) := by
      have := Nat.mul_le_mul_right d hrat
      rw [Nat.mul_assoc 27, Nat.mul_assoc 32] at this; exact this
    omega
  refine ⟨a, b, ?_⟩
  let m := 2 ^ a * 3 ^ b
  have hlt_m : m * d < u := hlt
  have hmd_pos : 0 < m * d := Nat.mul_pos (by dsimp only [m]; omega) (by dsimp only [d]; omega)
  have hmod : (m * r) % u = u - m * d := by
    have hsum : m * r + m * d = m * u := by
      rw [← Nat.mul_add]
      have hru_eq : r + d = u := by dsimp only [d]; omega
      rw [hru_eq]
    have hre : m * r = (u - m * d) + (m - 1) * u := by
      have h1 : (m - 1) * u + u = m * u := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : u ≤ m * u := Nat.le_mul_of_pos_left u (by dsimp only [m]; omega)
        omega
      omega
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  dsimp only [m] at hmod
  rw [hmod]
  omega

def F19 : List Rat01 :=
  [(1,5), (5,23), (7,23), (2,5), (10,23), (7,15), (11,23), (3,5), (14,23),
   (15,23), (11,15), (17,23), (4,5), (19,23), (13,15), (20,23), (21,23), (14,15), (22,23)]

private theorem b3_step0  : checkStep [1,2,3] b3K0  b3K1  b3C0  = true := by decide
private theorem b3_step1  : checkStep [1,2,3] b3K1  b3K2  b3C1  = true := by decide
private theorem b3_step2  : checkStep [1,2,3] b3K2  b3K3  b3C2  = true := by decide
private theorem b3_step3  : checkStep [1,2,3] b3K3  b3K4  b3C3  = true := by decide
private theorem b3_step4  : checkStep [1,2,3] b3K4  b3K5  b3C4  = true := by decide
private theorem b3_step5  : checkStep [1,2,3] b3K5  b3K6  b3C5  = true := by decide
private theorem b3_step6  : checkStep [1,2,3] b3K6  b3K7  b3C6  = true := by decide
private theorem b3_step7  : checkStep [1,2,3] b3K7  b3K8  b3C7  = true := by decide
private theorem b3_step8  : checkStep [1,2,3] b3K8  b3K9  b3C8  = true := by decide
private theorem b3_step9  : checkStep [1,2,3] b3K9  b3K10 b3C9  = true := by decide
private theorem b3_step10 : checkStep [1,2,3] b3K10 b3K11 b3C10 = true := by decide
private theorem b3_step11 : checkStep [1,2,3] b3K11 b3K12 b3C11 = true := by decide
private theorem b3_ball   : checkInBall b3K12 F19 1380 = true := by decide
private theorem b3_k12_valid : validK b3K12 = true := by decide

/-- **Block 3.2 (12-Step Exact Rational Interval Contraction Certificate)**:
    For any `⟨2, 3⟩`-invariant subset `S ⊆ (0, u)` lying inside `K^(0) = [1/6, 47/48]`,
    every `r ∈ S` lies in `K^(12)` (53 closed intervals) and hence within `< 1/1380`
    of the 19-point invariant set `F19 = F_5 ∪ F_15 ∪ F_23`. -/
theorem step12_inside_F_ball {u : Nat} {S : Nat → Prop}
    (hu : 2 ≤ u)
    (hS_bound : ∀ r, S r → 0 < r ∧ r < u)
    (hS_K0 : ∀ r, S r → InIntervals b3K0 r u)
    (hS_T2 : ∀ r, S r → S ((2 * r) % u))
    (hS_T3 : ∀ r, S r → S ((3 * r) % u)) :
    ∀ r, S r → InIntervals b3K12 r u ∧ ∃ f ∈ F19, 1380 * ratAbsDiff r u f < u * f.2 := by
  have hstep : ∀ (Ka Kb : List Interval) (C : List (List GapTag)),
      checkStep [1,2,3] Ka Kb C = true →
      (∀ r, S r → InIntervals Ka r u) →
      (∀ r, S r → InIntervals Kb r u) := by
    intro Ka Kb C hchk hKa r hSr
    have hb := hS_bound r hSr
    refine step_cert_sound hchk hb.1 hb.2 (fun m hm => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [Nat.one_mul, Nat.mod_eq_of_lt hb.2]; exact hKa r hSr
    · exact hKa _ (hS_T2 r hSr)
    · exact hKa _ (hS_T3 r hSr)
  have hK1  := hstep _ _ _ b3_step0  hS_K0
  have hK2  := hstep _ _ _ b3_step1  hK1
  have hK3  := hstep _ _ _ b3_step2  hK2
  have hK4  := hstep _ _ _ b3_step3  hK3
  have hK5  := hstep _ _ _ b3_step4  hK4
  have hK6  := hstep _ _ _ b3_step5  hK5
  have hK7  := hstep _ _ _ b3_step6  hK6
  have hK8  := hstep _ _ _ b3_step7  hK7
  have hK9  := hstep _ _ _ b3_step8  hK8
  have hK10 := hstep _ _ _ b3_step9  hK9
  have hK11 := hstep _ _ _ b3_step10 hK10
  have hK12 := hstep _ _ _ b3_step11 hK11
  intro r hSr
  exact ⟨hK12 r hSr, inBall_sound b3_k12_valid b3_ball (by omega) (hK12 r hSr)⟩

private theorem F19_props_check :
    F19.all (fun f => 0 < f.2 && 0 < f.1 && f.1 < f.2) &&
    F19.all (fun f => F19.any (fun f' => ((2 * f.1) % f.2) * f'.2 == f'.1 * f.2)) &&
    F19.all (fun f1 => F19.all (fun f2 =>
      if f1.1 * f2.2 == f2.1 * f1.2 then true
      else f1.2 * f2.2 ≤ 345 * (if f1.1 * f2.2 ≥ f2.1 * f1.2 then f1.1 * f2.2 - f2.1 * f1.2 else f2.1 * f1.2 - f1.1 * f2.2))) &&
    F19.all (fun f => f.2 ≤ 690 * (if 2 * f.1 ≥ f.2 then 2 * f.1 - f.2 else f.2 - 2 * f.1)) &&
    F19.all (fun f => f.2 == 5 || f.2 == 15 || f.2 == 23) = true := by decide

/-- **Block 3.4 (J2 Theorem 3(a) — Zero-Threshold `⟨2, 3⟩` Escape)**:
    For every integer `u` with `Nat.Coprime u 6` and `u ∉ {1, 5, 23}`, and every unit
    `x` with `Nat.Coprime x u`, there exist `a, b : Nat` such that
    `6 * ((2 ^ a * 3 ^ b * x) % u) < u` (i.e. `6 * M(⟨2, 3⟩ mod u) < u`). -/
theorem two_three_M_lt_u_div_6 {u x : Nat}
    (hcop6 : Nat.Coprime u 6) (hne1 : u ≠ 1) (hne5 : u ≠ 5) (hne23 : u ≠ 23)
    (hx : Nat.Coprime x u) :
    ∃ a b, 6 * ((2 ^ a * 3 ^ b * x) % u) < u := by
  have hu_ge7 : 7 ≤ u := by
    have hcop2 : Nat.Coprime u 2 := (Nat.coprime_mul_iff_right.mp (show Nat.Coprime u (2 * 3) from hcop6)).1
    have hcop3 : Nat.Coprime u 3 := (Nat.coprime_mul_iff_right.mp (show Nat.Coprime u (2 * 3) from hcop6)).2
    have h0 : u ≠ 0 := by intro h; rw [h] at hcop6; unfold Nat.Coprime at hcop6; simp at hcop6
    have h2 : u % 2 ≠ 0 := by intro h; have := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h); unfold Nat.Coprime at hcop2; omega
    have h3 : u % 3 ≠ 0 := by intro h; have := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h); unfold Nat.Coprime at hcop3; omega
    omega
  refine Classical.byContradiction fun hno => ?_
  have hcop2 : Nat.Coprime 2 u := (Nat.coprime_mul_iff_right.mp (show Nat.Coprime u (2 * 3) from hcop6)).1.symm
  have hcop3 : Nat.Coprime 3 u := (Nat.coprime_mul_iff_right.mp (show Nat.Coprime u (2 * 3) from hcop6)).2.symm
  let S : Nat → Prop := fun r => ∃ a b, r = (2 ^ a * 3 ^ b * x) % u
  have hS_cop : ∀ r, S r → Nat.Coprime r u := by
    rintro r ⟨a, b, rfl⟩
    exact coprime_mod_self (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left a hcop2) (Nat.Coprime.pow_left b hcop3)) hx)
  have hS_bound : ∀ r, S r → 0 < r ∧ r < u := by
    intro r hSr
    rcases hSr with ⟨a, b, rfl⟩
    exact ⟨mod_pos_of_coprime (by omega) (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left a hcop2) (Nat.Coprime.pow_left b hcop3)) hx), Nat.mod_lt _ (by omega)⟩
  have hS_T2 : ∀ r, S r → S ((2 * r) % u) := by
    rintro r ⟨a, b, rfl⟩
    refine ⟨a + 1, b, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
    have : 2 * (2 ^ a * 3 ^ b * x) = 2 ^ a * 2 * 3 ^ b * x := by ac_rfl
    rw [this]
  have hS_T3 : ∀ r, S r → S ((3 * r) % u) := by
    rintro r ⟨a, b, rfl⟩
    refine ⟨a, b + 1, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
    have : 3 * (2 ^ a * 3 ^ b * x) = 2 ^ a * (3 ^ b * 3) * x := by ac_rfl
    rw [this]
  have hS_K0 : ∀ r, S r → InIntervals b3K0 r u := by
    intro r hSr
    rcases hSr with ⟨a, b, rfl⟩
    have hb := hS_bound _ ⟨a, b, rfl⟩
    have hge_sixth : u ≤ 6 * ((2 ^ a * 3 ^ b * x) % u) := by
      by_cases hlt : 6 * ((2 ^ a * 3 ^ b * x) % u) < u
      · exact absurd ⟨a, b, hlt⟩ hno
      · omega
    have hle_tail : 48 * ((2 ^ a * 3 ^ b * x) % u) ≤ 47 * u := by
      by_cases hgt : 47 * u < 48 * ((2 ^ a * 3 ^ b * x) % u)
      · exfalso
        rcases upper_tail_escape_48 hb.1 hb.2 hgt with ⟨a', b', hlt'⟩
        have hmod : (2 ^ a' * 3 ^ b' * ((2 ^ a * 3 ^ b * x) % u)) % u =
                    (2 ^ (a' + a) * 3 ^ (b' + b) * x) % u := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_add, Nat.pow_add]
          have : 2 ^ a' * 3 ^ b' * (2 ^ a * 3 ^ b * x) = 2 ^ a' * 2 ^ a * (3 ^ b' * 3 ^ b) * x := by ac_rfl
          rw [this]
        rw [hmod] at hlt'
        exact hno ⟨a' + a, b' + b, hlt'⟩
      · omega
    refine ⟨((1, 6), (47, 48)), by simp [b3K0], ?_, ?_⟩ <;> dsimp <;> omega
  have hball := step12_inside_F_ball (by omega) hS_bound hS_K0 hS_T2 hS_T3
  have hprops := F19_props_check
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hprops
  rcases hprops with ⟨⟨⟨⟨hden, hT2⟩, hsep⟩, hhalf⟩, hdenoms⟩
  have hexact := finite_orbit_max_dist_contradiction (by omega) (by omega : 0 < 345)
    (fun f hf => ⟨(hden f hf).1.1, (hden f hf).1.2, (hden f hf).2⟩)
    (fun f hf => hT2 f hf)
    (fun f1 hf1 f2 hf2 hne => by
      have h := hsep f1 hf1 f2 hf2
      simp only [hne, ite_false, decide_eq_true_eq] at h; exact h)
    (fun f hf => by
      have := hhalf f hf
      have : 2 * 345 = 690 := rfl
      omega)
    hS_bound hS_T2
    (fun r hSr => by
      rcases (hball r hSr).2 with ⟨f, hf, hlt⟩
      exact ⟨f, hf, hlt⟩)
  have hSx : S (x % u) := ⟨0, 0, by simp⟩
  rcases hexact (x % u) hSx with ⟨f, hf_mem, heq⟩
  have hcop_r : Nat.Coprime (x % u) u := coprime_mod_self hx
  have hu_dvd_f2 : u ∣ f.2 := by
    have hdvd : u ∣ (x % u) * f.2 := ⟨f.1, by rw [heq, Nat.mul_comm]⟩
    exact hcop_r.symm.dvd_of_dvd_mul_left hdvd
  have hf2_cases := hdenoms f hf_mem
  have hcop3 : Nat.Coprime u 3 := (Nat.coprime_mul_iff_right.mp (show Nat.Coprime u (2 * 3) from hcop6)).2
  rcases hf2_cases with (h5 | h15) | h23
  · rw [h5] at hu_dvd_f2; have := Nat.le_of_dvd (by omega) hu_dvd_f2; omega
  · rw [h15] at hu_dvd_f2
    have hle := Nat.le_of_dvd (by omega) hu_dvd_f2
    have h3ndvd : ¬ 3 ∣ u := by
      intro hd; have := Nat.gcd_eq_right hd; unfold Nat.Coprime at hcop3; omega
    rcases hu_dvd_f2 with ⟨k, hk⟩
    have hk_lt : k < 3 := by
      refine Classical.byContradiction fun hge => ?_
      have hmul : 7 * 3 ≤ u * k := Nat.mul_le_mul hu_ge7 (by omega)
      omega
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · omega
    · exact h3ndvd ⟨5, by omega⟩
    · omega
  · rw [h23] at hu_dvd_f2
    rcases hu_dvd_f2 with ⟨k, hk⟩
    have hk_lt : k < 4 := by
      refine Classical.byContradiction fun hge => ?_
      have hmul : 7 * 4 ≤ u * k := Nat.mul_le_mul hu_ge7 (by omega)
      omega
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl <;> omega

/-- **Block 3.5 (J2 Theorem 3(b) — `3 ∤ u → p_min ≥ 29`)**:
    For any valid witness `hw : IsValidWitness u g`, if `¬ 3 ∣ u` and `q` is a prime
    with `IsPMin u g q`, then `29 ≤ q`. -/
theorem pmin_ge_29_of_not_three_dvd_u {u q : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (h3 : ¬ 3 ∣ u)
    (hq_prime : IsPrime q) (hpmin : IsPMin u g q) :
    29 ≤ q := by
  have hu3 := hw.u_ge_three
  have hcop2 : Nat.Coprime 2 u := coprime_two_of_odd hw.u_odd
  have hcop3 : Nat.Coprime 3 u := coprime_of_prime_not_dvd (isPrime_of_check (by decide)) h3
  have hcop6 : Nat.Coprime u 6 := Nat.Coprime.mul_right hcop2.symm hcop3.symm
  have h2_stab : InStab u g 2 := two_in_stab hw
  have h3_stab : InStab u g 3 := u1_le_eight_in_stab hw (by omega) (by omega) hcop3
  have hq_not_stab : ¬ InStab u g q := by
    intro hstab
    have := hstab.2 1 (Nat.coprime_one_left u)
    rw [Nat.mul_one, hw.g_one] at this
    rw [hpmin.2.1] at this
    contradiction
  have hu_ne1 : u ≠ 1 := by omega
  have hu_ne5 : u ≠ 5 := by
    intro hu5
    subst hu5
    rcases hw.g_nontrivial with ⟨x, hx_cop, hgx⟩
    have hr_pos : 1 ≤ x % 5 := mod_pos_of_coprime (by omega) hx_cop
    have hr_lt : x % 5 < 5 := Nat.mod_lt x (by omega)
    have hr_stab : InStab 5 g (x % 5) := u1_le_eight_in_stab hw hr_pos (by omega) (coprime_mod_self hx_cop)
    have hgr : g (x % 5) = true := by
      have := hr_stab.2 1 (Nat.coprime_one_left 5)
      rw [Nat.mul_one, hw.g_one] at this; exact this
    rw [hw.g_periodic (x % 5) x (coprime_mod_self hx_cop) (Nat.mod_mod x 5)] at hgr
    rw [hgr] at hgx; contradiction
  have hu_ne23 : u ≠ 23 := by
    intro hu23
    subst hu23
    have h5_stab : InStab 23 g 5 := u1_le_eight_in_stab hw (by omega) (by omega) (by decide)
    rcases hw.g_nontrivial with ⟨x, hx_cop, hgx⟩
    have hr_pos : 1 ≤ x % 23 := mod_pos_of_coprime (by omega) hx_cop
    have hr_lt : x % 23 < 23 := Nat.mod_lt x (by omega)
    have hcover : ∀ r, 1 ≤ r → r < 23 → ∃ a b, ((2 ^ a * 5 ^ b) % 23) = r := by
      have hchk : (List.range 22).all (fun i =>
        (List.range 11).any (fun a =>
          (List.range 2).any (fun b => (powMod 2 a 23 * powMod 5 b 23) % 23 == i + 1))) = true := by decide
      simp only [List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hchk
      intro r hr1 hr23
      rcases hchk (r - 1) (by omega) with ⟨a, _, b, _, hab⟩
      have hre : r - 1 + 1 = r := by omega
      rw [hre, powMod_eq, powMod_eq, ← Nat.mul_mod] at hab
      exact ⟨a, b, hab⟩
    rcases hcover (x % 23) hr_pos hr_lt with ⟨a, b, hab⟩
    have hstab_ab : InStab 23 g (2 ^ a * 5 ^ b) := stab_mul (stab_pow h2_stab a) (stab_pow h5_stab b)
    have hgab : g (2 ^ a * 5 ^ b) = true := by
      have := hstab_ab.2 1 (Nat.coprime_one_left 23)
      rw [Nat.mul_one, hw.g_one] at this; exact this
    rw [hw.g_periodic (2 ^ a * 5 ^ b) x hstab_ab.1 hab] at hgab
    rw [hgab] at hgx; contradiction
  have hM : CosetMinBounded u g ((u - 1) / 6) := by
    intro x hx
    rcases two_three_M_lt_u_div_6 hcop6 hu_ne1 hu_ne5 hu_ne23 hx with ⟨a, b, hlt⟩
    have hstab : InStab u g (2 ^ a * 3 ^ b) := stab_mul (stab_pow h2_stab a) (stab_pow h3_stab b)
    have hpos : 1 ≤ ((2 ^ a * 3 ^ b) * x) % u :=
      mod_pos_of_coprime (by omega) (Nat.Coprime.mul_left hstab.1 hx)
    exact ⟨2 ^ a * 3 ^ b, hstab, hpos, by omega⟩
  have hbound := u1_nonstab_mul_M_ge_four_u hw hM hpmin.1 (by have := hq_prime.1; omega) hq_not_stab
  have hq_ge25 : 25 ≤ q := by
    have h6M : 6 * ((u - 1) / 6) < u := by omega
    have h1 : 6 * (4 * u) ≤ 6 * (q * ((u - 1) / 6)) := Nat.mul_le_mul_left 6 hbound
    have h2 : 6 * (q * ((u - 1) / 6)) = q * (6 * ((u - 1) / 6)) := by ac_rfl
    have h3 : q * (6 * ((u - 1) / 6)) < q * u := Nat.mul_lt_mul_of_pos_left h6M (by have := hq_prime.1; omega)
    have h4 : 24 * u < q * u := by omega
    have h5 : 24 < q := Nat.lt_of_mul_lt_mul_right h4
    omega
  by_cases hlt29 : q < 29
  · exfalso
    have hcases : q = 25 ∨ q = 26 ∨ q = 27 ∨ q = 28 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rcases hq_prime.2 5 (by decide) with h | h <;> omega
    · rcases hq_prime.2 2 (by decide) with h | h <;> omega
    · rcases hq_prime.2 3 (by decide) with h | h <;> omega
    · rcases hq_prime.2 2 (by decide) with h | h <;> omega
  · omega

/-- **Block 3.6 (`p_min = 23 → 3 ∣ u` for ALL odd `u ≥ 3`)**: -/
theorem pmin_eq_23_imp_three_dvd_u {u : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsPMin u g 23) :
    3 ∣ u := by
  refine Classical.byContradiction fun h3 => ?_
  have h29 := pmin_ge_29_of_not_three_dvd_u hw h3 (isPrime_of_check (by decide)) hpmin
  omega

/-- **Block 3.7 (`p_min = 23` & `u ≥ 6486 → 373065 ∣ u`)**:
    Combines `3 ∣ u` with `124355 = 5 * 7 * 11 * 17 * 19 ∣ u` to get `373065 ∣ u`. -/
theorem pmin_eq_23_u_ge_6486_imp_373065_dvd_u {u : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hpmin : IsPMin u g 23) (hu : 6486 ≤ u) :
    373065 ∣ u := by
  have h3 := pmin_eq_23_imp_three_dvd_u hw hpmin
  have h124355 := reef_q23_qnr_primorial_dvd_u hw hpmin hu
  have hc : Nat.Coprime 3 124355 :=
    coprime_of_prime_not_dvd (isPrime_of_check (by decide)) (fun h => absurd (Nat.mod_eq_zero_of_dvd h) (by decide))
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h3 h124355

/-! ## Section 7: Block 4 — J1-D / J3-B2-Force (Forced-Divisor Engine) & J3-B1.1 (Dyadic Shift Escape) -/

/-- **Block 4.1 (J1-D / J3-B2-Force — General Forced-Divisor Engine)**:
    If a prime `r ∈ -Q_q` satisfies `r < T_q(u)` (`2^((q-1)/2 - 1) * r < 3 * u`),
    `2 ^ T0 < u`, and the shifts `{-j^{-1} 2^t mod r : t ≤ T0, j ∈ {1, 2, 3}}` cover
    every nonzero residue `a ∈ {1, ..., r - 1}`, then necessarily `r ∣ u`. -/
theorem forced_divisor_of_cover {u q r T0 : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hq : IsQuadraticReefPrime q)
    (hq_not_dvd : u % q ≠ 0) (hgq : g q = false)
    (hr_prime : IsPrime r) (hr_nqr : ¬ IsQR q (r % q))
    (hr_bound : 2 ^ ((q - 1) / 2 - 1) * r < 3 * u)
    (hT0_bound : 2 ^ T0 < u)
    (hcover : ∀ a, 1 ≤ a → a < r →
      ∃ t, t ≤ T0 ∧ ∃ j, (j = 1 ∨ j = 2 ∨ j = 3) ∧ (2 ^ t + j * a) % r = 0) :
    r ∣ u := by
  refine Classical.byContradiction fun hndvd => ?_
  have hr_cop : Nat.Coprime r u := coprime_of_prime_not_dvd hr_prime hndvd
  have hr_pos : 1 ≤ r := by have := hr_prime.1; omega
  have hu_mod_pos : 1 ≤ u % r := by
    by_cases h0 : u % r = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hndvd
    · omega
  have hu_mod_lt : u % r < r := Nat.mod_lt u (by omega)
  rcases hcover (u % r) hu_mod_pos hu_mod_lt with ⟨t, ht_le, j, hj, hmod0⟩
  let N := 2 ^ t + j * u
  have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  have h2t_lt : 2 ^ t < u :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) ht_le) hT0_bound
  have hN_pos : 1 ≤ N := by dsimp only [N]; omega
  have hN_lt : N < 4 * u := by
    dsimp only [N]
    rcases hj with rfl | rfl | rfl <;> omega
  have hN_mod_u : N % u = (2 ^ t) % u := by
    dsimp only [N]; rw [Nat.add_mul_mod_self_right]
  have hcop2t : Nat.Coprime (2 ^ t) u := Nat.Coprime.pow_left t (coprime_two_of_odd hw.u_odd)
  have hN_cop : Nat.Coprime N u := coprime_of_mod_eq hN_mod_u hcop2t
  have hg2t : g (2 ^ t) = true := by
    have := g_pow2_mul hw (Nat.coprime_one_left u) hw.g_one t
    simpa using this
  have hgN : g N = true := by rw [hw.g_periodic N (2 ^ t) hN_cop hN_mod_u, hg2t]
  have hr_dvd_N : r ∣ N := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp only [N]
    rw [Nat.add_mod, Nat.mul_mod j u r, ← Nat.mod_mod u r, ← Nat.mul_mod j (u % r) r, ← Nat.add_mod]
    exact hmod0
  have hgr : g r = true := g_of_dvd_clean hw hr_pos hr_dvd_N hN_pos hN_lt hN_cop hgN
  exact hr_nqr (general_reef_external_nqr_lockout hw hq hq_not_dvd hgq hr_cop hr_pos hgr hr_bound)

private def checkForcedCover (r T0 : Nat) : Bool :=
  (List.range (r - 1)).all fun i =>
    let a := i + 1
    (List.range (T0 + 1)).any fun t =>
      let pw := powMod 2 t r
      (pw + a) % r == 0 || (pw + 2 * a) % r == 0 || (pw + 3 * a) % r == 0

private theorem cover_of_checkForcedCover {r T0 : Nat} (h : checkForcedCover r T0 = true) :
    ∀ a, 1 ≤ a → a < r →
      ∃ t, t ≤ T0 ∧ ∃ j, (j = 1 ∨ j = 2 ∨ j = 3) ∧ (2 ^ t + j * a) % r = 0 := by
  unfold checkForcedCover at h
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  intro a ha1 har
  rcases h (a - 1) (by omega) with ⟨t, ht_lt, hcases⟩
  have hre : a - 1 + 1 = a := by omega
  rw [hre, powMod_eq] at hcases
  refine ⟨t, by omega, ?_⟩
  rcases hcases with (h1 | h2) | h3
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [Nat.one_mul, Nat.add_mod]; rw [Nat.add_mod, Nat.mod_mod] at h1; exact h1
  · refine ⟨2, Or.inr (Or.inl rfl), ?_⟩
    rw [Nat.add_mod]; rw [Nat.add_mod, Nat.mod_mod] at h2; exact h2
  · refine ⟨3, Or.inr (Or.inr rfl), ?_⟩
    rw [Nat.add_mod]; rw [Nat.add_mod, Nat.mod_mod] at h3; exact h3

private theorem forced_cover_37  : checkForcedCover 37  24 = true := by decide
private theorem forced_cover_53  : checkForcedCover 53  34 = true := by decide
private theorem forced_cover_67  : checkForcedCover 67  37 = true := by decide
private theorem forced_cover_79  : checkForcedCover 79  38 = true := by decide
private theorem forced_cover_103 : checkForcedCover 103 50 = true := by decide

/-- **Block 4.2 (Explicit Kernel-Verified Forced Divisors for `q = 23`)**:
    For `q = 23` with `u % 23 ≠ 0` and `g 23 = false`, the five explicit primes
    `p = 37 (T0 = 24)`, `p = 53 (T0 = 34)`, `p = 67 (T0 = 37)`, `p = 79 (T0 = 38)`,
    and `p = 103 (T0 = 50)` are unconditionally forced divisors of `u` once `u > 2^T0`. -/
theorem q23_forced_divisors_37_53_67_79_103 {u : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hnot23 : u % 23 ≠ 0) (hg23 : g 23 = false) :
    (2 ^ 24 < u → 37 ∣ u) ∧
    (2 ^ 34 < u → 53 ∣ u) ∧
    (2 ^ 37 < u → 67 ∣ u) ∧
    (2 ^ 38 < u → 79 ∣ u) ∧
    (2 ^ 50 < u → 103 ∣ u) := by
  have hq := reef_q23_verified
  have h1024 : 2 ^ ((23 - 1) / 2 - 1) = 1024 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hu
    have h24 : 2 ^ 24 = 16777216 := by decide
    exact forced_divisor_of_cover hw hq hnot23 hg23 (isPrime_of_check (by decide))
      (by rw [← isQRBool_iff]; decide) (by rw [h1024]; omega) hu (cover_of_checkForcedCover forced_cover_37)
  · intro hu
    have h34 : 2 ^ 34 = 17179869184 := by decide
    exact forced_divisor_of_cover hw hq hnot23 hg23 (isPrime_of_check (by decide))
      (by rw [← isQRBool_iff]; decide) (by rw [h1024]; omega) hu (cover_of_checkForcedCover forced_cover_53)
  · intro hu
    have h37 : 2 ^ 37 = 137438953472 := by decide
    exact forced_divisor_of_cover hw hq hnot23 hg23 (isPrime_of_check (by decide))
      (by rw [← isQRBool_iff]; decide) (by rw [h1024]; omega) hu (cover_of_checkForcedCover forced_cover_67)
  · intro hu
    have h38 : 2 ^ 38 = 274877906944 := by decide
    exact forced_divisor_of_cover hw hq hnot23 hg23 (isPrime_of_check (by decide))
      (by rw [← isQRBool_iff]; decide) (by rw [h1024]; omega) hu (cover_of_checkForcedCover forced_cover_79)
  · intro hu
    have h50 : 2 ^ 50 = 1125899906842624 := by decide
    exact forced_divisor_of_cover hw hq hnot23 hg23 (isPrime_of_check (by decide))
      (by rw [← isQRBool_iff]; decide) (by rw [h1024]; omega) hu (cover_of_checkForcedCover forced_cover_103)

/-- **Block 4.3 (J3-B1.1 — Dyadic Shift Escape)**:
    For any quadratic reef prime `q` and any `r ∈ Q_q` (`1 ≤ r < q`), there exists
    `k < (q - 1) / 2` such that `(2 ^ k * r + 1) % q ≠ 0` and `¬ IsQR q ((2 ^ k * r + 1) % q)`
    (i.e. `(2^k r + 1) mod q ∈ -Q_q`). -/
theorem reef_dyadic_shift_escape {q r : Nat}
    (hq : IsQuadraticReefPrime q) (hr1 : 1 ≤ r) (hrq : r < q) (hr_qr : IsQR q r) :
    ∃ k, k < (q - 1) / 2 ∧ (2 ^ k * r + 1) % q ≠ 0 ∧ ¬ IsQR q ((2 ^ k * r + 1) % q) := by
  have hq7 := hq.q_ge_seven
  refine Classical.byContradiction fun hno => ?_
  have hstep_qr : ∀ x, 1 ≤ x → x < q → IsQR q x → IsQR q ((x + 1) % q) := by
    intro x hx1 hxq hx_qr
    have hr_cop : Nat.Coprime r q :=
      (coprime_of_prime_not_dvd hq.q_prime (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
    rcases exists_mod_inv (by omega : 2 ≤ q) hr_cop with ⟨rinv, _, hrrinv⟩
    have hrinv_ne : rinv % q ≠ 0 := by
      intro h0
      have : (r * rinv) % q = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
      rw [hrrinv] at this; omega
    have hrr_qr : IsQR q (r * rinv) :=
      ⟨by rw [hrrinv]; omega, 1, by omega, by rw [Nat.mul_one, hrrinv, Nat.mod_eq_of_lt (by omega)]⟩
    have hrinv_qr : IsQR q rinv :=
      ((hq.qr_mul r rinv (by rw [Nat.mod_eq_of_lt hrq]; omega) hrinv_ne).mp hrr_qr).mp hr_qr
    have hxr_qr : IsQR q (x * rinv) :=
      (hq.qr_mul x rinv (by rw [Nat.mod_eq_of_lt hxq]; omega) hrinv_ne).mpr ⟨fun _ => hrinv_qr, fun _ => hx_qr⟩
    let s := (x * rinv) % q
    have hs_pos : 1 ≤ s := by have := hxr_qr.1; omega
    have hs_lt : s < q := Nat.mod_lt _ (by omega)
    have hs_qr : IsQR q s := by
      rcases hxr_qr with ⟨hne, y, hy, hyy⟩
      exact ⟨by dsimp only [s]; rw [Nat.mod_mod]; exact hne, y, hy, by dsimp only [s]; rw [Nat.mod_mod]; exact hyy⟩
    rcases (hq.qr_iff_pow2 s hs_pos hs_lt).mp hs_qr with ⟨k, hk_lt, hk_mod⟩
    have h2kr_eq : (2 ^ k * r) % q = x := by
      rw [Nat.mul_mod, hk_mod]
      dsimp only [s]
      rw [← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm rinv r,
          Nat.mul_mod, hrrinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hxq]
    have h2kr1_eq : (2 ^ k * r + 1) % q = (x + 1) % q := by
      rw [Nat.add_mod, h2kr_eq, Nat.add_mod x 1 q, Nat.mod_eq_of_lt hxq]
    have hx_ne_qm1 : x ≠ q - 1 := by
      intro heq; subst heq; exact hq.neg_one_nqr hx_qr
    have hne0 : (2 ^ k * r + 1) % q ≠ 0 := by
      rw [h2kr1_eq, Nat.mod_eq_of_lt (by omega)]; omega
    by_cases hqr1 : IsQR q ((2 ^ k * r + 1) % q)
    · rw [← h2kr1_eq]; exact hqr1
    · exact absurd ⟨k, hk_lt, hne0, hqr1⟩ hno
  have hall : ∀ n, n < q - 1 → IsQR q (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega, 1, by omega, by rw [Nat.mul_one]⟩
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hnext := hstep_qr (m + 1) (by omega) (by omega) hprev
      have hmod : (m + 1 + 1) % q = m + 1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hnext
      exact hnext
  have hqm1 := hall (q - 2) (by omega)
  have hre : q - 2 + 1 = q - 1 := by omega
  rw [hre] at hqm1
  exact hq.neg_one_nqr hqm1

/-! ## Section 8: Block 5 — Task H U5 (`gcd(u, 35) = 1`, odd `u > 3` → `8 * M(H) < u` & `{a ≤ 32} ⊆ H`) -/

/-- **Block 5.1 (Upper-Tail `{2, 5, 7}`-Smooth Ratio Bound `≤ 28/25 < 8/7`)**:
    For every `{2, 5, 7}`-smooth integer `m = 2^a * 5^b * 7^c ≥ 561`, there exists
    a strictly larger `{2, 5, 7}`-smooth integer `m' > m` with `25 * m' ≤ 28 * m`
    (hence `7 * m' < 8 * m`). -/
theorem u5_upper_tail_ratio_le_28_25 (a b c : Nat) (hge : 561 ≤ 2 ^ a * 5 ^ b * 7 ^ c) :
    ∃ a' b' c', 2 ^ a * 5 ^ b * 7 ^ c < 2 ^ a' * 5 ^ b' * 7 ^ c' ∧
      25 * (2 ^ a' * 5 ^ b' * 7 ^ c') ≤ 28 * (2 ^ a * 5 ^ b * 7 ^ c) := by
  by_cases hc2 : 2 ≤ c
  · refine ⟨a + 1, b + 2, c - 2, ?_, ?_⟩
    · have h7 : 7 ^ c = 49 * 7 ^ (c - 2) := by
        have : c = 2 + (c - 2) := by omega
        conv => lhs; rw [this, Nat.pow_add]
      have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
      have h5 : 5 ^ (b + 2) = 25 * 5 ^ b := by rw [Nat.pow_add, Nat.mul_comm]
      rw [h2, h5, h7]
      have hpos : 0 < 2 ^ a * 5 ^ b * 7 ^ (c - 2) :=
        Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow a 2 (by omega)) (Nat.one_le_pow b 5 (by omega)))
          (Nat.one_le_pow _ 7 (by omega))
      have e1 : 2 ^ a * 5 ^ b * (49 * 7 ^ (c - 2)) = 49 * (2 ^ a * 5 ^ b * 7 ^ (c - 2)) := by ac_rfl
      have e2 : 2 * 2 ^ a * (25 * 5 ^ b) * 7 ^ (c - 2) = (2 * 25) * (2 ^ a * 5 ^ b * 7 ^ (c - 2)) := by ac_rfl
      omega
    · have h7 : 7 ^ c = 49 * 7 ^ (c - 2) := by
        have : c = 2 + (c - 2) := by omega
        conv => lhs; rw [this, Nat.pow_add]
      have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
      have h5 : 5 ^ (b + 2) = 25 * 5 ^ b := by rw [Nat.pow_add, Nat.mul_comm]
      rw [h2, h5, h7]
      have e1 : 25 * (2 * 2 ^ a * (25 * 5 ^ b) * 7 ^ (c - 2)) = (25 * 2 * 25) * (2 ^ a * 5 ^ b * 7 ^ (c - 2)) := by ac_rfl
      have e2 : 28 * (2 ^ a * 5 ^ b * (49 * 7 ^ (c - 2))) = (28 * 49) * (2 ^ a * 5 ^ b * 7 ^ (c - 2)) := by ac_rfl
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by decide)
  · by_cases hb2 : 2 ≤ b
    · refine ⟨a + 2, b - 2, c + 1, ?_, ?_⟩
      · have h5 : 5 ^ b = 25 * 5 ^ (b - 2) := by
          have : b = 2 + (b - 2) := by omega
          conv => lhs; rw [this, Nat.pow_add]
        have h2 : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [Nat.pow_add, Nat.mul_comm]
        have h7 : 7 ^ (c + 1) = 7 * 7 ^ c := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2, h5, h7]
        have hpos : 0 < 2 ^ a * 5 ^ (b - 2) * 7 ^ c :=
          Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow a 2 (by omega)) (Nat.one_le_pow _ 5 (by omega)))
            (Nat.one_le_pow c 7 (by omega))
        have e1 : 2 ^ a * (25 * 5 ^ (b - 2)) * 7 ^ c = 25 * (2 ^ a * 5 ^ (b - 2) * 7 ^ c) := by ac_rfl
        have e2 : 4 * 2 ^ a * 5 ^ (b - 2) * (7 * 7 ^ c) = (4 * 7) * (2 ^ a * 5 ^ (b - 2) * 7 ^ c) := by ac_rfl
        omega
      · have h5 : 5 ^ b = 25 * 5 ^ (b - 2) := by
          have : b = 2 + (b - 2) := by omega
          conv => lhs; rw [this, Nat.pow_add]
        have h2 : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [Nat.pow_add, Nat.mul_comm]
        have h7 : 7 ^ (c + 1) = 7 * 7 ^ c := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2, h5, h7]
        have e1 : 25 * (4 * 2 ^ a * 5 ^ (b - 2) * (7 * 7 ^ c)) = (25 * 4 * 7) * (2 ^ a * 5 ^ (b - 2) * 7 ^ c) := by ac_rfl
        have e2 : 28 * (2 ^ a * (25 * 5 ^ (b - 2)) * 7 ^ c) = (28 * 25) * (2 ^ a * 5 ^ (b - 2) * 7 ^ c) := by ac_rfl
        rw [e1, e2]
        exact Nat.mul_le_mul_right _ (by decide)
    · have ha5 : 5 ≤ a := by
        by_cases hlt : a < 5
        · exfalso
          have h2le : 2 ^ a ≤ 16 := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : a ≤ 4)) (by decide)
          have h5le : 5 ^ b ≤ 5 := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : b ≤ 1)) (by decide)
          have h7le : 7 ^ c ≤ 7 := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : c ≤ 1)) (by decide)
          have h12 := Nat.mul_le_mul h2le h5le
          have h123 := Nat.mul_le_mul h12 h7le
          omega
        · omega
      refine ⟨a - 5, b + 1, c + 1, ?_, ?_⟩
      · have h2 : 2 ^ a = 32 * 2 ^ (a - 5) := by
          have : a = 5 + (a - 5) := by omega
          conv => lhs; rw [this, Nat.pow_add]
        have h5 : 5 ^ (b + 1) = 5 * 5 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
        have h7 : 7 ^ (c + 1) = 7 * 7 ^ c := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2, h5, h7]
        have hpos : 0 < 2 ^ (a - 5) * 5 ^ b * 7 ^ c :=
          Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ 2 (by omega)) (Nat.one_le_pow b 5 (by omega)))
            (Nat.one_le_pow c 7 (by omega))
        have e1 : 32 * 2 ^ (a - 5) * 5 ^ b * 7 ^ c = 32 * (2 ^ (a - 5) * 5 ^ b * 7 ^ c) := by ac_rfl
        have e2 : 2 ^ (a - 5) * (5 * 5 ^ b) * (7 * 7 ^ c) = (5 * 7) * (2 ^ (a - 5) * 5 ^ b * 7 ^ c) := by ac_rfl
        omega
      · have h2 : 2 ^ a = 32 * 2 ^ (a - 5) := by
          have : a = 5 + (a - 5) := by omega
          conv => lhs; rw [this, Nat.pow_add]
        have h5 : 5 ^ (b + 1) = 5 * 5 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
        have h7 : 7 ^ (c + 1) = 7 * 7 ^ c := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2, h5, h7]
        have e1 : 25 * (2 ^ (a - 5) * (5 * 5 ^ b) * (7 * 7 ^ c)) = (25 * 5 * 7) * (2 ^ (a - 5) * 5 ^ b * 7 ^ c) := by ac_rfl
        have e2 : 28 * (32 * 2 ^ (a - 5) * 5 ^ b * 7 ^ c) = (28 * 32) * (2 ^ (a - 5) * 5 ^ b * 7 ^ c) := by ac_rfl
        rw [e1, e2]
        exact Nat.mul_le_mul_right _ (by decide)

private theorem u5_upper_tail_escape_561 {u r : Nat} (_hr0 : 0 < r) (hru : r < u)
    (hclose : 560 * u < 561 * r) :
    ∃ a b c, 8 * ((2 ^ a * 5 ^ b * 7 ^ c * r) % u) < u := by
  let d := u - r
  have hd_pos : 0 < d := by omega
  have h561d : 561 * d < u := by omega
  have hstep_560 : ∀ a b c, 560 ≤ 2 ^ a * 5 ^ b * 7 ^ c →
      ∃ a' b' c', 2 ^ a * 5 ^ b * 7 ^ c < 2 ^ a' * 5 ^ b' * 7 ^ c' ∧
        25 * (2 ^ a' * 5 ^ b' * 7 ^ c') ≤ 28 * (2 ^ a * 5 ^ b * 7 ^ c) := by
    intro a b c h560
    by_cases h561 : 561 ≤ 2 ^ a * 5 ^ b * 7 ^ c
    · exact u5_upper_tail_ratio_le_28_25 a b c h561
    · have heq : 2 ^ a * 5 ^ b * 7 ^ c = 560 := by omega
      exact ⟨0, 4, 0, by rw [heq]; decide, by rw [heq]; decide⟩
  have hex_max : ∃ a b c, 560 ≤ 2 ^ a * 5 ^ b * 7 ^ c ∧ (2 ^ a * 5 ^ b * 7 ^ c) * d < u ∧
      ∀ a' b' c', 2 ^ a * 5 ^ b * 7 ^ c < 2 ^ a' * 5 ^ b' * 7 ^ c' → u ≤ (2 ^ a' * 5 ^ b' * 7 ^ c') * d := by
    suffices hrec : ∀ k a b c, u - (2 ^ a * 5 ^ b * 7 ^ c) * d = k → 560 ≤ 2 ^ a * 5 ^ b * 7 ^ c →
        (2 ^ a * 5 ^ b * 7 ^ c) * d < u →
        ∃ a0 b0 c0, 560 ≤ 2 ^ a0 * 5 ^ b0 * 7 ^ c0 ∧ (2 ^ a0 * 5 ^ b0 * 7 ^ c0) * d < u ∧
        ∀ a' b' c', 2 ^ a0 * 5 ^ b0 * 7 ^ c0 < 2 ^ a' * 5 ^ b' * 7 ^ c' → u ≤ (2 ^ a' * 5 ^ b' * 7 ^ c') * d by
      exact hrec (u - 560 * d) 4 1 1 (by rfl) (by decide) (by omega)
    intro k
    refine Nat.strongRecOn k (fun k ih => ?_)
    intro a b c hk h560 hlt
    by_cases hex : ∃ a' b' c', 2 ^ a * 5 ^ b * 7 ^ c < 2 ^ a' * 5 ^ b' * 7 ^ c' ∧ (2 ^ a' * 5 ^ b' * 7 ^ c') * d < u
    · rcases hex with ⟨a', b', c', hgt, hlt'⟩
      have hmul_gt : (2 ^ a * 5 ^ b * 7 ^ c) * d < (2 ^ a' * 5 ^ b' * 7 ^ c') * d := Nat.mul_lt_mul_of_pos_right hgt hd_pos
      exact ih (u - (2 ^ a' * 5 ^ b' * 7 ^ c') * d) (by omega) a' b' c' rfl (by omega) hlt'
    · refine ⟨a, b, c, h560, hlt, fun a' b' c' hgt => ?_⟩
      by_cases hlt' : (2 ^ a' * 5 ^ b' * 7 ^ c') * d < u
      · exact absurd ⟨a', b', c', hgt, hlt'⟩ hex
      · omega
  rcases hex_max with ⟨a, b, c, h560, hlt, hmax⟩
  rcases hstep_560 a b c h560 with ⟨a', b', c', hgt, hrat⟩
  have hge_u : u ≤ (2 ^ a' * 5 ^ b' * 7 ^ c') * d := hmax a' b' c' hgt
  have h7u : 7 * u < 8 * ((2 ^ a * 5 ^ b * 7 ^ c) * d) := by
    have h1 : 25 * u ≤ 25 * ((2 ^ a' * 5 ^ b' * 7 ^ c') * d) := Nat.mul_le_mul_left 25 hge_u
    have h2 : 25 * ((2 ^ a' * 5 ^ b' * 7 ^ c') * d) ≤ 28 * ((2 ^ a * 5 ^ b * 7 ^ c) * d) := by
      have := Nat.mul_le_mul_right d hrat
      rw [Nat.mul_assoc 25, Nat.mul_assoc 28] at this; exact this
    omega
  refine ⟨a, b, c, ?_⟩
  let m := 2 ^ a * 5 ^ b * 7 ^ c
  have hlt_m : m * d < u := hlt
  have hmd_pos : 0 < m * d := Nat.mul_pos (by dsimp only [m]; omega) (by dsimp only [d]; omega)
  have hmod : (m * r) % u = u - m * d := by
    have hsum : m * r + m * d = m * u := by
      rw [← Nat.mul_add]
      have hru_eq : r + d = u := by dsimp only [d]; omega
      rw [hru_eq]
    have hre : m * r = (u - m * d) + (m - 1) * u := by
      have h1 : (m - 1) * u + u = m * u := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : u ≤ m * u := Nat.le_mul_of_pos_left u (by dsimp only [m]; omega)
        omega
      omega
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  dsimp only [m] at hmod
  rw [hmod]
  omega

def FU5 : List Rat01 := [(1,6), (1,3), (2,3), (5,6)]

private theorem b5_step0 : checkStep [1,2,5,7] b5K0 b5K1 b5C0 = true := by decide
private theorem b5_step1 : checkStep [1,2,5,7] b5K1 b5K2 b5C1 = true := by decide
private theorem b5_step2 : checkStep [1,2,5,7] b5K2 b5K3 b5C2 = true := by decide
private theorem b5_step3 : checkStep [1,2,5,7] b5K3 b5K4 b5C3 = true := by decide
private theorem b5_step4 : checkStep [1,2,5,7] b5K4 b5K5 b5C4 = true := by decide
private theorem b5_step5 : checkStep [1,2,5,7] b5K5 b5K6 b5C5 = true := by decide
private theorem b5_step6 : checkStep [1,2,5,7] b5K6 b5K7 b5C6 = true := by decide
private theorem b5_step7 : checkStep [1,2,5,7] b5K7 b5K8 b5C7 = true := by decide
private theorem b5_ball  : checkInBall b5K8 FU5 24 = true := by decide
private theorem b5_k8_valid : validK b5K8 = true := by decide

/-- **Block 5.2 (8-Step `{2, 5, 7}` Exact Rational Interval Contraction Certificate)**:
    For any `⟨2, 5, 7⟩`-invariant subset `S ⊆ (0, u)` lying inside `[1/8, 560/561]`,
    every `r ∈ S` lies in `b5K8` (22 closed intervals) and within `< 1/24` of
    `FU5 = {1/6, 1/3, 2/3, 5/6}`. -/
theorem u5_step8_inside_F_ball {u : Nat} {S : Nat → Prop}
    (hu : 2 ≤ u)
    (hS_bound : ∀ r, S r → 0 < r ∧ r < u)
    (hS_K0 : ∀ r, S r → InIntervals b5K0 r u)
    (hS_T2 : ∀ r, S r → S ((2 * r) % u))
    (hS_T5 : ∀ r, S r → S ((5 * r) % u))
    (hS_T7 : ∀ r, S r → S ((7 * r) % u)) :
    ∀ r, S r → InIntervals b5K8 r u ∧ ∃ f ∈ FU5, 24 * ratAbsDiff r u f < u * f.2 := by
  have hstep : ∀ (Ka Kb : List Interval) (C : List (List GapTag)),
      checkStep [1,2,5,7] Ka Kb C = true →
      (∀ r, S r → InIntervals Ka r u) →
      (∀ r, S r → InIntervals Kb r u) := by
    intro Ka Kb C hchk hKa r hSr
    have hb := hS_bound r hSr
    refine step_cert_sound hchk hb.1 hb.2 (fun m hm => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rw [Nat.one_mul, Nat.mod_eq_of_lt hb.2]; exact hKa r hSr
    · exact hKa _ (hS_T2 r hSr)
    · exact hKa _ (hS_T5 r hSr)
    · exact hKa _ (hS_T7 r hSr)
  have hK1 := hstep _ _ _ b5_step0 hS_K0
  have hK2 := hstep _ _ _ b5_step1 hK1
  have hK3 := hstep _ _ _ b5_step2 hK2
  have hK4 := hstep _ _ _ b5_step3 hK3
  have hK5 := hstep _ _ _ b5_step4 hK4
  have hK6 := hstep _ _ _ b5_step5 hK5
  have hK7 := hstep _ _ _ b5_step6 hK6
  have hK8 := hstep _ _ _ b5_step7 hK7
  intro r hSr
  exact ⟨hK8 r hSr, inBall_sound b5_k8_valid b5_ball (by omega) (hK8 r hSr)⟩

private theorem FU5_props_check :
    FU5.all (fun f => 0 < f.2 && 0 < f.1 && f.1 < f.2) &&
    FU5.all (fun f => FU5.any (fun f' => ((2 * f.1) % f.2) * f'.2 == f'.1 * f.2)) &&
    FU5.all (fun f1 => FU5.all (fun f2 =>
      if f1.1 * f2.2 == f2.1 * f1.2 then true
      else f1.2 * f2.2 ≤ 6 * (if f1.1 * f2.2 ≥ f2.1 * f1.2 then f1.1 * f2.2 - f2.1 * f1.2 else f2.1 * f1.2 - f1.1 * f2.2))) &&
    FU5.all (fun f => f.2 ≤ 12 * (if 2 * f.1 ≥ f.2 then 2 * f.1 - f.2 else f.2 - 2 * f.1)) &&
    FU5.all (fun f => f.2 == 3 || f.2 == 6) = true := by decide

/-- **Block 5.3 (Task H U5 — `8 * M(⟨2, 5, 7⟩ mod u) < u` for ALL odd `u > 3` with `gcd(u, 35) = 1`)**: -/
theorem task_h_u5_M_lt_u_div_8 {u x : Nat}
    (hu_gt3 : 3 < u) (hu_odd : u % 2 = 1) (hcop35 : Nat.Coprime u 35)
    (hx : Nat.Coprime x u) :
    ∃ a b c, 8 * ((2 ^ a * 5 ^ b * 7 ^ c * x) % u) < u := by
  refine Classical.byContradiction fun hno => ?_
  have hcop2 : Nat.Coprime 2 u := coprime_two_of_odd hu_odd
  have hcop5 : Nat.Coprime 5 u := (Nat.coprime_mul_iff_right.mp (show Nat.Coprime u (5 * 7) from hcop35)).1.symm
  have hcop7 : Nat.Coprime 7 u := (Nat.coprime_mul_iff_right.mp (show Nat.Coprime u (5 * 7) from hcop35)).2.symm
  let S : Nat → Prop := fun r => ∃ a b c, r = (2 ^ a * 5 ^ b * 7 ^ c * x) % u
  have hS_cop : ∀ r, S r → Nat.Coprime r u := by
    rintro r ⟨a, b, c, rfl⟩
    exact coprime_mod_self (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left a hcop2) (Nat.Coprime.pow_left b hcop5))
        (Nat.Coprime.pow_left c hcop7)) hx)
  have hS_bound : ∀ r, S r → 0 < r ∧ r < u := by
    intro r hSr
    rcases hSr with ⟨a, b, c, rfl⟩
    exact ⟨mod_pos_of_coprime (by omega) (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left a hcop2) (Nat.Coprime.pow_left b hcop5)) (Nat.Coprime.pow_left c hcop7)) hx), Nat.mod_lt _ (by omega)⟩
  have hS_T2 : ∀ r, S r → S ((2 * r) % u) := by
    rintro r ⟨a, b, c, rfl⟩
    refine ⟨a + 1, b, c, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
    have : 2 * (2 ^ a * 5 ^ b * 7 ^ c * x) = 2 ^ a * 2 * 5 ^ b * 7 ^ c * x := by ac_rfl
    rw [this]
  have hS_T5 : ∀ r, S r → S ((5 * r) % u) := by
    rintro r ⟨a, b, c, rfl⟩
    refine ⟨a, b + 1, c, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
    have : 5 * (2 ^ a * 5 ^ b * 7 ^ c * x) = 2 ^ a * (5 ^ b * 5) * 7 ^ c * x := by ac_rfl
    rw [this]
  have hS_T7 : ∀ r, S r → S ((7 * r) % u) := by
    rintro r ⟨a, b, c, rfl⟩
    refine ⟨a, b, c + 1, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
    have : 7 * (2 ^ a * 5 ^ b * 7 ^ c * x) = 2 ^ a * 5 ^ b * (7 ^ c * 7) * x := by ac_rfl
    rw [this]
  have hS_K0 : ∀ r, S r → InIntervals b5K0 r u := by
    intro r hSr
    rcases hSr with ⟨a, b, c, rfl⟩
    have hb := hS_bound _ ⟨a, b, c, rfl⟩
    have hge_eighth : u ≤ 8 * ((2 ^ a * 5 ^ b * 7 ^ c * x) % u) := by
      by_cases hlt : 8 * ((2 ^ a * 5 ^ b * 7 ^ c * x) % u) < u
      · exact absurd ⟨a, b, c, hlt⟩ hno
      · omega
    have hle_tail : 561 * ((2 ^ a * 5 ^ b * 7 ^ c * x) % u) ≤ 560 * u := by
      by_cases hgt : 560 * u < 561 * ((2 ^ a * 5 ^ b * 7 ^ c * x) % u)
      · exfalso
        rcases u5_upper_tail_escape_561 hb.1 hb.2 hgt with ⟨a', b', c', hlt'⟩
        have hmod : (2 ^ a' * 5 ^ b' * 7 ^ c' * ((2 ^ a * 5 ^ b * 7 ^ c * x) % u)) % u =
                    (2 ^ (a' + a) * 5 ^ (b' + b) * 7 ^ (c' + c) * x) % u := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_add, Nat.pow_add, Nat.pow_add]
          have hre : 2 ^ a' * 5 ^ b' * 7 ^ c' * (2 ^ a * 5 ^ b * 7 ^ c * x) =
                     2 ^ a' * 2 ^ a * (5 ^ b' * 5 ^ b) * (7 ^ c' * 7 ^ c) * x := by ac_rfl
          rw [hre]
        rw [hmod] at hlt'
        exact hno ⟨a' + a, b' + b, c' + c, hlt'⟩
      · omega
    refine ⟨((1, 8), (560, 561)), by simp [b5K0], ?_, ?_⟩ <;> dsimp <;> omega
  have hball := u5_step8_inside_F_ball (by omega) hS_bound hS_K0 hS_T2 hS_T5 hS_T7
  have hprops := FU5_props_check
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hprops
  rcases hprops with ⟨⟨⟨⟨hden, hT2⟩, hsep⟩, hhalf⟩, hdenoms⟩
  have hexact := finite_orbit_max_dist_contradiction (by omega) (by omega : 0 < 6)
    (fun f hf => ⟨(hden f hf).1.1, (hden f hf).1.2, (hden f hf).2⟩)
    (fun f hf => hT2 f hf)
    (fun f1 hf1 f2 hf2 hne => by
      have h := hsep f1 hf1 f2 hf2
      simp only [hne, ite_false, decide_eq_true_eq] at h; exact h)
    (fun f hf => by
      have := hhalf f hf
      have : 2 * 6 = 12 := rfl
      omega)
    hS_bound hS_T2
    (fun r hSr => by
      rcases (hball r hSr).2 with ⟨f, hf, hlt⟩
      exact ⟨f, hf, hlt⟩)
  have hSx : S (x % u) := ⟨0, 0, 0, by simp⟩
  rcases hexact (x % u) hSx with ⟨f, hf_mem, heq⟩
  have hcop_r : Nat.Coprime (x % u) u := coprime_mod_self hx
  have hu_dvd_f2 : u ∣ f.2 := by
    have hdvd : u ∣ (x % u) * f.2 := ⟨f.1, by rw [heq, Nat.mul_comm]⟩
    exact hcop_r.symm.dvd_of_dvd_mul_left hdvd
  rcases hdenoms f hf_mem with h3 | h6
  · rw [h3] at hu_dvd_f2; have := Nat.le_of_dvd (by omega) hu_dvd_f2; omega
  · rw [h6] at hu_dvd_f2
    have hle := Nat.le_of_dvd (by omega) hu_dvd_f2
    have hu5 : u = 5 := by omega
    subst hu5
    exact absurd (Nat.mod_eq_zero_of_dvd hu_dvd_f2) (by decide)

/-- **Block 5.4 (Task H U5 — `{a ≤ 32 : gcd(a, u) = 1} ⊆ H` and `8 * p_min < u`)**:
    For every valid witness `hw : IsValidWitness u g` with `u > 3` and `Nat.Coprime u 35`:
    1. `CosetMinBounded u g ((u - 1) / 8)` (so `8 * M(H) < u`),
    2. Every unit `a ≤ 32` lies in `InStab u g a`,
    3. There exists a dirty unit `r` (`g r = false`) with `8 * r < u` (hence `8 * p_min < u`). -/
theorem task_h_u5_le_32_in_stab {u : Nat} {g : Nat → Bool}
    (hw : IsValidWitness u g) (hu_gt3 : 3 < u) (hcop35 : Nat.Coprime u 35) :
    CosetMinBounded u g ((u - 1) / 8) ∧
    (∀ a, 1 ≤ a → a ≤ 32 → Nat.Coprime a u → InStab u g a) ∧
    (∃ r, Nat.Coprime r u ∧ g r = false ∧ 1 ≤ r ∧ 8 * r < u) := by
  have hcop5 : Nat.Coprime 5 u := (Nat.coprime_mul_iff_right.mp (show Nat.Coprime u (5 * 7) from hcop35)).1.symm
  have hcop7 : Nat.Coprime 7 u := (Nat.coprime_mul_iff_right.mp (show Nat.Coprime u (5 * 7) from hcop35)).2.symm
  have h2_stab : InStab u g 2 := two_in_stab hw
  have h5_stab : InStab u g 5 := u1_le_eight_in_stab hw (by omega) (by omega) hcop5
  have h7_stab : InStab u g 7 := u1_le_eight_in_stab hw (by omega) (by omega) hcop7
  have hM : CosetMinBounded u g ((u - 1) / 8) := by
    intro x hx
    rcases task_h_u5_M_lt_u_div_8 hu_gt3 hw.u_odd hcop35 hx with ⟨a, b, c, hlt⟩
    have hstab : InStab u g (2 ^ a * 5 ^ b * 7 ^ c) :=
      stab_mul (stab_mul (stab_pow h2_stab a) (stab_pow h5_stab b)) (stab_pow h7_stab c)
    have hpos : 1 ≤ ((2 ^ a * 5 ^ b * 7 ^ c) * x) % u :=
      mod_pos_of_coprime (by omega) (Nat.Coprime.mul_left hstab.1 hx)
    exact ⟨2 ^ a * 5 ^ b * 7 ^ c, hstab, hpos, by omega⟩
  refine ⟨hM, ?_, ?_⟩
  · intro a ha1 ha32 ha_cop
    have hbound : a * ((u - 1) / 8) < 4 * u := by
      have h32 : 32 * ((u - 1) / 8) < 4 * u := by omega
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right ((u - 1) / 8) ha32) h32
    exact u1_reverse_absorption hw hM ha_cop one_in_stab ha1 (by rw [Nat.one_mul]) hbound
  · rcases hw.g_nontrivial with ⟨x, hx_cop, hgx⟩
    rcases hM x hx_cop with ⟨h, hh, hr_pos, hr_le⟩
    let r := (h * x) % u
    have hr_cop : Nat.Coprime r u := coprime_mod_self (Nat.Coprime.mul_left hh.1 hx_cop)
    have hgr : g r = false := by
      rw [hw.g_periodic r (h * x) hr_cop (Nat.mod_mod (h * x) u), hh.2 x hx_cop, hgx]
    exact ⟨r, hr_cop, hgr, hr_pos, by omega⟩

end MO516491.TaskJUnconditionalClosure

/-! ## Section 9: Mandatory Standard Axiom Audit (`#print axioms` for all 21 Top-Level Theorems) -/

#print axioms MO516491.TaskJUnconditionalClosure.reef_mod24_eq_23
#print axioms MO516491.TaskJUnconditionalClosure.reef_qnr_prime_dvd_u
#print axioms MO516491.TaskJUnconditionalClosure.reef_q23_qnr_primorial_dvd_u
#print axioms MO516491.TaskJUnconditionalClosure.dvd_two_pow_add_one_of_odd_dvd
#print axioms MO516491.TaskJUnconditionalClosure.j2_2_mersenne_family_killed
#print axioms MO516491.TaskJUnconditionalClosure.mersenne_23_no_solution
#print axioms MO516491.TaskJUnconditionalClosure.mersenne_23_pmin_impossible_ge_6486
#print axioms MO516491.TaskJUnconditionalClosure.upper_tail_ratio_le_32_27
#print axioms MO516491.TaskJUnconditionalClosure.step12_inside_F_ball
#print axioms MO516491.TaskJUnconditionalClosure.finite_orbit_max_dist_contradiction
#print axioms MO516491.TaskJUnconditionalClosure.two_three_M_lt_u_div_6
#print axioms MO516491.TaskJUnconditionalClosure.pmin_ge_29_of_not_three_dvd_u
#print axioms MO516491.TaskJUnconditionalClosure.pmin_eq_23_imp_three_dvd_u
#print axioms MO516491.TaskJUnconditionalClosure.pmin_eq_23_u_ge_6486_imp_373065_dvd_u
#print axioms MO516491.TaskJUnconditionalClosure.forced_divisor_of_cover
#print axioms MO516491.TaskJUnconditionalClosure.q23_forced_divisors_37_53_67_79_103
#print axioms MO516491.TaskJUnconditionalClosure.reef_dyadic_shift_escape
#print axioms MO516491.TaskJUnconditionalClosure.u5_upper_tail_ratio_le_28_25
#print axioms MO516491.TaskJUnconditionalClosure.u5_step8_inside_F_ball
#print axioms MO516491.TaskJUnconditionalClosure.task_h_u5_M_lt_u_div_8
#print axioms MO516491.TaskJUnconditionalClosure.task_h_u5_le_32_in_stab
