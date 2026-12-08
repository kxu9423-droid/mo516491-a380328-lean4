import OeisA380328.ArbitraryPrimePowers

namespace OeisA380328

/-!
### Section 27: Exact Necessity & Sufficiency of `InCleanClosure u` (Theorems 95–96)

A natural strategic question for MathOverflow #516491 is whether abstracting away the odd
modulus `M = 2n - 1` into the `M`-free clean semigroup closure `InCleanClosure u` loses
information compared to the original periodicity condition `IsValidPeriod n (2 * u)`.

Here we prove that **ZERO information is lost** for the Divisibility Property at any odd
half-period `u` (`3 ∣ u`):

- **Theorem 95 (`exists_counterexample_of_not_full_clean_closure`)**:
  If `InCleanClosure u ≠ (ℤ/uℤ)ˣ` for an odd `u ≥ 3` with `3 ∣ u`, then the explicit
  constructive-via-product odd integer
    `M = u * ∏ { r prime ≤ 4 * u : gcd(r, u) = 1 ∧ ∀ m ≤ 4*u/r, gcd(m, u) = 1 → (m*r) % u ∉ InCleanClosure u }`
  defines `n = (M + 1) / 2` such that `3 ∣ (2 * n - 1)`, `IsValidPeriod n (2 * u)` holds,
  and the least missing element `r₀` of `InCleanClosure u` is a prime dividing `2 * n - 1`
  with `r₀ ≤ 4 * u` and `¬ (r₀ ∣ 2 * u)`!

- **Theorem 96 (`divisibility_iff_full_clean_closure`)**:
  For EVERY odd `u ≥ 3` with `3 ∣ u`:
  `(∀ n, 1 ≤ n → 3 ∣ (2 * n - 1) → IsValidPeriod n (2 * u) → ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 4 * u → r ∣ 2 * u)`
  **`↔`**
  `(∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a)`!

Consequently, ANY proof of the Divisibility Property for all valid even periods `q = 2 * u`
MUST necessarily prove `InCleanClosure u = (ℤ/uℤ)ˣ`.
-/

/-- A prime `r` is `DirtyPrime u r` if `gcd(r, u) = 1` and NO coprime multiple `m * r ≤ 4 * u`
lands in `InCleanClosure u` modulo `u`. -/
def DirtyPrime (u r : Nat) : Prop :=
  IsPrime r ∧ Nat.gcd r u = 1 ∧
    ∀ m, 1 ≤ m → m * r ≤ 4 * u → Nat.gcd m u = 1 → ¬ InCleanClosure u ((m * r) % u)

/-- Product of all `DirtyPrime u r` for `1 ≤ r ≤ N`. -/
private noncomputable def prodDirty (u : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    letI := Classical.propDecidable (DirtyPrime u (k + 1))
    if DirtyPrime u (k + 1) then (k + 1) * prodDirty u k else prodDirty u k

private theorem dirtyPrime_odd {u r : Nat} (hu : 3 ≤ u) (hu_odd : u % 2 = 1)
    (h : DirtyPrime u r) : r % 2 = 1 := by
  by_cases h2 : r = 2
  · exfalso
    subst h2
    have h2_in : InCleanClosure u 2 := by
      have h2_dvd : 2 ∣ 1 + 1 * u := ⟨(u + 1) / 2, by omega⟩
      have hres := InCleanClosure.of_dvd (u := u) InCleanClosure.one (c := 1) (d := 2) (by decide) h2_dvd
        (by rw [Nat.mod_eq_of_lt (by omega : 2 < u)]; decide)
      rwa [Nat.mod_eq_of_lt (by omega : 2 < u)] at hres
    have hnot := h.2.2 1 (by decide) (by omega) (by simp)
    rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega : 2 < u)] at hnot
    exact hnot h2_in
  · rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · exfalso
      have hd2 : 2 ∣ r := Nat.dvd_of_mod_eq_zero h0
      rcases h.1.2 2 hd2 with h21 | h2r <;> omega
    · exact h1

private theorem prodDirty_odd {u : Nat} (hu : 3 ≤ u) (hu_odd : u % 2 = 1) (N : Nat) :
    prodDirty u N % 2 = 1 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [prodDirty]
    split
    · rename_i hdirty
      have hk_odd := dirtyPrime_odd hu hu_odd hdirty
      rw [Nat.mul_mod, hk_odd, ih]
    · exact ih

private theorem dirtyPrime_dvd_prodDirty {u r N : Nat} (hrN : r ≤ N) (hr : DirtyPrime u r) :
    r ∣ prodDirty u N := by
  induction N with
  | zero =>
    have := hr.1.1; omega
  | succ k ih =>
    simp only [prodDirty]
    split
    · by_cases hreq : r = k + 1
      · subst hreq; exact Nat.dvd_mul_right (k + 1) _
      · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) (k + 1)
    · rename_i hnot
      have hne : r ≠ k + 1 := fun heq => hnot (heq ▸ hr)
      exact ih (by omega)

private theorem prime_dvd_prodDirty_imp {u q N : Nat} (hq : IsPrime q)
    (hdvd : q ∣ prodDirty u N) : q ≤ N ∧ DirtyPrime u q := by
  induction N with
  | zero =>
    simp only [prodDirty] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    have := hq.1; omega
  | succ k ih =>
    simp only [prodDirty] at hdvd
    split at hdvd
    · rename_i hdirty
      rcases prime_dvd_mul hq hdvd with hqk | hqprod
      · rcases hdirty.1.2 q hqk with hq1 | hqeq
        · have := hq.1; omega
        · subst hqeq; exact ⟨Nat.le_refl _, hdirty⟩
      · rcases ih hqprod with ⟨hle, hd⟩
        exact ⟨by omega, hd⟩
    · rcases ih hdvd with ⟨hle, hd⟩
      exact ⟨by omega, hd⟩

private theorem inCleanClosure_of_not_dirtyPrime {u x : Nat} (hu : 3 ≤ u)
    (hx1 : 1 ≤ x) (hx4u : x ≤ 4 * u) (hxcop : Nat.gcd x u = 1)
    (hno : ∀ q, IsPrime q → q ∣ x → ¬ DirtyPrime u q) :
    InCleanClosure u (x % u) := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      rw [Nat.mod_eq_of_lt (by omega : 1 < u)]
      exact InCleanClosure.one
    · have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd hn2 with ⟨q, hq, hqdvd⟩
      have hq2 : 2 ≤ q := hq.1
      rcases hqdvd with ⟨y, hy_eq⟩
      have hy_pos : 1 ≤ y := by
        by_cases h0 : y = 0; · rw [h0, Nat.mul_zero] at hy_eq; omega
        · omega
      have hq_cop : Nat.gcd q u = 1 := by
        have hd : Nat.gcd q u ∣ Nat.gcd n u :=
          Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left q u) ⟨y, hy_eq⟩) (Nat.gcd_dvd_right q u)
        rw [hxcop] at hd
        have hpos : 0 < Nat.gcd q u := Nat.gcd_pos_of_pos_left u (by omega)
        have := Nat.le_of_dvd (by omega) hd; omega
      have hnot_dirty : ¬ DirtyPrime u q := hno q hq ⟨y, hy_eq⟩
      -- Since q is prime and gcd(q, u) = 1 and ¬ DirtyPrime u q, some coprime multiple m*q ≤ 4*u is in InCleanClosure u!
      have hq_in : InCleanClosure u (q % u) := by
        have hex : ∃ m, 1 ≤ m ∧ m * q ≤ 4 * u ∧ Nat.gcd m u = 1 ∧ InCleanClosure u ((m * q) % u) := by
          apply Classical.byContradiction
          intro hneg
          apply hnot_dirty
          refine ⟨hq, hq_cop, fun m hm1 hmq hmcop hin => hneg ⟨m, hm1, hmq, hmcop, hin⟩⟩
        rcases hex with ⟨m, hm1, hmq, hmcop, hin⟩
        have hmq_cop : Nat.gcd (m * q) u = 1 := gcd_mul_eq_one (by omega) hmcop hq_cop
        have hmq_lt : m * q < 4 * u := by
          by_cases heq : m * q = 4 * u
          · exfalso
            have hu_dvd : u ∣ m * q := ⟨4, by rw [heq, Nat.mul_comm]⟩
            have hg : u ∣ Nat.gcd (m * q) u := Nat.dvd_gcd hu_dvd (Nat.dvd_refl u)
            rw [hmq_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
          · omega
        let c := (m * q) / u
        have hc3 : c ≤ 3 := by
          have hlt : c < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm u 4]; exact hmq_lt)
          omega
        have hdiv : u * c + (m * q) % u = m * q := Nat.div_add_mod (m * q) u
        have hqdvd_shift : q ∣ (m * q) % u + c * u := by
          have heq : (m * q) % u + c * u = m * q := by rw [Nat.mul_comm c u]; omega
          rw [heq]; exact Nat.dvd_mul_left q m
        have hq_mod_ne0 : q % u ≠ 0 := by
          intro h0
          have hd : u ∣ q := Nat.dvd_of_mod_eq_zero h0
          have hg : u ∣ Nat.gcd q u := Nat.dvd_gcd hd (Nat.dvd_refl u)
          rw [hq_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
        exact InCleanClosure.of_dvd (u := u) hin hc3 hqdvd_shift hq_mod_ne0
      by_cases hy1 : y = 1
      · subst hy1; rw [Nat.mul_one] at hy_eq; rw [hy_eq]; exact hq_in
      · have hy_lt : y < n := by
          have : 2 * y ≤ q * y := Nat.mul_le_mul_right y hq2; omega
        have hy_cop : Nat.gcd y u = 1 := by
          have hd : Nat.gcd y u ∣ Nat.gcd n u :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left y u) ⟨q, by rw [Nat.mul_comm]; exact hy_eq⟩) (Nat.gcd_dvd_right y u)
          rw [hxcop] at hd
          have hpos : 0 < Nat.gcd y u := Nat.gcd_pos_of_pos_left u (by omega)
          have := Nat.le_of_dvd (by omega) hd; omega
        have hy_no : ∀ q', IsPrime q' → q' ∣ y → ¬ DirtyPrime u q' :=
          fun q' hq' hd' => hno q' hq' (Nat.dvd_trans hd' ⟨q, by rw [Nat.mul_comm]; exact hy_eq⟩)
        have hy_in : InCleanClosure u (y % u) := ih y hy_lt hy_pos (by omega) hy_cop hy_no
        have hprod_le : (q % u) * (y % u) ≤ 4 * u := by
          calc (q % u) * (y % u) ≤ q * y := Nat.mul_le_mul (Nat.mod_le q u) (Nat.mod_le y u)
            _ = n := hy_eq.symm
            _ ≤ 4 * u := hx4u
        have hmod_eq : ((q % u) * (y % u)) % u = n % u := by
          rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← hy_eq]
        have hn_mod_ne0 : n % u ≠ 0 := by
          intro h0
          have hd : u ∣ n := Nat.dvd_of_mod_eq_zero h0
          have hg : u ∣ Nat.gcd n u := Nat.dvd_gcd hd (Nat.dvd_refl u)
          rw [hxcop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
        have hres := InCleanClosure.of_mul (u := u) hq_in hy_in hprod_le (by rw [hmod_eq]; exact hn_mod_ne0)
        rwa [hmod_eq] at hres

/-- **Theorem 95 (Explicit Counterexample Construction Whenever `InCleanClosure u` Is Not Full)**:
For EVERY odd `u ≥ 3` with `3 ∣ u`, if `InCleanClosure u ≠ (ℤ/uℤ)ˣ`, then there exist `n ≥ 1`
with `3 ∣ (2 * n - 1)` and `IsValidPeriod n (2 * u)` AND a prime `r ∣ (2 * n - 1)` with
`r ≤ 4 * u` and `¬ r ∣ 2 * u`! -/
theorem exists_counterexample_of_not_full_clean_closure {u : Nat}
    (hu : 3 ≤ u) (hu_odd : u % 2 = 1) (h3u : 3 ∣ u)
    (hnot_full : ¬ ∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a) :
    ∃ n, 1 ≤ n ∧ 3 ∣ (2 * n - 1) ∧ IsValidPeriod n (2 * u) ∧
      ∃ r, IsPrime r ∧ r ∣ (2 * n - 1) ∧ r ≤ 4 * u ∧ ¬ r ∣ 2 * u := by
  -- Extract least missing coprime residue r0 ∈ (1, u)
  have hex_miss : ∃ a, 1 ≤ a ∧ a < u ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a := by
    apply Classical.byContradiction
    intro hneg
    apply hnot_full
    intro a ha1 hau hacop
    apply Classical.byContradiction
    intro hna
    exact hneg ⟨a, ha1, hau, hacop, hna⟩
  have hleast : ∃ r0, (1 ≤ r0 ∧ r0 < u ∧ Nat.gcd r0 u = 1 ∧ ¬ InCleanClosure u r0) ∧
      ∀ x, 1 ≤ x → x < r0 → Nat.gcd x u = 1 → InCleanClosure u x := by
    rcases hex_miss with ⟨a0, ha0⟩
    have hgo : ∀ m, (1 ≤ m ∧ m < u ∧ Nat.gcd m u = 1 ∧ ¬ InCleanClosure u m) →
        ∃ r0, (1 ≤ r0 ∧ r0 < u ∧ Nat.gcd r0 u = 1 ∧ ¬ InCleanClosure u r0) ∧
          ∀ x, 1 ≤ x → x < r0 → Nat.gcd x u = 1 → InCleanClosure u x := by
      intro m
      induction m using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        by_cases hmin : ∀ x, 1 ≤ x → x < k → Nat.gcd x u = 1 → InCleanClosure u x
        · exact ⟨k, hk, hmin⟩
        · have hex_lt : ∃ x, 1 ≤ x ∧ x < k ∧ Nat.gcd x u = 1 ∧ ¬ InCleanClosure u x := by
            apply Classical.byContradiction
            intro hneg
            apply hmin
            intro x hx1 hxk hxcop
            apply Classical.byContradiction
            intro hnx
            exact hneg ⟨x, hx1, hxk, hxcop, hnx⟩
          rcases hex_lt with ⟨x, hx1, hxk, hxcop, hnx⟩
          exact ih x hxk ⟨hx1, Nat.lt_trans hxk hk.2.1, hxcop, hnx⟩
    exact hgo a0 ha0
  rcases hleast with ⟨r0, ⟨hr0_1, hr0_u, hr0_cop, hr0_not⟩, hr0_min⟩
  have hr0_prime : IsPrime r0 :=
    inCleanClosure_least_missing_is_prime hu hr0_1 hr0_u hr0_cop hr0_not hr0_min
  have hr0_dirty : DirtyPrime u r0 := by
    refine ⟨hr0_prime, hr0_cop, fun m hm1 hmr0 hmcop hin => ?_⟩
    have hmr0_cop : Nat.gcd (m * r0) u = 1 := gcd_mul_eq_one (by omega) hmcop hr0_cop
    have hmr0_lt : m * r0 < 4 * u := by
      by_cases heq : m * r0 = 4 * u
      · exfalso
        have hu_dvd : u ∣ m * r0 := ⟨4, by rw [heq, Nat.mul_comm]⟩
        have hg : u ∣ Nat.gcd (m * r0) u := Nat.dvd_gcd hu_dvd (Nat.dvd_refl u)
        rw [hmr0_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
      · omega
    let c := (m * r0) / u
    have hc3 : c ≤ 3 := by
      have hlt : c < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm u 4]; exact hmr0_lt)
      omega
    have hdiv : u * c + (m * r0) % u = m * r0 := Nat.div_add_mod (m * r0) u
    have hdvd_shift : r0 ∣ (m * r0) % u + c * u := by
      have heq : (m * r0) % u + c * u = m * r0 := by rw [Nat.mul_comm c u]; omega
      rw [heq]; exact Nat.dvd_mul_left r0 m
    have hr0_in := InCleanClosure.of_dvd (u := u) hin hc3 hdvd_shift (by rw [Nat.mod_eq_of_lt hr0_u]; omega)
    rw [Nat.mod_eq_of_lt hr0_u] at hr0_in
    exact hr0_not hr0_in
  -- Construct M = u * prodDirty u (4 * u) and n = (M + 1) / 2!
  let P := prodDirty u (4 * u)
  have hP_odd : P % 2 = 1 := prodDirty_odd hu hu_odd (4 * u)
  let M := u * P
  have hM_odd : M % 2 = 1 := by
    dsimp only [M]; rw [Nat.mul_mod, hu_odd, hP_odd]
  have hM_ge3 : 3 ≤ M := by
    have hP_pos : 1 ≤ P := by omega
    have : u * 1 ≤ u * P := Nat.mul_le_mul_left u hP_pos
    omega
  let n := (M + 1) / 2
  have hn1 : 1 ≤ n := by dsimp only [n]; omega
  have h2n1 : 2 * n - 1 = M := by dsimp only [n]; omega
  have h3M : 3 ∣ 2 * n - 1 := by rw [h2n1]; exact Nat.dvd_mul_right_of_dvd h3u P
  -- Core equivalence on coprime x ∈ [1, 4*u]: 1 < gcd(x, M) ↔ ¬ InCleanClosure u (x % u)
  have hcop_iff : ∀ x, 1 ≤ x → x ≤ 4 * u → Nat.gcd x u = 1 →
      (1 < Nat.gcd x M ↔ ¬ InCleanClosure u (x % u)) := by
    intro x hx1 hx4u hxcop
    constructor
    · intro hgt
      rcases exists_prime_dvd hgt with ⟨q, hq, hqg⟩
      have hqx : q ∣ x := Nat.dvd_trans hqg (Nat.gcd_dvd_left x M)
      have hqM : q ∣ M := Nat.dvd_trans hqg (Nat.gcd_dvd_right x M)
      have hq_not_u : ¬ q ∣ u := by
        intro hqu
        have hd : q ∣ Nat.gcd x u := Nat.dvd_gcd hqx hqu
        rw [hxcop] at hd; have := Nat.le_of_dvd (by decide) hd; have := hq.1; omega
      have hqP : q ∣ P := by
        rcases prime_dvd_mul hq hqM with hqu | hqp
        · exact absurd hqu hq_not_u
        · exact hqp
      have hq_dirty : DirtyPrime u q := (prime_dvd_prodDirty_imp hq hqP).2
      rcases hqx with ⟨m, hm_eq⟩
      have hm1 : 1 ≤ m := by
        by_cases h0 : m = 0; · rw [h0, Nat.mul_zero] at hm_eq; omega
        · omega
      have hm_cop : Nat.gcd m u = 1 := by
        have hd : Nat.gcd m u ∣ Nat.gcd x u :=
          Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left m u) ⟨q, by rw [Nat.mul_comm]; exact hm_eq⟩) (Nat.gcd_dvd_right m u)
        rw [hxcop] at hd
        have hpos : 0 < Nat.gcd m u := Nat.gcd_pos_of_pos_left u (by omega)
        have := Nat.le_of_dvd (by omega) hd; omega
      have hmq_eq : m * q = x := by rw [Nat.mul_comm]; exact hm_eq.symm
      rw [← hmq_eq]
      exact hq_dirty.2.2 m hm1 (hmq_eq ▸ hx4u) hm_cop
    · intro hnot_in
      by_cases hgt : 1 < Nat.gcd x M
      · exact hgt
      · exfalso
        have hgcd1 : Nat.gcd x M = 1 := by
          have hpos : 0 < Nat.gcd x M := Nat.gcd_pos_of_pos_left M (by omega)
          omega
        have hno_dirty : ∀ q, IsPrime q → q ∣ x → ¬ DirtyPrime u q := by
          intro q hq hqx hdirty
          have hq_le : q ≤ 4 * u := Nat.le_trans (Nat.le_of_dvd (by omega) hqx) hx4u
          have hqP : q ∣ P := dirtyPrime_dvd_prodDirty hq_le hdirty
          have hqM : q ∣ M := Nat.dvd_mul_left_of_dvd hqP u
          have hqg : q ∣ Nat.gcd x M := Nat.dvd_gcd hqx hqM
          rw [hgcd1] at hqg
          have := Nat.le_of_dvd (by decide) hqg; have := hq.1; omega
        exact hnot_in (inCleanClosure_of_not_dirtyPrime hu hx1 hx4u hxcop hno_dirty)
  -- Verify IsValidPeriod n (2 * u) via isValidPeriod_iff_coprime_of_dvd_three
  have hvalid : IsValidPeriod n (2 * u) := by
    rw [isValidPeriod_iff_coprime_of_dvd_three n (2 * u) hn1 h3M]
    refine ⟨by omega, by omega, fun j hj1 hj2u => ?_⟩
    rw [h2n1]
    by_cases hjcop : Nat.gcd j u = 1
    · have hj2_cop : Nat.gcd (j + 2 * u) u = 1 := by
        rw [Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]; exact hjcop
      change 1 < Nat.gcd j M ↔ 1 < Nat.gcd (j + 2 * u) M
      rw [hcop_iff j hj1 (by omega) hjcop, hcop_iff (j + 2 * u) (by omega) (by omega) hj2_cop]
      rw [Nat.add_mul_mod_self_right]
    · have hgu_gt1 : 1 < Nat.gcd j u := by
        have hpos : 0 < Nat.gcd j u := Nat.gcd_pos_of_pos_left u (by omega)
        omega
      have hgu2_eq : Nat.gcd (j + 2 * u) u = Nat.gcd j u := by
        rw [Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]
      have h1 : 1 < Nat.gcd j M := by
        have hd : Nat.gcd j u ∣ Nat.gcd j M :=
          Nat.dvd_gcd (Nat.gcd_dvd_left j u) (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right j u) P)
        have hpos : 0 < Nat.gcd j M := Nat.gcd_pos_of_pos_left M (by omega)
        have := Nat.le_of_dvd hpos hd; omega
      have h2 : 1 < Nat.gcd (j + 2 * u) M := by
        have hd : Nat.gcd (j + 2 * u) u ∣ Nat.gcd (j + 2 * u) M :=
          Nat.dvd_gcd (Nat.gcd_dvd_left _ u) (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right _ u) P)
        have hpos : 0 < Nat.gcd (j + 2 * u) M := Nat.gcd_pos_of_pos_left M (by omega)
        have := Nat.le_of_dvd hpos hd; omega
      exact ⟨fun _ => h2, fun _ => h1⟩
  -- Witness r0 ∣ M, r0 ≤ 4 * u, ¬ r0 ∣ 2 * u
  refine ⟨n, hn1, h3M, hvalid, r0, hr0_prime, ?_, by omega, ?_⟩
  · rw [h2n1]
    exact Nat.dvd_mul_left_of_dvd (dirtyPrime_dvd_prodDirty (by omega) hr0_dirty) u
  · intro hr0_2u
    rcases prime_dvd_mul hr0_prime hr0_2u with hr0_2 | hr0_u'
    · have hodd := dirtyPrime_odd hu hu_odd hr0_dirty
      have := Nat.le_of_dvd (by decide) hr0_2
      have := hr0_prime.1; omega
    · have hg : r0 ∣ Nat.gcd r0 u := Nat.dvd_gcd (Nat.dvd_refl r0) hr0_u'
      rw [hr0_cop] at hg; have := Nat.le_of_dvd (by decide) hg; have := hr0_prime.1; omega

/-- **Theorem 96 (Exact Equivalence: MO #516491 Divisibility Property at `q = 2*u` ↔ Full Clean Closure)**:
For EVERY odd `u ≥ 3` with `3 ∣ u`, the MO #516491 Divisibility Property across all valid
periods `q = 2 * u` is **100% equivalent** to `InCleanClosure u = (ℤ/uℤ)ˣ`! -/
theorem divisibility_iff_full_clean_closure {u : Nat}
    (hu : 3 ≤ u) (hu_odd : u % 2 = 1) (h3u : 3 ∣ u) :
    (∀ n, 1 ≤ n → 3 ∣ (2 * n - 1) → IsValidPeriod n (2 * u) →
      ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 4 * u → r ∣ 2 * u)
    ↔ (∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a) := by
  constructor
  · intro hdiv
    apply Classical.byContradiction
    intro hnot_full
    rcases exists_counterexample_of_not_full_clean_closure hu hu_odd h3u hnot_full with
      ⟨n, hn1, h3M, hv, r, hr_prime, hrM, hr4u, hr_not⟩
    exact hr_not (hdiv n hn1 h3M hv r hr_prime hrM hr4u)
  · intro hfull n hn1 h3M hv r hr_prime hrM hr4u
    have hhalf : (2 * u) / 2 = u := Nat.mul_div_cancel_left u (by decide)
    exact divisibility_of_full_clean_closure n (2 * u) hn1 h3M hv
      (fun a ha1 hau hacop => by rw [hhalf] at hau hacop ⊢; exact hfull a ha1 hau hacop)
      r hr_prime hrM (by omega)

end OeisA380328
