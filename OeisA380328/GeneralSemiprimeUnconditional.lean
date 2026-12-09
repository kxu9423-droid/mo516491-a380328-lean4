import OeisA380328.UniversalCascade
import OeisA380328.SemiprimeSieve

namespace OeisA380328

/-!
## Section 39: Unconditional Resolution of All Odd Semiprimes `u = q * p` with `4 * q < p`

Combining the **Universal Stabilizer Cascade Engine** (`UniversalCascade.lean`) with a streamlined
**2-adic Shift Injection** (`SemiprimeSieve.lean`), we prove **unconditionally** that:

> For **EVERY** pair of odd primes `3 ≤ q < p` satisfying `4 * q < p`,
> `InCleanClosure (q * p) = (ℤ / qpℤ)ˣ`, and the full MO #516491 Divisibility Property holds
> at every valid period with half-period `q' / 2 = q * p`.

### Proof Summary (3 Regimes for Least Missing Prime `r`)
Suppose `¬ FullCleanClosure (q * p)` and let `r` be the least missing unit (`IsPrime r`, `r < q * p`,
`gcd(r, q * p) = 1`). Since `4 * q < p` and `q ≥ 3`, we have `p ≥ 13` and `q * p ≥ 39`.
1. **`r ≤ 8`** (`r ∈ {2, 3, 5, 7}`): Eliminated directly using `a₁ = r - (q * p) % r`, with
   `Y = (t + r) / 2` handling the only `q ∣ a₁` subcases `(q, r, a₁) ∈ {(3,5,3), (3,7,3), (3,7,6), (5,7,5)}`.
2. **`9 ≤ r ≤ p`**: Let `m₁ * r = q * p + a₁` with `1 ≤ a₁ < r`.
   - If `q ∤ a₁`: since `a₁ < r ≤ p`, `gcd(a₁, q * p) = 1`, so `a₁ ∈ InCleanClosure (q * p)` and
     `InCleanClosure.of_dvd` (`c = 1`) puts `r ∈ InCleanClosure (q * p)` immediately.
   - If `q ∣ a₁`: write `a₁ = 2^v * t` (`t` odd). Since `q` is odd, `q ∣ t`, so `t ≥ q ≥ 3`,
     `2^v ≤ a₁ / q < r / q`, and `Y = (t + r) / 2 < r ≤ p` satisfies `q ∤ Y`, hence
     `Y ∈ InCleanClosure (q * p)`. Multiplying by `2^(v+1)` gives `X = a₁ + 2^v * r`.
     Since `r ∣ X + q * p`, we must have `X ≥ 3 * q * p`, forcing
     `r^2 + q * r > 3 * q^2 * p ⇒ r^2 > (3 * q^2 - q) * p > 4 * q * p`.
     Then `inCleanClosure_full_of_semiprime_of_r_bound` closes this regime!
3. **`p < r`**: Every unit `< p` lies in `InCleanClosure (q * p)`. Running
   `stabilizer_cascade_to_bound_general` up to `B = p - 1` makes every unit `< p` a stabilizer, and
   `stabilizer_cascade_step_general` at `B = p - 1`, `a = r` yields `g ∈ IsStabilizer (q * p)` with
   `p * ((g * r) % (q * p)) ≤ 4 * q * p`, so `1 ≤ y ≤ 4 * q < p < r`. Since `y ∈ InCleanClosure (q * p)`,
   multiplying by `g⁻¹` puts `r ∈ InCleanClosure (q * p)`, contradiction!
-/

private theorem odd_of_prime_ge3 {q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) : q % 2 = 1 := by
  by_cases h2 : q % 2 = 0
  · have := hq.2 2 (Nat.dvd_of_mod_eq_zero h2); omega
  · omega

private theorem gcd_semiprime_lt_p {q p h : Nat} (hq : IsPrime q) (hp : IsPrime p)
    (hh1 : 1 ≤ h) (hhp : h < p) (hhq : h % q ≠ 0) :
    Nat.gcd h (q * p) = 1 := by
  have hcq : Nat.gcd h q = 1 := by
    apply gcd_prime_eq_one_of_not_dvd hq
    intro hdvd; exact hhq (Nat.mod_eq_zero_of_dvd hdvd)
  have hcp : Nat.gcd h p = 1 := by
    apply gcd_prime_eq_one_of_not_dvd hp
    intro hdvd
    have := Nat.le_of_dvd hh1 hdvd
    omega
  rw [Nat.gcd_comm] at hcq hcp ⊢
  exact gcd_mul_eq_one hh1 hcq hcp

private theorem mmod_l_s (a b m : Nat) : (a % m * b) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mmod_r_s (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem gcd_mod_eq_one_s {a u : Nat} (h : Nat.gcd a u = 1) :
    Nat.gcd (a % u) u = 1 := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

private theorem coprime_mul_mod_ne_zero_s {u g a : Nat} (_hu : 2 ≤ u)
    (hg : Nat.gcd g u = 1) (ha1 : 1 ≤ a) (hau : a < u) :
    (g * a) % u ≠ 0 := by
  intro h0
  have hdvd : u ∣ g * a := Nat.dvd_of_mod_eq_zero h0
  have hg_sym : Nat.gcd u g = 1 := by rw [Nat.gcd_comm]; exact hg
  have hdu : u ∣ a := Nat.Coprime.dvd_of_dvd_mul_left hg_sym hdvd
  have hle := Nat.le_of_dvd ha1 hdu
  omega


private theorem pow_two_gcd_eq_one {q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) (v : Nat) :
    Nat.gcd (2 ^ v) q = 1 := by
  have hcop2q : Nat.gcd 2 q = 1 :=
    gcd_prime_eq_one_of_not_dvd hq (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
  induction v with
  | zero => simp
  | succ k ihk =>
    rw [Nat.pow_succ]
    exact gcd_mul_eq_one (by omega) ihk hcop2q

private theorem least_missing_unit {u : Nat} (hu : 3 ≤ u)
    (hnot : ¬ (∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a)) :
    ∃ r, IsPrime r ∧ 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ ¬ InCleanClosure u r ∧
      (∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x) := by
  have hex : ∃ a, 1 ≤ a ∧ a < u ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a := by
    by_cases hnone : ∀ a, ¬ (1 ≤ a ∧ a < u ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a)
    · exact absurd (fun a ha1 hau hcop => by
        by_cases hin : InCleanClosure u a
        · exact hin
        · exact absurd ⟨ha1, hau, hcop, hin⟩ (hnone a)) hnot
    · rcases Classical.not_forall.mp hnone with ⟨a, ha⟩
      exact ⟨a, Classical.not_not.mp ha⟩
  rcases hex with ⟨a0, ha0⟩
  have hmin_ex : ∃ r, 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ ¬ InCleanClosure u r ∧
      (∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x) := by
    induction a0 using Nat.strongRecOn with
    | ind n ih =>
      by_cases hmin : ∀ x, 1 ≤ x → x < n → Nat.gcd x u = 1 → InCleanClosure u x
      · exact ⟨n, ha0.1, ha0.2.1, ha0.2.2.1, ha0.2.2.2, hmin⟩
      · have hnot' : ∃ x, x < n ∧ 1 ≤ x ∧ x < u ∧ Nat.gcd x u = 1 ∧ ¬ InCleanClosure u x := by
          by_cases hno : ∀ x, ¬ (x < n ∧ 1 ≤ x ∧ x < u ∧ Nat.gcd x u = 1 ∧ ¬ InCleanClosure u x)
          · exfalso; apply hmin; intro x hx1 hxn hcop_x
            by_cases hin : InCleanClosure u x
            · exact hin
            · exact absurd ⟨hxn, hx1, by omega, hcop_x, hin⟩ (hno x)
          · rcases Classical.not_forall.mp hno with ⟨x, hx⟩
            exact ⟨x, Classical.not_not.mp hx⟩
        rcases hnot' with ⟨x, hxn, hx1, hxu, hcop_x, hx_not⟩
        exact ih x hxn ⟨hx1, hxu, hcop_x, hx_not⟩
  rcases hmin_ex with ⟨r, hr1, hru, hrcop, hrnot, hrmin⟩
  exact ⟨r, inCleanClosure_least_missing_is_prime hu hr1 hru hrcop hrnot hrmin,
    hr1, hru, hrcop, hrnot, hrmin⟩

/-- Rule out `r ≤ 8` for any odd primes `3 ≤ q < p` with `4 * q < p`. -/
theorem inCleanClosure_semiprime_r_gt_eight {q p r : Nat}
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (h4qp : 4 * q < p)
    (hr_prime : IsPrime r) (hru : r < q * p) (hr_cop : Nat.gcd r (q * p) = 1)
    (hnot_in : ¬ InCleanClosure (q * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (q * p) = 1 → InCleanClosure (q * p) x) :
    9 ≤ r := by
  let u := q * p
  have hp13 : 13 ≤ p := by omega
  have hu39 : 39 ≤ u := by
    have h1 : 3 * 13 ≤ q * 13 := Nat.mul_le_mul_right 13 hq3
    have h2 : q * 13 ≤ q * p := Nat.mul_le_mul_left q hp13
    omega
  have hq_odd : q % 2 = 1 := odd_of_prime_ge3 hq hq3
  have hp_odd : p % 2 = 1 := odd_of_prime_ge3 hp (by omega)
  have hu_odd : u % 2 = 1 := by show (q * p) % 2 = 1; rw [Nat.mul_mod, hq_odd, hp_odd]
  have h2_in : InCleanClosure u 2 := by
    have hd : 2 ∣ 1 + 1 * u := by omega
    have hmod : 2 % u = 2 := Nat.mod_eq_of_lt (by omega)
    have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hd (by rw [hmod]; omega)
    rwa [hmod] at h
  have h4_modq : 4 % q ≠ 0 := by
    by_cases hq5 : 5 ≤ q
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hq3_eq : q = 3 := by omega
      subst hq3_eq; decide
  have h4_in : 4 < r → InCleanClosure u 4 := fun h4r =>
    hmin 4 (by omega) h4r (gcd_semiprime_lt_p hq hp (by omega) (by omega) h4_modq)
  exact Classical.byContradiction (fun hlt9 => by
  have hr8 : r ≤ 8 := by omega
  have hr2 : 2 ≤ r := hr_prime.1
  have hr_cases : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    by_cases h2 : r = 2
    · exact Or.inl h2
    · by_cases h3 : r = 3
      · exact Or.inr (Or.inl h3)
      · by_cases h5 : r = 5
        · exact Or.inr (Or.inr (Or.inl h5))
        · by_cases h7 : r = 7
          · exact Or.inr (Or.inr (Or.inr h7))
          · exfalso
            have : r = 4 ∨ r = 6 ∨ r = 8 := by omega
            rcases this with h4 | h6 | h8
            · subst h4; have := hr_prime.2 2 (by decide); omega
            · subst h6; have := hr_prime.2 2 (by decide); omega
            · subst h8; have := hr_prime.2 2 (by decide); omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · exact hnot_in h2_in
  · -- `r = 3`
    have hu_mod3 : u % 3 = 1 ∨ u % 3 = 2 := by
      have h3dvd : ¬ (3 ∣ u) := by
        intro hd
        have hg : 3 ∣ Nat.gcd 3 u := Nat.dvd_gcd (Nat.dvd_refl 3) hd
        rw [hr_cop] at hg
        have := Nat.le_of_dvd (by omega) hg; omega
      omega
    rcases hu_mod3 with h1 | h2
    · have hd : 3 ∣ 2 + 1 * u := by omega
      have hmod : 3 % u = 3 := Nat.mod_eq_of_lt (by omega)
      have h := InCleanClosure.of_dvd (u := u) h2_in (by omega) hd (by rw [hmod]; omega)
      rw [hmod] at h; exact hnot_in h
    · have hd : 3 ∣ 1 + 1 * u := by omega
      have hmod : 3 % u = 3 := Nat.mod_eq_of_lt (by omega)
      have h := InCleanClosure.of_dvd (u := u) InCleanClosure.one (by omega) hd (by rw [hmod]; omega)
      rw [hmod] at h; exact hnot_in h
  · -- `r = 5`
    have hq_ne5 : q ≠ 5 := by
      intro hq5; subst hq5
      have hg : 5 ∣ Nat.gcd 5 (5 * p) := Nat.dvd_gcd (Nat.dvd_refl 5) (Nat.dvd_mul_right 5 p)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    have hu_mod5 : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by
      have h5dvd : ¬ (5 ∣ u) := by
        intro hd
        have hg : 5 ∣ Nat.gcd 5 u := Nat.dvd_gcd (Nat.dvd_refl 5) hd
        rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
      omega
    let a1 := 5 - u % 5
    have ha1_ge1 : 1 ≤ a1 := by omega
    have ha1_lt5 : a1 < 5 := by omega
    have h5_dvd : 5 ∣ a1 + 1 * u := by omega
    have hmod5 : 5 % u = 5 := Nat.mod_eq_of_lt (by omega)
    by_cases ha1_q : a1 % q ≠ 0
    · have ha1_in : InCleanClosure u a1 :=
        hmin a1 ha1_ge1 ha1_lt5 (gcd_semiprime_lt_p hq hp ha1_ge1 (by omega) ha1_q)
      have h := InCleanClosure.of_dvd (u := u) ha1_in (by omega) h5_dvd (by rw [hmod5]; omega)
      rw [hmod5] at h; exact hnot_in h
    · have ha1_q0 : a1 % q = 0 := by omega
      have hq_le_a1 : q ≤ a1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero ha1_q0)
      have hq3_eq : q = 3 := by omega
      have ha1_eq : a1 = 3 := by subst hq3_eq; omega
      have h4_in' : InCleanClosure u 4 := h4_in (by omega)
      have h8_in : InCleanClosure u 8 := by
        have hmod8 : (2 * 4) % u = 8 := Nat.mod_eq_of_lt (by omega)
        have h := InCleanClosure.of_mul (u := u) h2_in h4_in' (by omega) (by rw [hmod8]; omega)
        rwa [hmod8] at h
      have h5_dvd8 : 5 ∣ 8 + 1 * u := by omega
      have h := InCleanClosure.of_dvd (u := u) h8_in (by omega) h5_dvd8 (by rw [hmod5]; omega)
      rw [hmod5] at h; exact hnot_in h
  · -- `r = 7`
    have hq_ne7 : q ≠ 7 := by
      intro hq7; subst hq7
      have hg : 7 ∣ Nat.gcd 7 (7 * p) := Nat.dvd_gcd (Nat.dvd_refl 7) (Nat.dvd_mul_right 7 p)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    have hu_mod7 : u % 7 ≠ 0 := by
      intro h0
      have hd : 7 ∣ u := Nat.dvd_of_mod_eq_zero h0
      have hg : 7 ∣ Nat.gcd 7 u := Nat.dvd_gcd (Nat.dvd_refl 7) hd
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    let a1 := 7 - u % 7
    have ha1_ge1 : 1 ≤ a1 := by omega
    have ha1_lt7 : a1 < 7 := by omega
    have h7_dvd : 7 ∣ a1 + 1 * u := by omega
    have hmod7 : 7 % u = 7 := Nat.mod_eq_of_lt (by omega)
    by_cases ha1_q : a1 % q ≠ 0
    · have ha1_in : InCleanClosure u a1 :=
        hmin a1 ha1_ge1 ha1_lt7 (gcd_semiprime_lt_p hq hp ha1_ge1 (by omega) ha1_q)
      have h := InCleanClosure.of_dvd (u := u) ha1_in (by omega) h7_dvd (by rw [hmod7]; omega)
      rw [hmod7] at h; exact hnot_in h
    · have ha1_q0 : a1 % q = 0 := by omega
      have hq_le_a1 : q ≤ a1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero ha1_q0)
      have hq_le6 : q ≤ 6 := by omega
      have hq_cases : q = 3 ∨ q = 5 := by
        by_cases h3 : q = 3
        · exact Or.inl h3
        · by_cases h5 : q = 5
          · exact Or.inr h5
          · exfalso
            have : q = 4 ∨ q = 6 := by omega
            rcases this with h4 | h6
            · subst h4; have := hq.2 2 (by decide); omega
            · subst h6; have := hq.2 2 (by decide); omega
      rcases exists_pow_two_mul_odd a1 ha1_ge1 with ⟨v, t, ht_odd, ha1_eq⟩
      have hv_le1 : v ≤ 1 := by
        by_cases hv2 : 2 ≤ v
        · have h4_le : 4 ≤ 2 ^ v := by
            have h1 : 2 ^ 2 ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv2
            simpa using h1
          have hq_dvd_t : q ∣ t := by
            have hqd : q ∣ 2 ^ v * t := ha1_eq ▸ Nat.dvd_of_mod_eq_zero ha1_q0
            have hcop_q2 : Nat.gcd q (2 ^ v) = 1 := by
              rw [Nat.gcd_comm]; exact pow_two_gcd_eq_one hq (by omega) v
            exact Nat.Coprime.dvd_of_dvd_mul_left hcop_q2 hqd
          have ht3 : 3 ≤ t := by
            have ht1 : 1 ≤ t := by omega
            have := Nat.le_of_dvd ht1 hq_dvd_t
            omega
          have h12 : 4 * 3 ≤ 2 ^ v * t := Nat.mul_le_mul h4_le ht3
          omega
        · omega
      let Y := (t + 7) / 2
      have hY_eq : 2 * Y = t + 7 := by omega
      have hY_ge1 : 1 ≤ Y := by omega
      have hY_lt7 : Y < 7 := by
        have ht_le6 : t ≤ a1 := by
          have : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by omega)
          rw [ha1_eq]; exact Nat.le_mul_of_pos_left t this
        omega
      have hY_modq : Y % q ≠ 0 := by
        have hq_dvd_t : q ∣ t := by
          have hqd : q ∣ 2 ^ v * t := ha1_eq ▸ Nat.dvd_of_mod_eq_zero ha1_q0
          have hcop_q2 : Nat.gcd q (2 ^ v) = 1 := by
            rw [Nat.gcd_comm]; exact pow_two_gcd_eq_one hq (by omega) v
          exact Nat.Coprime.dvd_of_dvd_mul_left hcop_q2 hqd
        intro hYq0
        have hqY : q ∣ Y := Nat.dvd_of_mod_eq_zero hYq0
        have hq2Y : q ∣ 2 * Y := Nat.dvd_mul_left Y 2 |> fun h => Nat.dvd_trans hqY (Nat.dvd_mul_left Y 2)
        have hq7 : q ∣ 7 := by
          have hsub : 2 * Y - t = 7 := by omega
          exact hsub ▸ Nat.dvd_sub hq2Y hq_dvd_t
        rcases hq_cases with h3 | h5
        · subst h3; omega
        · subst h5; omega
      have hY_in : InCleanClosure u Y :=
        hmin Y hY_ge1 hY_lt7 (gcd_semiprime_lt_p hq hp hY_ge1 (by omega) hY_modq)
      have h4_in' : InCleanClosure u 4 := h4_in (by omega)
      have hX_eq : 2 ^ (v + 1) * Y = a1 + 2 ^ v * 7 := by
        calc 2 ^ (v + 1) * Y = 2 ^ v * (2 * Y) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
          _ = 2 ^ v * (t + 7) := by rw [hY_eq]
          _ = 2 ^ v * t + 2 ^ v * 7 := Nat.mul_add _ _ _
          _ = a1 + 2 ^ v * 7 := by rw [← ha1_eq]
      have hX_in : InCleanClosure u (a1 + 2 ^ v * 7) := by
        have hv_cases : v = 0 ∨ v = 1 := by omega
        rcases hv_cases with rfl | rfl
        · have hX_lt : 2 * Y < u := by omega
          have hmodX : (2 * Y) % u = 2 * Y := Nat.mod_eq_of_lt hX_lt
          have h := InCleanClosure.of_mul (u := u) h2_in hY_in (by omega) (by rw [hmodX]; omega)
          rw [hmodX] at h
          have hEq : 2 * Y = a1 + 2 ^ 0 * 7 := by simpa using hX_eq
          rwa [← hEq]
        · have hX_lt : 4 * Y < u := by omega
          have hmodX : (4 * Y) % u = 4 * Y := Nat.mod_eq_of_lt hX_lt
          have h := InCleanClosure.of_mul (u := u) h4_in' hY_in (by omega) (by rw [hmodX]; omega)
          rw [hmodX] at h
          have hEq : 4 * Y = a1 + 2 ^ 1 * 7 := by simpa using hX_eq
          rwa [← hEq]
      have h7_dvd_X : 7 ∣ (a1 + 2 ^ v * 7) + 1 * u := by
        have : (a1 + 2 ^ v * 7) + 1 * u = (a1 + 1 * u) + 2 ^ v * 7 := by omega
        rw [this]
        exact Nat.dvd_add h7_dvd (Nat.dvd_mul_left 7 (2 ^ v))
      have h := InCleanClosure.of_dvd (u := u) hX_in (by omega) h7_dvd_X (by rw [hmod7]; omega)
      rw [hmod7] at h; exact hnot_in h)

/-- **Theorem 104 (2-Adic Elimination of `9 ≤ r ≤ p` for Semiprimes `u = q * p`, `4 * q < p`)**:
No least missing prime `r` can satisfy `9 ≤ r ≤ p`. -/
theorem inCleanClosure_semiprime_r_gt_p {q p : Nat}
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (h4qp : 4 * q < p)
    (h_le_p : ∀ r, IsPrime r → r < q * p → Nat.gcd r (q * p) = 1 → ¬ InCleanClosure (q * p) r →
      (∀ x, 1 ≤ x → x < r → Nat.gcd x (q * p) = 1 → InCleanClosure (q * p) x) →
      r ≤ p) :
    ∀ a, 1 ≤ a → a < q * p → Nat.gcd a (q * p) = 1 → InCleanClosure (q * p) a := by
  have hqp : q < p := by omega
  refine inCleanClosure_full_of_semiprime_of_r_bound hq hq3 hp hqp ?_
  intro r hr_prime hr_lt hr_cop hr_not hr_min
  have hr9 : 9 ≤ r := inCleanClosure_semiprime_r_gt_eight hq hq3 hp h4qp hr_prime hr_lt hr_cop hr_not hr_min
  have hr_le_p : r ≤ p := h_le_p r hr_prime hr_lt hr_cop hr_not hr_min
  refine ⟨hr9, hr_le_p, ?_⟩
  let u := q * p
  have hp13 : 13 ≤ p := by omega
  have hu39 : 39 ≤ u := by
    have h1 : 3 * 13 ≤ q * 13 := Nat.mul_le_mul_right 13 hq3
    have h2 : q * 13 ≤ q * p := Nat.mul_le_mul_left q hp13
    omega
  have hq_odd : q % 2 = 1 := odd_of_prime_ge3 hq hq3
  have hp_odd : p % 2 = 1 := odd_of_prime_ge3 hp (by omega)
  have hu_odd : u % 2 = 1 := by show (q * p) % 2 = 1; rw [Nat.mul_mod, hq_odd, hp_odd]
  let a1 := r - u % r
  have hu_mod_r : u % r ≠ 0 := by
    intro h0
    have hd : r ∣ u := Nat.dvd_of_mod_eq_zero h0
    have hg : r ∣ Nat.gcd r u := Nat.dvd_gcd (Nat.dvd_refl r) hd
    rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  have hu_lt_r : u % r < r := Nat.mod_lt u (by omega)
  have ha1_ge1 : 1 ≤ a1 := by omega
  have ha1_lt_r : a1 < r := by omega
  have hr_dvd_a1u : r ∣ a1 + 1 * u := by
    have hdiv := Nat.div_add_mod u r
    have hsum : a1 + 1 * u = r * (u / r + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    exact ⟨u / r + 1, hsum⟩
  by_cases ha1_q : a1 % q ≠ 0
  · exfalso
    have ha1_in : InCleanClosure u a1 :=
      hr_min a1 ha1_ge1 ha1_lt_r (gcd_semiprime_lt_p hq hp ha1_ge1 (by omega) ha1_q)
    have hmod_r : r % u = r := Nat.mod_eq_of_lt hr_lt
    have h := InCleanClosure.of_dvd (u := u) ha1_in (by omega) hr_dvd_a1u (by rw [hmod_r]; omega)
    rw [hmod_r] at h; exact hr_not h
  · have ha1_q0 : a1 % q = 0 := by omega
    rcases exists_pow_two_mul_odd a1 ha1_ge1 with ⟨v, t, ht_odd, ha1_eq⟩
    have hq_dvd_t : q ∣ t := by
      have hqd : q ∣ 2 ^ v * t := ha1_eq ▸ Nat.dvd_of_mod_eq_zero ha1_q0
      have hcop_q2 : Nat.gcd q (2 ^ v) = 1 := by
        rw [Nat.gcd_comm]
        apply gcd_prime_eq_one_of_not_dvd hq
        intro hdvd
        have hq2 : q ∣ 2 := by
          clear hqd ha1_eq ha1_q0 ha1_q
          induction v with
          | zero =>
            simp at hdvd
            omega
          | succ k ihk =>
            rw [Nat.pow_succ] at hdvd
            have hcop2 : Nat.gcd (2 ^ k) q = 1 := by
              clear hdvd ihk
              have hcop2q : Nat.gcd 2 q = 1 :=
                gcd_prime_eq_one_of_not_dvd hq (fun hd => by
                  have := Nat.le_of_dvd (by omega) hd; omega)
              induction k with
              | zero => simp
              | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj hcop2q
            have hcop2_sym : Nat.gcd q (2 ^ k) = 1 := by rw [Nat.gcd_comm]; exact hcop2
            have hq_dvd_2 : q ∣ 2 := Nat.Coprime.dvd_of_dvd_mul_left hcop2_sym hdvd
            exact hq_dvd_2
        have := Nat.le_of_dvd (by omega) hq2
        omega
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop_q2 hqd
    have ht_ge_q : q ≤ t := Nat.le_of_dvd (by omega) hq_dvd_t
    have ht_ge3 : 3 ≤ t := by omega
    let Y := (t + r) / 2
    have hr_odd : r % 2 = 1 := odd_of_prime_ge3 hr_prime (by omega)
    have hY_eq : 2 * Y = t + r := by omega
    have hY_ge1 : 1 ≤ Y := by omega
    have ht_le_a1 : t ≤ a1 := by
      have h1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by omega)
      rw [ha1_eq]; exact Nat.le_mul_of_pos_left t h1
    have hY_lt_r : Y < r := by omega
    have hY_modq : Y % q ≠ 0 := by
      intro hYq0
      have hqY : q ∣ Y := Nat.dvd_of_mod_eq_zero hYq0
      have hq2Y : q ∣ 2 * Y := Nat.dvd_trans hqY (Nat.dvd_mul_left Y 2)
      have hqr : q ∣ r := by
        have hsub : 2 * Y - t = r := by omega
        exact hsub ▸ Nat.dvd_sub hq2Y hq_dvd_t
      have hg : q ∣ Nat.gcd r u := Nat.dvd_gcd hqr (Nat.dvd_mul_right q p)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    have hY_in : InCleanClosure u Y :=
      hr_min Y hY_ge1 hY_lt_r (gcd_semiprime_lt_p hq hp hY_ge1 (by omega) hY_modq)
    have h2_in : InCleanClosure u 2 :=
      hr_min 2 (by omega) (by omega) (gcd_semiprime_lt_p hq hp (by omega) (by omega) (by
        rw [Nat.mod_eq_of_lt (by omega)]; omega))
    have hst2 : IsStabilizer u 2 :=
      isStabilizer_of_le_eight (by omega) hu_odd h2_in (by omega) (by omega) (by omega)
        (gcd_semiprime_lt_p hq hp (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega))
    let X := a1 + 2 ^ v * r
    have hX_eq : X = 2 ^ (v + 1) * Y := by
      calc X = 2 ^ v * t + 2 ^ v * r := by rw [← ha1_eq]
        _ = 2 ^ v * (t + r) := (Nat.mul_add _ _ _).symm
        _ = 2 ^ v * (2 * Y) := by rw [hY_eq]
        _ = 2 ^ (v + 1) * Y := by rw [Nat.pow_succ, Nat.mul_assoc]
    have hX_mod_in : InCleanClosure u (X % u) := by
      rw [hX_eq]
      exact inCleanClosure_pow_two_mul_stab (by omega) hu_odd hst2 (v + 1) Y hY_in hY_ge1
        (by omega) (gcd_semiprime_lt_p hq hp hY_ge1 (by omega) hY_modq)
    have hX_ge_3u : 3 * u ≤ X := Classical.byContradiction (fun hX_lt_3u => by
      have hX_lt : X < 3 * u := by omega
      have hquot_le2 : X / u ≤ 2 := by
        by_cases hgt : 2 < X / u
        · have : 3 * u ≤ (X / u) * u := Nat.mul_le_mul_right u (by omega)
          have hdiv := Nat.div_add_mod X u
          rw [Nat.mul_comm u] at hdiv
          omega
        · omega
      have hX_ne0 : X % u ≠ 0 := by
        intro h0
        have hu_dvd_X : u ∣ 2 ^ (v + 1) * Y := hX_eq ▸ Nat.dvd_of_mod_eq_zero h0
        have hY_cop : Nat.gcd Y u = 1 := gcd_semiprime_lt_p hq hp hY_ge1 (by omega) hY_modq
        have h2pow_cop : Nat.gcd (2 ^ (v + 1)) u = 1 := by
          clear hu_dvd_X hX_eq hX_lt hX_lt_3u
          induction (v + 1) with
          | zero => simp
          | succ k ihk => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihk hst2.2.2.1
        have hprod_cop : Nat.gcd (2 ^ (v + 1) * Y) u = 1 := gcd_mul_eq_one (by omega) h2pow_cop hY_cop
        have hg : u ∣ Nat.gcd (2 ^ (v + 1) * Y) u := Nat.dvd_gcd hu_dvd_X (Nat.dvd_refl u)
        rw [hprod_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
      have hr_dvd_Xu : r ∣ (X % u) + (1 + X / u) * u := by
        have hdiv := Nat.div_add_mod X u
        have hsum : (X % u) + (1 + X / u) * u = (a1 + 1 * u) + 2 ^ v * r := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm u] at *; omega
        rw [hsum]
        exact Nat.dvd_add hr_dvd_a1u (Nat.dvd_mul_left r (2 ^ v))
      have hmod_r : r % u = r := Nat.mod_eq_of_lt hr_lt
      have h := InCleanClosure.of_dvd (u := u) hX_mod_in (by omega) hr_dvd_Xu (by rw [hmod_r]; omega)
      rw [hmod_r] at h; exact hr_not h)
    -- From `3 * u ≤ a1 + 2^v * r` and `2^v * q ≤ 2^v * t = a1 < r`, deduce `4 * u < r * r`
    have h2v_q_lt_r : 2 ^ v * q < r := by
      have h1 : 2 ^ v * q ≤ 2 ^ v * t := Nat.mul_le_mul_left (2 ^ v) ht_ge_q
      omega
    have h3q_u : 3 * q * u ≤ q * a1 + (2 ^ v * q) * r := by
      have h1 : q * (3 * u) ≤ q * X := Nat.mul_le_mul_left q hX_ge_3u
      have hL : q * (3 * u) = 3 * q * u := by
        rw [← Nat.mul_assoc, Nat.mul_comm q 3, Nat.mul_assoc]
      have hR : q * X = q * a1 + (2 ^ v * q) * r := by
        calc q * (a1 + 2 ^ v * r) = q * a1 + q * (2 ^ v * r) := Nat.mul_add _ _ _
          _ = q * a1 + (2 ^ v * q) * r := by
              rw [← Nat.mul_assoc, Nat.mul_comm q (2 ^ v)]
      omega
    have h_rr : 3 * q * u < r * r + q * r := by
      have h1 : q * a1 < q * r := Nat.mul_lt_mul_of_pos_left ha1_lt_r (by omega)
      have h2 : (2 ^ v * q) * r < r * r := Nat.mul_lt_mul_of_pos_right h2v_q_lt_r (by omega)
      omega
    have h_qr : q * r ≤ u := Nat.mul_le_mul_left q hr_le_p
    have h_3q_ge9 : 9 * u ≤ 3 * q * u := by
      have h1 : 3 * 3 ≤ 3 * q := Nat.mul_le_mul_left 3 hq3
      exact Nat.mul_le_mul_right u h1
    omega

/-- **Theorem 105 (Unconditional Complete Resolution for ALL Odd Semiprimes `u = q * p` with `4 * q < p`)**:
For **EVERY** pair of odd primes `3 ≤ q < p` with `4 * q < p`, `InCleanClosure (q * p) = (ℤ / qpℤ)ˣ`. -/
theorem inCleanClosure_full_of_semiprime_of_four_mul_lt {q p : Nat}
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (h4qp : 4 * q < p) :
    ∀ a, 1 ≤ a → a < q * p → Nat.gcd a (q * p) = 1 → InCleanClosure (q * p) a := by
  by_cases hall : ∀ a, 1 ≤ a → a < q * p → Nat.gcd a (q * p) = 1 → InCleanClosure (q * p) a
  · exact hall
  · exfalso
    let u := q * p
    have hp13 : 13 ≤ p := by omega
    have hu39 : 39 ≤ u := by
      have h1 : 3 * 13 ≤ q * 13 := Nat.mul_le_mul_right 13 hq3
      have h2 : q * 13 ≤ q * p := Nat.mul_le_mul_left q hp13
      omega
    have hq_odd : q % 2 = 1 := odd_of_prime_ge3 hq hq3
    have hp_odd : p % 2 = 1 := odd_of_prime_ge3 hp (by omega)
    have hu_odd : u % 2 = 1 := by show (q * p) % 2 = 1; rw [Nat.mul_mod, hq_odd, hp_odd]
    rcases least_missing_unit (u := u) (by omega) hall with
      ⟨r, hr_prime, hr1, hr_lt, hr_cop, hr_not, hr_min⟩
    have hr9 : 9 ≤ r := inCleanClosure_semiprime_r_gt_eight hq hq3 hp h4qp hr_prime hr_lt hr_cop hr_not hr_min
    have hr_gt_p : p < r := Classical.byContradiction (fun hle => by
      have : ∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a :=
        inCleanClosure_semiprime_r_gt_p hq hq3 hp h4qp (fun r' hr'_p _ hr'_cop hr'_not hr'_min => by
          have hr'_ge1 : 1 ≤ r' := by have := hr'_p.1; omega
          have hr'_eq : r' = r := by
            by_cases hlt1 : r' < r
            · exact absurd (hr_min r' hr'_ge1 hlt1 hr'_cop) hr'_not
            · by_cases hlt2 : r < r'
              · exact absurd (hr'_min r hr1 hlt2 hr_cop) hr_not
              · omega
          omega)
      exact hr_not (this r hr1 hr_lt hr_cop))
    -- Now `p < r`: every unit `< p` is in `InCleanClosure u`, so cascade to `B = p - 1`
    have hbase : ∀ h, 1 ≤ h → h ≤ 8 → Nat.gcd h u = 1 → IsStabilizer u h := by
      intro h hh1 hh8 hcop_h
      exact isStabilizer_of_le_eight (by omega) hu_odd
        (hr_min h hh1 (by omega) hcop_h) hh1 (by omega) hh8 hcop_h
    have hcop_lt_p : ∀ h, 1 ≤ h → h ≤ p - 1 → h % q ≠ 0 → Nat.gcd h u = 1 :=
      fun h hh1 hh_le hhq => gcd_semiprime_lt_p hq hp hh1 (by omega) hhq
    have hstab_p1 : ∀ s, 1 ≤ s → s ≤ p - 1 → Nat.gcd s u = 1 → IsStabilizer u s :=
      stabilizer_cascade_to_bound_general hu_odd (by omega) hq hq3 (by omega) (by omega) (by
        have h1 : p - 1 < p := by omega
        have h2 : p ≤ q * p := Nat.le_mul_of_pos_left p (by omega)
        omega)
        hbase (fun s hs1 hs_le hcop_s => hr_min s hs1 (by omega) hcop_s)
        hcop_lt_p (p - 1) (Nat.le_refl _)
    have hBu_p1 : p - 1 < u := by
      have h1 : p - 1 < p := by omega
      have h2 : p ≤ q * p := Nat.le_mul_of_pos_left p (by omega)
      omega
    rcases stabilizer_cascade_step_general hu_odd (by omega) hq hq3 (by omega) hBu_p1
        hcop_lt_p hstab_p1 hr1 hr_lt hr_cop with ⟨g, hst_g, hbound⟩
    let y := (g * r) % u
    have hpy_le : p * y ≤ 4 * (q * p) := by
      have h1 : (p - 1 + 1) * y ≤ 4 * u := hbound
      have h2 : p - 1 + 1 = p := by omega
      rw [h2] at h1
      exact h1
    have hy_le_4q : y ≤ 4 * q := by
      have hR : 4 * (q * p) = p * (4 * q) := by
        calc 4 * (q * p) = (4 * q) * p := (Nat.mul_assoc _ _ _).symm
          _ = p * (4 * q) := Nat.mul_comm _ _
      rw [hR] at hpy_le
      exact Nat.le_of_mul_le_mul_left hpy_le (by omega)
    have hy_ne0 : y ≠ 0 := coprime_mul_mod_ne_zero_s (by omega) hst_g.2.2.1 hr1 hr_lt
    have hy_ge1 : 1 ≤ y := Nat.pos_of_ne_zero hy_ne0
    have hy_cop : Nat.gcd y u = 1 :=
      gcd_mod_eq_one_s (gcd_mul_eq_one (by omega) hst_g.2.2.1 hr_cop)
    have hy_clean : InCleanClosure u y := hr_min y hy_ge1 (by omega) hy_cop
    rcases isStabilizer_inv (by omega) hst_g with ⟨ginv, hg_inv, hinv_mod⟩
    have hr_clean : InCleanClosure u r := by
      have hy_lt_u : y < u := by omega
      have hne0 : (ginv * y) % u ≠ 0 :=
        coprime_mul_mod_ne_zero_s (by omega) hg_inv.2.2.1 hy_ge1 hy_lt_u
      have h1 : InCleanClosure u ((ginv * y) % u) :=
        hg_inv.2.2.2 y hy_clean hy_ge1 hy_lt_u hne0
      have h2 : (ginv * y) % u = r := by
        change (ginv * ((g * r) % u)) % u = r
        rw [mmod_r_s, ← Nat.mul_assoc, ← mmod_l_s, hinv_mod, Nat.one_mul, Nat.mod_eq_of_lt hr_lt]
      rw [h2] at h1
      exact h1
    exact hr_not hr_clean

/-- **Theorem 106 (End-to-End MO #516491 Divisibility for ALL Semiprime Half-Periods `q'/2 = q*p`, `4*q < p`)**:
Whenever `q'` is a valid period of `T(·, n)` (`3 ∣ 2n - 1`) with half-period `q' / 2 = q * p`
for ANY odd primes `3 ≤ q < p` with `4 * q < p`, EVERY prime `r ∣ (2n - 1)` with `r ≤ 2 * q'` divides `q'`! -/
theorem divisibility_of_semiprime_of_four_mul_lt (n q' q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q')
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (h4qp : 4 * q < p) (hq_half : q' / 2 = q * p) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q' → r ∣ q' :=
  divisibility_of_full_clean_closure n q' hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_semiprime_of_four_mul_lt hq hq3 hp h4qp a ha1 hau hcop)

end OeisA380328
