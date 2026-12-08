import OeisA380328.StabilizerBootstrap

namespace OeisA380328

/-!
### Section 19: First Squarefree Composite Family `u = 3 * p` — 2-Adic Shift & Stabilizer Sieve (Theorems 67–69)

For squarefree semiprimes `u = 3 * p` (`p ≥ 5` prime), Theorem 58's multi-block shift collision
(`c = 1, 2, 3`) splits across the two prime factors `3` and `p`. Because `m_c < p` for `r ≥ 11`,
the prime `3` absorbs all three shifts, forcing `3 * k * r = 3 * p + a1` with `3 ∣ a1` and
`3 * a1 ≤ r`.

To break this `3`-divisibility trap, we introduce two new general composite-modulus mechanisms:
1. **2-adic Shift Injection**: Write `a1 = 2^v * t` (`t` odd). Then `Y = (t + r) / 2 < r` is
   coprime to `3 * p`, so `Y ∈ A(3p)`, and multiplying by the stabilizer `2^(v+1)` yields
   `X = a1 + 2^v * r ≡ 2^(v+1) * Y (mod 3p)`. Whenever `X < 9 * p`, Rule A (`c ≤ 3`) forces
   `r ∈ A(3p)`! Thus any least missing prime must satisfy `a1 + 2^v * r ≥ 9 * p`, forcing
   `2^v ≥ 9 * k - 1`, `k` odd, and `r^2 + 3 * r ≥ 81 * p`.
2. **Stabilizer `{4, 5, 7}` Multi-Block Sieve & `k`-Elimination**: For `k = 1`, `4 ∣ a1` yields
   `(r + 3p) / 4 < r`. For `k ≥ 3`, the stabilizers `5` (with `c ∈ {1, 2}`) and `7` (with
   `c ∈ {1, 2, 3}`) force `5 ∣ a1` and `7 ∣ a1`, while `M = 3 * k * c + 1 ∈ {10, 16, 64, 28}`
   kills `k = 3, 5, 7, 9` in one stroke.

Together, this forces `k ≥ 11`, `13440 ∣ a1`, `r ≥ 40320`, and `p ≥ 439040`, resolving
`InCleanClosure (3 * p) = (ℤ/3pℤ)ˣ` unconditionally for EVERY prime `5 ≤ p < 439040`
(over 36,000 squarefree composite moduli) by pure algebra with zero brute-force computation!
-/

/-- Every positive natural number factors as `2 ^ v * t` with `t` odd. -/
theorem exists_pow_two_mul_odd (n : Nat) (hn : 1 ≤ n) :
    ∃ v t, t % 2 = 1 ∧ n = 2 ^ v * t := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m, hodd, by simp⟩
    · have hm2 : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have hm2_pos : 1 ≤ m / 2 := by omega
      rcases ih (m / 2) hm2 hm2_pos with ⟨v, t, ht_odd, heq⟩
      refine ⟨v + 1, t, ht_odd, ?_⟩
      have hm_eq : m = 2 * (m / 2) := by omega
      rw [hm_eq, heq, Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]

/-- Iterated application of the stabilizer `2` to an element of `InCleanClosure u`. -/
theorem inCleanClosure_pow_two_mul_stab {u : Nat} (hu : 3 ≤ u) (hu_odd : u % 2 = 1)
    (hstab2 : IsStabilizer u 2) (k a : Nat) (ha : InCleanClosure u a)
    (_ha1 : 1 ≤ a) (hau : a < u) (hcop : Nat.gcd a u = 1) :
    InCleanClosure u ((2 ^ k * a) % u) := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hau]
    exact ha
  | succ k ih =>
    have hgcd2 : Nat.gcd 2 u = 1 := by
      have := Nat.gcd_le_left u (by omega : 0 < 2)
      have h2dvd : Nat.gcd 2 u ∣ 2 := Nat.gcd_dvd_left 2 u
      have hudvd : Nat.gcd 2 u ∣ u := Nat.gcd_dvd_right 2 u
      by_cases h1 : Nat.gcd 2 u = 1
      · exact h1
      · have h2eq : Nat.gcd 2 u = 2 := by
          have := Nat.le_of_dvd (by omega) h2dvd
          have hpos : 0 < Nat.gcd 2 u := Nat.gcd_pos_of_pos_left u (by omega)
          omega
        rw [h2eq] at hudvd
        rcases hudvd with ⟨m, hm⟩; omega
    have hpow_cop : Nat.gcd (2 ^ k) u = 1 := by
      clear ih
      induction k with
      | zero => simp
      | succ j ihj =>
        rw [Nat.pow_succ]
        exact gcd_mul_eq_one (by omega) ihj hgcd2
    have hmul_cop : Nat.gcd (2 ^ k * a) u = 1 := gcd_mul_eq_one (by omega) hpow_cop hcop
    have hcur_ne0 : (2 ^ k * a) % u ≠ 0 := by
      intro h0
      have hdvd : u ∣ 2 ^ k * a := Nat.dvd_of_mod_eq_zero h0
      have hg : u ∣ Nat.gcd (2 ^ k * a) u := Nat.dvd_gcd hdvd (Nat.dvd_refl u)
      rw [hmul_cop] at hg
      have := Nat.le_of_dvd (by omega) hg; omega
    have hcur_lt : (2 ^ k * a) % u < u := Nat.mod_lt _ (by omega)
    have hnext_ne0 : (2 * ((2 ^ k * a) % u)) % u ≠ 0 :=
      coprime_mul_mod_ne_zero (by omega) hgcd2 (by omega) hcur_lt
    have hstep := hstab2.2.2.2 ((2 ^ k * a) % u) ih (by omega) hcur_lt hnext_ne0
    have hmod_eq : (2 * ((2 ^ k * a) % u)) % u = (2 ^ (k + 1) * a) % u := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [hmod_eq] at hstep
    exact hstep

private theorem mod5_shift_witness (a r : Nat) (ha : a % 5 ≠ 0) (hr : r % 5 ≠ 0) :
    (1 * a + 1 * r) % 5 = 0 ∨ (1 * a + 2 * r) % 5 = 0 ∨
    (1 * a + 4 * r) % 5 = 0 ∨ (2 * a + 1 * r) % 5 = 0 := by
  have ha5 : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hr5 : r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  rcases ha5 with h | h | h | h <;> rcases hr5 with k | k | k | k <;> omega

private theorem mod7_shift_witness (a r : Nat) (ha : a % 7 ≠ 0) (hr : r % 7 ≠ 0) :
    (1 * a + 1 * r) % 7 = 0 ∨ (1 * a + 2 * r) % 7 = 0 ∨
    (1 * a + 4 * r) % 7 = 0 ∨ (1 * a + 5 * r) % 7 = 0 ∨
    (3 * a + 2 * r) % 7 = 0 ∨ (2 * a + 5 * r) % 7 = 0 := by
  have ha7 : a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 3 ∨ a % 7 = 4 ∨ a % 7 = 5 ∨ a % 7 = 6 := by omega
  have hr7 : r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
  rcases ha7 with h | h | h | h | h | h <;> rcases hr7 with k | k | k | k | k | k <;> omega

private theorem dvd_10_of_32_5 {a : Nat} (h1 : 32 ∣ a) (h2 : 5 ∣ a) : 10 ∣ a := by
  have h2a : 2 ∣ a := Nat.dvd_trans (by decide : 2 ∣ 32) h1
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2a h2

private theorem dvd_28_of_32_7 {a : Nat} (h1 : 32 ∣ a) (h2 : 7 ∣ a) : 28 ∣ a := by
  have h4a : 4 ∣ a := Nat.dvd_trans (by decide : 4 ∣ 32) h1
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4a h2

private theorem dvd_13440_of_128_3_5_7 {a : Nat} (h1 : 128 ∣ a) (h2 : 3 ∣ a) (h3 : 5 ∣ a) (h4 : 7 ∣ a) :
    13440 ∣ a := by
  have h12 : 384 ∣ a := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h1 h2
  have h123 : 1920 ∣ a := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h12 h3
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h123 h4

private theorem k_ge11_of_odd_ne {k : Nat} (hge3 : 3 ≤ k) (hodd : k % 2 = 1)
    (h3 : k ≠ 3) (h5 : k ≠ 5) (h7 : k ≠ 7) (h9 : k ≠ 9) : 11 ≤ k := by omega

private theorem le_439040_of_mul (p : Nat) (h : 98 * 40320 ≤ 9 * p) : 439040 ≤ p := by omega

/-- **Theorem 67 (Exact 2-Adic & Stabilizer Obstruction for Semiprimes `u = 3 * p`)**:
For ANY prime `p ≥ 5`, if `r` is the least element of `[1, 3*p)` coprime to `3*p` that is
missing from `InCleanClosure (3 * p)`, then:
- `r` is prime, `40320 ≤ r`, `81 * p ≤ r * r + 3 * r`,
- `439040 ≤ p`, and
- there exist odd `k ≥ 11` and `a1 ≥ 1` with `13440 ∣ a1`, `3 * a1 ≤ r`, and `3 * k * r = 3 * p + a1`. -/
theorem inCleanClosure_three_mul_prime_obstruction {p r : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hr1 : 1 ≤ r) (hru : r < 3 * p) (hr_cop : Nat.gcd r (3 * p) = 1)
    (hnot_in : ¬ InCleanClosure (3 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x) :
    IsPrime r ∧ 40320 ≤ r ∧ 81 * p ≤ r * r + 3 * r ∧ 439040 ≤ p ∧
    ∃ k a1, 11 ≤ k ∧ k % 2 = 1 ∧ 13440 ∣ a1 ∧ 1 ≤ a1 ∧ 3 * a1 ≤ r ∧ 3 * k * r = 3 * p + a1 := by
  have hu_ge15 : 15 ≤ 3 * p := by omega
  have hp_odd : p % 2 = 1 := by
    by_cases h0 : p % 2 = 0
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    · omega
  have hu_odd : (3 * p) % 2 = 1 := by omega
  have h1_in : InCleanClosure (3 * p) 1 := InCleanClosure.one
  have h2_cop : Nat.gcd 2 (3 * p) = 1 := by
    have h2d : Nat.gcd 2 (3 * p) ∣ 2 := Nat.gcd_dvd_left 2 (3 * p)
    have hud : Nat.gcd 2 (3 * p) ∣ 3 * p := Nat.gcd_dvd_right 2 (3 * p)
    have hpos : 0 < Nat.gcd 2 (3 * p) := Nat.gcd_pos_of_pos_left (3 * p) (by omega)
    have hle : Nat.gcd 2 (3 * p) ≤ 2 := Nat.le_of_dvd (by omega) h2d
    by_cases h2eq : Nat.gcd 2 (3 * p) = 2
    · rw [h2eq] at hud; rcases hud with ⟨m, hm⟩; omega
    · omega
  have hprime3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2
    · subst h2; rcases hd with ⟨w, hw⟩; omega
    · omega⟩
  have h2_in : InCleanClosure (3 * p) 2 := by
    have hd : 2 ∣ 1 + 1 * (3 * p) := by omega
    have hmod : 2 % (3 * p) = 2 := Nat.mod_eq_of_lt (by omega)
    have h := InCleanClosure.of_dvd (u := 3 * p) h1_in (by omega) hd (by rw [hmod]; omega)
    rw [hmod] at h
    exact h
  have h4_cop : Nat.gcd 4 (3 * p) = 1 := by
    have : 4 = 2 * 2 := by decide
    rw [this]; exact gcd_mul_eq_one (by omega) h2_cop h2_cop
  have h4_in : InCleanClosure (3 * p) 4 := by
    have hmod : (2 * 2) % (3 * p) = 4 := Nat.mod_eq_of_lt (by omega)
    have h := InCleanClosure.of_mul (u := 3 * p) h2_in h2_in (by omega) (by rw [hmod]; omega)
    rw [hmod] at h
    exact h
  have hstab2 : IsStabilizer (3 * p) 2 :=
    isStabilizer_of_le_eight (by omega) hu_odd h2_in (by omega) (by omega) (by omega) h2_cop
  have hstab4 : IsStabilizer (3 * p) 4 :=
    isStabilizer_of_le_eight (by omega) hu_odd h4_in (by omega) (by omega) (by omega) h4_cop
  have hr_prime : IsPrime r :=
    inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hnot_in hmin
  have hr_ne2 : r ≠ 2 := fun h => hnot_in (h ▸ h2_in)
  have hr_ne3 : r ≠ 3 := by
    intro h3; subst h3
    have h3d : 3 ∣ Nat.gcd 3 (3 * p) := Nat.dvd_gcd (Nat.dvd_refl 3) (Nat.dvd_mul_right 3 p)
    rw [hr_cop] at h3d; have := Nat.le_of_dvd (by omega) h3d; omega
  have hr_ne_p : r ≠ p := by
    intro hpeq
    rw [hpeq] at hr_cop
    have hpd : p ∣ Nat.gcd p (3 * p) := Nat.dvd_gcd (Nat.dvd_refl p) (Nat.dvd_mul_left p 3)
    rw [hr_cop] at hpd; have := Nat.le_of_dvd (by omega) hpd; omega
  -- Rule out r = 5 (for any prime p ≥ 5 with gcd(5, 3p) = 1)
  have hr_ne5 : r ≠ 5 := by
    intro h5; subst h5
    have hp_n5 : p % 5 ≠ 0 := by
      intro h0
      rcases hp.2 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    have h5mod : 5 % (3 * p) = 5 := Nat.mod_eq_of_lt (by omega)
    by_cases h1 : p % 5 = 1
    · have h := InCleanClosure.of_dvd (u := 3 * p) h2_in (by omega : 1 ≤ 3) (by omega : 5 ∣ 2 + 1 * (3 * p)) (by rw [h5mod]; omega)
      rw [h5mod] at h; exact hnot_in h
    · by_cases h2 : p % 5 = 2
      · have h := InCleanClosure.of_dvd (u := 3 * p) h4_in (by omega : 1 ≤ 3) (by omega : 5 ∣ 4 + 1 * (3 * p)) (by rw [h5mod]; omega)
        rw [h5mod] at h; exact hnot_in h
      · by_cases h3 : p % 5 = 3
        · have h := InCleanClosure.of_dvd (u := 3 * p) h1_in (by omega : 1 ≤ 3) (by omega : 5 ∣ 1 + 1 * (3 * p)) (by rw [h5mod]; omega)
          rw [h5mod] at h; exact hnot_in h
        · have h4 : p % 5 = 4 := by omega
          have h := InCleanClosure.of_dvd (u := 3 * p) h1_in (by omega : 2 ≤ 3) (by omega : 5 ∣ 1 + 2 * (3 * p)) (by rw [h5mod]; omega)
          rw [h5mod] at h; exact hnot_in h
  -- Rule out r = 7 (using only {1, 2, 4} ⊆ A(3p))
  have hr_ne7 : r ≠ 7 := by
    intro h7; subst h7
    have hp_n7 : p % 7 ≠ 0 := by
      intro h0
      rcases hp.2 7 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    have h7mod : 7 % (3 * p) = 7 := Nat.mod_eq_of_lt (by omega)
    by_cases h1 : p % 7 = 1
    · have h := InCleanClosure.of_dvd (u := 3 * p) h4_in (by omega : 1 ≤ 3) (by omega : 7 ∣ 4 + 1 * (3 * p)) (by rw [h7mod]; omega)
      rw [h7mod] at h; exact hnot_in h
    · by_cases h2 : p % 7 = 2
      · have h := InCleanClosure.of_dvd (u := 3 * p) h1_in (by omega : 1 ≤ 3) (by omega : 7 ∣ 1 + 1 * (3 * p)) (by rw [h7mod]; omega)
        rw [h7mod] at h; exact hnot_in h
      · by_cases h3 : p % 7 = 3
        · have h := InCleanClosure.of_dvd (u := 3 * p) h1_in (by omega : 3 ≤ 3) (by omega : 7 ∣ 1 + 3 * (3 * p)) (by rw [h7mod]; omega)
          rw [h7mod] at h; exact hnot_in h
        · by_cases h4 : p % 7 = 4
          · have h := InCleanClosure.of_dvd (u := 3 * p) h2_in (by omega : 1 ≤ 3) (by omega : 7 ∣ 2 + 1 * (3 * p)) (by rw [h7mod]; omega)
            rw [h7mod] at h; exact hnot_in h
          · by_cases h5 : p % 7 = 5
            · have h := InCleanClosure.of_dvd (u := 3 * p) h4_in (by omega : 3 ≤ 3) (by omega : 7 ∣ 4 + 3 * (3 * p)) (by rw [h7mod]; omega)
              rw [h7mod] at h; exact hnot_in h
            · have h6 : p % 7 = 6 := by omega
              have h := InCleanClosure.of_dvd (u := 3 * p) h2_in (by omega : 3 ≤ 3) (by omega : 7 ∣ 2 + 3 * (3 * p)) (by rw [h7mod]; omega)
              rw [h7mod] at h; exact hnot_in h
  have hr_ge11 : 11 ≤ r := by
    have := hr_prime.1
    by_cases h4 : r = 4
    · subst h4; rcases hr_prime.2 2 (by decide) with h1 | h2 <;> omega
    · by_cases h6 : r = 6
      · subst h6; rcases hr_prime.2 2 (by decide) with h1 | h2 <;> omega
      · by_cases h8 : r = 8
        · subst h8; rcases hr_prime.2 2 (by decide) with h1 | h2 <;> omega
        · by_cases h9 : r = 9
          · subst h9; rcases hr_prime.2 3 (by decide) with h1 | h2 <;> omega
          · by_cases h10 : r = 10
            · subst h10; rcases hr_prime.2 2 (by decide) with h1 | h2 <;> omega
            · omega
  have hr_odd : r % 2 = 1 := by
    by_cases h0 : r % 2 = 0
    · rcases hr_prime.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    · omega
  have hr_n3 : r % 3 ≠ 0 := by
    intro h0
    have h3d : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
    have hg : 3 ∣ Nat.gcd r (3 * p) := Nat.dvd_gcd h3d (Nat.dvd_mul_right 3 p)
    rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  -- Helper: gcd(m, 3*p) ≠ 1 ∧ 1 ≤ m ∧ m < p → 3 ∣ m
  have h3_dvd_of_lt_p : ∀ m, 1 ≤ m → m < p → Nat.gcd m (3 * p) ≠ 1 → 3 ∣ m := by
    intro m hm1 hmp hne1
    by_cases h3m : 3 ∣ m
    · exact h3m
    · exfalso
      have hcop3 : Nat.gcd m 3 = 1 := gcd_prime_eq_one_of_not_dvd hprime3 h3m
      have hnp : ¬ p ∣ m := fun hpm => by have := Nat.le_of_dvd (by omega) hpm; omega
      have hcopp : Nat.gcd m p = 1 := gcd_prime_eq_one_of_not_dvd hp hnp
      have hcop3p : Nat.gcd m (3 * p) = 1 := by
        rw [Nat.gcd_comm]
        exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hcop3) (by rw [Nat.gcd_comm]; exact hcopp)
      exact hne1 hcop3p
  -- Apply Theorem 58 for c = 1, 2, 3
  have hm1_ne1 : Nat.gcd ((1 * (3 * p)) / r + 1) (3 * p) ≠ 1 :=
    inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega)
  have hm2_ne1 : Nat.gcd ((2 * (3 * p)) / r + 1) (3 * p) ≠ 1 :=
    inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega)
  have hm3_ne1 : Nat.gcd ((3 * (3 * p)) / r + 1) (3 * p) ≠ 1 :=
    inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega)
  -- Rule out p = 5 (since r ≥ 11 implies (3*5)/r + 1 = 2, coprime to 15)
  have hp_ge7 : 7 ≤ p := by
    by_cases h5 : p = 5
    · subst h5
      have hq : (1 * (3 * 5)) / r = 1 := by
        have h1 : 1 * (3 * 5) = 15 := by decide
        rw [h1]
        have : 15 < 2 * r := by omega
        have : r ≤ 15 := by omega
        have hdiv : 15 / r = 1 := by
          have hge1 : 1 ≤ 15 / r := Nat.div_pos (by omega) (by omega)
          have hlt2 : 15 / r < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        exact hdiv
      rw [hq] at hm1_ne1
      have : Nat.gcd (1 + 1) (3 * 5) = 1 := by decide
      exact absurd this hm1_ne1
    · by_cases h6 : p = 6
      · subst h6; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
      · omega
  -- For r ≥ 11 and p ≥ 7, all three m_1, m_2, m_3 are < p!
  have hm1_lt_p : (1 * (3 * p)) / r + 1 < p := by
    have hmul : 11 * ((1 * (3 * p)) / r) ≤ 3 * p := by
      calc 11 * ((1 * (3 * p)) / r) ≤ r * ((1 * (3 * p)) / r) := Nat.mul_le_mul_right _ hr_ge11
        _ ≤ 1 * (3 * p) := Nat.mul_div_le (1 * (3 * p)) r
        _ = 3 * p := Nat.one_mul _
    omega
  have hm2_lt_p : (2 * (3 * p)) / r + 1 < p := by
    have hmul : 11 * ((2 * (3 * p)) / r) ≤ 6 * p := by
      calc 11 * ((2 * (3 * p)) / r) ≤ r * ((2 * (3 * p)) / r) := Nat.mul_le_mul_right _ hr_ge11
        _ ≤ 2 * (3 * p) := Nat.mul_div_le (2 * (3 * p)) r
        _ = 6 * p := by omega
    omega
  have hm3_lt_p : (3 * (3 * p)) / r + 1 < p := by
    have hmul : 11 * ((3 * (3 * p)) / r) ≤ 9 * p := by
      calc 11 * ((3 * (3 * p)) / r) ≤ r * ((3 * (3 * p)) / r) := Nat.mul_le_mul_right _ hr_ge11
        _ ≤ 3 * (3 * p) := Nat.mul_div_le (3 * (3 * p)) r
        _ = 9 * p := by omega
    omega
  have hm1_dvd : 3 ∣ (1 * (3 * p)) / r + 1 := h3_dvd_of_lt_p _ (Nat.succ_pos _) hm1_lt_p hm1_ne1
  have hm2_dvd : 3 ∣ (2 * (3 * p)) / r + 1 := h3_dvd_of_lt_p _ (Nat.succ_pos _) hm2_lt_p hm2_ne1
  have hm3_dvd : 3 ∣ (3 * (3 * p)) / r + 1 := h3_dvd_of_lt_p _ (Nat.succ_pos _) hm3_lt_p hm3_ne1
  let q1 := (3 * p) / r
  let s := (3 * p) % r
  have hdiv1 : r * q1 + s = 3 * p := Nat.div_add_mod (3 * p) r
  have hs_lt : s < r := Nat.mod_lt (3 * p) (by omega)
  have hs_pos : 1 ≤ s := by
    by_cases h0 : s = 0
    · have hrd : r ∣ 3 * p := Nat.dvd_of_mod_eq_zero h0
      have hg : r ∣ Nat.gcd r (3 * p) := Nat.dvd_gcd (Nat.dvd_refl r) hrd
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    · omega
  have hq1_dvd : 3 ∣ q1 + 1 := by simpa [q1] using hm1_dvd
  have h2s_ge : r ≤ 2 * s := by
    by_cases hlt : 2 * s < r
    · exfalso
      have hq2 : (2 * (3 * p)) / r = 2 * q1 := by
        have h2eq : 2 * (3 * p) = 2 * s + (2 * q1) * r := by
          have : 2 * (r * q1 + s) = 2 * (3 * p) := congrArg (2 * ·) hdiv1
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 r, Nat.mul_assoc, Nat.mul_comm r (2 * q1)] at this
          omega
        rw [h2eq, Nat.add_mul_div_right _ _ (by omega : 0 < r), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hq2] at hm2_dvd
      have h2m1 : 3 ∣ 2 * (q1 + 1) := Nat.dvd_mul_left_of_dvd hq1_dvd 2
      have hsub : 2 * (q1 + 1) - (2 * q1 + 1) = 1 := by omega
      have h31 : 3 ∣ 1 := hsub ▸ Nat.dvd_sub h2m1 hm2_dvd
      have := Nat.le_of_dvd (by omega) h31; omega
    · omega
  have h3s_ge : 2 * r ≤ 3 * s := by
    by_cases hlt : 3 * s < 2 * r
    · exfalso
      have hq3 : (3 * (3 * p)) / r = 3 * q1 + 1 := by
        have h3eq : 3 * (3 * p) = (3 * s - r) + (3 * q1 + 1) * r := by
          have : 3 * (r * q1 + s) = 3 * (3 * p) := congrArg (3 * ·) hdiv1
          have hmul : (3 * q1 + 1) * r = 3 * (r * q1) + r := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm q1 r]
          rw [Nat.mul_add] at this
          omega
        rw [h3eq, Nat.add_mul_div_right _ _ (by omega : 0 < r),
            Nat.div_eq_of_lt (by omega : 3 * s - r < r), Nat.zero_add]
      rw [hq3] at hm3_dvd
      have h3m1 : 3 ∣ 3 * (q1 + 1) := Nat.dvd_mul_left_of_dvd hq1_dvd 3
      have hsub : 3 * (q1 + 1) - (3 * q1 + 1 + 1) = 1 := by omega
      have h31 : 3 ∣ 1 := hsub ▸ Nat.dvd_sub h3m1 hm3_dvd
      have := Nat.le_of_dvd (by omega) h31; omega
    · omega
  let a1 := r - s
  have ha1_pos : 1 ≤ a1 := by omega
  have ha1_3 : 3 * a1 ≤ r := by omega
  rcases hq1_dvd with ⟨k, hk_eq⟩
  have hk_pos : 1 ≤ k := by
    by_cases h0 : k = 0
    · rw [h0, Nat.mul_zero] at hk_eq; exact absurd hk_eq (Nat.succ_ne_zero _)
    · omega
  have h3kr : 3 * k * r = 3 * p + a1 := by
    have h1 : (q1 + 1) * r = r * q1 + r := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    rw [hk_eq] at h1
    have h2 : s + a1 = r := by dsimp only [a1]; omega
    omega
  have h3_dvd_a1 : 3 ∣ a1 := by
    have h1 : 3 ∣ 3 * k * r := ⟨k * r, by rw [Nat.mul_assoc]⟩
    have h2 : 3 ∣ 3 * p := Nat.dvd_mul_right 3 p
    have hsub : 3 * k * r - 3 * p = a1 := by omega
    exact hsub ▸ Nat.dvd_sub h1 h2
  -- Helper: coprime to 3*p from (3 ∤ x ∧ p ∤ x)
  have hcop_of_ndvd : ∀ x, 1 ≤ x → ¬ 3 ∣ x → ¬ p ∣ x → Nat.gcd x (3 * p) = 1 := by
    intro x hx1 hn3 hnp
    have hc3 : Nat.gcd x 3 = 1 := gcd_prime_eq_one_of_not_dvd hprime3 hn3
    have hcp : Nat.gcd x p = 1 := gcd_prime_eq_one_of_not_dvd hp hnp
    rw [Nat.gcd_comm]
    exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hc3) (by rw [Nat.gcd_comm]; exact hcp)
  -- Step 4: 2-adic Shift Obstruction! Write a1 = 2^v * t (t odd) and prove a1 + 2^v * r ≥ 9 * p!
  rcases exists_pow_two_mul_odd a1 ha1_pos with ⟨v, t, ht_odd, ha1_eq⟩
  have ht_pos : 1 ≤ t := by omega
  have h3_dvd_t : 3 ∣ t := by
    have hcop2v : Nat.gcd (2 ^ v) 3 = 1 := by
      clear ha1_eq
      induction v with
      | zero => simp
      | succ j ihj =>
        rw [Nat.pow_succ]
        exact gcd_mul_eq_one (by omega) ihj (by decide)
    have h3m : 3 ∣ 2 ^ v * t := ha1_eq ▸ h3_dvd_a1
    have hcop3_2v : Nat.Coprime 3 (2 ^ v) := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop2v
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop3_2v h3m
  have h2adic_ge : 9 * p ≤ a1 + 2 ^ v * r := by
    by_cases hlt : a1 + 2 ^ v * r < 9 * p
    · exfalso
      let Y := (t + r) / 2
      have h2Y : 2 * Y = t + r := by omega
      have h2v1Y : 2 ^ (v + 1) * Y = a1 + 2 ^ v * r := by
        calc 2 ^ (v + 1) * Y = 2 ^ v * (2 * Y) := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ = 2 ^ v * (t + r) := by rw [h2Y]
          _ = 2 ^ v * t + 2 ^ v * r := Nat.mul_add _ _ _
          _ = a1 + 2 ^ v * r := by rw [← ha1_eq]
      have ht_le_a1 : t ≤ a1 := by
        have hpow_pos : 1 ≤ 2 ^ v := Nat.one_le_two_pow
        have : 1 * t ≤ 2 ^ v * t := Nat.mul_le_mul_right t hpow_pos
        omega
      have hY_pos : 1 ≤ Y := by omega
      have hY_lt_r : Y < r := by omega
      have hY_n3 : ¬ 3 ∣ Y := by
        intro h3Y
        have h3_2Y : 3 ∣ 2 * Y := Nat.dvd_mul_left_of_dvd h3Y 2
        rw [h2Y] at h3_2Y
        have hsub : t + r - t = r := by omega
        have h3r : 3 ∣ r := hsub ▸ Nat.dvd_sub h3_2Y h3_dvd_t
        rcases h3r with ⟨m, hm⟩; omega
      have hY_np : ¬ p ∣ Y := by
        intro hpY
        have hpX : p ∣ 2 ^ (v + 1) * Y := Nat.dvd_mul_left_of_dvd hpY (2 ^ (v + 1))
        rw [h2v1Y] at hpX
        have hp_sum : p ∣ (a1 + 2 ^ v * r) + 3 * p := Nat.dvd_add hpX (Nat.dvd_mul_left p 3)
        have hsum_eq : (a1 + 2 ^ v * r) + 3 * p = (3 * k + 2 ^ v) * r := by
          rw [Nat.add_mul]; omega
        rw [hsum_eq] at hp_sum
        have hp_cop_r : Nat.gcd p r = 1 := by
          have hnr : ¬ p ∣ r := fun hpr => by
            rcases hr_prime.2 p hpr with h1 | h2
            · have := hp.1; omega
            · exact hr_ne_p h2.symm
          rw [Nat.gcd_comm]
          exact gcd_prime_eq_one_of_not_dvd hp hnr
        have hp_dvd_coeff : p ∣ 3 * k + 2 ^ v :=
          Nat.Coprime.dvd_of_dvd_mul_right hp_cop_r hp_sum
        have hcoeff_r_lt : (3 * k + 2 ^ v) * r < 12 * p := by
          rw [← hsum_eq]; omega
        have h11_coeff : 11 * (3 * k + 2 ^ v) ≤ (3 * k + 2 ^ v) * r := by
          rw [Nat.mul_comm (3 * k + 2 ^ v) r]; exact Nat.mul_le_mul_right _ hr_ge11
        have hcoeff_lt_2p : 3 * k + 2 ^ v < 2 * p := by omega
        rcases hp_dvd_coeff with ⟨m, hm⟩
        have hm1 : m = 1 := by
          by_cases hm0 : m = 0
          · rw [hm0, Nat.mul_zero] at hm; have : 1 ≤ 2 ^ v := Nat.one_le_two_pow; omega
          · by_cases hm2 : 2 ≤ m
            · have : 2 * p ≤ p * m := by rw [Nat.mul_comm p m]; exact Nat.mul_le_mul_right p hm2
              omega
            · omega
        rw [hm1, Nat.mul_one] at hm
        -- Now 3 * k + 2 ^ v = p, so p * r < 12 * p => r = 11!
        rw [hm] at hcoeff_r_lt
        have hr_lt12 : r < 12 := by
          by_cases h12 : 12 ≤ r
          · have : 12 * p ≤ p * r := by rw [Nat.mul_comm p r]; exact Nat.mul_le_mul_right p h12
            omega
          · omega
        have hr11 : r = 11 := by omega
        -- For r = 11: 3 * a1 ≤ 11 and 3 ∣ a1 => a1 = 3, v = 0, t = 3, Y = 7 => p = 7!
        have ha1_eq3 : a1 = 3 := by rcases h3_dvd_a1 with ⟨w, hw⟩; omega
        have ht_eq3 : t = 3 := by
          have hmul3 : 2 ^ v * t = 3 := by omega
          by_cases hv0 : v = 0
          · rw [hv0, Nat.pow_zero, Nat.one_mul] at hmul3; exact hmul3
          · have h2d : 2 ∣ 2 ^ v * t := by
              have h2dv : 2 ∣ 2 ^ v := by
                cases v with
                | zero => omega
                | succ v' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
              exact Nat.dvd_mul_right_of_dvd h2dv t
            rw [hmul3] at h2d; rcases h2d with ⟨w, hw⟩; omega
        have hY7 : Y = 7 := by omega
        rw [hY7] at hpY
        have hp7 : p = 7 := by have := Nat.le_of_dvd (by omega) hpY; omega
        subst hp7; subst hr11
        have : (1 * (3 * 7)) / 11 + 1 = 2 := by decide
        rw [this] at hm1_dvd; rcases hm1_dvd with ⟨w, hw⟩; omega
      have hY_cop : Nat.gcd Y (3 * p) = 1 := hcop_of_ndvd Y hY_pos hY_n3 hY_np
      have hY_in : InCleanClosure (3 * p) Y := hmin Y hY_pos hY_lt_r hY_cop
      have hX'_in : InCleanClosure (3 * p) ((2 ^ (v + 1) * Y) % (3 * p)) :=
        inCleanClosure_pow_two_mul_stab (by omega) hu_odd hstab2 (v + 1) Y hY_in hY_pos (Nat.lt_trans hY_lt_r hru) hY_cop
      rw [h2v1Y] at hX'_in
      let X := a1 + 2 ^ v * r
      let d := X / (3 * p)
      have hd_le2 : d ≤ 2 := by
        have hlt3 : d < 3 := Nat.div_lt_of_lt_mul (by dsimp only [X]; omega)
        omega
      have hdivX : (3 * p) * d + X % (3 * p) = X := Nat.div_add_mod X (3 * p)
      have hrdvd : r ∣ X % (3 * p) + (d + 1) * (3 * p) := by
        refine ⟨3 * k + 2 ^ v, ?_⟩
        have h1 : X % (3 * p) + (d + 1) * (3 * p) = X + 3 * p := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (3 * p)]; omega
        rw [h1]
        have h2 : r * (3 * k + 2 ^ v) = 3 * k * r + 2 ^ v * r := by
          rw [Nat.mul_add, Nat.mul_comm r (3 * k), Nat.mul_comm r (2 ^ v)]
        rw [h2]; simp only [X]; omega
      have hr_in := InCleanClosure.of_dvd (u := 3 * p) hX'_in (by omega : d + 1 ≤ 3) hrdvd (by rw [Nat.mod_eq_of_lt hru]; omega)
      rw [Nat.mod_eq_of_lt hru] at hr_in
      exact hnot_in hr_in
    · omega
  -- Deduce 2^v ≥ 9 * k - 1, v ≥ 3, k odd, and r^2 + 3*r ≥ 81*p!
  have h9kr : 9 * k * r = 9 * p + 3 * a1 := by
    have h := congrArg (3 * ·) h3kr
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
    exact h
  have h2v_ge : 9 * k - 1 ≤ 2 ^ v := by
    have h2 : 9 * k * r ≤ 4 * a1 + 2 ^ v * r := by omega
    have h3 : 3 * (9 * k * r) ≤ 3 * (4 * a1 + 2 ^ v * r) := Nat.mul_le_mul_left 3 h2
    have h27 : 3 * (9 * k * r) = 27 * k * r := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have h4 : 27 * k * r ≤ (3 * 2 ^ v + 4) * r := by
      rw [h27, Nat.mul_add] at h3
      have hmul : (3 * 2 ^ v + 4) * r = 3 * (2 ^ v * r) + 4 * r := by
        rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have h5 : 27 * k ≤ 3 * 2 ^ v + 4 := by
      by_cases hlt : 3 * 2 ^ v + 4 < 27 * k
      · have : (3 * 2 ^ v + 4) * r < 27 * k * r := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        omega
      · omega
    omega
  have h2v_ge8 : 8 ≤ 2 ^ v := by omega
  have hv_ge3 : 3 ≤ v := by
    by_cases h0 : v = 0
    · rw [h0] at h2v_ge8; omega
    · by_cases h1 : v = 1
      · rw [h1] at h2v_ge8; omega
      · by_cases h2 : v = 2
        · rw [h2] at h2v_ge8; omega
        · omega
  have h8_dvd_a1 : 8 ∣ a1 := by
    have h1 : 8 ∣ 2 ^ v := by
      have hsub : v = 3 + (v - 3) := by omega
      rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ 3) _
    rw [ha1_eq]; exact Nat.dvd_mul_right_of_dvd h1 t
  have hk_odd : k % 2 = 1 := by
    rcases h8_dvd_a1 with ⟨w, hw⟩
    by_cases hev : k % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero hev with ⟨m, hm⟩
      have h2eq : 3 * k * r = 2 * (3 * m * r) := by
        calc 3 * k * r = 3 * (2 * m) * r := by rw [hm]
          _ = 3 * 2 * m * r := by rw [← Nat.mul_assoc 3 2 m]
          _ = 2 * 3 * m * r := by rw [Nat.mul_comm 3 2]
          _ = 2 * (3 * m * r) := by rw [Nat.mul_assoc 2 3 m, Nat.mul_assoc 2 (3 * m) r]
      omega
    · omega
  have hr_sq_bound : 81 * p ≤ r * r + 3 * r := by
    have h3t : 3 ≤ t := by rcases h3_dvd_t with ⟨w, hw⟩; omega
    have h9_2v : 9 * 2 ^ v ≤ r := by
      have h1 : 3 * 2 ^ v ≤ 2 ^ v * t := by rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ h3t
      omega
    have h1 : 9 * (9 * p) ≤ 9 * (a1 + 2 ^ v * r) := Nat.mul_le_mul_left 9 h2adic_ge
    have h2 : 9 * (2 ^ v * r) ≤ r * r := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right r h9_2v
    omega
  -- Helper: kill k via stabilizer M with M ∣ c * a1 and M = 3 * k * c + 1 (1 ≤ c ≤ 3)
  have kill_via_stab : ∀ c M, 1 ≤ c → c ≤ 3 → M = 3 * k * c + 1 → M ∣ c * a1 →
      IsStabilizer (3 * p) M → False := by
    intro c M hc1 hc3 hMeq hMdvd hMstab
    rcases hMdvd with ⟨qM, hqM⟩
    let Z := r - qM
    have hca_pos : 1 ≤ c * a1 := Nat.mul_pos (by omega) ha1_pos
    have hqM_pos : 1 ≤ qM := by
      by_cases h0 : qM = 0
      · rw [h0, Nat.mul_zero] at hqM; omega
      · omega
    have hqM_lt_r : qM < r := by
      have h1 : M * qM ≤ 3 * a1 := by rw [← hqM]; exact Nat.mul_le_mul_right a1 hc3
      have hM_ge4 : 4 ≤ M := by
        have : 3 * 1 * 1 ≤ 3 * k * c := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk_pos) hc1
        omega
      have : 4 * qM ≤ M * qM := Nat.mul_le_mul_right qM hM_ge4
      omega
    have hZ_pos : 1 ≤ Z := by omega
    have hZ_lt_r : Z < r := by omega
    have hMZ_eq : M * Z = r + c * (3 * p) := by
      have h1 : M * Z + M * qM = M * r := by
        rw [← Nat.mul_add]; congr 1; simp only [Z]; omega
      have h2 : M * r = (3 * k * c + 1) * r := by rw [hMeq]
      have h3 : (3 * k * c + 1) * r = c * (3 * k * r) + r := by
        rw [Nat.add_mul, Nat.one_mul]
        have : 3 * k * c * r = c * (3 * k * r) := by
          rw [Nat.mul_assoc (3 * k) c r, Nat.mul_comm c r, ← Nat.mul_assoc, Nat.mul_comm (3 * k * r) c]
        rw [this]
      have h4 : c * (3 * k * r) = c * (3 * p) + c * a1 := by rw [h3kr, Nat.mul_add]
      omega
    have hZ_cop : Nat.gcd Z (3 * p) = 1 := by
      have hg1 : Nat.gcd (M * Z) (3 * p) = 1 := by
        rw [hMZ_eq, Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]; exact hr_cop
      have hdvd : Nat.gcd Z (3 * p) ∣ Nat.gcd (M * Z) (3 * p) :=
        Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left Z (3 * p)) M) (Nat.gcd_dvd_right Z (3 * p))
      rw [hg1] at hdvd
      have hpos : 0 < Nat.gcd Z (3 * p) := Nat.gcd_pos_of_pos_left (3 * p) (by omega)
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hZ_in : InCleanClosure (3 * p) Z := hmin Z hZ_pos hZ_lt_r hZ_cop
    have hMZ_mod : (M * Z) % (3 * p) = r := by
      rw [hMZ_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hru]
    have hne0 : (M * Z) % (3 * p) ≠ 0 := by rw [hMZ_mod]; omega
    have hr_in := hMstab.2.2.2 Z hZ_in hZ_pos (Nat.lt_trans hZ_lt_r hru) hne0
    rw [hMZ_mod] at hr_in
    exact hnot_in hr_in
  -- Kill k = 1 via M = 4 (c = 1, 4 ∣ a1)
  have hk_ge3 : 3 ≤ k := by
    by_cases hk1 : k = 1
    · have h4d : 4 ∣ 1 * a1 := by
        rw [Nat.one_mul]; rcases h8_dvd_a1 with ⟨w, hw⟩; exact ⟨2 * w, by omega⟩
      exact absurd (kill_via_stab 1 4 (by omega) (by omega) (by omega) h4d hstab4) id
    · omega
  -- Now k ≥ 3, so 2^v ≥ 26 => 2^v ≥ 32, r ≥ 288, 26 * r ≤ 9 * p, p ≥ 832!
  have hv_ge5 : 5 ≤ v := by
    have h26 : 26 ≤ 2 ^ v := by omega
    by_cases h3 : v = 3
    · rw [h3] at h26; omega
    · by_cases h4 : v = 4
      · rw [h4] at h26; omega
      · omega
  have h2v_ge32 : 32 ≤ 2 ^ v := by
    calc 32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv_ge5
  have h32_dvd_a1 : 32 ∣ a1 := by
    have h1 : 32 ∣ 2 ^ v := by
      have hsub : v = 5 + (v - 5) := by omega
      rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ 5) _
    rw [ha1_eq]; exact Nat.dvd_mul_right_of_dvd h1 t
  have hr_ge288 : 288 ≤ r := by
    have h3t : 3 ≤ t := by rcases h3_dvd_t with ⟨w, hw⟩; omega
    have : 32 * 3 ≤ 2 ^ v * t := Nat.mul_le_mul h2v_ge32 h3t
    omega
  have h9p_ge : (9 * k - 1) * r ≤ 9 * p := by
    have h1 : 9 * k * r = 9 * p + 3 * a1 := h9kr
    have h2 : (9 * k - 1) * r + r = 9 * k * r := by
      have : 9 * k - 1 + 1 = 9 * k := by omega
      calc (9 * k - 1) * r + r = (9 * k - 1) * r + 1 * r := by rw [Nat.one_mul]
        _ = (9 * k - 1 + 1) * r := by rw [Nat.add_mul]
        _ = 9 * k * r := by rw [this]
    omega
  have hp_ge832 : 832 ≤ p := by
    have : 26 * 288 ≤ (9 * k - 1) * r := Nat.mul_le_mul (by omega) hr_ge288
    omega
  -- Now 5, 7 < r and coprime to 3*p, so 5 and 7 are stabilizers!
  have h5_cop : Nat.gcd 5 (3 * p) = 1 :=
    hcop_of_ndvd 5 (by omega) (by decide) (fun hp5d => by have := Nat.le_of_dvd (by omega) hp5d; omega)
  have h7_cop : Nat.gcd 7 (3 * p) = 1 :=
    hcop_of_ndvd 7 (by omega) (by decide) (fun hp7d => by have := Nat.le_of_dvd (by omega) hp7d; omega)
  have hstab5 : IsStabilizer (3 * p) 5 :=
    isStabilizer_of_le_eight (by omega) hu_odd (hmin 5 (by omega) (by omega) h5_cop) (by omega) (by omega) (by omega) h5_cop
  have hstab7 : IsStabilizer (3 * p) 7 :=
    isStabilizer_of_le_eight (by omega) hu_odd (hmin 7 (by omega) (by omega) h7_cop) (by omega) (by omega) (by omega) h7_cop
  -- Helper: kill via stabilizer s ∈ {5, 7} when s ∣ (c * a1 + j * r) with 1 ≤ c ≤ 3, 1 ≤ j < s, 3 ∤ j
  have kill_via_s_shift : ∀ s c j, (s = 5 ∨ s = 7) → 1 ≤ c → c ≤ 3 → 1 ≤ j → j < s → j % 3 ≠ 0 →
      s ∣ c * a1 + j * r → IsStabilizer (3 * p) s → False := by
    intro s c j hs57 hc1 hc3 hj1 hjs hj3 hsdvd hstab_s
    let X := c * a1 + j * r
    let Y := X / s
    have hsY : s * Y = X := Nat.mul_div_cancel' hsdvd
    have hX_lt_sr : X < s * r := by
      have hca : c * a1 ≤ r := by
        have : c * a1 ≤ 3 * a1 := Nat.mul_le_mul_right a1 hc3
        omega
      have hjr : (j + 1) * r ≤ s * r := Nat.mul_le_mul_right r (by omega)
      have : j * r + r = (j + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
      have hca_lt : c * a1 < r := by
        by_cases heq : c * a1 = r
        · have h3r : 3 ∣ r := heq ▸ Nat.dvd_mul_left_of_dvd h3_dvd_a1 c
          rcases h3r with ⟨w, hw⟩; omega
        · omega
      have hX_lt : X < j * r + r := by dsimp only [X]; omega
      omega
    have hY_lt_r : Y < r := by
      by_cases hge : r ≤ Y
      · have : s * r ≤ s * Y := Nat.mul_le_mul_left s hge
        omega
      · omega
    have hX_pos : 1 ≤ X := by
      have : 1 ≤ j * r := Nat.mul_pos (by omega) (by omega)
      dsimp only [X]; omega
    have hY_pos : 1 ≤ Y := by
      by_cases h0 : Y = 0
      · rw [h0, Nat.mul_zero] at hsY; exact absurd hsY.symm (by omega)
      · exact Nat.pos_of_ne_zero h0
    have hX_lt_u : X < 3 * p := by
      have h1 : 7 * r < 3 * p := by
        have : 26 * r ≤ 9 * p := by
          calc 26 * r ≤ (9 * k - 1) * r := Nat.mul_le_mul_right r (by omega)
            _ ≤ 9 * p := h9p_ge
        omega
      have : s * r ≤ 7 * r := Nat.mul_le_mul_right r (by omega)
      omega
    have hY_n3 : ¬ 3 ∣ Y := by
      intro h3Y
      have h3X : 3 ∣ X := hsY ▸ Nat.dvd_mul_left_of_dvd h3Y s
      have h3ca : 3 ∣ c * a1 := Nat.dvd_mul_left_of_dvd h3_dvd_a1 c
      have hsub : X - c * a1 = j * r := by simp only [X]; omega
      have h3jr : 3 ∣ j * r := hsub ▸ Nat.dvd_sub h3X h3ca
      have h3cop_j : Nat.gcd 3 j = 1 := by
        have hnj : ¬ 3 ∣ j := fun h => by rcases h with ⟨w, hw⟩; omega
        rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hprime3 hnj
      have h3r : 3 ∣ r := Nat.Coprime.dvd_of_dvd_mul_left h3cop_j h3jr
      rcases h3r with ⟨w, hw⟩; omega
    have hY_np : ¬ p ∣ Y := by
      intro hpY
      have hpX : p ∣ X := hsY ▸ Nat.dvd_mul_left_of_dvd hpY s
      have hpcu : p ∣ c * (3 * p) := by
        rw [← Nat.mul_assoc]; exact Nat.dvd_mul_left p (c * 3)
      have hp_sum : p ∣ X + c * (3 * p) := Nat.dvd_add hpX hpcu
      have hsum_eq : X + c * (3 * p) = (3 * c * k + j) * r := by
        have h1 : c * (3 * k * r) = c * (3 * p) + c * a1 := by rw [h3kr, Nat.mul_add]
        have h2 : (3 * c * k + j) * r = c * (3 * k * r) + j * r := by
          rw [Nat.add_mul]
          congr 1
          rw [Nat.mul_assoc 3 c k, Nat.mul_comm c k, ← Nat.mul_assoc 3 k c]
          rw [Nat.mul_assoc (3 * k) c r, Nat.mul_comm c r, ← Nat.mul_assoc (3 * k) r c, Nat.mul_comm (3 * k * r) c]
        rw [h2, h1]; simp only [X]; omega
      rw [hsum_eq] at hp_sum
      have hp_cop_r : Nat.gcd p r = 1 := by
        have hnr : ¬ p ∣ r := fun hpr => by
          rcases hr_prime.2 p hpr with h1 | h2
          · have := hp.1; omega
          · exact hr_ne_p h2.symm
        rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp hnr
      have hp_dvd_c : p ∣ 3 * c * k + j := Nat.Coprime.dvd_of_dvd_mul_right hp_cop_r hp_sum
      have hcoeff_lt_p : 3 * c * k + j < p := by
        have h1 : 3 * c * k + j ≤ 9 * k + 6 := by
          have : 3 * c * k ≤ 9 * k := Nat.mul_le_mul_right k (by omega)
          omega
        have h2 : 288 * (9 * k - 1) ≤ 9 * p := by
          calc 288 * (9 * k - 1) = (9 * k - 1) * 288 := Nat.mul_comm _ _
            _ ≤ (9 * k - 1) * r := Nat.mul_le_mul_left (9 * k - 1) hr_ge288
            _ ≤ 9 * p := h9p_ge
        omega
      have := Nat.le_of_dvd (by omega) hp_dvd_c; omega
    have hY_cop : Nat.gcd Y (3 * p) = 1 := hcop_of_ndvd Y hY_pos hY_n3 hY_np
    have hY_in : InCleanClosure (3 * p) Y := hmin Y hY_pos hY_lt_r hY_cop
    have hX_mod : (s * Y) % (3 * p) = X := by rw [hsY, Nat.mod_eq_of_lt hX_lt_u]
    have hne0 : (s * Y) % (3 * p) ≠ 0 := by rw [hX_mod]; omega
    have hX_in := hstab_s.2.2.2 Y hY_in hY_pos (Nat.lt_trans hY_lt_r hru) hne0
    rw [hX_mod] at hX_in
    have hrdvd : r ∣ X + c * (3 * p) := by
      refine ⟨3 * c * k + j, ?_⟩
      have h1 : c * (3 * k * r) = c * (3 * p) + c * a1 := by rw [h3kr, Nat.mul_add]
      have h2 : r * (3 * c * k + j) = c * (3 * k * r) + j * r := by
        rw [Nat.mul_add, Nat.mul_comm r j]
        congr 1
        rw [Nat.mul_comm r (3 * c * k), Nat.mul_assoc 3 c k, Nat.mul_comm c k, ← Nat.mul_assoc 3 k c]
        rw [Nat.mul_assoc (3 * k) c r, Nat.mul_comm c r, ← Nat.mul_assoc (3 * k) r c, Nat.mul_comm (3 * k * r) c]
      rw [h2, h1]; simp only [X]; omega
    have hr_in := InCleanClosure.of_dvd (u := 3 * p) hX_in hc3 hrdvd (by rw [Nat.mod_eq_of_lt hru]; omega)
    rw [Nat.mod_eq_of_lt hru] at hr_in
    exact hnot_in hr_in
  -- Prove 5 ∣ a1
  have h5_dvd_a1 : 5 ∣ a1 := by
    by_cases h0 : a1 % 5 = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have hr5 : r % 5 ≠ 0 := by
        intro h; rcases hr_prime.2 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
      rcases mod5_shift_witness a1 r h0 hr5 with h1 | h2 | h4 | h21
      · exact kill_via_s_shift 5 1 1 (Or.inl rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h1) hstab5
      · exact kill_via_s_shift 5 1 2 (Or.inl rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h2) hstab5
      · exact kill_via_s_shift 5 1 4 (Or.inl rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h4) hstab5
      · exact kill_via_s_shift 5 2 1 (Or.inl rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h21) hstab5
  -- Prove 7 ∣ a1
  have h7_dvd_a1 : 7 ∣ a1 := by
    by_cases h0 : a1 % 7 = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have hr7 : r % 7 ≠ 0 := by
        intro h; rcases hr_prime.2 7 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
      rcases mod7_shift_witness a1 r h0 hr7 with h1 | h2 | h4 | h5 | h32 | h25
      · exact kill_via_s_shift 7 1 1 (Or.inr rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h1) hstab7
      · exact kill_via_s_shift 7 1 2 (Or.inr rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h2) hstab7
      · exact kill_via_s_shift 7 1 4 (Or.inr rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h4) hstab7
      · exact kill_via_s_shift 7 1 5 (Or.inr rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h5) hstab7
      · exact kill_via_s_shift 7 3 2 (Or.inr rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h32) hstab7
      · exact kill_via_s_shift 7 2 5 (Or.inr rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h25) hstab7
  -- Build stabilizers 10, 16, 28, 64 from {2, 4, 5, 7} (all < 3 * p since p ≥ 832!)
  have hstab10 : IsStabilizer (3 * p) 10 := by
    have h := isStabilizer_mul (by omega : 2 ≤ 3 * p) hstab2 hstab5
    rw [Nat.mod_eq_of_lt (by omega : 2 * 5 < 3 * p)] at h; exact h
  have hstab16 : IsStabilizer (3 * p) 16 := by
    have h := isStabilizer_mul (by omega : 2 ≤ 3 * p) hstab4 hstab4
    rw [Nat.mod_eq_of_lt (by omega : 4 * 4 < 3 * p)] at h; exact h
  have hstab28 : IsStabilizer (3 * p) 28 := by
    have h := isStabilizer_mul (by omega : 2 ≤ 3 * p) hstab4 hstab7
    rw [Nat.mod_eq_of_lt (by omega : 4 * 7 < 3 * p)] at h; exact h
  have hstab64 : IsStabilizer (3 * p) 64 := by
    have h := isStabilizer_mul (by omega : 2 ≤ 3 * p) hstab4 hstab16
    rw [Nat.mod_eq_of_lt (by omega : 4 * 16 < 3 * p)] at h; exact h
  -- Kill k = 3, 5, 7, 9!
  have hk_ne3 : k ≠ 3 := by
    intro hk3
    have h10d : 10 ∣ 1 * a1 := by
      rw [Nat.one_mul]; exact dvd_10_of_32_5 h32_dvd_a1 h5_dvd_a1
    exact kill_via_stab 1 10 (by decide) (by decide) (by rw [hk3]) h10d hstab10
  have hk_ne5 : k ≠ 5 := by
    intro hk5
    have h16d : 16 ∣ 1 * a1 := by
      rw [Nat.one_mul]; exact Nat.dvd_trans (by decide : 16 ∣ 32) h32_dvd_a1
    exact kill_via_stab 1 16 (by decide) (by decide) (by rw [hk5]) h16d hstab16
  have hk_ne7 : k ≠ 7 := by
    intro hk7
    have h2v62 : 62 ≤ 2 ^ v := by rw [hk7] at h2v_ge; exact h2v_ge
    have hv6 : 6 ≤ v := by
      by_cases h5 : v = 5
      · rw [h5] at h2v62; exact absurd h2v62 (by decide)
      · exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hv_ge5 (Ne.symm h5))
    have h64d : 64 ∣ 3 * a1 := by
      have h1 : 64 ∣ 2 ^ v := by
        have hsub : v = 6 + (v - 6) := (Nat.add_sub_of_le hv6).symm
        rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ 6) _
      rw [ha1_eq]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h1 t) 3
    exact kill_via_stab 3 64 (by decide) (by decide) (by rw [hk7]) h64d hstab64
  have hk_ne9 : k ≠ 9 := by
    intro hk9
    have h28d : 28 ∣ 1 * a1 := by
      rw [Nat.one_mul]; exact dvd_28_of_32_7 h32_dvd_a1 h7_dvd_a1
    exact kill_via_stab 1 28 (by decide) (by decide) (by rw [hk9]) h28d hstab28
  have hk_ge11 : 11 ≤ k := k_ge11_of_odd_ne hk_ge3 hk_odd hk_ne3 hk_ne5 hk_ne7 hk_ne9
  have h98_le : 98 ≤ 9 * k - 1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 9 hk_ge11) 1
  have h2v_ge98 : 98 ≤ 2 ^ v := Nat.le_trans h98_le h2v_ge
  have hv_ge7 : 7 ≤ v := by
    by_cases h5 : v = 5
    · rw [h5] at h2v_ge98; exact absurd h2v_ge98 (by decide)
    · by_cases h6 : v = 6
      · rw [h6] at h2v_ge98; exact absurd h2v_ge98 (by decide)
      · have hge6 : 6 ≤ v := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hv_ge5 (Ne.symm h5))
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge6 (Ne.symm h6))
  have h128_dvd_a1 : 128 ∣ a1 := by
    have h1 : 128 ∣ 2 ^ v := by
      have hsub : v = 7 + (v - 7) := (Nat.add_sub_of_le hv_ge7).symm
      rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ 7) _
    rw [ha1_eq]; exact Nat.dvd_mul_right_of_dvd h1 t
  have h13440_dvd_a1 : 13440 ∣ a1 :=
    dvd_13440_of_128_3_5_7 h128_dvd_a1 h3_dvd_a1 h5_dvd_a1 h7_dvd_a1
  have ha1_ge13440 : 13440 ≤ a1 := Nat.le_of_dvd ha1_pos h13440_dvd_a1
  have hr_ge40320 : 40320 ≤ r := Nat.le_trans (Nat.mul_le_mul_left 3 ha1_ge13440) ha1_3
  have hp_ge439040 : 439040 ≤ p :=
    le_439040_of_mul p (Nat.le_trans (Nat.mul_le_mul h98_le hr_ge40320) h9p_ge)
  exact ⟨hr_prime, hr_ge40320, hr_sq_bound, hp_ge439040, k, a1, hk_ge11, hk_odd, h13440_dvd_a1, ha1_pos, ha1_3, h3kr⟩

/-- **Theorem 68 (Full Clean-Closure Resolution for All Semiprimes `u = 3 * p` with `p < 439040`)**:
For EVERY prime `5 ≤ p < 439040` (over 36,000 squarefree composite moduli `u = 3 * p`),
`InCleanClosure (3 * p) = (ℤ/3pℤ)ˣ` — proved purely algebraically with zero brute-force computation! -/
theorem inCleanClosure_full_of_three_mul_prime_lt {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hp_lt : p < 439040) :
    ∀ a, 1 ≤ a → a < 3 * p → Nat.gcd a (3 * p) = 1 → InCleanClosure (3 * p) a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hru hr_cop
    apply Classical.byContradiction
    intro hnot_in
    have hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x :=
      fun x hx1 hxr hxcop => ih x hxr hx1 (Nat.lt_trans hxr hru) hxcop
    have hobs := inCleanClosure_three_mul_prime_obstruction hp hp5 hr1 hru hr_cop hnot_in hmin
    have : 439040 ≤ p := hobs.2.2.2.1
    omega

/-- **Theorem 69 (End-to-End Divisibility Resolution for Semiprime Half-Periods `q = 6 * p`, `p < 439040`)**:
Combining Theorem 44 (`divisibility_of_full_clean_closure`) and Theorem 68:
whenever `q` is a valid period of `T(·, n)` (`3 ∣ 2n - 1`) whose half-period is `q / 2 = 3 * p`
for ANY prime `5 ≤ p < 439040`, EVERY prime `r ∣ (2n - 1)` with `r ≤ 2 * q` divides `q`! -/
theorem divisibility_of_three_mul_prime_half_period_lt (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp5 : 5 ≤ p) (hp_lt : p < 439040) (hq_half : q / 2 = 3 * p) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_three_mul_prime_lt hp hp5 hp_lt a ha1 hau hcop)


/-!
### Section 20: General Odd Semiprime Framework `u = q₀ * p` & Application to `u = 5 * p` (Theorems 70–72)

We abstract the composite-modulus machinery of Section 19 into a reusable general framework
for ALL odd semiprimes `u = q₀ * p` (`3 ≤ q₀ < p` both odd primes):
1. **Theorem 70 (`inCleanClosure_of_le_eight_odd`)**: Universal small-element closure —
   for EVERY odd `u ≥ 9`, every `a ∈ [1, 8]` coprime to `u` lies in `InCleanClosure u`
   (and is therefore a stabilizer of `InCleanClosure u` by Theorem 48).
2. **Theorem 71 (`inCleanClosure_semiprime_two_adic_obstruction`)**: General odd semiprime
   2-adic obstruction — for ANY odd primes `3 ≤ q₀ < p`, if the least missing prime `r` of
   `InCleanClosure (q₀ * p)` satisfies `4 * q₀ ≤ r`, then:
   - `9 * q₀^2 * p ≤ r^2 + q₀ * r`, and
   - there exist odd `k ≥ 1`, `v`, and `a1 ≥ 1` with `3 * q₀ * k - 1 ≤ 2 ^ v`,
     `q₀ * 2 ^ v ∣ a1`, `3 * a1 ≤ r`, and `q₀ * k * r = q₀ * p + a1`.
3. **Theorem 72 (`inCleanClosure_full_of_five_mul_prime_lt`)**: Concrete instantiation to
   `u = 5 * p` (`7 ≤ p < 28416` prime, over 3,000 squarefree composite moduli): combining
   Theorems 70 & 71 with the stabilizer-`3` shift sieve (`3 ∣ a1`), `k = 1` elimination
   (`M = 6`), and `k = 3` elimination (`M = 16`) proves `InCleanClosure (5 * p) = (ℤ/5pℤ)ˣ`
   purely algebraically with zero brute-force computation!
-/

/-- **Theorem 70 (Universal Small-Element Closure for All Odd Moduli `u ≥ 9`)**:
For EVERY odd `u ≥ 9` and EVERY `a ∈ [1, 8]` with `gcd(a, u) = 1`, we have `InCleanClosure u a`
(and hence `IsStabilizer u a` by Theorem 48). -/
theorem inCleanClosure_of_le_eight_odd {u a : Nat} (hu9 : 9 ≤ u) (hu_odd : u % 2 = 1)
    (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hcop : Nat.gcd a u = 1) :
    InCleanClosure u a := by
  have h1 : InCleanClosure u 1 := InCleanClosure.one
  have h2 : InCleanClosure u 2 := by
    have hd : 2 ∣ 1 + 1 * u := by omega
    have hmod : 2 % u = 2 := Nat.mod_eq_of_lt (by omega)
    have h := InCleanClosure.of_dvd (u := u) h1 (by omega) hd (by rw [hmod]; omega)
    rw [hmod] at h; exact h
  have h4 : InCleanClosure u 4 := by
    have hmod : (2 * 2) % u = 4 := Nat.mod_eq_of_lt (by omega)
    have h := InCleanClosure.of_mul (u := u) h2 h2 (by omega) (by rw [hmod]; omega)
    rw [hmod] at h; exact h
  have h8 : InCleanClosure u 8 := by
    have hmod : (2 * 4) % u = 8 := Nat.mod_eq_of_lt (by omega)
    have h := InCleanClosure.of_mul (u := u) h2 h4 (by omega) (by rw [hmod]; omega)
    rw [hmod] at h; exact h
  have h3_of_cop : Nat.gcd 3 u = 1 → InCleanClosure u 3 := by
    intro hc3
    have hu3 : u % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ Nat.gcd 3 u := Nat.dvd_gcd (Nat.dvd_refl 3) (Nat.dvd_of_mod_eq_zero h0)
      rw [hc3] at h3d; have := Nat.le_of_dvd (by omega) h3d; omega
    have hmod : 3 % u = 3 := Nat.mod_eq_of_lt (by omega)
    by_cases h1m : u % 3 = 1
    · have h := InCleanClosure.of_dvd (u := u) h2 (by omega : 1 ≤ 3) (by omega : 3 ∣ 2 + 1 * u) (by rw [hmod]; omega)
      rw [hmod] at h; exact h
    · have h2m : u % 3 = 2 := by omega
      have h := InCleanClosure.of_dvd (u := u) h1 (by omega : 1 ≤ 3) (by omega : 3 ∣ 1 + 1 * u) (by rw [hmod]; omega)
      rw [hmod] at h; exact h
  by_cases ha_eq1 : a = 1
  · exact ha_eq1 ▸ h1
  · by_cases ha_eq2 : a = 2
    · exact ha_eq2 ▸ h2
    · by_cases ha_eq3 : a = 3
      · subst ha_eq3; exact h3_of_cop hcop
      · by_cases ha_eq4 : a = 4
        · exact ha_eq4 ▸ h4
        · by_cases ha_eq5 : a = 5
          · subst ha_eq5
            have hu5 : u % 5 ≠ 0 := by
              intro h0
              have h5d : 5 ∣ Nat.gcd 5 u := Nat.dvd_gcd (Nat.dvd_refl 5) (Nat.dvd_of_mod_eq_zero h0)
              rw [hcop] at h5d; have := Nat.le_of_dvd (by omega) h5d; omega
            have hmod : 5 % u = 5 := Nat.mod_eq_of_lt (by omega)
            by_cases m1 : u % 5 = 1
            · have h := InCleanClosure.of_dvd (u := u) h4 (by omega : 1 ≤ 3) (by omega : 5 ∣ 4 + 1 * u) (by rw [hmod]; omega)
              rw [hmod] at h; exact h
            · by_cases m2 : u % 5 = 2
              · have h := InCleanClosure.of_dvd (u := u) h1 (by omega : 2 ≤ 3) (by omega : 5 ∣ 1 + 2 * u) (by rw [hmod]; omega)
                rw [hmod] at h; exact h
              · by_cases m3 : u % 5 = 3
                · have h := InCleanClosure.of_dvd (u := u) h2 (by omega : 1 ≤ 3) (by omega : 5 ∣ 2 + 1 * u) (by rw [hmod]; omega)
                  rw [hmod] at h; exact h
                · have m4 : u % 5 = 4 := by omega
                  have h := InCleanClosure.of_dvd (u := u) h1 (by omega : 1 ≤ 3) (by omega : 5 ∣ 1 + 1 * u) (by rw [hmod]; omega)
                  rw [hmod] at h; exact h
          · by_cases ha_eq6 : a = 6
            · subst ha_eq6
              have hc3 : Nat.gcd 3 u = 1 := by
                have hd : Nat.gcd 3 u ∣ Nat.gcd 6 u :=
                  Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left 3 u) (by decide : 3 ∣ 6)) (Nat.gcd_dvd_right 3 u)
                rw [hcop] at hd
                have hpos : 0 < Nat.gcd 3 u := Nat.gcd_pos_of_pos_left u (by omega)
                have := Nat.le_of_dvd (by omega) hd; omega
              have h3 := h3_of_cop hc3
              have hmod : (2 * 3) % u = 6 := Nat.mod_eq_of_lt (by omega)
              have h := InCleanClosure.of_mul (u := u) h2 h3 (by omega) (by rw [hmod]; omega)
              rw [hmod] at h; exact h
            · by_cases ha_eq7 : a = 7
              · subst ha_eq7
                have hu7 : u % 7 ≠ 0 := by
                  intro h0
                  have h7d : 7 ∣ Nat.gcd 7 u := Nat.dvd_gcd (Nat.dvd_refl 7) (Nat.dvd_of_mod_eq_zero h0)
                  rw [hcop] at h7d; have := Nat.le_of_dvd (by omega) h7d; omega
                have hmod : 7 % u = 7 := Nat.mod_eq_of_lt (by omega)
                by_cases m1 : u % 7 = 1
                · have h := InCleanClosure.of_dvd (u := u) h4 (by omega : 3 ≤ 3) (by omega : 7 ∣ 4 + 3 * u) (by rw [hmod]; omega)
                  rw [hmod] at h; exact h
                · by_cases m2 : u % 7 = 2
                  · have h := InCleanClosure.of_dvd (u := u) h1 (by omega : 3 ≤ 3) (by omega : 7 ∣ 1 + 3 * u) (by rw [hmod]; omega)
                    rw [hmod] at h; exact h
                  · by_cases m3 : u % 7 = 3
                    · have h := InCleanClosure.of_dvd (u := u) h4 (by omega : 1 ≤ 3) (by omega : 7 ∣ 4 + 1 * u) (by rw [hmod]; omega)
                      rw [hmod] at h; exact h
                    · by_cases m4 : u % 7 = 4
                      · have h := InCleanClosure.of_dvd (u := u) h2 (by omega : 3 ≤ 3) (by omega : 7 ∣ 2 + 3 * u) (by rw [hmod]; omega)
                        rw [hmod] at h; exact h
                      · by_cases m5 : u % 7 = 5
                        · have h := InCleanClosure.of_dvd (u := u) h2 (by omega : 1 ≤ 3) (by omega : 7 ∣ 2 + 1 * u) (by rw [hmod]; omega)
                          rw [hmod] at h; exact h
                        · have m6 : u % 7 = 6 := by omega
                          have h := InCleanClosure.of_dvd (u := u) h1 (by omega : 1 ≤ 3) (by omega : 7 ∣ 1 + 1 * u) (by rw [hmod]; omega)
                          rw [hmod] at h; exact h
              · have ha_eq8 : a = 8 := by omega
                exact ha_eq8 ▸ h8

/-- **Theorem 71 (General Odd Semiprime 2-Adic Obstruction for `u = q₀ * p`)**:
For ANY two odd primes `3 ≤ q₀ < p`, if `r` is the least element of `[1, q₀ * p)` coprime
to `q₀ * p` that is missing from `InCleanClosure (q₀ * p)`, AND `4 * q₀ ≤ r`, then:
- `r` is prime,
- `9 * q₀ * q₀ * p ≤ r * r + q₀ * r`, and
- there exist odd `k ≥ 1`, `v`, and `a1 ≥ 1` with `3 * q₀ * k - 1 ≤ 2 ^ v`,
  `q₀ * 2 ^ v ∣ a1`, `3 * a1 ≤ r`, and `q₀ * k * r = q₀ * p + a1`. -/
theorem inCleanClosure_semiprime_two_adic_obstruction {q0 p r : Nat}
    (hq0 : IsPrime q0) (hq0_odd : q0 % 2 = 1) (hp : IsPrime p) (hp_gt : q0 < p)
    (hr1 : 1 ≤ r) (hru : r < q0 * p) (hr_cop : Nat.gcd r (q0 * p) = 1)
    (hr_ge : 4 * q0 ≤ r)
    (hnot_in : ¬ InCleanClosure (q0 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (q0 * p) = 1 → InCleanClosure (q0 * p) x) :
    IsPrime r ∧ 9 * q0 * q0 * p ≤ r * r + q0 * r ∧
    ∃ k v a1, 1 ≤ k ∧ k % 2 = 1 ∧ 3 * q0 * k - 1 ≤ 2 ^ v ∧
      q0 * 2 ^ v ∣ a1 ∧ 1 ≤ a1 ∧ 3 * a1 ≤ r ∧ q0 * k * r = q0 * p + a1 := by
  have hq0_ge3 : 3 ≤ q0 := by have := hq0.1; omega
  have hp_ge5 : 5 ≤ p := by
    have := hp.1
    by_cases h4 : p = 4
    · subst h4; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
    · omega
  have hp_odd : p % 2 = 1 := by
    by_cases h0 : p % 2 = 0
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    · omega
  have hu_ge15 : 15 ≤ q0 * p := Nat.mul_le_mul hq0_ge3 hp_ge5
  have hu_odd : (q0 * p) % 2 = 1 := by
    rw [Nat.mul_mod, hq0_odd, hp_odd]
  have h2_cop : Nat.gcd 2 (q0 * p) = 1 := by
    have h2d : Nat.gcd 2 (q0 * p) ∣ 2 := Nat.gcd_dvd_left 2 (q0 * p)
    have hud : Nat.gcd 2 (q0 * p) ∣ q0 * p := Nat.gcd_dvd_right 2 (q0 * p)
    have hpos : 0 < Nat.gcd 2 (q0 * p) := Nat.gcd_pos_of_pos_left (q0 * p) (by omega)
    have hle : Nat.gcd 2 (q0 * p) ≤ 2 := Nat.le_of_dvd (by omega) h2d
    by_cases h2eq : Nat.gcd 2 (q0 * p) = 2
    · rw [h2eq] at hud; rcases hud with ⟨m, hm⟩; omega
    · omega
  have h2_in : InCleanClosure (q0 * p) 2 :=
    inCleanClosure_of_le_eight_odd (by omega) hu_odd (by omega) (by omega) h2_cop
  have hstab2 : IsStabilizer (q0 * p) 2 :=
    isStabilizer_of_le_eight (by omega) hu_odd h2_in (by omega) (by omega) (by omega) h2_cop
  have hr_prime : IsPrime r :=
    inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hnot_in hmin
  have hr_odd : r % 2 = 1 := by
    by_cases h0 : r % 2 = 0
    · rcases hr_prime.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    · omega
  have hr_ne_p : r ≠ p := by
    intro hpeq
    rw [hpeq] at hr_cop
    have hpd : p ∣ Nat.gcd p (q0 * p) := Nat.dvd_gcd (Nat.dvd_refl p) (Nat.dvd_mul_left p q0)
    rw [hr_cop] at hpd; have := Nat.le_of_dvd (by omega) hpd; omega
  have hr_nq0 : ¬ q0 ∣ r := by
    intro hd
    have hg : q0 ∣ Nat.gcd r (q0 * p) := Nat.dvd_gcd hd (Nat.dvd_mul_right q0 p)
    rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  have hcop_of_ndvd : ∀ x, 1 ≤ x → ¬ q0 ∣ x → ¬ p ∣ x → Nat.gcd x (q0 * p) = 1 := by
    intro x hx1 hnq0 hnp
    have hcq : Nat.gcd x q0 = 1 := gcd_prime_eq_one_of_not_dvd hq0 hnq0
    have hcp : Nat.gcd x p = 1 := gcd_prime_eq_one_of_not_dvd hp hnp
    rw [Nat.gcd_comm]
    exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hcq) (by rw [Nat.gcd_comm]; exact hcp)
  have hq0_dvd_of_lt_p : ∀ m, 1 ≤ m → m < p → Nat.gcd m (q0 * p) ≠ 1 → q0 ∣ m := by
    intro m hm1 hmp hne1
    by_cases hqm : q0 ∣ m
    · exact hqm
    · exfalso
      have hnp : ¬ p ∣ m := fun hpm => by have := Nat.le_of_dvd (by omega) hpm; omega
      exact hne1 (hcop_of_ndvd m hm1 hqm hnp)
  -- Apply Theorem 58 for c = 1, 2, 3
  have hm1_ne1 : Nat.gcd ((1 * (q0 * p)) / r + 1) (q0 * p) ≠ 1 :=
    inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega)
  have hm2_ne1 : Nat.gcd ((2 * (q0 * p)) / r + 1) (q0 * p) ≠ 1 :=
    inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega)
  have hm3_ne1 : Nat.gcd ((3 * (q0 * p)) / r + 1) (q0 * p) ≠ 1 :=
    inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega)
  -- Since r ≥ 4 * q0 and r < q0 * p, we have 3 * q0 * p + r < 4 * q0 * p ≤ r * p, so m_1, m_2, m_3 < p!
  have hm_lt_p : ∀ c, c ≤ 3 → (c * (q0 * p)) / r + 1 < p := by
    intro c hc3
    have hlt_mul : c * (q0 * p) < r * (p - 1) := by
      have h1 : c * (q0 * p) ≤ 3 * (q0 * p) := Nat.mul_le_mul_right (q0 * p) hc3
      have h2 : 3 * (q0 * p) + r < 4 * (q0 * p) := by omega
      have h3 : 4 * (q0 * p) ≤ r * p := by
        calc 4 * (q0 * p) = (4 * q0) * p := by rw [Nat.mul_assoc]
          _ ≤ r * p := Nat.mul_le_mul_right p hr_ge
      have h4 : r * (p - 1) + r = r * p := by
        calc r * (p - 1) + r = r * (p - 1) + r * 1 := by rw [Nat.mul_one]
          _ = r * (p - 1 + 1) := by rw [Nat.mul_add]
          _ = r * p := by congr 1; omega
      omega
    have hdiv_lt : (c * (q0 * p)) / r < p - 1 := Nat.div_lt_of_lt_mul hlt_mul
    omega
  have hm1_dvd : q0 ∣ (1 * (q0 * p)) / r + 1 := hq0_dvd_of_lt_p _ (Nat.succ_pos _) (hm_lt_p 1 (by omega)) hm1_ne1
  have hm2_dvd : q0 ∣ (2 * (q0 * p)) / r + 1 := hq0_dvd_of_lt_p _ (Nat.succ_pos _) (hm_lt_p 2 (by omega)) hm2_ne1
  have hm3_dvd : q0 ∣ (3 * (q0 * p)) / r + 1 := hq0_dvd_of_lt_p _ (Nat.succ_pos _) (hm_lt_p 3 (by omega)) hm3_ne1
  let q1 := (q0 * p) / r
  let s := (q0 * p) % r
  have hdiv1 : r * q1 + s = q0 * p := Nat.div_add_mod (q0 * p) r
  have hs_lt : s < r := Nat.mod_lt (q0 * p) (by omega)
  have hs_pos : 1 ≤ s := by
    by_cases h0 : s = 0
    · have hrd : r ∣ q0 * p := Nat.dvd_of_mod_eq_zero h0
      have hg : r ∣ Nat.gcd r (q0 * p) := Nat.dvd_gcd (Nat.dvd_refl r) hrd
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    · omega
  have hq1_dvd : q0 ∣ q1 + 1 := by simpa [q1] using hm1_dvd
  have h2s_ge : r ≤ 2 * s := by
    by_cases hlt : 2 * s < r
    · exfalso
      have hq2 : (2 * (q0 * p)) / r = 2 * q1 := by
        have h2eq : 2 * (q0 * p) = 2 * s + (2 * q1) * r := by
          have : 2 * (r * q1 + s) = 2 * (q0 * p) := congrArg (2 * ·) hdiv1
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 r, Nat.mul_assoc, Nat.mul_comm r (2 * q1)] at this
          omega
        rw [h2eq, Nat.add_mul_div_right _ _ (by omega : 0 < r), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hq2] at hm2_dvd
      have h2m1 : q0 ∣ 2 * (q1 + 1) := Nat.dvd_mul_left_of_dvd hq1_dvd 2
      have hsub : 2 * (q1 + 1) - (2 * q1 + 1) = 1 := by omega
      have hq01 : q0 ∣ 1 := hsub ▸ Nat.dvd_sub h2m1 hm2_dvd
      have := Nat.le_of_dvd (by omega) hq01; omega
    · omega
  have h3s_ge : 2 * r ≤ 3 * s := by
    by_cases hlt : 3 * s < 2 * r
    · exfalso
      have hq3 : (3 * (q0 * p)) / r = 3 * q1 + 1 := by
        have h3eq : 3 * (q0 * p) = (3 * s - r) + (3 * q1 + 1) * r := by
          have : 3 * (r * q1 + s) = 3 * (q0 * p) := congrArg (3 * ·) hdiv1
          have hmul : (3 * q1 + 1) * r = 3 * (r * q1) + r := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm q1 r]
          rw [Nat.mul_add] at this
          omega
        rw [h3eq, Nat.add_mul_div_right _ _ (by omega : 0 < r),
            Nat.div_eq_of_lt (by omega : 3 * s - r < r), Nat.zero_add]
      rw [hq3] at hm3_dvd
      have h3m1 : q0 ∣ 3 * (q1 + 1) := Nat.dvd_mul_left_of_dvd hq1_dvd 3
      have hsub : 3 * (q1 + 1) - (3 * q1 + 1 + 1) = 1 := by omega
      have hq01 : q0 ∣ 1 := hsub ▸ Nat.dvd_sub h3m1 hm3_dvd
      have := Nat.le_of_dvd (by omega) hq01; omega
    · omega
  let a1 := r - s
  have ha1_pos : 1 ≤ a1 := by omega
  have ha1_3 : 3 * a1 ≤ r := by omega
  rcases hq1_dvd with ⟨k, hk_eq⟩
  have hk_pos : 1 ≤ k := by
    by_cases h0 : k = 0
    · rw [h0, Nat.mul_zero] at hk_eq; exact absurd hk_eq (Nat.succ_ne_zero _)
    · omega
  have hqkr : q0 * k * r = q0 * p + a1 := by
    have h1 : (q1 + 1) * r = r * q1 + r := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    rw [hk_eq] at h1
    have h2 : s + a1 = r := by dsimp only [a1]; omega
    omega
  have hq0_dvd_a1 : q0 ∣ a1 := by
    have h1 : q0 ∣ q0 * k * r := ⟨k * r, by rw [Nat.mul_assoc]⟩
    have h2 : q0 ∣ q0 * p := Nat.dvd_mul_right q0 p
    have hsub : q0 * k * r - q0 * p = a1 := by omega
    exact hsub ▸ Nat.dvd_sub h1 h2
  -- 2-adic Shift Injection: write a1 = 2^v * t (t odd), prove 3 * q0 * p ≤ a1 + 2^v * r!
  rcases exists_pow_two_mul_odd a1 ha1_pos with ⟨v, t, ht_odd, ha1_eq⟩
  have ht_pos : 1 ≤ t := by omega
  have hcop2v_q0 : Nat.gcd (2 ^ v) q0 = 1 := by
    clear ha1_eq
    have h2q0 : Nat.gcd 2 q0 = 1 := by
      have hn : ¬ q0 ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      exact gcd_prime_eq_one_of_not_dvd hq0 hn
    induction v with
    | zero => simp
    | succ j ihj =>
      rw [Nat.pow_succ]
      exact gcd_mul_eq_one (by omega) ihj h2q0
  have hq0_dvd_t : q0 ∣ t := by
    have hqm : q0 ∣ 2 ^ v * t := ha1_eq ▸ hq0_dvd_a1
    have hcop_q0_2v : Nat.Coprime q0 (2 ^ v) := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop2v_q0
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop_q0_2v hqm
  have hq0_2v_dvd_a1 : q0 * 2 ^ v ∣ a1 := by
    rcases hq0_dvd_t with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    calc a1 = 2 ^ v * (q0 * w) := by rw [ha1_eq, hw]
      _ = q0 * w * 2 ^ v := Nat.mul_comm _ _
      _ = q0 * (w * 2 ^ v) := Nat.mul_assoc _ _ _
      _ = q0 * (2 ^ v * w) := by rw [Nat.mul_comm w (2 ^ v)]
      _ = q0 * 2 ^ v * w := (Nat.mul_assoc _ _ _).symm
  have h2adic_ge : 3 * (q0 * p) ≤ a1 + 2 ^ v * r := by
    by_cases hlt : a1 + 2 ^ v * r < 3 * (q0 * p)
    · exfalso
      let Y := (t + r) / 2
      have h2Y : 2 * Y = t + r := by omega
      have h2v1Y : 2 ^ (v + 1) * Y = a1 + 2 ^ v * r := by
        calc 2 ^ (v + 1) * Y = 2 ^ v * (2 * Y) := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ = 2 ^ v * (t + r) := by rw [h2Y]
          _ = 2 ^ v * t + 2 ^ v * r := Nat.mul_add _ _ _
          _ = a1 + 2 ^ v * r := by rw [← ha1_eq]
      have ht_le_a1 : t ≤ a1 := by
        have hpow_pos : 1 ≤ 2 ^ v := Nat.one_le_two_pow
        have : 1 * t ≤ 2 ^ v * t := Nat.mul_le_mul_right t hpow_pos
        omega
      have hY_pos : 1 ≤ Y := by omega
      have hY_lt_r : Y < r := by omega
      have hY_nq0 : ¬ q0 ∣ Y := by
        intro hqY
        have hq_2Y : q0 ∣ 2 * Y := Nat.dvd_mul_left_of_dvd hqY 2
        rw [h2Y] at hq_2Y
        have hsub : t + r - t = r := by omega
        exact hr_nq0 (hsub ▸ Nat.dvd_sub hq_2Y hq0_dvd_t)
      have hY_np : ¬ p ∣ Y := by
        intro hpY
        have hpX : p ∣ 2 ^ (v + 1) * Y := Nat.dvd_mul_left_of_dvd hpY (2 ^ (v + 1))
        rw [h2v1Y] at hpX
        have hp_sum : p ∣ (a1 + 2 ^ v * r) + q0 * p := Nat.dvd_add hpX (Nat.dvd_mul_left p q0)
        have hsum_eq : (a1 + 2 ^ v * r) + q0 * p = (q0 * k + 2 ^ v) * r := by
          rw [Nat.add_mul]; omega
        rw [hsum_eq] at hp_sum
        have hp_cop_r : Nat.gcd p r = 1 := by
          have hnr : ¬ p ∣ r := fun hpr => by
            rcases hr_prime.2 p hpr with h1 | h2
            · have := hp.1; omega
            · exact hr_ne_p h2.symm
          rw [Nat.gcd_comm]
          exact gcd_prime_eq_one_of_not_dvd hp hnr
        have hp_dvd_coeff : p ∣ q0 * k + 2 ^ v :=
          Nat.Coprime.dvd_of_dvd_mul_right hp_cop_r hp_sum
        -- Since r ≥ 4 * q0, 4 * q0 * (q0 * k + 2^v) ≤ r * (q0 * k + 2^v) < 4 * q0 * p => q0 * k + 2^v < p!
        have hcoeff_r_lt : (q0 * k + 2 ^ v) * r < 4 * q0 * p := by
          rw [← hsum_eq, Nat.mul_assoc]; omega
        have h4q_le : 4 * q0 * (q0 * k + 2 ^ v) ≤ (q0 * k + 2 ^ v) * r := by
          rw [Nat.mul_comm (q0 * k + 2 ^ v) r]
          exact Nat.mul_le_mul_right _ hr_ge
        have hcoeff_lt_p : q0 * k + 2 ^ v < p :=
          Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h4q_le hcoeff_r_lt)
        have hcoeff_pos : 0 < q0 * k + 2 ^ v := by
          have : 1 ≤ 2 ^ v := Nat.one_le_two_pow; omega
        have := Nat.le_of_dvd hcoeff_pos hp_dvd_coeff
        omega
      have hY_cop : Nat.gcd Y (q0 * p) = 1 := hcop_of_ndvd Y hY_pos hY_nq0 hY_np
      have hY_in : InCleanClosure (q0 * p) Y := hmin Y hY_pos hY_lt_r hY_cop
      have hX'_in : InCleanClosure (q0 * p) ((2 ^ (v + 1) * Y) % (q0 * p)) :=
        inCleanClosure_pow_two_mul_stab (by omega) hu_odd hstab2 (v + 1) Y hY_in hY_pos (Nat.lt_trans hY_lt_r hru) hY_cop
      rw [h2v1Y] at hX'_in
      let X := a1 + 2 ^ v * r
      let d := X / (q0 * p)
      have hd_le2 : d ≤ 2 := by
        have hlt3 : d < 3 := Nat.div_lt_of_lt_mul (by dsimp only [X]; rw [Nat.mul_comm (q0 * p) 3]; exact hlt)
        omega
      have hdivX : (q0 * p) * d + X % (q0 * p) = X := Nat.div_add_mod X (q0 * p)
      have hrdvd : r ∣ X % (q0 * p) + (d + 1) * (q0 * p) := by
        refine ⟨q0 * k + 2 ^ v, ?_⟩
        have h1 : X % (q0 * p) + (d + 1) * (q0 * p) = X + q0 * p := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (q0 * p)]; omega
        rw [h1]
        have h2 : r * (q0 * k + 2 ^ v) = q0 * k * r + 2 ^ v * r := by
          rw [Nat.mul_add, Nat.mul_comm r (q0 * k), Nat.mul_comm r (2 ^ v)]
        rw [h2]; simp only [X]; omega
      have hr_in := InCleanClosure.of_dvd (u := q0 * p) hX'_in (by omega : d + 1 ≤ 3) hrdvd (by rw [Nat.mod_eq_of_lt hru]; omega)
      rw [Nat.mod_eq_of_lt hru] at hr_in
      exact hnot_in hr_in
    · omega
  -- Deduce 3 * q0 * k - 1 ≤ 2 ^ v, k odd, and 9 * q0 * q0 * p ≤ r * r + q0 * r!
  have h3qkr : 3 * (q0 * k * r) = 3 * (q0 * p) + 3 * a1 := by
    have := congrArg (3 * ·) hqkr
    rw [Nat.mul_add] at this; exact this
  have h2v_ge : 3 * q0 * k - 1 ≤ 2 ^ v := by
    have h2 : 3 * (q0 * k * r) ≤ 4 * a1 + 2 ^ v * r := by omega
    have h3 : 3 * (3 * (q0 * k * r)) ≤ 3 * (4 * a1 + 2 ^ v * r) := Nat.mul_le_mul_left 3 h2
    have h9 : 3 * (3 * (q0 * k * r)) = (9 * q0 * k) * r := by
      rw [← Nat.mul_assoc 3 3, ← Nat.mul_assoc 9 (q0 * k) r, ← Nat.mul_assoc 9 q0 k]
    have h4 : (9 * q0 * k) * r ≤ (3 * 2 ^ v + 4) * r := by
      rw [h9, Nat.mul_add] at h3
      have hmul : (3 * 2 ^ v + 4) * r = 3 * (2 ^ v * r) + 4 * r := by
        rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have h5 : 9 * q0 * k ≤ 3 * 2 ^ v + 4 := by
      by_cases hlt : 3 * 2 ^ v + 4 < 9 * q0 * k
      · have : (3 * 2 ^ v + 4) * r < (9 * q0 * k) * r := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        omega
      · omega
    have : 9 * q0 * k = 3 * (3 * q0 * k) := by
      calc 9 * q0 * k = 3 * 3 * q0 * k := rfl
        _ = 3 * (3 * q0 * k) := by rw [Nat.mul_assoc 3 3 q0, Nat.mul_assoc 3 (3 * q0) k]
    omega
  have h2v_ge8 : 8 ≤ 2 ^ v := by
    have : 9 ≤ 3 * q0 * k := by
      calc 9 = 3 * 3 * 1 := by decide
        _ ≤ 3 * q0 * k := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hq0_ge3) hk_pos
    omega
  have hv_ge1 : 1 ≤ v := by
    by_cases h0 : v = 0
    · rw [h0] at h2v_ge8; omega
    · omega
  have h2_dvd_a1 : 2 ∣ a1 := by
    have h2v : 2 ∣ 2 ^ v := by
      have hsub : v = 1 + (v - 1) := by omega
      rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ 1) _
    rw [ha1_eq]; exact Nat.dvd_mul_right_of_dvd h2v t
  have hk_odd : k % 2 = 1 := by
    rcases h2_dvd_a1 with ⟨w, hw⟩
    by_cases hev : k % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero hev with ⟨m, hm⟩
      have h2eq : q0 * k * r = 2 * (q0 * m * r) := by
        calc q0 * k * r = q0 * (2 * m) * r := by rw [hm]
          _ = q0 * 2 * m * r := by rw [← Nat.mul_assoc q0 2 m]
          _ = 2 * q0 * m * r := by rw [Nat.mul_comm q0 2]
          _ = 2 * (q0 * m * r) := by rw [Nat.mul_assoc 2 q0 m, Nat.mul_assoc 2 (q0 * m) r]
      omega
    · omega
  have hr_sq_bound : 9 * q0 * q0 * p ≤ r * r + q0 * r := by
    have hq0_le_t : q0 ≤ t := Nat.le_of_dvd ht_pos hq0_dvd_t
    have h3q0_2v : 3 * q0 * 2 ^ v ≤ r := by
      have h1 : q0 * 2 ^ v ≤ 2 ^ v * t := by rw [Nat.mul_comm q0]; exact Nat.mul_le_mul_left _ hq0_le_t
      have h2 : 3 * (q0 * 2 ^ v) ≤ 3 * a1 := Nat.mul_le_mul_left 3 (by omega)
      rw [← Nat.mul_assoc] at h2; omega
    have h1 : (3 * q0) * (3 * (q0 * p)) ≤ (3 * q0) * (a1 + 2 ^ v * r) := Nat.mul_le_mul_left (3 * q0) h2adic_ge
    have hlhs : (3 * q0) * (3 * (q0 * p)) = 9 * q0 * q0 * p := by
      calc (3 * q0) * (3 * (q0 * p)) = (3 * q0) * 3 * (q0 * p) := by rw [← Nat.mul_assoc]
        _ = 3 * (q0 * 3) * (q0 * p) := by rw [Nat.mul_assoc 3 q0 3]
        _ = 3 * (3 * q0) * (q0 * p) := by rw [Nat.mul_comm q0 3]
        _ = 9 * q0 * (q0 * p) := by rw [← Nat.mul_assoc 3 3 q0]
        _ = 9 * q0 * q0 * p := by rw [← Nat.mul_assoc (9 * q0) q0 p]
    have hrhs1 : (3 * q0) * a1 ≤ q0 * r := by
      calc (3 * q0) * a1 = q0 * (3 * a1) := by rw [Nat.mul_comm 3 q0, Nat.mul_assoc]
        _ ≤ q0 * r := Nat.mul_le_mul_left q0 ha1_3
    have hrhs2 : (3 * q0) * (2 ^ v * r) ≤ r * r := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right r h3q0_2v
    rw [hlhs, Nat.mul_add] at h1
    omega
  exact ⟨hr_prime, hr_sq_bound, k, v, a1, hk_pos, hk_odd, h2v_ge, hq0_2v_dvd_a1, ha1_pos, ha1_3, hqkr⟩

private theorem dvd_1920_of_5_128_3 {a : Nat} (h1 : 5 * 128 ∣ a) (h2 : 3 ∣ a) : 1920 ∣ a :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h1 h2

private theorem le_28416_of_mul (p : Nat) (h : 74 * 5760 ≤ 15 * p) : 28416 ≤ p := by omega

private theorem five_mul_small_p_r_shift (p r : Nat)
    (hp : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19)
    (hr : r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19) (hne : r ≠ p) :
    Nat.gcd ((1 * (5 * p)) / r + 1) (5 * p) = 1 ∨
    Nat.gcd ((2 * (5 * p)) / r + 1) (5 * p) = 1 := by
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
  rcases hr with rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | exact Or.inl (by decide) | exact Or.inr (by decide)

private theorem five_mul_prime_least_missing_ge20 {p r : Nat}
    (hp : IsPrime p) (hp5 : IsPrime 5) (hp7 : 7 ≤ p)
    (hr1 : 1 ≤ r) (hru : r < 5 * p) (hr_cop : Nat.gcd r (5 * p) = 1)
    (hr_prime : IsPrime r) (hr_ge11 : 11 ≤ r) (hr_ne_p : r ≠ p)
    (hnot_in : ¬ InCleanClosure (5 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (5 * p) = 1 → InCleanClosure (5 * p) x) :
    20 ≤ r := by
  by_cases hlt20 : r < 20
  · exfalso
    have hm1_ne1 := inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega : 1 ≤ 1) (by omega) (by omega)
    have hm2_ne1 := inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega : 1 ≤ 2) (by omega) (by omega)
    have hr_cases : r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 := by
      by_cases h12 : r = 12; · subst h12; rcases hr_prime.2 2 (by decide) with h1 | h2 <;> omega
      · by_cases h14 : r = 14; · subst h14; rcases hr_prime.2 2 (by decide) with h1 | h2 <;> omega
        · by_cases h15 : r = 15; · subst h15; rcases hr_prime.2 3 (by decide) with h1 | h2 <;> omega
          · by_cases h16 : r = 16; · subst h16; rcases hr_prime.2 2 (by decide) with h1 | h2 <;> omega
            · by_cases h18 : r = 18; · subst h18; rcases hr_prime.2 2 (by decide) with h1 | h2 <;> omega
              · omega
    have hp_ge20 : 20 ≤ p := by
      by_cases hltp : p < 20
      · exfalso
        have hp_cases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
          by_cases h8 : p = 8; · subst h8; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
          · by_cases h9 : p = 9; · subst h9; rcases hp.2 3 (by decide) with h1 | h2 <;> omega
            · by_cases h10 : p = 10; · subst h10; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
              · by_cases h12 : p = 12; · subst h12; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
                · by_cases h14 : p = 14; · subst h14; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
                  · by_cases h15 : p = 15; · subst h15; rcases hp.2 3 (by decide) with h1 | h2 <;> omega
                    · by_cases h16 : p = 16; · subst h16; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
                      · by_cases h18 : p = 18; · subst h18; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
                        · omega
        rcases five_mul_small_p_r_shift p r hp_cases hr_cases hr_ne_p with h1 | h2
        · exact hm1_ne1 h1
        · exact hm2_ne1 h2
      · omega
    have hcop_lt_r : ∀ x, 1 ≤ x → x < r → x % 5 ≠ 0 → Nat.gcd x (5 * p) = 1 := by
      intro x hx1 hxr hx5
      have hc5 : Nat.gcd x 5 = 1 := gcd_prime_eq_one_of_not_dvd hp5 (fun h => by rcases h with ⟨w, hw⟩; omega)
      have hcp : Nat.gcd x p = 1 := gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      rw [Nat.gcd_comm]
      exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hc5) (by rw [Nat.gcd_comm]; exact hcp)
    have hkill_a : ∀ c x, 1 ≤ c → c ≤ 3 → 1 ≤ x → x < r → x % 5 ≠ 0 → r ∣ x + c * (5 * p) → False := by
      intro c x hc1 hc3 hx1 hxr hx5 hdvd
      have hx_in := hmin x hx1 hxr (hcop_lt_r x hx1 hxr hx5)
      have hr_in := InCleanClosure.of_dvd (u := 5 * p) hx_in hc3 hdvd (by rw [Nat.mod_eq_of_lt hru]; omega)
      rw [Nat.mod_eq_of_lt hru] at hr_in
      exact hnot_in hr_in
    let a1 := r - (5 * p) % r
    have ha1_pos : 1 ≤ a1 := by
      have := Nat.mod_lt (5 * p) (by omega : 0 < r); omega
    have ha1_lt : a1 < r := by
      by_cases h0 : (5 * p) % r = 0
      · have hrd : r ∣ 5 * p := Nat.dvd_of_mod_eq_zero h0
        have hg : r ∣ Nat.gcd r (5 * p) := Nat.dvd_gcd (Nat.dvd_refl r) hrd
        rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
      · omega
    have hd1 : r ∣ a1 + 1 * (5 * p) := by
      have := Nat.div_add_mod (5 * p) r
      refine ⟨(5 * p) / r + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]; dsimp only [a1]; omega
    by_cases ha1_n5 : a1 % 5 ≠ 0
    · exact hkill_a 1 a1 (by omega) (by omega) ha1_pos ha1_lt ha1_n5 hd1
    · have ha1_5 : a1 % 5 = 0 := by omega
      rcases hr_cases with hrv | hrv | hrv | hrv
      · subst hrv
        by_cases h5 : a1 = 5
        · exact hkill_a 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases hd1 with ⟨w, hw⟩; exact ⟨3 * w - 1, by omega⟩)
        · have h10 : a1 = 10 := by omega
          exact hkill_a 2 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases hd1 with ⟨w, hw⟩; exact ⟨2 * w - 1, by omega⟩)
      · subst hrv
        by_cases h5 : a1 = 5
        · exact hkill_a 3 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases hd1 with ⟨w, hw⟩; exact ⟨3 * w - 1, by omega⟩)
        · have h10 : a1 = 10 := by omega
          exact hkill_a 2 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases hd1 with ⟨w, hw⟩; exact ⟨2 * w - 1, by omega⟩)
      · subst hrv
        by_cases h5 : a1 = 5
        · have h2_in := hmin 2 (by omega) (by omega) (hcop_lt_r 2 (by omega) (by omega) (by omega))
          have h11_in := hmin 11 (by omega) (by omega) (hcop_lt_r 11 (by omega) (by omega) (by omega))
          have hmod22 : (2 * 11) % (5 * p) = 22 := Nat.mod_eq_of_lt (by omega)
          have h22_in := InCleanClosure.of_mul (u := 5 * p) h2_in h11_in (by omega) (by rw [hmod22]; omega)
          rw [hmod22] at h22_in
          have hd22 : 17 ∣ 22 + 1 * (5 * p) := by rcases hd1 with ⟨w, hw⟩; exact ⟨w + 1, by omega⟩
          have hr_in := InCleanClosure.of_dvd (u := 5 * p) h22_in (by omega : 1 ≤ 3) hd22 (by rw [Nat.mod_eq_of_lt hru]; omega)
          rw [Nat.mod_eq_of_lt hru] at hr_in; exact hnot_in hr_in
        · by_cases h10 : a1 = 10
          · exact hkill_a 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases hd1 with ⟨w, hw⟩; exact ⟨2 * w - 1, by omega⟩)
          · have h15 : a1 = 15 := by omega
            exact hkill_a 2 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases hd1 with ⟨w, hw⟩; exact ⟨2 * w - 1, by omega⟩)
      · subst hrv
        by_cases h5 : a1 = 5
        · have h3_in := hmin 3 (by omega) (by omega) (hcop_lt_r 3 (by omega) (by omega) (by omega))
          have h8_in := hmin 8 (by omega) (by omega) (hcop_lt_r 8 (by omega) (by omega) (by omega))
          have hmod24 : (3 * 8) % (5 * p) = 24 := Nat.mod_eq_of_lt (by omega)
          have h24_in := InCleanClosure.of_mul (u := 5 * p) h3_in h8_in (by omega) (by rw [hmod24]; omega)
          rw [hmod24] at h24_in
          have hd24 : 19 ∣ 24 + 1 * (5 * p) := by rcases hd1 with ⟨w, hw⟩; exact ⟨w + 1, by omega⟩
          have hr_in := InCleanClosure.of_dvd (u := 5 * p) h24_in (by omega : 1 ≤ 3) hd24 (by rw [Nat.mod_eq_of_lt hru]; omega)
          rw [Nat.mod_eq_of_lt hru] at hr_in; exact hnot_in hr_in
        · by_cases h10 : a1 = 10
          · exact hkill_a 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases hd1 with ⟨w, hw⟩; exact ⟨2 * w - 1, by omega⟩)
          · have h15 : a1 = 15 := by omega
            exact hkill_a 2 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases hd1 with ⟨w, hw⟩; exact ⟨2 * w - 1, by omega⟩)
  · omega

/-- **Theorem 72 (Full Clean-Closure Resolution for Semiprimes `u = 5 * p`, `7 ≤ p < 28416`)**:
Instantiating the general odd semiprime framework (Theorems 70–71) to `q₀ = 5`, together with
the stabilizer-`3` shift sieve (`3 ∣ a1`) and `k ∈ {1, 3}` elimination (`M ∈ {6, 16}`), proves
`InCleanClosure (5 * p) = (ℤ/5pℤ)ˣ` for ALL primes `7 ≤ p < 28416` (over 3,000 squarefree
composite moduli) purely algebraically with zero brute-force computation! -/
theorem inCleanClosure_full_of_five_mul_prime_lt {p : Nat} (hp : IsPrime p) (hp7 : 7 ≤ p)
    (hp_lt : p < 28416) :
    ∀ a, 1 ≤ a → a < 5 * p → Nat.gcd a (5 * p) = 1 → InCleanClosure (5 * p) a := by
  have hp5 : IsPrime 5 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2; · subst h2; rcases hd with ⟨w, hw⟩; omega
    · by_cases h3 : d = 3; · subst h3; rcases hd with ⟨w, hw⟩; omega
      · by_cases h4 : d = 4; · subst h4; rcases hd with ⟨w, hw⟩; omega
        · omega⟩
  have hprime3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2; · subst h2; rcases hd with ⟨w, hw⟩; omega
    · omega⟩
  have hp_odd : p % 2 = 1 := by
    by_cases h0 : p % 2 = 0
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    · omega
  have hu_odd : (5 * p) % 2 = 1 := by omega
  intro a
  induction a using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hru hr_cop
    apply Classical.byContradiction
    intro hnot_in
    have hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (5 * p) = 1 → InCleanClosure (5 * p) x :=
      fun x hx1 hxr hxcop => ih x hxr hx1 (Nat.lt_trans hxr hru) hxcop
    have hr_prime : IsPrime r :=
      inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hnot_in hmin
    have hr_gt8 : 8 < r := by
      by_cases hle8 : r ≤ 8
      · exact absurd (inCleanClosure_of_le_eight_odd (by omega) hu_odd hr1 hle8 hr_cop) hnot_in
      · omega
    have hr_ge11 : 11 ≤ r := by
      by_cases h9 : r = 9
      · subst h9; rcases hr_prime.2 3 (by decide) with h1 | h2 <;> omega
      · by_cases h10 : r = 10
        · subst h10; rcases hr_prime.2 2 (by decide) with h1 | h2 <;> omega
        · omega
    have hr_ne_p : r ≠ p := by
      intro hpeq; rw [hpeq] at hr_cop
      have hpd : p ∣ Nat.gcd p (5 * p) := Nat.dvd_gcd (Nat.dvd_refl p) (Nat.dvd_mul_left p 5)
      rw [hr_cop] at hpd; have := Nat.le_of_dvd (by omega) hpd; omega
    -- First rule out r < 20 (i.e. r ∈ {11, 13, 17, 19})!
    have hr_ge20 : 20 ≤ r :=
      five_mul_prime_least_missing_ge20 hp hp5 hp7 hr1 hru hr_cop hr_prime hr_ge11 hr_ne_p hnot_in hmin
    -- Now r ≥ 20 = 4 * 5, so apply Theorem 71 (General Odd Semiprime 2-Adic Obstruction)!
    rcases inCleanClosure_semiprime_two_adic_obstruction hp5 (by decide) hp (by omega) hr1 hru hr_cop hr_ge20 hnot_in hmin with
      ⟨_, _, k, v, a1, hk_pos, hk_odd, h2v_ge, h5_2v_dvd, ha1_pos, ha1_3, h5kr⟩
    have h2v_ge14 : 14 ≤ 2 ^ v := by omega
    have hv_ge4 : 4 ≤ v := by
      by_cases h0 : v = 0; · rw [h0] at h2v_ge14; omega
      · by_cases h1 : v = 1; · rw [h1] at h2v_ge14; omega
        · by_cases h2 : v = 2; · rw [h2] at h2v_ge14; omega
          · by_cases h3 : v = 3; · rw [h3] at h2v_ge14; omega
            · omega
    have h2v_ge16 : 16 ≤ 2 ^ v := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv_ge4
    have h80_dvd : 80 ∣ a1 := by
      have h16 : 16 ∣ 2 ^ v := by
        have hsub : v = 4 + (v - 4) := (Nat.add_sub_of_le hv_ge4).symm
        rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ 4) _
      exact Nat.dvd_trans (Nat.mul_dvd_mul_left 5 h16) h5_2v_dvd
    have ha1_ge80 : 80 ≤ a1 := Nat.le_of_dvd ha1_pos h80_dvd
    have hr_ge240 : 240 ≤ r := by omega
    have h15p_ge : (15 * k - 1) * r ≤ 15 * p := by
      have h1 : 15 * k * r = 15 * p + 3 * a1 := by
        have := congrArg (3 * ·) h5kr
        rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at this; exact this
      have h2 : (15 * k - 1) * r + r = 15 * k * r := by
        have : 15 * k - 1 + 1 = 15 * k := by omega
        calc (15 * k - 1) * r + r = (15 * k - 1) * r + 1 * r := by rw [Nat.one_mul]
          _ = (15 * k - 1 + 1) * r := by rw [Nat.add_mul]
          _ = 15 * k * r := by rw [this]
      omega
    have hp_ge224 : 224 ≤ p := by
      have : 14 * 240 ≤ (15 * k - 1) * r := Nat.mul_le_mul (by omega) hr_ge240
      omega
    -- Build stabilizers 2, 3, 4, 6, 16 (since p ≥ 224, gcd(3, 5*p) = 1!)
    have hcop_5p : ∀ x, 1 ≤ x → ¬ 5 ∣ x → ¬ p ∣ x → Nat.gcd x (5 * p) = 1 := by
      intro x hx1 hn5 hnp
      have hc5 := gcd_prime_eq_one_of_not_dvd hp5 hn5
      have hcp := gcd_prime_eq_one_of_not_dvd hp hnp
      rw [Nat.gcd_comm]
      exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hc5) (by rw [Nat.gcd_comm]; exact hcp)
    have h2_cop : Nat.gcd 2 (5 * p) = 1 := hcop_5p 2 (by omega) (by decide) (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    have h3_cop : Nat.gcd 3 (5 * p) = 1 := hcop_5p 3 (by omega) (by decide) (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    have h4_cop : Nat.gcd 4 (5 * p) = 1 := hcop_5p 4 (by omega) (by decide) (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    have hstab2 : IsStabilizer (5 * p) 2 :=
      isStabilizer_of_le_eight (by omega) hu_odd (inCleanClosure_of_le_eight_odd (by omega) hu_odd (by omega) (by omega) h2_cop) (by omega) (by omega) (by omega) h2_cop
    have hstab3 : IsStabilizer (5 * p) 3 :=
      isStabilizer_of_le_eight (by omega) hu_odd (inCleanClosure_of_le_eight_odd (by omega) hu_odd (by omega) (by omega) h3_cop) (by omega) (by omega) (by omega) h3_cop
    have hstab4 : IsStabilizer (5 * p) 4 :=
      isStabilizer_of_le_eight (by omega) hu_odd (inCleanClosure_of_le_eight_odd (by omega) hu_odd (by omega) (by omega) h4_cop) (by omega) (by omega) (by omega) h4_cop
    have hstab6 : IsStabilizer (5 * p) 6 := by
      have h := isStabilizer_mul (by omega : 2 ≤ 5 * p) hstab2 hstab3
      rw [Nat.mod_eq_of_lt (by omega : 2 * 3 < 5 * p)] at h; exact h
    have hstab16 : IsStabilizer (5 * p) 16 := by
      have h := isStabilizer_mul (by omega : 2 ≤ 5 * p) hstab4 hstab4
      rw [Nat.mod_eq_of_lt (by omega : 4 * 4 < 5 * p)] at h; exact h
    -- Stabilizer-3 shift sieve: prove 3 ∣ a1!
    have h3_dvd_a1 : 3 ∣ a1 := by
      by_cases h0 : a1 % 3 = 0
      · exact Nat.dvd_of_mod_eq_zero h0
      · exfalso
        have hr3 : r % 3 ≠ 0 := by
          intro h; rcases hr_prime.2 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
        have hj_ex : ∃ j, (j = 1 ∨ j = 2) ∧ 3 ∣ a1 + j * r := by
          by_cases h1 : (a1 + 1 * r) % 3 = 0
          · exact ⟨1, Or.inl rfl, Nat.dvd_of_mod_eq_zero h1⟩
          · have h2 : (a1 + 2 * r) % 3 = 0 := by
              have ha3 : a1 % 3 = 1 ∨ a1 % 3 = 2 := by omega
              have hr3' : r % 3 = 1 ∨ r % 3 = 2 := by omega
              rcases ha3 with h | h <;> rcases hr3' with m | m <;> omega
            exact ⟨2, Or.inr rfl, Nat.dvd_of_mod_eq_zero h2⟩
        rcases hj_ex with ⟨j, hj12, h3dvd⟩
        let X := a1 + j * r
        let Y := X / 3
        have h3Y : 3 * Y = X := Nat.mul_div_cancel' h3dvd
        have hX_pos : 1 ≤ X := by dsimp only [X]; omega
        have hY_pos : 1 ≤ Y := by
          by_cases hy0 : Y = 0
          · rw [hy0, Nat.mul_zero] at h3Y; exact absurd h3Y.symm (by omega)
          · exact Nat.pos_of_ne_zero hy0
        have hY_lt_r : Y < r := by
          have hX_lt : X < 3 * r := by dsimp only [X]; rcases hj12 with rfl | rfl <;> omega
          omega
        have h5_dvd_a1 : 5 ∣ a1 := Nat.dvd_trans (by decide : 5 ∣ 80) h80_dvd
        have hY_n5 : ¬ 5 ∣ Y := by
          intro h5Y
          have h5X : 5 ∣ X := h3Y ▸ Nat.dvd_mul_left_of_dvd h5Y 3
          have hsub : X - a1 = j * r := by dsimp only [X]; omega
          have h5jr : 5 ∣ j * r := hsub ▸ Nat.dvd_sub h5X h5_dvd_a1
          have hc5j : Nat.Coprime 5 j := by rcases hj12 with rfl | rfl <;> decide
          have h5r : 5 ∣ r := Nat.Coprime.dvd_of_dvd_mul_left hc5j h5jr
          have hg : 5 ∣ Nat.gcd r (5 * p) := Nat.dvd_gcd h5r (Nat.dvd_mul_right 5 p)
          rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
        have hY_np : ¬ p ∣ Y := by
          intro hpY
          have hpX : p ∣ X := h3Y ▸ Nat.dvd_mul_left_of_dvd hpY 3
          have hp_sum : p ∣ X + 5 * p := Nat.dvd_add hpX (Nat.dvd_mul_left p 5)
          have hsum_eq : X + 5 * p = (5 * k + j) * r := by
            rw [Nat.add_mul]; dsimp only [X]; omega
          rw [hsum_eq] at hp_sum
          have hp_cop_r : Nat.gcd p r = 1 := by
            have hnr : ¬ p ∣ r := fun hpr => by
              rcases hr_prime.2 p hpr with h1 | h2
              · have := hp.1; omega
              · exact hr_ne_p h2.symm
            rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp hnr
          have hp_c : p ∣ 5 * k + j := Nat.Coprime.dvd_of_dvd_mul_right hp_cop_r hp_sum
          have hlt_p : 5 * k + j < p := by
            have h240 : 240 * (15 * k - 1) ≤ 15 * p := by
              calc 240 * (15 * k - 1) = (15 * k - 1) * 240 := Nat.mul_comm _ _
                _ ≤ (15 * k - 1) * r := Nat.mul_le_mul_left _ hr_ge240
                _ ≤ 15 * p := h15p_ge
            rcases hj12 with rfl | rfl <;> omega
          have := Nat.le_of_dvd (by omega) hp_c; omega
        have hY_cop : Nat.gcd Y (5 * p) = 1 := hcop_5p Y hY_pos hY_n5 hY_np
        have hY_in := hmin Y hY_pos hY_lt_r hY_cop
        have hX_lt_u : X < 5 * p := by
          have : 14 * r ≤ 15 * p := Nat.le_trans (Nat.mul_le_mul_right r (by omega)) h15p_ge
          dsimp only [X]; rcases hj12 with rfl | rfl <;> omega
        have hX_mod : (3 * Y) % (5 * p) = X := by rw [h3Y, Nat.mod_eq_of_lt hX_lt_u]
        have hX_in := hstab3.2.2.2 Y hY_in hY_pos (Nat.lt_trans hY_lt_r hru) (by rw [hX_mod]; omega)
        rw [hX_mod] at hX_in
        have hrdvd : r ∣ X + 1 * (5 * p) := by
          refine ⟨5 * k + j, ?_⟩
          rw [Nat.one_mul, Nat.mul_add, Nat.mul_comm r (5 * k), Nat.mul_comm r j]; dsimp only [X]; omega
        have hr_in := InCleanClosure.of_dvd (u := 5 * p) hX_in (by omega : 1 ≤ 3) hrdvd (by rw [Nat.mod_eq_of_lt hru]; omega)
        rw [Nat.mod_eq_of_lt hru] at hr_in; exact hnot_in hr_in
    -- Helper: kill k via stabilizer M = 5 * k + 1 with M ∣ a1
    have kill_k1 : ∀ M, M = 5 * k + 1 → M ∣ a1 → IsStabilizer (5 * p) M → False := by
      intro M hMeq hMdvd hMstab
      rcases hMdvd with ⟨qM, hqM⟩
      let Z := r - qM
      have hqM_pos : 1 ≤ qM := by
        by_cases h0 : qM = 0
        · rw [h0, Nat.mul_zero] at hqM; omega
        · omega
      have hqM_lt_r : qM < r := by
        have hM_ge6 : 6 ≤ M := by omega
        have : 6 * qM ≤ M * qM := Nat.mul_le_mul_right qM hM_ge6
        omega
      have hZ_pos : 1 ≤ Z := by omega
      have hZ_lt_r : Z < r := by omega
      have hMZ_eq : M * Z = r + 5 * p := by
        have h1 : M * Z + M * qM = M * r := by rw [← Nat.mul_add]; congr 1; dsimp only [Z]; omega
        have h2 : M * r = 5 * k * r + r := by rw [hMeq, Nat.add_mul, Nat.one_mul]
        omega
      have hZ_cop : Nat.gcd Z (5 * p) = 1 := by
        have hg1 : Nat.gcd (M * Z) (5 * p) = 1 := by
          rw [hMZ_eq, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact hr_cop
        have hdvd : Nat.gcd Z (5 * p) ∣ Nat.gcd (M * Z) (5 * p) :=
          Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left Z (5 * p)) M) (Nat.gcd_dvd_right Z (5 * p))
        rw [hg1] at hdvd
        have hpos : 0 < Nat.gcd Z (5 * p) := Nat.gcd_pos_of_pos_left (5 * p) (by omega)
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hZ_in := hmin Z hZ_pos hZ_lt_r hZ_cop
      have hMZ_mod : (M * Z) % (5 * p) = r := by
        rw [hMZ_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hru]
      have hr_in := hMstab.2.2.2 Z hZ_in hZ_pos (Nat.lt_trans hZ_lt_r hru) (by rw [hMZ_mod]; omega)
      rw [hMZ_mod] at hr_in; exact hnot_in hr_in
    -- Kill k = 1 (M = 6) and k = 3 (M = 16)!
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      have h6d : 6 ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (Nat.dvd_trans (by decide : 2 ∣ 80) h80_dvd) h3_dvd_a1
      exact kill_k1 6 (by rw [hk1]) h6d hstab6
    have hk_ne3 : k ≠ 3 := by
      intro hk3
      exact kill_k1 16 (by rw [hk3]) (Nat.dvd_trans (by decide : 16 ∣ 80) h80_dvd) hstab16
    -- Therefore k ≥ 5 (odd), 2^v ≥ 74 => 2^v ≥ 128, 1920 ∣ a1, r ≥ 5760, p ≥ 28416!
    have hk_ge5 : 5 ≤ k := by omega
    have h74_le : 74 ≤ 15 * k - 1 := Nat.sub_le_sub_right (Nat.mul_le_mul_left 15 hk_ge5) 1
    have h2v_ge74 : 74 ≤ 2 ^ v := Nat.le_trans h74_le h2v_ge
    have hv_ge7 : 7 ≤ v := by
      by_cases h4 : v = 4; · rw [h4] at h2v_ge74; exact absurd h2v_ge74 (by decide)
      · by_cases h5 : v = 5; · rw [h5] at h2v_ge74; exact absurd h2v_ge74 (by decide)
        · by_cases h6 : v = 6; · rw [h6] at h2v_ge74; exact absurd h2v_ge74 (by decide)
          · have hge5 : 5 ≤ v := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hv_ge4 (Ne.symm h4))
            have hge6 : 6 ≤ v := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge5 (Ne.symm h5))
            exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge6 (Ne.symm h6))
    have h5_128_dvd : 5 * 128 ∣ a1 := by
      have h1 : 128 ∣ 2 ^ v := by
        have hsub : v = 7 + (v - 7) := (Nat.add_sub_of_le hv_ge7).symm
        rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ 7) _
      exact Nat.dvd_trans (Nat.mul_dvd_mul_left 5 h1) h5_2v_dvd
    have h1920_dvd : 1920 ∣ a1 := dvd_1920_of_5_128_3 h5_128_dvd h3_dvd_a1
    have ha1_ge1920 : 1920 ≤ a1 := Nat.le_of_dvd ha1_pos h1920_dvd
    have hr_ge5760 : 5760 ≤ r := Nat.le_trans (Nat.mul_le_mul_left 3 ha1_ge1920) ha1_3
    have hp_ge28416 : 28416 ≤ p :=
      le_28416_of_mul p (Nat.le_trans (Nat.mul_le_mul h74_le hr_ge5760) h15p_ge)
    omega

end OeisA380328
