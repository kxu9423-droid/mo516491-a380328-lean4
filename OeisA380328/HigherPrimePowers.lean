import OeisA380328.LinearLiftCascade

namespace OeisA380328

/-!
### Section 25: Universal Prime-Power Engine & Unconditional Resolution of All `u = p ^ 4` and `u = p ^ 5` (Theorems 85–88)

Combining 2-adic Shift Injection with Theorem 78's `r`-smooth non-smoothness obstruction
on arbitrary odd prime powers `u = p ^ m` (`p ≥ 3` odd prime, `m ≥ 2`):
1. Every least missing prime `r` of `InCleanClosure (p ^ m)` satisfies `p * k * r = p ^ m + a1`,
   `p ∣ a1`, `3 * a1 ≤ r`, and `2 ^ v ∣ a1` with `3 * p * k - 1 ≤ 2 ^ v`.
2. **Prime-Power Small-Prime Absorption**: Because every prime `q < p` is coprime to `p ^ m`
   (NO `3 ∣ x` trap!), strong induction immediately forces `q ^ e ∣ a1` for EVERY prime power
   `q ^ e ≤ 3 * p * k - 2` with `q < p`!
3. Multiplying the maximal coprime powers `p * 2^v * 3^e * 5^e5 ∣ a1` yields:
   - **Theorem 85 (`inCleanClosure_full_of_prime_pow_four`)**: Unconditional full resolution
     `InCleanClosure (p ^ 4) = (ℤ/p⁴ℤ)ˣ` for ALL odd primes `p ≥ 3`! (Third infinite composite family!)
   - **Theorem 86 (`divisibility_of_prime_pow_four_half_period`)**: End-to-end divisibility for `q / 2 = p ^ 4`.
   - **Theorem 87 (`inCleanClosure_full_of_prime_pow_five`)**: Unconditional full resolution
     `InCleanClosure (p ^ 5) = (ℤ/p⁵ℤ)ˣ` for ALL odd primes `p ≥ 3`! (Fourth infinite composite family!)
   - **Theorem 88 (`divisibility_of_prime_pow_five_half_period`)**: End-to-end divisibility for `q / 2 = p ^ 5`.
-/

/-- Helper: `q ≥ 2`, `1 ≤ B` implies there exists `e` with `q ^ e ≤ B < q ^ (e + 1)`. -/
private theorem exists_max_pow_le {q B : Nat} (hq : 2 ≤ q) (hB : 1 ≤ B) :
    ∃ e, q ^ e ≤ B ∧ B < q ^ (e + 1) := by
  -- Induction on B using strongRecOn
  induction B using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < q
    · exact ⟨0, by simp [hB], by simpa using hlt⟩
    · have hdiv_pos : 1 ≤ n / q := Nat.div_pos (by omega) (by omega)
      have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) (by omega)
      rcases ih (n / q) hdiv_lt hdiv_pos with ⟨e, hle, hgt⟩
      refine ⟨e + 1, ?_, ?_⟩
      · calc q ^ (e + 1) = q ^ e * q := Nat.pow_succ q e
          _ ≤ (n / q) * q := Nat.mul_le_mul_right q hle
          _ ≤ n := by rw [Nat.mul_comm]; exact Nat.mul_div_le n q
      · have hmul : n < (n / q + 1) * q := by
          have := Nat.div_add_mod n q
          have := Nat.mod_lt n (by omega : 0 < q)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / q) q]; omega
        calc n < (n / q + 1) * q := hmul
          _ ≤ q ^ (e + 1) * q := Nat.mul_le_mul_right q hgt
          _ = q ^ (e + 2) := (Nat.pow_succ q (e + 1)).symm

/-- Helper: `Nat.gcd x (p ^ m) = 1` iff `¬ p ∣ x` (for `p` prime, `1 ≤ x`, `1 ≤ m`). -/
private theorem gcd_prime_pow_eq_one_of_not_dvd {p m x : Nat} (hp : IsPrime p) (hx : 1 ≤ x)
    (hnp : ¬ p ∣ x) : Nat.gcd x (p ^ m) = 1 := by
  have h1 : Nat.gcd x p = 1 := gcd_prime_eq_one_of_not_dvd hp hnp
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ, Nat.gcd_comm]
    exact gcd_mul_eq_one hx (by rw [Nat.gcd_comm]; exact ih) (by rw [Nat.gcd_comm]; exact h1)

/-- Helper: `Nat.gcd x (p ^ m) ≠ 1 → p ∣ x` (for `p` prime). -/
private theorem prime_dvd_of_gcd_prime_pow_ne_one {p m x : Nat} (hp : IsPrime p)
    (hne : Nat.gcd x (p ^ m) ≠ 1) : p ∣ x := by
  by_cases hx0 : x = 0
  · exact hx0 ▸ Nat.dvd_zero p
  · by_cases hpx : p ∣ x
    · exact hpx
    · exact absurd (gcd_prime_pow_eq_one_of_not_dvd hp (by omega) hpx) hne

/-- Helper: `1 ≤ m → p ∣ p ^ m`. -/
private theorem dvd_prime_pow_self {p m : Nat} (hm : 1 ≤ m) : p ∣ p ^ m := by
  have hsub : m = 1 + (m - 1) := by omega
  rw [hsub, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right p _

/-- Helper: `p` odd → `(p ^ m) % 2 = 1`. -/
private theorem odd_pow {p m : Nat} (hodd : p % 2 = 1) : (p ^ m) % 2 = 1 := by
  induction m with
  | zero => simp
  | succ j ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hodd]

/-- Helper: local `dvd_of_pp_dvd` for prime powers. -/
private theorem pp_dvd_of_all_pp {m A : Nat} (hm : 1 ≤ m)
    (h : ∀ q e, IsPrime q → 1 ≤ e → q ^ e ∣ m → q ^ e ∣ A) : m ∣ A := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact Nat.one_dvd A
    · have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd hn2 with ⟨q, hq, hqdvd⟩
      have hstep : ∀ x, 1 ≤ x → ∃ e y, x = q ^ e * y ∧ ¬ q ∣ y := by
        intro x; induction x using Nat.strongRecOn with
        | ind y ihy =>
          intro hy1
          by_cases hqy : q ∣ y
          · rcases hqy with ⟨z, hz⟩
            have hz1 : 1 ≤ z := by
              by_cases hz0 : z = 0; · rw [hz0, Nat.mul_zero] at hz; omega
              · omega
            have hzlt : z < y := by have : 2 * z ≤ q * z := Nat.mul_le_mul_right z hq.1; omega
            rcases ihy z hzlt hz1 with ⟨e', w, hw, hnqw⟩
            exact ⟨e' + 1, w, by rw [hz, hw, Nat.pow_succ, Nat.mul_comm (q ^ e') q, Nat.mul_assoc], hnqw⟩
          · exact ⟨0, y, by simp, hqy⟩
      rcases hstep n (by omega) with ⟨e, m', hn_eq, hnqm'⟩
      have he1 : 1 ≤ e := by
        by_cases he0 : e = 0
        · rw [he0, Nat.pow_zero, Nat.one_mul] at hn_eq; exact absurd (hn_eq ▸ hqdvd) hnqm'
        · omega
      have hqe_A : q ^ e ∣ A := h q e hq he1 ⟨m', hn_eq⟩
      have hm'1 : 1 ≤ m' := by
        by_cases h0 : m' = 0; · rw [h0, Nat.mul_zero] at hn_eq; omega
        · omega
      have hm'lt : m' < n := by
        have hqe2 : 2 ≤ q ^ e := by
          calc 2 ≤ q := hq.1
            _ = q ^ 1 := (Nat.pow_one q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right (by have := hq.1; omega) he1
        have : 2 * m' ≤ q ^ e * m' := Nat.mul_le_mul_right m' hqe2; omega
      have hm'_A : m' ∣ A := ih m' hm'lt hm'1 (fun q' e' hq' he' hd' =>
        h q' e' hq' he' (Nat.dvd_trans hd' ⟨q ^ e, by rw [Nat.mul_comm]; exact hn_eq⟩))
      have hcop : Nat.Coprime (q ^ e) m' := by
        have hqm' : Nat.gcd q m' = 1 := by rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hq hnqm'
        have hp : ∀ t, Nat.gcd (q ^ t) m' = 1 := by
          intro t; induction t with
          | zero => simp
          | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj hqm'
        exact hp e
      rw [hn_eq]; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hqe_A hm'_A

/-- Helper: given `q` prime and `q ∤ b`, `q ∤ r`, find `x ∈ [1, q-1]` with `q ∣ b + x * r`. -/
private theorem exists_shift_mod_prime {q b r : Nat} (hq : IsPrime q) (hnb : ¬ q ∣ b) (hnr : ¬ q ∣ r) :
    ∃ x, 1 ≤ x ∧ x < q ∧ q ∣ b + x * r := by
  have hq2 : 2 ≤ q := hq.1
  have hr_cop : Nat.gcd r q = 1 := gcd_prime_eq_one_of_not_dvd hq hnr
  let f : Nat → Nat := fun i => (r ^ i) % q
  rcases exists_eq_of_lt_bound q f (fun i _ => Nat.mod_lt _ (by omega)) with ⟨i, j, hij, _, hfeq⟩
  have hpow_cop : ∀ t, Nat.gcd (r ^ t) q = 1 := by
    intro t; induction t with
    | zero => simp
    | succ k ihk => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihk hr_cop
  have hr1 : 1 ≤ r := by
    by_cases hr0 : r = 0; · exact absurd (hr0 ▸ Nat.dvd_zero q) hnr
    · omega
  have hpow_ge1 : ∀ t, 1 ≤ r ^ t := fun t => Nat.one_le_pow t r hr1
  have hpow_sub : r ^ j = r ^ i * r ^ (j - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hq_dvd_diff : q ∣ r ^ i * (r ^ (j - i) - 1) := by
    have hle : r ^ i ≤ r ^ j := by rw [hpow_sub]; exact Nat.le_mul_of_pos_right _ (hpow_ge1 (j - i))
    have hdiff_eq : r ^ j - r ^ i = r ^ i * (r ^ (j - i) - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow_sub]
    have hd1 : (r ^ j - r ^ i) % q = 0 := by
      have h1 := Nat.div_add_mod (r ^ i) q; have h2 := Nat.div_add_mod (r ^ j) q
      have hdiv : r ^ i / q ≤ r ^ j / q := Nat.div_le_div_right hle
      have hmod_eq : r ^ i % q = r ^ j % q := hfeq
      have h3 : r ^ j - r ^ i = q * (r ^ j / q - r ^ i / q) := by rw [Nat.mul_sub_left_distrib]; omega
      rw [h3, Nat.mul_mod_right]
    rw [← hdiff_eq]; exact Nat.dvd_of_mod_eq_zero hd1
  have hq_dvd_sub : q ∣ r ^ (j - i) - 1 :=
    Nat.Coprime.dvd_of_dvd_mul_left (by rw [Nat.Coprime, Nat.gcd_comm]; exact hpow_cop i) hq_dvd_diff
  let inv_r := (r ^ (j - i - 1)) % q
  have hinv_r : (inv_r * r) % q = 1 := by
    have hd_add : j - i - 1 + 1 = j - i := by omega
    have h1 : (inv_r * r) % q = (r ^ (j - i)) % q := by
      dsimp only [inv_r]
      calc (r ^ (j - i - 1) % q * r) % q
          = ((r ^ (j - i - 1) % q) % q * (r % q)) % q := Nat.mul_mod _ _ _
        _ = (r ^ (j - i - 1) % q * (r % q)) % q := by rw [Nat.mod_mod]
        _ = (r ^ (j - i - 1) * r) % q := (Nat.mul_mod _ _ _).symm
        _ = (r ^ (j - i - 1 + 1)) % q := by rw [← Nat.pow_succ]
        _ = (r ^ (j - i)) % q := by rw [hd_add]
    rw [h1]; rcases hq_dvd_sub with ⟨w, hw⟩
    have hpow_eq : r ^ (j - i) = 1 + q * w := by have := hpow_ge1 (j - i); omega
    rw [hpow_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < q)]
  let x := ((q - b % q) * inv_r) % q
  have hx_lt : x < q := Nat.mod_lt _ (by omega)
  have hb_mod_pos : 1 ≤ b % q := by
    by_cases h0 : b % q = 0; · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnb
    · omega
  have hb_mod_lt : b % q < q := Nat.mod_lt b (by omega)
  have hx_pos : 1 ≤ x := by
    by_cases hx0 : x = 0
    · have hd : q ∣ (q - b % q) * inv_r := Nat.dvd_of_mod_eq_zero hx0
      rcases prime_dvd_mul hq hd with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1; omega
      · have hinv0 : inv_r % q = 0 := Nat.mod_eq_zero_of_dvd h2
        have : (inv_r * r) % q = 0 := by rw [Nat.mul_mod, hinv0, Nat.zero_mul, Nat.zero_mod]
        omega
    · omega
  have hq_dvd : q ∣ b + x * r := by
    have hxr : (x * r) % q = (q - b % q) % q := by
      calc (x * r) % q = (((q - b % q) * inv_r) % q * r) % q := rfl
        _ = ((q - b % q) * inv_r * r) % q := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((q - b % q) * (inv_r * r)) % q := by rw [Nat.mul_assoc]
        _ = ((q - b % q) % q * ((inv_r * r) % q)) % q := Nat.mul_mod _ _ _
        _ = ((q - b % q) % q * 1) % q := by rw [hinv_r]
        _ = (q - b % q) % q := by rw [Nat.mul_one, Nat.mod_mod]
    have hsum : (b + x * r) % q = 0 := by
      calc (b + x * r) % q = (b % q + (x * r) % q) % q := Nat.add_mod _ _ _
        _ = (b % q + (q - b % q) % q) % q := by rw [hxr]
        _ = (b % q + (q - b % q)) % q := by rw [Nat.mod_eq_of_lt (by omega : q - b % q < q)]
        _ = q % q := by congr 1; omega
        _ = 0 := Nat.mod_self q
    exact Nat.dvd_of_mod_eq_zero hsum
  exact ⟨x, hx_pos, hx_lt, hq_dvd⟩

/-- Universal Prime-Power Obstruction + Small-Prime-Power Absorption (`u = p ^ m`, `m ≥ 2`):
If `r` is the least missing element of `InCleanClosure (p ^ m)`, then there exist `k ≥ 1`, `v`, `a1 ≥ 1`
with `p * k * r = p ^ m + a1`, `3 * a1 ≤ r`, `p ∣ a1`, `3 * p * k - 1 ≤ 2 ^ v`, `2 ^ v ∣ a1`,
AND EVERY prime power `q ^ e ≤ 3 * p * k - 2` with `q < p` divides `a1`! -/
theorem inCleanClosure_prime_pow_obstruction {p m r : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hm2 : 2 ≤ m)
    (hr1 : 1 ≤ r) (hru : r < p ^ m) (hr_cop : Nat.gcd r (p ^ m) = 1)
    (hnot_in : ¬ InCleanClosure (p ^ m) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (p ^ m) = 1 → InCleanClosure (p ^ m) x) :
    ∃ k v a1, 1 ≤ k ∧ 1 ≤ a1 ∧ 3 * a1 ≤ r ∧ p * k * r = p ^ m + a1 ∧
      p ∣ a1 ∧ 3 * p * k - 1 ≤ 2 ^ v ∧ 2 ^ v ∣ a1 ∧
      (∀ q e, IsPrime q → q < p → 1 ≤ e → q ^ e ≤ 3 * p * k - 2 → q ^ e ∣ a1) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hu_ge9 : 9 ≤ p ^ m := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm2
  have hu_odd : (p ^ m) % 2 = 1 := odd_pow hp_odd
  have h2_cop : Nat.gcd 2 (p ^ m) = 1 :=
    gcd_prime_pow_eq_one_of_not_dvd hp (by omega) (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have h2_in : InCleanClosure (p ^ m) 2 :=
    inCleanClosure_of_le_eight_odd hu_ge9 hu_odd (by omega) (by omega) h2_cop
  have hstab2 : IsStabilizer (p ^ m) 2 :=
    isStabilizer_of_le_eight (by omega) hu_odd h2_in (by omega) (by omega) (by omega) h2_cop
  have hr_prime : IsPrime r :=
    inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hnot_in hmin
  have hr_gt8 : 8 < r := by
    by_cases hle8 : r ≤ 8
    · exact absurd (inCleanClosure_of_le_eight_odd hu_ge9 hu_odd hr1 hle8 hr_cop) hnot_in
    · omega
  have hr_odd : r % 2 = 1 := by
    by_cases h0 : r % 2 = 0; · rcases hr_prime.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    · omega
  have hm1_dvd : p ∣ (1 * p ^ m) / r + 1 :=
    prime_dvd_of_gcd_prime_pow_ne_one hp (inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega))
  have hm2_dvd : p ∣ (2 * p ^ m) / r + 1 :=
    prime_dvd_of_gcd_prime_pow_ne_one hp (inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega))
  have hm3_dvd : p ∣ (3 * p ^ m) / r + 1 :=
    prime_dvd_of_gcd_prime_pow_ne_one hp (inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega))
  let q1 := p ^ m / r
  let s := p ^ m % r
  have hdiv1 : r * q1 + s = p ^ m := Nat.div_add_mod (p ^ m) r
  have hs_lt : s < r := Nat.mod_lt (p ^ m) (by omega)
  have hs_pos : 1 ≤ s := by
    by_cases h0 : s = 0
    · have hrd : r ∣ p ^ m := Nat.dvd_of_mod_eq_zero h0
      have hg : r ∣ Nat.gcd r (p ^ m) := Nat.dvd_gcd (Nat.dvd_refl r) hrd
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    · omega
  have hq1_dvd : p ∣ q1 + 1 := by simpa [q1] using hm1_dvd
  have h2s_ge : r ≤ 2 * s := by
    by_cases hlt : 2 * s < r
    · exfalso
      have hq2 : (2 * p ^ m) / r = 2 * q1 := by
        have h2eq : 2 * p ^ m = 2 * s + (2 * q1) * r := by
          have : 2 * (r * q1 + s) = 2 * p ^ m := congrArg (2 * ·) hdiv1
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 r, Nat.mul_assoc, Nat.mul_comm r (2 * q1)] at this; omega
        rw [h2eq, Nat.add_mul_div_right _ _ (by omega : 0 < r), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hq2] at hm2_dvd
      have hsub : 2 * (q1 + 1) - (2 * q1 + 1) = 1 := by omega
      have hp1 : p ∣ 1 := hsub ▸ Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hq1_dvd 2) hm2_dvd
      have := Nat.le_of_dvd (by omega) hp1; omega
    · omega
  have h3s_ge : 2 * r ≤ 3 * s := by
    by_cases hlt : 3 * s < 2 * r
    · exfalso
      have hq3 : (3 * p ^ m) / r = 3 * q1 + 1 := by
        have h3eq : 3 * p ^ m = (3 * s - r) + (3 * q1 + 1) * r := by
          have : 3 * (r * q1 + s) = 3 * p ^ m := congrArg (3 * ·) hdiv1
          have hmul : (3 * q1 + 1) * r = 3 * (r * q1) + r := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm q1 r]
          rw [Nat.mul_add] at this; omega
        rw [h3eq, Nat.add_mul_div_right _ _ (by omega : 0 < r),
            Nat.div_eq_of_lt (by omega : 3 * s - r < r), Nat.zero_add]
      rw [hq3] at hm3_dvd
      have hsub : 3 * (q1 + 1) - (3 * q1 + 1 + 1) = 1 := by omega
      have hp1 : p ∣ 1 := hsub ▸ Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hq1_dvd 3) hm3_dvd
      have := Nat.le_of_dvd (by omega) hp1; omega
    · omega
  let a1 := r - s
  have ha1_pos : 1 ≤ a1 := by omega
  have ha1_3 : 3 * a1 ≤ r := by omega
  rcases hq1_dvd with ⟨k, hk_eq⟩
  have hk_pos : 1 ≤ k := by
    by_cases h0 : k = 0; · rw [h0, Nat.mul_zero] at hk_eq; exact absurd hk_eq (Nat.succ_ne_zero _)
    · omega
  have hpkr : p * k * r = p ^ m + a1 := by
    have h1 : (q1 + 1) * r = r * q1 + r := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    rw [hk_eq] at h1
    have h2 : s + a1 = r := by dsimp only [a1]; omega
    omega
  have hp_dvd_a1 : p ∣ a1 := by
    have h1 : p ∣ p * k * r := ⟨k * r, by rw [Nat.mul_assoc]⟩
    have h2 : p ∣ p ^ m := dvd_prime_pow_self (by omega)
    have hsub : p * k * r - p ^ m = a1 := by omega
    exact hsub ▸ Nat.dvd_sub h1 h2
  -- 2-adic Shift Injection!
  rcases exists_pow_two_mul_odd a1 ha1_pos with ⟨v, t, ht_odd, ha1_eq⟩
  have ht_pos : 1 ≤ t := by omega
  have h2v_dvd : 2 ^ v ∣ a1 := ⟨t, ha1_eq⟩
  have hcop2v_p : Nat.gcd (2 ^ v) p = 1 := by
    clear ha1_eq h2v_dvd
    have h2p : Nat.gcd 2 p = 1 := gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    induction v with
    | zero => simp
    | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj h2p
  have hp_dvd_t : p ∣ t := by
    have hc : Nat.Coprime p (2 ^ v) := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop2v_p
    exact Nat.Coprime.dvd_of_dvd_mul_left hc (ha1_eq ▸ hp_dvd_a1)
  have h2adic_ge : 3 * p ^ m ≤ a1 + 2 ^ v * r := by
    by_cases hlt : a1 + 2 ^ v * r < 3 * p ^ m
    · exfalso
      let Y := (t + r) / 2
      have h2Y : 2 * Y = t + r := by omega
      have h2v1Y : 2 ^ (v + 1) * Y = a1 + 2 ^ v * r := by
        calc 2 ^ (v + 1) * Y = 2 ^ v * (2 * Y) := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ = 2 ^ v * (t + r) := by rw [h2Y]
          _ = 2 ^ v * t + 2 ^ v * r := Nat.mul_add _ _ _
          _ = a1 + 2 ^ v * r := by rw [← ha1_eq]
      have ht_le_a1 : t ≤ a1 := by have : 1 * t ≤ 2 ^ v * t := Nat.mul_le_mul_right t Nat.one_le_two_pow; omega
      have hY_pos : 1 ≤ Y := by omega
      have hY_lt_r : Y < r := by omega
      have hY_np : ¬ p ∣ Y := by
        intro hpY
        have hp2Y : p ∣ 2 * Y := Nat.dvd_mul_left_of_dvd hpY 2
        rw [h2Y] at hp2Y
        have hsub : t + r - t = r := by omega
        have hpr : p ∣ r := hsub ▸ Nat.dvd_sub hp2Y hp_dvd_t
        have hg : p ∣ Nat.gcd r (p ^ m) := Nat.dvd_gcd hpr (dvd_prime_pow_self (by omega))
        rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
      have hY_cop : Nat.gcd Y (p ^ m) = 1 := gcd_prime_pow_eq_one_of_not_dvd hp hY_pos hY_np
      have hY_in := hmin Y hY_pos hY_lt_r hY_cop
      have hX'_in := inCleanClosure_pow_two_mul_stab (by omega) hu_odd hstab2 (v + 1) Y hY_in hY_pos (Nat.lt_trans hY_lt_r hru) hY_cop
      rw [h2v1Y] at hX'_in
      let X := a1 + 2 ^ v * r
      let d := X / (p ^ m)
      have hd_le2 : d ≤ 2 := by
        have hlt3 : d < 3 := Nat.div_lt_of_lt_mul (by dsimp only [X]; rw [Nat.mul_comm (p ^ m) 3]; exact hlt)
        omega
      have hdivX : p ^ m * d + X % p ^ m = X := Nat.div_add_mod X (p ^ m)
      have hrdvd : r ∣ X % p ^ m + (d + 1) * p ^ m := by
        refine ⟨p * k + 2 ^ v, ?_⟩
        have h1 : X % p ^ m + (d + 1) * p ^ m = X + p ^ m := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (p ^ m)]; omega
        rw [h1]
        have h2 : r * (p * k + 2 ^ v) = p * k * r + 2 ^ v * r := by
          rw [Nat.mul_add, Nat.mul_comm r (p * k), Nat.mul_comm r (2 ^ v)]
        rw [h2]; dsimp only [X]; omega
      have hr_in := InCleanClosure.of_dvd (u := p ^ m) hX'_in (by omega : d + 1 ≤ 3) hrdvd (by rw [Nat.mod_eq_of_lt hru]; omega)
      rw [Nat.mod_eq_of_lt hru] at hr_in; exact hnot_in hr_in
    · omega
  have h2v_ge : 3 * p * k - 1 ≤ 2 ^ v := by
    have h3pkr : 3 * (p * k * r) = 3 * p ^ m + 3 * a1 := by
      have := congrArg (3 * ·) hpkr; rw [Nat.mul_add] at this; exact this
    have h2 : 3 * (p * k * r) ≤ 4 * a1 + 2 ^ v * r := by omega
    have h3 : 3 * (3 * (p * k * r)) ≤ 3 * (4 * a1 + 2 ^ v * r) := Nat.mul_le_mul_left 3 h2
    have h9 : 3 * (3 * (p * k * r)) = (9 * p * k) * r := by
      rw [← Nat.mul_assoc 3 3, ← Nat.mul_assoc 9 (p * k) r, ← Nat.mul_assoc 9 p k]
    have h4 : (9 * p * k) * r ≤ (3 * 2 ^ v + 4) * r := by
      rw [h9, Nat.mul_add] at h3
      have hmul : (3 * 2 ^ v + 4) * r = 3 * (2 ^ v * r) + 4 * r := by rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have h5 : 9 * p * k ≤ 3 * 2 ^ v + 4 := by
      by_cases hlt : 3 * 2 ^ v + 4 < 9 * p * k
      · have : (3 * 2 ^ v + 4) * r < (9 * p * k) * r := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        omega
      · omega
    have : 9 * p * k = 3 * (3 * p * k) := by
      calc 9 * p * k = 3 * 3 * p * k := rfl
        _ = 3 * (3 * p * k) := by rw [Nat.mul_assoc 3 3 p, Nat.mul_assoc 3 (3 * p) k]
    omega
  -- Now prove EVERY prime power q ^ e ≤ 3 * p * k - 2 with q < p divides a1!
  have hnot_sm := (not_r_smooth_of_least_missing_shift (by omega) hr1 hru hr_cop hnot_in hmin).2
  have hp_le_t : p ≤ t := Nat.le_of_dvd ht_pos hp_dvd_t
  have hr_ge_3p_2v : 3 * p * 2 ^ v ≤ r := by
    have h1 : p * 2 ^ v ≤ 2 ^ v * t := by rw [Nat.mul_comm p]; exact Nat.mul_le_mul_left _ hp_le_t
    have h2 : 3 * (p * 2 ^ v) ≤ 3 * a1 := Nat.mul_le_mul_left 3 (by omega)
    rw [← Nat.mul_assoc] at h2; omega
  have hpow2_dvd : ∀ s, 2 ^ s ≤ 3 * p * k - 1 → 2 ^ s ∣ a1 := by
    intro s hs
    have hle : 2 ^ s ≤ 2 ^ v := Nat.le_trans hs h2v_ge
    have hsv : s ≤ v := by
      by_cases hgt : v < s; · have : 2 ^ v < 2 ^ s := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt; omega
      · omega
    have hsub : v = s + (v - s) := (Nat.add_sub_of_le hsv).symm
    exact Nat.dvd_trans (by rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ s) _) h2v_dvd
  have hall_pp : ∀ q e, IsPrime q → q < p → 1 ≤ e → q ^ e ≤ 3 * p * k - 2 → q ^ e ∣ a1 := by
    suffices hmain : ∀ N, ∀ q e, N = q ^ e → IsPrime q → q < p → 1 ≤ e → q ^ e ≤ 3 * p * k - 2 → q ^ e ∣ a1 by
      intro q e hq hqp he1 hle; exact hmain (q ^ e) q e rfl hq hqp he1 hle
    intro N
    induction N using Nat.strongRecOn with
    | ind n ih =>
      intro q e hn_eq hq hqp he1 hqe_le
      by_cases hq2 : q = 2
      · subst hq2; exact hpow2_dvd e (by omega)
      have hq3 : 3 ≤ q := by have := hq.1; omega
      have hqe_eq : q ^ (e - 1) * q = q ^ e := by
        have he : (e - 1) + 1 = e := by omega
        calc q ^ (e - 1) * q = q ^ ((e - 1) + 1) := (Nat.pow_succ q (e - 1)).symm
          _ = q ^ e := by rw [he]
      have hqem1_dvd : q ^ (e - 1) ∣ a1 := by
        by_cases he_eq1 : e = 1
        · subst he_eq1; simp
        · have hlt : q ^ (e - 1) < q ^ e := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega)
          exact ih (q ^ (e - 1)) (hn_eq ▸ hlt) q (e - 1) rfl hq hqp (by omega) (by omega)
      by_cases hqe_dvd : q ^ e ∣ a1
      · exact hqe_dvd
      · exfalso
        rcases hqem1_dvd with ⟨b1, hb1_eq⟩
        have hq_nb1 : ¬ q ∣ b1 := fun h => by
          rcases h with ⟨w, hw⟩; apply hqe_dvd; refine ⟨w, ?_⟩
          rw [hb1_eq, hw, ← Nat.mul_assoc, hqe_eq]
        have hqe_lt_r : q ^ e < r := by
          have : 3 * 3 * 2 ^ v ≤ 3 * p * 2 ^ v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hp3)
          omega
        have hq_le_qe : q ≤ q ^ e := by
          calc q = q ^ 1 := (Nat.pow_one q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he1
        have hq_nr : ¬ q ∣ r := fun h => by rcases hr_prime.2 q h with h1 | h2 <;> omega
        rcases exists_shift_mod_prime hq hq_nb1 hq_nr with ⟨x, hx1, hx_lt, hq_dvd_bxr⟩
        -- Since x < q < p, every prime power q'^e' ∣ x has q' < p and q'^e' < q ≤ q^e, so x ∣ a1 (and x ∣ b1)!
        have hx_dvd_a1 : x ∣ a1 := by
          apply pp_dvd_of_all_pp hx1
          intro q' e' hq' he' hq'x
          have hle_x : q' ^ e' ≤ x := Nat.le_of_dvd hx1 hq'x
          have hq'_lt_p : q' < p := by
            have : q' ≤ q' ^ e' := by calc q' = q' ^ 1 := (Nat.pow_one _).symm
              _ ≤ q' ^ e' := Nat.pow_le_pow_right (by have := hq'.1; omega) he'
            omega
          exact ih (q' ^ e') (by rw [hn_eq]; omega) q' e' rfl hq' hq'_lt_p he' (by omega)
        have hcop_x_q : Nat.Coprime x (q ^ (e - 1)) := by
          have hxq : Nat.gcd x q = 1 := gcd_prime_eq_one_of_not_dvd hq (fun h => by have := Nat.le_of_dvd hx1 h; omega)
          have hp' : ∀ t, Nat.gcd x (q ^ t) = 1 := by
            intro t; induction t with
            | zero => simp
            | succ j ihj =>
              rw [Nat.pow_succ, Nat.gcd_comm]
              exact gcd_mul_eq_one hx1 (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact hxq)
          exact hp' (e - 1)
        have hx_dvd_b1 : x ∣ b1 := Nat.Coprime.dvd_of_dvd_mul_left hcop_x_q (hb1_eq ▸ hx_dvd_a1)
        rcases hx_dvd_b1 with ⟨b1', hb1'⟩
        let D := q ^ (e - 1) * x
        have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow (e - 1) q (by omega)) hx1
        have hD_lt_qe : D < q ^ e := by
          have : q ^ (e - 1) * x < q ^ (e - 1) * q := Nat.mul_lt_mul_of_pos_left hx_lt (Nat.one_le_pow (e - 1) q (by omega))
          dsimp only [D]; omega
        have hD_le : D ≤ 3 * p * k - 2 := by omega
        have ha1_fac : a1 = D * b1' := by dsimp only [D]; rw [hb1_eq, hb1', Nat.mul_assoc]
        let N_val := a1 + D * r
        have hN_pos : 1 ≤ N_val := by have : 1 ≤ D * r := Nat.mul_pos hD_pos (by omega); dsimp only [N_val]; omega
        have hN_lt_3u : N_val < 3 * p ^ m := by
          have h3pkr : 3 * (p * k * r) = 3 * p ^ m + 3 * a1 := by
            have := congrArg (3 * ·) hpkr; rw [Nat.mul_add] at this; exact this
          have h1 : D * r + 2 * r ≤ (3 * p * k) * r := by
            have : D + 2 ≤ 3 * p * k := by omega
            calc D * r + 2 * r = (D + 2) * r := (Nat.add_mul D 2 r).symm
              _ ≤ 3 * p * k * r := Nat.mul_le_mul_right r this
          have h2 : 3 * p * k * r = 3 * (p * k * r) := by rw [Nat.mul_assoc 3 p k, Nat.mul_assoc 3 (p * k) r]
          dsimp only [N_val]; omega
        have hN_np : ¬ p ∣ N_val := by
          intro hpN
          have hsub : N_val - a1 = D * r := by dsimp only [N_val]; omega
          have hpDr : p ∣ D * r := hsub ▸ Nat.dvd_sub hpN hp_dvd_a1
          rcases prime_dvd_mul hp hpDr with hpD | hpr
          · rcases prime_dvd_mul hp hpD with hpqe | hpx
            · have hpow_np : ∀ t, ¬ p ∣ q ^ t := by
                intro t; induction t with
                | zero => intro h; rw [Nat.pow_zero] at h; have := Nat.le_of_dvd (by decide) h; omega
                | succ j ihj =>
                  intro h; rw [Nat.pow_succ] at h
                  rcases prime_dvd_mul hp h with h' | h'
                  · exact ihj h'
                  · have := Nat.le_of_dvd (by omega) h'; omega
              exact hpow_np (e - 1) hpqe
            · have := Nat.le_of_dvd hx1 hpx; omega
          · have hg : p ∣ Nat.gcd r (p ^ m) := Nat.dvd_gcd hpr (dvd_prime_pow_self (by omega))
            rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
        have hN_cop : Nat.gcd N_val (p ^ m) = 1 := gcd_prime_pow_eq_one_of_not_dvd hp hN_pos hN_np
        have hrdvd : r ∣ N_val + p ^ m := by
          refine ⟨p * k + D, ?_⟩
          dsimp only [N_val]; rw [Nat.mul_add, Nat.mul_comm r (p * k), Nat.mul_comm r D]; omega
        have hN_sm : IsSmooth r N_val := by
          have hN_fac : N_val = D * (b1' + r) := by dsimp only [N_val]; rw [ha1_fac, Nat.mul_add]
          have hcop_q_x : Nat.Coprime q x := by
            rw [Nat.Coprime, Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hq (fun h => by have := Nat.le_of_dvd hx1 h; omega)
          have hq_dvd_S : q ∣ b1' + r := by
            have : q ∣ x * (b1' + r) := by rw [Nat.mul_add, ← hb1']; exact hq_dvd_bxr
            exact Nat.Coprime.dvd_of_dvd_mul_left hcop_q_x this
          rcases hq_dvd_S with ⟨Q, hQ⟩
          have hQ_lt_r : Q < r := by
            have hb1'_le : b1' ≤ a1 := by have : 1 * b1' ≤ D * b1' := Nat.mul_le_mul_right b1' hD_pos; omega
            have h3Q : 3 * Q ≤ b1' + r := by
              calc 3 * Q ≤ q * Q := Nat.mul_le_mul_right Q hq3
                _ = b1' + r := hQ.symm
            omega
          intro q' hq' hq'N
          rw [hN_fac, hQ] at hq'N
          rcases prime_dvd_mul hq' hq'N with hq'D | hq'S
          · have := Nat.le_of_dvd hD_pos hq'D; omega
          · rcases prime_dvd_mul hq' hq'S with hq'q | hq'Q
            · have := Nat.le_of_dvd (by omega) hq'q; omega
            · have hQ_pos : 1 ≤ Q := by
                by_cases h0 : Q = 0; · rw [h0, Nat.mul_zero] at hQ; omega
                · omega
              have := Nat.le_of_dvd hQ_pos hq'Q; omega
        exact hnot_sm N_val hN_pos hN_lt_3u hN_cop hrdvd hN_sm
  exact ⟨k, v, a1, hk_pos, ha1_pos, ha1_3, hpkr, hp_dvd_a1, h2v_ge, h2v_dvd, hall_pp⟩

/-- **Theorem 85 (Unconditional Full Clean-Closure Resolution for ALL Odd Prime Fourth Powers `u = p ^ 4`)**:
For EVERY odd prime `p ≥ 3` (third infinite composite family unconditionally resolved to ∞!),
`InCleanClosure (p ^ 4) = (ℤ/p⁴ℤ)ˣ`! -/
theorem inCleanClosure_full_of_prime_pow_four {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    ∀ a, 1 ≤ a → a < p ^ 4 → Nat.gcd a (p ^ 4) = 1 → InCleanClosure (p ^ 4) a := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hprime3 : IsPrime 3 := ⟨by omega, fun t ht => by
    have hle := Nat.le_of_dvd (by omega) ht; have hpos := Nat.pos_of_dvd_of_pos ht (by omega)
    by_cases h2 : t = 2; · subst h2; rcases ht with ⟨w, hw⟩; omega
    · omega⟩
  intro a
  induction a using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hru hr_cop
    apply Classical.byContradiction
    intro hnot_in
    have hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (p ^ 4) = 1 → InCleanClosure (p ^ 4) x :=
      fun x hx1 hxr hxcop => ih x hxr hx1 (Nat.lt_trans hxr hru) hxcop
    rcases inCleanClosure_prime_pow_obstruction hp hp_odd (by decide : 2 ≤ 4) hr1 hru hr_cop hnot_in hmin with
      ⟨k, v, a1, hk1, ha1_pos, ha1_3, hpkr, hp_dvd, h2v_ge, h2v_dvd, hall_pp⟩
    have h3pr_le : 3 * p * r ≤ 3 * p ^ 4 + r := by
      have h1 : p * r ≤ p * k * r := by
        have : p * 1 * r ≤ p * k * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left p hk1)
        rw [Nat.mul_one] at this; exact this
      have h2 : 3 * (p * r) ≤ 3 * (p ^ 4 + a1) := Nat.mul_le_mul_left 3 (by omega)
      rw [← Nat.mul_assoc, Nat.mul_add] at h2; omega
    have h2v_ge_2p : 2 * p ≤ 2 ^ v := by
      have : 3 * p ≤ 3 * p * k := Nat.le_mul_of_pos_right (3 * p) hk1
      omega
    have hcop_p_2v : Nat.Coprime p (2 ^ v) := by
      have h2p : Nat.gcd p 2 = 1 := by
        rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      have hp' : ∀ t, Nat.gcd p (2 ^ t) = 1 := by
        intro t; induction t with
        | zero => simp
        | succ j ihj =>
          rw [Nat.pow_succ, Nat.gcd_comm]
          exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact h2p)
      exact hp' v
    have hp_2v_dvd : p * 2 ^ v ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_p_2v hp_dvd h2v_dvd
    by_cases hp_eq3 : p = 3
    · subst hp_eq3
      have ha1_ge24 : 24 ≤ a1 := by
        have h1 : 3 * 8 ≤ 3 * 2 ^ v := Nat.mul_le_mul_left 3 (by omega)
        have h2 : 3 * 2 ^ v ≤ a1 := Nat.le_of_dvd ha1_pos hp_2v_dvd
        omega
      have hr_ge72 : 72 ≤ r := by omega
      have : 3 ^ 4 = 81 := by decide
      omega
    · have hp5 : 5 ≤ p := by
        by_cases h4 : p = 4; · subst h4; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
        · omega
      -- Since 3 < p, pick maximal e with 3^e ≤ 3*p*k - 2; then 3^e ≥ p and 3^e ∣ a1!
      have hB_pos : 1 ≤ 3 * p * k - 2 := by
        have : 15 ≤ 3 * p * k := by calc 15 = 3 * 5 * 1 := by decide
          _ ≤ 3 * p * k := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hp5) hk1
        omega
      rcases exists_max_pow_le (by decide : 2 ≤ 3) hB_pos with ⟨e3, he3_le, he3_gt⟩
      have he3_ge_p : p ≤ 3 ^ e3 := by
        have h3p : 3 * p ≤ 3 * p * k := Nat.le_mul_of_pos_right (3 * p) hk1
        have : 3 ^ (e3 + 1) = 3 ^ e3 * 3 := Nat.pow_succ 3 e3
        omega
      have he3_pos : 1 ≤ e3 := by
        by_cases h0 : e3 = 0; · rw [h0, Nat.pow_zero] at he3_ge_p; omega
        · omega
      have h3e_dvd : 3 ^ e3 ∣ a1 := hall_pp 3 e3 hprime3 (by omega) he3_pos he3_le
      have hcop_p2v_3e : Nat.Coprime (p * 2 ^ v) (3 ^ e3) := by
        have hp3' : Nat.gcd p 3 = 1 := by
          rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
        have h23 : Nat.gcd 2 3 = 1 := by decide
        have h2v3 : Nat.gcd (2 ^ v) 3 = 1 := by
          have hp' : ∀ t, Nat.gcd (2 ^ t) 3 = 1 := by
            intro t; induction t with
            | zero => simp
            | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj h23
          exact hp' v
        have hp2v3 : Nat.gcd (p * 2 ^ v) 3 = 1 := gcd_mul_eq_one (by omega) hp3' h2v3
        have hp' : ∀ t, Nat.gcd (p * 2 ^ v) (3 ^ t) = 1 := by
          intro t; induction t with
          | zero => simp
          | succ j ihj =>
            rw [Nat.pow_succ, Nat.gcd_comm]
            exact gcd_mul_eq_one (Nat.mul_pos (by omega) Nat.one_le_two_pow) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact hp2v3)
        exact hp' e3
      have hprod_dvd : p * 2 ^ v * 3 ^ e3 ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_p2v_3e hp_2v_dvd h3e_dvd
      have ha1_ge : 2 * p ^ 3 ≤ a1 := by
        have h1 : p * (2 * p) * p ≤ p * 2 ^ v * 3 ^ e3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left p h2v_ge_2p) he3_ge_p
        have h2 : p * 2 ^ v * 3 ^ e3 ≤ a1 := Nat.le_of_dvd ha1_pos hprod_dvd
        have h3 : p * (2 * p) * p = 2 * p ^ 3 := by
          calc p * (2 * p) * p = 2 * p * p * p := by rw [Nat.mul_comm p (2 * p), Nat.mul_assoc 2 p p]
            _ = 2 * (p * p * p) := by rw [Nat.mul_assoc 2 p p, Nat.mul_assoc 2 (p * p) p]
            _ = 2 * p ^ 3 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        omega
      have hr_ge : 6 * p ^ 3 ≤ r := by omega
      have h18 : 18 * p ^ 4 ≤ 3 * p * r := by
        have h1 : 3 * p * (6 * p ^ 3) ≤ 3 * p * r := Nat.mul_le_mul_left (3 * p) hr_ge
        have h2 : 3 * p * (6 * p ^ 3) = 18 * p ^ 4 := by
          calc 3 * p * (6 * p ^ 3) = 3 * (p * (6 * p ^ 3)) := Nat.mul_assoc _ _ _
            _ = 3 * (6 * (p * p ^ 3)) := by rw [← Nat.mul_assoc p 6, Nat.mul_comm p 6, Nat.mul_assoc]
            _ = 18 * (p ^ 3 * p) := by rw [← Nat.mul_assoc, Nat.mul_comm p (p ^ 3)]
            _ = 18 * p ^ 4 := by rw [← Nat.pow_succ]
        omega
      omega

/-- **Theorem 86 (End-to-End Divisibility Resolution for Prime-Fourth-Power Half-Periods `q = 2 * p^4`)**:
Whenever `q` is a valid period of `T(·, n)` (`3 ∣ 2n - 1`) with `q / 2 = p ^ 4` (`p ≥ 3` odd prime),
EVERY prime `r ∣ (2n - 1)` with `r ≤ 2 * q` divides `q`! -/
theorem divisibility_of_prime_pow_four_half_period (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hq_half : q / 2 = p ^ 4) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_prime_pow_four hp hp_odd a ha1 hau hcop)

/-- **Theorem 87 (Unconditional Full Clean-Closure Resolution for ALL Odd Prime Fifth Powers `u = p ^ 5`)**:
For EVERY odd prime `p ≥ 3` (fourth infinite composite family unconditionally resolved to ∞!),
`InCleanClosure (p ^ 5) = (ℤ/p⁵ℤ)ˣ`! -/
theorem inCleanClosure_full_of_prime_pow_five {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    ∀ a, 1 ≤ a → a < p ^ 5 → Nat.gcd a (p ^ 5) = 1 → InCleanClosure (p ^ 5) a := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hprime3 : IsPrime 3 := ⟨by omega, fun t ht => by
    have hle := Nat.le_of_dvd (by omega) ht; have hpos := Nat.pos_of_dvd_of_pos ht (by omega)
    by_cases h2 : t = 2; · subst h2; rcases ht with ⟨w, hw⟩; omega
    · omega⟩
  have hprime5 : IsPrime 5 := ⟨by decide, fun d hd => by
    have hle : d < 6 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
    have hfin : ∀ x : Fin 6, x.val ∣ 5 → x.val = 1 ∨ x.val = 5 := by decide
    exact hfin ⟨d, hle⟩ hd⟩
  intro a
  induction a using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hru hr_cop
    apply Classical.byContradiction
    intro hnot_in
    have hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (p ^ 5) = 1 → InCleanClosure (p ^ 5) x :=
      fun x hx1 hxr hxcop => ih x hxr hx1 (Nat.lt_trans hxr hru) hxcop
    rcases inCleanClosure_prime_pow_obstruction hp hp_odd (by decide : 2 ≤ 5) hr1 hru hr_cop hnot_in hmin with
      ⟨k, v, a1, hk1, ha1_pos, ha1_3, hpkr, hp_dvd, h2v_ge, h2v_dvd, hall_pp⟩
    have h3pr_le : 3 * p * r ≤ 3 * p ^ 5 + r := by
      have h1 : p * r ≤ p * k * r := by
        have : p * 1 * r ≤ p * k * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left p hk1)
        rw [Nat.mul_one] at this; exact this
      have h2 : 3 * (p * r) ≤ 3 * (p ^ 5 + a1) := Nat.mul_le_mul_left 3 (by omega)
      rw [← Nat.mul_assoc, Nat.mul_add] at h2; omega
    have h2v_ge_2p : 2 * p ≤ 2 ^ v := by
      have : 3 * p ≤ 3 * p * k := Nat.le_mul_of_pos_right (3 * p) hk1; omega
    have hcop_p_2v : Nat.Coprime p (2 ^ v) := by
      have h2p : Nat.gcd p 2 = 1 := by
        rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      have hp' : ∀ t, Nat.gcd p (2 ^ t) = 1 := by
        intro t; induction t with
        | zero => simp
        | succ j ihj =>
          rw [Nat.pow_succ, Nat.gcd_comm]
          exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact h2p)
      exact hp' v
    have hp_2v_dvd : p * 2 ^ v ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_p_2v hp_dvd h2v_dvd
    by_cases hp_eq3 : p = 3
    · subst hp_eq3
      -- For u = 3^5 = 243: 3 * 8 = 24 ∣ a1 => r ≥ 72; 3 * k * r = 243 + a1 ≤ 243 + r/3 => 8*r ≤ 729 => r ≤ 91, k = 1!
      -- Thus 3*r = 243 + a1 with 24 ∣ a1 and 3*a1 ≤ r ≤ 91 => a1 = 24, r = 89!
      -- And r + 243 = 89 + 243 = 332 = 4 * 83 is 89-smooth, contradicting Theorem 78!
      have h243 : 3 ^ 5 = 243 := by decide
      have ha1_ge24 : 24 ≤ a1 := by
        have h1 : 3 * 8 ≤ 3 * 2 ^ v := Nat.mul_le_mul_left 3 (by omega)
        have h2 : 3 * 2 ^ v ≤ a1 := Nat.le_of_dvd ha1_pos hp_2v_dvd
        omega
      have hr_ge72 : 72 ≤ r := by omega
      have hr_le91 : r ≤ 91 := by omega
      have ha1_le30 : a1 ≤ 30 := by omega
      have h24_dvd : 24 ∣ a1 := by
        have h8_2v : 8 ∣ 2 ^ v := by
          have hv3 : 3 ≤ v := by
            have : 8 ≤ 2 ^ v := by omega
            by_cases h0 : v = 0; · rw [h0] at this; omega
            · by_cases h1 : v = 1; · rw [h1] at this; omega
              · by_cases h2 : v = 2; · rw [h2] at this; omega
                · omega
          have hsub : v = 3 + (v - 3) := (Nat.add_sub_of_le hv3).symm
          rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ 3) _
        exact Nat.dvd_trans (Nat.mul_dvd_mul_left 3 h8_2v) hp_2v_dvd
      have ha1_eq24 : a1 = 24 := by rcases h24_dvd with ⟨w, hw⟩; omega
      have hk_eq1 : k = 1 := by
        by_cases hk2 : 2 ≤ k
        · have : 3 * 2 * 72 ≤ 3 * k * r := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk2) hr_ge72
          omega
        · omega
      have hr_eq89 : r = 89 := by rw [hk_eq1, h243, ha1_eq24] at hpkr; omega
      have hnot_sm1 := (not_r_smooth_of_least_missing_shift (by omega) hr1 hru hr_cop hnot_in hmin).1 1 (by decide) (by decide)
      apply hnot_sm1
      intro q hq hqd
      rw [hr_eq89, h243] at hqd; rw [hr_eq89]
      have h332 : 89 + 1 * 243 = 4 * 83 := by decide
      rw [h332] at hqd
      rcases prime_dvd_mul hq hqd with hq4 | hq83
      · have := Nat.le_of_dvd (by decide) hq4; omega
      · have := Nat.le_of_dvd (by decide) hq83; omega
    · by_cases hp_eq5 : p = 5
      · subst hp_eq5
        -- For u = 5^5 = 3125: 2^v ≥ 14 => 16 ∣ a1, 3^2 = 9 ≤ 13 => 9 ∣ a1 => 720 ∣ a1 => r ≥ 2160 => 15 * 2160 > 4 * 3125!
        have h3125 : 5 ^ 5 = 3125 := by decide
        have h16_le : 16 ≤ 2 ^ v := by
          have h14 : 14 ≤ 2 ^ v := by omega
          by_cases h0 : v = 0; · rw [h0] at h14; omega
          · by_cases h1 : v = 1; · rw [h1] at h14; omega
            · by_cases h2 : v = 2; · rw [h2] at h14; omega
              · by_cases h3 : v = 3; · rw [h3] at h14; omega
                · calc 16 = 2 ^ 4 := by decide
                    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
        have h9_dvd : 9 ∣ a1 := hall_pp 3 2 hprime3 (by decide) (by decide) (by
          have : 15 ≤ 3 * 5 * k := Nat.le_mul_of_pos_right 15 hk1; omega)
        have hcop_52v_9 : Nat.Coprime (5 * 2 ^ v) 9 := by
          have h59 : Nat.gcd 5 9 = 1 := by decide
          have h29 : Nat.gcd 2 9 = 1 := by decide
          have h2v9 : Nat.gcd (2 ^ v) 9 = 1 := by
            have hp' : ∀ t, Nat.gcd (2 ^ t) 9 = 1 := by
              intro t; induction t with
              | zero => simp
              | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj h29
            exact hp' v
          exact gcd_mul_eq_one (by omega) h59 h2v9
        have hprod_dvd : 5 * 2 ^ v * 9 ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_52v_9 hp_2v_dvd h9_dvd
        have ha1_ge720 : 720 ≤ a1 := by
          have h1 : 5 * 16 * 9 ≤ 5 * 2 ^ v * 9 := Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left 5 h16_le)
          have h2 : 5 * 2 ^ v * 9 ≤ a1 := Nat.le_of_dvd ha1_pos hprod_dvd
          omega
        omega
      · -- p ≥ 7: BOTH 3 < p AND 5 < p!
        have hp7 : 7 ≤ p := by
          by_cases h4 : p = 4; · subst h4; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
          · by_cases h6 : p = 6; · subst h6; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
            · omega
        have hB_pos : 1 ≤ 3 * p * k - 2 := by
          have : 21 ≤ 3 * p * k := by calc 21 = 3 * 7 * 1 := by decide
            _ ≤ 3 * p * k := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hp7) hk1
          omega
        rcases exists_max_pow_le (by decide : 2 ≤ 3) hB_pos with ⟨e3, he3_le, he3_gt⟩
        rcases exists_max_pow_le (by decide : 2 ≤ 5) hB_pos with ⟨e5, he5_le, he5_gt⟩
        have h3p_le : 3 * p ≤ 3 * p * k := Nat.le_mul_of_pos_right (3 * p) hk1
        have he3_ge_p : p ≤ 3 ^ e3 := by have : 3 ^ (e3 + 1) = 3 ^ e3 * 3 := Nat.pow_succ 3 e3; omega
        have h2_5e_ge_p : p ≤ 2 * 5 ^ e5 := by have : 5 ^ (e5 + 1) = 5 ^ e5 * 5 := Nat.pow_succ 5 e5; omega
        have he3_pos : 1 ≤ e3 := by
          by_cases h0 : e3 = 0; · rw [h0, Nat.pow_zero] at he3_ge_p; omega
          · omega
        have he5_pos : 1 ≤ e5 := by
          by_cases h0 : e5 = 0; · rw [h0, Nat.pow_zero] at h2_5e_ge_p; omega
          · omega
        have h3e_dvd : 3 ^ e3 ∣ a1 := hall_pp 3 e3 hprime3 (by omega) he3_pos he3_le
        have h5e_dvd : 5 ^ e5 ∣ a1 := hall_pp 5 e5 hprime5 (by omega) he5_pos he5_le
        -- Combine pairwise coprime p * 2^v, 3^e3, 5^e5!
        have hcop_pow : ∀ a b t, 1 ≤ a → Nat.gcd a b = 1 → Nat.Coprime a (b ^ t) := by
          intro a b t ha1 hab
          induction t with
          | zero => simp [Nat.Coprime]
          | succ j ihj =>
            rw [Nat.Coprime, Nat.pow_succ, Nat.gcd_comm]
            exact gcd_mul_eq_one ha1 (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact hab)
        have hp3' : Nat.gcd p 3 = 1 := by rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
        have hp5' : Nat.gcd p 5 = 1 := by rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
        have h2v3 : Nat.gcd (2 ^ v) 3 = 1 := by rw [Nat.gcd_comm]; exact hcop_pow 3 2 v (by omega) (by decide)
        have h2v5 : Nat.gcd (2 ^ v) 5 = 1 := by rw [Nat.gcd_comm]; exact hcop_pow 5 2 v (by omega) (by decide)
        have h3e5 : Nat.gcd (3 ^ e3) 5 = 1 := by rw [Nat.gcd_comm]; exact hcop_pow 5 3 e3 (by omega) (by decide)
        have hcop1 : Nat.Coprime (p * 2 ^ v) (3 ^ e3) :=
          hcop_pow (p * 2 ^ v) 3 e3 (Nat.mul_pos (by omega) Nat.one_le_two_pow) (gcd_mul_eq_one (by omega) hp3' h2v3)
        have hp2v3e_dvd : p * 2 ^ v * 3 ^ e3 ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 hp_2v_dvd h3e_dvd
        have hcop2 : Nat.Coprime (p * 2 ^ v * 3 ^ e3) (5 ^ e5) :=
          hcop_pow _ 5 e5 (Nat.mul_pos (Nat.mul_pos (by omega) Nat.one_le_two_pow) (Nat.one_le_pow e3 3 (by omega)))
            (gcd_mul_eq_one (by omega) (gcd_mul_eq_one (by omega) hp5' h2v5) h3e5)
        have hprod_dvd : p * 2 ^ v * 3 ^ e3 * 5 ^ e5 ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 hp2v3e_dvd h5e_dvd
        have ha1_ge : p ^ 4 ≤ a1 := by
          have h1 : p * (2 * p) * p * 5 ^ e5 ≤ p * 2 ^ v * 3 ^ e3 * 5 ^ e5 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left p h2v_ge_2p) he3_ge_p)
          have h2 : p * 2 ^ v * 3 ^ e3 * 5 ^ e5 ≤ a1 := Nat.le_of_dvd ha1_pos hprod_dvd
          have h3 : p * (2 * p) * p * 5 ^ e5 = p ^ 3 * (2 * 5 ^ e5) := by
            calc p * (2 * p) * p * 5 ^ e5
                = p * (p * 2) * p * 5 ^ e5 := by rw [Nat.mul_comm 2 p]
              _ = p * p * 2 * p * 5 ^ e5 := by rw [← Nat.mul_assoc p p 2]
              _ = p * p * (2 * p) * 5 ^ e5 := by rw [Nat.mul_assoc (p * p) 2 p]
              _ = p * p * (p * 2) * 5 ^ e5 := by rw [Nat.mul_comm 2 p]
              _ = p * p * p * 2 * 5 ^ e5 := by rw [← Nat.mul_assoc (p * p) p 2]
              _ = p * p * p * (2 * 5 ^ e5) := by rw [Nat.mul_assoc (p * p * p) 2 (5 ^ e5)]
              _ = p ^ 3 * (2 * 5 ^ e5) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
          have h4 : p ^ 4 ≤ p ^ 3 * (2 * 5 ^ e5) := by
            rw [Nat.pow_succ]; exact Nat.mul_le_mul_left (p ^ 3) h2_5e_ge_p
          omega
        have hr_ge : 3 * p ^ 4 ≤ r := by omega
        have h9 : 9 * p ^ 5 ≤ 3 * p * r := by
          have h1 : 3 * p * (3 * p ^ 4) ≤ 3 * p * r := Nat.mul_le_mul_left (3 * p) hr_ge
          have h2 : 3 * p * (3 * p ^ 4) = 9 * p ^ 5 := by
            calc 3 * p * (3 * p ^ 4) = 3 * (p * (3 * p ^ 4)) := Nat.mul_assoc _ _ _
              _ = 3 * (3 * (p * p ^ 4)) := by rw [← Nat.mul_assoc p 3, Nat.mul_comm p 3, Nat.mul_assoc]
              _ = 9 * (p ^ 4 * p) := by rw [← Nat.mul_assoc, Nat.mul_comm p (p ^ 4)]
              _ = 9 * p ^ 5 := by rw [← Nat.pow_succ]
          omega
        omega

/-- **Theorem 88 (End-to-End Divisibility Resolution for Prime-Fifth-Power Half-Periods `q = 2 * p^5`)**:
Whenever `q` is a valid period of `T(·, n)` (`3 ∣ 2n - 1`) with `q / 2 = p ^ 5` (`p ≥ 3` odd prime),
EVERY prime `r ∣ (2n - 1)` with `r ≤ 2 * q` divides `q`! -/
theorem divisibility_of_prime_pow_five_half_period (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hq_half : q / 2 = p ^ 5) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_prime_pow_five hp hp_odd a ha1 hau hcop)

end OeisA380328
