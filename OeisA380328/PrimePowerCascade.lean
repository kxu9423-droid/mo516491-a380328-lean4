import OeisA380328.SmoothClosure

namespace OeisA380328

/-!
### Section 23: Universal Asymptotic Prime-Power Divisibility Law for `u = 3 * p` (Theorems 81–82)

Generalizing the finite smooth divisor-cover cascade of Section 22 to ALL `k` simultaneously
with ZERO finite lists and ZERO case-splitting!

By strong induction on `q^e`, we prove that for EVERY prime `p ≥ 5` and ANY hypothetical
least missing prime `r` of `InCleanClosure (3 * p)` with `3 * k * r = 3 * p + a1`,
`3 * a1 ≤ r`, and `2^v ∣ a1` (`9 * k - 1 ≤ 2^v`):
- **Theorem 81 (`inCleanClosure_three_mul_prime_all_prime_powers_dvd`)**:
  EVERY odd prime power `q^e` (`q ≥ 5`, `e ≥ 1`) satisfying `q^(2*e) + 3 * q^e ≤ 27 * k - 6`
  MUST divide `a1`!
  The key step handles `3 ∣ x` (`x ∈ [1, q - 1]`) uniformly via the 2-adic lift
  `d = x + 2^s * q = 2^(s+1) * ((x0 + q) / 2)` (where `x = 2^s * x0`, `x0` odd, `3 ∣ x0`),
  whose odd prime-power factors are all `< q ≤ q^e` (so `d ∣ (a1 / q^(e-1))` by strong
  induction!) and satisfies `q^(e-1) * d ≤ 9 * k - 2`, producing an `r`-smooth
  `N = a1 + q^(e-1) * d * r < 3 * (3 * p)` that directly contradicts Theorem 78!
- **Theorem 82 (`inCleanClosure_three_mul_prime_all_small_primes_dvd`)**:
  Instantiating `e = 1`: EVERY prime `ℓ ≥ 5` with `ℓ^2 + 3 * ℓ ≤ 27 * k - 6` (asymptotically
  all primes `ℓ ≤ √(27 * k)`) MUST divide `a1` — forcing `a1`, `r`, and `p` to grow
  exponentially in `√k` (`a1 ≥ e^{(1-o(1))√(27k)}`)!
-/

/-- Helper: if every prime power `q^e ∣ m` divides `A`, then `m ∣ A`! -/
private theorem dvd_of_prime_powers_dvd {m A : Nat} (hm : 1 ≤ m)
    (h : ∀ q e, IsPrime q → 1 ≤ e → q ^ e ∣ m → q ^ e ∣ A) : m ∣ A := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact Nat.one_dvd A
    · have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd hn2 with ⟨q, hq, hqdvd⟩
      -- Extract the maximal power q^e ‖ n!
      have hex_max : ∃ e m', 1 ≤ e ∧ n = q ^ e * m' ∧ ¬ q ∣ m' := by
        -- Strong induction on n / q
        have hstep : ∀ x, 1 ≤ x → ∃ e y, x = q ^ e * y ∧ ¬ q ∣ y := by
          intro x
          induction x using Nat.strongRecOn with
          | ind y ihy =>
            intro hy1
            by_cases hqy : q ∣ y
            · rcases hqy with ⟨z, hz⟩
              have hz_pos : 1 ≤ z := by
                by_cases hz0 : z = 0; · rw [hz0, Nat.mul_zero] at hz; omega
                · omega
              have hz_lt : z < y := by
                have hq2 : 2 ≤ q := hq.1
                have : 2 * z ≤ q * z := Nat.mul_le_mul_right z hq2
                omega
              rcases ihy z hz_lt hz_pos with ⟨e', w, hw_eq, hnqw⟩
              refine ⟨e' + 1, w, ?_, hnqw⟩
              rw [hz, hw_eq, Nat.pow_succ, Nat.mul_comm (q ^ e') q, Nat.mul_assoc]
            · exact ⟨0, y, by simp, hqy⟩
        rcases hstep n (by omega) with ⟨e, m', heq, hnqm'⟩
        have he1 : 1 ≤ e := by
          by_cases he0 : e = 0
          · rw [he0, Nat.pow_zero, Nat.one_mul] at heq
            exact absurd (heq ▸ hqdvd) hnqm'
          · omega
        exact ⟨e, m', he1, heq, hnqm'⟩
      rcases hex_max with ⟨e, m', he1, hn_eq, hnqm'⟩
      have hqe_dvd_n : q ^ e ∣ n := ⟨m', hn_eq⟩
      have hqe_dvd_A : q ^ e ∣ A := h q e hq he1 hqe_dvd_n
      have hm'_pos : 1 ≤ m' := by
        by_cases h0 : m' = 0; · rw [h0, Nat.mul_zero] at hn_eq; omega
        · omega
      have hm'_lt : m' < n := by
        have hq2 : 2 ≤ q := hq.1
        have hqe2 : 2 ≤ q ^ e := by
          calc 2 ≤ q := hq2
            _ = q ^ 1 := (Nat.pow_one q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he1
        have : 2 * m' ≤ q ^ e * m' := Nat.mul_le_mul_right m' hqe2
        omega
      have hm'_dvd_A : m' ∣ A :=
        ih m' hm'_lt hm'_pos (fun q' e' hq' he' hd' =>
          h q' e' hq' he' (Nat.dvd_trans hd' ⟨q ^ e, by rw [Nat.mul_comm]; exact hn_eq⟩))
      have hcop : Nat.Coprime (q ^ e) m' := by
        have hqm' : Nat.gcd q m' = 1 := by
          rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hq hnqm'
        have hpow_cop : ∀ t, Nat.gcd (q ^ t) m' = 1 := by
          intro t
          induction t with
          | zero => simp
          | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj hqm'
        exact hpow_cop e
      rw [hn_eq]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hqe_dvd_A hm'_dvd_A

/-- Helper: given `q` prime and `b, r` with `q ∤ b` and `q ∤ r`, there exists `x ∈ [1, q-1]`
such that `q ∣ (b + x * r)`. -/
private theorem exists_mul_add_dvd_prime {q b r : Nat} (hq : IsPrime q)
    (hnb : ¬ q ∣ b) (hnr : ¬ q ∣ r) :
    ∃ x, 1 ≤ x ∧ x < q ∧ q ∣ b + x * r := by
  -- Use Pigeonhole on f(i) = (i * r) % q for 0 ≤ i ≤ q - 1? Even simpler:
  -- Using mem_subgroup_of_mul_mem-style power inverse: r^(q-2) or Pigeonhole on r^i % q!
  have hq2 : 2 ≤ q := hq.1
  have hr_cop : Nat.gcd r q = 1 := gcd_prime_eq_one_of_not_dvd hq hnr
  let f : Nat → Nat := fun i => (r ^ i) % q
  have hf_lt : ∀ i, i ≤ q → f i < q := fun i _ => Nat.mod_lt _ (by omega)
  rcases exists_eq_of_lt_bound q f hf_lt with ⟨i, j, hij, _, hfeq⟩
  have hpow_cop : ∀ t, Nat.gcd (r ^ t) q = 1 := by
    intro t; induction t with
    | zero => simp
    | succ k ihk => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihk hr_cop
  have hr_pos : 1 ≤ r := by
    by_cases hr0 : r = 0; · exact absurd (hr0 ▸ Nat.dvd_zero q) hnr
    · omega
  have hpow_ge1 : ∀ t, 1 ≤ r ^ t := fun t => Nat.one_le_pow t r hr_pos
  have hpow_sub : r ^ j = r ^ i * r ^ (j - i) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hq_dvd_diff : q ∣ r ^ i * (r ^ (j - i) - 1) := by
    have hle : r ^ i ≤ r ^ j := by rw [hpow_sub]; exact Nat.le_mul_of_pos_right _ (hpow_ge1 (j - i))
    have hdiff_eq : r ^ j - r ^ i = r ^ i * (r ^ (j - i) - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow_sub]
    have hd1 : (r ^ j - r ^ i) % q = 0 := by
      have h1 := Nat.div_add_mod (r ^ i) q
      have h2 := Nat.div_add_mod (r ^ j) q
      have hdiv : r ^ i / q ≤ r ^ j / q := Nat.div_le_div_right hle
      have hmod_eq : r ^ i % q = r ^ j % q := hfeq
      have h3 : r ^ j - r ^ i = q * (r ^ j / q - r ^ i / q) := by
        rw [Nat.mul_sub_left_distrib]; omega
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
    rw [h1]
    rcases hq_dvd_sub with ⟨w, hw⟩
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

/-- **Theorem 81 (Universal Asymptotic Prime-Power Divisibility Law for `u = 3 * p`)**:
For EVERY prime `p ≥ 5`, if `r` is the least missing prime of `InCleanClosure (3 * p)` with
`3 * k * r = 3 * p + a1`, `3 * a1 ≤ r`, `3 ∣ a1`, and `2 ^ v ∣ a1` with `9 * k - 1 ≤ 2 ^ v`,
then EVERY odd prime power `q ^ e` (`q ≥ 5` prime, `e ≥ 1`) satisfying
`q ^ (2 * e) + 3 * q ^ e ≤ 27 * k - 6` MUST divide `a1`! -/
theorem inCleanClosure_three_mul_prime_all_prime_powers_dvd {p r k v a1 : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hr1 : 1 ≤ r) (hru : r < 3 * p) (hr_cop : Nat.gcd r (3 * p) = 1)
    (hnot_in : ¬ InCleanClosure (3 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x)
    (hk_ge : 11 ≤ k) (ha1_pos : 1 ≤ a1) (ha1_3 : 3 * a1 ≤ r)
    (h3kr : 3 * k * r = 3 * p + a1) (h3_dvd_a1 : 3 ∣ a1)
    (h2v_ge : 9 * k - 1 ≤ 2 ^ v) (h2v_dvd : 2 ^ v ∣ a1) :
    ∀ q e, IsPrime q → 5 ≤ q → 1 ≤ e → q ^ (2 * e) + 3 * q ^ e ≤ 27 * k - 6 → q ^ e ∣ a1 := by
  have hprime3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2; · subst h2; rcases hd with ⟨w, hw⟩; omega
    · omega⟩
  have hr_prime : IsPrime r :=
    inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hnot_in hmin
  have hnot_sm := (not_r_smooth_of_least_missing_shift (by omega) hr1 hru hr_cop hnot_in hmin).2
  have h9p_ge : (9 * k - 1) * r ≤ 9 * p := by
    have h1 : 9 * k * r = 9 * p + 3 * a1 := by
      have := congrArg (3 * ·) h3kr
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at this; exact this
    have h2 : (9 * k - 1) * r + r = 9 * k * r := by
      have : 9 * k - 1 + 1 = 9 * k := by omega
      calc (9 * k - 1) * r + r = (9 * k - 1) * r + 1 * r := by rw [Nat.one_mul]
        _ = (9 * k - 1 + 1) * r := by rw [Nat.add_mul]
        _ = 9 * k * r := by rw [this]
    omega
  have hr_ge_9_2v : 9 * 2 ^ v ≤ r := by
    have hcop2v3 : Nat.Coprime (2 ^ v) 3 := by
      have h23 : Nat.gcd 2 3 = 1 := by decide
      have hpow : ∀ t, Nat.gcd (2 ^ t) 3 = 1 := by
        intro t; induction t with
        | zero => simp
        | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj h23
      exact hpow v
    have h3_2v : 3 * 2 ^ v ∣ a1 := by
      rw [Nat.mul_comm]; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2v3 h2v_dvd h3_dvd_a1
    have hle : 3 * 2 ^ v ≤ a1 := Nat.le_of_dvd ha1_pos h3_2v
    omega
  -- Prove by strong induction on N = q ^ e!
  suffices hmain : ∀ N, ∀ q e, N = q ^ e → IsPrime q → 5 ≤ q → 1 ≤ e →
      q ^ (2 * e) + 3 * q ^ e ≤ 27 * k - 6 → q ^ e ∣ a1 by
    intro q e hq hq5 he1 hbound
    exact hmain (q ^ e) q e rfl hq hq5 he1 hbound
  intro N
  induction N using Nat.strongRecOn with
  | ind n ih =>
    intro q e hn_eq hq hq5 he1 hbound
    have hq_odd : q % 2 = 1 := by
      by_cases h0 : q % 2 = 0
      · rcases hq.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
      · omega
    have hq_n3 : q % 3 ≠ 0 := by
      intro h0; rcases hq.2 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    have hqe_sq_eq : q ^ (2 * e) = q ^ e * q ^ e := by
      rw [← Nat.pow_add, show e + e = 2 * e by omega]
    have hqe_pos : 1 ≤ q ^ e := Nat.one_le_pow e q (by omega)
    have hqe_lt_9k : q ^ e < 9 * k - 1 := by
      have : 5 * q ^ e ≤ q ^ e * q ^ e := Nat.mul_le_mul_right (q ^ e) (by
        calc 5 ≤ q := hq5
          _ = q ^ 1 := (Nat.pow_one q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he1)
      omega
    have hqe_lt_r : q ^ e < r := by omega
    have hq_le_qe : q ≤ q ^ e := by
      calc q = q ^ 1 := (Nat.pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he1
    -- Helper: ANY power of 2 with 2^s ≤ 9*k - 1 divides a1!
    have hpow2_dvd_a1 : ∀ s, 2 ^ s ≤ 9 * k - 1 → 2 ^ s ∣ a1 := by
      intro s hs
      have hle_2v : 2 ^ s ≤ 2 ^ v := Nat.le_trans hs h2v_ge
      have hs_le_v : s ≤ v := by
        by_cases hgt : v < s
        · have : 2 ^ v < 2 ^ s := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt
          omega
        · omega
      have h2s_dvd_2v : 2 ^ s ∣ 2 ^ v := by
        have hsub : v = s + (v - s) := (Nat.add_sub_of_le hs_le_v).symm
        rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ s) _
      exact Nat.dvd_trans h2s_dvd_2v h2v_dvd
    -- Helper: ANY m with 1 ≤ m, 3 ∤ m, every odd prime power q'^e' ∣ m has q'^e' < q^e,
    -- and every power of 2 dividing m has 2^s ≤ 9*k - 1, divides a1!
    have hdvd_a1_of_lt : ∀ m, 1 ≤ m → m % 3 ≠ 0 →
        (∀ q' e', IsPrime q' → 5 ≤ q' → 1 ≤ e' → q' ^ e' ∣ m → q' ^ e' < q ^ e) →
        (∀ s, 2 ^ s ∣ m → 2 ^ s ≤ 9 * k - 1) →
        m ∣ a1 := by
      intro m hm1 hm3 hodd_lt h2_le
      apply dvd_of_prime_powers_dvd hm1
      intro q' e' hq' he' hq'm
      by_cases hq'2 : q' = 2
      · subst hq'2; exact hpow2_dvd_a1 e' (h2_le e' hq'm)
      · have hq'ne3 : q' ≠ 3 := by
          intro h3; subst h3
          have h3m : 3 ∣ m := Nat.dvd_trans (by
            have hsub : e' = 1 + (e' - 1) := by omega
            rw [hsub, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 3 _) hq'm
          rcases h3m with ⟨w, hw⟩; omega
        have hq'5 : 5 ≤ q' := by
          have := hq'.1
          by_cases h4 : q' = 4
          · subst h4; rcases hq'.2 2 (by decide) with h1 | h2 <;> omega
          · omega
        have hlt_n : q' ^ e' < n := by rw [hn_eq]; exact hodd_lt q' e' hq' hq'5 he' hq'm
        have hbound' : q' ^ (2 * e') + 3 * q' ^ e' ≤ 27 * k - 6 := by
          have hsq' : q' ^ (2 * e') = q' ^ e' * q' ^ e' := by rw [← Nat.pow_add, show e' + e' = 2 * e' by omega]
          have hle_sq : q' ^ e' * q' ^ e' ≤ q ^ e * q ^ e := Nat.mul_le_mul (by omega) (by omega)
          omega
        exact ih (q' ^ e') hlt_n q' e' rfl hq' hq'5 he' hbound'
    -- Now prove q ^ e ∣ a1! First get q ^ (e - 1) ∣ a1.
    have hqem1_dvd : q ^ (e - 1) ∣ a1 := by
      by_cases he_eq1 : e = 1
      · subst he_eq1; simp
      · have he_sub_pos : 1 ≤ e - 1 := by omega
        have hlt_n : q ^ (e - 1) < n := by
          rw [hn_eq]; exact Nat.pow_lt_pow_right (by omega : 1 < q) (by omega)
        have hbound' : q ^ (2 * (e - 1)) + 3 * q ^ (e - 1) ≤ 27 * k - 6 := by
          have h1 : q ^ (2 * (e - 1)) ≤ q ^ (2 * e) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : q ^ (e - 1) ≤ q ^ e := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact ih (q ^ (e - 1)) hlt_n q (e - 1) rfl hq hq5 he_sub_pos hbound'
    by_cases hqe_dvd : q ^ e ∣ a1
    · exact hqe_dvd
    · exfalso
      rcases hqem1_dvd with ⟨b1, hb1_eq⟩
      have hq_nb1 : ¬ q ∣ b1 := by
        intro hqb1
        rcases hqb1 with ⟨w, hw⟩
        apply hqe_dvd
        refine ⟨w, ?_⟩
        have hpow_eq : q ^ e = q ^ (e - 1) * q := by
          have : e = (e - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ]
        rw [hb1_eq, hw, hpow_eq, Nat.mul_assoc]
      have hq_nr : ¬ q ∣ r := by
        intro hqr
        rcases hr_prime.2 q hqr with h1 | h2 <;> omega
      rcases exists_mul_add_dvd_prime hq hq_nb1 hq_nr with ⟨x, hx1, hx_lt, hq_dvd_bxr⟩
      -- Construct d ≡ x (mod q) with 3 ∤ d, q ∤ d, d ∣ b1, and q^(e-1) * d ≤ 9*k - 2!
      have hex_d : ∃ d, 1 ≤ d ∧ d % 3 ≠ 0 ∧ q ∣ b1 + d * r ∧ d ∣ b1 ∧ q ^ (e - 1) * d ≤ 9 * k - 2 := by
        by_cases hx3 : x % 3 ≠ 0
        · -- Case 1: 3 ∤ x, take d = x!
          have hx_dvd_a1 : x ∣ a1 := by
            apply hdvd_a1_of_lt x hx1 hx3
            · intro q' e' _ _ _ hq'x
              have := Nat.le_of_dvd hx1 hq'x; omega
            · intro s h2sx
              have := Nat.le_of_dvd hx1 h2sx; omega
          have hcop_x_q : Nat.Coprime x (q ^ (e - 1)) := by
            have hxq : Nat.gcd x q = 1 :=
              gcd_prime_eq_one_of_not_dvd hq (fun h => by have := Nat.le_of_dvd hx1 h; omega)
            have hpow : ∀ t, Nat.gcd x (q ^ t) = 1 := by
              intro t; induction t with
              | zero => simp
              | succ j ihj =>
                rw [Nat.pow_succ, Nat.gcd_comm]
                exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact hxq)
            exact hpow (e - 1)
          have hx_dvd_b1 : x ∣ b1 :=
            Nat.Coprime.dvd_of_dvd_mul_left hcop_x_q (hb1_eq ▸ hx_dvd_a1)
          have hle_9k : q ^ (e - 1) * x ≤ 9 * k - 2 := by
            have h1 : q ^ (e - 1) * x ≤ q ^ (e - 1) * q := Nat.mul_le_mul_left _ (by omega)
            have h2 : q ^ (e - 1) * q = q ^ e := by
              have he : (e - 1) + 1 = e := by omega
              calc q ^ (e - 1) * q = q ^ ((e - 1) + 1) := (Nat.pow_succ q (e - 1)).symm
                _ = q ^ e := by rw [he]
            omega
          exact ⟨x, hx1, hx3, hq_dvd_bxr, hx_dvd_b1, hle_9k⟩
        · -- Case 2: 3 ∣ x! Write x = 2^s * x0 (x0 odd, 3 ∣ x0 => x0 ≥ 3 => 3 * 2^s ≤ x < q),
          -- and take d = x + 2^s * q = 2^(s+1) * ((x0 + q) / 2)!
          rcases exists_pow_two_mul_odd x hx1 with ⟨s, x0, hx0_odd, hx_eq⟩
          have hx0_pos : 1 ≤ x0 := by omega
          have h3_dvd_x0 : 3 ∣ x0 := by
            have h3x : 3 ∣ 2 ^ s * x0 := hx_eq ▸ Nat.dvd_of_mod_eq_zero (by omega)
            have hcop3_2s : Nat.Coprime 3 (2 ^ s) := by
              have h32 : Nat.gcd 3 2 = 1 := by decide
              have hpow : ∀ t, Nat.gcd 3 (2 ^ t) = 1 := by
                intro t; induction t with
                | zero => simp
                | succ j ihj =>
                  rw [Nat.pow_succ, Nat.gcd_comm]
                  exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact h32)
              exact hpow s
            exact Nat.Coprime.dvd_of_dvd_mul_left hcop3_2s h3x
          have hx0_ge3 : 3 ≤ x0 := Nat.le_of_dvd hx0_pos h3_dvd_x0
          have h3_2s_lt_q : 3 * 2 ^ s < q := by
            have : 2 ^ s * 3 ≤ 2 ^ s * x0 := Nat.mul_le_mul_left _ hx0_ge3
            rw [Nat.mul_comm 3 (2 ^ s)]; omega
          let d := x + 2 ^ s * q
          let half := (x0 + q) / 2
          have h2half : 2 * half = x0 + q := by omega
          have hd_fac : d = 2 ^ (s + 1) * half := by
            calc d = 2 ^ s * x0 + 2 ^ s * q := by dsimp only [d]; rw [hx_eq]
              _ = 2 ^ s * (x0 + q) := (Nat.mul_add _ _ _).symm
              _ = 2 ^ s * (2 * half) := by rw [h2half]
              _ = 2 ^ (s + 1) * half := by rw [Nat.pow_succ, Nat.mul_assoc]
          have hhalf_lt_q : half < q := by
            have hx0_le_x : x0 ≤ x := by
              have : 1 * x0 ≤ 2 ^ s * x0 := Nat.mul_le_mul_right x0 Nat.one_le_two_pow; omega
            omega
          have hd_pos : 1 ≤ d := by dsimp only [d]; omega
          have hd_3 : d % 3 ≠ 0 := by
            intro h0
            have h3d : 3 ∣ x + 2 ^ s * q := Nat.dvd_of_mod_eq_zero h0
            have h3x : 3 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
            have hsub : x + 2 ^ s * q - x = 2 ^ s * q := by omega
            have h3_2sq : 3 ∣ 2 ^ s * q := hsub ▸ Nat.dvd_sub h3d h3x
            have hcop3_2s : Nat.Coprime 3 (2 ^ s) := by
              have h32 : Nat.gcd 3 2 = 1 := by decide
              have hpow : ∀ t, Nat.gcd 3 (2 ^ t) = 1 := by
                intro t; induction t with
                | zero => simp
                | succ j ihj =>
                  rw [Nat.pow_succ, Nat.gcd_comm]
                  exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact h32)
              exact hpow s
            have h3q : 3 ∣ q := Nat.Coprime.dvd_of_dvd_mul_left hcop3_2s h3_2sq
            rcases h3q with ⟨w, hw⟩; omega
          have h3d_le : 3 * d ≤ q * q + 3 * q := by
            have h1 : 3 * (2 ^ s * q) ≤ q * q := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right q (by omega)
            dsimp only [d]; omega
          have hle_9k : q ^ (e - 1) * d ≤ 9 * k - 2 := by
            have h1 : 3 * (q ^ (e - 1) * d) ≤ q ^ (e - 1) * (q * q + 3 * q) := by
              rw [Nat.mul_comm 3, Nat.mul_assoc, Nat.mul_comm d 3]
              exact Nat.mul_le_mul_left _ h3d_le
            have hqe_eq : q ^ (e - 1) * q = q ^ e := by
              have he : (e - 1) + 1 = e := by omega
              calc q ^ (e - 1) * q = q ^ ((e - 1) + 1) := (Nat.pow_succ q (e - 1)).symm
                _ = q ^ e := by rw [he]
            have h2 : q ^ (e - 1) * (q * q + 3 * q) = q ^ e * q + 3 * q ^ e := by
              rw [Nat.mul_add, ← Nat.mul_assoc, hqe_eq]
              congr 1
              rw [Nat.mul_comm 3 q, ← Nat.mul_assoc, hqe_eq, Nat.mul_comm]
            have h3 : q ^ e * q ≤ q ^ e * q ^ e := Nat.mul_le_mul_left _ hq_le_qe
            omega
          have hd_le_9k : d ≤ 9 * k - 1 := by
            have h1 : 1 * d ≤ q ^ (e - 1) * d := Nat.mul_le_mul_right d (Nat.one_le_pow (e - 1) q (by omega))
            omega
          have hd_dvd_a1 : d ∣ a1 := by
            apply hdvd_a1_of_lt d hd_pos hd_3
            · intro q' e' hq' hq'5 he' hq'd
              -- q' is odd, so q'^e' is coprime to 2^(s+1), hence q'^e' ∣ half < q ≤ q^e!
              have hq'odd : q' % 2 = 1 := by
                by_cases h0 : q' % 2 = 0
                · rcases hq'.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
                · omega
              have hcop_q'_2 : Nat.Coprime (q' ^ e') (2 ^ (s + 1)) := by
                have hq'2 : Nat.gcd q' 2 = 1 := by
                  have := Nat.gcd_dvd_left q' 2; have h2d := Nat.gcd_dvd_right q' 2
                  have hpos : 0 < Nat.gcd q' 2 := Nat.gcd_pos_of_pos_left 2 (by omega)
                  have hle := Nat.le_of_dvd (by omega) h2d
                  by_cases heq2 : Nat.gcd q' 2 = 2
                  · rw [heq2] at this; rcases this with ⟨w, hw⟩; omega
                  · omega
                have hp1 : ∀ t, Nat.gcd (q' ^ t) 2 = 1 := by
                  intro t; induction t with
                  | zero => simp
                  | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj hq'2
                have hp2 : ∀ t, Nat.gcd (q' ^ e') (2 ^ t) = 1 := by
                  intro t; induction t with
                  | zero => simp
                  | succ j ihj =>
                    rw [Nat.pow_succ, Nat.gcd_comm]
                    exact gcd_mul_eq_one (Nat.one_le_pow e' q' (by omega)) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact hp1 e')
                exact hp2 (s + 1)
              have hq'half : q' ^ e' ∣ half :=
                Nat.Coprime.dvd_of_dvd_mul_left hcop_q'_2 (hd_fac ▸ hq'd)
              have hhalf_pos : 1 ≤ half := by omega
              have := Nat.le_of_dvd hhalf_pos hq'half
              omega
            · intro t h2td
              have := Nat.le_of_dvd hd_pos h2td; omega
          have hcop_d_q : Nat.Coprime d (q ^ (e - 1)) := by
            have hdq : Nat.gcd d q = 1 := by
              have hnd : ¬ q ∣ d := by
                intro hqd
                have hsub : d - 2 ^ s * q = x := by dsimp only [d]; omega
                have hqx : q ∣ x := hsub ▸ Nat.dvd_sub hqd (Nat.dvd_mul_left q (2 ^ s))
                have := Nat.le_of_dvd hx1 hqx; omega
              exact gcd_prime_eq_one_of_not_dvd hq hnd
            have hpow : ∀ t, Nat.gcd d (q ^ t) = 1 := by
              intro t; induction t with
              | zero => simp
              | succ j ihj =>
                rw [Nat.pow_succ, Nat.gcd_comm]
                exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact hdq)
            exact hpow (e - 1)
          have hd_dvd_b1 : d ∣ b1 :=
            Nat.Coprime.dvd_of_dvd_mul_left hcop_d_q (hb1_eq ▸ hd_dvd_a1)
          have hq_dvd_bdr : q ∣ b1 + d * r := by
            have heq : b1 + d * r = (b1 + x * r) + q * (2 ^ s * r) := by
              dsimp only [d]; rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm q r, ← Nat.mul_assoc]
              rw [Nat.mul_comm (2 ^ s * r) q]; omega
            rw [heq]; exact Nat.dvd_add hq_dvd_bxr (Nat.dvd_mul_right q _)
          exact ⟨d, hd_pos, hd_3, hq_dvd_bdr, hd_dvd_b1, hle_9k⟩
      -- Now finish the contradiction with Theorem 78 on N_val = a1 + (q^(e-1) * d) * r!
      rcases hex_d with ⟨d, hd1, hd3, hq_dvd_bdr, hd_dvd_b1, hD_le⟩
      let D := q ^ (e - 1) * d
      have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow (e - 1) q (by omega)) hd1
      have hD_3 : D % 3 ≠ 0 := by
        intro h0
        have h3D : 3 ∣ q ^ (e - 1) * d := Nat.dvd_of_mod_eq_zero h0
        rcases prime_dvd_mul hprime3 h3D with h1 | h2
        · have h3q : 3 ∣ q := by
            have hpow_n3 : ∀ t, ¬ 3 ∣ q ^ t := by
              intro t; induction t with
              | zero => intro h; rw [Nat.pow_zero] at h; have := Nat.le_of_dvd (by decide) h; omega
              | succ j ihj =>
                intro h; rw [Nat.pow_succ] at h
                rcases prime_dvd_mul hprime3 h with h' | h'
                · exact ihj h'
                · rcases h' with ⟨w, hw⟩; omega
            exact absurd h1 (hpow_n3 (e - 1))
          rcases h3q with ⟨w, hw⟩; omega
        · rcases h2 with ⟨w, hw⟩; omega
      rcases hd_dvd_b1 with ⟨b1', hb1'⟩
      have ha1_fac : a1 = D * b1' := by
        dsimp only [D]; rw [hb1_eq, hb1', Nat.mul_assoc]
      let M_val := a1 + D * r
      have hM_pos : 1 ≤ M_val := by have : 1 ≤ D * r := Nat.mul_pos hD_pos (by omega); dsimp only [M_val]; omega
      have hM_lt_3u : M_val < 3 * (3 * p) := by
        have h1 : D * r + r ≤ (9 * k - 1) * r := by
          have : D + 1 ≤ 9 * k - 1 := by dsimp only [D]; omega
          calc D * r + r = (D + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ (9 * k - 1) * r := Nat.mul_le_mul_right r this
        dsimp only [M_val]; omega
      have hM_n3 : ¬ 3 ∣ M_val := by
        intro h3M
        have hsub : M_val - a1 = D * r := by dsimp only [M_val]; omega
        have h3Dr : 3 ∣ D * r := hsub ▸ Nat.dvd_sub h3M h3_dvd_a1
        rcases prime_dvd_mul hprime3 h3Dr with h1 | h2
        · rcases h1 with ⟨w, hw⟩; omega
        · have hg : 3 ∣ Nat.gcd r (3 * p) := Nat.dvd_gcd h2 (Nat.dvd_mul_right 3 p)
          rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
      have hM_np : ¬ p ∣ M_val := by
        intro hpM
        have hp_sum : p ∣ M_val + 3 * p := Nat.dvd_add hpM (Nat.dvd_mul_left p 3)
        have hsum_eq : M_val + 3 * p = (3 * k + D) * r := by
          dsimp only [M_val]; rw [Nat.add_mul]; omega
        rw [hsum_eq] at hp_sum
        rcases prime_dvd_mul hp hp_sum with hpc | hpr
        · have hlt_p : 3 * k + D < p := by
            have h9_2v_ge : 882 ≤ r := by
              have : 98 ≤ 2 ^ v := by omega
              omega
            have hle : 882 * (9 * k - 1) ≤ 9 * p := by
              calc 882 * (9 * k - 1) = (9 * k - 1) * 882 := Nat.mul_comm _ _
                _ ≤ (9 * k - 1) * r := Nat.mul_le_mul_left _ h9_2v_ge
                _ ≤ 9 * p := h9p_ge
            dsimp only [D] at hD_le ⊢; omega
          have := Nat.le_of_dvd (by omega) hpc; omega
        · have hg : p ∣ Nat.gcd r (3 * p) := Nat.dvd_gcd hpr (Nat.dvd_mul_left p 3)
          rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; have := hp.1; omega
      have hM_cop : Nat.gcd M_val (3 * p) = 1 := by
        have hc3 := gcd_prime_eq_one_of_not_dvd hprime3 hM_n3
        have hcp := gcd_prime_eq_one_of_not_dvd hp hM_np
        rw [Nat.gcd_comm]
        exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hc3) (by rw [Nat.gcd_comm]; exact hcp)
      have hrdvd : r ∣ M_val + 3 * p := by
        refine ⟨3 * k + D, ?_⟩
        dsimp only [M_val]; rw [Nat.mul_add, Nat.mul_comm r (3 * k), Nat.mul_comm r D]; omega
      -- Show M_val = D * (b1' + r) is r-smooth (since q ∣ b1' + r, giving Q < r)!
      have hM_sm : IsSmooth r M_val := by
        have hM_fac : M_val = D * (b1' + r) := by dsimp only [M_val]; rw [ha1_fac, Nat.mul_add]
        have hq_nd : ¬ q ∣ d := fun hqd => hq_nb1 (hb1'.symm ▸ Nat.dvd_mul_right_of_dvd hqd b1')
        have hcop_q_d : Nat.Coprime q d := by
          rw [Nat.Coprime, Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hq hq_nd
        have hq_dvd_S : q ∣ b1' + r := by
          have : q ∣ d * (b1' + r) := by rw [Nat.mul_add, ← hb1']; exact hq_dvd_bdr
          exact Nat.Coprime.dvd_of_dvd_mul_left hcop_q_d this
        rcases hq_dvd_S with ⟨Q, hQ⟩
        have hQ_lt_r : Q < r := by
          have hb1'_le : b1' ≤ a1 := by
            have : 1 * b1' ≤ D * b1' := Nat.mul_le_mul_right b1' hD_pos; omega
          have h5Q : 5 * Q ≤ b1' + r := by
            calc 5 * Q ≤ q * Q := Nat.mul_le_mul_right Q hq5
              _ = b1' + r := hQ.symm
          omega
        intro q' hq' hq'M
        rw [hM_fac, hQ] at hq'M
        rcases prime_dvd_mul hq' hq'M with hq'D | hq'S
        · have := Nat.le_of_dvd hD_pos hq'D; omega
        · rcases prime_dvd_mul hq' hq'S with hq'q | hq'Q
          · have := Nat.le_of_dvd (by omega) hq'q; omega
          · have hQ_pos : 1 ≤ Q := by
              by_cases h0 : Q = 0; · rw [h0, Nat.mul_zero] at hQ; omega
              · omega
            have := Nat.le_of_dvd hQ_pos hq'Q; omega
      exact hnot_sm M_val hM_pos hM_lt_3u hM_cop hrdvd hM_sm

/-- **Theorem 82 (Asymptotic All-Small-Primes Divisibility Law for `u = 3 * p`)**:
Instantiating Theorem 81 at `e = 1`: for EVERY prime `p ≥ 5` and ANY least missing prime `r`
of `InCleanClosure (3 * p)` (`3 * k * r = 3 * p + a1`, `2 ^ v ∣ a1`, `9 * k - 1 ≤ 2 ^ v`),
EVERY prime `ℓ ≥ 5` with `ℓ ^ 2 + 3 * ℓ ≤ 27 * k - 6` MUST divide `a1`! -/
theorem inCleanClosure_three_mul_prime_all_small_primes_dvd {p r k v a1 : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hr1 : 1 ≤ r) (hru : r < 3 * p) (hr_cop : Nat.gcd r (3 * p) = 1)
    (hnot_in : ¬ InCleanClosure (3 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x)
    (hk_ge : 11 ≤ k) (ha1_pos : 1 ≤ a1) (ha1_3 : 3 * a1 ≤ r)
    (h3kr : 3 * k * r = 3 * p + a1) (h3_dvd_a1 : 3 ∣ a1)
    (h2v_ge : 9 * k - 1 ≤ 2 ^ v) (h2v_dvd : 2 ^ v ∣ a1) :
    ∀ ell, IsPrime ell → 5 ≤ ell → ell * ell + 3 * ell ≤ 27 * k - 6 → ell ∣ a1 := by
  intro ell hell hell5 hbound
  have h1 := inCleanClosure_three_mul_prime_all_prime_powers_dvd
    hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1 h2v_ge h2v_dvd
    ell 1 hell hell5 (by omega) (by
      have hsq : ell ^ (2 * 1) = ell * ell := by rw [Nat.mul_one, Nat.pow_succ, Nat.pow_one]
      rw [hsq, Nat.pow_one]; exact hbound)
  rwa [Nat.pow_one] at h1

end OeisA380328
