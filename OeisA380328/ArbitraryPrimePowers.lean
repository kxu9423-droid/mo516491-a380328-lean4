import OeisA380328.HigherPrimePowers

namespace OeisA380328

/-!
### Section 26: Central Binomial Kummer-Legendre Absorption, Universal All-Exponent Prime-Power Resolution (`4 * p^(m-1) ≤ 9 * 2^(p-1)`), & Complete Resolution of `u = p^6` (Theorems 91–94)

Combining Section 25's prime-power small-prime absorption engine
(`inCleanClosure_prime_pow_obstruction`) with a completely self-contained, zero-Mathlib
proof of Kummer/Legendre's `q`-adic valuation bound on the central binomial coefficient
`C(2n, n)`:
- Every prime power `q^e ∣ C(2n, n)` satisfies `q^e ≤ 2n`;
- `2^(2n) ≤ (2n + 1) * C(2n, n)`.

Setting `2n = p - 1` for ANY odd prime `p ≥ 3` and ANY exponent `m ≥ 1`:
Every prime power `q^e ∣ C(p - 1, (p - 1) / 2)` satisfies `q < p` and `q^e ≤ p - 1 ≤ 3pk - 2`,
so `inCleanClosure_prime_pow_obstruction` forces `p * C(p - 1, (p - 1) / 2) ∣ a1`, hence
`a1 ≥ 2^(p - 1)` and `4 * p^m > 3 * p * r ≥ 9 * p * a1 ≥ 9 * p * 2^(p - 1)`.

This immediately yields:
- **Theorem 91 (`inCleanClosure_full_of_prime_pow_exp_bound`)**:
  For **EVERY** odd prime `p ≥ 3` and **EVERY** exponent `m ≥ 1` with
  `4 * p ^ (m - 1) ≤ 9 * 2 ^ (p - 1)` (in particular, EVERY `(p, m)` with `p ^ (m - 1) ≤ 2 ^ p`,
  resolving ALL sufficiently large primes `p` for EVERY exponent `m ∈ ℕ` simultaneously!),
  `InCleanClosure (p ^ m)` is unconditionally FULL!
- **Theorem 92 (`divisibility_of_prime_pow_exp_bound_half_period`)**:
  End-to-end MO #516491 half-period divisibility for ALL `(p, m)` with
  `4 * p ^ (m - 1) ≤ 9 * 2 ^ (p - 1)`.
- **Theorems 93–94 (`inCleanClosure_full_of_prime_pow_six`,
  `divisibility_of_prime_pow_six_half_period`)**:
  Complete unconditional resolution of ALL odd prime sixth powers `u = p^6` (`p ≥ 3` to `∞`) —
  the **6th complete infinite family** (`p, p^2, p^3, p^4, p^5, p^6`)!
-/

/-! #### Part 1: Self-Contained Factorial, Binomial, and Central Binomial Lower Bound -/

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (by omega) ih

private theorem fact_eq_mul_pred {a b : Nat} (h : a = b + 1) : fact a = a * fact b := by
  subst h; rfl

private theorem exists_max_pow_le_ap {q B : Nat} (hq2 : 2 ≤ q) (hB : 1 ≤ B) :
    ∃ e, q ^ e ≤ B ∧ B < q ^ (e + 1) := by
  have hgo : ∀ k, q ^ k ≤ B → ∃ e, q ^ e ≤ B ∧ B < q ^ (e + 1) := by
    intro k
    induction hrem : B - q ^ k using Nat.strongRecOn generalizing k with
    | ind d ih =>
      intro hle
      by_cases hlt : B < q ^ (k + 1)
      · exact ⟨k, hle, hlt⟩
      · have hle1 : q ^ (k + 1) ≤ B := by omega
        have hstep : q ^ k < q ^ (k + 1) := by
          have hpos : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
          have h2 : q ^ k * 2 ≤ q ^ k * q := Nat.mul_le_mul_left (q ^ k) hq2
          rw [Nat.pow_succ]; omega
        exact ih (B - q ^ (k + 1)) (by omega) (k + 1) rfl hle1
  exact hgo 0 (by simp; omega)

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_gt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih, binom_gt (Nat.lt_succ_self m)]

private theorem fact_mul_binom (n k : Nat) (hk : k ≤ n) :
    fact k * fact (n - k) * binom n k = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero => simp [fact, binom]
    | succ j =>
      by_cases hjm : j = m
      · subst hjm
        have : j + 1 - (j + 1) = 0 := by omega
        rw [this, binom_self]; simp [fact]
      · have h1 := ih j (by omega)
        have h2 := ih (j + 1) (by omega)
        have hsub1 : m + 1 - (j + 1) = m - j := by omega
        have hfact_sub : fact (m - j) = (m - j) * fact (m - (j + 1)) :=
          fact_eq_mul_pred (by omega)
        rw [hsub1, binom, Nat.mul_add]
        have t1 : fact (j + 1) * fact (m - j) * binom m j = (j + 1) * fact m := by
          calc fact (j + 1) * fact (m - j) * binom m j
              = (j + 1) * fact j * fact (m - j) * binom m j := by rfl
            _ = (j + 1) * (fact j * fact (m - j)) * binom m j := by
                  rw [Nat.mul_assoc (j + 1) (fact j)]
            _ = (j + 1) * (fact j * fact (m - j) * binom m j) := by
                  rw [Nat.mul_assoc (j + 1) (fact j * fact (m - j))]
            _ = (j + 1) * fact m := by rw [h1]
        have t2 : fact (j + 1) * fact (m - j) * binom m (j + 1) = (m - j) * fact m := by
          calc fact (j + 1) * fact (m - j) * binom m (j + 1)
              = fact (j + 1) * ((m - j) * fact (m - (j + 1))) * binom m (j + 1) := by
                  rw [hfact_sub]
            _ = ((m - j) * fact (m - (j + 1))) * fact (j + 1) * binom m (j + 1) := by
                  rw [Nat.mul_comm (fact (j + 1))]
            _ = (m - j) * (fact (m - (j + 1)) * fact (j + 1)) * binom m (j + 1) := by
                  rw [Nat.mul_assoc (m - j)]
            _ = (m - j) * (fact (j + 1) * fact (m - (j + 1))) * binom m (j + 1) := by
                  rw [Nat.mul_comm (fact (m - (j + 1))) (fact (j + 1))]
            _ = (m - j) * (fact (j + 1) * fact (m - (j + 1)) * binom m (j + 1)) := by
                  rw [Nat.mul_assoc (m - j)]
            _ = (m - j) * fact m := by rw [h2]
        rw [t1, t2, ← Nat.add_mul]
        have hadd : j + 1 + (m - j) = m + 1 := by omega
        rw [hadd]; rfl

private theorem binom_pos {n k : Nat} (hk : k ≤ n) : 1 ≤ binom n k := by
  have h := fact_mul_binom n k hk
  have hp := fact_pos n
  by_cases h0 : binom n k = 0
  · rw [h0, Nat.mul_zero] at h; omega
  · omega

private theorem binom_symm {n k : Nat} (hk : k ≤ n) : binom n (n - k) = binom n k := by
  have h1 := fact_mul_binom n k hk
  have h2 := fact_mul_binom n (n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub, Nat.mul_comm (fact (n - k)) (fact k)] at h2
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  exact Nat.eq_of_mul_eq_mul_left hpos (h2.trans h1.symm)

private theorem binom_step_le {n k : Nat} (hk : k < n) :
    binom (2 * n) k ≤ binom (2 * n) (k + 1) := by
  have h1 := fact_mul_binom (2 * n) k (by omega)
  have h2 := fact_mul_binom (2 * n) (k + 1) (by omega)
  have hfact_sub : fact (2 * n - k) = (2 * n - k) * fact (2 * n - (k + 1)) :=
    fact_eq_mul_pred (by omega)
  have hrel : fact k * fact (2 * n - (k + 1)) * ((2 * n - k) * binom (2 * n) k) =
      fact k * fact (2 * n - (k + 1)) * ((k + 1) * binom (2 * n) (k + 1)) := by
    have lhs_eq : fact k * fact (2 * n - (k + 1)) * ((2 * n - k) * binom (2 * n) k) =
        fact k * fact (2 * n - k) * binom (2 * n) k := by
      calc fact k * fact (2 * n - (k + 1)) * ((2 * n - k) * binom (2 * n) k)
          = fact k * fact (2 * n - (k + 1)) * (2 * n - k) * binom (2 * n) k := by
              rw [← Nat.mul_assoc]
        _ = fact k * (fact (2 * n - (k + 1)) * (2 * n - k)) * binom (2 * n) k := by
              rw [Nat.mul_assoc (fact k)]
        _ = fact k * ((2 * n - k) * fact (2 * n - (k + 1))) * binom (2 * n) k := by
              rw [Nat.mul_comm (fact (2 * n - (k + 1))) (2 * n - k)]
        _ = fact k * fact (2 * n - k) * binom (2 * n) k := by
              rw [← hfact_sub]
    have rhs_eq : fact k * fact (2 * n - (k + 1)) * ((k + 1) * binom (2 * n) (k + 1)) =
        fact (k + 1) * fact (2 * n - (k + 1)) * binom (2 * n) (k + 1) := by
      calc fact k * fact (2 * n - (k + 1)) * ((k + 1) * binom (2 * n) (k + 1))
          = fact k * fact (2 * n - (k + 1)) * (k + 1) * binom (2 * n) (k + 1) := by
              rw [← Nat.mul_assoc]
        _ = (k + 1) * (fact k * fact (2 * n - (k + 1))) * binom (2 * n) (k + 1) := by
              rw [Nat.mul_comm (fact k * fact (2 * n - (k + 1))) (k + 1)]
        _ = ((k + 1) * fact k) * fact (2 * n - (k + 1)) * binom (2 * n) (k + 1) := by
              rw [← Nat.mul_assoc (k + 1)]
        _ = fact (k + 1) * fact (2 * n - (k + 1)) * binom (2 * n) (k + 1) := by rfl
    rw [lhs_eq, rhs_eq, h1, h2]
  have hpos : 0 < fact k * fact (2 * n - (k + 1)) := Nat.mul_pos (fact_pos k) (fact_pos _)
  have heq := Nat.eq_of_mul_eq_mul_left hpos hrel
  have hle : (k + 1) * binom (2 * n) k ≤ (2 * n - k) * binom (2 * n) k :=
    Nat.mul_le_mul_right _ (by omega)
  rw [heq] at hle
  exact Nat.le_of_mul_le_mul_left hle (by omega)

private theorem binom_le_central (n k : Nat) (hk : k ≤ 2 * n) :
    binom (2 * n) k ≤ binom (2 * n) n := by
  by_cases hkn : k ≤ n
  · have hstep : ∀ d, k + d ≤ n → binom (2 * n) k ≤ binom (2 * n) (k + d) := by
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ j ihj =>
        intro hle
        exact Nat.le_trans (ihj (by omega)) (binom_step_le (by omega))
    have h := hstep (n - k) (by omega)
    have hadd : k + (n - k) = n := by omega
    rwa [hadd] at h
  · have hsym := binom_symm hk
    rw [← hsym]
    have hstep : ∀ d, (2 * n - k) + d ≤ n → binom (2 * n) (2 * n - k) ≤ binom (2 * n) ((2 * n - k) + d) := by
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ j ihj =>
        intro hle
        exact Nat.le_trans (ihj (by omega)) (binom_step_le (by omega))
    have h := hstep (n - (2 * n - k)) (by omega)
    have hadd : (2 * n - k) + (n - (2 * n - k)) = n := by omega
    rwa [hadd] at h

private def sumBinom (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | m + 1 => sumBinom n m + binom n (m + 1)

private theorem sumBinom_succ_step (n m : Nat) :
    sumBinom (n + 1) (m + 1) = sumBinom n m + sumBinom n (m + 1) := by
  induction m with
  | zero =>
    simp only [sumBinom, binom]
  | succ j ih =>
    simp only [sumBinom] at ih ⊢
    rw [ih]
    simp only [binom]
    omega

private theorem sumBinom_eq_pow_two (n : Nat) : sumBinom n n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumBinom_succ_step]
    have hgt : sumBinom m (m + 1) = sumBinom m m := by
      simp only [sumBinom, binom_gt (Nat.lt_succ_self m), Nat.add_zero]
    rw [hgt, ih, Nat.pow_succ]
    omega

private theorem sumBinom_le_mul (n m B : Nat) (hB : ∀ k, k ≤ m → binom n k ≤ B) :
    sumBinom n m ≤ (m + 1) * B := by
  induction m with
  | zero =>
    simp only [sumBinom, Nat.zero_add, Nat.one_mul]
    exact hB 0 (Nat.le_refl 0)
  | succ j ih =>
    simp only [sumBinom]
    have h1 := ih (fun k hk => hB k (by omega))
    have h2 := hB (j + 1) (Nat.le_refl _)
    have hmul : (j + 1 + 1) * B = (j + 1) * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem pow_two_le_central_binom (n : Nat) :
    2 ^ (2 * n) ≤ (2 * n + 1) * binom (2 * n) n := by
  rw [← sumBinom_eq_pow_two (2 * n)]
  exact sumBinom_le_mul (2 * n) (2 * n) (binom (2 * n) n) (fun k hk => binom_le_central n k hk)

/-! #### Part 2: Exact `q`-adic Valuation & Kummer-Legendre Bound for `C(2n, n)` -/

private theorem exists_exact_prime_pow_dvd {q : Nat} (hq : IsPrime q) (m : Nat) (hm : 1 ≤ m) :
    ∃ e y, m = q ^ e * y ∧ ¬ q ∣ y := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hqn : q ∣ n
    · rcases hqn with ⟨z, hz⟩
      have hq2 : 2 ≤ q := hq.1
      have hz_pos : 1 ≤ z := by
        by_cases h0 : z = 0; · rw [h0, Nat.mul_zero] at hz; omega
        · omega
      have hz_lt : z < n := by
        have : 2 * z ≤ q * z := Nat.mul_le_mul_right z hq2; omega
      rcases ih z hz_lt hz_pos with ⟨e', w, hw, hnqw⟩
      refine ⟨e' + 1, w, ?_, hnqw⟩
      rw [hz, hw, Nat.pow_succ, Nat.mul_comm (q ^ e') q, Nat.mul_assoc]
    · exact ⟨0, n, by simp, hqn⟩

private theorem not_dvd_mul_of_not_dvd {q a b : Nat} (hq : IsPrime q)
    (hna : ¬ q ∣ a) (hnb : ¬ q ∣ b) : ¬ q ∣ a * b := by
  intro h
  rcases prime_dvd_mul hq h with ha | hb
  · exact hna ha
  · exact hnb hb

private def legendreSum (q n : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => legendreSum q n j + n / q ^ (j + 1)

private theorem div_succ_eq_of_dvd {d m : Nat} (hd : 1 ≤ d) (h : d ∣ m + 1) :
    (m + 1) / d = m / d + 1 := by
  rcases h with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    by_cases h0 : k = 0; · rw [h0, Nat.mul_zero] at hk; omega
    · omega
  have hdiv1 : (m + 1) / d = k := by
    rw [hk, Nat.mul_div_cancel_left k (by omega)]
  have hm_eq : m = d * (k - 1) + (d - 1) := by
    have : d * (k - 1) + d = d * k := by
      calc d * (k - 1) + d = d * (k - 1) + d * 1 := by rw [Nat.mul_one]
        _ = d * (k - 1 + 1) := (Nat.mul_add d (k - 1) 1).symm
        _ = d * k := by congr 1; omega
    omega
  have hdiv2 : m / d = k - 1 := by
    have hstep := congrArg (· / d) hm_eq
    have hzero : (d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [Nat.mul_add_div (by omega), hzero, Nat.add_zero] at hstep
    exact hstep
  omega

private theorem div_succ_eq_of_not_dvd {d m : Nat} (hd : 1 ≤ d) (h : ¬ d ∣ m + 1) :
    (m + 1) / d = m / d := by
  have hmod : (m + 1) % d ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have hlt : (m + 1) % d < d := Nat.mod_lt (m + 1) (by omega)
  have hdiv : d * ((m + 1) / d) + (m + 1) % d = m + 1 := Nat.div_add_mod (m + 1) d
  have hm_eq : m = d * ((m + 1) / d) + ((m + 1) % d - 1) := by omega
  have hstep := congrArg (· / d) hm_eq
  have hzero : ((m + 1) % d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
  rw [Nat.mul_add_div (by omega), hzero, Nat.add_zero] at hstep
  exact hstep.symm

private theorem legendreSum_succ_min {q n e K : Nat} (hq2 : 2 ≤ q)
    (hdvd : q ^ e ∣ n + 1) (hndvd : ¬ q ^ (e + 1) ∣ n + 1) :
    legendreSum q (n + 1) K = legendreSum q n K + min e K := by
  induction K with
  | zero => simp [legendreSum]
  | succ j ih =>
    simp only [legendreSum]
    have hqpos : 1 ≤ q ^ (j + 1) := Nat.one_le_pow (j + 1) q (by omega)
    by_cases hje : j + 1 ≤ e
    · have hpow_dvd : q ^ (j + 1) ∣ q ^ e := by
        refine ⟨q ^ (e - (j + 1)), ?_⟩
        rw [← Nat.pow_add]; congr 1; omega
      have hdj : q ^ (j + 1) ∣ n + 1 := Nat.dvd_trans hpow_dvd hdvd
      rw [div_succ_eq_of_dvd hqpos hdj, ih]
      omega
    · have hnd : ¬ q ^ (j + 1) ∣ n + 1 := by
        intro h
        have hpow_dvd : q ^ (e + 1) ∣ q ^ (j + 1) := by
          refine ⟨q ^ (j + 1 - (e + 1)), ?_⟩
          rw [← Nat.pow_add]; congr 1; omega
        exact hndvd (Nat.dvd_trans hpow_dvd h)
      rw [div_succ_eq_of_not_dvd hqpos hnd, ih]
      omega

private theorem legendreSum_zero (q K : Nat) : legendreSum q 0 K = 0 := by
  induction K with
  | zero => rfl
  | succ j ih => simp [legendreSum, ih]

private theorem fact_eq_pow_legendreSum {q : Nat} (hq : IsPrime q) (n K : Nat)
    (hn : n < q ^ (K + 1)) :
    ∃ y, fact n = q ^ legendreSum q n K * y ∧ ¬ q ∣ y := by
  induction n with
  | zero =>
    refine ⟨1, by rw [legendreSum_zero]; simp [fact],
      fun h => by have := Nat.le_of_dvd (by decide) h; have := hq.1; omega⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨y1, hy1, hnqy1⟩
    rcases exists_exact_prime_pow_dvd hq (m + 1) (by omega) with ⟨e, y2, hy2, hnqy2⟩
    have hq2 : 2 ≤ q := hq.1
    have hndvd : ¬ q ^ (e + 1) ∣ m + 1 := by
      intro h
      rcases h with ⟨w, hw⟩
      rw [hy2, Nat.pow_succ, Nat.mul_assoc] at hw
      have hpos : 0 < q ^ e := Nat.one_le_pow e q (by omega)
      have hy2_eq : y2 = q * w := Nat.eq_of_mul_eq_mul_left hpos hw
      exact hnqy2 ⟨w, hy2_eq⟩
    have heK : e ≤ K := by
      by_cases hgt : K + 1 ≤ e
      · have hle : q ^ (K + 1) ≤ q ^ e := Nat.pow_le_pow_right (by omega) hgt
        have hy2_pos : 1 ≤ y2 := by
          by_cases h0 : y2 = 0; · rw [h0, Nat.mul_zero] at hy2; omega
          · omega
        have hqe_le : q ^ e ≤ m + 1 := by
          have : q ^ e * 1 ≤ q ^ e * y2 := Nat.mul_le_mul_left _ hy2_pos
          omega
        omega
      · omega
    have hleg : legendreSum q (m + 1) K = legendreSum q m K + e := by
      have h := legendreSum_succ_min (n := m) (K := K) hq2 ⟨y2, hy2⟩ hndvd
      have hmin : min e K = e := by omega
      rwa [hmin] at h
    refine ⟨y2 * y1, ?_, not_dvd_mul_of_not_dvd hq hnqy2 hnqy1⟩
    simp only [fact]
    rw [hleg, Nat.pow_add, hy2, hy1]
    calc q ^ e * y2 * (q ^ legendreSum q m K * y1)
        = q ^ e * (y2 * q ^ legendreSum q m K) * y1 := by
            rw [Nat.mul_assoc (q ^ e), Nat.mul_assoc (q ^ e), ← Nat.mul_assoc y2]
      _ = q ^ e * (q ^ legendreSum q m K * y2) * y1 := by
            rw [Nat.mul_comm y2 (q ^ legendreSum q m K)]
      _ = q ^ legendreSum q m K * q ^ e * (y2 * y1) := by
            rw [← Nat.mul_assoc (q ^ e), Nat.mul_comm (q ^ e) (q ^ legendreSum q m K), Nat.mul_assoc]

private theorem two_mul_div_le (n d : Nat) : (2 * n) / d ≤ 2 * (n / d) + 1 := by
  by_cases hd0 : d = 0
  · simp [hd0]
  · have h1 := Nat.div_add_mod n d
    have hlt1 : n % d < d := Nat.mod_lt n (by omega)
    have hbound : 2 * n < d * (2 * (n / d) + 2) := by
      have : d * (2 * (n / d) + 2) = 2 * (d * (n / d)) + 2 * d := by
        rw [Nat.mul_add, Nat.mul_comm d (2 * (n / d)), Nat.mul_assoc 2, Nat.mul_comm (n / d) d, Nat.mul_comm d 2]
      omega
    have hdiv_lt : (2 * n) / d < 2 * (n / d) + 2 := Nat.div_lt_of_lt_mul hbound
    omega

private theorem legendreSum_two_mul_le (q n K : Nat) :
    legendreSum q (2 * n) K ≤ 2 * legendreSum q n K + K := by
  induction K with
  | zero => simp [legendreSum]
  | succ j ih =>
    simp only [legendreSum]
    have hstep := two_mul_div_le n (q ^ (j + 1))
    omega

/-- Self-contained Kummer/Legendre prime-power bound on central binomial coefficients:
for EVERY prime `q`, `n ≥ 1`, `e ≥ 1`, if `q ^ e ∣ C(2n, n)`, then `q ^ e ≤ 2 * n`. -/
private theorem prime_pow_dvd_central_binom_le {q n e : Nat} (hq : IsPrime q)
    (hn : 1 ≤ n) (_he : 1 ≤ e) (hdvd : q ^ e ∣ binom (2 * n) n) : q ^ e ≤ 2 * n := by
  have hq2 : 2 ≤ q := hq.1
  rcases exists_max_pow_le_ap hq2 (by omega : 1 ≤ 2 * n) with ⟨K, hK_le, hK_gt⟩
  rcases fact_eq_pow_legendreSum hq (2 * n) K hK_gt with ⟨y2, hy2, hnqy2⟩
  rcases fact_eq_pow_legendreSum hq n K (by omega) with ⟨y1, hy1, hnqy1⟩
  rcases hdvd with ⟨w, hw⟩
  have hfb := fact_mul_binom (2 * n) n (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub, hy1, hy2, hw] at hfb
  have hpow_dvd : q ^ (2 * legendreSum q n K + e) ∣ q ^ legendreSum q (2 * n) K * y2 := by
    refine ⟨y1 * y1 * w, ?_⟩
    rw [← hfb]
    have h2L : q ^ (2 * legendreSum q n K + e) = q ^ legendreSum q n K * q ^ legendreSum q n K * q ^ e := by
      rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]
    rw [h2L]
    calc q ^ legendreSum q n K * y1 * (q ^ legendreSum q n K * y1) * (q ^ e * w)
        = (q ^ legendreSum q n K * q ^ legendreSum q n K * (y1 * y1)) * (q ^ e * w) := by
            congr 1
            calc q ^ legendreSum q n K * y1 * (q ^ legendreSum q n K * y1)
                = q ^ legendreSum q n K * (y1 * q ^ legendreSum q n K) * y1 := by
                    rw [Nat.mul_assoc (q ^ legendreSum q n K), Nat.mul_assoc (q ^ legendreSum q n K), ← Nat.mul_assoc y1]
              _ = q ^ legendreSum q n K * (q ^ legendreSum q n K * y1) * y1 := by
                    rw [Nat.mul_comm y1 (q ^ legendreSum q n K)]
              _ = q ^ legendreSum q n K * q ^ legendreSum q n K * (y1 * y1) := by
                    rw [← Nat.mul_assoc (q ^ legendreSum q n K), Nat.mul_assoc]
      _ = q ^ legendreSum q n K * q ^ legendreSum q n K * q ^ e * (y1 * y1 * w) := by
            rw [← Nat.mul_assoc, Nat.mul_assoc (q ^ legendreSum q n K * q ^ legendreSum q n K) (y1 * y1) (q ^ e),
                Nat.mul_comm (y1 * y1) (q ^ e), ← Nat.mul_assoc (q ^ legendreSum q n K * q ^ legendreSum q n K) (q ^ e) (y1 * y1),
                Nat.mul_assoc]
  have he_le_diff : 2 * legendreSum q n K + e ≤ legendreSum q (2 * n) K := by
    by_cases hlt : legendreSum q (2 * n) K < 2 * legendreSum q n K + e
    · exfalso
      rcases hpow_dvd with ⟨z, hz⟩
      have hsplit : q ^ (2 * legendreSum q n K + e) =
          q ^ legendreSum q (2 * n) K * q ^ (2 * legendreSum q n K + e - legendreSum q (2 * n) K) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hsplit, Nat.mul_assoc] at hz
      have hpos : 0 < q ^ legendreSum q (2 * n) K := Nat.one_le_pow _ q (by omega)
      have hy2_eq : y2 = q ^ (2 * legendreSum q n K + e - legendreSum q (2 * n) K) * z :=
        Nat.eq_of_mul_eq_mul_left hpos hz
      have hqdvd_pow : q ∣ q ^ (2 * legendreSum q n K + e - legendreSum q (2 * n) K) := by
        have hpos_exp : 1 ≤ 2 * legendreSum q n K + e - legendreSum q (2 * n) K := by omega
        have heq_exp : 2 * legendreSum q n K + e - legendreSum q (2 * n) K =
            (2 * legendreSum q n K + e - legendreSum q (2 * n) K - 1) + 1 := by omega
        rw [heq_exp, Nat.pow_succ, Nat.mul_comm]
        exact Nat.dvd_mul_right q _
      exact hnqy2 (hy2_eq ▸ Nat.dvd_mul_right_of_dvd hqdvd_pow z)
    · omega
  have hleg_le := legendreSum_two_mul_le q n K
  have heK : e ≤ K := by omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) heK) hK_le

/-- Helper: if `1 ≤ m` and every prime power `q^e ∣ m` divides `A`, then `m ∣ A`. -/
private theorem dvd_of_pp_dvd_ap {m A : Nat} (hm : 1 ≤ m)
    (h : ∀ q e, IsPrime q → 1 ≤ e → q ^ e ∣ m → q ^ e ∣ A) : m ∣ A := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact Nat.one_dvd A
    · have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd hn2 with ⟨q, hq, hqdvd⟩
      rcases exists_exact_prime_pow_dvd hq n (by omega) with ⟨e, m', hn_eq, hnqm'⟩
      have he1 : 1 ≤ e := by
        by_cases h0 : e = 0
        · rw [h0, Nat.pow_zero, Nat.one_mul] at hn_eq; exact absurd (hn_eq ▸ hqdvd) hnqm'
        · omega
      have hqe_dvd_A : q ^ e ∣ A := h q e hq he1 ⟨m', hn_eq⟩
      have hm'_pos : 1 ≤ m' := by
        by_cases h0 : m' = 0; · rw [h0, Nat.mul_zero] at hn_eq; omega
        · omega
      have hm'_lt : m' < n := by
        have hqe2 : 2 ≤ q ^ e := by
          calc 2 ≤ q := hq.1
            _ = q ^ 1 := (Nat.pow_one q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right (by have := hq.1; omega) he1
        have : 2 * m' ≤ q ^ e * m' := Nat.mul_le_mul_right m' hqe2; omega
      have hm'_dvd_A : m' ∣ A :=
        ih m' hm'_lt hm'_pos (fun q' e' hq' he' hd' =>
          h q' e' hq' he' (Nat.dvd_trans hd' ⟨q ^ e, by rw [Nat.mul_comm]; exact hn_eq⟩))
      have hcop : Nat.Coprime (q ^ e) m' := by
        have hqm' : Nat.gcd q m' = 1 := by
          rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hq hnqm'
        have hpow : ∀ t, Nat.gcd (q ^ t) m' = 1 := by
          intro t; induction t with
          | zero => simp
          | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj hqm'
        exact hpow e
      rw [hn_eq]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hqe_dvd_A hm'_dvd_A

/-! #### Part 3: Theorems 91–92 — Universal All-Exponent Prime-Power Resolution (`4 * p^(m-1) ≤ 9 * 2^(p-1)`) -/

/-- **Theorem 91 (Universal All-Exponent Exponential Resolution for Odd Prime Powers `u = p^m`)**:
For **EVERY** odd prime `p ≥ 3` and **EVERY** exponent `m ≥ 1` satisfying
`4 * p ^ (m - 1) ≤ 9 * 2 ^ (p - 1)` (in particular, EVERY `(p, m)` with `p ^ (m - 1) ≤ 2 ^ p`,
simultaneously resolving ALL sufficiently large primes `p` for EVERY exponent `m ∈ ℕ` to `∞`!),
`InCleanClosure (p ^ m)` equals the entire unit group `(ℤ/p^mℤ)ˣ`! -/
theorem inCleanClosure_full_of_prime_pow_exp_bound {p m : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hm1 : 1 ≤ m)
    (hexp : 4 * p ^ (m - 1) ≤ 9 * 2 ^ (p - 1)) :
    ∀ x, 1 ≤ x → x < p ^ m → Nat.gcd x (p ^ m) = 1 → InCleanClosure (p ^ m) x := by
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    intro x hx1 hxu hxcop
    rw [Nat.pow_one] at hxu hxcop ⊢
    exact inCleanClosure_full_of_prime hp (by have := hp.1; omega) hx1 hxu
  · have hm2 : 2 ≤ m := by omega
    have hp3 : 3 ≤ p := by have := hp.1; omega
    intro x
    induction x using Nat.strongRecOn with
    | ind r ih =>
      intro hr1 hru hr_cop
      by_cases hin : InCleanClosure (p ^ m) r
      · exact hin
      · exfalso
        have hmin : ∀ y, 1 ≤ y → y < r → Nat.gcd y (p ^ m) = 1 → InCleanClosure (p ^ m) y :=
          fun y hy1 hyr hyc => ih y hyr hy1 (Nat.lt_trans hyr hru) hyc
        rcases inCleanClosure_prime_pow_obstruction hp hp_odd hm2 hr1 hru hr_cop hin hmin with
          ⟨k, v, a1, hk1, ha1_pos, ha1_3, hpkr, hp_dvd, h2v_ge, h2v_dvd, hall_pp⟩
        -- Central binomial C(p - 1, (p - 1) / 2) divides a1!
        let n := (p - 1) / 2
        have h2n : 2 * n = p - 1 := by omega
        have hn1 : 1 ≤ n := by omega
        let C := binom (2 * n) n
        have hC_pos : 1 ≤ C := binom_pos (by omega)
        have hC_dvd_a1 : C ∣ a1 := by
          apply dvd_of_pp_dvd_ap hC_pos
          intro q e hq he1 hqe_dvd
          have hqe_le : q ^ e ≤ 2 * n := prime_pow_dvd_central_binom_le hq hn1 he1 hqe_dvd
          have hq_le_qe : q ≤ q ^ e := by
            calc q = q ^ 1 := (Nat.pow_one q).symm
              _ ≤ q ^ e := Nat.pow_le_pow_right (by have := hq.1; omega) he1
          have h3pk : 3 * p ≤ 3 * p * k := Nat.le_mul_of_pos_right (3 * p) hk1
          exact hall_pp q e hq (by omega) he1 (by omega)
        have hcop_p_C : Nat.Coprime p C := by
          rw [Nat.Coprime, Nat.gcd_comm]
          exact gcd_prime_eq_one_of_not_dvd hp (fun h => by
            have hle : p ^ 1 ≤ 2 * n := prime_pow_dvd_central_binom_le hp hn1 (by decide) (by rw [Nat.pow_one]; exact h)
            rw [Nat.pow_one] at hle; omega)
        have hpC_dvd : p * C ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_p_C hp_dvd hC_dvd_a1
        have hpC_le_a1 : p * C ≤ a1 := Nat.le_of_dvd ha1_pos hpC_dvd
        have h2p1_le : 2 ^ (p - 1) ≤ p * C := by
          have h := pow_two_le_central_binom n
          have h2n1 : 2 * n + 1 = p := by omega
          rw [h2n1] at h
          rw [← h2n]
          exact h
        have ha1_ge : 2 ^ (p - 1) ≤ a1 := Nat.le_trans h2p1_le hpC_le_a1
        -- Now 3 * p * r ≤ 3 * p^m + r < 4 * p^m, while 3 * p * r ≥ 9 * p * a1 ≥ 9 * p * 2^(p-1)!
        have h3pr_le : 3 * p * r ≤ 3 * p ^ m + r := by
          have hk1_le : 1 * (p * r) ≤ k * (p * r) := Nat.mul_le_mul_right (p * r) hk1
          have hpr_le : p * r ≤ p ^ m + a1 := by
            have : k * (p * r) = p * k * r := by rw [← Nat.mul_assoc, Nat.mul_comm k p]
            omega
          have h3eq : 3 * (p * r) = 3 * p * r := (Nat.mul_assoc 3 p r).symm
          omega
        have h9p : 9 * p * 2 ^ (p - 1) ≤ 3 * p * r := by
          have h1 : 3 * p * (3 * a1) ≤ 3 * p * r := Nat.mul_le_mul_left (3 * p) ha1_3
          have h2 : 3 * p * (3 * a1) = 9 * p * a1 := by
            rw [← Nat.mul_assoc, Nat.mul_comm (3 * p) 3, ← Nat.mul_assoc]
          have h3 : 9 * p * 2 ^ (p - 1) ≤ 9 * p * a1 := Nat.mul_le_mul_left (9 * p) ha1_ge
          omega
        have hlt_4pm : 3 * p * r < 4 * p ^ m := by omega
        have hpm_eq : p ^ m = p * p ^ (m - 1) := by
          have hm_sub : m = (m - 1) + 1 := by omega
          calc p ^ m = p ^ ((m - 1) + 1) := by rw [← hm_sub]
            _ = p ^ (m - 1) * p := Nat.pow_succ p (m - 1)
            _ = p * p ^ (m - 1) := Nat.mul_comm _ _
        have h9_gt : 9 * p * 2 ^ (p - 1) < 4 * p * p ^ (m - 1) := by
          rw [hpm_eq] at hlt_4pm
          have h4eq : 4 * (p * p ^ (m - 1)) = 4 * p * p ^ (m - 1) := (Nat.mul_assoc 4 p _).symm
          omega
        have h4le : 4 * p * p ^ (m - 1) ≤ 9 * p * 2 ^ (p - 1) := by
          calc 4 * p * p ^ (m - 1) = p * (4 * p ^ (m - 1)) := by
                rw [Nat.mul_comm 4 p, Nat.mul_assoc]
            _ ≤ p * (9 * 2 ^ (p - 1)) := Nat.mul_le_mul_left p hexp
            _ = 9 * p * 2 ^ (p - 1) := by rw [← Nat.mul_assoc, Nat.mul_comm p 9]
        omega

/-- **Theorem 92 (End-to-End Divisibility Resolution for ALL Odd Prime Powers `u = p^m` with `4 * p^(m-1) ≤ 9 * 2^(p-1)`)**:
Whenever `q` is a valid period of `T(·, n)` (`3 ∣ 2n - 1`) with `q / 2 = p ^ m` (`p ≥ 3` odd prime,
`m ≥ 1`, `4 * p ^ (m - 1) ≤ 9 * 2 ^ (p - 1)`), EVERY prime `r ∣ (2n - 1)` with `r ≤ 2 * q` divides `q`! -/
theorem divisibility_of_prime_pow_exp_bound_half_period (n q p m : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hm1 : 1 ≤ m)
    (hexp : 4 * p ^ (m - 1) ≤ 9 * 2 ^ (p - 1)) (hq_half : q / 2 = p ^ m) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_prime_pow_exp_bound hp hp_odd hm1 hexp a ha1 hau hcop)

/-! #### Part 4: Theorems 93–94 — Complete Unconditional Resolution of ALL Odd Prime Sixth Powers `u = p^6` -/

/-- **Theorem 93 (Complete Unconditional Resolution of ALL Odd Prime Sixth Powers `u = p^6`)**:
For EVERY odd prime `p ≥ 3` (to `∞`), `InCleanClosure (p ^ 6)` equals the entire unit group
`(ℤ/p^6ℤ)ˣ`! (6th complete infinite family: `p, p^2, p^3, p^4, p^5, p^6`!) -/
theorem inCleanClosure_full_of_prime_pow_six {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    ∀ x, 1 ≤ x → x < p ^ 6 → Nat.gcd x (p ^ 6) = 1 → InCleanClosure (p ^ 6) x := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hprime3 : IsPrime 3 := ⟨by decide, fun d hd => by
    have hle := Nat.le_of_dvd (by decide) hd
    match d with
    | 0 => rcases hd with ⟨k, hk⟩; simp at hk
    | 1 => left; rfl
    | 2 => rcases hd with ⟨k, hk⟩; omega
    | 3 => right; rfl
    | _ + 4 => omega⟩
  have hprime5 : IsPrime 5 := ⟨by decide, fun d hd => by
    have hle := Nat.le_of_dvd (by decide) hd
    match d with
    | 0 => rcases hd with ⟨k, hk⟩; simp at hk
    | 1 => left; rfl
    | 2 | 3 | 4 => rcases hd with ⟨k, hk⟩; omega
    | 5 => right; rfl
    | _ + 6 => omega⟩
  have hprime7 : IsPrime 7 := ⟨by decide, fun d hd => by
    have hle := Nat.le_of_dvd (by decide) hd
    match d with
    | 0 => rcases hd with ⟨k, hk⟩; simp at hk
    | 1 => left; rfl
    | 2 | 3 | 4 | 5 | 6 => rcases hd with ⟨k, hk⟩; omega
    | 7 => right; rfl
    | _ + 8 => omega⟩
  intro x
  induction x using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hru hr_cop
    by_cases hin : InCleanClosure (p ^ 6) r
    · exact hin
    · exfalso
      have hmin : ∀ y, 1 ≤ y → y < r → Nat.gcd y (p ^ 6) = 1 → InCleanClosure (p ^ 6) y :=
        fun y hy1 hyr hyc => ih y hyr hy1 (Nat.lt_trans hyr hru) hyc
      rcases inCleanClosure_prime_pow_obstruction hp hp_odd (by decide : 2 ≤ 6)
        hr1 hru hr_cop hin hmin with
        ⟨k, v, a1, hk1, ha1_pos, ha1_3, hpkr, hp_dvd, h2v_ge, h2v_dvd, hall_pp⟩
      have h3pr_le : 3 * p * r ≤ 3 * p ^ 6 + r := by
        have hk1_le : 1 * (p * r) ≤ k * (p * r) := Nat.mul_le_mul_right (p * r) hk1
        have hpr_le : p * r ≤ p ^ 6 + a1 := by
          have : k * (p * r) = p * k * r := by rw [← Nat.mul_assoc, Nat.mul_comm k p]
          omega
        have h3eq : 3 * (p * r) = 3 * p * r := (Nat.mul_assoc 3 p r).symm
        omega
      have hcop_pow : ∀ a b t, 1 ≤ a → Nat.gcd a b = 1 → Nat.Coprime a (b ^ t) := by
        intro a b t ha1 hab
        induction t with
        | zero => simp [Nat.Coprime]
        | succ j ihj =>
          rw [Nat.Coprime, Nat.pow_succ, Nat.gcd_comm]
          exact gcd_mul_eq_one ha1 (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact hab)
      have hcop_p_2v : Nat.Coprime p (2 ^ v) :=
        hcop_pow p 2 v (by omega) (by rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega))
      have hp_2v_dvd : p * 2 ^ v ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_p_2v hp_dvd h2v_dvd
      by_cases hp_eq3 : p = 3
      · subst hp_eq3
        -- u = 3^6 = 729: 24 ∣ a1, 8*r ≤ 2187 => r ≤ 273, a1 ∈ {24, 48, 72}; only prime r is 251, killed by 251 + 729 = 980 = 20 * 49!
        have h729 : 3 ^ 6 = 729 := by decide
        rw [h729] at h3pr_le
        have h8_le : 8 ≤ 2 ^ v := by omega
        have ha1_ge24 : 24 ≤ a1 := by
          have h1 : 3 * 8 ≤ 3 * 2 ^ v := Nat.mul_le_mul_left 3 h8_le
          have h2 : 3 * 2 ^ v ≤ a1 := Nat.le_of_dvd ha1_pos hp_2v_dvd
          omega
        have hr_le273 : r ≤ 273 := by omega
        have ha1_le91 : a1 ≤ 91 := by omega
        have h24_dvd : 24 ∣ a1 := by
          have h8_dvd : 8 ∣ 2 ^ v := by
            by_cases h0 : v = 0; · rw [h0] at h8_le; omega
            · by_cases h1 : v = 1; · rw [h1] at h8_le; omega
              · by_cases h2 : v = 2; · rw [h2] at h8_le; omega
                · refine ⟨2 ^ (v - 3), ?_⟩
                  have : 8 = 2 ^ 3 := by decide
                  rw [this, ← Nat.pow_add]; congr 1; omega
          exact Nat.dvd_trans (Nat.mul_dvd_mul_left 3 h8_dvd) hp_2v_dvd
        have hr_prime : IsPrime r :=
          inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hin hmin
        have ha1_cases : a1 = 24 ∨ a1 = 48 ∨ a1 = 72 := by rcases h24_dvd with ⟨w, hw⟩; omega
        have hk_le3 : k ≤ 3 := by
          by_cases hk4 : 4 ≤ k
          · have : 3 * 4 * 72 ≤ 3 * k * r := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk4) (by omega)
            omega
          · omega
        have hpkr' : 3 * (k * r) = 729 + a1 := by rw [← Nat.mul_assoc, hpkr, h729]
        rcases ha1_cases with ha1_eq | ha1_eq | ha1_eq
        · have hkr251 : k * r = 251 := by omega
          have hr_eq251 : r = 251 := by
            by_cases hk1' : k = 1; · rw [hk1', Nat.one_mul] at hkr251; exact hkr251
            · by_cases hk2' : k = 2; · rw [hk2'] at hkr251; omega
              · have hk3' : k = 3 := by omega
                rw [hk3'] at hkr251; omega
          have hnot_sm1 := (not_r_smooth_of_least_missing_shift (by omega) hr1 hru hr_cop hin hmin).1 1 (by decide) (by decide)
          apply hnot_sm1
          intro q hq hqd
          rw [hr_eq251, h729] at hqd; rw [hr_eq251]
          have h980 : 251 + 1 * 729 = 20 * 49 := by decide
          rw [h980] at hqd
          rcases prime_dvd_mul hq hqd with hq20 | hq49
          · have := Nat.le_of_dvd (by decide) hq20; omega
          · have := Nat.le_of_dvd (by decide) hq49; omega
        · have hkr259 : k * r = 259 := by omega
          have hr_eq259 : r = 259 := by
            by_cases hk1' : k = 1; · rw [hk1', Nat.one_mul] at hkr259; exact hkr259
            · have : 2 * 144 ≤ k * r := Nat.mul_le_mul (by omega) (by omega); omega
          rw [hr_eq259] at hr_prime
          rcases hr_prime.2 7 ⟨37, by decide⟩ with h1 | h2 <;> omega
        · have hkr267 : k * r = 267 := by omega
          have hr_eq267 : r = 267 := by
            by_cases hk1' : k = 1; · rw [hk1', Nat.one_mul] at hkr267; exact hkr267
            · have : 2 * 216 ≤ k * r := Nat.mul_le_mul (by omega) (by omega); omega
          rw [hr_eq267] at hr_prime
          rcases hr_prime.2 3 ⟨89, by decide⟩ with h1 | h2 <;> omega
      · by_cases hp_eq5 : p = 5
        · subst hp_eq5
          -- u = 5^6 = 15625: 720 ∣ a1 => r ≥ 2160, 14*r ≤ 46875 => r ≤ 3348, a1 = 720 => k*r = 3269 = 7 * 467 (not prime!)
          have h15625 : 5 ^ 6 = 15625 := by decide
          rw [h15625] at h3pr_le
          have h16_le : 16 ≤ 2 ^ v := by
            have h14 : 14 ≤ 2 ^ v := by omega
            by_cases h0 : v = 0; · rw [h0] at h14; omega
            · by_cases h1 : v = 1; · rw [h1] at h14; omega
              · by_cases h2 : v = 2; · rw [h2] at h14; omega
                · by_cases h3 : v = 3; · rw [h3] at h14; omega
                  · calc 16 = 2 ^ 4 := by decide
                      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
          have h16_dvd : 16 ∣ 2 ^ v := by
            by_cases h0 : v = 0; · rw [h0] at h16_le; omega
            · by_cases h1 : v = 1; · rw [h1] at h16_le; omega
              · by_cases h2 : v = 2; · rw [h2] at h16_le; omega
                · by_cases h3 : v = 3; · rw [h3] at h16_le; omega
                  · refine ⟨2 ^ (v - 4), ?_⟩
                    have : 16 = 2 ^ 4 := by decide
                    rw [this, ← Nat.pow_add]; congr 1; omega
          have h9_dvd : 9 ∣ a1 := hall_pp 3 2 hprime3 (by decide) (by decide) (by
            have : 15 ≤ 3 * 5 * k := Nat.le_mul_of_pos_right 15 hk1; omega)
          have h80_dvd : 80 ∣ a1 := Nat.dvd_trans (Nat.mul_dvd_mul_left 5 h16_dvd) hp_2v_dvd
          have h720_dvd : 720 ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 80 9) h80_dvd h9_dvd
          have ha1_ge720 : 720 ≤ a1 := Nat.le_of_dvd ha1_pos h720_dvd
          have hr_le3348 : r ≤ 3348 := by omega
          have ha1_eq720 : a1 = 720 := by rcases h720_dvd with ⟨w, hw⟩; omega
          have hpkr' : 5 * (k * r) = 15625 + 720 := by rw [← Nat.mul_assoc, hpkr, h15625, ha1_eq720]
          have hkr3269 : k * r = 3269 := by omega
          have hr_eq3269 : r = 3269 := by
            by_cases hk1' : k = 1; · rw [hk1', Nat.one_mul] at hkr3269; exact hkr3269
            · have : 2 * 2160 ≤ k * r := Nat.mul_le_mul (by omega) (by omega); omega
          have hr_prime : IsPrime r :=
            inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hin hmin
          rw [hr_eq3269] at hr_prime
          rcases hr_prime.2 7 ⟨467, by decide⟩ with h1 | h2 <;> omega
        · by_cases hp_eq7 : p = 7
          · subst hp_eq7
            -- u = 7^6 = 117649: 7 * 32 * 9 * 5 = 10080 ∣ a1 => r ≥ 30240 => 20 * 30240 = 604800 > 3 * 117649!
            have h117649 : 7 ^ 6 = 117649 := by
              have h7_3 : 7 ^ 3 = 343 := by decide
              calc 7 ^ 6 = 7 ^ (3 + 3) := rfl
                _ = 7 ^ 3 * 7 ^ 3 := Nat.pow_add 7 3 3
                _ = 343 * 343 := by rw [h7_3]
                _ = 117649 := by omega
            rw [h117649] at h3pr_le
            have h32_le : 32 ≤ 2 ^ v := by
              have h20 : 20 ≤ 2 ^ v := by omega
              by_cases h0 : v = 0; · rw [h0] at h20; omega
              · by_cases h1 : v = 1; · rw [h1] at h20; omega
                · by_cases h2 : v = 2; · rw [h2] at h20; omega
                  · by_cases h3 : v = 3; · rw [h3] at h20; omega
                    · by_cases h4 : v = 4; · rw [h4] at h20; omega
                      · calc 32 = 2 ^ 5 := by decide
                          _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
            have h9_dvd : 9 ∣ a1 := hall_pp 3 2 hprime3 (by decide) (by decide) (by
              have : 21 ≤ 3 * 7 * k := Nat.le_mul_of_pos_right 21 hk1; omega)
            have h5_dvd : 5 ∣ a1 := hall_pp 5 1 hprime5 (by decide) (by decide) (by
              have : 21 ≤ 3 * 7 * k := Nat.le_mul_of_pos_right 21 hk1; omega)
            have hcop1 : Nat.Coprime (7 * 2 ^ v) 9 :=
              hcop_pow (7 * 2 ^ v) 3 2 (Nat.mul_pos (by omega) Nat.one_le_two_pow)
                (gcd_mul_eq_one (by omega) (by decide) (by rw [Nat.gcd_comm]; exact hcop_pow 3 2 v (by omega) (by decide)))
            have h1_dvd : 7 * 2 ^ v * 9 ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 hp_2v_dvd h9_dvd
            have hcop2 : Nat.Coprime (7 * 2 ^ v * 9) 5 :=
              gcd_mul_eq_one (by omega)
                (gcd_mul_eq_one (by omega) (by decide) (by rw [Nat.gcd_comm]; exact hcop_pow 5 2 v (by omega) (by decide)))
                (by decide)
            have hprod_dvd : 7 * 2 ^ v * 9 * 5 ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 h1_dvd h5_dvd
            have ha1_ge : 10080 ≤ a1 := by
              have h1 : 7 * 32 * 9 * 5 ≤ 7 * 2 ^ v * 9 * 5 :=
                Nat.mul_le_mul_right 5 (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left 7 h32_le))
              have h2 : 7 * 2 ^ v * 9 * 5 ≤ a1 := Nat.le_of_dvd ha1_pos hprod_dvd
              exact Nat.le_trans (by omega) (Nat.le_trans h1 h2)
            clear hru hpkr hr_cop hin hmin hall_pp
            omega
          · -- p ≥ 11: 3, 5, 7 < p! Combine p * 2^v * 3^e3 * 5^e5 * 7^e7 ∣ a1!
            have hp11 : 11 ≤ p := by
              by_cases h4 : p = 4; · subst h4; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
              · by_cases h6 : p = 6; · subst h6; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
                · by_cases h8 : p = 8; · subst h8; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
                  · by_cases h9 : p = 9; · subst h9; rcases hp.2 3 (by decide) with h1 | h2 <;> omega
                    · by_cases h10 : p = 10; · subst h10; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
                      · omega
            have hB_pos : 1 ≤ 3 * p * k - 2 := by
              have : 33 ≤ 3 * p * k := by
                calc 33 = 3 * 11 * 1 := by decide
                  _ ≤ 3 * p * k := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hp11) hk1
              omega
            rcases exists_max_pow_le_ap (by decide : 2 ≤ 3) hB_pos with ⟨e3, he3_le, he3_gt⟩
            rcases exists_max_pow_le_ap (by decide : 2 ≤ 5) hB_pos with ⟨e5, he5_le, he5_gt⟩
            rcases exists_max_pow_le_ap (by decide : 2 ≤ 7) hB_pos with ⟨e7, he7_le, he7_gt⟩
            have h3p_le : 3 * p ≤ 3 * p * k := Nat.le_mul_of_pos_right (3 * p) hk1
            have he3_ge_p : p ≤ 3 ^ e3 := by have : 3 ^ (e3 + 1) = 3 ^ e3 * 3 := Nat.pow_succ 3 e3; omega
            have h2_5e_ge_p : p ≤ 2 * 5 ^ e5 := by have : 5 ^ (e5 + 1) = 5 ^ e5 * 5 := Nat.pow_succ 5 e5; omega
            have h3_7e_ge_p : p ≤ 3 * 7 ^ e7 := by have : 7 ^ (e7 + 1) = 7 ^ e7 * 7 := Nat.pow_succ 7 e7; omega
            have he3_pos : 1 ≤ e3 := by
              by_cases h0 : e3 = 0; · rw [h0, Nat.pow_zero] at he3_ge_p; omega
              · omega
            have he5_pos : 1 ≤ e5 := by
              by_cases h0 : e5 = 0; · rw [h0, Nat.pow_zero] at h2_5e_ge_p; omega
              · omega
            have he7_pos : 1 ≤ e7 := by
              by_cases h0 : e7 = 0; · rw [h0, Nat.pow_zero] at h3_7e_ge_p; omega
              · omega
            have h3e_dvd : 3 ^ e3 ∣ a1 := hall_pp 3 e3 hprime3 (by omega) he3_pos he3_le
            have h5e_dvd : 5 ^ e5 ∣ a1 := hall_pp 5 e5 hprime5 (by omega) he5_pos he5_le
            have h7e_dvd : 7 ^ e7 ∣ a1 := hall_pp 7 e7 hprime7 (by omega) he7_pos he7_le
            have hp3' : Nat.gcd p 3 = 1 := by rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
            have hp5' : Nat.gcd p 5 = 1 := by rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
            have hp7' : Nat.gcd p 7 = 1 := by rw [Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
            have h2v3 : Nat.gcd (2 ^ v) 3 = 1 := by rw [Nat.gcd_comm]; exact hcop_pow 3 2 v (by omega) (by decide)
            have h2v5 : Nat.gcd (2 ^ v) 5 = 1 := by rw [Nat.gcd_comm]; exact hcop_pow 5 2 v (by omega) (by decide)
            have h2v7 : Nat.gcd (2 ^ v) 7 = 1 := by rw [Nat.gcd_comm]; exact hcop_pow 7 2 v (by omega) (by decide)
            have h3e5 : Nat.gcd (3 ^ e3) 5 = 1 := by rw [Nat.gcd_comm]; exact hcop_pow 5 3 e3 (by omega) (by decide)
            have h3e7 : Nat.gcd (3 ^ e3) 7 = 1 := by rw [Nat.gcd_comm]; exact hcop_pow 7 3 e3 (by omega) (by decide)
            have h5e7 : Nat.gcd (5 ^ e5) 7 = 1 := by rw [Nat.gcd_comm]; exact hcop_pow 7 5 e5 (by omega) (by decide)
            have hcop1 : Nat.Coprime (p * 2 ^ v) (3 ^ e3) :=
              hcop_pow (p * 2 ^ v) 3 e3 (Nat.mul_pos (by omega) Nat.one_le_two_pow) (gcd_mul_eq_one (by omega) hp3' h2v3)
            have hp2v3e : p * 2 ^ v * 3 ^ e3 ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 hp_2v_dvd h3e_dvd
            have hcop2 : Nat.Coprime (p * 2 ^ v * 3 ^ e3) (5 ^ e5) :=
              hcop_pow _ 5 e5 (Nat.mul_pos (Nat.mul_pos (by omega) Nat.one_le_two_pow) (Nat.one_le_pow e3 3 (by omega)))
                (gcd_mul_eq_one (by omega) (gcd_mul_eq_one (by omega) hp5' h2v5) h3e5)
            have hp2v3e5e : p * 2 ^ v * 3 ^ e3 * 5 ^ e5 ∣ a1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 hp2v3e h5e_dvd
            have hcop3 : Nat.Coprime (p * 2 ^ v * 3 ^ e3 * 5 ^ e5) (7 ^ e7) :=
              hcop_pow _ 7 e7
                (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) Nat.one_le_two_pow) (Nat.one_le_pow e3 3 (by omega))) (Nat.one_le_pow e5 5 (by omega)))
                (gcd_mul_eq_one (by omega) (gcd_mul_eq_one (by omega) (gcd_mul_eq_one (by omega) hp7' h2v7) h3e7) h5e7)
            have hprod_dvd : p * 2 ^ v * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 ∣ a1 :=
              Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop3 hp2v3e5e h7e_dvd
            have h3_2v : 8 * p ≤ 3 * 2 ^ v := by omega
            have h18_a1 : 8 * p ^ 5 ≤ 18 * a1 := by
              have ha1_ge_prod : p * 2 ^ v * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 ≤ a1 := Nat.le_of_dvd ha1_pos hprod_dvd
              have h18_eq : 18 * (p * 2 ^ v * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) =
                  p * (3 * 2 ^ v) * 3 ^ e3 * (2 * 5 ^ e5) * (3 * 7 ^ e7) := by
                have s1 : 18 * (p * 2 ^ v * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) =
                    (3 * 2 * 3) * (p * 2 ^ v * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) := rfl
                rw [s1]
                have stepA : ∀ a b c d e : Nat, (3 * 2 * 3) * (a * b * c * d * e) =
                    a * (3 * b) * c * (2 * d) * (3 * e) := by
                  intro a b c d e; ac_rfl
                exact stepA p (2 ^ v) (3 ^ e3) (5 ^ e5) (7 ^ e7)
              have h18_le : p * (8 * p) * p * p * p ≤ p * (3 * 2 ^ v) * 3 ^ e3 * (2 * 5 ^ e5) * (3 * 7 ^ e7) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left p h3_2v) he3_ge_p) h2_5e_ge_p) h3_7e_ge_p
              have h8p5 : p * (8 * p) * p * p * p = 8 * p ^ 5 := by
                calc p * (8 * p) * p * p * p
                    = (8 * p) * p * p * p * p := by rw [Nat.mul_comm p (8 * p)]
                  _ = 8 * (p * p * p * p * p) := by simp only [Nat.mul_assoc]
                  _ = 8 * p ^ 5 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
              have h18a : 18 * (p * 2 ^ v * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) ≤ 18 * a1 :=
                Nat.mul_le_mul_left 18 ha1_ge_prod
              omega
            have h6_3pr : 24 * p ^ 6 ≤ 6 * (3 * p * r) := by
              have h1 : 3 * p * (18 * a1) ≤ 6 * (3 * p * r) := by
                have h6r : 18 * a1 ≤ 6 * r := by omega
                have := Nat.mul_le_mul_left (3 * p) h6r
                calc 3 * p * (18 * a1) ≤ 3 * p * (6 * r) := this
                  _ = 6 * (3 * p * r) := by rw [← Nat.mul_assoc, Nat.mul_comm (3 * p) 6, Nat.mul_assoc]
              have h2 : 3 * p * (8 * p ^ 5) ≤ 3 * p * (18 * a1) := Nat.mul_le_mul_left (3 * p) h18_a1
              have h3 : 3 * p * (8 * p ^ 5) = 24 * p ^ 6 := by
                calc 3 * p * (8 * p ^ 5) = 3 * (8 * (p * p ^ 5)) := by
                      rw [Nat.mul_assoc 3 p, Nat.mul_left_comm p 8]
                  _ = 24 * (p ^ 5 * p) := by rw [← Nat.mul_assoc, Nat.mul_comm p (p ^ 5)]
                  _ = 24 * p ^ 6 := by rw [← Nat.pow_succ]
              omega
            omega

/-- **Theorem 94 (End-to-End Divisibility Resolution for Prime-Sixth-Power Half-Periods `q = 2 * p^6`)**:
Whenever `q` is a valid period of `T(·, n)` (`3 ∣ 2n - 1`) with `q / 2 = p ^ 6` (`p ≥ 3` odd prime),
EVERY prime `r ∣ (2n - 1)` with `r ≤ 2 * q` divides `q`! -/
theorem divisibility_of_prime_pow_six_half_period (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hq_half : q / 2 = p ^ 6) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_prime_pow_six hp hp_odd a ha1 hau hcop)

end OeisA380328
