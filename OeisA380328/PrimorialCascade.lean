import OeisA380328.Basic

namespace OeisA380328

/-! ## Section 7: Forced Divisibility (`6 ∣ q`, `30 ∣ q`), Dyadic Band Obstruction & Complete Resolution for Infinite Prime-Power Families -/

theorem isPrime_three : IsPrime 3 :=
  ⟨by omega, fun d hd => by
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨t, ht⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · omega
    · exact Or.inr rfl⟩

theorem isPrime_five : IsPrime 5 :=
  ⟨by omega, fun d hd => by
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨t, ht⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · omega
    · omega
    · omega
    · exact Or.inr rfl⟩

theorem gcd_pow_two_odd_eq_one (k n : Nat) (hn : 1 ≤ n) :
    ¬ (Nat.gcd (2 ^ k) (2 * n - 1) > 1) := by
  rw [gcd_gt_one_iff_exists_prime (by omega)]
  rintro ⟨p, hp, hp2k, hpM⟩
  have hp2 : p = 2 := by
    induction k with
    | zero =>
      simp at hp2k
      have := hp.1; omega
    | succ k ih =>
      rw [Nat.pow_succ] at hp2k
      rcases prime_dvd_mul hp hp2k with h1 | h2
      · exact ih h1
      · have := hp.1; have := Nat.le_of_dvd (by omega) h2; omega
  rw [hp2] at hpM
  exact two_not_dvd_odd n hn hpM

/-- **Theorem 7A (Forced Divisibility by 6)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, EVERY valid period `q` satisfies `6 ∣ q`. -/
theorem six_dvd_of_isValidPeriod (n q : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ (2 * n - 1))
    (hv : IsValidPeriod n q) : 6 ∣ q := by
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  rcases hv with ⟨hq1, hev, hiff⟩
  have hq2 : 2 ≤ q := by omega
  have h3q : 3 ∣ q := by
    by_cases hmod : q % 3 = 0
    · exact ⟨q / 3, by omega⟩
    · exfalso
      have hcases : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hcases with hm1 | hm2
      · -- q ≡ 1 (mod 3): j = 2 ∈ [1, q], gcd(2, 2n-1) = 1, 3 | (2 + q)
        have h := hiff 2 (by omega) hq2
        have hgt : Nat.gcd (2 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨3, isPrime_three, ⟨(2 + q) / 3, by omega⟩, h3⟩
        have h2gt := h.mpr hgt
        exact gcd_pow_two_odd_eq_one 1 n hn (by simpa using h2gt)
      · -- q ≡ 2 (mod 3): j = 1 ∈ [1, q], gcd(1, 2n-1) = 1, 3 | (1 + q)
        have h := hiff 1 (by omega) hq1
        have hgt : Nat.gcd (1 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨3, isPrime_three, ⟨(1 + q) / 3, by omega⟩, h3⟩
        have h1gt := h.mpr hgt
        exact gcd_pow_two_odd_eq_one 0 n hn (by simp at h1gt)
  rcases h3q with ⟨t, ht⟩
  refine ⟨t / 2, ?_⟩
  omega

/-- **Theorem 7B (Forced Divisibility by 30)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)` and `5 ∣ (2n - 1)`, EVERY valid period `q` satisfies `30 ∣ q`. -/
theorem thirty_dvd_of_isValidPeriod (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (h5 : 5 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) : 30 ∣ q := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  rcases hv with ⟨hq1, hev, hiff⟩
  have hq6 : 6 ≤ q := by rcases h6 with ⟨t, ht⟩; omega
  have h5q : 5 ∣ q := by
    by_cases hmod : q % 5 = 0
    · exact ⟨q / 5, by omega⟩
    · exfalso
      have hcases : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
      rcases hcases with hm1 | hm2 | hm3 | hm4
      · -- q ≡ 1 (mod 5): j = 4 ≤ 6 ≤ q
        have h := hiff 4 (by omega) (by omega)
        have hgt : Nat.gcd (4 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨5, isPrime_five, ⟨(4 + q) / 5, by omega⟩, h5⟩
        exact gcd_pow_two_odd_eq_one 2 n hn (by simpa using h.mpr hgt)
      · -- q ≡ 2 (mod 5) and 6 | q => q ≥ 12, so j = 8 ≤ q
        have hq12 : 12 ≤ q := by rcases h6 with ⟨t, ht⟩; omega
        have h := hiff 8 (by omega) (by omega)
        have hgt : Nat.gcd (8 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨5, isPrime_five, ⟨(8 + q) / 5, by omega⟩, h5⟩
        exact gcd_pow_two_odd_eq_one 3 n hn (by simpa using h.mpr hgt)
      · -- q ≡ 3 (mod 5): j = 2 ≤ q
        have h := hiff 2 (by omega) (by omega)
        have hgt : Nat.gcd (2 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨5, isPrime_five, ⟨(2 + q) / 5, by omega⟩, h5⟩
        exact gcd_pow_two_odd_eq_one 1 n hn (by simpa using h.mpr hgt)
      · -- q ≡ 4 (mod 5): j = 1 ≤ q
        have h := hiff 1 (by omega) (by omega)
        have hgt : Nat.gcd (1 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨5, isPrime_five, ⟨(1 + q) / 5, by omega⟩, h5⟩
        have h1gt := h.mpr hgt
        exact gcd_pow_two_odd_eq_one 0 n hn (by simp at h1gt)
  rcases h6 with ⟨a, ha⟩
  rcases h5q with ⟨b, hb⟩
  refine ⟨q / 30, ?_⟩
  omega

/-- **Theorem 8 (Dyadic Band Obstruction)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q`, and every `k ≥ 1`,
the smallest prime `p ∣ (2n - 1)` with `p ∤ q` CANNOT satisfy `q < 2^k * p ∧ 2^k * p < q + p`
(equivalently, `q / 2^k < p < q / (2^k - 1)`).
In particular, for `k = 1`, `p` CANNOT lie in `(q / 2, q)`. -/
theorem no_smallest_nondivisor_in_dyadic_band (n q p k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (_hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q)
    (hlo : q < 2 ^ k * p) (hhi : 2 ^ k * p < q + p) : False := by
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  have hj1 : 1 ≤ 2 ^ k * p - q := by omega
  have hp_lt_q : p < q := by
    have h2k : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      simpa using this
    have : 2 * p ≤ 2 ^ k * p := Nat.mul_le_mul_right p h2k
    omega
  have hjq : 2 ^ k * p - q ≤ q := by omega
  have hiff := hv.2.2 (2 ^ k * p - q) hj1 hjq
  have hsum : 2 ^ k * p - q + q = 2 ^ k * p := by omega
  rw [hsum] at hiff
  have h2kp_gcd : Nat.gcd (2 ^ k * p) (2 * n - 1) > 1 := by
    rw [gcd_gt_one_iff_exists_prime (by omega)]
    exact ⟨p, hp, Nat.dvd_mul_left p (2 ^ k), hpM⟩
  have hj_gcd := hiff.mpr h2kp_gcd
  rw [gcd_gt_one_iff_exists_prime (by omega)] at hj_gcd
  rcases hj_gcd with ⟨r, hr, hrj, hrM⟩
  have hr_le : r ≤ 2 ^ k * p - q := Nat.le_of_dvd (by omega) hrj
  have hr_lt : r < p := by omega
  have hrq : r ∣ q := hmin r hr hrM hr_lt
  have hr2kp : r ∣ 2 ^ k * p := by
    have := Nat.dvd_add hrj hrq
    rwa [hsum] at this
  rcases prime_dvd_mul hr hr2kp with hr2k | hrp
  · have : Nat.gcd (2 ^ k) (2 * n - 1) > 1 := by
      rw [gcd_gt_one_iff_exists_prime (by omega)]
      exact ⟨r, hr, hr2k, hrM⟩
    exact gcd_pow_two_odd_eq_one k n hn this
  · rcases hp.2 r hrp with h1 | h2
    · exact absurd hr.1 (by omega)
    · omega

/-- **Theorem 9A (Complete Unconditional Resolution for All `2n - 1` Supported on `{3, p}`)**:
For EVERY `n ≥ 1` and EVERY prime `p ≥ 5`, if `3 ∣ (2n - 1)`, `p ∣ (2n - 1)`, and every
prime factor of `2n - 1` is `3` or `p`, then:
  - if `p ≤ 11`, then `b(n) = 6 * p` (∈ A380328);
  - if `p ≥ 13`, then `b(n) = 6` (∈ A380328). -/
theorem isB_exact_of_supported_on_three_and_prime (n p : Nat) (hn : 1 ≤ n)
    (hp : IsPrime p) (hp5 : 5 ≤ p) (h3 : 3 ∣ (2 * n - 1)) (hpM : p ∣ (2 * n - 1))
    (hsupp : ∀ r, IsPrime r → r ∣ (2 * n - 1) → r = 3 ∨ r = p) :
    (p ≤ 11 → IsB n (6 * p)) ∧ (13 ≤ p → IsB n 6) := by
  constructor
  · intro hp11
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n (6 * p) hn h3 (by omega) (by omega)
      intro r hr hrM
      left
      rcases hsupp r hr hrM with rfl | rfl
      · exact ⟨2 * p, by omega⟩
      · exact ⟨6, by omega⟩
    · intro q' hq'1 hq'lt hv'
      have h6 : 6 ∣ q' := six_dvd_of_isValidPeriod n q' hn h3 hv'
      have hq'6 : 6 ≤ q' := by rcases h6 with ⟨t, ht⟩; omega
      have hpq' : p ∣ q' := by
        apply Classical.byContradiction
        intro hpnq'
        rcases no_unique_nondivisor_prime n q' p hn h3 hv' hp hpM (by omega) hpnq' with
          ⟨r, hr, hrM, hrne, _, hrnq'⟩
        rcases hsupp r hr hrM with rfl | rfl
        · exact hrnq' (Nat.dvd_trans ⟨2, by omega⟩ h6)
        · exact hrne rfl
      -- Since 6 | q' and p | q' and gcd(6, p) = 1 (p ≥ 5 prime), 6 * p | q', contradicting q' < 6 * p
      have hcop : Nat.gcd p 6 = 1 := by
        rcases hp.2 (Nat.gcd p 6) (Nat.gcd_dvd_left p 6) with h1 | h2
        · exact h1
        · exfalso
          have hp6 : p ∣ 6 := h2 ▸ Nat.gcd_dvd_right p 6
          have hle := Nat.le_of_dvd (by omega) hp6
          have : p = 5 ∨ p = 6 := by omega
          rcases this with rfl | rfl
          · rcases hp6 with ⟨t, ht⟩; omega
          · rcases hp.2 2 ⟨3, by omega⟩ with h | h <;> omega
      have h6p_dvd : 6 * p ∣ q' := by
        rcases h6 with ⟨t, ht⟩
        rw [ht] at hpq'
        have hpt : p ∣ t := Nat.Coprime.dvd_of_dvd_mul_left hcop hpq'
        rcases hpt with ⟨u, hu⟩
        exact ⟨u, by rw [ht, hu]; rw [Nat.mul_assoc]⟩
      have hle := Nat.le_of_dvd (by omega) h6p_dvd
      omega
  · intro hp13
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n 6 hn h3 (by omega) (by omega)
      intro r hr hrM
      rcases hsupp r hr hrM with rfl | rfl
      · exact Or.inl ⟨2, by omega⟩
      · exact Or.inr (by omega)
    · intro q' hq'1 hq'lt hv'
      have h6 : 6 ∣ q' := six_dvd_of_isValidPeriod n q' hn h3 hv'
      have := Nat.le_of_dvd (by omega) h6
      omega

/-- **Theorem 9B (Complete Unconditional Resolution for All `2n - 1` Supported on `{3, 5, p}`)**:
For EVERY `n ≥ 1` and EVERY prime `p ≥ 7`, if `3 ∣ (2n - 1)`, `5 ∣ (2n - 1)`, `p ∣ (2n - 1)`,
and every prime factor of `2n - 1` is `3`, `5`, or `p`, then:
  - if `p ≤ 59`, then `b(n) = 30 * p` (∈ A380328);
  - if `p ≥ 61`, then `b(n) = 30` (∈ A380328). -/
theorem isB_exact_of_supported_on_three_five_and_prime (n p : Nat) (hn : 1 ≤ n)
    (hp : IsPrime p) (hp7 : 7 ≤ p)
    (h3 : 3 ∣ (2 * n - 1)) (h5 : 5 ∣ (2 * n - 1)) (hpM : p ∣ (2 * n - 1))
    (hsupp : ∀ r, IsPrime r → r ∣ (2 * n - 1) → r = 3 ∨ r = 5 ∨ r = p) :
    (p ≤ 59 → IsB n (30 * p)) ∧ (61 ≤ p → IsB n 30) := by
  constructor
  · intro hp59
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n (30 * p) hn h3 (by omega) (by omega)
      intro r hr hrM
      left
      rcases hsupp r hr hrM with rfl | rfl | rfl
      · exact ⟨10 * p, by omega⟩
      · exact ⟨6 * p, by omega⟩
      · exact ⟨30, by omega⟩
    · intro q' hq'1 hq'lt hv'
      have h30 : 30 ∣ q' := thirty_dvd_of_isValidPeriod n q' hn h3 h5 hv'
      have hq'30 : 30 ≤ q' := by rcases h30 with ⟨t, ht⟩; omega
      have hpq' : p ∣ q' := by
        apply Classical.byContradiction
        intro hpnq'
        rcases no_unique_nondivisor_prime n q' p hn h3 hv' hp hpM (by omega) hpnq' with
          ⟨r, hr, hrM, hrne, _, hrnq'⟩
        rcases hsupp r hr hrM with rfl | rfl | rfl
        · exact hrnq' (Nat.dvd_trans ⟨10, by omega⟩ h30)
        · exact hrnq' (Nat.dvd_trans ⟨6, by omega⟩ h30)
        · exact hrne rfl
      have hcop : Nat.gcd p 30 = 1 := by
        rcases hp.2 (Nat.gcd p 30) (Nat.gcd_dvd_left p 30) with h1 | h2
        · exact h1
        · exfalso
          have hp30 : p ∣ 30 := h2 ▸ Nat.gcd_dvd_right p 30
          have hp235 : p ∣ 2 * (3 * 5) := hp30
          rcases prime_dvd_mul hp hp235 with hp2 | hp15
          · have := Nat.le_of_dvd (by omega) hp2; omega
          · rcases prime_dvd_mul hp hp15 with hp3 | hp5
            · have := Nat.le_of_dvd (by omega) hp3; omega
            · have := Nat.le_of_dvd (by omega) hp5; omega
      have h30p_dvd : 30 * p ∣ q' := by
        rcases h30 with ⟨t, ht⟩
        rw [ht] at hpq'
        have hpt : p ∣ t := Nat.Coprime.dvd_of_dvd_mul_left hcop hpq'
        rcases hpt with ⟨u, hu⟩
        exact ⟨u, by rw [ht, hu]; rw [Nat.mul_assoc]⟩
      have hle := Nat.le_of_dvd (by omega) h30p_dvd
      omega
  · intro hp61
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n 30 hn h3 (by omega) (by omega)
      intro r hr hrM
      rcases hsupp r hr hrM with rfl | rfl | rfl
      · exact Or.inl ⟨10, by omega⟩
      · exact Or.inl ⟨6, by omega⟩
      · exact Or.inr (by omega)
    · intro q' hq'1 hq'lt hv'
      have h30 : 30 ∣ q' := thirty_dvd_of_isValidPeriod n q' hn h3 h5 hv'
      have := Nat.le_of_dvd (by omega) h30
      omega


/-! ## Section 8: The Affine Halving Engine `(3q + 2^k) / 2`, Forced Divisibility by `42` & `210`, and Complete Resolution for `{3, 5, 7, p}` -/

theorem isPrime_seven : IsPrime 7 :=
  ⟨by omega, fun d hd => by
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨t, ht⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inr rfl⟩

/-- **Theorem 10 (The Affine Halving Lemma)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q`, and every `k ≥ 1`
with `2^k ≤ q`, we have `gcd((3 * q + 2^k) / 2, 2n - 1) = 1`.
This doubles the multiplicative subgroup `<2> mod p` to `<2> ∪ 3⁻¹<2> mod p`,
immediately killing primes like `p = 7` and `p = 17` without any factorization. -/
theorem affine_halving_clean (n q k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) (h2k_le : 2 ^ k ≤ q) :
    ¬ (Nat.gcd ((3 * q + 2 ^ k) / 2) (2 * n - 1) > 1) := by
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  rcases hv with ⟨hq1, hev, hiff⟩
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have h2k_even : (2 ^ k) % 2 = 0 := by
    cases k with
    | zero => omega
    | succ k' => rw [Nat.pow_succ]; omega
  -- Step 1: 2^k is clean, so 2^k + q is clean.
  have h1 := hiff (2 ^ k) (by omega) h2k_le
  have h_sum_clean : ¬ (Nat.gcd (2 ^ k + q) (2 * n - 1) > 1) := by
    intro hgt
    exact gcd_pow_two_odd_eq_one k n hn (h1.mpr hgt)
  -- Step 2: j2 = (q + 2^k) / 2 divides 2^k + q, so j2 is clean and 1 ≤ j2 ≤ q.
  let j2 := (q + 2 ^ k) / 2
  have hj2_eq : 2 * j2 = 2 ^ k + q := by omega
  have hj2_clean : ¬ (Nat.gcd j2 (2 * n - 1) > 1) := by
    intro hgt
    rw [gcd_gt_one_iff_exists_prime (by omega)] at hgt
    rcases hgt with ⟨p, hp, hpj2, hpM⟩
    apply h_sum_clean
    rw [gcd_gt_one_iff_exists_prime (by omega)]
    exact ⟨p, hp, by rw [← hj2_eq]; exact Nat.dvd_mul_left_of_dvd hpj2 2, hpM⟩
  -- Step 3: shift j2 by q to get j2 + q = (3*q + 2^k) / 2 is clean!
  have hj2_1 : 1 ≤ j2 := by omega
  have hj2_le : j2 ≤ q := by omega
  have h2 := hiff j2 hj2_1 hj2_le
  have h_shift_eq : j2 + q = (3 * q + 2 ^ k) / 2 := by omega
  rw [← h_shift_eq]
  intro hgt
  exact hj2_clean (h2.mpr hgt)

/-- **Theorem 11A (Unconditional Forced Divisibility by 42)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)` and `7 ∣ (2n - 1)`, EVERY valid period `q`
satisfies `42 ∣ q` (zero lower bound on `q`). -/
theorem forty_two_dvd_of_isValidPeriod (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (h7 : 7 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) : 42 ∣ q := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  have hv_cop := (isValidPeriod_iff_coprime_of_dvd_three n q hn h3).mp hv
  rcases hv_cop with ⟨hq1, hev, hiff⟩
  have hq6 : 6 ≤ q := by rcases h6 with ⟨t, ht⟩; omega
  have h7q : 7 ∣ q := by
    by_cases hmod : q % 7 = 0
    · exact ⟨q / 7, by omega⟩
    · exfalso
      have hcases : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 3 ∨ q % 7 = 4 ∨ q % 7 = 5 ∨ q % 7 = 6 := by omega
      rcases hcases with hm1 | hm2 | hm3 | hm4 | hm5 | hm6
      · -- q ≡ 1 (mod 7): k = 2 (2^2 = 4 ≤ 6 ≤ q), (3q + 4)/2 is divisible by 7!
        have hclean := affine_halving_clean n q 2 hn (by omega) h3 hv (by omega)
        apply hclean
        rw [gcd_gt_one_iff_exists_prime (by omega)]
        exact ⟨7, isPrime_seven, ⟨((3 * q + 4) / 2) / 7, by omega⟩, h7⟩
      · -- q ≡ 2 (mod 7) and 6 | q => q ≥ 30 ≥ 8: k = 3 (2^3 = 8 ≤ q), (3q + 8)/2 is divisible by 7!
        have hq8 : 8 ≤ q := by rcases h6 with ⟨t, ht⟩; omega
        have hclean := affine_halving_clean n q 3 hn (by omega) h3 hv (by omega)
        apply hclean
        rw [gcd_gt_one_iff_exists_prime (by omega)]
        exact ⟨7, isPrime_seven, ⟨((3 * q + 8) / 2) / 7, by omega⟩, h7⟩
      · -- q ≡ 3 (mod 7): j = 4 ≤ 6 ≤ q, 7 | (4 + q)
        have h := hiff 4 (by omega) (by omega)
        have hgt : Nat.gcd (4 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨7, isPrime_seven, ⟨(4 + q) / 7, by omega⟩, h7⟩
        exact gcd_pow_two_odd_eq_one 2 n hn (by simpa using h.mpr hgt)
      · -- q ≡ 4 (mod 7): k = 1 (2^1 = 2 ≤ 6 ≤ q), (3q + 2)/2 is divisible by 7!
        have hclean := affine_halving_clean n q 1 hn (by omega) h3 hv (by omega)
        apply hclean
        rw [gcd_gt_one_iff_exists_prime (by omega)]
        exact ⟨7, isPrime_seven, ⟨((3 * q + 2) / 2) / 7, by omega⟩, h7⟩
      · -- q ≡ 5 (mod 7): j = 2 ≤ 6 ≤ q, 7 | (2 + q)
        have h := hiff 2 (by omega) (by omega)
        have hgt : Nat.gcd (2 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨7, isPrime_seven, ⟨(2 + q) / 7, by omega⟩, h7⟩
        exact gcd_pow_two_odd_eq_one 1 n hn (by simpa using h.mpr hgt)
      · -- q ≡ 6 (mod 7): j = 1 ≤ 6 ≤ q, 7 | (1 + q)
        have h := hiff 1 (by omega) (by omega)
        have hgt : Nat.gcd (1 + q) (2 * n - 1) > 1 := by
          rw [gcd_gt_one_iff_exists_prime (by omega)]
          exact ⟨7, isPrime_seven, ⟨(1 + q) / 7, by omega⟩, h7⟩
        have h1gt := h.mpr hgt
        exact gcd_pow_two_odd_eq_one 0 n hn (by simp at h1gt)
  rcases h6 with ⟨a, ha⟩
  rcases h7q with ⟨b, hb⟩
  refine ⟨q / 42, ?_⟩
  omega

/-- **Theorem 11B (Unconditional Forced Divisibility by 210)**:
For every `n ≥ 1` with `3, 5, 7 ∣ (2n - 1)`, EVERY valid period `q` satisfies `210 ∣ q`. -/
theorem two_hundred_ten_dvd_of_isValidPeriod (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (h5 : 5 ∣ (2 * n - 1)) (h7 : 7 ∣ (2 * n - 1))
    (hv : IsValidPeriod n q) : 210 ∣ q := by
  have h30 : 30 ∣ q := thirty_dvd_of_isValidPeriod n q hn h3 h5 hv
  have h42 : 42 ∣ q := forty_two_dvd_of_isValidPeriod n q hn h3 h7 hv
  rcases h30 with ⟨a, ha⟩
  rcases h42 with ⟨b, hb⟩
  refine ⟨q / 210, ?_⟩
  omega

/-- **Theorem 12 (Complete Unconditional Resolution for All `2n - 1` Supported on `{3, 5, 7, p}`)**:
For EVERY `n ≥ 1` and EVERY prime `p ≥ 11`, if `2n - 1` has prime support `{3, 5, 7, p}`, then:
  - if `p ≤ 419` (all 78 primes from 11 to 419), then `b(n) = 210 * p` (∈ A380328);
  - if `p ≥ 421`, then `b(n) = 210` (∈ A380328). -/
theorem isB_exact_of_supported_on_three_five_seven_and_prime (n p : Nat) (hn : 1 ≤ n)
    (hp : IsPrime p) (hp11 : 11 ≤ p)
    (h3 : 3 ∣ (2 * n - 1)) (h5 : 5 ∣ (2 * n - 1)) (h7 : 7 ∣ (2 * n - 1)) (hpM : p ∣ (2 * n - 1))
    (hsupp : ∀ r, IsPrime r → r ∣ (2 * n - 1) → r = 3 ∨ r = 5 ∨ r = 7 ∨ r = p) :
    (p ≤ 419 → IsB n (210 * p)) ∧ (421 ≤ p → IsB n 210) := by
  constructor
  · intro hp419
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n (210 * p) hn h3 (by omega) (by omega)
      intro r hr hrM
      left
      rcases hsupp r hr hrM with rfl | rfl | rfl | rfl
      · exact ⟨70 * p, by omega⟩
      · exact ⟨42 * p, by omega⟩
      · exact ⟨30 * p, by omega⟩
      · exact ⟨210, by omega⟩
    · intro q' hq'1 hq'lt hv'
      have h210 : 210 ∣ q' := two_hundred_ten_dvd_of_isValidPeriod n q' hn h3 h5 h7 hv'
      have hq'210 : 210 ≤ q' := by rcases h210 with ⟨t, ht⟩; omega
      have hpq' : p ∣ q' := by
        apply Classical.byContradiction
        intro hpnq'
        rcases no_unique_nondivisor_prime n q' p hn h3 hv' hp hpM (by omega) hpnq' with
          ⟨r, hr, hrM, hrne, _, hrnq'⟩
        rcases hsupp r hr hrM with rfl | rfl | rfl | rfl
        · exact hrnq' (Nat.dvd_trans ⟨70, by omega⟩ h210)
        · exact hrnq' (Nat.dvd_trans ⟨42, by omega⟩ h210)
        · exact hrnq' (Nat.dvd_trans ⟨30, by omega⟩ h210)
        · exact hrne rfl
      have hcop : Nat.gcd p 210 = 1 := by
        rcases hp.2 (Nat.gcd p 210) (Nat.gcd_dvd_left p 210) with h1 | h2
        · exact h1
        · exfalso
          have hp210 : p ∣ 2 * (3 * (5 * 7)) := h2 ▸ Nat.gcd_dvd_right p 210
          rcases prime_dvd_mul hp hp210 with hp2 | hp105
          · have := Nat.le_of_dvd (by omega) hp2; omega
          · rcases prime_dvd_mul hp hp105 with hp3 | hp35
            · have := Nat.le_of_dvd (by omega) hp3; omega
            · rcases prime_dvd_mul hp hp35 with hp5 | hp7
              · have := Nat.le_of_dvd (by omega) hp5; omega
              · have := Nat.le_of_dvd (by omega) hp7; omega
      have h210p_dvd : 210 * p ∣ q' := by
        rcases h210 with ⟨t, ht⟩
        rw [ht] at hpq'
        have hpt : p ∣ t := Nat.Coprime.dvd_of_dvd_mul_left hcop hpq'
        rcases hpt with ⟨u, hu⟩
        exact ⟨u, by rw [ht, hu]; rw [Nat.mul_assoc]⟩
      have hle := Nat.le_of_dvd (by omega) h210p_dvd
      omega
  · intro hp421
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n 210 hn h3 (by omega) (by omega)
      intro r hr hrM
      rcases hsupp r hr hrM with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨70, by omega⟩
      · exact Or.inl ⟨42, by omega⟩
      · exact Or.inl ⟨30, by omega⟩
      · exact Or.inr (by omega)
    · intro q' hq'1 hq'lt hv'
      have h210 : 210 ∣ q' := two_hundred_ten_dvd_of_isValidPeriod n q' hn h3 h5 h7 hv'
      have := Nat.le_of_dvd (by omega) h210
      omega


/-! ## Section 9: Universal Iterated Affine Halving Theorem & 2-Adic Valuation Obstruction -/

/-- **Theorem 13 (Universal Iterated Affine Halving Theorem)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q`, and ANY `r, c, k : Nat`
satisfying `c < 2^r`, `2^k ≤ q`, and `2^r ∣ (c * q + 2^k)`:
BOTH `(c * q + 2^k) / 2^r` and `((c + 2^r) * q + 2^k) / 2^r` are coprime to `2n - 1`.
Note that NO upper bound on `r` is required! -/
theorem iterated_affine_halving_clean (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) :
    ∀ r c k, c < 2 ^ r → 2 ^ k ≤ q → 2 ^ r ∣ (c * q + 2 ^ k) →
      ¬ (Nat.gcd ((c * q + 2 ^ k) / 2 ^ r) (2 * n - 1) > 1) ∧
      ¬ (Nat.gcd (((c + 2 ^ r) * q + 2 ^ k) / 2 ^ r) (2 * n - 1) > 1) := by
  have hv_cop := (isValidPeriod_iff_coprime_of_dvd_three n q hn h3).mp hv
  rcases hv_cop with ⟨hq1, hev, hiff⟩
  -- Helper: if x is clean and x ∈ [1, q], then x + q is clean.
  -- Helper: if y is clean and d ∣ y, then d is clean.
  have hclean_of_dvd : ∀ {d y : Nat}, d ∣ y →
      ¬ (Nat.gcd y (2 * n - 1) > 1) → ¬ (Nat.gcd d (2 * n - 1) > 1) := by
    intro d y hdy hy hd
    rw [gcd_gt_one_iff_exists_prime (by omega)] at hd
    rcases hd with ⟨p, hp, hpd, hpM⟩
    apply hy
    rw [gcd_gt_one_iff_exists_prime (by omega)]
    exact ⟨p, hp, Nat.dvd_trans hpd hdy, hpM⟩
  intro r
  induction r with
  | zero =>
    intro c k hc h2k _
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hclean0 : ¬ (Nat.gcd (2 ^ k) (2 * n - 1) > 1) := gcd_pow_two_odd_eq_one k n hn
    have hclean1 : ¬ (Nat.gcd (q + 2 ^ k) (2 * n - 1) > 1) := by
      have h := hiff (2 ^ k) h2k_pos h2k
      intro hgt
      rw [Nat.add_comm] at hgt
      exact hclean0 (h.mpr hgt)
    simpa using And.intro hclean0 hclean1
  | succ r ih =>
    intro c k hc h2k hdvd
    have hpow_pos : 0 < 2 ^ r := Nat.lt_of_lt_of_le (by omega) Nat.one_le_two_pow
    have hpow_succ : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
    -- First show x = (c * q + 2^k) / 2^(r+1) is clean!
    have hx_clean : ¬ (Nat.gcd ((c * q + 2 ^ k) / 2 ^ (r + 1)) (2 * n - 1) > 1) := by
      by_cases hlt : c < 2 ^ r
      · -- Subcase A: c < 2^r; halve y = (c*q + 2^k) / 2^r
        have hdvd_r : 2 ^ r ∣ (c * q + 2 ^ k) :=
          Nat.dvd_trans ⟨2, hpow_succ⟩ hdvd
        have hy := (ih c k hlt h2k hdvd_r).1
        apply hclean_of_dvd _ hy
        rcases hdvd with ⟨m, hm⟩
        have hy_eq : (c * q + 2 ^ k) / 2 ^ r = 2 * m := by
          rw [hm, hpow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpow_pos]
        have hx_eq : (c * q + 2 ^ k) / 2 ^ (r + 1) = m := by
          rw [hm, Nat.mul_div_cancel_left _ (by rw [hpow_succ]; exact Nat.mul_pos hpow_pos (by omega))]
        rw [hy_eq, hx_eq]
        exact ⟨2, by rw [Nat.mul_comm]⟩
      · -- Subcase B: 2^r ≤ c < 2^(r+1); write c = c' + 2^r and halve y + q!
        have hc'lt : c - 2 ^ r < 2 ^ r := by rw [hpow_succ] at hc; omega
        have hc_eq : c = (c - 2 ^ r) + 2 ^ r := by omega
        have hsum_eq : c * q + 2 ^ k = ((c - 2 ^ r) * q + 2 ^ k) + 2 ^ r * q := by
          calc c * q + 2 ^ k
              = ((c - 2 ^ r) + 2 ^ r) * q + 2 ^ k := by rw [← hc_eq]
            _ = (c - 2 ^ r) * q + 2 ^ r * q + 2 ^ k := by rw [Nat.add_mul]
            _ = ((c - 2 ^ r) * q + 2 ^ k) + 2 ^ r * q := by omega
        have hdvd_r : 2 ^ r ∣ ((c - 2 ^ r) * q + 2 ^ k) := by
          have hdvd_full : 2 ^ r ∣ (c * q + 2 ^ k) := Nat.dvd_trans ⟨2, hpow_succ⟩ hdvd
          rw [hsum_eq] at hdvd_full
          exact (Nat.dvd_add_left (Nat.dvd_mul_right (2 ^ r) q)).mp hdvd_full
        have hy2 := (ih (c - 2 ^ r) k hc'lt h2k hdvd_r).2
        rw [← hc_eq] at hy2
        apply hclean_of_dvd _ hy2
        rcases hdvd with ⟨m, hm⟩
        have hy_eq : (c * q + 2 ^ k) / 2 ^ r = 2 * m := by
          rw [hm, hpow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpow_pos]
        have hx_eq : (c * q + 2 ^ k) / 2 ^ (r + 1) = m := by
          rw [hm, Nat.mul_div_cancel_left _ (by rw [hpow_succ]; exact Nat.mul_pos hpow_pos (by omega))]
        rw [hy_eq, hx_eq]
        exact ⟨2, by rw [Nat.mul_comm]⟩
    -- Next show x ∈ [1, q], so x + q = ((c + 2^(r+1)) * q + 2^k) / 2^(r+1) is also clean!
    have hpow1_pos : 0 < 2 ^ (r + 1) := by rw [hpow_succ]; exact Nat.mul_pos hpow_pos (by omega)
    rcases hdvd with ⟨m, hm⟩
    have hx_eq : (c * q + 2 ^ k) / 2 ^ (r + 1) = m := by
      rw [hm, Nat.mul_div_cancel_left _ hpow1_pos]
    have hm_pos : 1 ≤ m := by
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      by_cases hm0 : m = 0
      · rw [hm0, Nat.mul_zero] at hm; omega
      · omega
    have hm_le : m ≤ q := by
      have h1 : c * q + 2 ^ k ≤ (2 ^ (r + 1) - 1) * q + q := by
        have : c ≤ 2 ^ (r + 1) - 1 := by omega
        have := Nat.mul_le_mul_right q this
        omega
      have h2 : (2 ^ (r + 1) - 1) * q + q = 2 ^ (r + 1) * q := by
        have hsub : (2 ^ (r + 1) - 1) + 1 = 2 ^ (r + 1) := by omega
        calc (2 ^ (r + 1) - 1) * q + q
            = (2 ^ (r + 1) - 1) * q + 1 * q := by rw [Nat.one_mul]
          _ = ((2 ^ (r + 1) - 1) + 1) * q := by rw [Nat.add_mul]
          _ = 2 ^ (r + 1) * q := by rw [hsub]
      rw [hm] at h1
      rw [h2] at h1
      exact Nat.le_of_mul_le_mul_left h1 hpow1_pos
    have hshift_eq : ((c + 2 ^ (r + 1)) * q + 2 ^ k) / 2 ^ (r + 1) = m + q := by
      have hnum : (c + 2 ^ (r + 1)) * q + 2 ^ k = 2 ^ (r + 1) * (m + q) := by
        rw [Nat.add_mul, Nat.add_right_comm, hm, Nat.mul_add]
      rw [hnum, Nat.mul_div_cancel_left _ hpow1_pos]
    refine ⟨hx_clean, ?_⟩
    rw [hshift_eq]
    rw [hx_eq] at hx_clean
    have h := hiff m hm_pos hm_le
    intro hgt
    exact hx_clean (h.mpr hgt)

/-- Self-contained Bézout's identity in pure Lean 4 (zero Mathlib). -/
theorem bezout : ∀ (b a : Nat), ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases hb : b = 0
    · subst hb
      exact ⟨1, 0, by simp⟩
    · have hmod_lt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      rcases ih (a % b) hmod_lt b with ⟨x, y, hxy⟩
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
        have hnat := Nat.div_add_mod a b
        have : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
          have hcast : (((b * (a / b) + a % b : Nat) : Int)) = (a : Int) := congrArg Nat.cast hnat
          simpa [Int.natCast_add, Int.natCast_mul] using hcast
        omega
      refine ⟨y, x - ((a / b : Nat) : Int) * y, ?_⟩
      rw [hgcd, hxy, hdiv]
      -- (b : Int) * x + ((a : Int) - (b : Int) * (a/b)) * y = a * y + b * (x - (a/b) * y)
      rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      have h1 : (b : Int) * ((a / b : Nat) : Int) * y = (b : Int) * (((a / b : Nat) : Int) * y) :=
        Int.mul_assoc _ _ _
      omega

/-- Existence of a modular inverse mod `p` when `gcd u p = 1` (pure Lean 4 core). -/
theorem exists_mod_inv {u p : Nat} (hp : 2 ≤ p) (hcop : Nat.gcd u p = 1) :
    ∃ x, x < p ∧ (x * u) % p = 1 := by
  rcases bezout p u with ⟨a, b, hab⟩
  rw [hcop] at hab
  let x : Nat := (a % (p : Int)).toNat
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hmod_nonneg : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hmod_lt : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a hp_pos
  have hx_int : (x : Int) = a % (p : Int) := Int.toNat_of_nonneg hmod_nonneg
  have hx_lt : x < p := by omega
  refine ⟨x, hx_lt, ?_⟩
  have hcong : ((x * u : Nat) : Int) % (p : Int) = (1 : Int) % (p : Int) := by
    have h1 : ((x * u : Nat) : Int) % (p : Int) = ((a % (p : Int)) * (u : Int)) % (p : Int) := by
      rw [Int.natCast_mul, hx_int]
    rw [h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : a * (u : Int) = (1 : Int) - (p : Int) * b := by
      have : (u : Int) * a = a * (u : Int) := Int.mul_comm _ _
      omega
    rw [h2]
    have h3 : ((1 : Int) - (p : Int) * b) % (p : Int) = (1 : Int) % (p : Int) := by
      have : (1 : Int) - (p : Int) * b = (1 : Int) + (p : Int) * (-b) := by rw [Int.mul_neg]; omega
      rw [this, Int.add_mul_emod_self_left]
    exact h3
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1mod] at hcong
  have hnat : (((x * u) % p : Nat) : Int) = ((x * u : Nat) : Int) % (p : Int) := by
    simp
  omega

/-- **Theorem 14 (2-Adic Valuation Obstruction)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)` and EVERY valid period `q`:
if `2^r ∣ q` (with `r ≥ 1`), then EVERY prime `p ∣ (2n - 1)` with `p ≤ 2^r`
MUST divide `q`. -/
theorem prime_dvd_of_le_pow_two_dvd (n q r p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (h2r_dvd : 2 ^ r ∣ q) (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp_le : p ≤ 2 ^ r) :
    p ∣ q := by
  apply Classical.byContradiction
  intro hpnq
  rcases h2r_dvd with ⟨u, hu⟩
  have hq_pos : 1 ≤ q := hv.1
  have hu_pos : 1 ≤ u := by
    by_cases hu0 : u = 0
    · rw [hu0, Nat.mul_zero] at hu; omega
    · omega
  have h2r_le : 2 ^ r ≤ q := by
    have : 2 ^ r * 1 ≤ 2 ^ r * u := Nat.mul_le_mul_left (2 ^ r) hu_pos
    omega
  have hp_not_u : ¬ (p ∣ u) := fun hpu => hpnq (hu ▸ Nat.dvd_mul_left_of_dvd hpu (2 ^ r))
  have hcop : Nat.gcd u p = 1 := by
    rcases hp.2 (Nat.gcd u p) (Nat.gcd_dvd_right u p) with h1 | h2
    · exact h1
    · exact False.elim (hp_not_u (h2 ▸ Nat.gcd_dvd_left u p))
  rcases exists_mod_inv hp.1 hcop with ⟨inv, hinv_lt, hinv_eq⟩
  -- Pick c < p ≤ 2^r such that (c + 2^r) * u + 1 ≡ 0 (mod p)!
  -- Specifically, we want c ≡ -(2^r) - inv (mod p), i.e., c = (p - ((2^r + inv) % p)) % p < p ≤ 2^r.
  let c : Nat := (p - ((2 ^ r + inv) % p)) % p
  have hp_ge2 : 2 ≤ p := hp.1
  have hc_lt_p : c < p := Nat.mod_lt _ (by omega)
  have hc_lt_2r : c < 2 ^ r := by omega
  have hdvd_2r : 2 ^ r ∣ (c * q + 2 ^ r) := by
    rw [hu]
    exact ⟨c * u + 1, by rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]⟩
  have hclean := (iterated_affine_halving_clean n q hn h3 hv r c r hc_lt_2r h2r_le hdvd_2r).2
  -- Show ((c + 2^r) * q + 2^r) / 2^r = (c + 2^r) * u + 1
  have hpow_pos : 0 < 2 ^ r := Nat.lt_of_lt_of_le (by omega) Nat.one_le_two_pow
  have hval_eq : ((c + 2 ^ r) * q + 2 ^ r) / 2 ^ r = (c + 2 ^ r) * u + 1 := by
    have hnum : (c + 2 ^ r) * q + 2 ^ r = 2 ^ r * ((c + 2 ^ r) * u + 1) := by
      rw [hu, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    rw [hnum, Nat.mul_div_cancel_left _ hpow_pos]
  rw [hval_eq] at hclean
  -- Show p ∣ (c + 2^r) * u + 1!
  have hp_dvd_val : p ∣ (c + 2 ^ r) * u + 1 := by
    -- First show (c + 2^r + inv) % p = 0
    have hsum_mod : (c + 2 ^ r + inv) % p = 0 := by
      have h1 : (c + (2 ^ r + inv)) % p = ((p - (2 ^ r + inv) % p) % p + (2 ^ r + inv) % p) % p := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hc_lt_p]
      have h2 : (c + 2 ^ r + inv) = c + (2 ^ r + inv) := by omega
      rw [h2, h1]
      have hlt : (2 ^ r + inv) % p < p := Nat.mod_lt _ (by omega)
      by_cases hz : (2 ^ r + inv) % p = 0
      · simp [hz]
      · have hlt2 : p - (2 ^ r + inv) % p < p := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        have : p - (2 ^ r + inv) % p + (2 ^ r + inv) % p = p := by omega
        rw [this, Nat.mod_self]
    -- Multiply by u: ((c + 2^r) * u + inv * u) % p = 0, and inv * u % p = 1 => ((c + 2^r) * u + 1) % p = 0!
    have hmul_mod : ((c + 2 ^ r + inv) * u) % p = 0 := by
      rw [Nat.mul_mod, hsum_mod, Nat.zero_mul, Nat.zero_mod]
    have hfin_mod : ((c + 2 ^ r) * u + 1) % p = 0 := by
      have hexp : (c + 2 ^ r + inv) * u = (c + 2 ^ r) * u + inv * u := Nat.add_mul _ _ _
      rw [hexp, Nat.add_mod, hinv_eq] at hmul_mod
      rw [Nat.add_mod]
      have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod]
      exact hmul_mod
    exact Nat.dvd_of_mod_eq_zero hfin_mod
  apply hclean
  rw [gcd_gt_one_iff_exists_prime (by omega)]
  exact ⟨p, hp, hp_dvd_val, hpM⟩


/-! ## Section 10: Master Affine-Covering Theorem & Unconditional Primorial Cascade up to `19# = 9699690` -/

/-- **Theorem 15 (Master Affine-Covering Theorem)**:
Let `n ≥ 1` with `3 ∣ (2n - 1)`, `IsValidPeriod n q`, and `p ∣ (2n - 1)` an odd prime.
If for every nonzero residue `a ∈ {1, ..., p - 1}` there exists `k` with `2^k ≤ q`
such that either `p ∣ (a + 2^k)` or (`1 ≤ k ∧ p ∣ (3 * a + 2^k)`), then `p ∣ q`. -/
theorem prime_dvd_of_affine_cover (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1)
    (hcov : ∀ a, 1 ≤ a → a < p →
      ∃ k, 2 ^ k ≤ q ∧ ((a + 2 ^ k) % p = 0 ∨ (1 ≤ k ∧ (3 * a + 2 ^ k) % p = 0))) :
    p ∣ q := by
  by_cases hmod : q % p = 0
  · exact Nat.dvd_of_mod_eq_zero hmod
  · exfalso
    have hp_ge2 : 2 ≤ p := hp.1
    have ha1 : 1 ≤ q % p := by omega
    have halt : q % p < p := Nat.mod_lt q (by omega)
    rcases hcov (q % p) ha1 halt with ⟨k, h2k_le, hr0 | ⟨hk1, hr1⟩⟩
    · -- Case r = 0: p ∣ (q + 2^k), contradicting 2^k clean!
      have hv_cop := (isValidPeriod_iff_coprime_of_dvd_three n q hn h3).mp hv
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hiff := hv_cop.2.2 (2 ^ k) h2k_pos h2k_le
      have hp_dvd : p ∣ 2 ^ k + q := by
        apply Nat.dvd_of_mod_eq_zero
        have : (2 ^ k + q) % p = (q % p + 2 ^ k) % p := by
          rw [Nat.add_comm]; simp [Nat.add_mod]
        rw [this, hr0]
      have hgt : Nat.gcd (2 ^ k + q) (2 * n - 1) > 1 := by
        rw [gcd_gt_one_iff_exists_prime (by omega)]
        exact ⟨p, hp, hp_dvd, hpM⟩
      exact gcd_pow_two_odd_eq_one k n hn (hiff.mpr hgt)
    · -- Case r = 1: p ∣ (3 * q + 2^k) / 2, contradicting affine_halving_clean!
      have hclean := affine_halving_clean n q k hn hk1 h3 hv h2k_le
      have hp_ne2 : p ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hpM)
      have h2k_even : (2 ^ k) % 2 = 0 := by
        cases k with
        | zero => omega
        | succ k' => rw [Nat.pow_succ]; omega
      have hev : q % 2 = 0 := even_of_isValidPeriod hv
      have hp_dvd_num : p ∣ 3 * q + 2 ^ k := by
        apply Nat.dvd_of_mod_eq_zero
        have h1 : (3 * q + 2 ^ k) % p = (3 * (q % p) + 2 ^ k) % p := by
          rw [Nat.add_mod, Nat.add_mod (3 * (q % p)), Nat.mul_mod, Nat.mul_mod 3 (q % p), Nat.mod_mod]
        rw [h1, hr1]
      have hnum_eq : 3 * q + 2 ^ k = 2 * ((3 * q + 2 ^ k) / 2) := by omega
      rw [hnum_eq] at hp_dvd_num
      have hp_dvd_half : p ∣ (3 * q + 2 ^ k) / 2 := by
        rcases prime_dvd_mul hp hp_dvd_num with hp2 | hph
        · have := Nat.le_of_dvd (by omega) hp2; omega
        · exact hph
      apply hclean
      rw [gcd_gt_one_iff_exists_prime (by omega)]
      exact ⟨p, hp, hp_dvd_half, hpM⟩

/-- Modular power `2^k % p` computed by repeated modular doubling (keeps kernel `decide` instant). -/
def pow2Mod (p : Nat) : Nat → Nat
  | 0 => 1 % p
  | k + 1 => (2 * pow2Mod p k) % p

theorem pow2Mod_eq (p : Nat) : ∀ k, pow2Mod p k = (2 ^ k) % p := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold pow2Mod
    rw [ih, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
    simp [Nat.mul_mod]

def hasCoverK (p a : Nat) : Nat → Bool
  | 0 => (a + 1) % p == 0
  | k + 1 =>
    let pk := pow2Mod p (k + 1)
    if (a + pk) % p == 0 || (3 * a + pk) % p == 0 then true
    else hasCoverK p a k

theorem hasCoverK_sound (p a : Nat) :
    ∀ m, hasCoverK p a m = true →
      ∃ k, k ≤ m ∧ ((a + 2 ^ k) % p = 0 ∨ (1 ≤ k ∧ (3 * a + 2 ^ k) % p = 0)) := by
  intro m
  induction m with
  | zero =>
    intro h
    simp [hasCoverK] at h
    exact ⟨0, Nat.le_refl 0, Or.inl h⟩
  | succ m ih =>
    intro h
    unfold hasCoverK at h
    dsimp at h
    split at h
    · rename_i hcond
      simp only [Bool.or_eq_true, beq_iff_eq] at hcond
      rw [pow2Mod_eq] at hcond
      refine ⟨m + 1, Nat.le_refl _, ?_⟩
      rcases hcond with h0 | h1
      · left
        have : (a + 2 ^ (m + 1)) % p = (a + 2 ^ (m + 1) % p) % p := by
          rw [Nat.add_mod, Nat.add_mod a (2 ^ (m + 1) % p), Nat.mod_mod]
        rw [this, h0]
      · right
        refine ⟨by omega, ?_⟩
        have : (3 * a + 2 ^ (m + 1)) % p = (3 * a + 2 ^ (m + 1) % p) % p := by
          rw [Nat.add_mod, Nat.add_mod (3 * a) (2 ^ (m + 1) % p), Nat.mod_mod]
        rw [this, h1]
    · rcases ih h with ⟨k, hkm, hkprop⟩
      exact ⟨k, by omega, hkprop⟩

def allResCovered (p maxK : Nat) : Nat → Bool
  | 0 => true
  | a + 1 => hasCoverK p (a + 1) maxK && allResCovered p maxK a

theorem allResCovered_sound (p maxK : Nat) :
    ∀ b, allResCovered p maxK b = true →
      ∀ a, 1 ≤ a → a ≤ b → hasCoverK p a maxK = true := by
  intro b
  induction b with
  | zero => intro _ a ha1 ha0; omega
  | succ b ih =>
    intro h a ha1 hab
    unfold allResCovered at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : a = b + 1
    · subst heq; exact h.1
    · exact ih h.2 a ha1 (by omega)

theorem prime_dvd_of_allResCovered (n q p maxK : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1)
    (hq_ge : 2 ^ maxK ≤ q) (hcheck : allResCovered p maxK (p - 1) = true) :
    p ∣ q := by
  apply prime_dvd_of_affine_cover n q p hn h3 hv hp hpM
  intro a ha1 halt
  have hc := allResCovered_sound p maxK (p - 1) hcheck a ha1 (by omega)
  rcases hasCoverK_sound p a maxK hc with ⟨k, hkm, hprop⟩
  have h2k_le : 2 ^ k ≤ q := Nat.le_trans (Nat.pow_le_pow_right (by omega) hkm) hq_ge
  exact ⟨k, h2k_le, hprop⟩

-- Pure kernel primality proofs for 11, 13, 17, 19
def isPrimeBool (p : Nat) : Bool :=
  p ≥ 2 && (List.range p).all fun d => d < 2 || p % d != 0

theorem isPrime_of_bool (p : Nat) (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun d hd => ?_⟩
  have hd_pos := Nat.pos_of_dvd_of_pos hd (by omega)
  have hd_le := Nat.le_of_dvd (by omega) hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp : d = p
    · exact Or.inr hp
    · exfalso
      have hlt : d < p := by omega
      rcases h.2 d hlt with hlt2 | hmod
      · omega
      · exact hmod (Nat.mod_eq_zero_of_dvd hd)

theorem isPrime_11 : IsPrime 11 := isPrime_of_bool 11 (by decide)
theorem isPrime_13 : IsPrime 13 := isPrime_of_bool 13 (by decide)
theorem isPrime_17 : IsPrime 17 := isPrime_of_bool 17 (by decide)
theorem isPrime_19 : IsPrime 19 := isPrime_of_bool 19 (by decide)

theorem dvd_mul_of_coprime_dvd {a b q : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ q) (hb : b ∣ q) :
    a * b ∣ q := by
  rcases ha with ⟨t, ht⟩
  rw [ht] at hb
  have hcop' : Nat.Coprime b a := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hcop
  have hbt : b ∣ t := Nat.Coprime.dvd_of_dvd_mul_left hcop' hb
  rcases hbt with ⟨u, hu⟩
  exact ⟨u, by rw [ht, hu, Nat.mul_assoc]⟩

theorem coprime_of_prime_not_dvd {a p : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd a p = 1 := by
  rcases hp.2 (Nat.gcd a p) (Nat.gcd_dvd_right a p) with h1 | h2
  · exact h1
  · exact False.elim (hnd (h2 ▸ Nat.gcd_dvd_left a p))

/-- **Theorem 16A (Unconditional Primorial `11# = 2310 ∣ q`)**: -/
theorem primorial_11_dvd (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ 2 * n - 1) (h5 : 5 ∣ 2 * n - 1) (h7 : 7 ∣ 2 * n - 1) (h11 : 11 ∣ 2 * n - 1)
    (hv : IsValidPeriod n q) : 2310 ∣ q := by
  have h210 : 210 ∣ q := two_hundred_ten_dvd_of_isValidPeriod n q hn h3 h5 h7 hv
  have hq_ge : 2 ^ 7 ≤ q := by
    have hq_pos := hv.1
    have := Nat.le_of_dvd (by omega) h210
    omega
  have h11q : 11 ∣ q :=
    prime_dvd_of_allResCovered n q 11 7 hn h3 hv isPrime_11 h11 hq_ge (by decide)
  exact dvd_mul_of_coprime_dvd (coprime_of_prime_not_dvd isPrime_11 (by intro ⟨t, ht⟩; omega)) h210 h11q

/-- **Theorem 16B (Unconditional Primorial `13# = 30030 ∣ q`)**: -/
theorem primorial_13_dvd (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ 2 * n - 1) (h5 : 5 ∣ 2 * n - 1) (h7 : 7 ∣ 2 * n - 1)
    (h11 : 11 ∣ 2 * n - 1) (h13 : 13 ∣ 2 * n - 1)
    (hv : IsValidPeriod n q) : 30030 ∣ q := by
  have h2310 : 2310 ∣ q := primorial_11_dvd n q hn h3 h5 h7 h11 hv
  have hq_ge : 2 ^ 11 ≤ q := by
    have hq_pos := hv.1
    have := Nat.le_of_dvd (by omega) h2310
    omega
  have h13q : 13 ∣ q :=
    prime_dvd_of_allResCovered n q 13 11 hn h3 hv isPrime_13 h13 hq_ge (by decide)
  exact dvd_mul_of_coprime_dvd (coprime_of_prime_not_dvd isPrime_13 (by intro ⟨t, ht⟩; omega)) h2310 h13q

/-- **Theorem 16C (Unconditional Primorial `17# = 510510 ∣ q`)**: -/
theorem primorial_17_dvd (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ 2 * n - 1) (h5 : 5 ∣ 2 * n - 1) (h7 : 7 ∣ 2 * n - 1)
    (h11 : 11 ∣ 2 * n - 1) (h13 : 13 ∣ 2 * n - 1) (h17 : 17 ∣ 2 * n - 1)
    (hv : IsValidPeriod n q) : 510510 ∣ q := by
  have h30030 : 30030 ∣ q := primorial_13_dvd n q hn h3 h5 h7 h11 h13 hv
  have hq_ge : 2 ^ 8 ≤ q :=
    Nat.le_trans (by decide : 2 ^ 8 ≤ 30030) (Nat.le_of_dvd hv.1 h30030)
  have h17q : 17 ∣ q :=
    prime_dvd_of_allResCovered n q 17 8 hn h3 hv isPrime_17 h17 hq_ge (by decide)
  have hnd : ¬ (17 ∣ 30030) := fun h => absurd (Nat.mod_eq_zero_of_dvd h) (by decide)
  have hmul : 30030 * 17 ∣ q :=
    dvd_mul_of_coprime_dvd (coprime_of_prime_not_dvd isPrime_17 hnd) h30030 h17q
  have heq : 30030 * 17 = 510510 := by decide
  rwa [heq] at hmul

/-- **Theorem 16D (Unconditional Primorial `19# = 9699690 ∣ q`)**: -/
theorem primorial_19_dvd (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ 2 * n - 1) (h5 : 5 ∣ 2 * n - 1) (h7 : 7 ∣ 2 * n - 1)
    (h11 : 11 ∣ 2 * n - 1) (h13 : 13 ∣ 2 * n - 1) (h17 : 17 ∣ 2 * n - 1) (h19 : 19 ∣ 2 * n - 1)
    (hv : IsValidPeriod n q) : 9699690 ∣ q := by
  have h510510 : 510510 ∣ q := primorial_17_dvd n q hn h3 h5 h7 h11 h13 h17 hv
  have hq_ge : 2 ^ 17 ≤ q :=
    Nat.le_trans (by decide : 2 ^ 17 ≤ 510510) (Nat.le_of_dvd hv.1 h510510)
  have h19q : 19 ∣ q :=
    prime_dvd_of_allResCovered n q 19 17 hn h3 hv isPrime_19 h19 hq_ge (by decide)
  have hnd : ¬ (19 ∣ 510510) := fun h => absurd (Nat.mod_eq_zero_of_dvd h) (by decide)
  have hmul : 510510 * 19 ∣ q :=
    dvd_mul_of_coprime_dvd (coprime_of_prime_not_dvd isPrime_19 hnd) h510510 h19q
  have heq : 510510 * 19 = 9699690 := by decide
  rwa [heq] at hmul

/-- **Theorem 17 (Generic Forced-Prefix + One Prime Complete Resolution)**:
Whenever an even prefix `P ≥ 2` is forced to divide every valid period `q` of `n`
(e.g., `P ∈ {6, 30, 210, 2310, 30030, 510510, 9699690}`), and every prime divisor of
`2n - 1` either divides `P` or equals a single prime `p ∤ P`:
  - if `p ≤ 2 * P`, then `b(n) = P * p`;
  - if `2 * P < p`, then `b(n) = P`. -/
theorem isB_exact_of_forced_prefix_and_prime (n P p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ 2 * n - 1) (hP2 : 2 ≤ P) (hPev : P % 2 = 0)
    (hforced : ∀ q, IsValidPeriod n q → P ∣ q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp_not_P : ¬ (p ∣ P))
    (hsupp : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r ∣ P ∨ r = p) :
    (p ≤ 2 * P → IsB n (P * p)) ∧ (2 * P < p → IsB n P) := by
  constructor
  · intro hp_le
    refine ⟨?_, ?_⟩
    · have hp_ge2 := hp.1
      have hPp_pos : 1 ≤ P * p := Nat.mul_pos (by omega) (by omega)
      have hPp_ev : (P * p) % 2 = 0 := by
        have : P = 2 * (P / 2) := by omega
        rw [this, Nat.mul_assoc]; omega
      apply isValidPeriod_of_prefix_bound n (P * p) hn h3 hPp_pos hPp_ev
      intro r hr hrM
      left
      rcases hsupp r hr hrM with hrP | hreq
      · exact Nat.dvd_mul_right_of_dvd hrP p
      · rw [hreq]; exact Nat.dvd_mul_left p P
    · intro q' hq'1 hq'lt hv'
      have hPq' : P ∣ q' := hforced q' hv'
      have hq'P : P ≤ q' := Nat.le_of_dvd (by omega) hPq'
      have hpq' : p ∣ q' := by
        apply Classical.byContradiction
        intro hpnq'
        rcases no_unique_nondivisor_prime n q' p hn h3 hv' hp hpM (by omega) hpnq' with
          ⟨r, hr, hrM, hrne, _, hrnq'⟩
        rcases hsupp r hr hrM with hrP | rfl
        · exact hrnq' (Nat.dvd_trans hrP hPq')
        · exact hrne rfl
      have hcop : Nat.gcd P p = 1 := by
        rcases hp.2 (Nat.gcd P p) (Nat.gcd_dvd_right P p) with h1 | h2
        · exact h1
        · exact False.elim (hp_not_P (h2 ▸ Nat.gcd_dvd_left P p))
      have hPp_dvd : P * p ∣ q' := dvd_mul_of_coprime_dvd hcop hPq' hpq'
      have := Nat.le_of_dvd (by omega) hPp_dvd
      omega
  · intro hp_gt
    refine ⟨?_, ?_⟩
    · apply isValidPeriod_of_prefix_bound n P hn h3 (by omega) hPev
      intro r hr hrM
      rcases hsupp r hr hrM with hrP | rfl
      · exact Or.inl hrP
      · exact Or.inr hp_gt
    · intro q' hq'1 hq'lt hv'
      have hPq' : P ∣ q' := hforced q' hv'
      have := Nat.le_of_dvd (by omega) hPq'
      omega


/-! ## Section 11: Clean-Multiplier Period Compression & Unconditional Structure of `b(n)` -/

theorem gcd_mul_clean_gt_one_iff {d x M : Nat} (hM : 0 < M)
    (hclean : ¬ (Nat.gcd d M > 1)) :
    Nat.gcd (d * x) M > 1 ↔ Nat.gcd x M > 1 := by
  rw [gcd_gt_one_iff_exists_prime hM, gcd_gt_one_iff_exists_prime hM]
  constructor
  · rintro ⟨p, hp, hpdx, hpM⟩
    rcases prime_dvd_mul hp hpdx with hpd | hpx
    · exfalso
      apply hclean
      rw [gcd_gt_one_iff_exists_prime hM]
      exact ⟨p, hp, hpd, hpM⟩
    · exact ⟨p, hp, hpx, hpM⟩
  · rintro ⟨p, hp, hpx, hpM⟩
    exact ⟨p, hp, Nat.dvd_mul_left_of_dvd hpx d, hpM⟩

/-- **Clean-Multiplier Period Compression Principle**:
If `d * q'` is a valid period (for `3 ∣ 2n - 1`), `q'` is even (`q' ≥ 1`), and `gcd(d, 2n - 1) = 1`,
then `q'` itself is already a valid period! -/
theorem isValidPeriod_of_clean_mul_validPeriod {n d q' : Nat} (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hd_pos : 1 ≤ d)
    (hclean : ¬ (Nat.gcd d (2 * n - 1) > 1))
    (hq'_pos : 1 ≤ q') (hq'_ev : q' % 2 = 0)
    (hv : IsValidPeriod n (d * q')) :
    IsValidPeriod n q' := by
  rw [isValidPeriod_iff_coprime_of_dvd_three n (d * q') hn h3] at hv
  rw [isValidPeriod_iff_coprime_of_dvd_three n q' hn h3]
  refine ⟨hq'_pos, hq'_ev, fun j hj1 hjq' => ?_⟩
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have hdj1 : 1 ≤ d * j := Nat.mul_pos hd_pos hj1
  have hdj_le : d * j ≤ d * q' := Nat.mul_le_mul_left d hjq'
  have hiff := hv.2.2 (d * j) hdj1 hdj_le
  have hsum : d * j + d * q' = d * (j + q') := (Nat.mul_add d j q').symm
  rw [hsum, gcd_mul_clean_gt_one_iff hM hclean, gcd_mul_clean_gt_one_iff hM hclean] at hiff
  exact hiff

/-- **Theorem 26 (2-Adic Period Halving)**:
Whenever `3 ∣ (2n - 1)`, `q` is a valid period, and `4 ∣ q`, `q / 2` is ALSO a valid period. -/
theorem isValidPeriod_div_two_of_four_dvd (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) (h4 : 4 ∣ q) :
    IsValidPeriod n (q / 2) := by
  have hq1 : 1 ≤ q := hv.1
  rcases h4 with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by omega
  have h2_clean : ¬ (Nat.gcd 2 (2 * n - 1) > 1) := by
    simpa using gcd_pow_two_odd_eq_one 1 n hn
  have hq_eq : 2 * (q / 2) = q := by omega
  rw [← hq_eq] at hv
  exact isValidPeriod_of_clean_mul_validPeriod hn h3 (by omega) h2_clean (by omega) (by omega) hv

/-- **Theorem 27 (Unconditional 2-Adic Exactness of `b(n)`: `4 ∤ b(n)` and `b(n) ≡ 2 (mod 4)`)**:
For EVERY `n ≥ 1` (completely unconditionally, with zero divisibility hypotheses!) and
every `q` satisfying `IsB n q`, `4 ∤ q` and `q % 4 = 2`. -/
theorem four_not_dvd_isB (n q : Nat) (hn : 1 ≤ n) (hb : IsB n q) :
    ¬ (4 ∣ q) ∧ q % 4 = 2 := by
  have hev : q % 2 = 0 := even_of_isValidPeriod hb.1
  have hnot4 : ¬ (4 ∣ q) := by
    intro h4
    by_cases h3 : 3 ∣ (2 * n - 1)
    · have hv_half := isValidPeriod_div_two_of_four_dvd n q hn h3 hb.1 h4
      have hq1 : 1 ≤ q := hb.1.1
      rcases h4 with ⟨m, hm⟩
      exact hb.2 (q / 2) (by omega) (by omega) hv_half
    · have hb2 := isB_two_of_not_dvd_three n hn h3
      have hq_eq_2 : q = 2 := by
        by_cases hlt : 2 < q
        · exact False.elim (hb.2 2 (by omega) hlt hb2.1)
        · have := hb.1.1; have := even_of_isValidPeriod hb.1; omega
      rcases h4 with ⟨m, hm⟩
      omega
  refine ⟨hnot4, ?_⟩
  by_cases hm0 : q % 4 = 0
  · exact False.elim (hnot4 (Nat.dvd_of_mod_eq_zero hm0))
  · omega

/-- **Theorem 28 (Clean Odd-Divisor Period Compression)**:
Whenever `3 ∣ (2n - 1)`, `q` is a valid period, `d ∣ q`, and `gcd(d, 2n - 1) = 1` with `d` odd,
`q / d` is also a valid period. -/
theorem isValidPeriod_div_clean_odd (n q d : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hd : d ∣ q) (hd_odd : d % 2 = 1) (hclean : ¬ (Nat.gcd d (2 * n - 1) > 1)) :
    IsValidPeriod n (q / d) := by
  have hq1 : 1 ≤ q := hv.1
  have hev : q % 2 = 0 := even_of_isValidPeriod hv
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hq1
  rcases hd with ⟨q', hq'⟩
  have hq'_pos : 1 ≤ q' := by
    by_cases h0 : q' = 0
    · rw [h0, Nat.mul_zero] at hq'; omega
    · omega
  have hq'_ev : q' % 2 = 0 := by
    have : (d * q') % 2 = 0 := hq' ▸ hev
    rw [Nat.mul_mod, hd_odd] at this
    omega
  have hdiv_eq : q / d = q' := by
    rw [hq', Nat.mul_div_cancel_left _ hd_pos]
  rw [hdiv_eq]
  rw [hq'] at hv
  exact isValidPeriod_of_clean_mul_validPeriod hn h3 hd_pos hclean hq'_pos hq'_ev hv

/-- **Theorem 29 (Unconditional Prime-Support Containment of `b(n)`)**:
For EVERY `n ≥ 1` (unconditionally!) and `IsB n q`, every prime factor `p ∣ q` satisfies
`p = 2 ∨ p ∣ (2n - 1)`. -/
theorem isB_prime_dvd_two_or_odd_part (n q : Nat) (hn : 1 ≤ n) (hb : IsB n q) :
    ∀ p, IsPrime p → p ∣ q → p = 2 ∨ p ∣ (2 * n - 1) := by
  intro p hp hpq
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    by_cases h3 : 3 ∣ (2 * n - 1)
    · apply Classical.byContradiction
      intro hpnM
      have hp_ge2 := hp.1
      have hp_odd : p % 2 = 1 := by
        by_cases hev : p % 2 = 0
        · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero hev) with h1 | h2 <;> omega
        · omega
      have hp_clean : ¬ (Nat.gcd p (2 * n - 1) > 1) := by
        rw [gcd_gt_one_iff_exists_prime (odd_pos n hn)]
        rintro ⟨r, hr, hrp, hrM⟩
        rcases hp.2 r hrp with rfl | rfl
        · exact absurd hr.1 (by omega)
        · exact hpnM hrM
      have hv_div := isValidPeriod_div_clean_odd n q p hn h3 hb.1 hpq hp_odd hp_clean
      rcases hpq with ⟨q', hq'⟩
      have hq1 : 1 ≤ q := hb.1.1
      have hq'_pos : 1 ≤ q' := by
        by_cases h0 : q' = 0
        · rw [h0, Nat.mul_zero] at hq'; omega
        · omega
      have hdiv_eq : q / p = q' := by
        rw [hq', Nat.mul_div_cancel_left _ (by omega)]
      have hlt : q / p < q := by
        rw [hdiv_eq, hq']
        have : 1 * q' < p * q' := Nat.mul_lt_mul_of_pos_right (by omega) hq'_pos
        simpa using this
      exact hb.2 (q / p) (by omega) hlt hv_div
    · have hb2 := isB_two_of_not_dvd_three n hn h3
      have hq_eq_2 : q = 2 := by
        by_cases hlt : 2 < q
        · exact False.elim (hb.2 2 (by omega) hlt hb2.1)
        · have := hb.1.1; have := even_of_isValidPeriod hb.1; omega
      rw [hq_eq_2] at hpq
      have := hp.1
      have := Nat.le_of_dvd (by omega) hpq
      omega

end OeisA380328
