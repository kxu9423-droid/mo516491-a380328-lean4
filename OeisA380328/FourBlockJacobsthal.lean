import OeisA380328.PrimorialCascade

namespace OeisA380328

/-! ## Section 12: Four-Block Half-Period Rigidity & The Four Non-Divisor Primes Theorem -/

/-- **Theorem 30 (Global Four-Block Half-Period Rigidity)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)` and every valid period `q`, writing `u = q / 2`,
coprimality to `2n - 1` is strictly `u`-periodic across ALL FOUR blocks `[1, 4u] = [1, 2q]`:
for every `1 ≤ x ≤ 3 * u`, `gcd(x, 2n - 1) > 1 ↔ gcd(x + u, 2n - 1) > 1`. -/
theorem half_period_coprime_periodic (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) :
    ∀ x, 1 ≤ x → x ≤ 3 * (q / 2) →
      (Nat.gcd x (2 * n - 1) > 1 ↔ Nat.gcd (x + q / 2) (2 * n - 1) > 1) := by
  have hev : q % 2 = 0 := even_of_isValidPeriod hv
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have h2_clean : ¬ (Nat.gcd 2 (2 * n - 1) > 1) := by
    simpa using gcd_pow_two_odd_eq_one 1 n hn
  rw [isValidPeriod_iff_coprime_of_dvd_three n q hn h3] at hv
  rcases hv with ⟨hq1, _, hiff⟩
  let u := q / 2
  have hq_eq : q = 2 * u := by omega
  -- Step 1: Prove for 1 ≤ i ≤ u via 2*i ∈ [1, q] and 2*i + q = 2*(i + u)
  have h_block1 : ∀ i, 1 ≤ i → i ≤ u →
      (Nat.gcd i (2 * n - 1) > 1 ↔ Nat.gcd (i + u) (2 * n - 1) > 1) := by
    intro i hi1 hiu
    have h2i_iff := hiff (2 * i) (by omega) (by omega)
    have hsum : 2 * i + q = 2 * (i + u) := by omega
    rw [hsum, gcd_mul_clean_gt_one_iff hM h2_clean, gcd_mul_clean_gt_one_iff hM h2_clean] at h2i_iff
    exact h2i_iff
  intro x hx1 hx3u
  by_cases h1 : x ≤ u
  · exact h_block1 x hx1 h1
  · by_cases h2 : x ≤ 2 * u
    · -- Block 2 -> Block 3: x = i + u with 1 ≤ i ≤ u, x + u = i + q
      let i := x - u
      have hi1 : 1 ≤ i := by omega
      have hiu : i ≤ u := by omega
      have hx_eq : x = i + u := by omega
      have hxu_eq : i + u + q / 2 = i + q := by omega
      rw [hx_eq, hxu_eq]
      exact (h_block1 i hi1 hiu).symm.trans (hiff i hi1 (by omega))
    · -- Block 3 -> Block 4: x = i + q with 1 ≤ i ≤ u, x + u = (i + u) + q
      let i := x - 2 * u
      have hi1 : 1 ≤ i := by omega
      have hiu : i ≤ u := by omega
      have hx_eq : x = i + q := by omega
      have hxu_eq : i + q + q / 2 = (i + u) + q := by omega
      rw [hx_eq, hxu_eq]
      exact (hiff i hi1 (by omega)).symm.trans
        ((h_block1 i hi1 hiu).trans (hiff (i + u) (by omega) (by omega)))

theorem half_period_four_blocks (n q r c : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hr1 : 1 ≤ r) (hru : r ≤ q / 2) (hc : c ≤ 3) :
    Nat.gcd (r + c * (q / 2)) (2 * n - 1) > 1 ↔ Nat.gcd r (2 * n - 1) > 1 := by
  have hstep := half_period_coprime_periodic n q hn h3 hv
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp
  · simpa using (hstep r hr1 (by omega)).symm
  · have h1 := hstep r hr1 (by omega)
    have h2 := hstep (r + q / 2) (by omega) (by omega)
    have heq : r + 2 * (q / 2) = r + q / 2 + q / 2 := by omega
    rw [heq]; exact (h1.trans h2).symm
  · have h1 := hstep r hr1 (by omega)
    have h2 := hstep (r + q / 2) (by omega) (by omega)
    have h3s := hstep (r + q / 2 + q / 2) (by omega) (by omega)
    have heq : r + 3 * (q / 2) = r + q / 2 + q / 2 + q / 2 := by omega
    rw [heq]; exact ((h1.trans h2).trans h3s).symm

/-- **Theorem 31 (Elimination of `(3q/8, 2q]` for the Smallest Non-Divisor Prime)**:
If `3 ∣ (2n - 1)`, `q` is a valid period, and `p ≤ 2*q` is the smallest prime dividing
`2n - 1` with `p ∤ q`, then `8 * p < 3 * q` (`p < 3q / 8`). -/
theorem no_smallest_nondivisor_above_three_eighths (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q) :
    8 * p < 3 * q := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have h3u : 3 ∣ u := by rcases h6 with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hu_ge3 : 3 ≤ u := by rcases h3u with ⟨t, ht⟩; have := hv.1; omega
  have hp_ne2 : p ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hpM)
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  apply Classical.byContradiction
  intro hnot
  have hge : 3 * u ≤ 4 * p := by omega
  by_cases hpu : u < p
  · -- Case 1: u < p ≤ 4 * u
    have hp_not_u : ¬ (u ∣ p) := by
      intro hup
      rcases hp.2 u hup with h1 | h2
      · omega
      · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left u 2)
    let r := p % u
    let c := p / u
    have hr_lt : r < u := Nat.mod_lt p (by omega)
    have hr_ne0 : r ≠ 0 := fun hr0 => hp_not_u (Nat.dvd_of_mod_eq_zero hr0)
    have hc_le3 : c ≤ 3 := by
      by_cases hc4 : 4 ≤ c
      · have hdiv : u * c + r = p := Nat.div_add_mod p u
        have hmul : u * 4 ≤ u * c := Nat.mul_le_mul_left u hc4
        omega
      · omega
    have hp_eq : r + c * u = p := by
      have hdiv : u * c + r = p := Nat.div_add_mod p u
      rw [Nat.mul_comm] at hdiv; omega
    have hiff := half_period_four_blocks n q r c hn h3 hv (by omega) (by omega) hc_le3
    have hr_gcd : Nat.gcd r (2 * n - 1) > 1 := by
      apply hiff.mp
      rw [hp_eq, gcd_gt_one_iff_exists_prime hM]
      exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
    rw [gcd_gt_one_iff_exists_prime hM] at hr_gcd
    rcases hr_gcd with ⟨ℓ, hℓ, hℓr, hℓM⟩
    have hℓ_lt : ℓ < p := by have := Nat.le_of_dvd (by omega) hℓr; omega
    have hℓq : ℓ ∣ q := hmin ℓ hℓ hℓM hℓ_lt
    rw [hq_eq] at hℓq
    rcases prime_dvd_mul hℓ hℓq with hℓ2 | hℓu
    · have : ℓ = 2 := by have := hℓ.1; have := Nat.le_of_dvd (by omega) hℓ2; omega
      exact two_not_dvd_odd n hn (this ▸ hℓM)
    · have hℓp : ℓ ∣ p := by
        rw [← hp_eq]
        exact Nat.dvd_add hℓr (Nat.dvd_mul_left_of_dvd hℓu c)
      rcases hp.2 ℓ hℓp with h1 | h2
      · have := hℓ.1; omega
      · omega
  · -- Case 2: p ≤ u and 3 * u ≤ 4 * p
    have hp_lt_u : p < u := by
      by_cases heq : p = u
      · exact False.elim (hpnq (hq_eq ▸ heq ▸ Nat.dvd_mul_left p 2))
      · omega
    have hneq_3u : 3 * u ≠ 4 * p := by
      intro heq
      have hp_dvd_4p : p ∣ 4 * p := Nat.dvd_mul_left p 4
      rw [← heq] at hp_dvd_4p
      rcases prime_dvd_mul hp hp_dvd_4p with hp3 | hpu'
      · have hp_eq3 : p = 3 := by
          have := hp.1; have := Nat.le_of_dvd (by omega) hp3; omega
        exact hpnq (hq_eq ▸ hp_eq3 ▸ Nat.dvd_mul_left_of_dvd h3u 2)
      · exact hpnq (hq_eq ▸ Nat.dvd_mul_left_of_dvd hpu' 2)
    let r := 4 * p - 3 * u
    have hr1 : 1 ≤ r := by omega
    have hr_lt_p : r < p := by omega
    have hr_eq : r + 3 * u = 4 * p := by omega
    have hiff := half_period_four_blocks n q r 3 hn h3 hv hr1 (by omega) (by omega)
    have hr_gcd : Nat.gcd r (2 * n - 1) > 1 := by
      apply hiff.mp
      rw [hr_eq, gcd_gt_one_iff_exists_prime hM]
      exact ⟨p, hp, Nat.dvd_mul_left p 4, hpM⟩
    rw [gcd_gt_one_iff_exists_prime hM] at hr_gcd
    rcases hr_gcd with ⟨ℓ, hℓ, hℓr, hℓM⟩
    have hℓ_lt : ℓ < p := by have := Nat.le_of_dvd (by omega) hℓr; omega
    have hℓq : ℓ ∣ q := hmin ℓ hℓ hℓM hℓ_lt
    rw [hq_eq] at hℓq
    rcases prime_dvd_mul hℓ hℓq with hℓ2 | hℓu
    · have : ℓ = 2 := by have := hℓ.1; have := Nat.le_of_dvd (by omega) hℓ2; omega
      exact two_not_dvd_odd n hn (this ▸ hℓM)
    · have hℓ_4p : ℓ ∣ 4 * p := by
        rw [← hr_eq]
        exact Nat.dvd_add hℓr (Nat.dvd_mul_left_of_dvd hℓu 3)
      have hℓ_ne2 : ℓ ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hℓM)
      have h4_eq : 4 * p = 2 * (2 * p) := by omega
      rw [h4_eq] at hℓ_4p
      rcases prime_dvd_mul hℓ hℓ_4p with hℓ2 | hℓ_2p
      · have := hℓ.1; have := Nat.le_of_dvd (by omega) hℓ2; omega
      · rcases prime_dvd_mul hℓ hℓ_2p with hℓ2' | hℓp
        · have := hℓ.1; have := Nat.le_of_dvd (by omega) hℓ2'; omega
        · rcases hp.2 ℓ hℓp with h1 | h2
          · have := hℓ.1; omega
          · omega

/-- **Theorem 32 (The Four Non-Divisor Primes Theorem)**:
If `3 ∣ (2n - 1)`, `q` is a valid period, and there exists a prime `p ∣ (2n - 1)` with
`p ≤ 2 * q` and `p ∤ q`, then there exist THREE OTHER pairwise distinct primes `p1, p2, p3`
dividing `2n - 1` with `p1, p2, p3 ≤ 2 * q` and `p1, p2, p3 ∤ q` (so at least FOUR distinct
non-divisor primes in `[1, 2q]` exist simultaneously!). -/
theorem at_least_four_nondivisor_primes (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q)) :
    ∃ p1 p2 p3,
      IsPrime p1 ∧ p1 ∣ (2 * n - 1) ∧ p1 ≤ 2 * q ∧ ¬ (p1 ∣ q) ∧
      IsPrime p2 ∧ p2 ∣ (2 * n - 1) ∧ p2 ≤ 2 * q ∧ ¬ (p2 ∣ q) ∧
      IsPrime p3 ∧ p3 ∣ (2 * n - 1) ∧ p3 ≤ 2 * q ∧ ¬ (p3 ∣ q) ∧
      p1 ≠ p ∧ p2 ≠ p ∧ p3 ≠ p ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have h3u : 3 ∣ u := by rcases h6 with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hu_ge3 : 3 ≤ u := by rcases h3u with ⟨t, ht⟩; have := hv.1; omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have hp_not_u : ¬ (u ∣ p) := by
    intro hup
    rcases hp.2 u hup with h1 | h2
    · omega
    · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left u 2)
  let r := p % u
  let cp := p / u
  have hr_lt : r < u := Nat.mod_lt p (by omega)
  have hr1 : 1 ≤ r := by
    by_cases hr0 : r = 0
    · exact False.elim (hp_not_u (Nat.dvd_of_mod_eq_zero hr0))
    · omega
  have hcp_le3 : cp ≤ 3 := by
    by_cases hc4 : 4 ≤ cp
    · have hdiv : u * cp + r = p := Nat.div_add_mod p u
      have hmul : u * 4 ≤ u * cp := Nat.mul_le_mul_left u hc4
      omega
    · omega
  have hp_eq : r + cp * u = p := by
    have hdiv : u * cp + r = p := Nat.div_add_mod p u
    rw [Nat.mul_comm] at hdiv; omega
  -- Helper: for any c ≤ 3, r + c * u has a prime factor Pc ∣ M with Pc ≤ 2*q and Pc ∤ q
  have hex_factor : ∀ c, c ≤ 3 →
      ∃ Pc, IsPrime Pc ∧ Pc ∣ (2 * n - 1) ∧ Pc ≤ 2 * q ∧ ¬ (Pc ∣ q) ∧ Pc ∣ (r + c * u) := by
    intro c hc
    have hiff := half_period_four_blocks n q r c hn h3 hv hr1 (by omega) hc
    have hcp_iff := half_period_four_blocks n q r cp hn h3 hv hr1 (by omega) hcp_le3
    have hgcd : Nat.gcd (r + c * u) (2 * n - 1) > 1 := by
      apply hiff.mpr
      apply hcp_iff.mp
      rw [hp_eq, gcd_gt_one_iff_exists_prime hM]
      exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
    rw [gcd_gt_one_iff_exists_prime hM] at hgcd
    rcases hgcd with ⟨Pc, hPc, hPcx, hPcM⟩
    have hPc_le : Pc ≤ 2 * q := by
      have hcu : c * u ≤ 3 * u := Nat.mul_le_mul_right u hc
      have := Nat.le_of_dvd (by omega) hPcx; omega
    have hPc_nq : ¬ (Pc ∣ q) := by
      intro hPcq
      rw [hq_eq] at hPcq
      rcases prime_dvd_mul hPc hPcq with hPc2 | hPcu
      · have : Pc = 2 := by have := hPc.1; have := Nat.le_of_dvd (by omega) hPc2; omega
        exact two_not_dvd_odd n hn (this ▸ hPcM)
      · have hPcr : Pc ∣ r := (Nat.dvd_add_left (Nat.dvd_mul_left_of_dvd hPcu c)).mp hPcx
        have hPcp : Pc ∣ p := by
          rw [← hp_eq]; exact Nat.dvd_add hPcr (Nat.dvd_mul_left_of_dvd hPcu cp)
        rcases hp.2 Pc hPcp with h1 | h2
        · have := hPc.1; omega
        · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left_of_dvd hPcu 2)
    exact ⟨Pc, hPc, hPcM, hPc_le, hPc_nq, hPcx⟩
  -- Helper: two distinct blocks c1 < c2 ≤ 3 CANNOT share a non-divisor prime factor dividing M!
  have hdisj : ∀ c1 c2 Q, c1 < c2 → c2 ≤ 3 → IsPrime Q → Q ∣ (2 * n - 1) → ¬ (Q ∣ q) →
      Q ∣ (r + c1 * u) → Q ∣ (r + c2 * u) → False := by
    intro c1 c2 Q hc12 hc2 hQ hQM hQnq hd1 hd2
    have hsub : (r + c2 * u) - (r + c1 * u) = (c2 - c1) * u := by
      have : c1 * u + (c2 - c1) * u = c2 * u := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have hd_diff : Q ∣ (c2 - c1) * u := hsub ▸ Nat.dvd_sub hd2 hd1
    have hQ_ne2 : Q ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hQM)
    have hdiff_cases : c2 - c1 = 1 ∨ c2 - c1 = 2 ∨ c2 - c1 = 3 := by omega
    rcases hdiff_cases with hd | hd | hd
    · rw [hd, Nat.one_mul] at hd_diff
      exact hQnq (hq_eq ▸ Nat.dvd_mul_left_of_dvd hd_diff 2)
    · rw [hd, ← hq_eq] at hd_diff
      exact hQnq hd_diff
    · rw [hd] at hd_diff
      rcases prime_dvd_mul hQ hd_diff with hQ3 | hQu
      · have hQ_eq3 : Q = 3 := by
          have := hQ.1; have := Nat.le_of_dvd (by omega) hQ3; omega
        exact hQnq (hq_eq ▸ hQ_eq3 ▸ Nat.dvd_mul_left_of_dvd h3u 2)
      · exact hQnq (hq_eq ▸ Nat.dvd_mul_left_of_dvd hQu 2)
  rcases hex_factor 0 (by omega) with ⟨P0, hP0, hP0M, hP0le, hP0nq, hP0d⟩
  rcases hex_factor 1 (by omega) with ⟨P1, hP1, hP1M, hP1le, hP1nq, hP1d⟩
  rcases hex_factor 2 (by omega) with ⟨P2, hP2, hP2M, hP2le, hP2nq, hP2d⟩
  rcases hex_factor 3 (by omega) with ⟨P3, hP3, hP3M, hP3le, hP3nq, hP3d⟩
  have h01 : P0 ≠ P1 := fun h => hdisj 0 1 P0 (by omega) (by omega) hP0 hP0M hP0nq hP0d (h ▸ hP1d)
  have h02 : P0 ≠ P2 := fun h => hdisj 0 2 P0 (by omega) (by omega) hP0 hP0M hP0nq hP0d (h ▸ hP2d)
  have h03 : P0 ≠ P3 := fun h => hdisj 0 3 P0 (by omega) (by omega) hP0 hP0M hP0nq hP0d (h ▸ hP3d)
  have h12 : P1 ≠ P2 := fun h => hdisj 1 2 P1 (by omega) (by omega) hP1 hP1M hP1nq hP1d (h ▸ hP2d)
  have h13 : P1 ≠ P3 := fun h => hdisj 1 3 P1 (by omega) (by omega) hP1 hP1M hP1nq hP1d (h ▸ hP3d)
  have h23 : P2 ≠ P3 := fun h => hdisj 2 3 P2 (by omega) (by omega) hP2 hP2M hP2nq hP2d (h ▸ hP3d)
  have hcp_cases : cp = 0 ∨ cp = 1 ∨ cp = 2 ∨ cp = 3 := match cp, hcp_le3 with
    | 0, _ => Or.inl rfl
    | 1, _ => Or.inr (Or.inl rfl)
    | 2, _ => Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => Or.inr (Or.inr (Or.inr rfl))
  rcases hcp_cases with hcp0 | hcp1 | hcp2 | hcp3
  · have hP0_eq : P0 = p := by
      rw [hcp0] at hp_eq; rw [hp_eq] at hP0d
      rcases hp.2 P0 hP0d with h1 | h2
      · have := hP0.1; omega
      · exact h2
    subst hP0_eq
    exact ⟨P1, P2, P3, hP1, hP1M, hP1le, hP1nq, hP2, hP2M, hP2le, hP2nq,
      hP3, hP3M, hP3le, hP3nq, h01.symm, h02.symm, h03.symm, h12, h13, h23⟩
  · have hP1_eq : P1 = p := by
      rw [hcp1] at hp_eq; rw [hp_eq] at hP1d
      rcases hp.2 P1 hP1d with h1 | h2
      · have := hP1.1; omega
      · exact h2
    subst hP1_eq
    exact ⟨P0, P2, P3, hP0, hP0M, hP0le, hP0nq, hP2, hP2M, hP2le, hP2nq,
      hP3, hP3M, hP3le, hP3nq, h01, h12.symm, h13.symm, h02, h03, h23⟩
  · have hP2_eq : P2 = p := by
      rw [hcp2] at hp_eq; rw [hp_eq] at hP2d
      rcases hp.2 P2 hP2d with h1 | h2
      · have := hP2.1; omega
      · exact h2
    subst hP2_eq
    exact ⟨P0, P1, P3, hP0, hP0M, hP0le, hP0nq, hP1, hP1M, hP1le, hP1nq,
      hP3, hP3M, hP3le, hP3nq, h02, h12, h23.symm, h01, h03, h13⟩
  · have hP3_eq : P3 = p := by
      rw [hcp3] at hp_eq; rw [hp_eq] at hP3d
      rcases hp.2 P3 hP3d with h1 | h2
      · have := hP3.1; omega
      · exact h2
    subst hP3_eq
    exact ⟨P0, P1, P2, hP0, hP0M, hP0le, hP0nq, hP1, hP1M, hP1le, hP1nq,
      hP2, hP2M, hP2le, hP2nq, h03, h13, h23, h01, h02, h12⟩

/-- **Theorem 33 (Universal Divisibility Property for Arbitrary 3-Prime Extensions)**:
For ANY forced divisor `Q0 ∣ q` of a valid period `q`, if `2n - 1` has AT MOST THREE
prime factors `(a, b, c)` outside `Q0` (including `a = 23`!), then EVERY prime `p ∣ (2n - 1)`
with `p ≤ 2 * q` MUST divide `q` — unconditionally establishing all 3 conjectures of
MathOverflow #516491 (via Theorem 6) for every 3-prime extension family! -/
theorem divisibility_of_at_most_three_extra_primes (n q Q0 a b c : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) (hQ0 : Q0 ∣ q)
    (hsupp : ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ∣ Q0 ∨ r = a ∨ r = b ∨ r = c) :
    ∀ p, IsPrime p → p ∣ (2 * n - 1) → p ≤ 2 * q → p ∣ q := by
  intro p hp hpM hp2q
  apply Classical.byContradiction
  intro hpnq
  rcases at_least_four_nondivisor_primes n q p hn h3 hv hp hpM hp2q hpnq with
    ⟨p1, p2, p3, hp1, hp1M, _, hp1nq, hp2, hp2M, _, hp2nq, hp3, hp3M, _, hp3nq,
     h10, h20, h30, h12, h13, h23⟩
  have hmem : ∀ x, IsPrime x → x ∣ (2 * n - 1) → ¬ (x ∣ q) → x = a ∨ x = b ∨ x = c := by
    intro x hx hxM hxnq
    rcases hsupp x hx hxM with hxQ0 | hrest
    · exact False.elim (hxnq (Nat.dvd_trans hxQ0 hQ0))
    · exact hrest
  have hm0 := hmem p hp hpM hpnq
  have hm1 := hmem p1 hp1 hp1M hp1nq
  have hm2 := hmem p2 hp2 hp2M hp2nq
  have hm3 := hmem p3 hp3 hp3M hp3nq
  rcases hm0 with rfl | rfl | rfl <;>
    rcases hm1 with h1a | h1b | h1c <;>
    rcases hm2 with h2a | h2b | h2c <;>
    rcases hm3 with h3a | h3b | h3c <;>
    omega



/-- **Theorem 34 (Unbounded 4-Block Doubling Orbit Cleanliness)**:
Fusing Carbon's 4-block half-period rigidity (`half_period_coprime_periodic`) with
doubling by `2`: for every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q`
(writing `u = q / 2`), EVERY `k : Nat` (NO upper bound on `k`!) and EVERY `c ≤ 3`,
`(2^k % u) + c * u` is coprime to `2n - 1`. -/
theorem pow_two_mod_u_clean (n q : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q) :
    ∀ k c, c ≤ 3 → ¬ (Nat.gcd ((2 ^ k) % (q / 2) + c * (q / 2)) (2 * n - 1) > 1) := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have h2_clean : ¬ (Nat.gcd 2 (2 * n - 1) > 1) := by
    simpa using gcd_pow_two_odd_eq_one 1 n hn
  let u := q / 2
  have hu_ge3 : 3 ≤ u := by rcases h6 with ⟨t, ht⟩; have := hv.1; omega
  -- First prove by induction on k that 1 ≤ (2^k % u) and (2^k % u) is clean!
  have hbase : ∀ k, 1 ≤ (2 ^ k) % u ∧ ¬ (Nat.gcd ((2 ^ k) % u) (2 * n - 1) > 1) := by
    intro k
    induction k with
    | zero =>
      have h1 : (2 ^ 0) % u = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      exact ⟨by omega, by simp⟩
    | succ k ih =>
      rcases ih with ⟨hr1, hrclean⟩
      let r := (2 ^ k) % u
      have hr_lt : r < u := Nat.mod_lt _ (by omega)
      have h2r_clean : ¬ (Nat.gcd (2 * r) (2 * n - 1) > 1) := by
        rw [gcd_mul_clean_gt_one_iff hM h2_clean]
        exact hrclean
      have hmod_eq : (2 ^ (k + 1)) % u = (2 * r) % u := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
        simp [r, Nat.mul_mod]
      rw [hmod_eq]
      by_cases hlt : 2 * r < u
      · rw [Nat.mod_eq_of_lt hlt]
        exact ⟨by omega, h2r_clean⟩
      · have h2r_ne_u : 2 * r ≠ u := by
          intro heq
          -- 2 * r = u implies 2 ∣ u, wait: if 4 | q then u is even, could 2 * r = u?
          -- Actually if 2 * r = u, then 2^(k+1) % u = 0, so u ∣ 2^(k+1), impossible since 3 ∣ u!
          have h3u : 3 ∣ u := by rcases h6 with ⟨t, ht⟩; exact ⟨t, by omega⟩
          have hu_dvd : u ∣ 2 ^ (k + 1) := Nat.dvd_of_mod_eq_zero (by rw [hmod_eq, heq, Nat.mod_self])
          have h3_dvd : 3 ∣ 2 ^ (k + 1) := Nat.dvd_trans h3u hu_dvd
          have hgt : Nat.gcd (2 ^ (k + 1)) (2 * n - 1) > 1 := by
            rw [gcd_gt_one_iff_exists_prime hM]
            exact ⟨3, isPrime_three, h3_dvd, h3⟩
          exact gcd_pow_two_odd_eq_one (k + 1) n hn hgt
        have hlt2 : 2 * r - u < u := by omega
        have hmod_sub : (2 * r) % u = 2 * r - u := by
          have hsub : 2 * r = (2 * r - u) + u := by omega
          calc (2 * r) % u = ((2 * r - u) + u) % u := by rw [← hsub]
            _ = (2 * r - u) % u := Nat.add_mod_right _ _
            _ = 2 * r - u := Nat.mod_eq_of_lt hlt2
        rw [hmod_sub]
        refine ⟨by omega, ?_⟩
        have hstep := half_period_coprime_periodic n q hn h3 hv (2 * r - u) (by omega) (by omega)
        have hsum : 2 * r - u + q / 2 = 2 * r := by omega
        rw [hsum] at hstep
        intro hgt
        exact h2r_clean (hstep.mp hgt)
  intro k c hc
  rcases hbase k with ⟨hr1, hrclean⟩
  have hr_le : (2 ^ k) % u ≤ u := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  have h4 := half_period_four_blocks n q ((2 ^ k) % u) c hn h3 hv hr1 hr_le hc
  intro hgt
  exact hrclean (h4.mp hgt)


/-- **Theorem 35 (Exact Jacobsthal-Function Reduction)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q` (writing `u = q / 2`),
and every prime `p ∣ (2n - 1)` with `p ∤ q`:
for EVERY `m : Nat` satisfying `u < m * p` and `m * p ≤ 4 * u`, there exists a prime
`r ≠ p` dividing `2n - 1` such that `r ∣ (m * p - u)` (and `r ≤ 3 * u`).
Hence `{m * p - u}` gives a run of `⌊4u/p⌋ - ⌊u/p⌋ ≥ ⌊3u/p⌋` consecutive integers
(after inverting `p` modulo `(2n - 1)/p`) all non-coprime to `rad((2n - 1)/p)`,
forcing Jacobsthal's function to satisfy `g(rad((2n - 1)/p)) > ⌊3u / p⌋`. -/
theorem jacobsthal_run_of_nondivisor_prime (n q p m : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hpnq : ¬ (p ∣ q))
    (hlo : q / 2 < m * p) (hhi : m * p ≤ 4 * (q / 2)) :
    ∃ r, IsPrime r ∧ r ∣ (2 * n - 1) ∧ r ≠ p ∧ r ≤ 3 * (q / 2) ∧ r ∣ (m * p - q / 2) := by
  have hev : q % 2 = 0 := even_of_isValidPeriod hv
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  let u := q / 2
  have hq_eq : q = 2 * u := by omega
  have hx1 : 1 ≤ m * p - u := by omega
  have hx3u : m * p - u ≤ 3 * u := by omega
  have hstep := half_period_coprime_periodic n q hn h3 hv (m * p - u) hx1 hx3u
  have hsum : m * p - u + u = m * p := by omega
  have hmp_gt : Nat.gcd (m * p) (2 * n - 1) > 1 := by
    rw [gcd_gt_one_iff_exists_prime hM]
    exact ⟨p, hp, Nat.dvd_mul_left p m, hpM⟩
  have hx_gt : Nat.gcd (m * p - u) (2 * n - 1) > 1 := by
    apply hstep.mpr
    have hsum' : m * p - u + q / 2 = m * p := hsum
    rwa [hsum']
  rw [gcd_gt_one_iff_exists_prime hM] at hx_gt
  rcases hx_gt with ⟨r, hr, hrx, hrM⟩
  have hr_ne : r ≠ p := by
    intro heq
    subst heq
    -- p | (m*p - u) and p | m*p => p | u => p | 2*u = q, contradiction!
    have hpu : r ∣ u := by
      have hmp : r ∣ m * r := Nat.dvd_mul_left r m
      have hsub : m * r - (m * r - u) = u := by omega
      exact hsub ▸ Nat.dvd_sub hmp hrx
    exact hpnq (hq_eq ▸ Nat.dvd_mul_left_of_dvd hpu 2)
  have hr_le : r ≤ 3 * u := by
    have := Nat.le_of_dvd (by omega) hrx
    omega
  exact ⟨r, hr, hrM, hr_ne, hr_le, hrx⟩

/-! ## Section 13: Four-Block Dyadic Band Elimination (`p < q / 4`) & Vinogradov Depth-1 Smoothness Obstruction -/

/-- Helper: an odd prime cannot divide `2 ^ k`. -/
theorem odd_prime_not_dvd_pow_two {r k : Nat} (hr : IsPrime r) (hr2 : r ≠ 2) : ¬ (r ∣ 2 ^ k) := by
  induction k with
  | zero =>
    intro h
    have := hr.1
    have := Nat.le_of_dvd (by omega) h
    omega
  | succ k ih =>
    intro h
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hr h with hk | h2
    · exact ih hk
    · have := hr.1; have := Nat.le_of_dvd (by omega) h2; omega

/-- **Theorem 36 (Four-Block Half-Period Dyadic Band Elimination)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q` (writing `u = q / 2`),
every `c ∈ {1, 2, 3}`, and every `k ≥ 1`, the smallest prime `p ∣ (2n - 1)` with `p ∤ q`
CANNOT lie in the open band `(c * u / 2^k, c * u / (2^k - 1))` — i.e., `c * u < 2^k * p`
and `2^k * p < c * u + p` is impossible. -/
theorem no_smallest_nondivisor_in_half_dyadic_band (n q p c k : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q)
    (hc3 : c ≤ 3)
    (hlo : c * (q / 2) < 2 ^ k * p) (hhi : 2 ^ k * p < c * (q / 2) + p) : False := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have hlt_38 : 8 * p < 3 * q :=
    no_smallest_nondivisor_above_three_eighths n q p hn h3 hv hp hpM hp2q hpnq hmin
  have hp_lt_u : p < u := by omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have hlo' : c * u < 2 ^ k * p := hlo
  have hhi' : 2 ^ k * p < c * u + p := hhi
  let a := 2 ^ k * p - c * u
  have ha1 : 1 ≤ a := by omega
  have ha_lt_p : a < p := by omega
  have ha_le_u : a ≤ u := by omega
  have ha_eq : a + c * u = 2 ^ k * p := by omega
  have hiff := half_period_four_blocks n q a c hn h3 hv ha1 ha_le_u hc3
  have ha_gcd : Nat.gcd a (2 * n - 1) > 1 := by
    apply hiff.mp
    rw [ha_eq, gcd_gt_one_iff_exists_prime hM]
    exact ⟨p, hp, Nat.dvd_mul_left p (2 ^ k), hpM⟩
  rw [gcd_gt_one_iff_exists_prime hM] at ha_gcd
  rcases ha_gcd with ⟨r, hr, hra, hrM⟩
  have hr_lt : r < p := by have := Nat.le_of_dvd (by omega) hra; omega
  have hrq : r ∣ q := hmin r hr hrM hr_lt
  have hr_ne2 : r ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hrM)
  rw [hq_eq] at hrq
  rcases prime_dvd_mul hr hrq with hr2 | hru
  · have := hr.1; have := Nat.le_of_dvd (by omega) hr2; omega
  · have hr_pow : r ∣ 2 ^ k * p := by
      rw [← ha_eq]
      exact Nat.dvd_add hra (Nat.dvd_mul_left_of_dvd hru c)
    rcases prime_dvd_mul hr hr_pow with hr2k | hrp
    · exact odd_prime_not_dvd_pow_two hr hr_ne2 hr2k
    · rcases hp.2 r hrp with h1 | h2
      · have := hr.1; omega
      · omega

/-- **Theorem 37 (Strict Unconditional Quarter-Period Upper Bound `4 * p < q`, i.e. `p < u / 2`)**:
Sharpening Theorem 31 (`8 * p < 3 * q`): for EVERY valid period `q` (no `4 ∤ q` assumption needed!),
the smallest prime `p ∣ (2n - 1)` with `p ≤ 2 * q` and `p ∤ q` satisfies `4 * p < q` (`p < q / 4`). -/
theorem no_smallest_nondivisor_above_quarter (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q) :
    4 * p < q := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have hlt_38 : 8 * p < 3 * q :=
    no_smallest_nondivisor_above_three_eighths n q p hn h3 hv hp hpM hp2q hpnq hmin
  have hp_lt_u : p < u := by omega
  apply Classical.byContradiction
  intro hnot
  have h2p_ne_u : 2 * p ≠ u := by
    intro heq
    exact hpnq (hq_eq ▸ heq ▸ Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left p 2) 2)
  have hlo : 1 * (q / 2) < 2 ^ 1 * p := by omega
  have hhi : 2 ^ 1 * p < 1 * (q / 2) + p := by omega
  exact no_smallest_nondivisor_in_half_dyadic_band n q p 1 1 hn h3 hv hp hpM hp2q hpnq hmin
    (by omega) hlo hhi

/-- **Theorem 38 (Vinogradov Depth-1 Smoothness Obstruction)**:
If `p` is the smallest prime dividing `2n - 1` with `p ∤ q`, then for EVERY `k ≥ 1` with
`gcd(k, q / 2) = 1` and `k * p ≤ 2 * q` (i.e. `k * p ≤ 4 * u`), and EVERY `c ≤ 3`,
the shifted residue `((k * p) % (q / 2)) + c * (q / 2)` MUST have a prime factor `r ≥ p`
dividing `2n - 1` with `r ∤ q` (in particular, it can NEVER be `(p - 1)`-smooth). -/
theorem shift_of_multiple_not_smooth_of_smallest (n q p k c : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q)
    (hk_cop : Nat.gcd k (q / 2) = 1) (hkp_le : k * p ≤ 2 * q) (hc : c ≤ 3) :
    ∃ r, IsPrime r ∧ r ∣ (2 * n - 1) ∧ ¬ (r ∣ q) ∧ p ≤ r ∧ r ∣ ((k * p) % (q / 2) + c * (q / 2)) := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have hu_ge3 : 3 ≤ u := by rcases h6 with ⟨t, ht⟩; have := hv.1; omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  let r0 := (k * p) % u
  let cp := (k * p) / u
  have hr0_lt : r0 < u := Nat.mod_lt _ (by omega)
  have hu_not_kp : ¬ (u ∣ k * p) := by
    intro hukp
    have h3u : 3 ∣ u := by rcases h6 with ⟨t, ht⟩; exact ⟨t, by omega⟩
    let s := 3
    have hs : IsPrime s := isPrime_three
    have hsu : s ∣ u := h3u
    have hskp : s ∣ k * p := Nat.dvd_trans hsu hukp
    rcases prime_dvd_mul hs hskp with hsk | hsp
    · have hsgcd : s ∣ Nat.gcd k u := Nat.dvd_gcd hsk hsu
      have hgcd1 : Nat.gcd k u = 1 := hk_cop
      rw [hgcd1] at hsgcd
      have := hs.1; have := Nat.le_of_dvd (by omega) hsgcd; omega
    · rcases hp.2 s hsp with h1 | h2
      · have := hs.1; omega
      · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left_of_dvd hsu 2)
  have hr0_ge1 : 1 ≤ r0 := by
    by_cases h0 : r0 = 0
    · exact False.elim (hu_not_kp (Nat.dvd_of_mod_eq_zero h0))
    · omega
  have hkp_eq : r0 + cp * u = k * p := by
    have hdiv : u * cp + r0 = k * p := Nat.div_add_mod (k * p) u
    rw [Nat.mul_comm] at hdiv; omega
  have hcp_le3 : cp ≤ 3 := by
    by_cases hc4 : 4 ≤ cp
    · have hmul : 4 * u ≤ cp * u := Nat.mul_le_mul_right u hc4
      omega
    · omega
  have hiff_cp := half_period_four_blocks n q r0 cp hn h3 hv hr0_ge1 (by omega) hcp_le3
  have hiff_c := half_period_four_blocks n q r0 c hn h3 hv hr0_ge1 (by omega) hc
  have hgcd_x : Nat.gcd (r0 + c * u) (2 * n - 1) > 1 := by
    apply hiff_c.mpr
    apply hiff_cp.mp
    rw [hkp_eq, gcd_gt_one_iff_exists_prime hM]
    exact ⟨p, hp, Nat.dvd_mul_left p k, hpM⟩
  rw [gcd_gt_one_iff_exists_prime hM] at hgcd_x
  rcases hgcd_x with ⟨r, hr, hrx, hrM⟩
  have hr_nq : ¬ (r ∣ q) := by
    intro hrq
    rw [hq_eq] at hrq
    rcases prime_dvd_mul hr hrq with hr2 | hru
    · have : r = 2 := by have := hr.1; have := Nat.le_of_dvd (by omega) hr2; omega
      exact two_not_dvd_odd n hn (this ▸ hrM)
    · have hrr0 : r ∣ r0 := (Nat.dvd_add_left (Nat.dvd_mul_left_of_dvd hru c)).mp hrx
      have hrkp : r ∣ k * p := by
        rw [← hkp_eq]; exact Nat.dvd_add hrr0 (Nat.dvd_mul_left_of_dvd hru cp)
      rcases prime_dvd_mul hr hrkp with hrk | hrp
      · have hrgcd : r ∣ Nat.gcd k u := Nat.dvd_gcd hrk hru
        have hgcd1 : Nat.gcd k u = 1 := hk_cop
        rw [hgcd1] at hrgcd
        have := hr.1; have := Nat.le_of_dvd (by omega) hrgcd; omega
      · rcases hp.2 r hrp with h1 | h2
        · have := hr.1; omega
        · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left_of_dvd hru 2)
  have hp_le_r : p ≤ r := by
    apply Classical.byContradiction
    intro hlt
    exact hr_nq (hmin r hr hrM (by omega))
  exact ⟨r, hr, hrM, hr_nq, hp_le_r, hrx⟩

/-- **Theorem 39 (Unbounded 2-Adic Orbit Lower Bound / Lyndon-Minimality of `p / u`)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q` (writing `u = q / 2`),
every smallest non-divisor prime `p ∣ (2n - 1)` with `p ≤ 2 * q` and `p ∤ q`, and
EVERY `k : Nat` (no upper bound on `k`!), we have `p ≤ (2 ^ k * p) % (q / 2)`.
Equivalently, the binary expansion of `p / u` is Lyndon-minimal (lexicographically ≤ all its cyclic shifts). -/
theorem pow_two_mul_mod_u_ge_smallest (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q) :
    ∀ k, p ≤ (2 ^ k * p) % (q / 2) := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have h3u : 3 ∣ u := by rcases h6 with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hu_ge3 : 3 ≤ u := by rcases h6 with ⟨t, ht⟩; have := hv.1; omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have h2_clean : ¬ (Nat.gcd 2 (2 * n - 1) > 1) := by
    simpa using gcd_pow_two_odd_eq_one 1 n hn
  have hp_lt_u : p < u := by
    have h4p := no_smallest_nondivisor_above_quarter n q p hn h3 hv hp hpM hp2q hpnq hmin
    omega
  have hinv : ∀ k,
      1 ≤ (2 ^ k * p) % u ∧
      Nat.gcd ((2 ^ k * p) % u) (2 * n - 1) > 1 ∧
      ∀ s, IsPrime s → s ≠ 2 → s ∣ u → ¬ (s ∣ (2 ^ k * p) % u) := by
    intro k
    induction k with
    | zero =>
      have h0 : (2 ^ 0 * p) % u = p := by
        rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hp_lt_u]
      rw [h0]
      refine ⟨by have := hp.1; omega, ?_, ?_⟩
      · rw [gcd_gt_one_iff_exists_prime hM]
        exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
      · intro s hs _ hsu hsp
        rcases hp.2 s hsp with h1 | h2
        · have := hs.1; omega
        · exact hpnq (hq_eq ▸ h2 ▸ Nat.dvd_mul_left_of_dvd hsu 2)
    | succ k ih =>
      rcases ih with ⟨hr1, hrgcd, hrcop⟩
      let r := (2 ^ k * p) % u
      have hr_lt : r < u := Nat.mod_lt _ (by omega)
      have hmod_eq : (2 ^ (k + 1) * p) % u = (2 * r) % u := by
        have hmul : 2 ^ (k + 1) * p = 2 * (2 ^ k * p) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        rw [hmul, Nat.mul_mod, Nat.mul_mod 2 r u]
        simp [r]
      have h2r_gcd : Nat.gcd (2 * r) (2 * n - 1) > 1 := by
        rw [gcd_mul_clean_gt_one_iff hM h2_clean]
        exact hrgcd
      rw [hmod_eq]
      by_cases hlt : 2 * r < u
      · rw [Nat.mod_eq_of_lt hlt]
        refine ⟨by omega, h2r_gcd, ?_⟩
        intro s hs hs2 hsu hs2r
        rcases prime_dvd_mul hs hs2r with hs2' | hsr
        · have := hs.1; have := Nat.le_of_dvd (by omega) hs2'; omega
        · exact hrcop s hs hs2 hsu hsr
      · have h2r_ne_u : 2 * r ≠ u := by
          intro heq
          have h3_2r : 3 ∣ 2 * r := heq ▸ h3u
          rcases prime_dvd_mul isPrime_three h3_2r with h32 | h3r
          · have := Nat.le_of_dvd (by omega) h32; omega
          · exact hrcop 3 isPrime_three (by omega) h3u h3r
        have hlt2 : 2 * r - u < u := by omega
        have hmod_sub : (2 * r) % u = 2 * r - u := by
          have hsub : 2 * r = (2 * r - u) + u := by omega
          calc (2 * r) % u = ((2 * r - u) + u) % u := by rw [← hsub]
            _ = (2 * r - u) % u := Nat.add_mod_right _ _
            _ = 2 * r - u := Nat.mod_eq_of_lt hlt2
        rw [hmod_sub]
        refine ⟨by omega, ?_, ?_⟩
        · have hstep := half_period_coprime_periodic n q hn h3 hv (2 * r - u) (by omega) (by omega)
          have hsum : 2 * r - u + q / 2 = 2 * r := by omega
          rw [hsum] at hstep
          exact hstep.mpr h2r_gcd
        · intro s hs hs2 hsu hssub
          have hs2r : s ∣ 2 * r := by
            have hsum : (2 * r - u) + u = 2 * r := by omega
            rw [← hsum]
            exact Nat.dvd_add hssub hsu
          rcases prime_dvd_mul hs hs2r with hs2' | hsr
          · have := hs.1; have := Nat.le_of_dvd (by omega) hs2'; omega
          · exact hrcop s hs hs2 hsu hsr
  intro k
  rcases hinv k with ⟨hr1, hrgcd, hrcop⟩
  rw [gcd_gt_one_iff_exists_prime hM] at hrgcd
  rcases hrgcd with ⟨ℓ, hℓ, hℓr, hℓM⟩
  have hℓ_ne2 : ℓ ≠ 2 := fun h => two_not_dvd_odd n hn (h ▸ hℓM)
  have hℓ_nq : ¬ (ℓ ∣ q) := by
    intro hℓq
    rw [hq_eq] at hℓq
    rcases prime_dvd_mul hℓ hℓq with hℓ2 | hℓu
    · have := hℓ.1; have := Nat.le_of_dvd (by omega) hℓ2; omega
    · exact hrcop ℓ hℓ hℓ_ne2 hℓu hℓr
  have hp_le_ℓ : p ≤ ℓ := by
    apply Classical.byContradiction
    intro hlt
    exact hℓ_nq (hmin ℓ hℓ hℓM (by omega))
  have hℓ_le_r : ℓ ≤ (2 ^ k * p) % u := Nat.le_of_dvd (by omega) hℓr
  exact Nat.le_trans hp_le_ℓ hℓ_le_r

/-- **Theorem 40 (Elimination of the `4 ∣ (p + u)` Half of `(u / 3, u / 2)`)**:
For every valid period `q` (writing `u = q / 2`), if `p` is the smallest non-divisor prime
dividing `2n - 1` with `p ≤ 2 * q`, then `q < 6 * p` (i.e. `p > u / 3`) and `4 ∣ (p + q / 2)`
cannot hold simultaneously. -/
theorem no_smallest_nondivisor_in_third_to_half_of_four_dvd (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hp2q : p ≤ 2 * q) (hpnq : ¬ (p ∣ q))
    (hmin : ∀ r, IsPrime r → r ∣ 2 * n - 1 → r < p → r ∣ q)
    (hgt : q < 6 * p) (h4 : 4 ∣ (p + q / 2)) : False := by
  have h6 : 6 ∣ q := six_dvd_of_isValidPeriod n q hn h3 hv
  let u := q / 2
  have hq_eq : q = 2 * u := by rcases h6 with ⟨t, ht⟩; omega
  have hu_ge3 : 3 ≤ u := by rcases h6 with ⟨t, ht⟩; have := hv.1; omega
  have hM : 0 < 2 * n - 1 := odd_pos n hn
  have hp_lt_u : p < u := by
    have h4p := no_smallest_nondivisor_above_quarter n q p hn h3 hv hp hpM hp2q hpnq hmin
    omega
  rcases h4 with ⟨a, ha⟩
  have ha_eq : p + u = 4 * a := ha
  have ha1 : 1 ≤ a := by omega
  have ha_lt_p : a < p := by omega
  have hstep := half_period_coprime_periodic n q hn h3 hv p (by have := hp.1; omega) (by omega)
  have hpu_gcd : Nat.gcd (p + u) (2 * n - 1) > 1 := by
    apply hstep.mp
    rw [gcd_gt_one_iff_exists_prime hM]
    exact ⟨p, hp, Nat.dvd_refl p, hpM⟩
  have h4_clean : ¬ (Nat.gcd 4 (2 * n - 1) > 1) := by
    simpa using gcd_pow_two_odd_eq_one 2 n hn
  have ha_gcd : Nat.gcd a (2 * n - 1) > 1 := by
    rw [ha_eq, gcd_mul_clean_gt_one_iff hM h4_clean] at hpu_gcd
    exact hpu_gcd
  rw [gcd_gt_one_iff_exists_prime hM] at ha_gcd
  rcases ha_gcd with ⟨r, hr, hra, hrM⟩
  have hr_lt : r < p := by have := Nat.le_of_dvd (by omega) hra; omega
  have hrq : r ∣ q := hmin r hr hrM hr_lt
  rw [hq_eq] at hrq
  rcases prime_dvd_mul hr hrq with hr2 | hru
  · have : r = 2 := by have := hr.1; have := Nat.le_of_dvd (by omega) hr2; omega
    exact two_not_dvd_odd n hn (this ▸ hrM)
  · have hr_pu : r ∣ p + u := ha_eq ▸ Nat.dvd_mul_left_of_dvd hra 4
    have hrp : r ∣ p := (Nat.dvd_add_left hru).mp hr_pu
    rcases hp.2 r hrp with h1 | h2
    · have := hr.1; omega
    · omega

/-! ## Section 14: Pure-Integer Jacobsthal Upper Bound & Unconditional `ω(2n - 1)` Lower Bound -/

def prodList : List Nat → Nat
  | [] => 1
  | r :: rs => r * prodList rs

def totientList : List Nat → Nat
  | [] => 1
  | r :: rs => (r - 1) * totientList rs

def PairwiseDistinctPrimes : List Nat → Prop
  | [] => True
  | r :: rs => IsPrime r ∧ (∀ s, s ∈ rs → r ≠ s) ∧ PairwiseDistinctPrimes rs

def altDivSum (f : Nat → Int) : List Nat → Int
  | [] => f 1
  | r :: rs => altDivSum f rs - altDivSum (fun d => f (r * d)) rs

def countPred (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countPred P k + (if P k then 1 else 0)

def divCount (a p X d : Nat) : Nat :=
  countPred (fun t => decide (d ∣ (a + t * p))) X

def avoidCount (a p X : Nat) (L : List Nat) : Nat :=
  countPred (fun t => L.all (fun r => !decide (r ∣ (a + t * p)))) X

theorem prodList_pos (L : List Nat) (hL : PairwiseDistinctPrimes L) : 1 ≤ prodList L := by
  induction L with
  | nil => simp [prodList]
  | cons r rs ih =>
    rcases hL with ⟨hr, _, hrs⟩
    have h1 : 1 ≤ r := by have := hr.1; omega
    have h2 : 1 ≤ prodList rs := ih hrs
    have h3 := Nat.mul_pos h1 h2
    simp [prodList]; omega

theorem isPrime_of_mem_pdp : ∀ {L : List Nat}, PairwiseDistinctPrimes L → ∀ {s : Nat}, s ∈ L → IsPrime s
  | [], _, _, hs => nomatch hs
  | r :: rs, ⟨hr, _, hrs⟩, s, hs => by
      cases hs with
      | head => exact hr
      | tail _ ht => exact isPrime_of_mem_pdp hrs ht

theorem dvd_of_coprime_mul {d a b : Nat} (hcop : Nat.gcd a d = 1) (hd : d ∣ a * b) : d ∣ b := by
  rcases bezout d a with ⟨x, y, hxy⟩
  rw [hcop] at hxy
  rcases hd with ⟨k, hk⟩
  -- b = b * (a * x + d * y) = (a * b) * x + d * (b * y) = d * (k * x + b * y)
  have h1 : (b : Int) = (d : Int) * ((k : Int) * x + (b : Int) * y) := by
    have hxy1 : (1 : Int) = (a : Int) * x + (d : Int) * y := hxy
    have hmul : (b : Int) * 1 = (b : Int) * ((a : Int) * x + (d : Int) * y) := by
      rw [← hxy1]
    have hab : ((a * b : Nat) : Int) = (d : Int) * (k : Int) := by
      rw [hk]; simp [Int.natCast_mul]
    have hba : (b : Int) * ((a : Int) * x) = (d : Int) * ((k : Int) * x) := by
      have : (b : Int) * (a : Int) = ((a * b : Nat) : Int) := by
        rw [Nat.mul_comm]; simp [Int.natCast_mul]
      calc (b : Int) * ((a : Int) * x) = ((b : Int) * (a : Int)) * x := by rw [Int.mul_assoc]
        _ = ((a * b : Nat) : Int) * x := by rw [this]
        _ = ((d : Int) * (k : Int)) * x := by rw [hab]
        _ = (d : Int) * ((k : Int) * x) := by rw [Int.mul_assoc]
    calc (b : Int) = (b : Int) * 1 := (Int.mul_one _).symm
      _ = (b : Int) * ((a : Int) * x + (d : Int) * y) := hmul
      _ = (b : Int) * ((a : Int) * x) + (b : Int) * ((d : Int) * y) := Int.mul_add _ _ _
      _ = (d : Int) * ((k : Int) * x) + (d : Int) * ((b : Int) * y) := by
            rw [hba]; congr 1; rw [← Int.mul_assoc, Int.mul_comm (b : Int) (d : Int), Int.mul_assoc]
      _ = (d : Int) * ((k : Int) * x + (b : Int) * y) := (Int.mul_add _ _ _).symm
  have hd_int : (d : Int) ∣ (b : Int) := ⟨(k : Int) * x + (b : Int) * y, h1⟩
  exact Int.ofNat_dvd.mp hd_int

theorem mul_dvd_iff_of_coprime {m r x : Nat} (hcop : Nat.gcd m r = 1) :
    m * r ∣ x ↔ m ∣ x ∧ r ∣ x := by
  constructor
  · intro h
    exact ⟨Nat.dvd_trans (Nat.dvd_mul_right m r) h, Nat.dvd_trans (Nat.dvd_mul_left r m) h⟩
  · rintro ⟨⟨k, hk⟩, hrx⟩
    rw [hk] at hrx
    have hrk : r ∣ k := dvd_of_coprime_mul hcop hrx
    rcases hrk with ⟨t, ht⟩
    exact ⟨t, by rw [hk, ht, Nat.mul_assoc]⟩

theorem gcd_prime_eq_one_of_not_dvd {r m : Nat} (hr : IsPrime r) (hnd : ¬ (r ∣ m)) :
    Nat.gcd m r = 1 := by
  have hd1 : Nat.gcd m r ∣ r := Nat.gcd_dvd_right m r
  have hd2 : Nat.gcd m r ∣ m := Nat.gcd_dvd_left m r
  rcases hr.2 (Nat.gcd m r) hd1 with h1 | h2
  · exact h1
  · exact False.elim (hnd (h2 ▸ hd2))

theorem gcd_prod_eq_one {p : Nat} (L : List Nat) (hL : PairwiseDistinctPrimes L)
    (hcop : ∀ r, r ∈ L → ¬ (r ∣ p)) : Nat.gcd p (prodList L) = 1 := by
  induction L with
  | nil => simp [prodList]
  | cons r rs ih =>
    rcases hL with ⟨hr, _, hrs⟩
    have h1 : Nat.gcd p r = 1 := gcd_prime_eq_one_of_not_dvd hr (hcop r (List.Mem.head _))
    have h2 : Nat.gcd p (prodList rs) = 1 := ih hrs (fun s hs => hcop s (List.Mem.tail _ hs))
    -- If any prime q divides gcd(p, r * prodList rs), it divides p and either r or prodList rs
    have hpos : 1 ≤ r * prodList rs := Nat.mul_pos (by have := hr.1; omega) (prodList_pos rs hrs)
    have hgcd_pos : 1 ≤ Nat.gcd p (r * prodList rs) :=
      Nat.pos_of_ne_zero (fun h0 => by
        have := Nat.gcd_eq_zero_iff.mp h0
        omega)
    by_cases hgt : Nat.gcd p (r * prodList rs) > 1
    · exfalso
      rw [gcd_gt_one_iff_exists_prime (by omega)] at hgt
      rcases hgt with ⟨q, hq, hqp, hqprod⟩
      rcases prime_dvd_mul hq hqprod with hqr | hqrs
      · have hqg : q ∣ Nat.gcd p r := Nat.dvd_gcd hqp hqr
        rw [h1] at hqg
        have := hq.1; have := Nat.le_of_dvd (by omega) hqg; omega
      · have hqg : q ∣ Nat.gcd p (prodList rs) := Nat.dvd_gcd hqp hqrs
        rw [h2] at hqg
        have := hq.1; have := Nat.le_of_dvd (by omega) hqg; omega
    · simp [prodList]; omega

theorem countPred_add (P : Nat → Bool) (X Y : Nat) :
    countPred P (X + Y) = countPred P X + countPred (fun t => P (X + t)) Y := by
  induction Y with
  | zero => simp [countPred]
  | succ Y ih =>
    have h1 : X + (Y + 1) = (X + Y) + 1 := by omega
    rw [h1, countPred, countPred, ih]
    omega

theorem countPred_zero_of_all_false (P : Nat → Bool) (X : Nat)
    (h : ∀ t, t < X → P t = false) : countPred P X = 0 := by
  induction X with
  | zero => rfl
  | succ X ih =>
    rw [countPred, ih (fun t ht => h t (by omega)), h X (by omega)]
    rfl

theorem countPred_le_one_of_unique (P : Nat → Bool) (X : Nat)
    (huniq : ∀ t1 t2, t1 < X → t2 < X → P t1 = true → P t2 = true → t1 = t2) :
    countPred P X ≤ 1 := by
  induction X with
  | zero => simp [countPred]
  | succ X ih =>
    rw [countPred]
    cases hPX : P X
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (fun t1 t2 h1 h2 => huniq t1 t2 (by omega) (by omega))
    · have hall : ∀ t, t < X → P t = false := by
        intro t ht
        cases hPt : P t
        · rfl
        · have heq := huniq t X (by omega) (by omega) hPt hPX
          omega
      rw [countPred_zero_of_all_false P X hall]
      simp

theorem countPred_eq_one_of_ex_unique (P : Nat → Bool) (X t0 : Nat)
    (ht0 : t0 < X) (hP0 : P t0 = true)
    (huniq : ∀ t, t < X → P t = true → t = t0) :
    countPred P X = 1 := by
  induction X with
  | zero => omega
  | succ X ih =>
    rw [countPred]
    by_cases heq : t0 = X
    · subst heq
      have hall : ∀ t, t < t0 → P t = false := by
        intro t ht
        cases hPt : P t
        · rfl
        · have := huniq t (by omega) hPt; omega
      rw [countPred_zero_of_all_false P t0 hall, hP0]
      simp
    · have hPX : P X = false := by
        cases h : P X
        · rfl
        · exact False.elim (heq (huniq X (by omega) h).symm)
      rw [hPX]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (by omega) (fun t ht => huniq t (by omega))

theorem divCount_unique {a p d t1 t2 : Nat} (hcop : Nat.gcd p d = 1)
    (ht1 : t1 < d) (ht2 : t2 < d)
    (hd1 : d ∣ a + t1 * p) (hd2 : d ∣ a + t2 * p) : t1 = t2 := by
  by_cases hle : t1 ≤ t2
  · have hsub : (a + t2 * p) - (a + t1 * p) = (t2 - t1) * p := by
      have : t1 * p + (t2 - t1) * p = t2 * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hd_mul : d ∣ p * (t2 - t1) := by
      rw [Nat.mul_comm]
      exact hsub ▸ Nat.dvd_sub hd2 hd1
    have hd_diff : d ∣ (t2 - t1) := dvd_of_coprime_mul hcop hd_mul
    by_cases h0 : t2 - t1 = 0
    · omega
    · have := Nat.le_of_dvd (by omega) hd_diff; omega
  · have hsub : (a + t1 * p) - (a + t2 * p) = (t1 - t2) * p := by
      have : t2 * p + (t1 - t2) * p = t1 * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hd_mul : d ∣ p * (t1 - t2) := by
      rw [Nat.mul_comm]
      exact hsub ▸ Nat.dvd_sub hd1 hd2
    have hd_diff : d ∣ (t1 - t2) := dvd_of_coprime_mul hcop hd_mul
    have := Nat.le_of_dvd (by omega) hd_diff; omega

theorem divCount_exists {a p d : Nat} (hd : 1 ≤ d) (hcop : Nat.gcd p d = 1) :
    ∃ t0, t0 < d ∧ d ∣ a + t0 * p := by
  rcases bezout d p with ⟨x, y, hxy⟩
  rw [hcop] at hxy
  -- Let r = (-(a : Int) * x) % (d : Int); since d > 0, Int.emod_nonneg gives 0 ≤ r < d
  have hd_pos_int : (0 : Int) < (d : Int) := by omega
  let r : Int := (-(a : Int) * x) % (d : Int)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_lt : r < (d : Int) := Int.emod_lt_of_pos _ hd_pos_int
  let t0 : Nat := r.toNat
  have ht0_eq : (t0 : Int) = r := Int.toNat_of_nonneg hr_nn
  have ht0_lt : t0 < d := by omega
  -- Show (d : Int) ∣ (a : Int) + (t0 : Int) * (p : Int)
  have hmod : (d : Int) ∣ (-(a : Int) * x) - r := by
    refine ⟨(-(a : Int) * x) / (d : Int), ?_⟩
    have hdiv := Int.emod_def (-(a : Int) * x) (d : Int)
    omega
  rcases hmod with ⟨q1, hq1⟩
  have hcong : (d : Int) ∣ (a : Int) + (t0 : Int) * (p : Int) := by
    refine ⟨(a : Int) * y - q1 * (p : Int), ?_⟩
    have h1 : (p : Int) * x = 1 - (d : Int) * y := by omega
    have hr_val : (t0 : Int) = -(a : Int) * x - (d : Int) * q1 := by omega
    calc (a : Int) + (t0 : Int) * (p : Int)
        = (a : Int) + (-(a : Int) * x - (d : Int) * q1) * (p : Int) := by rw [hr_val]
      _ = (a : Int) - (a : Int) * ((p : Int) * x) - (d : Int) * (q1 * (p : Int)) := by
            rw [Int.sub_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc (a : Int) x (p : Int), Int.mul_comm x (p : Int), Int.mul_assoc (d : Int) q1 (p : Int)]
            omega
      _ = (a : Int) - (a : Int) * (1 - (d : Int) * y) - (d : Int) * (q1 * (p : Int)) := by rw [h1]
      _ = (a : Int) * ((d : Int) * y) - (d : Int) * (q1 * (p : Int)) := by
            rw [Int.mul_sub, Int.mul_one]; omega
      _ = (d : Int) * ((a : Int) * y - q1 * (p : Int)) := by
            rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (a : Int) (d : Int), Int.mul_assoc]
  have hd_nat : d ∣ a + t0 * p := by
    apply Int.ofNat_dvd.mp
    simpa [Int.natCast_add, Int.natCast_mul] using hcong
  exact ⟨t0, ht0_lt, hd_nat⟩

theorem divCount_block_eq_one (a p d : Nat) (hd : 1 ≤ d) (hcop : Nat.gcd p d = 1) :
    divCount a p d d = 1 := by
  rcases divCount_exists (a := a) hd hcop with ⟨t0, ht0, hdt0⟩
  apply countPred_eq_one_of_ex_unique _ d t0 ht0 (by simp [hdt0])
  intro t ht hPt
  have hdt : d ∣ a + t * p := by simpa using hPt
  exact divCount_unique hcop ht ht0 hdt hdt0

theorem divCount_bounds (a p d : Nat) (hd : 1 ≤ d) (hcop : Nat.gcd p d = 1) :
    ∀ X, X / d ≤ divCount a p X d ∧
      (if X % d = 0 then divCount a p X d = X / d else divCount a p X d ≤ X / d + 1) := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
    by_cases hlt : X < d
    · have hdiv0 : X / d = 0 := Nat.div_eq_of_lt hlt
      have hmod : X % d = X := Nat.mod_eq_of_lt hlt
      rw [hdiv0, hmod]
      refine ⟨by omega, ?_⟩
      by_cases hX0 : X = 0
      · subst hX0; simp [divCount, countPred]
      · simp only [hX0, ↓reduceIte]
        apply countPred_le_one_of_unique
        intro t1 t2 h1 h2 hP1 hP2
        have hd1 : d ∣ a + t1 * p := by simpa using hP1
        have hd2 : d ∣ a + t2 * p := by simpa using hP2
        exact divCount_unique hcop (by omega) (by omega) hd1 hd2
    · have hge : d ≤ X := by omega
      have hsub_lt : X - d < X := by omega
      rcases ih (X - d) hsub_lt with ⟨hlo, hhi⟩
      have hsplit : divCount a p X d = divCount a p (X - d) d + 1 := by
        have hXeq : X = (X - d) + d := by omega
        have htail : countPred (fun t => decide (d ∣ a + (X - d + t) * p)) d =
            divCount (a + (X - d) * p) p d d := by
          unfold divCount
          congr 1; funext t
          have : a + (X - d + t) * p = a + (X - d) * p + t * p := by
            rw [Nat.add_mul, Nat.add_assoc]
          rw [this]
        calc divCount a p X d = divCount a p ((X - d) + d) d := by rw [← hXeq]
          _ = divCount a p (X - d) d + countPred (fun t => decide (d ∣ a + (X - d + t) * p)) d := by
                unfold divCount; exact countPred_add _ (X - d) d
          _ = divCount a p (X - d) d + 1 := by
                rw [htail, divCount_block_eq_one (a + (X - d) * p) p d hd hcop]
      have hdiv_step : X / d = (X - d) / d + 1 := by
        have hXeq : X = (X - d) + d := by omega
        calc X / d = ((X - d) + d) / d := by rw [← hXeq]
          _ = (X - d) / d + 1 := Nat.add_div_right _ (by omega)
      have hmod_step : X % d = (X - d) % d := by
        have hXeq : X = (X - d) + d := by omega
        calc X % d = ((X - d) + d) % d := by rw [← hXeq]
          _ = (X - d) % d := Nat.add_mod_right _ _
      rw [hsplit, hdiv_step, hmod_step]
      refine ⟨by omega, ?_⟩
      by_cases hm0 : (X - d) % d = 0
      · simp only [hm0, ↓reduceIte] at hhi ⊢; omega
      · simp only [hm0, ↓reduceIte] at hhi ⊢; omega

theorem divCount_error_bound (a p X d : Nat) (hd : 1 ≤ d) (hcop : Nat.gcd p d = 1) :
    -((d : Int) - 1) ≤ (d : Int) * (divCount a p X d : Int) - (X : Int) ∧
    (d : Int) * (divCount a p X d : Int) - (X : Int) ≤ (d : Int) - 1 := by
  rcases divCount_bounds a p d hd hcop X with ⟨hlo, hhi⟩
  have hdivmod : d * (X / d) + X % d = X := Nat.div_add_mod X d
  have hmod_lt : X % d < d := Nat.mod_lt X (by omega)
  by_cases hm0 : X % d = 0
  · simp only [hm0, ↓reduceIte] at hhi
    rw [hhi]
    have hmul : d * (X / d) = X := by omega
    have hmul_i : (d : Int) * ((X / d : Nat) : Int) = (X : Int) := by
      simpa [Int.natCast_mul] using congrArg (fun z : Nat => (z : Int)) hmul
    omega
  · simp only [hm0, ↓reduceIte] at hhi
    have hlo_i : (d : Int) * ((X / d : Nat) : Int) ≤ (d : Int) * (divCount a p X d : Int) := by
      have := Nat.mul_le_mul_left d hlo
      simpa [Int.natCast_mul] using Int.ofNat_le.mpr this
    have hhi_i : (d : Int) * (divCount a p X d : Int) ≤ (d : Int) * ((X / d + 1 : Nat) : Int) := by
      have := Nat.mul_le_mul_left d hhi
      simpa [Int.natCast_mul] using Int.ofNat_le.mpr this
    have hdm_i : (d : Int) * ((X / d : Nat) : Int) + (X % d : Int) = (X : Int) := by
      simpa [Int.natCast_add, Int.natCast_mul] using congrArg (fun z : Nat => (z : Int)) hdivmod
    have hmod_ge1 : 1 ≤ X % d := by omega
    have hstep_i : (d : Int) * ((X / d + 1 : Nat) : Int) = (d : Int) * ((X / d : Nat) : Int) + (d : Int) := by
      simp [Int.natCast_add, Int.mul_add]
    omega

theorem altDivSum_divCount_general (a p X : Nat) :
    ∀ (L : List Nat) (m : Nat),
      PairwiseDistinctPrimes L →
      (∀ r, r ∈ L → ¬ (r ∣ m)) →
      altDivSum (fun d => (divCount a p X (m * d) : Int)) L =
        (countPred (fun t => decide (m ∣ a + t * p) && L.all (fun r => !decide (r ∣ a + t * p))) X : Int) := by
  intro L
  induction L with
  | nil =>
    intro m _ _
    simp [altDivSum, divCount]
  | cons r rs ih =>
    intro m hL hcop
    rcases hL with ⟨hr, hnotmem, hrs⟩
    have hcop_rs : ∀ s, s ∈ rs → ¬ (s ∣ m) := fun s hs => hcop s (List.Mem.tail _ hs)
    have hcop_mr : ∀ s, s ∈ rs → ¬ (s ∣ m * r) := by
      intro s hs hsmr
      -- s is prime (from PairwiseDistinctPrimes rs)
      have hs_prime : IsPrime s := isPrime_of_mem_pdp hrs hs
      rcases prime_dvd_mul hs_prime hsmr with hsm | hsr
      · exact hcop_rs s hs hsm
      · rcases hr.2 s hsr with h1 | h2
        · have := hs_prime.1; omega
        · exact hnotmem s hs h2.symm
    have h1 := ih m hrs hcop_rs
    have h2 := ih (m * r) hrs hcop_mr
    have hsub_eq : altDivSum (fun d => (divCount a p X (m * d) : Int)) (r :: rs) =
        altDivSum (fun d => (divCount a p X (m * d) : Int)) rs -
        altDivSum (fun d => (divCount a p X ((m * r) * d) : Int)) rs := by
      simp only [altDivSum]
      congr 1
      congr 1
      funext d
      rw [Nat.mul_assoc]
    rw [hsub_eq, h1, h2]
    have hmr_cop : Nat.gcd m r = 1 := gcd_prime_eq_one_of_not_dvd hr (hcop r (List.Mem.head _))
    -- Prove pointwise over X by induction on X
    clear h1 h2 hsub_eq ih hcop_rs hcop_mr
    induction X with
    | zero => simp [countPred]
    | succ X ihX =>
      simp only [countPred, Int.natCast_add]
      have hterm :
          ((if (decide (m ∣ a + X * p) && rs.all (fun s => !decide (s ∣ a + X * p))) = true then 1 else 0 : Nat) : Int) -
          ((if (decide (m * r ∣ a + X * p) && rs.all (fun s => !decide (s ∣ a + X * p))) = true then 1 else 0 : Nat) : Int) =
          ((if (decide (m ∣ a + X * p) && (r :: rs).all (fun s => !decide (s ∣ a + X * p))) = true then 1 else 0 : Nat) : Int) := by
        have hiff := mul_dvd_iff_of_coprime (x := a + X * p) hmr_cop
        simp only [List.all_cons]
        by_cases hm : m ∣ a + X * p <;> by_cases hrx : r ∣ a + X * p <;>
          by_cases hall : rs.all (fun s => !decide (s ∣ a + X * p)) = true <;>
          simp [hm, hrx, hall, hiff]
      omega

theorem altDivSum_mainTerm (X : Nat) :
    ∀ (L : List Nat) (k : Nat),
      PairwiseDistinctPrimes L →
      altDivSum (fun d => (X : Int) * (((k * prodList L) / d : Nat) : Int)) L =
        (X : Int) * (k : Int) * (totientList L : Int) := by
  intro L
  induction L with
  | nil =>
    intro k _
    simp [altDivSum, prodList, totientList]
  | cons r rs ih =>
    intro k hL
    rcases hL with ⟨hr, _, hrs⟩
    have hr_pos : 0 < r := by have := hr.1; omega
    have h1 : altDivSum (fun d => (X : Int) * (((k * prodList (r :: rs)) / d : Nat) : Int)) rs =
        (X : Int) * ((k * r : Nat) : Int) * (totientList rs : Int) := by
      have heq : (fun d => (X : Int) * (((k * prodList (r :: rs)) / d : Nat) : Int)) =
          (fun d => (X : Int) * ((((k * r) * prodList rs) / d : Nat) : Int)) := by
        funext d; simp [prodList, Nat.mul_assoc]
      rw [heq]; exact ih (k * r) hrs
    have h2 : altDivSum (fun d => (X : Int) * (((k * prodList (r :: rs)) / (r * d) : Nat) : Int)) rs =
        (X : Int) * (k : Int) * (totientList rs : Int) := by
      have heq : (fun d => (X : Int) * (((k * prodList (r :: rs)) / (r * d) : Nat) : Int)) =
          (fun d => (X : Int) * (((k * prodList rs) / d : Nat) : Int)) := by
        funext d
        have hmul : k * prodList (r :: rs) = r * (k * prodList rs) := by
          simp [prodList]; rw [← Nat.mul_assoc, Nat.mul_comm k r, Nat.mul_assoc]
        rw [hmul, Nat.mul_div_mul_left _ _ hr_pos]
      rw [heq]; exact ih k hrs
    simp only [altDivSum, totientList]
    rw [h1, h2]
    have hr1 : ((r - 1 : Nat) : Int) = (r : Int) - 1 := by have := hr.1; omega
    simp only [Int.natCast_mul, hr1]
    have hlin : (X : Int) * ((k : Int) * (r : Int)) * (totientList rs : Int) -
        (X : Int) * (k : Int) * (totientList rs : Int) =
        (X : Int) * (k : Int) * (((r : Int) - 1) * (totientList rs : Int)) := by
      have hA : (X : Int) * ((k : Int) * (r : Int)) = ((X : Int) * (k : Int)) * (r : Int) := by
        rw [Int.mul_assoc]
      rw [hA, Int.mul_assoc ((X : Int) * (k : Int)) (r : Int),
          ← Int.mul_sub ((X : Int) * (k : Int))]
      congr 1; rw [Int.sub_mul, Int.one_mul]
    exact hlin

theorem altDivSum_sub (f g : Nat → Int) (L : List Nat) :
    altDivSum (fun d => f d - g d) L = altDivSum f L - altDivSum g L := by
  induction L generalizing f g with
  | nil => simp [altDivSum]
  | cons r rs ih =>
    simp only [altDivSum]
    rw [ih f g, ih (fun d => f (r * d)) (fun d => g (r * d))]
    omega

theorem altDivSum_mul_const (c : Int) (f : Nat → Int) (L : List Nat) :
    altDivSum (fun d => c * f d) L = c * altDivSum f L := by
  induction L generalizing f with
  | nil => simp [altDivSum]
  | cons r rs ih =>
    simp only [altDivSum]
    rw [ih f, ih (fun d => f (r * d)), Int.mul_sub]

theorem altDivSum_bound (g : Nat → Int) (B : Int) :
    ∀ (L : List Nat) (m : Nat),
      (∀ d, d ∣ prodList L → -B ≤ g (m * d) ∧ g (m * d) ≤ B) →
      -((2 ^ L.length : Nat) : Int) * B ≤ altDivSum (fun d => g (m * d)) L ∧
      altDivSum (fun d => g (m * d)) L ≤ ((2 ^ L.length : Nat) : Int) * B := by
  intro L
  induction L with
  | nil =>
    intro m hg
    have h1 := hg 1 (Nat.dvd_refl 1)
    simp [altDivSum] at h1 ⊢
    exact h1
  | cons r rs ih =>
    intro m hg
    have h1 := ih m (fun d hd => hg d (Nat.dvd_mul_left_of_dvd hd r))
    have h2 : -((2 ^ rs.length : Nat) : Int) * B ≤ altDivSum (fun d => g (m * (r * d))) rs ∧
        altDivSum (fun d => g (m * (r * d))) rs ≤ ((2 ^ rs.length : Nat) : Int) * B := by
      have heq : (fun d => g (m * (r * d))) = (fun d => g ((m * r) * d)) := by
        funext d; rw [Nat.mul_assoc]
      rw [heq]
      exact ih (m * r) (fun d hd => by
        rw [Nat.mul_assoc]
        exact hg (r * d) (Nat.mul_dvd_mul_left r hd))
    simp only [altDivSum, List.length_cons, Nat.pow_succ, Int.natCast_mul]
    have h2eq : ((2 : Nat) : Int) = 2 := rfl
    rw [h2eq]
    have hpow : ((2 ^ rs.length : Nat) : Int) * 2 * B =
        ((2 ^ rs.length : Nat) : Int) * B + ((2 ^ rs.length : Nat) : Int) * B := by
      have : ((2 ^ rs.length : Nat) : Int) * 2 = ((2 ^ rs.length : Nat) : Int) + ((2 ^ rs.length : Nat) : Int) := by omega
      rw [this, Int.add_mul]
    have hneg : -(((2 ^ rs.length : Nat) : Int) * 2) * B =
        -(((2 ^ rs.length : Nat) : Int) * B) - (((2 ^ rs.length : Nat) : Int) * B) := by
      rw [Int.neg_mul, hpow]; omega
    have h1a := h1.1; have h1b := h1.2; have h2a := h2.1; have h2b := h2.2
    rw [Int.neg_mul] at h1a h2a
    rw [hpow, hneg]
    omega

theorem exists_true_of_countPred_pos (P : Nat → Bool) (X : Nat) (hpos : 1 ≤ countPred P X) :
    ∃ t, t < X ∧ P t = true := by
  induction X with
  | zero => simp [countPred] at hpos
  | succ X ih =>
    rw [countPred] at hpos
    cases hPX : P X
    · simp [hPX] at hpos
      rcases ih hpos with ⟨t, ht, hPt⟩
      exact ⟨t, by omega, hPt⟩
    · exact ⟨X, by omega, hPX⟩

/-- **Theorem 41 (Pure-Integer Jacobsthal Upper Bound for Arithmetic Progressions)**:
For ANY list `L` of `k` pairwise-distinct primes (product `N = prodList L`, totient `Φ = totientList L`),
any `a, p` with `r ∤ p` for all `r ∈ L`, and any `X` satisfying `2^k * N ≤ X * Φ`,
there exists `t < X` such that NO prime `r ∈ L` divides `a + t * p`. -/
theorem jacobsthal_ap_upper_bound (a p X : Nat) (L : List Nat)
    (hL : PairwiseDistinctPrimes L) (hcop : ∀ r, r ∈ L → ¬ (r ∣ p))
    (hX : 2 ^ L.length * prodList L ≤ X * totientList L) :
    ∃ t, t < X ∧ ∀ r, r ∈ L → ¬ (r ∣ a + t * p) := by
  let N := prodList L
  have hN_pos : 1 ≤ N := prodList_pos L hL
  have hgcd_N : Nat.gcd p N = 1 := gcd_prod_eq_one L hL hcop
  -- Express N * avoidCount - X * totientList L as altDivSum of scaled errors
  have hIE : altDivSum (fun d => (divCount a p X d : Int)) L = (avoidCount a p X L : Int) := by
    have h := altDivSum_divCount_general a p X L 1 hL (fun r hr hr1 => by
      have hrp := isPrime_of_mem_pdp hL hr
      have := hrp.1; have := Nat.le_of_dvd (by omega) hr1; omega)
    simpa [avoidCount] using h
  have hMain : altDivSum (fun d => (X : Int) * ((N / d : Nat) : Int)) L =
      (X : Int) * (totientList L : Int) := by
    have h := altDivSum_mainTerm X L 1 hL
    simpa [N] using h
  let err : Nat → Int := fun d => (N : Int) * (divCount a p X d : Int) - (X : Int) * ((N / d : Nat) : Int)
  have herr_sum : altDivSum err L =
      (N : Int) * (avoidCount a p X L : Int) - (X : Int) * (totientList L : Int) := by
    rw [altDivSum_sub, altDivSum_mul_const, hIE, hMain]
  have herr_bnd : ∀ d, d ∣ N → -((N : Int) - 1) ≤ err (1 * d) ∧ err (1 * d) ≤ (N : Int) - 1 := by
    intro d hd
    rw [Nat.one_mul]
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hN_pos
    have hgcd_d : Nat.gcd p d = 1 := by
      have h1 : Nat.gcd p d ∣ Nat.gcd p N := Nat.dvd_gcd (Nat.gcd_dvd_left p d) (Nat.dvd_trans (Nat.gcd_dvd_right p d) hd)
      rw [hgcd_N] at h1
      have hpos : 1 ≤ Nat.gcd p d := Nat.pos_of_ne_zero (fun h0 => by
        have := Nat.gcd_eq_zero_iff.mp h0; omega)
      have := Nat.le_of_dvd (by omega) h1; omega
    rcases divCount_error_bound a p X d hd_pos hgcd_d with ⟨hlo, hhi⟩
    let qd := N / d
    have hqd_mul : d * qd = N := Nat.mul_div_cancel' hd
    have hqd_pos : 1 ≤ qd := by
      by_cases h0 : qd = 0
      · rw [h0, Nat.mul_zero] at hqd_mul; exact False.elim (by omega)
      · exact Nat.pos_of_ne_zero h0
    have hqd_ge1_i : (1 : Int) ≤ (qd : Int) := by omega
    have hqd_i : (0 : Int) ≤ (qd : Int) := by omega
    have herr_eq : err d = (qd : Int) * ((d : Int) * (divCount a p X d : Int) - (X : Int)) := by
      simp only [err, qd]
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (qd : Int) (d : Int)]
      have hN_eq : (d : Int) * (qd : Int) = (N : Int) := by
        simpa [Int.natCast_mul] using congrArg (fun z : Nat => (z : Int)) hqd_mul
      rw [hN_eq, Int.mul_comm (qd : Int) (X : Int)]
    rw [herr_eq]
    have hmul_lo := Int.mul_le_mul_of_nonneg_left hlo hqd_i
    have hmul_hi := Int.mul_le_mul_of_nonneg_left hhi hqd_i
    have hqd_dm1 : (qd : Int) * ((d : Int) - 1) = (N : Int) - (qd : Int) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_comm (qd : Int) (d : Int)]
      have hN_eq : (d : Int) * (qd : Int) = (N : Int) := by
        simpa [Int.natCast_mul] using congrArg (fun z : Nat => (z : Int)) hqd_mul
      rw [hN_eq]
    have hqd_neg : (qd : Int) * -((d : Int) - 1) = -((N : Int) - (qd : Int)) := by
      rw [Int.mul_neg, hqd_dm1]
    rw [hqd_neg] at hmul_lo
    rw [hqd_dm1] at hmul_hi
    dsimp only [qd] at hqd_ge1_i hmul_lo hmul_hi ⊢
    exact ⟨by omega, by omega⟩
  have htot_bnd := altDivSum_bound err ((N : Int) - 1) L 1 herr_bnd
  have hsum_eq : altDivSum (fun d => err (1 * d)) L = altDivSum err L := by
    congr 1; funext d; rw [Nat.one_mul]
  rw [hsum_eq, herr_sum] at htot_bnd
  have hX_i : ((2 ^ L.length : Nat) : Int) * (N : Int) ≤ (X : Int) * (totientList L : Int) := by
    simpa [N, Int.natCast_mul] using Int.ofNat_le.mpr hX
  have h2pos : (1 : Int) ≤ ((2 ^ L.length : Nat) : Int) := by
    have : 1 ≤ 2 ^ L.length := Nat.one_le_pow _ _ (by omega)
    omega
  have hstrict : ((2 ^ L.length : Nat) : Int) * ((N : Int) - 1) < ((2 ^ L.length : Nat) : Int) * (N : Int) := by
    rw [Int.mul_sub, Int.mul_one]; omega
  have hN_av_pos : (0 : Int) < (N : Int) * (avoidCount a p X L : Int) := by
    have h1 := htot_bnd.1
    have hneg_eq : -((2 ^ L.length : Nat) : Int) * ((N : Int) - 1) =
        -(((2 ^ L.length : Nat) : Int) * ((N : Int) - 1)) := Int.neg_mul _ _
    rw [hneg_eq] at h1
    dsimp only [N] at h1 hstrict hX_i ⊢
    omega
  have hav_pos : 1 ≤ avoidCount a p X L := by
    by_cases h0 : avoidCount a p X L = 0
    · rw [h0] at hN_av_pos; simp at hN_av_pos
    · omega
  rcases exists_true_of_countPred_pos _ X hav_pos with ⟨t, ht, hPt⟩
  refine ⟨t, ht, ?_⟩
  intro r hr hdiv
  have hall := List.all_eq_true.mp hPt r hr
  simp [hdiv] at hall

/-- **Theorem 42 (Unconditional `ω(2n - 1)`–Totient Lower Bound for Any Non-Divisor Prime)**:
Fusing Theorem 35 (`jacobsthal_run_of_nondivisor_prime`) and Theorem 41 (`jacobsthal_ap_upper_bound`):
if `3 ∣ (2n - 1)`, `q = 2u` is a valid period, `p ∣ (2n - 1)` with `p ∤ q`, and `L` is any list of
pairwise-distinct primes (all `≠ p`) containing every prime factor of `2n - 1` other than `p`, then
`(4 * u / p - u / p) * totientList L < 2 ^ L.length * prodList L`! -/
theorem omega_totient_bound_of_nondivisor_prime (n q p : Nat) (L : List Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hpM : p ∣ 2 * n - 1) (hpnq : ¬ (p ∣ q))
    (hL : PairwiseDistinctPrimes L)
    (hL_nep : ∀ r, r ∈ L → r ≠ p)
    (hL_cov : ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≠ p → r ∈ L) :
    (4 * (q / 2) / p - (q / 2) / p) * totientList L < 2 ^ L.length * prodList L := by
  let u := q / 2
  let m0 := u / p + 1
  let X := 4 * u / p - u / p
  have hp_pos : 0 < p := by have := hp.1; omega
  have hcop : ∀ r, r ∈ L → ¬ (r ∣ p) := by
    intro r hr hrp
    have hr_prime : IsPrime r := by
      clear hL_nep hL_cov hrp
      induction L with
      | nil => cases hr
      | cons z zs ih =>
        rcases hL with ⟨hz, _, hzs⟩
        cases hr with
        | head => exact hz
        | tail _ ht => exact ih hzs ht
    rcases hp.2 r hrp with h1 | h2
    · have := hr_prime.1; omega
    · exact hL_nep r hr h2
  apply Classical.byContradiction
  intro hnot
  have hX : 2 ^ L.length * prodList L ≤ X * totientList L := by
    have hnot' : ¬ (X * totientList L < 2 ^ L.length * prodList L) := hnot
    omega
  rcases jacobsthal_ap_upper_bound (m0 * p - u) p X L hL hcop hX with ⟨t, ht, havoid⟩
  have hlo_m0 : u < m0 * p := by
    have hdm := Nat.div_add_mod u p
    have hmlt := Nat.mod_lt u hp_pos
    have : m0 * p = p * (u / p) + p := by
      simp only [m0]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hlo : u < (m0 + t) * p := by
    have : (m0 + t) * p = m0 * p + t * p := Nat.add_mul m0 t p
    omega
  have hhi : (m0 + t) * p ≤ 4 * u := by
    have hle_m : m0 + t ≤ 4 * u / p := by omega
    have hmul : (m0 + t) * p ≤ (4 * u / p) * p := Nat.mul_le_mul_right p hle_m
    have hdm := Nat.div_add_mod (4 * u) p
    rw [Nat.mul_comm] at hdm
    omega
  rcases jacobsthal_run_of_nondivisor_prime n q p (m0 + t) hn h3 hv hp hpM hpnq hlo hhi with
    ⟨r, hr, hrM, hrnep, _, hrdvd⟩
  have hrmem : r ∈ L := hL_cov r hr hrM hrnep
  have heq_ap : (m0 + t) * p - u = (m0 * p - u) + t * p := by
    rw [Nat.add_mul]; omega
  rw [heq_ap] at hrdvd
  exact havoid r hrmem hrdvd

end OeisA380328
