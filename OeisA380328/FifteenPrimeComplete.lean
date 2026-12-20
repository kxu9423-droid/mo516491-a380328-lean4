import OeisA380328.FifteenPrimeCascade

namespace OeisA380328

/-!
# FifteenPrimeComplete.lean — 100% Unconditional Resolution of `u = 15 * p` (ALL Odd Primes `p ≥ 7`)

This module closes the first infinite three-prime (`ω(u) = 3`) family in MathOverflow #516491
(OEIS A380328) completely unconditionally:

- **Theorem 117 (`inCleanClosure_full_of_fifteen_mul_prime`)**: For EVERY prime `p ≥ 7`,
  `InCleanClosure (15 * p) = (ℤ / (15 * p)ℤ)ˣ`.
- **Theorem 118 (`divisibility_of_fifteen_mul_prime`)**: End-to-end MO #516491 divisibility
  for ALL valid periods `q` with `q / 2 = 15 * p` (`p ≥ 7` prime).

Zero `sorry`, zero `native_decide`, zero Mathlib, strictly standard axioms.
-/

/-! ## Section 1: Elementary arithmetic & least missing unit helpers -/

private theorem prime_three_fc : IsPrime 3 :=
  ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨k, hk⟩
    have hpos : 1 ≤ d := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hk; omega)
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl <;> omega⟩

private theorem prime_five_fc : IsPrime 5 :=
  ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨k, hk⟩
    have hpos : 1 ≤ d := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hk; omega)
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega⟩

private theorem odd_of_prime_ge3_fc {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases h0 : p % 2 = 0
  · have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := hp.2 2 h2
    omega
  · omega

private theorem coprime_fifteen_p_of_not_dvd {p x : Nat}
    (hp : IsPrime p) (h3 : x % 3 ≠ 0) (h5 : x % 5 ≠ 0) (hp_nd : ¬ p ∣ x) :
    Nat.gcd x (15 * p) = 1 := by
  have hgx3 : Nat.gcd x 3 = 1 :=
    gcd_prime_eq_one_of_not_dvd prime_three_fc (fun hd => h3 (Nat.mod_eq_zero_of_dvd hd))
  have hgx5 : Nat.gcd x 5 = 1 :=
    gcd_prime_eq_one_of_not_dvd prime_five_fc (fun hd => h5 (Nat.mod_eq_zero_of_dvd hd))
  have hgxp : Nat.gcd x p = 1 := gcd_prime_eq_one_of_not_dvd hp hp_nd
  have h1 : Nat.gcd 15 x = 1 := by
    have : 15 = 3 * 5 := by omega
    rw [this]
    exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hgx3) (by rw [Nat.gcd_comm]; exact hgx5)
  have h2 : Nat.gcd (15 * p) x = 1 :=
    gcd_mul_eq_one (by omega) h1 (by rw [Nat.gcd_comm]; exact hgxp)
  rw [Nat.gcd_comm]
  exact h2

private theorem coprime_fifteen_p_of_lt_p {p x : Nat}
    (hp : IsPrime p) (hx1 : 1 ≤ x) (hxp : x < p) (h3 : x % 3 ≠ 0) (h5 : x % 5 ≠ 0) :
    Nat.gcd x (15 * p) = 1 :=
  coprime_fifteen_p_of_not_dvd hp h3 h5 (fun hd => by
    have := Nat.le_of_dvd hx1 hd; omega)

private theorem not_dvd_3_of_gcd_15p {p x : Nat} (h : Nat.gcd x (15 * p) = 1) : x % 3 ≠ 0 := by
  intro h0
  have h3x : 3 ∣ x := Nat.dvd_of_mod_eq_zero h0
  have h3u : 3 ∣ 15 * p := ⟨5 * p, by omega⟩
  have h3g : 3 ∣ Nat.gcd x (15 * p) := Nat.dvd_gcd h3x h3u
  rw [h] at h3g
  have := Nat.le_of_dvd (by omega) h3g
  omega

private theorem not_dvd_5_of_gcd_15p {p x : Nat} (h : Nat.gcd x (15 * p) = 1) : x % 5 ≠ 0 := by
  intro h0
  have h5x : 5 ∣ x := Nat.dvd_of_mod_eq_zero h0
  have h5u : 5 ∣ 15 * p := ⟨3 * p, by omega⟩
  have h5g : 5 ∣ Nat.gcd x (15 * p) := Nat.dvd_gcd h5x h5u
  rw [h] at h5g
  have := Nat.le_of_dvd (by omega) h5g
  omega

private theorem least_missing_unit_fc {u : Nat} (hu : 3 ≤ u)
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

private theorem not_inCleanClosure_of_stab_mul {u g r : Nat}
    (hu : 2 ≤ u) (hg : IsStabilizer u g) (hr1 : 1 ≤ r) (hru : r < u)
    (hr_not : ¬ InCleanClosure u r) :
    ¬ InCleanClosure u ((g * r) % u) := by
  intro hy
  rcases isStabilizer_inv hu hg with ⟨gi, hgi, hgi_g⟩
  have hy_ne0 : (g * r) % u ≠ 0 :=
    coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru
  have hy1 : 1 ≤ (g * r) % u := by omega
  have hyu : (g * r) % u < u := Nat.mod_lt _ (by omega)
  have hprod_ne0 : (gi * ((g * r) % u)) % u ≠ 0 :=
    coprime_mul_mod_ne_zero (by omega) hgi.2.2.1 hy1 hyu
  have hin := hgi.2.2.2 ((g * r) % u) hy hy1 hyu hprod_ne0
  have heq : (gi * ((g * r) % u)) % u = r := by
    calc (gi * ((g * r) % u)) % u
        = (gi * (g * r)) % u := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((gi * g) * r) % u := by rw [Nat.mul_assoc]
      _ = (((gi * g) % u) * (r % u)) % u := by rw [Nat.mul_mod]
      _ = (1 * r) % u := by rw [hgi_g, Nat.mod_eq_of_lt hru]
      _ = r := by rw [Nat.one_mul, Nat.mod_eq_of_lt hru]
  rw [heq] at hin
  exact hr_not hin

/-! ## Section 2: `11` and `13` are always in `InCleanClosure (15 * p)` for `p ≥ 17` -/

private theorem inCleanClosure_fifteen_eleven {p : Nat} (hp : IsPrime p) (hp17 : 17 ≤ p) :
    InCleanClosure (15 * p) 11 := by
  have hu : 255 ≤ 15 * p := by omega
  have hu_odd : (15 * p) % 2 = 1 := by
    have hpo := odd_of_prime_ge3_fc hp (by omega); omega
  have h1 : InCleanClosure (15 * p) 1 := InCleanClosure.one
  have h2 : InCleanClosure (15 * p) 2 :=
    inCleanClosure_of_le_eight_any_odd (by omega) hu_odd (by omega) (by omega)
      (coprime_fifteen_p_of_lt_p hp (by omega) (by omega) (by omega) (by omega))
  have h4 : InCleanClosure (15 * p) 4 :=
    inCleanClosure_of_le_eight_any_odd (by omega) hu_odd (by omega) (by omega)
      (coprime_fifteen_p_of_lt_p hp (by omega) (by omega) (by omega) (by omega))
  have h7 : InCleanClosure (15 * p) 7 :=
    inCleanClosure_of_le_eight_any_odd (by omega) hu_odd (by omega) (by omega)
      (coprime_fifteen_p_of_lt_p hp (by omega) (by omega) (by omega) (by omega))
  have h8 : InCleanClosure (15 * p) 8 :=
    inCleanClosure_of_le_eight_any_odd (by omega) hu_odd (by omega) (by omega)
      (coprime_fifteen_p_of_lt_p hp (by omega) (by omega) (by omega) (by omega))
  have h14 : InCleanClosure (15 * p) 14 := by
    have hm := InCleanClosure.of_mul h2 h7 (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at hm
  have hp_nd11 : (15 * p) % 11 ≠ 0 := by
    intro h0
    have h11 : 11 ∣ 15 * p := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.gcd 11 15 = 1 := by decide
    have h11p : 11 ∣ p := Nat.Coprime.dvd_of_dvd_mul_left hcop h11
    have := hp.2 11 h11p
    omega
  have mk11 : ∀ a c, InCleanClosure (15 * p) a → c ≤ 3 → (a + c * (15 * p)) % 11 = 0 →
      InCleanClosure (15 * p) 11 := by
    intro a c ha hc hd
    have hstep := InCleanClosure.of_dvd ha hc (Nat.dvd_of_mod_eq_zero hd)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at hstep
  have hm_lt : (15 * p) % 11 < 11 := Nat.mod_lt _ (by omega)
  have hcases : (15 * p) % 11 = 1 ∨ (15 * p) % 11 = 2 ∨ (15 * p) % 11 = 3 ∨
      (15 * p) % 11 = 4 ∨ (15 * p) % 11 = 5 ∨ (15 * p) % 11 = 6 ∨
      (15 * p) % 11 = 7 ∨ (15 * p) % 11 = 8 ∨ (15 * p) % 11 = 9 ∨
      (15 * p) % 11 = 10 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h
  · exact mk11 8 3 h8 (by omega) (by omega)
  · exact mk11 7 2 h7 (by omega) (by omega)
  · exact mk11 8 1 h8 (by omega) (by omega)
  · exact mk11 7 1 h7 (by omega) (by omega)
  · exact mk11 1 2 h1 (by omega) (by omega)
  · exact mk11 4 3 h4 (by omega) (by omega)
  · exact mk11 4 1 h4 (by omega) (by omega)
  · exact mk11 14 1 h14 (by omega) (by omega)
  · exact mk11 2 1 h2 (by omega) (by omega)
  · exact mk11 1 1 h1 (by omega) (by omega)

private theorem inCleanClosure_fifteen_thirteen {p : Nat} (hp : IsPrime p) (hp17 : 17 ≤ p) :
    InCleanClosure (15 * p) 13 := by
  have hu : 255 ≤ 15 * p := by omega
  have hu_odd : (15 * p) % 2 = 1 := by
    have hpo := odd_of_prime_ge3_fc hp (by omega); omega
  have h1 : InCleanClosure (15 * p) 1 := InCleanClosure.one
  have h2 : InCleanClosure (15 * p) 2 :=
    inCleanClosure_of_le_eight_any_odd (by omega) hu_odd (by omega) (by omega)
      (coprime_fifteen_p_of_lt_p hp (by omega) (by omega) (by omega) (by omega))
  have h4 : InCleanClosure (15 * p) 4 :=
    inCleanClosure_of_le_eight_any_odd (by omega) hu_odd (by omega) (by omega)
      (coprime_fifteen_p_of_lt_p hp (by omega) (by omega) (by omega) (by omega))
  have h7 : InCleanClosure (15 * p) 7 :=
    inCleanClosure_of_le_eight_any_odd (by omega) hu_odd (by omega) (by omega)
      (coprime_fifteen_p_of_lt_p hp (by omega) (by omega) (by omega) (by omega))
  have h8 : InCleanClosure (15 * p) 8 :=
    inCleanClosure_of_le_eight_any_odd (by omega) hu_odd (by omega) (by omega)
      (coprime_fifteen_p_of_lt_p hp (by omega) (by omega) (by omega) (by omega))
  have h11 : InCleanClosure (15 * p) 11 := inCleanClosure_fifteen_eleven hp hp17
  have h16 : InCleanClosure (15 * p) 16 := by
    have hm := InCleanClosure.of_mul h2 h8 (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at hm
  have h32 : InCleanClosure (15 * p) 32 := by
    have hm := InCleanClosure.of_mul h4 h8 (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at hm
  have hp_nd13 : (15 * p) % 13 ≠ 0 := by
    intro h0
    have h13 : 13 ∣ 15 * p := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.gcd 13 15 = 1 := by decide
    have h13p : 13 ∣ p := Nat.Coprime.dvd_of_dvd_mul_left hcop h13
    have := hp.2 13 h13p
    omega
  have mk13 : ∀ a c, InCleanClosure (15 * p) a → c ≤ 3 → (a + c * (15 * p)) % 13 = 0 →
      InCleanClosure (15 * p) 13 := by
    intro a c ha hc hd
    have hstep := InCleanClosure.of_dvd ha hc (Nat.dvd_of_mod_eq_zero hd)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at hstep
  have hm_lt : (15 * p) % 13 < 13 := Nat.mod_lt _ (by omega)
  have hcases : (15 * p) % 13 = 1 ∨ (15 * p) % 13 = 2 ∨ (15 * p) % 13 = 3 ∨
      (15 * p) % 13 = 4 ∨ (15 * p) % 13 = 5 ∨ (15 * p) % 13 = 6 ∨
      (15 * p) % 13 = 7 ∨ (15 * p) % 13 = 8 ∨ (15 * p) % 13 = 9 ∨
      (15 * p) % 13 = 10 ∨ (15 * p) % 13 = 11 ∨ (15 * p) % 13 = 12 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
  · exact mk13 11 2 h11 (by omega) (by omega)
  · exact mk13 11 1 h11 (by omega) (by omega)
  · exact mk13 7 2 h7 (by omega) (by omega)
  · exact mk13 1 3 h1 (by omega) (by omega)
  · exact mk13 8 1 h8 (by omega) (by omega)
  · exact mk13 7 1 h7 (by omega) (by omega)
  · exact mk13 32 1 h32 (by omega) (by omega)
  · exact mk13 2 3 h2 (by omega) (by omega)
  · exact mk13 4 1 h4 (by omega) (by omega)
  · exact mk13 16 1 h16 (by omega) (by omega)
  · exact mk13 2 1 h2 (by omega) (by omega)
  · exact mk13 1 1 h1 (by omega) (by omega)

/-! ## Section 3: Coprime-to-15 counting & multiplicative pigeonhole modulo `r` -/

private def cop15List (n : Nat) : List Nat :=
  (List.range n).filterMap fun i =>
    let x := i + 1
    if x % 3 != 0 && x % 5 != 0 then some x else none

private def countCop15 (n : Nat) : Nat :=
  (cop15List n).length

private theorem countCop15_succ (n : Nat) :
    countCop15 (n + 1) =
      countCop15 n + (if (n + 1) % 3 != 0 && (n + 1) % 5 != 0 then 1 else 0) := by
  unfold countCop15 cop15List
  rw [List.range_succ, List.filterMap_append, List.length_append]
  by_cases h : ((n + 1) % 3 != 0 && (n + 1) % 5 != 0) = true
  · simp only [List.filterMap_cons, List.filterMap_nil, h, ↓reduceIte, List.length_cons, List.length_nil]
  · have hf : ((n + 1) % 3 != 0 && (n + 1) % 5 != 0) = false := Bool.eq_false_iff.mpr h
    simp only [List.filterMap_cons, List.filterMap_nil, hf, Bool.false_eq_true, ↓reduceIte, List.length_nil]

private theorem countCop15_add_15 (n : Nat) :
    countCop15 (n + 15) = countCop15 n + 8 := by
  have h15 : countCop15 (n + 15) = countCop15 n +
      ((if (n + 1) % 3 != 0 && (n + 1) % 5 != 0 then 1 else 0) +
       (if (n + 2) % 3 != 0 && (n + 2) % 5 != 0 then 1 else 0) +
       (if (n + 3) % 3 != 0 && (n + 3) % 5 != 0 then 1 else 0) +
       (if (n + 4) % 3 != 0 && (n + 4) % 5 != 0 then 1 else 0) +
       (if (n + 5) % 3 != 0 && (n + 5) % 5 != 0 then 1 else 0) +
       (if (n + 6) % 3 != 0 && (n + 6) % 5 != 0 then 1 else 0) +
       (if (n + 7) % 3 != 0 && (n + 7) % 5 != 0 then 1 else 0) +
       (if (n + 8) % 3 != 0 && (n + 8) % 5 != 0 then 1 else 0) +
       (if (n + 9) % 3 != 0 && (n + 9) % 5 != 0 then 1 else 0) +
       (if (n + 10) % 3 != 0 && (n + 10) % 5 != 0 then 1 else 0) +
       (if (n + 11) % 3 != 0 && (n + 11) % 5 != 0 then 1 else 0) +
       (if (n + 12) % 3 != 0 && (n + 12) % 5 != 0 then 1 else 0) +
       (if (n + 13) % 3 != 0 && (n + 13) % 5 != 0 then 1 else 0) +
       (if (n + 14) % 3 != 0 && (n + 14) % 5 != 0 then 1 else 0) +
       (if (n + 15) % 3 != 0 && (n + 15) % 5 != 0 then 1 else 0)) := by
    simp only [countCop15_succ, Nat.add_assoc]
  rw [h15]
  have hsum : ∀ m < 15,
      ((if (m + 1) % 3 != 0 && (m + 1) % 5 != 0 then 1 else 0) +
       (if (m + 2) % 3 != 0 && (m + 2) % 5 != 0 then 1 else 0) +
       (if (m + 3) % 3 != 0 && (m + 3) % 5 != 0 then 1 else 0) +
       (if (m + 4) % 3 != 0 && (m + 4) % 5 != 0 then 1 else 0) +
       (if (m + 5) % 3 != 0 && (m + 5) % 5 != 0 then 1 else 0) +
       (if (m + 6) % 3 != 0 && (m + 6) % 5 != 0 then 1 else 0) +
       (if (m + 7) % 3 != 0 && (m + 7) % 5 != 0 then 1 else 0) +
       (if (m + 8) % 3 != 0 && (m + 8) % 5 != 0 then 1 else 0) +
       (if (m + 9) % 3 != 0 && (m + 9) % 5 != 0 then 1 else 0) +
       (if (m + 10) % 3 != 0 && (m + 10) % 5 != 0 then 1 else 0) +
       (if (m + 11) % 3 != 0 && (m + 11) % 5 != 0 then 1 else 0) +
       (if (m + 12) % 3 != 0 && (m + 12) % 5 != 0 then 1 else 0) +
       (if (m + 13) % 3 != 0 && (m + 13) % 5 != 0 then 1 else 0) +
       (if (m + 14) % 3 != 0 && (m + 14) % 5 != 0 then 1 else 0) +
       (if (m + 15) % 3 != 0 && (m + 15) % 5 != 0 then 1 else 0)) = 8 := by decide
  have hm := hsum (n % 15) (Nat.mod_lt n (by omega))
  have hrep : ∀ k, ((n + k) % 3 != 0 && (n + k) % 5 != 0) =
      ((n % 15 + k) % 3 != 0 && (n % 15 + k) % 5 != 0) := fun k => by
    have h1 : (n + k) % 3 = (n % 15 + k) % 3 := by omega
    have h2 : (n + k) % 5 = (n % 15 + k) % 5 := by omega
    rw [h1, h2]
  simp only [hrep]
  omega

private theorem countCop15_lower_bound (n : Nat) :
    8 * n ≤ 15 * countCop15 n + 6 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h15 : n < 15
    · have hfin : ∀ m < 15, 8 * m ≤ 15 * countCop15 m + 6 := by decide
      exact hfin n h15
    · have hprev := ih (n - 15) (by omega)
      have hadd := countCop15_add_15 (n - 15)
      have heq : n - 15 + 15 = n := by omega
      rw [heq] at hadd
      omega

private theorem countCop15_double_gt {r : Nat} (hr17 : 17 ≤ r) :
    r - 1 < countCop15 (r - 1) + countCop15 (r - 1) := by
  have hb := countCop15_lower_bound (r - 1)
  omega

private theorem countCop15_eight_ninths_gt {r : Nat} (hr83 : 83 ≤ r) :
    r - 1 < countCop15 ((8 * r) / 9) + countCop15 (r - 1) := by
  by_cases h110 : 110 ≤ r
  · have hb1 := countCop15_lower_bound ((8 * r) / 9)
    have hb2 := countCop15_lower_bound (r - 1)
    omega
  · have hfin : ∀ m < 110, 83 ≤ m → m - 1 < countCop15 ((8 * m) / 9) + countCop15 (m - 1) := by
      decide
    exact hfin r (by omega) hr83

private theorem mem_cop15List_iff {n x : Nat} :
    x ∈ cop15List n ↔ 1 ≤ x ∧ x ≤ n ∧ x % 3 ≠ 0 ∧ x % 5 ≠ 0 := by
  unfold cop15List
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hsome⟩
    split at hsome
    · rename_i hc
      injection hsome with hx
      subst hx
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      exact ⟨by omega, by omega, hc.1, hc.2⟩
    · contradiction
  · rintro ⟨hx1, hxn, h3, h5⟩
    refine ⟨x - 1, by omega, ?_⟩
    have heq : x - 1 + 1 = x := by omega
    rw [heq]
    have hc : ((x % 3 != 0 && x % 5 != 0) = true) := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨h3, h5⟩
    simp [hc]

private theorem nodup_cop15List (n : Nat) : (cop15List n).Nodup := by
  induction n with
  | zero => simp [cop15List]
  | succ m ih =>
    unfold cop15List
    rw [List.range_succ, List.filterMap_append]
    by_cases h : ((m + 1) % 3 != 0 && (m + 1) % 5 != 0) = true
    · simp only [List.filterMap_cons, List.filterMap_nil, h, ↓reduceIte]
      rw [List.nodup_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      have hmem : a ∈ cop15List m := ha
      have ⟨_, ham, _, _⟩ := mem_cop15List_iff.mp hmem
      omega
    · have hf : ((m + 1) % 3 != 0 && (m + 1) % 5 != 0) = false := Bool.eq_false_iff.mpr h
      simp only [List.filterMap_cons, List.filterMap_nil, hf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ih

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (by simp)
    have ht_sub : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun heq => hnd.1 (by rw [← heq]; exact hx))).mpr (hsub x (by simp [hx]))
    have ih := length_le_of_nodup_subset t (l2.erase a) hnd.2 ht_sub
    have hlen : (l2.erase a).length + 1 = l2.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem exists_mem_of_length_sum_gt {α : Type} [DecidableEq α]
    (l1 l2 U : List α) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hsub1 : ∀ x ∈ l1, x ∈ U) (hsub2 : ∀ x ∈ l2, x ∈ U)
    (hgt : U.length < l1.length + l2.length) :
    ∃ x, x ∈ l1 ∧ x ∈ l2 := by
  by_cases hex : ∃ x, x ∈ l1 ∧ x ∈ l2
  · exact hex
  · exfalso
    have hdisj : ∀ x ∈ l1, x ∉ l2 := fun x hx1 hx2 => hex ⟨x, hx1, hx2⟩
    have hnd12 : (l1 ++ l2).Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb heq => hdisj a ha (by rw [heq]; exact hb)⟩
    have hsub12 : ∀ x ∈ l1 ++ l2, x ∈ U := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hsub1 x h1
      · exact hsub2 x h2
    have hle := length_le_of_nodup_subset (l1 ++ l2) U hnd12 hsub12
    rw [List.length_append] at hle
    omega

private theorem exists_mod_inv_prime {r y : Nat} (hr : IsPrime r) (hy1 : 1 ≤ y) (hyr : y < r) :
    ∃ z, 1 ≤ z ∧ z < r ∧ (y * z) % r = 1 := by
  have hr2 : 2 ≤ r := hr.1
  have hcop : Nat.gcd y r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun hd => by
    have := Nat.le_of_dvd hy1 hd; omega)
  have hinv_ex : ∃ z, z < r ∧ (y * z) % r = 1 := by
    rcases exists_eq_of_lt_bound r (fun k => (y ^ k) % r) (fun k _ => Nat.mod_lt _ (by omega)) with
      ⟨i, j, hij, _, heq⟩
    have hpow_cop : ∀ m, Nat.gcd (y ^ m) r = 1 := fun m => by
      induction m with
      | zero => simp
      | succ k ih => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ih hcop
    have hpos : 1 ≤ y ^ (j - i) := Nat.one_le_pow _ _ hy1
    have hd : r ∣ y ^ i * (y ^ (j - i) - 1) := by
      have hmul : y ^ i * (y ^ (j - i) - 1) + y ^ i = y ^ j := by
        calc y ^ i * (y ^ (j - i) - 1) + y ^ i
            = y ^ i * (y ^ (j - i) - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = y ^ i * y ^ (j - i) := by rw [Nat.sub_add_cancel hpos]
          _ = y ^ (i + (j - i)) := by rw [← Nat.pow_add]
          _ = y ^ j := by rw [Nat.add_sub_of_le (by omega)]
      apply Nat.dvd_of_mod_eq_zero
      have h1 : (y ^ i * (y ^ (j - i) - 1) + y ^ i) % r = y ^ i % r := by rw [hmul, ← heq]
      rw [Nat.add_mod] at h1
      have ha : y ^ i * (y ^ (j - i) - 1) % r < r := Nat.mod_lt _ (by omega)
      have hb : y ^ i % r < r := Nat.mod_lt _ (by omega)
      by_cases hlt : y ^ i * (y ^ (j - i) - 1) % r + y ^ i % r < r
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega)] at h1
        rw [Nat.mod_eq_of_lt (by omega)] at h1
        omega
    have hd2 : r ∣ (y ^ (j - i) - 1) := dvd_of_coprime_mul (hpow_cop i) hd
    have hmod1 : y ^ (j - i) % r = 1 := by
      have h0 : (y ^ (j - i) - 1) % r = 0 := Nat.mod_eq_zero_of_dvd hd2
      have hsplit : y ^ (j - i) = (y ^ (j - i) - 1) + 1 := by omega
      rw [hsplit, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    refine ⟨(y ^ (j - i - 1)) % r, Nat.mod_lt _ (by omega), ?_⟩
    calc (y * (y ^ (j - i - 1) % r)) % r
        = (y * y ^ (j - i - 1)) % r := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = y ^ (j - i - 1 + 1) % r := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = y ^ (j - i) % r := by rw [Nat.sub_add_cancel (by omega)]
      _ = 1 := hmod1
  rcases hinv_ex with ⟨z, hzr, hz1⟩
  have hzp : 1 ≤ z := by
    by_cases h0 : z = 0
    · subst h0; simp at hz1
    · omega
  exact ⟨z, hzp, hzr, hz1⟩

private theorem pigeonhole_coprime15_inv {u r lim : Nat}
    (_hu : 3 ≤ u) (hr : IsPrime r) (_hru : r < u) (hr_cop : Nat.gcd r u = 1)
    (hlim : lim ≤ r - 1)
    (hcnt : r - 1 < countCop15 lim + countCop15 (r - 1)) :
    ∃ x y, 1 ≤ x ∧ x ≤ r - 1 ∧ x % 3 ≠ 0 ∧ x % 5 ≠ 0 ∧
           1 ≤ y ∧ y ≤ lim ∧ y % 3 ≠ 0 ∧ y % 5 ≠ 0 ∧
           r ∣ (x * y + u) := by
  have hr2 : 2 ≤ r := hr.1
  have hu_mod_ne0 : u % r ≠ 0 := by
    intro h0
    have hru_dvd : r ∣ u := Nat.dvd_of_mod_eq_zero h0
    have hrg : r ∣ Nat.gcd r u := Nat.dvd_gcd (Nat.dvd_refl r) hru_dvd
    rw [hr_cop] at hrg
    have := Nat.le_of_dvd (by omega) hrg
    omega
  let invMod (y : Nat) : Nat :=
    if h : 1 ≤ y ∧ y < r then
      let z := Classical.choose (exists_mod_inv_prime hr h.1 h.2)
      ((r - u % r) * z) % r
    else 0
  have hinv_spec : ∀ y, 1 ≤ y → y < r →
      1 ≤ invMod y ∧ invMod y < r ∧ r ∣ (invMod y * y + u) := by
    intro y hy1 hyr
    have hd : invMod y = ((r - u % r) * Classical.choose (exists_mod_inv_prime hr hy1 hyr)) % r := by
      simp only [invMod, hy1, hyr, and_self, ↓reduceDIte]
    rw [hd]
    have hz := Classical.choose_spec (exists_mod_inv_prime hr hy1 hyr)
    let z := Classical.choose (exists_mod_inv_prime hr hy1 hyr)
    have hz_spec : 1 ≤ z ∧ z < r ∧ (y * z) % r = 1 := hz
    have hlt : ((r - u % r) * z) % r < r := Nat.mod_lt _ (by omega)
    have hne0 : ((r - u % r) * z) % r ≠ 0 := by
      intro h0
      have hdvd : r ∣ (r - u % r) * z := Nat.dvd_of_mod_eq_zero h0
      have hcop_z : Nat.gcd z r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun h => by
        have := Nat.le_of_dvd hz_spec.1 h; omega)
      have hdvd' : r ∣ (r - u % r) := by
        rw [Nat.mul_comm] at hdvd
        exact dvd_of_coprime_mul hcop_z hdvd
      have hlt_u : u % r < r := Nat.mod_lt u (by omega)
      have hle := Nat.le_of_dvd (by omega) hdvd'
      omega
    have hmul_mod : (((r - u % r) * z) % r * y + u) % r = 0 := by
      have h1 : (((r - u % r) * z) % r * y) % r = ((r - u % r) * (y * z)) % r := by
        calc (((r - u % r) * z) % r * y) % r
            = (((r - u % r) * z) * y) % r := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((r - u % r) * (y * z)) % r := by rw [Nat.mul_assoc, Nat.mul_comm z y]
      have h2 : ((r - u % r) * (y * z)) % r = (r - u % r) % r := by
        rw [Nat.mul_mod, hz_spec.2.2, Nat.mul_one, Nat.mod_mod]
      have h3 : (((r - u % r) * z) % r * y + u) % r = ((r - u % r) % r + u % r) % r := by
        rw [Nat.add_mod, h1, h2]
      rw [h3]
      have hlt_u : u % r < r := Nat.mod_lt u (by omega)
      rw [Nat.mod_eq_of_lt (by omega : r - u % r < r)]
      have hsum : r - u % r + u % r = r := by omega
      rw [hsum, Nat.mod_self]
    change 1 ≤ ((r - u % r) * z) % r ∧ ((r - u % r) * z) % r < r ∧ r ∣ (((r - u % r) * z) % r * y + u)
    exact ⟨by omega, hlt, Nat.dvd_of_mod_eq_zero hmul_mod⟩
  have hinv_inj : ∀ y1 y2, 1 ≤ y1 → y1 < r → 1 ≤ y2 → y2 < r → invMod y1 = invMod y2 → y1 = y2 := by
    intro y1 y2 hy1 hy1r hy2 hy2r heq
    have hs1 := hinv_spec y1 hy1 hy1r
    have hs2 := hinv_spec y2 hy2 hy2r
    rw [heq] at hs1
    have hx := hs2.1
    have hxr := hs2.2.1
    have hcop_x : Nat.gcd (invMod y2) r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun h => by
      have := Nat.le_of_dvd hx h; omega)
    rcases hs1.2.2 with ⟨k1, hk1⟩
    rcases hs2.2.2 with ⟨k2, hk2⟩
    by_cases hle : y1 ≤ y2
    · have hd : r ∣ invMod y2 * (y2 - y1) := ⟨k2 - k1, by
        have h1 : invMod y2 * y2 - invMod y2 * y1 = r * k2 - r * k1 := by omega
        rw [Nat.mul_sub, Nat.mul_sub]
        exact h1⟩
      have hd' : r ∣ (y2 - y1) := dvd_of_coprime_mul hcop_x hd
      by_cases h0 : y2 - y1 = 0
      · omega
      · have := Nat.le_of_dvd (by omega) hd'; omega
    · have hd : r ∣ invMod y2 * (y1 - y2) := ⟨k1 - k2, by
        have h1 : invMod y2 * y1 - invMod y2 * y2 = r * k1 - r * k2 := by omega
        rw [Nat.mul_sub, Nat.mul_sub]
        exact h1⟩
      have hd' : r ∣ (y1 - y2) := dvd_of_coprime_mul hcop_x hd
      have := Nat.le_of_dvd (by omega) hd'; omega
  let l1 := (cop15List lim).map invMod
  let l2 := cop15List (r - 1)
  let U := (List.range (r - 1)).map (· + 1)
  have hnd_map : ∀ (l : List Nat), l.Nodup → (∀ y ∈ l, 1 ≤ y ∧ y < r) → (l.map invMod).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hnd hmem_src
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun y hy => hmem_src y (by simp [hy]))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
      have ha_b := hmem_src a (by simp)
      have hb_b := hmem_src b (by simp [hb])
      have heq := hinv_inj b a hb_b.1 hb_b.2 ha_b.1 ha_b.2 hba
      exact hnd.1 (by rw [← heq]; exact hb)
  have hnd1 : l1.Nodup := hnd_map (cop15List lim) (nodup_cop15List lim) (fun y hy => by
    have ⟨h1, h2, _, _⟩ := mem_cop15List_iff.mp hy
    exact ⟨h1, by omega⟩)
  have hsub1 : ∀ x ∈ l1, x ∈ U := fun x hx => by
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have ⟨hy1, hyl, _, _⟩ := mem_cop15List_iff.mp hy
    have hs := hinv_spec y hy1 (by omega)
    simp only [U, List.mem_map, List.mem_range]
    exact ⟨invMod y - 1, by omega, by omega⟩
  have hsub2 : ∀ x ∈ l2, x ∈ U := fun x hx => by
    have ⟨hx1, hxr, _, _⟩ := mem_cop15List_iff.mp hx
    simp only [U, List.mem_map, List.mem_range]
    exact ⟨x - 1, by omega, by omega⟩
  have hgt : U.length < l1.length + l2.length := by
    simp only [U, l1, l2, List.length_map, List.length_range]
    exact hcnt
  rcases exists_mem_of_length_sum_gt l1 l2 U hnd1 (nodup_cop15List (r - 1)) hsub1 hsub2 hgt with
    ⟨x, hx1, hx2⟩
  rcases List.mem_map.mp hx1 with ⟨y, hy, rfl⟩
  have ⟨hy1, hyl, hy3, hy5⟩ := mem_cop15List_iff.mp hy
  have ⟨hx1', hxr', hx3, hx5⟩ := mem_cop15List_iff.mp hx2
  have hs := hinv_spec y hy1 (by omega)
  exact ⟨invMod y, y, hx1', hxr', hx3, hx5, hy1, hyl, hy3, hy5, hs.2.2⟩

private theorem inCleanClosure_contradict_of_pigeonhole {p r lim : Nat}
    (hp : IsPrime p) (hp7 : 7 ≤ p) (hr : IsPrime r) (hrp : r < p)
    (hr_cop : Nat.gcd r (15 * p) = 1)
    (hlim : lim ≤ r - 1)
    (hcnt : r - 1 < countCop15 lim + countCop15 (r - 1))
    (hprod : (r - 1) * lim < 3 * (15 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (15 * p) = 1 → InCleanClosure (15 * p) x) :
    InCleanClosure (15 * p) r := by
  have hu : 3 ≤ 15 * p := by omega
  rcases pigeonhole_coprime15_inv hu hr (by omega) hr_cop hlim hcnt with
    ⟨x, y, hx1, hxr, hx3, hx5, hy1, hyl, hy3, hy5, hdvd⟩
  have hx_cop : Nat.gcd x (15 * p) = 1 := coprime_fifteen_p_of_lt_p hp hx1 (by omega) hx3 hx5
  have hy_cop : Nat.gcd y (15 * p) = 1 := coprime_fifteen_p_of_lt_p hp hy1 (by omega) hy3 hy5
  have hx_in : InCleanClosure (15 * p) x := hmin x hx1 (by omega) hx_cop
  have hy_in : InCleanClosure (15 * p) y := hmin y hy1 (by omega) hy_cop
  have hxy_lt : x * y < 3 * (15 * p) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hxr hyl) hprod
  have hxy_ne0 : (x * y) % (15 * p) ≠ 0 := by
    have hcop_xy := gcd_mul_eq_one (by omega : 1 ≤ 15 * p) hx_cop hy_cop
    intro h0
    have hud : 15 * p ∣ x * y := Nat.dvd_of_mod_eq_zero h0
    have hg : 15 * p ∣ Nat.gcd (x * y) (15 * p) := Nat.dvd_gcd hud (Nat.dvd_refl _)
    rw [hcop_xy] at hg
    have := Nat.le_of_dvd (by omega) hg
    omega
  have hxy_in : InCleanClosure (15 * p) ((x * y) % (15 * p)) :=
    InCleanClosure.of_mul hx_in hy_in (by omega) hxy_ne0
  have hq_lt3 : (x * y) / (15 * p) < 3 :=
    Nat.div_lt_of_lt_mul (by omega : x * y < (15 * p) * 3)
  have hdiv_eq : (x * y) % (15 * p) + ((x * y) / (15 * p) + 1) * (15 * p) = x * y + 15 * p := by
    have hdm : 15 * p * ((x * y) / (15 * p)) + (x * y) % (15 * p) = x * y :=
      Nat.div_add_mod (x * y) (15 * p)
    have hmul : ((x * y) / (15 * p) + 1) * (15 * p) = 15 * p * ((x * y) / (15 * p)) + 15 * p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hr_dvd' : r ∣ (x * y) % (15 * p) + ((x * y) / (15 * p) + 1) * (15 * p) := by
    rw [hdiv_eq]; exact hdvd
  have hstep := InCleanClosure.of_dvd hxy_in (by omega : (x * y) / (15 * p) + 1 ≤ 3) hr_dvd'
    (by rw [Nat.mod_eq_of_lt (by omega)]; have := hr.1; omega)
  rwa [Nat.mod_eq_of_lt (by omega)] at hstep

/-! ## Section 4: Unconditional resolution for ALL primes `p ≥ 139` -/

private theorem inCleanClosure_full_of_fifteen_mul_prime_ge_139 {p : Nat}
    (hp : IsPrime p) (hp139 : 139 ≤ p) :
    ∀ a, 1 ≤ a → a < 15 * p → Nat.gcd a (15 * p) = 1 → InCleanClosure (15 * p) a := by
  by_cases hall : ∀ a, 1 ≤ a → a < 15 * p → Nat.gcd a (15 * p) = 1 → InCleanClosure (15 * p) a
  · exact hall
  · exfalso
    rcases least_missing_unit_fc (by omega : 3 ≤ 15 * p) hall with
      ⟨r, hr_prime, hr1, hru, hr_cop, hr_not, hr_min⟩
    have hu_odd : (15 * p) % 2 = 1 := by
      have hpo := odd_of_prime_ge3_fc hp (by omega); omega
    have hr_gt8 : 9 ≤ r :=
      inCleanClosure_odd_r_gt_eight (by omega) hu_odd hr1 hr_cop hr_not
    have hr3 : r % 3 ≠ 0 := not_dvd_3_of_gcd_15p hr_cop
    have hr5 : r % 5 ≠ 0 := not_dvd_5_of_gcd_15p hr_cop
    have hr_ne11 : r ≠ 11 := fun h => hr_not (h ▸ inCleanClosure_fifteen_eleven hp (by omega))
    have hr_ne13 : r ≠ 13 := fun h => hr_not (h ▸ inCleanClosure_fifteen_thirteen hp (by omega))
    have hr_ge17 : 17 ≤ r := by
      have hne : r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 12 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 := by
        refine ⟨by omega, by omega, by omega, ?_, by omega, ?_⟩
        · intro h; subst h; have := hr_prime.2 2 ⟨7, rfl⟩; omega
        · intro h; subst h; have := hr_prime.2 2 ⟨8, rfl⟩; omega
      omega
    have hr_ne_p : r ≠ p := by
      intro h
      rw [h] at hr_cop
      have hpg : p ∣ Nat.gcd p (15 * p) := Nat.dvd_gcd (Nat.dvd_refl p) ⟨15, by omega⟩
      rw [hr_cop] at hpg
      have := Nat.le_of_dvd (by omega) hpg
      omega
    by_cases hrp : r < p
    · -- Case 1: 17 ≤ r < p
      by_cases hr82 : r ≤ 82
      · -- Subcase 1a: 17 ≤ r ≤ 82 (prime => r ≤ 79), so (r - 1)^2 ≤ 78^2 = 6084 < 6255 ≤ 3 * u
        have hr79 : r ≤ 79 := by
          have h80 : r ≠ 80 := by omega
          have h81 : r ≠ 81 := by omega
          have h82' : r ≠ 82 := by
            intro h; subst h; have := hr_prime.2 2 ⟨41, rfl⟩; omega
          omega
        have hprod : (r - 1) * (r - 1) < 3 * (15 * p) := by
          have h1 : (r - 1) * (r - 1) ≤ 78 * 78 := Nat.mul_le_mul (by omega) (by omega)
          omega
        exact hr_not (inCleanClosure_contradict_of_pigeonhole hp (by omega) hr_prime hrp hr_cop
          (Nat.le_refl _) (countCop15_double_gt hr_ge17) hprod hr_min)
      · -- Subcase 1b: 83 ≤ r < p: cascade to B = r - 1 ≥ 81, get 8 * r^2 ≤ 27 * u, pigeonhole lim = (8*r)/9
        have hr83 : 83 ≤ r := by omega
        have hstab : ∀ s, 1 ≤ s → s ≤ r - 1 → Nat.gcd s (15 * p) = 1 → IsStabilizer (15 * p) s :=
          stabilizer_cascade_to_bound_fifteen hu_odd (by omega) ⟨p, rfl⟩ (by omega)
            (fun s hs1 hsle hcop => hr_min s hs1 (by omega) hcop)
            (fun h hh1 hhle h3 h5 => coprime_fifteen_p_of_lt_p hp hh1 (by omega) h3 h5)
            (r - 1) (Nat.le_refl _)
        rcases stabilizer_cascade_step_two_primes_27_8 hu_odd (by omega)
            prime_three_fc (by omega) prime_five_fc (by omega) (by omega)
            (by omega : 81 ≤ r - 1) (by omega)
            (fun h hh1 hhle h3 h5 => coprime_fifteen_p_of_lt_p hp hh1 (by omega) h3 h5)
            hstab hr1 hru hr_cop with ⟨g, hg, hbound⟩
        have hy_not : ¬ InCleanClosure (15 * p) ((g * r) % (15 * p)) :=
          not_inCleanClosure_of_stab_mul (by omega) hg hr1 hru hr_not
        have hy_ge_r : r ≤ (g * r) % (15 * p) := by
          by_cases hlt : (g * r) % (15 * p) < r
          · exfalso
            have hy1 : 1 ≤ (g * r) % (15 * p) := by
              have hne := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru; omega
            have hy_cop : Nat.gcd ((g * r) % (15 * p)) (15 * p) = 1 := by
              rw [← Nat.gcd_rec, Nat.gcd_comm]
              exact gcd_mul_eq_one (by omega) hg.2.2.1 hr_cop
            exact hy_not (hr_min _ hy1 hlt hy_cop)
          · omega
        have h8r2 : 8 * r * r ≤ 27 * (15 * p) := by
          have hr_eq : r - 1 + 1 = r := by omega
          rw [hr_eq] at hbound
          exact Nat.le_trans (Nat.mul_le_mul_left (8 * r) hy_ge_r) hbound
        have hprod : (r - 1) * ((8 * r) / 9) < 3 * (15 * p) := by
          have h1 : 9 * ((8 * r) / 9) ≤ 8 * r := Nat.mul_div_le (8 * r) 9
          have h2 : 9 * (r * ((8 * r) / 9)) ≤ 8 * r * r := by
            calc 9 * (r * ((8 * r) / 9))
                = r * (9 * ((8 * r) / 9)) := by rw [← Nat.mul_assoc, Nat.mul_comm 9 r, Nat.mul_assoc]
              _ ≤ r * (8 * r) := Nat.mul_le_mul_left r h1
              _ = 8 * r * r := by rw [← Nat.mul_assoc, Nat.mul_comm r 8]
          have h3 : r * ((8 * r) / 9) ≤ 3 * (15 * p) := by omega
          have h4 : (r - 1) * ((8 * r) / 9) < r * ((8 * r) / 9) := by
            have hpos : 0 < (8 * r) / 9 := by omega
            have hsub : r * ((8 * r) / 9) = (r - 1) * ((8 * r) / 9) + (8 * r) / 9 := by
              calc r * ((8 * r) / 9) = (r - 1 + 1) * ((8 * r) / 9) := by rw [Nat.sub_add_cancel (by omega)]
                _ = (r - 1) * ((8 * r) / 9) + (8 * r) / 9 := by rw [Nat.add_mul, Nat.one_mul]
            omega
          omega
        exact hr_not (inCleanClosure_contradict_of_pigeonhole hp (by omega) hr_prime hrp hr_cop
          (by omega : (8 * r) / 9 ≤ r - 1) (countCop15_eight_ninths_gt hr83) hprod hr_min)
    · -- Case 2: r > p: cascade to B = p - 1 ≥ 138 ≥ 10, get (g * r) % u ≤ 60 < r
      have hr_gt_p : p < r := by omega
      have hstab : ∀ s, 1 ≤ s → s ≤ p - 1 → Nat.gcd s (15 * p) = 1 → IsStabilizer (15 * p) s :=
        stabilizer_cascade_to_bound_fifteen hu_odd (by omega) ⟨p, rfl⟩ (by omega)
          (fun s hs1 hsle hcop => hr_min s hs1 (by omega) hcop)
          (fun h hh1 hhle h3 h5 => coprime_fifteen_p_of_lt_p hp hh1 (by omega) h3 h5)
          (p - 1) (Nat.le_refl _)
      rcases stabilizer_cascade_step_fifteen_four_u hu_odd (by omega)
          (by omega : 10 ≤ p - 1) (by omega)
          (fun h hh1 hhle h3 h5 => coprime_fifteen_p_of_lt_p hp hh1 (by omega) h3 h5)
          hstab hr1 hru hr_cop with ⟨g, hg, hbound⟩
      have hp_eq : p - 1 + 1 = p := by omega
      rw [hp_eq] at hbound
      have hy_le60 : (g * r) % (15 * p) ≤ 60 := by
        have h1 : p * ((g * r) % (15 * p)) ≤ p * 60 := by
          calc p * ((g * r) % (15 * p)) ≤ 4 * (15 * p) := hbound
            _ = p * 60 := by omega
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hy_not := not_inCleanClosure_of_stab_mul (by omega) hg hr1 hru hr_not
      have hy1 : 1 ≤ (g * r) % (15 * p) := by
        have hne := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru; omega
      have hy_cop : Nat.gcd ((g * r) % (15 * p)) (15 * p) = 1 := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact gcd_mul_eq_one (by omega) hg.2.2.1 hr_cop
      exact hy_not (hr_min _ hy1 (by omega) hy_cop)

/-! ## Section 5: Verified finite certificates for all 30 primes `7 ≤ p ≤ 137` -/

private inductive CleanStep where
  | dvd (a c d : Nat)
  | mul (a b : Nat)

private def stepOk (u : Nat) (known : List Nat) : CleanStep → Option Nat
  | .dvd a c d =>
    if a ∈ known && c ≤ 3 && d > 0 && (a + c * u) % d == 0 && d % u != 0
    then some (d % u) else none
  | .mul a b =>
    if a ∈ known && b ∈ known && a * b ≤ 4 * u && (a * b) % u != 0
    then some ((a * b) % u) else none

private def evalCleanSteps (u : Nat) (known : List Nat) : List CleanStep → Option (List Nat)
  | [] => some known
  | s :: rest =>
    match stepOk u known s with
    | some x => evalCleanSteps u (x :: known) rest
    | none => none

private def checkAllUpTo (u lim : Nat) (known : List Nat) : Bool :=
  (List.range lim).all fun i =>
    let x := i + 1
    if Nat.gcd x u == 1 then x ∈ known else true

private def checkCert (p lim : Nat) (steps : List CleanStep) : Bool :=
  match evalCleanSteps (15 * p) [1] steps with
  | some known => checkAllUpTo (15 * p) lim known
  | none => false

private theorem stepOk_sound {u : Nat} {known : List Nat} {s : CleanStep} {x : Nat}
    (hknown : ∀ a ∈ known, InCleanClosure u a)
    (hok : stepOk u known s = some x) :
    InCleanClosure u x := by
  cases s with
  | dvd a c d =>
    simp only [stepOk] at hok
    split at hok
    · rename_i hc
      injection hok with hx
      subst hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact InCleanClosure.of_dvd (hknown a hc.1.1.1.1) hc.1.1.1.2
        (Nat.dvd_of_mod_eq_zero hc.1.2) hc.2
    · contradiction
  | mul a b =>
    simp only [stepOk] at hok
    split at hok
    · rename_i hc
      injection hok with hx
      subst hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
      exact InCleanClosure.of_mul (hknown a hc.1.1.1) (hknown b hc.1.1.2) hc.1.2 hc.2
    · contradiction

private theorem evalCleanSteps_sound {u : Nat} :
    ∀ (steps : List CleanStep) (known res : List Nat),
      (∀ a ∈ known, InCleanClosure u a) →
      evalCleanSteps u known steps = some res →
      ∀ a ∈ res, InCleanClosure u a
  | [], known, res, hknown, heq => by
    simp only [evalCleanSteps] at heq
    injection heq with h
    subst h
    exact hknown
  | s :: rest, known, res, hknown, heq => by
    simp only [evalCleanSteps] at heq
    cases hst : stepOk u known s with
    | none => rw [hst] at heq; contradiction
    | some x =>
      rw [hst] at heq
      have hx := stepOk_sound hknown hst
      refine evalCleanSteps_sound rest (x :: known) res ?_ heq
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact hx
      · exact hknown a ht

private theorem checkCert_sound {p lim : Nat} {steps : List CleanStep}
    (hok : checkCert p lim steps = true) :
    ∀ a, 1 ≤ a → a ≤ lim → Nat.gcd a (15 * p) = 1 → InCleanClosure (15 * p) a := by
  unfold checkCert at hok
  cases hev : evalCleanSteps (15 * p) [1] steps with
  | none => rw [hev] at hok; contradiction
  | some known =>
    rw [hev] at hok
    have hknown : ∀ a ∈ known, InCleanClosure (15 * p) a :=
      evalCleanSteps_sound steps [1] known (fun a ha => by
        simp only [List.mem_singleton] at ha; subst ha; exact InCleanClosure.one) hev
    intro a ha1 halim hcop
    unfold checkAllUpTo at hok
    rw [List.all_eq_true] at hok
    have hmem := hok (a - 1) (List.mem_range.mpr (by omega))
    have heq : a - 1 + 1 = a := by omega
    simp only [heq, hcop, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hmem
    exact hknown a hmem

private def smallPrimes : List Nat :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

private def isPrimeBoolFc (n : Nat) : Bool :=
  n ≥ 2 && [2, 3, 5, 7, 11].all (fun d => d == n || n % d != 0)

private theorem isPrimeBoolFc_of_isPrime {p : Nat} (hp : IsPrime p) : isPrimeBoolFc p = true := by
  unfold isPrimeBoolFc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨hp.1, fun d hd => ?_⟩
  by_cases h0 : p % d = 0
  · left
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := hp.2 d hdvd
    have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
    omega
  · right; exact h0

private theorem mem_smallPrimes_of_le_137 {p : Nat} (hp : IsPrime p) (h7 : 7 ≤ p) (h137 : p ≤ 137) :
    p ∈ smallPrimes := by
  have hfin : (List.range 138).all (fun n => !(decide (7 ≤ n) && isPrimeBoolFc n) || decide (n ∈ smallPrimes)) = true := by
    decide
  have hm := List.all_eq_true.mp hfin p (List.mem_range.mpr (by omega))
  have hpb := isPrimeBoolFc_of_isPrime hp
  simp only [h7, hpb, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
  exact hm

private def smallCertTable : List (Nat × Nat × List CleanStep) :=
[
  (7, 104, [.dvd 1 1 2, .dvd 1 3 4, .mul 2 4, .dvd 4 3 11, .dvd 11 2 13, .mul 4 4, .dvd 8 3 17, .dvd 8 3 19, .mul 2 11, .dvd 1 3 79, .dvd 79 1 23, .dvd 23 3 26, .dvd 4 3 29, .mul 8 17, .mul 2 16, .mul 2 17, .mul 11 23, .dvd 43 1 37, .mul 2 19, .mul 11 17, .dvd 82 2 146, .mul 4 11, .dvd 79 1 46, .mul 8 19, .mul 11 19, .dvd 104 2 157, .dvd 1 1 53, .mul 2 29, .mul 2 82, .dvd 17 1 61, .mul 16 17, .mul 4 16, .dvd 29 1 67, .mul 4 17, .mul 11 16, .dvd 82 2 73, .dvd 43 1 74, .mul 4 19, .dvd 17 3 83, .dvd 29 3 86, .mul 8 11, .mul 13 23, .dvd 79 1 92, .mul 16 19, .dvd 73 3 97, .mul 4 104, .mul 2 104]),
  (11, 164, [.dvd 1 1 2, .dvd 1 3 4, .dvd 2 3 7, .dvd 1 3 8, .dvd 1 3 16, .mul 4 16, .dvd 64 3 13, .dvd 1 3 62, .dvd 62 2 14, .mul 2 16, .dvd 32 3 17, .dvd 1 3 31, .dvd 31 2 19, .dvd 19 1 23, .dvd 8 2 26, .dvd 62 2 28, .mul 2 19, .dvd 38 1 29, .dvd 1 1 83, .dvd 83 3 34, .mul 19 28, .dvd 38 3 41, .dvd 64 3 43, .dvd 19 1 46, .mul 19 26, .dvd 164 1 47, .dvd 62 2 49, .mul 2 26, .mul 19 31, .dvd 94 2 53, .dvd 62 2 56, .mul 4 19, .dvd 76 2 58, .dvd 83 2 59, .mul 17 19, .dvd 158 2 61, .mul 16 19, .dvd 139 2 67, .mul 2 34, .dvd 2 3 71, .dvd 16 3 73, .mul 2 37, .mul 19 34, .dvd 151 1 79, .mul 13 19, .mul 2 43, .mul 8 16, .dvd 128 3 89, .mul 16 16, .dvd 19 1 92, .mul 7 61, .dvd 62 2 98, .mul 14 19, .dvd 82 2 103, .mul 4 26, .dvd 94 2 106, .mul 8 34, .mul 4 151, .mul 2 56, .mul 19 32, .mul 2 58, .mul 2 59, .mul 4 71, .dvd 158 2 122, .dvd 1 3 124, .mul 4 73, .mul 8 37, .mul 7 19, .mul 2 67, .mul 4 34, .mul 2 151, .mul 2 71, .mul 2 73, .mul 4 37, .dvd 133 1 149, .mul 8 19, .dvd 133 3 157, .mul 4 164, .mul 2 164]),
  (13, 194, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 1 7, .mul 2 4, .dvd 1 1 14, .dvd 14 1 11, .mul 4 4, .dvd 1 2 17, .dvd 4 3 19, .dvd 1 1 28, .dvd 28 2 22, .dvd 1 2 23, .dvd 8 1 29, .dvd 4 3 31, .dvd 23 3 32, .mul 2 17, .dvd 7 3 37, .dvd 23 3 38, .mul 4 23, .dvd 92 1 41, .mul 14 17, .mul 17 17, .dvd 94 2 44, .mul 2 23, .dvd 94 2 242, .dvd 1 1 49, .dvd 17 1 53, .mul 2 28, .dvd 16 2 58, .mul 23 28, .dvd 49 1 61, .mul 2 31, .mul 7 17, .dvd 119 3 64, .mul 7 94, .dvd 73 1 67, .mul 4 17, .mul 7 38, .dvd 7 3 74, .dvd 23 3 76, .mul 4 68, .dvd 47 3 79, .mul 2 41, .mul 23 23, .mul 2 139, .mul 17 28, .dvd 119 3 88, .mul 7 23, .dvd 161 1 89, .dvd 94 3 97, .dvd 1 1 98, .mul 7 98, .mul 8 86, .dvd 17 1 106, .dvd 19 1 107, .dvd 23 1 109, .mul 4 28, .mul 7 44, .mul 2 58, .mul 2 59, .dvd 94 2 121, .dvd 49 1 122, .mul 4 31, .mul 14 23, .mul 2 64, .mul 7 47, .dvd 134 2 131, .mul 7 19, .mul 2 68, .mul 17 31, .mul 7 76, .mul 11 31, .mul 7 49, .mul 4 86, .mul 8 92, .dvd 23 3 152, .mul 7 22, .dvd 43 3 157, .dvd 47 3 158, .mul 11 68, .mul 4 41, .mul 4 139, .dvd 139 1 167, .mul 2 86, .mul 4 92, .dvd 119 3 176, .dvd 161 1 178, .mul 11 34, .dvd 139 3 181, .mul 2 92, .mul 11 17, .mul 2 94, .mul 8 97, .mul 4 97, .mul 2 97]),
  (17, 60, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 2 7, .dvd 1 1 8, .dvd 1 1 128, .dvd 128 2 11, .dvd 2 3 13, .mul 2 7, .dvd 1 1 16, .dvd 128 3 19, .dvd 128 2 22, .dvd 1 1 32, .mul 7 32, .dvd 224 3 23, .mul 2 13, .mul 4 7, .dvd 128 2 29, .mul 13 22, .dvd 1 2 73, .mul 4 73, .mul 7 7, .dvd 49 1 38, .dvd 14 3 41, .dvd 49 2 43, .mul 2 22, .mul 2 23, .dvd 128 3 47, .mul 4 13, .dvd 73 2 53, .mul 7 8, .dvd 128 2 58, .dvd 2 3 59]),
  (19, 60, [.dvd 1 1 2, .dvd 1 3 4, .dvd 2 1 7, .dvd 1 3 8, .dvd 1 1 11, .dvd 1 1 13, .dvd 4 2 14, .mul 2 8, .dvd 4 1 17, .dvd 1 1 22, .dvd 1 1 143, .dvd 143 2 23, .dvd 1 1 26, .dvd 13 3 28, .mul 2 22, .dvd 44 3 29, .dvd 13 3 31, .mul 4 8, .dvd 8 2 34, .dvd 11 1 37, .dvd 2 1 41, .dvd 16 1 43, .mul 2 23, .dvd 44 1 47, .dvd 1 3 214, .dvd 214 2 49, .mul 2 26, .mul 13 26, .dvd 214 2 56, .mul 11 22, .dvd 242 2 58, .dvd 32 2 86, .mul 4 86]),
  (23, 60, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 3 7, .mul 2 4, .dvd 7 1 11, .dvd 1 3 259, .dvd 259 2 13, .dvd 1 3 14, .mul 4 4, .dvd 2 3 17, .dvd 16 1 19, .dvd 7 1 22, .mul 2 13, .dvd 1 3 28, .dvd 1 3 148, .dvd 148 1 29, .mul 4 28, .dvd 112 3 31, .dvd 7 1 32, .mul 2 148, .dvd 296 2 34, .dvd 1 3 37, .mul 2 19, .dvd 7 2 41, .mul 37 37, .dvd 334 1 97, .mul 4 97, .dvd 7 1 44, .mul 14 28, .mul 7 7, .mul 4 13, .dvd 14 2 64, .mul 17 64, .mul 2 28, .dvd 296 2 58, .mul 2 34, .dvd 68 1 59]),
  (29, 60, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 2 67, .dvd 67 3 7, .mul 2 4, .dvd 4 3 11, .dvd 1 2 13, .dvd 67 3 14, .mul 4 4, .dvd 4 3 17, .dvd 2 1 19, .mul 13 13, .dvd 169 3 22, .dvd 2 1 23, .mul 2 13, .dvd 67 3 28, .dvd 28 3 31, .dvd 26 2 32, .dvd 1 1 109, .dvd 109 1 34, .mul 4 67, .dvd 268 1 37, .dvd 4 2 38, .dvd 16 1 41, .dvd 28 3 43, .mul 2 22, .dvd 4 2 46, .mul 8 169, .dvd 67 3 49, .mul 4 13, .mul 23 41, .dvd 73 3 53, .dvd 26 2 56, .dvd 52 3 59]),
  (31, 60, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 2 7, .mul 2 4, .dvd 2 3 11, .dvd 1 2 133, .dvd 133 1 13, .mul 2 7, .mul 4 4, .mul 2 133, .dvd 266 1 17, .dvd 1 2 19, .dvd 16 2 22, .dvd 133 1 23, .dvd 133 1 26, .mul 4 7, .dvd 28 1 29, .mul 2 16, .mul 4 133, .dvd 67 3 34, .dvd 16 1 37, .mul 2 19, .dvd 133 1 46, .mul 11 46, .dvd 8 1 43, .dvd 19 1 44, .dvd 266 2 52, .dvd 52 1 47, .dvd 1 2 49, .dvd 1 1 233, .mul 7 233, .dvd 236 2 53, .mul 2 28, .mul 2 29, .dvd 7 1 59]),
  (37, 60, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 3 7, .mul 2 4, .dvd 1 2 11, .dvd 4 1 13, .dvd 1 3 14, .mul 4 4, .dvd 1 3 17, .dvd 1 3 98, .mul 14 98, .dvd 262 1 19, .mul 2 11, .dvd 1 3 34, .mul 17 34, .dvd 8 2 26, .mul 2 14, .dvd 17 3 29, .dvd 34 1 31, .dvd 1 2 101, .mul 2 101, .dvd 202 2 32, .dvd 7 3 38, .dvd 262 3 41, .dvd 4 1 43, .mul 4 11, .mul 34 34, .dvd 262 3 47, .dvd 1 3 49, .mul 17 101, .dvd 28 1 53, .mul 4 14, .dvd 17 3 58, .dvd 11 2 59]),
  (41, 60, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 1 7, .dvd 1 1 8, .dvd 1 1 11, .dvd 1 3 13, .dvd 1 1 14, .mul 2 8, .dvd 8 3 17, .dvd 1 1 56, .mul 7 56, .dvd 392 1 19, .dvd 1 1 22, .dvd 1 1 77, .mul 13 77, .dvd 386 3 23, .dvd 1 3 26, .dvd 1 1 28, .dvd 11 3 29, .dvd 1 3 142, .mul 2 142, .dvd 284 1 31, .mul 4 8, .dvd 28 2 34, .dvd 14 1 37, .mul 13 13, .dvd 169 3 38, .dvd 4 3 43, .dvd 1 1 44, .dvd 1 1 88, .mul 26 88, .dvd 443 1 46, .mul 2 88, .dvd 176 3 47, .mul 7 7, .mul 2 26, .dvd 392 1 53, .dvd 11 3 58, .mul 13 26, .dvd 338 3 59]),
  (43, 60, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 3 16, .mul 16 16, .dvd 256 3 7, .dvd 1 3 8, .dvd 1 3 11, .dvd 2 3 13, .dvd 11 3 14, .dvd 1 1 17, .dvd 1 1 19, .dvd 1 3 22, .dvd 1 1 34, .mul 4 34, .dvd 136 2 23, .dvd 1 3 121, .mul 11 121, .dvd 41 3 26, .dvd 1 1 38, .mul 11 38, .dvd 418 2 28, .dvd 8 3 29, .dvd 136 2 31, .mul 2 16, .mul 16 34, .dvd 544 3 37, .dvd 1 3 44, .dvd 136 2 46, .mul 38 38, .dvd 154 1 47, .dvd 41 1 49, .dvd 41 3 52, .dvd 256 1 53, .mul 19 19, .dvd 361 3 56, .dvd 44 2 58, .dvd 1 3 176, .mul 4 176]),
  (47, 60, [.dvd 1 1 2, .dvd 1 3 4, .dvd 2 1 7, .mul 2 4, .dvd 8 3 11, .dvd 4 3 13, .dvd 4 2 14, .mul 4 4, .dvd 1 2 17, .dvd 17 1 19, .mul 2 11, .dvd 1 3 23, .dvd 17 3 26, .dvd 23 1 28, .dvd 2 3 29, .dvd 8 1 31, .mul 2 16, .mul 2 17, .mul 4 17, .dvd 68 3 37, .dvd 17 1 38, .dvd 17 3 41, .dvd 1 1 353, .dvd 353 2 43, .mul 4 11, .dvd 1 3 46, .mul 7 7, .dvd 17 3 52, .dvd 1 3 92, .mul 2 92, .dvd 184 3 209, .mul 7 209, .dvd 23 1 56, .mul 2 29, .dvd 68 3 59]),
  (53, 60, [.dvd 1 1 2, .dvd 1 1 4, .dvd 2 3 7, .mul 2 4, .dvd 2 3 11, .dvd 1 2 37, .dvd 37 1 13, .dvd 37 3 14, .mul 4 4, .dvd 1 2 43, .mul 43 43, .dvd 259 1 17, .dvd 1 1 199, .dvd 199 3 19, .dvd 16 2 22, .dvd 43 2 23, .dvd 37 1 26, .dvd 1 1 398, .dvd 398 2 28, .dvd 199 1 142, .mul 17 142, .dvd 2 3 31, .dvd 37 1 32, .dvd 259 1 34, .dvd 199 3 38, .mul 4 37, .dvd 148 1 41, .mul 2 22, .mul 2 23, .dvd 4 1 47, .dvd 16 3 49, .dvd 37 1 52, .mul 2 28, .dvd 17 1 58, .dvd 8 2 94, .mul 26 94]),
  (59, 60, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 2 7, .dvd 1 3 8, .dvd 1 2 11, .dvd 1 3 32, .mul 4 32, .dvd 128 2 13, .mul 2 7, .dvd 1 3 16, .dvd 1 2 161, .mul 4 161, .dvd 644 2 17, .dvd 8 1 19, .mul 2 11, .dvd 1 2 23, .dvd 128 2 26, .mul 4 7, .dvd 14 1 29, .dvd 11 3 31, .dvd 644 2 34, .dvd 1 2 77, .mul 2 77, .dvd 154 2 37, .dvd 16 2 38, .mul 8 32, .dvd 256 3 41, .dvd 11 3 43, .mul 4 11, .mul 2 23, .dvd 8 1 47, .mul 7 7, .dvd 154 2 52, .dvd 16 1 53, .mul 7 8, .dvd 28 2 58]),
  (61, 61, [.dvd 1 1 2, .dvd 1 1 4, .dvd 2 1 7, .mul 2 4, .dvd 1 1 229, .dvd 229 1 11, .dvd 229 1 13, .dvd 4 2 14, .mul 4 4, .dvd 2 3 41, .mul 13 41, .dvd 533 2 17, .dvd 16 1 19, .dvd 229 1 22, .dvd 2 3 67, .mul 14 67, .dvd 229 1 26, .mul 2 14, .dvd 229 2 29, .dvd 14 3 31, .mul 2 16, .dvd 229 2 71, .dvd 71 1 34, .dvd 16 1 49, .mul 49 67, .dvd 538 2 37, .mul 2 19, .dvd 7 3 43, .dvd 229 1 44, .mul 4 14, .dvd 56 2 46, .dvd 28 3 47, .dvd 229 1 52, .dvd 229 1 88, .mul 11 88, .mul 2 29, .dvd 28 3 59]),
  (67, 67, [.dvd 1 1 2, .dvd 1 3 4, .dvd 2 3 7, .dvd 1 3 8, .dvd 1 3 29, .dvd 29 1 11, .dvd 1 3 13, .dvd 1 3 104, .mul 8 104, .dvd 832 2 14, .mul 2 8, .dvd 13 2 17, .dvd 2 1 19, .dvd 29 1 22, .dvd 1 3 377, .dvd 377 2 217, .mul 14 217, .dvd 1 3 26, .mul 2 14, .dvd 1 3 116, .dvd 116 3 31, .mul 4 8, .dvd 1 3 52, .mul 13 52, .dvd 676 2 34, .dvd 19 3 37, .dvd 4 2 38, .dvd 676 1 41, .dvd 11 2 43, .dvd 1 3 58, .dvd 58 2 44, .dvd 7 1 46, .dvd 29 1 47, .mul 4 104, .dvd 416 1 49, .dvd 2 1 53, .mul 4 14, .dvd 1 3 232, .dvd 232 2 59, .dvd 32 1 61, .mul 2 31, .mul 8 8]),
  (71, 71, [.dvd 1 1 2, .dvd 1 3 4, .dvd 4 3 7, .mul 2 4, .dvd 2 1 11, .dvd 1 1 13, .dvd 13 1 14, .mul 4 4, .dvd 1 3 17, .dvd 16 3 19, .dvd 4 2 22, .dvd 2 3 23, .dvd 1 1 26, .dvd 26 2 28, .dvd 8 1 29, .dvd 1 1 82, .mul 2 82, .dvd 164 2 31, .mul 2 16, .dvd 1 3 34, .dvd 8 1 37, .dvd 1 3 188, .dvd 188 2 38, .dvd 1 1 41, .dvd 1 3 68, .mul 34 68, .dvd 182 1 43, .dvd 17 3 44, .mul 26 26, .dvd 676 2 46, .dvd 1 3 47, .dvd 13 1 49, .mul 2 26, .mul 17 34, .dvd 578 1 53, .mul 41 82, .dvd 167 1 56, .dvd 16 2 58, .mul 17 17, .dvd 289 2 59, .dvd 676 2 61, .dvd 164 2 62, .mul 4 16, .dvd 289 3 67]),
  (73, 73, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 2 7, .dvd 1 1 8, .dvd 4 3 11, .dvd 4 3 13, .mul 2 7, .mul 2 8, .mul 8 8, .dvd 64 3 17, .dvd 2 3 19, .dvd 1 1 137, .dvd 137 1 22, .dvd 4 3 23, .mul 7 7, .dvd 49 1 26, .mul 4 7, .dvd 7 1 29, .dvd 1 3 31, .mul 4 8, .mul 7 31, .dvd 217 3 34, .dvd 8 3 37, .dvd 7 1 38, .dvd 1 3 62, .mul 7 62, .dvd 434 2 41, .mul 8 62, .dvd 496 1 43, .dvd 137 1 44, .dvd 64 2 46, .mul 7 137, .dvd 959 2 47, .dvd 49 1 52, .dvd 1 3 53, .mul 7 8, .dvd 7 1 58, .dvd 137 3 59, .dvd 1 2 313, .mul 8 313, .dvd 314 3 61, .dvd 959 2 67, .mul 2 34, .dvd 1 3 106, .mul 11 106]),
  (79, 79, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 3 7, .mul 2 4, .dvd 1 3 14, .dvd 14 1 11, .dvd 7 3 13, .mul 4 4, .mul 7 7, .dvd 49 3 17, .dvd 1 3 28, .mul 14 28, .dvd 392 1 19, .dvd 28 2 22, .mul 2 28, .dvd 56 3 23, .dvd 7 3 26, .dvd 4 1 29, .mul 7 28, .dvd 196 3 31, .dvd 1 3 254, .dvd 254 2 32, .dvd 49 3 34, .dvd 392 1 83, .mul 29 83, .mul 28 28, .dvd 784 2 38, .dvd 4 1 41, .dvd 14 3 43, .dvd 1 3 889, .dvd 889 3 44, .mul 2 23, .mul 4 28, .mul 11 112, .mul 2 26, .dvd 49 3 53, .dvd 8 2 58, .dvd 49 2 59, .dvd 1 1 593, .dvd 593 3 61, .dvd 1 3 508, .mul 4 508, .dvd 847 3 62, .dvd 254 2 64, .mul 2 44, .dvd 88 1 67, .dvd 49 3 68, .dvd 847 3 71, .dvd 56 1 73, .dvd 71 3 74, .mul 2 38, .mul 7 11]),
  (83, 83, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 1 7, .dvd 1 3 8, .dvd 7 2 11, .mul 2 8, .dvd 16 1 13, .dvd 1 1 14, .dvd 1 2 47, .dvd 47 1 17, .dvd 8 3 19, .dvd 1 3 467, .mul 7 467, .dvd 779 1 22, .dvd 779 1 23, .mul 4 8, .dvd 32 2 26, .mul 2 14, .dvd 2 1 29, .dvd 16 3 31, .dvd 47 1 34, .dvd 2 3 37, .dvd 47 1 38, .dvd 1 1 623, .mul 7 623, .dvd 626 2 41, .dvd 2 1 43, .dvd 779 1 44, .dvd 779 1 46, .mul 7 7, .mul 2 26, .dvd 1 2 53, .mul 4 14, .dvd 4 2 58, .dvd 47 2 59, .dvd 779 3 61, .mul 8 53, .dvd 424 2 62, .mul 8 8, .dvd 28 1 67, .dvd 47 1 68, .dvd 28 3 71, .dvd 1 1 89, .mul 47 89, .dvd 448 2 1469, .mul 17 224, .dvd 779 3 74, .dvd 47 1 76, .dvd 64 1 77, .mul 14 14, .dvd 196 2 79, .dvd 626 2 82]),
  (89, 89, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 1 8, .mul 4 8, .dvd 32 2 7, .dvd 32 3 11, .mul 8 8, .dvd 64 3 13, .dvd 32 2 14, .mul 2 8, .dvd 8 1 17, .dvd 4 3 19, .mul 2 11, .dvd 22 1 23, .dvd 8 2 26, .dvd 1 1 167, .dvd 167 3 28, .dvd 167 3 1043, .dvd 1043 1 29, .mul 2 28, .dvd 56 3 31, .dvd 16 2 34, .mul 8 64, .dvd 512 2 37, .mul 2 19, .dvd 13 3 41, .dvd 512 2 43, .mul 4 11, .dvd 44 2 46, .mul 16 64, .dvd 1024 3 47, .mul 7 7, .mul 2 26, .dvd 8 1 79, .mul 7 79, .dvd 553 3 53, .dvd 1043 1 58, .dvd 7 3 59, .dvd 7 1 61, .mul 7 13, .dvd 91 1 62, .mul 7 11, .dvd 77 2 67, .mul 2 34, .dvd 14 1 71, .dvd 4 3 211, .mul 13 211, .dvd 512 2 74, .mul 4 19, .dvd 13 3 82, .dvd 76 1 83, .dvd 512 2 86, .mul 8 11]),
  (97, 97, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 1 7, .dvd 1 1 8, .dvd 2 3 11, .dvd 1 1 13, .dvd 1 1 14, .dvd 1 1 16, .dvd 4 3 17, .dvd 1 3 74, .mul 7 74, .dvd 518 3 19, .dvd 13 3 22, .dvd 1 1 28, .dvd 28 3 23, .dvd 1 1 26, .dvd 14 3 29, .dvd 2 1 31, .mul 2 16, .dvd 7 1 34, .dvd 1 3 37, .dvd 16 2 38, .dvd 1 2 41, .dvd 7 1 43, .dvd 41 1 44, .mul 16 74, .dvd 1184 2 46, .dvd 2 1 47, .mul 7 7, .dvd 1 1 52, .mul 14 74, .dvd 1036 1 53, .dvd 1 1 56, .mul 4 41, .dvd 164 2 58, .dvd 1 3 59, .dvd 1 3 118, .mul 13 118, .dvd 79 2 61, .mul 37 41, .mul 4 16, .dvd 1 1 208, .mul 26 208, .dvd 1043 2 67, .dvd 14 2 68, .dvd 1 2 71, .dvd 1 1 91, .mul 13 91, .dvd 1183 3 73, .dvd 1183 3 76, .dvd 8 1 77, .mul 2 41, .mul 59 71, .dvd 1279 3 83, .dvd 7 1 86, .dvd 41 1 88, .mul 8 74, .dvd 592 1 89, .mul 2 46, .dvd 4 2 94]),
  (101, 101, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 2 7, .mul 2 4, .mul 2 7, .dvd 14 1 11, .dvd 1 2 433, .mul 4 433, .dvd 217 2 191, .mul 8 191, .mul 4 4, .mul 7 7, .dvd 49 1 17, .dvd 433 3 19, .mul 4 7, .dvd 28 2 22, .dvd 49 1 23, .mul 16 191, .dvd 8 3 29, .dvd 4 1 31, .mul 2 16, .dvd 49 1 34, .dvd 2 1 37, .dvd 433 3 38, .dvd 2 1 41, .dvd 4 2 82, .mul 19 82, .mul 2 22, .dvd 49 1 46, .dvd 14 3 47, .dvd 31 3 52, .dvd 8 2 98, .mul 16 98, .mul 2 28, .mul 2 29, .dvd 19 1 59, .mul 47 98, .dvd 8 2 62, .mul 4 16, .dvd 11 3 67, .dvd 49 1 68, .dvd 23 2 71, .mul 2 82, .dvd 164 1 73, .dvd 4 2 74, .mul 2 38, .mul 7 11, .mul 68 68, .mul 34 47, .mul 38 82, .mul 4 22, .dvd 83 3 89, .dvd 32 1 91, .dvd 49 1 92, .mul 2 47, .dvd 14 3 97]),
  (103, 103, [.dvd 1 1 2, .dvd 1 3 4, .dvd 2 1 7, .mul 2 4, .dvd 1 2 11, .dvd 2 1 13, .dvd 4 2 14, .mul 4 4, .dvd 2 1 17, .dvd 1 3 19, .mul 2 11, .dvd 11 3 23, .dvd 4 2 26, .mul 11 19, .dvd 209 3 28, .mul 19 19, .dvd 361 2 29, .dvd 1 3 38, .mul 11 38, .dvd 418 3 31, .dvd 1 1 773, .dvd 773 3 32, .dvd 4 2 34, .dvd 1 3 122, .dvd 122 2 292, .mul 16 292, .dvd 1 3 244, .dvd 244 3 41, .dvd 1 3 76, .mul 4 76, .dvd 304 1 43, .mul 4 11, .dvd 11 3 46, .mul 2 244, .dvd 488 3 47, .mul 19 76, .dvd 1444 1 49, .dvd 773 3 52, .dvd 304 3 449, .mul 7 449, .mul 2 28, .mul 11 11, .dvd 121 3 58, .dvd 122 3 67, .mul 47 67, .dvd 1 3 61, .mul 2 31, .mul 61 61, .dvd 631 1 64, .dvd 19 1 68, .dvd 122 3 71, .dvd 61 1 73, .mul 11 61, .dvd 671 1 277, .mul 17 277, .mul 7 11, .mul 76 76, .dvd 1141 1 79, .dvd 121 3 82, .dvd 1 2 281, .dvd 281 1 83, .mul 4 281, .dvd 1124 2 86, .mul 2 44, .mul 19 86, .dvd 2 1 91, .dvd 19 1 92, .mul 2 47, .dvd 773 3 676, .mul 7 676, .mul 38 76, .dvd 1343 3 98, .dvd 11 3 101]),
  (107, 107, [.dvd 1 1 2, .dvd 1 3 4, .dvd 1 3 7, .dvd 1 3 8, .dvd 1 1 11, .dvd 1 2 13, .dvd 1 3 14, .dvd 1 3 16, .dvd 1 2 19, .dvd 1 3 112, .mul 19 112, .dvd 523 3 17, .dvd 1 1 22, .dvd 1 3 28, .dvd 28 1 23, .mul 2 13, .dvd 1 3 86, .mul 19 86, .dvd 7 1 31, .mul 2 16, .dvd 523 3 34, .dvd 32 3 37, .mul 2 19, .dvd 29 2 41, .dvd 1 3 43, .mul 2 22, .dvd 1 3 56, .dvd 56 2 46, .dvd 26 3 47, .mul 7 7, .mul 4 13, .dvd 8 3 53, .dvd 1 3 172, .mul 19 172, .dvd 1 1 146, .mul 8 146, .dvd 1168 1 59, .dvd 4 3 61, .dvd 7 1 62, .mul 4 16, .dvd 1 1 73, .dvd 73 2 67, .dvd 13 3 68, .dvd 13 3 71, .mul 11 13, .dvd 143 3 74, .mul 4 19, .mul 7 11, .dvd 4 3 79, .mul 8 19, .dvd 152 2 82, .dvd 1 2 247, .mul 14 247, .dvd 248 3 83, .mul 4 22, .dvd 86 1 89, .mul 7 13, .dvd 143 1 92, .dvd 73 3 94, .dvd 44 1 97, .mul 7 14, .dvd 1 3 301, .mul 11 301, .dvd 26 3 103, .mul 8 13, .dvd 76 2 106]),
  (109, 109, [.dvd 1 1 2, .dvd 1 1 4, .dvd 2 3 7, .mul 2 4, .dvd 1 3 11, .mul 4 4, .dvd 16 1 13, .dvd 1 3 446, .mul 4 446, .dvd 149 3 14, .dvd 8 3 17, .dvd 16 3 19, .dvd 1 3 22, .mul 2 22, .dvd 44 1 23, .mul 2 13, .dvd 1 1 409, .dvd 409 1 28, .dvd 7 2 29, .dvd 8 1 31, .mul 2 16, .mul 2 17, .dvd 16 3 37, .dvd 149 3 38, .mul 4 22, .dvd 88 2 46, .dvd 46 1 41, .dvd 16 1 127, .dvd 127 2 43, .mul 37 46, .dvd 67 2 47, .dvd 44 3 49, .mul 4 13, .dvd 8 1 53, .dvd 1 1 818, .dvd 818 2 56, .dvd 16 3 133, .mul 13 133, .dvd 94 2 58, .dvd 818 3 59, .dvd 16 2 106, .mul 16 106, .dvd 16 2 62, .mul 4 16, .mul 4 17, .dvd 67 2 71, .dvd 409 1 73, .mul 2 37, .mul 2 38, .mul 7 11, .dvd 127 2 79, .dvd 44 3 101, .mul 17 101, .dvd 133 2 83, .mul 13 13, .dvd 169 3 86, .dvd 23 2 89, .mul 7 13, .mul 2 46, .dvd 818 3 97, .mul 2 49, .dvd 13 1 103, .mul 8 13, .mul 11 409, .dvd 1229 1 716, .mul 7 716]),
  (113, 113, [.dvd 1 1 2, .dvd 1 1 4, .dvd 1 1 32, .dvd 32 3 7, .dvd 1 1 8, .dvd 32 1 11, .mul 4 32, .dvd 128 3 13, .dvd 1 1 53, .dvd 53 3 14, .dvd 1 1 16, .dvd 32 3 17, .mul 2 32, .dvd 64 3 19, .dvd 64 2 22, .dvd 1 1 106, .dvd 106 2 23, .dvd 1 1 848, .dvd 848 2 26, .mul 2 14, .dvd 32 2 29, .mul 32 32, .dvd 1024 3 41, .dvd 41 1 31, .mul 2 17, .dvd 1024 3 149, .mul 23 149, .dvd 106 2 38, .dvd 32 3 43, .mul 2 22, .dvd 106 2 46, .dvd 38 3 47, .mul 8 32, .dvd 256 3 49, .mul 2 26, .mul 4 14, .dvd 32 2 58, .dvd 32 2 59, .dvd 32 3 119, .mul 29 119, .dvd 41 1 62, .dvd 7 3 67, .mul 4 17, .mul 2 49, .dvd 98 3 71, .dvd 41 2 73, .dvd 7 1 74, .dvd 106 2 76, .mul 7 11, .dvd 7 2 79, .mul 2 41, .dvd 13 2 83, .mul 2 43, .mul 4 22, .dvd 77 3 89, .mul 7 13, .dvd 106 2 92, .dvd 88 2 94, .mul 7 256, .dvd 22 1 101, .dvd 56 1 103, .mul 4 26, .mul 17 106, .dvd 256 3 109, .mul 7 16]),
  (127, 127, [.dvd 1 1 2, .dvd 1 3 4, .dvd 4 3 7, .mul 2 4, .dvd 1 2 37, .mul 37 37, .dvd 1369 3 11, .dvd 1 2 103, .dvd 103 2 13, .dvd 1369 3 14, .mul 4 4, .dvd 16 1 17, .dvd 4 3 19, .dvd 1369 3 22, .dvd 4 1 23, .mul 2 13, .dvd 1369 3 28, .dvd 1 3 1429, .dvd 1429 3 38, .dvd 38 1 29, .mul 2 103, .dvd 206 3 31, .mul 2 16, .mul 2 17, .mul 4 37, .dvd 148 3 41, .dvd 4 3 43, .dvd 1369 3 44, .dvd 8 2 46, .dvd 1429 3 47, .mul 7 7, .mul 4 13, .mul 4 103, .mul 14 412, .mul 2 28, .dvd 103 1 251, .mul 23 251, .dvd 8 3 59, .dvd 1429 3 152, .mul 38 152, .mul 2 31, .mul 4 16, .dvd 38 1 67, .mul 4 17, .mul 13 152, .mul 43 46, .mul 2 37, .dvd 1429 3 76, .dvd 1369 3 77, .dvd 52 3 79, .mul 2 41, .dvd 4 1 83, .mul 2 43, .mul 2 44, .dvd 412 3 557, .mul 7 557, .dvd 103 2 91, .dvd 1369 3 92, .dvd 1429 3 94, .dvd 8 3 97, .mul 7 14, .dvd 14 1 101, .mul 8 13, .mul 4 28, .dvd 112 2 106, .mul 8 16, .dvd 128 1 107, .dvd 62 3 109, .dvd 16 1 113, .mul 43 47, .mul 2 59, .dvd 1369 3 1012, .mul 2 1012, .mul 11 11, .dvd 19 3 122, .mul 4 31]),
  (131, 131, [.dvd 1 1 2, .dvd 1 3 4, .dvd 2 1 7, .dvd 1 3 8, .dvd 1 3 11, .dvd 11 1 13, .dvd 4 2 14, .mul 2 8, .dvd 4 3 17, .dvd 11 1 19, .dvd 1 3 22, .dvd 16 3 23, .dvd 11 1 26, .dvd 1 3 1474, .dvd 1474 2 28, .dvd 1 3 268, .dvd 268 1 29, .dvd 1 3 88, .mul 11 88, .dvd 968 2 31, .mul 4 8, .mul 2 17, .dvd 1 3 536, .mul 8 536, .dvd 358 3 37, .dvd 11 1 38, .mul 22 88, .dvd 1936 3 41, .dvd 13 1 43, .dvd 1 3 44, .mul 2 23, .dvd 1936 1 47, .dvd 44 1 49, .dvd 11 1 52, .dvd 41 3 53, .mul 2 28, .dvd 536 2 58, .dvd 536 3 59, .dvd 22 3 61, .dvd 968 2 62, .mul 8 8, .dvd 1 3 67, .mul 4 17, .mul 8 88, .dvd 704 1 157, .mul 38 157, .dvd 968 2 79, .dvd 79 1 73, .mul 2 37, .dvd 11 1 76, .dvd 268 1 77, .mul 2 536, .dvd 1072 2 82, .dvd 1936 1 83, .dvd 13 1 86, .dvd 968 2 158, .mul 13 158, .mul 7 13, .mul 4 23, .mul 44 88, .dvd 1907 3 94, .dvd 22 3 97, .dvd 88 2 98, .dvd 64 3 101, .mul 11 11, .dvd 121 3 188, .mul 11 188, .dvd 11 1 104, .dvd 536 3 109, .mul 19 109, .dvd 29 2 107, .mul 4 28, .dvd 94 3 113, .mul 2 58, .mul 2 59, .mul 7 17, .dvd 1072 2 122, .mul 2 62, .dvd 1 3 134, .dvd 134 2 127, .dvd 121 3 128]),
  (137, 137, [.dvd 1 1 2, .dvd 1 1 4, .dvd 2 3 7, .dvd 1 1 8, .dvd 2 1 11, .dvd 1 1 257, .dvd 257 3 13, .dvd 1 1 1028, .dvd 1028 2 14, .mul 2 8, .dvd 2 1 17, .mul 4 8, .dvd 32 2 19, .dvd 4 2 22, .dvd 7 2 23, .dvd 257 3 26, .mul 2 14, .dvd 4 1 29, .dvd 4 3 31, .dvd 1 1 514, .dvd 514 2 34, .dvd 14 3 37, .dvd 32 2 38, .dvd 26 3 41, .mul 8 8, .mul 32 64, .dvd 2048 3 43, .mul 2 22, .mul 2 38, .dvd 76 2 46, .dvd 13 1 47, .mul 7 7, .mul 2 26, .dvd 514 2 68, .mul 31 68, .mul 4 14, .dvd 8 2 58, .dvd 257 3 247, .mul 17 247, .dvd 89 3 59, .dvd 19 1 61, .mul 2 31, .dvd 22 1 67, .dvd 4 1 71, .dvd 62 1 73, .dvd 514 1 367, .mul 17 367, .mul 7 11, .dvd 76 3 79, .dvd 77 1 82, .mul 11 13, .dvd 143 3 83, .mul 4 26, .dvd 104 2 86, .mul 4 22, .mul 7 13, .dvd 91 3 92, .dvd 13 1 94, .mul 8 22, .dvd 176 1 97, .mul 7 14, .dvd 31 2 101, .mul 13 17, .dvd 221 3 103, .dvd 514 2 136, .mul 31 136, .mul 7 58, .dvd 406 1 107, .dvd 32 2 109, .mul 7 16, .dvd 71 2 113, .mul 2 58, .dvd 89 3 118, .mul 7 17, .dvd 2 1 121, .dvd 19 1 122, .mul 4 31, .dvd 4 2 242, .mul 26 242, .mul 2 64, .mul 14 31, .dvd 434 1 131, .mul 7 19, .dvd 4 3 199, .mul 11 199])
]

private theorem all_small_certs_ok :
    smallCertTable.all (fun e => checkCert e.1 e.2.1 e.2.2) = true := by decide

private theorem all_small_primes_covered :
    smallPrimes.all (fun p =>
      smallCertTable.any (fun e =>
        e.1 == p && (if p < 17 then e.2.1 == 15 * p - 1 else 60 ≤ e.2.1 && p ≤ e.2.1))) = true := by
  decide

private theorem inCleanClosure_full_of_fifteen_mul_prime_le_137 {p : Nat}
    (hp : IsPrime p) (hp7 : 7 ≤ p) (hp137 : p ≤ 137) :
    ∀ a, 1 ≤ a → a < 15 * p → Nat.gcd a (15 * p) = 1 → InCleanClosure (15 * p) a := by
  have hmem := mem_smallPrimes_of_le_137 hp hp7 hp137
  have hcov := List.all_eq_true.mp all_small_primes_covered p hmem
  rcases List.any_eq_true.mp hcov with ⟨⟨p', lim, steps⟩, he_mem, he_cond⟩
  have hok : checkCert p' lim steps = true := List.all_eq_true.mp all_small_certs_ok (p', lim, steps) he_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at he_cond
  rcases he_cond with ⟨rfl, hlim_cond⟩
  have hcert := checkCert_sound hok
  by_cases hp17 : p' < 17
  · simp only [hp17, ↓reduceIte, beq_iff_eq] at hlim_cond
    have hlim_eq : lim = 15 * p' - 1 := hlim_cond
    subst hlim_eq
    intro a ha1 hau hcop
    exact hcert a ha1 (by omega) hcop
  · simp only [hp17, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hlim_cond
    rcases hlim_cond with ⟨h60, hplim⟩
    by_cases hall : ∀ a, 1 ≤ a → a < 15 * p' → Nat.gcd a (15 * p') = 1 → InCleanClosure (15 * p') a
    · exact hall
    · exfalso
      rcases least_missing_unit_fc (by omega : 3 ≤ 15 * p') hall with
        ⟨r, _, hr1, hru, hr_cop, hr_not, hr_min⟩
      have hr_gt_lim : lim < r := by
        by_cases hle : r ≤ lim
        · exact absurd (hcert r hr1 hle hr_cop) hr_not
        · omega
      have hu_odd : (15 * p') % 2 = 1 := by
        have hpo := odd_of_prime_ge3_fc hp (by omega); omega
      have hstab : ∀ s, 1 ≤ s → s ≤ p' - 1 → Nat.gcd s (15 * p') = 1 → IsStabilizer (15 * p') s :=
        stabilizer_cascade_to_bound_fifteen hu_odd (by omega) ⟨p', rfl⟩ (by omega)
          (fun s hs1 hsle hcop => hr_min s hs1 (by omega) hcop)
          (fun h hh1 hhle h3 h5 => coprime_fifteen_p_of_lt_p hp hh1 (by omega) h3 h5)
          (p' - 1) (Nat.le_refl _)
      rcases stabilizer_cascade_step_fifteen_four_u hu_odd (by omega)
          (by omega : 10 ≤ p' - 1) (by omega)
          (fun h hh1 hhle h3 h5 => coprime_fifteen_p_of_lt_p hp hh1 (by omega) h3 h5)
          hstab hr1 hru hr_cop with ⟨g, hg, hbound⟩
      have hp_eq : p' - 1 + 1 = p' := by omega
      rw [hp_eq] at hbound
      have hy_le60 : (g * r) % (15 * p') ≤ 60 := by
        have h1 : p' * ((g * r) % (15 * p')) ≤ p' * 60 := by
          calc p' * ((g * r) % (15 * p')) ≤ 4 * (15 * p') := hbound
            _ = p' * 60 := by omega
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hy_not := not_inCleanClosure_of_stab_mul (by omega) hg hr1 hru hr_not
      have hy1 : 1 ≤ (g * r) % (15 * p') := by
        have hne := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru; omega
      have hy_cop : Nat.gcd ((g * r) % (15 * p')) (15 * p') = 1 := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact gcd_mul_eq_one (by omega) hg.2.2.1 hr_cop
      exact hy_not (hr_min _ hy1 (by omega) hy_cop)

/-! ## Section 6: Main Theorems (Theorems 117 & 118) -/

/-- **Theorem 117 (Unconditional Complete Resolution of `u = 15 * p` for ALL Primes `p ≥ 7`)**:
For every prime `p ≥ 7`, the clean semigroup closure `InCleanClosure (15 * p)` equals the entire
unit group `(ℤ / (15 * p)ℤ)ˣ`. This is the first infinite `ω(u) = 3` family resolved unconditionally. -/
theorem inCleanClosure_full_of_fifteen_mul_prime {p : Nat}
    (hp : IsPrime p) (hp7 : 7 ≤ p) :
    ∀ a, 1 ≤ a → a < 15 * p → Nat.gcd a (15 * p) = 1 → InCleanClosure (15 * p) a := by
  by_cases h137 : p ≤ 137
  · exact inCleanClosure_full_of_fifteen_mul_prime_le_137 hp hp7 h137
  · have hpo := odd_of_prime_ge3_fc hp (by omega)
    exact inCleanClosure_full_of_fifteen_mul_prime_ge_139 hp (by omega)

/-- **Theorem 118 (End-to-End MO #516491 Divisibility for `u = 15 * p`)**:
For every `n ≥ 1` with `3 ∣ (2n - 1)`, every valid period `q` whose half-period is `q / 2 = 15 * p`
for ANY prime `p ≥ 7`, and every prime `p' ∣ (2n - 1)` with `p' ≤ 2q`, we have `p' ∣ q`. -/
theorem divisibility_of_fifteen_mul_prime (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp7 : 7 ≤ p) (hq_half : q / 2 = 15 * p) :
    ∀ p', IsPrime p' → p' ∣ (2 * n - 1) → p' ≤ 2 * q → p' ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (by
    rw [hq_half]
    exact inCleanClosure_full_of_fifteen_mul_prime hp hp7)

end OeisA380328
