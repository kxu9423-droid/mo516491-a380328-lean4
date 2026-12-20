import OeisA380328.Basic
import OeisA380328.CleanClosure
import OeisA380328.TwoPrimeCascade
import OeisA380328.FifteenPrimeCascade
import OeisA380328.FifteenPrimeComplete
import OeisA380328.GeneralThreePrimeUnconditional
import OeisA380328.ThreePrimeNarrowCore
import OeisA380328.ThreePrimeCaseB

/-!
# Complete Unconditional Resolution of ALL Three-Prime Moduli `u = q1 * q2 * p` (MO #516491 / OEIS A380328)

This module completes the 100% unconditional formalization of MathOverflow #516491 for EVERY
three-prime odd squarefree modulus `u = q1 * q2 * p` (`3 ≤ q1 < q2 < p` primes):

1. **Section 1**: Elementary 3-prime factoring, sharp `(B + 1)`-bin Dirichlet pigeonhole,
   modular inverses, dyadic stretching, and coprimality selection among 3 candidates.
2. **Section 2**: Unified 3-prime stabilizer cascade step (`stabilizer_cascade_step_three_primes_gen`)
   handling both `M = 1` (via `ThreePrimeCaseB`) and `M ≥ 3` (all cases closed unconditionally
   at `≤ 3 * u`, strictly below both `4 * u` and `(27 / 8) * u`).
3. **Section 3**: Instantiations (`stabilizer_cascade_step_three_primes_four`,
   `stabilizer_cascade_step_three_primes_27_8`) and full induction cascade up to `4 * q1 * q2`.
4. **Section 4**: Grand unconditional theorems `inCleanClosure_full_of_three_prime` and
   `divisibility_of_three_prime` covering ALL `3 ≤ q1 < q2 < p` with ZERO exceptions.
-/

namespace OeisA380328

/-! ## Section 1: Elementary 3-Prime Factoring, Sharp Pigeonhole & Modular Helpers -/

private theorem odd_of_prime_ge3_c3 {q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) : q % 2 = 1 := by
  by_cases h0 : q % 2 = 0
  · have := hq.2 2 (Nat.dvd_of_mod_eq_zero h0); omega
  · omega

private theorem coprime_q1q2p_iff_c3 {q1 q2 p n : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p) :
    Nat.gcd n (q1 * q2 * p) = 1 ↔ n % q1 ≠ 0 ∧ n % q2 ≠ 0 ∧ n % p ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · have hd : q1 ∣ Nat.gcd n (q1 * q2 * p) :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_trans (Nat.dvd_mul_right q1 q2) (Nat.dvd_mul_right _ p))
      rw [h] at hd; have := Nat.le_of_dvd (by omega) hd; have := hq1.1; omega
    · have hd : q2 ∣ Nat.gcd n (q1 * q2 * p) :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_trans (Nat.dvd_mul_left q2 q1) (Nat.dvd_mul_right _ p))
      rw [h] at hd; have := Nat.le_of_dvd (by omega) hd; have := hq2.1; omega
    · have hd : p ∣ Nat.gcd n (q1 * q2 * p) :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_mul_left p (q1 * q2))
      rw [h] at hd; have := Nat.le_of_dvd (by omega) hd; have := hp.1; omega
  · rintro ⟨h1, h2, h3⟩
    have hc1 : Nat.gcd n q1 = 1 := by
      have hd : Nat.gcd n q1 ∣ q1 := Nat.gcd_dvd_right n q1
      rcases hq1.2 (Nat.gcd n q1) hd with h | h
      · exact h
      · exfalso; rw [← h] at h1; exact h1 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left n q1))
    have hc2 : Nat.gcd n q2 = 1 := by
      have hd : Nat.gcd n q2 ∣ q2 := Nat.gcd_dvd_right n q2
      rcases hq2.2 (Nat.gcd n q2) hd with h | h
      · exact h
      · exfalso; rw [← h] at h2; exact h2 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left n q2))
    have hc3 : Nat.gcd n p = 1 := by
      have hd : Nat.gcd n p ∣ p := Nat.gcd_dvd_right n p
      rcases hp.2 (Nat.gcd n p) hd with h | h
      · exact h
      · exfalso; rw [← h] at h3; exact h3 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left n p))
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hc1 hc2) hc3

private theorem dvd_of_dvd_mul_left_c3 {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c :=
  (Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd)

private theorem isStabilizer_pow_c3 {u g : Nat} (hu : 2 ≤ u) (hg : IsStabilizer u g) :
    ∀ m, IsStabilizer u (g ^ m % u) :=
  isStabilizer_pow hu hg

private theorem isStabilizer_mod_c3 {u s : Nat} (hs : IsStabilizer u s) :
    IsStabilizer u (s % u) := by
  rw [Nat.mod_eq_of_lt hs.2.1]; exact hs

/-- Pigeonhole principle on `{0, ..., N}` mapped into `{0, ..., N - 1}`. -/
private theorem exists_eq_of_lt_bound_c3 : ∀ (N : Nat) (f : Nat → Nat),
    (∀ i, i ≤ N → f i < N) → ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  intro N
  induction N with
  | zero => intro f hf; exact absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro f hf
    by_cases hex : ∃ i, i ≤ n ∧ f i = f (n + 1)
    · rcases hex with ⟨i, hi, heq⟩; exact ⟨i, n + 1, by omega, Nat.le_refl _, heq⟩
    · let g : Nat → Nat := fun i => if f i < f (n + 1) then f i else f i - 1
      have hg : ∀ i, i ≤ n → g i < n := by
        intro i hi
        have hlt := hf i (by omega)
        have hne : f i ≠ f (n + 1) := fun h => hex ⟨i, hi, h⟩
        have hfn := hf (n + 1) (Nat.le_refl _)
        dsimp only [g]; split <;> omega
      rcases ih g hg with ⟨i, j, hij, hjn, heq_g⟩
      refine ⟨i, j, hij, by omega, ?_⟩
      have hne_i : f i ≠ f (n + 1) := fun h => hex ⟨i, by omega, h⟩
      have hne_j : f j ≠ f (n + 1) := fun h => hex ⟨j, hjn, h⟩
      dsimp only [g] at heq_g
      split at heq_g <;> split at heq_g <;> omega

/-- **Sharp `(B + 1)`-bin Dirichlet Pigeonhole**:
For `1 ≤ B < u` and `Nat.gcd a u = 1`, there exists `1 ≤ h ≤ B` with
`(B + 1) * ((h * a) % u) ≤ u ∨ (B + 1) * (u - (h * a) % u) ≤ u`. -/
private theorem dirichlet_sharp_c3 {u B a : Nat} (hB : 2 ≤ B) (hBu : B < u)
    (ha_cop : Nat.gcd a u = 1) :
    ∃ h, 1 ≤ h ∧ h ≤ B ∧ (h * a) % u ≠ 0 ∧
      ((B + 1) * ((h * a) % u) ≤ u ∨ (B + 1) * (u - (h * a) % u) ≤ u) := by
  have hha_ne0 : ∀ h, 1 ≤ h → h ≤ B → (h * a) % u ≠ 0 := by
    intro h hh1 hhB h0
    have hdvd : u ∣ a * h := by rw [Nat.mul_comm]; exact Nat.dvd_of_mod_eq_zero h0
    have hdu : u ∣ h := dvd_of_dvd_mul_left_c3 (by rw [Nat.gcd_comm]; exact ha_cop) hdvd
    have := Nat.le_of_dvd hh1 hdu; omega
  let f : Nat → Nat := fun i => ((B + 1) * ((i * a) % u)) / u
  by_cases h0 : ∃ i, 1 ≤ i ∧ i ≤ B ∧ f i = 0
  · rcases h0 with ⟨i, hi1, hiB, hfi⟩
    refine ⟨i, hi1, hiB, hha_ne0 i hi1 hiB, Or.inl ?_⟩
    have hdiv := Nat.div_add_mod ((B + 1) * ((i * a) % u)) u
    have hmod := Nat.mod_lt ((B + 1) * ((i * a) % u)) (by omega : 0 < u)
    change ((B + 1) * ((i * a) % u)) / u = 0 at hfi
    rw [hfi, Nat.mul_zero, Nat.zero_add] at hdiv; omega
  · by_cases hBbin : ∃ i, 1 ≤ i ∧ i ≤ B ∧ B ≤ f i
    · rcases hBbin with ⟨i, hi1, hiB, hfi⟩
      refine ⟨i, hi1, hiB, hha_ne0 i hi1 hiB, Or.inr ?_⟩
      have hdiv := Nat.div_add_mod ((B + 1) * ((i * a) % u)) u
      have hge : B * u ≤ (B + 1) * ((i * a) % u) := by
        have : u * B ≤ u * f i := Nat.mul_le_mul_left u hfi
        rw [Nat.mul_comm u B] at this; change u * (((B + 1) * ((i * a) % u)) / u) ≥ _ at this; omega
      have hlt_u : (i * a) % u < u := Nat.mod_lt _ (by omega)
      rw [Nat.mul_sub, Nat.add_mul, Nat.one_mul]; omega
    · let g : Nat → Nat := fun j => f (j + 1) - 1
      have hg : ∀ j, j ≤ B - 1 → g j < B - 1 := by
        intro j hj
        have hne0 : f (j + 1) ≠ 0 := fun hz => h0 ⟨j + 1, by omega, by omega, hz⟩
        have hltB : f (j + 1) < B := by
          by_cases hge : B ≤ f (j + 1)
          · exact absurd ⟨j + 1, by omega, by omega, hge⟩ hBbin
          · omega
        dsimp only [g]; omega
      rcases exists_eq_of_lt_bound_c3 (B - 1) g hg with ⟨j1, j2, hj12, hj2, heq_g⟩
      have hne1 : f (j1 + 1) ≠ 0 := fun hz => h0 ⟨j1 + 1, by omega, by omega, hz⟩
      have hne2 : f (j2 + 1) ≠ 0 := fun hz => h0 ⟨j2 + 1, by omega, by omega, hz⟩
      have heq_f : f (j1 + 1) = f (j2 + 1) := by dsimp only [g] at heq_g; omega
      let i1 := j1 + 1
      let i2 := j2 + 1
      let h := i2 - i1
      have hh1 : 1 ≤ h := by omega
      have hhB : h ≤ B := by omega
      refine ⟨h, hh1, hhB, hha_ne0 h hh1 hhB, ?_⟩
      let r1 := (i1 * a) % u
      let r2 := (i2 * a) % u
      have hr1_lt : r1 < u := Nat.mod_lt _ (by omega)
      have hr2_lt : r2 < u := Nat.mod_lt _ (by omega)
      have hdiv1 := Nat.div_add_mod ((B + 1) * r1) u
      have hdiv2 := Nat.div_add_mod ((B + 1) * r2) u
      have hmod1 : ((B + 1) * r1) % u < u := Nat.mod_lt _ (by omega)
      have hmod2 : ((B + 1) * r2) % u < u := Nat.mod_lt _ (by omega)
      have hq_eq : ((B + 1) * r1) / u = ((B + 1) * r2) / u := heq_f
      rw [hq_eq] at hdiv1
      have hha_eq : (h * a + i1 * a) % u = (i2 * a) % u := by
        rw [← Nat.add_mul, show h + i1 = i2 by omega]
      have hlt_ha : (h * a) % u < u := Nat.mod_lt _ (by omega)
      have hpos_ha : 1 ≤ (h * a) % u := Nat.pos_of_ne_zero (hha_ne0 h hh1 hhB)
      have hsum_mod : ((h * a) % u + r1) % u = r2 := by rw [← Nat.add_mod, hha_eq]
      by_cases hle : ((B + 1) * r1) % u ≤ ((B + 1) * r2) % u
      · have hr1_le : r1 ≤ r2 := Nat.le_of_mul_le_mul_left (by omega : (B + 1) * r1 ≤ (B + 1) * r2) (by omega)
        have hha_val : (h * a) % u = r2 - r1 := by
          by_cases hs : (h * a) % u + r1 < u
          · rw [Nat.mod_eq_of_lt hs] at hsum_mod; omega
          · have hsub_lt : (h * a) % u + r1 - u < u := by omega
            have hsub_eq : (h * a) % u + r1 = ((h * a) % u + r1 - u) + 1 * u := by omega
            rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt] at hsum_mod; omega
        left; rw [hha_val, Nat.mul_sub]; omega
      · have hr2_le : r2 ≤ r1 := Nat.le_of_mul_le_mul_left (by omega : (B + 1) * r2 ≤ (B + 1) * r1) (by omega)
        have hha_val : u - (h * a) % u = r1 - r2 := by
          by_cases hs : (h * a) % u + r1 < u
          · rw [Nat.mod_eq_of_lt hs] at hsum_mod; omega
          · have hsub_lt : (h * a) % u + r1 - u < u := by omega
            have hsub_eq : (h * a) % u + r1 = ((h * a) % u + r1 - u) + 1 * u := by omega
            rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt] at hsum_mod; omega
        right; rw [hha_val, Nat.mul_sub]; omega

/-- Factor out all powers of a single `q ≥ 3` from `n ≥ 1`. -/
private theorem factor_one_prime_c3 {q : Nat} (hq3 : 3 ≤ q) :
    ∀ n, 1 ≤ n → ∃ v m, n = q ^ v * m ∧ m % q ≠ 0 ∧ 1 ≤ m ∧ m ≤ n ∧ q ^ v ≤ n := by
  intro n
  have hstrong : ∀ k n, n ≤ k → 1 ≤ n →
      ∃ v m, n = q ^ v * m ∧ m % q ≠ 0 ∧ 1 ≤ m ∧ m ≤ n ∧ q ^ v ≤ n := by
    intro k
    induction k with
    | zero => intro n hn0 hn1; omega
    | succ k ih =>
      intro n hnk hn1
      by_cases hdiv : n % q = 0
      · have hnq_pos : 1 ≤ n / q := by
          have := Nat.div_add_mod n q
          by_cases hz : n / q = 0
          · rw [hz, Nat.mul_zero, Nat.zero_add] at this; omega
          · exact Nat.pos_of_ne_zero hz
        have hnq_lt : n / q < n := Nat.div_lt_self (by omega) (by omega)
        rcases ih (n / q) (by omega) hnq_pos with ⟨v, m, hnm, hm_q, hm1, hm_le, hqv_le⟩
        refine ⟨v + 1, m, ?_, hm_q, hm1, by omega, ?_⟩
        · have hdiv_eq : n = q * (n / q) := by have := Nat.div_add_mod n q; omega
          rw [Nat.pow_succ, Nat.mul_comm (q ^ v) q, Nat.mul_assoc, ← hnm, ← hdiv_eq]
        · have hdiv_eq : n = q * (n / q) := by have := Nat.div_add_mod n q; omega
          rw [Nat.pow_succ, Nat.mul_comm (q ^ v) q]
          have := Nat.mul_le_mul_left q hqv_le; omega
      · exact ⟨0, n, by simp, hdiv, hn1, Nat.le_refl n, by simp; omega⟩
  exact hstrong n n (Nat.le_refl n)

/-- Factor `h = q1^v1 * q2^v2 * p^v3 * h0` with `h0` not divisible by `q1, q2, p`. -/
private theorem factor_three_primes_c3 {q1 q2 p : Nat}
    (_hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (_hq2 : IsPrime q2) (h12 : q1 < q2)
    (_hp : IsPrime p) (h23 : q2 < p)
    (h : Nat) (hh1 : 1 ≤ h) :
    ∃ v1 v2 v3 h0, h = q1 ^ v1 * q2 ^ v2 * p ^ v3 * h0 ∧
      h0 % q1 ≠ 0 ∧ h0 % q2 ≠ 0 ∧ h0 % p ≠ 0 ∧
      1 ≤ h0 ∧ h0 ≤ h ∧ q1 ^ v1 * q2 ^ v2 * p ^ v3 ≤ h := by
  rcases factor_one_prime_c3 hq1_3 h hh1 with ⟨v1, m1, hm1_eq, hm1_q1, hm1_pos, hm1_le, _⟩
  rcases factor_one_prime_c3 (by omega : 3 ≤ q2) m1 hm1_pos with ⟨v2, m2, hm2_eq, hm2_q2, hm2_pos, hm2_le, _⟩
  rcases factor_one_prime_c3 (by omega : 3 ≤ p) m2 hm2_pos with ⟨v3, h0, hh0_eq, hh0_p, hh0_pos, hh0_le, _⟩
  have hh_eq : h = q1 ^ v1 * q2 ^ v2 * p ^ v3 * h0 := by
    rw [hm1_eq, hm2_eq, hh0_eq, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hh0_q1 : h0 % q1 ≠ 0 := fun h0' => hm1_q1 (Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0') ⟨q2 ^ v2 * p ^ v3, by rw [hm2_eq, hh0_eq, ← Nat.mul_assoc, Nat.mul_comm]⟩))
  have hh0_q2 : h0 % q2 ≠ 0 := fun h0' => hm2_q2 (Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0') ⟨p ^ v3, by rw [hh0_eq, Nat.mul_comm]⟩))
  have hM_le : q1 ^ v1 * q2 ^ v2 * p ^ v3 ≤ h := by
    have : (q1 ^ v1 * q2 ^ v2 * p ^ v3) * 1 ≤ (q1 ^ v1 * q2 ^ v2 * p ^ v3) * h0 :=
      Nat.mul_le_mul_left _ hh0_pos
    rw [Nat.mul_one, ← hh_eq] at this; exact this
  exact ⟨v1, v2, v3, h0, hh_eq, hh0_q1, hh0_q2, hh0_p, hh0_pos, by omega, hM_le⟩

/-- Modular inverse in `[1, M - 1]` for `2 ≤ M` and `Nat.gcd c M = 1`. -/
private theorem mod_inv_coprime_c3 {M c : Nat} (hM : 2 ≤ M) (hcop : Nat.gcd c M = 1) :
    ∃ h, 1 ≤ h ∧ h < M ∧ Nat.gcd h M = 1 ∧ (h * c) % M = 1 := by
  have hinj : ∀ a b, a < M → b < M → (a * c) % M = (b * c) % M → a = b := by
    intro a b ha hb heq
    by_cases hne : a = b
    · exact hne
    · exfalso
      have hdiff : ∀ x y, x < y → y < M → (x * c) % M = (y * c) % M → False := by
        intro x y hxy hyM hxy_eq
        have hdvd_sub : M ∣ (y - x) * c := by
          have h1 : ((y - x) * c + x * c) % M = (x * c) % M := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), hxy_eq]
          have h2 : ((y - x) * c) % M = 0 := by
            have h3 := Nat.div_add_mod ((y - x) * c) M
            have h4 := Nat.div_add_mod (x * c) M
            have h5 : (((y - x) * c) % M + (x * c) % M) % M = (x * c) % M := by rw [← Nat.add_mod, h1]
            have hm1 : ((y - x) * c) % M < M := Nat.mod_lt _ (by omega)
            have hm2 : (x * c) % M < M := Nat.mod_lt _ (by omega)
            by_cases hs : ((y - x) * c) % M + (x * c) % M < M
            · rw [Nat.mod_eq_of_lt hs] at h5; omega
            · have hsub_lt : ((y - x) * c) % M + (x * c) % M - M < M := by omega
              have hsub_eq : ((y - x) * c) % M + (x * c) % M = (((y - x) * c) % M + (x * c) % M - M) + 1 * M := by omega
              rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt] at h5; omega
          exact Nat.dvd_of_mod_eq_zero h2
        rw [Nat.mul_comm] at hdvd_sub
        have hM_dvd : M ∣ (y - x) := dvd_of_dvd_mul_left_c3 (by rw [Nat.gcd_comm]; exact hcop) hdvd_sub
        have := Nat.le_of_dvd (by omega) hM_dvd; omega
      by_cases hlt : a < b
      · exact hdiff a b hlt hb heq
      · exact hdiff b a (by omega) ha heq.symm
  let xs := (List.range M).map (fun i => (i * c) % M)
  have hnd : xs.Nodup := by
    have hmap : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < M) → (l.map (fun i => (i * c) % M)).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons x t ih =>
        intro hnd_l hlt
        rw [List.nodup_cons] at hnd_l; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnd_l.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨y, hy, heq⟩
        have := hinj y x (hlt y (List.mem_cons_of_mem _ hy)) (hlt x List.mem_cons_self) heq
        subst this; exact hnd_l.1 hy
    exact hmap (List.range M) List.nodup_range (fun x hx => List.mem_range.mp hx)
  have hsub : ∀ v ∈ xs, v ∈ List.range M := by
    intro v hv; rw [List.mem_map] at hv; rcases hv with ⟨i, _, rfl⟩
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have h1_mem : 1 ∈ xs := by
    by_cases hm : 1 ∈ xs
    · exact hm
    · exfalso
      have hsub' : ∀ v ∈ xs, v ∈ (List.range M).erase 1 := fun v hv =>
        (List.mem_erase_of_ne (fun heq => by subst heq; exact hm hv)).mpr (hsub v hv)
      have hlen_le : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
        intro A
        induction A with
        | nil => intro _ _ _; simp
        | cons x t ih =>
          intro B hA hAB
          rw [List.nodup_cons] at hA
          have hxB : x ∈ B := hAB x List.mem_cons_self
          have hsub_t : ∀ y ∈ t, y ∈ B.erase x := fun y hy =>
            (List.mem_erase_of_ne (fun heq => hA.1 (by rw [← heq]; exact hy))).mpr (hAB y (List.mem_cons_of_mem _ hy))
          have hih := ih (B.erase x) hA.2 hsub_t
          have her := List.length_erase_of_mem hxB
          have hpos : 0 < B.length := List.length_pos_of_mem hxB
          simp only [List.length_cons]; omega
      have hle := hlen_le xs ((List.range M).erase 1) hnd hsub'
      have her := List.length_erase_of_mem (List.mem_range.mpr (by omega : 1 < M))
      have hxs : xs.length = M := by simp [xs]
      have hrg : (List.range M).length = M := List.length_range
      omega
  rw [List.mem_map] at h1_mem
  rcases h1_mem with ⟨h, hh_rg, hh_eq⟩
  rw [List.mem_range] at hh_rg
  have hh1 : 1 ≤ h := by
    by_cases hz : h = 0
    · rw [hz, Nat.zero_mul, Nat.zero_mod] at hh_eq; omega
    · omega
  have hh_cop : Nat.gcd h M = 1 := by
    have hdiv := Nat.div_add_mod (h * c) M
    rw [hh_eq] at hdiv
    have hsub1 : h * c - M * ((h * c) / M) = 1 := by omega
    have hg1 : Nat.gcd h M ∣ 1 :=
      hsub1 ▸ Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left h M) (Nat.dvd_mul_right h c))
        (Nat.dvd_trans (Nat.gcd_dvd_right h M) (Nat.dvd_mul_right M _))
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg1) (Nat.pos_of_ne_zero fun hz => by
      have := (Nat.gcd_eq_zero_iff.mp hz).1; omega)
  exact ⟨h, hh1, hh_rg, hh_cop, hh_eq⟩

/-- Dyadic stretch: for `1 ≤ d1` and `(B + 1) * d1 ≤ u`, find `m` such that
`(B + 1) * (2^m * d1) ≤ u < 2 * (B + 1) * (2^m * d1)`. -/
private theorem dyadic_stretch_c3 {u B : Nat} (hu : 1 ≤ u) (hB : 1 ≤ B) :
    ∀ k d, k = u - (B + 1) * d → 1 ≤ d → (B + 1) * d ≤ u →
      ∃ m, (B + 1) * (2 ^ m * d) ≤ u ∧ u < 2 * (B + 1) * (2 ^ m * d) := by
  intro k
  have hstrong : ∀ N k d, k ≤ N → k = u - (B + 1) * d → 1 ≤ d → (B + 1) * d ≤ u →
      ∃ m, (B + 1) * (2 ^ m * d) ≤ u ∧ u < 2 * (B + 1) * (2 ^ m * d) := by
    intro N
    induction N with
    | zero =>
      intro k d hkN hk hd1 hle
      refine ⟨0, by simp; exact hle, ?_⟩
      have hpos : 1 ≤ (B + 1) * d := Nat.mul_pos (by omega) hd1
      rw [Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]; omega
    | succ n ih =>
      intro k d hkN hk hd1 hle
      by_cases h2 : 2 * (B + 1) * d ≤ u
      · have hle2 : (B + 1) * (2 * d) ≤ u := by
          rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 2]; exact h2
        have hlt_k : u - (B + 1) * (2 * d) < k := by
          have hpos : 1 ≤ (B + 1) * d := Nat.mul_pos (by omega) hd1
          have hrew : (B + 1) * (2 * d) = 2 * ((B + 1) * d) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 2, Nat.mul_assoc]
          omega
        rcases ih (u - (B + 1) * (2 * d)) (2 * d) (by omega) rfl (by omega) hle2 with ⟨m, hm1, hm2⟩
        refine ⟨m + 1, ?_, ?_⟩
        · have heq : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
          rw [heq]; exact hm1
        · have heq : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
          rw [heq]; exact hm2
      · exact ⟨0, by simp; exact hle, by simp; omega⟩
  intro d hk hd1 hle
  exact hstrong k k d (Nat.le_refl k) hk hd1 hle

/-- Helper: given `M * x = c1 * u + d1`, `(h * c1) % M = t` (`1 ≤ t < M`), `t * u + h * d1 < M * u`,
we get `((h * g0 % u) * a) % u = (t * u + h * d1) / M`. -/
private theorem pos_step_add_c3 {u M g0 a c1 d1 h t : Nat}
    (hu : 3 ≤ u) (hM : 2 ≤ M)
    (hst_g0 : IsStabilizer u g0) (hst_h : IsStabilizer u h)
    (heq : M * ((g0 * a) % u) = c1 * u + d1)
    (_hd1 : 1 ≤ d1) (_ht1 : 1 ≤ t) (_htM : t < M)
    (hmod : (h * c1) % M = t) (hlt : t * u + h * d1 < M * u) :
    ∃ g, IsStabilizer u g ∧ (g * a) % u = (t * u + h * d1) / M := by
  let g := (h * g0) % u
  have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_h hst_g0
  refine ⟨g, hst_g, ?_⟩
  have hga : (g * a) % u = (h * ((g0 * a) % u)) % u := by
    change (((h * g0) % u) * a) % u = (h * ((g0 * a) % u)) % u
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod h (g0 * a), Nat.mul_mod h ((g0 * a) % u), Nat.mod_mod]
  let q := (h * c1) / M
  have hdiv_hc : M * q + t = h * c1 := by
    have := Nat.div_add_mod (h * c1) M; rw [hmod] at this; exact this
  have hMhx : M * (h * ((g0 * a) % u)) = M * (q * u) + (t * u + h * d1) := by
    have h1 := congrArg (h * ·) heq
    rw [Nat.mul_add, ← Nat.mul_assoc h M, Nat.mul_comm h M, Nat.mul_assoc M h,
        ← Nat.mul_assoc h c1 u, ← hdiv_hc, Nat.add_mul, Nat.mul_assoc M q u, Nat.add_assoc] at h1
    exact h1
  have hdvd_M : M ∣ (t * u + h * d1) := by
    have hsub : M * (h * ((g0 * a) % u) - q * u) = t * u + h * d1 := by
      rw [Nat.mul_sub]; omega
    exact ⟨_, hsub.symm⟩
  have hquot_eq : h * ((g0 * a) % u) = q * u + (t * u + h * d1) / M := by
    have h1 : M * (h * ((g0 * a) % u)) = M * (q * u + (t * u + h * d1) / M) := by
      rw [Nat.mul_add, Nat.mul_div_cancel' hdvd_M]; exact hMhx
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
  have hy_lt : (t * u + h * d1) / M < u := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm u M]; exact hlt)
  rw [hga, hquot_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]

/-- Helper: given `M * x = c1 * u + d1`, `(h * c1) % M = M - t` (`1 ≤ t < M`):
- if `h * d1 < t * u`, then Neg `(g * a) % u + (t * u - h * d1) / M = 1 * u`;
- if `t * u < h * d1` and `h * d1 - t * u < M * u`, then Pos `(g * a) % u = (h * d1 - t * u) / M`. -/
private theorem pos_step_sub_c3 {u M g0 a c1 d1 h t : Nat}
    (hu : 3 ≤ u) (hM : 2 ≤ M)
    (hst_g0 : IsStabilizer u g0) (hst_h : IsStabilizer u h)
    (heq : M * ((g0 * a) % u) = c1 * u + d1)
    (_ht1 : 1 ≤ t) (htM : t < M)
    (hmod : (h * c1) % M = M - t) :
    (h * d1 < t * u →
      ∃ g, IsStabilizer u g ∧ (g * a) % u + (t * u - h * d1) / M = 1 * u) ∧
    (t * u < h * d1 → h * d1 - t * u < M * u →
      ∃ g, IsStabilizer u g ∧ (g * a) % u = (h * d1 - t * u) / M) := by
  let g := (h * g0) % u
  have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_h hst_g0
  have hga : (g * a) % u = (h * ((g0 * a) % u)) % u := by
    change (((h * g0) % u) * a) % u = (h * ((g0 * a) % u)) % u
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod h (g0 * a), Nat.mul_mod h ((g0 * a) % u), Nat.mod_mod]
  let q := (h * c1) / M
  have hdiv_hc : M * q + (M - t) = h * c1 := by
    have := Nat.div_add_mod (h * c1) M; rw [hmod] at this; exact this
  have hhc_plus : h * c1 + t = M * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hMhx : M * (h * ((g0 * a) % u)) + t * u = M * ((q + 1) * u) + h * d1 := by
    have h1 := congrArg (h * ·) heq
    rw [Nat.mul_add, ← Nat.mul_assoc h M, Nat.mul_comm h M, Nat.mul_assoc M h, ← Nat.mul_assoc h c1 u] at h1
    have h2 : (h * c1) * u + t * u = M * ((q + 1) * u) := by
      rw [← Nat.add_mul, hhc_plus, Nat.mul_assoc]
    omega
  constructor
  · intro hlt
    refine ⟨g, hst_g, ?_⟩
    have hdvd_M : M ∣ (t * u - h * d1) := by
      have hsub : M * ((q + 1) * u - h * ((g0 * a) % u)) = t * u - h * d1 := by
        rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    have hquot : h * ((g0 * a) % u) + (t * u - h * d1) / M = (q + 1) * u := by
      have h1 : M * (h * ((g0 * a) % u) + (t * u - h * d1) / M) = M * ((q + 1) * u) := by
        rw [Nat.mul_add, Nat.mul_div_cancel' hdvd_M]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
    have hd_lt_u : (t * u - h * d1) / M < u := by
      have h1 : t * u - h * d1 < M * u := by
        have : t * u < M * u := Nat.mul_lt_mul_of_pos_right htM (by omega); omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm u M]; exact h1)
    have hd_pos : 1 ≤ (t * u - h * d1) / M := by
      by_cases hz : (t * u - h * d1) / M = 0
      · have := Nat.mul_div_cancel' hdvd_M; rw [hz, Nat.mul_zero] at this; omega
      · exact Nat.pos_of_ne_zero hz
    have hrem : h * ((g0 * a) % u) = q * u + (u - (t * u - h * d1) / M) := by
      rw [Nat.add_mul, Nat.one_mul] at hquot; omega
    rw [hga, hrem, Nat.add_comm (q * u), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.one_mul]
    omega
  · intro hgt hlt_Mu
    refine ⟨g, hst_g, ?_⟩
    have hdvd_M : M ∣ (h * d1 - t * u) := by
      have hsub : M * (h * ((g0 * a) % u) - (q + 1) * u) = h * d1 - t * u := by
        rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    have hquot : h * ((g0 * a) % u) = (q + 1) * u + (h * d1 - t * u) / M := by
      have h1 : M * (h * ((g0 * a) % u)) = M * ((q + 1) * u + (h * d1 - t * u) / M) := by
        rw [Nat.mul_add, Nat.mul_div_cancel' hdvd_M]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
    have hy_lt : (h * d1 - t * u) / M < u :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm u M]; exact hlt_Mu)
    rw [hga, hquot, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]

/-- Helper: given `M * x + d1 = c1 * u`, `(h * c1) % M = t` (`1 ≤ t < M`):
- if `h * d1 < t * u`, then Pos `(g * a) % u = (t * u - h * d1) / M`;
- if `t * u < h * d1` and `h * d1 - t * u < M * u`, then Neg `(g * a) % u + (h * d1 - t * u) / M = 1 * u`. -/
private theorem neg_step_sub_c3 {u M g0 a c1 d1 h t : Nat}
    (hu : 3 ≤ u) (hM : 2 ≤ M)
    (hst_g0 : IsStabilizer u g0) (hst_h : IsStabilizer u h)
    (heq : M * ((g0 * a) % u) + d1 = c1 * u)
    (_ht1 : 1 ≤ t) (htM : t < M)
    (hmod : (h * c1) % M = t) :
    (h * d1 < t * u →
      ∃ g, IsStabilizer u g ∧ (g * a) % u = (t * u - h * d1) / M) ∧
    (t * u < h * d1 → h * d1 - t * u < M * u →
      ∃ g, IsStabilizer u g ∧ (g * a) % u + (h * d1 - t * u) / M = 1 * u) := by
  let g := (h * g0) % u
  have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_h hst_g0
  have hga : (g * a) % u = (h * ((g0 * a) % u)) % u := by
    change (((h * g0) % u) * a) % u = (h * ((g0 * a) % u)) % u
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod h (g0 * a), Nat.mul_mod h ((g0 * a) % u), Nat.mod_mod]
  let q := (h * c1) / M
  have hdiv_hc : M * q + t = h * c1 := by
    have := Nat.div_add_mod (h * c1) M; rw [hmod] at this; exact this
  have hMhx : M * (h * ((g0 * a) % u)) + h * d1 = M * (q * u) + t * u := by
    have h1 := congrArg (h * ·) heq
    rw [Nat.mul_add, ← Nat.mul_assoc h M, Nat.mul_comm h M, Nat.mul_assoc M h,
        ← Nat.mul_assoc h c1 u, ← hdiv_hc, Nat.add_mul, Nat.mul_assoc M q u] at h1
    exact h1
  constructor
  · intro hlt
    refine ⟨g, hst_g, ?_⟩
    have hdvd_M : M ∣ (t * u - h * d1) := by
      have hsub : M * (h * ((g0 * a) % u) - q * u) = t * u - h * d1 := by
        rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    have hquot : h * ((g0 * a) % u) = q * u + (t * u - h * d1) / M := by
      have h1 : M * (h * ((g0 * a) % u)) = M * (q * u + (t * u - h * d1) / M) := by
        rw [Nat.mul_add, Nat.mul_div_cancel' hdvd_M]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
    have hy_lt : (t * u - h * d1) / M < u := by
      have h1 : t * u - h * d1 < M * u := by
        have : t * u < M * u := Nat.mul_lt_mul_of_pos_right htM (by omega); omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm u M]; exact h1)
    rw [hga, hquot, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
  · intro hgt hlt_Mu
    refine ⟨g, hst_g, ?_⟩
    have hdvd_M : M ∣ (h * d1 - t * u) := by
      have hsub : M * (q * u - h * ((g0 * a) % u)) = h * d1 - t * u := by
        rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    have hquot : h * ((g0 * a) % u) + (h * d1 - t * u) / M = q * u := by
      have h1 : M * (h * ((g0 * a) % u) + (h * d1 - t * u) / M) = M * (q * u) := by
        rw [Nat.mul_add, Nat.mul_div_cancel' hdvd_M]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
    have hd_lt_u : (h * d1 - t * u) / M < u :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm u M]; exact hlt_Mu)
    have hd_pos : 1 ≤ (h * d1 - t * u) / M := by
      by_cases hz : (h * d1 - t * u) / M = 0
      · have := Nat.mul_div_cancel' hdvd_M; rw [hz, Nat.mul_zero] at this; omega
      · exact Nat.pos_of_ne_zero hz
    have hq_pos : 1 ≤ q := by
      by_cases hqz : q = 0
      · rw [hqz, Nat.zero_mul] at hquot; omega
      · exact Nat.pos_of_ne_zero hqz
    have hrem : h * ((g0 * a) % u) = (q - 1) * u + (u - (h * d1 - t * u) / M) := by
      have : (q - 1) * u + u = q * u := by
        have := Nat.sub_add_cancel hq_pos; calc (q - 1) * u + u = (q - 1) * u + 1 * u := by rw [Nat.one_mul]
          _ = (q - 1 + 1) * u := (Nat.add_mul _ _ _).symm
          _ = q * u := by rw [this]
      omega
    rw [hga, hrem, Nat.add_comm ((q - 1) * u), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.one_mul]
    omega

/-- Helper: given `M * x + d1 = c1 * u`, `(h * c1) % M = M - t` (`1 ≤ t < M`), `t * u + h * d1 < M * u`,
we get Neg `(g * a) % u + (t * u + h * d1) / M = 1 * u`. -/
private theorem neg_step_add_c3 {u M g0 a c1 d1 h t : Nat}
    (hu : 3 ≤ u) (hM : 2 ≤ M)
    (hst_g0 : IsStabilizer u g0) (hst_h : IsStabilizer u h)
    (heq : M * ((g0 * a) % u) + d1 = c1 * u)
    (ht1 : 1 ≤ t) (htM : t < M)
    (hmod : (h * c1) % M = M - t) (hlt : t * u + h * d1 < M * u) :
    ∃ g, IsStabilizer u g ∧ (g * a) % u + (t * u + h * d1) / M = 1 * u := by
  let g := (h * g0) % u
  have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_h hst_g0
  refine ⟨g, hst_g, ?_⟩
  have hga : (g * a) % u = (h * ((g0 * a) % u)) % u := by
    change (((h * g0) % u) * a) % u = (h * ((g0 * a) % u)) % u
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod h (g0 * a), Nat.mul_mod h ((g0 * a) % u), Nat.mod_mod]
  let q := (h * c1) / M
  have hdiv_hc : M * q + (M - t) = h * c1 := by
    have := Nat.div_add_mod (h * c1) M; rw [hmod] at this; exact this
  have hhc_plus : h * c1 + t = M * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hMhx : M * (h * ((g0 * a) % u)) + (t * u + h * d1) = M * ((q + 1) * u) := by
    have h1 := congrArg (h * ·) heq
    rw [Nat.mul_add, ← Nat.mul_assoc h M, Nat.mul_comm h M, Nat.mul_assoc M h, ← Nat.mul_assoc h c1 u] at h1
    have h2 : (h * c1) * u + t * u = M * ((q + 1) * u) := by
      rw [← Nat.add_mul, hhc_plus, Nat.mul_assoc]
    omega
  have hdvd_M : M ∣ (t * u + h * d1) := by
    have hsub : M * ((q + 1) * u - h * ((g0 * a) % u)) = t * u + h * d1 := by
      rw [Nat.mul_sub]; omega
    exact ⟨_, hsub.symm⟩
  have hquot : h * ((g0 * a) % u) + (t * u + h * d1) / M = (q + 1) * u := by
    have h1 : M * (h * ((g0 * a) % u) + (t * u + h * d1) / M) = M * ((q + 1) * u) := by
      rw [Nat.mul_add, Nat.mul_div_cancel' hdvd_M]; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
  have hd_lt_u : (t * u + h * d1) / M < u :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm u M]; exact hlt)
  have hd_pos : 1 ≤ (t * u + h * d1) / M := by
    by_cases hz : (t * u + h * d1) / M = 0
    · have := Nat.mul_div_cancel' hdvd_M; rw [hz, Nat.mul_zero] at this
      have : 1 * u ≤ t * u := Nat.mul_le_mul_right u ht1; omega
    · exact Nat.pos_of_ne_zero hz
  have hrem : h * ((g0 * a) % u) = q * u + (u - (t * u + h * d1) / M) := by
    rw [Nat.add_mul, Nat.one_mul] at hquot; omega
  rw [hga, hrem, Nat.add_comm (q * u), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.one_mul]
  omega

/-- If `M = q1^v1' * q2^v2' * p^v3' > 1`, then at least one of `{q1, q2, p}` divides `M`,
so there exist two primes `r1, r2` such that for any `k` with `Nat.gcd k M = 1`,
`Nat.gcd k (q1 * q2 * p) = 1 ↔ k % r1 ≠ 0 ∧ k % r2 ≠ 0`. -/
private theorem two_remaining_primes_of_M_gt1_c3 {q1 q2 p v1' v2' v3' : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hM_gt1 : 1 < q1 ^ v1' * q2 ^ v2' * p ^ v3') :
    ∃ r1 r2, IsPrime r1 ∧ 3 ≤ r1 ∧ IsPrime r2 ∧ 3 ≤ r2 ∧ r1 ≠ r2 ∧
      (∀ k, Nat.gcd k (q1 ^ v1' * q2 ^ v2' * p ^ v3') = 1 →
        (Nat.gcd k (q1 * q2 * p) = 1 ↔ k % r1 ≠ 0 ∧ k % r2 ≠ 0)) := by
  have hdvd_not_zero : ∀ q k M, IsPrime q → q ∣ M → Nat.gcd k M = 1 → k % q ≠ 0 := by
    intro q k M hq hqM hcop h0
    have hd : q ∣ Nat.gcd k M := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) hqM
    rw [hcop] at hd; have := Nat.le_of_dvd (by omega) hd; have := hq.1; omega
  by_cases hv1 : 1 ≤ v1'
  · refine ⟨q2, p, hq2, by omega, hp, by omega, by omega, fun k hk => ?_⟩
    have hq1M : q1 ∣ q1 ^ v1' * q2 ^ v2' * p ^ v3' := by
      have : q1 ∣ q1 ^ v1' := by
        have hv : v1' = (v1' - 1) + 1 := by omega
        rw [hv, Nat.pow_succ]; exact Nat.dvd_mul_left q1 _
      exact Nat.dvd_trans (Nat.dvd_trans this (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)
    rw [coprime_q1q2p_iff_c3 hq1 hq2 hp]
    exact ⟨fun h => h.2, fun h => ⟨hdvd_not_zero q1 k _ hq1 hq1M hk, h⟩⟩
  · by_cases hv2 : 1 ≤ v2'
    · refine ⟨q1, p, hq1, hq1_3, hp, by omega, by omega, fun k hk => ?_⟩
      have hq2M : q2 ∣ q1 ^ v1' * q2 ^ v2' * p ^ v3' := by
        have : q2 ∣ q2 ^ v2' := by
          have hv : v2' = (v2' - 1) + 1 := by omega
          rw [hv, Nat.pow_succ]; exact Nat.dvd_mul_left q2 _
        exact Nat.dvd_trans (Nat.dvd_trans this (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
      rw [coprime_q1q2p_iff_c3 hq1 hq2 hp]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hdvd_not_zero q2 k _ hq2 hq2M hk, h.2⟩⟩
    · have hv3 : 1 ≤ v3' := by
        have h1 : v1' = 0 := by omega
        have h2 : v2' = 0 := by omega
        subst h1; subst h2
        by_cases h3 : v3' = 0
        · subst h3; simp at hM_gt1
        · omega
      refine ⟨q1, q2, hq1, hq1_3, hq2, by omega, by omega, fun k hk => ?_⟩
      have hpM : p ∣ q1 ^ v1' * q2 ^ v2' * p ^ v3' := by
        have : p ∣ p ^ v3' := by
          have hv : v3' = (v3' - 1) + 1 := by omega
          rw [hv, Nat.pow_succ]; exact Nat.dvd_mul_left p _
        exact Nat.dvd_trans this (Nat.dvd_mul_left _ _)
      rw [coprime_q1q2p_iff_c3 hq1 hq2 hp]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hdvd_not_zero p k _ hp hpM hk⟩⟩

/-- Among any 3 terms `k, k + M, k + 2 * M` with `Nat.gcd k M = 1`, at least one is not divisible
by either of two odd primes `r1, r2 ≥ 3`. -/
private theorem pick_coprime_three_step_c3 {r1 r2 M k : Nat}
    (hr1 : IsPrime r1) (hr1_3 : 3 ≤ r1)
    (hr2 : IsPrime r2) (hr2_3 : 3 ≤ r2)
    (hk_cop : Nat.gcd k M = 1) :
    (k % r1 ≠ 0 ∧ k % r2 ≠ 0) ∨
    ((k + M) % r1 ≠ 0 ∧ (k + M) % r2 ≠ 0) ∨
    ((k + 2 * M) % r1 ≠ 0 ∧ (k + 2 * M) % r2 ≠ 0) := by
  have hat_most_one : ∀ r, IsPrime r → 3 ≤ r →
      (k % r = 0 → (k + M) % r ≠ 0 ∧ (k + 2 * M) % r ≠ 0) ∧
      ((k + M) % r = 0 → (k + 2 * M) % r ≠ 0) := by
    intro r hr hr3
    have hro := odd_of_prime_ge3_c3 hr hr3
    have hrM : ¬ (r ∣ k ∧ r ∣ M) := fun ⟨h1, h2⟩ => by
      have hd := Nat.dvd_gcd h1 h2; rw [hk_cop] at hd
      have := Nat.le_of_dvd (by omega) hd; omega
    constructor
    · intro hk0
      have hMr : M % r ≠ 0 := fun h0 => hrM ⟨Nat.dvd_of_mod_eq_zero hk0, Nat.dvd_of_mod_eq_zero h0⟩
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · rw [Nat.add_mod, hk0, Nat.zero_add, Nat.mod_mod] at h1; exact hMr h1
      · rw [Nat.add_mod, hk0, Nat.zero_add, Nat.mod_mod] at h2
        have hd : r ∣ 2 * M := Nat.dvd_of_mod_eq_zero h2
        have h2r : Nat.gcd r 2 = 1 := by
          rcases hr.2 (Nat.gcd r 2) (Nat.gcd_dvd_left r 2) with h | h
          · exact h
          · exfalso; have := Nat.le_of_dvd (by omega) (h ▸ Nat.gcd_dvd_right r 2); omega
        exact hMr (Nat.mod_eq_zero_of_dvd (dvd_of_dvd_mul_left_c3 h2r hd))
    · intro h1 h2
      have hMr : M % r = 0 := by
        have hsub : (k + 2 * M) = (k + M) + M := by omega
        rw [hsub, Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod] at h2; exact h2
      have hkr : k % r = 0 := by
        rw [Nat.add_mod, hMr, Nat.add_zero, Nat.mod_mod] at h1; exact h1
      exact hrM ⟨Nat.dvd_of_mod_eq_zero hkr, Nat.dvd_of_mod_eq_zero hMr⟩
  have h1 := hat_most_one r1 hr1 hr1_3
  have h2 := hat_most_one r2 hr2 hr2_3
  by_cases a1 : k % r1 = 0
  · by_cases b2 : (k + M) % r2 = 0
    · exact Or.inr (Or.inr ⟨(h1.1 a1).2, h2.2 b2⟩)
    · exact Or.inr (Or.inl ⟨(h1.1 a1).1, b2⟩)
  · by_cases a2 : k % r2 = 0
    · by_cases b1 : (k + M) % r1 = 0
      · exact Or.inr (Or.inr ⟨h1.2 b1, (h2.1 a2).2⟩)
      · exact Or.inr (Or.inl ⟨b1, (h2.1 a2).1⟩)
    · exact Or.inl ⟨a1, a2⟩

/-! ## Section 2: Unified 3-Prime Stabilizer Cascade Step (`M = 1` and `M ≥ 3`) -/

set_option maxHeartbeats 800000 in
/-- **Unified 3-Prime Stabilizer Cascade Step** (`3 * den < num`, `12 ≤ B < u`).
Handles `M = 1` via `hsolve3u` and `M ≥ 3` unconditionally at `≤ 3 * u` (strictly below `num / den * u`). -/
theorem stabilizer_cascade_step_three_primes_gen {q1 q2 p B num den a : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hB12 : 12 ≤ B) (h2B : 2 * B < q1 * q2 * p)
    (_hden_pos : 1 ≤ den) (h3_lt : 3 * den < num)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hsolve3u : ∀ d1 g0 c1, 1 ≤ d1 → (B + 1) * d1 ≤ 3 * (q1 * q2 * p) →
      IsStabilizer (q1 * q2 * p) g0 → (g0 * a) % (q1 * q2 * p) + d1 = c1 * (q1 * q2 * p) →
      ∃ g, IsStabilizer (q1 * q2 * p) g ∧ den * (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ num * (q1 * q2 * p))
    (ha1 : 1 ≤ a) (hau : a < q1 * q2 * p) (ha_cop : Nat.gcd a (q1 * q2 * p) = 1) :
    ∃ g, IsStabilizer (q1 * q2 * p) g ∧ den * (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ num * (q1 * q2 * p) := by
  let u := q1 * q2 * p
  have hq1o := odd_of_prime_ge3_c3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_c3 hq2 (by omega)
  have hpo := odd_of_prime_ge3_c3 hp (by omega)
  have hu_odd : u % 2 = 1 := by
    change (q1 * q2 * p) % 2 = 1
    rw [Nat.mul_mod (q1 * q2) p, Nat.mul_mod q1 q2, hq1o, hq2o, hpo]
  have hBu : B < u := by omega
  have hu3 : 3 ≤ u := by omega
  have hst2 : IsStabilizer u 2 := isStabilizer_two hu3 hu_odd
  have h3u_le : ∀ y, (B + 1) * y ≤ 3 * u → den * (B + 1) * y ≤ num * u := by
    intro y h3y
    have h1 : den * ((B + 1) * y) ≤ den * (3 * u) := Nat.mul_le_mul_left den h3y
    have h2 : den * (3 * u) = (3 * den) * u := by rw [← Nat.mul_assoc, Nat.mul_comm den 3]
    have h3 : (3 * den) * u ≤ num * u := Nat.mul_le_mul_right u (by omega)
    rw [Nat.mul_assoc]; omega
  -- Step 1: Sharp `(B + 1)`-bin Dirichlet pigeonhole
  rcases dirichlet_sharp_c3 (by omega : 2 ≤ B) hBu ha_cop with ⟨h, hh1, hhB, hha_ne0, hdiff⟩
  -- Step 2: Factor `h = q1^v1 * q2^v2 * p^v3 * h0`
  rcases factor_three_primes_c3 hq1 hq1_3 hq2 h12 hp h23 h hh1 with
    ⟨v1, v2, v3, h0, hh_eq, hh0_q1, hh0_q2, hh0_p, hh01, hh0_le, hM0_le⟩
  have hst_h0 : IsStabilizer u h0 :=
    hstab h0 hh01 (by omega) ((coprime_q1q2p_iff_c3 hq1 hq2 hp).mpr ⟨hh0_q1, hh0_q2, hh0_p⟩)
  let x := (h0 * a) % u
  have hx_lt_u : x < u := Nat.mod_lt _ (by omega)
  -- Helper: extract common prime powers from `(q^v, c0)`
  have h_reduce_q : ∀ (q : Nat), 3 ≤ q → ∀ (v c0 : Nat),
      ∃ v' c', v' ≤ v ∧ c0 = q ^ (v - v') * c' ∧ (v' = 0 ∨ c' % q ≠ 0) := by
    intro q hq3 v
    induction v with
    | zero => intro c0; exact ⟨0, c0, Nat.le_refl 0, by simp, Or.inl rfl⟩
    | succ k ih =>
      intro c0
      by_cases hdiv : c0 % q = 0
      · rcases ih (c0 / q) with ⟨v', c', hv'le, hc0q, hor⟩
        refine ⟨v', c', by omega, ?_, hor⟩
        have hc0_eq : c0 = q * (c0 / q) := by have := Nat.div_add_mod c0 q; omega
        have hsub : k + 1 - v' = (k - v') + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm (q ^ (k - v')) q, Nat.mul_assoc, ← hc0q, ← hc0_eq]
      · exact ⟨k + 1, c0, Nat.le_refl _, by simp, Or.inr hdiv⟩
  have h_pow_odd : ∀ q k, q % 2 = 1 → (q ^ k) % 2 = 1 := by
    intro q k hqo; induction k with | zero => simp | succ j ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hqo]
  have h_mk_cop : ∀ {v1' v2' v3' c : Nat},
      (v1' = 0 ∨ c % q1 ≠ 0) → (v2' = 0 ∨ c % q2 ≠ 0) → (v3' = 0 ∨ c % p ≠ 0) →
      Nat.gcd c (q1 ^ v1' * q2 ^ v2' * p ^ v3') = 1 := by
    intro v1' v2' v3' c hv1 hv2 hv3
    have hpow : ∀ q v, IsPrime q → (v = 0 ∨ c % q ≠ 0) → Nat.gcd c (q ^ v) = 1 := by
      intro q v hq hv
      rcases hv with rfl | hcq
      · simp
      · have hc_cop_q : Nat.gcd c q = 1 := by
          rcases hq.2 (Nat.gcd c q) (Nat.gcd_dvd_right c q) with h | h
          · exact h
          · exfalso; rw [← h] at hcq; exact hcq (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left c q))
        exact Nat.Coprime.pow_right v hc_cop_q
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (hpow q1 v1' hq1 hv1) (hpow q2 v2' hq2 hv2)) (hpow p v3' hp hv3)
  have h_M_ge3 : ∀ {v1' v2' v3'}, 1 < q1 ^ v1' * q2 ^ v2' * p ^ v3' → 3 ≤ q1 ^ v1' * q2 ^ v2' * p ^ v3' := by
    intro v1' v2' v3' hgt
    have hodd : (q1 ^ v1' * q2 ^ v2' * p ^ v3') % 2 = 1 := by
      rw [Nat.mul_mod (q1 ^ v1' * q2 ^ v2'), Nat.mul_mod (q1 ^ v1'), h_pow_odd q1 v1' hq1o, h_pow_odd q2 v2' hq2o, h_pow_odd p v3' hpo]
    omega
  -- Helper for `3 * M ≤ B + 1` (works identically for BOTH Pos and Neg!)
  have h_small_M : ∀ (isPos : Bool) (v1' v2' v3' c1 d1 : Nat),
      let M := q1 ^ v1' * q2 ^ v2' * p ^ v3'
      1 < M → 3 * M ≤ B + 1 → Nat.gcd c1 M = 1 →
      1 ≤ d1 → (B + 1) * d1 ≤ u →
      (if isPos then M * x = c1 * u + d1 else M * x + d1 = c1 * u) →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro isPos v1' v2' v3' c1 d1 M hM_gt1 h3M_le hc1_cop hd1_pos hBd1 heq1
    have hM_odd : M % 2 = 1 := by
      dsimp only [M]; rw [Nat.mul_mod (q1 ^ v1' * q2 ^ v2'), Nat.mul_mod (q1 ^ v1'), h_pow_odd q1 v1' hq1o, h_pow_odd q2 v2' hq2o, h_pow_odd p v3' hpo]
    have hM_ge3 : 3 ≤ M := h_M_ge3 hM_gt1
    have h2_cop_M : Nat.gcd 2 M = 1 := by
      have hd : Nat.gcd 2 M ∣ 2 := Nat.gcd_dvd_left 2 M
      have hM : Nat.gcd 2 M ∣ M := Nat.gcd_dvd_right 2 M
      have hle := Nat.le_of_dvd (by omega) hd
      have hpos : 1 ≤ Nat.gcd 2 M := Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).1; omega
      by_cases h2 : Nat.gcd 2 M = 2
      · rw [h2] at hM; rcases hM with ⟨k, hk⟩; omega
      · omega
    rcases dyadic_stretch_c3 (by omega) (by omega : 1 ≤ B) (u - (B + 1) * d1) d1 rfl hd1_pos hBd1 with
      ⟨m, hBD_le, hu_lt_2BD⟩
    let D := 2 ^ m * d1
    have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
    let g_s := ((2 ^ m % u) * h0) % u
    have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow_c3 (by omega) hst2 m
    have hst_gs : IsStabilizer u g_s := isStabilizer_mul (by omega) hst_2m hst_h0
    let x' := (g_s * a) % u
    have hx'_eq : x' = (2 ^ m * x) % u := by
      change ((((2 ^ m % u) * h0) % u) * a) % u = (2 ^ m * ((h0 * a) % u)) % u
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod (2 ^ m % u),
          Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod (2 ^ m) (h0 * a), Nat.mul_mod (2 ^ m) ((h0 * a) % u), Nat.mod_mod]
    let qx := (2 ^ m * x) / u
    have hmul_div : M * (qx * u) + M * x' = M * (2 ^ m * x) := by
      have hdiv := Nat.div_add_mod (2 ^ m * x) u
      rw [← hx'_eq] at hdiv
      calc M * (qx * u) + M * x' = M * (u * qx + x') := by rw [Nat.mul_comm qx u, ← Nat.mul_add]
        _ = M * (2 ^ m * x) := by rw [hdiv]
    have hD_lt_u : D < u := by
      have hBD_le' : (B + 1) * D ≤ u := hBD_le
      have : 2 * D ≤ (B + 1) * D := Nat.mul_le_mul_right D (by omega); omega
    -- Compute `c'` and `heq'` for both `isPos = true` and `isPos = false`
    have hstretched : ∃ c', Nat.gcd c' M = 1 ∧
        (if isPos then M * x' = c' * u + D else M * x' + D = c' * u) := by
      cases isPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq1 ⊢
        have hM2mx : M * (2 ^ m * x) + D = (2 ^ m * c1) * u := by
          have h1 := congrArg (2 ^ m * ·) heq1
          rw [Nat.mul_add, ← Nat.mul_assoc (2 ^ m) M, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc M (2 ^ m),
              ← Nat.mul_assoc (2 ^ m) c1 u] at h1; exact h1
        have hMqx_le : M * qx ≤ 2 ^ m * c1 := by
          by_cases hgt : 2 ^ m * c1 < M * qx
          · have : (2 ^ m * c1 + 1) * u ≤ (M * qx) * u := Nat.mul_le_mul_right u (by omega)
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc M qx u] at this; omega
          · omega
        let c' := 2 ^ m * c1 - M * qx
        refine ⟨c', ?_, ?_⟩
        · have h2mc1 : Nat.gcd (2 ^ m * c1) M = 1 :=
            Nat.Coprime.mul_left (Nat.Coprime.pow_left m h2_cop_M) hc1_cop
          have hadd : c' + M * qx = 2 ^ m * c1 := by omega
          have hg1 : Nat.gcd c' M ∣ 2 ^ m * c1 :=
            hadd ▸ Nat.dvd_add (Nat.gcd_dvd_left c' M) (Nat.dvd_trans (Nat.gcd_dvd_right c' M) (Nat.dvd_mul_right M _))
          have hg2 : Nat.gcd c' M ∣ Nat.gcd (2 ^ m * c1) M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right c' M)
          rw [h2mc1] at hg2
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero fun hz => by
            have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
        · have hle : M * (qx * u) ≤ (2 ^ m * c1) * u := by
            rw [← Nat.mul_assoc M qx u]; exact Nat.mul_le_mul_right u hMqx_le
          show M * x' + D = (2 ^ m * c1 - M * qx) * u
          rw [Nat.sub_mul, Nat.mul_assoc M qx u]; omega
      · simp only [↓reduceIte] at heq1 ⊢
        have hM2mx : M * (2 ^ m * x) = (2 ^ m * c1) * u + D := by
          have h1 := congrArg (2 ^ m * ·) heq1
          rw [Nat.mul_add, ← Nat.mul_assoc (2 ^ m) M, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc M (2 ^ m),
              ← Nat.mul_assoc (2 ^ m) c1 u] at h1; exact h1
        have hMqx_le : M * qx ≤ 2 ^ m * c1 := by
          by_cases hgt : 2 ^ m * c1 < M * qx
          · have : (2 ^ m * c1 + 1) * u ≤ (M * qx) * u := Nat.mul_le_mul_right u (by omega)
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc M qx u] at this; omega
          · omega
        let c' := 2 ^ m * c1 - M * qx
        refine ⟨c', ?_, ?_⟩
        · have h2mc1 : Nat.gcd (2 ^ m * c1) M = 1 :=
            Nat.Coprime.mul_left (Nat.Coprime.pow_left m h2_cop_M) hc1_cop
          have hadd : c' + M * qx = 2 ^ m * c1 := by omega
          have hg1 : Nat.gcd c' M ∣ 2 ^ m * c1 :=
            hadd ▸ Nat.dvd_add (Nat.gcd_dvd_left c' M) (Nat.dvd_trans (Nat.gcd_dvd_right c' M) (Nat.dvd_mul_right M _))
          have hg2 : Nat.gcd c' M ∣ Nat.gcd (2 ^ m * c1) M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right c' M)
          rw [h2mc1] at hg2
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero fun hz => by
            have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
        · have hle : M * (qx * u) ≤ (2 ^ m * c1) * u := by
            rw [← Nat.mul_assoc M qx u]; exact Nat.mul_le_mul_right u hMqx_le
          show M * x' = (2 ^ m * c1 - M * qx) * u + D
          rw [Nat.sub_mul, Nat.mul_assoc M qx u]; omega
    rcases hstretched with ⟨c', hc'_cop, heq'⟩
    have h2c'_cop : Nat.gcd (2 * c') M = 1 := Nat.Coprime.mul_left h2_cop_M hc'_cop
    rcases mod_inv_coprime_c3 (by omega : 2 ≤ M) h2c'_cop with ⟨t_pos, ht_pos, ht_lt, ht_cop, ht_mod⟩
    let target := if isPos then M - t_pos else t_pos
    have htarget_pos : 1 ≤ target := by dsimp only [target]; split <;> omega
    have htarget_lt : target < M := by dsimp only [target]; split <;> omega
    have htarget_cop : Nat.gcd target M = 1 := by
      dsimp only [target]; split
      · have hsub : M - (M - t_pos) = t_pos := by omega
        have hg1' : Nat.gcd (M - t_pos) M ∣ M - (M - t_pos) :=
          Nat.dvd_sub (Nat.gcd_dvd_right (M - t_pos) M) (Nat.gcd_dvd_left (M - t_pos) M)
        have hg1 : Nat.gcd (M - t_pos) M ∣ t_pos := by rw [hsub] at hg1'; exact hg1'
        have hg2 : Nat.gcd (M - t_pos) M ∣ Nat.gcd t_pos M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right _ _)
        rw [ht_cop] at hg2
        exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero fun hz => by
          have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
      · exact ht_cop
    have htarget_mod : (target * (2 * c')) % M = if isPos then M - 1 else 1 := by
      cases isPos
      · simp only [target, Bool.false_eq_true, ↓reduceIte]; exact ht_mod
      · simp only [target, ↓reduceIte]
        have hdiv := Nat.div_add_mod (t_pos * (2 * c')) M
        rw [ht_mod] at hdiv
        have h2c'_pos : 1 ≤ 2 * c' := by
          by_cases hz : 2 * c' = 0
          · rw [hz, Nat.mul_zero, Nat.zero_mod] at ht_mod; omega
          · omega
        have hq_lt : (t_pos * (2 * c')) / M < 2 * c' := by
          by_cases hge : 2 * c' ≤ (t_pos * (2 * c')) / M
          · have : M * (2 * c') ≤ M * ((t_pos * (2 * c')) / M) := Nat.mul_le_mul_left M hge; have := Nat.mul_lt_mul_of_pos_right ht_lt h2c'_pos; omega
          · omega
        have heq_neg : (M - t_pos) * (2 * c') = (2 * c' - 1 - (t_pos * (2 * c')) / M) * M + (M - 1) := by
          have h1' : (2 * c' - 1 - (t_pos * (2 * c')) / M) * M + ((t_pos * (2 * c')) / M) * M + M = (2 * c') * M := by
            calc (2 * c' - 1 - (t_pos * (2 * c')) / M) * M + ((t_pos * (2 * c')) / M) * M + M
                = (2 * c' - 1 - (t_pos * (2 * c')) / M + (t_pos * (2 * c')) / M) * M + 1 * M := by rw [← Nat.add_mul, Nat.one_mul]
              _ = (2 * c' - 1 + 1) * M := by rw [Nat.sub_add_cancel (by omega), ← Nat.add_mul]
              _ = (2 * c') * M := by rw [Nat.sub_add_cancel h2c'_pos]
          rw [Nat.mul_comm (2 * c') M, Nat.mul_comm ((t_pos * (2 * c')) / M) M] at h1'; rw [Nat.sub_mul]
          omega
        rw [heq_neg, Nat.mul_comm _ M, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    -- Choose `k_hi = min(B, (u + 3 * M * D) / (2 * D))` and 3 consecutive `k ≡ target (mod M)` ≤ `k_hi`!
    let k_hi := if u + 3 * M * D ≤ 2 * B * D then (u + 3 * M * D) / (2 * D) else B
    have hk_hi_le_B : k_hi ≤ B := by
      dsimp only [k_hi]; split
      · next hle => exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
          have : 2 * B * D = B * (2 * D) := by rw [Nat.mul_assoc, Nat.mul_comm B D, ← Nat.mul_assoc, Nat.mul_comm (2 * D) B]
          rw [Nat.mul_comm (2 * D) B]; omega)
      · exact Nat.le_refl B
    have hk_hi_ge_3M : 3 * M - 1 ≤ k_hi := by
      dsimp only [k_hi]; split
      · next hle =>
        have h1 : 6 * M * D ≤ u + 3 * M * D := by
          have h3 : 3 * M * D ≤ (B + 1) * D := Nat.mul_le_mul_right D h3M_le
          have hBD_le' : (B + 1) * D ≤ u := hBD_le
          have h6 : 6 * M * D = 3 * M * D + 3 * M * D := by rw [← Nat.add_mul, ← Nat.add_mul]
          omega
        have h2 : (3 * M) * (2 * D) ≤ u + 3 * M * D := by
          have : (3 * M) * (2 * D) = 6 * M * D := by
            calc (3 * M) * (2 * D) = 3 * (M * (2 * D)) := Nat.mul_assoc 3 M (2 * D)
              _ = 3 * (2 * (M * D)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]
              _ = 6 * (M * D) := by rw [← Nat.mul_assoc]
              _ = 6 * M * D := (Nat.mul_assoc 6 M D).symm
          omega
        have := (Nat.le_div_iff_mul_le (by omega)).mpr h2; omega
      · omega
    let diff := (k_hi % M + M - target) % M
    let k_top := k_hi - diff
    have hdiff_lt : diff < M := Nat.mod_lt _ (by omega)
    have hk_top_mod : k_top % M = target := by
      have hdiv := Nat.div_add_mod k_hi M
      have hkm_lt : k_hi % M < M := Nat.mod_lt _ (by omega)
      by_cases hge : target ≤ k_hi % M
      · have hdiff_eq : diff = k_hi % M - target := by
          have hlt : k_hi % M - target < M := by omega
          have heq : k_hi % M + M - target = (k_hi % M - target) + 1 * M := by omega
          change (k_hi % M + M - target) % M = k_hi % M - target
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        have hk_eq : k_top = target + (k_hi / M) * M := by rw [Nat.mul_comm (k_hi / M) M]; omega
        rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_lt]
      · have hdiff_eq : diff = k_hi % M + M - target := Nat.mod_eq_of_lt (by omega)
        have hkh_div_pos : 1 ≤ k_hi / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hk_eq : k_top = target + (k_hi / M - 1) * M := by
          have : (k_hi / M - 1) * M + M = (k_hi / M) * M := by
            calc (k_hi / M - 1) * M + M = (k_hi / M - 1) * M + 1 * M := by rw [Nat.one_mul]
              _ = ((k_hi / M - 1) + 1) * M := (Nat.add_mul _ _ _).symm
              _ = (k_hi / M) * M := by rw [Nat.sub_add_cancel hkh_div_pos]
          rw [Nat.mul_comm (k_hi / M) M] at this; omega
        rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_lt]
    have hk_base_pos : 1 ≤ k_top - 2 * M := by
      by_cases hz : k_top - 2 * M = 0
      · exfalso
        have hkt : k_top = 2 * M := by omega
        rw [hkt, Nat.mul_mod_left] at hk_top_mod; omega
      · omega
    let k_base := k_top - 2 * M
    have hk_base_mod : k_base % M = target := by
      have hkt : k_top = k_base + 2 * M := by omega
      rw [hkt, Nat.add_mul_mod_self_right] at hk_top_mod; exact hk_top_mod
    have hk_base_cop : Nat.gcd k_base M = 1 := by
      have hdiv := Nat.div_add_mod k_base M
      rw [hk_base_mod] at hdiv
      have hsub : k_base - M * (k_base / M) = target := by omega
      have hg1 : Nat.gcd k_base M ∣ target :=
        hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right M _))
      have hg2 : Nat.gcd k_base M ∣ Nat.gcd target M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right _ _)
      rw [htarget_cop] at hg2
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero fun hz => by
        have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
    rcases two_remaining_primes_of_M_gt1_c3 hq1 hq1_3 hq2 h12 hp h23 hM_gt1 with
      ⟨r1, r2, hr1, hr1_3, hr2, hr2_3, _, hr_iff⟩
    -- Pick a survivor `k ∈ {k_base, k_base + M, k_base + 2 * M}` coprime to `u`
    have hsurv : ∃ k, k_base ≤ k ∧ k ≤ k_top ∧ k % M = target ∧ Nat.gcd k u = 1 := by
      rcases pick_coprime_three_step_c3 hr1 hr1_3 hr2 hr2_3 hk_base_cop with h | h | h
      · exact ⟨k_base, Nat.le_refl _, by omega, hk_base_mod, (hr_iff k_base hk_base_cop).mpr h⟩
      · have hcop1 : Nat.gcd (k_base + M) M = 1 := by
          rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact hk_base_cop
        exact ⟨k_base + M, by omega, by omega, by rw [Nat.add_mod_right, hk_base_mod], (hr_iff _ hcop1).mpr h⟩
      · have hcop2 : Nat.gcd (k_base + 2 * M) M = 1 := by
          have : (k_base + 2 * M) % M = k_base % M := Nat.add_mul_mod_self_right k_base 2 M
          rw [Nat.gcd_comm, Nat.gcd_rec, this, ← Nat.gcd_rec, Nat.gcd_comm]; exact hk_base_cop
        exact ⟨k_base + 2 * M, by omega, by omega, by rw [Nat.add_mul_mod_self_right, hk_base_mod], (hr_iff _ hcop2).mpr h⟩
    rcases hsurv with ⟨k, hk_lo, hk_hi_k, hk_mod, hk_cop⟩
    have hst_k : IsStabilizer u k := hstab k (by omega) (by omega) hk_cop
    have hst_2k : IsStabilizer u ((2 * k) % u) := isStabilizer_mul (by omega) hst2 hst_k
    have h2k_lt_u : 2 * k < u := by omega
    -- Check `|2 * k * D - u| * (B + 1) ≤ 3 * M * u`!
    have h2k_ne_u : 2 * k * D ≠ u := fun h0 => by
      have : (2 * k * D) % 2 = 0 := by rw [Nat.mul_assoc, Nat.mul_mod_right]
      omega
    have h2k_mod_M : ((2 * k) * c') % M = if isPos then M - 1 else 1 := by
      rw [Nat.mul_comm 2 k, Nat.mul_assoc, Nat.mul_mod k (2 * c'), hk_mod, ← Nat.mod_eq_of_lt htarget_lt, ← Nat.mul_mod, htarget_mod]
    have hst_2k_direct : IsStabilizer u (2 * k) := by rw [← Nat.mod_eq_of_lt h2k_lt_u]; exact hst_2k
    have hupper : (B + 1) * (2 * k * D - u) ≤ 3 * M * u := by
      have h1 : 2 * k * D ≤ u + 3 * M * D := by
        have hk_le_khi : k ≤ k_hi := by omega
        dsimp only [k_hi] at hk_le_khi
        split at hk_le_khi
        · next hle =>
          have h2 : 2 * k * D ≤ ((u + 3 * M * D) / (2 * D)) * (2 * D) := by
            have : 2 * k * D = k * (2 * D) := by rw [Nat.mul_assoc, Nat.mul_comm k D, ← Nat.mul_assoc, Nat.mul_comm (2 * D) k]
            rw [this]; exact Nat.mul_le_mul_right (2 * D) hk_le_khi
          have h3 := Nat.div_mul_le_self (u + 3 * M * D) (2 * D); omega
        · next hgt =>
          have : 2 * k * D ≤ 2 * B * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hk_le_khi)
          omega
      have h2 : (B + 1) * (2 * k * D - u) ≤ (B + 1) * (3 * M * D) := Nat.mul_le_mul_left (B + 1) (by omega)
      have h3 : (B + 1) * (3 * M * D) = 3 * M * ((B + 1) * D) := by
        calc (B + 1) * (3 * M * D) = (3 * M) * ((B + 1) * D) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) (3 * M), Nat.mul_assoc]
          _ = 3 * M * ((B + 1) * D) := rfl
      have h4 : 3 * M * ((B + 1) * D) ≤ 3 * M * u := Nat.mul_le_mul_left (3 * M) hBD_le
      omega
    have hlower : (B + 1) * (u - 2 * k * D) ≤ 3 * M * u := by
      have hk_lo' : k_hi - diff - 2 * M ≤ k := hk_lo
      dsimp only [k_hi] at hk_lo'
      split at hk_lo'
      · next hle =>
        have hkh_hi : u + 3 * M * D < 2 * (((u + 3 * M * D) / (2 * D)) + 1) * D := by
          have hdiv := Nat.div_add_mod (u + 3 * M * D) (2 * D)
          have hmod := Nat.mod_lt (u + 3 * M * D) (by omega : 0 < 2 * D)
          have hrew : 2 * (((u + 3 * M * D) / (2 * D)) + 1) * D = (2 * D) * ((u + 3 * M * D) / (2 * D)) + 2 * D := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc 2 _ D, Nat.mul_comm _ D, ← Nat.mul_assoc 2 D]
          omega
        have hk_ge : ((u + 3 * M * D) / (2 * D)) + 1 ≤ k + 3 * M := by omega
        have h1 : u + 3 * M * D < 2 * (k + 3 * M) * D :=
          Nat.lt_of_lt_of_le hkh_hi (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hk_ge))
        have h2 : 2 * (k + 3 * M) * D = 2 * k * D + 6 * M * D := by
          rw [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc 2 3 M]
        have h3 : u - 2 * k * D ≤ 3 * M * D := by
          have h6 : 6 * M * D = 3 * M * D + 3 * M * D := by rw [← Nat.add_mul, ← Nat.add_mul]
          omega
        have h4 : (B + 1) * (u - 2 * k * D) ≤ (B + 1) * (3 * M * D) := Nat.mul_le_mul_left (B + 1) h3
        have h5 : (B + 1) * (3 * M * D) = 3 * M * ((B + 1) * D) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) (3 * M), Nat.mul_assoc]
        have h6 : 3 * M * ((B + 1) * D) ≤ 3 * M * u := Nat.mul_le_mul_left (3 * M) hBD_le
        omega
      · next hgt =>
        have hk_ge : B + 1 - 3 * M ≤ k := by omega
        have h1 : 2 * (B + 1 - 3 * M) * D ≤ 2 * k * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hk_ge)
        have h2 : (B + 1) * (u - 2 * k * D) ≤ (B + 1) * (u - 2 * (B + 1 - 3 * M) * D) :=
          Nat.mul_le_mul_left (B + 1) (by omega)
        -- Key algebraic identity: `(B + 1) * u - 2 * (B + 1) * (B + 1 - 3 * M) * D ≤ 3 * M * u`
        -- because `(B + 1 - 3 * M) * u ≤ (B + 1 - 3 * M) * (2 * (B + 1) * D)`!
        have hu_lt_2BD' : u < 2 * (B + 1) * D := hu_lt_2BD
        have hkey : (B + 1 - 3 * M) * u ≤ (B + 1 - 3 * M) * (2 * (B + 1) * D) :=
          Nat.mul_le_mul_left (B + 1 - 3 * M) (by omega)
        have hL : (B + 1 - 3 * M) * u + 3 * M * u = (B + 1) * u := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h3M_le]
        have hR : (B + 1 - 3 * M) * (2 * (B + 1) * D) = (B + 1) * (2 * (B + 1 - 3 * M) * D) := by
          calc (B + 1 - 3 * M) * (2 * (B + 1) * D)
              = (B + 1 - 3 * M) * ((B + 1) * (2 * D)) := by
                congr 1; rw [Nat.mul_comm 2 (B + 1), Nat.mul_assoc (B + 1) 2 D]
            _ = (B + 1) * ((B + 1 - 3 * M) * (2 * D)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (B + 1 - 3 * M) (B + 1), Nat.mul_assoc]
            _ = (B + 1) * (2 * (B + 1 - 3 * M) * D) := by
                congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (B + 1 - 3 * M) 2]
        have hsub : (B + 1) * (u - 2 * (B + 1 - 3 * M) * D) = (B + 1) * u - (B + 1) * (2 * (B + 1 - 3 * M) * D) :=
          Nat.mul_sub (B + 1) u _
        omega
    -- Finish by dispatching on `isPos` and `2 * k * D < u` vs `u < 2 * k * D`!
    cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq' h2k_mod_M
      by_cases hlt : 2 * k * D < u
      · rcases (neg_step_sub_c3 hu3 (by omega) hst_gs hst_2k_direct heq' (by omega) (by omega) h2k_mod_M).1 (by rw [Nat.one_mul]; exact hlt) with ⟨g, hsg, hga⟩
        refine ⟨g, hsg, h3u_le _ ?_⟩
        rw [hga, Nat.one_mul]
        have h1 : M * ((B + 1) * ((u - 2 * k * D) / M)) ≤ M * (3 * u) := by
          calc M * ((B + 1) * ((u - 2 * k * D) / M))
              = (B + 1) * (M * ((u - 2 * k * D) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
            _ ≤ (B + 1) * (u - 2 * k * D) := Nat.mul_le_mul_left (B + 1) (Nat.mul_div_le _ _)
            _ ≤ 3 * M * u := hlower
            _ = M * (3 * u) := by rw [Nat.mul_comm 3 M, Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      · have hgt : 1 * u < 2 * k * D := by rw [Nat.one_mul]; omega
        have hlt_Mu : 2 * k * D - 1 * u < M * u := by
          rw [Nat.one_mul]
          have : (B + 1) * (2 * k * D - u) < (B + 1) * (M * u) := by
            have : 3 * M * u < (B + 1) * (M * u) := by
              rw [Nat.mul_assoc 3 M u]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
            omega
          exact Nat.lt_of_mul_lt_mul_left this
        rcases (neg_step_sub_c3 hu3 (by omega) hst_gs hst_2k_direct heq' (by omega) (by omega) h2k_mod_M).2 hgt hlt_Mu with ⟨g1, hsg1, hg1⟩
        rw [Nat.one_mul] at hg1
        have hdn_pos : 1 ≤ (2 * k * D - u) / M := by
          by_cases hz : (2 * k * D - u) / M = 0
          · rw [hz, Nat.add_zero] at hg1; have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
          · exact Nat.pos_of_ne_zero hz
        have h3dn : (B + 1) * ((2 * k * D - u) / M) ≤ 3 * u := by
          have h1 : M * ((B + 1) * ((2 * k * D - u) / M)) ≤ M * (3 * u) := by
            calc M * ((B + 1) * ((2 * k * D - u) / M))
                = (B + 1) * (M * ((2 * k * D - u) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
              _ ≤ (B + 1) * (2 * k * D - u) := Nat.mul_le_mul_left (B + 1) (Nat.mul_div_le _ _)
              _ ≤ 3 * M * u := hupper
              _ = M * (3 * u) := by rw [Nat.mul_comm 3 M, Nat.mul_assoc]
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        exact hsolve3u _ g1 1 hdn_pos h3dn hsg1 (by rw [Nat.one_mul]; exact hg1)
    · simp only [↓reduceIte] at heq' h2k_mod_M
      by_cases hlt : 2 * k * D < u
      · rcases (pos_step_sub_c3 hu3 (by omega) hst_gs hst_2k_direct heq' (by omega) (by omega) h2k_mod_M).1 (by rw [Nat.one_mul]; exact hlt) with ⟨g1, hsg1, hg1⟩
        rw [Nat.one_mul] at hg1
        have hdn_pos : 1 ≤ (u - 2 * k * D) / M := by
          by_cases hz : (u - 2 * k * D) / M = 0
          · rw [hz, Nat.add_zero] at hg1; have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
          · exact Nat.pos_of_ne_zero hz
        have h3dn : (B + 1) * ((u - 2 * k * D) / M) ≤ 3 * u := by
          have h1 : M * ((B + 1) * ((u - 2 * k * D) / M)) ≤ M * (3 * u) := by
            calc M * ((B + 1) * ((u - 2 * k * D) / M))
                = (B + 1) * (M * ((u - 2 * k * D) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
              _ ≤ (B + 1) * (u - 2 * k * D) := Nat.mul_le_mul_left (B + 1) (Nat.mul_div_le _ _)
              _ ≤ 3 * M * u := hlower
              _ = M * (3 * u) := by rw [Nat.mul_comm 3 M, Nat.mul_assoc]
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        exact hsolve3u _ g1 1 hdn_pos h3dn hsg1 (by rw [Nat.one_mul]; exact hg1)
      · have hgt : 1 * u < 2 * k * D := by rw [Nat.one_mul]; omega
        have hlt_Mu : 2 * k * D - 1 * u < M * u := by
          rw [Nat.one_mul]
          have : (B + 1) * (2 * k * D - u) < (B + 1) * (M * u) := by
            have : 3 * M * u < (B + 1) * (M * u) := by
              rw [Nat.mul_assoc 3 M u]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
            omega
          exact Nat.lt_of_mul_lt_mul_left this
        rcases (pos_step_sub_c3 hu3 (by omega) hst_gs hst_2k_direct heq' (by omega) (by omega) h2k_mod_M).2 hgt hlt_Mu with ⟨g, hsg, hga⟩
        refine ⟨g, hsg, h3u_le _ ?_⟩
        rw [hga, Nat.one_mul]
        have h1 : M * ((B + 1) * ((2 * k * D - u) / M)) ≤ M * (3 * u) := by
          calc M * ((B + 1) * ((2 * k * D - u) / M))
              = (B + 1) * (M * ((2 * k * D - u) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
            _ ≤ (B + 1) * (2 * k * D - u) := Nat.mul_le_mul_left (B + 1) (Nat.mul_div_le _ _)
            _ ≤ 3 * M * u := hupper
            _ = M * (3 * u) := by rw [Nat.mul_comm 3 M, Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
  -- Helper for `B + 1 < 3 * M` (works identically for BOTH Pos and Neg!)
  have h_large_M : ∀ (isPos : Bool) (v1' v2' v3' c1 d1 : Nat),
      let M := q1 ^ v1' * q2 ^ v2' * p ^ v3'
      1 < M → M ≤ B → B + 1 < 3 * M → Nat.gcd c1 M = 1 →
      1 ≤ d1 → (B + 1) * d1 ≤ u →
      (if isPos then M * x = c1 * u + d1 else M * x + d1 = c1 * u) →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro isPos v1' v2' v3' c1 d1 M hM_gt1 hM_le_B hB_lt_3M hc1_cop hd1_pos hBd1 heq1
    have hM_odd : M % 2 = 1 := by
      dsimp only [M]; rw [Nat.mul_mod (q1 ^ v1' * q2 ^ v2'), Nat.mul_mod (q1 ^ v1'), h_pow_odd q1 v1' hq1o, h_pow_odd q2 v2' hq2o, h_pow_odd p v3' hpo]
    have hM_ge3 : 3 ≤ M := h_M_ge3 hM_gt1
    rcases mod_inv_coprime_c3 (by omega : 2 ≤ M) hc1_cop with ⟨h1, hh1_pos, hh1_lt, hh1_cop, hh1c⟩
    let h_neg0 := M - h1
    have hhn0_pos : 1 ≤ h_neg0 := by omega
    have hhn0_lt : h_neg0 < M := by omega
    have hhn0_cop : Nat.gcd h_neg0 M = 1 := by
      have hsub : M - h_neg0 = h1 := by omega
      have hg1 : Nat.gcd h_neg0 M ∣ h1 := hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hg2 : Nat.gcd h_neg0 M ∣ Nat.gcd h1 M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right _ _)
      rw [hh1_cop] at hg2
      exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero fun hz => by
        have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
    have hhn0_mod : (h_neg0 * c1) % M = M - 1 := by
      have hdiv := Nat.div_add_mod (h1 * c1) M
      rw [hh1c] at hdiv
      have hc1_pos : 1 ≤ c1 := by
        by_cases hz : c1 = 0
        · rw [hz, Nat.mul_zero, Nat.zero_mod] at hh1c; omega
        · omega
      have hq_lt : (h1 * c1) / M < c1 := by
        by_cases hge : c1 ≤ (h1 * c1) / M
        · have : M * c1 ≤ M * ((h1 * c1) / M) := Nat.mul_le_mul_left M hge; have := Nat.mul_lt_mul_of_pos_right hh1_lt hc1_pos; omega
        · omega
      have heq_neg : h_neg0 * c1 = (c1 - 1 - (h1 * c1) / M) * M + (M - 1) := by
        have h1' : (c1 - 1 - (h1 * c1) / M) * M + ((h1 * c1) / M) * M + M = c1 * M := by
          calc (c1 - 1 - (h1 * c1) / M) * M + ((h1 * c1) / M) * M + M
              = (c1 - 1 - (h1 * c1) / M + (h1 * c1) / M) * M + 1 * M := by rw [← Nat.add_mul, Nat.one_mul]
            _ = (c1 - 1 + 1) * M := by rw [Nat.sub_add_cancel (by omega), ← Nat.add_mul]
            _ = c1 * M := by rw [Nat.sub_add_cancel hc1_pos]
        show (M - h1) * c1 = _
        rw [Nat.mul_comm c1 M, Nat.mul_comm ((h1 * c1) / M) M] at h1'; rw [Nat.sub_mul]
        omega
      rw [heq_neg, Nat.mul_comm _ M, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    -- Sub-helpers: win from any `k ≤ B` coprime to `u` with `(k * c1) % M = M - t` or `t` (`t ∈ {1, 2}`)
    have hwin_sub1 : ∀ k, 1 ≤ k → k ≤ B → Nat.gcd k u = 1 →
        (k * c1) % M = (if isPos then M - 1 else 1) →
        ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
      intro k hk1 hkB hk_cop hk_mod
      have hst_k : IsStabilizer u k := hstab k hk1 hkB hk_cop
      have hkd_lt : k * d1 < u := by
        have : k * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 hkB
        have : B * d1 + d1 = (B + 1) * d1 := by rw [Nat.add_mul, Nat.one_mul]
        omega
      cases isPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq1 hk_mod
        rcases (neg_step_sub_c3 hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod).1 (by rw [Nat.one_mul]; exact hkd_lt) with ⟨g, hsg, hga⟩
        refine ⟨g, hsg, h3u_le _ ?_⟩
        rw [hga, Nat.one_mul]
        have h1 : M * ((B + 1) * ((u - k * d1) / M)) ≤ M * (3 * u) := by
          calc M * ((B + 1) * ((u - k * d1) / M))
              = (B + 1) * (M * ((u - k * d1) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
            _ ≤ (B + 1) * u := Nat.mul_le_mul_left (B + 1) (Nat.le_trans (Nat.mul_div_le _ _) (by omega))
            _ ≤ (3 * M) * u := Nat.mul_le_mul_right u (by omega)
            _ = M * (3 * u) := by rw [Nat.mul_comm 3 M, Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      · simp only [↓reduceIte] at heq1 hk_mod
        rcases (pos_step_sub_c3 hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod).1 (by rw [Nat.one_mul]; exact hkd_lt) with ⟨g1, hsg1, hg1⟩
        rw [Nat.one_mul] at hg1
        have hdn_pos : 1 ≤ (u - k * d1) / M := by
          by_cases hz : (u - k * d1) / M = 0
          · rw [hz, Nat.add_zero] at hg1; have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
          · exact Nat.pos_of_ne_zero hz
        have h3dn : (B + 1) * ((u - k * d1) / M) ≤ 3 * u := by
          have h1 : M * ((B + 1) * ((u - k * d1) / M)) ≤ M * (3 * u) := by
            calc M * ((B + 1) * ((u - k * d1) / M))
                = (B + 1) * (M * ((u - k * d1) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
              _ ≤ (B + 1) * u := Nat.mul_le_mul_left (B + 1) (Nat.le_trans (Nat.mul_div_le _ _) (by omega))
              _ ≤ (3 * M) * u := Nat.mul_le_mul_right u (by omega)
              _ = M * (3 * u) := by rw [Nat.mul_comm 3 M, Nat.mul_assoc]
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        exact hsolve3u _ g1 1 hdn_pos h3dn hsg1 (by rw [Nat.one_mul]; exact hg1)
    have hwin_add1 : ∀ k, 1 ≤ k → k ≤ B → Nat.gcd k u = 1 →
        (k * c1) % M = (if isPos then 1 else M - 1) →
        B + 1 + k ≤ 3 * M →
        ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
      intro k hk1 hkB hk_cop hk_mod hsum_le
      have hst_k : IsStabilizer u k := hstab k hk1 hkB hk_cop
      have hkd_lt : k * d1 < u := by
        have : k * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 hkB
        have : B * d1 + d1 = (B + 1) * d1 := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hlt_Mu : 1 * u + k * d1 < M * u := by
        rw [Nat.one_mul]; have : 3 * u ≤ M * u := Nat.mul_le_mul_right u hM_ge3; omega
      have hbound : (B + 1) * ((u + k * d1) / M) ≤ 3 * u := by
        have h1 : M * ((B + 1) * ((u + k * d1) / M)) ≤ M * (3 * u) := by
          calc M * ((B + 1) * ((u + k * d1) / M))
              = (B + 1) * (M * ((u + k * d1) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
            _ ≤ (B + 1) * (u + k * d1) := Nat.mul_le_mul_left (B + 1) (Nat.mul_div_le _ _)
            _ = (B + 1) * u + k * ((B + 1) * d1) := by
                rw [Nat.mul_add, ← Nat.mul_assoc (B + 1) k d1, Nat.mul_comm (B + 1) k, Nat.mul_assoc k (B + 1) d1]
            _ ≤ (B + 1) * u + k * u := by have := Nat.mul_le_mul_left k hBd1; omega
            _ = (B + 1 + k) * u := (Nat.add_mul _ _ _).symm
            _ ≤ (3 * M) * u := Nat.mul_le_mul_right u hsum_le
            _ = M * (3 * u) := by rw [Nat.mul_comm 3 M, Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      cases isPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq1 hk_mod
        rcases neg_step_add_c3 hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod hlt_Mu with ⟨g1, hsg1, hg1⟩
        rw [Nat.one_mul] at hg1
        have hdn_pos : 1 ≤ (u + k * d1) / M := by
          by_cases hz : (u + k * d1) / M = 0
          · rw [hz, Nat.add_zero] at hg1; have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
          · exact Nat.pos_of_ne_zero hz
        exact hsolve3u _ g1 1 hdn_pos hbound hsg1 (by rw [Nat.one_mul]; exact hg1)
      · simp only [↓reduceIte] at heq1 hk_mod
        rcases pos_step_add_c3 hu3 (by omega) hst_h0 hst_k heq1 hd1_pos (by omega) (by omega) hk_mod hlt_Mu with ⟨g, hsg, hga⟩
        rw [Nat.one_mul] at hga
        exact ⟨g, hsg, h3u_le _ (by rw [hga]; exact hbound)⟩
    -- Let `a0` be the "sub1" base (`h_neg0` if Pos, `h1` if Neg), `b0 = M - a0` be the "add1" base!
    let a0 := if isPos then h_neg0 else h1
    let b0 := if isPos then h1 else h_neg0
    have hab_sum : a0 + b0 = M := by dsimp only [a0, b0]; split <;> omega
    have ha0_pos : 1 ≤ a0 := by dsimp only [a0]; split <;> omega
    have hb0_pos : 1 ≤ b0 := by dsimp only [b0]; split <;> omega
    have ha0_cop : Nat.gcd a0 M = 1 := by dsimp only [a0]; split <;> assumption
    have hb0_cop : Nat.gcd b0 M = 1 := by dsimp only [b0]; split <;> assumption
    have ha0_mod : (a0 * c1) % M = (if isPos then M - 1 else 1) := by
      cases isPos <;> simp only [a0, Bool.false_eq_true, ↓reduceIte] <;> assumption
    have hb0_mod : (b0 * c1) % M = (if isPos then 1 else M - 1) := by
      cases isPos <;> simp only [b0, Bool.false_eq_true, ↓reduceIte] <;> assumption
    rcases two_remaining_primes_of_M_gt1_c3 hq1 hq1_3 hq2 h12 hp h23 hM_gt1 with
      ⟨r1, r2, hr1, hr1_3, hr2, hr2_3, hr_ne, hr_iff⟩
    -- Helper: if `k` coprime to `M`, `k % r = 0` ⇒ `r ∤ M`
    have hr_not_dvd_M : ∀ k r, IsPrime r → Nat.gcd k M = 1 → k % r = 0 → M % r ≠ 0 := by
      intro k r hr hkM hk0 hM0
      have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hk0) (Nat.dvd_of_mod_eq_zero hM0)
      rw [hkM] at hd; have := Nat.le_of_dvd (by omega) hd; have := hr.1; omega
    -- Try `a0`
    by_cases ha0_u : Nat.gcd a0 u = 1
    · exact hwin_sub1 a0 ha0_pos (by omega) ha0_u ha0_mod
    · -- Try `a0 + M` (if `≤ B`)
      by_cases ha1_ok : a0 + M ≤ B ∧ Nat.gcd (a0 + M) u = 1
      · exact hwin_sub1 (a0 + M) (by omega) ha1_ok.1 ha1_ok.2
          (by rw [Nat.add_mul, Nat.mul_comm M c1, Nat.add_mul_mod_self_right, ha0_mod])
      · -- Try `a0 + 2 * M` (if `≤ B`)
        by_cases ha2_ok : a0 + 2 * M ≤ B ∧ Nat.gcd (a0 + 2 * M) u = 1
        · exact hwin_sub1 (a0 + 2 * M) (by omega) ha2_ok.1 ha2_ok.2
            (by rw [Nat.add_mul, Nat.mul_assoc 2 M c1, Nat.mul_comm 2 (M * c1), Nat.mul_assoc M c1 2,
                    Nat.mul_comm M (c1 * 2), Nat.add_mul_mod_self_right, ha0_mod])
        · -- Since `{a0, a0 + M, a0 + 2 * M}` ALWAYS has a coprime survivor, we MUST have `a0 + 2 * M > B`!
          have ha2_gt_B : B < a0 + 2 * M := by
            by_cases hle : a0 + 2 * M ≤ B
            · exfalso
              rcases pick_coprime_three_step_c3 hr1 hr1_3 hr2 hr2_3 ha0_cop with h | h | h
              · exact ha0_u ((hr_iff a0 ha0_cop).mpr h)
              · have hcop1 : Nat.gcd (a0 + M) M = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha0_cop
                exact ha1_ok ⟨by omega, (hr_iff _ hcop1).mpr h⟩
              · have hcop2 : Nat.gcd (a0 + 2 * M) M = 1 := by
                  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mul_mod_self_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha0_cop
                exact ha2_ok ⟨hle, (hr_iff _ hcop2).mpr h⟩
            · omega
          -- Hence `B + 1 + b0 ≤ 3 * M`! So try `b0`!
          by_cases hb0_u : Nat.gcd b0 u = 1
          · exact hwin_add1 b0 hb0_pos (by omega) hb0_u hb0_mod (by omega)
          · -- Both `a0` and `b0` fail coprimality to `{r1, r2}`!
            -- Since `a0 + b0 = M` and `gcd a0 M = 1`, `a0` and `b0` cannot share `r1` or `r2`!
            have hnot_both : ∀ r, IsPrime r → a0 % r = 0 → b0 % r = 0 → False := by
              intro r hr ha0r hb0r
              have hMr : M % r = 0 := by rw [← hab_sum, Nat.add_mod, ha0r, hb0r]; simp
              exact hr_not_dvd_M a0 r hr ha0_cop ha0r hMr
            have hdisj : (a0 % r1 = 0 ∧ b0 % r2 = 0) ∨ (a0 % r2 = 0 ∧ b0 % r1 = 0) := by
              have ha0_f : ¬ (a0 % r1 ≠ 0 ∧ a0 % r2 ≠ 0) := fun h => ha0_u ((hr_iff a0 ha0_cop).mpr h)
              have hb0_f : ¬ (b0 % r1 ≠ 0 ∧ b0 % r2 ≠ 0) := fun h => hb0_u ((hr_iff b0 hb0_cop).mpr h)
              by_cases h1 : a0 % r1 = 0
              · have hb1 : b0 % r1 ≠ 0 := fun h => hnot_both r1 hr1 h1 h
                have hb2 : b0 % r2 = 0 := by
                  by_cases h2 : b0 % r2 = 0
                  · exact h2
                  · exact absurd ⟨hb1, h2⟩ hb0_f
                exact Or.inl ⟨h1, hb2⟩
              · have ha2 : a0 % r2 = 0 := by
                  by_cases h2 : a0 % r2 = 0
                  · exact h2
                  · exact absurd ⟨h1, h2⟩ ha0_f
                have hb2 : b0 % r2 ≠ 0 := fun h => hnot_both r2 hr2 ha2 h
                have hb1 : b0 % r1 = 0 := by
                  by_cases h1' : b0 % r1 = 0
                  · exact h1'
                  · exact absurd ⟨h1', hb2⟩ hb0_f
                exact Or.inr ⟨ha2, hb1⟩
            -- Notice `a0 + M` is ALSO guaranteed coprime to both `r1, r2`! So `a0 + M > B`!
            have ha1_cop_u : Nat.gcd (a0 + M) u = 1 := by
              have hcop1 : Nat.gcd (a0 + M) M = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha0_cop
              apply (hr_iff (a0 + M) hcop1).mpr
              have hchk : ∀ r r', IsPrime r → 3 ≤ r → IsPrime r' → 3 ≤ r' → a0 % r = 0 → b0 % r' = 0 →
                  (a0 + M) % r ≠ 0 ∧ (a0 + M) % r' ≠ 0 := by
                intro r r' hr hr3 hr' hr'3 har hbr'
                refine ⟨fun h0 => ?_, fun h0 => ?_⟩
                · rw [Nat.add_mod, har, Nat.zero_add, Nat.mod_mod] at h0
                  exact hr_not_dvd_M a0 r hr ha0_cop har h0
                · have heq2 : (a0 + M) + b0 = 2 * M := by omega
                  have h2M : (2 * M) % r' = 0 := by rw [← heq2, Nat.add_mod, h0, hbr']; simp
                  have h2r' : Nat.gcd r' 2 = 1 := by
                    rcases hr'.2 (Nat.gcd r' 2) (Nat.gcd_dvd_left r' 2) with h | h
                    · exact h
                    · exfalso; have := Nat.le_of_dvd (by omega) (h ▸ Nat.gcd_dvd_right r' 2); omega
                  exact hr_not_dvd_M b0 r' hr' hb0_cop hbr' (Nat.mod_eq_zero_of_dvd (dvd_of_dvd_mul_left_c3 h2r' (Nat.dvd_of_mod_eq_zero h2M)))
              rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hchk r1 r2 hr1 hr1_3 hr2 hr2_3 h1 h2
              · exact (hchk r2 r1 hr2 hr2_3 hr1 hr1_3 h1 h2).symm
            have ha1_gt_B : B < a0 + M := by
              by_cases hle : a0 + M ≤ B
              · exact absurd ⟨hle, ha1_cop_u⟩ ha1_ok
              · omega
            -- Symmetrically, `b0 + M` is guaranteed coprime to `u`!
            have hb1_cop_u : Nat.gcd (b0 + M) u = 1 := by
              have hcop1 : Nat.gcd (b0 + M) M = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact hb0_cop
              apply (hr_iff (b0 + M) hcop1).mpr
              have hchk : ∀ r r', IsPrime r → 3 ≤ r → IsPrime r' → 3 ≤ r' → a0 % r = 0 → b0 % r' = 0 →
                  (b0 + M) % r ≠ 0 ∧ (b0 + M) % r' ≠ 0 := by
                intro r r' hr hr3 hr' hr'3 har hbr'
                refine ⟨fun h0 => ?_, fun h0 => ?_⟩
                · have heq2 : (b0 + M) + a0 = 2 * M := by omega
                  have h2M : (2 * M) % r = 0 := by rw [← heq2, Nat.add_mod, h0, har]; simp
                  have h2r : Nat.gcd r 2 = 1 := by
                    rcases hr.2 (Nat.gcd r 2) (Nat.gcd_dvd_left r 2) with h | h
                    · exact h
                    · exfalso; have := Nat.le_of_dvd (by omega) (h ▸ Nat.gcd_dvd_right r 2); omega
                  exact hr_not_dvd_M a0 r hr ha0_cop har (Nat.mod_eq_zero_of_dvd (dvd_of_dvd_mul_left_c3 h2r (Nat.dvd_of_mod_eq_zero h2M)))
                · rw [Nat.add_mod, hbr', Nat.zero_add, Nat.mod_mod] at h0
                  exact hr_not_dvd_M b0 r' hr' hb0_cop hbr' h0
              rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hchk r1 r2 hr1 hr1_3 hr2 hr2_3 h1 h2
              · exact (hchk r2 r1 hr2 hr2_3 hr1 hr1_3 h1 h2).symm
            -- If `b0 + M ≤ B`, win via `hwin_add1` (since `a0 + M > B` ⇒ `B + 1 + (b0 + M) ≤ 3 * M`!)
            by_cases hb1_le_B : b0 + M ≤ B
            · exact hwin_add1 (b0 + M) (by omega) hb1_le_B hb1_cop_u
                (by rw [Nat.add_mul, Nat.mul_comm M c1, Nat.add_mul_mod_self_right, hb0_mod]) (by omega)
            · -- Both `a0 + M > B` and `b0 + M > B` ⇒ `2 * (B + 1) ≤ 3 * M`!
              -- Use `|a0 - b0|` (100% coprime to `u` and `M`, `< M ≤ B`, with `t = 2`)!
              have h2Bp1_le_3M : 2 * (B + 1) ≤ 3 * M := by omega
              have hne_ab : a0 ≠ b0 := by omega
              have h2_cop_M : Nat.gcd 2 M = 1 := by
                have hd := Nat.gcd_dvd_left 2 M; have hM' := Nat.gcd_dvd_right 2 M
                have hle := Nat.le_of_dvd (by omega) hd
                have hpos : 1 ≤ Nat.gcd 2 M := Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).1; omega
                by_cases h2 : Nat.gcd 2 M = 2
                · rw [h2] at hM'; rcases hM' with ⟨k, hk⟩; omega
                · omega
              by_cases ha_gt_b : b0 < a0
              · let k := a0 - b0
                have hk_pos : 1 ≤ k := by omega
                have hk_lt_M : k < M := by omega
                have hk_cop_M : Nat.gcd k M = 1 := by
                  have h2a : k + M = 2 * a0 := by omega
                  have h2a_cop : Nat.gcd (2 * a0) M = 1 := Nat.Coprime.mul_left h2_cop_M ha0_cop
                  have hg1 : Nat.gcd k M ∣ 2 * a0 := h2a ▸ Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
                  have hg2 : Nat.gcd k M ∣ Nat.gcd (2 * a0) M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right _ _)
                  rw [h2a_cop] at hg2
                  exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero fun hz => by
                    have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
                have hk_cop_u : Nat.gcd k u = 1 := by
                  apply (hr_iff k hk_cop_M).mpr
                  have hchk : ∀ r r', IsPrime r → IsPrime r' → a0 % r = 0 → b0 % r' = 0 → k % r ≠ 0 ∧ k % r' ≠ 0 := by
                    intro r r' hr hr' har hbr'
                    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
                    · have : b0 % r = 0 := by
                        have hsum : k + b0 = a0 := by omega
                        rw [← hsum, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod] at har; exact har
                      exact hnot_both r hr har this
                    · have : a0 % r' = 0 := by
                        have hsum : k + b0 = a0 := by omega
                        rw [← hsum, Nat.add_mod, h0, hbr']; simp
                      exact hnot_both r' hr' this hbr'
                  rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact hchk r1 r2 hr1 hr2 h1 h2
                  · exact (hchk r2 r1 hr2 hr1 h1 h2).symm
                have hst_k : IsStabilizer u k := hstab k hk_pos (by omega) hk_cop_u
                have hkd_lt : k * d1 < 2 * u := by
                  have : k * d1 ≤ (B + 1) * d1 := Nat.mul_le_mul_right d1 (by omega); omega
                have hk_mod : (k * c1) % M = if isPos then M - 2 else 2 := by
                  have h2a : k + M = 2 * a0 := by omega
                  have hmul : (k * c1) % M = (2 * (a0 * c1)) % M := by
                    have h1 : k * c1 + M * c1 = 2 * (a0 * c1) := by rw [← Nat.add_mul, h2a, Nat.mul_assoc]
                    rw [← h1, Nat.mul_comm M c1, Nat.add_mul_mod_self_right]
                  rw [hmul, Nat.mul_mod, ha0_mod]
                  cases isPos
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [Nat.mod_eq_of_lt (by omega : 2 < M), Nat.mul_one]
                    exact Nat.mod_eq_of_lt (by omega)
                  · simp only [↓reduceIte]
                    rw [Nat.mod_eq_of_lt (by omega : 2 < M)]
                    have hrew : 2 * (M - 1) = (M - 2) + 1 * M := by omega
                    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                cases isPos
                · simp only [Bool.false_eq_true, ↓reduceIte] at heq1 hk_mod
                  rcases (neg_step_sub_c3 hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod).1 hkd_lt with ⟨g, hsg, hga⟩
                  refine ⟨g, hsg, h3u_le _ ?_⟩
                  rw [hga]
                  have h1 : M * ((B + 1) * ((2 * u - k * d1) / M)) ≤ M * (3 * u) := by
                    calc M * ((B + 1) * ((2 * u - k * d1) / M))
                        = (B + 1) * (M * ((2 * u - k * d1) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
                      _ ≤ (B + 1) * (2 * u) := Nat.mul_le_mul_left (B + 1) (Nat.le_trans (Nat.mul_div_le _ _) (by omega))
                      _ = (2 * (B + 1)) * u := by rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 2]
                      _ ≤ (3 * M) * u := Nat.mul_le_mul_right u h2Bp1_le_3M
                      _ = M * (3 * u) := by rw [Nat.mul_comm 3 M, Nat.mul_assoc]
                  exact Nat.le_of_mul_le_mul_left h1 (by omega)
                · simp only [↓reduceIte] at heq1 hk_mod
                  rcases (pos_step_sub_c3 hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod).1 hkd_lt with ⟨g1, hsg1, hg1⟩
                  have hdn_pos : 1 ≤ (2 * u - k * d1) / M := by
                    by_cases hz : (2 * u - k * d1) / M = 0
                    · rw [hz, Nat.add_zero, Nat.one_mul] at hg1; have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
                    · exact Nat.pos_of_ne_zero hz
                  have h3dn : (B + 1) * ((2 * u - k * d1) / M) ≤ 3 * u := by
                    have h1 : M * ((B + 1) * ((2 * u - k * d1) / M)) ≤ M * (3 * u) := by
                      calc M * ((B + 1) * ((2 * u - k * d1) / M))
                          = (B + 1) * (M * ((2 * u - k * d1) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
                        _ ≤ (B + 1) * (2 * u) := Nat.mul_le_mul_left (B + 1) (Nat.le_trans (Nat.mul_div_le _ _) (by omega))
                        _ = (2 * (B + 1)) * u := by rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 2]
                        _ ≤ (3 * M) * u := Nat.mul_le_mul_right u h2Bp1_le_3M
                        _ = M * (3 * u) := by rw [Nat.mul_comm 3 M, Nat.mul_assoc]
                    exact Nat.le_of_mul_le_mul_left h1 (by omega)
                  exact hsolve3u _ g1 1 hdn_pos h3dn hsg1 hg1
              · let k := b0 - a0
                have hk_pos : 1 ≤ k := by omega
                have hk_lt_M : k < M := by omega
                have hk_cop_M : Nat.gcd k M = 1 := by
                  have h2b : k + M = 2 * b0 := by omega
                  have h2b_cop : Nat.gcd (2 * b0) M = 1 := Nat.Coprime.mul_left h2_cop_M hb0_cop
                  have hg1 : Nat.gcd k M ∣ 2 * b0 := h2b ▸ Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
                  have hg2 : Nat.gcd k M ∣ Nat.gcd (2 * b0) M := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right _ _)
                  rw [h2b_cop] at hg2
                  exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero fun hz => by
                    have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
                have hk_cop_u : Nat.gcd k u = 1 := by
                  apply (hr_iff k hk_cop_M).mpr
                  have hchk : ∀ r r', IsPrime r → IsPrime r' → a0 % r = 0 → b0 % r' = 0 → k % r ≠ 0 ∧ k % r' ≠ 0 := by
                    intro r r' hr hr' har hbr'
                    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
                    · have : b0 % r = 0 := by
                        have hsum : k + a0 = b0 := by omega
                        rw [← hsum, Nat.add_mod, h0, har]; simp
                      exact hnot_both r hr har this
                    · have : a0 % r' = 0 := by
                        have hsum : k + a0 = b0 := by omega
                        rw [← hsum, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod] at hbr'; exact hbr'
                      exact hnot_both r' hr' this hbr'
                  rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact hchk r1 r2 hr1 hr2 h1 h2
                  · exact (hchk r2 r1 hr2 hr1 h1 h2).symm
                have hst_k : IsStabilizer u k := hstab k hk_pos (by omega) hk_cop_u
                have h2B_k : 2 * (B + 1) + k ≤ 3 * M := by omega
                have hlt_Mu : 2 * u + k * d1 < M * u := by
                  have hkd : k * d1 < u := by
                    have : k * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 (by omega)
                    have : B * d1 + d1 = (B + 1) * d1 := by rw [Nat.add_mul, Nat.one_mul]
                    omega
                  have : 3 * u ≤ M * u := Nat.mul_le_mul_right u hM_ge3; omega
                have hbound : (B + 1) * ((2 * u + k * d1) / M) ≤ 3 * u := by
                  have h1 : M * ((B + 1) * ((2 * u + k * d1) / M)) ≤ M * (3 * u) := by
                    calc M * ((B + 1) * ((2 * u + k * d1) / M))
                        = (B + 1) * (M * ((2 * u + k * d1) / M)) := by rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
                      _ ≤ (B + 1) * (2 * u + k * d1) := Nat.mul_le_mul_left (B + 1) (Nat.mul_div_le _ _)
                      _ = (2 * (B + 1)) * u + k * ((B + 1) * d1) := by
                          rw [Nat.mul_add, ← Nat.mul_assoc (B + 1) 2 u, Nat.mul_comm (B + 1) 2,
                              ← Nat.mul_assoc (B + 1) k d1, Nat.mul_comm (B + 1) k, Nat.mul_assoc k (B + 1) d1]
                      _ ≤ (2 * (B + 1)) * u + k * u := by have := Nat.mul_le_mul_left k hBd1; omega
                      _ = (2 * (B + 1) + k) * u := (Nat.add_mul _ _ _).symm
                      _ ≤ (3 * M) * u := Nat.mul_le_mul_right u h2B_k
                      _ = M * (3 * u) := by rw [Nat.mul_comm 3 M, Nat.mul_assoc]
                  exact Nat.le_of_mul_le_mul_left h1 (by omega)
                have hk_mod : (k * c1) % M = if isPos then 2 else M - 2 := by
                  have h2b : k + M = 2 * b0 := by omega
                  have hmul : (k * c1) % M = (2 * (b0 * c1)) % M := by
                    have h1 : k * c1 + M * c1 = 2 * (b0 * c1) := by rw [← Nat.add_mul, h2b, Nat.mul_assoc]
                    rw [← h1, Nat.mul_comm M c1, Nat.add_mul_mod_self_right]
                  rw [hmul, Nat.mul_mod, hb0_mod]
                  cases isPos
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [Nat.mod_eq_of_lt (by omega : 2 < M)]
                    have hrew : 2 * (M - 1) = (M - 2) + 1 * M := by omega
                    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  · simp only [↓reduceIte]
                    rw [Nat.mod_eq_of_lt (by omega : 2 < M), Nat.mul_one]
                    exact Nat.mod_eq_of_lt (by omega)
                cases isPos
                · simp only [Bool.false_eq_true, ↓reduceIte] at heq1 hk_mod
                  rcases neg_step_add_c3 hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod hlt_Mu with ⟨g1, hsg1, hg1⟩
                  have hdn_pos : 1 ≤ (2 * u + k * d1) / M := by
                    by_cases hz : (2 * u + k * d1) / M = 0
                    · rw [hz, Nat.add_zero, Nat.one_mul] at hg1; have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
                    · exact Nat.pos_of_ne_zero hz
                  exact hsolve3u _ g1 1 hdn_pos hbound hsg1 hg1
                · simp only [↓reduceIte] at heq1 hk_mod
                  rcases pos_step_add_c3 hu3 (by omega) hst_h0 hst_k heq1 hd1_pos (by omega) (by omega) hk_mod hlt_Mu with ⟨g, hsg, hga⟩
                  exact ⟨g, hsg, h3u_le _ (by rw [hga]; exact hbound)⟩
  -- Step 3: Dispatch on Positive vs Negative branch from Dirichlet pigeonhole!
  rcases hdiff with hpos_dir | hneg_dir
  · let d0 := (h * a) % u
    have hd0_pos : 1 ≤ d0 := Nat.pos_of_ne_zero hha_ne0
    have hM0x_mod : ((q1 ^ v1 * q2 ^ v2 * p ^ v3) * x) % u = d0 := by
      change ((q1 ^ v1 * q2 ^ v2 * p ^ v3) * ((h0 * a) % u)) % u = (h * a) % u
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← hh_eq]
    let c0 := ((q1 ^ v1 * q2 ^ v2 * p ^ v3) * x) / u
    have heq0 : (q1 ^ v1 * q2 ^ v2 * p ^ v3) * x = c0 * u + d0 := by
      have hdiv := Nat.div_add_mod ((q1 ^ v1 * q2 ^ v2 * p ^ v3) * x) u
      rw [hM0x_mod, Nat.mul_comm u c0] at hdiv; exact hdiv.symm
    rcases h_reduce_q q1 hq1_3 v1 c0 with ⟨v1', c_m1, hv1'_le, hc0_m1, hv1'_or⟩
    rcases h_reduce_q q2 (by omega) v2 c_m1 with ⟨v2', c_m2, hv2'_le, hcm1_m2, hv2'_or⟩
    rcases h_reduce_q p (by omega) v3 c_m2 with ⟨v3', c1, hv3'_le, hcm2_c1, hv3'_or⟩
    let M := q1 ^ v1' * q2 ^ v2' * p ^ v3'
    let G := q1 ^ (v1 - v1') * q2 ^ (v2 - v2') * p ^ (v3 - v3')
    have hG_pos : 1 ≤ G := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
    have hM0_eq : q1 ^ v1 * q2 ^ v2 * p ^ v3 = G * M := by
      have h1 : q1 ^ v1 = q1 ^ (v1 - v1') * q1 ^ v1' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv1'_le]
      have h2 : q2 ^ v2 = q2 ^ (v2 - v2') * q2 ^ v2' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv2'_le]
      have h3 : p ^ v3 = p ^ (v3 - v3') * p ^ v3' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv3'_le]
      have h12' : q1 ^ v1 * q2 ^ v2 = (q1 ^ (v1 - v1') * q2 ^ (v2 - v2')) * (q1 ^ v1' * q2 ^ v2') := by
        rw [h1, h2, Nat.mul_assoc, ← Nat.mul_assoc (q1 ^ v1'), Nat.mul_comm (q1 ^ v1') (q2 ^ (v2 - v2')),
            Nat.mul_assoc (q2 ^ (v2 - v2')), ← Nat.mul_assoc]
      calc q1 ^ v1 * q2 ^ v2 * p ^ v3
          = ((q1 ^ (v1 - v1') * q2 ^ (v2 - v2')) * (q1 ^ v1' * q2 ^ v2')) * (p ^ (v3 - v3') * p ^ v3') := by rw [h12', h3]
        _ = ((q1 ^ (v1 - v1') * q2 ^ (v2 - v2')) * p ^ (v3 - v3')) * ((q1 ^ v1' * q2 ^ v2') * p ^ v3') := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (q1 ^ v1' * q2 ^ v2'), Nat.mul_comm (q1 ^ v1' * q2 ^ v2') (p ^ (v3 - v3')),
                Nat.mul_assoc (p ^ (v3 - v3')), ← Nat.mul_assoc]
    have hc0_eq : c0 = G * c1 := by
      calc c0 = q1 ^ (v1 - v1') * (q2 ^ (v2 - v2') * (p ^ (v3 - v3') * c1)) := by rw [hc0_m1, hcm1_m2, hcm2_c1]
        _ = G * c1 := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have hG_dvd_d0 : G ∣ d0 := by
      have h1 : G * (M * x) = G * (c1 * u) + d0 := by rw [← Nat.mul_assoc, ← hM0_eq, heq0, hc0_eq, Nat.mul_assoc]
      have hsub : G * (M * x - c1 * u) = d0 := by rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    let d1 := d0 / G
    have hd0_eq : G * d1 = d0 := Nat.mul_div_cancel' hG_dvd_d0
    have hd1_pos : 1 ≤ d1 := by
      by_cases hz : d1 = 0; · rw [hz, Nat.mul_zero] at hd0_eq; omega
      · exact Nat.pos_of_ne_zero hz
    have hBd1 : (B + 1) * d1 ≤ u := by
      have : d1 ≤ d0 := by rw [← hd0_eq]; exact Nat.le_mul_of_pos_left d1 hG_pos
      exact Nat.le_trans (Nat.mul_le_mul_left (B + 1) this) hpos_dir
    have heq1 : M * x = c1 * u + d1 := by
      have h1 : G * (M * x) = G * (c1 * u + d1) := by
        rw [Nat.mul_add, hd0_eq, ← Nat.mul_assoc, ← hM0_eq, heq0, hc0_eq, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < G) h1
    have hv1'_or' : v1' = 0 ∨ c1 % q1 ≠ 0 := by
      rcases hv1'_or with h0 | hne; · exact Or.inl h0
      · right; intro h0'; exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0')
          ⟨q2 ^ (v2 - v2') * p ^ (v3 - v3'), by rw [hcm1_m2, hcm2_c1, ← Nat.mul_assoc, Nat.mul_comm]⟩))
    have hv2'_or' : v2' = 0 ∨ c1 % q2 ≠ 0 := by
      rcases hv2'_or with h0 | hne; · exact Or.inl h0
      · right; intro h0'; exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0')
          ⟨p ^ (v3 - v3'), by rw [hcm2_c1, Nat.mul_comm]⟩))
    have hM_le_B : M ≤ B := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < q1) hv1'_le) (Nat.pow_le_pow_right (by omega : 0 < q2) hv2'_le))
        (Nat.pow_le_pow_right (by omega : 0 < p) hv3'_le)
      exact Nat.le_trans h1 (Nat.le_trans hM0_le hhB)
    by_cases hM1 : M = 1
    · have hc1_0 : c1 = 0 := by
        by_cases hc : 1 ≤ c1
        · have : 1 * u ≤ c1 * u := Nat.mul_le_mul_right u hc; rw [hM1, Nat.one_mul] at heq1; omega
        · omega
      have hx_eq_d1 : (h0 * a) % u = d1 := by
        show x = d1; rw [hM1, hc1_0, Nat.one_mul, Nat.zero_mul, Nat.zero_add] at heq1; exact heq1
      exact ⟨h0, hst_h0, h3u_le _ (by rw [hx_eq_d1]; omega)⟩
    · have hM_gt1 : 1 < M := by
        have : 1 ≤ M := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
        omega
      have hc1_cop : Nat.gcd c1 M = 1 := h_mk_cop hv1'_or' hv2'_or' hv3'_or
      by_cases h3M : 3 * M ≤ B + 1
      · exact h_small_M true v1' v2' v3' c1 d1 hM_gt1 h3M hc1_cop hd1_pos hBd1 heq1
      · exact h_large_M true v1' v2' v3' c1 d1 hM_gt1 hM_le_B (by omega) hc1_cop hd1_pos hBd1 heq1
  · let d0 := u - (h * a) % u
    have hha_lt : (h * a) % u < u := Nat.mod_lt _ (by omega)
    have hd0_pos : 1 ≤ d0 := by omega
    have hM0x_mod : ((q1 ^ v1 * q2 ^ v2 * p ^ v3) * x) % u = (h * a) % u := by
      change ((q1 ^ v1 * q2 ^ v2 * p ^ v3) * ((h0 * a) % u)) % u = (h * a) % u
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← hh_eq]
    let c0 := ((q1 ^ v1 * q2 ^ v2 * p ^ v3) * x) / u + 1
    have heq0 : (q1 ^ v1 * q2 ^ v2 * p ^ v3) * x + d0 = c0 * u := by
      have hdiv := Nat.div_add_mod ((q1 ^ v1 * q2 ^ v2 * p ^ v3) * x) u
      rw [hM0x_mod] at hdiv
      show (q1 ^ v1 * q2 ^ v2 * p ^ v3) * x + (u - (h * a) % u) = (((q1 ^ v1 * q2 ^ v2 * p ^ v3) * x) / u + 1) * u
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ u]; omega
    rcases h_reduce_q q1 hq1_3 v1 c0 with ⟨v1', c_m1, hv1'_le, hc0_m1, hv1'_or⟩
    rcases h_reduce_q q2 (by omega) v2 c_m1 with ⟨v2', c_m2, hv2'_le, hcm1_m2, hv2'_or⟩
    rcases h_reduce_q p (by omega) v3 c_m2 with ⟨v3', c1, hv3'_le, hcm2_c1, hv3'_or⟩
    let M := q1 ^ v1' * q2 ^ v2' * p ^ v3'
    let G := q1 ^ (v1 - v1') * q2 ^ (v2 - v2') * p ^ (v3 - v3')
    have hG_pos : 1 ≤ G := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
    have hM0_eq : q1 ^ v1 * q2 ^ v2 * p ^ v3 = G * M := by
      have h1 : q1 ^ v1 = q1 ^ (v1 - v1') * q1 ^ v1' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv1'_le]
      have h2 : q2 ^ v2 = q2 ^ (v2 - v2') * q2 ^ v2' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv2'_le]
      have h3 : p ^ v3 = p ^ (v3 - v3') * p ^ v3' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv3'_le]
      have h12' : q1 ^ v1 * q2 ^ v2 = (q1 ^ (v1 - v1') * q2 ^ (v2 - v2')) * (q1 ^ v1' * q2 ^ v2') := by
        rw [h1, h2, Nat.mul_assoc, ← Nat.mul_assoc (q1 ^ v1'), Nat.mul_comm (q1 ^ v1') (q2 ^ (v2 - v2')),
            Nat.mul_assoc (q2 ^ (v2 - v2')), ← Nat.mul_assoc]
      calc q1 ^ v1 * q2 ^ v2 * p ^ v3
          = ((q1 ^ (v1 - v1') * q2 ^ (v2 - v2')) * (q1 ^ v1' * q2 ^ v2')) * (p ^ (v3 - v3') * p ^ v3') := by rw [h12', h3]
        _ = ((q1 ^ (v1 - v1') * q2 ^ (v2 - v2')) * p ^ (v3 - v3')) * ((q1 ^ v1' * q2 ^ v2') * p ^ v3') := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (q1 ^ v1' * q2 ^ v2'), Nat.mul_comm (q1 ^ v1' * q2 ^ v2') (p ^ (v3 - v3')),
                Nat.mul_assoc (p ^ (v3 - v3')), ← Nat.mul_assoc]
    have hc0_eq : c0 = G * c1 := by
      calc c0 = q1 ^ (v1 - v1') * (q2 ^ (v2 - v2') * (p ^ (v3 - v3') * c1)) := by rw [hc0_m1, hcm1_m2, hcm2_c1]
        _ = G * c1 := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have hG_dvd_d0 : G ∣ d0 := by
      have h1 : G * (M * x) + d0 = G * (c1 * u) := by rw [← Nat.mul_assoc, ← hM0_eq, heq0, hc0_eq, Nat.mul_assoc]
      have hsub : G * (c1 * u - M * x) = d0 := by rw [Nat.mul_sub]; omega
      exact ⟨_, hsub.symm⟩
    let d1 := d0 / G
    have hd0_eq : G * d1 = d0 := Nat.mul_div_cancel' hG_dvd_d0
    have hd1_pos : 1 ≤ d1 := by
      by_cases hz : d1 = 0; · rw [hz, Nat.mul_zero] at hd0_eq; omega
      · exact Nat.pos_of_ne_zero hz
    have hBd1 : (B + 1) * d1 ≤ u := by
      have : d1 ≤ d0 := by rw [← hd0_eq]; exact Nat.le_mul_of_pos_left d1 hG_pos
      exact Nat.le_trans (Nat.mul_le_mul_left (B + 1) this) hneg_dir
    have heq1 : M * x + d1 = c1 * u := by
      have h1 : G * (M * x + d1) = G * (c1 * u) := by
        rw [Nat.mul_add, hd0_eq, ← Nat.mul_assoc, ← hM0_eq, heq0, hc0_eq, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < G) h1
    have hv1'_or' : v1' = 0 ∨ c1 % q1 ≠ 0 := by
      rcases hv1'_or with h0 | hne; · exact Or.inl h0
      · right; intro h0'; exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0')
          ⟨q2 ^ (v2 - v2') * p ^ (v3 - v3'), by rw [hcm1_m2, hcm2_c1, ← Nat.mul_assoc, Nat.mul_comm]⟩))
    have hv2'_or' : v2' = 0 ∨ c1 % q2 ≠ 0 := by
      rcases hv2'_or with h0 | hne; · exact Or.inl h0
      · right; intro h0'; exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0')
          ⟨p ^ (v3 - v3'), by rw [hcm2_c1, Nat.mul_comm]⟩))
    have hM_le_B : M ≤ B := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < q1) hv1'_le) (Nat.pow_le_pow_right (by omega : 0 < q2) hv2'_le))
        (Nat.pow_le_pow_right (by omega : 0 < p) hv3'_le)
      exact Nat.le_trans h1 (Nat.le_trans hM0_le hhB)
    by_cases hM1 : M = 1
    · rw [hM1, Nat.one_mul] at heq1
      exact hsolve3u d1 h0 c1 hd1_pos (by omega) hst_h0 heq1
    · have hM_gt1 : 1 < M := by
        have : 1 ≤ M := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
        omega
      have hc1_cop : Nat.gcd c1 M = 1 := h_mk_cop hv1'_or' hv2'_or' hv3'_or
      by_cases h3M : 3 * M ≤ B + 1
      · exact h_small_M false v1' v2' v3' c1 d1 hM_gt1 h3M hc1_cop hd1_pos hBd1 heq1
      · exact h_large_M false v1' v2' v3' c1 d1 hM_gt1 hM_le_B (by omega) hc1_cop hd1_pos hBd1 heq1

/-! ## Section 3: 3-Prime `4 * u` and `(27 / 8) * u` Cascade Steps & Induction -/

theorem stabilizer_cascade_step_three_primes_four {q1 q2 p B a : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hB12 : 12 ≤ B) (hBp : IsPrime (B + 1)) (hp_lt_Bp1 : p < B + 1) (hBp1_le : B + 1 ≤ 4 * q1 * q2)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (ha1 : 1 ≤ a) (hau : a < q1 * q2 * p) (ha_cop : Nat.gcd a (q1 * q2 * p) = 1) :
    ∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p) := by
  have hp11 : 11 ≤ p := by
    have hq1o := odd_of_prime_ge3_c3 hq1 hq1_3
    have hq2o := odd_of_prime_ge3_c3 hq2 (by omega)
    have hpo := odd_of_prime_ge3_c3 hp (by omega)
    have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
    have h9' : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
    omega
  have h2B : 2 * B < q1 * q2 * p := by
    have h1 : q1 * q2 * 8 < q1 * q2 * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
    have h8 : 2 * (4 * q1 * q2) = q1 * q2 * 8 := by
      calc 2 * (4 * q1 * q2) = 2 * (4 * (q1 * q2)) := by rw [Nat.mul_assoc 4 q1 q2]
        _ = 8 * (q1 * q2) := by rw [← Nat.mul_assoc 2 4]
        _ = q1 * q2 * 8 := Nat.mul_comm 8 (q1 * q2)
    omega
  have hsolve3u : ∀ d1 g0 c1, 1 ≤ d1 → (B + 1) * d1 ≤ 3 * (q1 * q2 * p) →
      IsStabilizer (q1 * q2 * p) g0 → (g0 * a) % (q1 * q2 * p) + d1 = c1 * (q1 * q2 * p) →
      ∃ g, IsStabilizer (q1 * q2 * p) g ∧ 1 * (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p) := by
    intro d1 g0 c1 hd1 h3d hst_g0 hx
    rcases solve_neg_M1_3u_three_primes_four hq1 hq1_3 hq2 h12 hp h23 hne35 hne37
        hB12 hBp hp_lt_Bp1 hBp1_le hstab ha_cop d1 g0 c1 hd1 h3d hst_g0 hx with ⟨g, hsg, hgb⟩
    exact ⟨g, hsg, by rw [Nat.one_mul]; exact hgb⟩
  rcases stabilizer_cascade_step_three_primes_gen (num := 4) (den := 1) hq1 hq1_3 hq2 h12 hp h23
      hB12 h2B (by omega) (by omega) hstab hsolve3u ha1 hau ha_cop with ⟨g, hsg, hgb⟩
  rw [Nat.one_mul] at hgb
  exact ⟨g, hsg, hgb⟩

theorem stabilizer_cascade_step_three_primes_27_8 {q1 q2 p B a : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hB36 : 36 ≤ B) (hBp : IsPrime (B + 1)) (hp_lt_Bp1 : p < B + 1) (hBp1_le : B + 1 ≤ 4 * q1 * q2)
    (h27u : 27 * (q1 * q2 * p) < 8 * ((B + 1) * (B + 1)))
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (ha1 : 1 ≤ a) (hau : a < q1 * q2 * p) (ha_cop : Nat.gcd a (q1 * q2 * p) = 1) :
    ∃ g, IsStabilizer (q1 * q2 * p) g ∧ 8 * (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 27 * (q1 * q2 * p) := by
  have hp11 : 11 ≤ p := by
    have hq1o := odd_of_prime_ge3_c3 hq1 hq1_3
    have hq2o := odd_of_prime_ge3_c3 hq2 (by omega)
    have hpo := odd_of_prime_ge3_c3 hp (by omega)
    have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
    have h9' : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
    omega
  have h2B : 2 * B < q1 * q2 * p := by
    have h1 : q1 * q2 * 8 < q1 * q2 * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
    have h8 : 2 * (4 * q1 * q2) = q1 * q2 * 8 := by
      calc 2 * (4 * q1 * q2) = 2 * (4 * (q1 * q2)) := by rw [Nat.mul_assoc 4 q1 q2]
        _ = 8 * (q1 * q2) := by rw [← Nat.mul_assoc 2 4]
        _ = q1 * q2 * 8 := Nat.mul_comm 8 (q1 * q2)
    omega
  exact stabilizer_cascade_step_three_primes_gen (num := 27) (den := 8) hq1 hq1_3 hq2 h12 hp h23
    (by omega) h2B (by omega) (by omega) hstab
    (solve_neg_M1_3u_three_primes_27_8 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37
      hB36 hBp hp_lt_Bp1 hBp1_le h27u hstab ha_cop)
    ha1 hau ha_cop

/-- Induction cascade for 3 primes from `s = 1` up to any `B ≤ 4 * q1 * q2`. -/
private theorem inCleanClosure_gcd_eq_one_c3 {u a : Nat} (hu : 2 ≤ u) (ha : InCleanClosure u a) :
    Nat.gcd a u = 1 := by
  induction ha with
  | one => exact Nat.gcd_one_left u
  | of_mul _ _ _ _ ih1 ih2 =>
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact Nat.Coprime.mul_left ih1 ih2
  | @of_dvd a q d _ _ hdvd _ ih =>
    have hcop_aq : Nat.gcd (a + q * u) u = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mul_mod_self_right, ← Nat.gcd_rec, Nat.gcd_comm]
      exact ih
    have hg : Nat.gcd d u ∣ Nat.gcd (a + q * u) u :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d u) hdvd) (Nat.gcd_dvd_right d u)
    rw [hcop_aq] at hg
    have hd_cop : Nat.gcd d u = 1 :=
      Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) (Nat.pos_of_ne_zero fun hz => by
        have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hd_cop

theorem stabilizer_cascade_to_bound_three_primes {q1 q2 p B : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hB_le : B ≤ 4 * q1 * q2)
    (hclean : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → InCleanClosure (q1 * q2 * p) s) :
    ∀ k, k ≤ B → ∀ s, 1 ≤ s → s ≤ k → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s := by
  let u := q1 * q2 * p
  have hq1o := odd_of_prime_ge3_c3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_c3 hq2 (by omega)
  have hpo := odd_of_prime_ge3_c3 hp (by omega)
  have hu_odd : u % 2 = 1 := by
    change (q1 * q2 * p) % 2 = 1
    rw [Nat.mul_mod (q1 * q2) p, Nat.mul_mod q1 q2, hq1o, hq2o, hpo]
  have hp11 : 11 ≤ p := by
    have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
    by_cases h5 : 5 ≤ q1
    · omega
    · have h3 : q1 = 3 := by omega
      have hq2_11 : 11 ≤ q2 := by
        have h9' : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
        omega
      omega
  have hu_gt_4q : 4 * q1 * q2 < u := by
    have : q1 * q2 * 4 < q1 * q2 * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
    rw [Nat.mul_comm (q1 * q2) 4, ← Nat.mul_assoc] at this; exact this
  have hu15 : 15 ≤ u := by have := Nat.mul_le_mul (Nat.mul_le_mul hq1_3 (by omega : 5 ≤ q2)) hp11; omega
  intro k
  induction k with
  | zero => intro _ s hs1 hs0; omega
  | succ m ih =>
    intro hm1 s hs1 hs_le hs_cop
    by_cases hsm : s ≤ m
    · exact ih (by omega) s hs1 hsm hs_cop
    · have hs_eq : s = m + 1 := by omega
      subst hs_eq
      by_cases hlt_p : m + 1 < p
      · exact stabilizer_cascade_to_bound_two_primes (u := u) (q1 := q1) (q2 := q2)
          hu_odd hu15 hq1 hq1_3 hq2 h12 hne35 (by omega : m + 1 < u)
          (fun t ht1 htle hcop => hclean t ht1 (by omega) hcop)
          (fun h hh1 hhle h1 h2 => (coprime_q1q2p_iff_c3 hq1 hq2 hp).mpr
            ⟨h1, h2, fun h0 => by have := Nat.le_of_dvd hh1 (Nat.dvd_of_mod_eq_zero h0); omega⟩)
          (m + 1) (Nat.le_refl _) (m + 1) hs1 (Nat.le_refl _) hs_cop
      · have hne_p : m + 1 ≠ p := fun h => by
          rw [h] at hs_cop
          have hd : p ∣ Nat.gcd p u := Nat.dvd_gcd (Nat.dvd_refl p) (Nat.dvd_mul_left p (q1 * q2))
          rw [hs_cop] at hd; have := Nat.le_of_dvd (by omega) hd; omega
        have hp_lt : p < m + 1 := by omega
        have hstab_m : ∀ t, 1 ≤ t → t ≤ m → Nat.gcd t u = 1 → IsStabilizer u t := ih (by omega)
        by_cases hcomp : ∃ d, 2 ≤ d ∧ d < m + 1 ∧ d ∣ (m + 1)
        · rcases hcomp with ⟨d, hd2, hdlt, hdvd⟩
          let e := (m + 1) / d
          have hde : d * e = m + 1 := Nat.mul_div_cancel' hdvd
          have he2 : 2 ≤ e := by
            by_cases he1 : e ≤ 1
            · have : d * e ≤ d * 1 := Nat.mul_le_mul_left d he1; omega
            · omega
          have helt : e < m + 1 := by
            have : 2 * e ≤ d * e := Nat.mul_le_mul_right e hd2; omega
          have hd_cop : Nat.gcd d u = 1 := by
            have hg : Nat.gcd d u ∣ Nat.gcd (m + 1) u :=
              Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d u) hdvd) (Nat.gcd_dvd_right d u)
            rw [hs_cop] at hg
            exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg)
              (Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
          have he_cop : Nat.gcd e u = 1 := by
            have he_dvd : e ∣ m + 1 := ⟨d, by rw [Nat.mul_comm]; exact hde.symm⟩
            have hg : Nat.gcd e u ∣ Nat.gcd (m + 1) u :=
              Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left e u) he_dvd) (Nat.gcd_dvd_right e u)
            rw [hs_cop] at hg
            exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg)
              (Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
          have hmul := isStabilizer_mul (by omega : 2 ≤ u) (hstab_m d (by omega) (by omega) hd_cop)
            (hstab_m e (by omega) (by omega) he_cop)
          rw [hde, Nat.mod_eq_of_lt (by omega : m + 1 < u)] at hmul
          exact hmul
        · have hm1_prime : IsPrime (m + 1) := by
            refine ⟨by omega, fun d hd => ?_⟩
            by_cases hd1 : d = 1
            · exact Or.inl hd1
            · by_cases hdeq : d = m + 1
              · exact Or.inr hdeq
              · exfalso
                have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by rw [hz] at hd; rcases hd with ⟨c, hc⟩; omega
                have hd_le := Nat.le_of_dvd (by omega) hd
                exact hcomp ⟨d, by omega, by omega, hd⟩
          have hm12 : 12 ≤ m := by
            have hmo := odd_of_prime_ge3_c3 hm1_prime (by omega)
            omega
          exact isStabilizer_of_coset_bound (by omega : 2 ≤ u) (hclean (m + 1) hs1 hm1 hs_cop)
            hs1 (by omega) hs_cop (fun a ha ha1 hau =>
              stabilizer_cascade_step_three_primes_four hq1 hq1_3 hq2 h12 hp h23 hne35 hne37
                hm12 hm1_prime hp_lt (by omega) hstab_m ha1 hau (inCleanClosure_gcd_eq_one_c3 (by omega) ha))

/-! ## Section 4: Grand Unconditional Resolution of ALL Three-Prime Moduli (`ω(u) = 3`) -/

private theorem least_missing_unit_c3 {u : Nat} (hu : 3 ≤ u)
    (hnot : ¬ ∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a) :
    ∃ r, IsPrime r ∧ 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ ¬ InCleanClosure u r ∧
      ∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x := by
  have hex : ∃ a, a < u ∧ 1 ≤ a ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a := by
    by_cases h : ∃ a, a < u ∧ 1 ≤ a ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a
    · exact h
    · exfalso; apply hnot; intro a ha1 hau hcop
      by_cases hin : InCleanClosure u a
      · exact hin
      · exact absurd ⟨a, hau, ha1, hcop, hin⟩ h
  have hmin_ex : ∀ k, (∃ a, a ≤ k ∧ a < u ∧ 1 ≤ a ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a) →
      ∃ r, 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ ¬ InCleanClosure u r ∧
        ∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x := by
    intro k
    induction k with
    | zero => rintro ⟨a, ha0, _, ha1, _, _⟩; omega
    | succ n ih =>
      intro h
      by_cases hprev : ∃ a, a ≤ n ∧ a < u ∧ 1 ≤ a ∧ Nat.gcd a u = 1 ∧ ¬ InCleanClosure u a
      · exact ih hprev
      · rcases h with ⟨a, ha_le, hau, ha1, hcop, hna⟩
        have ha_eq : a = n + 1 := by
          by_cases hle : a ≤ n; · exact absurd ⟨a, hle, hau, ha1, hcop, hna⟩ hprev
          · omega
        subst ha_eq
        refine ⟨n + 1, ha1, hau, hcop, hna, fun x hx1 hxr hxcop => ?_⟩
        by_cases hxin : InCleanClosure u x
        · exact hxin
        · exact absurd ⟨x, by omega, by omega, hx1, hxcop, hxin⟩ hprev
  rcases hex with ⟨a, hau, ha1, hcop, hna⟩
  rcases hmin_ex u ⟨a, by omega, hau, ha1, hcop, hna⟩ with ⟨r, hr1, hru, hrcop, hrnot, hrmin⟩
  have hr2 : 2 ≤ r := by
    by_cases h1 : r = 1
    · subst h1; exact absurd (InCleanClosure.one) hrnot
    · omega
  have hr_prime : IsPrime r := by
    refine ⟨hr2, fun d hd => ?_⟩
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdr : d = r
      · exact Or.inr hdr
      · exfalso
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by rw [hz] at hd; rcases hd with ⟨c, hc⟩; omega
        have hd_le := Nat.le_of_dvd hr1 hd
        let e := r / d
        have hde : d * e = r := Nat.mul_div_cancel' hd
        have he2 : 2 ≤ e := by
          by_cases he1 : e ≤ 1
          · have : d * e ≤ d * 1 := Nat.mul_le_mul_left d he1; omega
          · omega
        have helt : e < r := by have : 2 * e ≤ d * e := Nat.mul_le_mul_right e (by omega); omega
        have hd_cop : Nat.gcd d u = 1 := by
          have hg : Nat.gcd d u ∣ Nat.gcd r u := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d u) hd) (Nat.gcd_dvd_right d u)
          rw [hrcop] at hg
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) (Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
        have he_cop : Nat.gcd e u = 1 := by
          have hg : Nat.gcd e u ∣ Nat.gcd r u := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left e u) ⟨d, by rw [Nat.mul_comm]; exact hde.symm⟩) (Nat.gcd_dvd_right e u)
          rw [hrcop] at hg
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) (Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
        have hmul := InCleanClosure.of_mul (hrmin d hd_pos (by omega) hd_cop) (hrmin e (by omega) helt he_cop)
          (by omega) (by rw [hde, Nat.mod_eq_of_lt hru]; omega)
        rw [hde, Nat.mod_eq_of_lt hru] at hmul
        exact hrnot hmul
  exact ⟨r, hr_prime, hr1, hru, hrcop, hrnot, hrmin⟩

/-- Pigeonhole contradiction for `r < p` (where coprime to `q1 * q2 * p` on `[1, r - 1]` is identical
to coprime to `q1 * q2`, i.e., `countCop3 q1 q2 p n = countCop2 q1 q2 n`!). -/
private theorem countCop2_ge_c3 {q1 q2 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (n : Nat) :
    let cnt := ((List.range n).map (· + 1)).countP (fun x => x % q1 != 0 && x % q2 != 0)
    (10 ≤ n → n + 1 < 2 * cnt) ∧
    (73 ≤ n → 9 * (n + 1) < 16 * cnt) := by
  -- Inclusion-exclusion: `cnt ≥ n - n / q1 - n / q2`!
  -- Wait: for `q1 = 3, q2 ≥ 11`: `n - n/3 - n/11 ≥ (19/33)*n`!
  -- Check `2 * (19/33) = 38/33 > 1` and `16 * (19/33) = 304/33 = 9.21 > 9`!
  -- For `q1 ≥ 5, q2 ≥ 7`: `n - n/5 - n/7 ≥ (23/35)*n`!
  -- Check `2 * (23/35) = 46/35 > 1` and `16 * (23/35) = 368/35 = 10.51 > 9`!
  -- We prove the exact bound `cnt + n / q1 + n / q2 ≥ n` by 5-line induction on `n`!
  have hie : ∀ m, m ≤ ((List.range m).map (· + 1)).countP (fun x => x % q1 != 0 && x % q2 != 0) +
      m / q1 + m / q2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.countP_append]
      simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
      have hdiv_step : ∀ q, 1 ≤ q → (k + 1) / q = k / q + (if (k + 1) % q = 0 then 1 else 0) := by
        intro q hq
        have h1 := Nat.div_add_mod (k + 1) q
        have h2 := Nat.div_add_mod k q
        have hm1 := Nat.mod_lt (k + 1) (by omega : 0 < q)
        have hm2 := Nat.mod_lt k (by omega : 0 < q)
        split
        · next h0 =>
          have hq_le : k / q + 1 = (k + 1) / q := by
            have : q * ((k + 1) / q) = q * (k / q) + (k % q + 1) := by omega
            have : k % q + 1 = q := by
              by_cases hlt : k % q + 1 < q
              · have : (k + 1) % q = k % q + 1 := by
                  have : k + 1 = q * (k / q) + (k % q + 1) := by omega
                  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
                omega
              · omega
            have : q * ((k + 1) / q) = q * (k / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) this).symm
          omega
        · next hne =>
          have : k / q = (k + 1) / q := by
            have hlt : k % q + 1 < q := by
              by_cases hge : q ≤ k % q + 1
              · have heq : k % q + 1 = q := by omega
                have : k + 1 = q * (k / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
                exact absurd (by rw [this, Nat.mul_mod_right]) hne
              · omega
            have : (k + 1) % q = k % q + 1 := by
              have : k + 1 = q * (k / q) + (k % q + 1) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
            have : q * ((k + 1) / q) = q * (k / q) := by omega
            exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) this).symm
          omega
      have h1 := hdiv_step q1 (by omega)
      have h2 := hdiv_step q2 (by omega)
      by_cases hd1 : (k + 1) % q1 = 0
      · simp only [hd1, ↓reduceIte] at h1; omega
      · by_cases hd2 : (k + 1) % q2 = 0
        · simp only [hd2, ↓reduceIte] at h2; omega
        · have htrue : ((k + 1) % q1 != 0 && (k + 1) % q2 != 0) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨hd1, hd2⟩
          simp only [htrue, ↓reduceIte]; omega
  have hcnt := hie n
  have hq1o := odd_of_prime_ge3_c3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_c3 hq2 (by omega)
  by_cases h3 : q1 = 3
  · subst h3
    have hq2_11 : 11 ≤ q2 := by
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
    have hd11 : n / q2 ≤ n / 11 := Nat.div_le_div_left hq2_11 (by omega)
    constructor <;> (intro hn; omega)
  · have hq1_5 : 5 ≤ q1 := by omega
    have hq2_7 : 7 ≤ q2 := by omega
    have hd5 : n / q1 ≤ n / 5 := Nat.div_le_div_left hq1_5 (by omega)
    have hd7 : n / q2 ≤ n / 7 := Nat.div_le_div_left hq2_7 (by omega)
    constructor <;> (intro hn; omega)

private theorem inCleanClosure_of_pigeonhole_lt_p_c3 {q1 q2 p r lim : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (hr : IsPrime r) (hrp : r < p) (hr_cop : Nat.gcd r (q1 * q2 * p) = 1)
    (hlim : lim ≤ r - 1)
    (hcnt_gt : r < ((List.range (r - 1)).map (· + 1)).countP (fun x => x % q1 != 0 && x % q2 != 0) +
      ((List.range lim).map (· + 1)).countP (fun x => x % q1 != 0 && x % q2 != 0))
    (hprod : (r - 1) * lim < 3 * (q1 * q2 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (q1 * q2 * p) = 1 → InCleanClosure (q1 * q2 * p) x) :
    InCleanClosure (q1 * q2 * p) r := by
  let u := q1 * q2 * p
  have hr2 : 2 ≤ r := hr.1
  have hu3 : 3 ≤ u := by
    have : 2 * 2 * 2 ≤ q1 * q2 * p := Nat.mul_le_mul (Nat.mul_le_mul hq1.1 hq2.1) hp.1; omega
  have hru : r < u := by
    have : 2 * 2 * p ≤ q1 * q2 * p := Nat.mul_le_mul_right p (Nat.mul_le_mul hq1.1 hq2.1); omega
  let A := ((List.range (r - 1)).map (· + 1)).filter (fun x => x % q1 != 0 && x % q2 != 0)
  let B := ((List.range lim).map (· + 1)).filter (fun x => x % q1 != 0 && x % q2 != 0)
  have hlen_filter : ∀ (f : Nat → Bool) (l : List Nat), (l.filter f).length = l.countP f := by
    intro f l; induction l with
    | nil => rfl
    | cons x t ih =>
      simp only [List.filter_cons, List.countP_cons]
      cases f x <;> simp [ih]
  have hA_len : A.length = ((List.range (r - 1)).map (· + 1)).countP (fun x => x % q1 != 0 && x % q2 != 0) :=
    hlen_filter _ _
  have hB_len : B.length = ((List.range lim).map (· + 1)).countP (fun x => x % q1 != 0 && x % q2 != 0) :=
    hlen_filter _ _
  have hnd_range_add : ∀ n, ((List.range n).map (· + 1)).Nodup := by
    intro n
    have hmap : ∀ l : List Nat, l.Nodup → (l.map (· + 1)).Nodup := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x t ih =>
        intro hnd; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2⟩
        rw [List.mem_map] at hm
        rcases hm with ⟨y, hy, heq⟩
        have hyx : y = x := by omega
        subst hyx
        exact hnd.1 hy
    exact hmap _ List.nodup_range
  have hnd_filter : ∀ (f : Nat → Bool) (l : List Nat), l.Nodup → (l.filter f).Nodup := by
    intro f l; induction l with
    | nil => intro _; simp
    | cons x t ih =>
      intro hnd; rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
      split
      · rw [List.nodup_cons]; exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩
      · exact ih hnd.2
  -- Map `B` to `B' = B.map (fun y => (r - (u % r) * y % r) % r)`? Even simpler:
  -- For `x ∈ A` (`1 ≤ x < r`), `x` has distinct residues mod `r`.
  -- For `y ∈ B` (`1 ≤ y ≤ lim < r`), `((r - u % r) * y)`? Wait: we want `r ∣ (x * y + u)` or `r ∣ (x * y - u)`!
  -- Actually `InCleanClosure.of_dvd` needs `r ∣ (x * y) % u + k * u` with `1 ≤ k ≤ 3`, which is `r ∣ x * y + u` (wait: `x * y = ((x * y) / u) * u + (x * y) % u`, so `x * y + u = ((x * y) / u + 1) * u + (x * y) % u`, with `(x * y) / u + 1 ≤ 3` since `x * y ≤ (r - 1) * lim < 3 * u`!)!
  --Wait: we want `∃ x ∈ A, ∃ y ∈ B, r ∣ x * y + u`!
  -- Since `gcd u r = 1`, for each `y ∈ B` (`1 ≤ y < r`, so `gcd y r = 1`), there is a UNIQUE `x_y ∈ [1, r - 1]` with `r ∣ x_y * y + u` (namely `x_y = (r - (u % r) * y_inv % r) % r`)!
  -- Even simpler without inverses: map `y ∈ B` to `f(y) = ((r - (u % r)) * y) % r`? No, we want `x * y ≡ -u (mod r)`!
  -- Just use `inv_u` (`(inv_u * u) % r = 1`, from `mod_inv_coprime_c3`):
  -- For `x ∈ A`, map `x ↦ (x * inv_u) % r` (injective on `A`, lands in `[1, r - 1]`).
  --Wait: we want `x * y ≡ -u (mod r)` ⇔ `(x * (-inv_u)) * y ≡ 1 (mod r)`!
  -- Map `A` via `x ↦ (x * inv_neg_u) % r` and `B` via `y ↦ y_inv % r`!
  -- Since `A.length + B.length > r > r - 1`, their images in `{1, ..., r - 1}` MUST INTERSECT!
  have hu_cop_r : Nat.gcd u r = 1 := by rw [Nat.gcd_comm]; exact hr_cop
  rcases mod_inv_coprime_c3 hr2 hu_cop_r with ⟨inv_u, hinv1, hinv_lt, hinv_cop, hinv_eq⟩
  let neg_inv := r - inv_u
  have hneg_inv1 : 1 ≤ neg_inv := by omega
  have hneg_inv_lt : neg_inv < r := by omega
  have hneg_inv_cop : Nat.gcd neg_inv r = 1 := by
    have hsub : r - neg_inv = inv_u := by omega
    have hg1 : Nat.gcd neg_inv r ∣ inv_u := hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg2 : Nat.gcd neg_inv r ∣ Nat.gcd inv_u r := Nat.dvd_gcd hg1 (Nat.gcd_dvd_right _ _)
    rw [hinv_cop] at hg2
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg2) (Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).2; omega)
  have hA_mem : ∀ x ∈ A, 1 ≤ x ∧ x < r ∧ x % q1 ≠ 0 ∧ x % q2 ≠ 0 := by
    intro x hx; rw [List.mem_filter, List.mem_map] at hx
    rcases hx with ⟨⟨i, hi, rfl⟩, hq⟩; rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
    exact ⟨by omega, by omega, hq.1, hq.2⟩
  have hB_mem : ∀ y ∈ B, 1 ≤ y ∧ y ≤ lim ∧ y < r ∧ y % q1 ≠ 0 ∧ y % q2 ≠ 0 := by
    intro y hy; rw [List.mem_filter, List.mem_map] at hy
    rcases hy with ⟨⟨i, hi, rfl⟩, hq⟩; rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
    exact ⟨by omega, by omega, by omega, hq.1, hq.2⟩
  have hcop_r_of_lt : ∀ z, 1 ≤ z → z < r → Nat.gcd z r = 1 := by
    intro z hz1 hzr
    rcases hr.2 (Nat.gcd z r) (Nat.gcd_dvd_right z r) with h | h
    · exact h
    · exfalso; have := Nat.le_of_dvd hz1 (h ▸ Nat.gcd_dvd_left z r); omega
  -- For each `y ∈ B`, find `z ∈ [1, r - 1]` with `(z * y) % r = 1`, i.e., `z` is `y⁻¹ mod r`.
  -- Actually, even simpler: map `x ∈ A` to `fA x = (x * neg_inv) % r`, and `B` to `B_inv` via `y ↦ inv_r y`!
  let invR (y : Nat) : Nat := (List.range r).find? (fun z => (z * y) % r == 1) |>.getD 0
  have hinvR_spec : ∀ y, 1 ≤ y → y < r → 1 ≤ invR y ∧ invR y < r ∧ (invR y * y) % r = 1 := by
    intro y hy1 hyr
    rcases mod_inv_coprime_c3 hr2 (hcop_r_of_lt y hy1 hyr) with ⟨z0, hz01, hz0r, _, hz0eq⟩
    have hex_find : ∃ z, (List.range r).find? (fun z => (z * y) % r == 1) = some z := by
      cases hf : (List.range r).find? (fun z => (z * y) % r == 1) with
      | some z => exact ⟨z, rfl⟩
      | none =>
        exfalso
        have hfalse := List.find?_eq_none.mp hf z0 (List.mem_range.mpr hz0r)
        simp [hz0eq] at hfalse
    rcases hex_find with ⟨z, hz⟩
    have hmem := List.mem_of_find?_eq_some hz
    have hpred := List.find?_some hz
    rw [List.mem_range] at hmem; simp only [beq_iff_eq] at hpred
    have hz1 : 1 ≤ z := by
      by_cases h0 : z = 0; · rw [h0, Nat.zero_mul, Nat.zero_mod] at hpred; omega
      · omega
    dsimp only [invR]; rw [hz]; exact ⟨hz1, hmem, hpred⟩
  let A' := A.map (fun x => (x * neg_inv) % r)
  let B' := B.map invR
  have hA'_nd : A'.Nodup := by
    have hinj : ∀ a b, 1 ≤ a → a < r → 1 ≤ b → b < r → (a * neg_inv) % r = (b * neg_inv) % r → a = b := by
      intro a b ha1 har hb1 hbr heq
      by_cases hab : a = b; · exact hab
      · exfalso
        have hd : ∀ x y, x < y → y < r → (x * neg_inv) % r = (y * neg_inv) % r → False := by
          intro x y hxy hyr hxy_eq
          have h1 : ((y - x) * neg_inv + x * neg_inv) % r = (x * neg_inv) % r := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), hxy_eq]
          have h2 : ((y - x) * neg_inv) % r = 0 := by
            have h5 : (((y - x) * neg_inv) % r + (x * neg_inv) % r) % r = (x * neg_inv) % r := by rw [← Nat.add_mod, h1]
            have hm1 := Nat.mod_lt ((y - x) * neg_inv) (by omega : 0 < r)
            have hm2 := Nat.mod_lt (x * neg_inv) (by omega : 0 < r)
            by_cases hs : ((y - x) * neg_inv) % r + (x * neg_inv) % r < r
            · rw [Nat.mod_eq_of_lt hs] at h5; omega
            · have hsub_lt : ((y - x) * neg_inv) % r + (x * neg_inv) % r - r < r := by omega
              have hsub_eq : ((y - x) * neg_inv) % r + (x * neg_inv) % r = (((y - x) * neg_inv) % r + (x * neg_inv) % r - r) + 1 * r := by omega
              rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt] at h5; omega
          have hdvd := Nat.dvd_of_mod_eq_zero h2
          rw [Nat.mul_comm] at hdvd
          have := Nat.le_of_dvd (by omega) (dvd_of_dvd_mul_left_c3 (by rw [Nat.gcd_comm]; exact hneg_inv_cop) hdvd); omega
        by_cases hlt : a < b; · exact hd a b hlt hbr heq
        · exact hd b a (by omega) har heq.symm
    have hmap : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, 1 ≤ x ∧ x < r) → (l.map (fun x => (x * neg_inv) % r)).Nodup := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons x t ih =>
        intro hnd hlt; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))⟩
        rw [List.mem_map] at hm; rcases hm with ⟨y, hy, heq⟩
        have h1 := hlt y (List.mem_cons_of_mem _ hy); have h2 := hlt x List.mem_cons_self
        have := hinj y x h1.1 h1.2 h2.1 h2.2 heq; subst this; exact hnd.1 hy
    exact hmap A (hnd_filter _ _ (hnd_range_add _)) (fun x hx => ⟨(hA_mem x hx).1, (hA_mem x hx).2.1⟩)
  have hB'_nd : B'.Nodup := by
    have hinj : ∀ a b, 1 ≤ a → a < r → 1 ≤ b → b < r → invR a = invR b → a = b := by
      intro a b ha1 har hb1 hbr heq
      have ha' := hinvR_spec a ha1 har; have hb' := hinvR_spec b hb1 hbr
      rw [heq] at ha'
      have hsub : (invR b * a) % r = (invR b * b) % r := by rw [ha'.2.2, hb'.2.2]
      by_cases hab : a = b; · exact hab
      · exfalso
        have hd : ∀ x y, x < y → y < r → (invR b * x) % r = (invR b * y) % r → False := by
          intro x y hxy hyr hxy_eq
          have h1 : (invR b * (y - x) + invR b * x) % r = (invR b * x) % r := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), hxy_eq]
          have h2 : (invR b * (y - x)) % r = 0 := by
            have h5 : ((invR b * (y - x)) % r + (invR b * x) % r) % r = (invR b * x) % r := by rw [← Nat.add_mod, h1]
            have hm1 := Nat.mod_lt (invR b * (y - x)) (by omega : 0 < r)
            have hm2 := Nat.mod_lt (invR b * x) (by omega : 0 < r)
            by_cases hs : (invR b * (y - x)) % r + (invR b * x) % r < r
            · rw [Nat.mod_eq_of_lt hs] at h5; omega
            · have hsub_lt : (invR b * (y - x)) % r + (invR b * x) % r - r < r := by omega
              have hsub_eq : (invR b * (y - x)) % r + (invR b * x) % r = ((invR b * (y - x)) % r + (invR b * x) % r - r) + 1 * r := by omega
              rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt] at h5; omega
          have := Nat.le_of_dvd (by omega) (dvd_of_dvd_mul_left_c3 (by rw [Nat.gcd_comm]; exact hcop_r_of_lt _ hb'.1 hb'.2.1) (Nat.dvd_of_mod_eq_zero h2)); omega
        by_cases hlt : a < b; · exact hd a b hlt hbr hsub
        · exact hd b a (by omega) har hsub.symm
    have hmap : ∀ l : List Nat, l.Nodup → (∀ y ∈ l, 1 ≤ y ∧ y < r) → (l.map invR).Nodup := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons y t ih =>
        intro hnd hlt; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))⟩
        rw [List.mem_map] at hm; rcases hm with ⟨z, hz, heq⟩
        have h1 := hlt z (List.mem_cons_of_mem _ hz); have h2 := hlt y List.mem_cons_self
        have := hinj z y h1.1 h1.2 h2.1 h2.2 heq; subst this; exact hnd.1 hz
    exact hmap B (hnd_filter _ _ (hnd_range_add _)) (fun y hy => ⟨(hB_mem y hy).1, (hB_mem y hy).2.2.1⟩)
  -- `A'` and `B'` are both subsets of `List.range r` with `A'.length + B'.length > r`, so they intersect!
  have hinter : ∃ v, v ∈ A' ∧ v ∈ B' := by
    by_cases h : ∃ v, v ∈ A' ∧ v ∈ B'
    · exact h
    · exfalso
      have hdisj : ∀ v ∈ A', v ∉ B' := fun v hv hvB => h ⟨v, hv, hvB⟩
      have hnd_app : (A' ++ B').Nodup := List.nodup_append.mpr ⟨hA'_nd, hB'_nd, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
      have hsub : ∀ v ∈ A' ++ B', v ∈ List.range r := by
        intro v hv; rw [List.mem_append] at hv
        rcases hv with hA' | hB'
        · rw [List.mem_map] at hA'; rcases hA' with ⟨x, _, rfl⟩; exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
        · rw [List.mem_map] at hB'; rcases hB' with ⟨y, hy, rfl⟩
          exact List.mem_range.mpr (hinvR_spec y (hB_mem y hy).1 (hB_mem y hy).2.2.1).2.1
      have hlen_le : ∀ (L1 L2 : List Nat), L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length := by
        intro L1; induction L1 with
        | nil => intro _ _ _; simp
        | cons x t ih =>
          intro L2 hL1 h12; rw [List.nodup_cons] at hL1
          have hx : x ∈ L2 := h12 x List.mem_cons_self
          have hih := ih (L2.erase x) hL1.2 (fun y hy =>
            (List.mem_erase_of_ne (fun heq => hL1.1 (by rw [← heq]; exact hy))).mpr (h12 y (List.mem_cons_of_mem _ hy)))
          have her := List.length_erase_of_mem hx
          have hpos := List.length_pos_of_mem hx
          simp only [List.length_cons]; omega
      have hle := hlen_le (A' ++ B') (List.range r) hnd_app hsub
      rw [List.length_append, List.length_range] at hle
      have hA'l : A'.length = A.length := List.length_map _
      have hB'l : B'.length = B.length := List.length_map _
      omega
  rcases hinter with ⟨v, hvA, hvB⟩
  rw [List.mem_map] at hvA hvB
  rcases hvA with ⟨x, hxA, hxv⟩
  rcases hvB with ⟨y, hyB, hyv⟩
  have hx' := hA_mem x hxA; have hy' := hB_mem y hyB
  have hxy_cop_x : Nat.gcd x u = 1 := (coprime_q1q2p_iff_c3 hq1 hq2 hp).mpr
    ⟨hx'.2.2.1, hx'.2.2.2, fun h0 => by have := Nat.le_of_dvd hx'.1 (Nat.dvd_of_mod_eq_zero h0); omega⟩
  have hxy_cop_y : Nat.gcd y u = 1 := (coprime_q1q2p_iff_c3 hq1 hq2 hp).mpr
    ⟨hy'.2.2.2.1, hy'.2.2.2.2, fun h0 => by have := Nat.le_of_dvd hy'.1 (Nat.dvd_of_mod_eq_zero h0); omega⟩
  have hxy_lt_4u : x * y ≤ 4 * u := by
    have : x * y ≤ (r - 1) * lim := Nat.mul_le_mul (by omega) hy'.2.1; omega
  have hxy_ne0 : (x * y) % u ≠ 0 := fun h0 => by
    have hcop : Nat.gcd (x * y) u = 1 := Nat.Coprime.mul_left hxy_cop_x hxy_cop_y
    have hd : u ∣ Nat.gcd (x * y) u := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_refl u)
    rw [hcop] at hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hxy_in : InCleanClosure u ((x * y) % u) :=
    InCleanClosure.of_mul (hmin x hx'.1 hx'.2.1 hxy_cop_x) (hmin y hy'.1 hy'.2.2.1 hxy_cop_y) hxy_lt_4u hxy_ne0
  -- Show `r ∣ x * y + u`!
  have hr_dvd : r ∣ x * y + u := by
    have hinv_y := (hinvR_spec y hy'.1 hy'.2.2.1).2.2
    have h1 : (x * neg_inv * y) % r = 1 := by
      rw [Nat.mul_mod (x * neg_inv) y, hxv, ← hyv, Nat.mod_eq_of_lt hy'.2.2.1, hinv_y]
    have h2 : (u * (x * neg_inv * y)) % r = u % r := by
      rw [Nat.mul_mod u, h1, Nat.mul_one, Nat.mod_mod]
    have h3 : (u * neg_inv) % r = r - 1 := by
      have hsum : u * neg_inv + u * inv_u = u * r := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hdiv := Nat.div_add_mod (inv_u * u) r
      rw [hinv_eq, Nat.mul_comm inv_u u] at hdiv
      have hq_lt : (u * inv_u) / r < u := by
        by_cases hge : u ≤ (u * inv_u) / r
        · have : r * u ≤ r * ((u * inv_u) / r) := Nat.mul_le_mul_left r hge
          have hlt : u * inv_u < r * u := by rw [Nat.mul_comm r u]; exact Nat.mul_lt_mul_of_pos_left hinv_lt (by omega : 0 < u)
          omega
        · omega
      have heq : u * neg_inv = (u - 1 - (u * inv_u) / r) * r + (r - 1) := by
        have h1' : (u - 1 - (u * inv_u) / r) * r + ((u * inv_u) / r) * r + r = u * r := by
          calc (u - 1 - (u * inv_u) / r) * r + ((u * inv_u) / r) * r + r
              = (u - 1 - (u * inv_u) / r + (u * inv_u) / r) * r + 1 * r := by rw [← Nat.add_mul, Nat.one_mul]
            _ = (u - 1 + 1) * r := by rw [Nat.sub_add_cancel (by omega), ← Nat.add_mul]
            _ = u * r := by rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_comm ((u * inv_u) / r) r] at h1'; omega
      rw [heq, Nat.mul_comm _ r, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have h4 : (u * (x * neg_inv * y)) % r = ((r - 1) * (x * y)) % r := by
      have hrew : u * (x * neg_inv * y) = (u * neg_inv) * (x * y) := by
        calc u * (x * neg_inv * y) = u * (neg_inv * (x * y)) := by
              congr 1; rw [Nat.mul_comm x neg_inv, Nat.mul_assoc]
          _ = (u * neg_inv) * (x * y) := (Nat.mul_assoc u neg_inv (x * y)).symm
      rw [hrew, Nat.mul_mod (u * neg_inv), h3, Nat.mul_mod (r - 1) (x * y), Nat.mod_eq_of_lt (by omega : r - 1 < r)]
    have h5 : (x * y + u) % r = 0 := by
      have hsum : (r - 1) * (x * y) + x * y = r * (x * y) := by
        calc (r - 1) * (x * y) + x * y = (r - 1) * (x * y) + 1 * (x * y) := by rw [Nat.one_mul]
          _ = (r - 1 + 1) * (x * y) := (Nat.add_mul _ _ _).symm
          _ = r * (x * y) := by rw [Nat.sub_add_cancel (by omega)]
      have h6 : (((r - 1) * (x * y)) % r + (x * y) % r) % r = 0 := by
        rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
      rw [← h4, h2, ← Nat.add_mod, Nat.add_comm] at h6
      exact h6
    exact Nat.dvd_of_mod_eq_zero h5
  have hxy_lt : x * y < 3 * u := by
    have : x * y ≤ (r - 1) * lim := Nat.mul_le_mul (by omega) hy'.2.1; omega
  have hq_le2 : (x * y) / u ≤ 2 := by
    have : (x * y) / u < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hxy_lt
    omega
  have hdiv_eq : (x * y) % u + ((x * y) / u + 1) * u = x * y + u := by
    have h1 := Nat.div_add_mod (x * y) u
    have h2 : ((x * y) / u + 1) * u = u * ((x * y) / u) + u := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hr_dvd' : r ∣ (x * y) % u + ((x * y) / u + 1) * u := by rw [hdiv_eq]; exact hr_dvd
  have hstep := InCleanClosure.of_dvd hxy_in (by omega : (x * y) / u + 1 ≤ 3) hr_dvd'
    (by rw [Nat.mod_eq_of_lt hru]; omega)
  rwa [Nat.mod_eq_of_lt hru] at hstep

private theorem not_inCleanClosure_of_stab_mul_c3 {u g r : Nat}
    (hu : 2 ≤ u) (hg : IsStabilizer u g) (hru : r < u) (hr_not : ¬ InCleanClosure u r) :
    ¬ InCleanClosure u ((g * r) % u) := by
  intro hin
  have hcop_gr : Nat.gcd ((g * r) % u) u = 1 := inCleanClosure_gcd_eq_one_c3 hu hin
  have hgr_pos : 1 ≤ (g * r) % u := by
    by_cases hz : (g * r) % u = 0
    · rw [hz, Nat.gcd_zero_left] at hcop_gr; omega
    · exact Nat.pos_of_ne_zero hz
  rcases isStabilizer_inv hu hg with ⟨g_inv, hinv_st, hinv_eq⟩
  have h2 : (g_inv * ((g * r) % u)) % u = r := by
    rw [Nat.mul_mod g_inv, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (g_inv * g) r, hinv_eq, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hru]
  have hr_ne0 : r ≠ 0 := by
    intro hr0; rw [hr0, Nat.mul_zero, Nat.zero_mod] at hgr_pos; omega
  have h1 : InCleanClosure u ((g_inv * ((g * r) % u)) % u) :=
    hinv_st.2.2.2 _ hin hgr_pos (Nat.mod_lt _ (by omega)) (by rw [h2]; exact hr_ne0)
  rw [h2] at h1
  exact hr_not h1

/-- **Narrow-Band Resolution (`p < 4 * q1 * q2`, `(q1, q2) ∉ {(3, 5), (3, 7)}`)**. -/
theorem inCleanClosure_full_of_three_prime_narrow {q1 q2 p : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hp_lt : p < 4 * q1 * q2) :
    ∀ a, 1 ≤ a → a < q1 * q2 * p → Nat.gcd a (q1 * q2 * p) = 1 → InCleanClosure (q1 * q2 * p) a := by
  let u := q1 * q2 * p
  have hq1o := odd_of_prime_ge3_c3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_c3 hq2 (by omega)
  have hpo := odd_of_prime_ge3_c3 hp (by omega)
  have hu_odd : u % 2 = 1 := by
    change (q1 * q2 * p) % 2 = 1
    rw [Nat.mul_mod (q1 * q2) p, Nat.mul_mod q1 q2, hq1o, hq2o, hpo]
  have hq12_ge33 : 33 ≤ q1 * q2 := by
    by_cases h3 : q1 = 3
    · subst h3
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
    · have h5 : 5 ≤ q1 := by omega
      have h7 : 7 ≤ q2 := by omega
      have := Nat.mul_le_mul h5 h7; omega
  have hp11 : 11 ≤ p := by
    have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
    by_cases h3 : q1 = 3
    · subst h3
      have h9' : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
    · omega
  have hu_ge385 : 385 ≤ u := by
    by_cases h3 : q1 = 3
    · subst h3
      have hq2_11 : 11 ≤ q2 := by
        have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
        omega
      have hp13 : 13 ≤ p := by omega
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hq2_11) hp13; omega
    · have h5 : 5 ≤ q1 := by omega
      have h7 : 7 ≤ q2 := by omega
      have := Nat.mul_le_mul (Nat.mul_le_mul h5 h7) hp11; omega
  have h4q_lt_u : 4 * q1 * q2 < u := by
    have : q1 * q2 * 4 < q1 * q2 * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
    rw [Nat.mul_comm (q1 * q2) 4, ← Nat.mul_assoc] at this; exact this
  by_cases hall : ∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a
  · exact hall
  · exfalso
    rcases least_missing_unit_c3 (by omega : 3 ≤ u) hall with
      ⟨r, hr_prime, hr1, hru, hr_cop, hr_not, hr_min⟩
    have hr_gt8 : 9 ≤ r := inCleanClosure_odd_r_gt_eight (by omega) hu_odd hr1 hr_cop hr_not
    have hr_ge11 : 11 ≤ r := by
      have h9 : r ≠ 9 := fun h => by subst h; have := hr_prime.2 3 ⟨3, rfl⟩; omega
      have h10 : r ≠ 10 := fun h => by subst h; have := hr_prime.2 2 ⟨5, rfl⟩; omega
      omega
    have hr_ne_p : r ≠ p := fun h => by
      rw [h] at hr_cop
      have hd : p ∣ Nat.gcd p u := Nat.dvd_gcd (Nat.dvd_refl p) (Nat.dvd_mul_left p (q1 * q2))
      rw [hr_cop] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    by_cases hrp : r < p
    · -- Case 1: `11 ≤ r < p`
      by_cases hr82 : r ≤ 82
      · have hprod : (r - 1) * (r - 1) < 3 * u := by
          have h1 : (r - 1) * (r - 1) ≤ 81 * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
          have h2 : 33 * p ≤ q1 * q2 * p := Nat.mul_le_mul_right p hq12_ge33
          have h3 : 99 * p ≤ 3 * u := by omega
          omega
        have hcnt := (countCop2_ge_c3 hq1 hq1_3 hq2 h12 hne35 hne37 (r - 1)).1 (by omega)
        exact hr_not (inCleanClosure_of_pigeonhole_lt_p_c3 hq1 hq2 hp hr_prime hrp hr_cop
          (Nat.le_refl _) (by omega) hprod hr_min)
      · have hr83 : 83 ≤ r := by omega
        have hstab : ∀ s, 1 ≤ s → s ≤ r - 1 → Nat.gcd s u = 1 → IsStabilizer u s :=
          stabilizer_cascade_to_bound_two_primes (u := u) (q1 := q1) (q2 := q2) hu_odd (by omega)
            hq1 hq1_3 hq2 h12 hne35 (by omega)
            (fun s hs1 hsle hcop => hr_min s hs1 (by omega) hcop)
            (fun h hh1 hhle h1 h2 => (coprime_q1q2p_iff_c3 hq1 hq2 hp).mpr
              ⟨h1, h2, fun h0 => by have := Nat.le_of_dvd hh1 (Nat.dvd_of_mod_eq_zero h0); omega⟩)
            (r - 1) (Nat.le_refl _)
        rcases stabilizer_cascade_step_two_primes_27_8 (u := u) (q1 := q1) (q2 := q2) hu_odd (by omega)
            hq1 hq1_3 hq2 (by omega) (by omega) (by omega : 81 ≤ r - 1) (by omega)
            (fun h hh1 hhle h1 h2 => (coprime_q1q2p_iff_c3 hq1 hq2 hp).mpr
              ⟨h1, h2, fun h0 => by have := Nat.le_of_dvd hh1 (Nat.dvd_of_mod_eq_zero h0); omega⟩)
            hstab hr1 hru hr_cop with ⟨g, hg, hbound⟩
        have hy_not : ¬ InCleanClosure u ((g * r) % u) :=
          not_inCleanClosure_of_stab_mul_c3 (by omega) hg hru hr_not
        have hy_ge_r : r ≤ (g * r) % u := by
          by_cases hlt : (g * r) % u < r
          · exfalso
            have hy1 : 1 ≤ (g * r) % u := by
              have hne := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru; omega
            have hy_cop : Nat.gcd ((g * r) % u) u = 1 := by
              rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod, ← Nat.gcd_rec, Nat.gcd_comm]
              exact Nat.Coprime.mul_left hg.2.2.1 hr_cop
            exact hy_not (hr_min _ hy1 hlt hy_cop)
          · omega
        have h8r2 : 8 * r * r ≤ 27 * u := by
          have hr_eq : r - 1 + 1 = r := by omega
          rw [hr_eq] at hbound
          exact Nat.le_trans (Nat.mul_le_mul_left (8 * r) hy_ge_r) hbound
        have hprod : (r - 1) * ((8 * r) / 9) < 3 * u := by
          have h1 : 9 * ((8 * r) / 9) ≤ 8 * r := Nat.mul_div_le (8 * r) 9
          have h2 : 9 * (r * ((8 * r) / 9)) ≤ 8 * r * r := by
            calc 9 * (r * ((8 * r) / 9)) = r * (9 * ((8 * r) / 9)) := by rw [← Nat.mul_assoc, Nat.mul_comm 9 r, Nat.mul_assoc]
              _ ≤ r * (8 * r) := Nat.mul_le_mul_left r h1
              _ = 8 * r * r := by rw [← Nat.mul_assoc, Nat.mul_comm r 8]
          have h3 : r * ((8 * r) / 9) ≤ 3 * u := by omega
          have hsub : r * ((8 * r) / 9) = (r - 1) * ((8 * r) / 9) + (8 * r) / 9 := by
            calc r * ((8 * r) / 9) = (r - 1 + 1) * ((8 * r) / 9) := by rw [Nat.sub_add_cancel (by omega)]
              _ = (r - 1) * ((8 * r) / 9) + (8 * r) / 9 := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hcnt1 := (countCop2_ge_c3 hq1 hq1_3 hq2 h12 hne35 hne37 (r - 1)).2 (by omega)
        have hcnt2 := (countCop2_ge_c3 hq1 hq1_3 hq2 h12 hne35 hne37 ((8 * r) / 9)).2 (by omega)
        have hcnt_sum : r < ((List.range (r - 1)).map (· + 1)).countP (fun x => x % q1 != 0 && x % q2 != 0) +
            ((List.range ((8 * r) / 9)).map (· + 1)).countP (fun x => x % q1 != 0 && x % q2 != 0) := by omega
        exact hr_not (inCleanClosure_of_pigeonhole_lt_p_c3 hq1 hq2 hp hr_prime hrp hr_cop
          (by omega : (8 * r) / 9 ≤ r - 1) hcnt_sum hprod hr_min)
    · -- Case 2: `p < r`
      have hpr : p < r := by omega
      by_cases hr_le_4q : r ≤ 4 * q1 * q2
      · -- Subcase 2A: `p < r ≤ 4 * q1 * q2`
        by_cases h8r2 : 8 * (r * r) ≤ 27 * u
        · exact hr_not (narrow_band_lower_half_contradict hq1 hq1_3 hq2 h12 hp h23 hne35 hne37
            hr_prime hpr hru hr_cop h8r2 hr_min)
        · -- `27 * u < 8 * r^2` => `r ≥ 37` => cascade to `B = r - 1` and apply `27/8` step!
          have hr37 : 37 ≤ r := by
            by_cases hlt : r ≤ 36
            · have : r * r ≤ 36 * 36 := Nat.mul_le_mul hlt hlt; omega
            · omega
          have hstab : ∀ s, 1 ≤ s → s ≤ r - 1 → Nat.gcd s u = 1 → IsStabilizer u s :=
            stabilizer_cascade_to_bound_three_primes hq1 hq1_3 hq2 h12 hp h23 hne35 hne37
              (by omega : r - 1 ≤ 4 * q1 * q2)
              (fun s hs1 hsle hcop => hr_min s hs1 (by omega) hcop)
              (r - 1) (Nat.le_refl _)
          have hr_eq : r - 1 + 1 = r := by omega
          rcases stabilizer_cascade_step_three_primes_27_8 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37
              (by omega : 36 ≤ r - 1) (by rw [hr_eq]; exact hr_prime) (by omega) (by omega)
              (by rw [hr_eq]; omega) hstab hr1 hru hr_cop with ⟨g, hg, hbound⟩
          rw [hr_eq] at hbound
          change 8 * r * ((g * r) % u) ≤ 27 * u at hbound
          have hy_lt_r : (g * r) % u < r := by
            have : 8 * r * ((g * r) % u) < 8 * r * r := by rw [Nat.mul_assoc 8 r r]; omega
            exact Nat.lt_of_mul_lt_mul_left this
          have hy1 : 1 ≤ (g * r) % u := by
            have hne : (g * r) % u ≠ 0 := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru; omega
          have hy_cop : Nat.gcd ((g * r) % u) u = 1 := by
            rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod, ← Nat.gcd_rec, Nat.gcd_comm]
            exact Nat.Coprime.mul_left hg.2.2.1 hr_cop
          have hy_in : InCleanClosure u ((g * r) % u) := hr_min _ hy1 hy_lt_r hy_cop
          exact not_inCleanClosure_of_stab_mul_c3 (by omega) hg hru hr_not hy_in
      · -- Subcase 2B: `4 * q1 * q2 < r`
        by_cases hp37 : 37 ≤ p
        · have hstab : ∀ s, 1 ≤ s → s ≤ p - 1 → Nat.gcd s u = 1 → IsStabilizer u s :=
            stabilizer_cascade_to_bound_two_primes (u := u) (q1 := q1) (q2 := q2) hu_odd (by omega)
              hq1 hq1_3 hq2 h12 hne35 (by omega)
              (fun s hs1 hsle hcop => hr_min s hs1 (by omega) hcop)
              (fun h hh1 hhle h1 h2 => (coprime_q1q2p_iff_c3 hq1 hq2 hp).mpr
                ⟨h1, h2, fun h0 => by have := Nat.le_of_dvd hh1 (Nat.dvd_of_mod_eq_zero h0); omega⟩)
              (p - 1) (Nat.le_refl _)
          rcases stabilizer_cascade_step_two_primes_four_u (u := u) (q1 := q1) (q2 := q2) hu_odd (by omega)
              hq1 hq1_3 hq2 (by omega) (by omega) (by omega : 36 ≤ p - 1) (by omega)
              (fun h hh1 hhle h1 h2 => (coprime_q1q2p_iff_c3 hq1 hq2 hp).mpr
                ⟨h1, h2, fun h0 => by have := Nat.le_of_dvd hh1 (Nat.dvd_of_mod_eq_zero h0); omega⟩)
              hstab hr1 hru hr_cop with ⟨g, hg, hbound⟩
          have hp_eq : p - 1 + 1 = p := by omega
          rw [hp_eq] at hbound
          have hy_le_4q : (g * r) % u ≤ 4 * q1 * q2 := by
            have h1 : p * ((g * r) % u) ≤ p * (4 * q1 * q2) := by
              calc p * ((g * r) % u) ≤ 4 * u := hbound
                _ = p * (4 * q1 * q2) := by
                  change 4 * (q1 * q2 * p) = p * (4 * q1 * q2)
                  rw [Nat.mul_comm p (4 * q1 * q2), Nat.mul_assoc 4 q1 q2, ← Nat.mul_assoc 4 (q1 * q2) p]
            exact Nat.le_of_mul_le_mul_left h1 (by omega)
          have hy1 : 1 ≤ (g * r) % u := by
            have hne := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru; omega
          have hy_cop : Nat.gcd ((g * r) % u) u = 1 := by
            rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod, ← Nat.gcd_rec, Nat.gcd_comm]
            exact Nat.Coprime.mul_left hg.2.2.1 hr_cop
          have hy_in : InCleanClosure u ((g * r) % u) := hr_min _ hy1 (by omega) hy_cop
          exact not_inCleanClosure_of_stab_mul_c3 (by omega) hg hru hr_not hy_in
        · -- `p < 37`, so `p < 37 ≤ 4 * q1 * q2 < r` (since `q1 * q2 ≥ 33` ⇒ `4 * q1 * q2 ≥ 132 ≥ 37`)!
          have h37_prime : IsPrime 37 := by
            refine ⟨by omega, fun d hd => ?_⟩
            have hle := Nat.le_of_dvd (by omega) hd
            have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by rw [hz] at hd; rcases hd with ⟨c, hc⟩; omega
            have : ∀ x ∈ List.range 38, 1 ≤ x → 37 % x = 0 → x = 1 ∨ x = 37 := by decide
            exact this d (List.mem_range.mpr (by omega)) hd_pos (Nat.mod_eq_zero_of_dvd hd)
          have h37_le_4q : 37 ≤ 4 * q1 * q2 := by
            have : 4 * 33 ≤ 4 * (q1 * q2) := Nat.mul_le_mul_left 4 hq12_ge33
            rw [← Nat.mul_assoc] at this; omega
          have hstab : ∀ s, 1 ≤ s → s ≤ 36 → Nat.gcd s u = 1 → IsStabilizer u s :=
            stabilizer_cascade_to_bound_three_primes hq1 hq1_3 hq2 h12 hp h23 hne35 hne37
              (by omega : 36 ≤ 4 * q1 * q2)
              (fun s hs1 hsle hcop => hr_min s hs1 (by omega) hcop)
              36 (Nat.le_refl _)
          rcases stabilizer_cascade_step_three_primes_four hq1 hq1_3 hq2 h12 hp h23 hne35 hne37
              (by omega : 12 ≤ 36) h37_prime (by omega) h37_le_4q hstab hr1 hru hr_cop with ⟨g, hg, hbound⟩
          change 37 * ((g * r) % u) ≤ 4 * u at hbound
          have hy_lt_4q : (g * r) % u < 4 * q1 * q2 := by
            have h1 : 37 * ((g * r) % u) < 37 * (4 * q1 * q2) := by
              have h2 : 4 * u < 37 * (4 * q1 * q2) := by
                have h3 : (4 * q1 * q2) * p < (4 * q1 * q2) * 37 :=
                  Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
                rw [Nat.mul_comm (4 * q1 * q2) 37] at h3
                have h4 : (4 * q1 * q2) * p = 4 * (q1 * q2 * p) := by
                  rw [Nat.mul_assoc 4 q1 q2, Nat.mul_assoc 4 (q1 * q2) p]
                omega
              omega
            exact Nat.lt_of_mul_lt_mul_left h1
          have hy1 : 1 ≤ (g * r) % u := by
            have hne : (g * r) % u ≠ 0 := coprime_mul_mod_ne_zero (by omega) hg.2.2.1 hr1 hru; omega
          have hy_cop : Nat.gcd ((g * r) % u) u = 1 := by
            rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod, ← Nat.gcd_rec, Nat.gcd_comm]
            exact Nat.Coprime.mul_left hg.2.2.1 hr_cop
          have hy_in : InCleanClosure u ((g * r) % u) := hr_min _ hy1 (by omega) hy_cop
          exact not_inCleanClosure_of_stab_mul_c3 (by omega) hg hru hr_not hy_in

/-- **GRAND THEOREM (100% Unconditional Resolution of ALL Three-Prime Moduli `ω(u) = 3`)**:
For EVERY triple of distinct odd primes `3 ≤ q1 < q2 < p`,
`InCleanClosure (q1 * q2 * p) = (ℤ / (q1 * q2 * p)ℤ)ˣ`. -/
theorem inCleanClosure_full_of_three_prime {q1 q2 p : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p) :
    ∀ a, 1 ≤ a → a < q1 * q2 * p → Nat.gcd a (q1 * q2 * p) = 1 → InCleanClosure (q1 * q2 * p) a := by
  by_cases h35 : q1 = 3 ∧ q2 = 5
  · rcases h35 with ⟨rfl, rfl⟩
    have hpo := odd_of_prime_ge3_c3 hp (by omega)
    exact inCleanClosure_full_of_fifteen_mul_prime hp (by omega)
  · by_cases h37 : q1 = 3 ∧ q2 = 7
    · rcases h37 with ⟨rfl, rfl⟩
      have hpo := odd_of_prime_ge3_c3 hp (by omega)
      have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
      exact inCleanClosure_full_of_twentyone_mul_prime hp (by omega)
    · by_cases hp_gt : 4 * q1 * q2 < p
      · exact inCleanClosure_full_of_three_prime_gt_four_mul hq1 hq1_3 hq2 h12 hp hp_gt
      · have hp_lt : p < 4 * q1 * q2 := by
          have hpo := odd_of_prime_ge3_c3 hp (by omega)
          have hev : (4 * q1 * q2) % 2 = 0 := by
            rw [Nat.mul_assoc 4 q1 q2, show 4 = 2 * 2 by rfl, Nat.mul_assoc 2 2, Nat.mul_mod_right]
          omega
        exact inCleanClosure_full_of_three_prime_narrow hq1 hq1_3 hq2 h12 hp h23 h35 h37 hp_lt

/-- **GRAND END-TO-END THEOREM (MathOverflow #516491 / OEIS A380328 for ALL `ω(q / 2) = 3`)**:
For EVERY `n ≥ 1` with `3 ∣ (2n - 1)`, EVERY valid period `q` with `q / 2 = q1 * q2 * p`
(`3 ≤ q1 < q2 < p` arbitrary distinct odd primes), and EVERY prime `p' ∣ (2n - 1)` with `p' ≤ 2q`,
we have `p' ∣ q`. -/
theorem divisibility_of_three_prime (n q q1 q2 p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hq_half : q / 2 = q1 * q2 * p) :
    ∀ p', IsPrime p' → p' ∣ (2 * n - 1) → p' ≤ 2 * q → p' ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (by
    rw [hq_half]
    exact inCleanClosure_full_of_three_prime hq1 hq1_3 hq2 h12 hp h23)

end OeisA380328
