import OeisA380328.HundredFiveStep
import OeisA380328.HundredFiveConditional

/-!
# Unconditional Cascade Steps & Single-Hypothesis Master Theorems for `u = 105 * p` (MO #516491)

This module completes the unconditional stabilizer cascade step machinery for `u = 105 * p`
(`p > 420` prime) and reduces the full MathOverflow #516491 divisibility theorem for
`u = 105 * p` to the **single** finite cold-start base `HasColdStart105 p 130`:

1. **Section 1**: Elementary `{3, 5, 7}` factoring (`B < p`), sharp `(B + 1)`-bin Dirichlet
   pigeonhole, modular inverses, dyadic stretching, and coprimality selection among 3 candidates.
2. **Section 2**: Unified `u = 105 * p` stabilizer cascade step (`stabilizer_cascade_step_105_gen`),
   closing all `M ≥ 3` cases unconditionally at `≤ 3 * u` and delegating `M = 1` to
   `HundredFiveStep.lean`.
3. **Section 3**: Unconditional cascade step theorems:
   - `hasFourUStep105_unconditional` (`HasFourUStep105 p 130`, for all primes `p ≥ 131`)
   - `has18_5Step105_unconditional` (`Has18_5Step105 p 378`, for all primes `p ≥ 379`).
-/

namespace OeisA380328

/-! ## Section 1: Elementary `{3, 5, 7}` Factoring (`B < p`), Sharp Pigeonhole & Modular Helpers -/

private theorem prime_3_m : IsPrime 3 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  have hpos : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by subst hz; rcases hd with ⟨k, hk⟩; simp at hk
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl <;> simp_all⟩

private theorem prime_5_m : IsPrime 5 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  have hpos : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by subst hz; rcases hd with ⟨k, hk⟩; simp at hk
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl | rfl | rfl <;> simp_all⟩

private theorem prime_7_m : IsPrime 7 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  have hpos : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by subst hz; rcases hd with ⟨k, hk⟩; simp at hk
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all⟩

private theorem odd_of_prime_ge3_m {q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) : q % 2 = 1 := by
  by_cases h0 : q % 2 = 0
  · have := hq.2 2 (Nat.dvd_of_mod_eq_zero h0); omega
  · omega

private theorem coprime_105p_iff_lt_p_m {p n : Nat} (hp : IsPrime p) (hn1 : 1 ≤ n) (hnp : n < p) :
    Nat.gcd n (105 * p) = 1 ↔ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · have hd : 3 ∣ Nat.gcd n (105 * p) :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_trans ⟨35, rfl⟩ (Nat.dvd_mul_right 105 p))
      rw [h] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    · have hd : 5 ∣ Nat.gcd n (105 * p) :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_trans ⟨21, rfl⟩ (Nat.dvd_mul_right 105 p))
      rw [h] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    · have hd : 7 ∣ Nat.gcd n (105 * p) :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_trans ⟨15, rfl⟩ (Nat.dvd_mul_right 105 p))
      rw [h] at hd; have := Nat.le_of_dvd (by omega) hd; omega
  · rintro ⟨h1, h2, h3⟩
    have hc3 : Nat.gcd n 3 = 1 := by
      rcases prime_3_m.2 (Nat.gcd n 3) (Nat.gcd_dvd_right n 3) with h | h
      · exact h
      · exfalso; rw [← h] at h1; exact h1 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left n 3))
    have hc5 : Nat.gcd n 5 = 1 := by
      rcases prime_5_m.2 (Nat.gcd n 5) (Nat.gcd_dvd_right n 5) with h | h
      · exact h
      · exfalso; rw [← h] at h2; exact h2 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left n 5))
    have hc7 : Nat.gcd n 7 = 1 := by
      rcases prime_7_m.2 (Nat.gcd n 7) (Nat.gcd_dvd_right n 7) with h | h
      · exact h
      · exfalso; rw [← h] at h3; exact h3 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left n 7))
    have hcp : Nat.gcd n p = 1 := by
      rcases hp.2 (Nat.gcd n p) (Nat.gcd_dvd_right n p) with h | h
      · exact h
      · exfalso; have := Nat.le_of_dvd hn1 (h ▸ Nat.gcd_dvd_left n p); omega
    have h105 : Nat.gcd n 105 = 1 := by
      show Nat.gcd n (3 * 5 * 7) = 1
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hc3 hc5) hc7
    exact Nat.Coprime.mul_right h105 hcp

private theorem dvd_of_dvd_mul_left_m {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c :=
  Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd

private theorem exists_eq_of_lt_bound_m : ∀ (N : Nat) (f : Nat → Nat),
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

private theorem dirichlet_sharp_m {u B a : Nat} (hB : 2 ≤ B) (hBu : B < u)
    (ha_cop : Nat.gcd a u = 1) :
    ∃ h, 1 ≤ h ∧ h ≤ B ∧ (h * a) % u ≠ 0 ∧
      ((B + 1) * ((h * a) % u) ≤ u ∨ (B + 1) * (u - (h * a) % u) ≤ u) := by
  have hha_ne0 : ∀ h, 1 ≤ h → h ≤ B → (h * a) % u ≠ 0 := by
    intro h hh1 hhB h0
    have hdvd : u ∣ a * h := by rw [Nat.mul_comm]; exact Nat.dvd_of_mod_eq_zero h0
    have hdu : u ∣ h := dvd_of_dvd_mul_left_m (by rw [Nat.gcd_comm]; exact ha_cop) hdvd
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
      rcases exists_eq_of_lt_bound_m (B - 1) g hg with ⟨j1, j2, hj12, hj2, heq_g⟩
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

private theorem factor_one_prime_m {q : Nat} (hq3 : 3 ≤ q) :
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

private theorem factor_105_m (h : Nat) (hh1 : 1 ≤ h) :
    ∃ v1 v2 v3 h0, h = 3 ^ v1 * 5 ^ v2 * 7 ^ v3 * h0 ∧
      h0 % 3 ≠ 0 ∧ h0 % 5 ≠ 0 ∧ h0 % 7 ≠ 0 ∧
      1 ≤ h0 ∧ h0 ≤ h ∧ 3 ^ v1 * 5 ^ v2 * 7 ^ v3 ≤ h := by
  rcases factor_one_prime_m (q := 3) (by omega) h hh1 with ⟨v1, m1, hm1_eq, hm1_3, hm1_pos, hm1_le, _⟩
  rcases factor_one_prime_m (q := 5) (by omega) m1 hm1_pos with ⟨v2, m2, hm2_eq, hm2_5, hm2_pos, hm2_le, _⟩
  rcases factor_one_prime_m (q := 7) (by omega) m2 hm2_pos with ⟨v3, h0, hh0_eq, hh0_7, hh0_pos, hh0_le, _⟩
  have hh_eq : h = 3 ^ v1 * 5 ^ v2 * 7 ^ v3 * h0 := by
    rw [hm1_eq, hm2_eq, hh0_eq, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hh0_3 : h0 % 3 ≠ 0 := fun h0' => hm1_3 (Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0') ⟨5 ^ v2 * 7 ^ v3, by rw [hm2_eq, hh0_eq, ← Nat.mul_assoc, Nat.mul_comm]⟩))
  have hh0_5 : h0 % 5 ≠ 0 := fun h0' => hm2_5 (Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0') ⟨7 ^ v3, by rw [hh0_eq, Nat.mul_comm]⟩))
  have hM_le : 3 ^ v1 * 5 ^ v2 * 7 ^ v3 ≤ h := by
    have : (3 ^ v1 * 5 ^ v2 * 7 ^ v3) * 1 ≤ (3 ^ v1 * 5 ^ v2 * 7 ^ v3) * h0 :=
      Nat.mul_le_mul_left _ hh0_pos
    rw [Nat.mul_one, ← hh_eq] at this; exact this
  exact ⟨v1, v2, v3, h0, hh_eq, hh0_3, hh0_5, hh0_7, hh0_pos, by omega, hM_le⟩

private theorem mod_inv_coprime_m {M c : Nat} (hM : 2 ≤ M) (hcop : Nat.gcd c M = 1) :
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
        have hM_dvd : M ∣ (y - x) := dvd_of_dvd_mul_left_m (by rw [Nat.gcd_comm]; exact hcop) hdvd_sub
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

private theorem dyadic_stretch_m {u B : Nat} (hu : 1 ≤ u) (hB : 1 ≤ B) :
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
        · have heq : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by rw [Nat.pow_succ, Nat.mul_assoc]
          rw [heq]; exact hm1
        · have heq : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by rw [Nat.pow_succ, Nat.mul_assoc]
          rw [heq]; exact hm2
      · exact ⟨0, by simp; exact hle, by simp; omega⟩
  intro d hk hd1 hle
  exact hstrong k k d (Nat.le_refl k) hk hd1 hle

private theorem pos_step_add_m {u M g0 a c1 d1 h t : Nat}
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

private theorem pos_step_sub_m {u M g0 a c1 d1 h t : Nat}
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

private theorem neg_step_sub_m {u M g0 a c1 d1 h t : Nat}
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

private theorem neg_step_add_m {u M g0 a c1 d1 h t : Nat}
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

private theorem two_remaining_primes_of_M_gt1_105_m {p v1' v2' v3' : Nat}
    (hp : IsPrime p) (hM_gt1 : 1 < 3 ^ v1' * 5 ^ v2' * 7 ^ v3') :
    ∃ r1 r2, IsPrime r1 ∧ 3 ≤ r1 ∧ IsPrime r2 ∧ 3 ≤ r2 ∧ r1 ≠ r2 ∧
      (∀ k, 1 ≤ k → k < p → Nat.gcd k (3 ^ v1' * 5 ^ v2' * 7 ^ v3') = 1 →
        (Nat.gcd k (105 * p) = 1 ↔ k % r1 ≠ 0 ∧ k % r2 ≠ 0)) := by
  have hdvd_not_zero : ∀ q k M, IsPrime q → q ∣ M → Nat.gcd k M = 1 → k % q ≠ 0 := by
    intro q k M hq hqM hcop h0
    have hd : q ∣ Nat.gcd k M := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) hqM
    rw [hcop] at hd; have := Nat.le_of_dvd (by omega) hd; have := hq.1; omega
  by_cases hv1 : 1 ≤ v1'
  · refine ⟨5, 7, prime_5_m, by omega, prime_7_m, by omega, by omega, fun k hk1 hkp hk => ?_⟩
    have h3M : 3 ∣ 3 ^ v1' * 5 ^ v2' * 7 ^ v3' := by
      have : 3 ∣ 3 ^ v1' := by
        have hv : v1' = (v1' - 1) + 1 := by omega
        rw [hv, Nat.pow_succ]; exact Nat.dvd_mul_left 3 _
      exact Nat.dvd_trans (Nat.dvd_trans this (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)
    rw [coprime_105p_iff_lt_p_m hp hk1 hkp]
    exact ⟨fun h => h.2, fun h => ⟨hdvd_not_zero 3 k _ prime_3_m h3M hk, h⟩⟩
  · by_cases hv2 : 1 ≤ v2'
    · refine ⟨3, 7, prime_3_m, by omega, prime_7_m, by omega, by omega, fun k hk1 hkp hk => ?_⟩
      have h5M : 5 ∣ 3 ^ v1' * 5 ^ v2' * 7 ^ v3' := by
        have : 5 ∣ 5 ^ v2' := by
          have hv : v2' = (v2' - 1) + 1 := by omega
          rw [hv, Nat.pow_succ]; exact Nat.dvd_mul_left 5 _
        exact Nat.dvd_trans (Nat.dvd_trans this (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
      rw [coprime_105p_iff_lt_p_m hp hk1 hkp]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hdvd_not_zero 5 k _ prime_5_m h5M hk, h.2⟩⟩
    · have hv3 : 1 ≤ v3' := by
        have h1 : v1' = 0 := by omega
        have h2 : v2' = 0 := by omega
        subst h1; subst h2
        by_cases h3 : v3' = 0
        · subst h3; simp at hM_gt1
        · omega
      refine ⟨3, 5, prime_3_m, by omega, prime_5_m, by omega, by omega, fun k hk1 hkp hk => ?_⟩
      have h7M : 7 ∣ 3 ^ v1' * 5 ^ v2' * 7 ^ v3' := by
        have : 7 ∣ 7 ^ v3' := by
          have hv : v3' = (v3' - 1) + 1 := by omega
          rw [hv, Nat.pow_succ]; exact Nat.dvd_mul_left 7 _
        exact Nat.dvd_trans this (Nat.dvd_mul_left _ _)
      rw [coprime_105p_iff_lt_p_m hp hk1 hkp]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hdvd_not_zero 7 k _ prime_7_m h7M hk⟩⟩

private theorem pick_coprime_three_step_m {r1 r2 M k : Nat}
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
    have hro := odd_of_prime_ge3_m hr hr3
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
        exact hMr (Nat.mod_eq_zero_of_dvd (dvd_of_dvd_mul_left_m h2r hd))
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

/-! ## Section 2: Unified `u = 105 * p` Stabilizer Cascade Step (`M = 1` and `M ≥ 3`) -/

set_option maxHeartbeats 800000 in
/-- **Unified `u = 105 * p` Stabilizer Cascade Step** (`3 * den < num`, `12 ≤ B < p`).
Handles `M = 1` via `hsolve3u` and closes ALL `M ≥ 3` cases unconditionally at `≤ 3 * u`. -/
theorem stabilizer_cascade_step_105_gen {p B num den a : Nat}
    (hp : IsPrime p) (hp11 : 11 ≤ p)
    (hB12 : 12 ≤ B) (hBp : B < p)
    (_hden_pos : 1 ≤ den) (h3_lt : 3 * den < num)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s)
    (hsolve3u : ∀ d1 g0, 1 ≤ d1 → (B + 1) * d1 ≤ 3 * (105 * p) →
      IsStabilizer (105 * p) g0 → (g0 * a) % (105 * p) + d1 = 105 * p →
      ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p))
    (_ha1 : 1 ≤ a) (_hau : a < 105 * p) (ha_cop : Nat.gcd a (105 * p) = 1) :
    ∃ g, IsStabilizer (105 * p) g ∧ den * (B + 1) * ((g * a) % (105 * p)) ≤ num * (105 * p) := by
  let u := 105 * p
  have hpo := odd_of_prime_ge3_m hp (by omega)
  have hu_odd : u % 2 = 1 := by
    change (105 * p) % 2 = 1
    rw [Nat.mul_mod, hpo]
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
  rcases dirichlet_sharp_m (by omega : 2 ≤ B) hBu ha_cop with ⟨h, hh1, hhB, hha_ne0, hdiff⟩
  -- Step 2: Factor `h = 3^v1 * 5^v2 * 7^v3 * h0` (since `h ≤ B < p`, `p ∤ h`!)
  rcases factor_105_m h hh1 with ⟨v1, v2, v3, h0, hh_eq, hh0_3, hh0_5, hh0_7, hh01, hh0_le, hM0_le⟩
  have hst_h0 : IsStabilizer u h0 :=
    hstab h0 hh01 (by omega) ((coprime_105p_iff_lt_p_m hp hh01 (by omega)).mpr ⟨hh0_3, hh0_5, hh0_7⟩)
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
      (v1' = 0 ∨ c % 3 ≠ 0) → (v2' = 0 ∨ c % 5 ≠ 0) → (v3' = 0 ∨ c % 7 ≠ 0) →
      Nat.gcd c (3 ^ v1' * 5 ^ v2' * 7 ^ v3') = 1 := by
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
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (hpow 3 v1' prime_3_m hv1) (hpow 5 v2' prime_5_m hv2)) (hpow 7 v3' prime_7_m hv3)
  have h_M_ge3 : ∀ {v1' v2' v3'}, 1 < 3 ^ v1' * 5 ^ v2' * 7 ^ v3' → 3 ≤ 3 ^ v1' * 5 ^ v2' * 7 ^ v3' := by
    intro v1' v2' v3' hgt
    have hodd : (3 ^ v1' * 5 ^ v2' * 7 ^ v3') % 2 = 1 := by
      rw [Nat.mul_mod (3 ^ v1' * 5 ^ v2'), Nat.mul_mod (3 ^ v1'), h_pow_odd 3 v1' rfl, h_pow_odd 5 v2' rfl, h_pow_odd 7 v3' rfl]
    omega
  -- Helper for `3 * M ≤ B + 1` (works identically for BOTH Pos and Neg!)
  have h_small_M : ∀ (isPos : Bool) (v1' v2' v3' c1 d1 : Nat),
      let M := 3 ^ v1' * 5 ^ v2' * 7 ^ v3'
      1 < M → 3 * M ≤ B + 1 → Nat.gcd c1 M = 1 →
      1 ≤ d1 → (B + 1) * d1 ≤ u →
      (if isPos then M * x = c1 * u + d1 else M * x + d1 = c1 * u) →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro isPos v1' v2' v3' c1 d1 M hM_gt1 h3M_le hc1_cop hd1_pos hBd1 heq1
    have hM_odd : M % 2 = 1 := by
      dsimp only [M]; rw [Nat.mul_mod (3 ^ v1' * 5 ^ v2'), Nat.mul_mod (3 ^ v1'), h_pow_odd 3 v1' rfl, h_pow_odd 5 v2' rfl, h_pow_odd 7 v3' rfl]
    have hM_ge3 : 3 ≤ M := h_M_ge3 hM_gt1
    have h2_cop_M : Nat.gcd 2 M = 1 := by
      have hd : Nat.gcd 2 M ∣ 2 := Nat.gcd_dvd_left 2 M
      have hM : Nat.gcd 2 M ∣ M := Nat.gcd_dvd_right 2 M
      have hle := Nat.le_of_dvd (by omega) hd
      have hpos : 1 ≤ Nat.gcd 2 M := Nat.pos_of_ne_zero fun hz => by have := (Nat.gcd_eq_zero_iff.mp hz).1; omega
      by_cases h2 : Nat.gcd 2 M = 2
      · rw [h2] at hM; rcases hM with ⟨k, hk⟩; omega
      · omega
    rcases dyadic_stretch_m (by omega) (by omega : 1 ≤ B) (u - (B + 1) * d1) d1 rfl hd1_pos hBd1 with
      ⟨m, hBD_le, hu_lt_2BD⟩
    let D := 2 ^ m * d1
    have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
    let g_s := ((2 ^ m % u) * h0) % u
    have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow (by omega) hst2 m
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
    rcases mod_inv_coprime_m (by omega : 2 ≤ M) h2c'_cop with ⟨t_pos, ht_pos, ht_lt, ht_cop, ht_mod⟩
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
    rcases two_remaining_primes_of_M_gt1_105_m hp hM_gt1 with
      ⟨r1, r2, hr1, hr1_3, hr2, hr2_3, _, hr_iff⟩
    have hsurv : ∃ k, k_base ≤ k ∧ k ≤ k_top ∧ k % M = target ∧ Nat.gcd k u = 1 := by
      rcases pick_coprime_three_step_m hr1 hr1_3 hr2 hr2_3 hk_base_cop with h | h | h
      · exact ⟨k_base, Nat.le_refl _, by omega, hk_base_mod, (hr_iff k_base hk_base_pos (by omega) hk_base_cop).mpr h⟩
      · have hcop1 : Nat.gcd (k_base + M) M = 1 := by
          rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact hk_base_cop
        exact ⟨k_base + M, by omega, by omega, by rw [Nat.add_mod_right, hk_base_mod],
          (hr_iff _ (by omega) (by omega) hcop1).mpr h⟩
      · have hcop2 : Nat.gcd (k_base + 2 * M) M = 1 := by
          have : (k_base + 2 * M) % M = k_base % M := Nat.add_mul_mod_self_right k_base 2 M
          rw [Nat.gcd_comm, Nat.gcd_rec, this, ← Nat.gcd_rec, Nat.gcd_comm]; exact hk_base_cop
        exact ⟨k_base + 2 * M, by omega, by omega, by rw [Nat.add_mul_mod_self_right, hk_base_mod],
          (hr_iff _ (by omega) (by omega) hcop2).mpr h⟩
    rcases hsurv with ⟨k, hk_lo, hk_hi_k, hk_mod, hk_cop⟩
    have hst_k : IsStabilizer u k := hstab k (by omega) (by omega) hk_cop
    have hst_2k : IsStabilizer u ((2 * k) % u) := isStabilizer_mul (by omega) hst2 hst_k
    have h2k_lt_u : 2 * k < u := by omega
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
    cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq' h2k_mod_M
      by_cases hlt : 2 * k * D < u
      · rcases (neg_step_sub_m hu3 (by omega) hst_gs hst_2k_direct heq' (by omega) (by omega) h2k_mod_M).1 (by rw [Nat.one_mul]; exact hlt) with ⟨g, hsg, hga⟩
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
        rcases (neg_step_sub_m hu3 (by omega) hst_gs hst_2k_direct heq' (by omega) (by omega) h2k_mod_M).2 hgt hlt_Mu with ⟨g1, hsg1, hg1⟩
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
        exact hsolve3u _ g1 hdn_pos h3dn hsg1 hg1
    · simp only [↓reduceIte] at heq' h2k_mod_M
      by_cases hlt : 2 * k * D < u
      · rcases (pos_step_sub_m hu3 (by omega) hst_gs hst_2k_direct heq' (by omega) (by omega) h2k_mod_M).1 (by rw [Nat.one_mul]; exact hlt) with ⟨g1, hsg1, hg1⟩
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
        exact hsolve3u _ g1 hdn_pos h3dn hsg1 hg1
      · have hgt : 1 * u < 2 * k * D := by rw [Nat.one_mul]; omega
        have hlt_Mu : 2 * k * D - 1 * u < M * u := by
          rw [Nat.one_mul]
          have : (B + 1) * (2 * k * D - u) < (B + 1) * (M * u) := by
            have : 3 * M * u < (B + 1) * (M * u) := by
              rw [Nat.mul_assoc 3 M u]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
            omega
          exact Nat.lt_of_mul_lt_mul_left this
        rcases (pos_step_sub_m hu3 (by omega) hst_gs hst_2k_direct heq' (by omega) (by omega) h2k_mod_M).2 hgt hlt_Mu with ⟨g, hsg, hga⟩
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
      let M := 3 ^ v1' * 5 ^ v2' * 7 ^ v3'
      1 < M → M ≤ B → B + 1 < 3 * M → Nat.gcd c1 M = 1 →
      1 ≤ d1 → (B + 1) * d1 ≤ u →
      (if isPos then M * x = c1 * u + d1 else M * x + d1 = c1 * u) →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro isPos v1' v2' v3' c1 d1 M hM_gt1 hM_le_B hB_lt_3M hc1_cop hd1_pos hBd1 heq1
    have hM_odd : M % 2 = 1 := by
      dsimp only [M]; rw [Nat.mul_mod (3 ^ v1' * 5 ^ v2'), Nat.mul_mod (3 ^ v1'), h_pow_odd 3 v1' rfl, h_pow_odd 5 v2' rfl, h_pow_odd 7 v3' rfl]
    have hM_ge3 : 3 ≤ M := h_M_ge3 hM_gt1
    rcases mod_inv_coprime_m (by omega : 2 ≤ M) hc1_cop with ⟨h1, hh1_pos, hh1_lt, hh1_cop, hh1c⟩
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
        rcases (neg_step_sub_m hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod).1 (by rw [Nat.one_mul]; exact hkd_lt) with ⟨g, hsg, hga⟩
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
        rcases (pos_step_sub_m hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod).1 (by rw [Nat.one_mul]; exact hkd_lt) with ⟨g1, hsg1, hg1⟩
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
        exact hsolve3u _ g1 hdn_pos h3dn hsg1 hg1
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
        rcases neg_step_add_m hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod hlt_Mu with ⟨g1, hsg1, hg1⟩
        rw [Nat.one_mul] at hg1
        have hdn_pos : 1 ≤ (u + k * d1) / M := by
          by_cases hz : (u + k * d1) / M = 0
          · rw [hz, Nat.add_zero] at hg1; have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
          · exact Nat.pos_of_ne_zero hz
        exact hsolve3u _ g1 hdn_pos hbound hsg1 hg1
      · simp only [↓reduceIte] at heq1 hk_mod
        rcases pos_step_add_m hu3 (by omega) hst_h0 hst_k heq1 hd1_pos (by omega) (by omega) hk_mod hlt_Mu with ⟨g, hsg, hga⟩
        rw [Nat.one_mul] at hga
        exact ⟨g, hsg, h3u_le _ (by rw [hga]; exact hbound)⟩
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
    rcases two_remaining_primes_of_M_gt1_105_m hp hM_gt1 with
      ⟨r1, r2, hr1, hr1_3, hr2, hr2_3, hr_ne, hr_iff⟩
    have hr_not_dvd_M : ∀ k r, IsPrime r → Nat.gcd k M = 1 → k % r = 0 → M % r ≠ 0 := by
      intro k r hr hkM hk0 hM0
      have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hk0) (Nat.dvd_of_mod_eq_zero hM0)
      rw [hkM] at hd; have := Nat.le_of_dvd (by omega) hd; have := hr.1; omega
    by_cases ha0_u : Nat.gcd a0 u = 1
    · exact hwin_sub1 a0 ha0_pos (by omega) ha0_u ha0_mod
    · by_cases ha1_ok : a0 + M ≤ B ∧ Nat.gcd (a0 + M) u = 1
      · exact hwin_sub1 (a0 + M) (by omega) ha1_ok.1 ha1_ok.2
          (by rw [Nat.add_mul, Nat.mul_comm M c1, Nat.add_mul_mod_self_right, ha0_mod])
      · by_cases ha2_ok : a0 + 2 * M ≤ B ∧ Nat.gcd (a0 + 2 * M) u = 1
        · exact hwin_sub1 (a0 + 2 * M) (by omega) ha2_ok.1 ha2_ok.2
            (by rw [Nat.add_mul, Nat.mul_assoc 2 M c1, Nat.mul_comm 2 (M * c1), Nat.mul_assoc M c1 2,
                    Nat.mul_comm M (c1 * 2), Nat.add_mul_mod_self_right, ha0_mod])
        · have ha2_gt_B : B < a0 + 2 * M := by
            by_cases hle : a0 + 2 * M ≤ B
            · exfalso
              rcases pick_coprime_three_step_m hr1 hr1_3 hr2 hr2_3 ha0_cop with h | h | h
              · exact ha0_u ((hr_iff a0 ha0_pos (by omega) ha0_cop).mpr h)
              · have hcop1 : Nat.gcd (a0 + M) M = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha0_cop
                exact ha1_ok ⟨by omega, (hr_iff _ (by omega) (by omega) hcop1).mpr h⟩
              · have hcop2 : Nat.gcd (a0 + 2 * M) M = 1 := by
                  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mul_mod_self_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha0_cop
                exact ha2_ok ⟨hle, (hr_iff _ (by omega) (by omega) hcop2).mpr h⟩
            · omega
          by_cases hb0_u : Nat.gcd b0 u = 1
          · exact hwin_add1 b0 hb0_pos (by omega) hb0_u hb0_mod (by omega)
          · have hnot_both : ∀ r, IsPrime r → a0 % r = 0 → b0 % r = 0 → False := by
              intro r hr ha0r hb0r
              have hMr : M % r = 0 := by rw [← hab_sum, Nat.add_mod, ha0r, hb0r]; simp
              exact hr_not_dvd_M a0 r hr ha0_cop ha0r hMr
            have hdisj : (a0 % r1 = 0 ∧ b0 % r2 = 0) ∨ (a0 % r2 = 0 ∧ b0 % r1 = 0) := by
              have ha0_f : ¬ (a0 % r1 ≠ 0 ∧ a0 % r2 ≠ 0) := fun h => ha0_u ((hr_iff a0 ha0_pos (by omega) ha0_cop).mpr h)
              have hb0_f : ¬ (b0 % r1 ≠ 0 ∧ b0 % r2 ≠ 0) := fun h => hb0_u ((hr_iff b0 hb0_pos (by omega) hb0_cop).mpr h)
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
            have ha1_gt_B : B < a0 + M := by
              by_cases hle : a0 + M ≤ B
              · exfalso
                have hcop1 : Nat.gcd (a0 + M) M = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha0_cop
                have ha1_cop_u : Nat.gcd (a0 + M) u = 1 := by
                  apply (hr_iff (a0 + M) (by omega) (by omega) hcop1).mpr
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
                      exact hr_not_dvd_M b0 r' hr' hb0_cop hbr' (Nat.mod_eq_zero_of_dvd (dvd_of_dvd_mul_left_m h2r' (Nat.dvd_of_mod_eq_zero h2M)))
                  rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact hchk r1 r2 hr1 hr1_3 hr2 hr2_3 h1 h2
                  · exact (hchk r2 r1 hr2 hr2_3 hr1 hr1_3 h1 h2).symm
                exact absurd ⟨hle, ha1_cop_u⟩ ha1_ok
              · omega
            by_cases hb1_le_B : b0 + M ≤ B
            · have hcop1 : Nat.gcd (b0 + M) M = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact hb0_cop
              have hb1_cop_u : Nat.gcd (b0 + M) u = 1 := by
                apply (hr_iff (b0 + M) (by omega) (by omega) hcop1).mpr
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
                    exact hr_not_dvd_M a0 r hr ha0_cop har (Nat.mod_eq_zero_of_dvd (dvd_of_dvd_mul_left_m h2r (Nat.dvd_of_mod_eq_zero h2M)))
                  · rw [Nat.add_mod, hbr', Nat.zero_add, Nat.mod_mod] at h0
                    exact hr_not_dvd_M b0 r' hr' hb0_cop hbr' h0
                rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hchk r1 r2 hr1 hr1_3 hr2 hr2_3 h1 h2
                · exact (hchk r2 r1 hr2 hr2_3 hr1 hr1_3 h1 h2).symm
              exact hwin_add1 (b0 + M) (by omega) hb1_le_B hb1_cop_u
                (by rw [Nat.add_mul, Nat.mul_comm M c1, Nat.add_mul_mod_self_right, hb0_mod]) (by omega)
            · have h2Bp1_le_3M : 2 * (B + 1) ≤ 3 * M := by omega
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
                  apply (hr_iff k hk_pos (by omega) hk_cop_M).mpr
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
                  rcases (neg_step_sub_m hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod).1 hkd_lt with ⟨g, hsg, hga⟩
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
                  rcases (pos_step_sub_m hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod).1 hkd_lt with ⟨g1, hsg1, hg1⟩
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
                  exact hsolve3u _ g1 hdn_pos h3dn hsg1 (by simpa only [Nat.one_mul] using hg1)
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
                  apply (hr_iff k hk_pos (by omega) hk_cop_M).mpr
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
                  rcases neg_step_add_m hu3 (by omega) hst_h0 hst_k heq1 (by omega) (by omega) hk_mod hlt_Mu with ⟨g1, hsg1, hg1⟩
                  have hdn_pos : 1 ≤ (2 * u + k * d1) / M := by
                    by_cases hz : (2 * u + k * d1) / M = 0
                    · rw [hz, Nat.add_zero, Nat.one_mul] at hg1; have := Nat.mod_lt (g1 * a) (by omega : 0 < u); omega
                    · exact Nat.pos_of_ne_zero hz
                  exact hsolve3u _ g1 hdn_pos hbound hsg1 (by simpa only [Nat.one_mul] using hg1)
                · simp only [↓reduceIte] at heq1 hk_mod
                  rcases pos_step_add_m hu3 (by omega) hst_h0 hst_k heq1 hd1_pos (by omega) (by omega) hk_mod hlt_Mu with ⟨g, hsg, hga⟩
                  exact ⟨g, hsg, h3u_le _ (by rw [hga]; exact hbound)⟩
  -- Step 3: Dispatch on Positive vs Negative branch from Dirichlet pigeonhole!
  rcases hdiff with hpos_dir | hneg_dir
  · let d0 := (h * a) % u
    have hd0_pos : 1 ≤ d0 := Nat.pos_of_ne_zero hha_ne0
    have hM0x_mod : ((3 ^ v1 * 5 ^ v2 * 7 ^ v3) * x) % u = d0 := by
      change ((3 ^ v1 * 5 ^ v2 * 7 ^ v3) * ((h0 * a) % u)) % u = (h * a) % u
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← hh_eq]
    let c0 := ((3 ^ v1 * 5 ^ v2 * 7 ^ v3) * x) / u
    have heq0 : (3 ^ v1 * 5 ^ v2 * 7 ^ v3) * x = c0 * u + d0 := by
      have hdiv := Nat.div_add_mod ((3 ^ v1 * 5 ^ v2 * 7 ^ v3) * x) u
      rw [hM0x_mod, Nat.mul_comm u c0] at hdiv; exact hdiv.symm
    rcases h_reduce_q 3 (by omega) v1 c0 with ⟨v1', c_m1, hv1'_le, hc0_m1, hv1'_or⟩
    rcases h_reduce_q 5 (by omega) v2 c_m1 with ⟨v2', c_m2, hv2'_le, hcm1_m2, hv2'_or⟩
    rcases h_reduce_q 7 (by omega) v3 c_m2 with ⟨v3', c1, hv3'_le, hcm2_c1, hv3'_or⟩
    let M := 3 ^ v1' * 5 ^ v2' * 7 ^ v3'
    let G := 3 ^ (v1 - v1') * 5 ^ (v2 - v2') * 7 ^ (v3 - v3')
    have hG_pos : 1 ≤ G := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
    have hM0_eq : 3 ^ v1 * 5 ^ v2 * 7 ^ v3 = G * M := by
      have h1 : 3 ^ v1 = 3 ^ (v1 - v1') * 3 ^ v1' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv1'_le]
      have h2 : 5 ^ v2 = 5 ^ (v2 - v2') * 5 ^ v2' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv2'_le]
      have h3 : 7 ^ v3 = 7 ^ (v3 - v3') * 7 ^ v3' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv3'_le]
      have h12' : 3 ^ v1 * 5 ^ v2 = (3 ^ (v1 - v1') * 5 ^ (v2 - v2')) * (3 ^ v1' * 5 ^ v2') := by
        rw [h1, h2, Nat.mul_assoc, ← Nat.mul_assoc (3 ^ v1'), Nat.mul_comm (3 ^ v1') (5 ^ (v2 - v2')),
            Nat.mul_assoc (5 ^ (v2 - v2')), ← Nat.mul_assoc]
      calc 3 ^ v1 * 5 ^ v2 * 7 ^ v3
          = ((3 ^ (v1 - v1') * 5 ^ (v2 - v2')) * (3 ^ v1' * 5 ^ v2')) * (7 ^ (v3 - v3') * 7 ^ v3') := by rw [h12', h3]
        _ = ((3 ^ (v1 - v1') * 5 ^ (v2 - v2')) * 7 ^ (v3 - v3')) * ((3 ^ v1' * 5 ^ v2') * 7 ^ v3') := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (3 ^ v1' * 5 ^ v2'), Nat.mul_comm (3 ^ v1' * 5 ^ v2') (7 ^ (v3 - v3')),
                Nat.mul_assoc (7 ^ (v3 - v3')), ← Nat.mul_assoc]
    have hc0_eq : c0 = G * c1 := by
      calc c0 = 3 ^ (v1 - v1') * (5 ^ (v2 - v2') * (7 ^ (v3 - v3') * c1)) := by rw [hc0_m1, hcm1_m2, hcm2_c1]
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
    have hv1'_or' : v1' = 0 ∨ c1 % 3 ≠ 0 := by
      rcases hv1'_or with h0 | hne; · exact Or.inl h0
      · right; intro h0'; exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0')
          ⟨5 ^ (v2 - v2') * 7 ^ (v3 - v3'), by rw [hcm1_m2, hcm2_c1, ← Nat.mul_assoc, Nat.mul_comm]⟩))
    have hv2'_or' : v2' = 0 ∨ c1 % 5 ≠ 0 := by
      rcases hv2'_or with h0 | hne; · exact Or.inl h0
      · right; intro h0'; exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0')
          ⟨7 ^ (v3 - v3'), by rw [hcm2_c1, Nat.mul_comm]⟩))
    have hM_le_B : M ≤ B := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < 3) hv1'_le) (Nat.pow_le_pow_right (by omega : 0 < 5) hv2'_le))
        (Nat.pow_le_pow_right (by omega : 0 < 7) hv3'_le)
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
    have hM0x_mod : ((3 ^ v1 * 5 ^ v2 * 7 ^ v3) * x) % u = (h * a) % u := by
      change ((3 ^ v1 * 5 ^ v2 * 7 ^ v3) * ((h0 * a) % u)) % u = (h * a) % u
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← hh_eq]
    let c0 := ((3 ^ v1 * 5 ^ v2 * 7 ^ v3) * x) / u + 1
    have heq0 : (3 ^ v1 * 5 ^ v2 * 7 ^ v3) * x + d0 = c0 * u := by
      have hdiv := Nat.div_add_mod ((3 ^ v1 * 5 ^ v2 * 7 ^ v3) * x) u
      rw [hM0x_mod] at hdiv
      show (3 ^ v1 * 5 ^ v2 * 7 ^ v3) * x + (u - (h * a) % u) = (((3 ^ v1 * 5 ^ v2 * 7 ^ v3) * x) / u + 1) * u
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ u]; omega
    rcases h_reduce_q 3 (by omega) v1 c0 with ⟨v1', c_m1, hv1'_le, hc0_m1, hv1'_or⟩
    rcases h_reduce_q 5 (by omega) v2 c_m1 with ⟨v2', c_m2, hv2'_le, hcm1_m2, hv2'_or⟩
    rcases h_reduce_q 7 (by omega) v3 c_m2 with ⟨v3', c1, hv3'_le, hcm2_c1, hv3'_or⟩
    let M := 3 ^ v1' * 5 ^ v2' * 7 ^ v3'
    let G := 3 ^ (v1 - v1') * 5 ^ (v2 - v2') * 7 ^ (v3 - v3')
    have hG_pos : 1 ≤ G := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
    have hM0_eq : 3 ^ v1 * 5 ^ v2 * 7 ^ v3 = G * M := by
      have h1 : 3 ^ v1 = 3 ^ (v1 - v1') * 3 ^ v1' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv1'_le]
      have h2 : 5 ^ v2 = 5 ^ (v2 - v2') * 5 ^ v2' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv2'_le]
      have h3 : 7 ^ v3 = 7 ^ (v3 - v3') * 7 ^ v3' := by rw [← Nat.pow_add, Nat.sub_add_cancel hv3'_le]
      have h12' : 3 ^ v1 * 5 ^ v2 = (3 ^ (v1 - v1') * 5 ^ (v2 - v2')) * (3 ^ v1' * 5 ^ v2') := by
        rw [h1, h2, Nat.mul_assoc, ← Nat.mul_assoc (3 ^ v1'), Nat.mul_comm (3 ^ v1') (5 ^ (v2 - v2')),
            Nat.mul_assoc (5 ^ (v2 - v2')), ← Nat.mul_assoc]
      calc 3 ^ v1 * 5 ^ v2 * 7 ^ v3
          = ((3 ^ (v1 - v1') * 5 ^ (v2 - v2')) * (3 ^ v1' * 5 ^ v2')) * (7 ^ (v3 - v3') * 7 ^ v3') := by rw [h12', h3]
        _ = ((3 ^ (v1 - v1') * 5 ^ (v2 - v2')) * 7 ^ (v3 - v3')) * ((3 ^ v1' * 5 ^ v2') * 7 ^ v3') := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (3 ^ v1' * 5 ^ v2'), Nat.mul_comm (3 ^ v1' * 5 ^ v2') (7 ^ (v3 - v3')),
                Nat.mul_assoc (7 ^ (v3 - v3')), ← Nat.mul_assoc]
    have hc0_eq : c0 = G * c1 := by
      calc c0 = 3 ^ (v1 - v1') * (5 ^ (v2 - v2') * (7 ^ (v3 - v3') * c1)) := by rw [hc0_m1, hcm1_m2, hcm2_c1]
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
    have hv1'_or' : v1' = 0 ∨ c1 % 3 ≠ 0 := by
      rcases hv1'_or with h0 | hne; · exact Or.inl h0
      · right; intro h0'; exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0')
          ⟨5 ^ (v2 - v2') * 7 ^ (v3 - v3'), by rw [hcm1_m2, hcm2_c1, ← Nat.mul_assoc, Nat.mul_comm]⟩))
    have hv2'_or' : v2' = 0 ∨ c1 % 5 ≠ 0 := by
      rcases hv2'_or with h0 | hne; · exact Or.inl h0
      · right; intro h0'; exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0')
          ⟨7 ^ (v3 - v3'), by rw [hcm2_c1, Nat.mul_comm]⟩))
    have hM_le_B : M ≤ B := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < 3) hv1'_le) (Nat.pow_le_pow_right (by omega : 0 < 5) hv2'_le))
        (Nat.pow_le_pow_right (by omega : 0 < 7) hv3'_le)
      exact Nat.le_trans h1 (Nat.le_trans hM0_le hhB)
    by_cases hM1 : M = 1
    · rw [hM1, Nat.one_mul] at heq1
      have hc1_eq1 : c1 = 1 := by
        have hd1_lt_u : d1 < u := by
          have : 2 * d1 ≤ (B + 1) * d1 := Nat.mul_le_mul_right d1 (by omega); omega
        by_cases h0 : c1 = 0
        · rw [h0, Nat.zero_mul] at heq1; omega
        · by_cases h2 : 2 ≤ c1
          · have : 2 * u ≤ c1 * u := Nat.mul_le_mul_right u h2; omega
          · omega
      rw [hc1_eq1, Nat.one_mul] at heq1
      exact hsolve3u d1 h0 hd1_pos (by omega) hst_h0 heq1
    · have hM_gt1 : 1 < M := by
        have : 1 ≤ M := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
        omega
      have hc1_cop : Nat.gcd c1 M = 1 := h_mk_cop hv1'_or' hv2'_or' hv3'_or
      by_cases h3M : 3 * M ≤ B + 1
      · exact h_small_M false v1' v2' v3' c1 d1 hM_gt1 h3M hc1_cop hd1_pos hBd1 heq1
      · exact h_large_M false v1' v2' v3' c1 d1 hM_gt1 hM_le_B (by omega) hc1_cop hd1_pos hBd1 heq1

/-! ## Section 3: Unconditional `4 * u` and `(18 / 5) * u` Cascade Step Theorems for `u = 105 * p` -/

/-- Modular `(18 / 5) * u` stabilizer cascade step interface for `u = 105 * p` (`B1 ≤ B < p`). -/
def Has18_5Step105 (p B1 : Nat) : Prop :=
  ∀ B, B1 ≤ B → B < p →
    (∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s) →
    ∀ a, 1 ≤ a → a < 105 * p → Nat.gcd a (105 * p) = 1 →
      ∃ g, IsStabilizer (105 * p) g ∧ 5 * (B + 1) * ((g * a) % (105 * p)) ≤ 18 * (105 * p)

/-- **Unconditional `4 * u` Stabilizer Cascade Step for `u = 105 * p`** (`B ≥ 130`, `B < p`). -/
theorem hasFourUStep105_unconditional {p : Nat} (hp : IsPrime p) (hp131 : 131 ≤ p) :
    HasFourUStep105 p 130 := by
  intro B hB130 hBp hstab a ha1 hau ha_cop
  have h := stabilizer_cascade_step_105_gen (num := 4) (den := 1) hp (by omega) (by omega) hBp
    (by omega) (by omega) hstab
    (fun d1 g0 hd1 h3d hst_g0 hx => by
      rcases solve_neg_M1_105_four_u hp (by omega) hB130 hBp ha_cop hstab hst_g0 hd1 h3d hx with
        ⟨g, hsg, hgb⟩
      exact ⟨g, hsg, by simpa only [Nat.one_mul] using hgb⟩)
    ha1 hau ha_cop
  rcases h with ⟨g, hsg, hgb⟩
  exact ⟨g, hsg, by simpa only [Nat.one_mul] using hgb⟩

/-- **Unconditional `(18 / 5) * u` Stabilizer Cascade Step for `u = 105 * p`** (`B ≥ 378`, `B < p`). -/
theorem has18_5Step105_unconditional {p : Nat} (hp : IsPrime p) (hp379 : 379 ≤ p) :
    Has18_5Step105 p 378 := by
  intro B hB378 hBp hstab a ha1 hau ha_cop
  exact stabilizer_cascade_step_105_gen (num := 18) (den := 5) hp (by omega) (by omega) hBp
    (by omega) (by omega) hstab
    (fun d1 g0 hd1 h3d hst_g0 hx =>
      solve_neg_M1_105_18_5 hp (by omega) hB378 hBp ha_cop hstab hst_g0 hd1 h3d hx)
    ha1 hau ha_cop

/-! ## Section 4: `(18 / 5) * u` Multi-Shift Pigeonhole Contradiction (`r ≥ 379`) -/

private def cop105m (x : Nat) : Bool :=
  x % 3 != 0 && x % 5 != 0 && x % 7 != 0

private theorem cop105m_eq_true_iff (x : Nat) : cop105m x = true ↔ Nat.gcd x 105 = 1 := by
  unfold cop105m
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨h3, h5⟩, h7⟩
    have hc3 : Nat.gcd x 3 = 1 := by
      rcases prime_3_m.2 (Nat.gcd x 3) (Nat.gcd_dvd_right x 3) with h | h
      · exact h
      · exfalso; rw [← h] at h3; exact h3 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left x 3))
    have hc5 : Nat.gcd x 5 = 1 := by
      rcases prime_5_m.2 (Nat.gcd x 5) (Nat.gcd_dvd_right x 5) with h | h
      · exact h
      · exfalso; rw [← h] at h5; exact h5 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left x 5))
    have hc7 : Nat.gcd x 7 = 1 := by
      rcases prime_7_m.2 (Nat.gcd x 7) (Nat.gcd_dvd_right x 7) with h | h
      · exact h
      · exfalso; rw [← h] at h7; exact h7 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left x 7))
    show Nat.gcd x (3 * 5 * 7) = 1
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hc3 hc5) hc7
  · intro h
    refine ⟨⟨fun h3 => ?_, fun h5 => ?_⟩, fun h7 => ?_⟩
    · have hd : 3 ∣ Nat.gcd x 105 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) ⟨35, rfl⟩
      rw [h] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    · have hd : 5 ∣ Nat.gcd x 105 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h5) ⟨21, rfl⟩
      rw [h] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    · have hd : 7 ∣ Nat.gcd x 105 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h7) ⟨15, rfl⟩
      rw [h] at hd; have := Nat.le_of_dvd (by omega) hd; omega

private theorem cop105m_mod_105 (x : Nat) : cop105m (x % 105) = cop105m x := by
  unfold cop105m
  have h3 : (x % 105) % 3 = x % 3 := by omega
  have h5 : (x % 105) % 5 = x % 5 := by omega
  have h7 : (x % 105) % 7 = x % 7 := by omega
  rw [h3, h5, h7]

private theorem cop105m_add_105 (x : Nat) : cop105m (x + 105) = cop105m x := by
  rw [← cop105m_mod_105 (x + 105), Nat.add_mod_right, cop105m_mod_105]

private theorem cop105m_sub_eq_add_comp {r x : Nat} (h : r < x) :
    cop105m (x - r) = cop105m (x + (105 - r % 105)) := by
  rw [← cop105m_mod_105 (x - r), ← cop105m_mod_105 (x + (105 - r % 105))]
  congr 1
  have hrm : r % 105 < 105 := Nat.mod_lt r (by omega)
  have hdiv : r = 105 * (r / 105) + r % 105 := by omega
  have heq : (x - r) + 105 * (r / 105 + 1) = x + (105 - r % 105) := by omega
  rw [← heq, Nat.add_mul_mod_self_left]

private theorem cop105m_sub_two_eq_add_comp {r x : Nat} (h : 2 * r < x) :
    cop105m (x - 2 * r) = cop105m (x + (210 - 2 * (r % 105))) := by
  rw [← cop105m_mod_105 (x - 2 * r), ← cop105m_mod_105 (x + (210 - 2 * (r % 105)))]
  congr 1
  have hrm : r % 105 < 105 := Nat.mod_lt r (by omega)
  have hdiv : r = 105 * (r / 105) + r % 105 := by omega
  have heq : (x - 2 * r) + 105 * (2 * (r / 105) + 2) = x + (210 - 2 * (r % 105)) := by omega
  rw [← heq, Nat.add_mul_mod_self_left]

private def predC12m (rm b : Nat) : Bool :=
  cop105m b || cop105m (2 * b + (105 - rm % 105))

private def predC13m (rm b : Nat) : Bool :=
  cop105m b || cop105m (3 * b + (105 - rm % 105))

private def predC123m (rm b : Nat) : Bool :=
  cop105m b || cop105m (2 * b + (105 - rm % 105)) || cop105m (3 * b + (210 - 2 * (rm % 105)))

private theorem predC12m_add_105 (rm b : Nat) : predC12m rm (b + 105) = predC12m rm b := by
  unfold predC12m
  rw [cop105m_add_105 b]
  have h : 2 * (b + 105) + (105 - rm % 105) = (2 * b + (105 - rm % 105)) + 105 + 105 := by omega
  rw [h, cop105m_add_105, cop105m_add_105]

private theorem predC13m_add_105 (rm b : Nat) : predC13m rm (b + 105) = predC13m rm b := by
  unfold predC13m
  rw [cop105m_add_105 b]
  have h : 3 * (b + 105) + (105 - rm % 105) = (3 * b + (105 - rm % 105)) + 105 + 105 + 105 := by omega
  rw [h, cop105m_add_105, cop105m_add_105, cop105m_add_105]

private theorem predC123m_add_105 (rm b : Nat) : predC123m rm (b + 105) = predC123m rm b := by
  unfold predC123m
  rw [cop105m_add_105 b]
  have h1 : 2 * (b + 105) + (105 - rm % 105) = (2 * b + (105 - rm % 105)) + 105 + 105 := by omega
  have h2 : 3 * (b + 105) + (210 - 2 * (rm % 105)) = (3 * b + (210 - 2 * (rm % 105))) + 105 + 105 + 105 := by omega
  rw [h1, h2, cop105m_add_105, cop105m_add_105, cop105m_add_105, cop105m_add_105, cop105m_add_105]

private def countPredM (P : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countPredM P lo n + if P (lo + n) then 1 else 0

private def countPredMAcc (P : Nat → Bool) (lo : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => countPredMAcc P lo n (acc + if P (lo + n) then 1 else 0)

private theorem countPredMAcc_eq (P : Nat → Bool) (lo : Nat) :
    ∀ n acc, countPredMAcc P lo n acc = acc + countPredM P lo n := by
  intro n
  induction n with
  | zero => intro acc; simp [countPredMAcc, countPredM]
  | succ m ih =>
    intro acc
    unfold countPredMAcc countPredM
    rw [ih]; omega

private theorem countPredM_add (P : Nat → Bool) (lo a b : Nat) :
    countPredM P lo (a + b) = countPredM P lo a + countPredM P (lo + a) b := by
  induction b with
  | zero => simp [countPredM]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    show countPredM P lo (a + k) + (if P (lo + (a + k)) then 1 else 0) =
      countPredM P lo a + (countPredM P (lo + a) k + if P (lo + a + k) then 1 else 0)
    rw [ih]
    have h2 : lo + (a + k) = lo + a + k := by omega
    rw [h2]; omega

private theorem countPredM_mono_pred {P Q : Nat → Bool} (lo n : Nat)
    (h : ∀ x, lo ≤ x → x < lo + n → P x = true → Q x = true) :
    countPredM P lo n ≤ countPredM Q lo n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold countPredM
    have hih := ih (fun x hx1 hx2 => h x hx1 (by omega))
    have hstep : (if P (lo + k) then 1 else 0) ≤ (if Q (lo + k) then 1 else 0) := by
      cases hp : P (lo + k)
      · simp
      · have hq := h (lo + k) (by omega) (by omega) hp; simp [hq]
    omega

private theorem countPredM_shift_105 {P : Nat → Bool} (hper : ∀ x, P (x + 105) = P x)
    (lo n : Nat) : countPredM P (lo + 105) n = countPredM P lo n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold countPredM
    have heq : lo + 105 + k = (lo + k) + 105 := by omega
    rw [heq, hper, ih]

private theorem countPredM_mod_lo {P : Nat → Bool} (hper : ∀ x, P (x + 105) = P x)
    (lo n : Nat) : countPredM P lo n = countPredM P (lo % 105) n := by
  have hmul : ∀ q a, countPredM P (a + 105 * q) n = countPredM P a n := by
    intro q
    induction q with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have heq : a + 105 * (k + 1) = (a + 105 * k) + 105 := by omega
      rw [heq, countPredM_shift_105 hper, ih]
  have hdiv : lo = lo % 105 + 105 * (lo / 105) := by omega
  have h := hmul (lo / 105) (lo % 105)
  rwa [← hdiv] at h

private theorem countPredM_full_period {P : Nat → Bool} (hper : ∀ x, P (x + 105) = P x)
    (a : Nat) : countPredM P a 105 = countPredM P 0 105 := by
  rw [countPredM_mod_lo hper a 105]
  let r := a % 105
  have hr : r < 105 := Nat.mod_lt a (by omega)
  have h1 : 105 = (105 - r) + r := by omega
  have h2 : 105 = r + (105 - r) := by omega
  have lhs : countPredM P r 105 = countPredM P r (105 - r) + countPredM P (r + (105 - r)) r := by
    have h := countPredM_add P r (105 - r) r
    rwa [← h1] at h
  have rhs : countPredM P 0 105 = countPredM P 0 r + countPredM P (0 + r) (105 - r) := by
    have h := countPredM_add P 0 r (105 - r)
    rwa [← h2] at h
  have hshift : countPredM P (r + (105 - r)) r = countPredM P 0 r := by
    have : r + (105 - r) = 0 + 105 := by omega
    rw [this]; exact countPredM_shift_105 hper 0 r
  rw [Nat.zero_add] at rhs
  rw [lhs, rhs, hshift]; omega

private def countFastM (P : Nat → Bool) (C lo len : Nat) : Nat :=
  (len / 105) * C + countPredMAcc P (lo % 105) (len % 105) 0

private theorem countFastM_eq {P : Nat → Bool} {C : Nat}
    (hper : ∀ x, P (x + 105) = P x) (hC : countPredM P 0 105 = C)
    (lo len : Nat) : countFastM P C lo len = countPredM P lo len := by
  unfold countFastM
  rw [countPredMAcc_eq, Nat.zero_add]
  have hloop : ∀ q rem a, countPredM P a (105 * q + rem) = q * C + countPredM P a rem := by
    intro q
    induction q with
    | zero => intro rem a; simp
    | succ k ih =>
      intro rem a
      have heq : 105 * (k + 1) + rem = 105 + (105 * k + rem) := by omega
      rw [heq, countPredM_add, countPredM_full_period hper, hC, countPredM_shift_105 hper, ih]
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hdiv : len = 105 * (len / 105) + len % 105 := by omega
  have h := hloop (len / 105) (len % 105) lo
  rw [← hdiv] at h
  rw [h, countPredM_mod_lo hper lo (len % 105)]

private def allBelowM (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allBelowM P n && P n

private theorem allBelowM_spec (P : Nat → Bool) :
    ∀ N, allBelowM P N = true → ∀ k, k < N → P k = true := by
  intro N
  induction N with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro h k hk
    unfold allBelowM at h
    simp only [Bool.and_eq_true] at h
    by_cases hkm : k < m
    · exact ih h.1 k hkm
    · have : k = m := by omega
      subst this; exact h.2

private def allRangeM (P : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => allRangeM P lo n && P (lo + n)

private theorem allRangeM_spec (P : Nat → Bool) (lo : Nat) :
    ∀ len, allRangeM P lo len = true → ∀ x, lo ≤ x → x < lo + len → P x = true := by
  intro len
  induction len with
  | zero => intro _ x hx1 hx2; omega
  | succ m ih =>
    intro h x hx1 hx2
    unfold allRangeM at h
    simp only [Bool.and_eq_true] at h
    by_cases hxm : x < lo + m
    · exact ih h.1 x hx1 hxm
    · have : x = lo + m := by omega
      subst this; exact h.2

private def prefSumM (P : Nat → Bool) (C k : Nat) : Int :=
  (C : Int) * (k : Int) - (105 : Int) * (countPredM P 0 k : Int)

private theorem prefSumM_succ (P : Nat → Bool) (C k : Nat) :
    prefSumM P C (k + 1) = prefSumM P C k + ((C : Int) - if P k then (105 : Int) else 0) := by
  have hc : countPredM P 0 (k + 1) = countPredM P 0 k + (if P k then 1 else 0) := by
    show countPredM P 0 k + (if P (0 + k) then 1 else 0) = _
    rw [Nat.zero_add]
  unfold prefSumM
  rw [hc, Int.natCast_add, Int.natCast_add, Int.mul_add, Int.mul_add]
  cases P k <;> simp <;> omega

private def scanMinMaxM (P : Nat → Bool) (C : Nat) : Nat → Nat → Int → Int → Int → Int × Int
  | 0, _, _, minS, maxS => (minS, maxS)
  | n + 1, idx, cur, minS, maxS =>
    let step : Int := (C : Int) - (if P idx then (105 : Int) else 0)
    let cur' := cur + step
    let min' := if cur' < minS then cur' else minS
    let max' := if maxS < cur' then cur' else maxS
    scanMinMaxM P C n (idx + 1) cur' min' max'

private theorem scanMinMaxM_spec (P : Nat → Bool) (C : Nat) :
    ∀ n idx cur minS maxS,
      cur = prefSumM P C idx →
      (∀ j, j ≤ idx → minS ≤ prefSumM P C j ∧ prefSumM P C j ≤ maxS) →
      ∀ j, j ≤ idx + n →
        (scanMinMaxM P C n idx cur minS maxS).1 ≤ prefSumM P C j ∧
        prefSumM P C j ≤ (scanMinMaxM P C n idx cur minS maxS).2 := by
  intro n
  induction n with
  | zero =>
    intro idx cur minS maxS _ hinv j hj
    exact hinv j (by omega)
  | succ m ih =>
    intro idx cur minS maxS hcur hinv j hj
    dsimp only [scanMinMaxM]
    let step : Int := (C : Int) - (if P idx then (105 : Int) else 0)
    let cur' := cur + step
    let min' := if cur' < minS then cur' else minS
    let max' := if maxS < cur' then cur' else maxS
    have hcur' : cur' = prefSumM P C (idx + 1) := by
      dsimp only [cur', step]; rw [hcur, prefSumM_succ]
    have hinv' : ∀ t, t ≤ idx + 1 → min' ≤ prefSumM P C t ∧ prefSumM P C t ≤ max' := by
      intro t ht
      by_cases hlt : t ≤ idx
      · have h0 := hinv t hlt
        dsimp only [min', max']; split <;> split <;> omega
      · have heq : t = idx + 1 := by omega
        subst heq; rw [← hcur']
        dsimp only [min', max']; split <;> split <;> omega
    exact ih (idx + 1) cur' min' max' hcur' hinv' j (by omega)

private def checkDeficitM (P : Nat → Bool) (C D : Nat) : Bool :=
  (countPredMAcc P 0 105 0 == C) &&
  let mm := scanMinMaxM P C 210 0 0 0 0
  decide (mm.2 - mm.1 ≤ (D : Int))

private theorem checkDeficitM_spec {P : Nat → Bool} {C D : Nat}
    (hper : ∀ x, P (x + 105) = P x)
    (hok : checkDeficitM P C D = true) :
    countPredM P 0 105 = C ∧
    (∀ lo len, C * len ≤ 105 * countPredM P lo len + D) := by
  unfold checkDeficitM at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨hC_acc, hD⟩
  rw [countPredMAcc_eq, Nat.zero_add] at hC_acc
  refine ⟨hC_acc, fun lo len => ?_⟩
  have hbound : ∀ j, j ≤ 210 →
      (scanMinMaxM P C 210 0 0 0 0).1 ≤ prefSumM P C j ∧
      prefSumM P C j ≤ (scanMinMaxM P C 210 0 0 0 0).2 :=
    scanMinMaxM_spec P C 210 0 0 0 0 (by simp [prefSumM, countPredM])
      (fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨by simp [prefSumM, countPredM], by simp [prefSumM, countPredM]⟩)
  have hfast := countFastM_eq hper hC_acc lo len
  unfold countFastM at hfast
  rw [countPredMAcc_eq, Nat.zero_add] at hfast
  let a := lo % 105
  let rem := len % 105
  have ha : a < 105 := Nat.mod_lt lo (by omega)
  have hrem : rem < 105 := Nat.mod_lt len (by omega)
  have hba := hbound a (by omega)
  have hbb := hbound (a + rem) (by omega)
  have hadd : countPredM P 0 (a + rem) = countPredM P 0 a + countPredM P a rem := by
    have := countPredM_add P 0 a rem; simpa only [Nat.zero_add] using this
  have hdiff : prefSumM P C (a + rem) - prefSumM P C a ≤ (D : Int) := by omega
  unfold prefSumM at hdiff
  rw [hadd, Int.natCast_add, Int.natCast_add, Int.mul_add, Int.mul_add] at hdiff
  have hrem_int : ((C * rem : Nat) : Int) ≤ ((105 * countPredM P a rem + D : Nat) : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; omega
  have hrem_nat : C * rem ≤ 105 * countPredM P a rem + D := Int.ofNat_le.mp hrem_int
  have hlen_eq : len = 105 * (len / 105) + rem := by omega
  have hmul : C * len = 105 * ((len / 105) * C) + C * rem := by
    calc C * len = C * (105 * (len / 105) + rem) := by rw [← hlen_eq]
      _ = C * (105 * (len / 105)) + C * rem := Nat.mul_add _ _ _
      _ = 105 * ((len / 105) * C) + C * rem := by
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm C 105, Nat.mul_assoc, Nat.mul_comm C (len / 105)]
  have hfast' : (len / 105) * C + countPredM P a rem = countPredM P lo len := hfast
  rw [← hfast', Nat.mul_add, hmul]
  omega

set_option maxRecDepth 200000 in
private theorem check_def_c1m : checkDeficitM cop105m 48 270 = true := by decide

set_option maxRecDepth 200000 in
private theorem check_def_c12m :
    allBelowM (fun rm => if !cop105m rm then true else checkDeficitM (predC12m rm) 81 498) 105 = true := by decide

set_option maxRecDepth 200000 in
private theorem check_def_c13m :
    allBelowM (fun rm => if !cop105m rm then true else checkDeficitM (predC13m rm) 90 405) 105 = true := by decide

set_option maxRecDepth 200000 in
private theorem check_def_c123m :
    allBelowM (fun rm => if !cop105m rm then true else checkDeficitM (predC123m rm) 101 348) 105 = true := by decide

private def isGoodB_18_5 (r b : Nat) : Bool :=
  cop105m b ||
  (r < 2 * b && 6 * b ≤ 5 * r && cop105m (2 * b - r)) ||
  (r < 3 * b && 9 * b ≤ 4 * r && cop105m (3 * b - r)) ||
  (2 * r < 3 * b && 9 * b ≤ 7 * r && cop105m (3 * b - 2 * r))

private def check18_5Fast (r : Nat) : Bool :=
  if r % 2 == 0 || !cop105m r || r == 499 then true
  else
    let rm := r % 105
    let limA := (5 * r) / 6
    let k1 := r / 3
    let k2 := (4 * r) / 9
    let k3 := r / 2
    let k4 := (2 * r) / 3
    let k5 := (7 * r) / 9
    let k6 := (5 * r) / 6
    let cA := countFastM cop105m 48 1 limA
    let c1 := countFastM cop105m 48 1 k1
    let c2 := countFastM (predC13m rm) 90 (1 + k1) (k2 - k1)
    let c3 := countFastM cop105m 48 (1 + k2) (k3 - k2)
    let c4 := countFastM (predC12m rm) 81 (1 + k3) (k4 - k3)
    let c5 := countFastM (predC123m rm) 101 (1 + k4) (k5 - k4)
    let c6 := countFastM (predC12m rm) 81 (1 + k5) (k6 - k5)
    let c7 := countFastM cop105m 48 (1 + k6) (r - 1 - k6)
    decide (r - 1 < cA + c1 + c2 + c3 + c4 + c5 + c6 + c7)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
private theorem check_18_5_part1 : allRangeM check18_5Fast 379 700 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
private theorem check_18_5_part2 : allRangeM check18_5Fast 1079 700 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
private theorem check_18_5_part3 : allRangeM check18_5Fast 1779 700 = true := by decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 800000 in
private theorem check_18_5_part4 : allRangeM check18_5Fast 2479 841 = true := by decide

/-- Unconditional `(18 / 5)` multi-shift density `|A_{5/6}| + |B_{18/5}| > r - 1`
for EVERY odd prime `r ≥ 379`, `r ≠ 499`, `gcd(r, 105) = 1`. -/
private theorem countA_plus_countB_18_5_gt {r : Nat}
    (hr : IsPrime r) (hr379 : 379 ≤ r) (hr499 : r ≠ 499) (hrcop : Nat.gcd r 105 = 1) :
    r - 1 < countPredM cop105m 1 ((5 * r) / 6) + countPredM (isGoodB_18_5 r) 1 (r - 1) := by
  have hrc : cop105m r = true := (cop105m_eq_true_iff r).mpr hrcop
  have hrodd : r % 2 = 1 := odd_of_prime_ge3_m hr (by omega)
  have hrm_lt : r % 105 < 105 := Nat.mod_lt r (by omega)
  have hrm_cop : cop105m (r % 105) = true := by rw [cop105m_mod_105]; exact hrc
  have hc1 := checkDeficitM_spec cop105m_add_105 check_def_c1m
  have hc12_raw := allBelowM_spec _ 105 check_def_c12m (r % 105) hrm_lt
  simp only [hrm_cop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc12_raw
  have hc12 := checkDeficitM_spec (predC12m_add_105 (r % 105)) hc12_raw
  have hc13_raw := allBelowM_spec _ 105 check_def_c13m (r % 105) hrm_lt
  simp only [hrm_cop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc13_raw
  have hc13 := checkDeficitM_spec (predC13m_add_105 (r % 105)) hc13_raw
  have hc123_raw := allBelowM_spec _ 105 check_def_c123m (r % 105) hrm_lt
  simp only [hrm_cop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc123_raw
  have hc123 := checkDeficitM_spec (predC123m_add_105 (r % 105)) hc123_raw
  let limA := (5 * r) / 6
  let k1 := r / 3
  let k2 := (4 * r) / 9
  let k3 := r / 2
  let k4 := (2 * r) / 3
  let k5 := (7 * r) / 9
  let k6 := (5 * r) / 6
  let B := isGoodB_18_5 r
  have hsplit : countPredM B 1 (r - 1) =
      countPredM B 1 k1 +
      countPredM B (1 + k1) (k2 - k1) +
      countPredM B (1 + k2) (k3 - k2) +
      countPredM B (1 + k3) (k4 - k3) +
      countPredM B (1 + k4) (k5 - k4) +
      countPredM B (1 + k5) (k6 - k5) +
      countPredM B (1 + k6) (r - 1 - k6) := by
    have s1 : countPredM B 1 k2 = countPredM B 1 k1 + countPredM B (1 + k1) (k2 - k1) := by
      have e : k1 + (k2 - k1) = k2 := by omega
      rw [← countPredM_add, e]
    have s2 : countPredM B 1 k3 = countPredM B 1 k2 + countPredM B (1 + k2) (k3 - k2) := by
      have e : k2 + (k3 - k2) = k3 := by omega
      rw [← countPredM_add, e]
    have s3 : countPredM B 1 k4 = countPredM B 1 k3 + countPredM B (1 + k3) (k4 - k3) := by
      have e : k3 + (k4 - k3) = k4 := by omega
      rw [← countPredM_add, e]
    have s4 : countPredM B 1 k5 = countPredM B 1 k4 + countPredM B (1 + k4) (k5 - k4) := by
      have e : k4 + (k5 - k4) = k5 := by omega
      rw [← countPredM_add, e]
    have s5 : countPredM B 1 k6 = countPredM B 1 k5 + countPredM B (1 + k5) (k6 - k5) := by
      have e : k5 + (k6 - k5) = k6 := by omega
      rw [← countPredM_add, e]
    have s6 : countPredM B 1 (r - 1) = countPredM B 1 k6 + countPredM B (1 + k6) (r - 1 - k6) := by
      have e : k6 + (r - 1 - k6) = r - 1 := by omega
      rw [← countPredM_add, e]
    omega
  have hB1 : countPredM cop105m 1 k1 ≤ countPredM B 1 k1 :=
    countPredM_mono_pred 1 k1 (fun b _ _ hb => by unfold B isGoodB_18_5; simp [hb])
  have hB2 : countPredM (predC13m (r % 105)) (1 + k1) (k2 - k1) ≤ countPredM B (1 + k1) (k2 - k1) := by
    apply countPredM_mono_pred
    intro b hb1 hb2 hp
    unfold predC13m at hp
    rw [Nat.mod_mod] at hp
    unfold B isGoodB_18_5
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    rcases hp with hc | hc3
    · exact Or.inl (Or.inl (Or.inl hc))
    · refine Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩)
      rw [cop105m_sub_eq_add_comp (by omega : r < 3 * b)]; exact hc3
  have hB3 : countPredM cop105m (1 + k2) (k3 - k2) ≤ countPredM B (1 + k2) (k3 - k2) :=
    countPredM_mono_pred _ _ (fun b _ _ hb => by unfold B isGoodB_18_5; simp [hb])
  have hB4 : countPredM (predC12m (r % 105)) (1 + k3) (k4 - k3) ≤ countPredM B (1 + k3) (k4 - k3) := by
    apply countPredM_mono_pred
    intro b hb1 hb2 hp
    unfold predC12m at hp
    rw [Nat.mod_mod] at hp
    unfold B isGoodB_18_5
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    rcases hp with hc | hc2
    · exact Or.inl (Or.inl (Or.inl hc))
    · refine Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩))
      rw [cop105m_sub_eq_add_comp (by omega : r < 2 * b)]; exact hc2
  have hB5 : countPredM (predC123m (r % 105)) (1 + k4) (k5 - k4) ≤ countPredM B (1 + k4) (k5 - k4) := by
    apply countPredM_mono_pred
    intro b hb1 hb2 hp
    unfold predC123m at hp
    rw [Nat.mod_mod] at hp
    unfold B isGoodB_18_5
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    rcases hp with (hc | hc2) | hc3
    · exact Or.inl (Or.inl (Or.inl hc))
    · refine Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩))
      rw [cop105m_sub_eq_add_comp (by omega : r < 2 * b)]; exact hc2
    · refine Or.inr ⟨⟨by omega, by omega⟩, ?_⟩
      rw [cop105m_sub_two_eq_add_comp (by omega : 2 * r < 3 * b)]; exact hc3
  have hB6 : countPredM (predC12m (r % 105)) (1 + k5) (k6 - k5) ≤ countPredM B (1 + k5) (k6 - k5) := by
    apply countPredM_mono_pred
    intro b hb1 hb2 hp
    unfold predC12m at hp
    rw [Nat.mod_mod] at hp
    unfold B isGoodB_18_5
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    rcases hp with hc | hc2
    · exact Or.inl (Or.inl (Or.inl hc))
    · refine Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩))
      rw [cop105m_sub_eq_add_comp (by omega : r < 2 * b)]; exact hc2
  have hB7 : countPredM cop105m (1 + k6) (r - 1 - k6) ≤ countPredM B (1 + k6) (r - 1 - k6) :=
    countPredM_mono_pred _ _ (fun b _ _ hb => by unfold B isGoodB_18_5; simp [hb])
  by_cases hlt : r < 3320
  · have hok : check18_5Fast r = true := by
      by_cases h1 : r < 1079
      · exact allRangeM_spec _ 379 700 check_18_5_part1 r hr379 h1
      · by_cases h2 : r < 1779
        · exact allRangeM_spec _ 1079 700 check_18_5_part2 r (by omega) h2
        · by_cases h3 : r < 2479
          · exact allRangeM_spec _ 1779 700 check_18_5_part3 r (by omega) h3
          · exact allRangeM_spec _ 2479 841 check_18_5_part4 r (by omega) (by omega)
    unfold check18_5Fast at hok
    have hev : (r % 2 == 0) = false := by simp [hrodd]
    have h499 : (r == 499) = false := by simp [hr499]
    rw [hev, hrc, h499] at hok
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    rw [countFastM_eq cop105m_add_105 hc1.1,
        countFastM_eq cop105m_add_105 hc1.1,
        countFastM_eq (predC13m_add_105 (r % 105)) hc13.1,
        countFastM_eq cop105m_add_105 hc1.1,
        countFastM_eq (predC12m_add_105 (r % 105)) hc12.1,
        countFastM_eq (predC123m_add_105 (r % 105)) hc123.1,
        countFastM_eq (predC12m_add_105 (r % 105)) hc12.1,
        countFastM_eq cop105m_add_105 hc1.1] at hok
    dsimp only [limA, k1, k2, k3, k4, k5, k6, B] at hsplit hB1 hB2 hB3 hB4 hB5 hB6 hB7
    omega
  · have hA := hc1.2 1 limA
    have p1 := hc1.2 1 k1
    have p2 := hc13.2 (1 + k1) (k2 - k1)
    have p3 := hc1.2 (1 + k2) (k3 - k2)
    have p4 := hc12.2 (1 + k3) (k4 - k3)
    have p5 := hc123.2 (1 + k4) (k5 - k4)
    have p6 := hc12.2 (1 + k5) (k6 - k5)
    have p7 := hc1.2 (1 + k6) (r - 1 - k6)
    have hsum : 48 * limA + 48 * k1 + 90 * (k2 - k1) + 48 * (k3 - k2) + 81 * (k4 - k3) +
        101 * (k5 - k4) + 81 * (k6 - k5) + 48 * (r - 1 - k6) ≤
        105 * (countPredM cop105m 1 limA + countPredM B 1 (r - 1)) + 2829 := by
      have hB_tot : 48 * k1 + 90 * (k2 - k1) + 48 * (k3 - k2) + 81 * (k4 - k3) +
          101 * (k5 - k4) + 81 * (k6 - k5) + 48 * (r - 1 - k6) ≤
          105 * countPredM B 1 (r - 1) + 2559 := by
        rw [hsplit]
        have q1 : 48 * k1 ≤ 105 * countPredM B 1 k1 + 270 := by omega
        have q2 : 90 * (k2 - k1) ≤ 105 * countPredM B (1 + k1) (k2 - k1) + 405 := by omega
        have q3 : 48 * (k3 - k2) ≤ 105 * countPredM B (1 + k2) (k3 - k2) + 270 := by omega
        have q4 : 81 * (k4 - k3) ≤ 105 * countPredM B (1 + k3) (k4 - k3) + 498 := by omega
        have q5 : 101 * (k5 - k4) ≤ 105 * countPredM B (1 + k4) (k5 - k4) + 348 := by omega
        have q6 : 81 * (k6 - k5) ≤ 105 * countPredM B (1 + k5) (k6 - k5) + 498 := by omega
        have q7 : 48 * (r - 1 - k6) ≤ 105 * countPredM B (1 + k6) (r - 1 - k6) + 270 := by omega
        omega
      omega
    have hlin : 105 * (r - 1) + 2829 < 48 * limA + 48 * k1 + 90 * (k2 - k1) + 48 * (k3 - k2) +
        81 * (k4 - k3) + 101 * (k5 - k4) + 81 * (k6 - k5) + 48 * (r - 1 - k6) := by
      have hk1 : 3 * k1 ≤ r ∧ r < 3 * (k1 + 1) := by omega
      have hk2 : 9 * k2 ≤ 4 * r ∧ 4 * r < 9 * (k2 + 1) := by omega
      have hk3 : 2 * k3 ≤ r ∧ r < 2 * (k3 + 1) := by omega
      have hk4 : 3 * k4 ≤ 2 * r ∧ 2 * r < 3 * (k4 + 1) := by omega
      have hk5 : 9 * k5 ≤ 7 * r ∧ 7 * r < 9 * (k5 + 1) := by omega
      have hk6 : 6 * k6 ≤ 5 * r ∧ 5 * r < 6 * (k6 + 1) := by omega
      have hlim : 6 * limA ≤ 5 * r ∧ 5 * r < 6 * (limA + 1) := by omega
      have hord : k1 ≤ k2 ∧ k2 ≤ k3 ∧ k3 ≤ k4 ∧ k4 ≤ k5 ∧ k5 ≤ k6 ∧ k6 ≤ r - 1 := by omega
      omega
    dsimp only [limA, B] at hsum
    omega

private def predListM (P : Nat → Bool) (n : Nat) : List Nat :=
  ((List.range n).map (· + 1)).filter P

private theorem predListM_length (P : Nat → Bool) (n : Nat) :
    (predListM P n).length = countPredM P 1 n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold predListM countPredM
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.filter_append, List.length_append]
    unfold predListM at ih
    rw [ih]
    have hm : 1 + m = m + 1 := by omega
    rw [hm]
    by_cases hp : P (m + 1) = true
    · simp [hp]
    · have hpf : P (m + 1) = false := by cases hval : P (m + 1) <;> simp_all
      simp [hpf]

private theorem nodup_filter_m (P : Nat → Bool) :
    ∀ (l : List Nat), l.Nodup → (l.filter P).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases hp : P a = true
    · simp only [hp, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩
    · have hpf : P a = false := by cases hval : P a <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2

private theorem nodup_predListM (P : Nat → Bool) (n : Nat) : (predListM P n).Nodup := by
  unfold predListM
  apply nodup_filter_m
  have hmap : ∀ (l : List Nat), l.Nodup → (l.map (· + 1)).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
      have heq : b = a := by omega
      exact hnd.1 (heq ▸ hb)
  exact hmap (List.range n) List.nodup_range

private theorem mem_predListM_iff {P : Nat → Bool} {n x : Nat} :
    x ∈ predListM P n ↔ 1 ≤ x ∧ x ≤ n ∧ P x = true := by
  unfold predListM
  simp only [List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hP⟩; exact ⟨by omega, by omega, hP⟩
  · rintro ⟨h1, h2, hP⟩; exact ⟨⟨x - 1, by omega, by omega⟩, hP⟩

private theorem exists_mem_of_length_sum_gt_m (l1 l2 U : List Nat)
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hsub1 : ∀ x ∈ l1, x ∈ U) (hsub2 : ∀ x ∈ l2, x ∈ U)
    (hgt : U.length < l1.length + l2.length) :
    ∃ x, x ∈ l1 ∧ x ∈ l2 := by
  apply Classical.byContradiction
  intro hnone
  have hdisj : ∀ x ∈ l1, x ∉ l2 := fun x hx1 hx2 => hnone ⟨x, hx1, hx2⟩
  have hnd : (l1 ++ l2).Nodup := by
    rw [List.nodup_append]
    exact ⟨h1, h2, fun x hx1 y hy2 heq => hdisj x hx1 (heq ▸ hy2)⟩
  have hsub : ∀ x ∈ l1 ++ l2, x ∈ U := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hsub1 x h
    · exact hsub2 x h
  have hle : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro B _ _; simp
    | cons a t ih =>
      intro B hndA hsubA
      rw [List.nodup_cons] at hndA
      have haB : a ∈ B := hsubA a (by simp)
      have hlen_er : (B.erase a).length + 1 = B.length := by
        have := List.length_erase_of_mem haB
        have hpos : 0 < B.length := List.length_pos_of_mem haB
        omega
      have hsub_t : ∀ x ∈ t, x ∈ B.erase a := fun x hxt => by
        have hne : x ≠ a := fun heq => hndA.1 (heq ▸ hxt)
        exact List.mem_erase_of_ne hne |>.mpr (hsubA x (by simp [hxt]))
      have hrec := ih (B.erase a) hndA.2 hsub_t
      simp; omega
  have hbound := hle (l1 ++ l2) U hnd hsub
  rw [List.length_append] at hbound
  omega

private theorem exists_mod_inv_prime_m {r y : Nat}
    (hr : IsPrime r) (hy1 : 1 ≤ y) (hyr : y < r) :
    ∃ z, 1 ≤ z ∧ z < r ∧ (y * z) % r = 1 := by
  have hcop : Nat.gcd y r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun h => by
    have := Nat.le_of_dvd hy1 h; omega)
  rcases exists_mod_inv hr.1 hcop with ⟨z, hzr, hz1⟩
  rw [Nat.mul_comm] at hz1
  have hzp : 1 ≤ z := by
    by_cases h0 : z = 0
    · subst h0; simp at hz1
    · omega
  exact ⟨z, hzp, hzr, hz1⟩

private theorem pigeonhole_pred_inv_m {u r limA : Nat} {PA PB : Nat → Bool}
    (hr : IsPrime r) (hr_cop : Nat.gcd r u = 1)
    (_hlimA : limA ≤ r - 1)
    (hcnt : r - 1 < countPredM PA 1 limA + countPredM PB 1 (r - 1)) :
    ∃ a b, 1 ≤ a ∧ a ≤ limA ∧ PA a = true ∧
           1 ≤ b ∧ b ≤ r - 1 ∧ PB b = true ∧
           r ∣ (a * b + u) := by
  have hr2 : 2 ≤ r := hr.1
  have hu_mod_ne0 : u % r ≠ 0 := by
    intro h0
    have hrg : r ∣ Nat.gcd r u := Nat.dvd_gcd (Nat.dvd_refl r) (Nat.dvd_of_mod_eq_zero h0)
    rw [hr_cop] at hrg
    have := Nat.le_of_dvd (by omega) hrg; omega
  let invMod (b : Nat) : Nat :=
    if h : 1 ≤ b ∧ b < r then
      let z := Classical.choose (exists_mod_inv_prime_m hr h.1 h.2)
      ((r - u % r) * z) % r
    else 0
  have hinv_spec : ∀ b, 1 ≤ b → b < r →
      1 ≤ invMod b ∧ invMod b < r ∧ r ∣ (invMod b * b + u) := by
    intro b hb1 hbr
    have hd : invMod b = ((r - u % r) * Classical.choose (exists_mod_inv_prime_m hr hb1 hbr)) % r := by
      simp only [invMod, hb1, hbr, and_self, ↓reduceDIte]
    rw [hd]
    have hz := Classical.choose_spec (exists_mod_inv_prime_m hr hb1 hbr)
    let z := Classical.choose (exists_mod_inv_prime_m hr hb1 hbr)
    have hz_spec : 1 ≤ z ∧ z < r ∧ (b * z) % r = 1 := hz
    have hlt : ((r - u % r) * z) % r < r := Nat.mod_lt _ (by omega)
    have hne0 : ((r - u % r) * z) % r ≠ 0 := by
      intro h0
      have hdvd : r ∣ (r - u % r) * z := Nat.dvd_of_mod_eq_zero h0
      have hcop_z : Nat.gcd z r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun h => by
        have := Nat.le_of_dvd hz_spec.1 h; omega)
      have hdvd' : r ∣ (r - u % r) := by
        rw [Nat.mul_comm] at hdvd; exact dvd_of_coprime_mul hcop_z hdvd
      have hlt_u : u % r < r := Nat.mod_lt u (by omega)
      have := Nat.le_of_dvd (by omega) hdvd'; omega
    have hmul_mod : (((r - u % r) * z) % r * b + u) % r = 0 := by
      have h1 : (((r - u % r) * z) % r * b) % r = ((r - u % r) * (b * z)) % r := by
        calc (((r - u % r) * z) % r * b) % r
            = (((r - u % r) * z) * b) % r := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((r - u % r) * (b * z)) % r := by rw [Nat.mul_assoc, Nat.mul_comm z b]
      have h2 : ((r - u % r) * (b * z)) % r = (r - u % r) % r := by
        rw [Nat.mul_mod, hz_spec.2.2, Nat.mul_one, Nat.mod_mod]
      have h3 : (((r - u % r) * z) % r * b + u) % r = ((r - u % r) % r + u % r) % r := by
        rw [Nat.add_mod, h1, h2]
      rw [h3]
      have hlt_u : u % r < r := Nat.mod_lt u (by omega)
      rw [Nat.mod_eq_of_lt (by omega : r - u % r < r)]
      have hsum : r - u % r + u % r = r := by omega
      rw [hsum, Nat.mod_self]
    change 1 ≤ ((r - u % r) * z) % r ∧ ((r - u % r) * z) % r < r ∧ r ∣ (((r - u % r) * z) % r * b + u)
    exact ⟨by omega, hlt, Nat.dvd_of_mod_eq_zero hmul_mod⟩
  have hinv_inj : ∀ b1 b2, 1 ≤ b1 → b1 < r → 1 ≤ b2 → b2 < r → invMod b1 = invMod b2 → b1 = b2 := by
    intro b1 b2 hb1 hb1r hb2 hb2r heq
    have hs1 := hinv_spec b1 hb1 hb1r
    have hs2 := hinv_spec b2 hb2 hb2r
    rw [heq] at hs1
    have hcop_x : Nat.gcd (invMod b2) r = 1 := gcd_prime_eq_one_of_not_dvd hr (fun h => by
      have := Nat.le_of_dvd hs2.1 h; omega)
    rcases hs1.2.2 with ⟨k1, hk1⟩
    rcases hs2.2.2 with ⟨k2, hk2⟩
    by_cases hle : b1 ≤ b2
    · have hd : r ∣ invMod b2 * (b2 - b1) := ⟨k2 - k1, by
        have h1 : invMod b2 * b2 - invMod b2 * b1 = r * k2 - r * k1 := by omega
        rw [Nat.mul_sub, Nat.mul_sub]; exact h1⟩
      have hd' : r ∣ (b2 - b1) := dvd_of_coprime_mul hcop_x hd
      by_cases h0 : b2 - b1 = 0
      · omega
      · have := Nat.le_of_dvd (by omega) hd'; omega
    · have hd : r ∣ invMod b2 * (b1 - b2) := ⟨k1 - k2, by
        have h1 : invMod b2 * b1 - invMod b2 * b2 = r * k1 - r * k2 := by omega
        rw [Nat.mul_sub, Nat.mul_sub]; exact h1⟩
      have hd' : r ∣ (b1 - b2) := dvd_of_coprime_mul hcop_x hd
      have := Nat.le_of_dvd (by omega) hd'; omega
  let l1 := predListM PA limA
  let l2 := (predListM PB (r - 1)).map invMod
  let U := (List.range (r - 1)).map (· + 1)
  have hnd_map : ∀ (l : List Nat), l.Nodup → (∀ b ∈ l, 1 ≤ b ∧ b < r) → (l.map invMod).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hnd hmem_src
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun b hb => hmem_src b (by simp [hb]))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
      have ha_b := hmem_src a (by simp)
      have hb_b := hmem_src b (by simp [hb])
      have heq := hinv_inj b a hb_b.1 hb_b.2 ha_b.1 ha_b.2 hba
      exact hnd.1 (by rw [← heq]; exact hb)
  have hnd2 : l2.Nodup := hnd_map (predListM PB (r - 1)) (nodup_predListM PB (r - 1)) (fun b hb => by
    have ⟨h1, h2, _⟩ := mem_predListM_iff.mp hb; exact ⟨h1, by omega⟩)
  have hsub1 : ∀ x ∈ l1, x ∈ U := fun x hx => by
    have ⟨hx1, hxl, _⟩ := mem_predListM_iff.mp hx
    simp only [U, List.mem_map, List.mem_range]; exact ⟨x - 1, by omega, by omega⟩
  have hsub2 : ∀ x ∈ l2, x ∈ U := fun x hx => by
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    have ⟨hb1, hbr, _⟩ := mem_predListM_iff.mp hb
    have hs := hinv_spec b hb1 (by omega)
    simp only [U, List.mem_map, List.mem_range]; exact ⟨invMod b - 1, by omega, by omega⟩
  have hgt : U.length < l1.length + l2.length := by
    simp only [U, l1, l2, List.length_map, List.length_range, predListM_length]
    exact hcnt
  rcases exists_mem_of_length_sum_gt_m l1 l2 U (nodup_predListM PA limA) hnd2 hsub1 hsub2 hgt with
    ⟨a, ha1, ha2⟩
  rcases List.mem_map.mp ha2 with ⟨b, hb, rfl⟩
  have ⟨ha1', hal, hPa⟩ := mem_predListM_iff.mp ha1
  have ⟨hb1', hbr, hPb⟩ := mem_predListM_iff.mp hb
  have hs := hinv_spec b hb1' (by omega)
  exact ⟨invMod b, b, ha1', hal, hPa, hb1', hbr, hPb, hs.2.2⟩

private theorem coprime_105p_of_lt_p_m {p x : Nat} (hp : IsPrime p)
    (hx1 : 1 ≤ x) (hxp : x < p) (hcop105 : Nat.gcd x 105 = 1) :
    Nat.gcd x (105 * p) = 1 := by
  have hxp_cop : Nat.gcd x p = 1 := gcd_prime_eq_one_of_not_dvd hp (fun h => by
    have := Nat.le_of_dvd hx1 h; omega)
  rw [Nat.gcd_comm]
  have h1 : Nat.gcd 105 x = 1 := by rw [Nat.gcd_comm]; exact hcop105
  have h2 : Nat.gcd p x = 1 := by rw [Nat.gcd_comm]; exact hxp_cop
  exact gcd_mul_eq_one hx1 h1 h2

private theorem inCleanClosure_of_multishift_witness_m {p r a y : Nat} (c : Nat)
    (hp : IsPrime p) (hr : IsPrime r) (hrp : r < p)
    (ha1 : 1 ≤ a) (har : a < r) (ha105 : Nat.gcd a 105 = 1)
    (hy1 : 1 ≤ y) (hyr : y < r) (hy105 : Nat.gcd y 105 = 1)
    (hc1 : 1 ≤ c) (hc3 : c ≤ 3)
    (hprod : a * y < (4 - c) * (105 * p))
    (hdvd : r ∣ a * y + c * (105 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (105 * p) = 1 → InCleanClosure (105 * p) x) :
    InCleanClosure (105 * p) r := by
  let u := 105 * p
  have hu_ge : 3 ≤ u := by have := hp.1; omega
  have hru : r < u := by omega
  have ha_cop : Nat.gcd a u = 1 := coprime_105p_of_lt_p_m hp ha1 (by omega) ha105
  have hy_cop : Nat.gcd y u = 1 := coprime_105p_of_lt_p_m hp hy1 (by omega) hy105
  have ha_in : InCleanClosure u a := hmin a ha1 har ha_cop
  have hy_in : InCleanClosure u y := hmin y hy1 hyr hy_cop
  have hay_ne0 : (a * y) % u ≠ 0 := by
    have hcop_ay := gcd_mul_eq_one (by omega : 1 ≤ u) ha_cop hy_cop
    intro h0
    have hg : u ∣ Nat.gcd (a * y) u := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_refl _)
    rw [hcop_ay] at hg
    have := Nat.le_of_dvd (by omega) hg; omega
  have h4u : a * y < 4 * u := Nat.lt_of_lt_of_le hprod (Nat.mul_le_mul_right u (by omega))
  have hay_in : InCleanClosure u ((a * y) % u) :=
    InCleanClosure.of_mul ha_in hy_in (Nat.le_of_lt h4u) hay_ne0
  have hprod' : a * y < u * (4 - c) := by rw [Nat.mul_comm u (4 - c)]; exact hprod
  have hq_lt : (a * y) / u < 4 - c := Nat.div_lt_of_lt_mul hprod'
  have hdiv_eq : (a * y) % u + ((a * y) / u + c) * u = a * y + c * u := by
    have hdm : u * ((a * y) / u) + (a * y) % u = a * y := Nat.div_add_mod (a * y) u
    have hmul : ((a * y) / u + c) * u = u * ((a * y) / u) + c * u := by
      rw [Nat.add_mul, Nat.mul_comm ((a * y) / u) u]
    omega
  have hr_dvd' : r ∣ (a * y) % u + ((a * y) / u + c) * u := by
    rw [hdiv_eq]; exact hdvd
  have hstep := InCleanClosure.of_dvd hay_in (by omega : (a * y) / u + c ≤ 3) hr_dvd'
    (by rw [Nat.mod_eq_of_lt hru]; have := hr.1; omega)
  rwa [Nat.mod_eq_of_lt hru] at hstep

private theorem dvd_shift_sub_m {r a b u : Nat} (c q : Nat)
    (hdvd : r ∣ a * b + u) (hle : q * r ≤ c * b) :
    r ∣ a * (c * b - q * r) + c * u := by
  rcases hdvd with ⟨k, hk⟩
  have hle' : a * (q * r) ≤ a * (c * b) := Nat.mul_le_mul_left a hle
  have heq : a * (c * b - q * r) + c * u + a * (q * r) = c * (a * b + u) := by
    rw [Nat.mul_sub]
    have h1 : a * (c * b) - a * (q * r) + c * u + a * (q * r) = a * (c * b) + c * u := by omega
    rw [h1, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a c, Nat.mul_assoc]
  have hmul : r * (c * k) = c * (a * b + u) := by
    rw [hk, ← Nat.mul_assoc, Nat.mul_comm r c, Nat.mul_assoc]
  have hmul2 : r * (a * q) = a * (q * r) := by
    rw [← Nat.mul_assoc, Nat.mul_comm r a, Nat.mul_assoc, Nat.mul_comm r q]
  refine ⟨c * k - a * q, ?_⟩
  rw [Nat.mul_sub r (c * k) (a * q), hmul, hmul2]
  omega

private def findDivM (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, d => if n % d == 0 then d else findDivM n fuel (d + 1)

private def isPrime499Range (p : Nat) : Bool :=
  p == 659 || p == 661 || p == 673 || p == 677 || p == 683 || p == 691 || p == 701

private def check499Range (p : Nat) : Bool :=
  isPrime499Range p ||
  (let d := findDivM p 30 2; decide (2 ≤ d && d < p && p % d == 0))

private theorem check_499_range_ok : allRangeM check499Range 659 44 = true := by decide

/-- **Multi-Shift Pigeonhole Contradiction for `u = 105 * p`, `5 * r^2 ≤ 18 * u` (`r ≥ 379`)**:
For EVERY prime `r ≥ 379` with `r < p`, `gcd(r, 105) = 1`, `5 * r^2 ≤ 18 * (105 * p)`,
and every smaller unit `< r` in `InCleanClosure (105 * p)`, we have `r ∈ InCleanClosure (105 * p)`. -/
theorem inCleanClosure_contradict_of_multishift_105_18_5 {p r : Nat}
    (hp : IsPrime p) (hr : IsPrime r) (hr379 : 379 ≤ r)
    (hrp : r < p) (hrcop : Nat.gcd r 105 = 1) (hr2 : 5 * (r * r) ≤ 18 * (105 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (105 * p) = 1 → InCleanClosure (105 * p) x) :
    InCleanClosure (105 * p) r := by
  by_cases hr499 : r = 499
  · subst hr499
    by_cases hp703 : 703 ≤ p
    · exact inCleanClosure_contradict_of_multishift_105_27_8 hp hr (by omega) hrp hrcop (by omega) hmin
    · have hp_lo : 659 ≤ p := by omega
      have hchk := allRangeM_spec check499Range 659 44 check_499_range_ok p hp_lo (by omega)
      unfold check499Range at hchk
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with hpr | ⟨⟨hd2, hdp⟩, hd0⟩
      · unfold isPrime499Range at hpr
        simp only [Bool.or_eq_true, beq_iff_eq] at hpr
        rcases hpr with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
        · exact inCleanClosure_of_multishift_witness_m (a := 1) (y := 166) 1 hp hr hrp
            (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)
            (by omega) (by omega) (by omega) ⟨139, by decide⟩ hmin
        · exact inCleanClosure_of_multishift_witness_m (a := 4) (y := 488) 1 hp hr hrp
            (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)
            (by omega) (by omega) (by omega) ⟨143, by decide⟩ hmin
        · exact inCleanClosure_of_multishift_witness_m (a := 1) (y := 193) 1 hp hr hrp
            (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)
            (by omega) (by omega) (by omega) ⟨142, by decide⟩ hmin
        · exact inCleanClosure_of_multishift_witness_m (a := 1) (y := 272) 1 hp hr hrp
            (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)
            (by omega) (by omega) (by omega) ⟨143, by decide⟩ hmin
        · exact inCleanClosure_of_multishift_witness_m (a := 17) (y := 67) 1 hp hr hrp
            (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)
            (by omega) (by omega) (by omega) ⟨146, by decide⟩ hmin
        · exact inCleanClosure_of_multishift_witness_m (a := 1) (y := 299) 1 hp hr hrp
            (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)
            (by omega) (by omega) (by omega) ⟨146, by decide⟩ hmin
        · exact inCleanClosure_of_multishift_witness_m (a := 1) (y := 247) 1 hp hr hrp
            (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)
            (by omega) (by omega) (by omega) ⟨148, by decide⟩ hmin
      · exfalso
        rcases hp.2 (findDivM p 30 2) (Nat.dvd_of_mod_eq_zero hd0) with h | h <;> omega
  · have hrcop_u : Nat.gcd r (105 * p) = 1 := coprime_105p_of_lt_p_m hp (by omega) hrp hrcop
    have hcnt := countA_plus_countB_18_5_gt hr hr379 hr499 hrcop
    have hlimA : (5 * r) / 6 ≤ r - 1 := by omega
    rcases pigeonhole_pred_inv_m hr hrcop_u hlimA hcnt with
      ⟨a, b, ha1, halim, hPa, hb1, hbr, hPb, hdvd⟩
    have ha105 : Nat.gcd a 105 = 1 := (cop105m_eq_true_iff a).mp hPa
    have hrodd : r % 2 = 1 := odd_of_prime_ge3_m hr (by omega)
    have ha6_lt : 6 * a < 5 * r := by omega
    unfold isGoodB_18_5 at hPb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hPb
    rcases hPb with ((h1 | ⟨⟨h2lt, h2le⟩, h2c⟩) | ⟨⟨h3lt, h3le⟩, h3c⟩) | ⟨⟨h4lt, h4le⟩, h4c⟩
    · have hprod : a * b < 3 * (105 * p) := by
        have h1' : (6 * a) * b < (5 * r) * r :=
          Nat.mul_lt_mul_of_lt_of_le ha6_lt (by omega : b ≤ r) (by omega)
        have h2' : 6 * (a * b) = (6 * a) * b := (Nat.mul_assoc 6 a b).symm
        have h3' : (5 * r) * r = 5 * (r * r) := Nat.mul_assoc 5 r r
        omega
      exact inCleanClosure_of_multishift_witness_m 1 hp hr hrp ha1 (by omega) ha105
        hb1 (by omega) ((cop105m_eq_true_iff b).mp h1) (by omega) (by omega)
        (by simpa using hprod) (by simpa using hdvd) hmin
    · let y := 2 * b - r
      have h3y : 3 * y ≤ 2 * r := by omega
      have hprod : a * y < 2 * (105 * p) := by
        have h1' : (6 * a) * (3 * y) < (5 * r) * (2 * r) :=
          Nat.mul_lt_mul_of_lt_of_le ha6_lt h3y (by omega)
        have h2' : 18 * (a * y) = (6 * a) * (3 * y) := by
          calc 18 * (a * y) = (6 * 3) * (a * y) := rfl
            _ = 6 * (3 * (a * y)) := Nat.mul_assoc 6 3 (a * y)
            _ = 6 * (a * (3 * y)) := by rw [← Nat.mul_assoc 3 a y, Nat.mul_comm 3 a, Nat.mul_assoc]
            _ = (6 * a) * (3 * y) := (Nat.mul_assoc 6 a (3 * y)).symm
        have h3' : (5 * r) * (2 * r) = 2 * (5 * (r * r)) := by
          calc (5 * r) * (2 * r) = 5 * (r * (2 * r)) := Nat.mul_assoc 5 r (2 * r)
            _ = 5 * (2 * (r * r)) := by rw [← Nat.mul_assoc r 2 r, Nat.mul_comm r 2, Nat.mul_assoc]
            _ = 2 * (5 * (r * r)) := by rw [← Nat.mul_assoc 5 2, Nat.mul_comm 5 2, Nat.mul_assoc]
        omega
      exact inCleanClosure_of_multishift_witness_m 2 hp hr hrp ha1 (by omega) ha105
        (by omega : 1 ≤ y) (by omega : y < r) ((cop105m_eq_true_iff y).mp h2c)
        (by omega) (by omega) (by simpa using hprod)
        (by simpa using dvd_shift_sub_m 2 1 hdvd (by omega)) hmin
    · let y := 3 * b - r
      have h3y : 3 * y ≤ r := by omega
      have hprod : a * y < 105 * p := by
        have h1' : (6 * a) * (3 * y) < (5 * r) * r :=
          Nat.mul_lt_mul_of_lt_of_le ha6_lt h3y (by omega)
        have h2' : 18 * (a * y) = (6 * a) * (3 * y) := by
          calc 18 * (a * y) = (6 * 3) * (a * y) := rfl
            _ = 6 * (3 * (a * y)) := Nat.mul_assoc 6 3 (a * y)
            _ = 6 * (a * (3 * y)) := by rw [← Nat.mul_assoc 3 a y, Nat.mul_comm 3 a, Nat.mul_assoc]
            _ = (6 * a) * (3 * y) := (Nat.mul_assoc 6 a (3 * y)).symm
        have h3' : (5 * r) * r = 5 * (r * r) := Nat.mul_assoc 5 r r
        omega
      exact inCleanClosure_of_multishift_witness_m 3 hp hr hrp ha1 (by omega) ha105
        (by omega : 1 ≤ y) (by omega : y < r) ((cop105m_eq_true_iff y).mp h3c)
        (by omega) (by omega) (by simpa using hprod)
        (by simpa using dvd_shift_sub_m 3 1 hdvd (by omega)) hmin
    · let y := 3 * b - 2 * r
      have h3y : 3 * y ≤ r := by omega
      have hprod : a * y < 105 * p := by
        have h1' : (6 * a) * (3 * y) < (5 * r) * r :=
          Nat.mul_lt_mul_of_lt_of_le ha6_lt h3y (by omega)
        have h2' : 18 * (a * y) = (6 * a) * (3 * y) := by
          calc 18 * (a * y) = (6 * 3) * (a * y) := rfl
            _ = 6 * (3 * (a * y)) := Nat.mul_assoc 6 3 (a * y)
            _ = 6 * (a * (3 * y)) := by rw [← Nat.mul_assoc 3 a y, Nat.mul_comm 3 a, Nat.mul_assoc]
            _ = (6 * a) * (3 * y) := (Nat.mul_assoc 6 a (3 * y)).symm
        have h3' : (5 * r) * r = 5 * (r * r) := Nat.mul_assoc 5 r r
        omega
      exact inCleanClosure_of_multishift_witness_m 3 hp hr hrp ha1 (by omega) ha105
        (by omega : 1 ≤ y) (by omega : y < r) ((cop105m_eq_true_iff y).mp h4c)
        (by omega) (by omega) (by simpa using hprod)
        (by simpa using dvd_shift_sub_m 3 2 hdvd (by omega)) hmin

/-! ## Section 5: Single-Hypothesis Master Theorems for `u = 105 * p` (`p > 420`) -/

private theorem not_inCleanClosure_of_stab_mul_m {u g a : Nat}
    (hu : 2 ≤ u) (hg : IsStabilizer u g)
    (ha1 : 1 ≤ a) (hau : a < u)
    (hga_ne0 : (g * a) % u ≠ 0)
    (hnot : ¬ InCleanClosure u a)
    (hga : InCleanClosure u ((g * a) % u)) : False := by
  rcases isStabilizer_inv hu hg with ⟨g_inv, hg_inv_st, hg_inv_eq⟩
  have hmul : (g_inv * ((g * a) % u)) % u = a := by
    calc (g_inv * ((g * a) % u)) % u
        = (g_inv * (g * a)) % u := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((g_inv * g) * a) % u := by rw [Nat.mul_assoc]
      _ = (((g_inv * g) % u) * a) % u := by
            rw [Nat.mul_mod (g_inv * g) a, Nat.mul_mod ((g_inv * g) % u) a, Nat.mod_mod]
      _ = (1 * a) % u := by rw [hg_inv_eq]
      _ = a % u := by rw [Nat.one_mul]
      _ = a := Nat.mod_eq_of_lt hau
  have h1 : InCleanClosure u ((g_inv * ((g * a) % u)) % u) :=
    hg_inv_st.2.2.2 ((g * a) % u) hga (by omega) (Nat.mod_lt _ (by omega)) (by rw [hmul]; omega)
  rw [hmul] at h1
  exact hnot h1

/-- **Single-Hypothesis Master Theorem for `u = 105 * p` (Full Clean Closure)**:
For EVERY prime `p > 420`, given ONLY the finite cold-start base `HasColdStart105 p 130`
(i.e. all units `1 ≤ s ≤ 130` coprime to `105 * p` are stabilizers), `InCleanClosure (105 * p)`
covers ALL of `(ℤ / 105p ℤ)ˣ`. Both cascade steps (`4 * u` and `(18 / 5) * u`) and the
`(18 / 5)` multi-shift contradiction are proved 100% unconditionally! -/
theorem inCleanClosure_full_of_105p_of_cold_start {p : Nat}
    (hp : IsPrime p) (hp421 : 421 ≤ p)
    (hcold : HasColdStart105 p 130) :
    ∀ a, 1 ≤ a → a < 105 * p → Nat.gcd a (105 * p) = 1 → InCleanClosure (105 * p) a := by
  have hstep4 : HasFourUStep105 p 130 := hasFourUStep105_unconditional hp (by omega)
  have hstep18 : Has18_5Step105 p 378 := has18_5Step105_unconditional hp (by omega)
  by_cases hall : ∀ a, 1 ≤ a → a < 105 * p → Nat.gcd a (105 * p) = 1 → InCleanClosure (105 * p) a
  · exact hall
  · exfalso
    rcases inCleanClosure_105p_least_missing_trichotomy hp (by omega) hall with
      ⟨r, hr, hr11, hru, hrcop, hrnot, hrmin, htri⟩
    rcases htri with ⟨hrp, _, hr355, h27_lt⟩ | hpr
    · -- Case 1: `355 ≤ r < p` and `27 * (105 * p) < 8 * r^2`
      -- Since `p ≥ 421`, `8 * 378^2 = 1143072 ≤ 1193535 = 27 * 105 * 421 ≤ 27 * (105 * p)`, so `379 ≤ r`!
      have hrcop105 : Nat.gcd r 105 = 1 :=
        (cop105m_eq_true_iff r).mp (by
          have h := (coprime_105p_iff_lt_p_m hp (by omega) hrp).mp hrcop
          unfold cop105m; simp [h.1, h.2.1, h.2.2])
      have hr379 : 379 ≤ r := by
        by_cases hle : r ≤ 378
        · have hsq : r * r ≤ 378 * 378 := Nat.mul_le_mul hle hle
          omega
        · omega
      by_cases h18 : 5 * (r * r) ≤ 18 * (105 * p)
      · exact hrnot (inCleanClosure_contradict_of_multishift_105_18_5 hp hr hr379 hrp hrcop105 h18 hrmin)
      · have hstab_r : ∀ s, 1 ≤ s → s ≤ r - 1 → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s :=
          stabilizer_cascade_to_bound_105 hp (by omega) (by omega : r - 1 < p) hcold hstep4
            (fun s hs1 hsle hscop => hrmin s hs1 (by omega) hscop) (r - 1) (Nat.le_refl _)
        rcases hstep18 (r - 1) (by omega) (by omega) hstab_r r (by omega) hru hrcop with
          ⟨g, hst_g, hbound⟩
        have hr1_eq : r - 1 + 1 = r := by omega
        rw [hr1_eq] at hbound
        have hmul_lt : 5 * r * ((g * r) % (105 * p)) < 5 * r * r := by
          have h1 : 5 * r * r = 5 * (r * r) := Nat.mul_assoc 5 r r
          omega
        have hgr_lt_r : (g * r) % (105 * p) < r := Nat.lt_of_mul_lt_mul_left hmul_lt
        have hgr_ne0 : (g * r) % (105 * p) ≠ 0 :=
          coprime_mul_mod_ne_zero (by omega) hst_g.2.2.1 (by omega) hru
        have hgr_cop : Nat.gcd ((g * r) % (105 * p)) (105 * p) = 1 :=
          gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hst_g.2.2.1 hrcop)
        have hgr_in : InCleanClosure (105 * p) ((g * r) % (105 * p)) :=
          hrmin ((g * r) % (105 * p)) (by omega) hgr_lt_r hgr_cop
        exact not_inCleanClosure_of_stab_mul_m (by omega) hst_g (by omega) hru hgr_ne0 hrnot hgr_in
    · -- Case 2: `p < r`
      have hstab_420 : ∀ s, 1 ≤ s → s ≤ 420 → Nat.gcd s (105 * p) = 1 → IsStabilizer (105 * p) s :=
        stabilizer_cascade_to_bound_105 hp (by omega) (by omega : 420 < p) hcold hstep4
          (fun s hs1 hsle hscop => hrmin s hs1 (by omega) hscop) 420 (Nat.le_refl _)
      rcases hstep4 420 (by omega) (by omega) hstab_420 r (by omega) hru hrcop with
        ⟨g, hst_g, hbound⟩
      have hgr_lt_p : (g * r) % (105 * p) < p := by omega
      have hgr_ne0 : (g * r) % (105 * p) ≠ 0 :=
        coprime_mul_mod_ne_zero (by omega) hst_g.2.2.1 (by omega) hru
      have hgr_cop : Nat.gcd ((g * r) % (105 * p)) (105 * p) = 1 :=
        gcd_mod_eq_one (by omega) (gcd_mul_eq_one (by omega) hst_g.2.2.1 hrcop)
      have hgr_in : InCleanClosure (105 * p) ((g * r) % (105 * p)) :=
        hrmin ((g * r) % (105 * p)) (by omega) (by omega) hgr_cop
      exact not_inCleanClosure_of_stab_mul_m (by omega) hst_g (by omega) hru hgr_ne0 hrnot hgr_in

/-- **Single-Hypothesis MO #516491 Divisibility Property for `u = 105 * p` (`p > 420`)**:
For any valid period `q` with `q / 2 = 105 * p` (`p > 420` prime), the full MO #516491
Divisibility Property follows unconditionally from the SINGLE finite cold-start base
`HasColdStart105 p 130`. -/
theorem divisibility_of_105p_of_cold_start (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp421 : 421 ≤ p)
    (hq_half : q / 2 = 105 * p)
    (hcold : HasColdStart105 p 130) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q := by
  apply divisibility_of_full_clean_closure n q hn h3 hv
  rw [hq_half]
  exact inCleanClosure_full_of_105p_of_cold_start hp hp421 hcold

end OeisA380328
