import OeisA380328.PrimePowerCascade

namespace OeisA380328

/-!
### Section 24: Linear-Scale Multi-Block Lift & Complete Elimination of All `k ≤ 239` (Theorems 83–84)

Improving Section 23's `O(q^2)` lift (`q^2 + 3q ≤ 27k - 6`) by combining:
1. Direct `5^e` lifting (`5^e ∣ a1` for EVERY `5^e ≤ 10 * k`, since `x = 3` reflects to `2*3 - 5 = 1`!);
2. Multi-block reflection (`c = 2` kills `x > q / 2` via `d = 2x - q < q`; `c = 3` kills
   `q / 3 < x < q / 2` via `d = 3x - q < q / 2`), restricting `3 ∣ x` to `x < q / 3`;
3. Linear-scale smooth lifts mod `2, 4, 8, 5` (`x + q`, `x + 2q`, `x + 4q`, and `2x + q`
   for `c = 2`), forcing `120 ∣ x`, hence `q > 3 * x ≥ 360` AND `q^(2e) + 15 * q^e ≤ 405 * k - 90`!

This yields two striking uniform theorems with ZERO finite prime lists and ZERO casework on `k`:
- **Theorem 83 (`inCleanClosure_three_mul_prime_linear_lift_dvd`)**:
  For EVERY prime `p ≥ 5` and ANY least missing prime `r` of `InCleanClosure (3 * p)`
  (`3 * k * r = 3 * p + a1`, `k ≥ 11` odd, `2^v ∣ a1` with `9 * k - 1 ≤ 2^v`),
  EVERY odd prime power `q ^ e` (`q ≥ 5`, `e ≥ 1`) with `q ^ e ≤ 2 * k` AND
  `(q ^ e ≤ 360 ∨ q ^ (2 * e) + 15 * q ^ e ≤ 405 * k - 90)` MUST divide `a1`!
- **Theorem 84 (`inCleanClosure_three_mul_prime_k_ge_241`)**:
  For EVERY odd `k ∈ [11, 239]`, every odd prime power dividing `3 * k + 1` is
  `≤ (3 * k + 1) / 2 ≤ min(2 * k, 359)`, so Theorem 83 forces `(3 * k + 1) ∣ a1`,
  killing ALL 115 consecutive odd values `k ∈ [11, 239]` in ONE 15-line proof and forcing
  **`k ≥ 241`** (where ALL 70 primes `5 ≤ q ≤ 359` divide `a1`, pushing `a1 > 10^150`)!
-/

/-- Multi-block `r`-smooth non-smoothness obstruction for `c ∈ {1, 2, 3}`. -/
private theorem not_r_smooth_of_shift_c {u r c N : Nat} (hu : 3 ≤ u)
    (hr1 : 1 ≤ r) (hru : r < u)
    (hnot_in : ¬ InCleanClosure u r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x)
    (hc1 : 1 ≤ c) (hc3 : c ≤ 3)
    (hN1 : 1 ≤ N) (hN_lt : N < (4 - c) * u) (hN_cop : Nat.gcd N u = 1)
    (hrdvd : r ∣ N + c * u) : ¬ IsSmooth r N := by
  intro hsm
  have hN_le4u : N ≤ 4 * u := by
    have : (4 - c) * u ≤ 4 * u := Nat.mul_le_mul_right u (by omega)
    omega
  have hin := inCleanClosure_of_r_smooth hu hru hmin N hN1 hN_le4u hN_cop hsm
  let d := N / u
  have hd_le : d + c ≤ 3 := by
    have hlt : d < 4 - c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm u (4 - c)]; exact hN_lt)
    omega
  have hdiv : u * d + N % u = N := Nat.div_add_mod N u
  have hrdvd' : r ∣ N % u + (d + c) * u := by
    have heq : N % u + (d + c) * u = N + c * u := by
      rw [Nat.add_mul, Nat.mul_comm d u]; omega
    rw [heq]; exact hrdvd
  have hr_in := InCleanClosure.of_dvd (u := u) hin hd_le hrdvd' (by rw [Nat.mod_eq_of_lt hru]; omega)
  rw [Nat.mod_eq_of_lt hru] at hr_in
  exact hnot_in hr_in

/-- Helper: if `1 ≤ m` and every prime power `q^e ∣ m` divides `A`, then `m ∣ A`. -/
private theorem dvd_of_pp_dvd {m A : Nat} (hm : 1 ≤ m)
    (h : ∀ q e, IsPrime q → 1 ≤ e → q ^ e ∣ m → q ^ e ∣ A) : m ∣ A := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact Nat.one_dvd A
    · have hn2 : 2 ≤ n := by omega
      rcases exists_prime_dvd hn2 with ⟨q, hq, hqdvd⟩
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
              have : 2 * z ≤ q * z := Nat.mul_le_mul_right z hq.1; omega
            rcases ihy z hz_lt hz_pos with ⟨e', w, hw_eq, hnqw⟩
            refine ⟨e' + 1, w, ?_, hnqw⟩
            rw [hz, hw_eq, Nat.pow_succ, Nat.mul_comm (q ^ e') q, Nat.mul_assoc]
          · exact ⟨0, y, by simp, hqy⟩
      rcases hstep n (by omega) with ⟨e, m', hn_eq, hnqm'⟩
      have he1 : 1 ≤ e := by
        by_cases he0 : e = 0
        · rw [he0, Nat.pow_zero, Nat.one_mul] at hn_eq; exact absurd (hn_eq ▸ hqdvd) hnqm'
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
        have hpow_cop : ∀ t, Nat.gcd (q ^ t) m' = 1 := by
          intro t; induction t with
          | zero => simp
          | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj hqm'
        exact hpow_cop e
      rw [hn_eq]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hqe_dvd_A hm'_dvd_A

/-- Helper: given `q` prime and `b, r` with `q ∤ b` and `q ∤ r`, find `x ∈ [1, q-1]` with `q ∣ b + x * r`. -/
private theorem exists_x_mod_q {q b r : Nat} (hq : IsPrime q) (hnb : ¬ q ∣ b) (hnr : ¬ q ∣ r) :
    ∃ x, 1 ≤ x ∧ x < q ∧ q ∣ b + x * r := by
  have hq2 : 2 ≤ q := hq.1
  have hr_cop : Nat.gcd r q = 1 := gcd_prime_eq_one_of_not_dvd hq hnr
  let f : Nat → Nat := fun i => (r ^ i) % q
  rcases exists_eq_of_lt_bound q f (fun i _ => Nat.mod_lt _ (by omega)) with ⟨i, j, hij, _, hfeq⟩
  have hpow_cop : ∀ t, Nat.gcd (r ^ t) q = 1 := by
    intro t; induction t with
    | zero => simp
    | succ k ihk => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihk hr_cop
  have hr_pos : 1 ≤ r := by
    by_cases hr0 : r = 0; · exact absurd (hr0 ▸ Nat.dvd_zero q) hnr
    · omega
  have hpow_ge1 : ∀ t, 1 ≤ r ^ t := fun t => Nat.one_le_pow t r hr_pos
  have hpow_sub : r ^ j = r ^ i * r ^ (j - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hq_dvd_diff : q ∣ r ^ i * (r ^ (j - i) - 1) := by
    have hle : r ^ i ≤ r ^ j := by rw [hpow_sub]; exact Nat.le_mul_of_pos_right _ (hpow_ge1 (j - i))
    have hdiff_eq : r ^ j - r ^ i = r ^ i * (r ^ (j - i) - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow_sub]
    have hd1 : (r ^ j - r ^ i) % q = 0 := by
      have h1 := Nat.div_add_mod (r ^ i) q
      have h2 := Nat.div_add_mod (r ^ j) q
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

/-- Helper: given `c ∈ {1, 2, 3}`, `D = q^(e-1) * d` with `3 ∤ D`, `d ∣ b1`, `q ∣ c * b1 + d * r`,
and `D ≤ (4 - c) * (3 * k) - 2`, derive a contradiction via Theorem 77/78! -/
private theorem kill_via_c_lift {p r k v a1 q e b1 c d : Nat}
    (hp : IsPrime p) (_hp5 : 5 ≤ p)
    (hr1 : 1 ≤ r) (hru : r < 3 * p) (hr_cop : Nat.gcd r (3 * p) = 1)
    (hnot_in : ¬ InCleanClosure (3 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x)
    (hk_ge : 11 ≤ k) (_ha1_pos : 1 ≤ a1) (ha1_3 : 3 * a1 ≤ r)
    (h3kr : 3 * k * r = 3 * p + a1) (h3_dvd_a1 : 3 ∣ a1)
    (h2v_ge : 9 * k - 1 ≤ 2 ^ v) (hr_ge_9_2v : 9 * 2 ^ v ≤ r)
    (hq : IsPrime q) (hq5 : 5 ≤ q) (hq_n3 : q % 3 ≠ 0) (hq_lt_r : q < r)
    (hb1_eq : a1 = q ^ (e - 1) * b1) (hq_nb1 : ¬ q ∣ b1)
    (hc1 : 1 ≤ c) (hc3 : c ≤ 3)
    (hd1 : 1 ≤ d) (hd3 : d % 3 ≠ 0) (hd_dvd_b1 : d ∣ b1)
    (hq_dvd_cbdr : q ∣ c * b1 + d * r)
    (hD_le : q ^ (e - 1) * d ≤ (4 - c) * (3 * k) - 2) : False := by
  have hprime3 : IsPrime 3 := ⟨by omega, fun t ht => by
    have hle := Nat.le_of_dvd (by omega) ht; have hpos := Nat.pos_of_dvd_of_pos ht (by omega)
    by_cases h2 : t = 2; · subst h2; rcases ht with ⟨w, hw⟩; omega
    · omega⟩
  let D := q ^ (e - 1) * d
  have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow (e - 1) q (by omega)) hd1
  have hD_lt_r : D < r := by
    have : (4 - c) * (3 * k) - 2 ≤ 9 * k - 2 := by
      have : (4 - c) * (3 * k) ≤ 3 * (3 * k) := Nat.mul_le_mul_right (3 * k) (by omega)
      omega
    dsimp only [D]; omega
  have hD_3 : D % 3 ≠ 0 := by
    intro h0
    have h3D : 3 ∣ q ^ (e - 1) * d := Nat.dvd_of_mod_eq_zero h0
    rcases prime_dvd_mul hprime3 h3D with h1 | h2
    · have hpow_n3 : ∀ t, ¬ 3 ∣ q ^ t := by
        intro t; induction t with
        | zero => intro h; rw [Nat.pow_zero] at h; have := Nat.le_of_dvd (by decide) h; omega
        | succ j ihj =>
          intro h; rw [Nat.pow_succ] at h
          rcases prime_dvd_mul hprime3 h with h' | h'
          · exact ihj h'
          · rcases h' with ⟨w, hw⟩; omega
      exact hpow_n3 (e - 1) h1
    · rcases h2 with ⟨w, hw⟩; omega
  rcases hd_dvd_b1 with ⟨b1', hb1'⟩
  have ha1_fac : a1 = D * b1' := by dsimp only [D]; rw [hb1_eq, hb1', Nat.mul_assoc]
  let N := c * a1 + D * r
  have hN_pos : 1 ≤ N := by have : 1 ≤ D * r := Nat.mul_pos hD_pos (by omega); dsimp only [N]; omega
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
  have hN_lt : N < (4 - c) * (3 * p) := by
    have h1 : (4 - c) * (3 * k * r) = (4 - c) * (3 * p) + (4 - c) * a1 := by rw [h3kr, Nat.mul_add]
    have h2 : c * a1 + (4 - c) * a1 = 4 * a1 := by rw [← Nat.add_mul]; congr 1; omega
    have h3 : D * r + 2 * r ≤ (4 - c) * (3 * k * r) := by
      have hle : D + 2 ≤ (4 - c) * (3 * k) := by dsimp only [D]; omega
      calc D * r + 2 * r = (D + 2) * r := (Nat.add_mul D 2 r).symm
        _ ≤ (4 - c) * (3 * k) * r := Nat.mul_le_mul_right r hle
        _ = (4 - c) * (3 * k * r) := Nat.mul_assoc (4 - c) (3 * k) r
    have h4a1_lt_2r : 4 * a1 < 2 * r := by omega
    dsimp only [N]; omega
  have hN_n3 : ¬ 3 ∣ N := by
    intro h3N
    have h3ca : 3 ∣ c * a1 := Nat.dvd_mul_left_of_dvd h3_dvd_a1 c
    have hsub : N - c * a1 = D * r := by dsimp only [N]; omega
    have h3Dr : 3 ∣ D * r := hsub ▸ Nat.dvd_sub h3N h3ca
    rcases prime_dvd_mul hprime3 h3Dr with h1 | h2
    · rcases h1 with ⟨w, hw⟩; omega
    · have hg : 3 ∣ Nat.gcd r (3 * p) := Nat.dvd_gcd h2 (Nat.dvd_mul_right 3 p)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  have hN_np : ¬ p ∣ N := by
    intro hpN
    have hpcu : p ∣ c * (3 * p) := by rw [← Nat.mul_assoc]; exact Nat.dvd_mul_left p (c * 3)
    have hp_sum : p ∣ N + c * (3 * p) := Nat.dvd_add hpN hpcu
    have hsum_eq : N + c * (3 * p) = (3 * c * k + D) * r := by
      have h1 : c * (3 * k * r) = c * (3 * p) + c * a1 := by rw [h3kr, Nat.mul_add]
      have h2 : (3 * c * k + D) * r = c * (3 * k * r) + D * r := by
        rw [Nat.add_mul]; congr 1
        calc 3 * c * k * r = c * 3 * k * r := by rw [Nat.mul_comm 3 c]
          _ = c * (3 * k * r) := by rw [Nat.mul_assoc c 3 k, Nat.mul_assoc c (3 * k) r]
      rw [h2, h1]; dsimp only [N]; omega
    rw [hsum_eq] at hp_sum
    rcases prime_dvd_mul hp hp_sum with hpc | hpr
    · have hlt_p : 3 * c * k + D < p := by
        have h882 : 882 ≤ r := by omega
        have hle : 882 * (9 * k - 1) ≤ 9 * p := by
          calc 882 * (9 * k - 1) = (9 * k - 1) * 882 := Nat.mul_comm _ _
            _ ≤ (9 * k - 1) * r := Nat.mul_le_mul_left _ h882
            _ ≤ 9 * p := h9p_ge
        have hD_le9k : D ≤ 9 * k - 2 := by
          have : (4 - c) * (3 * k) ≤ 3 * (3 * k) := Nat.mul_le_mul_right (3 * k) (by omega)
          dsimp only [D]; omega
        have h3ck : 3 * c * k ≤ 9 * k := Nat.mul_le_mul_right k (by omega)
        omega
      have := Nat.le_of_dvd (by omega) hpc; omega
    · have hg : p ∣ Nat.gcd r (3 * p) := Nat.dvd_gcd hpr (Nat.dvd_mul_left p 3)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; have := hp.1; omega
  have hN_cop : Nat.gcd N (3 * p) = 1 := by
    have hc3 := gcd_prime_eq_one_of_not_dvd hprime3 hN_n3
    have hcp := gcd_prime_eq_one_of_not_dvd hp hN_np
    rw [Nat.gcd_comm]
    exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hc3) (by rw [Nat.gcd_comm]; exact hcp)
  have hrdvd : r ∣ N + c * (3 * p) := by
    refine ⟨3 * c * k + D, ?_⟩
    have h1 : c * (3 * k * r) = c * (3 * p) + c * a1 := by rw [h3kr, Nat.mul_add]
    have h2 : r * (3 * c * k + D) = c * (3 * k * r) + D * r := by
      rw [Nat.mul_add, Nat.mul_comm r D]; congr 1
      calc r * (3 * c * k) = 3 * c * k * r := Nat.mul_comm _ _
        _ = c * 3 * k * r := by rw [Nat.mul_comm 3 c]
        _ = c * (3 * k * r) := by rw [Nat.mul_assoc c 3 k, Nat.mul_assoc c (3 * k) r]
    rw [h2, h1]; dsimp only [N]; omega
  have hN_sm : IsSmooth r N := by
    have hN_fac : N = D * (c * b1' + r) := by
      dsimp only [N]; rw [ha1_fac, Nat.mul_add, Nat.mul_comm c (D * b1'), Nat.mul_assoc, Nat.mul_comm b1' c]
    have hq_nd : ¬ q ∣ d := fun hqd => hq_nb1 (hb1'.symm ▸ Nat.dvd_mul_right_of_dvd hqd b1')
    have hcop_q_d : Nat.Coprime q d := by
      rw [Nat.Coprime, Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hq hq_nd
    have hq_dvd_S : q ∣ c * b1' + r := by
      have : q ∣ d * (c * b1' + r) := by
        rw [Nat.mul_add, Nat.mul_comm d (c * b1'), Nat.mul_assoc, Nat.mul_comm b1' d, ← hb1']
        exact hq_dvd_cbdr
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop_q_d this
    rcases hq_dvd_S with ⟨Q, hQ⟩
    have hQ_lt_r : Q < r := by
      have hb1'_le : b1' ≤ a1 := by
        have : 1 * b1' ≤ D * b1' := Nat.mul_le_mul_right b1' hD_pos; omega
      have hcb1'_le : c * b1' ≤ r := by
        have : c * b1' ≤ 3 * b1' := Nat.mul_le_mul_right b1' hc3; omega
      have h5Q : 5 * Q ≤ c * b1' + r := by
        calc 5 * Q ≤ q * Q := Nat.mul_le_mul_right Q hq5
          _ = c * b1' + r := hQ.symm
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
  exact not_r_smooth_of_shift_c (by omega) hr1 hru hnot_in hmin hc1 hc3 hN_pos hN_lt hN_cop hrdvd hN_sm

/-- Helper: `5 ^ e ∣ a1` for EVERY `e ≥ 1` with `5 ^ e ≤ 9 * k - 1` (proved directly via `c ∈ {1, 2}`)! -/
private theorem five_pow_dvd_a1_of_le {p r k v a1 : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hr1 : 1 ≤ r) (hru : r < 3 * p) (hr_cop : Nat.gcd r (3 * p) = 1)
    (hnot_in : ¬ InCleanClosure (3 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x)
    (hk_ge : 11 ≤ k) (ha1_pos : 1 ≤ a1) (ha1_3 : 3 * a1 ≤ r)
    (h3kr : 3 * k * r = 3 * p + a1) (h3_dvd_a1 : 3 ∣ a1)
    (h2v_ge : 9 * k - 1 ≤ 2 ^ v) (h2v_dvd : 2 ^ v ∣ a1) (hr_ge_9_2v : 9 * 2 ^ v ≤ r) :
    ∀ e, 5 ^ e ≤ 9 * k - 1 → 5 ^ e ∣ a1 := by
  have hp5_prime : IsPrime 5 := ⟨by decide, fun d hd => by
    have hle : d < 6 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
    have hfin : ∀ x : Fin 6, x.val ∣ 5 → x.val = 1 ∨ x.val = 5 := by decide
    exact hfin ⟨d, hle⟩ hd⟩
  have hr_prime : IsPrime r :=
    inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hnot_in hmin
  have h4_dvd_a1 : 4 ∣ a1 := by
    have h98 : 98 ≤ 2 ^ v := by omega
    have hv2 : 2 ≤ v := by
      by_cases h0 : v = 0; · rw [h0] at h98; omega
      · by_cases h1 : v = 1; · rw [h1] at h98; omega
        · omega
    have h4_2v : 4 ∣ 2 ^ v := by
      have hsub : v = 2 + (v - 2) := (Nat.add_sub_of_le hv2).symm
      rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ 2) _
    exact Nat.dvd_trans h4_2v h2v_dvd
  intro e
  induction e with
  | zero => intro _; simp
  | succ e' ih =>
    intro hle
    have hle' : 5 ^ e' ≤ 9 * k - 1 :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ e')) hle
    have hprev : 5 ^ e' ∣ a1 := ih hle'
    by_cases hcur : 5 ^ (e' + 1) ∣ a1
    · exact hcur
    · exfalso
      rcases hprev with ⟨b1, hb1_eq⟩
      have h5_nb1 : ¬ 5 ∣ b1 := fun h => by
        rcases h with ⟨w, hw⟩; apply hcur; refine ⟨w, ?_⟩
        rw [hb1_eq, hw, ← Nat.mul_assoc, ← Nat.pow_succ]
      have h5_nr : ¬ 5 ∣ r := fun h => by rcases hr_prime.2 5 h with h1 | h2 <;> omega
      rcases exists_x_mod_q hp5_prime h5_nb1 h5_nr with ⟨x, hx1, hx_lt, h5_dvd⟩
      have hcop4 : Nat.Coprime 4 (5 ^ e') := by
        have h45 : Nat.gcd 4 5 = 1 := by decide
        have hpow : ∀ t, Nat.gcd 4 (5 ^ t) = 1 := by
          intro t; induction t with
          | zero => simp
          | succ j ihj =>
            rw [Nat.pow_succ, Nat.gcd_comm]
            exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact h45)
        exact hpow e'
      have h4_b1 : 4 ∣ b1 := Nat.Coprime.dvd_of_dvd_mul_left hcop4 (hb1_eq ▸ h4_dvd_a1)
      have h5e_le : 5 ^ e' * 4 ≤ 9 * k - 2 := by
        have : 5 ^ e' * 5 = 5 ^ (e' + 1) := (Nat.pow_succ 5 e').symm
        have : 1 ≤ 5 ^ e' := Nat.one_le_pow e' 5 (by omega)
        omega
      by_cases hx3 : x = 3
      · subst hx3
        -- c = 2, d = 1: 5 ∣ 2 * b1 + 1 * r since 2*(b1 + 3*r) = 2*b1 + 6*r ≡ 2*b1 + r (mod 5)!
        have h5_21 : 5 ∣ 2 * b1 + 1 * r := by
          have h2 := Nat.dvd_mul_left_of_dvd h5_dvd 2
          have heq : 2 * (b1 + 3 * r) - 5 * r = 2 * b1 + 1 * r := by omega
          exact heq ▸ Nat.dvd_sub h2 (Nat.dvd_mul_right 5 r)
        have hD_le2 : 5 ^ e' * 1 ≤ (4 - 2) * (3 * k) - 2 := by
          have : 5 ^ e' * 5 = 5 ^ (e' + 1) := (Nat.pow_succ 5 e').symm
          omega
        exact kill_via_c_lift (e := e' + 1) hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1
          h2v_ge hr_ge_9_2v hp5_prime (by decide) (by decide) (by omega) hb1_eq h5_nb1
          (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) (by omega : 1 ≤ 1) (by omega) (Nat.one_dvd b1) h5_21 hD_le2
      · -- x ∈ {1, 2, 4}, all divide 4 ∣ b1!
        have hx_dvd_b1 : x ∣ b1 := by
          have hx_dvd_4 : x ∣ 4 := by
            by_cases h1 : x = 1
            · subst h1; decide
            · by_cases h2 : x = 2
              · subst h2; decide
              · have h4 : x = 4 := by omega
                subst h4; decide
          exact Nat.dvd_trans hx_dvd_4 h4_b1
        have hD_le1 : 5 ^ e' * x ≤ (4 - 1) * (3 * k) - 2 := by
          have : 5 ^ e' * x ≤ 5 ^ e' * 4 := Nat.mul_le_mul_left _ (by omega)
          omega
        exact kill_via_c_lift (e := e' + 1) hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1
          h2v_ge hr_ge_9_2v hp5_prime (by decide) (by decide) (by omega) hb1_eq h5_nb1
          (by omega : 1 ≤ 1) (by omega : 1 ≤ 3) hx1 (by omega) hx_dvd_b1 (by simpa using h5_dvd) hD_le1

private theorem mod5_x_q_witness (x q : Nat) (hx : x % 5 ≠ 0) (hq : q % 5 ≠ 0) :
    (x + 1 * q) % 5 = 0 ∨ (x + 2 * q) % 5 = 0 ∨ (x + 4 * q) % 5 = 0 ∨ (2 * x + q) % 5 = 0 := by
  have hx5 : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have hq5m : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  rcases hx5 with a | a | a | a <;> rcases hq5m with b | b | b | b <;> omega

set_option maxHeartbeats 800000 in
/-- **Theorem 83 (Linear-Scale Prime-Power Divisibility Law for `u = 3 * p`)**:
For EVERY prime `p ≥ 5` and ANY least missing prime `r` of `InCleanClosure (3 * p)`
(`3 * k * r = 3 * p + a1`, `k ≥ 11`, `3 * a1 ≤ r`, `3 ∣ a1`, `2 ^ v ∣ a1` with `9 * k - 1 ≤ 2 ^ v`):
EVERY odd prime power `q ^ e` (`q ≥ 5` prime, `e ≥ 1`) satisfying
`q ^ e ≤ 2 * k` AND (`q ^ e ≤ 360 ∨ q ^ (2 * e) + 15 * q ^ e ≤ 405 * k - 90`)
MUST divide `a1`! -/
theorem inCleanClosure_three_mul_prime_linear_lift_dvd {p r k v a1 : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hr1 : 1 ≤ r) (hru : r < 3 * p) (hr_cop : Nat.gcd r (3 * p) = 1)
    (hnot_in : ¬ InCleanClosure (3 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x)
    (hk_ge : 11 ≤ k) (ha1_pos : 1 ≤ a1) (ha1_3 : 3 * a1 ≤ r)
    (h3kr : 3 * k * r = 3 * p + a1) (h3_dvd_a1 : 3 ∣ a1)
    (h2v_ge : 9 * k - 1 ≤ 2 ^ v) (h2v_dvd : 2 ^ v ∣ a1) :
    ∀ q e, IsPrime q → 5 ≤ q → 1 ≤ e → q ^ e ≤ 2 * k →
      (q ^ e ≤ 360 ∨ q ^ (2 * e) + 15 * q ^ e ≤ 405 * k - 90) → q ^ e ∣ a1 := by
  have hr_prime : IsPrime r :=
    inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hnot_in hmin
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
  have hpow2_dvd_a1 : ∀ s, 2 ^ s ≤ 9 * k - 1 → 2 ^ s ∣ a1 := by
    intro s hs
    have hle_2v : 2 ^ s ≤ 2 ^ v := Nat.le_trans hs h2v_ge
    have hs_le_v : s ≤ v := by
      by_cases hgt : v < s
      · have : 2 ^ v < 2 ^ s := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt; omega
      · omega
    have h2s_dvd_2v : 2 ^ s ∣ 2 ^ v := by
      have hsub : v = s + (v - s) := (Nat.add_sub_of_le hs_le_v).symm
      rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ s) _
    exact Nat.dvd_trans h2s_dvd_2v h2v_dvd
  have hpow5_dvd_a1 : ∀ t, 5 ^ t ≤ 9 * k - 1 → 5 ^ t ∣ a1 :=
    five_pow_dvd_a1_of_le hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1 h2v_ge h2v_dvd hr_ge_9_2v
  suffices hmain : ∀ N, ∀ q e, N = q ^ e → IsPrime q → 5 ≤ q → 1 ≤ e → q ^ e ≤ 2 * k →
      (q ^ e ≤ 360 ∨ q ^ (2 * e) + 15 * q ^ e ≤ 405 * k - 90) → q ^ e ∣ a1 by
    intro q e hq hq5 he1 h2k hcond
    exact hmain (q ^ e) q e rfl hq hq5 he1 h2k hcond
  intro N
  induction N using Nat.strongRecOn with
  | ind n ih =>
    intro q e hn_eq hq hq5 he1 hqe_2k hcond
    by_cases hq_eq5 : q = 5
    · subst hq_eq5; exact hpow5_dvd_a1 e (by omega)
    have hq7 : 7 ≤ q := by
      by_cases h6 : q = 6; · subst h6; rcases hq.2 2 (by decide) with h1 | h2 <;> omega
      · omega
    have hq_odd : q % 2 = 1 := by
      by_cases h0 : q % 2 = 0; · rcases hq.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
      · omega
    have hq_n3 : q % 3 ≠ 0 := by
      intro h0; rcases hq.2 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    have hq_le_qe : q ≤ q ^ e := by
      calc q = q ^ 1 := (Nat.pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he1
    have hqe_lt_r : q ^ e < r := by omega
    have hqe_eq : q ^ (e - 1) * q = q ^ e := by
      have he : (e - 1) + 1 = e := by omega
      calc q ^ (e - 1) * q = q ^ ((e - 1) + 1) := (Nat.pow_succ q (e - 1)).symm
        _ = q ^ e := by rw [he]
    have hqem1_dvd : q ^ (e - 1) ∣ a1 := by
      by_cases he_eq1 : e = 1
      · subst he_eq1; simp
      · have hlt_qe : q ^ (e - 1) < q ^ e := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega)
        have hcond' : q ^ (e - 1) ≤ 360 ∨ q ^ (2 * (e - 1)) + 15 * q ^ (e - 1) ≤ 405 * k - 90 := by
          rcases hcond with h360 | hsq
          · exact Or.inl (by omega)
          · right
            have h1 : q ^ (2 * (e - 1)) ≤ q ^ (2 * e) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        exact ih (q ^ (e - 1)) (hn_eq ▸ hlt_qe) q (e - 1) rfl hq hq5 (by omega) (by omega) hcond'
    by_cases hqe_dvd : q ^ e ∣ a1
    · exact hqe_dvd
    · exfalso
      rcases hqem1_dvd with ⟨b1, hb1_eq⟩
      have hq_nb1 : ¬ q ∣ b1 := fun h => by
        rcases h with ⟨w, hw⟩; apply hqe_dvd; refine ⟨w, ?_⟩
        rw [hb1_eq, hw, ← Nat.mul_assoc, hqe_eq]
      have hq_nr : ¬ q ∣ r := fun h => by rcases hr_prime.2 q h with h1 | h2 <;> omega
      rcases exists_x_mod_q hq hq_nb1 hq_nr with ⟨x, hx1, hx_lt, hq_dvd_bxr⟩
      -- Helper: any m ≤ 9*k - 1 with 3 ∤ m, q ∤ m, and every prime power q'^e' ∣ m (q' ≥ 7) < q^e divides b1!
      have hd_dvd_b1 : ∀ d, 1 ≤ d → d % 3 ≠ 0 → ¬ q ∣ d → d ≤ 9 * k - 1 →
          (∀ q' e', IsPrime q' → 7 ≤ q' → 1 ≤ e' → q' ^ e' ∣ d → q' ^ e' < q ^ e) →
          d ∣ b1 := by
        intro d hd1 hd3 hqnd hd9k hodd_lt
        have hd_dvd_a1 : d ∣ a1 := by
          apply dvd_of_pp_dvd hd1
          intro q' e' hq' he' hq'd
          by_cases h2 : q' = 2
          · subst h2; exact hpow2_dvd_a1 e' (Nat.le_trans (Nat.le_of_dvd hd1 hq'd) hd9k)
          · by_cases h5 : q' = 5
            · subst h5; exact hpow5_dvd_a1 e' (Nat.le_trans (Nat.le_of_dvd hd1 hq'd) hd9k)
            · have hq'ne3 : q' ≠ 3 := by
                intro h3; subst h3
                have h3d : 3 ∣ d := Nat.dvd_trans (by
                  have : e' = 1 + (e' - 1) := by omega
                  rw [this, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 3 _) hq'd
                rcases h3d with ⟨w, hw⟩; omega
              have hq'7 : 7 ≤ q' := by
                have := hq'.1
                by_cases h4 : q' = 4; · subst h4; rcases hq'.2 2 (by decide) with h1 | h2 <;> omega
                · by_cases h6 : q' = 6; · subst h6; rcases hq'.2 2 (by decide) with h1 | h2 <;> omega
                  · omega
              have hlt_qe : q' ^ e' < q ^ e := hodd_lt q' e' hq' hq'7 he' hq'd
              have hcond' : q' ^ e' ≤ 360 ∨ q' ^ (2 * e') + 15 * q' ^ e' ≤ 405 * k - 90 := by
                rcases hcond with h360 | hsq
                · exact Or.inl (by omega)
                · right
                  have hsq1 : q' ^ (2 * e') = q' ^ e' * q' ^ e' := by rw [← Nat.pow_add, show e' + e' = 2 * e' by omega]
                  have hsq2 : q ^ (2 * e) = q ^ e * q ^ e := by rw [← Nat.pow_add, show e + e = 2 * e by omega]
                  have hle : q' ^ e' * q' ^ e' ≤ q ^ e * q ^ e := Nat.mul_le_mul (by omega) (by omega)
                  omega
              exact ih (q' ^ e') (hn_eq ▸ hlt_qe) q' e' rfl hq' (by omega) he' (by omega) hcond'
        have hcop_d_q : Nat.Coprime d (q ^ (e - 1)) := by
          have hdq : Nat.gcd d q = 1 := gcd_prime_eq_one_of_not_dvd hq hqnd
          have hpow : ∀ t, Nat.gcd d (q ^ t) = 1 := by
            intro t; induction t with
            | zero => simp
            | succ j ihj =>
              rw [Nat.pow_succ, Nat.gcd_comm]
              exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact hdq)
          exact hpow (e - 1)
        exact Nat.Coprime.dvd_of_dvd_mul_left hcop_d_q (hb1_eq ▸ hd_dvd_a1)
      -- Helper for d = 2^t * rem (rem < q) or d = 5 * rem (rem < q): all prime powers ≥ 7 dividing d divide rem < q ≤ q^e!
      have hd_dvd_b1_pow2 : ∀ d t rem, 1 ≤ d → d % 3 ≠ 0 → ¬ q ∣ d → d ≤ 9 * k - 1 →
          d = 2 ^ t * rem → 1 ≤ rem → rem < q → d ∣ b1 := by
        intro d t rem hd1 hd3 hqnd hd9k hfac hrem1 hrem_lt
        apply hd_dvd_b1 d hd1 hd3 hqnd hd9k
        intro q' e' hq' hq'7 he' hq'd
        have hq'odd : q' % 2 = 1 := by
          by_cases h0 : q' % 2 = 0; · rcases hq'.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
          · omega
        have hcop : Nat.Coprime (q' ^ e') (2 ^ t) := by
          have hq'2 : Nat.gcd q' 2 = 1 := by
            have := Nat.gcd_dvd_left q' 2; have h2d := Nat.gcd_dvd_right q' 2
            have hpos : 0 < Nat.gcd q' 2 := Nat.gcd_pos_of_pos_left 2 (by omega)
            have hle := Nat.le_of_dvd (by omega) h2d
            by_cases heq2 : Nat.gcd q' 2 = 2
            · rw [heq2] at this; rcases this with ⟨w, hw⟩; omega
            · omega
          have hp1 : ∀ s, Nat.gcd (q' ^ s) 2 = 1 := by
            intro s; induction s with
            | zero => simp
            | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj hq'2
          have hp2 : ∀ s, Nat.gcd (q' ^ e') (2 ^ s) = 1 := by
            intro s; induction s with
            | zero => simp
            | succ j ihj =>
              rw [Nat.pow_succ, Nat.gcd_comm]
              exact gcd_mul_eq_one (Nat.one_le_pow e' q' (by omega)) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact hp1 e')
          exact hp2 t
        have hq'rem : q' ^ e' ∣ rem := Nat.Coprime.dvd_of_dvd_mul_left hcop (hfac ▸ hq'd)
        have := Nat.le_of_dvd hrem1 hq'rem; omega
      have hd_dvd_b1_5 : ∀ d rem, 1 ≤ d → d % 3 ≠ 0 → ¬ q ∣ d → d ≤ 9 * k - 1 →
          d = 5 * rem → 1 ≤ rem → rem < q → d ∣ b1 := by
        intro d rem hd1 hd3 hqnd hd9k hfac hrem1 hrem_lt
        apply hd_dvd_b1 d hd1 hd3 hqnd hd9k
        intro q' e' hq' hq'7 he' hq'd
        have hcop : Nat.Coprime (q' ^ e') 5 := by
          have hq'5 : Nat.gcd q' 5 = 1 := by
            rw [Nat.gcd_comm]
            exact gcd_prime_eq_one_of_not_dvd hq' (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
          have hp1 : ∀ s, Nat.gcd (q' ^ s) 5 = 1 := by
            intro s; induction s with
            | zero => simp
            | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj hq'5
          exact hp1 e'
        have hq'rem : q' ^ e' ∣ rem := Nat.Coprime.dvd_of_dvd_mul_left hcop (hfac ▸ hq'd)
        have := Nat.le_of_dvd hrem1 hq'rem; omega
      -- Step 1: Rule out 3 ∤ x (c = 1, d = x)
      have hx_3 : x % 3 = 0 := by
        by_cases hx3 : x % 3 ≠ 0
        · have hx_b1 : x ∣ b1 := hd_dvd_b1_pow2 x 0 x hx1 hx3 (fun h => by have := Nat.le_of_dvd hx1 h; omega) (by omega) (by simp) hx1 hx_lt
          have hD_le : q ^ (e - 1) * x ≤ (4 - 1) * (3 * k) - 2 := by
            have : q ^ (e - 1) * x ≤ q ^ (e - 1) * q := Nat.mul_le_mul_left _ (by omega)
            omega
          exact absurd (kill_via_c_lift hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1
            h2v_ge hr_ge_9_2v hq hq5 hq_n3 (by omega) hb1_eq hq_nb1 (by omega : 1 ≤ 1) (by omega : 1 ≤ 3)
            hx1 hx3 hx_b1 (by simpa using hq_dvd_bxr) hD_le) id
        · omega
      -- Step 2: Rule out 2 * x > q (c = 2, d = 2 * x - q < q!)
      have h2x_lt : 2 * x < q := by
        by_cases hgt : q < 2 * x
        · let d := 2 * x - q
          have hd1 : 1 ≤ d := by dsimp only [d]; omega
          have hd_lt : d < q := by dsimp only [d]; omega
          have hd3 : d % 3 ≠ 0 := by dsimp only [d]; omega
          have hd_b1 : d ∣ b1 := hd_dvd_b1_pow2 d 0 d hd1 hd3 (fun h => by have := Nat.le_of_dvd hd1 h; omega) (by omega) (by simp) hd1 hd_lt
          have hq_2d : q ∣ 2 * b1 + d * r := by
            have h2 := Nat.dvd_mul_left_of_dvd hq_dvd_bxr 2
            have heq : 2 * (b1 + x * r) - q * r = 2 * b1 + d * r := by
              have hle : q * r ≤ 2 * x * r := Nat.mul_le_mul_right r (by omega)
              dsimp only [d]; rw [Nat.mul_add, Nat.sub_mul, ← Nat.mul_assoc]; omega
            exact heq ▸ Nat.dvd_sub h2 (Nat.dvd_mul_right q r)
          have hD_le : q ^ (e - 1) * d ≤ (4 - 2) * (3 * k) - 2 := by
            have : q ^ (e - 1) * d ≤ q ^ (e - 1) * q := Nat.mul_le_mul_left _ (by omega)
            omega
          exact absurd (kill_via_c_lift hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1
            h2v_ge hr_ge_9_2v hq hq5 hq_n3 (by omega) hb1_eq hq_nb1 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
            hd1 hd3 hd_b1 hq_2d hD_le) id
        · omega
      -- Step 3: Rule out 3 * x > q (c = 3, d = 3 * x - q < q / 2!)
      have h3x_lt : 3 * x < q := by
        by_cases hgt : q < 3 * x
        · let d := 3 * x - q
          have hd1 : 1 ≤ d := by dsimp only [d]; omega
          have hd_lt : d < q := by dsimp only [d]; omega
          have hd3 : d % 3 ≠ 0 := by dsimp only [d]; omega
          have hd_b1 : d ∣ b1 := hd_dvd_b1_pow2 d 0 d hd1 hd3 (fun h => by have := Nat.le_of_dvd hd1 h; omega) (by omega) (by simp) hd1 hd_lt
          have hq_3d : q ∣ 3 * b1 + d * r := by
            have h3 := Nat.dvd_mul_left_of_dvd hq_dvd_bxr 3
            have heq : 3 * (b1 + x * r) - q * r = 3 * b1 + d * r := by
              have hle : q * r ≤ 3 * x * r := Nat.mul_le_mul_right r (by omega)
              dsimp only [d]; rw [Nat.mul_add, Nat.sub_mul, ← Nat.mul_assoc]; omega
            exact heq ▸ Nat.dvd_sub h3 (Nat.dvd_mul_right q r)
          have hD_le : q ^ (e - 1) * d ≤ (4 - 3) * (3 * k) - 2 := by
            have : 2 * d < q := by dsimp only [d]; omega
            have h1 : q ^ (e - 1) * (2 * d) ≤ q ^ (e - 1) * q := Nat.mul_le_mul_left _ (by omega)
            rw [hqe_eq, ← Nat.mul_assoc, Nat.mul_comm (q ^ (e - 1)) 2, Nat.mul_assoc] at h1
            omega
          exact absurd (kill_via_c_lift hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1
            h2v_ge hr_ge_9_2v hq hq5 hq_n3 (by omega) hb1_eq hq_nb1 (by omega : 1 ≤ 3) (by omega : 3 ≤ 3)
            hd1 hd3 hd_b1 hq_3d hD_le) id
        · omega
      -- Helper: for c = 1, m ∈ {1, 2, 4}, d = x + m * q has 3 ∤ d, q ∤ d, q ∣ b1 + d*r, and q^(e-1)*d ≤ 9*k - 2!
      have hkill_xm : ∀ m, (m = 1 ∨ m = 2 ∨ m = 4) → (x + m * q) ∣ b1 → False := by
        intro m hm hdb1
        let d := x + m * q
        have hd1 : 1 ≤ d := by dsimp only [d]; omega
        have hd3 : d % 3 ≠ 0 := by dsimp only [d]; rcases hm with rfl | rfl | rfl <;> omega
        have hq_d : q ∣ b1 + d * r := by
          have heq : b1 + d * r = (b1 + x * r) + q * (m * r) := by
            dsimp only [d]
            calc b1 + (x + m * q) * r = b1 + (x * r + m * q * r) := by rw [Nat.add_mul]
              _ = (b1 + x * r) + q * (m * r) := by rw [Nat.mul_comm m q, Nat.mul_assoc q m r, Nat.add_assoc]
          rw [heq]; exact Nat.dvd_add hq_dvd_bxr (Nat.dvd_mul_right q _)
        have hD_le : q ^ (e - 1) * d ≤ (4 - 1) * (3 * k) - 2 := by
          have h3d : 3 * d < 13 * q := by dsimp only [d]; rcases hm with rfl | rfl | rfl <;> omega
          have h1 : q ^ (e - 1) * (3 * d) ≤ q ^ (e - 1) * (13 * q) := Nat.mul_le_mul_left _ (by omega)
          have hl : q ^ (e - 1) * (3 * d) = 3 * (q ^ (e - 1) * d) := by rw [← Nat.mul_assoc, Nat.mul_comm (q ^ (e - 1)) 3, Nat.mul_assoc]
          have hr' : q ^ (e - 1) * (13 * q) = 13 * q ^ e := by rw [← Nat.mul_assoc, Nat.mul_comm (q ^ (e - 1)) 13, Nat.mul_assoc, hqe_eq]
          omega
        exact kill_via_c_lift hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1
          h2v_ge hr_ge_9_2v hq hq5 hq_n3 (by omega) hb1_eq hq_nb1 (by omega : 1 ≤ 1) (by omega : 1 ≤ 3)
          hd1 hd3 hdb1 (by simpa using hq_d) hD_le
      have hq_nd_xm : ∀ m, ¬ q ∣ x + m * q := fun m h => by
        have hsub : x + m * q - m * q = x := by omega
        have hqx : q ∣ x := hsub ▸ Nat.dvd_sub h (Nat.dvd_mul_left q m)
        have := Nat.le_of_dvd hx1 hqx; omega
      have hxm_le_9k : ∀ m, m ≤ 4 → x + m * q ≤ 9 * k - 1 := by
        intro m hm
        have : m * q ≤ 4 * q := Nat.mul_le_mul_right q hm
        omega
      -- Step 4: Force 8 ∣ x (via x + q, x + 2*q, x + 4*q)!
      have hx_8 : x % 8 = 0 := by
        by_cases h2 : x % 2 = 1
        · have hfac : x + 1 * q = 2 ^ 1 * ((x + q) / 2) := by omega
          exact absurd (hkill_xm 1 (Or.inl rfl) (hd_dvd_b1_pow2 (x + 1 * q) 1 ((x + q) / 2) (by omega) (by omega) (hq_nd_xm 1) (hxm_le_9k 1 (by omega)) hfac (by omega) (by omega))) id
        · by_cases h4 : x % 4 = 2
          · have hfac : x + 2 * q = 2 ^ 2 * ((x + 2 * q) / 4) := by omega
            exact absurd (hkill_xm 2 (Or.inr (Or.inl rfl)) (hd_dvd_b1_pow2 (x + 2 * q) 2 ((x + 2 * q) / 4) (by omega) (by omega) (hq_nd_xm 2) (hxm_le_9k 2 (by omega)) hfac (by omega) (by omega))) id
          · by_cases h8 : x % 8 = 4
            · have hfac : x + 4 * q = 2 ^ 3 * ((x + 4 * q) / 8) := by omega
              exact absurd (hkill_xm 4 (Or.inr (Or.inr rfl)) (hd_dvd_b1_pow2 (x + 4 * q) 3 ((x + 4 * q) / 8) (by omega) (by omega) (hq_nd_xm 4) (hxm_le_9k 4 (by omega)) hfac (by omega) (by omega))) id
            · omega
      -- Step 5: Force 5 ∣ x (via mod-5 shift on x + q, x + 2*q, x + 4*q, or c = 2 with d = 2*x + q)!
      have hx_5 : x % 5 = 0 := by
        by_cases h5 : x % 5 ≠ 0
        · have hq5' : q % 5 ≠ 0 := by
            intro h0; rcases hq.2 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
          have hcases := mod5_x_q_witness x q h5 hq5'
          rcases hcases with c1 | c2 | c4 | c21
          · exact absurd (hkill_xm 1 (Or.inl rfl) (hd_dvd_b1_5 (x + 1 * q) ((x + 1 * q) / 5) (by omega) (by omega) (hq_nd_xm 1) (hxm_le_9k 1 (by omega)) (by omega) (by omega) (by omega))) id
          · exact absurd (hkill_xm 2 (Or.inr (Or.inl rfl)) (hd_dvd_b1_5 (x + 2 * q) ((x + 2 * q) / 5) (by omega) (by omega) (hq_nd_xm 2) (hxm_le_9k 2 (by omega)) (by omega) (by omega) (by omega))) id
          · exact absurd (hkill_xm 4 (Or.inr (Or.inr rfl)) (hd_dvd_b1_5 (x + 4 * q) ((x + 4 * q) / 5) (by omega) (by omega) (hq_nd_xm 4) (hxm_le_9k 4 (by omega)) (by omega) (by omega) (by omega))) id
          · -- c = 2, d = 2 * x + q!
            let d := 2 * x + q
            have hd1 : 1 ≤ d := by dsimp only [d]; omega
            have hd3 : d % 3 ≠ 0 := by dsimp only [d]; omega
            have hqnd : ¬ q ∣ d := fun h => by
              have hsub : 2 * x + q - q = 2 * x := by omega
              have hq2x : q ∣ 2 * x := hsub ▸ Nat.dvd_sub h (Nat.dvd_refl q)
              have := Nat.le_of_dvd (by omega : 0 < 2 * x) hq2x; omega
            have hd_b1 : d ∣ b1 := hd_dvd_b1_5 d (d / 5) hd1 hd3 hqnd (by dsimp only [d]; omega) (by dsimp only [d]; omega) (by dsimp only [d]; omega) (by dsimp only [d]; omega)
            have hq_2d : q ∣ 2 * b1 + d * r := by
              have h2 := Nat.dvd_mul_left_of_dvd hq_dvd_bxr 2
              have heq : 2 * b1 + d * r = 2 * (b1 + x * r) + q * r := by
                dsimp only [d]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
              rw [heq]; exact Nat.dvd_add h2 (Nat.dvd_mul_right q r)
            have hD_le : q ^ (e - 1) * d ≤ (4 - 2) * (3 * k) - 2 := by
              have h3d : 3 * d < 5 * q := by dsimp only [d]; omega
              have h1 : q ^ (e - 1) * (3 * d) ≤ q ^ (e - 1) * (5 * q) := Nat.mul_le_mul_left _ (by omega)
              have hl : q ^ (e - 1) * (3 * d) = 3 * (q ^ (e - 1) * d) := by rw [← Nat.mul_assoc, Nat.mul_comm (q ^ (e - 1)) 3, Nat.mul_assoc]
              have hr' : q ^ (e - 1) * (5 * q) = 5 * q ^ e := by rw [← Nat.mul_assoc, Nat.mul_comm (q ^ (e - 1)) 5, Nat.mul_assoc, hqe_eq]
              omega
            exact absurd (kill_via_c_lift hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1
              h2v_ge hr_ge_9_2v hq hq5 hq_n3 (by omega) hb1_eq hq_nb1 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
              hd1 hd3 hd_b1 hq_2d hD_le) id
        · omega
      -- Now 120 ∣ x (so x ≥ 120, hence q > 3 * x ≥ 360)!
      have hx_ge120 : 120 ≤ x := by omega
      rcases hcond with h360 | hsq_bound
      · omega
      · -- Final 2-adic lift: x = 2^s * x0 (15 ∣ x0 => x0 ≥ 15 => 45 * 2^s < q => d = x + 2^s * q satisfies 45 * d ≤ q^2 + 15 * q)!
        rcases exists_pow_two_mul_odd x hx1 with ⟨s, x0, hx0_odd, hx_eq⟩
        have h15_dvd_x : 15 ∣ x := by omega
        have hcop15_2s : Nat.Coprime 15 (2 ^ s) := by
          have h15_2 : Nat.gcd 15 2 = 1 := by decide
          have hpow : ∀ t, Nat.gcd 15 (2 ^ t) = 1 := by
            intro t; induction t with
            | zero => simp
            | succ j ihj =>
              rw [Nat.pow_succ, Nat.gcd_comm]
              exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact ihj) (by rw [Nat.gcd_comm]; exact h15_2)
          exact hpow s
        have h15_dvd_x0 : 15 ∣ x0 := Nat.Coprime.dvd_of_dvd_mul_left hcop15_2s (hx_eq ▸ h15_dvd_x)
        have hx0_ge15 : 15 ≤ x0 := Nat.le_of_dvd (by omega) h15_dvd_x0
        have h45_2s_lt : 45 * 2 ^ s < q := by
          have : 15 * 2 ^ s ≤ x := by rw [hx_eq, Nat.mul_comm 15]; exact Nat.mul_le_mul_left _ hx0_ge15
          omega
        let d := x + 2 ^ s * q
        let half := (x0 + q) / 2
        have h2half : 2 * half = x0 + q := by omega
        have hd_fac : d = 2 ^ (s + 1) * half := by
          calc d = 2 ^ s * x0 + 2 ^ s * q := by dsimp only [d]; rw [hx_eq]
            _ = 2 ^ s * (x0 + q) := (Nat.mul_add _ _ _).symm
            _ = 2 ^ s * (2 * half) := by rw [h2half]
            _ = 2 ^ (s + 1) * half := by rw [Nat.pow_succ, Nat.mul_assoc]
        have hhalf_lt : half < q := by
          have : x0 ≤ x := by have : 1 * x0 ≤ 2 ^ s * x0 := Nat.mul_le_mul_right x0 Nat.one_le_two_pow; omega
          omega
        have h45d_le : 45 * d ≤ q * q + 15 * q := by
          have h1 : 45 * (2 ^ s * q) ≤ q * q := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right q (by omega)
          dsimp only [d]; omega
        have hD_le : q ^ (e - 1) * d ≤ (4 - 1) * (3 * k) - 2 := by
          have h1 : 45 * (q ^ (e - 1) * d) ≤ q ^ (e - 1) * (q * q + 15 * q) := by
            rw [Nat.mul_comm 45, Nat.mul_assoc, Nat.mul_comm d 45]; exact Nat.mul_le_mul_left _ h45d_le
          have h2 : q ^ (e - 1) * (q * q + 15 * q) = q ^ e * q + 15 * q ^ e := by
            rw [Nat.mul_add, ← Nat.mul_assoc, hqe_eq]; congr 1
            rw [Nat.mul_comm 15 q, ← Nat.mul_assoc, hqe_eq, Nat.mul_comm]
          have h3 : q ^ e * q ≤ q ^ e * q ^ e := Nat.mul_le_mul_left _ hq_le_qe
          have hsq : q ^ (2 * e) = q ^ e * q ^ e := by rw [← Nat.pow_add, show e + e = 2 * e by omega]
          omega
        have hd_3 : d % 3 ≠ 0 := by
          intro h0
          have h3d : 3 ∣ x + 2 ^ s * q := Nat.dvd_of_mod_eq_zero h0
          have hsub : x + 2 ^ s * q - x = 2 ^ s * q := by omega
          have h3_2sq : 3 ∣ 2 ^ s * q := hsub ▸ Nat.dvd_sub h3d (Nat.dvd_of_mod_eq_zero hx_3)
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
        have hd_le_9k : d ≤ 9 * k - 1 := by
          have : 1 * d ≤ q ^ (e - 1) * d := Nat.mul_le_mul_right d (Nat.one_le_pow (e - 1) q (by omega))
          omega
        have hd_b1 : d ∣ b1 := hd_dvd_b1_pow2 d (s + 1) half (by dsimp only [d]; omega) hd_3 (hq_nd_xm (2 ^ s)) hd_le_9k hd_fac (by omega) hhalf_lt
        have hq_d : q ∣ 1 * b1 + d * r := by
          rw [Nat.one_mul]
          have heq : b1 + d * r = (b1 + x * r) + q * (2 ^ s * r) := by
            dsimp only [d]
            calc b1 + (x + 2 ^ s * q) * r = b1 + (x * r + 2 ^ s * q * r) := by rw [Nat.add_mul]
              _ = (b1 + x * r) + q * (2 ^ s * r) := by rw [Nat.mul_comm (2 ^ s) q, Nat.mul_assoc q (2 ^ s) r, Nat.add_assoc]
          rw [heq]; exact Nat.dvd_add hq_dvd_bxr (Nat.dvd_mul_right q _)
        exact kill_via_c_lift hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1
          h2v_ge hr_ge_9_2v hq hq5 hq_n3 (by omega) hb1_eq hq_nb1 (by omega : 1 ≤ 1) (by omega : 1 ≤ 3)
          (by dsimp only [d]; omega) hd_3 hd_b1 hq_d hD_le

/-- **Theorem 84 (Uniform Elimination of ALL Odd `k ≤ 239` for `u = 3 * p`)**:
With ZERO casework on `k` and ZERO finite prime lists, Theorem 83 immediately proves
`(3 * k + 1) ∣ a1` for EVERY odd `k ∈ [11, 239]` (since every odd prime power dividing
`3 * k + 1` is `≤ (3 * k + 1) / 2 ≤ min(2 * k, 359)`), killing all 115 consecutive odd
values `k ∈ [11, 239]` in one stroke and forcing **`k ≥ 241`**! -/
theorem inCleanClosure_three_mul_prime_k_ge_241 {p r k v a1 : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hr1 : 1 ≤ r) (hru : r < 3 * p) (hr_cop : Nat.gcd r (3 * p) = 1)
    (hnot_in : ¬ InCleanClosure (3 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x)
    (hk_ge : 11 ≤ k) (hk_odd : k % 2 = 1) (ha1_pos : 1 ≤ a1) (ha1_3 : 3 * a1 ≤ r)
    (h3kr : 3 * k * r = 3 * p + a1) (h3_dvd_a1 : 3 ∣ a1)
    (h2v_ge : 9 * k - 1 ≤ 2 ^ v) (h2v_dvd : 2 ^ v ∣ a1) :
    241 ≤ k := by
  by_cases hlt : k < 241
  · exfalso
    have hk_le239 : k ≤ 239 := by omega
    have hprime3 : IsPrime 3 := ⟨by omega, fun t ht => by
      have hle := Nat.le_of_dvd (by omega) ht; have hpos := Nat.pos_of_dvd_of_pos ht (by omega)
      by_cases h2 : t = 2; · subst h2; rcases ht with ⟨w, hw⟩; omega
      · omega⟩
    let M := 3 * k + 1
    have hM_ev : 2 ∣ M := by dsimp only [M]; exact ⟨(3 * k + 1) / 2, by omega⟩
    -- Prove M ∣ a1 via dvd_of_pp_dvd + Theorem 83!
    have hM_dvd_a1 : M ∣ a1 := by
      apply dvd_of_pp_dvd (by dsimp only [M]; omega)
      intro q e hq he1 hqe_M
      by_cases hq2 : q = 2
      · subst hq2
        have hle : 2 ^ e ≤ 2 ^ v := Nat.le_trans (Nat.le_of_dvd (by dsimp only [M]; omega) hqe_M) (by dsimp only [M]; omega)
        have he_v : e ≤ v := by
          by_cases hgt : v < e
          · have : 2 ^ v < 2 ^ e := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt; omega
          · omega
        have h2e_2v : 2 ^ e ∣ 2 ^ v := by
          have hsub : v = e + (v - e) := (Nat.add_sub_of_le he_v).symm
          rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right (2 ^ e) _
        exact Nat.dvd_trans h2e_2v h2v_dvd
      · have hq_odd : q % 2 = 1 := by
          by_cases h0 : q % 2 = 0; · rcases hq.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
          · omega
        have hq_ne3 : q ≠ 3 := by
          intro h3; subst h3
          have h3M : 3 ∣ M := Nat.dvd_trans (by
            have : e = 1 + (e - 1) := by omega
            rw [this, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 3 _) hqe_M
          rcases h3M with ⟨w, hw⟩; dsimp only [M] at hw; omega
        have hq5 : 5 ≤ q := by
          have := hq.1
          by_cases h4 : q = 4; · subst h4; rcases hq.2 2 (by decide) with h1 | h2 <;> omega
          · omega
        -- Since 2 ∣ M and q^e is odd, q^e ∣ (M / 2) = (3 * k + 1) / 2 ≤ min(2 * k, 359)!
        have hcop_qe_2 : Nat.Coprime (q ^ e) 2 := by
          have hq2' : Nat.gcd q 2 = 1 := by
            have := Nat.gcd_dvd_left q 2; have h2d := Nat.gcd_dvd_right q 2
            have hpos : 0 < Nat.gcd q 2 := Nat.gcd_pos_of_pos_left 2 (by omega)
            have hle := Nat.le_of_dvd (by omega) h2d
            by_cases heq2 : Nat.gcd q 2 = 2
            · rw [heq2] at this; rcases this with ⟨w, hw⟩; omega
            · omega
          have hpow : ∀ t, Nat.gcd (q ^ t) 2 = 1 := by
            intro t; induction t with
            | zero => simp
            | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj hq2'
          exact hpow e
        have hM_half : M = 2 * (M / 2) := by dsimp only [M]; omega
        have hqe_half : q ^ e ∣ M / 2 :=
          Nat.Coprime.dvd_of_dvd_mul_left hcop_qe_2 (hM_half ▸ hqe_M)
        have hqe_le_half : q ^ e ≤ M / 2 := Nat.le_of_dvd (by dsimp only [M]; omega) hqe_half
        exact inCleanClosure_three_mul_prime_linear_lift_dvd
          hp hp5 hr1 hru hr_cop hnot_in hmin hk_ge ha1_pos ha1_3 h3kr h3_dvd_a1 h2v_ge h2v_dvd
          q e hq hq5 he1 (by dsimp only [M] at hqe_le_half; omega) (Or.inl (by dsimp only [M] at hqe_le_half; omega))
    -- Now M ∣ a1 kills r directly via Rule B: M * (r - a1/M) = r + 3*p!
    rcases hM_dvd_a1 with ⟨qM, hqM⟩
    let Z := r - qM
    have hqM_pos : 1 ≤ qM := by
      by_cases h0 : qM = 0; · rw [h0, Nat.mul_zero] at hqM; exact absurd hqM.symm (by omega)
      · exact Nat.pos_of_ne_zero h0
    have hqM_lt_r : qM < r := by
      have : 4 * qM ≤ M * qM := Nat.mul_le_mul_right qM (by dsimp only [M]; omega)
      omega
    have hMZ_eq : M * Z = r + 3 * p := by
      have h1 : M * Z + M * qM = M * r := by rw [← Nat.mul_add]; congr 1; dsimp only [Z]; omega
      have h2 : M * r = 3 * k * r + r := by dsimp only [M]; rw [Nat.add_mul, Nat.one_mul]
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
      have := Nat.le_of_dvd ha1_pos h3_2v; omega
    have hM_lt_r : M < r := by dsimp only [M]; omega
    have hM_lt_p : M < p := by
      have h9p : 9 * k * r = 9 * p + 3 * a1 := by
        have := congrArg (3 * ·) h3kr
        rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at this; exact this
      have h1 : 98 * 882 ≤ 9 * p := by
        have h882 : 882 ≤ r := by omega
        have : (9 * k - 1) * r ≤ 9 * p := by
          have hsub : (9 * k - 1) * r + r = 9 * k * r := by
            have : 9 * k - 1 + 1 = 9 * k := by omega
            calc (9 * k - 1) * r + r = (9 * k - 1) * r + 1 * r := by rw [Nat.one_mul]
              _ = (9 * k - 1 + 1) * r := by rw [Nat.add_mul]
              _ = 9 * k * r := by rw [this]
          omega
        exact Nat.le_trans (Nat.mul_le_mul (by omega) h882) this
      dsimp only [M]; omega
    have hM_cop : Nat.gcd M (3 * p) = 1 := by
      have hc3 : Nat.gcd M 3 = 1 := gcd_prime_eq_one_of_not_dvd hprime3 (fun h => by
        rcases h with ⟨w, hw⟩; dsimp only [M] at hw; omega)
      have hcp : Nat.gcd M p = 1 := gcd_prime_eq_one_of_not_dvd hp (fun h => by
        have hMpos : 0 < M := by dsimp only [M]; omega
        have hle : p ≤ M := Nat.le_of_dvd hMpos h; omega)
      rw [Nat.gcd_comm]
      exact gcd_mul_eq_one (by dsimp only [M]; omega) (by rw [Nat.gcd_comm]; exact hc3) (by rw [Nat.gcd_comm]; exact hcp)
    have hZ_cop : Nat.gcd Z (3 * p) = 1 := by
      have hg1 : Nat.gcd (M * Z) (3 * p) = 1 := by
        rw [hMZ_eq, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact hr_cop
      have hdvd : Nat.gcd Z (3 * p) ∣ Nat.gcd (M * Z) (3 * p) :=
        Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left Z (3 * p)) M) (Nat.gcd_dvd_right Z (3 * p))
      rw [hg1] at hdvd
      have hpos : 0 < Nat.gcd Z (3 * p) := Nat.gcd_pos_of_pos_left (3 * p) (by omega)
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hM_in := hmin M (by dsimp only [M]; omega) hM_lt_r hM_cop
    have hZ_in := hmin Z (by dsimp only [Z]; omega) (by dsimp only [Z]; omega) hZ_cop
    have hMZ_mod : (M * Z) % (3 * p) = r := by rw [hMZ_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hru]
    have hr_in := InCleanClosure.of_mul (u := 3 * p) hM_in hZ_in (by rw [hMZ_eq]; omega) (by rw [hMZ_mod]; omega)
    rw [hMZ_mod] at hr_in; exact hnot_in hr_in
  · omega

end OeisA380328
