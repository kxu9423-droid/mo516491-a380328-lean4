import OeisA380328.SemiprimeSieve

namespace OeisA380328

/-!
### Section 21: Complete Subgroup Annihilation for `u = 3 * p` (All `p ≥ 5`) & Unconditional Resolution of All Odd Prime Cubes `u = p ^ 3` (Theorems 73–76)

Two major breakthroughs powered directly by our 2-adic Shift Injection machinery:
1. **Complete Proper-Subgroup Annihilation for ALL Semiprimes `u = 3 * p` (`p ≥ 5` to ∞)**
   (Theorems 73–74): If `InCleanClosure (3 * p)` were equal to ANY proper subgroup `K ⊊ (ℤ/3pℤ)ˣ`
   (of ANY index `d ≥ 2`), then the 2-adic shift element `M = 3 * k + 2 ^ v` satisfies
   `1 ≤ M < r < p` and `3 ∤ M`, so `M ∈ K`, while `M * r ≡ 2^(v+1) * Y ∈ K` (`Y = (t + r) / 2 < r`).
   Multiplying by `M⁻¹ ∈ K` forces `r ∈ K`, contradiction! Thus NO proper subgroup of `(ℤ/3pℤ)ˣ`
   can EVER trap `InCleanClosure (3 * p)` for ANY prime `p ≥ 5`!
2. **Second Infinite Composite Family Unconditionally Resolved — All Odd Prime Cubes `u = p ^ 3`**
   (Theorems 75–76): Combining Theorem 58's multi-block shift collision (`c = 1, 2, 3`) with
   2-adic Shift Injection on `u = p ^ 3` forces `2 * p ≤ 3 * p * k - 1 ≤ 2 ^ v`, hence
   `6 * p^2 ≤ 3 * p * 2^v ≤ r`, which immediately contradicts `3 * p * r ≤ 3 * p^3 + r < 4 * p^3`
   (`18 * p^3 < 4 * p^3`) for EVERY odd prime `p ≥ 3`!
-/

/-- Helper: in any finite multiplicative subgroup `K` of `(ℤ/uℤ)ˣ` (closed under `mul mod u`),
if `m ∈ K` and `(m * r) % u ∈ K` (with `gcd(m, u) = 1`), then `r ∈ K`! -/
private theorem mem_subgroup_of_mul_mem {u : Nat} (hu : 2 ≤ u) (K : Nat → Prop)
    (hK_one : K 1)
    (hK_mul : ∀ a b, K a → K b → K ((a * b) % u))
    {m r : Nat} (hm1 : 1 ≤ m) (_hmu : m < u) (hm_cop : Nat.gcd m u = 1)
    (_hr1 : 1 ≤ r) (hru : r < u)
    (hmK : K m) (hmrK : K ((m * r) % u)) : K r := by
  -- Find an inverse power: by Pigeonhole on f(i) = m^i % u (0 ≤ i ≤ u), ∃ i < j with m^i ≡ m^j (mod u)
  let f : Nat → Nat := fun i => (m ^ i) % u
  have hf_lt : ∀ i, f i < u := fun i => Nat.mod_lt _ (by omega)
  rcases exists_eq_of_lt_bound u f (fun i _ => hf_lt i) with ⟨i, j, hij, _, hfeq⟩
  have hdiff_pos : 1 ≤ j - i := by omega
  -- Cancel m^i since gcd(m^i, u) = 1: u ∣ m^i * (m^(j-i) - 1) => m^(j-i) % u = 1!
  have hpow_cop : ∀ t, Nat.gcd (m ^ t) u = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ k ihk => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihk hm_cop
  have hmi_cop : Nat.gcd (m ^ i) u = 1 := hpow_cop i
  have hpow_ge1 : ∀ t, 1 ≤ m ^ t := fun t => Nat.one_le_pow t m (by omega)
  have hpow_sub : m ^ j = m ^ i * m ^ (j - i) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hdvd_diff : u ∣ m ^ i * (m ^ (j - i) - 1) := by
    have hmod_eq : (m ^ i) % u = (m ^ j) % u := hfeq
    have hle : m ^ i ≤ m ^ j := by
      rw [hpow_sub]; exact Nat.le_mul_of_pos_right _ (hpow_ge1 (j - i))
    have hdiff_eq : m ^ j - m ^ i = m ^ i * (m ^ (j - i) - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow_sub]
    have hd1 : (m ^ j - m ^ i) % u = 0 := by
      have h1 := Nat.div_add_mod (m ^ i) u
      have h2 := Nat.div_add_mod (m ^ j) u
      have hq : m ^ i / u ≤ m ^ j / u := Nat.div_le_div_right hle
      have h3 : m ^ j - m ^ i = u * (m ^ j / u - m ^ i / u) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [h3, Nat.mul_mod_right]
    rw [← hdiff_eq]; exact Nat.dvd_of_mod_eq_zero hd1
  have hu_dvd_sub : u ∣ m ^ (j - i) - 1 :=
    Nat.Coprime.dvd_of_dvd_mul_left (by rw [Nat.Coprime, Nat.gcd_comm]; exact hmi_cop) hdvd_diff
  -- Now m^(j - i - 1) % u is the inverse of m mod u, and lies in K!
  have hpow_K : ∀ t, K ((m ^ t) % u) := by
    intro t
    induction t with
    | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < u), hK_one]
    | succ k ihk =>
      have h := hK_mul ((m ^ k) % u) m ihk hmK
      have heq : ((m ^ k) % u * m) % u = (m ^ (k + 1)) % u := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
      rw [heq] at h; exact h
  let d := j - i - 1
  have hd_add : d + 1 = j - i := by omega
  have hinv_K : K ((m ^ d) % u) := hpow_K d
  have hprod_K : K (((m ^ d) % u * ((m * r) % u)) % u) := hK_mul _ _ hinv_K hmrK
  have hprod_eq : ((m ^ d) % u * ((m * r) % u)) % u = r := by
    have h1 : ((m ^ d) % u * ((m * r) % u)) % u = (m ^ (j - i) * r) % u := by
      calc ((m ^ d) % u * ((m * r) % u)) % u
          = ((m ^ d % u) % u * ((m * r % u) % u)) % u := by rw [Nat.mul_mod]
        _ = (m ^ d % u * (m * r % u)) % u := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = (m ^ d * (m * r)) % u := by rw [← Nat.mul_mod]
        _ = (m ^ d * m * r) % u := by rw [← Nat.mul_assoc]
        _ = (m ^ (d + 1) * r) % u := by rw [← Nat.pow_succ]
        _ = (m ^ (j - i) * r) % u := by rw [hd_add]
    rw [h1]
    rcases hu_dvd_sub with ⟨q, hq⟩
    have hpow_eq : m ^ (j - i) = 1 + u * q := by
      have := hpow_ge1 (j - i); omega
    rw [hpow_eq, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hru]
  rw [hprod_eq] at hprod_K
  exact hprod_K

/-- **Theorem 73 (General Proper-Subgroup Annihilation for Odd Semiprimes `u = q₀ * p`)**:
For ANY odd primes `3 ≤ q₀ < p`, if `K` is a multiplicative subgroup of `(ℤ/(q₀*p)ℤ)ˣ`
matching `InCleanClosure (q₀ * p)` on `[1, q₀ * p)` whose least missing coprime element `r`
satisfies `4 * q₀ ≤ r`, then NO such `r` can exist! -/
theorem inCleanClosure_ne_proper_subgroup_of_semiprime {q0 p r : Nat}
    (hq0 : IsPrime q0) (hq0_odd : q0 % 2 = 1) (hp : IsPrime p) (hp_gt : q0 < p)
    (K : Nat → Prop)
    (hK_one : K 1)
    (hK_mul : ∀ a b, K a → K b → K ((a * b) % (q0 * p)))
    (hK_eq : ∀ a, 1 ≤ a → a < q0 * p → Nat.gcd a (q0 * p) = 1 → (InCleanClosure (q0 * p) a ↔ K a))
    (hr1 : 1 ≤ r) (hru : r < q0 * p) (hr_cop : Nat.gcd r (q0 * p) = 1)
    (hr_ge : 4 * q0 ≤ r) (hnot_K : ¬ K r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (q0 * p) = 1 → K x) : False := by
  have hq0_ge3 : 3 ≤ q0 := by have := hq0.1; omega
  have hp_ge5 : 5 ≤ p := by
    have := hp.1
    by_cases h4 : p = 4; · subst h4; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
    · omega
  have hu_ge15 : 15 ≤ q0 * p := Nat.mul_le_mul hq0_ge3 hp_ge5
  have hnot_in : ¬ InCleanClosure (q0 * p) r := fun h => hnot_K ((hK_eq r hr1 hru hr_cop).1 h)
  have hmin_in : ∀ x, 1 ≤ x → x < r → Nat.gcd x (q0 * p) = 1 → InCleanClosure (q0 * p) x :=
    fun x hx1 hxr hxc => (hK_eq x hx1 (Nat.lt_trans hxr hru) hxc).2 (hmin x hx1 hxr hxc)
  rcases inCleanClosure_semiprime_two_adic_obstruction hq0 hq0_odd hp hp_gt hr1 hru hr_cop hr_ge hnot_in hmin_in with
    ⟨hr_prime, _, k, v, a1, hk_pos, _, h2v_ge, hq0_2v_dvd, ha1_pos, ha1_3, hqkr⟩
  -- Factor a1 = 2^v' * t with t odd; since 2^v ∣ a1, we have v ≤ v' and 2^v' ∣ a1/q0!
  rcases exists_pow_two_mul_odd a1 ha1_pos with ⟨v', t, ht_odd, ha1_eq⟩
  have hr_odd : r % 2 = 1 := by
    by_cases h0 : r % 2 = 0; · rcases hr_prime.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    · omega
  have hq0_dvd_a1 : q0 ∣ a1 := Nat.dvd_trans (Nat.dvd_mul_right q0 (2 ^ v)) hq0_2v_dvd
  have hcop2v'_q0 : Nat.gcd (2 ^ v') q0 = 1 := by
    clear ha1_eq
    have h2q0 : Nat.gcd 2 q0 = 1 :=
      gcd_prime_eq_one_of_not_dvd hq0 (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    induction v' with
    | zero => simp
    | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj h2q0
  have hq0_dvd_t : q0 ∣ t := by
    have hqm : q0 ∣ 2 ^ v' * t := ha1_eq ▸ hq0_dvd_a1
    have hc : Nat.Coprime q0 (2 ^ v') := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop2v'_q0
    exact Nat.Coprime.dvd_of_dvd_mul_left hc hqm
  have hq0_le_t : q0 ≤ t := Nat.le_of_dvd (by omega) hq0_dvd_t
  have h2v'_le_2v : 2 ^ v ≤ 2 ^ v' := by
    have h2v_dvd_a1 : 2 ^ v ∣ 2 ^ v' * t := ha1_eq ▸ Nat.dvd_trans (Nat.dvd_mul_left (2 ^ v) q0) hq0_2v_dvd
    have hcop_2v_t : Nat.Coprime (2 ^ v) t := by
      have h2t : Nat.gcd 2 t = 1 := by
        have h2d := Nat.gcd_dvd_left 2 t
        have htd := Nat.gcd_dvd_right 2 t
        have hpos : 0 < Nat.gcd 2 t := Nat.gcd_pos_of_pos_left t (by omega)
        have hle := Nat.le_of_dvd (by omega) h2d
        by_cases h2eq : Nat.gcd 2 t = 2
        · rw [h2eq] at htd; rcases htd with ⟨w, hw⟩; omega
        · omega
      have hpow2_t : ∀ w, Nat.Coprime (2 ^ w) t := by
        intro w
        induction w with
        | zero => simp [Nat.Coprime]
        | succ j ihj =>
          rw [Nat.Coprime] at ihj ⊢
          rw [Nat.pow_succ]
          exact gcd_mul_eq_one (by omega) ihj h2t
      exact hpow2_t v
    exact Nat.le_of_dvd (Nat.one_le_two_pow) (Nat.Coprime.dvd_of_dvd_mul_right hcop_2v_t h2v_dvd_a1)
  -- Bound M = q0 * k + 2^v' < r AND M < p!
  have h3q0_2v' : 3 * q0 * 2 ^ v' ≤ r := by
    have h1 : q0 * 2 ^ v' ≤ 2 ^ v' * t := by rw [Nat.mul_comm q0]; exact Nat.mul_le_mul_left _ hq0_le_t
    have h2 : 3 * (q0 * 2 ^ v') ≤ 3 * a1 := Nat.mul_le_mul_left 3 (by omega)
    rw [← Nat.mul_assoc] at h2; omega
  have h9_2v' : 9 * 2 ^ v' ≤ r := by
    have : 9 * 2 ^ v' ≤ 3 * q0 * 2 ^ v' := Nat.mul_le_mul_right _ (by omega)
    omega
  have h9_q0k : 3 * q0 * k ≤ 2 ^ v' + 1 := by omega
  let M := q0 * k + 2 ^ v'
  have hM_pos : 1 ≤ M := by have : 1 ≤ 2 ^ v' := Nat.one_le_two_pow; dsimp only [M]; omega
  have h3qk : 3 * (q0 * k) = 3 * q0 * k := (Nat.mul_assoc 3 q0 k).symm
  have hM_lt_r : M < r := by dsimp only [M]; omega
  have hM_lt_p : M < p := by
    have h9p : 9 * q0 * k * r = 9 * q0 * p + 9 * a1 := by
      have := congrArg (9 * ·) hqkr
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at this; exact this
    -- Since q0 * r ≤ q0 * k * r = q0 * p + a1 ≤ q0 * p + r / 3, we have (3 * q0 - 1) * r ≤ 3 * q0 * p!
    -- For q0 ≥ 3, 8 * r ≤ (3 * q0 - 1) * r ≤ 3 * q0 * p, and 3 * M ≤ 4 * 2^v' + 1 ≤ 4 * r / (3 * q0) + 1!
    -- Even simpler: 3 * q0 * M = 3 * q0 * (q0 * k) + 3 * q0 * 2^v' ≤ q0 * (2^v' + 1) + r ≤ r / 3 + q0 + r!
    -- Wait: 9 * q0 * M = 3 * q0 * (3 * q0 * k) + 9 * q0 * 2^v' ≤ 3 * q0 * (2^v' + 1) + 3 * r ≤ 4 * r + 3 * q0!
    -- And (3 * q0 - 1) * r ≤ 3 * q0 * p => r ≤ 9/8 * p (in fact 8 * r ≤ 9 * p when q0 = 3, and in general 8/9 * (3*q0) * r ≤ 3 * q0 * p => r ≤ 9/8 * p)!
    have h8r_le_9p : 8 * r ≤ 9 * p := by
      have h1 : q0 * r ≤ q0 * p + a1 := by
        have : q0 * 1 * r ≤ q0 * k * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left q0 hk_pos)
        rw [Nat.mul_one] at this; omega
      have h2 : 3 * q0 * r ≤ 3 * q0 * p + r := by
        have := Nat.mul_le_mul_left 3 h1
        rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at this; omega
      have h3 : (3 * q0 - 1) * r ≤ 3 * q0 * p := by
        have hsub : (3 * q0 - 1) * r + r = 3 * q0 * r := by
          calc (3 * q0 - 1) * r + r = (3 * q0 - 1) * r + 1 * r := by rw [Nat.one_mul]
            _ = (3 * q0 - 1 + 1) * r := by rw [Nat.add_mul]
            _ = 3 * q0 * r := by congr 1; omega
        omega
      have h4 : 8 * q0 * r ≤ 3 * (3 * q0 - 1) * r := by
        have : 8 * q0 ≤ 3 * (3 * q0 - 1) := by omega
        exact Nat.mul_le_mul_right r this
      have h5 : 3 * (3 * q0 - 1) * r ≤ 9 * q0 * p := by
        have h := Nat.mul_le_mul_left 3 h3
        have hrhs : 3 * (3 * q0 * p) = 9 * q0 * p := by
          rw [← Nat.mul_assoc 3 (3 * q0) p, ← Nat.mul_assoc 3 3 q0]
        rw [← Nat.mul_assoc 3 (3 * q0 - 1) r, hrhs] at h; exact h
      have h6 : q0 * (8 * r) ≤ q0 * (9 * p) := by
        have hle := Nat.le_trans h4 h5
        have hl : q0 * (8 * r) = 8 * q0 * r := by rw [Nat.mul_comm 8 q0, Nat.mul_assoc]
        have hr' : q0 * (9 * p) = 9 * q0 * p := by rw [Nat.mul_comm 9 q0, Nat.mul_assoc]
        omega
      exact Nat.le_of_mul_le_mul_left h6 (by omega)
    -- Now 9 * M ≤ 3 * (3 * q0 * k) + 9 * 2^v'? Even simpler: 9 * M ≤ 3 * (2^v' + 1) + 9 * 2^v' = 12 * 2^v' + 3 ≤ 4/3 * r + 3!
    -- Even better: 27 * M = 27 * q0 * k + 27 * 2^v' ≤ 9 * (2^v' + 1) + 27 * 2^v' = 36 * 2^v' + 9 ≤ 4 * r + 9!
    have h27M : 27 * M ≤ 4 * r + 9 := by
      have h27qk : 27 * (q0 * k) = 9 * (3 * q0 * k) := by
        calc 27 * (q0 * k) = 9 * 3 * (q0 * k) := rfl
          _ = 9 * (3 * (q0 * k)) := Nat.mul_assoc 9 3 _
          _ = 9 * (3 * q0 * k) := by rw [← Nat.mul_assoc 3 q0 k]
      have hM_exp : 27 * M = 27 * (q0 * k) + 27 * 2 ^ v' := by dsimp only [M]; rw [Nat.mul_add]
      omega
    omega
  -- Check gcd(M, q0 * p) = 1: q0 ∤ M (since q0 ∣ q0*k and q0 ∤ 2^v') and p ∤ M (since M < p)!
  have hcop_q0p : ∀ x, 1 ≤ x → ¬ q0 ∣ x → ¬ p ∣ x → Nat.gcd x (q0 * p) = 1 := by
    intro x hx1 hnq hnp
    have hcq := gcd_prime_eq_one_of_not_dvd hq0 hnq
    have hcp := gcd_prime_eq_one_of_not_dvd hp hnp
    rw [Nat.gcd_comm]
    exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hcq) (by rw [Nat.gcd_comm]; exact hcp)
  have hM_nq0 : ¬ q0 ∣ M := by
    intro hqM
    have hqk : q0 ∣ q0 * k := Nat.dvd_mul_right q0 k
    have hsub : M - q0 * k = 2 ^ v' := by dsimp only [M]; omega
    have hq2 : q0 ∣ 2 ^ v' := hsub ▸ Nat.dvd_sub hqM hqk
    have hg : q0 ∣ Nat.gcd (2 ^ v') q0 := Nat.dvd_gcd hq2 (Nat.dvd_refl q0)
    rw [hcop2v'_q0] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  have hM_np : ¬ p ∣ M := fun hpM => by have := Nat.le_of_dvd hM_pos hpM; omega
  have hM_cop : Nat.gcd M (q0 * p) = 1 := hcop_q0p M hM_pos hM_nq0 hM_np
  have hM_K : K M := hmin M hM_pos hM_lt_r hM_cop
  -- Now Y = (t + r) / 2 < r satisfies gcd(Y, q0 * p) = 1 (Wait: if Y < p, automatic; what if p ≤ Y?
  -- Note Y < r and if p ∣ Y then p ∣ 2^(v'+1)*Y = M*r - q0*p => p ∣ M*r => p ∣ M or p ∣ r, IMPOSSIBLE since M < p and r ≠ p!)
  let Y := (t + r) / 2
  have h2Y : 2 * Y = t + r := by omega
  have h2v1Y : 2 ^ (v' + 1) * Y = a1 + 2 ^ v' * r := by
    calc 2 ^ (v' + 1) * Y = 2 ^ v' * (2 * Y) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ = 2 ^ v' * (t + r) := by rw [h2Y]
      _ = 2 ^ v' * t + 2 ^ v' * r := Nat.mul_add _ _ _
      _ = a1 + 2 ^ v' * r := by rw [← ha1_eq]
  have ht_le_a1 : t ≤ a1 := by
    have : 1 * t ≤ 2 ^ v' * t := Nat.mul_le_mul_right t Nat.one_le_two_pow; omega
  have hY_pos : 1 ≤ Y := by omega
  have hY_lt_r : Y < r := by omega
  have hY_nq0 : ¬ q0 ∣ Y := by
    intro hqY
    have hq2Y : q0 ∣ 2 * Y := Nat.dvd_mul_left_of_dvd hqY 2
    rw [h2Y] at hq2Y
    have hsub : t + r - t = r := by omega
    have hqr : q0 ∣ r := hsub ▸ Nat.dvd_sub hq2Y hq0_dvd_t
    have hg : q0 ∣ Nat.gcd r (q0 * p) := Nat.dvd_gcd hqr (Nat.dvd_mul_right q0 p)
    rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  have hY_np : ¬ p ∣ Y := by
    intro hpY
    have hpX : p ∣ 2 ^ (v' + 1) * Y := Nat.dvd_mul_left_of_dvd hpY (2 ^ (v' + 1))
    rw [h2v1Y] at hpX
    have hp_sum : p ∣ (a1 + 2 ^ v' * r) + q0 * p := Nat.dvd_add hpX (Nat.dvd_mul_left p q0)
    have hsum_eq : (a1 + 2 ^ v' * r) + q0 * p = M * r := by
      dsimp only [M]; rw [Nat.add_mul]; omega
    rw [hsum_eq] at hp_sum
    rcases prime_dvd_mul hp hp_sum with hpM | hpr
    · exact hM_np hpM
    · have hg : p ∣ Nat.gcd r (q0 * p) := Nat.dvd_gcd hpr (Nat.dvd_mul_left p q0)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
  have hY_cop : Nat.gcd Y (q0 * p) = 1 := hcop_q0p Y hY_pos hY_nq0 hY_np
  have hY_K : K Y := hmin Y hY_pos hY_lt_r hY_cop
  have h2_cop : Nat.gcd 2 (q0 * p) = 1 :=
    hcop_q0p 2 (by omega) (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have h2_K : K 2 := hmin 2 (by omega) (by omega) h2_cop
  have hpow2_Y_K : ∀ j, K ((2 ^ j * Y) % (q0 * p)) := by
    intro j
    induction j with
    | zero => simp [Nat.mod_eq_of_lt (Nat.lt_trans hY_lt_r hru), hY_K]
    | succ j ihj =>
      have h := hK_mul 2 ((2 ^ j * Y) % (q0 * p)) h2_K ihj
      have heq : (2 * ((2 ^ j * Y) % (q0 * p))) % (q0 * p) = (2 ^ (j + 1) * Y) % (q0 * p) := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      rw [heq] at h; exact h
  have hMr_mod : (M * r) % (q0 * p) = (2 ^ (v' + 1) * Y) % (q0 * p) := by
    have hMr_eq : M * r = 2 ^ (v' + 1) * Y + q0 * p := by
      rw [h2v1Y]; dsimp only [M]; rw [Nat.add_mul]; omega
    rw [hMr_eq, Nat.add_mod_right]
  have hMr_K : K ((M * r) % (q0 * p)) := hMr_mod ▸ hpow2_Y_K (v' + 1)
  have hr_K : K r :=
    mem_subgroup_of_mul_mem (by omega) K hK_one hK_mul hM_pos (Nat.lt_trans hM_lt_r hru) hM_cop hr1 hru hM_K hMr_K
  exact hnot_K hr_K

/-- **Theorem 74 (Complete Proper-Subgroup Annihilation for ALL `u = 3 * p`, `p ≥ 5` to ∞)**:
For EVERY prime `p ≥ 5` (no upper bound on `p`!), `InCleanClosure (3 * p)` is NEVER equal
to ANY proper multiplicative subgroup `K ⊊ (ℤ/3pℤ)ˣ` (of ANY index `d ≥ 2`). -/
theorem inCleanClosure_ne_proper_subgroup_of_three_mul_prime {p : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (K : Nat → Prop)
    (hK_one : K 1)
    (hK_mul : ∀ a b, K a → K b → K ((a * b) % (3 * p)))
    (hK_eq : ∀ a, 1 ≤ a → a < 3 * p → Nat.gcd a (3 * p) = 1 → (InCleanClosure (3 * p) a ↔ K a))
    (hproper : ∃ x, 1 ≤ x ∧ x < 3 * p ∧ Nat.gcd x (3 * p) = 1 ∧ ¬ K x) : False := by
  have hprime3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2; · subst h2; rcases hd with ⟨w, hw⟩; omega
    · omega⟩
  -- Find the least missing element r of K in [1, 3*p)
  rcases hproper with ⟨x0, hx0_1, hx0_u, hx0_cop, hx0_nK⟩
  have hex : ∃ r, 1 ≤ r ∧ r < 3 * p ∧ Nat.gcd r (3 * p) = 1 ∧ ¬ K r ∧
      ∀ y, 1 ≤ y → y < r → Nat.gcd y (3 * p) = 1 → K y := by
    induction x0 using Nat.strongRecOn with
    | ind m ih =>
      by_cases hmin : ∀ y, 1 ≤ y → y < m → Nat.gcd y (3 * p) = 1 → K y
      · exact ⟨m, hx0_1, hx0_u, hx0_cop, hx0_nK, hmin⟩
      · have hex_lt : ∃ y, 1 ≤ y ∧ y < m ∧ Nat.gcd y (3 * p) = 1 ∧ ¬ K y := by
          apply Classical.byContradiction
          intro hnone; apply hmin; intro y hy1 hym hyc
          apply Classical.byContradiction; intro hny; exact hnone ⟨y, hy1, hym, hyc, hny⟩
        rcases hex_lt with ⟨y, hy1, hym, hyc, hny⟩
        exact ih y hym hy1 (Nat.lt_trans hym hx0_u) hyc hny
  rcases hex with ⟨r, hr1, hru, hr_cop, hr_nK, hr_min⟩
  have hr_nin : ¬ InCleanClosure (3 * p) r := fun h => hr_nK ((hK_eq r hr1 hru hr_cop).1 h)
  have hr_min_in : ∀ y, 1 ≤ y → y < r → Nat.gcd y (3 * p) = 1 → InCleanClosure (3 * p) y :=
    fun y hy1 hyr hyc => (hK_eq y hy1 (Nat.lt_trans hyr hru) hyc).2 (hr_min y hy1 hyr hyc)
  have hobs := inCleanClosure_three_mul_prime_obstruction hp hp5 hr1 hru hr_cop hr_nin hr_min_in
  have hr_ge12 : 4 * 3 ≤ r := by have := hobs.2.1; omega
  exact inCleanClosure_ne_proper_subgroup_of_semiprime hprime3 (by decide) hp (by omega)
    K hK_one hK_mul hK_eq hr1 hru hr_cop hr_ge12 hr_nK hr_min

/-- **Theorem 75 (Unconditional Full Clean-Closure Resolution for ALL Odd Prime Cubes `u = p ^ 3`)**:
For EVERY odd prime `p ≥ 3` (second infinite composite family unconditionally resolved to ∞!),
`InCleanClosure (p ^ 3) = (ℤ/p³ℤ)ˣ`.
Proof: Theorem 58 (`c = 1, 2, 3`) forces `p ∣ a1`, `3 * a1 ≤ r`, and `p * k * r = p^3 + a1`;
2-adic Shift Injection (`a1 = 2^v * t`, `Y = (t + r) / 2 < r`, `p ∤ Y`) forces
`2 * p ≤ 3 * p * k - 1 ≤ 2 ^ v`, hence `6 * p^2 ≤ 3 * p * 2^v ≤ r`, contradicting
`3 * p * r ≤ 3 * p^3 + r < 4 * p^3` (`18 * p^3 < 4 * p^3`)! -/
theorem inCleanClosure_full_of_prime_cube {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    ∀ a, 1 ≤ a → a < p ^ 3 → Nat.gcd a (p ^ 3) = 1 → InCleanClosure (p ^ 3) a := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hp3_eq : p ^ 3 = p * (p * p) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]
  have hp2_ge9 : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
  have hu_ge27 : 27 ≤ p ^ 3 := by rw [hp3_eq]; exact Nat.mul_le_mul hp3 hp2_ge9
  have hu_odd : (p ^ 3) % 2 = 1 := by
    rw [hp3_eq, Nat.mul_mod, Nat.mul_mod p p, hp_odd]
  have h2_cop : Nat.gcd 2 (p ^ 3) = 1 := by
    have h2d := Nat.gcd_dvd_left 2 (p ^ 3)
    have hud := Nat.gcd_dvd_right 2 (p ^ 3)
    have hpos : 0 < Nat.gcd 2 (p ^ 3) := Nat.gcd_pos_of_pos_left (p ^ 3) (by omega)
    have hle := Nat.le_of_dvd (by omega) h2d
    by_cases h2eq : Nat.gcd 2 (p ^ 3) = 2
    · rw [h2eq] at hud; rcases hud with ⟨w, hw⟩; omega
    · omega
  have h2_in : InCleanClosure (p ^ 3) 2 :=
    inCleanClosure_of_le_eight_odd (by omega) hu_odd (by omega) (by omega) h2_cop
  have hstab2 : IsStabilizer (p ^ 3) 2 :=
    isStabilizer_of_le_eight (by omega) hu_odd h2_in (by omega) (by omega) (by omega) h2_cop
  intro a
  induction a using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hru hr_cop
    apply Classical.byContradiction
    intro hnot_in
    have hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (p ^ 3) = 1 → InCleanClosure (p ^ 3) x :=
      fun x hx1 hxr hxcop => ih x hxr hx1 (Nat.lt_trans hxr hru) hxcop
    have hr_prime : IsPrime r :=
      inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hnot_in hmin
    have hr_gt8 : 8 < r := by
      by_cases hle8 : r ≤ 8
      · exact absurd (inCleanClosure_of_le_eight_odd (by omega) hu_odd hr1 hle8 hr_cop) hnot_in
      · omega
    have hr_odd : r % 2 = 1 := by
      by_cases h0 : r % 2 = 0
      · rcases hr_prime.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
      · omega
    -- Helper: gcd(m, p^3) ≠ 1 → p ∣ m
    have hp_dvd_of_gcd_ne1 : ∀ m, Nat.gcd m (p ^ 3) ≠ 1 → p ∣ m := by
      intro m hne1
      by_cases hm0 : m = 0
      · exact hm0 ▸ Nat.dvd_zero p
      · by_cases hpm : p ∣ m
        · exact hpm
        · exfalso
          have h1 : Nat.gcd m p = 1 := gcd_prime_eq_one_of_not_dvd hp hpm
          have h1' : Nat.gcd p m = 1 := by rw [Nat.gcd_comm]; exact h1
          have h2 : Nat.gcd (p * p) m = 1 := gcd_mul_eq_one (by omega) h1' h1'
          have h3 : Nat.gcd (p ^ 3) m = 1 := by rw [hp3_eq]; exact gcd_mul_eq_one (by omega) h1' h2
          rw [Nat.gcd_comm] at h3
          exact hne1 h3
    have hcop_of_np : ∀ x, 1 ≤ x → ¬ p ∣ x → Nat.gcd x (p ^ 3) = 1 := by
      intro x hx1 hnp
      by_cases hc : Nat.gcd x (p ^ 3) = 1
      · exact hc
      · exact absurd (hp_dvd_of_gcd_ne1 x hc) hnp
    -- Apply Theorem 58 for c = 1, 2, 3!
    have hm1_dvd : p ∣ (1 * p ^ 3) / r + 1 :=
      hp_dvd_of_gcd_ne1 _ (inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega))
    have hm2_dvd : p ∣ (2 * p ^ 3) / r + 1 :=
      hp_dvd_of_gcd_ne1 _ (inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega))
    have hm3_dvd : p ∣ (3 * p ^ 3) / r + 1 :=
      hp_dvd_of_gcd_ne1 _ (inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega))
    let q1 := p ^ 3 / r
    let s := p ^ 3 % r
    have hdiv1 : r * q1 + s = p ^ 3 := Nat.div_add_mod (p ^ 3) r
    have hs_lt : s < r := Nat.mod_lt (p ^ 3) (by omega)
    have hs_pos : 1 ≤ s := by
      by_cases h0 : s = 0
      · have hrd : r ∣ p ^ 3 := Nat.dvd_of_mod_eq_zero h0
        have hg : r ∣ Nat.gcd r (p ^ 3) := Nat.dvd_gcd (Nat.dvd_refl r) hrd
        rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
      · omega
    have hq1_dvd : p ∣ q1 + 1 := by simpa [q1] using hm1_dvd
    have h2s_ge : r ≤ 2 * s := by
      by_cases hlt : 2 * s < r
      · exfalso
        have hq2 : (2 * p ^ 3) / r = 2 * q1 := by
          have h2eq : 2 * p ^ 3 = 2 * s + (2 * q1) * r := by
            have : 2 * (r * q1 + s) = 2 * p ^ 3 := congrArg (2 * ·) hdiv1
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 r, Nat.mul_assoc, Nat.mul_comm r (2 * q1)] at this
            omega
          rw [h2eq, Nat.add_mul_div_right _ _ (by omega : 0 < r), Nat.div_eq_of_lt hlt, Nat.zero_add]
        rw [hq2] at hm2_dvd
        have h2m1 : p ∣ 2 * (q1 + 1) := Nat.dvd_mul_left_of_dvd hq1_dvd 2
        have hsub : 2 * (q1 + 1) - (2 * q1 + 1) = 1 := by omega
        have hp1 : p ∣ 1 := hsub ▸ Nat.dvd_sub h2m1 hm2_dvd
        have := Nat.le_of_dvd (by omega) hp1; omega
      · omega
    have h3s_ge : 2 * r ≤ 3 * s := by
      by_cases hlt : 3 * s < 2 * r
      · exfalso
        have hq3 : (3 * p ^ 3) / r = 3 * q1 + 1 := by
          have h3eq : 3 * p ^ 3 = (3 * s - r) + (3 * q1 + 1) * r := by
            have : 3 * (r * q1 + s) = 3 * p ^ 3 := congrArg (3 * ·) hdiv1
            have hmul : (3 * q1 + 1) * r = 3 * (r * q1) + r := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm q1 r]
            rw [Nat.mul_add] at this
            omega
          rw [h3eq, Nat.add_mul_div_right _ _ (by omega : 0 < r),
              Nat.div_eq_of_lt (by omega : 3 * s - r < r), Nat.zero_add]
        rw [hq3] at hm3_dvd
        have h3m1 : p ∣ 3 * (q1 + 1) := Nat.dvd_mul_left_of_dvd hq1_dvd 3
        have hsub : 3 * (q1 + 1) - (3 * q1 + 1 + 1) = 1 := by omega
        have hp1 : p ∣ 1 := hsub ▸ Nat.dvd_sub h3m1 hm3_dvd
        have := Nat.le_of_dvd (by omega) hp1; omega
      · omega
    let a1 := r - s
    have ha1_pos : 1 ≤ a1 := by omega
    have ha1_3 : 3 * a1 ≤ r := by omega
    rcases hq1_dvd with ⟨k, hk_eq⟩
    have hk_pos : 1 ≤ k := by
      by_cases h0 : k = 0
      · rw [h0, Nat.mul_zero] at hk_eq; exact absurd hk_eq (Nat.succ_ne_zero _)
      · omega
    have hpkr : p * k * r = p ^ 3 + a1 := by
      have h1 : (q1 + 1) * r = r * q1 + r := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      rw [hk_eq] at h1
      have h2 : s + a1 = r := by dsimp only [a1]; omega
      omega
    have hp_dvd_a1 : p ∣ a1 := by
      have h1 : p ∣ p * k * r := ⟨k * r, by rw [Nat.mul_assoc]⟩
      have h2 : p ∣ p ^ 3 := by rw [hp3_eq]; exact Nat.dvd_mul_right p (p * p)
      have hsub : p * k * r - p ^ 3 = a1 := by omega
      exact hsub ▸ Nat.dvd_sub h1 h2
    -- 2-adic Shift Injection on u = p^3!
    rcases exists_pow_two_mul_odd a1 ha1_pos with ⟨v, t, ht_odd, ha1_eq⟩
    have ht_pos : 1 ≤ t := by omega
    have hcop2v_p : Nat.gcd (2 ^ v) p = 1 := by
      clear ha1_eq
      have h2p : Nat.gcd 2 p = 1 :=
        gcd_prime_eq_one_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      induction v with
      | zero => simp
      | succ j ihj => rw [Nat.pow_succ]; exact gcd_mul_eq_one (by omega) ihj h2p
    have hp_dvd_t : p ∣ t := by
      have hpm : p ∣ 2 ^ v * t := ha1_eq ▸ hp_dvd_a1
      have hc : Nat.Coprime p (2 ^ v) := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop2v_p
      exact Nat.Coprime.dvd_of_dvd_mul_left hc hpm
    have h2adic_ge : 3 * p ^ 3 ≤ a1 + 2 ^ v * r := by
      by_cases hlt : a1 + 2 ^ v * r < 3 * p ^ 3
      · exfalso
        let Y := (t + r) / 2
        have h2Y : 2 * Y = t + r := by omega
        have h2v1Y : 2 ^ (v + 1) * Y = a1 + 2 ^ v * r := by
          calc 2 ^ (v + 1) * Y = 2 ^ v * (2 * Y) := by rw [Nat.pow_succ, Nat.mul_assoc]
            _ = 2 ^ v * (t + r) := by rw [h2Y]
            _ = 2 ^ v * t + 2 ^ v * r := Nat.mul_add _ _ _
            _ = a1 + 2 ^ v * r := by rw [← ha1_eq]
        have ht_le_a1 : t ≤ a1 := by
          have : 1 * t ≤ 2 ^ v * t := Nat.mul_le_mul_right t Nat.one_le_two_pow; omega
        have hY_pos : 1 ≤ Y := by omega
        have hY_lt_r : Y < r := by omega
        have hY_np : ¬ p ∣ Y := by
          intro hpY
          have hp2Y : p ∣ 2 * Y := Nat.dvd_mul_left_of_dvd hpY 2
          rw [h2Y] at hp2Y
          have hsub : t + r - t = r := by omega
          have hpr : p ∣ r := hsub ▸ Nat.dvd_sub hp2Y hp_dvd_t
          have hg : p ∣ Nat.gcd r (p ^ 3) := Nat.dvd_gcd hpr (by rw [hp3_eq]; exact Nat.dvd_mul_right p _)
          rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
        have hY_cop : Nat.gcd Y (p ^ 3) = 1 := hcop_of_np Y hY_pos hY_np
        have hY_in := hmin Y hY_pos hY_lt_r hY_cop
        have hX'_in := inCleanClosure_pow_two_mul_stab (by omega) hu_odd hstab2 (v + 1) Y hY_in hY_pos (Nat.lt_trans hY_lt_r hru) hY_cop
        rw [h2v1Y] at hX'_in
        let X := a1 + 2 ^ v * r
        let d := X / (p ^ 3)
        have hd_le2 : d ≤ 2 := by
          have hlt3 : d < 3 := Nat.div_lt_of_lt_mul (by dsimp only [X]; rw [Nat.mul_comm (p ^ 3) 3]; exact hlt)
          omega
        have hdivX : p ^ 3 * d + X % p ^ 3 = X := Nat.div_add_mod X (p ^ 3)
        have hrdvd : r ∣ X % p ^ 3 + (d + 1) * p ^ 3 := by
          refine ⟨p * k + 2 ^ v, ?_⟩
          have h1 : X % p ^ 3 + (d + 1) * p ^ 3 = X + p ^ 3 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (p ^ 3)]; omega
          rw [h1]
          have h2 : r * (p * k + 2 ^ v) = p * k * r + 2 ^ v * r := by
            rw [Nat.mul_add, Nat.mul_comm r (p * k), Nat.mul_comm r (2 ^ v)]
          rw [h2]; simp only [X]; omega
        have hr_in := InCleanClosure.of_dvd (u := p ^ 3) hX'_in (by omega : d + 1 ≤ 3) hrdvd (by rw [Nat.mod_eq_of_lt hru]; omega)
        rw [Nat.mod_eq_of_lt hru] at hr_in
        exact hnot_in hr_in
      · omega
    -- Deduce 2 * p ≤ 3 * p * k - 1 ≤ 2 ^ v => 6 * p^2 ≤ 3 * p * 2^v ≤ r => 18 * p^3 ≤ 3 * p * r ≤ 3 * p^3 + r < 4 * p^3!
    have h3pkr : 3 * (p * k * r) = 3 * p ^ 3 + 3 * a1 := by
      have := congrArg (3 * ·) hpkr; rw [Nat.mul_add] at this; exact this
    have h2v_ge : 3 * p * k - 1 ≤ 2 ^ v := by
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
    have h2p_le_2v : 2 * p ≤ 2 ^ v := by
      have : 3 * p ≤ 3 * p * k := Nat.le_mul_of_pos_right (3 * p) hk_pos
      omega
    have hp_le_t : p ≤ t := Nat.le_of_dvd ht_pos hp_dvd_t
    have h6p2_le_r : 6 * (p * p) ≤ r := by
      have h1 : p * (2 * p) ≤ 2 ^ v * t := by
        rw [Nat.mul_comm p (2 * p)]
        exact Nat.mul_le_mul h2p_le_2v hp_le_t
      have h2 : 3 * (p * (2 * p)) ≤ 3 * a1 := Nat.mul_le_mul_left 3 (by omega)
      have h6 : 3 * (p * (2 * p)) = 6 * (p * p) := by
        calc 3 * (p * (2 * p)) = 3 * (2 * (p * p)) := by rw [← Nat.mul_assoc p 2 p, Nat.mul_comm p 2, Nat.mul_assoc]
          _ = 6 * (p * p) := by rw [← Nat.mul_assoc]
      omega
    have h18p3_le : 18 * p ^ 3 ≤ 3 * p * r := by
      have h1 : 3 * p * (6 * (p * p)) ≤ 3 * p * r := Nat.mul_le_mul_left (3 * p) h6p2_le_r
      have h18 : 3 * p * (6 * (p * p)) = 18 * p ^ 3 := by
        calc 3 * p * (6 * (p * p)) = 3 * (p * (6 * (p * p))) := by rw [Nat.mul_assoc]
          _ = 3 * (6 * (p * (p * p))) := by rw [← Nat.mul_assoc p 6, Nat.mul_comm p 6, Nat.mul_assoc]
          _ = 18 * (p * (p * p)) := by rw [← Nat.mul_assoc]
          _ = 18 * p ^ 3 := by rw [← hp3_eq]
      omega
    have h3pr_le : 3 * p * r ≤ 3 * p ^ 3 + r := by
      have h1 : p * r ≤ p * k * r := by
        have : p * 1 * r ≤ p * k * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left p hk_pos)
        rw [Nat.mul_one] at this; exact this
      have h2 : 3 * (p * r) ≤ 3 * (p ^ 3 + a1) := Nat.mul_le_mul_left 3 (by omega)
      rw [← Nat.mul_assoc, Nat.mul_add] at h2
      omega
    omega

/-- **Theorem 76 (End-to-End Divisibility Resolution for Prime-Cube Half-Periods `q = 2 * p^3`)**:
Combining Theorem 44 (`divisibility_of_full_clean_closure`) and Theorem 75 (`inCleanClosure_full_of_prime_cube`):
whenever `q` is a valid period of `T(·, n)` (`3 ∣ 2n - 1`) whose half-period is `q / 2 = p ^ 3`
for ANY odd prime `p ≥ 3` (e.g. `q = 54`), EVERY prime `r ∣ (2n - 1)` with `r ≤ 2 * q` divides `q`! -/
theorem divisibility_of_prime_cube_half_period (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hq_half : q / 2 = p ^ 3) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_prime_cube hp hp_odd a ha1 hau hcop)

end OeisA380328
