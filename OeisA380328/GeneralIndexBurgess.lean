import OeisA380328.BurgessWeilClosure

namespace OeisA380328

/-!
### Section 36: General Prime-Index `d` Stepanov–Weil Closure of `W₄` & Stage-1 Resolution on `u = 3 * p`

Generalizing Section 35 from quadratic index `d = 2` to **ARBITRARY prime index `d ∣ p - 1`**
without complex characters or Mathlib:

1. **General Explicit Stepanov–Weil Bound (`stepanov_weil_general_index_bound`)**:
   For ANY prime `p`, ANY `d ≥ 2` with `d ∣ p - 1`, ANY `s ≥ 1` with `gcd(d, s) = 1`, and
   `p ≥ (2 * d² * (d * s + 2))²`, the number `N` of points `x ∈ [0, p)` with `g(x) ≢ 0 (mod p)`
   and `g(x)^((p - 1) / d) ≡ λ (mod p)` satisfies:
     **`d * N ≤ p + 2 * (d² * (d * s + 2) + d * s) * (Nat.sqrt p + 1)`**!

2. **Pure-Integer Prime-Index Orthogonality Identity (`prime_index_orthogonality_identity`)**:
   For ANY prime `d ∣ p - 1` (`h = (p - 1) / d`) and ANY `u, v ≢ 0 (mod p)`:
     **`(d * 1_{u^h ≡ 1} - 1) * (d * 1_{v^h ≡ 1} - 1) = ∑_{a = 1}^{d - 1} (d * 1_{(u * v^a)^h ≡ 1} - 1)`**!
   Proved purely in `ℤ` via `poly_hasse_root_multiplicity_bound` on `X^d - 1`, avoiding all
   complex roots of unity `ζ_d`!

3. **Unconditional General Prime-Index `d` Bound on `W₄` (`burgess_fourth_moment_coset_energy_prime_index`)**:
   For EVERY prime `p`, EVERY prime index `d ∣ p - 1` with `p ≥ (2 * d² * (d * (2 * d - 1) + 2))²`,
   and EVERY `M ≤ p`, Möbius reduction `y = -b₁ + t⁻¹` maps `(y+b₁)(y+b₂)^(d-1)(y+b₃)^a(y+b₄)^(d-a)`
   to a polynomial of **exact degree `s = 2 * d - 1`** (`gcd(d, 2 * d - 1) = 1`!), yielding:
     **`cosetDiscrepancyEnergy p k d M h rep ≤ 6 * d⁴ * M² * p + 14 * d⁷ * M⁴ * (Nat.sqrt p + 1) + 2 * d² * p`**!

4. **Stage-1 Capstone on `u = 3 * p` (`inCleanClosure_full_of_three_mul_prime_of_prime_index_burgess`)**:
   Plugs the unconditional general-`d` `W₄` bound directly into Section 32's
   `inCleanClosure_full_of_three_mul_prime_of_burgess_fourth_moment`!
-/

/-! #### Part 1: Explicit General-Index Stepanov–Weil Point-Count Bound -/

/-- **Unconditional Explicit General-Index Stepanov–Weil Bound over `𝔽_p`**:
For **EVERY** prime `p`, **EVERY** `d ≥ 2` with `d ∣ p - 1`, **EVERY** `s ≥ 1` with `gcd(d, s) = 1`,
`p ≥ (2 * d² * (d * s + 2))²`, and **EVERY** `g ∈ 𝔽_p[X]` of exact degree `s`:
  **`d * N ≤ p + 2 * (d² * (d * s + 2) + d * s) * (Nat.sqrt p + 1)`**! -/
theorem stepanov_weil_general_index_bound {p d s N : Nat}
    (hp : IsPrime p) (hd2 : 2 ≤ d) (hs1 : 1 ≤ s)
    (hd_dvd : d ∣ p - 1) (hcop : Nat.gcd d s = 1)
    (hp_large : (2 * (d * d * (d * s + 2))) * (2 * (d * d * (d * s + 2))) ≤ p)
    (g : Nat → Int) (hg_deg : ∀ i, s < i → g i = 0) (hg_lead : g s % (p : Int) ≠ 0)
    (lam : Int)
    (pts : Nat → Nat)
    (hpts_lt : ∀ r, r < N → pts r < p)
    (hpts_inj : ∀ r1 r2, r1 < N → r2 < N → pts r1 = pts r2 → r1 = r2)
    (hpts_nz : ∀ r, r < N → polyEvalInt s g (pts r : Int) % (p : Int) ≠ 0)
    (hpts_res : ∀ r, r < N → (polyEvalInt s g (pts r : Int) ^ ((p - 1) / d)) % (p : Int) = lam % (p : Int)) :
    d * N ≤ p + 2 * (d * d * (d * s + 2) + d * s) * (Nat.sqrt p + 1) := by
  let q0 := Nat.sqrt p
  let C := d * d * (d * s + 2)
  have hC_pos : 1 ≤ C := by
    dsimp only [C]
    have h1 : 1 ≤ d * d := Nat.mul_le_mul (by omega : 1 ≤ d) (by omega : 1 ≤ d)
    exact Nat.mul_le_mul h1 (by omega : 1 ≤ d * s + 2)
  have hq0_sq : q0 * q0 ≤ p := Nat.sqrt_le p
  have hp_lt_sq : p < (q0 + 1) * (q0 + 1) := Nat.lt_succ_sqrt p
  have hq0_ge : 2 * C ≤ q0 := by
    by_cases h : 2 * C ≤ q0
    · exact h
    · exfalso
      have h1 : q0 + 1 ≤ 2 * C := by omega
      have h2 : (q0 + 1) * (q0 + 1) ≤ (2 * C) * (2 * C) := Nat.mul_le_mul h1 h1
      dsimp only [C] at h2; omega
  let K := q0
  let m := d * q0 - C
  let A := p / (2 * d) + 1
  have hdq0_ge : 2 * C ≤ d * q0 := by
    have : 2 * q0 ≤ d * q0 := Nat.mul_le_mul_right q0 hd2; omega
  have hm_ge_q0 : q0 ≤ m := by
    have h1 : 2 * q0 ≤ d * q0 := Nat.mul_le_mul_right q0 hd2
    dsimp only [m]; omega
  have hm1 : 1 ≤ m := by omega
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hA1 : 1 ≤ A := Nat.le_add_left 1 _
  have hm_le_p : m ≤ p := by
    have hC_ge_d : d ≤ C := by
      dsimp only [C]
      have h1 : d ≤ d * d := by simpa using Nat.mul_le_mul_left d (by omega : 1 ≤ d)
      have h2 : d * 1 ≤ d * d * (d * s + 2) := Nat.mul_le_mul h1 (by omega : 1 ≤ d * s + 2)
      omega
    have hd_le_q0 : d ≤ q0 := by omega
    have hmul : d * q0 ≤ q0 * q0 := Nat.mul_le_mul_right q0 hd_le_q0
    dsimp only [m]; omega
  have hdh : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' hd_dvd
  have hAs : d * (A + s) ≤ p - 1 := by
    -- d * A ≤ p / 2 + d, and d * s + d < p / 2 - 1 since q0 ≥ 2 * d^2 * (d * s + 2)!
    have h2dA : 2 * d * (p / (2 * d)) ≤ p := Nat.mul_div_le p (2 * d)
    have hA_mul : 2 * (d * (p / (2 * d))) ≤ p := by
      have : 2 * (d * (p / (2 * d))) = 2 * d * (p / (2 * d)) := by ac_rfl
      omega
    have hds_small : 2 * (d * (s + 1)) + 2 ≤ p := by
      have h1 : d * (s + 1) ≤ C := by
        dsimp only [C]
        have h1a : s + 1 ≤ d * s + 2 := by
          have : 1 * s ≤ d * s := Nat.mul_le_mul_right s (by omega); omega
        have h1b : d ≤ d * d := by simpa using Nat.mul_le_mul_left d (by omega : 1 ≤ d)
        have := Nat.mul_le_mul h1b h1a; omega
      have h2 : 4 * C ≤ q0 * q0 := by
        have h2b : 2 * C * 2 ≤ 2 * C * (2 * C) := Nat.mul_le_mul_left (2 * C) (by omega : 2 ≤ 2 * C)
        have h2c : (2 * C) * (2 * C) ≤ q0 * q0 := Nat.mul_le_mul hq0_ge hq0_ge
        omega
      omega
    have hexp : d * (A + s) = d * (p / (2 * d)) + d * (s + 1) := by
      dsimp only [A]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]; omega
    omega
  have hEL_ineq : 2 * m * (A + K) + m * (m - 1) * s < 2 * d * A * K := by
    have hLHS_split : 2 * m * (A + K) = 2 * m * A + 2 * m * K := by rw [Nat.mul_add]
    have hRHS_split : 2 * d * A * K = 2 * m * A + 2 * A * C := by
      have h1 : 2 * d * A * K = 2 * A * (d * q0) := by dsimp only [K]; ac_rfl
      rw [h1]
      have h2 : d * q0 = m + C := by dsimp only [m]; omega
      rw [h2, Nat.mul_add, show 2 * A * m = 2 * m * A by ac_rfl]
    -- Bound 2 * m * K + m * (m - 1) * s < d * (d * s + 2) * p < 2 * A * C!
    have hm_lt : m < d * q0 := by dsimp only [m]; omega
    have h1 : 2 * m * K < 2 * d * (q0 * q0) := by
      have h1a := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hm_lt (by decide : 0 < 2)) (by omega : 0 < q0)
      have h1b : 2 * (d * q0) * q0 = 2 * d * (q0 * q0) := by ac_rfl
      dsimp only [K]; omega
    have h2 : m * (m - 1) * s ≤ d * d * s * (q0 * q0) := by
      have hsq : m * (m - 1) ≤ (d * q0) * (d * q0) := Nat.mul_le_mul (by omega) (by omega)
      calc m * (m - 1) * s ≤ (d * q0) * (d * q0) * s := Nat.mul_le_mul_right s hsq
        _ = d * d * s * (q0 * q0) := by ac_rfl
    have h3 : 2 * d * (q0 * q0) + d * d * s * (q0 * q0) ≤ d * (d * s + 2) * p := by
      have heq : 2 * d * (q0 * q0) + d * d * s * (q0 * q0) = d * (d * s + 2) * (q0 * q0) := by
        rw [Nat.mul_add d (d * s) 2, Nat.add_mul]; have : d * (d * s) * (q0 * q0) = d * d * s * (q0 * q0) := by ac_rfl
        have : d * 2 * (q0 * q0) = 2 * d * (q0 * q0) := by ac_rfl
        omega
      rw [heq]; exact Nat.mul_le_mul_left (d * (d * s + 2)) hq0_sq
    have h4 : d * (d * s + 2) * p < 2 * A * C := by
      have h2dA : p < 2 * d * A := by
        dsimp only [A]; rw [Nat.mul_add, Nat.mul_one]
        have := Nat.div_add_mod p (2 * d); have := Nat.mod_lt p (by omega : 0 < 2 * d); omega
      have hpos : 0 < d * (d * s + 2) := by
        have : 1 ≤ d * (d * s + 2) := Nat.mul_le_mul (by omega : 1 ≤ d) (by omega : 1 ≤ d * s + 2); omega
      calc d * (d * s + 2) * p < d * (d * s + 2) * (2 * d * A) := Nat.mul_lt_mul_of_pos_left h2dA hpos
        _ = 2 * A * C := by dsimp only [C]; ac_rfl
    rw [hLHS_split, hRHS_split]; omega
  have hmain := stepanov_weil_power_residue_bound hp (by omega) hs1 hA1 hK1 hm1
    hdh hcop hm_le_p hAs hEL_ineq g hg_deg hg_lead lam pts hpts_lt hpts_inj hpts_nz hpts_res
  -- Deduce d * N ≤ p + 2 * (C + d * s) * (q0 + 1) from m * N ≤ D!
  have hdD : d * ((A - 1) + (d - 1) * s * ((p - 1) / d) + (K - 1) * p) ≤
      m * (p + 2 * (C + d * s) * (q0 + 1)) := by
    have h1 : d * ((A - 1) + (d - 1) * s * ((p - 1) / d) + (K - 1) * p) ≤ (d * q0 + d * s) * p := by
      have hA_le : d * (A - 1) ≤ p := by
        have : 2 * d * (p / (2 * d)) ≤ p := Nat.mul_div_le p (2 * d)
        have hsub : A - 1 = p / (2 * d) := by dsimp only [A]; omega
        rw [hsub]
        have : d * (p / (2 * d)) ≤ 2 * d * (p / (2 * d)) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hs_le : d * ((d - 1) * s * ((p - 1) / d)) ≤ (d - 1) * s * p := by
        have heq : d * ((d - 1) * s * ((p - 1) / d)) = (d - 1) * s * (d * ((p - 1) / d)) := by ac_rfl
        rw [heq, hdh]; exact Nat.mul_le_mul_left ((d - 1) * s) (by omega)
      have hK_eq : d * ((K - 1) * p) + d * p = d * q0 * p := by
        dsimp only [K]
        have : d * ((q0 - 1) * p) + d * p = d * ((q0 - 1) + 1) * p := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
        rw [this]; congr 1; congr 1; omega
      have hs_diff : (d - 1) * s * p + s * p = d * s * p := by
        rw [← Nat.add_mul]; congr 1
        have h1' : (d - 1) * s + 1 * s = d * s := by rw [← Nat.add_mul]; congr 1; omega
        rw [Nat.one_mul] at h1'; exact h1'
      have hdp_ge : p ≤ d * p := by simpa using Nat.mul_le_mul_right p (by omega : 1 ≤ d)
      rw [Nat.mul_add, Nat.mul_add, Nat.add_mul]
      omega
    have h2 : (d * q0 + d * s) * p = m * p + (C + d * s) * p := by
      rw [← Nat.add_mul]; congr 1; dsimp only [m]; omega
    have h3 : (C + d * s) * p ≤ m * (2 * (C + d * s) * (q0 + 1)) := by
      have h3a : (C + d * s) * p ≤ (C + d * s) * ((q0 + 1) * (q0 + 1)) :=
        Nat.mul_le_mul_left (C + d * s) (by omega)
      have h3b : q0 + 1 ≤ 2 * q0 := by omega
      calc (C + d * s) * p ≤ (C + d * s) * ((q0 + 1) * (q0 + 1)) := h3a
        _ = (q0 + 1) * ((C + d * s) * (q0 + 1)) := by ac_rfl
        _ ≤ (2 * q0) * ((C + d * s) * (q0 + 1)) := Nat.mul_le_mul_right _ h3b
        _ = q0 * (2 * (C + d * s) * (q0 + 1)) := by ac_rfl
        _ ≤ m * (2 * (C + d * s) * (q0 + 1)) := Nat.mul_le_mul_right _ hm_ge_q0
    rw [Nat.mul_add m p]
    omega
  have hmdN : m * (d * N) ≤ m * (p + 2 * (C + d * s) * (q0 + 1)) := by
    have : m * (d * N) = d * (N * m) := by ac_rfl
    rw [this]
    exact Nat.le_trans (Nat.mul_le_mul_left d hmain) hdD
  exact Nat.le_of_mul_le_mul_left hmdN (by omega : 0 < m)

/-! #### Part 2: Pure-Integer Prime-Index Orthogonality Identity (Zero Complex Numbers!) -/

/-- Centered `d`-th power-residue indicator: `d - 1` if `x^h ≡ 1 (mod p)`, `-1` otherwise (for `x ≢ 0`). -/
def powerResChar (p d : Nat) (x : Int) : Int :=
  if x % (p : Int) = 0 then 0
  else if (x ^ ((p - 1) / d)) % (p : Int) = 1 then (d : Int) - 1
  else -1

private theorem powerResChar_mod (p d : Nat) (x : Int) :
    powerResChar p d (x % (p : Int)) = powerResChar p d x := by
  dsimp only [powerResChar]
  rw [Int.emod_emod]
  have hpow : ∀ k : Nat, ((x % (p : Int)) ^ k) % (p : Int) = (x ^ k) % (p : Int) := by
    intro k; induction k with
    | zero => simp
    | succ t iht => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, iht, Int.emod_emod, ← Int.mul_emod]
  rw [hpow]

private theorem powerResChar_abs_le (p d : Nat) (hd1 : 1 ≤ d) (x : Int) :
    -(d : Int) ≤ powerResChar p d x ∧ powerResChar p d x ≤ (d : Int) := by
  dsimp only [powerResChar]
  split
  · omega
  · split <;> omega

/-- **Pure-Integer Prime-Index Orthogonality Identity**:
For ANY prime `p`, ANY prime `d ∣ p - 1`, and ANY `u, v : Int` with `u % p ≠ 0` and `v % p ≠ 0`:
  **`powerResChar p d u * powerResChar p d v = ∑_{a = 1}^{d - 1} powerResChar p d (u * v^a)`**! -/
theorem prime_index_orthogonality_identity {p d : Nat}
    (hp : IsPrime p) (hd : IsPrime d) (hd_dvd : d ∣ p - 1)
    {u v : Int} (hu : u % (p : Int) ≠ 0) (hv : v % (p : Int) ≠ 0) :
    powerResChar p d u * powerResChar p d v =
      sumInt (d - 1) (fun a0 => powerResChar p d (u * v ^ (a0 + 1))) := by
  have hp2 := hp.1
  have hd2 := hd.1
  let h := (p - 1) / d
  have hdh : d * h = p - 1 := Nat.mul_div_cancel' hd_dvd
  have hpow_nz : ∀ (z : Int) (k : Nat), z % (p : Int) ≠ 0 → (z ^ k) % (p : Int) ≠ 0 := by
    intro z k hz
    induction k with
    | zero => rw [Int.pow_zero, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    | succ r ihr =>
      intro h0
      rw [Int.pow_succ] at h0
      have hnn1 := Int.emod_nonneg (z ^ r) (by omega : (p : Int) ≠ 0)
      have hlt1 := Int.emod_lt_of_pos (z ^ r) (by omega : 0 < (p : Int))
      have hnn2 := Int.emod_nonneg z (by omega : (p : Int) ≠ 0)
      have hlt2 := Int.emod_lt_of_pos z (by omega : 0 < (p : Int))
      have hn1 : ((z ^ r) % (p : Int)).toNat % p ≠ 0 := by
        have hto : ((z ^ r) % (p : Int)).toNat < p := by omega
        have hpos : 0 < ((z ^ r) % (p : Int)).toNat := by omega
        rw [Nat.mod_eq_of_lt hto]; exact Nat.ne_of_gt hpos
      have hn2 : (((z ^ r) % (p : Int)).toNat * (z % (p : Int)).toNat) % p = 0 := by
        have hc : (((((z ^ r) % (p : Int)).toNat * (z % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
          rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, ← Int.mul_emod]
          exact h0
        omega
      have hres := fp_dvd_mul_cancel hp hn1 hn2
      rw [Nat.mod_eq_of_lt (by omega)] at hres; omega
  have hmul_nz : ∀ a0 : Nat, (u * v ^ (a0 + 1)) % (p : Int) ≠ 0 := by
    intro a0 h0
    have hvnz := hpow_nz v (a0 + 1) hv
    have hnn1 := Int.emod_nonneg u (by omega : (p : Int) ≠ 0)
    have hlt1 := Int.emod_lt_of_pos u (by omega : 0 < (p : Int))
    have hnn2 := Int.emod_nonneg (v ^ (a0 + 1)) (by omega : (p : Int) ≠ 0)
    have hlt2 := Int.emod_lt_of_pos (v ^ (a0 + 1)) (by omega : 0 < (p : Int))
    have hn1 : (u % (p : Int)).toNat % p ≠ 0 := by
      have hto : (u % (p : Int)).toNat < p := by omega
      have hpos : 0 < (u % (p : Int)).toNat := by omega
      rw [Nat.mod_eq_of_lt hto]; exact Nat.ne_of_gt hpos
    have hn2 : ((u % (p : Int)).toNat * ((v ^ (a0 + 1)) % (p : Int)).toNat) % p = 0 := by
      have hc : ((((u % (p : Int)).toNat * ((v ^ (a0 + 1)) % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
        rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, ← Int.mul_emod]
        exact h0
      omega
    have hres := fp_dvd_mul_cancel hp hn1 hn2
    rw [Nat.mod_eq_of_lt (by omega)] at hres; omega
  have hpow_d_eq1 : ∀ z : Int, z % (p : Int) ≠ 0 → ((z ^ h) ^ d) % (p : Int) = 1 := by
    intro z hz
    rw [← Int.pow_mul, Nat.mul_comm h d, hdh]
    exact fermat_little_int_nz hp hz
  -- Helper: if V = v^h has V % p ≠ 1 and V^d % p = 1 (d prime), then V^a % p ≠ 1 for all 1 ≤ a < d!
  have hord_d : ∀ (V : Int), V % (p : Int) ≠ 0 → (V ^ d) % (p : Int) = 1 → V % (p : Int) ≠ 1 →
      ∀ a, 1 ≤ a → a < d → (V ^ a) % (p : Int) ≠ 1 := by
    intro V hVnz hVd hV1 a ha1 had hVa
    -- Since d is prime and 1 ≤ a < d, gcd(a, d) = 1, so there exists c with (a * c) % d = 1!
    rcases (mul_mod_p_bijection hd ha1 had).2.2 1 (by omega) with ⟨c, _, hac⟩
    have hdiv := Nat.div_add_mod (a * c) d
    rw [hac] at hdiv
    -- V^(a * c) = (V^a)^c ≡ 1 (mod p), while V^(a * c) = (V^d)^(a*c/d) * V ≡ V (mod p)!
    have hpow_one : ∀ (z : Int) (t : Nat), z % (p : Int) = 1 → (z ^ t) % (p : Int) = 1 := by
      intro z t hz; induction t with
      | zero => rw [Int.pow_zero, Int.emod_eq_of_lt (by omega) (by omega)]
      | succ r ihr => rw [Int.pow_succ, Int.mul_emod, ihr, hz, Int.mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
    have hL : (V ^ (a * c)) % (p : Int) = 1 := by rw [Int.pow_mul]; exact hpow_one (V ^ a) c hVa
    have hR : (V ^ (a * c)) % (p : Int) = V % (p : Int) := by
      rw [← hdiv, Int.pow_add, Int.pow_one, Int.pow_mul, Int.mul_emod, hpow_one (V ^ d) (a * c / d) hVd,
          Int.one_mul, Int.emod_emod]
    rw [hR] at hL; exact hV1 hL
  -- Case split on u^h % p = 1 and v^h % p = 1!
  by_cases hu1 : (u ^ h) % (p : Int) = 1
  · by_cases hv1 : (v ^ h) % (p : Int) = 1
    · -- Case 1: u^h ≡ 1, v^h ≡ 1 => every term is (d - 1)!
      have hL : powerResChar p d u * powerResChar p d v = ((d : Int) - 1) * ((d : Int) - 1) := by
        dsimp only [powerResChar]; rw [ite_eq_right hu, ite_eq_left hu1, ite_eq_right hv, ite_eq_left hv1]
      have hR : sumInt (d - 1) (fun a0 => powerResChar p d (u * v ^ (a0 + 1))) = ((d - 1 : Nat) : Int) * ((d : Int) - 1) := by
        rw [sumInt_congr (g := fun _ => (d : Int) - 1) (fun a0 _ => by
          dsimp only [powerResChar]; rw [ite_eq_right (hmul_nz a0)]
          have h1 : ((u * v ^ (a0 + 1)) ^ h) % (p : Int) = 1 := by
            rw [Int.mul_pow, ← Int.pow_mul, Nat.mul_comm (a0 + 1) h, Int.pow_mul, Int.mul_emod, hu1, Int.one_mul]
            have hpow_one : ∀ t : Nat, ((v ^ h) ^ t) % (p : Int) = 1 := by
              intro t; induction t with
              | zero => rw [Int.pow_zero, Int.emod_eq_of_lt (by omega) (by omega)]
              | succ r ihr => rw [Int.pow_succ, Int.mul_emod, ihr, hv1, Int.mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
            rw [hpow_one (a0 + 1), Int.emod_eq_of_lt (by omega) (by omega)]
          rw [ite_eq_left h1]), sumInt_const]
      rw [hL, hR]
      have : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
      rw [this]
    · -- Case 2: u^h ≡ 1, v^h ≢ 1 => every term is -1!
      have hL : powerResChar p d u * powerResChar p d v = -((d : Int) - 1) := by
        dsimp only [powerResChar]; rw [ite_eq_right hu, ite_eq_left hu1, ite_eq_right hv, ite_eq_right hv1]; omega
      have hR : sumInt (d - 1) (fun a0 => powerResChar p d (u * v ^ (a0 + 1))) = ((d - 1 : Nat) : Int) * (-1) := by
        rw [sumInt_congr (g := fun _ => (-1 : Int)) (fun a0 ha0 => by
          dsimp only [powerResChar]; rw [ite_eq_right (hmul_nz a0)]
          have hne : ((u * v ^ (a0 + 1)) ^ h) % (p : Int) ≠ 1 := by
            rw [Int.mul_pow, ← Int.pow_mul, Nat.mul_comm (a0 + 1) h, Int.pow_mul, Int.mul_emod, hu1, Int.one_mul, Int.emod_emod]
            exact hord_d (v ^ h) (hpow_nz v h hv) (hpow_d_eq1 v hv) hv1 (a0 + 1) (by omega) (by omega)
          rw [ite_eq_right hne]), sumInt_const]
      rw [hL, hR]
      have : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
      rw [this]; omega
  · by_cases hv1 : (v ^ h) % (p : Int) = 1
    · -- Case 3: u^h ≢ 1, v^h ≡ 1 => every term is -1!
      have hL : powerResChar p d u * powerResChar p d v = -((d : Int) - 1) := by
        dsimp only [powerResChar]; rw [ite_eq_right hu, ite_eq_right hu1, ite_eq_right hv, ite_eq_left hv1]; omega
      have hR : sumInt (d - 1) (fun a0 => powerResChar p d (u * v ^ (a0 + 1))) = ((d - 1 : Nat) : Int) * (-1) := by
        rw [sumInt_congr (g := fun _ => (-1 : Int)) (fun a0 _ => by
          dsimp only [powerResChar]; rw [ite_eq_right (hmul_nz a0)]
          have hne : ((u * v ^ (a0 + 1)) ^ h) % (p : Int) ≠ 1 := by
            rw [Int.mul_pow, ← Int.pow_mul, Nat.mul_comm (a0 + 1) h, Int.pow_mul, Int.mul_emod]
            have hpow_one : ∀ t : Nat, ((v ^ h) ^ t) % (p : Int) = 1 := by
              intro t; induction t with
              | zero => rw [Int.pow_zero, Int.emod_eq_of_lt (by omega) (by omega)]
              | succ r ihr => rw [Int.pow_succ, Int.mul_emod, ihr, hv1, Int.mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
            rw [hpow_one (a0 + 1), Int.mul_one, Int.emod_emod]; exact hu1
          rw [ite_eq_right hne]), sumInt_const]
      rw [hL, hR]
      have : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
      rw [this]; omega
    · -- Case 4: u^h ≢ 1, v^h ≢ 1 => UNIQUE a0 < d - 1 has (u * v^(a0+1))^h ≡ 1 (mod p)!
      have hL : powerResChar p d u * powerResChar p d v = 1 := by
        dsimp only [powerResChar]; rw [ite_eq_right hu, ite_eq_right hu1, ite_eq_right hv, ite_eq_right hv1]; decide
      -- Show {1, V, ..., V^(d-1) mod p} are d distinct roots of X^d - 1, so U^(-1) must be one of them!
      let U : Int := u ^ h
      let V : Int := v ^ h
      have hVnz : V % (p : Int) ≠ 0 := hpow_nz v h hv
      have hUnz : U % (p : Int) ≠ 0 := hpow_nz u h hu
      have hVd : (V ^ d) % (p : Int) = 1 := hpow_d_eq1 v hv
      have hUd : (U ^ d) % (p : Int) = 1 := hpow_d_eq1 u hu
      -- Modular inverse of U mod p: U_inv = U^(d - 1) % p!
      let Uinv : Nat := ((U ^ (d - 1)) % (p : Int)).toNat
      have hUinv_lt : Uinv < p := by
        have := Int.emod_lt_of_pos (U ^ (d - 1)) (by omega : 0 < (p : Int)); dsimp only [Uinv]; omega
      have hUinv_cast : (Uinv : Int) = (U ^ (d - 1)) % (p : Int) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hU_mul_inv : (U * (Uinv : Int)) % (p : Int) = 1 := by
        rw [hUinv_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have heq : U * U ^ (d - 1) = U ^ d := by
          have hd1' : d = (d - 1) + 1 := by omega
          have hgo : ∀ n, n = d - 1 + 1 → U * U ^ (d - 1) = U ^ n := fun n hn => by rw [hn, Int.pow_succ]; ac_rfl
          exact hgo d hd1'
        rw [heq]; exact hUd
      -- Powers pts a = ((V^a) % p).toNat for a < d are pairwise distinct roots of X^d - 1!
      let pts : Nat → Nat := fun a => ((V ^ a) % (p : Int)).toNat
      have hpts_cast : ∀ a, (pts a : Int) = (V ^ a) % (p : Int) := fun a =>
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hpts_lt : ∀ a, a < d → pts a < p := fun a _ => by
        have := Int.emod_lt_of_pos (V ^ a) (by omega : 0 < (p : Int)); dsimp only [pts]; omega
      have hpts_inj : ∀ a b, a < d → b < d → pts a = pts b → a = b := by
        intro a b ha hb heq
        by_cases hne : a = b; · exact hne
        · exfalso
          have hcast : (V ^ a) % (p : Int) = (V ^ b) % (p : Int) := by
            rw [← hpts_cast a, ← hpts_cast b, heq]
          -- WLOG a < b: then V^(b - a) ≡ 1 (mod p), contradicting hord_d!
          have hlt_case : ∀ x y, x < y → y < d → (V ^ x) % (p : Int) = (V ^ y) % (p : Int) → False := by
            intro x y hxy hyd hxy_eq
            have hprod0 : (V ^ x * (V ^ (y - x) - 1)) % (p : Int) = 0 := by
              have h1 : V ^ x * (V ^ (y - x) - 1) = V ^ y - V ^ x := by
                rw [Int.mul_sub, Int.mul_one, ← Int.pow_add]; congr 1; congr 1; omega
              rw [h1, Int.sub_emod, hxy_eq, Int.sub_self, Int.zero_emod]
            have hVx_nz := hpow_nz V x hVnz
            have hnn1 := Int.emod_nonneg (V ^ x) (by omega : (p : Int) ≠ 0)
            have hlt1 := Int.emod_lt_of_pos (V ^ x) (by omega : 0 < (p : Int))
            have hnn2 := Int.emod_nonneg (V ^ (y - x) - 1) (by omega : (p : Int) ≠ 0)
            have hlt2 := Int.emod_lt_of_pos (V ^ (y - x) - 1) (by omega : 0 < (p : Int))
            have hn1 : ((V ^ x) % (p : Int)).toNat % p ≠ 0 := by
              have hto : ((V ^ x) % (p : Int)).toNat < p := by omega
              have hpos : 0 < ((V ^ x) % (p : Int)).toNat := by omega
              rw [Nat.mod_eq_of_lt hto]; exact Nat.ne_of_gt hpos
            have hn2 : (((V ^ x) % (p : Int)).toNat * ((V ^ (y - x) - 1) % (p : Int)).toNat) % p = 0 := by
              have hc : (((((V ^ x) % (p : Int)).toNat * ((V ^ (y - x) - 1) % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
                rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, ← Int.mul_emod]
                exact hprod0
              omega
            have hres := fp_dvd_mul_cancel hp hn1 hn2
            rw [Nat.mod_eq_of_lt (by omega)] at hres
            have hsub0 : (V ^ (y - x) - 1) % (p : Int) = 0 := by omega
            have h1 := Int.emod_nonneg (V ^ (y - x)) (by omega : (p : Int) ≠ 0)
            have h2 := Int.emod_lt_of_pos (V ^ (y - x)) (by omega : 0 < (p : Int))
            rw [Int.sub_emod, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)] at hsub0
            have hVyx1 : (V ^ (y - x)) % (p : Int) = 1 := by
              by_cases he : (V ^ (y - x)) % (p : Int) = 1; · exact he
              · exfalso
                by_cases hz : (V ^ (y - x)) % (p : Int) = 0
                · rw [hz] at hsub0
                  rcases Int.dvd_of_emod_eq_zero hsub0 with ⟨q, hq⟩
                  by_cases hq0 : q = 0; · rw [hq0, Int.mul_zero] at hq; omega
                  · by_cases hqp : 1 ≤ q
                    · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
                    · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
                · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsub0; omega
            exact hord_d V hVnz hVd hv1 (y - x) (by omega) (by omega) hVyx1
          by_cases hab : a < b
          · exact hlt_case a b hab hb hcast
          · exact hlt_case b a (by omega) ha hcast.symm
      -- Show Uinv ∈ {pts 0, ..., pts (d - 1)} via poly_hasse_root_multiplicity_bound on X^d - 1!
      have hex_a : ∃ a, a < d ∧ pts a = Uinv := by
        apply Classical.byContradiction
        intro hno
        let pts' : Nat → Nat := fun i => if i < d then pts i else Uinv
        let f : Nat → Int := fun i => if i = d then 1 else if i = 0 then -1 else 0
        have hnz : PolyNonZeroMod p d f := ⟨d, Nat.le_refl d, by
          dsimp only [f]; rw [ite_eq_left rfl, Int.emod_eq_of_lt (by omega) (by omega)]; omega⟩
        have hpts'_lt : ∀ i, i < d + 1 → pts' i < p := by
          intro i _; dsimp only [pts']
          by_cases hi : i < d; · rw [ite_eq_left hi]; exact hpts_lt i hi
          · rw [ite_eq_right hi]; exact hUinv_lt
        have hpts'_inj : ∀ i j, i < d + 1 → j < d + 1 → pts' i = pts' j → i = j := by
          intro i j hi hj heq; dsimp only [pts'] at heq
          by_cases hi' : i < d
          · by_cases hj' : j < d
            · rw [ite_eq_left hi', ite_eq_left hj'] at heq; exact hpts_inj i j hi' hj' heq
            · rw [ite_eq_left hi', ite_eq_right hj'] at heq; exact absurd ⟨i, hi', heq⟩ hno
          · by_cases hj' : j < d
            · rw [ite_eq_right hi', ite_eq_left hj'] at heq; exact absurd ⟨j, hj', heq.symm⟩ hno
            · omega
        have hvan : ∀ i, i < d + 1 → HasseVanishesTo p d 1 f (pts' i : Int) := by
          intro i hi k hk
          have hk0 : k = 0 := by omega
          subst hk0
          have heval : ∀ z : Int, hasseEvalInt d 0 f z = z ^ d - 1 := by
            intro z; dsimp only [hasseEvalInt]
            rw [sumInt_split_at (by omega : d < d + 1), ite_eq_left (Nat.zero_le d)]
            have h0c : natChoose d 0 = 1 := by cases d <;> rfl
            have hfd : f d = 1 := by dsimp only [f]; rw [ite_eq_left rfl]
            rw [h0c, hfd, Nat.sub_zero]
            have hrest : sumInt (d + 1) (fun j => if j = d then 0 else if 0 ≤ j then ((natChoose j 0 : Nat) : Int) * f j * z ^ (j - 0) else 0) = -1 := by
              rw [sumInt_split_at (by omega : 0 < d + 1), ite_eq_right (by omega : ¬ 0 = d), ite_eq_left (Nat.le_refl 0)]
              have hf0 : f 0 = -1 := by dsimp only [f]; rw [ite_eq_right (by omega), ite_eq_left rfl]
              rw [hf0]
              have hz : sumInt (d + 1) (fun j => if j = 0 then 0 else if j = d then 0 else if 0 ≤ j then ((natChoose j 0 : Nat) : Int) * f j * z ^ (j - 0) else 0) = 0 := by
                rw [sumInt_congr (g := fun _ => (0 : Int)) (fun j _ => by
                  by_cases h0' : j = 0; · rw [ite_eq_left h0']
                  · rw [ite_eq_right h0']
                    by_cases hd' : j = d; · rw [ite_eq_left hd']
                    · rw [ite_eq_right hd', ite_eq_left (Nat.zero_le j)]
                      dsimp only [f]; rw [ite_eq_right hd', ite_eq_right h0', Int.mul_zero, Int.zero_mul]), sumInt_const]; simp
              rw [hz]; simp [natChoose]
            rw [hrest]; simp; omega
          rw [heval]
          have hpow_d1 : ((pts' i : Int) ^ d) % (p : Int) = 1 := by
            dsimp only [pts']
            have hpow_mod : ∀ (z : Int) (t : Nat), ((z % (p : Int)) ^ t) % (p : Int) = (z ^ t) % (p : Int) := by
              intro z t; induction t with
              | zero => simp
              | succ r ihr => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihr, Int.emod_emod, ← Int.mul_emod]
            by_cases hi' : i < d
            · rw [ite_eq_left hi', hpts_cast i, hpow_mod, ← Int.pow_mul, Nat.mul_comm i d, Int.pow_mul]
              have hpow_one : ∀ t : Nat, ((V ^ d) ^ t) % (p : Int) = 1 := by
                intro t; induction t with
                | zero => rw [Int.pow_zero, Int.emod_eq_of_lt (by omega) (by omega)]
                | succ r ihr => rw [Int.pow_succ, Int.mul_emod, ihr, hVd, Int.mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
              exact hpow_one i
            · rw [ite_eq_right hi', hUinv_cast, hpow_mod, ← Int.pow_mul, Nat.mul_comm (d - 1) d, Int.pow_mul]
              have hpow_one : ∀ t : Nat, ((U ^ d) ^ t) % (p : Int) = 1 := by
                intro t; induction t with
                | zero => rw [Int.pow_zero, Int.emod_eq_of_lt (by omega) (by omega)]
                | succ r ihr => rw [Int.pow_succ, Int.mul_emod, ihr, hUd, Int.mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
              exact hpow_one (d - 1)
          rw [Int.sub_emod, hpow_d1, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)]; simp
        have hbd := poly_hasse_root_multiplicity_bound hp (d + 1) d 1 f pts' hnz hpts'_lt hpts'_inj hvan
        omega
      rcases hex_a with ⟨a, had, ha_eq⟩
      have ha_pos : 1 ≤ a := by
        by_cases h0 : a = 0
        · subst h0
          have h1 : (Uinv : Int) = 1 := by
            rw [← ha_eq, hpts_cast 0, Int.pow_zero, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [h1, Int.mul_one] at hU_mul_inv
          exact absurd hU_mul_inv hu1
        · omega
      -- Now a0 := a - 1 < d - 1 is the UNIQUE index giving powerResChar = d - 1; all others give -1!
      let a0_hit := a - 1
      have ha0_lt : a0_hit < d - 1 := by dsimp only [a0_hit]; omega
      have hterm_eq : ∀ a0, a0 < d - 1 →
          powerResChar p d (u * v ^ (a0 + 1)) = if a0 = a0_hit then (d : Int) - 1 else -1 := by
        intro a0 ha0
        dsimp only [powerResChar]; rw [ite_eq_right (hmul_nz a0)]
        have hpow_eq : ((u * v ^ (a0 + 1)) ^ h) % (p : Int) = (U * (pts (a0 + 1) : Int)) % (p : Int) := by
          rw [hpts_cast (a0 + 1), Int.mul_pow, ← Int.pow_mul, Nat.mul_comm (a0 + 1) h, Int.pow_mul]
          dsimp only [U, V]; rw [Int.mul_emod (u ^ h), Int.mul_emod (u ^ h) ((v ^ h) ^ (a0 + 1) % (p : Int)), Int.emod_emod]
        rw [hpow_eq]
        by_cases heq : a0 = a0_hit
        · subst heq
          have ha1 : a0_hit + 1 = a := by dsimp only [a0_hit]; omega
          rw [ha1, ha_eq, hU_mul_inv, ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right heq]
          have hne1 : (U * (pts (a0 + 1) : Int)) % (p : Int) ≠ 1 := by
            intro h1
            -- Cancel U: (U * pts(a0+1)) ≡ 1 ≡ (U * pts a) => pts(a0+1) = pts a => a0 + 1 = a!
            have h2 : (U * (pts (a0 + 1) : Int)) % (p : Int) = (U * (pts a : Int)) % (p : Int) := by
              rw [h1, ha_eq, hU_mul_inv]
            have h3 : (U * ((pts (a0 + 1) : Int) - (pts a : Int))) % (p : Int) = 0 := by
              rw [Int.mul_sub, Int.sub_emod, h2, Int.sub_self, Int.zero_emod]
            have hnn1 := Int.emod_nonneg U (by omega : (p : Int) ≠ 0)
            have hlt1 := Int.emod_lt_of_pos U (by omega : 0 < (p : Int))
            have hnn2 := Int.emod_nonneg ((pts (a0 + 1) : Int) - pts a) (by omega : (p : Int) ≠ 0)
            have hlt2 := Int.emod_lt_of_pos ((pts (a0 + 1) : Int) - pts a) (by omega : 0 < (p : Int))
            have hn1 : (U % (p : Int)).toNat % p ≠ 0 := by
              have hto : (U % (p : Int)).toNat < p := by omega
              have hpos : 0 < (U % (p : Int)).toNat := by omega
              rw [Nat.mod_eq_of_lt hto]; exact Nat.ne_of_gt hpos
            have hn2 : ((U % (p : Int)).toNat * (((pts (a0 + 1) : Int) - pts a) % (p : Int)).toNat) % p = 0 := by
              have hc : ((((U % (p : Int)).toNat * (((pts (a0 + 1) : Int) - pts a) % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
                rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, ← Int.mul_emod]
                exact h3
              omega
            have hres := fp_dvd_mul_cancel hp hn1 hn2
            rw [Nat.mod_eq_of_lt (by omega)] at hres
            have hsub0 : ((pts (a0 + 1) : Int) - pts a) % (p : Int) = 0 := by omega
            have hl1 := hpts_lt (a0 + 1) (by omega)
            have hl2 := hpts_lt a had
            rcases Int.dvd_of_emod_eq_zero hsub0 with ⟨q, hq⟩
            have hpt_eq : pts (a0 + 1) = pts a := by
              by_cases hq0 : q = 0; · rw [hq0, Int.mul_zero] at hq; omega
              · by_cases hqp : 1 ≤ q
                · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
                · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
            have := hpts_inj (a0 + 1) a (by omega) had hpt_eq
            dsimp only [a0_hit] at heq; omega
          rw [ite_eq_right hne1]
      rw [hL, sumInt_congr hterm_eq, sumInt_split_at ha0_lt, ite_eq_left rfl]
      have hrest : sumInt (d - 1) (fun i => if i = a0_hit then 0 else if i = a0_hit then (d : Int) - 1 else -1) =
          -((d : Int) - 2) := by
        have h1 : sumInt (d - 1) (fun i => if i = a0_hit then 0 else if i = a0_hit then (d : Int) - 1 else -1) =
            sumInt (d - 1) (fun i => if i = a0_hit then 0 else (-1 : Int)) :=
          sumInt_congr (fun i _ => by
            by_cases h' : i = a0_hit
            · rw [ite_eq_left h', ite_eq_left h']
            · rw [ite_eq_right h', ite_eq_right h', ite_eq_right h'])
        rw [h1]
        have hsp := sumInt_split_at ha0_lt (fun _ : Nat => (-1 : Int))
        rw [sumInt_const] at hsp
        have : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
        omega
      rw [hrest]; omega

/-! #### Part 3: Unconditional General Prime-Index `d` Bound on `W₄` -/

private def prodInt : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodInt n f * f n

private theorem prodInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    prodInt n f = prodInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodInt]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem prodInt_mul {n : Nat} (f g : Nat → Int) :
    prodInt n (fun i => f i * g i) = prodInt n f * prodInt n g := by
  induction n with
  | zero => simp [prodInt]
  | succ m ih =>
    simp only [prodInt, ih]; ac_rfl

private theorem prodInt_const (n : Nat) (c : Int) :
    prodInt n (fun _ => c) = c ^ n := by
  induction n with
  | zero => simp [prodInt]
  | succ m ih => simp only [prodInt, ih, Int.pow_succ]

private theorem prodInt_mod_congr {n : Nat} {p : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i % (p : Int) = g i % (p : Int)) :
    prodInt n f % (p : Int) = prodInt n g % (p : Int) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodInt]
    rw [Int.mul_emod, ih (fun i hi => h i (by omega)), h m (by omega), ← Int.mul_emod]

private theorem prodInt_split_at {n k : Nat} (hk : k < n) (f : Nat → Int) :
    prodInt n f = prodInt n (fun i => if i = k then 1 else f i) * f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [prodInt]
    by_cases hkm : k = m
    · subst hkm
      rw [ite_eq_left rfl, Int.mul_one]
      have h1 : prodInt k (fun i => if i = k then 1 else f i) = prodInt k f :=
        prodInt_congr (fun i hi => ite_eq_right (by omega))
      rw [h1]
    · rw [ite_eq_right (fun h => hkm h.symm), ih (by omega)]; ac_rfl

private theorem prodInt_bijection {n : Nat} (f : Nat → Int) {σ : Nat → Nat}
    (hmap : ∀ i, i < n → σ i < n)
    (hinj : ∀ i j, i < n → j < n → σ i = σ j → i = j)
    (hsurj : ∀ y, y < n → ∃ i, i < n ∧ σ i = y) :
    prodInt n (fun i => f (σ i)) = prodInt n f := by
  induction n generalizing σ with
  | zero => rfl
  | succ m ih =>
    rcases hsurj m (by omega) with ⟨i0, hi0, hsi0⟩
    by_cases him : i0 = m
    · subst i0
      simp only [prodInt, hsi0]
      congr 1
      apply ih
      · intro i hi
        have hlt := hmap i (by omega)
        have hne : σ i ≠ m := fun h => by have := hinj i m (by omega) (by omega) (h.trans hsi0.symm); omega
        omega
      · intro i j hi hj heq; exact hinj i j (by omega) (by omega) heq
      · intro y hy
        rcases hsurj y (by omega) with ⟨i, hi, hsi⟩
        have hne : i ≠ m := fun h => by subst h; omega
        exact ⟨i, by omega, hsi⟩
    · let σ' : Nat → Nat := fun i => if i = i0 then σ m else σ i
      have hsm_lt : σ m < m := by
        have hlt := hmap m (by omega)
        have hne : σ m ≠ m := fun h => by have := hinj m i0 (by omega) (by omega) (h.trans hsi0.symm); omega
        omega
      have hmap' : ∀ i, i < m → σ' i < m := by
        intro i hi; dsimp only [σ']
        by_cases h : i = i0
        · rw [ite_eq_left h]; exact hsm_lt
        · rw [ite_eq_right h]
          have hlt := hmap i (by omega)
          have hne : σ i ≠ m := fun heq => h (hinj i i0 (by omega) (by omega) (heq.trans hsi0.symm))
          omega
      have hinj' : ∀ i j, i < m → j < m → σ' i = σ' j → i = j := by
        intro i j hi hj heq; dsimp only [σ'] at heq
        by_cases h1 : i = i0
        · by_cases h2 : j = i0
          · omega
          · rw [ite_eq_left h1, ite_eq_right h2] at heq
            have := hinj m j (by omega) (by omega) heq; omega
        · by_cases h2 : j = i0
          · rw [ite_eq_right h1, ite_eq_left h2] at heq
            have := hinj i m (by omega) (by omega) heq; omega
          · rw [ite_eq_right h1, ite_eq_right h2] at heq
            exact hinj i j (by omega) (by omega) heq
      have hsurj' : ∀ y, y < m → ∃ i, i < m ∧ σ' i = y := by
        intro y hy
        rcases hsurj y (by omega) with ⟨i, hi, hsi⟩
        by_cases h : i = m
        · subst h; refine ⟨i0, by omega, ?_⟩; dsimp only [σ']; rw [ite_eq_left rfl]; exact hsi
        · have hne : i ≠ i0 := fun heq => by subst heq; omega
          refine ⟨i, by omega, ?_⟩; dsimp only [σ']; rw [ite_eq_right hne]; exact hsi
      have hih := ih hmap' hinj' hsurj'
      simp only [prodInt]
      rw [prodInt_split_at (by omega : i0 < m) (fun i => f (σ i)), hsi0]
      have hsp' := prodInt_split_at (by omega : i0 < m) (fun i => f (σ' i))
      have hsi0' : σ' i0 = σ m := by dsimp only [σ']; rw [ite_eq_left rfl]
      rw [hsi0'] at hsp'
      have hrest : prodInt m (fun i => if i = i0 then 1 else f (σ i)) =
          prodInt m (fun i => if i = i0 then 1 else f (σ' i)) :=
        prodInt_congr (fun i _ => by
          by_cases h : i = i0
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h]; dsimp only [σ']; rw [ite_eq_right h])
      rw [hrest, ← hih, hsp']; ac_rfl

private theorem fp_mul_nz {p : Nat} (hp : IsPrime p) {a b : Int}
    (ha : a % (p : Int) ≠ 0) (hb : b % (p : Int) ≠ 0) :
    (a * b) % (p : Int) ≠ 0 := by
  have hp2 := hp.1
  intro h0
  have hnn1 := Int.emod_nonneg a (by omega : (p : Int) ≠ 0)
  have hlt1 := Int.emod_lt_of_pos a (by omega : 0 < (p : Int))
  have hnn2 := Int.emod_nonneg b (by omega : (p : Int) ≠ 0)
  have hlt2 := Int.emod_lt_of_pos b (by omega : 0 < (p : Int))
  have hn1 : (a % (p : Int)).toNat % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hn2 : ((a % (p : Int)).toNat * (b % (p : Int)).toNat) % p = 0 := by
    have hc : ((((a % (p : Int)).toNat * (b % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
      rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, ← Int.mul_emod]
      exact h0
    omega
  have hres := fp_dvd_mul_cancel hp hn1 hn2
  rw [Nat.mod_eq_of_lt (by omega)] at hres; omega

private theorem fp_pow_nz {p : Nat} (hp : IsPrime p) {a : Int} (ha : a % (p : Int) ≠ 0) (n : Nat) :
    (a ^ n) % (p : Int) ≠ 0 := by
  have hp2 := hp.1
  induction n with
  | zero => rw [Int.pow_zero, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  | succ r ihr => rw [Int.pow_succ]; exact fp_mul_nz hp ihr ha

private theorem powerResChar_mul_pow_d {p d : Nat} (hp : IsPrime p) (hd_dvd : d ∣ p - 1)
    (x w : Int) (hw : w % (p : Int) ≠ 0) :
    powerResChar p d (x * w ^ d) = powerResChar p d x := by
  have hp2 := hp.1
  let h := (p - 1) / d
  have hdh : d * h = p - 1 := Nat.mul_div_cancel' hd_dvd
  have hwd_nz : (w ^ d) % (p : Int) ≠ 0 := fp_pow_nz hp hw d
  have hwdh : ((w ^ d) ^ h) % (p : Int) = 1 := by
    rw [← Int.pow_mul, hdh]; exact fermat_little_int_nz hp hw
  dsimp only [powerResChar]
  by_cases hx : x % (p : Int) = 0
  · have hxw : (x * w ^ d) % (p : Int) = 0 := by
      rw [Int.mul_emod, hx, Int.zero_mul, Int.zero_emod]
    rw [ite_eq_left hxw, ite_eq_left hx]
  · have hxw : (x * w ^ d) % (p : Int) ≠ 0 := fp_mul_nz hp hx hwd_nz
    rw [ite_eq_right hxw, ite_eq_right hx]
    have hpow : ((x * w ^ d) ^ h) % (p : Int) = (x ^ h) % (p : Int) := by
      rw [Int.mul_pow, Int.mul_emod, hwdh, Int.mul_one, Int.emod_emod]
    rw [hpow]

private theorem powerResChar_symm {p d : Nat} (hp : IsPrime p) (hd1 : 1 ≤ d) (hd_dvd : d ∣ p - 1)
    (z1 z2 : Int) :
    powerResChar p d (z1 * z2 ^ (d - 1)) = powerResChar p d (z2 * z1 ^ (d - 1)) := by
  have hp2 := hp.1
  let h := (p - 1) / d
  have hdh : d * h = p - 1 := Nat.mul_div_cancel' hd_dvd
  by_cases h1 : z1 % (p : Int) = 0
  · have hL : (z1 * z2 ^ (d - 1)) % (p : Int) = 0 := by rw [Int.mul_emod, h1, Int.zero_mul, Int.zero_emod]
    by_cases hd_eq1 : d = 1
    · subst hd_eq1; simp only [Nat.sub_self, Int.pow_zero, Int.mul_one]
      -- For d = 1, powerResChar p 1 x = 0 for ALL x!
      have h0 : ∀ a : Int, powerResChar p 1 a = 0 := by
        intro a; dsimp only [powerResChar]
        by_cases ha : a % (p : Int) = 0
        · rw [ite_eq_left ha]
        · rw [ite_eq_right ha, Nat.div_one, fermat_little_int_nz hp ha, ite_eq_left rfl]; omega
      rw [h0, h0]
    · have hR' : (z2 * z1 ^ (d - 1)) % (p : Int) = 0 := by
        have h2 : d - 1 = (d - 2) + 1 := by omega
        rw [h2, Int.pow_succ, Int.mul_emod, Int.mul_emod _ z1, h1, Int.mul_zero, Int.zero_emod, Int.mul_zero, Int.zero_emod]
      dsimp only [powerResChar]; rw [ite_eq_left hL, ite_eq_left hR']
  · by_cases h2 : z2 % (p : Int) = 0
    · by_cases hd_eq1 : d = 1
      · subst hd_eq1
        have h0 : ∀ a : Int, powerResChar p 1 a = 0 := by
          intro a; dsimp only [powerResChar]
          by_cases ha : a % (p : Int) = 0
          · rw [ite_eq_left ha]
          · rw [ite_eq_right ha, Nat.div_one, fermat_little_int_nz hp ha, ite_eq_left rfl]; omega
        rw [h0, h0]
      · have hL : (z1 * z2 ^ (d - 1)) % (p : Int) = 0 := by
          have h2' : d - 1 = (d - 2) + 1 := by omega
          rw [h2', Int.pow_succ, Int.mul_emod, Int.mul_emod _ z2, h2, Int.mul_zero, Int.zero_emod, Int.mul_zero, Int.zero_emod]
        have hR : (z2 * z1 ^ (d - 1)) % (p : Int) = 0 := by rw [Int.mul_emod, h2, Int.zero_mul, Int.zero_emod]
        dsimp only [powerResChar]; rw [ite_eq_left hL, ite_eq_left hR]
    · have hLnz : (z1 * z2 ^ (d - 1)) % (p : Int) ≠ 0 := fp_mul_nz hp h1 (fp_pow_nz hp h2 _)
      have hRnz : (z2 * z1 ^ (d - 1)) % (p : Int) ≠ 0 := fp_mul_nz hp h2 (fp_pow_nz hp h1 _)
      dsimp only [powerResChar]; rw [ite_eq_right hLnz, ite_eq_right hRnz]
      have hiff : ((z1 * z2 ^ (d - 1)) ^ h) % (p : Int) = 1 ↔ ((z2 * z1 ^ (d - 1)) ^ h) % (p : Int) = 1 := by
        have hprod1 : (((z1 * z2 ^ (d - 1)) ^ h) * ((z2 * z1 ^ (d - 1)) ^ h)) % (p : Int) = 1 := by
          rw [← Int.mul_pow]
          have hmul : (z1 * z2 ^ (d - 1)) * (z2 * z1 ^ (d - 1)) = z1 ^ d * z2 ^ d := by
            have heq : ∀ z : Int, z * z ^ (d - 1) = z ^ d := by
              intro z
              have hd' : d = (d - 1) + 1 := by omega
              have hgo : ∀ n, n = d - 1 + 1 → z * z ^ (d - 1) = z ^ n := fun n hn => by rw [hn, Int.pow_succ]; ac_rfl
              exact hgo d hd'
            calc (z1 * z2 ^ (d - 1)) * (z2 * z1 ^ (d - 1))
                = (z1 * z1 ^ (d - 1)) * (z2 * z2 ^ (d - 1)) := by ac_rfl
              _ = z1 ^ d * z2 ^ d := by rw [heq z1, heq z2]
          rw [hmul, Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, hdh, Int.mul_emod,
              fermat_little_int_nz hp h1, fermat_little_int_nz hp h2, Int.mul_one,
              Int.emod_eq_of_lt (by omega) (by omega)]
        constructor
        · intro hA
          rw [Int.mul_emod, hA, Int.one_mul, Int.emod_emod] at hprod1; exact hprod1
        · intro hB
          rw [Int.mul_emod, hB, Int.mul_one, Int.emod_emod] at hprod1; exact hprod1
      by_cases hA : ((z1 * z2 ^ (d - 1)) ^ h) % (p : Int) = 1
      · rw [ite_eq_left hA, ite_eq_left (hiff.mp hA)]
      · rw [ite_eq_right hA, ite_eq_right (fun hB => hA (hiff.mpr hB))]

/-- **Subgroup Characterization & Coset Partition Lemma**:
For ANY prime `p`, ANY subgroup `H = {h 0, ..., h (k - 1)} ≤ (ℤ/pℤ)ˣ` of size `k` and index `d`
(`d * k = p - 1`) with coset representatives `rep : [0, d) → [1, p)` covering `(ℤ/pℤ)ˣ`:
1. Every `z ∈ [1, p)` lies in a **UNIQUE** coset `j < d`, and `0` lies in NO coset;
2. `z ∈ H ↔ z^k ≡ 1 (mod p)`;
3. For ALL `z1, z2 ∈ [1, p)`:
   `d * ∑_{j < d} 1_{z1 ∈ C_j} * 1_{z2 ∈ C_j} - 1 = powerResChar p d (z1 * z2^(d - 1))`;
4. `∑_{z < p} powerResChar p d z = 0`. -/
private theorem subgroup_coset_powerResChar_bridge {p k d : Nat}
    (hp : IsPrime p) (hd2 : 2 ≤ d) (hk1 : 1 ≤ k) (hdk : d * k = p - 1)
    (h rep : Nat → Nat)
    (hh_range : ∀ i, i < k → 1 ≤ h i ∧ h i < p)
    (hh_inj : ∀ i j, i < k → j < k → h i = h j → i = j)
    (hh_mul : ∀ i j, i < k → j < k → ∃ t, t < k ∧ (h i * h j) % p = h t)
    (hrep_cover : ∀ z, 1 ≤ z → z < p → ∃ j t, j < d ∧ t < k ∧ (rep j * h t) % p = z) :
    (∀ z, 1 ≤ z → z < p → sumInt d (fun j => if inCosetBool (rep j) h p k z then 1 else 0) = 1) ∧
    (∀ j, j < d → inCosetBool (rep j) h p k 0 = false) ∧
    (∀ z1 z2, 1 ≤ z1 → z1 < p → 1 ≤ z2 → z2 < p →
      (d : Int) * sumInt d (fun j =>
        (if inCosetBool (rep j) h p k z1 then (1 : Int) else 0) *
        (if inCosetBool (rep j) h p k z2 then 1 else 0)) - 1 =
      powerResChar p d ((z1 : Int) * (z2 : Int) ^ (d - 1))) ∧
    sumInt p (fun z => powerResChar p d (z : Int)) = 0 := by
  have hp2 := hp.1
  have hk_eq : (p - 1) / d = k := by rw [← hdk, Nat.mul_div_right k (by omega)]
  -- Step 1: Lagrange's theorem for H: every h i satisfies (h i)^k ≡ 1 (mod p)!
  have hH_pow1 : ∀ i, i < k → ((h i : Int) ^ k) % (p : Int) = 1 := by
    intro i hi
    -- Map j ↦ unique t < k with (h i * h j) % p = h t is a bijection on [0, k)!
    let σ : Nat → Nat := fun j => if hj : j < k then (hh_mul i j hi hj).choose else 0
    have hσ_spec : ∀ j, j < k → σ j < k ∧ (h i * h j) % p = h (σ j) := by
      intro j hj; dsimp only [σ]; rw [dite_eq_left hj]; exact (hh_mul i j hi hj).choose_spec
    have hσ_inj : ∀ j1 j2, j1 < k → j2 < k → σ j1 = σ j2 → j1 = j2 := by
      intro j1 j2 hj1 hj2 heq
      have h1 := (hσ_spec j1 hj1).2
      have h2 := (hσ_spec j2 hj2).2
      rw [heq] at h1
      have hhi := hh_range i hi
      have heq_h := (mul_mod_p_bijection hp hhi.1 hhi.2).2.1 (h j1) (h j2) (hh_range j1 hj1).2 (hh_range j2 hj2).2 (h1.trans h2.symm)
      exact hh_inj j1 j2 hj1 hj2 heq_h
    have hσ_surj : ∀ t, t < k → ∃ j, j < k ∧ σ j = t := by
      intro t ht
      rcases subgroup_inv_exists hp h hh_range hh_inj hh_mul hi ht with ⟨j, hj, hmul⟩
      refine ⟨j, hj, ?_⟩
      exact hh_inj (σ j) t (hσ_spec j hj).1 ht ((hσ_spec j hj).2.symm.trans hmul)
    let P : Int := prodInt k (fun j => (h j : Int))
    have hP_nz : P % (p : Int) ≠ 0 := by
      dsimp only [P]
      have hgo : ∀ m, m ≤ k → prodInt m (fun j => (h j : Int)) % (p : Int) ≠ 0 := by
        intro m hm; induction m with
        | zero => simp only [prodInt]; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        | succ r ihr =>
          simp only [prodInt]
          have hhr := hh_range r (by omega)
          have hnz_r : (h r : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          exact fp_mul_nz hp (ihr (by omega)) hnz_r
      exact hgo k (Nat.le_refl k)
    have hprod_eq : (((h i : Int) ^ k) * P) % (p : Int) = P % (p : Int) := by
      dsimp only [P]
      rw [← prodInt_const k (h i : Int), ← prodInt_mul]
      have hmod : prodInt k (fun j => (h i : Int) * (h j : Int)) % (p : Int) =
          prodInt k (fun j => (h (σ j) : Int)) % (p : Int) := by
        apply prodInt_mod_congr; intro j hj
        have hs := (hσ_spec j hj).2
        have hlt := (hh_range (σ j) (hσ_spec j hj).1).2
        have hcast : ((h i * h j % p : Nat) : Int) = (h (σ j) : Int) := by rw [hs]
        rw [Int.natCast_emod, Int.natCast_mul] at hcast
        rw [hcast, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod, prodInt_bijection (fun j => (h j : Int)) (fun j hj => (hσ_spec j hj).1) hσ_inj hσ_surj]
    have hsub0 : (P * ((h i : Int) ^ k - 1)) % (p : Int) = 0 := by
      have heq : P * ((h i : Int) ^ k - 1) = ((h i : Int) ^ k) * P - P := by rw [Int.mul_sub, Int.mul_one]; ac_rfl
      rw [heq, Int.sub_emod, hprod_eq, Int.sub_self, Int.zero_emod]
    have hsub_zero : ((h i : Int) ^ k - 1) % (p : Int) = 0 := by
      apply Classical.byContradiction
      intro hne; exact fp_mul_nz hp hP_nz hne hsub0
    have hnn := Int.emod_nonneg ((h i : Int) ^ k) (by omega : (p : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos ((h i : Int) ^ k) (by omega : 0 < (p : Int))
    rw [Int.sub_emod, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)] at hsub_zero
    by_cases h1 : ((h i : Int) ^ k) % (p : Int) = 1
    · exact h1
    · exfalso
      by_cases h0 : ((h i : Int) ^ k) % (p : Int) = 0
      · rw [h0] at hsub_zero
        rcases Int.dvd_of_emod_eq_zero hsub_zero with ⟨q, hq⟩
        by_cases hq0 : q = 0; · rw [hq0, Int.mul_zero] at hq; omega
        · by_cases hqp : 1 ≤ q
          · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
          · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsub_zero; omega
  -- Step 2: Converse via poly_hasse_root_multiplicity_bound on X^k - 1!
  have hpow1_imp_H : ∀ z, 1 ≤ z → z < p → ((z : Int) ^ k) % (p : Int) = 1 → ∃ i, i < k ∧ h i = z := by
    intro z hz1 hzp hzk
    apply Classical.byContradiction
    intro hno
    let pts' : Nat → Nat := fun i => if i < k then h i else z
    let f : Nat → Int := fun i => if i = k then 1 else if i = 0 then -1 else 0
    have hnz : PolyNonZeroMod p k f := ⟨k, Nat.le_refl k, by
      dsimp only [f]; rw [ite_eq_left rfl, Int.emod_eq_of_lt (by omega) (by omega)]; omega⟩
    have hpts'_lt : ∀ i, i < k + 1 → pts' i < p := by
      intro i _; dsimp only [pts']
      by_cases hi : i < k; · rw [ite_eq_left hi]; exact (hh_range i hi).2
      · rw [ite_eq_right hi]; exact hzp
    have hpts'_inj : ∀ i j, i < k + 1 → j < k + 1 → pts' i = pts' j → i = j := by
      intro i j hi hj heq; dsimp only [pts'] at heq
      by_cases hi' : i < k
      · by_cases hj' : j < k
        · rw [ite_eq_left hi', ite_eq_left hj'] at heq; exact hh_inj i j hi' hj' heq
        · rw [ite_eq_left hi', ite_eq_right hj'] at heq; exact absurd ⟨i, hi', heq⟩ hno
      · by_cases hj' : j < k
        · rw [ite_eq_right hi', ite_eq_left hj'] at heq; exact absurd ⟨j, hj', heq.symm⟩ hno
        · omega
    have hvan : ∀ i, i < k + 1 → HasseVanishesTo p k 1 f (pts' i : Int) := by
      intro i hi t ht
      have ht0 : t = 0 := by omega
      subst ht0
      have heval : ∀ w : Int, hasseEvalInt k 0 f w = w ^ k - 1 := by
        intro w; dsimp only [hasseEvalInt]
        rw [sumInt_split_at (by omega : k < k + 1), ite_eq_left (Nat.zero_le k)]
        have h0c : natChoose k 0 = 1 := by cases k <;> rfl
        have hfk : f k = 1 := by dsimp only [f]; rw [ite_eq_left rfl]
        rw [h0c, hfk, Nat.sub_zero]
        have hrest : sumInt (k + 1) (fun j => if j = k then 0 else if 0 ≤ j then ((natChoose j 0 : Nat) : Int) * f j * w ^ (j - 0) else 0) = -1 := by
          rw [sumInt_split_at (by omega : 0 < k + 1), ite_eq_right (by omega : ¬ 0 = k), ite_eq_left (Nat.le_refl 0)]
          have hf0 : f 0 = -1 := by dsimp only [f]; rw [ite_eq_right (by omega), ite_eq_left rfl]
          rw [hf0]
          have hz : sumInt (k + 1) (fun j => if j = 0 then 0 else if j = k then 0 else if 0 ≤ j then ((natChoose j 0 : Nat) : Int) * f j * w ^ (j - 0) else 0) = 0 := by
            rw [sumInt_congr (g := fun _ => (0 : Int)) (fun j _ => by
              by_cases h0' : j = 0; · rw [ite_eq_left h0']
              · rw [ite_eq_right h0']
                by_cases hk' : j = k; · rw [ite_eq_left hk']
                · rw [ite_eq_right hk', ite_eq_left (Nat.zero_le j)]
                  dsimp only [f]; rw [ite_eq_right hk', ite_eq_right h0', Int.mul_zero, Int.zero_mul]), sumInt_const]; simp
          rw [hz]; simp [natChoose]
        rw [hrest]; simp; omega
      rw [heval]
      have hpow1 : ((pts' i : Int) ^ k) % (p : Int) = 1 := by
        dsimp only [pts']
        by_cases hi' : i < k
        · rw [ite_eq_left hi']; exact hH_pow1 i hi'
        · rw [ite_eq_right hi']; exact hzk
      rw [Int.sub_emod, hpow1, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)]; simp
    have hbd := poly_hasse_root_multiplicity_bound hp (k + 1) k 1 f pts' hnz hpts'_lt hpts'_inj hvan
    omega
  -- Step 3: Pigeonhole on coset sizes => EVERY z ∈ [1, p) lies in a UNIQUE coset and 0 lies in NO coset!
  have hcoset_le_k : ∀ j, j < d →
      sumInt p (fun z => if z = 0 then 0 else if inCosetBool (rep j) h p k z then (1 : Int) else 0) ≤ (k : Int) := by
    intro j _
    have hle1 : sumInt p (fun z => if z = 0 then 0 else if inCosetBool (rep j) h p k z then (1 : Int) else 0) ≤
        sumInt p (fun z => sumInt k (fun t => if (rep j * h t) % p = z then (1 : Int) else 0)) := by
      apply sumInt_le_sumInt; intro z _
      by_cases hz0 : z = 0
      · rw [ite_eq_left hz0]; exact sumInt_nonneg (fun _ _ => by split <;> omega)
      · rw [ite_eq_right hz0]
        cases hb : inCosetBool (rep j) h p k z
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact sumInt_nonneg (fun _ _ => by split <;> omega)
        · simp only [↓reduceIte]
          rcases (inCosetBool_iff (rep j) h p k z).mp hb with ⟨t0, ht0, heq⟩
          rw [sumInt_split_at ht0, ite_eq_left heq]
          have hnn : 0 ≤ sumInt k (fun t => if t = t0 then 0 else if (rep j * h t) % p = z then (1 : Int) else 0) :=
            sumInt_nonneg (fun _ _ => by split; exact Int.le_refl 0; split <;> omega)
          omega
    have heq_k : sumInt p (fun z => sumInt k (fun t => if (rep j * h t) % p = z then (1 : Int) else 0)) = (k : Int) := by
      rw [sumInt_comm p k]
      have h1 : ∀ t, t < k → sumInt p (fun z => if (rep j * h t) % p = z then (1 : Int) else 0) = 1 := by
        intro t _
        have hlt : (rep j * h t) % p < p := Nat.mod_lt _ (by omega)
        rw [sumInt_split_at hlt, ite_eq_left rfl]
        have hz : sumInt p (fun z => if z = (rep j * h t) % p then 0 else if (rep j * h t) % p = z then (1 : Int) else 0) = 0 := by
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun z _ => by
            by_cases h' : z = (rep j * h t) % p; · rw [ite_eq_left h']
            · rw [ite_eq_right h', ite_eq_right (fun h'' => h' h''.symm)]), sumInt_const]; simp
        rw [hz, Int.zero_add]
      rw [sumInt_congr h1, sumInt_const, Int.mul_one]
    omega
  have hcover_ge1 : ∀ z, 1 ≤ z → z < p →
      1 ≤ sumInt d (fun j => if inCosetBool (rep j) h p k z then (1 : Int) else 0) := by
    intro z hz1 hzp
    rcases hrep_cover z hz1 hzp with ⟨j0, t0, hj0, ht0, heq⟩
    have hb : inCosetBool (rep j0) h p k z = true := (inCosetBool_iff (rep j0) h p k z).mpr ⟨t0, ht0, heq⟩
    rw [sumInt_split_at hj0, ite_eq_left hb]
    have hnn : 0 ≤ sumInt d (fun j => if j = j0 then 0 else if inCosetBool (rep j) h p k z then (1 : Int) else 0) :=
      sumInt_nonneg (fun _ _ => by split; exact Int.le_refl 0; split <;> omega)
    omega
  have htotal_le : sumInt p (fun z => if z = 0 then 0 else sumInt d (fun j => if inCosetBool (rep j) h p k z then (1 : Int) else 0)) ≤ (p : Int) - 1 := by
    have hrew : sumInt p (fun z => if z = 0 then 0 else sumInt d (fun j => if inCosetBool (rep j) h p k z then (1 : Int) else 0)) =
        sumInt d (fun j => sumInt p (fun z => if z = 0 then 0 else if inCosetBool (rep j) h p k z then (1 : Int) else 0)) := by
      rw [← sumInt_comm p d]
      apply sumInt_congr; intro z _
      by_cases hz0 : z = 0
      · rw [ite_eq_left hz0, sumInt_congr (g := fun _ => (0 : Int)) (fun _ _ => ite_eq_left hz0), sumInt_const]; simp
      · rw [ite_eq_right hz0]; exact sumInt_congr (fun _ _ => (ite_eq_right hz0).symm)
    rw [hrew]
    have hle := sumInt_le_sumInt (n := d) (g := fun _ => (k : Int)) hcoset_le_k
    rw [sumInt_const] at hle
    have hdk_int : (d : Int) * (k : Int) = (p : Int) - 1 := by
      have := congrArg (Nat.cast (R := Int)) hdk; push_cast at this; omega
    omega
  have huniq_coset : ∀ z, 1 ≤ z → z < p →
      sumInt d (fun j => if inCosetBool (rep j) h p k z then (1 : Int) else 0) = 1 := by
    intro z hz1 hzp
    have hge := hcover_ge1 z hz1 hzp
    have hsp := sumInt_split_at hzp (fun z' => if z' = 0 then 0 else sumInt d (fun j => if inCosetBool (rep j) h p k z' then (1 : Int) else 0))
    rw [ite_eq_right (by omega : ¬ z = 0)] at hsp
    have hrest_ge : (p : Int) - 2 ≤ sumInt p (fun z' => if z' = z then 0 else if z' = 0 then 0 else sumInt d (fun j => if inCosetBool (rep j) h p k z' then (1 : Int) else 0)) := by
      have hle : sumInt p (fun z' => if z' = z then 0 else if z' = 0 then (0 : Int) else 1) ≤
          sumInt p (fun z' => if z' = z then 0 else if z' = 0 then 0 else sumInt d (fun j => if inCosetBool (rep j) h p k z' then (1 : Int) else 0)) := by
        apply sumInt_le_sumInt; intro z' hz'
        by_cases h1 : z' = z; · rw [ite_eq_left h1, ite_eq_left h1]; exact Int.le_refl 0
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h0 : z' = 0; · rw [ite_eq_left h0, ite_eq_left h0]; exact Int.le_refl 0
          · rw [ite_eq_right h0, ite_eq_right h0]; exact hcover_ge1 z' (by omega) hz'
      have hcnt : sumInt p (fun z' => if z' = z then 0 else if z' = 0 then (0 : Int) else 1) = (p : Int) - 2 := by
        have hsp1 := sumInt_split_at hzp (fun z' => if z' = 0 then (0 : Int) else 1)
        rw [ite_eq_right (by omega : ¬ z = 0)] at hsp1
        have hsp2 := sumInt_split_at (by omega : 0 < p) (fun _ : Nat => (1 : Int))
        rw [sumInt_const, Int.mul_one] at hsp2
        have hmatch : sumInt p (fun z' => if z' = 0 then (0 : Int) else 1) = (p : Int) - 1 := by omega
        omega
      omega
    omega
  -- Every rep j has rep j % p ≠ 0, hence inCosetBool (rep j) h p k 0 = false!
  have hno_zero : ∀ j, j < d → inCosetBool (rep j) h p k 0 = false := by
    intro j hj
    cases hb : inCosetBool (rep j) h p k 0
    · rfl
    · exfalso
      rcases (inCosetBool_iff (rep j) h p k 0).mp hb with ⟨t0, ht0, hmul0⟩
      have hht0 := hh_range t0 ht0
      have hrep0 : rep j % p = 0 := by
        have h1 : (h t0 * rep j) % p = 0 := by rw [Nat.mul_comm]; exact hmul0
        exact fp_dvd_mul_cancel hp (by rw [Nat.mod_eq_of_lt hht0.2]; omega) h1
      -- Then coset j hits NO z ∈ [1, p), so total count over [1, p) is ≤ (d - 1) * k < p - 1!
      have hzero_j : sumInt p (fun z => if z = 0 then 0 else if inCosetBool (rep j) h p k z then (1 : Int) else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => (0 : Int)) (fun z _ => by
          by_cases hz0 : z = 0; · rw [ite_eq_left hz0]
          · rw [ite_eq_right hz0]
            have hf : inCosetBool (rep j) h p k z = false := by
              cases hb' : inCosetBool (rep j) h p k z; · rfl
              · exfalso
                rcases (inCosetBool_iff (rep j) h p k z).mp hb' with ⟨t1, _, heq1⟩
                rw [Nat.mul_mod, hrep0, Nat.zero_mul, Nat.zero_mod] at heq1; omega
            simp [hf]), sumInt_const]; simp
      have htot_eq : sumInt d (fun j' => sumInt p (fun z => if z = 0 then 0 else if inCosetBool (rep j') h p k z then (1 : Int) else 0)) = (p : Int) - 1 := by
        rw [sumInt_comm d p]
        have h1 : sumInt p (fun z => sumInt d (fun j' => if z = 0 then 0 else if inCosetBool (rep j') h p k z then (1 : Int) else 0)) =
            sumInt p (fun z => if z = 0 then (0 : Int) else 1) := by
          apply sumInt_congr; intro z hz
          by_cases hz0 : z = 0
          · rw [ite_eq_left hz0, sumInt_congr (g := fun _ => (0 : Int)) (fun _ _ => ite_eq_left hz0), sumInt_const]; simp
          · rw [ite_eq_right hz0, sumInt_congr (fun _ _ => ite_eq_right hz0)]; exact huniq_coset z (by omega) hz
        rw [h1]
        have hsp := sumInt_split_at (by omega : 0 < p) (fun _ : Nat => (1 : Int))
        rw [sumInt_const, Int.mul_one] at hsp; omega
      have hspj := sumInt_split_at hj (fun j' => sumInt p (fun z => if z = 0 then 0 else if inCosetBool (rep j') h p k z then (1 : Int) else 0))
      rw [htot_eq, hzero_j, Int.add_zero] at hspj
      have hle := sumInt_le_sumInt (n := d)
        (f := fun j' => if j' = j then 0 else sumInt p (fun z => if z = 0 then 0 else if inCosetBool (rep j') h p k z then (1 : Int) else 0))
        (g := fun j' => if j' = j then (0 : Int) else (k : Int)) (fun j' hj' => by
        by_cases h' : j' = j; · rw [ite_eq_left h', ite_eq_left h']; exact Int.le_refl 0
        · rw [ite_eq_right h', ite_eq_right h']; exact hcoset_le_k j' hj')
      have hsp_k := sumInt_split_at hj (fun _ : Nat => (k : Int))
      rw [sumInt_const] at hsp_k
      have hdk_int : (d : Int) * (k : Int) = (p : Int) - 1 := by
        have := congrArg (Nat.cast (R := Int)) hdk; push_cast at this; omega
      omega
  -- Step 4: Same-coset indicator equals powerResChar p d (z1 * z2^(d-1))!
  have hsame_bridge : ∀ z1 z2, 1 ≤ z1 → z1 < p → 1 ≤ z2 → z2 < p →
      (d : Int) * sumInt d (fun j =>
        (if inCosetBool (rep j) h p k z1 then (1 : Int) else 0) *
        (if inCosetBool (rep j) h p k z2 then 1 else 0)) - 1 =
      powerResChar p d ((z1 : Int) * (z2 : Int) ^ (d - 1)) := by
    intro z1 z2 hz1_1 hz1_p hz2_1 hz2_p
    have hz1_nz : (z1 : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hz2_nz : (z2 : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hprod_nz : ((z1 : Int) * (z2 : Int) ^ (d - 1)) % (p : Int) ≠ 0 :=
      fp_mul_nz hp hz1_nz (fp_pow_nz hp hz2_nz _)
    -- Unique coset j1 for z1 and j2 for z2!
    rcases hrep_cover z1 hz1_1 hz1_p with ⟨j1, t1, hj1, ht1, hrep1⟩
    rcases hrep_cover z2 hz2_1 hz2_p with ⟨j2, t2, hj2, ht2, hrep2⟩
    have hb1 : inCosetBool (rep j1) h p k z1 = true := (inCosetBool_iff _ _ _ _ _).mpr ⟨t1, ht1, hrep1⟩
    have hb2 : inCosetBool (rep j2) h p k z2 = true := (inCosetBool_iff _ _ _ _ _).mpr ⟨t2, ht2, hrep2⟩
    have honly : ∀ (z j0 : Nat), 1 ≤ z → z < p → j0 < d → inCosetBool (rep j0) h p k z = true →
        ∀ j, j < d → j ≠ j0 → inCosetBool (rep j) h p k z = false := by
      intro z j0 hz1' hzp' hj0 hb0 j hj hne
      cases hb' : inCosetBool (rep j) h p k z
      · rfl
      · exfalso
        have hu := huniq_coset z hz1' hzp'
        rw [sumInt_split_at hj0, ite_eq_left hb0] at hu
        have hsp2 := sumInt_split_at hj (fun j' => if j' = j0 then (0 : Int) else if inCosetBool (rep j') h p k z then 1 else 0)
        rw [ite_eq_right hne, ite_eq_left hb'] at hsp2
        have hnn : 0 ≤ sumInt d (fun j' => if j' = j then 0 else if j' = j0 then 0 else if inCosetBool (rep j') h p k z then (1 : Int) else 0) :=
          sumInt_nonneg (fun _ _ => by split; exact Int.le_refl 0; split; exact Int.le_refl 0; split <;> omega)
        omega
    -- Compute the sum over j < d: 1 if j1 = j2, 0 if j1 ≠ j2!
    have hsum_ind : sumInt d (fun j =>
        (if inCosetBool (rep j) h p k z1 then (1 : Int) else 0) *
        (if inCosetBool (rep j) h p k z2 then 1 else 0)) = if j1 = j2 then 1 else 0 := by
      rw [sumInt_split_at hj1, ite_eq_left hb1, Int.one_mul]
      have hrest : sumInt d (fun j => if j = j1 then 0 else
          (if inCosetBool (rep j) h p k z1 then (1 : Int) else 0) *
          (if inCosetBool (rep j) h p k z2 then 1 else 0)) = 0 := by
        rw [sumInt_congr (g := fun _ => (0 : Int)) (fun j hj => by
          by_cases h' : j = j1; · rw [ite_eq_left h']
          · rw [ite_eq_right h', ite_eq_right (by rw [honly z1 j1 hz1_1 hz1_p hj1 hb1 j hj h']; decide), Int.zero_mul]), sumInt_const]; simp
      rw [hrest, Int.zero_add]
      by_cases heq : j1 = j2
      · subst heq; rw [ite_eq_left hb2, ite_eq_left rfl]
      · rw [ite_eq_right (by rw [honly z2 j2 hz2_1 hz2_p hj2 hb2 j1 hj1 heq]; decide), ite_eq_right heq]
    -- Show j1 = j2 ↔ ((z1 * z2^(d-1))^k) % p = 1!
    have hiff_j : j1 = j2 ↔ (((z1 : Int) * (z2 : Int) ^ (d - 1)) ^ k) % (p : Int) = 1 := by
      -- First: ((z1 * z2^(d-1))^k) % p = 1 ↔ (z1^k) % p = (z2^k) % p!
      have hpow_iff : (((z1 : Int) * (z2 : Int) ^ (d - 1)) ^ k) % (p : Int) = 1 ↔
          ((z1 : Int) ^ k) % (p : Int) = ((z2 : Int) ^ k) % (p : Int) := by
        have hmul_z2k : ((((z1 : Int) * (z2 : Int) ^ (d - 1)) ^ k) * ((z2 : Int) ^ k)) % (p : Int) = ((z1 : Int) ^ k) % (p : Int) := by
          rw [Int.mul_pow, Int.mul_assoc, ← Int.mul_pow]
          have hzd : (z2 : Int) ^ (d - 1) * (z2 : Int) = (z2 : Int) ^ d := by
            have hd' : d = (d - 1) + 1 := by omega
            have hgo : ∀ n, n = d - 1 + 1 → (z2 : Int) ^ (d - 1) * (z2 : Int) = (z2 : Int) ^ n := fun n hn => by rw [hn, Int.pow_succ]
            exact hgo d hd'
          rw [hzd, ← Int.pow_mul, hdk, Int.mul_emod, fermat_little_int_nz hp hz2_nz, Int.mul_one, Int.emod_emod]
        constructor
        · intro h1
          rw [Int.mul_emod, h1, Int.one_mul, Int.emod_emod] at hmul_z2k; exact hmul_z2k.symm
        · intro heq
          have hsub0 : (((z2 : Int) ^ k) * ((((z1 : Int) * (z2 : Int) ^ (d - 1)) ^ k) - 1)) % (p : Int) = 0 := by
            rw [Int.mul_sub, Int.mul_one, Int.mul_comm ((z2 : Int) ^ k), Int.sub_emod, hmul_z2k, heq, Int.sub_self, Int.zero_emod]
          have hsubz : ((((z1 : Int) * (z2 : Int) ^ (d - 1)) ^ k) - 1) % (p : Int) = 0 := by
            apply Classical.byContradiction
            intro hne; exact fp_mul_nz hp (fp_pow_nz hp hz2_nz k) hne hsub0
          have hnn := Int.emod_nonneg (((z1 : Int) * (z2 : Int) ^ (d - 1)) ^ k) (by omega : (p : Int) ≠ 0)
          have hlt := Int.emod_lt_of_pos (((z1 : Int) * (z2 : Int) ^ (d - 1)) ^ k) (by omega : 0 < (p : Int))
          rw [Int.sub_emod, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)] at hsubz
          by_cases h1 : (((z1 : Int) * (z2 : Int) ^ (d - 1)) ^ k) % (p : Int) = 1
          · exact h1
          · exfalso
            by_cases h0 : (((z1 : Int) * (z2 : Int) ^ (d - 1)) ^ k) % (p : Int) = 0
            · rw [h0] at hsubz
              rcases Int.dvd_of_emod_eq_zero hsubz with ⟨q, hq⟩
              by_cases hq0 : q = 0; · rw [hq0, Int.mul_zero] at hq; omega
              · by_cases hqp : 1 ≤ q
                · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
                · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
            · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsubz; omega
      rw [hpow_iff]
      constructor
      · intro heq; subst heq
        have hpow_z : ∀ (z j t : Nat), z < p → t < k → (rep j * h t) % p = z →
            ((z : Int) ^ k) % (p : Int) = ((rep j : Int) ^ k) % (p : Int) := by
          intro z j t _ ht hrep
          have hcast : ((rep j * h t % p : Nat) : Int) = (z : Int) := by rw [hrep]
          rw [Int.natCast_emod, Int.natCast_mul] at hcast
          have hpow_mod : ∀ (a : Int) (n : Nat), ((a % (p : Int)) ^ n) % (p : Int) = (a ^ n) % (p : Int) := by
            intro a n; induction n with
            | zero => simp
            | succ r ihr => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihr, Int.emod_emod, ← Int.mul_emod]
          rw [← hcast, hpow_mod, Int.mul_pow, Int.mul_emod, hH_pow1 t ht, Int.mul_one, Int.emod_emod]
        rw [hpow_z z1 j1 t1 hz1_p ht1 hrep1, hpow_z z2 j1 t2 hz2_p ht2 hrep2]
      · intro hzk_eq
        -- Let w = (z1 * inv(z2)) % p ∈ [1, p); then w^k ≡ 1 => w = h t0 => z1 is in coset j2 => j1 = j2!
        rcases (mul_mod_p_bijection hp hz2_1 hz2_p).2.2 1 (by omega) with ⟨z2inv, hz2inv_lt, hz2inv⟩
        let w := (z1 * z2inv) % p
        have hw_lt : w < p := Nat.mod_lt _ (by omega)
        have hw_pos : 1 ≤ w := by
          by_cases h0 : w = 0
          · exfalso
            have hmul0 : (z2 * w) % p = 0 := by rw [h0, Nat.mul_zero, Nat.zero_mod]
            have hmul1 : (z2 * w) % p = z1 := by
              dsimp only [w]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show z2 * (z1 * z2inv) = (z2 * z2inv) * z1 by ac_rfl,
                  Nat.mul_mod, hz2inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hz1_p]
            omega
          · omega
        have hzw : (z2 * w) % p = z1 := by
          dsimp only [w]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show z2 * (z1 * z2inv) = (z2 * z2inv) * z1 by ac_rfl,
              Nat.mul_mod, hz2inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hz1_p]
        have hwk : ((w : Int) ^ k) % (p : Int) = 1 := by
          have h1 : (((z2 : Int) ^ k) * ((w : Int) ^ k)) % (p : Int) = ((z2 : Int) ^ k) % (p : Int) := by
            rw [← Int.mul_pow, ← hzk_eq]
            have hcast : ((z2 * w % p : Nat) : Int) = (z1 : Int) := by rw [hzw]
            rw [Int.natCast_emod, Int.natCast_mul] at hcast
            have hpow_mod : ∀ (a : Int) (n : Nat), ((a % (p : Int)) ^ n) % (p : Int) = (a ^ n) % (p : Int) := by
              intro a n; induction n with
              | zero => simp
              | succ r ihr => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihr, Int.emod_emod, ← Int.mul_emod]
            rw [← hcast, hpow_mod]
          have hsub0 : (((z2 : Int) ^ k) * ((w : Int) ^ k - 1)) % (p : Int) = 0 := by
            rw [Int.mul_sub, Int.mul_one, Int.sub_emod, h1, Int.sub_self, Int.zero_emod]
          have hsubz : ((w : Int) ^ k - 1) % (p : Int) = 0 := by
            apply Classical.byContradiction
            intro hne; exact fp_mul_nz hp (fp_pow_nz hp hz2_nz k) hne hsub0
          have hnn := Int.emod_nonneg ((w : Int) ^ k) (by omega : (p : Int) ≠ 0)
          have hlt := Int.emod_lt_of_pos ((w : Int) ^ k) (by omega : 0 < (p : Int))
          rw [Int.sub_emod, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)] at hsubz
          by_cases h1' : ((w : Int) ^ k) % (p : Int) = 1; · exact h1'
          · exfalso
            by_cases h0' : ((w : Int) ^ k) % (p : Int) = 0
            · rw [h0'] at hsubz
              rcases Int.dvd_of_emod_eq_zero hsubz with ⟨q, hq⟩
              by_cases hq0 : q = 0; · rw [hq0, Int.mul_zero] at hq; omega
              · by_cases hqp : 1 ≤ q
                · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
                · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
            · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsubz; omega
        rcases hpow1_imp_H w hw_pos hw_lt hwk with ⟨t0, ht0, hht0⟩
        rcases hh_mul t2 t0 ht2 ht0 with ⟨t3, ht3, hmul3⟩
        have hz1_in_j2 : inCosetBool (rep j2) h p k z1 = true := by
          apply (inCosetBool_iff _ _ _ _ _).mpr
          refine ⟨t3, ht3, ?_⟩
          calc (rep j2 * h t3) % p
              = (rep j2 * ((h t2 * h t0) % p)) % p := by rw [hmul3]
            _ = (((rep j2 * h t2) % p) * h t0) % p := by
                  rw [Nat.mul_mod (rep j2), Nat.mod_mod, ← Nat.mul_mod (rep j2), ← Nat.mul_assoc,
                      Nat.mul_mod (rep j2 * h t2), ← Nat.mod_mod (rep j2 * h t2), ← Nat.mul_mod ((rep j2 * h t2) % p), Nat.mod_mod]
            _ = (z2 * w) % p := by rw [hrep2, hht0]
            _ = z1 := hzw
        by_cases heq : j1 = j2
        · exact heq
        · exfalso
          have hf := honly z1 j1 hz1_1 hz1_p hj1 hb1 j2 hj2 (fun h' => heq h'.symm)
          rw [hf] at hz1_in_j2; exact Bool.noConfusion hz1_in_j2
    rw [hsum_ind]
    dsimp only [powerResChar]
    rw [ite_eq_right hprod_nz, hk_eq]
    by_cases heq : j1 = j2
    · rw [ite_eq_left heq, ite_eq_left (hiff_j.mp heq), Int.mul_one]
    · rw [ite_eq_right heq, ite_eq_right (fun h1 => heq (hiff_j.mpr h1)), Int.mul_zero]; omega
  -- Step 5: ∑_{z < p} powerResChar p d z = 0!
  have hsum_zero : sumInt p (fun z => powerResChar p d (z : Int)) = 0 := by
    have hsplit_z : sumInt p (fun z => powerResChar p d (z : Int)) =
        sumInt p (fun z => if z = 0 then (0 : Int) else
          (d : Int) * (if ((z : Int) ^ k) % (p : Int) = 1 then 1 else 0) - 1) := by
      apply sumInt_congr; intro z hz
      by_cases hz0 : z = 0
      · subst hz0; rw [ite_eq_left rfl]; simp [powerResChar]
      · rw [ite_eq_right hz0]
        dsimp only [powerResChar]
        have hnz : (z : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        rw [ite_eq_right hnz, hk_eq]
        split <;> omega
    rw [hsplit_z]
    -- Count how many z ∈ [1, p) have z^k ≡ 1 (mod p): exactly k (the elements h 0, ..., h (k - 1))!
    have hcnt_H : sumInt p (fun z => if z = 0 then (0 : Int) else if ((z : Int) ^ k) % (p : Int) = 1 then 1 else 0) = (k : Int) := by
      have heq_sum : sumInt p (fun z => if z = 0 then (0 : Int) else if ((z : Int) ^ k) % (p : Int) = 1 then 1 else 0) =
          sumInt p (fun z => sumInt k (fun i => if h i = z then (1 : Int) else 0)) := by
        apply sumInt_congr; intro z hz
        by_cases hz0 : z = 0
        · subst hz0; rw [ite_eq_left rfl]
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i hi => ite_eq_right (by have := (hh_range i hi).1; omega)), sumInt_const]; simp
        · rw [ite_eq_right hz0]
          by_cases hzk : ((z : Int) ^ k) % (p : Int) = 1
          · rw [ite_eq_left hzk]
            rcases hpow1_imp_H z (by omega) hz hzk with ⟨i0, hi0, hi0_eq⟩
            rw [sumInt_split_at hi0, ite_eq_left hi0_eq]
            have hrest : sumInt k (fun i => if i = i0 then 0 else if h i = z then (1 : Int) else 0) = 0 := by
              rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i hi => by
                by_cases h' : i = i0; · rw [ite_eq_left h']
                · rw [ite_eq_right h', ite_eq_right (fun h'' => h' (hh_inj i i0 hi hi0 (h''.trans hi0_eq.symm)))]), sumInt_const]; simp
            rw [hrest, Int.zero_add]
          · rw [ite_eq_right hzk]
            rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i hi =>
              ite_eq_right (fun h'' => hzk (by rw [← h'']; exact hH_pow1 i hi))), sumInt_const]; simp
      rw [heq_sum, sumInt_comm p k]
      have h1 : ∀ i, i < k → sumInt p (fun z => if h i = z then (1 : Int) else 0) = 1 := by
        intro i hi
        have hlt := (hh_range i hi).2
        rw [sumInt_split_at hlt, ite_eq_left rfl]
        have hz : sumInt p (fun z => if z = h i then 0 else if h i = z then (1 : Int) else 0) = 0 := by
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun z _ => by
            by_cases h' : z = h i; · rw [ite_eq_left h']
            · rw [ite_eq_right h', ite_eq_right (fun h'' => h' h''.symm)]), sumInt_const]; simp
        rw [hz, Int.zero_add]
      rw [sumInt_congr h1, sumInt_const, Int.mul_one]
    have hsplit2 : sumInt p (fun z => if z = 0 then (0 : Int) else (d : Int) * (if ((z : Int) ^ k) % (p : Int) = 1 then 1 else 0) - 1) =
        (d : Int) * sumInt p (fun z => if z = 0 then (0 : Int) else if ((z : Int) ^ k) % (p : Int) = 1 then 1 else 0) -
        sumInt p (fun z => if z = 0 then (0 : Int) else 1) := by
      rw [← sumInt_mul_left, ← sumInt_sub]
      apply sumInt_congr; intro z _
      by_cases hz0 : z = 0
      · rw [ite_eq_left hz0, ite_eq_left hz0, ite_eq_left hz0, Int.mul_zero]; omega
      · rw [ite_eq_right hz0, ite_eq_right hz0, ite_eq_right hz0]
    rw [hsplit2, hcnt_H]
    have hcnt_nz : sumInt p (fun z => if z = 0 then (0 : Int) else 1) = (p : Int) - 1 := by
      have hsp := sumInt_split_at (by omega : 0 < p) (fun _ : Nat => (1 : Int))
      rw [sumInt_const, Int.mul_one] at hsp; omega
    rw [hcnt_nz]
    have hdk_int : (d : Int) * (k : Int) = (p : Int) - 1 := by
      have := congrArg (Nat.cast (R := Int)) hdk; push_cast at this; omega
    omega
  exact ⟨huniq_coset, hno_zero, hsame_bridge, hsum_zero⟩

/-- **Möbius `2d → 2d - 1` Reduction & Prime-Index Stepanov–Weil Quartic Sum Bound**:
For ANY prime `p`, ANY prime `d ∣ p - 1` with `p ≥ (2 * d² * (d * (2 * d - 1) + 2))²`,
and ANY `b₁, b₂, b₃, b₄ ∈ [0, p)` with `b₁ ≠ b₂`, `b₁ ≠ b₃`, `b₁ ≠ b₄`:
  **`∑_{y < p} δ(y + b₁, y + b₂) * δ(y + b₃, y + b₄) ≤ 7 * d⁵ * (Nat.sqrt p + 1)`**! -/
private theorem weil_prime_index_quartic_sum_bound {p d b1 b2 b3 b4 : Nat}
    (hp : IsPrime p) (hd : IsPrime d) (hd_dvd : d ∣ p - 1)
    (hp_large : (2 * (d * d * (d * (2 * d - 1) + 2))) * (2 * (d * d * (d * (2 * d - 1) + 2))) ≤ p)
    (hb1 : b1 < p) (hb2 : b2 < p) (hb3 : b3 < p) (hb4 : b4 < p)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h14 : b1 ≠ b4) :
    sumInt p (fun y =>
      powerResChar p d (((y : Int) + b1) * ((y : Int) + b2) ^ (d - 1)) *
      powerResChar p d (((y : Int) + b3) * ((y : Int) + b4) ^ (d - 1))) ≤
      7 * (d : Int) * d * d * d * d * (Nat.sqrt p + 1) := by
  have hp2 := hp.1
  have hd2 := hd.1
  let s := 2 * d - 1
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hcop : Nat.gcd d s = 1 := by
    let g := Nat.gcd d s
    have hgd : g ∣ d := Nat.gcd_dvd_left d s
    have hgs : g ∣ s := Nat.gcd_dvd_right d s
    have hg2d : g ∣ 2 * d := Nat.dvd_trans hgd (Nat.dvd_mul_left d 2)
    have hg1 : g ∣ 1 := by
      have hsub : 2 * d - s = 1 := by dsimp only [s]; omega
      rw [← hsub]; exact Nat.dvd_sub hg2d hgs
    have := Nat.le_of_dvd (by decide) hg1
    have hpos : 0 < g := Nat.gcd_pos_of_pos_left s (by omega)
    omega
  let c2 : Nat := (b2 + (p - b1)) % p
  let c3 : Nat := (b3 + (p - b1)) % p
  let c4 : Nat := (b4 + (p - b1)) % p
  have hc_pos : ∀ (b : Nat), b < p → b1 ≠ b → 1 ≤ (b + (p - b1)) % p := by
    intro b hb hne
    by_cases h0 : (b + (p - b1)) % p = 0
    · exfalso; rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
      by_cases hq0 : q = 0; · rw [hq0, Nat.mul_zero] at hq; omega
      · by_cases hq1 : q = 1; · rw [hq1, Nat.mul_one] at hq; omega
        · have : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega); omega
    · omega
  have hc2_pos : 1 ≤ c2 := hc_pos b2 hb2 h12
  have hc3_pos : 1 ≤ c3 := hc_pos b3 hb3 h13
  have hc4_pos : 1 ≤ c4 := hc_pos b4 hb4 h14
  have hc2_lt : c2 < p := Nat.mod_lt _ (by omega)
  have hc3_lt : c3 < p := Nat.mod_lt _ (by omega)
  have hc4_lt : c4 < p := Nat.mod_lt _ (by omega)
  -- Linear polynomials L_c(t) = 1 + c * t
  let linPoly : Nat → Nat → Int := fun c i => if i = 0 then 1 else if i = 1 then (c : Int) else 0
  have hlin_deg : ∀ c i, 1 < i → linPoly c i = 0 := by
    intro c i hi; dsimp only [linPoly]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hlin_eval : ∀ c (t : Int), polyEvalInt 1 (linPoly c) t = 1 + (c : Int) * t := by
    intro c t; dsimp only [polyEvalInt, linPoly]; simp [sumInt, Int.pow_one]
  have hlin_lead : ∀ c, linPoly c 1 = (c : Int) := fun c => by dsimp only [linPoly]; simp
  -- For each a0 < d - 1 (a = a0 + 1 ∈ [1, d - 1]), build h_a(t) = (1+c2*t)^(d-1) * (1+c3*t)^a * (1+c4*t)^(d-a)
  let hpoly : Nat → Nat → Int := fun a0 =>
    polyMul (polyMul (polyPow (linPoly c2) (d - 1)) (polyPow (linPoly c3) (a0 + 1)))
            (polyPow (linPoly c4) (d - (a0 + 1)))
  have hdeg_sum : ∀ a0, a0 < d - 1 → ((d - 1) * 1 + (a0 + 1) * 1) + (d - (a0 + 1)) * 1 = s := by
    intro a0 ha0; dsimp only [s]; omega
  have hh_deg : ∀ a0, a0 < d - 1 → ∀ i, s < i → hpoly a0 i = 0 := by
    intro a0 ha0 i hi
    have h1 := polyPow_zero_above (hlin_deg c2) (d - 1)
    have h2 := polyPow_zero_above (hlin_deg c3) (a0 + 1)
    have h3 := polyPow_zero_above (hlin_deg c4) (d - (a0 + 1))
    have h12' := polyMul_zero_above h1 h2
    exact polyMul_zero_above h12' h3 i (by rw [hdeg_sum a0 ha0]; exact hi)
  have hh_lead : ∀ a0, a0 < d - 1 → hpoly a0 s % (p : Int) ≠ 0 := by
    intro a0 ha0
    have h1 := polyPow_zero_above (hlin_deg c2) (d - 1)
    have h2 := polyPow_zero_above (hlin_deg c3) (a0 + 1)
    have h3 := polyPow_zero_above (hlin_deg c4) (d - (a0 + 1))
    have h12' := polyMul_zero_above h1 h2
    rw [← hdeg_sum a0 ha0]
    dsimp only [hpoly]
    rw [polyMul_lead h12' h3, polyMul_lead h1 h2,
        polyPow_lead (hlin_deg c2), polyPow_lead (hlin_deg c3), polyPow_lead (hlin_deg c4),
        hlin_lead c2, hlin_lead c3, hlin_lead c4]
    have hc2_nz : (c2 : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hc3_nz : (c3 : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hc4_nz : (c4 : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    exact fp_mul_nz hp (fp_mul_nz hp (fp_pow_nz hp hc2_nz _) (fp_pow_nz hp hc3_nz _)) (fp_pow_nz hp hc4_nz _)
  have hh_eval : ∀ a0, a0 < d - 1 → ∀ t : Int,
      polyEvalInt s (hpoly a0) t =
        (1 + (c2 : Int) * t) ^ (d - 1) * (1 + (c3 : Int) * t) ^ (a0 + 1) * (1 + (c4 : Int) * t) ^ (d - (a0 + 1)) := by
    intro a0 ha0 t
    have h1 := polyPow_zero_above (hlin_deg c2) (d - 1)
    have h2 := polyPow_zero_above (hlin_deg c3) (a0 + 1)
    have h3 := polyPow_zero_above (hlin_deg c4) (d - (a0 + 1))
    have h12' := polyMul_zero_above h1 h2
    rw [← hdeg_sum a0 ha0]
    dsimp only [hpoly]
    rw [polyEvalInt_mul h12' h3, polyEvalInt_mul h1 h2,
        polyEvalInt_pow (hlin_deg c2), polyEvalInt_pow (hlin_deg c3), polyEvalInt_pow (hlin_deg c4),
        hlin_eval c2, hlin_eval c3, hlin_eval c4]
  -- Step 1: Exact Möbius + Orthogonality identity!
  have hmobius : sumInt p (fun y =>
      powerResChar p d (((y : Int) + b1) * ((y : Int) + b2) ^ (d - 1)) *
      powerResChar p d (((y : Int) + b3) * ((y : Int) + b4) ^ (d - 1))) =
      sumInt (d - 1) (fun a0 => sumInt p (fun t =>
        if t = 0 then 0 else powerResChar p d (polyEvalInt s (hpoly a0) (t : Int)))) := by
    -- Shift w = (y + b1) % p first!
    have hshift : sumInt p (fun y =>
        powerResChar p d (((y : Int) + b1) * ((y : Int) + b2) ^ (d - 1)) *
        powerResChar p d (((y : Int) + b3) * ((y : Int) + b4) ^ (d - 1))) =
        sumInt p (fun w =>
          powerResChar p d ((w : Int) * ((w : Int) + c2) ^ (d - 1)) *
          powerResChar p d (((w : Int) + c3) * ((w : Int) + c4) ^ (d - 1))) := by
      rcases add_mod_p_bijection p b1 (by omega) with ⟨a1, a2, a3⟩
      rw [← sumInt_bijection (fun w =>
        powerResChar p d ((w : Int) * ((w : Int) + c2) ^ (d - 1)) *
        powerResChar p d (((w : Int) + c3) * ((w : Int) + c4) ^ (d - 1))) a1 a2 a3]
      apply sumInt_congr; intro y _
      have h1 : (((y + b1) % p : Nat) : Int) % (p : Int) = ((y : Int) + b1) % (p : Int) := by
        rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl
      have hc_mod : ∀ (b : Nat), b < p →
          ((((y + b1) % p : Nat) : Int) + (((b + (p - b1)) % p : Nat) : Int)) % (p : Int) = ((y : Int) + b) % (p : Int) := by
        intro b _
        rw [Int.add_emod, h1, Int.natCast_emod, Int.emod_emod]
        have hsub : ((b + (p - b1) : Nat) : Int) = ((b : Int) - b1) + 1 * (p : Int) := by omega
        rw [hsub, Int.add_mul_emod_self_right, ← Int.add_emod]; congr 1; omega
      have hpow_congr : ∀ (x1 x2 : Int) (n : Nat), x1 % (p : Int) = x2 % (p : Int) → (x1 ^ n) % (p : Int) = (x2 ^ n) % (p : Int) := by
        intro x1 x2 n hx; induction n with
        | zero => simp
        | succ r ihr => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihr, hx, ← Int.mul_emod]
      have hA : powerResChar p d (((y : Int) + b1) * ((y : Int) + b2) ^ (d - 1)) =
          powerResChar p d ((((y + b1) % p : Nat) : Int) * ((((y + b1) % p : Nat) : Int) + c2) ^ (d - 1)) := by
        rw [← powerResChar_mod p d (((y : Int) + b1) * _), ← powerResChar_mod p d ((((y + b1) % p : Nat) : Int) * _)]
        congr 1; rw [Int.mul_emod (((y + b1) % p : Nat) : Int), h1, hpow_congr _ _ (d - 1) (hc_mod b2 hb2), ← Int.mul_emod]
      have hB : powerResChar p d (((y : Int) + b3) * ((y : Int) + b4) ^ (d - 1)) =
          powerResChar p d (((((y + b1) % p : Nat) : Int) + c3) * ((((y + b1) % p : Nat) : Int) + c4) ^ (d - 1)) := by
        rw [← powerResChar_mod p d (((y : Int) + b3) * _), ← powerResChar_mod p d (((((y + b1) % p : Nat) : Int) + c3) * _)]
        congr 1; rw [Int.mul_emod ((((y + b1) % p : Nat) : Int) + c3), hc_mod b3 hb3, hpow_congr _ _ (d - 1) (hc_mod b4 hb4), ← Int.mul_emod]
      rw [hA, hB]
    rw [hshift]
    -- Build modular inverse bijection invMap on [0, p)!
    have hinv_ex : ∀ w, 1 ≤ w → w < p → ∃ t, t < p ∧ (w * t) % p = 1 :=
      fun w hw1 hwp => (mul_mod_p_bijection hp hw1 hwp).2.2 1 (by omega)
    let invMap : Nat → Nat := fun w => if h : 1 ≤ w ∧ w < p then (hinv_ex w h.1 h.2).choose else 0
    have hinv_spec : ∀ w, 1 ≤ w → w < p → invMap w < p ∧ (w * invMap w) % p = 1 := by
      intro w h1 h2; dsimp only [invMap]; rw [dite_eq_left ⟨h1, h2⟩]; exact (hinv_ex w h1 h2).choose_spec
    have hinv_pos : ∀ w, 1 ≤ w → w < p → 1 ≤ invMap w := by
      intro w h1 h2; have hs' := (hinv_spec w h1 h2).2
      by_cases h0 : invMap w = 0; · rw [h0, Nat.mul_zero, Nat.zero_mod] at hs'; omega
      · omega
    have hinv_bij : (∀ w, w < p → invMap w < p) ∧
        (∀ w1 w2, w1 < p → w2 < p → invMap w1 = invMap w2 → w1 = w2) ∧
        (∀ t, t < p → ∃ w, w < p ∧ invMap w = t) := by
      refine ⟨?_, ?_, ?_⟩
      · intro w hw; by_cases h0 : w = 0; · subst h0; dsimp only [invMap]; simp; omega
        · exact (hinv_spec w (by omega) hw).1
      · intro w1 w2 h1 h2 heq
        by_cases z1 : w1 = 0
        · subst z1; by_cases z2 : w2 = 0; · exact z2.symm
          · have hpos := hinv_pos w2 (by omega) h2; have hz0 : invMap 0 = 0 := by dsimp only [invMap]; simp
            rw [hz0] at heq; omega
        · by_cases z2 : w2 = 0
          · subst z2; have hpos := hinv_pos w1 (by omega) h1; have hz0 : invMap 0 = 0 := by dsimp only [invMap]; simp
            rw [hz0] at heq; omega
          · have s1 := (hinv_spec w1 (by omega) h1).2; have s2 := (hinv_spec w2 (by omega) h2).2
            rw [heq] at s1
            exact (mul_mod_p_bijection hp (hinv_pos w2 (by omega) h2) (hinv_spec w2 (by omega) h2).1).2.1 w1 w2 h1 h2
              (by rw [Nat.mul_comm _ w1, Nat.mul_comm _ w2, s1, s2])
      · intro t ht; by_cases zt : t = 0; · subst zt; refine ⟨0, by omega, ?_⟩; dsimp only [invMap]; simp
        · refine ⟨invMap t, (hinv_spec t (by omega) ht).1, ?_⟩
          have hs1' := hinv_spec t (by omega) ht; have hpos := hinv_pos t (by omega) ht
          have hs2 := hinv_spec (invMap t) hpos hs1'.1
          exact (mul_mod_p_bijection hp hpos hs1'.1).2.1 (invMap (invMap t)) t hs2.1 ht (by rw [hs2.2, Nat.mul_comm, hs1'.2])
    -- Pointwise identity for every w < p!
    have hpt_w : ∀ w, w < p →
        powerResChar p d ((w : Int) * ((w : Int) + c2) ^ (d - 1)) *
        powerResChar p d (((w : Int) + c3) * ((w : Int) + c4) ^ (d - 1)) =
        sumInt (d - 1) (fun a0 => if w = 0 then 0 else powerResChar p d (polyEvalInt s (hpoly a0) (invMap w : Int))) := by
      intro w hw
      by_cases hw0 : w = 0
      · subst hw0
        have hL0 : powerResChar p d (((0 : Nat) : Int) * (((0 : Nat) : Int) + c2) ^ (d - 1)) = 0 := by
          simp [powerResChar]
        rw [hL0, Int.zero_mul, sumInt_congr (g := fun _ => (0 : Int)) (fun _ _ => ite_eq_left rfl), sumInt_const]; simp
      · have hs' := hinv_spec w (by omega) hw
        have hinv_int : ((w : Int) * (invMap w : Int)) % (p : Int) = 1 := by
          have : ((w * invMap w % p : Nat) : Int) = 1 := by rw [hs'.2]; rfl
          rw [Int.natCast_emod, Int.natCast_mul] at this; exact this
        have hlin_c : ∀ c : Nat, ((w : Int) * (1 + (c : Int) * (invMap w : Int))) % (p : Int) = ((w : Int) + c) % (p : Int) := by
          intro c
          have heq : (w : Int) * (1 + (c : Int) * (invMap w : Int)) = (w : Int) + (c : Int) * ((w : Int) * (invMap w : Int)) := by
            rw [Int.mul_add, Int.mul_one]; congr 1; ac_rfl
          rw [heq, Int.add_emod, Int.mul_emod (c : Int), hinv_int, Int.mul_one, Int.emod_emod, ← Int.add_emod]
        have hw_nz : (w : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        by_cases hc2_0 : ((w : Int) + c2) % (p : Int) = 0
        · have hL0 : powerResChar p d ((w : Int) * ((w : Int) + c2) ^ (d - 1)) = 0 := by
            dsimp only [powerResChar]
            have h0 : ((w : Int) * ((w : Int) + c2) ^ (d - 1)) % (p : Int) = 0 := by
              have hd1' : d - 1 = (d - 2) + 1 := by omega
              rw [hd1', Int.pow_succ, Int.mul_emod, Int.mul_emod _ ((w : Int) + c2), hc2_0, Int.mul_zero, Int.zero_emod, Int.mul_zero, Int.zero_emod]
            rw [ite_eq_left h0]
          rw [hL0, Int.zero_mul]
          have h1c2_0 : (1 + (c2 : Int) * (invMap w : Int)) % (p : Int) = 0 := by
            apply Classical.byContradiction; intro hne
            have := fp_mul_nz hp hw_nz hne; rw [hlin_c c2] at this; exact this hc2_0
          symm
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun a0 ha0 => by
            rw [ite_eq_right hw0, hh_eval a0 ha0]; dsimp only [powerResChar]
            have h0 : (((1 + (c2 : Int) * (invMap w : Int)) ^ (d - 1) * (1 + (c3 : Int) * (invMap w : Int)) ^ (a0 + 1) *
                (1 + (c4 : Int) * (invMap w : Int)) ^ (d - (a0 + 1)))) % (p : Int) = 0 := by
              have hd1' : d - 1 = (d - 2) + 1 := by omega
              rw [hd1', Int.pow_succ, Int.mul_emod _ ((1 + (c4 : Int) * _) ^ _), Int.mul_emod _ ((1 + (c3 : Int) * _) ^ _),
                  Int.mul_emod _ (1 + (c2 : Int) * _), h1c2_0, Int.mul_zero, Int.zero_emod, Int.zero_mul, Int.zero_emod, Int.zero_mul, Int.zero_emod]
            rw [ite_eq_left h0]), sumInt_const]; simp
        · by_cases hc3_0 : ((w : Int) + c3) % (p : Int) = 0
          · have hR0 : powerResChar p d (((w : Int) + c3) * ((w : Int) + c4) ^ (d - 1)) = 0 := by
              dsimp only [powerResChar]
              rw [ite_eq_left (by rw [Int.mul_emod, hc3_0, Int.zero_mul, Int.zero_emod])]
            rw [hR0, Int.mul_zero]
            have h1c3_0 : (1 + (c3 : Int) * (invMap w : Int)) % (p : Int) = 0 := by
              apply Classical.byContradiction; intro hne
              have := fp_mul_nz hp hw_nz hne; rw [hlin_c c3] at this; exact this hc3_0
            symm
            rw [sumInt_congr (g := fun _ => (0 : Int)) (fun a0 ha0 => by
              rw [ite_eq_right hw0, hh_eval a0 ha0]; dsimp only [powerResChar]
              have h0 : (((1 + (c2 : Int) * (invMap w : Int)) ^ (d - 1) * (1 + (c3 : Int) * (invMap w : Int)) ^ (a0 + 1) *
                  (1 + (c4 : Int) * (invMap w : Int)) ^ (d - (a0 + 1)))) % (p : Int) = 0 := by
                rw [Int.pow_succ _ a0, Int.mul_emod _ ((1 + (c4 : Int) * _) ^ _), Int.mul_emod ((1 + (c2 : Int) * _) ^ _),
                    Int.mul_emod _ (1 + (c3 : Int) * _), h1c3_0, Int.mul_zero, Int.zero_emod, Int.mul_zero, Int.zero_emod, Int.zero_mul, Int.zero_emod]
              rw [ite_eq_left h0]), sumInt_const]; simp
          · by_cases hc4_0 : ((w : Int) + c4) % (p : Int) = 0
            · have hR0 : powerResChar p d (((w : Int) + c3) * ((w : Int) + c4) ^ (d - 1)) = 0 := by
                dsimp only [powerResChar]
                have h0 : (((w : Int) + c3) * ((w : Int) + c4) ^ (d - 1)) % (p : Int) = 0 := by
                  have hd1' : d - 1 = (d - 2) + 1 := by omega
                  rw [hd1', Int.pow_succ, Int.mul_emod, Int.mul_emod _ ((w : Int) + c4), hc4_0, Int.mul_zero, Int.zero_emod, Int.mul_zero, Int.zero_emod]
                rw [ite_eq_left h0]
              rw [hR0, Int.mul_zero]
              have h1c4_0 : (1 + (c4 : Int) * (invMap w : Int)) % (p : Int) = 0 := by
                apply Classical.byContradiction; intro hne
                have := fp_mul_nz hp hw_nz hne; rw [hlin_c c4] at this; exact this hc4_0
              symm
              rw [sumInt_congr (g := fun _ => (0 : Int)) (fun a0 ha0 => by
                rw [ite_eq_right hw0, hh_eval a0 ha0]; dsimp only [powerResChar]
                have h0 : (((1 + (c2 : Int) * (invMap w : Int)) ^ (d - 1) * (1 + (c3 : Int) * (invMap w : Int)) ^ (a0 + 1) *
                    (1 + (c4 : Int) * (invMap w : Int)) ^ (d - (a0 + 1)))) % (p : Int) = 0 := by
                  have hd1' : d - (a0 + 1) = (d - (a0 + 1) - 1) + 1 := by omega
                  rw [hd1', Int.pow_succ (1 + (c4 : Int) * (invMap w : Int)), Int.mul_emod _ (_ * _), Int.mul_emod _ (1 + (c4 : Int) * _), h1c4_0, Int.mul_zero, Int.zero_emod, Int.mul_zero, Int.zero_emod]
                rw [ite_eq_left h0]), sumInt_const]; simp
            · -- All four factors nonzero: apply prime_index_orthogonality_identity + factor out w^(2d) * (w+c4)^(a0*d)!
              have hu_nz : ((w : Int) * ((w : Int) + c2) ^ (d - 1)) % (p : Int) ≠ 0 :=
                fp_mul_nz hp hw_nz (fp_pow_nz hp hc2_0 _)
              have hv_nz : (((w : Int) + c3) * ((w : Int) + c4) ^ (d - 1)) % (p : Int) ≠ 0 :=
                fp_mul_nz hp hc3_0 (fp_pow_nz hp hc4_0 _)
              rw [prime_index_orthogonality_identity hp hd hd_dvd hu_nz hv_nz]
              apply sumInt_congr; intro a0 ha0
              rw [ite_eq_right hw0, hh_eval a0 ha0]
              -- Show powerResChar p d (u * v^(a0+1)) = powerResChar p d (h_a(invMap w))!
              -- Multiply h_a(invMap w) by (w^2 * (w + c4)^a0)^d!
              have hW_nz : (((w : Int) * (w : Int)) * ((w : Int) + c4) ^ a0) % (p : Int) ≠ 0 :=
                fp_mul_nz hp (fp_mul_nz hp hw_nz hw_nz) (fp_pow_nz hp hc4_0 a0)
              symm; rw [← powerResChar_mul_pow_d hp hd_dvd _ _ hW_nz]; symm
              rw [← powerResChar_mod p d (((w : Int) * ((w : Int) + c2) ^ (d - 1)) * _),
                  ← powerResChar_mod p d (_ * (((w : Int) * (w : Int)) * ((w : Int) + c4) ^ a0) ^ d)]
              congr 1
              -- Verify congruence mod p!
              have hpow_congr : ∀ (x1 x2 : Int) (n : Nat), x1 % (p : Int) = x2 % (p : Int) → (x1 ^ n) % (p : Int) = (x2 ^ n) % (p : Int) := by
                intro x1 x2 n hx; induction n with
                | zero => simp
                | succ r ihr => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihr, hx, ← Int.mul_emod]
              have hW_exp : (((w : Int) * (w : Int)) * ((w : Int) + c4) ^ a0) ^ d =
                  (w : Int) * ((w : Int) ^ (d - 1)) * ((w : Int) ^ (a0 + 1)) * ((w : Int) ^ (d - (a0 + 1))) *
                  (((w : Int) + c4) ^ (a0 * d)) := by
                rw [Int.mul_pow, ← Int.pow_mul]
                have hw2d : ((w : Int) * (w : Int)) ^ d =
                    (w : Int) * ((w : Int) ^ (d - 1)) * ((w : Int) ^ (a0 + 1)) * ((w : Int) ^ (d - (a0 + 1))) := by
                  rw [Int.mul_pow, ← Int.pow_add (w : Int) d d]
                  have h1 : (w : Int) * (w : Int) ^ (d - 1) = (w : Int) ^ d := by
                    have hd' : d = (d - 1) + 1 := by omega
                    have hgo : ∀ n, n = d - 1 + 1 → (w : Int) * (w : Int) ^ (d - 1) = (w : Int) ^ n := fun n hn => by rw [hn, Int.pow_succ]; ac_rfl
                    exact hgo d hd'
                  rw [h1, Int.mul_assoc, ← Int.pow_add (w : Int) (a0 + 1), show (a0 + 1) + (d - (a0 + 1)) = d by omega, ← Int.pow_add]
                rw [hw2d]
              rw [hW_exp]
              -- Rearrange RHS into w * (w*(1+c2*t))^(d-1) * (w*(1+c3*t))^(a0+1) * (w*(1+c4*t))^(d-(a0+1)) * (w+c4)^(a0*d)!
              have hrearr :
                  (1 + (c2 : Int) * (invMap w : Int)) ^ (d - 1) * (1 + (c3 : Int) * (invMap w : Int)) ^ (a0 + 1) *
                  (1 + (c4 : Int) * (invMap w : Int)) ^ (d - (a0 + 1)) *
                  ((w : Int) * (w : Int) ^ (d - 1) * (w : Int) ^ (a0 + 1) * (w : Int) ^ (d - (a0 + 1)) * ((w : Int) + c4) ^ (a0 * d)) =
                  (w : Int) * ((w : Int) * (1 + (c2 : Int) * (invMap w : Int))) ^ (d - 1) *
                  (((w : Int) * (1 + (c3 : Int) * (invMap w : Int))) ^ (a0 + 1) *
                   (((w : Int) * (1 + (c4 : Int) * (invMap w : Int))) ^ (d - (a0 + 1)) * ((w : Int) + c4) ^ (a0 * d))) := by
                rw [Int.mul_pow, Int.mul_pow, Int.mul_pow]; ac_rfl
              rw [hrearr]
              have hL_rew : ((w : Int) * ((w : Int) + c2) ^ (d - 1)) * (((w : Int) + c3) * ((w : Int) + c4) ^ (d - 1)) ^ (a0 + 1) =
                  (w : Int) * ((w : Int) + c2) ^ (d - 1) *
                  (((w : Int) + c3) ^ (a0 + 1) * (((w : Int) + c4) ^ (d - (a0 + 1)) * ((w : Int) + c4) ^ (a0 * d))) := by
                rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_add]
                have hexp : (d - 1) * (a0 + 1) = (d - (a0 + 1)) + a0 * d := by
                  have h1 : (d - 1) * (a0 + 1) + (a0 + 1) = d * (a0 + 1) := by
                    calc (d - 1) * (a0 + 1) + (a0 + 1) = (d - 1) * (a0 + 1) + 1 * (a0 + 1) := by rw [Nat.one_mul]
                      _ = (d - 1 + 1) * (a0 + 1) := (Nat.add_mul _ _ _).symm
                      _ = d * (a0 + 1) := by congr 1; omega
                  have h2 : d * (a0 + 1) = a0 * d + d := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d a0]
                  omega
                rw [hexp]
              rw [hL_rew]
              rw [Int.mul_emod ((w : Int) * _), Int.mul_emod ((w : Int) * _),
                  Int.mul_emod (w : Int) (((w : Int) * (1 + (c2 : Int) * _)) ^ _),
                  hpow_congr _ _ (d - 1) (hlin_c c2), ← Int.mul_emod (w : Int),
                  Int.mul_emod (((w : Int) * (1 + (c3 : Int) * _)) ^ _),
                  hpow_congr _ _ (a0 + 1) (hlin_c c3),
                  Int.mul_emod (((w : Int) * (1 + (c4 : Int) * _)) ^ _),
                  hpow_congr _ _ (d - (a0 + 1)) (hlin_c c4),
                  ← Int.mul_emod (((w : Int) + c4) ^ _), ← Int.mul_emod (((w : Int) + c3) ^ _),
                  ← Int.mul_emod ((w : Int) * _)]
    rw [sumInt_congr hpt_w, sumInt_comm p (d - 1)]
    apply sumInt_congr; intro a0 _
    rw [← sumInt_bijection (fun t => if t = 0 then 0 else powerResChar p d (polyEvalInt s (hpoly a0) (t : Int)))
          hinv_bij.1 hinv_bij.2.1 hinv_bij.2.2]
    apply sumInt_congr; intro w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [invMap]
    · rw [ite_eq_right hw0, ite_eq_right (by have := hinv_pos w (by omega) hw; omega)]
  rw [hmobius]
  -- Step 2: Bound each a0 < d - 1 by 7 * d^4 * (Nat.sqrt p + 1) via stepanov_weil_general_index_bound!
  have ha0_bd : ∀ a0, a0 < d - 1 →
      sumInt p (fun t => if t = 0 then 0 else powerResChar p d (polyEvalInt s (hpoly a0) (t : Int))) ≤
      7 * (d : Int) * d * d * d * (Nat.sqrt p + 1) := by
    intro a0 ha0
    let P1 : Nat → Bool := fun t => decide (powerResChar p d (polyEvalInt s (hpoly a0) (t : Int)) = (d : Int) - 1)
    let P0 : Nat → Bool := fun t => decide (polyEvalInt s (hpoly a0) (t : Int) % (p : Int) = 0)
    rcases extract_bool_points p P1 with ⟨N1, pts1, hN1_cnt, hN1_lt, hN1_inj, hN1_P⟩
    rcases extract_bool_points p P0 with ⟨N0, pts0, hN0_cnt, hN0_lt, hN0_inj, hN0_P⟩
    have hN1_bd : d * N1 ≤ p + 2 * (d * d * (d * s + 2) + d * s) * (Nat.sqrt p + 1) :=
      stepanov_weil_general_index_bound hp hd2 hs1 hd_dvd hcop hp_large
        (hpoly a0) (hh_deg a0 ha0) (hh_lead a0 ha0) 1 pts1 hN1_lt hN1_inj
        (fun r hr => by
          have h1 := of_decide_eq_true (hN1_P r hr)
          intro h0; dsimp only [powerResChar] at h1; rw [ite_eq_left h0] at h1; omega)
        (fun r hr => by
          have h1 := of_decide_eq_true (hN1_P r hr)
          dsimp only [powerResChar] at h1
          by_cases h0 : polyEvalInt s (hpoly a0) (pts1 r : Int) % (p : Int) = 0
          · rw [ite_eq_left h0] at h1; omega
          · rw [ite_eq_right h0] at h1
            by_cases hres : (polyEvalInt s (hpoly a0) (pts1 r : Int) ^ ((p - 1) / d)) % (p : Int) = 1
            · rw [hres, Int.emod_eq_of_lt (by omega) (by omega)]
            · rw [ite_eq_right hres] at h1; omega)
    have hN0_bd : N0 ≤ s := by
      have hnz : PolyNonZeroMod p s (hpoly a0) := ⟨s, Nat.le_refl s, hh_lead a0 ha0⟩
      have hvan : ∀ r, r < N0 → HasseVanishesTo p s 1 (hpoly a0) (pts0 r : Int) := by
        intro r hr k hk
        have hk0 : k = 0 := by omega
        subst hk0
        have h1 := of_decide_eq_true (hN0_P r hr)
        have heq : hasseEvalInt s 0 (hpoly a0) (pts0 r : Int) = polyEvalInt s (hpoly a0) (pts0 r : Int) := by
          dsimp only [hasseEvalInt, polyEvalInt]
          exact sumInt_congr (fun i _ => by simp [natChoose])
        rw [heq]; exact h1
      have hbd := poly_hasse_root_multiplicity_bound hp N0 s 1 (hpoly a0) pts0 hnz hN0_lt hN0_inj hvan
      omega
    -- Exact identity: sumInt p (fun t => powerResChar p d (hpoly a0 t)) = d * N1 - p + N0!
    have hfull_eq : sumInt p (fun t => powerResChar p d (polyEvalInt s (hpoly a0) (t : Int))) =
        (d : Int) * (N1 : Int) - (p : Int) + (N0 : Int) := by
      rw [hN1_cnt, hN0_cnt, ← sumInt_mul_left]
      have h1 : (p : Int) = sumInt p (fun _ => (1 : Int)) := by rw [sumInt_const, Int.mul_one]
      rw [h1, ← sumInt_sub, ← sumInt_add]
      apply sumInt_congr; intro t _
      by_cases h0 : polyEvalInt s (hpoly a0) (t : Int) % (p : Int) = 0
      · have hp0 : powerResChar p d (polyEvalInt s (hpoly a0) (t : Int)) = 0 := by
          dsimp only [powerResChar]; rw [ite_eq_left h0]
        have hne0 : (0 : Int) ≠ (d : Int) - 1 := by omega
        simp [P1, P0, h0, hp0, hne0]
      · by_cases hres : (polyEvalInt s (hpoly a0) (t : Int) ^ ((p - 1) / d)) % (p : Int) = 1
        · have hp1 : powerResChar p d (polyEvalInt s (hpoly a0) (t : Int)) = (d : Int) - 1 := by
            dsimp only [powerResChar]; rw [ite_eq_right h0, ite_eq_left hres]
          simp [P1, P0, h0, hp1]
        · have hp2' : powerResChar p d (polyEvalInt s (hpoly a0) (t : Int)) = -1 := by
            dsimp only [powerResChar]; rw [ite_eq_right h0, ite_eq_right hres]
          have hne : (-1 : Int) ≠ (d : Int) - 1 := by omega
          simp [P1, P0, h0, hp2', hne]
    -- At t = 0: hpoly a0 0 = 1, so powerResChar = d - 1 ≥ 0!
    have h0_nn : 0 ≤ powerResChar p d (polyEvalInt s (hpoly a0) ((0 : Nat) : Int)) := by
      rw [hh_eval a0 ha0]
      simp only [Int.ofNat_zero, Int.mul_zero, Int.add_zero, Int.one_pow, Int.mul_one]
      dsimp only [powerResChar]
      rw [ite_eq_right (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega),
          Int.one_pow, Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left rfl]; omega
    have hsp := sumInt_split_at (by omega : 0 < p) (fun t => powerResChar p d (polyEvalInt s (hpoly a0) (t : Int)))
    -- Bound 2 * (d^2 * (d * s + 2) + d * s) + s ≤ 7 * d^4!
    have hcoeff_bd : 2 * (d * d * (d * s + 2) + d * s) + s ≤ 7 * d * d * d * d := by
      have hds2 : d * s + 2 ≤ 2 * d * d := by
        have h1 : d * s = 2 * d * d - d := by
          dsimp only [s]; rw [Nat.mul_sub, Nat.mul_one, show d * (2 * d) = 2 * d * d by ac_rfl]
        have h2 : d ≤ 2 * d * d := by
          have : 1 * d ≤ (2 * d) * d := Nat.mul_le_mul_right d (by omega); omega
        omega
      have hterm1 : d * d * (d * s + 2) ≤ 2 * d * d * d * d := by
        calc d * d * (d * s + 2) ≤ d * d * (2 * d * d) := Nat.mul_le_mul_left (d * d) hds2
          _ = 2 * d * d * d * d := by ac_rfl
      have hterm2 : d * s ≤ d * d * d * d := by
        have h1 : s ≤ 2 * d := by dsimp only [s]; omega
        have h2 : d * s ≤ d * (2 * d) := Nat.mul_le_mul_left d h1
        have h3 : 2 ≤ d * d := by have := Nat.mul_le_mul hd2 hd2; omega
        calc d * s ≤ d * (2 * d) := h2
          _ = 2 * (d * d) := by ac_rfl
          _ ≤ (d * d) * (d * d) := Nat.mul_le_mul_right (d * d) h3
          _ = d * d * d * d := by ac_rfl
      have hterm3 : s ≤ d * d * d * d := by
        have : 1 * s ≤ d * s := Nat.mul_le_mul_right s (by omega); omega
      have h2e : 2 * d * d * d * d = 2 * (d * d * d * d) := by ac_rfl
      have h7e : 7 * d * d * d * d = 7 * (d * d * d * d) := by ac_rfl
      omega
    have hN1_int : (d : Int) * (N1 : Int) ≤ (p : Int) + 2 * ((d : Int) * d * (d * s + 2) + d * s) * (Nat.sqrt p + 1) := by
      have := Int.ofNat_le.mpr hN1_bd; push_cast at this; exact this
    have hcoeff_int : 2 * ((d : Int) * d * (d * s + 2) + d * s) + (s : Int) ≤ 7 * (d : Int) * d * d * d := by
      have := Int.ofNat_le.mpr hcoeff_bd; push_cast at this; exact this
    have hs_le : (s : Int) ≤ (s : Int) * (Nat.sqrt p + 1) := by
      have : (s : Int) * 1 ≤ (s : Int) * (Nat.sqrt p + 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have hmul_bd : (2 * ((d : Int) * d * (d * s + 2) + d * s) + (s : Int)) * (Nat.sqrt p + 1) ≤
        7 * (d : Int) * d * d * d * (Nat.sqrt p + 1) :=
      Int.mul_le_mul_of_nonneg_right hcoeff_int (by omega)
    rw [Int.add_mul] at hmul_bd
    omega
  have hsum_bd := sumInt_le_sumInt (n := d - 1) (g := fun _ => 7 * (d : Int) * d * d * d * (Nat.sqrt p + 1)) ha0_bd
  rw [sumInt_const] at hsum_bd
  have hdm1_le : ((d - 1 : Nat) : Int) * (7 * (d : Int) * d * d * d * (Nat.sqrt p + 1)) ≤
      (d : Int) * (7 * (d : Int) * d * d * d * (Nat.sqrt p + 1)) := by
    apply Int.mul_le_mul_of_nonneg_right (by omega)
    have h1 : (0 : Int) ≤ 7 * (d : Int) * d * d * d := by
      have := Int.natCast_nonneg (7 * d * d * d * d); push_cast at this; exact this
    exact Int.mul_nonneg h1 (by omega)
  have heq_r : (d : Int) * (7 * (d : Int) * d * d * d * (Nat.sqrt p + 1)) =
      7 * (d : Int) * d * d * d * d * (Nat.sqrt p + 1) := by ac_rfl
  omega

/-- **Unconditional General Prime-Index `d` Bound on `cosetDiscrepancyEnergy` (`W₄`)**:
For **EVERY** prime `p`, **EVERY** prime index `d ∣ p - 1` (`d * k = p - 1`) with
`p ≥ (2 * d² * (d * (2 * d - 1) + 2))²`, **EVERY** `M ≤ p`, and **EVERY** subgroup
`H = {h 0, ..., h (k - 1)} ≤ (ℤ/pℤ)ˣ` with coset representatives `rep : [0, d) → [1, p)` covering `(ℤ/pℤ)ˣ`:
  **`cosetDiscrepancyEnergy p k d M h rep ≤ 6 * d⁴ * M² * p + 14 * d⁷ * M⁴ * (Nat.sqrt p + 1) + 2 * d² * p`**! -/
theorem burgess_fourth_moment_coset_energy_prime_index {p k d M : Nat}
    (hp : IsPrime p) (hd : IsPrime d) (hd_dvd : d ∣ p - 1) (hk1 : 1 ≤ k) (hdk : d * k = p - 1)
    (hp_large : (2 * (d * d * (d * (2 * d - 1) + 2))) * (2 * (d * d * (d * (2 * d - 1) + 2))) ≤ p)
    (hMp : M ≤ p)
    (h rep : Nat → Nat)
    (hh_range : ∀ i, i < k → 1 ≤ h i ∧ h i < p)
    (hh_inj : ∀ i j, i < k → j < k → h i = h j → i = j)
    (hh_mul : ∀ i j, i < k → j < k → ∃ t, t < k ∧ (h i * h j) % p = h t)
    (hrep_cover : ∀ z, 1 ≤ z → z < p → ∃ j t, j < d ∧ t < k ∧ (rep j * h t) % p = z) :
    cosetDiscrepancyEnergy p k d M h rep ≤
      6 * (d : Int) * d * d * d * M * M * p +
      14 * (d : Int) * d * d * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1) +
      2 * (d : Int) * d * p := by
  have hp2 := hp.1
  have hd2 := hd.1
  rcases subgroup_coset_powerResChar_bridge hp hd2 hk1 hdk h rep hh_range hh_inj hh_mul hrep_cover with
    ⟨huniq_coset, hno_zero, hsame_bridge, hsum_zero⟩
  let δ : Int → Int → Int := fun z1 z2 => powerResChar p d (z1 * z2 ^ (d - 1))
  let G : Nat → Int := fun y => sumInt M (fun t1 => sumInt M (fun t2 => δ ((y : Int) + t1) ((y : Int) + t2)))
  -- Step 1: Pointwise identity F(y) = d * G(y) + d * eps(y)^2, hence F(y)^2 ≤ 2 * d^2 * G(y)^2 + 2 * d^2!
  have hpointwise : ∀ y, y < p →
      let N : Nat → Int := fun j =>
        (d : Int) * sumInt M (fun t => if inCosetBool (rep j) h p k ((y + t) % p) then 1 else 0) - M
      let F := sumInt d (fun j => N j * N j)
      F * F ≤ 2 * (d : Int) * d * (G y * G y) + 2 * (d : Int) * d := by
    intro y _ N F
    let c : Nat → Int := fun j => sumInt M (fun t => if inCosetBool (rep j) h p k ((y + t) % p) then 1 else 0)
    let eps : Int := sumInt M (fun t => if (y + t) % p = 0 then (1 : Int) else 0)
    have hsum_c : sumInt d c + eps = (M : Int) := by
      dsimp only [c, eps]
      rw [sumInt_comm d M, ← sumInt_add]
      have h1 : sumInt M (fun t =>
          sumInt d (fun j => if inCosetBool (rep j) h p k ((y + t) % p) then (1 : Int) else 0) +
          (if (y + t) % p = 0 then 1 else 0)) = sumInt M (fun _ => (1 : Int)) := by
        apply sumInt_congr; intro t _
        have hlt : (y + t) % p < p := Nat.mod_lt _ (by omega)
        by_cases hz : (y + t) % p = 0
        · rw [ite_eq_left hz, hz]
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun j hj => by rw [hno_zero j hj]; rfl), sumInt_const]; simp
        · rw [ite_eq_right hz, huniq_coset ((y + t) % p) (by omega) hlt, Int.add_zero]
      rw [h1, sumInt_const, Int.mul_one]
    have heps_01 : 0 ≤ eps ∧ eps ≤ 1 := by
      refine ⟨sumInt_nonneg (fun _ _ => by split <;> omega), ?_⟩
      by_cases hex : ∃ t0, t0 < M ∧ (y + t0) % p = 0
      · rcases hex with ⟨t0, ht0, h0⟩
        dsimp only [eps]
        rw [sumInt_split_at ht0, ite_eq_left h0]
        have hrest : sumInt M (fun t => if t = t0 then 0 else if (y + t) % p = 0 then (1 : Int) else 0) = 0 := by
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun t ht => by
            by_cases h' : t = t0; · rw [ite_eq_left h']
            · rw [ite_eq_right h', ite_eq_right (fun h0' => by
                rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q1, hq1⟩
                rcases Nat.dvd_of_mod_eq_zero h0' with ⟨q2, hq2⟩
                by_cases hq : q1 = q2; · subst hq; omega
                · by_cases hlt' : q1 < q2
                  · have h1 := Nat.mul_le_mul_left p (by omega : q1 + 1 ≤ q2)
                    rw [Nat.mul_add, Nat.mul_one] at h1; omega
                  · have h1 := Nat.mul_le_mul_left p (by omega : q2 + 1 ≤ q1)
                    rw [Nat.mul_add, Nat.mul_one] at h1; omega)]), sumInt_const]; simp
        rw [hrest, Int.zero_add]; exact Int.le_refl 1
      · have hz : eps = 0 := by
          dsimp only [eps]
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun t ht => ite_eq_right (fun h0 => hex ⟨t, ht, h0⟩)), sumInt_const]; simp
        rw [hz]; exact Int.le_of_lt (by decide)
    -- Compute G y = d * (∑ c_j^2) - (M - eps)^2!
    have hG_eq : G y = (d : Int) * sumInt d (fun j => c j * c j) - ((M : Int) - eps) * ((M : Int) - eps) := by
      have hterm : ∀ t1 t2, t1 < M → t2 < M →
          δ ((y : Int) + t1) ((y : Int) + t2) =
          (d : Int) * sumInt d (fun j =>
            (if inCosetBool (rep j) h p k ((y + t1) % p) then (1 : Int) else 0) *
            (if inCosetBool (rep j) h p k ((y + t2) % p) then 1 else 0)) -
          (if (y + t1) % p = 0 then (0 : Int) else 1) * (if (y + t2) % p = 0 then 0 else 1) := by
        intro t1 t2 _ _
        have hlt1 : (y + t1) % p < p := Nat.mod_lt _ (by omega)
        have hlt2 : (y + t2) % p < p := Nat.mod_lt _ (by omega)
        have hpow_congr : ∀ (x1 x2 : Int) (n : Nat), x1 % (p : Int) = x2 % (p : Int) → (x1 ^ n) % (p : Int) = (x2 ^ n) % (p : Int) := by
          intro x1 x2 n hx; induction n with
          | zero => simp
          | succ r ihr => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihr, hx, ← Int.mul_emod]
        have hmod1 : (((y + t1) % p : Nat) : Int) % (p : Int) = ((y : Int) + t1) % (p : Int) := by
          rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl
        have hmod2 : (((y + t2) % p : Nat) : Int) % (p : Int) = ((y : Int) + t2) % (p : Int) := by
          rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl
        have hδ_mod : δ ((y : Int) + t1) ((y : Int) + t2) =
            powerResChar p d ((((y + t1) % p : Nat) : Int) * ((((y + t2) % p : Nat) : Int) ^ (d - 1))) := by
          dsimp only [δ]
          rw [← powerResChar_mod p d (((y : Int) + t1) * _), ← powerResChar_mod p d ((((y + t1) % p : Nat) : Int) * _)]
          congr 1; rw [Int.mul_emod (((y + t1) % p : Nat) : Int), hmod1, hpow_congr _ _ (d - 1) hmod2, ← Int.mul_emod]
        rw [hδ_mod]
        by_cases hz1 : (y + t1) % p = 0
        · rw [hz1, ite_eq_left rfl, Int.zero_mul, Int.sub_zero]
          have hL0 : powerResChar p d (((0 : Nat) : Int) * ((((y + t2) % p : Nat) : Int) ^ (d - 1))) = 0 := by simp [powerResChar]
          rw [hL0]
          symm
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun j hj => by rw [hno_zero j hj]; simp), sumInt_const]; simp
        · by_cases hz2 : (y + t2) % p = 0
          · rw [hz2, ite_eq_left rfl, Int.mul_zero, Int.sub_zero]
            have hL0 : powerResChar p d ((((y + t1) % p : Nat) : Int) * (((0 : Nat) : Int) ^ (d - 1))) = 0 := by
              have hd1' : d - 1 = (d - 2) + 1 := by omega
              rw [hd1', Int.pow_succ]; simp [powerResChar]
            rw [hL0]
            symm
            rw [sumInt_congr (g := fun _ => (0 : Int)) (fun j hj => by rw [hno_zero j hj]; simp), sumInt_const]; simp
          · rw [ite_eq_right hz1, ite_eq_right hz2, Int.mul_one]
            exact (hsame_bridge ((y + t1) % p) ((y + t2) % p) (by omega) hlt1 (by omega) hlt2).symm
      dsimp only [G]
      rw [sumInt_congr (fun t1 ht1 => sumInt_congr (fun t2 ht2 => hterm t1 t2 ht1 ht2))]
      simp only [sumInt_sub]
      have hA : sumInt M (fun t1 => sumInt M (fun t2 =>
          (d : Int) * sumInt d (fun j =>
            (if inCosetBool (rep j) h p k ((y + t1) % p) then (1 : Int) else 0) *
            (if inCosetBool (rep j) h p k ((y + t2) % p) then 1 else 0)))) =
          (d : Int) * sumInt d (fun j => c j * c j) := by
        rw [sumInt_congr (fun t1 _ => sumInt_mul_left M (d : Int) _), sumInt_mul_left]
        congr 1
        rw [sumInt_congr (fun t1 _ => sumInt_comm M d _), sumInt_comm M d]
        apply sumInt_congr; intro j _
        dsimp only [c]
        rw [← sumInt_mul_right]
        exact sumInt_congr (fun t1 _ => sumInt_mul_left M _ _)
      have hB : sumInt M (fun t1 => sumInt M (fun t2 =>
          (if (y + t1) % p = 0 then (0 : Int) else 1) * (if (y + t2) % p = 0 then 0 else 1))) =
          ((M : Int) - eps) * ((M : Int) - eps) := by
        have h1 : sumInt M (fun t => if (y + t) % p = 0 then (0 : Int) else (1 : Int)) = (M : Int) - eps := by
          dsimp only [eps]
          have hadd : sumInt M (fun t => if (y + t) % p = 0 then (0 : Int) else 1) +
              sumInt M (fun t => if (y + t) % p = 0 then (1 : Int) else 0) = (M : Int) := by
            rw [← sumInt_add, sumInt_congr (g := fun _ => (1 : Int)) (fun t _ => by split <;> omega), sumInt_const, Int.mul_one]
          omega
        rw [sumInt_congr (fun t1 _ => sumInt_mul_left M _ _), sumInt_mul_right, h1]
      rw [hA, hB]
    -- Expand F = d^2 * (∑ c_j^2) - 2*d*M*(M - eps) + d*M^2 = d * G(y) + d * eps^2!
    have hF_eq : F = (d : Int) * G y + (d : Int) * (eps * eps) := by
      have hF_exp : F = (d : Int) * d * sumInt d (fun j => c j * c j) -
          2 * (d : Int) * M * sumInt d c + (d : Int) * ((M : Int) * M) := by
        dsimp only [F, N, c]
        have hsq : ∀ j, (((d : Int) * c j - M) * ((d : Int) * c j - M)) =
            (d : Int) * d * (c j * c j) - 2 * (d : Int) * M * c j + (M : Int) * M := by
          intro j
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have h1 : (d : Int) * c j * ((d : Int) * c j) = (d : Int) * d * (c j * c j) := by ac_rfl
          have h2 : (d : Int) * c j * (M : Int) = (d : Int) * M * c j := by ac_rfl
          have h3 : (M : Int) * ((d : Int) * c j) = (d : Int) * M * c j := by ac_rfl
          have h4 : 2 * (d : Int) * M * c j = (d : Int) * M * c j + (d : Int) * M * c j := by
            have : (2 : Int) = 1 + 1 := rfl
            rw [this, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul]
          rw [h1, h2, h3, h4]; omega
        rw [sumInt_congr (fun j _ => hsq j), sumInt_add, sumInt_sub, sumInt_mul_left, sumInt_mul_left, sumInt_const]
      rw [hF_exp, hG_eq, Int.mul_sub, show (d : Int) * ((d : Int) * sumInt d (fun j => c j * c j)) =
            (d : Int) * d * sumInt d (fun j => c j * c j) by ac_rfl]
      have hsc : sumInt d c = (M : Int) - eps := by omega
      rw [hsc]
      have hME : ((M : Int) - eps) * ((M : Int) - eps) = (M : Int) * M - 2 * (M : Int) * eps + eps * eps := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have h1 : 2 * (M : Int) * eps = (M : Int) * eps + (M : Int) * eps := by
          have : (2 : Int) = 1 + 1 := rfl; rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
        have h2 : eps * (M : Int) = (M : Int) * eps := by ac_rfl
        rw [h1, h2]; omega
      rw [hME, Int.mul_add, Int.mul_sub, Int.mul_sub]
      have h1 : 2 * (d : Int) * M * M = (d : Int) * ((M : Int) * M) + (d : Int) * ((M : Int) * M) := by
        have h1a : 2 * (d : Int) * M * M = 2 * ((d : Int) * ((M : Int) * M)) := by ac_rfl
        rw [h1a]; have : (2 : Int) = 1 + 1 := rfl; rw [this, Int.add_mul, Int.one_mul]
      have h2 : 2 * (d : Int) * M * eps = (d : Int) * (2 * (M : Int) * eps) := by ac_rfl
      rw [h1, h2]; omega
    rw [hF_eq]
    have hsq_ineq : ∀ A B : Int, (A + B) * (A + B) ≤ 2 * (A * A) + 2 * (B * B) := by
      intro A B
      have hnn : 0 ≤ (A - B) * (A - B) := by
        by_cases h' : 0 ≤ A - B; · exact Int.mul_nonneg h' h'
        · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hnn
      have hba : B * A = A * B := Int.mul_comm B A
      rw [hba] at hnn ⊢; omega
    have h1 := hsq_ineq ((d : Int) * G y) ((d : Int) * (eps * eps))
    have hA2 : ((d : Int) * G y) * ((d : Int) * G y) = (d : Int) * d * (G y * G y) := by ac_rfl
    have heps_sq : eps * eps ≤ 1 := by
      have : eps = 0 ∨ eps = 1 := by omega
      rcases this with he | he <;> simp [he]
    have hB2 : ((d : Int) * (eps * eps)) * ((d : Int) * (eps * eps)) ≤ (d : Int) * d := by
      have he4 : (eps * eps) * (eps * eps) ≤ 1 := by
        have : eps = 0 ∨ eps = 1 := by omega
        rcases this with he | he <;> simp [he]
      have hrew : ((d : Int) * (eps * eps)) * ((d : Int) * (eps * eps)) =
          ((d : Int) * d) * ((eps * eps) * (eps * eps)) := by ac_rfl
      rw [hrew]
      have hd2_nn : 0 ≤ (d : Int) * d := Int.mul_nonneg (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_left he4 hd2_nn
      rw [Int.mul_one] at this; exact this
    rw [hA2] at h1
    have h2A : 2 * ((d : Int) * d * (G y * G y)) = 2 * (d : Int) * d * (G y * G y) := by ac_rfl
    have h2B : 2 * ((d : Int) * d) = 2 * (d : Int) * d := by ac_rfl
    omega
  -- Step 2: Bound ∑_{y < p} G(y)^2 ≤ 3 * d^2 * M^2 * p + 7 * d^5 * M^4 * (Nat.sqrt p + 1)!
  have hG2_bd : sumInt p (fun y => G y * G y) ≤
      3 * (d : Int) * d * M * M * p + 7 * (d : Int) * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1) := by
    have hexpand : sumInt p (fun y => G y * G y) =
        sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
          sumInt p (fun y => δ ((y : Int) + b1) ((y : Int) + b2) * δ ((y : Int) + b3) ((y : Int) + b4)))))) := by
      have h2 : ∀ y, G y * G y =
          sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
            δ ((y : Int) + b1) ((y : Int) + b2) * δ ((y : Int) + b3) ((y : Int) + b4))))) := by
        intro y
        have hmul_sum : ∀ f g : Nat → Int,
            sumInt M f * sumInt M g = sumInt M (fun a => sumInt M (fun b => f a * g b)) := by
          intro f g; rw [← sumInt_mul_right]
          exact sumInt_congr (fun a _ => (sumInt_mul_left M (f a) g).symm)
        dsimp only [G]
        rw [hmul_sum]
        apply sumInt_congr; intro b1 _
        rw [sumInt_congr (fun b3 _ => (sumInt_mul_right M _ _).symm), sumInt_comm M M]
        apply sumInt_congr; intro b2 _
        apply sumInt_congr; intro b3 _
        rw [← sumInt_mul_left]
      rw [sumInt_congr (fun y _ => h2 y)]
      rw [sumInt_comm p M]; apply sumInt_congr; intro b1 _
      rw [sumInt_comm p M]; apply sumInt_congr; intro b2 _
      rw [sumInt_comm p M]; apply sumInt_congr; intro b3 _
      rw [sumInt_comm p M]
    rw [hexpand]
    -- Helper for single-pair sum: for u ≠ v in [0, p), ∑_{y < p} δ(y + u, y + v) ≤ 0!
    have hsingle_pair : ∀ u v, u < p → v < p → u ≠ v →
        sumInt p (fun y => δ ((y : Int) + u) ((y : Int) + v)) ≤ 0 := by
      intro u v hu hv huv
      let c : Nat := (v + (p - u)) % p
      have hc_pos : 1 ≤ c := by
        dsimp only [c]
        by_cases h0 : (v + (p - u)) % p = 0
        · exfalso; rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
          by_cases hq0 : q = 0; · rw [hq0, Nat.mul_zero] at hq; omega
          · by_cases hq1 : q = 1; · rw [hq1, Nat.mul_one] at hq; omega
            · have : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega); omega
        · omega
      have hc_lt : c < p := Nat.mod_lt _ (by omega)
      -- Shift w = (y + u) % p, then invert w ↦ t = inv(w) to get ∑_{t=1}^{p-1} powerResChar p d ((1 + c*t)^(d-1))!
      have hshift : sumInt p (fun y => δ ((y : Int) + u) ((y : Int) + v)) =
          sumInt p (fun w => δ (w : Int) ((w : Int) + c)) := by
        rcases add_mod_p_bijection p u (by omega) with ⟨a1, a2, a3⟩
        rw [← sumInt_bijection (fun w => δ (w : Int) ((w : Int) + c)) a1 a2 a3]
        apply sumInt_congr; intro y _
        dsimp only [δ]
        rw [← powerResChar_mod p d (((y : Int) + u) * _), ← powerResChar_mod p d ((((y + u) % p : Nat) : Int) * _)]
        congr 1
        have h1 : (((y + u) % p : Nat) : Int) % (p : Int) = ((y : Int) + u) % (p : Int) := by
          rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl
        have h2 : ((((y + u) % p : Nat) : Int) + (c : Int)) % (p : Int) = ((y : Int) + v) % (p : Int) := by
          rw [Int.add_emod, h1]; dsimp only [c]; rw [Int.natCast_emod, Int.emod_emod]
          have hsub : ((v + (p - u) : Nat) : Int) = ((v : Int) - u) + 1 * (p : Int) := by omega
          rw [hsub, Int.add_mul_emod_self_right, ← Int.add_emod]; congr 1; omega
        have hpow_congr : ∀ (x1 x2 : Int) (n : Nat), x1 % (p : Int) = x2 % (p : Int) → (x1 ^ n) % (p : Int) = (x2 ^ n) % (p : Int) := by
          intro x1 x2 n hx; induction n with
          | zero => simp
          | succ r ihr => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihr, hx, ← Int.mul_emod]
        rw [Int.mul_emod (((y + u) % p : Nat) : Int), h1, hpow_congr _ _ (d - 1) h2, ← Int.mul_emod]
      rw [hshift]
      -- Note: δ(w, w + c) = δ(w + c, w) = powerResChar p d ((w + c) * w^(d-1))!
      -- For w ≠ 0: (w + c) * w^(d-1) = w^d * (1 + c * inv(w)), so δ(w, w + c) = powerResChar p d (1 + c * inv(w))!
      have hinv_ex : ∀ w, 1 ≤ w → w < p → ∃ t, t < p ∧ (w * t) % p = 1 :=
        fun w hw1 hwp => (mul_mod_p_bijection hp hw1 hwp).2.2 1 (by omega)
      let invMap : Nat → Nat := fun w => if h : 1 ≤ w ∧ w < p then (hinv_ex w h.1 h.2).choose else 0
      have hinv_spec : ∀ w, 1 ≤ w → w < p → invMap w < p ∧ (w * invMap w) % p = 1 := by
        intro w h1 h2; dsimp only [invMap]; rw [dite_eq_left ⟨h1, h2⟩]; exact (hinv_ex w h1 h2).choose_spec
      have hinv_pos : ∀ w, 1 ≤ w → w < p → 1 ≤ invMap w := by
        intro w h1 h2; have hs' := (hinv_spec w h1 h2).2
        by_cases h0 : invMap w = 0; · rw [h0, Nat.mul_zero, Nat.zero_mod] at hs'; omega
        · omega
      have hinv_bij : (∀ w, w < p → invMap w < p) ∧
          (∀ w1 w2, w1 < p → w2 < p → invMap w1 = invMap w2 → w1 = w2) ∧
          (∀ t, t < p → ∃ w, w < p ∧ invMap w = t) := by
        refine ⟨?_, ?_, ?_⟩
        · intro w hw; by_cases h0 : w = 0; · subst h0; dsimp only [invMap]; simp; omega
          · exact (hinv_spec w (by omega) hw).1
        · intro w1 w2 h1 h2 heq
          by_cases z1 : w1 = 0
          · subst z1; by_cases z2 : w2 = 0; · exact z2.symm
            · have hpos := hinv_pos w2 (by omega) h2; have hz0 : invMap 0 = 0 := by dsimp only [invMap]; simp
              rw [hz0] at heq; omega
          · by_cases z2 : w2 = 0
            · subst z2; have hpos := hinv_pos w1 (by omega) h1; have hz0 : invMap 0 = 0 := by dsimp only [invMap]; simp
              rw [hz0] at heq; omega
            · have s1 := (hinv_spec w1 (by omega) h1).2; have s2 := (hinv_spec w2 (by omega) h2).2
              rw [heq] at s1
              exact (mul_mod_p_bijection hp (hinv_pos w2 (by omega) h2) (hinv_spec w2 (by omega) h2).1).2.1 w1 w2 h1 h2
                (by rw [Nat.mul_comm _ w1, Nat.mul_comm _ w2, s1, s2])
        · intro t ht; by_cases zt : t = 0; · subst zt; refine ⟨0, by omega, ?_⟩; dsimp only [invMap]; simp
          · refine ⟨invMap t, (hinv_spec t (by omega) ht).1, ?_⟩
            have hs1' := hinv_spec t (by omega) ht; have hpos := hinv_pos t (by omega) ht
            have hs2 := hinv_spec (invMap t) hpos hs1'.1
            exact (mul_mod_p_bijection hp hpos hs1'.1).2.1 (invMap (invMap t)) t hs2.1 ht (by rw [hs2.2, Nat.mul_comm, hs1'.2])
      have hrew_w : sumInt p (fun w => δ (w : Int) ((w : Int) + c)) =
          sumInt p (fun t => if t = 0 then 0 else powerResChar p d (1 + (c : Int) * (t : Int))) := by
        rw [← sumInt_bijection (fun t => if t = 0 then 0 else powerResChar p d (1 + (c : Int) * (t : Int)))
              hinv_bij.1 hinv_bij.2.1 hinv_bij.2.2]
        apply sumInt_congr; intro w hw
        by_cases hw0 : w = 0
        · subst hw0; dsimp only [invMap]; simp
          dsimp only [δ]; simp [powerResChar]
        · rw [ite_eq_right (by have := hinv_pos w (by omega) hw; omega)]
          dsimp only [δ]
          rw [powerResChar_symm hp (by omega) hd_dvd]
          have hw_nz : (w : Int) % (p : Int) ≠ 0 := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          rw [← powerResChar_mul_pow_d hp hd_dvd (1 + (c : Int) * (invMap w : Int)) (w : Int) hw_nz]
          rw [← powerResChar_mod p d (((w : Int) + c) * _), ← powerResChar_mod p d ((1 + (c : Int) * _) * _)]
          congr 1
          have hinv_int : ((w : Int) * (invMap w : Int)) % (p : Int) = 1 := by
            have : ((w * invMap w % p : Nat) : Int) = 1 := by rw [(hinv_spec w (by omega) hw).2]; rfl
            rw [Int.natCast_emod, Int.natCast_mul] at this; exact this
          have hlin : ((w : Int) * (1 + (c : Int) * (invMap w : Int))) % (p : Int) = ((w : Int) + c) % (p : Int) := by
            have heq : (w : Int) * (1 + (c : Int) * (invMap w : Int)) = (w : Int) + (c : Int) * ((w : Int) * (invMap w : Int)) := by
              rw [Int.mul_add, Int.mul_one]; congr 1; ac_rfl
            rw [heq, Int.add_emod, Int.mul_emod (c : Int), hinv_int, Int.mul_one, Int.emod_emod, ← Int.add_emod]
          have hwd : (w : Int) ^ d = (w : Int) * (w : Int) ^ (d - 1) := by
            have hd' : d = (d - 1) + 1 := by omega
            have hgo : ∀ n, n = d - 1 + 1 → (w : Int) ^ n = (w : Int) * (w : Int) ^ (d - 1) := fun n hn => by rw [hn, Int.pow_succ]; ac_rfl
            exact hgo d hd'
          rw [hwd, show (1 + (c : Int) * (invMap w : Int)) * ((w : Int) * (w : Int) ^ (d - 1)) =
                ((w : Int) * (1 + (c : Int) * (invMap w : Int))) * (w : Int) ^ (d - 1) by ac_rfl,
              Int.mul_emod ((w : Int) * (1 + (c : Int) * (invMap w : Int))), hlin, ← Int.mul_emod]
      rw [hrew_w]
      -- Full sum over t < p is ∑_{z < p} powerResChar p d z = 0, and t = 0 gives d - 1 ≥ 0!
      have hfull : sumInt p (fun t => powerResChar p d (1 + (c : Int) * (t : Int))) = 0 := by
        rcases mul_mod_p_bijection hp hc_pos hc_lt with ⟨m1, m2, m3⟩
        rcases add_mod_p_bijection p 1 (by omega) with ⟨a1, a2, a3⟩
        have hcomp1 : ∀ t, t < p → (c * t + 1) % p < p := fun t _ => Nat.mod_lt _ (by omega)
        have hcomp2 : ∀ t1 t2, t1 < p → t2 < p → (c * t1 + 1) % p = (c * t2 + 1) % p → t1 = t2 := by
          intro t1 t2 h1 h2 heq
          have h1' : ((c * t1) % p + 1) % p = ((c * t2) % p + 1) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((c * t2) % p), Nat.mod_mod, ← Nat.add_mod]; exact heq
          exact m2 t1 t2 h1 h2 (a2 _ _ (m1 t1 h1) (m1 t2 h2) h1')
        have hcomp3 : ∀ z, z < p → ∃ t, t < p ∧ (c * t + 1) % p = z := by
          intro z hz; rcases a3 z hz with ⟨w, hw, haw⟩; rcases m3 w hw with ⟨t, ht, hmt⟩
          refine ⟨t, ht, ?_⟩; rw [Nat.add_mod, hmt, ← Nat.mod_eq_of_lt hw, ← Nat.add_mod, haw]
        have hcongr : sumInt p (fun t => powerResChar p d (1 + (c : Int) * (t : Int))) =
            sumInt p (fun t => powerResChar p d ((((c * t + 1) % p : Nat) : Int))) := by
          apply sumInt_congr; intro t _
          rw [← powerResChar_mod p d (1 + (c : Int) * t), ← powerResChar_mod p d (((c * t + 1) % p : Nat) : Int)]
          congr 1; rw [Int.natCast_emod (c * t + 1) p, Int.emod_emod]; push_cast; congr 1; omega
        rw [hcongr, sumInt_bijection (fun z => powerResChar p d (z : Int)) hcomp1 hcomp2 hcomp3, hsum_zero]
      have hsp := sumInt_split_at (by omega : 0 < p) (fun t => powerResChar p d (1 + (c : Int) * (t : Int)))
      rw [hfull] at hsp
      have h0_nn : 0 ≤ powerResChar p d (1 + (c : Int) * ((0 : Nat) : Int)) := by
        simp only [Int.ofNat_zero, Int.mul_zero, Int.add_zero]
        dsimp only [powerResChar]
        rw [ite_eq_right (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega),
            Int.one_pow, Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left rfl]; omega
      omega
    -- Classify diagonal vs non-diagonal quadruples!
    let isDiag : Nat → Nat → Nat → Nat → Prop := fun b1 b2 b3 b4 =>
      (b1 = b2 ∧ b3 = b4) ∨ (b1 = b3 ∧ b2 = b4) ∨ (b1 = b4 ∧ b2 = b3)
    have htriv : ∀ b1 b2 b3 b4,
        sumInt p (fun y => δ ((y : Int) + b1) ((y : Int) + b2) * δ ((y : Int) + b3) ((y : Int) + b4)) ≤ (d : Int) * d * p := by
      intro b1 b2 b3 b4
      have hle := sumInt_le_sumInt (n := p) (g := fun _ => (d : Int) * d) (fun y _ => by
        have h1 := powerResChar_abs_le p d (by omega) (((y : Int) + b1) * ((y : Int) + b2) ^ (d - 1))
        have h2 := powerResChar_abs_le p d (by omega) (((y : Int) + b3) * ((y : Int) + b4) ^ (d - 1))
        by_cases ha : 0 ≤ powerResChar p d (((y : Int) + b1) * ((y : Int) + b2) ^ (d - 1))
        · by_cases hb : 0 ≤ powerResChar p d (((y : Int) + b3) * ((y : Int) + b4) ^ (d - 1))
          · exact Int.mul_le_mul h1.2 h2.2 hb (by omega)
          · have : powerResChar p d (((y : Int) + b1) * ((y : Int) + b2) ^ (d - 1)) *
                powerResChar p d (((y : Int) + b3) * ((y : Int) + b4) ^ (d - 1)) ≤ 0 :=
              Int.mul_nonpos_of_nonneg_of_nonpos ha (by omega)
            have : 0 ≤ (d : Int) * d := Int.mul_nonneg (by omega) (by omega); omega
        · by_cases hb : 0 ≤ powerResChar p d (((y : Int) + b3) * ((y : Int) + b4) ^ (d - 1))
          · have : powerResChar p d (((y : Int) + b1) * ((y : Int) + b2) ^ (d - 1)) *
                powerResChar p d (((y : Int) + b3) * ((y : Int) + b4) ^ (d - 1)) ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hb
            have : 0 ≤ (d : Int) * d := Int.mul_nonneg (by omega) (by omega); omega
          · rw [← Int.neg_mul_neg]; exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega))
      rw [sumInt_const] at hle; rw [Int.mul_comm (p : Int)] at hle; exact hle
    have hnon_diag : ∀ b1 b2 b3 b4, b1 < M → b2 < M → b3 < M → b4 < M → ¬ isDiag b1 b2 b3 b4 →
        sumInt p (fun y => δ ((y : Int) + b1) ((y : Int) + b2) * δ ((y : Int) + b3) ((y : Int) + b4)) ≤
        7 * (d : Int) * d * d * d * d * (Nat.sqrt p + 1) := by
      intro b1 b2 b3 b4 h1 h2 h3 h4 hnd
      have hpair_eq : ∀ u v w, u < p → v < p → w < p → v ≠ w →
          sumInt p (fun y => δ ((y : Int) + u) ((y : Int) + u) * δ ((y : Int) + v) ((y : Int) + w)) ≤ (d : Int) * d := by
        intro u v w hu hv hw hvw
        have hsp_le := hsingle_pair v w hv hw hvw
        let y0 := (p - u) % p
        have hy0_lt : y0 < p := Nat.mod_lt _ (by omega)
        have hsame : sumInt p (fun y => if y = y0 then 0 else δ ((y : Int) + u) ((y : Int) + u) * δ ((y : Int) + v) ((y : Int) + w)) =
            ((d : Int) - 1) * sumInt p (fun y => if y = y0 then 0 else δ ((y : Int) + v) ((y : Int) + w)) := by
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro y hy
          by_cases hy0 : y = y0
          · rw [ite_eq_left hy0, ite_eq_left hy0, Int.mul_zero]
          · rw [ite_eq_right hy0, ite_eq_right hy0]
            have hne_mod : ((y : Int) + u) % (p : Int) ≠ 0 := by
              intro h0
              rcases Int.dvd_of_emod_eq_zero h0 with ⟨q, hq'⟩
              by_cases hq0 : q = 0
              · rw [hq0, Int.mul_zero] at hq'
                have hu0 : u = 0 := by omega
                have hy0z : y0 = 0 := by dsimp only [y0]; rw [hu0, Nat.sub_zero, Nat.mod_self]
                omega
              · by_cases hq1 : q = 1
                · rw [hq1, Int.mul_one] at hq'
                  have hy0_eq : y0 = p - u := by dsimp only [y0]; rw [Nat.mod_eq_of_lt (by omega)]
                  omega
                · by_cases hqp : 2 ≤ q
                  · have : (p : Int) * 2 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
                  · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
            have hδ_diag : δ ((y : Int) + u) ((y : Int) + u) = (d : Int) - 1 := by
              dsimp only [δ]
              have hpowd : ((y : Int) + u) * ((y : Int) + u) ^ (d - 1) = ((y : Int) + u) ^ d := by
                have hd' : d = (d - 1) + 1 := by omega
                have hgo : ∀ n, n = d - 1 + 1 → ((y : Int) + u) * ((y : Int) + u) ^ (d - 1) = ((y : Int) + u) ^ n := fun n hn => by rw [hn, Int.pow_succ]; ac_rfl
                exact hgo d hd'
              rw [hpowd]
              dsimp only [powerResChar]
              rw [ite_eq_right (fp_pow_nz hp hne_mod d), ← Int.pow_mul, Nat.mul_div_cancel' hd_dvd,
                  fermat_little_int_nz hp hne_mod, ite_eq_left rfl]
            rw [hδ_diag]
        have hsp1 := sumInt_split_at hy0_lt (fun y => δ ((y : Int) + u) ((y : Int) + u) * δ ((y : Int) + v) ((y : Int) + w))
        have hsp2 := sumInt_split_at hy0_lt (fun y => δ ((y : Int) + v) ((y : Int) + w))
        have hy0_0 : δ ((y0 : Int) + u) ((y0 : Int) + u) = 0 := by
          dsimp only [δ, powerResChar]
          have hy0u : ((y0 : Int) + u) % (p : Int) = 0 := by
            dsimp only [y0]
            by_cases hu0 : u = 0; · rw [hu0, Nat.sub_zero, Nat.mod_self]; simp
            · rw [Nat.mod_eq_of_lt (by omega : p - u < p)]
              have : ((p - u : Nat) : Int) + u = (p : Int) := by omega
              rw [this, Int.emod_self]
          rw [ite_eq_left (by rw [Int.mul_emod, hy0u, Int.zero_mul, Int.zero_emod])]
        rw [hy0_0, Int.zero_mul, Int.add_zero, hsame] at hsp1
        have hr2 := powerResChar_abs_le p d (by omega) (((y0 : Int) + v) * ((y0 : Int) + w) ^ (d - 1))
        dsimp only [δ] at hsp1 hsp2 hsp_le ⊢
        have hle1 : sumInt p (fun y => if y = y0 then 0 else powerResChar p d (((y : Int) + v) * ((y : Int) + w) ^ (d - 1))) ≤ (d : Int) := by omega
        have hle2 : ((d : Int) - 1) * sumInt p (fun y => if y = y0 then 0 else powerResChar p d (((y : Int) + v) * ((y : Int) + w) ^ (d - 1))) ≤
            ((d : Int) - 1) * (d : Int) := Int.mul_le_mul_of_nonneg_left hle1 (by omega)
        have hle3 : ((d : Int) - 1) * (d : Int) ≤ (d : Int) * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hd2_le_7d5 : (d : Int) * d ≤ 7 * (d : Int) * d * d * d * d * (Nat.sqrt p + 1) := by
        have h1 : d * d ≤ 7 * d * d * d * d * d * (Nat.sqrt p + 1) := by
          have h1a : 1 ≤ 7 * d * d * d * (Nat.sqrt p + 1) := by
            have h7d1 : 1 ≤ 7 * d := by omega
            have h7d2 : 1 ≤ 7 * d * d := Nat.mul_le_mul h7d1 (by omega : 1 ≤ d)
            have h7d3 : 1 ≤ 7 * d * d * d := Nat.mul_le_mul h7d2 (by omega : 1 ≤ d)
            exact Nat.mul_le_mul h7d3 (by omega : 1 ≤ Nat.sqrt p + 1)
          have h1b : (d * d) * 1 ≤ (d * d) * (7 * d * d * d * (Nat.sqrt p + 1)) := Nat.mul_le_mul_left (d * d) h1a
          have heq : (d * d) * (7 * d * d * d * (Nat.sqrt p + 1)) = 7 * d * d * d * d * d * (Nat.sqrt p + 1) := by ac_rfl
          omega
        have := Int.ofNat_le.mpr h1; push_cast at this; exact this
      by_cases e12 : b1 = b2
      · subst e12
        have h34 : b3 ≠ b4 := fun h => hnd (Or.inl ⟨rfl, h⟩)
        exact Int.le_trans (hpair_eq b1 b3 b4 (by omega) (by omega) (by omega) h34) hd2_le_7d5
      · by_cases e34 : b3 = b4
        · subst e34
          have hcomm : sumInt p (fun y => δ ((y : Int) + b1) ((y : Int) + b2) * δ ((y : Int) + b3) ((y : Int) + b3)) =
              sumInt p (fun y => δ ((y : Int) + b3) ((y : Int) + b3) * δ ((y : Int) + b1) ((y : Int) + b2)) :=
            sumInt_congr (fun y _ => Int.mul_comm _ _)
          rw [hcomm]
          exact Int.le_trans (hpair_eq b3 b1 b2 (by omega) (by omega) (by omega) e12) hd2_le_7d5
        · -- b1 ≠ b2 and b3 ≠ b4 and {b1, b2} ≠ {b3, b4} => either b1 ∉ {b3, b4} or b2 ∉ {b3, b4}!
          by_cases h1in : b1 ≠ b3 ∧ b1 ≠ b4
          · exact weil_prime_index_quartic_sum_bound hp hd hd_dvd hp_large
              (by omega) (by omega) (by omega) (by omega) e12 h1in.1 h1in.2
          · -- Since b1 ∈ {b3, b4} and ¬ isDiag, b2 ∉ {b3, b4}! Swap (b1, b2) using powerResChar_symm!
            have h2out : b2 ≠ b3 ∧ b2 ≠ b4 := by
              constructor
              · intro e23
                by_cases e13 : b1 = b3; · omega
                · have e14 : b1 = b4 := by omega
                  exact hnd (Or.inr (Or.inr ⟨e14, e23⟩))
              · intro e24
                by_cases e14 : b1 = b4; · omega
                · have e13 : b1 = b3 := by omega
                  exact hnd (Or.inr (Or.inl ⟨e13, e24⟩))
            have hswap : sumInt p (fun y => δ ((y : Int) + b1) ((y : Int) + b2) * δ ((y : Int) + b3) ((y : Int) + b4)) =
                sumInt p (fun y => δ ((y : Int) + b2) ((y : Int) + b1) * δ ((y : Int) + b3) ((y : Int) + b4)) :=
              sumInt_congr (fun y _ => by dsimp only [δ]; rw [powerResChar_symm hp (by omega) hd_dvd])
            rw [hswap]
            exact weil_prime_index_quartic_sum_bound hp hd hd_dvd hp_large
              (by omega) (by omega) (by omega) (by omega) (fun h => e12 h.symm) h2out.1 h2out.2
    -- Sum diagonal + non-diagonal bounds over [0, M)^4!
    have hbound_all : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
          sumInt p (fun y => δ ((y : Int) + b1) ((y : Int) + b2) * δ ((y : Int) + b3) ((y : Int) + b4)))))) ≤
        sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
          ((if b1 = b2 ∧ b3 = b4 then (d : Int) * d * p else 0) +
           (if b1 = b3 ∧ b2 = b4 then (d : Int) * d * p else 0) +
           (if b1 = b4 ∧ b2 = b3 then (d : Int) * d * p else 0)) +
          7 * (d : Int) * d * d * d * d * (Nat.sqrt p + 1))))) := by
      have h7_nn : 0 ≤ 7 * (d : Int) * d * d * d * d * (Nat.sqrt p + 1) := by
        have := Int.natCast_nonneg (7 * d * d * d * d * d * (Nat.sqrt p + 1)); push_cast at this; exact this
      have hd2p_nn : 0 ≤ (d : Int) * d * p := by
        have := Int.natCast_nonneg (d * d * p); push_cast at this; exact this
      apply sumInt_le_sumInt; intro b1 h1
      apply sumInt_le_sumInt; intro b2 h2
      apply sumInt_le_sumInt; intro b3 h3
      apply sumInt_le_sumInt; intro b4 h4
      by_cases hdg : isDiag b1 b2 b3 b4
      · have htr := htriv b1 b2 b3 b4
        rcases hdg with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> (split <;> split <;> split <;> omega)
      · have hnd := hnon_diag b1 b2 b3 b4 h1 h2 h3 h4 hdg
        split <;> split <;> split <;> omega
    -- Evaluate 4-fold sum of RHS = 3 * d^2 * M^2 * p + 7 * d^5 * M^4 * (Nat.sqrt p + 1)!
    have hconst_4 : sumInt M (fun _ => sumInt M (fun _ => sumInt M (fun _ => sumInt M (fun _ =>
        7 * (d : Int) * d * d * d * d * (Nat.sqrt p + 1))))) =
        7 * (d : Int) * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1) := by
      rw [sumInt_const, sumInt_const, sumInt_const, sumInt_const]; ac_rfl
    have hpair_cnt : ∀ (C : Int),
        sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
          if b1 = b2 ∧ b3 = b4 then C else 0)))) = (M : Int) * M * C := by
      intro C
      have h1 : ∀ b1 b2 b3, b1 < M → b2 < M → b3 < M →
          sumInt M (fun b4 => if b1 = b2 ∧ b3 = b4 then C else 0) = if b1 = b2 then C else 0 := by
        intro b1 b2 b3 _ _ h3
        by_cases h12 : b1 = b2
        · rw [ite_eq_left h12, sumInt_split_at h3, ite_eq_left ⟨h12, rfl⟩]
          have hz : sumInt M (fun b4 => if b4 = b3 then 0 else if b1 = b2 ∧ b3 = b4 then C else 0) = 0 := by
            rw [sumInt_congr (g := fun _ => (0 : Int)) (fun b4 _ => by
              by_cases h' : b4 = b3; · rw [ite_eq_left h']
              · rw [ite_eq_right h', ite_eq_right (fun h'' => h' h''.2.symm)]), sumInt_const]; simp
          rw [hz, Int.zero_add]
        · rw [ite_eq_right h12, sumInt_congr (g := fun _ => (0 : Int)) (fun _ _ => ite_eq_right (fun h' => h12 h'.1)), sumInt_const]; simp
      have h2 : ∀ b1 b2, b1 < M → b2 < M →
          sumInt M (fun b3 => sumInt M (fun b4 => if b1 = b2 ∧ b3 = b4 then C else 0)) =
          if b1 = b2 then (M : Int) * C else 0 := by
        intro b1 b2 hb1 hb2; rw [sumInt_congr (fun b3 hb3 => h1 b1 b2 b3 hb1 hb2 hb3), sumInt_const]; split <;> simp
      have h3 : ∀ b1, b1 < M →
          sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 => if b1 = b2 ∧ b3 = b4 then C else 0))) = (M : Int) * C := by
        intro b1 hb1; rw [sumInt_congr (fun b2 hb2 => h2 b1 b2 hb1 hb2), sumInt_split_at hb1, ite_eq_left rfl]
        have hz : sumInt M (fun b2 => if b2 = b1 then 0 else if b1 = b2 then (M : Int) * C else 0) = 0 := by
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun b2 _ => by
            by_cases h' : b2 = b1; · rw [ite_eq_left h']
            · rw [ite_eq_right h', ite_eq_right (fun h'' => h' h''.symm)]), sumInt_const]; simp
        rw [hz, Int.zero_add]
      rw [sumInt_congr h3, sumInt_const]; ac_rfl
    have hD1 := hpair_cnt ((d : Int) * d * p)
    have hD2 : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
        if b1 = b3 ∧ b2 = b4 then (d : Int) * d * p else 0)))) = (M : Int) * M * ((d : Int) * d * p) := by
      rw [sumInt_congr (fun b1 _ => sumInt_comm M M _)]; exact hD1
    have hD3 : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
        if b1 = b4 ∧ b2 = b3 then (d : Int) * d * p else 0)))) = (M : Int) * M * ((d : Int) * d * p) := by
      rw [sumInt_congr (fun b1 _ => sumInt_congr (fun b2 _ => sumInt_comm M M _)),
          sumInt_congr (fun b1 _ => sumInt_comm M M _)]; exact hD1
    have hRHS_eq : sumInt M (fun b1 => sumInt M (fun b2 => sumInt M (fun b3 => sumInt M (fun b4 =>
          ((if b1 = b2 ∧ b3 = b4 then (d : Int) * d * p else 0) +
           (if b1 = b3 ∧ b2 = b4 then (d : Int) * d * p else 0) +
           (if b1 = b4 ∧ b2 = b3 then (d : Int) * d * p else 0)) +
          7 * (d : Int) * d * d * d * d * (Nat.sqrt p + 1))))) =
        3 * (d : Int) * d * M * M * p + 7 * (d : Int) * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1) := by
      simp only [sumInt_add]; rw [hD1, hD2, hD3, hconst_4]
      have h3 : (M : Int) * M * ((d : Int) * d * p) + (M : Int) * M * ((d : Int) * d * p) +
          (M : Int) * M * ((d : Int) * d * p) = 3 * (d : Int) * d * M * M * p := by
        have h1 : (M : Int) * M * ((d : Int) * d * p) = (d : Int) * d * M * M * p := by ac_rfl
        rw [h1]
        have : (3 : Int) = 1 + 1 + 1 := rfl
        rw [this, Int.add_mul, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
            Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]; simp only [Int.one_mul]
      omega
    rw [hRHS_eq] at hbound_all; exact hbound_all
  -- Step 3: Combine Step 1 and Step 2!
  dsimp only [cosetDiscrepancyEnergy]
  have hsum_pt := sumInt_le_sumInt (n := p) hpointwise
  rw [sumInt_add, sumInt_mul_left, sumInt_const] at hsum_pt
  have hd2_nn : 0 ≤ 2 * (d : Int) * d := Int.mul_nonneg (by omega) (by omega)
  have hmul := Int.mul_le_mul_of_nonneg_left hG2_bd hd2_nn
  rw [Int.mul_add] at hmul
  have hT1 : 2 * (d : Int) * d * (3 * (d : Int) * d * M * M * p) = 6 * (d : Int) * d * d * d * M * M * p := by ac_rfl
  have hT2 : 2 * (d : Int) * d * (7 * (d : Int) * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1)) =
      14 * (d : Int) * d * d * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1) := by
    calc 2 * (d : Int) * d * (7 * (d : Int) * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1))
        = (2 * 7) * ((d : Int) * d * d * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1)) := by ac_rfl
      _ = 14 * ((d : Int) * d * d * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1)) := by rfl
      _ = 14 * (d : Int) * d * d * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1) := by ac_rfl
  have hT3 : (p : Int) * (2 * (d : Int) * d) = 2 * (d : Int) * d * p := by ac_rfl
  rw [hT1, hT2] at hmul; rw [hT3] at hsum_pt
  dsimp only at hsum_pt; omega

/-! #### Part 4: Stage-1 Capstone on `u = 3 * p` (General Prime-Index `d` Burgess–Weil Resolution) -/

/-- **Stage-1 Capstone: Unconditional Prime-Index `d` Burgess–Stepanov–Weil Resolution on `u = 3 * p`**:
For **EVERY** prime `p ≥ 5` and **EVERY** prime index `d ∣ p - 1` (`d * k = p - 1`) with
`p ≥ (2 * d² * (d * (2 * d - 1) + 2))²`, if `H₁ = {f i : i < k} ⊆ IsStabilizer (3 * p)` (`f i % 3 = 1`)
has coset representatives `rep : [0, d) → [1, p)` covering `(ℤ/pℤ)ˣ`, and for every hypothetical
least missing prime `r` (`40320 ≤ r < 3*p`, `81 * p ≤ r^2 + 3*r`) there exist parameters
`P, L₁, R, M ≥ 1` (`M ≤ p`) and `P` distinct primes `q₀, ..., q_{P-1} ∈ [L₁, 2 L₁)` with `qᵢ % 3 = 1`
satisfying the purely explicit arithmetic inequality (ZERO character sums, ZERO `cosetDiscrepancyEnergy`!):
  - `2 * L₁ * R < p`,
  - `3 * R + 2 * L₁ * (3 * M + 2) ≤ r`,
  - `2 * (6 * d⁴ * M² * p + 14 * d⁷ * M⁴ * (Nat.sqrt p + 1) + 2 * d² * p) < P * R * M⁴`,
then **`InCleanClosure (3 * p)` is unconditionally FULL!** -/
theorem inCleanClosure_full_of_three_mul_prime_of_prime_index_burgess {p k d : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p) (hd : IsPrime d) (hd_dvd : d ∣ p - 1) (hk1 : 1 ≤ k) (hdk : d * k = p - 1)
    (hp_large : (2 * (d * d * (d * (2 * d - 1) + 2))) * (2 * (d * d * (d * (2 * d - 1) + 2))) ≤ p)
    (f rep : Nat → Nat)
    (hf_stab : ∀ i, i < k → IsStabilizer (3 * p) (f i))
    (hf_mod3 : ∀ i, i < k → f i % 3 = 1)
    (hf_inj_p : ∀ i j, i < k → j < k → f i % p = f j % p → i = j)
    (hf_mul_p : ∀ i j, i < k → j < k → ∃ t, t < k ∧ (f i * f j) % p = f t % p)
    (hrep_cover : ∀ z, 1 ≤ z → z < p → ∃ j t, j < d ∧ t < k ∧ (rep j * (f t % p)) % p = z)
    (hburgess_arith : ∀ r, 40320 ≤ r → r < 3 * p → 81 * p ≤ r * r + 3 * r →
      ∃ P L1 R M : Nat, ∃ q : Nat → Nat,
        1 ≤ P ∧ 1 ≤ L1 ∧ 1 ≤ R ∧ 1 ≤ M ∧ M ≤ p ∧
        2 * L1 * R < p ∧
        3 * R + 2 * L1 * (3 * M + 2) ≤ r ∧
        (∀ i, i < P → IsPrime (q i)) ∧
        (∀ i, i < P → L1 ≤ q i ∧ q i < 2 * L1) ∧
        (∀ i, i < P → q i % 3 = 1) ∧
        (∀ i j, i < P → j < P → q i = q j → i = j) ∧
        2 * (6 * (d : Int) * d * d * d * M * M * p +
             14 * (d : Int) * d * d * d * d * d * d * M * M * M * M * (Nat.sqrt p + 1) +
             2 * (d : Int) * d * p) < (P : Int) * R * M * M * M * M) :
    ∀ x, 1 ≤ x → x < 3 * p → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x := by
  have hh_range : ∀ i, i < k → 1 ≤ f i % p ∧ f i % p < p := by
    intro i hi
    have hst := hf_stab i hi
    have hne0 : f i % p ≠ 0 := by
      intro h0
      have hg : p ∣ Nat.gcd (f i) (3 * p) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_mul_left p 3)
      rw [hst.2.2.1] at hg; have := Nat.le_of_dvd (by decide) hg; omega
    exact ⟨by omega, Nat.mod_lt _ (by have := hp.1; omega)⟩
  have hh_mul : ∀ i j, i < k → j < k → ∃ t, t < k ∧ (f i % p * (f j % p)) % p = f t % p := by
    intro i j hi hj
    rcases hf_mul_p i j hi hj with ⟨t, ht, heq⟩
    refine ⟨t, ht, ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]; exact heq
  apply inCleanClosure_full_of_three_mul_prime_of_burgess_fourth_moment hp hp5 hk1 (by have := hd.1; omega)
    f rep hf_stab hf_mod3 hf_inj_p hf_mul_p hrep_cover
  intro r hr1 hr2 hr3
  rcases hburgess_arith r hr1 hr2 hr3 with
    ⟨P, L1, R, M, q, hP1, hL1, hR1, hM1, hMp, hLRp, hbound_r, hq_prime, hq_range, hq_mod3, hq_inj, harith⟩
  have hW4_bd := burgess_fourth_moment_coset_energy_prime_index hp hd hd_dvd hk1 hdk hp_large hMp
    (fun i => f i % p) rep hh_range hf_inj_p hh_mul hrep_cover
  exact ⟨P, L1, R, M, q, hP1, hL1, hR1, hM1, hLRp, hbound_r, hq_prime, hq_range, hq_mod3, hq_inj, by omega⟩

end OeisA380328
