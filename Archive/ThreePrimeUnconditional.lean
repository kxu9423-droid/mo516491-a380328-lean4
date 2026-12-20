import OeisA380328.SemiprimeSieve
import OeisA380328.StabilizerBootstrap

namespace OeisA380328

/-!
## Section 37: Unconditional Stabilizer Cascade & Complete Resolution of `u = 3 * p`

This module completely resolves `InCleanClosure (3 * p) = (ℤ / 3pℤ)ˣ` for **every** odd prime `p ≥ 3`
with **zero** unproven hypotheses, **zero** character sums, and **zero** index restrictions.

### Proof Architecture (Dirichlet–3-adic Stabilizer Cascade)
Suppose `p ≥ 5` is prime, `u = 3 * p`, and `r` is the least missing unit in `InCleanClosure u`.
By `inCleanClosure_three_mul_prime_obstruction`, we have `40320 ≤ r < p`, `439040 ≤ p`, and
`81 * p ≤ r^2 + 3 * r`, while `isStabilizer_of_le_eight` gives `IsStabilizer u h` for all
`1 ≤ h ≤ 8` coprime to `u`.

1. **Cascade Step (`stabilizer_cascade_step`)**: Assume every `1 ≤ h ≤ B` coprime to `u`
   (`8 ≤ B < p`) lies in `IsStabilizer u`. For any unit `a ∈ [1, u)`:
   - Apply Dirichlet pigeonhole (`exists_eq_of_lt_bound B`) to `i ↦ (B * ((i * a) % u)) / u`
     for `i ∈ {0, …, B}` to obtain `1 ≤ h ≤ B` and `1 ≤ d` with `B * d < u` and
     `(h * a) % u ∈ {d, u - d}`.
   - Factor `h = 3^v * h₀` (`3 ∤ h₀`), so `h₀ ∈ IsStabilizer u`, and set `x = (h₀ * a) % u`.
     Strip common factors of `3` from `(3^v, c, d)` until `v₁ = 0` or `3 ∤ c₁`.
   - If `v₁ = 0` and sign is `+`: `x = d₁ < u / B`, so `(B + 1) * x ≤ 4 * u` immediately.
   - If `v₁ ≥ 1` and `2 * 3^v₁ ≥ B + 1`: pick `h₁ ∈ [1, 3^v₁)` with `h₁ * c₁ ≡ 1 (mod 3^v₁)`;
     then `(h₁ * x) % u = (u ± h₁ * d₁) / 3^v₁ < 2 * u / 3^v₁ ≤ 4 * u / (B + 1)`.
   - If `2 * 3^v₁ ≤ B`: dyadically stretch `d₁` by `2^m` into `B * D < u ≤ 2 * B * D`, and
     apply an explicit closed-form stabilizer `h₂ ∈ {h, 2*h, 4*h : 1 ≤ h ≤ B, 3 ∤ h}` to land
     `((h₂ * 2^m * h₀) * a) % u ≤ 4 * u / (B + 1)`.
2. **Full Cascade (`stabilizer_cascade_to_r`)**: Inducting on `B` from `8` to `r - 1` via
   `isStabilizer_of_coset_bound` proves that **every** unit `1 ≤ s < r` lies in `IsStabilizer u`.
3. **Endgame (`inCleanClosure_full_of_three_mul_prime`)**: Applying `stabilizer_cascade_step`
   once more at `B = r - 1` and `a = r` yields `g ∈ IsStabilizer u` with
   `r * ((g * r) % u) ≤ 4 * u = 12 * p`. Combining with `81 * p ≤ r^2 + 3 * r` forces
   `1 ≤ (g * r) % u < r`, hence `(g * r) % u ∈ InCleanClosure u`. Multiplying by `g⁻¹`
   (`isStabilizer_inv`) puts `r ∈ InCleanClosure u`, contradiction!
-/

/-! ### Part 1: Elementary Helper Lemmas -/

private theorem mmod_l (a b m : Nat) : (a % m * b) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mmod_r (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem gcd_mod_eq_one' {a u : Nat} (h : Nat.gcd a u = 1) :
    Nat.gcd (a % u) u = 1 := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

private theorem inCleanClosure_gcd_eq_one {u a : Nat} (hu : 2 ≤ u) (ha : InCleanClosure u a) :
    Nat.gcd a u = 1 := by
  induction ha with
  | one => exact Nat.gcd_one_left u
  | @of_dvd a0 c0 d0 _ _ hdvd _ ih =>
    have hcop_shift : Nat.gcd (a0 + c0 * u) u = 1 := by
      rw [Nat.gcd_add_mul_right_left]
      exact ih
    have hd_cop : Nat.gcd d0 u = 1 := by
      have hg1 : Nat.gcd d0 u ∣ d0 := Nat.gcd_dvd_left d0 u
      have hg2 : Nat.gcd d0 u ∣ u := Nat.gcd_dvd_right d0 u
      have hg3 : Nat.gcd d0 u ∣ (a0 + c0 * u) := Nat.dvd_trans hg1 hdvd
      have hg4 : Nat.gcd d0 u ∣ Nat.gcd (a0 + c0 * u) u := Nat.dvd_gcd hg3 hg2
      rw [hcop_shift] at hg4
      have hpos : 0 < Nat.gcd d0 u := Nat.gcd_pos_of_pos_right d0 (by omega)
      have hle : Nat.gcd d0 u ≤ 1 := Nat.le_of_dvd (by omega) hg4
      omega
    exact gcd_mod_eq_one' hd_cop
  | @of_mul a0 b0 _ _ _ _ iha ihb =>
    exact gcd_mod_eq_one' (gcd_mul_eq_one (by omega) iha ihb)

private theorem gcd_three_mul_prime_of_lt {p h : Nat} (hp : IsPrime p)
    (hh1 : 1 ≤ h) (hhp : h < p) (hh3 : h % 3 ≠ 0) :
    Nat.gcd h (3 * p) = 1 := by
  have hprime3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2
    · subst h2; rcases hd with ⟨w, hw⟩; omega
    · omega⟩
  have hc3 : Nat.gcd h 3 = 1 := by
    apply gcd_prime_eq_one_of_not_dvd hprime3
    intro hdvd; rcases hdvd with ⟨k, hk⟩; omega
  have hcp : Nat.gcd h p = 1 := by
    apply gcd_prime_eq_one_of_not_dvd hp
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [Nat.gcd_comm]
  exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hc3) (by rw [Nat.gcd_comm]; exact hcp)

private theorem factor_pow_three : ∀ h, 1 ≤ h →
    ∃ v h0, h = 3 ^ v * h0 ∧ h0 % 3 ≠ 0 ∧ 1 ≤ h0 ∧ h0 ≤ h ∧ 3 ^ v ≤ h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    by_cases h3 : n % 3 = 0
    · have hlt : n / 3 < n := by omega
      have hpos : 1 ≤ n / 3 := by omega
      rcases ih (n / 3) hlt hpos with ⟨v, h0, heq, hmod, hh01, hh0le, hp3le⟩
      refine ⟨v + 1, h0, ?_, hmod, hh01, by omega, ?_⟩
      · have hn_eq : n = 3 * (n / 3) := by omega
        calc n = 3 * (n / 3) := hn_eq
          _ = 3 * (3 ^ v * h0) := by rw [heq]
          _ = (3 * 3 ^ v) * h0 := (Nat.mul_assoc _ _ _).symm
          _ = 3 ^ (v + 1) * h0 := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ v) 3]
      · rw [Nat.pow_succ, Nat.mul_comm]
        have : 3 * 3 ^ v ≤ 3 * (n / 3) := Nat.mul_le_mul_left 3 hp3le
        omega
    · refine ⟨0, n, ?_, h3, hn1, Nat.le_refl n, by simp; omega⟩
      simp

private theorem pow_three_pos (v : Nat) : 1 ≤ 3 ^ v :=
  Nat.one_le_pow v 3 (by omega)

private theorem three_dvd_pow_three {v : Nat} (hv : 1 ≤ v) : 3 ∣ 3 ^ v := by
  have hv' : v = (v - 1) + 1 := by omega
  rw [hv', Nat.pow_succ]
  exact Nat.dvd_mul_left 3 (3 ^ (v - 1))

private theorem pow_three_ge_three {v : Nat} (hv : 1 ≤ v) : 3 ≤ 3 ^ v := by
  have hv' : v = (v - 1) + 1 := by omega
  rw [hv', Nat.pow_succ]
  have := pow_three_pos (v - 1)
  omega

private theorem pow_two_mod_three_ne_zero (m : Nat) : (2 ^ m) % 3 ≠ 0 := by
  have hcop2m : Nat.gcd (2 ^ m) 3 = 1 := by
    induction m with
    | zero => simp
    | succ k ihk =>
      rw [Nat.pow_succ]
      exact gcd_mul_eq_one (by omega) ihk (by decide)
  intro h0
  have h3d : 3 ∣ 2 ^ m := Nat.dvd_of_mod_eq_zero h0
  have hg : 3 ∣ Nat.gcd (2 ^ m) 3 := Nat.dvd_gcd h3d (Nat.dvd_refl 3)
  rw [hcop2m] at hg
  have := Nat.le_of_dvd (by omega) hg
  omega

private theorem mul_mod_three_ne_zero {a b : Nat} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    (a * b) % 3 ≠ 0 := by
  rw [Nat.mul_mod]
  have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have h2 : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide

private theorem strip_three_pos {u B x : Nat} :
    ∀ v c d, 3 ^ v * x = c * u + d → 1 ≤ d → B * d < u →
      ∃ v1 c1 d1, v1 ≤ v ∧ 3 ^ v1 * x = c1 * u + d1 ∧ 1 ≤ d1 ∧ B * d1 < u ∧
        (v1 = 0 ∨ c1 % 3 ≠ 0) := by
  intro v
  induction v with
  | zero =>
    intro c d heq hd1 hBd
    exact ⟨0, c, d, Nat.le_refl 0, heq, hd1, hBd, Or.inl rfl⟩
  | succ v ih =>
    intro c d heq hd1 hBd
    by_cases hc3 : c % 3 = 0
    · have hpow : 3 ^ (v + 1) * x = 3 * (3 ^ v * x) := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ v) 3, Nat.mul_assoc]
      have hc_eq : c = 3 * (c / 3) := by omega
      have hd3 : d % 3 = 0 := by
        rw [hpow, hc_eq, Nat.mul_assoc] at heq
        omega
      have hd_eq : d = 3 * (d / 3) := by omega
      have heq' : 3 ^ v * x = (c / 3) * u + (d / 3) := by
        rw [hpow, hc_eq, hd_eq, Nat.mul_assoc] at heq
        omega
      have hd1' : 1 ≤ d / 3 := by omega
      have hBd' : B * (d / 3) < u := by
        have hle : B * (d / 3) ≤ B * d := Nat.mul_le_mul_left B (by omega)
        omega
      rcases ih (c / 3) (d / 3) heq' hd1' hBd' with ⟨v1, c1, d1, hv1, h1, h2, h3, h4⟩
      exact ⟨v1, c1, d1, by omega, h1, h2, h3, h4⟩
    · exact ⟨v + 1, c, d, Nat.le_refl _, heq, hd1, hBd, Or.inr hc3⟩

private theorem strip_three_neg {u B x : Nat} :
    ∀ v c d, 3 ^ v * x + d = c * u → 1 ≤ d → B * d < u →
      ∃ v1 c1 d1, v1 ≤ v ∧ 3 ^ v1 * x + d1 = c1 * u ∧ 1 ≤ d1 ∧ B * d1 < u ∧
        (v1 = 0 ∨ c1 % 3 ≠ 0) := by
  intro v
  induction v with
  | zero =>
    intro c d heq hd1 hBd
    exact ⟨0, c, d, Nat.le_refl 0, heq, hd1, hBd, Or.inl rfl⟩
  | succ v ih =>
    intro c d heq hd1 hBd
    by_cases hc3 : c % 3 = 0
    · have hpow : 3 ^ (v + 1) * x = 3 * (3 ^ v * x) := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ v) 3, Nat.mul_assoc]
      have hc_eq : c = 3 * (c / 3) := by omega
      have hd3 : d % 3 = 0 := by
        rw [hpow, hc_eq, Nat.mul_assoc] at heq
        omega
      have hd_eq : d = 3 * (d / 3) := by omega
      have heq' : 3 ^ v * x + (d / 3) = (c / 3) * u := by
        rw [hpow, hc_eq, hd_eq, Nat.mul_assoc] at heq
        omega
      have hd1' : 1 ≤ d / 3 := by omega
      have hBd' : B * (d / 3) < u := by
        have hle : B * (d / 3) ≤ B * d := Nat.mul_le_mul_left B (by omega)
        omega
      rcases ih (c / 3) (d / 3) heq' hd1' hBd' with ⟨v1, c1, d1, hv1, h1, h2, h3, h4⟩
      exact ⟨v1, c1, d1, by omega, h1, h2, h3, h4⟩
    · exact ⟨v + 1, c, d, Nat.le_refl _, heq, hd1, hBd, Or.inr hc3⟩

private theorem gcd_pow_three_eq_one {a : Nat} (ha3 : a % 3 ≠ 0) :
    ∀ v, Nat.gcd a (3 ^ v) = 1 := by
  have hprime3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2
    · subst h2; rcases hd with ⟨w, hw⟩; omega
    · omega⟩
  have ha_pos : 1 ≤ a := by omega
  have hc3 : Nat.gcd a 3 = 1 := by
    apply gcd_prime_eq_one_of_not_dvd hprime3
    intro hdvd; rcases hdvd with ⟨k, hk⟩; omega
  intro v
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.pow_succ, Nat.gcd_comm]
    exact gcd_mul_eq_one ha_pos (by rw [Nat.gcd_comm]; exact ih) (by rw [Nat.gcd_comm]; exact hc3)

private theorem mod_inv_pow_three {v a : Nat} (hv : 1 ≤ v) (ha3 : a % 3 ≠ 0) :
    ∃ b, 1 ≤ b ∧ b < 3 ^ v ∧ b % 3 ≠ 0 ∧ (b * a) % (3 ^ v) = 1 := by
  let M := 3 ^ v
  have hM3 : 3 ≤ M := pow_three_ge_three hv
  have ha_pos : 1 ≤ a := by omega
  have hcop : Nat.gcd a M = 1 := gcd_pow_three_eq_one ha3 v
  rcases exists_eq_of_lt_bound M (fun k => (a ^ k) % M) (fun k _ => Nat.mod_lt _ (by omega)) with
    ⟨i, j, hij, _, heq⟩
  let d := j - i
  have hd_pos : 1 ≤ d := by omega
  have hj_eq : i + d = j := by omega
  have hcop_pow : ∀ m, Nat.gcd (a ^ m) M = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.pow_succ]
      exact gcd_mul_eq_one (by omega) ihm hcop
  have hd_one : (a ^ d) % M = 1 := by
    have hpow_ge1 : 1 ≤ a ^ d := Nat.one_le_pow d a ha_pos
    have hprod : a ^ j = a ^ i * a ^ d := by rw [← hj_eq, Nat.pow_add]
    have hsub_mod : (a ^ j - a ^ i) % M = 0 := by
      have hle : a ^ i ≤ a ^ j := by rw [hprod]; exact Nat.le_mul_of_pos_right _ hpow_ge1
      have hd1 := Nat.div_add_mod (a ^ i) M
      have hd2 := Nat.div_add_mod (a ^ j) M
      have hdiff : a ^ j - a ^ i = M * (a ^ j / M - a ^ i / M) := by
        rw [Nat.mul_sub]; omega
      rw [hdiff, Nat.mul_mod_right]
    have hdvd : M ∣ a ^ i * (a ^ d - 1) := by
      rw [Nat.mul_sub, Nat.mul_one, ← hprod]
      exact Nat.dvd_of_mod_eq_zero hsub_mod
    have hud : M ∣ (a ^ d - 1) := dvd_of_coprime_mul (hcop_pow i) hdvd
    rcases hud with ⟨t, ht⟩
    have hhd : a ^ d = 1 + t * M := by rw [Nat.mul_comm]; omega
    rw [hhd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < M)]
  let b := (a ^ (d - 1)) % M
  have hba : (b * a) % M = 1 := by
    simp only [b]
    rw [mmod_l]
    have : a ^ (d - 1) * a = a ^ d := by rw [← Nat.pow_succ]; congr 1; omega
    rw [this, hd_one]
  have hb_lt : b < M := Nat.mod_lt _ (by omega)
  have hb_ge1 : 1 ≤ b := by
    by_cases h0 : b = 0
    · rw [h0, Nat.zero_mul, Nat.zero_mod] at hba; omega
    · omega
  have h3_dvd_M : 3 ∣ M := three_dvd_pow_three hv
  have hb3 : b % 3 ≠ 0 := by
    intro h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q1, hq1⟩
    rcases h3_dvd_M with ⟨q2, hq2⟩
    have hdiv := Nat.div_add_mod (b * a) M
    rw [hba, hq1, hq2] at hdiv
    have h1 : 3 ∣ (3 * q2) * (3 * q1 * a / (3 * q2)) := by
      rw [Nat.mul_assoc]; exact Nat.dvd_mul_right 3 _
    have h2 : 3 ∣ 3 * q1 * a := by
      rw [Nat.mul_assoc]; exact Nat.dvd_mul_right 3 _
    have hsub : 3 * q1 * a - 3 * q2 * (3 * q1 * a / (3 * q2)) = 1 := by omega
    have h3_1 : 3 ∣ 1 := hsub ▸ Nat.dvd_sub h2 h1
    have := Nat.le_of_dvd (by omega) h3_1
    omega
  exact ⟨b, hb_ge1, hb_lt, hb3, hba⟩

private theorem dyadic_stretch {u B : Nat} (hB : 1 ≤ B) :
    ∀ n d, u - B * d ≤ n → 1 ≤ d → B * d < u →
      ∃ m, B * (2 ^ m * d) < u ∧ u ≤ 2 * B * (2 ^ m * d) := by
  intro n
  induction n with
  | zero =>
    intro d hle hd1 hBd; omega
  | succ n ih =>
    intro d hle hd1 hBd
    by_cases hdone : u ≤ 2 * B * d
    · exact ⟨0, by simpa using hBd, by simpa using hdone⟩
    · have hBd2 : B * (2 * d) < u := by
        have : B * (2 * d) = 2 * B * d := by
          rw [← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
        omega
      have hinc : B * d < B * (2 * d) := by
        have hpos : 0 < B := by omega
        have : d < 2 * d := by omega
        exact Nat.mul_lt_mul_of_pos_left this hpos
      rcases ih (2 * d) (by omega) (by omega) hBd2 with ⟨m, hlt, hge⟩
      refine ⟨m + 1, ?_, ?_⟩
      · have hpow : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        rwa [hpow]
      · have hpow : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        rwa [hpow]

private theorem mod_three_ne_zero_of_mul_mod_pow_three {v c k t : Nat} (hv : 1 ≤ v)
    (hmod : (c * k) % (3 ^ v) = t) (ht : t % 3 ≠ 0) : k % 3 ≠ 0 := by
  intro hk0
  have h3_dvd_M : 3 ∣ 3 ^ v := three_dvd_pow_three hv
  rcases Nat.dvd_of_mod_eq_zero hk0 with ⟨qk, hqk⟩
  rcases h3_dvd_M with ⟨qM, hqM⟩
  have hdiv := Nat.div_add_mod (c * k) (3 ^ v)
  rw [hmod] at hdiv
  have h1 : 3 ∣ 3 ^ v * (c * k / 3 ^ v) := by
    rw [hqM, Nat.mul_assoc]; exact Nat.dvd_mul_right 3 _
  have h2 : 3 ∣ c * k := by
    rw [hqk, ← Nat.mul_assoc, Nat.mul_comm c 3, Nat.mul_assoc]
    exact Nat.dvd_mul_right 3 _
  have hsub : c * k - 3 ^ v * (c * k / 3 ^ v) = t := by omega
  have h3t : 3 ∣ t := hsub ▸ Nat.dvd_sub h2 h1
  rcases h3t with ⟨qt, hqt⟩
  omega

private theorem mul_reassoc_mid (a b c : Nat) : a * b * c = (a * c) * b := by
  rw [Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_assoc]

/-! ### Part 2: The Dirichlet–3-adic Stabilizer Cascade Step -/

/-- **Theorem 95 (Dirichlet–3-adic Stabilizer Cascade Step on `u = 3 * p`)**:
Let `p ≥ 5` be prime and `8 ≤ B < p`. If every `1 ≤ h ≤ B` coprime to `3 * p` lies in
`IsStabilizer (3 * p)`, then for **every** unit `a ∈ [1, 3 * p)` (`gcd(a, 3 * p) = 1`),
there exists a stabilizer `g` (`IsStabilizer (3 * p) g`) such that
`(B + 1) * ((g * a) % (3 * p)) ≤ 4 * (3 * p)`. -/
theorem stabilizer_cascade_step {p B a : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hB8 : 8 ≤ B) (hBp : B < p)
    (hstab : ∀ h, 1 ≤ h → h ≤ B → Nat.gcd h (3 * p) = 1 → IsStabilizer (3 * p) h)
    (_ha1 : 1 ≤ a) (_hau : a < 3 * p) (ha_cop : Nat.gcd a (3 * p) = 1) :
    ∃ g, IsStabilizer (3 * p) g ∧ (B + 1) * ((g * a) % (3 * p)) ≤ 4 * (3 * p) := by
  let u := 3 * p
  have hu15 : 15 ≤ u := by omega
  have hst_of_leB : ∀ h, 1 ≤ h → h ≤ B → h % 3 ≠ 0 → IsStabilizer u h := fun h h1 hle h3 =>
    hstab h h1 hle (gcd_three_mul_prime_of_lt hp h1 (by omega) h3)
  have hst2 : IsStabilizer u 2 := hst_of_leB 2 (by omega) (by omega) (by omega)
  have hst4 : IsStabilizer u 4 := hst_of_leB 4 (by omega) (by omega) (by omega)
  -- Step 1: Dirichlet Pigeonhole on i ↦ (B * ((i * a) % u)) / u for i ∈ {0, ..., B}
  have hbucket_lt : ∀ i, i ≤ B → (B * ((i * a) % u)) / u < B := by
    intro i _
    have hmod_lt : (i * a) % u < u := Nat.mod_lt _ (by omega)
    have hmul_lt : B * ((i * a) % u) < B * u := Nat.mul_lt_mul_of_pos_left hmod_lt (by omega)
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < u)).2 hmul_lt
  rcases exists_eq_of_lt_bound B (fun i => (B * ((i * a) % u)) / u) hbucket_lt with
    ⟨i, j, hij, hjB, hbeq⟩
  let h := j - i
  have hh1 : 1 ≤ h := by omega
  have hhB : h ≤ B := by omega
  let fi := (i * a) % u
  let fj := (j * a) % u
  have hfi_lt : fi < u := Nat.mod_lt _ (by omega)
  have hfj_lt : fj < u := Nat.mod_lt _ (by omega)
  have hfi_ne_fj : fi ≠ fj := by
    intro heq
    have hha_mod0 : (h * a) % u = 0 := by
      have hj_eq : j = i + h := by omega
      have hmul_eq : j * a = i * a + h * a := by rw [hj_eq, Nat.add_mul]
      have h1 : (i * a) % u = (j * a) % u := heq
      have h2 := Nat.div_add_mod (i * a) u
      have h3 := Nat.div_add_mod (j * a) u
      have hsub : h * a = u * (j * a / u - i * a / u) := by
        rw [Nat.mul_sub]; omega
      rw [hsub, Nat.mul_mod_right]
    have hu_dvd_ha : u ∣ h * a := Nat.dvd_of_mod_eq_zero hha_mod0
    have hu_dvd_h : u ∣ h := by
      rw [Nat.mul_comm] at hu_dvd_ha
      exact dvd_of_coprime_mul ha_cop hu_dvd_ha
    have hu_le_h : u ≤ h := Nat.le_of_dvd (by omega) hu_dvd_h
    omega
  have hpigeon : ∃ d, 1 ≤ d ∧ B * d < u ∧ ((h * a) % u = d ∨ (h * a) % u = u - d) := by
    have hdi := Nat.div_add_mod (B * fi) u
    have hdj := Nat.div_add_mod (B * fj) u
    have hmi : (B * fi) % u < u := Nat.mod_lt _ (by omega)
    have hmj : (B * fj) % u < u := Nat.mod_lt _ (by omega)
    have hqeq : u * (B * fi / u) = u * (B * fj / u) := congrArg (u * ·) hbeq
    have hj_eq : j = i + h := by omega
    have hsum : (fi + (h * a) % u) % u = fj := by
      calc (fi + (h * a) % u) % u
          = ((i * a) % u + (h * a) % u) % u := rfl
        _ = (i * a + h * a) % u := (Nat.add_mod _ _ _).symm
        _ = (j * a) % u := by rw [← Nat.add_mul, ← hj_eq]
        _ = fj := rfl
    have hha_lt : (h * a) % u < u := Nat.mod_lt _ (by omega)
    by_cases hlt : fi < fj
    · let d := fj - fi
      refine ⟨d, by omega, ?_, Or.inl ?_⟩
      · have hBadd : B * d + B * fi = B * fj := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      · by_cases hwrap : fi + (h * a) % u < u
        · rw [Nat.mod_eq_of_lt hwrap] at hsum; omega
        · have hsub_eq : (fi + (h * a) % u) % u = fi + (h * a) % u - u := by
            have h1 : fi + (h * a) % u = (fi + (h * a) % u - u) + 1 * u := by omega
            calc (fi + (h * a) % u) % u
                = ((fi + (h * a) % u - u) + 1 * u) % u := by rw [← h1]
              _ = (fi + (h * a) % u - u) % u := Nat.add_mul_mod_self_right _ _ _
              _ = fi + (h * a) % u - u := Nat.mod_eq_of_lt (by omega)
          rw [hsub_eq] at hsum; omega
    · let d := fi - fj
      refine ⟨d, by omega, ?_, Or.inr ?_⟩
      · have hBadd : B * d + B * fj = B * fi := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      · by_cases hwrap : fi + (h * a) % u < u
        · rw [Nat.mod_eq_of_lt hwrap] at hsum; omega
        · have hsub_eq : (fi + (h * a) % u) % u = fi + (h * a) % u - u := by
            have h1 : fi + (h * a) % u = (fi + (h * a) % u - u) + 1 * u := by omega
            calc (fi + (h * a) % u) % u
                = ((fi + (h * a) % u - u) + 1 * u) % u := by rw [← h1]
              _ = (fi + (h * a) % u - u) % u := Nat.add_mul_mod_self_right _ _ _
              _ = fi + (h * a) % u - u := Nat.mod_eq_of_lt (by omega)
          rw [hsub_eq] at hsum; omega
  rcases hpigeon with ⟨d, hd1, hBd, hsign⟩
  -- Step 2: Factor h = 3^v * h0 with h0 % 3 ≠ 0
  rcases factor_pow_three h hh1 with ⟨v, h0, hh_eq, hh0_mod3, hh01, hh0le, hp3le⟩
  have hst_h0 : IsStabilizer u h0 := hst_of_leB h0 hh01 (by omega) hh0_mod3
  let x := (h0 * a) % u
  have hx_lt : x < u := Nat.mod_lt _ (by omega)
  have h3vx_mod : (3 ^ v * x) % u = (h * a) % u := by
    simp only [x]
    calc (3 ^ v * ((h0 * a) % u)) % u
        = (3 ^ v * (h0 * a)) % u := mmod_r _ _ _
      _ = ((3 ^ v * h0) * a) % u := by rw [← Nat.mul_assoc]
      _ = (h * a) % u := by rw [← hh_eq]
  rcases hsign with hpos_sign | hneg_sign
  · -- ======================== SIGN = +1: (3^v * x) % u = d ========================
    have hdiv_pos : 3 ^ v * x = (3 ^ v * x / u) * u + d := by
      have h1 := Nat.div_add_mod (3 ^ v * x) u
      rw [h3vx_mod, hpos_sign, Nat.mul_comm u] at h1
      omega
    rcases strip_three_pos v (3 ^ v * x / u) d hdiv_pos hd1 hBd with
      ⟨v1, c1, d1, hv1_le, heq1, hd1_pos, hBd1, hv1_case⟩
    have hp3v1_le_B : 3 ^ v1 ≤ B := by
      have hle : 3 ^ v1 ≤ 3 ^ v := Nat.pow_le_pow_right (by omega) hv1_le
      omega
    by_cases hv1_zero : v1 = 0
    · -- Subcase (+, v1 = 0): x = d1 < u / B
      subst hv1_zero
      simp only [Nat.pow_zero, Nat.one_mul] at heq1
      have hc1_zero : c1 = 0 := by
        by_cases h0c : c1 = 0
        · exact h0c
        · have : u ≤ c1 * u := Nat.le_mul_of_pos_left u (by omega)
          omega
      subst hc1_zero
      simp only [Nat.zero_mul, Nat.zero_add] at heq1
      refine ⟨h0, hst_h0, ?_⟩
      show (B + 1) * x ≤ 4 * u
      rw [heq1]
      have h1 : (B + 1) * d1 ≤ (2 * B) * d1 := Nat.mul_le_mul_right d1 (by omega)
      have h2 : (2 * B) * d1 = 2 * (B * d1) := Nat.mul_assoc 2 B d1
      omega
    · -- Subcase (+, v1 ≥ 1, c1 % 3 ≠ 0)
      have hv1_pos : 1 ≤ v1 := by omega
      have hc1_mod3 : c1 % 3 ≠ 0 := by
        rcases hv1_case with h0 | h3
        · exact absurd h0 hv1_zero
        · exact h3
      let M := 3 ^ v1
      have hM_pos : 1 ≤ M := pow_three_pos v1
      have hM3 : 3 ≤ M := pow_three_ge_three hv1_pos
      by_cases hM_big : B + 1 ≤ 2 * M
      · -- Step 3 (+): Large M (2 * M ≥ B + 1)
        rcases mod_inv_pow_three hv1_pos hc1_mod3 with ⟨h1, hh1_ge1, hh1_ltM, hh1_mod3, hh1c⟩
        have hst_h1 : IsStabilizer u h1 := hst_of_leB h1 hh1_ge1 (by omega) hh1_mod3
        let g := (h1 * h0) % u
        have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_h1 hst_h0
        have hga : (g * a) % u = (h1 * x) % u := by
          simp only [g, x]
          calc ((h1 * h0) % u * a) % u
              = ((h1 * h0) * a) % u := mmod_l _ _ _
            _ = (h1 * (h0 * a)) % u := by rw [Nat.mul_assoc]
            _ = (h1 * ((h0 * a) % u)) % u := (mmod_r _ _ _).symm
        have hh1d1_lt : h1 * d1 < u := by
          have h1' : h1 * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 (by omega)
          omega
        have hq_eq : h1 * c1 = (h1 * c1 / M) * M + 1 := by
          have h := Nat.div_add_mod (h1 * c1) M
          rw [hh1c, Nat.mul_comm M] at h; omega
        have hmul_eq : M * (h1 * x) = (h1 * c1 / M) * M * u + (u + h1 * d1) := by
          have h1' : h1 * (M * x) = h1 * (c1 * u + d1) := congrArg (h1 * ·) heq1
          have hL : h1 * (M * x) = M * (h1 * x) := by
            rw [← Nat.mul_assoc, Nat.mul_comm h1 M, Nat.mul_assoc]
          have hR : h1 * (c1 * u + d1) = (h1 * c1) * u + h1 * d1 := by
            rw [Nat.mul_add, Nat.mul_assoc]
          rw [hL, hR, hq_eq, Nat.add_mul, Nat.one_mul] at h1'
          omega
        have hM_dvd : M ∣ (u + h1 * d1) := by
          have h1' : M ∣ M * (h1 * x) := Nat.dvd_mul_right M _
          have h2' : M ∣ (h1 * c1 / M) * M * u := by
            rw [Nat.mul_comm (h1 * c1 / M) M, Nat.mul_assoc]
            exact Nat.dvd_mul_right M _
          have hsub : M * (h1 * x) - (h1 * c1 / M) * M * u = u + h1 * d1 := by omega
          exact hsub ▸ Nat.dvd_sub h1' h2'
        rcases hM_dvd with ⟨y, hy⟩
        have hh1x_eq : h1 * x = (h1 * c1 / M) * u + y := by
          have hL : M * (h1 * x) = M * ((h1 * c1 / M) * u + y) := by
            rw [Nat.mul_add, ← hy, hmul_eq]
            have : M * ((h1 * c1 / M) * u) = (h1 * c1 / M) * M * u := by
              rw [← Nat.mul_assoc, Nat.mul_comm M (h1 * c1 / M)]
            rw [this]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hL
        have hy_lt : y < u := by
          have hMy : M * y < 2 * u := by rw [← hy]; omega
          have h2u : 2 * u < M * u := Nat.mul_lt_mul_of_pos_right (by omega : 2 < M) (by omega)
          exact Nat.lt_of_mul_lt_mul_left (by omega : M * y < M * u)
        have hmod_y : (h1 * x) % u = y := by
          rw [hh1x_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
        refine ⟨g, hst_g, ?_⟩
        rw [hga, hmod_y]
        have h1' : (B + 1) * y ≤ (2 * M) * y := Nat.mul_le_mul_right y hM_big
        have h2' : (2 * M) * y = 2 * (M * y) := Nat.mul_assoc 2 M y
        rw [← hy] at h2'
        omega
      · -- Step 4 (+): Small M (2 * M ≤ B)
        have h2M_le_B : 2 * M ≤ B := by omega
        rcases dyadic_stretch (u := u) (B := B) (by omega) (u - B * d1) d1 (Nat.le_refl _) hd1_pos hBd1 with
          ⟨m, hBD_lt', hu_le_2BD'⟩
        let D := 2 ^ m * d1
        have hBD_lt : B * D < u := hBD_lt'
        have hu_le_2BD : u ≤ 2 * B * D := hu_le_2BD'
        have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
        have hD_lt_u : D < u := by
          have : 1 * D ≤ B * D := Nat.mul_le_mul_right D (by omega)
          omega
        let x' := (2 ^ m * x) % u
        have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow (by omega) hst2 m
        have hMx'_eq : ∃ c', M * x' = c' * u + D ∧ c' % 3 ≠ 0 := by
          have hdiv_2mx := Nat.div_add_mod (2 ^ m * x) u
          have h1 : M * (2 ^ m * x) = (2 ^ m * c1) * u + D := by
            have := congrArg (2 ^ m * ·) heq1
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc,
                ← Nat.mul_assoc (2 ^ m) c1 u] at this
            exact this
          have h2 : M * (2 ^ m * x) = (M * (2 ^ m * x / u)) * u + M * x' := by
            calc M * (2 ^ m * x) = M * (u * (2 ^ m * x / u) + x') := by rw [hdiv_2mx]
              _ = M * (u * (2 ^ m * x / u)) + M * x' := Nat.mul_add _ _ _
              _ = (M * (2 ^ m * x / u)) * u + M * x' := by
                rw [← Nat.mul_assoc, Nat.mul_comm M u, Nat.mul_assoc, Nat.mul_comm u]
          have hle_c : M * (2 ^ m * x / u) ≤ 2 ^ m * c1 := by
            by_cases hgt : 2 ^ m * c1 < M * (2 ^ m * x / u)
            · have : (2 ^ m * c1 + 1) * u ≤ M * (2 ^ m * x / u) * u :=
                Nat.mul_le_mul_right u (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
            · omega
          let c' := 2 ^ m * c1 - M * (2 ^ m * x / u)
          have hc'_eq : M * x' = c' * u + D := by
            have hadd : c' * u + (M * (2 ^ m * x / u)) * u = (2 ^ m * c1) * u := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have hc'_mod3 : c' % 3 ≠ 0 := by
            have hprod_mod3 : (2 ^ m * c1) % 3 ≠ 0 :=
              mul_mod_three_ne_zero (pow_two_mod_three_ne_zero m) hc1_mod3
            rcases three_dvd_pow_three hv1_pos with ⟨qM, hqM⟩
            have hc'_add : c' + 3 * (qM * (2 ^ m * x / u)) = 2 ^ m * c1 := by
              have : M * (2 ^ m * x / u) = 3 * (qM * (2 ^ m * x / u)) := by
                show 3 ^ v1 * (2 ^ m * x / u) = 3 * (qM * (2 ^ m * x / u))
                rw [hqM, Nat.mul_assoc]
              omega
            omega
          exact ⟨c', hc'_eq, hc'_mod3⟩
        rcases hMx'_eq with ⟨c', hMx'_eq, hc'_mod3⟩
        have hexists_h2 : ∃ h2, IsStabilizer u (h2 % u) ∧ (h2 * c') % M = M - 1 ∧
            u ≤ h2 * D ∧ (B + 1) * (h2 * D - u) ≤ 4 * M * u := by
          by_cases hBD1_le : (B + 1) * D ≤ u
          · -- h2 = 4 * k
            have h4c_mod3 : (4 * c') % 3 ≠ 0 := mul_mod_three_ne_zero (by decide) hc'_mod3
            rcases mod_inv_pow_three hv1_pos h4c_mod3 with ⟨inv4c, _, _, _, hinv4c⟩
            let target := ((M - 1) * inv4c) % M
            let kmin := (u + 4 * D - 1) / (4 * D)
            let diff := (target + M - kmin % M) % M
            let k := kmin + diff
            have hkmin_lo : u ≤ 4 * kmin * D := by
              have h1 := Nat.div_add_mod (u + 4 * D - 1) (4 * D)
              have h2 : (u + 4 * D - 1) % (4 * D) < 4 * D := Nat.mod_lt _ (by omega)
              have h3 : 4 * kmin * D = (4 * D) * kmin := mul_reassoc_mid 4 kmin D
              have h1' : (4 * D) * kmin + (u + 4 * D - 1) % (4 * D) = u + 4 * D - 1 := h1
              omega
            have hkmin_pos : 1 ≤ kmin := by
              by_cases hk0 : kmin = 0
              · rw [hk0] at hkmin_lo; simp at hkmin_lo; omega
              · exact Nat.pos_of_ne_zero hk0
            have hkmin_hi : 4 * (kmin - 1) * D < u := by
              have h1 : (4 * D) * kmin + (u + 4 * D - 1) % (4 * D) = u + 4 * D - 1 :=
                Nat.div_add_mod (u + 4 * D - 1) (4 * D)
              have h3 : 4 * kmin * D = (4 * D) * kmin := mul_reassoc_mid 4 kmin D
              have h4 : 4 * (kmin - 1) * D + 4 * D = 4 * kmin * D := by
                have hk1 : (kmin - 1) + 1 = kmin := by omega
                calc 4 * (kmin - 1) * D + 4 * D
                    = (4 * (kmin - 1) + 4) * D := (Nat.add_mul _ _ _).symm
                  _ = 4 * ((kmin - 1) + 1) * D := by rw [show 4 * (kmin - 1) + 4 = 4 * ((kmin - 1) + 1) by omega]
                  _ = 4 * kmin * D := by rw [hk1]
              omega
            have hdiff_lt : diff < M := Nat.mod_lt _ (by omega)
            have hk_le_B : k ≤ B := by
              by_cases hBeven : B % 2 = 0
              · have h1 : 4 * (B / 2) * D = 2 * B * D := by
                  have : 4 * (B / 2) = 2 * B := by omega
                  rw [this]
                have h2 : u + 4 * D - 1 < (B / 2 + 1) * (4 * D) := by
                  have hmul : (B / 2 + 1) * (4 * D) = 4 * (B / 2) * D + 4 * D := by
                    rw [Nat.add_mul, Nat.one_mul]
                    have : (B / 2) * (4 * D) = 4 * (B / 2) * D := by
                      rw [← Nat.mul_assoc, Nat.mul_comm (B / 2) 4]
                    rw [this]
                  omega
                have hdiv_lt : kmin < B / 2 + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * D)).2 h2
                omega
              · have h1 : 2 * B * D ≤ 4 * (B / 2 + 1) * D :=
                  Nat.mul_le_mul_right D (by omega : 2 * B ≤ 4 * (B / 2 + 1))
                have h2 : u + 4 * D - 1 < (B / 2 + 2) * (4 * D) := by
                  have hmul : (B / 2 + 2) * (4 * D) = 4 * (B / 2 + 1) * D + 4 * D := by
                    have : B / 2 + 2 = (B / 2 + 1) + 1 := by omega
                    rw [this, Nat.add_mul, Nat.one_mul]
                    have : (B / 2 + 1) * (4 * D) = 4 * (B / 2 + 1) * D := by
                      rw [← Nat.mul_assoc, Nat.mul_comm (B / 2 + 1) 4]
                    rw [this]
                  omega
                have hdiv_lt : kmin < B / 2 + 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * D)).2 h2
                omega
            have hk_modM : k % M = target := by
              have h1 : (kmin + (target + M - kmin % M)) % M = target := by
                have hdiv := Nat.div_add_mod kmin M
                have hlt : kmin % M < M := Nat.mod_lt _ (by omega)
                have hsum : kmin + (target + M - kmin % M) = target + (kmin / M + 1) * M := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (kmin / M) M]; omega
                rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
              calc k % M = (kmin + (target + M - kmin % M) % M) % M := rfl
                _ = (kmin + (target + M - kmin % M)) % M := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                _ = target := h1
            have h4kc : (4 * k * c') % M = M - 1 := by
              calc (4 * k * c') % M = (k * (4 * c')) % M := by
                    rw [Nat.mul_comm 4 k, Nat.mul_assoc]
                _ = (k % M * (4 * c')) % M := (mmod_l _ _ _).symm
                _ = (target * (4 * c')) % M := by rw [hk_modM]
                _ = (((M - 1) * inv4c) % M * (4 * c')) % M := rfl
                _ = ((M - 1) * (inv4c * (4 * c'))) % M := by rw [mmod_l, Nat.mul_assoc]
                _ = ((M - 1) * ((inv4c * (4 * c')) % M)) % M := (mmod_r _ _ _).symm
                _ = ((M - 1) * 1) % M := by rw [hinv4c]
                _ = M - 1 := by rw [Nat.mul_one]; exact Nat.mod_eq_of_lt (by omega)
            have hM1_mod3 : (M - 1) % 3 ≠ 0 := by
              rcases three_dvd_pow_three hv1_pos with ⟨qM, hqM⟩
              have hMeq : M = 3 * qM := hqM
              omega
            have hk_mod3 : k % 3 ≠ 0 := by
              have hre : ((4 * c') * k) % M = M - 1 := by
                rw [Nat.mul_comm (4 * c') k, ← Nat.mul_assoc, Nat.mul_comm k 4]; exact h4kc
              exact mod_three_ne_zero_of_mul_mod_pow_three hv1_pos hre hM1_mod3
            have hst_k : IsStabilizer u k := hst_of_leB k (by omega) hk_le_B hk_mod3
            have hst_4k : IsStabilizer u ((4 * k) % u) := isStabilizer_mul (by omega) hst4 hst_k
            have h4kD_ge : u ≤ 4 * k * D := by
              have : 4 * kmin * D ≤ 4 * k * D :=
                Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 (by omega : kmin ≤ k))
              omega
            have hdiff_bound : 4 * k * D - u ≤ 4 * M * D := by
              have h1 : k ≤ (kmin - 1) + M := by omega
              have h2 : 4 * k * D ≤ 4 * ((kmin - 1) + M) * D :=
                Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 h1)
              have h3 : 4 * ((kmin - 1) + M) * D = 4 * (kmin - 1) * D + 4 * M * D := by
                rw [Nat.mul_add, Nat.add_mul]
              omega
            refine ⟨4 * k, hst_4k, h4kc, h4kD_ge, ?_⟩
            have hstep1 : (B + 1) * (4 * k * D - u) ≤ (B + 1) * (4 * M * D) :=
              Nat.mul_le_mul_left (B + 1) hdiff_bound
            have hstep2 : (B + 1) * (4 * M * D) = (4 * M) * ((B + 1) * D) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) (4 * M), Nat.mul_assoc]
            have hstep3 : (4 * M) * ((B + 1) * D) ≤ (4 * M) * u :=
              Nat.mul_le_mul_left (4 * M) hBD1_le
            omega
          · -- (B + 1) * D > u: use h2 = 2 * k
            have h2c_mod3 : (2 * c') % 3 ≠ 0 := mul_mod_three_ne_zero (by decide) hc'_mod3
            rcases mod_inv_pow_three hv1_pos h2c_mod3 with ⟨inv2c, _, _, _, hinv2c⟩
            let target := ((M - 1) * inv2c) % M
            let kmin := (u + 2 * D - 1) / (2 * D)
            let diff := (target + M - kmin % M) % M
            let k := kmin + diff
            have hkmin_lo : u ≤ 2 * kmin * D := by
              have h1 : (2 * D) * kmin + (u + 2 * D - 1) % (2 * D) = u + 2 * D - 1 :=
                Nat.div_add_mod (u + 2 * D - 1) (2 * D)
              have h2 : (u + 2 * D - 1) % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
              have h3 : 2 * kmin * D = (2 * D) * kmin := mul_reassoc_mid 2 kmin D
              omega
            have hkmin_pos : 1 ≤ kmin := by
              by_cases hk0 : kmin = 0
              · rw [hk0] at hkmin_lo; simp at hkmin_lo; omega
              · exact Nat.pos_of_ne_zero hk0
            have hkmin_hi : 2 * (kmin - 1) * D < u := by
              have h1 : (2 * D) * kmin + (u + 2 * D - 1) % (2 * D) = u + 2 * D - 1 :=
                Nat.div_add_mod (u + 2 * D - 1) (2 * D)
              have h3 : 2 * kmin * D = (2 * D) * kmin := mul_reassoc_mid 2 kmin D
              have h4 : 2 * (kmin - 1) * D + 2 * D = 2 * kmin * D := by
                have hk1 : (kmin - 1) + 1 = kmin := by omega
                calc 2 * (kmin - 1) * D + 2 * D
                    = (2 * (kmin - 1) + 2) * D := (Nat.add_mul _ _ _).symm
                  _ = 2 * ((kmin - 1) + 1) * D := by rw [show 2 * (kmin - 1) + 2 = 2 * ((kmin - 1) + 1) by omega]
                  _ = 2 * kmin * D := by rw [hk1]
              omega
            have hdiff_lt : diff < M := Nat.mod_lt _ (by omega)
            have hk_le_B : k ≤ B := by
              have h1 : u < (B + 1) * D := by omega
              by_cases hBodd : B % 2 = 1
              · have heq : 2 * ((B + 1) / 2) * D = (B + 1) * D := by
                  have : 2 * ((B + 1) / 2) = B + 1 := by omega
                  rw [this]
                have h2 : u + 2 * D - 1 < ((B + 1) / 2 + 1) * (2 * D) := by
                  have hmul : ((B + 1) / 2 + 1) * (2 * D) = 2 * ((B + 1) / 2) * D + 2 * D := by
                    rw [Nat.add_mul, Nat.one_mul]
                    have : ((B + 1) / 2) * (2 * D) = 2 * ((B + 1) / 2) * D := by
                      rw [← Nat.mul_assoc, Nat.mul_comm ((B + 1) / 2) 2]
                    rw [this]
                  omega
                have hdiv_lt : kmin < (B + 1) / 2 + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * D)).2 h2
                omega
              · have hge : (B + 1) * D ≤ 2 * (B / 2 + 1) * D :=
                  Nat.mul_le_mul_right D (by omega : B + 1 ≤ 2 * (B / 2 + 1))
                have h2 : u + 2 * D - 1 < (B / 2 + 2) * (2 * D) := by
                  have hmul : (B / 2 + 2) * (2 * D) = 2 * (B / 2 + 1) * D + 2 * D := by
                    have : B / 2 + 2 = (B / 2 + 1) + 1 := by omega
                    rw [this, Nat.add_mul, Nat.one_mul]
                    have : (B / 2 + 1) * (2 * D) = 2 * (B / 2 + 1) * D := by
                      rw [← Nat.mul_assoc, Nat.mul_comm (B / 2 + 1) 2]
                    rw [this]
                  omega
                have hdiv_lt : kmin < B / 2 + 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * D)).2 h2
                omega
            have hk_modM : k % M = target := by
              have h1 : (kmin + (target + M - kmin % M)) % M = target := by
                have hdiv := Nat.div_add_mod kmin M
                have hlt : kmin % M < M := Nat.mod_lt _ (by omega)
                have hsum : kmin + (target + M - kmin % M) = target + (kmin / M + 1) * M := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (kmin / M) M]; omega
                rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
              calc k % M = (kmin + (target + M - kmin % M) % M) % M := rfl
                _ = (kmin + (target + M - kmin % M)) % M := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                _ = target := h1
            have h2kc : (2 * k * c') % M = M - 1 := by
              calc (2 * k * c') % M = (k * (2 * c')) % M := by
                    rw [Nat.mul_comm 2 k, Nat.mul_assoc]
                _ = (k % M * (2 * c')) % M := (mmod_l _ _ _).symm
                _ = (target * (2 * c')) % M := by rw [hk_modM]
                _ = (((M - 1) * inv2c) % M * (2 * c')) % M := rfl
                _ = ((M - 1) * (inv2c * (2 * c'))) % M := by rw [mmod_l, Nat.mul_assoc]
                _ = ((M - 1) * ((inv2c * (2 * c')) % M)) % M := (mmod_r _ _ _).symm
                _ = ((M - 1) * 1) % M := by rw [hinv2c]
                _ = M - 1 := by rw [Nat.mul_one]; exact Nat.mod_eq_of_lt (by omega)
            have hM1_mod3 : (M - 1) % 3 ≠ 0 := by
              rcases three_dvd_pow_three hv1_pos with ⟨qM, hqM⟩
              have hMeq : M = 3 * qM := hqM
              omega
            have hk_mod3 : k % 3 ≠ 0 := by
              have hre : ((2 * c') * k) % M = M - 1 := by
                rw [Nat.mul_comm (2 * c') k, ← Nat.mul_assoc, Nat.mul_comm k 2]; exact h2kc
              exact mod_three_ne_zero_of_mul_mod_pow_three hv1_pos hre hM1_mod3
            have hst_k : IsStabilizer u k := hst_of_leB k (by omega) hk_le_B hk_mod3
            have hst_2k : IsStabilizer u ((2 * k) % u) := isStabilizer_mul (by omega) hst2 hst_k
            have h2kD_ge : u ≤ 2 * k * D := by
              have : 2 * kmin * D ≤ 2 * k * D :=
                Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega : kmin ≤ k))
              omega
            have hdiff_bound : 2 * k * D - u ≤ 2 * M * D := by
              have h1 : k ≤ (kmin - 1) + M := by omega
              have h2 : 2 * k * D ≤ 2 * ((kmin - 1) + M) * D :=
                Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 h1)
              have h3 : 2 * ((kmin - 1) + M) * D = 2 * (kmin - 1) * D + 2 * M * D := by
                rw [Nat.mul_add, Nat.add_mul]
              omega
            refine ⟨2 * k, hst_2k, h2kc, h2kD_ge, ?_⟩
            have hstep1 : (B + 1) * (2 * k * D - u) ≤ (B + 1) * (2 * M * D) :=
              Nat.mul_le_mul_left (B + 1) hdiff_bound
            have hstep2 : (B + 1) * (2 * M * D) ≤ (2 * B) * (2 * M * D) :=
              Nat.mul_le_mul_right (2 * M * D) (by omega)
            have hstep3 : (2 * B) * (2 * M * D) = (4 * M) * (B * D) := by
              calc (2 * B) * (2 * M * D) = 2 * (B * (2 * (M * D))) := by
                    rw [Nat.mul_assoc, Nat.mul_assoc]
                _ = 2 * (2 * (M * (B * D))) := by
                    congr 1
                    rw [← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc,
                        ← Nat.mul_assoc B M D, Nat.mul_comm B M, Nat.mul_assoc]
                _ = (4 * M) * (B * D) := by
                    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
            have hstep4 : (4 * M) * (B * D) ≤ (4 * M) * u :=
              Nat.mul_le_mul_left (4 * M) (Nat.le_of_lt hBD_lt)
            omega
        rcases hexists_h2 with ⟨h2, hst_h2, hh2c, hu_le_h2D, hbound_h2⟩
        let g1 := ((2 ^ m % u) * h0) % u
        have hst_g1 : IsStabilizer u g1 := isStabilizer_mul (by omega) hst_2m hst_h0
        let g := ((h2 % u) * g1) % u
        have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_h2 hst_g1
        have hga : (g * a) % u = (h2 * x') % u := by
          simp only [g, g1, x', x]
          have hstepA : (((2 ^ m % u) * h0) % u * a) % u = (2 ^ m * ((h0 * a) % u)) % u := by
            calc (((2 ^ m % u) * h0) % u * a) % u
                = ((2 ^ m % u * h0) * a) % u := mmod_l _ _ _
              _ = ((2 ^ m % u) * (h0 * a)) % u := by rw [Nat.mul_assoc]
              _ = (2 ^ m * (h0 * a)) % u := mmod_l _ _ _
              _ = (2 ^ m * ((h0 * a) % u)) % u := (mmod_r _ _ _).symm
          calc (((h2 % u) * (((2 ^ m % u) * h0) % u)) % u * a) % u
              = ((h2 % u * (((2 ^ m % u) * h0) % u)) * a) % u := mmod_l _ _ _
            _ = ((h2 % u) * ((((2 ^ m % u) * h0) % u) * a)) % u := by rw [Nat.mul_assoc]
            _ = ((h2 % u) * (((((2 ^ m % u) * h0) % u) * a) % u)) % u := (mmod_r _ _ _).symm
            _ = ((h2 % u) * ((2 ^ m * ((h0 * a) % u)) % u)) % u := by rw [hstepA]
            _ = (h2 * ((2 ^ m * ((h0 * a) % u)) % u)) % u := mmod_l _ _ _
        have hq_eq : h2 * c' = (h2 * c' / M) * M + (M - 1) := by
          have h := Nat.div_add_mod (h2 * c') M
          rw [hh2c, Nat.mul_comm M] at h; omega
        have hmul_eq : M * (h2 * x') = (h2 * c' / M + 1) * M * u + (h2 * D - u) := by
          have h1' : h2 * (M * x') = h2 * (c' * u + D) := congrArg (h2 * ·) hMx'_eq
          have hL : h2 * (M * x') = M * (h2 * x') := by
            rw [← Nat.mul_assoc, Nat.mul_comm h2 M, Nat.mul_assoc]
          have hR : h2 * (c' * u + D) = (h2 * c') * u + h2 * D := by
            rw [Nat.mul_add, Nat.mul_assoc]
          have hsplit : (h2 * c' / M + 1) * M * u = ((h2 * c' / M) * M + (M - 1)) * u + u := by
            have : (h2 * c' / M + 1) * M = (h2 * c' / M) * M + (M - 1) + 1 := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [this, Nat.add_mul, Nat.one_mul]
          rw [hL, hR, hq_eq] at h1'
          omega
        have hM_dvd : M ∣ (h2 * D - u) := by
          have h1' : M ∣ M * (h2 * x') := Nat.dvd_mul_right M _
          have h2' : M ∣ (h2 * c' / M + 1) * M * u := by
            rw [Nat.mul_comm (h2 * c' / M + 1) M, Nat.mul_assoc]
            exact Nat.dvd_mul_right M _
          have hsub : M * (h2 * x') - (h2 * c' / M + 1) * M * u = h2 * D - u := by omega
          exact hsub ▸ Nat.dvd_sub h1' h2'
        rcases hM_dvd with ⟨y, hy⟩
        have hh2x'_eq : h2 * x' = (h2 * c' / M + 1) * u + y := by
          have hL : M * (h2 * x') = M * ((h2 * c' / M + 1) * u + y) := by
            rw [Nat.mul_add, ← hy, hmul_eq]
            have : M * ((h2 * c' / M + 1) * u) = (h2 * c' / M + 1) * M * u := by
              rw [← Nat.mul_assoc, Nat.mul_comm M (h2 * c' / M + 1)]
            rw [this]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hL
        have hBy_le : (B + 1) * y ≤ 4 * u := by
          have h1 : M * ((B + 1) * y) = (B + 1) * (M * y) := by
            rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
          have h2 : (B + 1) * (M * y) ≤ M * (4 * u) := by
            rw [← hy]
            have : 4 * M * u = M * (4 * u) := by
              rw [Nat.mul_comm 4 M, Nat.mul_assoc]
            omega
          exact Nat.le_of_mul_le_mul_left (by omega : M * ((B + 1) * y) ≤ M * (4 * u)) (by omega : 0 < M)
        have hy_lt : y < u := by
          have h1 : 5 * y ≤ (B + 1) * y := Nat.mul_le_mul_right y (by omega)
          omega
        have hmod_y : (h2 * x') % u = y := by
          rw [hh2x'_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
        refine ⟨g, hst_g, ?_⟩
        rw [hga, hmod_y]
        exact hBy_le
  · -- ======================== SIGN = -1: (3^v * x) % u = u - d ========================
    have hd_lt_u : d < u := by
      have : 1 * d ≤ B * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hdiv_neg : 3 ^ v * x + d = (3 ^ v * x / u + 1) * u := by
      have h1 := Nat.div_add_mod (3 ^ v * x) u
      rw [h3vx_mod, hneg_sign, Nat.mul_comm u] at h1
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rcases strip_three_neg v (3 ^ v * x / u + 1) d hdiv_neg hd1 hBd with
      ⟨v1, c1, d1, hv1_le, heq1, hd1_pos, hBd1, hv1_case⟩
    have hp3v1_le_B : 3 ^ v1 ≤ B := by
      have hle : 3 ^ v1 ≤ 3 ^ v := Nat.pow_le_pow_right (by omega) hv1_le
      omega
    by_cases hv1_zero : v1 = 0
    · -- Subcase (-, v1 = 0): x + d1 = c1 * u => c1 = 1, x = u - d1
      subst hv1_zero
      simp only [Nat.pow_zero, Nat.one_mul] at heq1
      have hd1_lt_u : d1 < u := by
        have : 1 * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 (by omega)
        omega
      have hc1_eq1 : c1 = 1 := by
        by_cases h0c : c1 = 0
        · rw [h0c] at heq1; simp at heq1; omega
        · by_cases h2c : 2 ≤ c1
          · have : 2 * u ≤ c1 * u := Nat.mul_le_mul_right u h2c
            omega
          · omega
      subst hc1_eq1
      simp only [Nat.one_mul] at heq1
      rcases dyadic_stretch (u := u) (B := B) (by omega) (u - B * d1) d1 (Nat.le_refl _) hd1_pos hBd1 with
        ⟨m, hBD_lt', hu_le_2BD'⟩
      let D := 2 ^ m * d1
      have hBD_lt : B * D < u := hBD_lt'
      have hu_le_2BD : u ≤ 2 * B * D := hu_le_2BD'
      have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
      have hD_lt_u : D < u := by
        have : 1 * D ≤ B * D := Nat.mul_le_mul_right D (by omega)
        omega
      let x' := (2 ^ m * x) % u
      have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow (by omega) hst2 m
      have hx'_eq : x' = u - D := by
        have h1 : 2 ^ m * x + D = 2 ^ m * u := by
          have := congrArg (2 ^ m * ·) heq1
          rwa [Nat.mul_add] at this
        have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        have hdecomp : 2 ^ m * x = (u - D) + (2 ^ m - 1) * u := by
          have hsub : (2 ^ m - 1) * u + u = 2 ^ m * u := by
            have : (2 ^ m - 1) + 1 = 2 ^ m := by omega
            calc (2 ^ m - 1) * u + u = (2 ^ m - 1) * u + 1 * u := by rw [Nat.one_mul]
              _ = ((2 ^ m - 1) + 1) * u := (Nat.add_mul _ _ _).symm
              _ = 2 ^ m * u := by rw [this]
          omega
        show (2 ^ m * x) % u = u - D
        rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hexists_h2 : ∃ h2, IsStabilizer u (h2 % u) ∧ h2 * D < u ∧
          (B + 1) * (u - h2 * D) ≤ 4 * u := by
        by_cases hBD1_le : (B + 1) * D ≤ u
        · let kmax := (u - 1) / (2 * D)
          let k := if kmax % 3 = 0 then kmax - 1 else kmax
          have hkmax_lo : 2 * kmax * D < u := by
            have h1 : (2 * D) * kmax + (u - 1) % (2 * D) = u - 1 := Nat.div_add_mod (u - 1) (2 * D)
            have h3 : 2 * kmax * D = (2 * D) * kmax := mul_reassoc_mid 2 kmax D
            omega
          have hkmax_hi : u ≤ 2 * (kmax + 1) * D := by
            have h1 : (2 * D) * kmax + (u - 1) % (2 * D) = u - 1 := Nat.div_add_mod (u - 1) (2 * D)
            have h2 : (u - 1) % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
            have h3 : 2 * (kmax + 1) * D = (2 * D) * kmax + 2 * D := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, mul_reassoc_mid 2 kmax D]
            omega
          have hkmax_ge4 : 4 ≤ kmax := by
            by_cases hlt : kmax < 4
            · have hle : 2 * (kmax + 1) * D ≤ 8 * D :=
                Nat.mul_le_mul_right D (by omega : 2 * (kmax + 1) ≤ 8)
              have h8 : 8 * D ≤ B * D := Nat.mul_le_mul_right D hB8
              omega
            · omega
          have hkmax_le_B : kmax ≤ B := by
            by_cases hgt : B < kmax
            · have h1 : 2 * (B + 1) * D ≤ 2 * kmax * D :=
                Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
              have h2 : 2 * B * D ≤ 2 * (B + 1) * D :=
                Nat.mul_le_mul_right D (by omega)
              omega
            · omega
          have hk_ge1 : 1 ≤ k := by simp only [k]; split <;> omega
          have hk_le_B : k ≤ B := by simp only [k]; split <;> omega
          have hk_mod3 : k % 3 ≠ 0 := by simp only [k]; split <;> omega
          have hst_k : IsStabilizer u k := hst_of_leB k hk_ge1 hk_le_B hk_mod3
          have hst_2k : IsStabilizer u ((2 * k) % u) := isStabilizer_mul (by omega) hst2 hst_k
          have h2kD_lt : 2 * k * D < u := by
            have hle : 2 * k * D ≤ 2 * kmax * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by simp only [k]; split <;> omega))
            omega
          have hgap : u - 2 * k * D ≤ 4 * D := by
            have hk_ge : kmax - 1 ≤ k := by simp only [k]; split <;> omega
            have h1 : 2 * (kmax - 1) * D ≤ 2 * k * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hk_ge)
            have h2 : 2 * (kmax - 1) * D + 4 * D = 2 * (kmax + 1) * D := by
              have : (kmax - 1) + 2 = kmax + 1 := by omega
              calc 2 * (kmax - 1) * D + 4 * D = (2 * (kmax - 1) + 4) * D := (Nat.add_mul _ _ _).symm
                _ = 2 * ((kmax - 1) + 2) * D := by rw [show 2 * (kmax - 1) + 4 = 2 * ((kmax - 1) + 2) by omega]
                _ = 2 * (kmax + 1) * D := by rw [this]
            omega
          refine ⟨2 * k, hst_2k, h2kD_lt, ?_⟩
          have h1 : (B + 1) * (u - 2 * k * D) ≤ (B + 1) * (4 * D) :=
            Nat.mul_le_mul_left (B + 1) hgap
          have h2 : (B + 1) * (4 * D) = 4 * ((B + 1) * D) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) 4, Nat.mul_assoc]
          omega
        · let h2 := if B % 3 = 0 then B - 1 else B
          have hh2_ge1 : 1 ≤ h2 := by simp only [h2]; split <;> omega
          have hh2_le_B : h2 ≤ B := by simp only [h2]; split <;> omega
          have hh2_mod3 : h2 % 3 ≠ 0 := by simp only [h2]; split <;> omega
          have hst_h2 : IsStabilizer u h2 := hst_of_leB h2 hh2_ge1 hh2_le_B hh2_mod3
          have hh2_mod : h2 % u = h2 := Nat.mod_eq_of_lt (by omega)
          have hh2D_lt : h2 * D < u := by
            have : h2 * D ≤ B * D := Nat.mul_le_mul_right D hh2_le_B
            omega
          refine ⟨h2, by rwa [hh2_mod], hh2D_lt, ?_⟩
          have hh2_ge : B - 1 ≤ h2 := by simp only [h2]; split <;> omega
          have h1 : (B - 1) * D ≤ h2 * D := Nat.mul_le_mul_right D hh2_ge
          have h2' : (B + 1) * (u - h2 * D) ≤ (B + 1) * (u - (B - 1) * D) :=
            Nat.mul_le_mul_left (B + 1) (by omega)
          have h3 : (B + 1) * (u - (B - 1) * D) + (B - 1) * ((B + 1) * D) = (B + 1) * u := by
            have hmul : (B + 1) * ((B - 1) * D) = (B - 1) * ((B + 1) * D) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (B + 1) (B - 1), Nat.mul_assoc]
            rw [← hmul, ← Nat.mul_add]
            congr 1; omega
          have h4 : (B - 1) * u ≤ (B - 1) * ((B + 1) * D) :=
            Nat.mul_le_mul_left (B - 1) (by omega)
          have h5 : (B - 1) * u + 2 * u = (B + 1) * u := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
      rcases hexists_h2 with ⟨h2, hst_h2, hh2D_lt, hbound_h2⟩
      let g1 := ((2 ^ m % u) * h0) % u
      have hst_g1 : IsStabilizer u g1 := isStabilizer_mul (by omega) hst_2m hst_h0
      let g := ((h2 % u) * g1) % u
      have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_h2 hst_g1
      have hga : (g * a) % u = (h2 * x') % u := by
        simp only [g, g1, x', x]
        have hstepA : (((2 ^ m % u) * h0) % u * a) % u = (2 ^ m * ((h0 * a) % u)) % u := by
          calc (((2 ^ m % u) * h0) % u * a) % u
              = ((2 ^ m % u * h0) * a) % u := mmod_l _ _ _
            _ = ((2 ^ m % u) * (h0 * a)) % u := by rw [Nat.mul_assoc]
            _ = (2 ^ m * (h0 * a)) % u := mmod_l _ _ _
            _ = (2 ^ m * ((h0 * a) % u)) % u := (mmod_r _ _ _).symm
        calc (((h2 % u) * (((2 ^ m % u) * h0) % u)) % u * a) % u
            = ((h2 % u * (((2 ^ m % u) * h0) % u)) * a) % u := mmod_l _ _ _
          _ = ((h2 % u) * ((((2 ^ m % u) * h0) % u) * a)) % u := by rw [Nat.mul_assoc]
          _ = ((h2 % u) * (((((2 ^ m % u) * h0) % u) * a) % u)) % u := (mmod_r _ _ _).symm
          _ = ((h2 % u) * ((2 ^ m * ((h0 * a) % u)) % u)) % u := by rw [hstepA]
          _ = (h2 * ((2 ^ m * ((h0 * a) % u)) % u)) % u := mmod_l _ _ _
      have hh2_pos : 1 ≤ h2 := by
        by_cases h02 : h2 = 0
        · rw [h02, Nat.zero_mod] at hst_h2; have := hst_h2.1; omega
        · omega
      have hmod_h2x' : (h2 * x') % u = u - h2 * D := by
        rw [hx'_eq]
        have hsum : h2 * (u - D) + h2 * D = h2 * u := by
          rw [← Nat.mul_add]; congr 1; omega
        have hdecomp : h2 * (u - D) = (u - h2 * D) + (h2 - 1) * u := by
          have hsub : (h2 - 1) * u + u = h2 * u := by
            have : (h2 - 1) + 1 = h2 := by omega
            calc (h2 - 1) * u + u = (h2 - 1) * u + 1 * u := by rw [Nat.one_mul]
              _ = ((h2 - 1) + 1) * u := (Nat.add_mul _ _ _).symm
              _ = h2 * u := by rw [this]
          omega
        have hlt_u : u - h2 * D < u := by
          have hpos : 1 ≤ h2 * D := Nat.mul_pos hh2_pos hD_pos
          omega
        rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_u]
      refine ⟨g, hst_g, ?_⟩
      rw [hga, hmod_h2x']
      exact hbound_h2
    · -- Subcase (-, v1 ≥ 1, c1 % 3 ≠ 0)
      have hv1_pos : 1 ≤ v1 := by omega
      have hc1_mod3 : c1 % 3 ≠ 0 := by
        rcases hv1_case with h0 | h3
        · exact absurd h0 hv1_zero
        · exact h3
      let M := 3 ^ v1
      have hM_pos : 1 ≤ M := pow_three_pos v1
      have hM3 : 3 ≤ M := pow_three_ge_three hv1_pos
      by_cases hM_big : B + 1 ≤ 2 * M
      · -- Step 3 (-): Large M (2 * M ≥ B + 1)
        rcases mod_inv_pow_three hv1_pos hc1_mod3 with ⟨h1, hh1_ge1, hh1_ltM, hh1_mod3, hh1c⟩
        have hst_h1 : IsStabilizer u h1 := hst_of_leB h1 hh1_ge1 (by omega) hh1_mod3
        let g := (h1 * h0) % u
        have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_h1 hst_h0
        have hga : (g * a) % u = (h1 * x) % u := by
          simp only [g, x]
          calc ((h1 * h0) % u * a) % u
              = ((h1 * h0) * a) % u := mmod_l _ _ _
            _ = (h1 * (h0 * a)) % u := by rw [Nat.mul_assoc]
            _ = (h1 * ((h0 * a) % u)) % u := (mmod_r _ _ _).symm
        have hh1d1_lt : h1 * d1 < u := by
          have h1' : h1 * d1 ≤ B * d1 := Nat.mul_le_mul_right d1 (by omega)
          omega
        have hq_eq : h1 * c1 = (h1 * c1 / M) * M + 1 := by
          have h := Nat.div_add_mod (h1 * c1) M
          rw [hh1c, Nat.mul_comm M] at h; omega
        have hmul_eq : M * (h1 * x) = (h1 * c1 / M) * M * u + (u - h1 * d1) := by
          have h1' : h1 * (M * x + d1) = h1 * (c1 * u) := congrArg (h1 * ·) heq1
          have hL : h1 * (M * x + d1) = M * (h1 * x) + h1 * d1 := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm h1 M, Nat.mul_assoc]
          have hR : h1 * (c1 * u) = (h1 * c1) * u := (Nat.mul_assoc _ _ _).symm
          rw [hL, hR, hq_eq, Nat.add_mul, Nat.one_mul] at h1'
          omega
        have hM_dvd : M ∣ (u - h1 * d1) := by
          have h1' : M ∣ M * (h1 * x) := Nat.dvd_mul_right M _
          have h2' : M ∣ (h1 * c1 / M) * M * u := by
            rw [Nat.mul_comm (h1 * c1 / M) M, Nat.mul_assoc]
            exact Nat.dvd_mul_right M _
          have hsub : M * (h1 * x) - (h1 * c1 / M) * M * u = u - h1 * d1 := by omega
          exact hsub ▸ Nat.dvd_sub h1' h2'
        rcases hM_dvd with ⟨y, hy⟩
        have hh1x_eq : h1 * x = (h1 * c1 / M) * u + y := by
          have hL : M * (h1 * x) = M * ((h1 * c1 / M) * u + y) := by
            rw [Nat.mul_add, ← hy, hmul_eq]
            have : M * ((h1 * c1 / M) * u) = (h1 * c1 / M) * M * u := by
              rw [← Nat.mul_assoc, Nat.mul_comm M (h1 * c1 / M)]
            rw [this]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hL
        have hy_lt : y < u := by
          have hMy_lt_u : M * y < u := by
            have hpos : 1 ≤ h1 * d1 := Nat.mul_pos hh1_ge1 hd1_pos
            rw [← hy]; omega
          have hu_le : u ≤ M * u := Nat.le_mul_of_pos_left u hM_pos
          exact Nat.lt_of_mul_lt_mul_left (by omega : M * y < M * u)
        have hmod_y : (h1 * x) % u = y := by
          rw [hh1x_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
        refine ⟨g, hst_g, ?_⟩
        rw [hga, hmod_y]
        have h1' : (B + 1) * y ≤ (2 * M) * y := Nat.mul_le_mul_right y hM_big
        have h2' : (2 * M) * y = 2 * (M * y) := Nat.mul_assoc 2 M y
        rw [← hy] at h2'
        omega
      · -- Step 4 (-): Small M (2 * M ≤ B) — single closed form h2 = 2 * k!
        have h2M_le_B : 2 * M ≤ B := by omega
        rcases dyadic_stretch (u := u) (B := B) (by omega) (u - B * d1) d1 (Nat.le_refl _) hd1_pos hBd1 with
          ⟨m, hBD_lt', hu_le_2BD'⟩
        let D := 2 ^ m * d1
        have hBD_lt : B * D < u := hBD_lt'
        have hu_le_2BD : u ≤ 2 * B * D := hu_le_2BD'
        have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.one_le_pow m 2 (by omega)) hd1_pos
        let x' := (2 ^ m * x) % u
        have hst_2m : IsStabilizer u (2 ^ m % u) := isStabilizer_pow (by omega) hst2 m
        have hMx'_eq : ∃ c', M * x' + D = c' * u ∧ c' % 3 ≠ 0 := by
          have hdiv_2mx := Nat.div_add_mod (2 ^ m * x) u
          have h1 : M * (2 ^ m * x) + D = (2 ^ m * c1) * u := by
            have := congrArg (2 ^ m * ·) heq1
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ m) M, Nat.mul_assoc,
                ← Nat.mul_assoc (2 ^ m) c1 u] at this
            exact this
          have h2 : M * (2 ^ m * x) = (M * (2 ^ m * x / u)) * u + M * x' := by
            calc M * (2 ^ m * x) = M * (u * (2 ^ m * x / u) + x') := by rw [hdiv_2mx]
              _ = M * (u * (2 ^ m * x / u)) + M * x' := Nat.mul_add _ _ _
              _ = (M * (2 ^ m * x / u)) * u + M * x' := by
                rw [← Nat.mul_assoc, Nat.mul_comm M u, Nat.mul_assoc, Nat.mul_comm u]
          have hle_c : M * (2 ^ m * x / u) ≤ 2 ^ m * c1 := by
            by_cases hgt : 2 ^ m * c1 < M * (2 ^ m * x / u)
            · have : (2 ^ m * c1) * u < (M * (2 ^ m * x / u)) * u :=
                Nat.mul_lt_mul_of_pos_right hgt (by omega)
              omega
            · omega
          let c' := 2 ^ m * c1 - M * (2 ^ m * x / u)
          have hc'_eq : M * x' + D = c' * u := by
            have hadd : c' * u + (M * (2 ^ m * x / u)) * u = (2 ^ m * c1) * u := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have hc'_mod3 : c' % 3 ≠ 0 := by
            have hprod_mod3 : (2 ^ m * c1) % 3 ≠ 0 :=
              mul_mod_three_ne_zero (pow_two_mod_three_ne_zero m) hc1_mod3
            rcases three_dvd_pow_three hv1_pos with ⟨qM, hqM⟩
            have hc'_add : c' + 3 * (qM * (2 ^ m * x / u)) = 2 ^ m * c1 := by
              have : M * (2 ^ m * x / u) = 3 * (qM * (2 ^ m * x / u)) := by
                show 3 ^ v1 * (2 ^ m * x / u) = 3 * (qM * (2 ^ m * x / u))
                rw [hqM, Nat.mul_assoc]
              omega
            omega
          exact ⟨c', hc'_eq, hc'_mod3⟩
        rcases hMx'_eq with ⟨c', hMx'_eq, hc'_mod3⟩
        have h2c_mod3 : (2 * c') % 3 ≠ 0 := mul_mod_three_ne_zero (by decide) hc'_mod3
        rcases mod_inv_pow_three hv1_pos h2c_mod3 with ⟨target, _, htarget_ltM, _, htarget_inv⟩
        let kmax := (u - 1) / (2 * D)
        let diff := (kmax % M + M - target) % M
        let k := kmax - diff
        have hkmax_lo : 2 * kmax * D < u := by
          have h1 : (2 * D) * kmax + (u - 1) % (2 * D) = u - 1 := Nat.div_add_mod (u - 1) (2 * D)
          have h3 : 2 * kmax * D = (2 * D) * kmax := mul_reassoc_mid 2 kmax D
          omega
        have hkmax_hi : u ≤ 2 * (kmax + 1) * D := by
          have h1 : (2 * D) * kmax + (u - 1) % (2 * D) = u - 1 := Nat.div_add_mod (u - 1) (2 * D)
          have h2 : (u - 1) % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
          have h3 : 2 * (kmax + 1) * D = (2 * D) * kmax + 2 * D := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, mul_reassoc_mid 2 kmax D]
          omega
        have hkmax_ge_M : M ≤ kmax := by
          by_cases hlt : kmax < M
          · have h1 : 2 * (kmax + 1) * D ≤ 2 * M * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
            have h2 : 2 * M * D ≤ B * D := Nat.mul_le_mul_right D h2M_le_B
            omega
          · omega
        have hkmax_le_B : kmax ≤ B := by
          by_cases hgt : B < kmax
          · have h1 : 2 * B * D ≤ 2 * kmax * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega))
            omega
          · omega
        have hdiff_lt : diff < M := Nat.mod_lt _ (by omega)
        have hk_ge1 : 1 ≤ k := by omega
        have hk_le_B : k ≤ B := by omega
        have hk_modM : k % M = target := by
          have hdiv : M * (kmax / M) + kmax % M = kmax := Nat.div_add_mod kmax M
          have hlt : kmax % M < M := Nat.mod_lt _ (by omega)
          by_cases hge : target ≤ kmax % M
          · have hdiff_eq : diff = kmax % M - target := by
              have h1 : kmax % M + M - target = (kmax % M - target) + 1 * M := by omega
              show (kmax % M + M - target) % M = kmax % M - target
              rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hk_eq : k = target + (kmax / M) * M := by
              rw [Nat.mul_comm (kmax / M) M]; omega
            rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_ltM]
          · have hdiff_eq : diff = kmax % M + M - target :=
              Nat.mod_eq_of_lt (by omega)
            have hq_pos : 1 ≤ kmax / M := by
              by_cases h0 : kmax / M = 0
              · rw [h0] at hdiv; simp at hdiv; omega
              · exact Nat.pos_of_ne_zero h0
            have hk_eq : k = target + (kmax / M - 1) * M := by
              have hsub : (kmax / M - 1) * M + M = M * (kmax / M) := by
                have : (kmax / M - 1) + 1 = kmax / M := by omega
                calc (kmax / M - 1) * M + M = (kmax / M - 1) * M + 1 * M := by rw [Nat.one_mul]
                  _ = ((kmax / M - 1) + 1) * M := (Nat.add_mul _ _ _).symm
                  _ = (kmax / M) * M := by rw [this]
                  _ = M * (kmax / M) := Nat.mul_comm _ _
              omega
            rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htarget_ltM]
        have h2kc : (2 * k * c') % M = 1 := by
          calc (2 * k * c') % M = (k * (2 * c')) % M := by
                rw [Nat.mul_comm 2 k, Nat.mul_assoc]
            _ = (k % M * (2 * c')) % M := (mmod_l _ _ _).symm
            _ = (target * (2 * c')) % M := by rw [hk_modM]
            _ = 1 := htarget_inv
        have hk_mod3 : k % 3 ≠ 0 := by
          have hre : ((2 * c') * k) % M = 1 := by
            rw [Nat.mul_comm (2 * c') k, ← Nat.mul_assoc, Nat.mul_comm k 2]; exact h2kc
          exact mod_three_ne_zero_of_mul_mod_pow_three hv1_pos hre (by decide)
        have hst_k : IsStabilizer u k := hst_of_leB k hk_ge1 hk_le_B hk_mod3
        have hst_2k : IsStabilizer u ((2 * k) % u) := isStabilizer_mul (by omega) hst2 hst_k
        let h2 := 2 * k
        have hh2D_lt : h2 * D < u := by
          have : h2 * D ≤ 2 * kmax * D :=
            Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 (by omega : k ≤ kmax))
          omega
        have hgap : u - h2 * D ≤ 2 * M * D := by
          have hk_ge : kmax + 1 ≤ k + M := by omega
          have h1 : 2 * (kmax + 1) * D ≤ 2 * (k + M) * D :=
            Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hk_ge)
          have h2' : 2 * (k + M) * D = h2 * D + 2 * M * D := by
            show 2 * (k + M) * D = 2 * k * D + 2 * M * D
            rw [Nat.mul_add, Nat.add_mul]
          omega
        let g1 := ((2 ^ m % u) * h0) % u
        have hst_g1 : IsStabilizer u g1 := isStabilizer_mul (by omega) hst_2m hst_h0
        let g := ((h2 % u) * g1) % u
        have hst_g : IsStabilizer u g := isStabilizer_mul (by omega) hst_2k hst_g1
        have hga : (g * a) % u = (h2 * x') % u := by
          simp only [g, g1, x', x]
          have hstepA : (((2 ^ m % u) * h0) % u * a) % u = (2 ^ m * ((h0 * a) % u)) % u := by
            calc (((2 ^ m % u) * h0) % u * a) % u
                = ((2 ^ m % u * h0) * a) % u := mmod_l _ _ _
              _ = ((2 ^ m % u) * (h0 * a)) % u := by rw [Nat.mul_assoc]
              _ = (2 ^ m * (h0 * a)) % u := mmod_l _ _ _
              _ = (2 ^ m * ((h0 * a) % u)) % u := (mmod_r _ _ _).symm
          calc (((h2 % u) * (((2 ^ m % u) * h0) % u)) % u * a) % u
              = ((h2 % u * (((2 ^ m % u) * h0) % u)) * a) % u := mmod_l _ _ _
            _ = ((h2 % u) * ((((2 ^ m % u) * h0) % u) * a)) % u := by rw [Nat.mul_assoc]
            _ = ((h2 % u) * (((((2 ^ m % u) * h0) % u) * a) % u)) % u := (mmod_r _ _ _).symm
            _ = ((h2 % u) * ((2 ^ m * ((h0 * a) % u)) % u)) % u := by rw [hstepA]
            _ = (h2 * ((2 ^ m * ((h0 * a) % u)) % u)) % u := mmod_l _ _ _
        have hq_eq : h2 * c' = (h2 * c' / M) * M + 1 := by
          have h := Nat.div_add_mod (h2 * c') M
          rw [h2kc, Nat.mul_comm M] at h; omega
        have hmul_eq : M * (h2 * x') = (h2 * c' / M) * M * u + (u - h2 * D) := by
          have h1' : h2 * (M * x' + D) = h2 * (c' * u) := congrArg (h2 * ·) hMx'_eq
          have hL : h2 * (M * x' + D) = M * (h2 * x') + h2 * D := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm h2 M, Nat.mul_assoc]
          have hR : h2 * (c' * u) = (h2 * c') * u := (Nat.mul_assoc _ _ _).symm
          rw [hL, hR, hq_eq, Nat.add_mul, Nat.one_mul] at h1'
          omega
        have hM_dvd : M ∣ (u - h2 * D) := by
          have h1' : M ∣ M * (h2 * x') := Nat.dvd_mul_right M _
          have h2' : M ∣ (h2 * c' / M) * M * u := by
            rw [Nat.mul_comm (h2 * c' / M) M, Nat.mul_assoc]
            exact Nat.dvd_mul_right M _
          have hsub : M * (h2 * x') - (h2 * c' / M) * M * u = u - h2 * D := by omega
          exact hsub ▸ Nat.dvd_sub h1' h2'
        rcases hM_dvd with ⟨y, hy⟩
        have hh2x'_eq : h2 * x' = (h2 * c' / M) * u + y := by
          have hL : M * (h2 * x') = M * ((h2 * c' / M) * u + y) := by
            rw [Nat.mul_add, ← hy, hmul_eq]
            have : M * ((h2 * c' / M) * u) = (h2 * c' / M) * M * u := by
              rw [← Nat.mul_assoc, Nat.mul_comm M (h2 * c' / M)]
            rw [this]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hL
        have hy_lt : y < u := by
          have hMy_lt_u : M * y < u := by
            have hpos : 1 ≤ h2 * D := Nat.mul_pos (by omega : 1 ≤ h2) hD_pos
            rw [← hy]; omega
          have hu_le : u ≤ M * u := Nat.le_mul_of_pos_left u hM_pos
          exact Nat.lt_of_mul_lt_mul_left (by omega : M * y < M * u)
        have hmod_y : (h2 * x') % u = y := by
          rw [hh2x'_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
        refine ⟨g, hst_g, ?_⟩
        rw [hga, hmod_y]
        have hBy_M : M * ((B + 1) * y) ≤ M * (4 * u) := by
          have h1 : M * ((B + 1) * y) = (B + 1) * (M * y) := by
            rw [← Nat.mul_assoc, Nat.mul_comm M (B + 1), Nat.mul_assoc]
          have h2' : (B + 1) * (M * y) ≤ (B + 1) * (2 * M * D) := by
            rw [← hy]; exact Nat.mul_le_mul_left (B + 1) hgap
          have h3 : (B + 1) * (2 * M * D) ≤ (2 * B) * (2 * M * D) :=
            Nat.mul_le_mul_right (2 * M * D) (by omega)
          have h4 : (2 * B) * (2 * M * D) = (4 * M) * (B * D) := by
            calc (2 * B) * (2 * M * D) = 2 * (B * (2 * (M * D))) := by
                  rw [Nat.mul_assoc, Nat.mul_assoc]
              _ = 2 * (2 * (M * (B * D))) := by
                  congr 1
                  rw [← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc,
                      ← Nat.mul_assoc B M D, Nat.mul_comm B M, Nat.mul_assoc]
              _ = (4 * M) * (B * D) := by
                  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          have h5 : (4 * M) * (B * D) ≤ (4 * M) * u :=
            Nat.mul_le_mul_left (4 * M) (Nat.le_of_lt hBD_lt)
          have h6 : (4 * M) * u = M * (4 * u) := by
            rw [Nat.mul_comm 4 M, Nat.mul_assoc]
          omega
        exact Nat.le_of_mul_le_mul_left hBy_M (by omega : 0 < M)

/-! ### Part 3: Full Stabilizer Cascade & Unconditional Resolution of `u = 3 * p` -/

/-- **Theorem 96 (Unconditional Stabilizer Cascade up to `r`)**:
If `p ≥ 5` is prime, `9 ≤ r < p`, and every unit `1 ≤ x < r` belongs to `InCleanClosure (3 * p)`,
then **every** unit `1 ≤ s < r` enters the stabilizer subgroup `IsStabilizer (3 * p)`. -/
theorem stabilizer_cascade_to_r {p r : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hr9 : 9 ≤ r) (hrp : r < p)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x) :
    ∀ B, 8 ≤ B → B < r →
      ∀ h, 1 ≤ h → h ≤ B → Nat.gcd h (3 * p) = 1 → IsStabilizer (3 * p) h := by
  have hp_odd : p % 2 = 1 := by
    by_cases h0 : p % 2 = 0
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
    · omega
  have hu_odd : (3 * p) % 2 = 1 := by omega
  intro B
  induction B with
  | zero => intro h8; omega
  | succ B ih =>
    intro hB1_ge8 hB1_lt_r
    by_cases hB8 : 8 ≤ B
    · have hprev : ∀ h, 1 ≤ h → h ≤ B → Nat.gcd h (3 * p) = 1 → IsStabilizer (3 * p) h :=
        ih hB8 (by omega)
      intro h hh1 hhle hh_cop
      by_cases hleB : h ≤ B
      · exact hprev h hh1 hleB hh_cop
      · have heq : h = B + 1 := by omega
        subst heq
        have hs_in : InCleanClosure (3 * p) (B + 1) := hmin (B + 1) hh1 hB1_lt_r hh_cop
        apply isStabilizer_of_coset_bound (by omega) hs_in hh1 (by omega) hh_cop
        intro a ha ha1 hau
        have ha_cop : Nat.gcd a (3 * p) = 1 := inCleanClosure_gcd_eq_one (by omega) ha
        exact stabilizer_cascade_step hp hp5 hB8 (by omega) hprev ha1 hau ha_cop
    · intro h hh1 hhle hh_cop
      have hh8 : h ≤ 8 := by omega
      have hh_in : InCleanClosure (3 * p) h := hmin h hh1 (by omega) hh_cop
      exact isStabilizer_of_le_eight (by omega) hu_odd hh_in hh1 (by omega) hh8 hh_cop

/-- **Theorem 97 (Complete Unconditional Resolution of `InCleanClosure (3 * p) = (ℤ / 3pℤ)ˣ` for ALL Odd Primes `p ≥ 3`)**:
For **every** odd prime `p ≥ 3` and **every** `a ∈ [1, 3 * p)` with `gcd(a, 3 * p) = 1`,
`InCleanClosure (3 * p) a` holds unconditionally! -/
theorem inCleanClosure_full_of_three_mul_prime {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    ∀ a, 1 ≤ a → a < 3 * p → Nat.gcd a (3 * p) = 1 → InCleanClosure (3 * p) a := by
  by_cases hp3 : p = 3
  · subst hp3
    have h9 : 3 * 3 = 3 ^ 2 := by decide
    intro a ha1 hau hcop
    rw [h9] at hau hcop ⊢
    exact inCleanClosure_full_of_prime_sq hp hp_odd a ha1 hau hcop
  · have hp5 : 5 ≤ p := by
      have := hp.1
      by_cases h4 : p = 4
      · subst h4; rcases hp.2 2 (by decide) with h1 | h2 <;> omega
      · omega
    intro a
    induction a using Nat.strongRecOn with
    | ind r ih =>
      intro hr1 hru hr_cop
      apply Classical.byContradiction
      intro hnot_in
      have hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x :=
        fun x hx1 hxr hxcop => ih x hxr hx1 (Nat.lt_trans hxr hru) hxcop
      rcases inCleanClosure_three_mul_prime_obstruction hp hp5 hr1 hru hr_cop hnot_in hmin with
        ⟨_, hr_ge, h81p, hp_ge, k, a1, hk11, _, _, ha1_pos, ha1_le, h3kr⟩
      have hrp : r < p := by
        have h1 : 3 * 11 * r ≤ 3 * k * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 3 hk11)
        omega
      have hstab_all : ∀ h, 1 ≤ h → h ≤ r - 1 → Nat.gcd h (3 * p) = 1 → IsStabilizer (3 * p) h :=
        stabilizer_cascade_to_r hp hp5 (by omega) hrp hmin (r - 1) (by omega) (by omega)
      rcases stabilizer_cascade_step hp hp5 (B := r - 1) (by omega) (by omega) hstab_all hr1 hru hr_cop with
        ⟨g, hst_g, hbound⟩
      have hB1 : r - 1 + 1 = r := by omega
      rw [hB1] at hbound
      let y := (g * r) % (3 * p)
      have hry_le : r * y ≤ 12 * p := by
        have : r * y ≤ 4 * (3 * p) := hbound
        omega
      have hy_ne0 : y ≠ 0 := coprime_mul_mod_ne_zero (by omega) hst_g.2.2.1 hr1 hru
      have hy_ge1 : 1 ≤ y := by omega
      have hy_cop : Nat.gcd y (3 * p) = 1 :=
        gcd_mod_eq_one' (gcd_mul_eq_one (by omega) hst_g.2.2.1 hr_cop)
      have hy_lt_r : y < r := by
        have h1 : 81 * (r * y) ≤ 81 * (12 * p) := Nat.mul_le_mul_left 81 hry_le
        have h2 : 81 * (12 * p) = 12 * (81 * p) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 81 12, Nat.mul_assoc]
        have h3 : 12 * (81 * p) ≤ 12 * (r * r + 3 * r) := Nat.mul_le_mul_left 12 h81p
        have h4 : 12 * (r * r + 3 * r) < 81 * (r * r) := by
          have hr_sq : 36 * r < 69 * (r * r) := by
            have hle : 36 * r ≤ 36 * (r * r) := by
              have : r ≤ r * r := Nat.le_mul_of_pos_right r (by omega)
              exact Nat.mul_le_mul_left 36 this
            have hpos : 1 ≤ r * r := Nat.mul_pos (by omega) (by omega)
            omega
          rw [Nat.mul_add]
          have : 12 * (3 * r) = 36 * r := by rw [← Nat.mul_assoc]
          omega
        have h5 : 81 * (r * y) < 81 * (r * r) := by omega
        have h6 : r * y < r * r := Nat.lt_of_mul_lt_mul_left h5
        exact Nat.lt_of_mul_lt_mul_left h6
      have hy_in : InCleanClosure (3 * p) y := hmin y hy_ge1 hy_lt_r hy_cop
      rcases isStabilizer_inv (by omega) hst_g with ⟨g_inv, hst_inv, hinv_eq⟩
      have hy_lt_u : y < 3 * p := Nat.mod_lt _ (by omega)
      have hne0 : (g_inv * y) % (3 * p) ≠ 0 :=
        coprime_mul_mod_ne_zero (by omega) hst_inv.2.2.1 hy_ge1 hy_lt_u
      have hr_in_mod : InCleanClosure (3 * p) ((g_inv * y) % (3 * p)) :=
        hst_inv.2.2.2 y hy_in hy_ge1 hy_lt_u hne0
      have hcancel : (g_inv * y) % (3 * p) = r := by
        simp only [y]
        calc (g_inv * ((g * r) % (3 * p))) % (3 * p)
            = (g_inv * (g * r)) % (3 * p) := mmod_r _ _ _
          _ = ((g_inv * g) * r) % (3 * p) := by rw [← Nat.mul_assoc]
          _ = ((g_inv * g) % (3 * p) * r) % (3 * p) := (mmod_l _ _ _).symm
          _ = (1 * r) % (3 * p) := by rw [hinv_eq]
          _ = r := by rw [Nat.one_mul]; exact Nat.mod_eq_of_lt hru
      rw [hcancel] at hr_in_mod
      exact hnot_in hr_in_mod

/-- **Theorem 98 (End-to-End MO #516491 Divisibility Resolution for ALL Semiprime Half-Periods `q = 6 * p`)**:
Combining `divisibility_of_full_clean_closure` and `inCleanClosure_full_of_three_mul_prime`:
whenever `q` is a valid period of `T(·, n)` (`3 ∣ 2n - 1`) whose half-period is `q / 2 = 3 * p`
for ANY odd prime `p ≥ 3`, EVERY prime `r ∣ (2n - 1)` with `r ≤ 2 * q` divides `q`! -/
theorem divisibility_of_three_mul_prime_half_period (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hq_half : q / 2 = 3 * p) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_three_mul_prime hp hp_odd a ha1 hau hcop)

end OeisA380328
