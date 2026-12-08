import OeisA380328.CleanClosure

namespace OeisA380328

/-! ## Section 17: Universal `{2, t}` Stabilizer Bootstrap & Arbitrary-Mesh Compression -/

/-- Helper: for any `B ≥ 1` and `1 ≤ d` with `B * d < u`, doubling `d` lands in
`u ≤ (2 * B) * (2 ^ m * d) ∧ B * (2 ^ m * d) < u`. -/
theorem exists_pow_two_mul_in_dyadic_window {u B d : Nat} (hB : 1 ≤ B) (hd1 : 1 ≤ d)
    (hBd : B * d < u) :
    ∃ m, u ≤ 2 * B * (2 ^ m * d) ∧ B * (2 ^ m * d) < u := by
  have hstep : ∀ fuel d, 1 ≤ d → B * d < u → u - d ≤ fuel →
      ∃ m, u ≤ 2 * B * (2 ^ m * d) ∧ B * (2 ^ m * d) < u := by
    intro fuel
    induction fuel with
    | zero =>
      intro d hd1 hBd hle0
      have : d ≤ B * d := Nat.le_mul_of_pos_left d hB
      omega
    | succ fuel ih =>
      intro d hd1 hBd hle_f
      by_cases hge : u ≤ 2 * B * d
      · exact ⟨0, by simpa using hge, by simpa using hBd⟩
      · have hB2d : B * (2 * d) < u := by
          have : B * (2 * d) = 2 * B * d := by
            rw [← Nat.mul_assoc, Nat.mul_comm B 2]
          omega
        rcases ih (2 * d) (by omega) hB2d (by omega) with ⟨m, hm1, hm2⟩
        refine ⟨m + 1, ?_, ?_⟩
        · have : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by rw [Nat.pow_succ, Nat.mul_assoc]
          rw [this]; exact hm1
        · have : 2 ^ (m + 1) * d = 2 ^ m * (2 * d) := by rw [Nat.pow_succ, Nat.mul_assoc]
          rw [this]; exact hm2
  exact hstep (u - d) d hd1 hBd (Nat.le_refl _)

/-- **Theorem 61 (Universal `{2, t}` Stabilizer Bootstrap Theorem for ANY Odd `t ≥ 3`)**:
For ANY odd `u ≥ 3`, ANY odd `t ≥ 3` with `2^e < t < 2^(e+1)` and `IsStabilizer u t`,
and ANY `s ∈ InCleanClosure u` (`1 ≤ s < u`, `gcd(s, u) = 1`) satisfying:
  (1) `s * (2^e - 1) ≤ 4 * 2^(e+1)`, AND
  (2) `s * (t - 2^e) ≤ 4 * t`,
we have `IsStabilizer u s` unconditionally!
Proof: for every `a ∈ [1, u)`, bring `a` to `x = (2^k * a) % u ≤ u/2`. Either `2^(e+1) * x ≤ (2^e - 1) * u`
(done immediately!), or `d = u - 2*x` satisfies `1 ≤ d` and `2^e * d < u`; doubling `d` into
`[u / 2^(e+1), u / 2^e)` and splitting at `u / t` yields `h ∈ ⟨2, t⟩ ⊆ IsStabilizer u` with
`s * ((h * a) % u) ≤ 4 * u`, triggering Theorem 47 (`isStabilizer_of_coset_bound`). -/
theorem isStabilizer_universal_two_odd {u t e s : Nat} (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1)
    (ht_lo : 2 ^ e < t) (ht_hi : t < 2 ^ (e + 1)) (hst_t : IsStabilizer u t)
    (hs : InCleanClosure u s) (hs1 : 1 ≤ s) (hsu : s < u) (hs_cop : Nat.gcd s u = 1)
    (hbound1 : s * (2 ^ e - 1) ≤ 4 * 2 ^ (e + 1))
    (hbound2 : s * (t - 2 ^ e) ≤ 4 * t) :
    IsStabilizer u s := by
  have hst2 : IsStabilizer u 2 := isStabilizer_two hu3 hu_odd
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
  have h2e1_eq : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
  apply isStabilizer_of_coset_bound (by omega) hs hs1 hsu hs_cop
  intro a _ ha1 hau
  rcases exists_pow_two_mul_mod_le_half hu3 hu_odd ha1 hau with ⟨k, hk_le⟩
  let x := (2 ^ k * a) % u
  have hx_le : x ≤ u / 2 := hk_le
  have h2k_st : IsStabilizer u ((2 ^ k) % u) := isStabilizer_pow (by omega) hst2 k
  have hmul_2k : (((2 ^ k) % u) * a) % u = x := by
    simp only [x]; exact mod_mul_eq _ _ _
  by_cases h1 : 2 ^ (e + 1) * x ≤ (2 ^ e - 1) * u
  · -- Branch 1: x ≤ ((2^e - 1) / 2^(e+1)) * u => s * x ≤ 4 * u!
    refine ⟨(2 ^ k) % u, h2k_st, ?_⟩
    rw [hmul_2k]
    have hmul_s : 2 ^ (e + 1) * (s * x) ≤ 2 ^ (e + 1) * (4 * u) := by
      have hA : 2 ^ (e + 1) * (s * x) = s * (2 ^ (e + 1) * x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (e + 1)) s, Nat.mul_assoc]
      have hB : s * (2 ^ (e + 1) * x) ≤ s * ((2 ^ e - 1) * u) := Nat.mul_le_mul_left s h1
      have hC : s * ((2 ^ e - 1) * u) = (s * (2 ^ e - 1)) * u := (Nat.mul_assoc _ _ _).symm
      have hD : (s * (2 ^ e - 1)) * u ≤ (4 * 2 ^ (e + 1)) * u := Nat.mul_le_mul_right u hbound1
      have hE : (4 * 2 ^ (e + 1)) * u = 2 ^ (e + 1) * (4 * u) := by
        rw [Nat.mul_comm 4 (2 ^ (e + 1)), Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_left hmul_s (by omega : 0 < 2 ^ (e + 1))
  · -- Branch 2: 2^(e+1) * x > (2^e - 1) * u => d = u - 2*x satisfies 1 ≤ d and 2^e * d < u!
    have h2x_lt : 2 * x < u := by omega
    let d := u - 2 * x
    have hd1 : 1 ≤ d := by omega
    have h2ed_lt : 2 ^ e * d < u := by
      have hsum : 2 ^ (e + 1) * x + 2 ^ e * d = 2 ^ e * u := by
        have h2x_eq : 2 ^ (e + 1) * x = 2 ^ e * (2 * x) := by
          rw [h2e1_eq, Nat.mul_comm 2 (2 ^ e), Nat.mul_assoc]
        rw [h2x_eq]; simp only [d]; rw [← Nat.mul_add]; congr 1; omega
      have hsplit : (2 ^ e - 1) * u + u = 2 ^ e * u := by
        have : (2 ^ e - 1) + 1 = 2 ^ e := by omega
        calc (2 ^ e - 1) * u + u = (2 ^ e - 1) * u + 1 * u := by rw [Nat.one_mul]
          _ = ((2 ^ e - 1) + 1) * u := (Nat.add_mul _ _ _).symm
          _ = 2 ^ e * u := by rw [this]
      omega
    rcases exists_pow_two_mul_in_dyadic_window h2e_pos hd1 h2ed_lt with ⟨m, hm1, hm2⟩
    let d1 := 2 ^ m * d
    have hsum_d1 : 2 ^ (m + 1) * x + d1 = 2 ^ m * u := by
      have h1' : 2 ^ (m + 1) * x = 2 ^ m * (2 * x) := by rw [Nat.pow_succ, Nat.mul_assoc]
      rw [h1']; simp only [d1, d]; rw [← Nat.mul_add]; congr 1; omega
    have hpowm_ge1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hd1_pos : 1 ≤ d1 := Nat.mul_pos hpowm_ge1 hd1
    have htd1_pos : 1 ≤ t * d1 := Nat.mul_pos (by omega) hd1_pos
    have h2ed1_pos : 1 ≤ 2 ^ e * d1 := Nat.mul_pos h2e_pos hd1_pos
    have hm2' : 2 ^ e * d1 < u := hm2
    by_cases htd : t * d1 < u
    · -- Subbranch 2a: t * d1 ∈ [t / 2^(e+1) * u, u) => u - t * d1 ≤ ((2^(e+1) - t) / 2^(e+1)) * u!
      let h := (t * ((2 ^ (k + m + 1)) % u)) % u
      have hst : IsStabilizer u h :=
        isStabilizer_mul (by omega) hst_t (isStabilizer_pow (by omega) hst2 (k + m + 1))
      have hha : (h * a) % u = (t * (2 ^ (m + 1) * x)) % u := by
        simp only [h, x]
        have hpow : 2 ^ (k + m + 1) = 2 ^ (m + 1) * 2 ^ k := by
          have heq : k + m + 1 = (m + 1) + k := by omega
          rw [heq, Nat.pow_add]
        calc (t * (2 ^ (k + m + 1) % u) % u * a) % u
            = (t * (2 ^ (k + m + 1) % u) * a) % u := mod_mul_eq _ _ _
          _ = (t * (2 ^ (k + m + 1) % u * a)) % u := by rw [Nat.mul_assoc]
          _ = (t * ((2 ^ (k + m + 1) % u * a) % u)) % u := (mul_mod_eq _ _ _).symm
          _ = (t * ((2 ^ (k + m + 1) * a) % u)) % u := by rw [mod_mul_eq]
          _ = (t * (2 ^ (k + m + 1) * a)) % u := mul_mod_eq _ _ _
          _ = (t * (2 ^ (m + 1) * (2 ^ k * a))) % u := by rw [hpow, Nat.mul_assoc]
          _ = ((t * 2 ^ (m + 1)) * (2 ^ k * a)) % u := by rw [Nat.mul_assoc]
          _ = ((t * 2 ^ (m + 1)) * ((2 ^ k * a) % u)) % u := (mul_mod_eq _ _ _).symm
          _ = (t * (2 ^ (m + 1) * ((2 ^ k * a) % u))) % u := by rw [Nat.mul_assoc]
      have hmod_2a : (t * (2 ^ (m + 1) * x)) % u = u - t * d1 := by
        have htsum : t * (2 ^ (m + 1) * x) + t * d1 = (t * 2 ^ m) * u := by
          rw [← Nat.mul_add, hsum_d1, Nat.mul_assoc]
        have ht2m_ge1 : 1 ≤ t * 2 ^ m := Nat.mul_pos (by omega) hpowm_ge1
        have hdecomp : t * (2 ^ (m + 1) * x) = (u - t * d1) + (t * 2 ^ m - 1) * u := by
          have h1' : (t * 2 ^ m - 1) * u + u = (t * 2 ^ m) * u := by
            have : (t * 2 ^ m - 1) + 1 = t * 2 ^ m := by omega
            calc (t * 2 ^ m - 1) * u + u = (t * 2 ^ m - 1) * u + 1 * u := by rw [Nat.one_mul]
              _ = ((t * 2 ^ m - 1) + 1) * u := (Nat.add_mul _ _ _).symm
              _ = (t * 2 ^ m) * u := by rw [this]
          omega
        calc (t * (2 ^ (m + 1) * x)) % u = ((u - t * d1) + (t * 2 ^ m - 1) * u) % u := by rw [← hdecomp]
          _ = (u - t * d1) % u := Nat.add_mul_mod_self_right _ _ _
          _ = u - t * d1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨h, hst, ?_⟩
      rw [hha, hmod_2a]
      -- Show 2^(e+1) * (u - t * d1) ≤ (2^e - 1) * u, hence s * (u - t * d1) ≤ 4 * u!
      have hle_ratio : 2 ^ (e + 1) * (u - t * d1) ≤ (2 ^ e - 1) * u := by
        have hm1' : u ≤ 2 ^ (e + 1) * d1 := by rw [h2e1_eq]; exact hm1
        have htu : t * u ≤ t * (2 ^ (e + 1) * d1) := Nat.mul_le_mul_left t hm1'
        have hcomm : t * (2 ^ (e + 1) * d1) = 2 ^ (e + 1) * (t * d1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm t (2 ^ (e + 1)), Nat.mul_assoc]
        have hsub : 2 ^ (e + 1) * (u - t * d1) + 2 ^ (e + 1) * (t * d1) = 2 ^ (e + 1) * u := by
          rw [← Nat.mul_add]; congr 1; omega
        have hle_t : (2 ^ e + 1) * u ≤ t * u := Nat.mul_le_mul_right u (by omega)
        have hsum_2e : (2 ^ e - 1) * u + (2 ^ e + 1) * u = 2 ^ (e + 1) * u := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hmul_s : 2 ^ (e + 1) * (s * (u - t * d1)) ≤ 2 ^ (e + 1) * (4 * u) := by
        have hA : 2 ^ (e + 1) * (s * (u - t * d1)) = s * (2 ^ (e + 1) * (u - t * d1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (e + 1)) s, Nat.mul_assoc]
        have hB : s * (2 ^ (e + 1) * (u - t * d1)) ≤ s * ((2 ^ e - 1) * u) :=
          Nat.mul_le_mul_left s hle_ratio
        have hC : s * ((2 ^ e - 1) * u) = (s * (2 ^ e - 1)) * u := (Nat.mul_assoc _ _ _).symm
        have hD : (s * (2 ^ e - 1)) * u ≤ (4 * 2 ^ (e + 1)) * u := Nat.mul_le_mul_right u hbound1
        have hE : (4 * 2 ^ (e + 1)) * u = 2 ^ (e + 1) * (4 * u) := by
          rw [Nat.mul_comm 4 (2 ^ (e + 1)), Nat.mul_assoc]
        omega
      exact Nat.le_of_mul_le_mul_left hmul_s (by omega : 0 < 2 ^ (e + 1))
    · -- Subbranch 2b: u ≤ t * d1 and 2^e * d1 < u => u - 2^e * d1 ≤ ((t - 2^e) / t) * u!
      let h := (2 ^ (k + m + 1 + e)) % u
      have hst : IsStabilizer u h := isStabilizer_pow (by omega) hst2 (k + m + 1 + e)
      have hha : (h * a) % u = (2 ^ e * (2 ^ (m + 1) * x)) % u := by
        simp only [h, x]
        have hpow : 2 ^ (k + m + 1 + e) = (2 ^ e * 2 ^ (m + 1)) * 2 ^ k := by
          have heq : k + m + 1 + e = (e + (m + 1)) + k := by omega
          rw [heq, Nat.pow_add, Nat.pow_add]
        calc (2 ^ (k + m + 1 + e) % u * a) % u
            = (2 ^ (k + m + 1 + e) * a) % u := mod_mul_eq _ _ _
          _ = ((2 ^ e * 2 ^ (m + 1)) * (2 ^ k * a)) % u := by rw [hpow, Nat.mul_assoc]
          _ = ((2 ^ e * 2 ^ (m + 1)) * ((2 ^ k * a) % u)) % u := (mul_mod_eq _ _ _).symm
          _ = (2 ^ e * (2 ^ (m + 1) * ((2 ^ k * a) % u))) % u := by rw [Nat.mul_assoc]
      have hmod_2b : (2 ^ e * (2 ^ (m + 1) * x)) % u = u - 2 ^ e * d1 := by
        have h2esum : 2 ^ e * (2 ^ (m + 1) * x) + 2 ^ e * d1 = (2 ^ e * 2 ^ m) * u := by
          rw [← Nat.mul_add, hsum_d1, Nat.mul_assoc]
        have h2em_ge1 : 1 ≤ 2 ^ e * 2 ^ m := Nat.mul_pos h2e_pos hpowm_ge1
        have hdecomp : 2 ^ e * (2 ^ (m + 1) * x) = (u - 2 ^ e * d1) + (2 ^ e * 2 ^ m - 1) * u := by
          have h1' : (2 ^ e * 2 ^ m - 1) * u + u = (2 ^ e * 2 ^ m) * u := by
            have : (2 ^ e * 2 ^ m - 1) + 1 = 2 ^ e * 2 ^ m := by omega
            calc (2 ^ e * 2 ^ m - 1) * u + u = (2 ^ e * 2 ^ m - 1) * u + 1 * u := by rw [Nat.one_mul]
              _ = ((2 ^ e * 2 ^ m - 1) + 1) * u := (Nat.add_mul _ _ _).symm
              _ = (2 ^ e * 2 ^ m) * u := by rw [this]
          omega
        calc (2 ^ e * (2 ^ (m + 1) * x)) % u = ((u - 2 ^ e * d1) + (2 ^ e * 2 ^ m - 1) * u) % u := by rw [← hdecomp]
          _ = (u - 2 ^ e * d1) % u := Nat.add_mul_mod_self_right _ _ _
          _ = u - 2 ^ e * d1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨h, hst, ?_⟩
      rw [hha, hmod_2b]
      have hle_ratio : t * (u - 2 ^ e * d1) ≤ (t - 2 ^ e) * u := by
        have h2eu : 2 ^ e * u ≤ 2 ^ e * (t * d1) := Nat.mul_le_mul_left (2 ^ e) (by omega)
        have hcomm : 2 ^ e * (t * d1) = t * (2 ^ e * d1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ e) t, Nat.mul_assoc]
        have hsub : t * (u - 2 ^ e * d1) + t * (2 ^ e * d1) = t * u := by
          rw [← Nat.mul_add]; congr 1; omega
        have hsplit : (t - 2 ^ e) * u + 2 ^ e * u = t * u := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hmul_s : t * (s * (u - 2 ^ e * d1)) ≤ t * (4 * u) := by
        have hA : t * (s * (u - 2 ^ e * d1)) = s * (t * (u - 2 ^ e * d1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm t s, Nat.mul_assoc]
        have hB : s * (t * (u - 2 ^ e * d1)) ≤ s * ((t - 2 ^ e) * u) :=
          Nat.mul_le_mul_left s hle_ratio
        have hC : s * ((t - 2 ^ e) * u) = (s * (t - 2 ^ e)) * u := (Nat.mul_assoc _ _ _).symm
        have hD : (s * (t - 2 ^ e)) * u ≤ (4 * t) * u := Nat.mul_le_mul_right u hbound2
        have hE : (4 * t) * u = t * (4 * u) := by rw [Nat.mul_comm 4 t, Nat.mul_assoc]
        omega
      exact Nat.le_of_mul_le_mul_left hmul_s (by omega : 0 < t)

/-- **Theorem 62 (Corollary of Theorem 61: `3 ∈ A` Boosts Stabilizer Threshold to `s ≤ 12`)**:
Whenever odd `u ≥ 5`, `3 ∤ u`, and `3 ∈ InCleanClosure u`, EVERY `s ∈ InCleanClosure u`
with `1 ≤ s < u`, `s ≤ 12`, and `gcd(s, u) = 1` unconditionally enters `IsStabilizer u`! -/
theorem isStabilizer_of_three_and_le_twelve {u s : Nat} (hu5 : 5 ≤ u) (hu_odd : u % 2 = 1)
    (h3_in : InCleanClosure u 3) (h3_cop : Nat.gcd 3 u = 1)
    (hs : InCleanClosure u s) (hs1 : 1 ≤ s) (hsu : s < u) (hs12 : s ≤ 12)
    (hs_cop : Nat.gcd s u = 1) :
    IsStabilizer u s := by
  have hst3 : IsStabilizer u 3 :=
    isStabilizer_of_le_eight (by omega) hu_odd h3_in (by omega) (by omega) (by omega) h3_cop
  exact isStabilizer_universal_two_odd (e := 1) (by omega) hu_odd (by decide) (by decide) hst3
    hs hs1 hsu hs_cop (by omega) (by omega)

/-- **Theorem 63 (Corollary of Theorem 61: `7 ∈ A` Boosts Stabilizer Threshold to `s ≤ 9`)**:
Whenever odd `u ≥ 9`, `7 ∤ u`, and `7 ∈ InCleanClosure u`, EVERY `s ∈ InCleanClosure u`
with `1 ≤ s < u`, `s ≤ 9`, and `gcd(s, u) = 1` unconditionally enters `IsStabilizer u`! -/
theorem isStabilizer_of_seven_and_le_nine {u s : Nat} (hu9 : 9 ≤ u) (hu_odd : u % 2 = 1)
    (h7_in : InCleanClosure u 7) (h7_cop : Nat.gcd 7 u = 1)
    (hs : InCleanClosure u s) (hs1 : 1 ≤ s) (hsu : s < u) (hs9 : s ≤ 9)
    (hs_cop : Nat.gcd s u = 1) :
    IsStabilizer u s := by
  have hst7 : IsStabilizer u 7 :=
    isStabilizer_of_le_eight (by omega) hu_odd h7_in (by omega) (by omega) (by omega) h7_cop
  exact isStabilizer_universal_two_odd (e := 2) (by omega) hu_odd (by decide) (by decide) hst7
    hs hs1 hsu hs_cop (by omega) (by omega)

/-- **Theorem 64 (Arbitrary-Mesh Stabilizer Compression Lemma)**:
Given ANY ascending mesh of stabilizers `h₀ < h₁ < ... < h_K` inside `IsStabilizer u`
spanning a dyadic window `[B, 2*B]` (each adjacent pair satisfying `den * (h_{i+1} - h_i) ≤ num * h_{i+1}`),
for EVERY `d₁` with `B * d₁ < u ≤ (2 * B) * d₁`, there exists a mesh element `h` in the list
satisfying `h * d₁ < u` and `den * (u - h * d₁) ≤ num * u`! -/
theorem exists_mesh_stabilizer_compress {u d1 num den : Nat} :
    ∀ (hs : List Nat),
      (∀ h, h ∈ hs → IsStabilizer u h) →
      (∀ h, h ∈ hs → h * d1 < u → True) →
      ∀ (Btop : Nat),
        (∃ h0, hs = h0 :: hs.tail ∧ h0 * d1 < u) →
        u ≤ Btop * d1 →
        (∀ i, i + 1 < hs.length →
          den * (hs.getD (i + 1) 0 - hs.getD i 0) ≤ num * hs.getD (i + 1) 0) →
        den * (Btop - hs.getD (hs.length - 1) 0) ≤ num * Btop →
        ∃ h, h ∈ hs ∧ h * d1 < u ∧ den * (u - h * d1) ≤ num * u := by
  intro hs
  induction hs with
  | nil =>
    intro _ _ _ ⟨h0, hnil, _⟩; cases hnil
  | cons h0 rest ih =>
    intro hst _ Btop ⟨h0', heq, h0_lt⟩ hBtop hadj hlast
    have hh0_eq : h0 = h0' := by injection heq
    subst hh0_eq
    cases rest with
    | nil =>
      -- Single element [h0]: h0 * d1 < u ≤ Btop * d1 and den * (Btop - h0) ≤ num * Btop
      refine ⟨h0, List.Mem.head _, h0_lt, ?_⟩
      simp only [List.length_cons, List.length_nil, Nat.sub_self, List.getD] at hlast
      -- Show Btop * (den * (u - h0 * d1)) ≤ Btop * (num * u)
      by_cases hB0 : Btop = 0
      · subst hB0; simp at hBtop; omega
      · have hBpos : 0 < Btop := by omega
        have hstep1 : Btop * (u - h0 * d1) ≤ (Btop - h0) * u := by
          have h1 : h0 * u ≤ h0 * (Btop * d1) := Nat.mul_le_mul_left h0 hBtop
          have h2 : h0 * (Btop * d1) = Btop * (h0 * d1) := by
            rw [← Nat.mul_assoc, Nat.mul_comm h0 Btop, Nat.mul_assoc]
          have h3 : Btop * (u - h0 * d1) + Btop * (h0 * d1) = Btop * u := by
            rw [← Nat.mul_add]; congr 1; omega
          have h4 : h0 ≤ Btop := by
            by_cases hgt : Btop < h0
            · have : Btop * d1 ≤ h0 * d1 := Nat.mul_le_mul_right d1 (by omega)
              omega
            · omega
          have h5 : (Btop - h0) * u + h0 * u = Btop * u := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        have hstep2 : Btop * (den * (u - h0 * d1)) ≤ Btop * (num * u) := by
          have hA : Btop * (den * (u - h0 * d1)) = den * (Btop * (u - h0 * d1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm Btop den, Nat.mul_assoc]
          have hB : den * (Btop * (u - h0 * d1)) ≤ den * ((Btop - h0) * u) :=
            Nat.mul_le_mul_left den hstep1
          have hC : den * ((Btop - h0) * u) = (den * (Btop - h0)) * u := (Nat.mul_assoc _ _ _).symm
          have hD : (den * (Btop - h0)) * u ≤ (num * Btop) * u := Nat.mul_le_mul_right u hlast
          have hE : (num * Btop) * u = Btop * (num * u) := by
            rw [Nat.mul_comm num Btop, Nat.mul_assoc]
          omega
        exact Nat.le_of_mul_le_mul_left hstep2 hBpos
    | cons h1 rest2 =>
      by_cases hh1 : h1 * d1 < u
      · -- Recurse on (h1 :: rest2)
        have hst' : ∀ h, h ∈ h1 :: rest2 → IsStabilizer u h :=
          fun h hh => hst h (List.Mem.tail _ hh)
        have hadj' : ∀ i, i + 1 < (h1 :: rest2).length →
            den * ((h1 :: rest2).getD (i + 1) 0 - (h1 :: rest2).getD i 0) ≤
            num * (h1 :: rest2).getD (i + 1) 0 := by
          intro i hi
          have h := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          simpa [List.getD] using h
        have hlast' : den * (Btop - (h1 :: rest2).getD ((h1 :: rest2).length - 1) 0) ≤ num * Btop := by
          have heq_len : (h0 :: h1 :: rest2).length - 1 = (h1 :: rest2).length - 1 + 1 := by
            simp only [List.length_cons]; omega
          rw [heq_len] at hlast
          simpa [List.getD] using hlast
        rcases ih hst' (fun _ _ _ => trivial) Btop ⟨h1, rfl, hh1⟩ hBtop hadj' hlast' with
          ⟨h, hmem, hlt, hcmp⟩
        exact ⟨h, List.Mem.tail _ hmem, hlt, hcmp⟩
      · -- h0 * d1 < u ≤ h1 * d1! Done with h0 using hadj 0!
        refine ⟨h0, List.Mem.head _, h0_lt, ?_⟩
        have h01 := hadj 0 (by simp only [List.length_cons]; omega)
        simp only [List.getD] at h01
        have hu_le_h1 : u ≤ h1 * d1 := by omega
        by_cases hh10 : h1 = 0
        · subst hh10; simp at hu_le_h1; omega
        · have hh1_pos : 0 < h1 := by omega
          have hstep1 : h1 * (u - h0 * d1) ≤ (h1 - h0) * u := by
            have h1' : h0 * u ≤ h0 * (h1 * d1) := Nat.mul_le_mul_left h0 hu_le_h1
            have h2' : h0 * (h1 * d1) = h1 * (h0 * d1) := by
              rw [← Nat.mul_assoc, Nat.mul_comm h0 h1, Nat.mul_assoc]
            have h3' : h1 * (u - h0 * d1) + h1 * (h0 * d1) = h1 * u := by
              rw [← Nat.mul_add]; congr 1; omega
            have h4' : h0 ≤ h1 := by
              by_cases hgt : h1 < h0
              · have : h1 * d1 ≤ h0 * d1 := Nat.mul_le_mul_right d1 (by omega)
                omega
              · omega
            have h5' : (h1 - h0) * u + h0 * u = h1 * u := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have hstep2 : h1 * (den * (u - h0 * d1)) ≤ h1 * (num * u) := by
            have hA : h1 * (den * (u - h0 * d1)) = den * (h1 * (u - h0 * d1)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm h1 den, Nat.mul_assoc]
            have hB : den * (h1 * (u - h0 * d1)) ≤ den * ((h1 - h0) * u) :=
              Nat.mul_le_mul_left den hstep1
            have hC : den * ((h1 - h0) * u) = (den * (h1 - h0)) * u := (Nat.mul_assoc _ _ _).symm
            have hD : (den * (h1 - h0)) * u ≤ (num * h1) * u := Nat.mul_le_mul_right u h01
            have hE : (num * h1) * u = h1 * (num * u) := by
              rw [Nat.mul_comm num h1, Nat.mul_assoc]
            omega
          exact Nat.le_of_mul_le_mul_left hstep2 hh1_pos

/-! ## Section 18: First Infinite Composite Family — Complete Resolution of `InCleanClosure (p ^ 2)` -/

/-- **Theorem 65 (Complete Unconditional Resolution of `InCleanClosure (p ^ 2) = (ℤ/p²ℤ)ˣ` for ALL Odd Primes `p ≥ 3`)**:
For EVERY odd prime `p ≥ 3` and EVERY `a ∈ [1, p^2)` with `gcd(a, p^2) = 1`,
`InCleanClosure (p ^ 2) a` holds unconditionally!
Proof: by strong induction on `r`, the least missing unit `r` is prime (Theorem 59) and `r ≥ 5`.
By Theorem 58 applied to `c = 1, 2, 3`, `p` must divide all three shift multipliers `m₁, m₂, m₃`,
forcing `m₁ ≥ p` and `3 * a₁ ≤ r`, hence `(3 * p - 1) * r ≤ 3 * p^2` and `1 ≤ a₁ < p`,
contradicting `p ∣ a₁`! -/
theorem inCleanClosure_full_of_prime_sq {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    ∀ a, 1 ≤ a → a < p ^ 2 → Nat.gcd a (p ^ 2) = 1 → InCleanClosure (p ^ 2) a := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hu_eq : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
  have hu_ge9 : 9 ≤ p ^ 2 := by
    rw [hu_eq]; exact Nat.mul_le_mul hp3 hp3
  have hu_odd : p ^ 2 % 2 = 1 := by
    rw [hu_eq, Nat.mul_mod, hp_odd]
  have h2_in : InCleanClosure (p ^ 2) 2 := by
    have hd : 2 ∣ 1 + 1 * p ^ 2 := by omega
    have hmod : 2 % p ^ 2 = 2 := Nat.mod_eq_of_lt (by omega)
    have h := InCleanClosure.of_dvd (u := p ^ 2) InCleanClosure.one (by omega) hd (by omega)
    rwa [hmod] at h
  intro a
  induction a using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hru hr_cop
    apply Classical.byContradiction
    intro hnot_in
    have hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (p ^ 2) = 1 → InCleanClosure (p ^ 2) x :=
      fun x hx1 hxr hxcop => ih x hxr hx1 (Nat.lt_trans hxr hru) hxcop
    have hr_prime : IsPrime r :=
      inCleanClosure_least_missing_is_prime (by omega) hr1 hru hr_cop hnot_in hmin
    have hr_ne2 : r ≠ 2 := fun h => hnot_in (h ▸ h2_in)
    -- Also rule out r = 3 (when p ≥ 5): p^2 % 3 = 1, so 3 ∣ 2 + 1 * p^2!
    have hr_ne3 : r ≠ 3 := by
      intro hr3
      subst hr3
      have hp_ne3 : p ≠ 3 := by
        intro hp3eq
        subst hp3eq
        have : Nat.gcd 3 (3 ^ 2) = 3 := by decide
        omega
      have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by
        by_cases h0 : p % 3 = 0
        · rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
        · omega
      have hp2_mod3 : p ^ 2 % 3 = 1 := by
        rw [hu_eq, Nat.mul_mod]
        rcases hp_mod3 with h1 | h2
        · rw [h1]
        · rw [h2]
      have hd3 : 3 ∣ 2 + 1 * p ^ 2 := by omega
      have hmod3 : 3 % p ^ 2 = 3 := Nat.mod_eq_of_lt (by omega)
      have h3_in := InCleanClosure.of_dvd (u := p ^ 2) h2_in (by omega) hd3 (by omega)
      rw [hmod3] at h3_in
      exact hnot_in h3_in
    have hr_ge5 : 5 ≤ r := by
      have := hr_prime.1
      by_cases h4 : r = 4
      · subst h4
        rcases hr_prime.2 2 (by decide) with h1 | h2 <;> omega
      · omega
    -- Helper: gcd(m, p^2) ≠ 1 → p ∣ m
    have hp_dvd_of_gcd_ne1 : ∀ m, Nat.gcd m (p ^ 2) ≠ 1 → p ∣ m := by
      intro m hne1
      by_cases hm0 : m = 0
      · exact hm0 ▸ Nat.dvd_zero p
      · by_cases hpm : p ∣ m
        · exact hpm
        · exfalso
          have h1 : Nat.gcd m p = 1 := gcd_prime_eq_one_of_not_dvd hp hpm
          have h2 : Nat.gcd m (p ^ 2) = 1 := by
            rw [hu_eq, Nat.gcd_comm]
            exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact h1) (by rw [Nat.gcd_comm]; exact h1)
          exact hne1 h2
    -- Apply Theorem 58 for c = 1, 2, 3!
    have hm1_dvd : p ∣ (1 * p ^ 2) / r + 1 :=
      hp_dvd_of_gcd_ne1 _ (inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega))
    have hm2_dvd : p ∣ (2 * p ^ 2) / r + 1 :=
      hp_dvd_of_gcd_ne1 _ (inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega))
    have hm3_dvd : p ∣ (3 * p ^ 2) / r + 1 :=
      hp_dvd_of_gcd_ne1 _ (inCleanClosure_least_missing_shift_not_coprime (by omega) hr1 hru hr_cop hnot_in hmin (by omega) (by omega) (by omega))
    let q1 := p ^ 2 / r
    let s := p ^ 2 % r
    have hdiv1 : r * q1 + s = p ^ 2 := Nat.div_add_mod (p ^ 2) r
    have hs_lt : s < r := Nat.mod_lt (p ^ 2) (by omega)
    have hs_pos : 1 ≤ s := by
      by_cases h0 : s = 0
      · have hr_dvd_p2 : r ∣ p ^ 2 := Nat.dvd_of_mod_eq_zero h0
        have hrg : r ∣ Nat.gcd r (p ^ 2) := Nat.dvd_gcd (Nat.dvd_refl r) hr_dvd_p2
        rw [hr_cop] at hrg
        have := Nat.le_of_dvd (by omega) hrg; omega
      · omega
    have hq1_dvd : p ∣ q1 + 1 := by simpa [q1] using hm1_dvd
    -- Deduce 2 * s ≥ r from hm2_dvd
    have h2s_ge : r ≤ 2 * s := by
      by_cases hlt : 2 * s < r
      · exfalso
        have hq2 : (2 * p ^ 2) / r = 2 * q1 := by
          have h2eq : 2 * p ^ 2 = 2 * s + (2 * q1) * r := by
            have : 2 * (r * q1 + s) = 2 * p ^ 2 := congrArg (2 * ·) hdiv1
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 r, Nat.mul_assoc, Nat.mul_comm r (2 * q1)] at this
            omega
          rw [h2eq, Nat.add_mul_div_right _ _ (by omega : 0 < r), Nat.div_eq_of_lt hlt, Nat.zero_add]
        rw [hq2] at hm2_dvd
        have h2m1 : p ∣ 2 * (q1 + 1) := Nat.dvd_mul_left_of_dvd hq1_dvd 2
        have hsub : 2 * (q1 + 1) - (2 * q1 + 1) = 1 := by omega
        have hp1 : p ∣ 1 := hsub ▸ Nat.dvd_sub h2m1 hm2_dvd
        have := Nat.le_of_dvd (by omega) hp1; omega
      · omega
    -- Deduce 3 * s ≥ 2 * r from hm3_dvd
    have h3s_ge : 2 * r ≤ 3 * s := by
      by_cases hlt : 3 * s < 2 * r
      · exfalso
        have hq3 : (3 * p ^ 2) / r = 3 * q1 + 1 := by
          have h3eq : 3 * p ^ 2 = (3 * s - r) + (3 * q1 + 1) * r := by
            have : 3 * (r * q1 + s) = 3 * p ^ 2 := congrArg (3 * ·) hdiv1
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
    -- Now a1 = r - s satisfies 1 ≤ a1, 3 * a1 ≤ r, p ∣ a1, AND (3*p - 1) * r ≤ 3 * p^2 => a1 < p, contradiction!
    let a1 := r - s
    have ha1_pos : 1 ≤ a1 := by omega
    have ha1_3 : 3 * a1 ≤ r := by omega
    have hm1_ge_p : p ≤ q1 + 1 := Nat.le_of_dvd (Nat.succ_pos q1) hq1_dvd
    have hm1_r : (q1 + 1) * r = p ^ 2 + a1 := by
      have : (q1 + 1) * r = r * q1 + r := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      simp only [a1]; omega
    have hp_dvd_a1 : p ∣ a1 := by
      have hp_lhs : p ∣ (q1 + 1) * r := Nat.dvd_mul_right_of_dvd hq1_dvd r
      have hp_p2 : p ∣ p ^ 2 := by rw [hu_eq]; exact Nat.dvd_mul_left p p
      have hsub : (q1 + 1) * r - p ^ 2 = a1 := by omega
      exact hsub ▸ Nat.dvd_sub hp_lhs hp_p2
    have ha1_ge_p : p ≤ a1 := Nat.le_of_dvd ha1_pos hp_dvd_a1
    have hpr_le : p * r ≤ p ^ 2 + a1 := by
      have h1 : p * r ≤ (q1 + 1) * r := Nat.mul_le_mul_right r hm1_ge_p
      omega
    -- 3 * p * r ≤ 3 * p^2 + 3 * a1 ≤ 3 * p^2 + r => 3 * p * (3 * a1) ≤ 3 * p * r ≤ 3 * p^2 + r ...
    -- Even cleaner: since p ≤ a1 and 3 * a1 ≤ r, we have 3 * p ≤ r, so p * (3 * p) ≤ p * r ≤ p^2 + a1 ≤ p^2 + r/3!
    -- Wait: (3*p - 1) * r ≤ 3 * p^2 AND 3 * p ≤ r => (3*p - 1) * (3*p) ≤ 3 * p^2 => 9*p^2 - 3*p ≤ 3*p^2 => 6*p^2 ≤ 3*p, IMPOSSIBLE!
    have h3p_le_r : 3 * p ≤ r := by omega
    have hbound : 3 * (p * r) ≤ 3 * p ^ 2 + r := by omega
    have hlow : 3 * (p * (3 * p)) ≤ 3 * (p * r) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left p h3p_le_r)
    have h9 : 3 * (p * (3 * p)) = 9 * p ^ 2 := by
      rw [hu_eq]
      have h1 : p * (3 * p) = 3 * (p * p) := by
        rw [← Nat.mul_assoc, Nat.mul_comm p 3, Nat.mul_assoc]
      rw [h1, ← Nat.mul_assoc]
    omega

/-- **Theorem 66 (End-to-End Divisibility Resolution for Prime-Square Half-Periods `q = 2 * p^2`)**:
Combining Theorem 44 (`divisibility_of_full_clean_closure`) and Theorem 65 (`inCleanClosure_full_of_prime_sq`):
whenever `q` is a valid period of `T(·, n)` (`3 ∣ 2n - 1`) whose half-period `q / 2 = p ^ 2`
for an odd prime `p` (e.g. `q = 18`), EVERY prime `r ∣ (2n - 1)` with `r ≤ 2 * q` divides `q`! -/
theorem divisibility_of_prime_sq_half_period (n q p : Nat) (hn : 1 ≤ n)
    (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hq_half : q / 2 = p ^ 2) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q :=
  divisibility_of_full_clean_closure n q hn h3 hv (fun a ha1 hau hcop => by
    rw [hq_half] at hau hcop ⊢
    exact inCleanClosure_full_of_prime_sq hp hp_odd a ha1 hau hcop)

end OeisA380328
