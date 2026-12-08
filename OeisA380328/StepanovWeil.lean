import OeisA380328.StepanovPoly

namespace OeisA380328

/-!
### Section 34: Stepanov's Elementary Proof of the Hasse–Weil Point-Count Bound over `𝔽_p`

Instantiating the Section 33 Stepanov engine (`stepanov_auxiliary_poly_root_bound`) with the
Frobenius basis `B_{a, j, k}(X) = X^a * g(X)^(j * h) * X^(k * p)` (`h = (p - 1) / d`), we
prove **Stepanov's 1969 Elementary Hasse–Weil Upper Bound** in **100% pure Lean 4.36.0**
(zero Mathlib, zero algebraic geometry, zero complex numbers, zero `sorry`):

1. **General Power-Residue Point-Count Bound (`stepanov_weil_power_residue_bound`)**:
   For ANY odd prime `p`, ANY `d ∣ p - 1` (`h = (p - 1) / d`), ANY `λ ≢ 0 (mod p)`, ANY
   polynomial `g ∈ 𝔽_p[X]` of exact degree `s ≥ 1` with `gcd(d, s) = 1`, and ANY `A, K, m ≥ 1`
   satisfying `m ≤ p`, `d * (A + s) ≤ p - 1`, and `2 * m * (A + K) + m * (m - 1) * s < 2 * d * A * K`:
   The number `N` of points `x ∈ [0, p)` with `g(x) ≢ 0 (mod p)` and `g(x)^h ≡ λ (mod p)` satisfies
     **`N * m ≤ (A - 1) + (d - 1) * s * h + (K - 1) * p`**!

2. **Unconditional Explicit Hasse–Weil Hyperelliptic Bound (`stepanov_weil_hyperelliptic_bound`)**:
   Setting `d = 2`, `K = Nat.sqrt p`, `m = 2 * K - 6 * s - 6`, `A = p / 3 + 1`:
   For **EVERY** odd prime `p ≥ (6 * s + 6)^2` and **EVERY** odd-degree polynomial `g ∈ 𝔽_p[X]`
   of exact degree `s ≥ 1` (e.g. elliptic curves `y² = x³ + a x + b` with `s = 3`, genus-2 curves
   with `s = 5`, etc.) and **EVERY** `λ ≢ 0 (mod p)`:
     **`2 * N ≤ p + (8 * s + 8) * (Nat.sqrt p + 1)`**!
-/

/-! #### Part 1: Binomial Divisibility, Fermat's Little Theorem, & Formal Polynomial Ring Algebra -/

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private theorem natFact_mod_ne_zero {p : Nat} (hp : IsPrime p) :
    ∀ t, t < p → natFact t % p ≠ 0 := by
  intro t
  induction t with
  | zero =>
    intro _; simp only [natFact]
    have := hp.1; rw [Nat.mod_eq_of_lt (by omega)]; omega
  | succ k ih =>
    intro hkp h0
    simp only [natFact] at h0
    have hd : p ∣ (k + 1) * natFact k := Nat.dvd_of_mod_eq_zero h0
    rcases prime_dvd_mul hp hd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · exact ih (by omega) (Nat.mod_eq_zero_of_dvd h2)

private theorem natChoose_mul_eq : ∀ n k, (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k' => simp [natChoose]
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      simp only [natChoose, Nat.mul_one]
      -- natChoose (m + 1) 1 = m + 1
      have h1 : ∀ t, natChoose t 1 = t := by
        intro t; induction t with
        | zero => rfl
        | succ r ihr => simp only [natChoose, ihr]; omega
      rw [h1 m]; omega
    | succ k' =>
      have h1 := ih k'
      have h2 := ih (k' + 1)
      change (k' + 2) * (natChoose (m + 1) (k' + 1) + natChoose (m + 1) (k' + 2)) =
          (m + 2) * natChoose (m + 1) (k' + 1)
      have hstep1 : (k' + 2) * (natChoose (m + 1) (k' + 1) + natChoose (m + 1) (k' + 2)) =
          (k' + 1) * natChoose (m + 1) (k' + 1) + natChoose (m + 1) (k' + 1) + (k' + 2) * natChoose (m + 1) (k' + 2) := by
        rw [Nat.mul_add, Nat.add_mul (k' + 1) 1, Nat.one_mul]
      rw [hstep1, h1, h2]
      have hrec : natChoose (m + 1) (k' + 1) = natChoose m k' + natChoose m (k' + 1) := rfl
      have hstep2 : (m + 2) * (natChoose m k' + natChoose m (k' + 1)) =
          (m + 1) * natChoose m k' + (natChoose m k' + natChoose m (k' + 1)) + (m + 1) * natChoose m (k' + 1) := by
        rw [Nat.mul_add, Nat.add_mul (m + 1) 1, Nat.one_mul, Nat.add_mul (m + 1) 1, Nat.one_mul]; omega
      rw [hrec, hstep2]

private theorem prime_dvd_natChoose {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ natChoose p k := by
  have hp2 := hp.1
  have heq := natChoose_mul_eq (p - 1) (k - 1)
  have hp1 : p - 1 + 1 = p := by omega
  have hk1' : k - 1 + 1 = k := by omega
  rw [hp1, hk1'] at heq
  have hd : p ∣ k * natChoose p k := ⟨natChoose (p - 1) (k - 1), heq⟩
  rcases prime_dvd_mul hp hd with hpk | hpc
  · have := Nat.le_of_dvd (by omega) hpk; omega
  · exact hpc

private theorem nat_pow_add_mod_prime {p : Nat} (hp : IsPrime p) (a b : Nat) :
    ((a + b) ^ p) % p = (a ^ p + b ^ p) % p := by
  -- Prove binomial expansion (a + b)^n = ∑_{k=0}^n C(n, k) a^(n-k) b^k via Nat sum
  have hbinom : ∀ n : Nat, (((a + b) ^ n : Nat) : Int) =
      sumInt (n + 1) (fun k => ((natChoose n k : Nat) : Int) * ((a : Int) ^ (n - k)) * ((b : Int) ^ k)) := by
    intro n
    induction n with
    | zero => simp [sumInt, natChoose]
    | succ m ih =>
      have hpow : (((a + b) ^ (m + 1) : Nat) : Int) = ((a : Int) + (b : Int)) * (((a + b) ^ m : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
      rw [hpow, ih, Int.add_mul, ← sumInt_mul_left, ← sumInt_mul_left]
      -- Split RHS at k = 0 (peel_zero) and k = m + 1 (sumInt on RHS), and LHS first sum at k = 0, second at k = m
      have hR_split : sumInt (m + 1 + 1) (fun k => ((natChoose (m + 1) k : Nat) : Int) * (a : Int) ^ (m + 1 - k) * (b : Int) ^ k) =
          (a : Int) ^ (m + 1) +
          sumInt m (fun r => ((natChoose (m + 1) (r + 1) : Nat) : Int) * (a : Int) ^ (m + 1 - (r + 1)) * (b : Int) ^ (r + 1)) +
          (b : Int) ^ (m + 1) := by
        rw [sumInt_peel_zero (m + 1)]
        have h0' : natChoose (m + 1) 0 = 1 := rfl
        rw [h0', Nat.sub_zero, Int.pow_zero, Int.mul_one]
        have h1' : ((1 : Nat) : Int) * (a : Int) ^ (m + 1) = (a : Int) ^ (m + 1) := Int.one_mul _
        rw [h1', sumInt]
        have hlast : natChoose (m + 1) (m + 1) = 1 := by
          have hself : ∀ t, natChoose t t = 1 := by
            intro t; induction t with
            | zero => rfl
            | succ r ihr => simp only [natChoose, ihr, natChoose_eq_zero_of_lt (by omega : r < r + 1), Nat.add_zero]
          exact hself (m + 1)
        have hsub0 : m + 1 - (m + 1) = 0 := by omega
        rw [hlast, hsub0, Int.pow_zero]
        have h2' : ((1 : Nat) : Int) * 1 * (b : Int) ^ (m + 1) = (b : Int) ^ (m + 1) := by simp
        rw [h2']; omega
      rw [hR_split]
      have hL1 : sumInt (m + 1) (fun i => (a : Int) * (((natChoose m i : Nat) : Int) * (a : Int) ^ (m - i) * (b : Int) ^ i)) =
          (a : Int) ^ (m + 1) +
          sumInt m (fun r => (a : Int) * (((natChoose m (r + 1) : Nat) : Int) * (a : Int) ^ (m - (r + 1)) * (b : Int) ^ (r + 1))) := by
        rw [sumInt_peel_zero m]
        have h00 : natChoose m 0 = 1 := by cases m <;> rfl
        rw [h00, Nat.sub_zero, Int.pow_zero, Int.mul_one]
        congr 1; rw [Int.pow_succ]; have : ((1 : Nat) : Int) * (a : Int) ^ m = (a : Int) ^ m := Int.one_mul _; rw [this]; ac_rfl
      have hL2 : sumInt (m + 1) (fun i => (b : Int) * (((natChoose m i : Nat) : Int) * (a : Int) ^ (m - i) * (b : Int) ^ i)) =
          sumInt m (fun k => (b : Int) * (((natChoose m k : Nat) : Int) * (a : Int) ^ (m - k) * (b : Int) ^ k)) +
          (b : Int) ^ (m + 1) := by
        rw [sumInt]
        have hself_m : natChoose m m = 1 := by
          have hself : ∀ t, natChoose t t = 1 := by
            intro t; induction t with
            | zero => rfl
            | succ r ihr => simp only [natChoose, ihr, natChoose_eq_zero_of_lt (by omega : r < r + 1), Nat.add_zero]
          exact hself m
        have hsub_mm : m - m = 0 := by omega
        rw [hself_m, hsub_mm, Int.pow_zero]
        congr 1
        have hb1 : ((1 : Nat) : Int) * 1 * (b : Int) ^ m = (b : Int) ^ m := by simp
        rw [hb1, Int.pow_succ]; ac_rfl
      rw [hL1, hL2]

      -- Match the two middle sums sumInt m ... + sumInt m ... = sumInt m (k ↦ C(m+1, k+1) a^(m-k) b^(k+1))
      have hmid : sumInt m (fun r => (a : Int) * (((natChoose m (r + 1) : Nat) : Int) * (a : Int) ^ (m - (r + 1)) * (b : Int) ^ (r + 1))) +
          sumInt m (fun k => (b : Int) * (((natChoose m k : Nat) : Int) * (a : Int) ^ (m - k) * (b : Int) ^ k)) =
          sumInt m (fun r => ((natChoose (m + 1) (r + 1) : Nat) : Int) * (a : Int) ^ (m + 1 - (r + 1)) * (b : Int) ^ (r + 1)) := by
        rw [← sumInt_add]
        apply sumInt_congr; intro r hr
        have hpa : ((natChoose (m + 1) (r + 1) : Nat) : Int) =
            ((natChoose m r : Nat) : Int) + ((natChoose m (r + 1) : Nat) : Int) := by
          simp only [natChoose]; push_cast; rfl
        have hsub1 : m + 1 - (r + 1) = m - r := by omega
        have hpow_a : (a : Int) ^ (m - r) = (a : Int) * (a : Int) ^ (m - (r + 1)) := by
          have heq : m - r = (m - (r + 1)) + 1 := by omega
          rw [heq, Int.pow_succ]; ac_rfl
        have hpow_b : (b : Int) ^ (r + 1) = (b : Int) * (b : Int) ^ r := by rw [Int.pow_succ]; ac_rfl
        rw [hpa, hsub1, Int.add_mul, Int.add_mul]
        have hT1 : (b : Int) * (((natChoose m r : Nat) : Int) * (a : Int) ^ (m - r) * (b : Int) ^ r) =
            ((natChoose m r : Nat) : Int) * (a : Int) ^ (m - r) * (b : Int) ^ (r + 1) := by
          rw [hpow_b]; ac_rfl
        have hT2 : (a : Int) * (((natChoose m (r + 1) : Nat) : Int) * (a : Int) ^ (m - (r + 1)) * (b : Int) ^ (r + 1)) =
            ((natChoose m (r + 1) : Nat) : Int) * (a : Int) ^ (m - r) * (b : Int) ^ (r + 1) := by
          rw [hpow_a]; ac_rfl
        rw [hT1, hT2]; omega
      omega
  have hcast_eq : (((a + b) ^ p : Nat) : Int) % (p : Int) = (((a ^ p + b ^ p : Nat) : Int)) % (p : Int) := by
    have hp2 := hp.1
    have hself_p : natChoose p p = 1 := by
      have hself : ∀ t, natChoose t t = 1 := by
        intro t; induction t with
        | zero => rfl
        | succ r ihr => simp only [natChoose, ihr, natChoose_eq_zero_of_lt (by omega : r < r + 1), Nat.add_zero]
      exact hself p
    have h0p : natChoose p 0 = 1 := by cases p <;> rfl
    have hmid0 : sumInt (p - 1) (fun r => ((natChoose p (r + 1) : Nat) : Int) * (a : Int) ^ (p - (r + 1)) * (b : Int) ^ (r + 1)) % (p : Int) = 0 := by
      apply sumInt_of_mod_zero; intro r hr
      have hd := prime_dvd_natChoose hp (by omega : 1 ≤ r + 1) (by omega : r + 1 < p)
      have h0 : ((natChoose p (r + 1) : Nat) : Int) % (p : Int) = 0 := by
        rcases hd with ⟨q, hq⟩; rw [hq]; push_cast; rw [Int.mul_emod_right]
      rw [Int.mul_emod, Int.mul_emod ((natChoose p (r + 1) : Nat) : Int), h0, Int.zero_mul, Int.zero_emod, Int.zero_mul, Int.zero_emod]
    have hdecomp : sumInt (p + 1) (fun k => ((natChoose p k : Nat) : Int) * (a : Int) ^ (p - k) * (b : Int) ^ k) =
        ((a ^ p + b ^ p : Nat) : Int) +
        sumInt (p - 1) (fun r => ((natChoose p (r + 1) : Nat) : Int) * (a : Int) ^ (p - (r + 1)) * (b : Int) ^ (r + 1)) := by
      rw [sumInt_peel_zero p]
      have hpeq : p = (p - 1) + 1 := by omega
      have htail : sumInt p (fun r => ((natChoose p (r + 1) : Nat) : Int) * (a : Int) ^ (p - (r + 1)) * (b : Int) ^ (r + 1)) =
          sumInt (p - 1) (fun r => ((natChoose p (r + 1) : Nat) : Int) * (a : Int) ^ (p - (r + 1)) * (b : Int) ^ (r + 1)) +
          ((natChoose p p : Nat) : Int) * (a : Int) ^ (p - p) * (b : Int) ^ p := by
        have hgo : ∀ n, n = p - 1 + 1 →
            sumInt n (fun r => ((natChoose p (r + 1) : Nat) : Int) * (a : Int) ^ (p - (r + 1)) * (b : Int) ^ (r + 1)) =
            sumInt (p - 1) (fun r => ((natChoose p (r + 1) : Nat) : Int) * (a : Int) ^ (p - (r + 1)) * (b : Int) ^ (r + 1)) +
            ((natChoose p p : Nat) : Int) * (a : Int) ^ (p - p) * (b : Int) ^ p := by
          intro n hn; rw [hn, sumInt]
          have hp1 : p - 1 + 1 = p := by omega
          rw [hp1]
        exact hgo p hpeq
      rw [htail, h0p, hself_p]
      have hpp : p - p = 0 := by omega
      rw [hpp, Nat.sub_zero, Int.pow_zero, Int.pow_zero]
      push_cast; omega
    rw [hbinom p, hdecomp, Int.add_emod, hmid0, Int.add_zero, Int.emod_emod]
  have h1 : (((a + b) ^ p % p : Nat) : Int) = (((a ^ p + b ^ p) % p : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_emod]; exact hcast_eq
  omega

/-- Fermat's Little Theorem in `ℤ`: `x^p ≡ x (mod p)` for every `x : Int`. -/
private theorem fermat_little_int {p : Nat} (hp : IsPrime p) (x : Int) :
    (x ^ p) % (p : Int) = x % (p : Int) := by
  have hp2 := hp.1
  have hnat : ∀ n : Nat, (n ^ p) % p = n % p := by
    intro n
    induction n with
    | zero => rw [Nat.zero_pow (by omega)]
    | succ m ih =>
      rw [nat_pow_add_mod_prime hp m 1, Nat.one_pow, Nat.add_mod, ih, ← Nat.add_mod]
  have hnn : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
  have hlt : x % (p : Int) < (p : Int) := Int.emod_lt_of_pos x (by omega)
  have hpow_mod : (x ^ p) % (p : Int) = ((x % (p : Int)) ^ p) % (p : Int) := by
    have hgo : ∀ k : Nat, (x ^ k) % (p : Int) = ((x % (p : Int)) ^ k) % (p : Int) := by
      intro k
      induction k with
      | zero => simp
      | succ t iht =>
        rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, iht, Int.mul_emod ((x % (p : Int)) ^ t), Int.emod_emod]
    exact hgo p
  rw [hpow_mod]
  let r := (x % (p : Int)).toNat
  have hr_cast : (r : Int) = x % (p : Int) := Int.toNat_of_nonneg hnn
  rw [← hr_cast]
  have h1 : ((r ^ p % p : Nat) : Int) = ((r % p : Nat) : Int) := by rw [hnat r]
  rw [Int.natCast_emod, Int.natCast_pow, Int.natCast_emod] at h1
  rw [h1, hr_cast, Int.emod_emod]

/-- Polynomial addition. -/
def polyAdd (a b : Nat → Int) : Nat → Int := fun i => a i + b i

/-- Polynomial scalar multiplication. -/
def polyScale (c : Int) (a : Nat → Int) : Nat → Int := fun i => c * a i

/-- Polynomial multiplication (for `a` supported on `[0, Da]` and `b` on `[0, Db]`). -/
def polyMul (a b : Nat → Int) : Nat → Int :=
  fun i => sumInt (i + 1) (fun j => a j * b (i - j))

/-- Monomial `X^n`. -/
def polyMonom (n : Nat) : Nat → Int := fun i => if i = n then 1 else 0

/-- Polynomial exponentiation `a^n`. -/
def polyPow (a : Nat → Int) : Nat → Nat → Int
  | 0 => polyMonom 0
  | n + 1 => polyMul (polyPow a n) a

/-- Formal derivative `D(a)(X) = ∑ (i + 1) a_{i+1} X^i`. -/
def polyDeriv (a : Nat → Int) : Nat → Int := fun i => ((i + 1 : Nat) : Int) * a (i + 1)

/-- Iterated formal derivative `D^t(a)`. -/
def polyDerivIter : Nat → (Nat → Int) → (Nat → Int)
  | 0, a => a
  | t + 1, a => polyDeriv (polyDerivIter t a)

private theorem polyEvalInt_add (D : Nat) (a b : Nat → Int) (x : Int) :
    polyEvalInt D (polyAdd a b) x = polyEvalInt D a x + polyEvalInt D b x := by
  dsimp only [polyEvalInt, polyAdd]
  rw [sumInt_congr (fun i _ => Int.add_mul (a i) (b i) (x ^ i)), sumInt_add]

private theorem polyEvalInt_scale (D : Nat) (c : Int) (a : Nat → Int) (x : Int) :
    polyEvalInt D (polyScale c a) x = c * polyEvalInt D a x := by
  dsimp only [polyEvalInt, polyScale]
  rw [← sumInt_mul_left]
  exact sumInt_congr (fun i _ => Int.mul_assoc c (a i) (x ^ i))

private theorem polyEvalInt_monom (D n : Nat) (hn : n ≤ D) (x : Int) :
    polyEvalInt D (polyMonom n) x = x ^ n := by
  dsimp only [polyEvalInt, polyMonom]
  rw [sumInt_split_at (by omega : n < D + 1)]
  rw [ite_eq_left rfl, Int.one_mul]
  have hrest : sumInt (D + 1) (fun i => if i = n then 0 else (if i = n then (1 : Int) else 0) * x ^ i) = 0 := by
    rw [sumInt_congr (fun i _ => by
      by_cases h : i = n
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Int.zero_mul])]
    rw [sumInt_const]; simp
  rw [hrest, Int.zero_add]

private theorem polyEvalInt_eq_of_zero_above {D1 D2 : Nat} (hle : D1 ≤ D2) {a : Nat → Int}
    (hz : ∀ i, D1 < i → a i = 0) (x : Int) :
    polyEvalInt D2 a x = polyEvalInt D1 a x := by
  dsimp only [polyEvalInt]
  induction D2 with
  | zero =>
    have : D1 = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases h : D1 ≤ k
    · rw [sumInt, ih h, hz (k + 1) (by omega), Int.zero_mul, Int.add_zero]
    · have : D1 = k + 1 := by omega
      subst this; rfl

private theorem polyMul_zero_above {Da Db : Nat} {a b : Nat → Int}
    (ha : ∀ i, Da < i → a i = 0) (hb : ∀ j, Db < j → b j = 0) :
    ∀ i, Da + Db < i → polyMul a b i = 0 := by
  intro i hi
  dsimp only [polyMul]
  rw [sumInt_congr (g := fun _ => (0 : Int)) (fun j hj => by
    by_cases hja : Da < j
    · rw [ha j hja, Int.zero_mul]
    · rw [hb (i - j) (by omega), Int.mul_zero]), sumInt_const]; simp

private theorem polyMul_lead {Da Db : Nat} {a b : Nat → Int}
    (ha : ∀ i, Da < i → a i = 0) (hb : ∀ j, Db < j → b j = 0) :
    polyMul a b (Da + Db) = a Da * b Db := by
  dsimp only [polyMul]
  rw [sumInt_split_at (by omega : Da < Da + Db + 1)]
  have hsub : Da + Db - Da = Db := by omega
  rw [hsub]
  have hrest : sumInt (Da + Db + 1) (fun j => if j = Da then 0 else a j * b (Da + Db - j)) = 0 := by
    rw [sumInt_congr (g := fun _ => (0 : Int)) (fun j hj => by
      by_cases h1 : j = Da
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : Da < j
        · rw [ha j h2, Int.zero_mul]
        · rw [hb (Da + Db - j) (by omega), Int.mul_zero]), sumInt_const]; simp
  rw [hrest, Int.zero_add]

private theorem polyEvalInt_mul {Da Db : Nat} {a b : Nat → Int}
    (ha : ∀ i, Da < i → a i = 0) (hb : ∀ j, Db < j → b j = 0) (x : Int) :
    polyEvalInt (Da + Db) (polyMul a b) x = polyEvalInt Da a x * polyEvalInt Db b x := by
  dsimp only [polyEvalInt, polyMul]
  -- Expand RHS as double sum over j ≤ Da, k ≤ Db, then match with diagonal sum over i ≤ Da + Db
  have hLHS : sumInt (Da + Db + 1) (fun i => sumInt (i + 1) (fun j => a j * b (i - j)) * x ^ i) =
      sumInt (Da + Db + 1) (fun i => sumInt (Da + 1) (fun j =>
        if j ≤ i then a j * b (i - j) * x ^ i else 0)) := by
    apply sumInt_congr; intro i hi
    rw [← sumInt_mul_right]
    -- Compare sumInt (i + 1) f with sumInt (Da + 1) (if j ≤ i then f j else 0), since a j = 0 for j > Da!
    have hgen : ∀ n m (f : Nat → Int), (∀ j, m ≤ j → f j = 0) →
        sumInt n f = sumInt m (fun j => if j < n then f j else 0) := by
      intro n m f hf
      induction n with
      | zero =>
        simp only [sumInt]
        symm
        rw [sumInt_congr (g := fun _ => (0 : Int)) (fun j _ => by simp), sumInt_const]; simp
      | succ t iht =>
        simp only [sumInt, iht]
        by_cases htm : t < m
        · rw [sumInt_split_at htm (fun j => if j < t + 1 then f j else 0), ite_eq_left (by omega : t < t + 1)]
          congr 1
          apply sumInt_congr; intro j _
          by_cases hjt : j = t
          · subst hjt; simp
          · rw [ite_eq_right hjt]
            by_cases hjlt : j < t
            · rw [ite_eq_left hjlt, ite_eq_left (by omega : j < t + 1)]
            · rw [ite_eq_right hjlt, ite_eq_right (by omega : ¬ j < t + 1)]
        · rw [hf t (by omega), Int.add_zero]
          apply sumInt_congr; intro j hj
          rw [ite_eq_left (by omega : j < t), ite_eq_left (by omega : j < t + 1)]
    have h0 := hgen (i + 1) (Da + 1) (fun j => a j * b (i - j) * x ^ i)
      (fun j hj => by rw [ha j (by omega), Int.zero_mul, Int.zero_mul])
    rw [h0]
    apply sumInt_congr; intro j _
    by_cases hji : j ≤ i
    · rw [ite_eq_left (by omega : j < i + 1), ite_eq_left hji]
    · rw [ite_eq_right (by omega : ¬ j < i + 1), ite_eq_right hji]
  rw [hLHS, sumInt_comm (Da + Db + 1) (Da + 1)]
  rw [← sumInt_mul_right]
  apply sumInt_congr; intro j hj
  rw [← sumInt_mul_left]
  -- Shift i = j + k for k ∈ [0, Db]:
  have hshift : sumInt (Da + Db + 1) (fun i => if j ≤ i then a j * b (i - j) * x ^ i else 0) =
      sumInt (Db + 1) (fun k => a j * x ^ j * (b k * x ^ k)) := by
    have hzero_top : ∀ m, j + Db + 1 ≤ m →
        sumInt m (fun i => if j ≤ i then a j * b (i - j) * x ^ i else 0) =
        sumInt (j + Db + 1) (fun i => if j ≤ i then a j * b (i - j) * x ^ i else 0) := by
      intro m hm
      induction m with
      | zero => omega
      | succ t iht =>
        by_cases hle : j + Db + 1 ≤ t
        · simp only [sumInt, iht hle]
          rw [ite_eq_left (by omega : j ≤ t), hb (t - j) (by omega), Int.mul_zero, Int.zero_mul, Int.add_zero]
        · have : t + 1 = j + Db + 1 := by omega
          rw [this]
    rw [hzero_top (Da + Db + 1) (by omega)]
    have hgo : ∀ t, sumInt (j + t) (fun i => if j ≤ i then a j * b (i - j) * x ^ i else 0) =
        sumInt t (fun k => a j * x ^ j * (b k * x ^ k)) := by
      intro t
      induction t with
      | zero =>
        simp only [Nat.add_zero, sumInt]
        rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i hi => ite_eq_right (by omega)), sumInt_const]; simp
      | succ r ihr =>
        have heq : j + (r + 1) = (j + r) + 1 := by omega
        rw [heq, sumInt, sumInt, ihr, ite_eq_left (by omega : j ≤ j + r)]
        congr 1
        have hsub : j + r - j = r := by omega
        rw [hsub, Int.pow_add]; ac_rfl
    exact hgo (Db + 1)
  exact hshift

private theorem polyPow_zero_above {s : Nat} {g : Nat → Int} (hg : ∀ i, s < i → g i = 0) :
    ∀ n i, n * s < i → polyPow g n i = 0 := by
  intro n
  induction n with
  | zero => intro i hi; simp [polyPow, polyMonom]; omega
  | succ m ih =>
    intro i hi
    exact polyMul_zero_above (Da := m * s) (Db := s) ih hg i (by rw [Nat.succ_mul] at hi; exact hi)

private theorem polyPow_lead {s : Nat} {g : Nat → Int} (hg : ∀ i, s < i → g i = 0) :
    ∀ n, polyPow g n (n * s) = g s ^ n := by
  intro n
  induction n with
  | zero => simp [polyPow, polyMonom]
  | succ m ih =>
    have hmul : (m + 1) * s = m * s + s := by rw [Nat.succ_mul]
    rw [hmul, polyPow, polyMul_lead (polyPow_zero_above hg m) hg, ih, Int.pow_succ]

private theorem polyEvalInt_pow {s : Nat} {g : Nat → Int} (hg : ∀ i, s < i → g i = 0) (x : Int) :
    ∀ n, polyEvalInt (n * s) (polyPow g n) x = (polyEvalInt s g x) ^ n := by
  intro n
  induction n with
  | zero => simp [polyPow, polyEvalInt, polyMonom, sumInt]
  | succ m ih =>
    have hmul : (m + 1) * s = m * s + s := by rw [Nat.succ_mul]
    rw [hmul, polyPow, polyEvalInt_mul (polyPow_zero_above hg m) hg, ih, Int.pow_succ]

/-! #### Part 2: Formal Derivative Rules & Exact Link to Hasse Hyperderivatives -/

private theorem polyDeriv_zero_above {D : Nat} {a : Nat → Int} (ha : ∀ i, D < i → a i = 0) :
    ∀ i, D < i → polyDeriv a i = 0 := by
  intro i hi; dsimp only [polyDeriv]; rw [ha (i + 1) (by omega), Int.mul_zero]

private theorem polyDeriv_add (a b : Nat → Int) :
    polyDeriv (polyAdd a b) = polyAdd (polyDeriv a) (polyDeriv b) := by
  funext i; dsimp only [polyDeriv, polyAdd]; rw [Int.mul_add]

private theorem polyDeriv_scale (c : Int) (a : Nat → Int) :
    polyDeriv (polyScale c a) = polyScale c (polyDeriv a) := by
  funext i; dsimp only [polyDeriv, polyScale]; ac_rfl

/-- Product rule for formal derivatives: `D(a * b) = D(a) * b + a * D(b)`. -/
private theorem polyDeriv_mul (a b : Nat → Int) :
    polyDeriv (polyMul a b) = polyAdd (polyMul (polyDeriv a) b) (polyMul a (polyDeriv b)) := by
  funext i
  dsimp only [polyDeriv, polyMul, polyAdd]
  -- LHS: (i + 1) * ∑_{j=0}^{i+1} a j * b (i + 1 - j)
  -- Split j = i + 1 from first sum and j = 0 from second sum!
  have h1 : sumInt (i + 1) (fun j => ((j + 1 : Nat) : Int) * a (j + 1) * b (i - j)) =
      sumInt (i + 2) (fun j => (j : Int) * a j * b (i + 1 - j)) := by
    rw [sumInt_peel_zero (i + 1)]
    simp only [Int.ofNat_zero, Int.zero_mul, Int.zero_add]
    apply sumInt_congr; intro r _
    have hsub : i + 1 - (r + 1) = i - r := by omega
    rw [hsub]
  have h2 : sumInt (i + 1) (fun j => a j * (((i - j + 1 : Nat) : Int) * b (i - j + 1))) =
      sumInt (i + 2) (fun j => ((i + 1 - j : Nat) : Int) * a j * b (i + 1 - j)) := by
    symm
    rw [sumInt]
    have hlast : i + 1 - (i + 1) = 0 := by omega
    rw [hlast, Int.ofNat_zero, Int.zero_mul, Int.zero_mul, Int.add_zero]
    apply sumInt_congr; intro j hj
    have hsub : i - j + 1 = i + 1 - j := by omega
    rw [hsub]; ac_rfl
  rw [h1, h2, ← sumInt_add, ← sumInt_mul_left]
  apply sumInt_congr; intro j hj
  have hsum_coeff : (j : Int) + ((i + 1 - j : Nat) : Int) = ((i + 1 : Nat) : Int) := by omega
  have hstep : (j : Int) * a j * b (i + 1 - j) + ((i + 1 - j : Nat) : Int) * a j * b (i + 1 - j) =
      ((j : Int) + ((i + 1 - j : Nat) : Int)) * (a j * b (i + 1 - j)) := by
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  rw [hstep, hsum_coeff]

/-! #### Part 3: Clean Self-Contained Helper Lemmas for `polyMul` Commutativity/Associativity & `D^t` -/

private theorem polyMul_monom_zero_left (a : Nat → Int) :
    polyMul (polyMonom 0) a = a := by
  funext i
  dsimp only [polyMul, polyMonom]
  rw [sumInt_peel_zero i, ite_eq_left rfl, Int.one_mul, Nat.sub_zero]
  rw [sumInt_congr (g := fun _ => (0 : Int)) (fun r _ => by simp), sumInt_const]; simp

private theorem polyMul_comm (a b : Nat → Int) : polyMul a b = polyMul b a := by
  funext i
  dsimp only [polyMul]
  -- Reverse index j ↦ i - j on [0, i + 1) via sumInt_bijection!
  have h1 : ∀ j, j < i + 1 → i - j < i + 1 := fun j _ => by omega
  have h2 : ∀ j1 j2, j1 < i + 1 → j2 < i + 1 → i - j1 = i - j2 → j1 = j2 := fun _ _ _ _ h => by omega
  have h3 : ∀ y, y < i + 1 → ∃ j, j < i + 1 ∧ i - j = y := fun y hy => ⟨i - y, by omega, by omega⟩
  have hrev := sumInt_bijection (fun k => b k * a (i - k)) h1 h2 h3
  rw [← hrev]
  apply sumInt_congr; intro j hj
  have hsub : i - (i - j) = j := by omega
  rw [hsub, Int.mul_comm]

private theorem polyMul_add_left (a b c : Nat → Int) :
    polyMul (polyAdd a b) c = polyAdd (polyMul a c) (polyMul b c) := by
  funext i; dsimp only [polyMul, polyAdd]
  rw [sumInt_congr (fun j _ => Int.add_mul (a j) (b j) (c (i - j))), sumInt_add]

private theorem polyMul_add_right (a b c : Nat → Int) :
    polyMul a (polyAdd b c) = polyAdd (polyMul a b) (polyMul a c) := by
  rw [polyMul_comm a, polyMul_add_left, polyMul_comm b, polyMul_comm c]

private theorem polyMul_scale_left (c : Int) (a b : Nat → Int) :
    polyMul (polyScale c a) b = polyScale c (polyMul a b) := by
  funext i; dsimp only [polyMul, polyScale]
  rw [← sumInt_mul_left]; exact sumInt_congr (fun j _ => Int.mul_assoc c (a j) (b (i - j)))

private theorem polyMul_scale_right (c : Int) (a b : Nat → Int) :
    polyMul a (polyScale c b) = polyScale c (polyMul a b) := by
  rw [polyMul_comm a, polyMul_scale_left, polyMul_comm b]

private theorem polyMul_assoc (a b c : Nat → Int) :
    polyMul (polyMul a b) c = polyMul a (polyMul b c) := by
  funext n
  dsimp only [polyMul]
  -- Both sides equal ∑_{j + k + l = n} a j * b k * c l!
  have hL : sumInt (n + 1) (fun m => sumInt (m + 1) (fun j => a j * b (m - j)) * c (n - m)) =
      sumInt (n + 1) (fun j => sumInt (n + 1) (fun m => if j ≤ m then a j * b (m - j) * c (n - m) else 0)) := by
    rw [sumInt_comm (n + 1) (n + 1)]
    apply sumInt_congr; intro m hm
    rw [← sumInt_mul_right]
    have hsplit : sumInt (n + 1) (fun j => if j ≤ m then a j * b (m - j) * c (n - m) else 0) =
        sumInt (m + 1) (fun j => a j * b (m - j) * c (n - m)) := by
      have hgo : ∀ t, m + 1 ≤ t →
          sumInt t (fun j => if j ≤ m then a j * b (m - j) * c (n - m) else 0) =
          sumInt (m + 1) (fun j => a j * b (m - j) * c (n - m)) := by
        intro t ht
        induction t with
        | zero => omega
        | succ r ihr =>
          by_cases hle : m + 1 ≤ r
          · simp only [sumInt, ihr hle, ite_eq_right (by omega : ¬ r ≤ m), Int.add_zero]
          · have : r + 1 = m + 1 := by omega
            rw [this]
            exact sumInt_congr (fun j hj => ite_eq_left (by omega : j ≤ m))
      exact hgo (n + 1) (by omega)
    exact hsplit.symm
  rw [hL]
  apply sumInt_congr; intro j hj
  rw [← sumInt_mul_left]
  -- Shift m = j + k for k ∈ [0, n - j]:
  have hgo : ∀ t, sumInt (j + t) (fun m => if j ≤ m then a j * b (m - j) * c (n - m) else 0) =
      sumInt t (fun k => a j * (b k * c (n - j - k))) := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.add_zero, sumInt]
      rw [sumInt_congr (g := fun _ => (0 : Int)) (fun m hm => ite_eq_right (by omega)), sumInt_const]; simp
    | succ r ihr =>
      have heq : j + (r + 1) = (j + r) + 1 := by omega
      rw [heq, sumInt, sumInt, ihr, ite_eq_left (by omega : j ≤ j + r)]
      congr 1
      have hs1 : j + r - j = r := by omega
      have hs2 : n - (j + r) = n - j - r := by omega
      rw [hs1, hs2, Int.mul_assoc]
  have hn_eq : n + 1 = j + (n - j + 1) := by omega
  rw [hn_eq, hgo (n - j + 1)]


private theorem polyDeriv_pow (g : Nat → Int) :
    ∀ n, polyDeriv (polyPow g (n + 1)) = polyScale ((n + 1 : Nat) : Int) (polyMul (polyPow g n) (polyDeriv g)) := by
  intro n
  induction n with
  | zero =>
    rw [polyPow, polyPow, polyMul_monom_zero_left, polyPow, polyMul_monom_zero_left]
    funext i; dsimp only [polyScale]; simp
  | succ m ih =>
    rw [polyPow, polyDeriv_mul, ih]
    rw [polyMul_scale_left, polyMul_assoc, polyMul_comm (polyDeriv g) g, ← polyMul_assoc]
    change polyAdd (polyScale ((m + 1 : Nat) : Int) (polyMul (polyPow g (m + 1)) (polyDeriv g)))
        (polyMul (polyPow g (m + 1)) (polyDeriv g)) =
      polyScale ((m + 2 : Nat) : Int) (polyMul (polyPow g (m + 1)) (polyDeriv g))
    funext i; dsimp only [polyAdd, polyScale]
    have hcast : ((m + 2 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

/-- Exact relation between `t`-th formal derivative and `t`-th Hasse hyperderivative:
`polyEvalInt D (polyDerivIter t a) x = natFact t * hasseEvalInt D t a x`! -/
private theorem polyDerivIter_coeff (a : Nat → Int) :
    ∀ t i, polyDerivIter t a i = ((natFact t : Nat) : Int) * ((natChoose (i + t) t : Nat) : Int) * a (i + t) := by
  intro t
  induction t with
  | zero =>
    intro i; simp [polyDerivIter, natFact, natChoose]
  | succ k ih =>
    intro i
    dsimp only [polyDerivIter, polyDeriv]
    rw [ih (i + 1)]
    have hidx : i + 1 + k = i + (k + 1) := by omega
    rw [hidx]
    -- Show (i + 1) * (k! * C(i + k + 1, k)) = (k + 1)! * C(i + k + 1, k + 1)!
    -- Wait: (k + 1) * C(i + k + 1, k + 1) = (i + k + 1) * C(i + k, k) — wait, for polyDerivIter:
    -- d/dX (X^(i+1)) = (i+1) X^i!
    -- Check! C(i + 1 + k, k) * (i + 1) = (k + 1) * C(i + k + 1, k + 1)!!
    -- Proof: (k + 1) * C(i + k + 1, k + 1) = (i + k + 1) * C(i + k, k) ? NO!
    -- C(n, k+1) * (k+1) = (n - k) * C(n, k)!! Here n = i + k + 1, so n - k = i + 1!!
    have hcomb : ∀ n r, (r + 1) * natChoose n (r + 1) = (n - r) * natChoose n r := by
      intro n
      induction n with
      | zero => intro r; simp [natChoose]
      | succ m ihm =>
        intro r
        have h1 := natChoose_mul_eq m r
        -- (r + 1) * C(m + 1, r + 1) = (m + 1) * C(m, r)
        -- Need (m + 1 - r) * C(m + 1, r) = (m + 1) * C(m, r)!
        cases r with
        | zero =>
          simp only [Nat.sub_zero, natChoose, Nat.mul_one]
          have h1' : ∀ t, natChoose t 1 = t := by
            intro t; induction t with
            | zero => rfl
            | succ q ihq => simp only [natChoose, ihq]; omega
          rw [h1' m]; omega
        | succ r' =>
          by_cases hle : r' + 1 ≤ m
          · have h2 : (m + 1 - (r' + 1)) * natChoose (m + 1) (r' + 1) = (m + 1) * natChoose m (r' + 1) := by
              -- C(m + 1, r' + 1) = C(m, r') + C(m, r' + 1)
              have hrec : natChoose (m + 1) (r' + 1) = natChoose m r' + natChoose m (r' + 1) := rfl
              have h3 := ihm r'
              have hsub : m + 1 - (r' + 1) = m - r' := by omega
              rw [hsub, hrec, Nat.mul_add, ← h3]
              -- (r' + 1) * C(m, r' + 1) + (m - r') * C(m, r' + 1) = (m + 1) * C(m, r' + 1)
              rw [← Nat.add_mul]; congr 1; omega
            rw [h1, h2]
          · have h0a : natChoose m (r' + 1) = 0 := natChoose_eq_zero_of_lt (by omega)
            have h0b : natChoose (m + 1) (r' + 1) = 0 ∨ m + 1 - (r' + 1) = 0 := by
              by_cases heq : m + 1 = r' + 1
              · right; omega
              · left; exact natChoose_eq_zero_of_lt (by omega)
            rw [h1, h0a, Nat.mul_zero]
            rcases h0b with h0 | h0 <;> simp [h0]
    have hkey := hcomb (i + (k + 1)) k
    have hsub : i + (k + 1) - k = i + 1 := by omega
    rw [hsub] at hkey
    have hfact : natFact (k + 1) = (k + 1) * natFact k := rfl
    have hnat : (i + 1) * (natFact k * natChoose (i + (k + 1)) k) =
        natFact (k + 1) * natChoose (i + (k + 1)) (k + 1) := by
      rw [hfact]
      calc (i + 1) * (natFact k * natChoose (i + (k + 1)) k)
          = natFact k * ((i + 1) * natChoose (i + (k + 1)) k) := by ac_rfl
        _ = natFact k * ((k + 1) * natChoose (i + (k + 1)) (k + 1)) := by rw [← hkey]
        _ = (k + 1) * natFact k * natChoose (i + (k + 1)) (k + 1) := by ac_rfl
    have hint : ((i + 1 : Nat) : Int) * (((natFact k : Nat) : Int) * ((natChoose (i + (k + 1)) k : Nat) : Int)) =
        ((natFact (k + 1) : Nat) : Int) * ((natChoose (i + (k + 1)) (k + 1) : Nat) : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hnat
      push_cast at this; exact this
    calc ((i + 1 : Nat) : Int) * (((natFact k : Nat) : Int) * ((natChoose (i + (k + 1)) k : Nat) : Int) * a (i + (k + 1)))
        = (((i + 1 : Nat) : Int) * (((natFact k : Nat) : Int) * ((natChoose (i + (k + 1)) k : Nat) : Int))) * a (i + (k + 1)) := by ac_rfl
      _ = ((natFact (k + 1) : Nat) : Int) * ((natChoose (i + (k + 1)) (k + 1) : Nat) : Int) * a (i + (k + 1)) := by rw [hint]

private theorem polyEvalInt_derivIter_eq_fact_hasse (D t : Nat) (a : Nat → Int)
    (ha : ∀ i, D < i → a i = 0) (x : Int) :
    polyEvalInt D (polyDerivIter t a) x = ((natFact t : Nat) : Int) * hasseEvalInt D t a x := by
  dsimp only [polyEvalInt, hasseEvalInt]
  rw [← sumInt_mul_left]
  -- Both sides sum over j with j + t ≤ D (for j + t > D, a (j + t) = 0!)
  by_cases htD : D < t
  · have hL : sumInt (D + 1) (fun i => polyDerivIter t a i * x ^ i) = 0 := by
      rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i _ => by
        rw [polyDerivIter_coeff, ha (i + t) (by omega), Int.mul_zero, Int.zero_mul]), sumInt_const]; simp
    have hR : sumInt (D + 1) (fun i => ((natFact t : Nat) : Int) *
        (if t ≤ i then ((natChoose i t : Nat) : Int) * a i * x ^ (i - t) else 0)) = 0 := by
      rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i hi => by
        rw [ite_eq_right (by omega : ¬ t ≤ i), Int.mul_zero]), sumInt_const]; simp
    rw [hL, hR]
  · -- Shift RHS index i = j + t for j ∈ [0, D - t]!
    have hL : sumInt (D + 1) (fun j => polyDerivIter t a j * x ^ j) =
        sumInt (D - t + 1) (fun j => ((natFact t : Nat) : Int) * ((natChoose (j + t) t : Nat) : Int) * a (j + t) * x ^ j) := by
      have hgo : ∀ m, D - t + 1 ≤ m →
          sumInt m (fun j => polyDerivIter t a j * x ^ j) =
          sumInt (D - t + 1) (fun j => polyDerivIter t a j * x ^ j) := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ihr =>
          by_cases hle : D - t + 1 ≤ r
          · rw [sumInt, ihr hle, polyDerivIter_coeff, ha (r + t) (by omega), Int.mul_zero, Int.zero_mul, Int.add_zero]
          · have : r + 1 = D - t + 1 := by omega
            rw [this]
      rw [hgo (D + 1) (by omega)]
      exact sumInt_congr (fun j _ => by rw [polyDerivIter_coeff])
    have hR : sumInt (D + 1) (fun i => ((natFact t : Nat) : Int) *
        (if t ≤ i then ((natChoose i t : Nat) : Int) * a i * x ^ (i - t) else 0)) =
        sumInt (D - t + 1) (fun j => ((natFact t : Nat) : Int) * ((natChoose (j + t) t : Nat) : Int) * a (j + t) * x ^ j) := by
      have hgo : ∀ m, sumInt (t + m) (fun i => ((natFact t : Nat) : Int) *
          (if t ≤ i then ((natChoose i t : Nat) : Int) * a i * x ^ (i - t) else 0)) =
          sumInt m (fun j => ((natFact t : Nat) : Int) * ((natChoose (j + t) t : Nat) : Int) * a (j + t) * x ^ j) := by
        intro m
        induction m with
        | zero =>
          simp only [Nat.add_zero, sumInt]
          rw [sumInt_congr (g := fun _ => (0 : Int)) (fun i hi => by rw [ite_eq_right (by omega), Int.mul_zero]), sumInt_const]; simp
        | succ r ihr =>
          have heq : t + (r + 1) = (t + r) + 1 := by omega
          rw [heq, sumInt, sumInt, ihr, ite_eq_left (by omega : t ≤ t + r)]
          congr 1
          have hs1 : t + r = r + t := by omega
          have hs2 : t + r - t = r := by omega
          rw [hs2, hs1]; ac_rfl
      have hDeq : D + 1 = t + (D - t + 1) := by omega
      rw [hDeq, hgo (D - t + 1)]
    rw [hL, hR]

/-- Frobenius derivative miracle: `D(X^(k * p) * P) ≡ X^(k * p) * D(P) (mod p)` coefficient-wise! -/
private theorem polyDeriv_mul_monom_mul_p (p k : Nat) (P : Nat → Int) :
    ∀ i, polyDeriv (polyMul P (polyMonom (k * p))) i % (p : Int) =
      polyMul (polyDeriv P) (polyMonom (k * p)) i % (p : Int) := by
  intro i
  rw [polyDeriv_mul]
  dsimp only [polyAdd]
  have hzero : polyMul P (polyDeriv (polyMonom (k * p))) i % (p : Int) = 0 := by
    dsimp only [polyMul, polyDeriv, polyMonom]
    apply sumInt_of_mod_zero; intro j _
    by_cases h : i - j + 1 = k * p
    · rw [ite_eq_left h, Int.mul_one, h]
      push_cast
      have hfac : P j * ((k : Int) * (p : Int)) = (P j * (k : Int)) * (p : Int) := by ac_rfl
      rw [hfac, Int.mul_emod_left]
    · rw [ite_eq_right h, Int.mul_zero, Int.mul_zero, Int.zero_emod]
  rw [Int.add_emod, hzero, Int.add_zero, Int.emod_emod]

private theorem polyDerivIter_mul_monom_mul_p (p k : Nat) :
    ∀ t (P : Nat → Int) i,
      polyDerivIter t (polyMul P (polyMonom (k * p))) i % (p : Int) =
      polyMul (polyDerivIter t P) (polyMonom (k * p)) i % (p : Int) := by
  intro t
  induction t with
  | zero => intro P i; rfl
  | succ m ih =>
    intro P i
    dsimp only [polyDerivIter]
    have h1 : polyDeriv (polyDerivIter m (polyMul P (polyMonom (k * p)))) i % (p : Int) =
        polyDeriv (polyMul (polyDerivIter m P) (polyMonom (k * p))) i % (p : Int) := by
      dsimp only [polyDeriv]
      rw [Int.mul_emod, ih P (i + 1), ← Int.mul_emod]
    rw [h1, polyDeriv_mul_monom_mul_p]

/-! #### Part 4: Stepanov Derivative Reduction `stepR` & Exact Degree / Evaluation Properties -/

/-- Stepanov's recursive derivative polynomial `R_t(X)` such that
`g(X)^t * D^t(X^a * g(X)^N) = g(X)^N * R_t(X)` (when `t ≤ N` or mod `p`!).
Defined directly by `R_0 = X^a`, `R_{t+1} = (N - t) * g' * R_t + g * R_t'`! -/
def stepR (g : Nat → Int) (N a : Nat) : Nat → Nat → Int
  | 0 => polyMonom a
  | t + 1 =>
    polyAdd (polyScale ((N : Int) - (t : Int)) (polyMul (polyDeriv g) (stepR g N a t)))
            (polyMul g (polyDeriv (stepR g N a t)))

private theorem stepR_zero_above {s : Nat} {g : Nat → Int} (hg : ∀ i, s < i → g i = 0)
    (N a : Nat) :
    ∀ t i, a + t * s < i → stepR g N a t i = 0 := by
  intro t
  induction t with
  | zero =>
    intro i hi; simp [stepR, polyMonom]; omega
  | succ m ih =>
    intro i hi
    dsimp only [stepR, polyAdd, polyScale]
    have h1 : polyMul (polyDeriv g) (stepR g N a m) i = 0 :=
      polyMul_zero_above (Da := s) (Db := a + m * s) (polyDeriv_zero_above hg) ih i (by rw [Nat.succ_mul] at hi; omega)
    have h2 : polyMul g (polyDeriv (stepR g N a m)) i = 0 :=
      polyMul_zero_above (Da := s) (Db := a + m * s) hg (polyDeriv_zero_above ih) i (by rw [Nat.succ_mul] at hi; omega)
    rw [h1, h2, Int.mul_zero, Int.add_zero]

/-- **Core Stepanov Derivative Identity (Exact in `ℤ`!)**:
For EVERY `t`, `g(X)^t * D^t(X^a * g(X)^N) = g(X)^N * stepR g N a t(X)` (for `N ≥ 0`, `t ≤ N` —
or even simpler: as an evaluation identity at any `x` with `g(x) ≠ 0` when `N ≥ t`, or in `ℤ` for all `N ≥ t`,
and for `N = 0`: `stepR g 0 a t` also satisfies `g(X)^t * D^t(X^a) = stepR g 0 a t`? Wait: for `N = 0` and `t = 1`:
`R_1 = 0 * g' * X^a + g * (X^a)' = g * (X^a)'`! And `R_2 = (-1) * g' * (g * (X^a)') + g * (g' * (X^a)' + g * (X^a)'') = g^2 * (X^a)''`!
IT HOLDS FOR **ALL `N ≥ 0` AND ALL `t ≥ 0` UNCONDITIONALLY** (EVEN `N = 0`!)!!)! -/
private theorem stepR_exact_eval {s : Nat} {g : Nat → Int} (_hg : ∀ i, s < i → g i = 0)
    (N a : Nat) :
    ∀ t, polyMul (polyPow g t) (polyDerivIter t (polyMul (polyMonom a) (polyPow g N))) =
         polyMul (polyPow g N) (stepR g N a t) := by
  intro t
  induction t with
  | zero =>
    simp only [polyPow, polyDerivIter, stepR]
    rw [polyMul_monom_zero_left, polyMul_comm]
  | succ m ih =>
    -- Differentiate both sides of `g^m * D^m(X^a * g^N) = g^N * R_m`, then multiply by `g`!
    -- Wait: D(g^m * P) = m * g' * g^(m-1) * P + g^m * D(P),
    -- so g * D(g^m * P) = m * g' * (g^m * P) + g^(m+1) * D(P)!!
    -- On the RHS: g * D(g^N * R_m) = N * g' * g^N * R_m + g^(N+1) * R_m'
    --                              = g^N * (N * g' * R_m + g * R_m')!
    -- Subtract m * g' * (g^N * R_m) from both sides:
    -- g^(m+1) * D^(m+1)(X^a * g^N) = g^N * ((N - m) * g' * R_m + g * R_m') = g^N * R_{m+1}!!
    have hD_mul_g : ∀ (n : Nat) (P : Nat → Int),
        polyMul g (polyDeriv (polyMul (polyPow g n) P)) =
        polyAdd (polyScale (n : Int) (polyMul (polyDeriv g) (polyMul (polyPow g n) P)))
                (polyMul (polyPow g (n + 1)) (polyDeriv P)) := by
      intro n P
      cases n with
      | zero =>
        rw [polyPow, polyMul_monom_zero_left, polyPow, polyPow, polyMul_monom_zero_left]
        funext i; dsimp only [polyAdd, polyScale]; simp
      | succ r =>
        rw [polyDeriv_mul, polyDeriv_pow, polyMul_add_right, polyMul_scale_left, polyMul_scale_right]
        congr 1
        · congr 1
          rw [polyPow]
          calc polyMul g (polyMul (polyMul (polyPow g r) (polyDeriv g)) P)
              = polyMul (polyMul g (polyMul (polyPow g r) (polyDeriv g))) P := (polyMul_assoc _ _ _).symm
            _ = polyMul (polyMul (polyDeriv g) (polyMul (polyPow g r) g)) P := by
                  congr 1
                  calc polyMul g (polyMul (polyPow g r) (polyDeriv g))
                      = polyMul (polyMul g (polyPow g r)) (polyDeriv g) := (polyMul_assoc _ _ _).symm
                    _ = polyMul (polyDeriv g) (polyMul (polyPow g r) g) := by
                          rw [polyMul_comm g (polyPow g r), polyMul_comm]
            _ = polyMul (polyDeriv g) (polyMul (polyMul (polyPow g r) g) P) := polyMul_assoc _ _ _
        · rw [← polyMul_assoc, polyMul_comm g (polyPow g (r + 1))]; rfl
    have hL := hD_mul_g m (polyDerivIter m (polyMul (polyMonom a) (polyPow g N)))
    have hR := hD_mul_g N (stepR g N a m)
    rw [ih] at hL
    have heq := hL.symm.trans hR
    -- heq: m * (g' * (g^N * R_m)) + g^(m+1) * D^(m+1)(...) = N * (g' * (g^N * R_m)) + g^(N+1) * R_m'
    -- And g^(N+1) * R_m' = g^N * (g * R_m')!
    have hRN : polyMul (polyPow g (N + 1)) (polyDeriv (stepR g N a m)) =
        polyMul (polyPow g N) (polyMul g (polyDeriv (stepR g N a m))) := by
      rw [polyPow, polyMul_assoc]
    have hgm : polyMul (polyDeriv g) (polyMul (polyPow g N) (stepR g N a m)) =
        polyMul (polyPow g N) (polyMul (polyDeriv g) (stepR g N a m)) := by
      rw [← polyMul_assoc, polyMul_comm (polyDeriv g) (polyPow g N), polyMul_assoc]
    funext i
    have hi := congrArg (fun f => f i) heq
    rw [hRN, hgm] at hi
    dsimp only [polyAdd, polyScale] at hi
    dsimp only [polyDerivIter, stepR]
    rw [polyMul_add_right, polyMul_scale_right]
    dsimp only [polyAdd, polyScale]
    rw [Int.sub_mul]
    omega

/-! #### Part 5: Stepanov–Weil Power-Residue Point-Count Upper Bound (General `d ∣ p - 1`) -/

/-- Flatten `(a, j, k) ∈ [0, A) × [0, d) × [0, K)` into `[0, A * d * K)` and check distinct degrees! -/
private theorem stepanov_distinct_degrees {p d h s A K : Nat}
    (hp : IsPrime p) (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hA1 : 1 ≤ A) (_hK1 : 1 ≤ K)
    (hdh : d * h = p - 1) (hcop : Nat.gcd d s = 1) (hAs : d * (A + s) ≤ p - 1)
    {a1 j1 k1 a2 j2 k2 : Nat}
    (ha1 : a1 < A) (hj1 : j1 < d) (ha2 : a2 < A) (hj2 : j2 < d)
    (heq : a1 + j1 * s * h + k1 * p = a2 + j2 * s * h + k2 * p) :
    a1 = a2 ∧ j1 = j2 ∧ k1 = k2 := by
  have hp2 := hp.1
  -- Multiply by d and use d * h = p - 1!
  have hmul : d * (a1 + j1 * s * h + k1 * p) = d * (a2 + j2 * s * h + k2 * p) := congrArg (d * ·) heq
  have hrew : ∀ a j k : Nat, (d * (a + j * s * h + k * p) : Int) =
      ((d : Int) * a - (j : Int) * s) + ((j : Int) * s + (d : Int) * k) * (p : Int) := by
    intro a j k
    have hdh_int : (d : Int) * (h : Int) = (p : Int) - 1 := by
      have := congrArg (fun n : Nat => (n : Int)) hdh; push_cast at this; omega
    have h1 : (d * (a + j * s * h + k * p) : Int) =
        (d : Int) * a + (j : Int) * s * ((d : Int) * h) + (d : Int) * k * p := by
      push_cast; rw [Int.mul_add, Int.mul_add]
      rw [show (d : Int) * ((j : Int) * s * h) = (j : Int) * s * ((d : Int) * h) by ac_rfl,
          show (d : Int) * ((k : Int) * p) = (d : Int) * k * p by ac_rfl]
    rw [h1, hdh_int, Int.mul_sub, Int.mul_one, Int.add_mul]; omega
  have hmod : ((d : Int) * a1 - (j1 : Int) * s) % (p : Int) = ((d : Int) * a2 - (j2 : Int) * s) % (p : Int) := by
    have h1 := congrArg (fun n : Nat => (n : Int) % (p : Int)) hmul
    push_cast at h1
    have hc1 := hrew a1 j1 k1
    have hc2 := hrew a2 j2 k2
    push_cast at hc1 hc2
    rw [hc1, hc2, Int.add_mul_emod_self_right, Int.add_mul_emod_self_right] at h1
    exact h1
  -- Range bound: |((d*a1 - j1*s) - (d*a2 - j2*s))| < p!
  have hspan : ∀ a j, a < A → j < d →
      -((d : Int) * s) < (d : Int) * a - (j : Int) * s ∧ (d : Int) * a - (j : Int) * s ≤ (d : Int) * (A - 1) := by
    intro a j ha hj
    have h1 : (j : Int) * s < (d : Int) * s := Int.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h2 : (d : Int) * a ≤ (d : Int) * (A - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h3 : 0 ≤ (d : Int) * a := Int.mul_nonneg (by omega) (by omega)
    have h4 : 0 ≤ (j : Int) * s := Int.mul_nonneg (by omega) (by omega)
    omega
  have hr1 := hspan a1 j1 ha1 hj1
  have hr2 := hspan a2 j2 ha2 hj2
  have hAs_int : (d : Int) * ((A : Int) - 1) + (d : Int) * s < (p : Int) := by
    have h1 : d * (A - 1) + d * s < p := by
      have : d * (A - 1) + d * s ≤ d * (A + s) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left d (by omega)
      omega
    have h2 := Int.ofNat_lt.mpr h1
    push_cast at h2
    have hAc : ((A - 1 : Nat) : Int) = (A : Int) - 1 := by omega
    rw [hAc] at h2; exact h2
  have hdiff_eq : (d : Int) * a1 - (j1 : Int) * s = (d : Int) * a2 - (j2 : Int) * s := by
    have hd0 : (((d : Int) * a1 - (j1 : Int) * s) - ((d : Int) * a2 - (j2 : Int) * s)) % (p : Int) = 0 := by
      rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]
    rcases Int.dvd_of_emod_eq_zero hd0 with ⟨q, hq⟩
    by_cases hq0 : q = 0
    · rw [hq0, Int.mul_zero] at hq; omega
    · by_cases hqp : 1 ≤ q
      · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega); omega
      · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
  -- Reduce mod d: d ∣ (j1 - j2) * s => j1 = j2!
  have hj_eq : j1 = j2 := by
    by_cases hle : j2 ≤ j1
    · have hdvd : d ∣ (j1 - j2) * s := by
        have ha_le : a2 ≤ a1 := by
          have : (d : Int) * (a1 : Int) - (d : Int) * (a2 : Int) = ((j1 : Int) - (j2 : Int)) * s := by
            rw [Int.sub_mul]; omega
          have hnn : 0 ≤ ((j1 : Int) - (j2 : Int)) * s := Int.mul_nonneg (by omega) (by omega)
          have hle' : (d : Int) * a2 ≤ (d : Int) * a1 := by omega
          by_cases h' : a2 ≤ a1; · exact h'
          · exfalso; have : (d : Int) * a1 < (d : Int) * a2 := Int.mul_lt_mul_of_pos_left (by omega) (by omega); omega
        refine ⟨a1 - a2, ?_⟩
        have h1 : (d : Int) * ((a1 - a2 : Nat) : Int) = ((j1 - j2 : Nat) : Int) * s := by
          have ha_c : ((a1 - a2 : Nat) : Int) = (a1 : Int) - a2 := by omega
          have hj_c : ((j1 - j2 : Nat) : Int) = (j1 : Int) - j2 := by omega
          rw [ha_c, hj_c, Int.mul_sub, Int.sub_mul]; omega
        have h2 : ((d * (a1 - a2) : Nat) : Int) = (((j1 - j2) * s : Nat) : Int) := by push_cast; exact h1
        omega
      have hdvd' : d ∣ j1 - j2 := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
      by_cases h0 : j1 - j2 = 0; · omega
      · have := Nat.le_of_dvd (by omega) hdvd'; omega
    · have hdvd : d ∣ (j2 - j1) * s := by
        have ha_le : a1 ≤ a2 := by
          have : (d : Int) * (a2 : Int) - (d : Int) * (a1 : Int) = ((j2 : Int) - (j1 : Int)) * s := by
            rw [Int.sub_mul]; omega
          have hnn : 0 ≤ ((j2 : Int) - (j1 : Int)) * s := Int.mul_nonneg (by omega) (by omega)
          by_cases h' : a1 ≤ a2; · exact h'
          · exfalso; have : (d : Int) * a2 < (d : Int) * a1 := Int.mul_lt_mul_of_pos_left (by omega) (by omega); omega
        refine ⟨a2 - a1, ?_⟩
        have h1 : (d : Int) * ((a2 - a1 : Nat) : Int) = ((j2 - j1 : Nat) : Int) * s := by
          have ha_c : ((a2 - a1 : Nat) : Int) = (a2 : Int) - a1 := by omega
          have hj_c : ((j2 - j1 : Nat) : Int) = (j2 : Int) - j1 := by omega
          rw [ha_c, hj_c, Int.mul_sub, Int.sub_mul]; omega
        have h2 : ((d * (a2 - a1) : Nat) : Int) = (((j2 - j1) * s : Nat) : Int) := by push_cast; exact h1
        omega
      have hdvd' : d ∣ j2 - j1 := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
      have := Nat.le_of_dvd (by omega) hdvd'; omega
  subst hj_eq
  have ha_eq : a1 = a2 := by
    have h1 : (d : Int) * a1 = (d : Int) * a2 := by omega
    have h2 : d * a1 = d * a2 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h2
  subst ha_eq
  have hk_eq : k1 = k2 := by
    have h1 : k1 * p = k2 * p := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h1
  exact ⟨rfl, rfl, hk_eq⟩

/-- Recursive row offset `E(m) = ∑_{t < m} (A + K + t * s)` for the Stepanov linear system. -/
private def rowOffset (A K s : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => rowOffset A K s t + (A + K + t * s)

private theorem two_mul_rowOffset (A K s m : Nat) :
    2 * rowOffset A K s m = 2 * m * (A + K) + m * (m - 1) * s := by
  induction m with
  | zero => simp [rowOffset]
  | succ t ih =>
    rw [rowOffset, Nat.mul_add, ih]
    have h1 : 2 * (t + 1) * (A + K) = 2 * t * (A + K) + 2 * (A + K) := by
      rw [Nat.mul_add 2 t 1, Nat.mul_one, Nat.add_mul (2 * t) 2 (A + K)]
    have h2 : (t + 1) * t * s = t * (t - 1) * s + 2 * (t * s) := by
      cases t with
      | zero => simp
      | succ r =>
        have hsub : r + 1 - 1 = r := by omega
        rw [hsub]
        have hfac : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.add_mul]; omega
        rw [hfac, Nat.add_mul, Nat.mul_assoc 2 (r + 1) s]
    have hsub : t + 1 - 1 = t := by omega
    rw [hsub, h1, h2]; omega

/-- Decode equation index `e < rowOffset A K s m` into `(t, u)` with `t < m`, `u < A + K + t * s`. -/
private def decodeRow (A K s : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | t + 1, e =>
    if rowOffset A K s t ≤ e then (t, e - rowOffset A K s t)
    else decodeRow A K s t e

private theorem decodeRow_encode (A K s : Nat) :
    ∀ m t u, t < m → u < A + K + t * s →
      rowOffset A K s t + u < rowOffset A K s m ∧
      decodeRow A K s m (rowOffset A K s t + u) = (t, u) := by
  intro m
  induction m with
  | zero => intro t _ ht; omega
  | succ r ihr =>
    intro t u ht hu
    by_cases htr : t = r
    · subst htr
      constructor
      · simp only [rowOffset]; omega
      · dsimp only [decodeRow]
        rw [ite_eq_left (by omega : rowOffset A K s t ≤ rowOffset A K s t + u)]
        simp
    · rcases ihr t u (by omega) hu with ⟨hlt, hdec⟩
      constructor
      · simp only [rowOffset]; omega
      · dsimp only [decodeRow]
        rw [ite_eq_right (by omega : ¬ rowOffset A K s r ≤ rowOffset A K s t + u)]
        exact hdec

/-- **Stepanov's 1969 General Power-Residue Point-Count Bound over `𝔽_p`**:
For ANY odd prime `p`, ANY `d ∣ p - 1` (`h = (p - 1) / d`), ANY `λ ≢ 0 (mod p)`, ANY polynomial
`g ∈ 𝔽_p[X]` of exact degree `s ≥ 1` with `gcd(d, s) = 1`, and ANY `A, K, m ≥ 1` satisfying:
  - `m ≤ p`,
  - `d * (A + s) ≤ p - 1`,
  - `2 * m * (A + K) + m * (m - 1) * s < 2 * d * A * K`,
if `pts 0, ..., pts (N - 1) ∈ [0, p)` are `N` pairwise distinct points with
`g(x) ≢ 0 (mod p)` and `g(x)^h ≡ λ (mod p)`, then:
  **`N * m ≤ (A - 1) + (d - 1) * s * h + (K - 1) * p`**! -/
theorem stepanov_weil_power_residue_bound {p d h s A K m N : Nat}
    (hp : IsPrime p) (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hA1 : 1 ≤ A) (hK1 : 1 ≤ K) (_hm1 : 1 ≤ m)
    (hdh : d * h = p - 1) (hcop : Nat.gcd d s = 1)
    (hm_le_p : m ≤ p) (hAs : d * (A + s) ≤ p - 1)
    (hEL_ineq : 2 * m * (A + K) + m * (m - 1) * s < 2 * d * A * K)
    (g : Nat → Int) (hg_deg : ∀ i, s < i → g i = 0) (hg_lead : g s % (p : Int) ≠ 0)
    (lam : Int)
    (pts : Nat → Nat)
    (hpts_lt : ∀ r, r < N → pts r < p)
    (hpts_inj : ∀ r1 r2, r1 < N → r2 < N → pts r1 = pts r2 → r1 = r2)
    (hpts_nz : ∀ r, r < N → polyEvalInt s g (pts r : Int) % (p : Int) ≠ 0)
    (hpts_res : ∀ r, r < N → (polyEvalInt s g (pts r : Int) ^ h) % (p : Int) = lam % (p : Int)) :
    N * m ≤ (A - 1) + (d - 1) * s * h + (K - 1) * p := by
  have hp2 := hp.1
  let L := A * d * K
  let D := (A - 1) + (d - 1) * s * h + (K - 1) * p
  let E := rowOffset A K s m
  have hEL : E < L := by
    have h2E := two_mul_rowOffset A K s m
    have h2L : 2 * L = 2 * d * A * K := by dsimp only [L]; ac_rfl
    omega
  -- Flatten idx ∈ [0, A * d * K) ↔ (a, j, k) ∈ [0, A) × [0, d) × [0, K)
  let getA : Nat → Nat := fun idx => idx % A
  let getJ : Nat → Nat := fun idx => (idx / A) % d
  let getK : Nat → Nat := fun idx => idx / (A * d)
  have hget_bounds : ∀ idx, idx < L → getA idx < A ∧ getJ idx < d ∧ getK idx < K := by
    intro idx hidx
    refine ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
    dsimp only [getK, L] at *
    exact Nat.div_lt_of_lt_mul hidx
  have hget_inj : ∀ idx1 idx2, idx1 < L → idx2 < L →
      getA idx1 = getA idx2 → getJ idx1 = getJ idx2 → getK idx1 = getK idx2 → idx1 = idx2 := by
    intro idx1 idx2 _ _ ha hj hk
    dsimp only [getA, getJ, getK] at ha hj hk
    have h1 := Nat.div_add_mod idx1 A
    have h2 := Nat.div_add_mod idx2 A
    have h3 := Nat.div_add_mod (idx1 / A) d
    have h4 := Nat.div_add_mod (idx2 / A) d
    rw [Nat.div_div_eq_div_mul] at h3 h4
    have hdiv_eq : idx1 / A = idx2 / A := by rw [← h3, ← h4, hj, hk]
    rw [← h1, ← h2, ha, hdiv_eq]
  -- Basis polynomial B idx = X^(a) * g^(j * h) * X^(k * p)
  let B : Nat → Nat → Int := fun idx =>
    polyMul (polyMul (polyMonom (getA idx)) (polyPow g (getJ idx * h))) (polyMonom (getK idx * p))
  let degB : Nat → Nat := fun idx => getA idx + getJ idx * s * h + getK idx * p
  have hB_zero : ∀ idx, idx < L → ∀ i, degB idx < i → B idx i = 0 := by
    intro idx _ i hi
    dsimp only [B, degB] at *
    have h1 : ∀ r, getA idx < r → polyMonom (getA idx) r = 0 := fun r hr => by simp [polyMonom]; omega
    have h2 : ∀ r, getJ idx * h * s < r → polyPow g (getJ idx * h) r = 0 := polyPow_zero_above hg_deg (getJ idx * h)
    have h12 : ∀ r, getA idx + getJ idx * h * s < r →
        polyMul (polyMonom (getA idx)) (polyPow g (getJ idx * h)) r = 0 :=
      polyMul_zero_above h1 h2
    have h3 : ∀ r, getK idx * p < r → polyMonom (getK idx * p) r = 0 := fun r hr => by simp [polyMonom]; omega
    have hdeg_eq : getA idx + getJ idx * h * s + getK idx * p = getA idx + getJ idx * s * h + getK idx * p := by
      congr 1; congr 1; ac_rfl
    exact polyMul_zero_above h12 h3 i (by omega)
  have hB_lead : ∀ idx, idx < L → B idx (degB idx) % (p : Int) ≠ 0 := by
    intro idx _
    dsimp only [B, degB]
    have h1 : ∀ r, getA idx < r → polyMonom (getA idx) r = 0 := fun r hr => by simp [polyMonom]; omega
    have h2 : ∀ r, getJ idx * h * s < r → polyPow g (getJ idx * h) r = 0 := polyPow_zero_above hg_deg (getJ idx * h)
    have h12 : ∀ r, getA idx + getJ idx * h * s < r →
        polyMul (polyMonom (getA idx)) (polyPow g (getJ idx * h)) r = 0 :=
      polyMul_zero_above h1 h2
    have h3 : ∀ r, getK idx * p < r → polyMonom (getK idx * p) r = 0 := fun r hr => by simp [polyMonom]; omega
    have hdeg_eq : getA idx + getJ idx * s * h + getK idx * p = (getA idx + getJ idx * h * s) + getK idx * p := by
      congr 1; congr 1; ac_rfl
    rw [hdeg_eq, polyMul_lead h12 h3, polyMul_lead h1 h2, polyPow_lead hg_deg]
    simp only [polyMonom, ↓reduceIte, Int.one_mul, Int.mul_one]
    -- Show (g s) ^ (getJ idx * h) % p ≠ 0 since g s % p ≠ 0!
    have hpow_nz : ∀ n : Nat, (g s ^ n) % (p : Int) ≠ 0 := by
      intro n
      induction n with
      | zero =>
        rw [Int.pow_zero, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      | succ r ihr =>
        intro h0
        rw [Int.pow_succ] at h0
        have hn1 : ((g s ^ r) % (p : Int)).toNat % p ≠ 0 := by
          have hnn := Int.emod_nonneg (g s ^ r) (by omega : (p : Int) ≠ 0)
          have hlt := Int.emod_lt_of_pos (g s ^ r) (by omega : 0 < (p : Int))
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hn2 : (((g s ^ r) % (p : Int)).toNat * (g s % (p : Int)).toNat) % p = 0 := by
          have hc : (((((g s ^ r) % (p : Int)).toNat * (g s % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
            rw [Int.natCast_emod, Int.natCast_mul,
                Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
                Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
                ← Int.mul_emod]
            exact h0
          omega
        have hres := fp_dvd_mul_cancel hp hn1 hn2
        have hnn := Int.emod_nonneg (g s) (by omega : (p : Int) ≠ 0)
        have hlt := Int.emod_lt_of_pos (g s) (by omega : 0 < (p : Int))
        rw [Nat.mod_eq_of_lt (by omega)] at hres
        omega
    exact hpow_nz (getJ idx * h)
  have hdeg_le_D : ∀ idx, idx < L → degB idx ≤ D := by
    intro idx hidx
    rcases hget_bounds idx hidx with ⟨ha, hj, hk⟩
    dsimp only [degB, D]
    have h1 : getJ idx * s * h ≤ (d - 1) * s * h :=
      Nat.mul_le_mul_right h (Nat.mul_le_mul_right s (by omega))
    have h2 : getK idx * p ≤ (K - 1) * p := Nat.mul_le_mul_right p (by omega)
    omega
  -- Linear independence of B: pick the unique idx with maximum degB among v idx ≠ 0!
  have hB_indep : ∀ v : Nat → Int,
      (∀ idx, idx < L → 0 ≤ v idx ∧ v idx < (p : Int)) →
      (∃ idx, idx < L ∧ v idx ≠ 0) →
      PolyNonZeroMod p D (fun i => sumInt L (fun idx => v idx * B idx i)) := by
    intro v hv_range hv_nz
    -- Find idx_max < L maximizing degB idx among {idx < L | v idx ≠ 0}!
    have hex_max : ∀ n, n ≤ L → (∃ idx, idx < n ∧ v idx ≠ 0) →
        ∃ idx_m, idx_m < n ∧ v idx_m ≠ 0 ∧ ∀ idx, idx < n → v idx ≠ 0 → degB idx ≤ degB idx_m := by
      intro n
      induction n with
      | zero => intro _ ⟨idx, hi, _⟩; omega
      | succ r ihr =>
        intro hrL hex
        by_cases hprev : ∃ idx, idx < r ∧ v idx ≠ 0
        · rcases ihr (by omega) hprev with ⟨im, him, hvim, hmax⟩
          by_cases hvr : v r = 0
          · refine ⟨im, by omega, hvim, fun idx hidx hvi => ?_⟩
            by_cases heq : idx = r
            · subst heq; exact absurd hvr hvi
            · exact hmax idx (by omega) hvi
          · by_cases hcmp : degB r ≤ degB im
            · refine ⟨im, by omega, hvim, fun idx hidx hvi => ?_⟩
              by_cases heq : idx = r
              · subst heq; exact hcmp
              · exact hmax idx (by omega) hvi
            · refine ⟨r, by omega, hvr, fun idx hidx hvi => ?_⟩
              by_cases heq : idx = r
              · subst heq; exact Nat.le_refl _
              · have := hmax idx (by omega) hvi; omega
        · rcases hex with ⟨idx, hidx, hvi⟩
          have heq : idx = r := by
            by_cases h' : idx < r; · exact absurd ⟨idx, h', hvi⟩ hprev
            · omega
          subst heq
          refine ⟨idx, by omega, hvi, fun idx' hidx' hvi' => ?_⟩
          have heq' : idx' = idx := by
            by_cases h' : idx' < idx; · exact absurd ⟨idx', h', hvi'⟩ hprev
            · omega
          subst heq'; exact Nat.le_refl _
    rcases hex_max L (Nat.le_refl L) hv_nz with ⟨im, him, hvim, hmax⟩
    refine ⟨degB im, hdeg_le_D im him, ?_⟩
    dsimp only
    rw [sumInt_split_at him]
    have hrest0 : sumInt L (fun idx => if idx = im then 0 else v idx * B idx (degB im)) = 0 := by
      rw [sumInt_congr (g := fun _ => (0 : Int)) (fun idx hidx => by
        by_cases heq : idx = im
        · rw [ite_eq_left heq]
        · rw [ite_eq_right heq]
          by_cases hv0 : v idx = 0
          · rw [hv0, Int.zero_mul]
          · have hle := hmax idx hidx hv0
            have hne_deg : degB idx ≠ degB im := by
              intro hdeq
              have hb1 := hget_bounds idx hidx
              have hb2 := hget_bounds im him
              rcases stepanov_distinct_degrees hp hd1 hs1 hA1 hK1 hdh hcop hAs hb1.1 hb1.2.1 hb2.1 hb2.2.1 hdeq with ⟨ha, hj, hk⟩
              exact heq (hget_inj idx im hidx him ha hj hk)
            rw [hB_zero idx hidx (degB im) (by omega), Int.mul_zero]), sumInt_const]; simp
    rw [hrest0, Int.zero_add]
    -- v im * B im (degB im) % p ≠ 0 since 0 < v im < p and B im (degB im) % p ≠ 0!
    intro h0
    have hvr := hv_range im him
    have hn1 : (v im).toNat % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hn2 : ((v im).toNat * (B im (degB im) % (p : Int)).toNat) % p = 0 := by
      have hc : ((((v im).toNat * (B im (degB im) % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
        rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hvr.1,
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
            Int.mul_emod (v im), Int.emod_emod, ← Int.mul_emod (v im)]
        exact h0
      omega
    have hres := fp_dvd_mul_cancel hp hn1 hn2
    have hnn := Int.emod_nonneg (B im (degB im)) (by omega : (p : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos (B im (degB im)) (by omega : 0 < (p : Int))
    rw [Nat.mod_eq_of_lt (by omega)] at hres
    exact hB_lead im him (by omega)
  -- Linear constraint matrix M_eq: row e = decodeRow (t, u) is coeff u of lam^(getJ idx) * stepR ... * X^(getK idx)!
  let M_eq : Nat → Nat → Int := fun e idx =>
    let tu := decodeRow A K s m e
    let t := tu.1
    let u := tu.2
    lam ^ (getJ idx) * polyMul (stepR g (getJ idx * h) (getA idx) t) (polyMonom (getK idx)) u
  -- Show any solution v to M_eq makes Φ(X) = ∑ v_idx B_idx vanish to Hasse order ≥ m at all pts r!
  have hvanish : ∀ v : Nat → Int,
      (∀ idx, idx < L → 0 ≤ v idx ∧ v idx < (p : Int)) →
      (∀ e, e < E → sumInt L (fun idx => M_eq e idx * v idx) % (p : Int) = 0) →
      ∀ r, r < N → HasseVanishesTo p D m (fun i => sumInt L (fun idx => v idx * B idx i)) (pts r : Int) := by
    intro v _ hv_eqs r hr t ht
    let x : Int := (pts r : Int)
    let Phi : Nat → Int := fun i => sumInt L (fun idx => v idx * B idx i)
    have hPhi_zero : ∀ i, D < i → Phi i = 0 := by
      intro i hi; dsimp only [Phi]
      rw [sumInt_congr (g := fun _ => (0 : Int)) (fun idx hidx => by
        rw [hB_zero idx hidx i (by have := hdeg_le_D idx hidx; omega), Int.mul_zero]), sumInt_const]; simp
    -- Suffices to show polyEvalInt D (polyDerivIter t Phi) x % p = 0 (since t < m ≤ p => p ∤ t!)
    have hderiv_zero : polyEvalInt D (polyDerivIter t Phi) x % (p : Int) = 0 := by
      -- Multiply by g(x)^t (which is ≢ 0 mod p since hpts_nz r hr)!
      have hgx_nz : polyEvalInt s g x % (p : Int) ≠ 0 := hpts_nz r hr
      have hmul_zero : (polyEvalInt s g x ^ t * polyEvalInt D (polyDerivIter t Phi) x) % (p : Int) = 0 := by
        -- Linearity of polyDerivIter t over sumInt L:
        have hlin : ∀ i, polyDerivIter t Phi i = sumInt L (fun idx => v idx * polyDerivIter t (B idx) i) := by
          intro i
          have hgo : ∀ t', ∀ i', polyDerivIter t' Phi i' = sumInt L (fun idx => v idx * polyDerivIter t' (B idx) i') := by
            intro t'
            induction t' with
            | zero => intro i'; rfl
            | succ k ihk =>
              intro i'
              dsimp only [polyDerivIter, polyDeriv]
              rw [ihk (i' + 1), ← sumInt_mul_left]
              exact sumInt_congr (fun idx _ => by ac_rfl)
          exact hgo t i
        have heval_lin : polyEvalInt D (polyDerivIter t Phi) x =
            sumInt L (fun idx => v idx * polyEvalInt D (polyDerivIter t (B idx)) x) := by
          dsimp only [polyEvalInt]
          rw [sumInt_congr (fun i _ => by rw [hlin i, ← sumInt_mul_right])]
          rw [sumInt_comm (D + 1) L]
          apply sumInt_congr; intro idx _
          rw [← sumInt_mul_left]
          exact sumInt_congr (fun i _ => Int.mul_assoc _ _ _)
        rw [heval_lin, ← sumInt_mul_left]
        -- For each idx < L, evaluate g(x)^t * D^t(B idx)(x) mod p!
        have hterm_mod : ∀ idx, idx < L →
            (polyEvalInt s g x ^ t * (v idx * polyEvalInt D (polyDerivIter t (B idx)) x)) % (p : Int) =
            (v idx * lam ^ (getJ idx) *
              polyEvalInt (A + K + t * s - 1) (polyMul (stepR g (getJ idx * h) (getA idx) t) (polyMonom (getK idx))) x) % (p : Int) := by
          intro idx hidx
          have hb := hget_bounds idx hidx
          -- 1. Frobenius derivative mod p: D^t(B idx) ≡ D^t(X^a * g^(j*h)) * X^(k*p) (mod p)
          let P_idx := polyMul (polyMonom (getA idx)) (polyPow g (getJ idx * h))
          have hP_deg : ∀ i, getA idx + getJ idx * h * s < i → P_idx i = 0 :=
            polyMul_zero_above (fun i hi => by simp [polyMonom]; omega) (polyPow_zero_above hg_deg (getJ idx * h))
          have hDtP_deg : ∀ i, getA idx + getJ idx * h * s < i → polyDerivIter t P_idx i = 0 := by
            have hgo : ∀ t', ∀ i, getA idx + getJ idx * h * s < i → polyDerivIter t' P_idx i = 0 := by
              intro t'; induction t' with
              | zero => exact hP_deg
              | succ k ihk => exact polyDeriv_zero_above ihk
            exact hgo t
          have hB_eval_mod : polyEvalInt D (polyDerivIter t (B idx)) x % (p : Int) =
              (polyEvalInt (getA idx + getJ idx * h * s) (polyDerivIter t P_idx) x * x ^ (getK idx)) % (p : Int) := by
            dsimp only [polyEvalInt]
            have hcongr : sumInt (D + 1) (fun i => polyDerivIter t (B idx) i * x ^ i) % (p : Int) =
                sumInt (D + 1) (fun i => polyMul (polyDerivIter t P_idx) (polyMonom (getK idx * p)) i * x ^ i) % (p : Int) :=
              sumInt_mod_eq_zero_of_congr (fun i _ => by
                rw [Int.mul_emod, polyDerivIter_mul_monom_mul_p p (getK idx) t P_idx i, ← Int.mul_emod])
            rw [hcongr]
            have hD_ge : getA idx + getJ idx * h * s + getK idx * p ≤ D := by
              have := hdeg_le_D idx hidx; dsimp only [degB] at this
              have : getJ idx * h * s = getJ idx * s * h := by ac_rfl
              omega
            have hmul_zero : ∀ i, getA idx + getJ idx * h * s + getK idx * p < i →
                polyMul (polyDerivIter t P_idx) (polyMonom (getK idx * p)) i = 0 :=
              polyMul_zero_above hDtP_deg (fun i hi => by dsimp only [polyMonom]; exact ite_eq_right (by omega))
            have htrunc := polyEvalInt_eq_of_zero_above hD_ge hmul_zero x
            dsimp only [polyEvalInt] at htrunc
            rw [htrunc]
            have hme := polyEvalInt_mul (Db := getK idx * p) (b := polyMonom (getK idx * p)) hDtP_deg (fun i hi => by dsimp only [polyMonom]; exact ite_eq_right (by omega)) x
            dsimp only [polyEvalInt] at hme
            rw [hme]
            have hmon : polyEvalInt (getK idx * p) (polyMonom (getK idx * p)) x = x ^ (getK idx * p) :=
              polyEvalInt_monom _ _ (Nat.le_refl _) x
            dsimp only [polyEvalInt] at hmon
            rw [hmon]
            -- Fermat's Little Theorem: x^(k * p) = (x^p)^k ≡ x^k (mod p)!
            have hferm : (x ^ (getK idx * p)) % (p : Int) = (x ^ getK idx) % (p : Int) := by
              rw [Nat.mul_comm (getK idx) p, Int.pow_mul]
              have hgo : ∀ q : Nat, ((x ^ p) ^ q) % (p : Int) = (x ^ q) % (p : Int) := by
                intro q; induction q with
                | zero => rfl
                | succ w ihw =>
                  rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihw, fermat_little_int hp x, ← Int.mul_emod]
              exact hgo (getK idx)
            rw [Int.mul_emod, hferm, ← Int.mul_emod]
          -- 2. Multiply by g(x)^t and apply stepR_exact_eval!
          have hstep := stepR_exact_eval hg_deg (getJ idx * h) (getA idx) t
          have hstep_eval : polyEvalInt s g x ^ t * polyEvalInt (getA idx + getJ idx * h * s) (polyDerivIter t P_idx) x =
              polyEvalInt s g x ^ (getJ idx * h) * polyEvalInt (getA idx + t * s) (stepR g (getJ idx * h) (getA idx) t) x := by
            have h1 := polyEvalInt_mul (polyPow_zero_above hg_deg t) hDtP_deg x
            have h2 := polyEvalInt_mul (polyPow_zero_above hg_deg (getJ idx * h)) (stepR_zero_above hg_deg (getJ idx * h) (getA idx) t) x
            rw [polyEvalInt_pow hg_deg x t] at h1
            rw [polyEvalInt_pow hg_deg x (getJ idx * h)] at h2
            rw [← h1, ← h2]
            -- Both sides evaluate the same polynomial (via hstep) up to degrees t*s + (a + j*h*s) = j*h*s + (a + t*s)!
            have hdeq : t * s + (getA idx + getJ idx * h * s) = getJ idx * h * s + (getA idx + t * s) := by omega
            rw [hdeq, hstep]
          -- 3. Reduce g(x)^(j * h) = (g(x)^h)^j ≡ lam^j (mod p)!
          have hlam_pow : (polyEvalInt s g x ^ (getJ idx * h)) % (p : Int) = (lam ^ getJ idx) % (p : Int) := by
            rw [Nat.mul_comm (getJ idx) h, Int.pow_mul]
            have hgo : ∀ q : Nat, ((polyEvalInt s g x ^ h) ^ q) % (p : Int) = (lam ^ q) % (p : Int) := by
              intro q; induction q with
              | zero => simp
              | succ w ihw =>
                rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ihw, hpts_res r hr, ← Int.mul_emod]
            exact hgo (getJ idx)
          -- 4. Combine stepR * X^k into polyEvalInt (A + K + t * s - 1)!
          have hR_mul_X : polyEvalInt (getA idx + t * s) (stepR g (getJ idx * h) (getA idx) t) x * x ^ getK idx =
              polyEvalInt (A + K + t * s - 1) (polyMul (stepR g (getJ idx * h) (getA idx) t) (polyMonom (getK idx))) x := by
            have h1 := polyEvalInt_mul (Db := getK idx) (b := polyMonom (getK idx)) (stepR_zero_above hg_deg (getJ idx * h) (getA idx) t)
              (fun i hi => by dsimp only [polyMonom]; exact ite_eq_right (by omega)) x
            rw [polyEvalInt_monom _ _ (Nat.le_refl _) x] at h1
            rw [← h1]
            have hle : getA idx + t * s + getK idx ≤ A + K + t * s - 1 := by omega
            exact (polyEvalInt_eq_of_zero_above hle
              (polyMul_zero_above (stepR_zero_above hg_deg (getJ idx * h) (getA idx) t)
                (fun i hi => by dsimp only [polyMonom]; exact ite_eq_right (by omega))) x).symm
          -- Chain the mod-p equalities!
          calc (polyEvalInt s g x ^ t * (v idx * polyEvalInt D (polyDerivIter t (B idx)) x)) % (p : Int)
              = (v idx * (polyEvalInt s g x ^ t * polyEvalInt D (polyDerivIter t (B idx)) x)) % (p : Int) := by
                  congr 1; ac_rfl
            _ = (v idx * (polyEvalInt s g x ^ t * (polyEvalInt (getA idx + getJ idx * h * s) (polyDerivIter t P_idx) x * x ^ getK idx))) % (p : Int) := by
                  rw [Int.mul_emod (v idx), Int.mul_emod (polyEvalInt s g x ^ t), hB_eval_mod,
                      ← Int.mul_emod (polyEvalInt s g x ^ t), ← Int.mul_emod (v idx)]
            _ = (v idx * ((polyEvalInt s g x ^ (getJ idx * h) * polyEvalInt (getA idx + t * s) (stepR g (getJ idx * h) (getA idx) t) x) * x ^ getK idx)) % (p : Int) := by
                  congr 1; congr 1; rw [← Int.mul_assoc, hstep_eval]
            _ = (v idx * lam ^ getJ idx * polyEvalInt (A + K + t * s - 1) (polyMul (stepR g (getJ idx * h) (getA idx) t) (polyMonom (getK idx))) x) % (p : Int) := by
                  rw [Int.mul_assoc (polyEvalInt s g x ^ (getJ idx * h)), hR_mul_X]
                  rw [Int.mul_emod (v idx), Int.mul_emod (polyEvalInt s g x ^ (getJ idx * h)), hlam_pow,
                      ← Int.mul_emod (lam ^ getJ idx), ← Int.mul_emod (v idx)]
                  congr 1; ac_rfl
        rw [sumInt_mod_eq_zero_of_congr hterm_mod]
        -- Swap sumInt L and sumInt (A + K + t * s): every u-th coefficient is 0 mod p by hv_eqs!
        have hswap : sumInt L (fun idx => v idx * lam ^ getJ idx *
            polyEvalInt (A + K + t * s - 1) (polyMul (stepR g (getJ idx * h) (getA idx) t) (polyMonom (getK idx))) x) =
            sumInt (A + K + t * s) (fun u =>
              sumInt L (fun idx => M_eq (rowOffset A K s t + u) idx * v idx) * x ^ u) := by
          dsimp only [polyEvalInt]
          have hlen : A + K + t * s - 1 + 1 = A + K + t * s := by omega
          rw [hlen]
          rw [sumInt_congr (fun idx _ => (sumInt_mul_left _ _ _).symm)]
          rw [sumInt_comm L (A + K + t * s)]
          apply sumInt_congr; intro u hu
          rw [← sumInt_mul_right]
          apply sumInt_congr; intro idx _
          have hdec := (decodeRow_encode A K s m t u ht hu).2
          dsimp only [M_eq]
          rw [hdec]
          ac_rfl
        rw [hswap]
        apply sumInt_of_mod_zero; intro u hu
        have he_lt := (decodeRow_encode A K s m t u ht hu).1
        rw [Int.mul_emod, hv_eqs (rowOffset A K s t + u) he_lt, Int.zero_mul, Int.zero_emod]
      -- Cancel g(x)^t ≢ 0 (mod p)!
      have hgxt_nz : (polyEvalInt s g x ^ t) % (p : Int) ≠ 0 := by
        have hgo : ∀ q : Nat, (polyEvalInt s g x ^ q) % (p : Int) ≠ 0 := by
          intro q; induction q with
          | zero => rw [Int.pow_zero, Int.emod_eq_of_lt (by omega) (by omega)]; omega
          | succ w ihw =>
            intro h0
            rw [Int.pow_succ] at h0
            have hn1 : ((polyEvalInt s g x ^ w) % (p : Int)).toNat % p ≠ 0 := by
              have hnn := Int.emod_nonneg (polyEvalInt s g x ^ w) (by omega : (p : Int) ≠ 0)
              have hlt := Int.emod_lt_of_pos (polyEvalInt s g x ^ w) (by omega : 0 < (p : Int))
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hn2 : (((polyEvalInt s g x ^ w) % (p : Int)).toNat * (polyEvalInt s g x % (p : Int)).toNat) % p = 0 := by
              have hc : (((((polyEvalInt s g x ^ w) % (p : Int)).toNat * (polyEvalInt s g x % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
                rw [Int.natCast_emod, Int.natCast_mul,
                    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
                    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
                    ← Int.mul_emod]
                exact h0
              omega
            have hres := fp_dvd_mul_cancel hp hn1 hn2
            have hnn := Int.emod_nonneg (polyEvalInt s g x) (by omega : (p : Int) ≠ 0)
            have hlt := Int.emod_lt_of_pos (polyEvalInt s g x) (by omega : 0 < (p : Int))
            rw [Nat.mod_eq_of_lt (by omega)] at hres
            exact hgx_nz (by omega)
        exact hgo t
      have hn1 : ((polyEvalInt s g x ^ t) % (p : Int)).toNat % p ≠ 0 := by
        have hnn := Int.emod_nonneg (polyEvalInt s g x ^ t) (by omega : (p : Int) ≠ 0)
        have hlt := Int.emod_lt_of_pos (polyEvalInt s g x ^ t) (by omega : 0 < (p : Int))
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hn2 : (((polyEvalInt s g x ^ t) % (p : Int)).toNat * (polyEvalInt D (polyDerivIter t Phi) x % (p : Int)).toNat) % p = 0 := by
        have hc : (((((polyEvalInt s g x ^ t) % (p : Int)).toNat * (polyEvalInt D (polyDerivIter t Phi) x % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
          rw [Int.natCast_emod, Int.natCast_mul,
              Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
              Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
              ← Int.mul_emod]
          exact hmul_zero
        omega
      have hres := fp_dvd_mul_cancel hp hn1 hn2
      have hnn := Int.emod_nonneg (polyEvalInt D (polyDerivIter t Phi) x) (by omega : (p : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos (polyEvalInt D (polyDerivIter t Phi) x) (by omega : 0 < (p : Int))
      rw [Nat.mod_eq_of_lt (by omega)] at hres
      omega
    -- Translate polyEvalInt D (polyDerivIter t Phi) x % p = 0 to hasseEvalInt D t Phi x % p = 0 via t! ≢ 0 (mod p)!
    rw [polyEvalInt_derivIter_eq_fact_hasse D t Phi hPhi_zero x] at hderiv_zero
    have hft_nz := natFact_mod_ne_zero hp t (by omega)
    have hn2 : (natFact t * (hasseEvalInt D t Phi x % (p : Int)).toNat) % p = 0 := by
      have hc : (((natFact t * (hasseEvalInt D t Phi x % (p : Int)).toNat) % p : Nat) : Int) = 0 := by
        rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
            Int.mul_emod (natFact t : Int), Int.emod_emod, ← Int.mul_emod (natFact t : Int)]
        exact hderiv_zero
      omega
    have hres := fp_dvd_mul_cancel hp hft_nz hn2
    have hnn := Int.emod_nonneg (hasseEvalInt D t Phi x) (by omega : (p : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos (hasseEvalInt D t Phi x) (by omega : 0 < (p : Int))
    rw [Nat.mod_eq_of_lt (by omega)] at hres
    dsimp only [Phi, x] at hnn hlt hres
    omega
  exact stepanov_auxiliary_poly_root_bound hp hEL B M_eq pts hpts_lt hpts_inj hB_indep hvanish

/-! #### Part 6: Unconditional Explicit Hasse–Weil Hyperelliptic Bound (`d = 2`, All Odd Degrees `s`) -/

/-- **Unconditional Explicit Stepanov–Weil Hyperelliptic Point-Count Bound over `𝔽_p`**:
For **EVERY** odd prime `p`, **EVERY** odd-degree polynomial `g ∈ 𝔽_p[X]` of exact degree `s ≥ 1`
with `p ≥ (6 * s + 6)²`, and **EVERY** `λ : Int`:
The number `N` of pairwise distinct points `x ∈ [0, p)` with `g(x) ≢ 0 (mod p)` and
`g(x)^((p - 1) / 2) ≡ λ (mod p)` satisfies the explicit **Hasse–Weil Square-Root Bound**:
  **`2 * N ≤ p + (8 * s + 8) * (Nat.sqrt p + 1)`**!

(In particular, for every elliptic curve `y² = x³ + a x + b` (`s = 3`, `p ≥ 576`),
`2 * N ≤ p + 32 * (√p + 1)`, proving the Hasse–Weil bound in pure Lean 4 with zero Mathlib!) -/
theorem stepanov_weil_hyperelliptic_bound {p s N : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hs1 : 1 ≤ s) (hs_odd : s % 2 = 1)
    (hp_large : (6 * s + 6) * (6 * s + 6) ≤ p)
    (g : Nat → Int) (hg_deg : ∀ i, s < i → g i = 0) (hg_lead : g s % (p : Int) ≠ 0)
    (lam : Int)
    (pts : Nat → Nat)
    (hpts_lt : ∀ r, r < N → pts r < p)
    (hpts_inj : ∀ r1 r2, r1 < N → r2 < N → pts r1 = pts r2 → r1 = r2)
    (hpts_nz : ∀ r, r < N → polyEvalInt s g (pts r : Int) % (p : Int) ≠ 0)
    (hpts_res : ∀ r, r < N → (polyEvalInt s g (pts r : Int) ^ ((p - 1) / 2)) % (p : Int) = lam % (p : Int)) :
    2 * N ≤ p + (8 * s + 8) * (Nat.sqrt p + 1) := by
  let q0 := Nat.sqrt p
  have hq0_sq : q0 * q0 ≤ p := Nat.sqrt_le p
  have hp_lt_sq : p < (q0 + 1) * (q0 + 1) := Nat.lt_succ_sqrt p
  have hq0_ge : 6 * s + 6 ≤ q0 := by
    by_cases h : 6 * s + 6 ≤ q0
    · exact h
    · exfalso
      have h1 : q0 + 1 ≤ 6 * s + 6 := by omega
      have h2 : (q0 + 1) * (q0 + 1) ≤ (6 * s + 6) * (6 * s + 6) := Nat.mul_le_mul h1 h1
      omega
  let K := q0
  let m := 2 * q0 - 6 * s - 6
  let A := p / 3 + 1
  have hm_ge_q0 : q0 ≤ m := by dsimp only [m]; omega
  have hm1 : 1 ≤ m := by omega
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  have hm_le_p : m ≤ p := by
    have : q0 * 2 ≤ q0 * q0 := Nat.mul_le_mul_left q0 (by omega)
    dsimp only [m]; omega
  have hdh : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hcop : Nat.gcd 2 s = 1 := by rw [Nat.gcd_rec, hs_odd]; decide
  have hAs : 2 * (A + s) ≤ p - 1 := by
    have hq12 : 12 * (6 * s + 6) ≤ q0 * q0 := Nat.mul_le_mul (by omega) hq0_ge
    dsimp only [A]; omega
  have hEL_ineq : 2 * m * (A + K) + m * (m - 1) * s < 2 * 2 * A * K := by
    -- Equivalent to: 2 * m * K + m * (m - 1) * s < 2 * A * (2 * K - m) = 2 * A * (6 * s + 6)!
    have h2K_sub_m : 2 * K - m = 6 * s + 6 := by dsimp only [K, m]; omega
    have hLHS_split : 2 * m * (A + K) = 2 * m * A + 2 * m * K := by rw [Nat.mul_add]
    have hRHS_split : 2 * 2 * A * K = 2 * m * A + 2 * A * (6 * s + 6) := by
      have : 2 * 2 * A * K = 2 * A * (2 * K) := by ac_rfl
      rw [this]
      have h2K : 2 * K = m + (6 * s + 6) := by omega
      rw [h2K, Nat.mul_add]; rw [show 2 * A * m = 2 * m * A by ac_rfl]
    -- Bound 2 * m * K + m * (m - 1) * s ≤ 4 * q0^2 + 4 * q0^2 * s = 4 * (s + 1) * q0^2 ≤ 4 * (s + 1) * p
    -- While 2 * A * (6 * s + 6) = 12 * (s + 1) * (p / 3 + 1) > 4 * (s + 1) * p!!
    have h1 : 2 * m * K < 4 * (q0 * q0) := by
      have : m < 2 * q0 := by dsimp only [m]; omega
      calc 2 * m * K < 2 * (2 * q0) * q0 := by
            have := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left this (by decide : 0 < 2)) (by omega : 0 < q0)
            exact this
        _ = 4 * (q0 * q0) := by ac_rfl
    have h2 : m * (m - 1) * s ≤ 4 * s * (q0 * q0) := by
      have hm_le : m ≤ 2 * q0 := by dsimp only [m]; omega
      have hsq : m * (m - 1) ≤ (2 * q0) * (2 * q0) := Nat.mul_le_mul hm_le (by omega)
      calc m * (m - 1) * s ≤ (2 * q0) * (2 * q0) * s := Nat.mul_le_mul_right s hsq
        _ = 4 * s * (q0 * q0) := by ac_rfl
    have h3 : 4 * (q0 * q0) + 4 * s * (q0 * q0) ≤ 4 * (s + 1) * p := by
      calc 4 * (q0 * q0) + 4 * s * (q0 * q0) = 4 * (s + 1) * (q0 * q0) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]; ac_rfl
        _ ≤ 4 * (s + 1) * p := Nat.mul_le_mul_left (4 * (s + 1)) hq0_sq
    have h4 : 4 * (s + 1) * p < 2 * A * (6 * s + 6) := by
      have h3A : p < 3 * A := by dsimp only [A]; omega
      calc 4 * (s + 1) * p < 4 * (s + 1) * (3 * A) := Nat.mul_lt_mul_of_pos_left h3A (by omega)
        _ = 2 * A * (6 * s + 6) := by
            have h6 : 6 * s + 6 = 6 * (s + 1) := by rw [Nat.mul_add, Nat.mul_one]
            rw [h6]
            calc 4 * (s + 1) * (3 * A) = (4 * 3) * (s + 1) * A := by ac_rfl
              _ = (2 * 6) * (s + 1) * A := rfl
              _ = 2 * A * (6 * (s + 1)) := by ac_rfl
    rw [hLHS_split, hRHS_split]; omega
  have hmain := stepanov_weil_power_residue_bound hp (by decide : 1 ≤ 2) hs1 hA1 hK1 hm1
    hdh hcop hm_le_p hAs hEL_ineq g hg_deg hg_lead lam pts hpts_lt hpts_inj hpts_nz hpts_res
  -- Deduce 2 * N ≤ p + (8 * s + 8) * (q0 + 1) from m * N ≤ D = (A - 1) + s * ((p - 1) / 2) + (q0 - 1) * p!
  have h2D : 2 * ((A - 1) + (2 - 1) * s * ((p - 1) / 2) + (K - 1) * p) ≤ m * (p + (8 * s + 8) * (q0 + 1)) := by
    have h1 : 2 * ((A - 1) + (2 - 1) * s * ((p - 1) / 2) + (K - 1) * p) ≤ (2 * q0 + s) * p := by
      have hA_le : 2 * (A - 1) ≤ p := by dsimp only [A]; omega
      have hs_le : 2 * ((2 - 1) * s * ((p - 1) / 2)) ≤ s * p := by
        have : 2 * ((2 - 1) * s * ((p - 1) / 2)) = s * (2 * ((p - 1) / 2)) := by
          have h21 : 2 - 1 = 1 := rfl; rw [h21, Nat.one_mul]; ac_rfl
        rw [this, hdh]; exact Nat.mul_le_mul_left s (by omega)
      have hK_le : 2 * ((K - 1) * p) + 2 * p = 2 * q0 * p := by
        dsimp only [K]
        have : 2 * ((q0 - 1) * p) + 2 * p = 2 * ((q0 - 1) + 1) * p := by
          rw [Nat.mul_add 2 (q0 - 1) 1, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
        rw [this]; congr 1; congr 1; omega
      rw [Nat.mul_add, Nat.mul_add, Nat.add_mul]
      omega
    have h2 : (2 * q0 + s) * p = m * p + (7 * s + 6) * p := by
      rw [← Nat.add_mul]; congr 1; dsimp only [m]; omega
    have h3 : (7 * s + 6) * p ≤ m * ((8 * s + 8) * (q0 + 1)) := by
      have h3a : (7 * s + 6) * p ≤ (7 * s + 6) * ((q0 + 1) * (q0 + 1)) :=
        Nat.mul_le_mul_left (7 * s + 6) (by omega)
      have h3b : (7 * s + 6) * (q0 + 1) ≤ (8 * s + 8) * q0 := by
        have h3b1 : (7 * s + 6) * (q0 + 1) = (7 * s + 6) * q0 + (7 * s + 6) := by rw [Nat.mul_add, Nat.mul_one]
        have h3b2 : (8 * s + 8) * q0 = (7 * s + 6) * q0 + (s + 2) * q0 := by
          rw [← Nat.add_mul]; congr 1; omega
        have h3b3 : 7 * s + 6 ≤ (s + 2) * q0 := by
          have : 7 * s + 6 ≤ 1 * (6 * s + 6) + (s + 1) * (6 * s + 6) := by
            rw [Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
          have hmul' : (s + 2) * (6 * s + 6) ≤ (s + 2) * q0 := Nat.mul_le_mul_left (s + 2) hq0_ge
          have hmul2 : 1 * (6 * s + 6) + (s + 1) * (6 * s + 6) = (s + 2) * (6 * s + 6) := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        omega
      calc (7 * s + 6) * p ≤ (7 * s + 6) * ((q0 + 1) * (q0 + 1)) := h3a
        _ = ((7 * s + 6) * (q0 + 1)) * (q0 + 1) := by ac_rfl
        _ ≤ ((8 * s + 8) * q0) * (q0 + 1) := Nat.mul_le_mul_right (q0 + 1) h3b
        _ = q0 * ((8 * s + 8) * (q0 + 1)) := by ac_rfl
        _ ≤ m * ((8 * s + 8) * (q0 + 1)) := Nat.mul_le_mul_right _ hm_ge_q0
    rw [Nat.mul_add m p]
    omega
  have hm2N : m * (2 * N) ≤ m * (p + (8 * s + 8) * (q0 + 1)) := by
    have : m * (2 * N) = 2 * (N * m) := by ac_rfl
    rw [this]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 hmain) h2D
  exact Nat.le_of_mul_le_mul_left hm2N (by omega : 0 < m)

end OeisA380328
