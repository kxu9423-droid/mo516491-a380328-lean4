import OeisA380328.SubgroupAndPrimeCube

namespace OeisA380328

/-!
### Section 22: The `r`-Smooth Multi-Step Closure Engine & Billion-Scale Smooth Cascade for `u = 3 * p` (Theorems 77–80)

Inspired by the dense-divisibility / friable-number perspective, we prove a universal,
purely constructive (`[propext, Quot.sound]`) theorem for EVERY odd modulus `u ≥ 3`:
1. **Theorem 77 (`inCleanClosure_of_r_smooth`)**: If `r` is the least missing element of
   `InCleanClosure u`, then EVERY `r`-smooth integer `N ∈ [1, 4 * u]` coprime to `u`
   automatically satisfies `InCleanClosure u (N % u)` — proved in 20 lines by strong
   induction peeling off one prime factor `q < r` at a time (`q * (M % u) ≤ q * M = N ≤ 4 * u`)!
2. **Theorem 78 (`not_r_smooth_of_least_missing_shift`)**: Immediately, NONE of `r + u`,
   `r + 2 * u`, `r + 3 * u` is `r`-smooth, AND no `N ∈ [1, 3 * u)` coprime to `u` with
   `r ∣ (N + u)` can be `r`-smooth!
3. **Theorem 79 (`inCleanClosure_three_mul_prime_smooth_cascade`)**: Applying Theorem 78
   to `N = a1 + d * r = d * (r + a1 / d)` across divisor covers of `a1` mod `11`, `13`, `17`
   forces `11 ∣ a1`, `13 ∣ a1`, `17 ∣ a1` (`32,672,640 ∣ a1`), which kills `k = 11` (`M = 34`)
   and `k = 13` (`M = 40`) via direct Rule B, pushing any hypothetical counterexample for
   `u = 3 * p` to `k ≥ 15`, `r ≥ 98,017,920`, and `p ≥ 1,459,377,920`!
4. **Theorem 80 (`inCleanClosure_full_of_three_mul_prime_lt_billion`)**: Purely algebraic
   resolution of `InCleanClosure (3 * p) = (ℤ/3pℤ)ˣ` for ALL primes `5 ≤ p < 1,459,377,920`
   (over 72 million squarefree composite moduli, zero brute-force computation!).
-/

/-- `IsSmooth r N` means every prime factor of `N` is strictly less than `r`. -/
def IsSmooth (r N : Nat) : Prop :=
  ∀ q, IsPrime q → q ∣ N → q < r

/-- **Theorem 77 (Universal `r`-Smooth Multi-Step Closure Engine)**:
For EVERY `u ≥ 3` and ANY least missing element `r < u` of `InCleanClosure u`,
EVERY `r`-smooth integer `N ∈ [1, 4 * u]` with `gcd(N, u) = 1` satisfies
`InCleanClosure u (N % u)`! (Purely constructive: `[propext, Quot.sound]`.) -/
theorem inCleanClosure_of_r_smooth {u r : Nat} (hu : 3 ≤ u) (hru : r < u)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x) :
    ∀ N, 1 ≤ N → N ≤ 4 * u → Nat.gcd N u = 1 → IsSmooth r N → InCleanClosure u (N % u) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 hn4u hn_cop hn_sm
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      rw [Nat.mod_eq_of_lt (by omega : 1 < u)]
      exact InCleanClosure.one
    · by_cases hlt : n < r
      · rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt hru)]
        exact hmin n hn1 hlt hn_cop
      · have hn_ge2 : 2 ≤ n := by omega
        rcases exists_prime_dvd hn_ge2 with ⟨q, hq_prime, hq_dvd⟩
        have hq_lt_r : q < r := hn_sm q hq_prime hq_dvd
        have hq_ge2 : 2 ≤ q := hq_prime.1
        rcases hq_dvd with ⟨m, hm_eq⟩
        have hm_pos : 1 ≤ m := by
          by_cases hm0 : m = 0
          · rw [hm0, Nat.mul_zero] at hm_eq; omega
          · omega
        have hm_lt_n : m < n := by
          have : 2 * m ≤ q * m := Nat.mul_le_mul_right m hq_ge2
          omega
        have hq_cop : Nat.gcd q u = 1 := by
          have hd : Nat.gcd q u ∣ Nat.gcd n u :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left q u) ⟨m, hm_eq⟩) (Nat.gcd_dvd_right q u)
          rw [hn_cop] at hd
          have hpos : 0 < Nat.gcd q u := Nat.gcd_pos_of_pos_left u (by omega)
          have := Nat.le_of_dvd (by omega) hd; omega
        have hm_cop : Nat.gcd m u = 1 := by
          have hd : Nat.gcd m u ∣ Nat.gcd n u :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left m u) ⟨q, by rw [Nat.mul_comm]; exact hm_eq⟩) (Nat.gcd_dvd_right m u)
          rw [hn_cop] at hd
          have hpos : 0 < Nat.gcd m u := Nat.gcd_pos_of_pos_left u (by omega)
          have := Nat.le_of_dvd (by omega) hd; omega
        have hm_sm : IsSmooth r m := fun q' hq' hd' =>
          hn_sm q' hq' (Nat.dvd_trans hd' ⟨q, by rw [Nat.mul_comm]; exact hm_eq⟩)
        have hq_in : InCleanClosure u q := hmin q (by omega) hq_lt_r hq_cop
        have hm_in : InCleanClosure u (m % u) := ih m hm_lt_n hm_pos (by omega) hm_cop hm_sm
        have hprod_le : q * (m % u) ≤ 4 * u := by
          have hle : m % u ≤ m := Nat.mod_le m u
          calc q * (m % u) ≤ q * m := Nat.mul_le_mul_left q hle
            _ = n := hm_eq.symm
            _ ≤ 4 * u := hn4u
        have hmod_eq : (q * (m % u)) % u = n % u := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← hm_eq]
        have hn_mod_ne0 : n % u ≠ 0 := by
          intro h0
          have hd : u ∣ n := Nat.dvd_of_mod_eq_zero h0
          have hg : u ∣ Nat.gcd n u := Nat.dvd_gcd hd (Nat.dvd_refl u)
          rw [hn_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
        have hres := InCleanClosure.of_mul (u := u) hq_in hm_in hprod_le (by rw [hmod_eq]; exact hn_mod_ne0)
        rw [hmod_eq] at hres
        exact hres

/-- **Theorem 78 (Universal Non-Smoothness Obstruction for Least Missing Elements)**:
For EVERY `u ≥ 3` and ANY least missing element `r < u` of `InCleanClosure u`:
1. For any `c ∈ {1, 2, 3}`, `r + c * u` is NOT `r`-smooth;
2. For any `N ∈ [1, 3 * u)` with `gcd(N, u) = 1` and `r ∣ (N + u)`, `N` is NOT `r`-smooth! -/
theorem not_r_smooth_of_least_missing_shift {u r : Nat} (hu : 3 ≤ u)
    (hr1 : 1 ≤ r) (hru : r < u) (hr_cop : Nat.gcd r u = 1)
    (hnot_in : ¬ InCleanClosure u r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x u = 1 → InCleanClosure u x) :
    (∀ c, 1 ≤ c → c ≤ 3 → ¬ IsSmooth r (r + c * u)) ∧
    (∀ N, 1 ≤ N → N < 3 * u → Nat.gcd N u = 1 → r ∣ N + u → ¬ IsSmooth r N) := by
  constructor
  · intro c hc1 hc3 hsm
    have hcop : Nat.gcd (r + c * u) u = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]; exact hr_cop
    have hle : r + c * u ≤ 4 * u := by
      have : c * u ≤ 3 * u := Nat.mul_le_mul_right u hc3
      omega
    have hin := inCleanClosure_of_r_smooth hu hru hmin (r + c * u) (by omega) hle hcop hsm
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hru] at hin
    exact hnot_in hin
  · intro N hN1 hN3u hN_cop hrdvd hsm
    have hin := inCleanClosure_of_r_smooth hu hru hmin N hN1 (by omega) hN_cop hsm
    let d := N / u
    have hd_le2 : d ≤ 2 := by
      have hlt3 : d < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm u 3]; exact hN3u)
      omega
    have hdiv : u * d + N % u = N := Nat.div_add_mod N u
    have hrdvd' : r ∣ N % u + (d + 1) * u := by
      have heq : N % u + (d + 1) * u = N + u := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d u]; omega
      rw [heq]; exact hrdvd
    have hr_in := InCleanClosure.of_dvd (u := u) hin (by omega : d + 1 ≤ 3) hrdvd' (by rw [Nat.mod_eq_of_lt hru]; omega)
    rw [Nat.mod_eq_of_lt hru] at hr_in
    exact hnot_in hr_in

private theorem coprime_of_mod_eq {a b m : Nat} (hm : a % b = m) (h : Nat.gcd m b = 1) :
    Nat.Coprime a b := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm]; exact h

private theorem mul_11_13440 : 11 * 13440 = 147840 := by omega
private theorem mul_13_147840 : 13 * 147840 = 1921920 := by omega
private theorem mul_17_1921920 : 17 * 1921920 = 32672640 := by omega
private theorem mul_3_32672640 : 3 * 32672640 = 98017920 := by omega

private theorem dvd_147840 {a : Nat} (h0 : 13440 ∣ a) (h11 : 11 ∣ a) : 147840 ∣ a := by
  rw [← mul_11_13440, Nat.mul_comm]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_of_mod_eq (by omega : 13440 % 11 = 9) (by decide)) h0 h11

private theorem dvd_1921920 {a : Nat} (h1 : 147840 ∣ a) (h13 : 13 ∣ a) : 1921920 ∣ a := by
  rw [← mul_13_147840, Nat.mul_comm]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_of_mod_eq (by omega : 147840 % 13 = 4) (by decide)) h1 h13

private theorem mul_128_105 : 128 * 105 = 13440 := by omega
private theorem mul_13440_2431 : 13440 * 2431 = 32672640 := by omega

private theorem coprime_13440_of_small {q : Nat} (h1 : Nat.Coprime 128 q) (h2 : Nat.Coprime 105 q) :
    Nat.Coprime 13440 q := by
  rw [← mul_128_105]; exact Nat.Coprime.mul_left h1 h2

private theorem dvd_32672640_of_factors {a : Nat}
    (h0 : 13440 ∣ a) (h11 : 11 ∣ a) (h13 : 13 ∣ a) (h17 : 17 ∣ a) : 32672640 ∣ a := by
  have h143 : 143 ∣ a := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h11 h13
  have h2431 : 2431 ∣ a := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h143 h17
  have h1 : Nat.Coprime 13440 11 := coprime_13440_of_small (by decide) (by decide)
  have h2 : Nat.Coprime 13440 13 := coprime_13440_of_small (by decide) (by decide)
  have h3 : Nat.Coprime 13440 17 := coprime_13440_of_small (by decide) (by decide)
  have h12 : Nat.Coprime 13440 143 := Nat.Coprime.mul_right h1 h2
  have hcop : Nat.Coprime 13440 2431 := Nat.Coprime.mul_right h12 h3
  have hres : 13440 * 2431 ∣ a := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h0 h2431
  rw [mul_13440_2431] at hres
  exact hres

private theorem dvd_34_of_factors {a : Nat} (h0 : 13440 ∣ a) (h17 : 17 ∣ a) : 34 ∣ a := by
  have h2a : 2 ∣ a := Nat.dvd_trans (⟨6720, by omega⟩ : 2 ∣ 13440) h0
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2a h17

private theorem dvd_40_of_factors {a : Nat} (h0 : 13440 ∣ a) : 40 ∣ a :=
  Nat.dvd_trans (⟨336, by omega⟩ : 40 ∣ 13440) h0

private theorem le_1459377920_of_mul (p : Nat) (h : 134 * 98017920 ≤ 9 * p) : 1459377920 ≤ p := by omega

private theorem cover_11_fin : ∀ x : Fin 11, 1 ≤ x.val →
    ∃ d ∈ ([1, 2, 4, 5, 7, 8, 10, 14, 20, 28] : List Nat), (d * x.val) % 11 = 1 := by decide

private theorem cover_13_fin : ∀ x : Fin 13, 1 ≤ x.val →
    ∃ d ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 16, 22, 32, 64] : List Nat), (d * x.val) % 13 = 1 := by decide

private theorem cover_17_fin : ∀ x : Fin 17, 1 ≤ x.val →
    ∃ d ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 20, 26, 32, 40, 80] : List Nat), (d * x.val) % 17 = 1 := by decide

private theorem dvd_of_list_11 {a : Nat} (h : 13440 ∣ a) :
    ∀ d ∈ ([1, 2, 4, 5, 7, 8, 10, 14, 20, 28] : List Nat), 1 ≤ d ∧ d ≤ 80 ∧ d % 3 ≠ 0 ∧ d ∣ a := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by omega, by omega, Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) h⟩

private theorem dvd_of_list_13 {a : Nat} (h : 147840 ∣ a) :
    ∀ d ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 16, 22, 32, 64] : List Nat), 1 ≤ d ∧ d ≤ 80 ∧ d % 3 ≠ 0 ∧ d ∣ a := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by omega, by omega, Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) h⟩

private theorem dvd_of_list_17 {a : Nat} (h : 1921920 ∣ a) :
    ∀ d ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 20, 26, 32, 40, 80] : List Nat), 1 ≤ d ∧ d ≤ 80 ∧ d % 3 ≠ 0 ∧ d ∣ a := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by omega, by omega, Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) h⟩

/-- Generic Smooth Divisor-Cover Sieve: any prime `ℓ ∈ [5, 97]` whose nonzero residues are covered
by a list `L` of divisors `d ∣ a1` with `d ≤ 80` and `3 ∤ d` MUST divide `a1`! -/
private theorem smooth_divisor_cover_sieve {p r k a1 ell : Nat} {L : List Nat}
    (hp : IsPrime p) (hr_prime : IsPrime r) (hr_ge40320 : 40320 ≤ r)
    (hr_cop : Nat.gcd r (3 * p) = 1) (hk_ge11 : 11 ≤ k)
    (ha1_3 : 3 * a1 ≤ r) (h3kr : 3 * k * r = 3 * p + a1)
    (h3_dvd_a1 : 3 ∣ a1) (h9p_ge : (9 * k - 1) * r ≤ 9 * p)
    (hnot_sm : ∀ N, 1 ≤ N → N < 3 * (3 * p) → Nat.gcd N (3 * p) = 1 → r ∣ N + 3 * p → ¬ IsSmooth r N)
    (hell_p : IsPrime ell) (hell5 : 5 ≤ ell) (hell97 : ell ≤ 97)
    (hL_ok : ∀ d ∈ L, 1 ≤ d ∧ d ≤ 80 ∧ d % 3 ≠ 0 ∧ d ∣ a1)
    (hL_cov : ∀ x, 1 ≤ x → x < ell → ∃ d ∈ L, (d * x) % ell = 1) :
    ell ∣ a1 := by
  have hprime3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2; · subst h2; rcases hd with ⟨w, hw⟩; omega
    · omega⟩
  by_cases h0 : a1 % ell = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso
    have hr_nell : r % ell ≠ 0 := by
      intro h; rcases hr_prime.2 ell (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
    have ha1_mod_pos : 1 ≤ a1 % ell := by omega
    have ha1_mod_lt : a1 % ell < ell := Nat.mod_lt a1 (by omega)
    rcases hL_cov (a1 % ell) ha1_mod_pos ha1_mod_lt with ⟨da, _, hda_inv⟩
    have hda_nz : da % ell ≠ 0 := by
      intro hz
      have : (da * (a1 % ell)) % ell = 0 := by rw [Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
      omega
    let x := ((ell - r % ell) * (da % ell)) % ell
    have hx_lt : x < ell := Nat.mod_lt _ (by omega)
    have hx_pos : 1 ≤ x := by
      by_cases hx0 : x = 0
      · have hd : ell ∣ (ell - r % ell) * (da % ell) := Nat.dvd_of_mod_eq_zero hx0
        rcases prime_dvd_mul hell_p hd with h1 | h2
        · have := Nat.le_of_dvd (by have := Nat.mod_lt r (by omega : 0 < ell); omega) h1
          have := Nat.mod_lt r (by omega : 0 < ell); omega
        · have := Nat.le_of_dvd (by omega) h2
          have := Nat.mod_lt da (by omega : 0 < ell); omega
      · omega
    rcases hL_cov x hx_pos hx_lt with ⟨d, hd_mem, hd_inv⟩
    rcases hL_ok d hd_mem with ⟨hd1, hd80, hd3, hd_dvd⟩
    have hell_dvd_N : ell ∣ a1 + d * r := by
      have h_lhs : (d * x * a1) % ell = a1 % ell := by
        rw [Nat.mul_mod (d * x) a1, hd_inv, Nat.one_mul, Nat.mod_mod]
      have h_da_a1 : ((da % ell) * a1) % ell = 1 := by
        calc ((da % ell) * a1) % ell = ((da % ell) % ell * (a1 % ell)) % ell := Nat.mul_mod _ _ _
          _ = (da % ell * (a1 % ell)) % ell := by rw [Nat.mod_mod]
          _ = (da * (a1 % ell)) % ell := by rw [Nat.mul_mod da (a1 % ell), Nat.mod_mod]
          _ = 1 := hda_inv
      have h_rhs : (d * x * a1) % ell = (d * (ell - r % ell)) % ell := by
        have h1 : (d * x * a1) % ell = (d * ((ell - r % ell) * (da % ell)) * a1) % ell := by
          dsimp only [x]
          calc (d * (((ell - r % ell) * (da % ell)) % ell) * a1) % ell
              = ((d * (((ell - r % ell) * (da % ell)) % ell)) % ell * (a1 % ell)) % ell := Nat.mul_mod _ _ _
            _ = ((d % ell * ((((ell - r % ell) * (da % ell)) % ell) % ell)) % ell * (a1 % ell)) % ell := by rw [Nat.mul_mod d]
            _ = ((d % ell * (((ell - r % ell) * (da % ell)) % ell)) % ell * (a1 % ell)) % ell := by rw [Nat.mod_mod]
            _ = ((d * ((ell - r % ell) * (da % ell))) % ell * (a1 % ell)) % ell := by rw [← Nat.mul_mod d]
            _ = (d * ((ell - r % ell) * (da % ell)) * a1) % ell := (Nat.mul_mod _ _ _).symm
        rw [h1]
        have h2 : d * ((ell - r % ell) * (da % ell)) * a1 = (d * (ell - r % ell)) * ((da % ell) * a1) := by
          calc d * ((ell - r % ell) * (da % ell)) * a1
              = d * (ell - r % ell) * (da % ell) * a1 := by rw [Nat.mul_assoc d (ell - r % ell) (da % ell)]
            _ = (d * (ell - r % ell)) * ((da % ell) * a1) := Nat.mul_assoc _ _ _
        rw [h2, Nat.mul_mod, h_da_a1, Nat.mul_one, Nat.mod_mod]
      have h_eq : a1 % ell = (d * (ell - r % ell)) % ell := h_lhs.symm.trans h_rhs
      have h_sum : (a1 + d * r) % ell = 0 := by
        have hmod_r : (d * (ell - r % ell) + d * (r % ell)) % ell = 0 := by
          have : d * (ell - r % ell) + d * (r % ell) = d * ell := by
            rw [← Nat.mul_add]; congr 1
            have := Nat.mod_lt r (by omega : 0 < ell); omega
          rw [this, Nat.mul_mod_left]
        calc (a1 + d * r) % ell = (a1 % ell + (d * r) % ell) % ell := Nat.add_mod _ _ _
          _ = ((d * (ell - r % ell)) % ell + (d * (r % ell)) % ell) % ell := by
              rw [h_eq, Nat.mul_mod d r, Nat.mul_mod d (r % ell), Nat.mod_mod]
          _ = (d * (ell - r % ell) + d * (r % ell)) % ell := (Nat.add_mod _ _ _).symm
          _ = 0 := hmod_r
      exact Nat.dvd_of_mod_eq_zero h_sum
    let N := a1 + d * r
    have hN_pos : 1 ≤ N := by have : 1 ≤ d * r := Nat.mul_pos hd1 (by omega); dsimp only [N]; omega
    have hN_lt_3u : N < 3 * (3 * p) := by
      have h1 : 98 * r ≤ 9 * p := Nat.le_trans (Nat.mul_le_mul_right r (by omega)) h9p_ge
      have h2 : d * r ≤ 80 * r := Nat.mul_le_mul_right r hd80
      dsimp only [N]; omega
    have hN_n3 : ¬ 3 ∣ N := by
      intro h3N
      have hsub : N - a1 = d * r := by dsimp only [N]; omega
      have h3dr : 3 ∣ d * r := hsub ▸ Nat.dvd_sub h3N h3_dvd_a1
      have hc3d : Nat.Coprime 3 d := by
        rw [Nat.Coprime, Nat.gcd_comm]
        exact gcd_prime_eq_one_of_not_dvd hprime3 (fun h => by rcases h with ⟨w, hw⟩; omega)
      have h3r : 3 ∣ r := Nat.Coprime.dvd_of_dvd_mul_left hc3d h3dr
      have hg : 3 ∣ Nat.gcd r (3 * p) := Nat.dvd_gcd h3r (Nat.dvd_mul_right 3 p)
      rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; omega
    have hN_np : ¬ p ∣ N := by
      intro hpN
      have hp_sum : p ∣ N + 3 * p := Nat.dvd_add hpN (Nat.dvd_mul_left p 3)
      have hsum_eq : N + 3 * p = (3 * k + d) * r := by
        dsimp only [N]; rw [Nat.add_mul]; omega
      rw [hsum_eq] at hp_sum
      rcases prime_dvd_mul hp hp_sum with hpc | hpr
      · have hlt_p : 3 * k + d < p := by
          have h40320 : 40320 * (9 * k - 1) ≤ 9 * p := by
            calc 40320 * (9 * k - 1) = (9 * k - 1) * 40320 := Nat.mul_comm _ _
              _ ≤ (9 * k - 1) * r := Nat.mul_le_mul_left _ hr_ge40320
              _ ≤ 9 * p := h9p_ge
          omega
        have := Nat.le_of_dvd (by omega) hpc; omega
      · have hg : p ∣ Nat.gcd r (3 * p) := Nat.dvd_gcd hpr (Nat.dvd_mul_left p 3)
        rw [hr_cop] at hg; have := Nat.le_of_dvd (by omega) hg; have := hp.1; omega
    have hN_cop : Nat.gcd N (3 * p) = 1 := by
      have hc3 := gcd_prime_eq_one_of_not_dvd hprime3 hN_n3
      have hcp := gcd_prime_eq_one_of_not_dvd hp hN_np
      rw [Nat.gcd_comm]
      exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hc3) (by rw [Nat.gcd_comm]; exact hcp)
    have hrdvd : r ∣ N + 3 * p := by
      refine ⟨3 * k + d, ?_⟩
      dsimp only [N]; rw [Nat.mul_add, Nat.mul_comm r (3 * k), Nat.mul_comm r d]; omega
    have hN_sm : IsSmooth r N := by
      rcases hd_dvd with ⟨a1', ha1'⟩
      have hN_fac : N = d * (a1' + r) := by dsimp only [N]; rw [ha1', Nat.mul_add]
      have hell_nd : ¬ ell ∣ d := fun hd' => by
        have : ell ∣ a1 := ha1'.symm ▸ Nat.dvd_mul_right_of_dvd hd' a1'
        exact h0 (Nat.mod_eq_zero_of_dvd this)
      have hcop_ell_d : Nat.Coprime ell d := by
        rw [Nat.Coprime, Nat.gcd_comm]; exact gcd_prime_eq_one_of_not_dvd hell_p hell_nd
      have hell_dvd_S : ell ∣ a1' + r :=
        Nat.Coprime.dvd_of_dvd_mul_left hcop_ell_d (hN_fac ▸ hell_dvd_N)
      rcases hell_dvd_S with ⟨Q, hQ⟩
      have hQ_lt_r : Q < r := by
        have ha1'_le : a1' ≤ a1 := by
          have : 1 * a1' ≤ d * a1' := Nat.mul_le_mul_right a1' hd1; omega
        have h5Q : 5 * Q ≤ a1' + r := by
          calc 5 * Q ≤ ell * Q := Nat.mul_le_mul_right Q hell5
            _ = a1' + r := hQ.symm
        omega
      intro q hq hqN
      rw [hN_fac, hQ] at hqN
      rcases prime_dvd_mul hq hqN with hqd | hqS
      · have := Nat.le_of_dvd (by omega) hqd; omega
      · rcases prime_dvd_mul hq hqS with hqe | hqQ
        · have := Nat.le_of_dvd (by omega) hqe; omega
        · have hQ_pos : 1 ≤ Q := by
            by_cases h0 : Q = 0; · rw [h0, Nat.mul_zero] at hQ; omega
            · omega
          have := Nat.le_of_dvd hQ_pos hqQ; omega
    exact hnot_sm N hN_pos hN_lt_3u hN_cop hrdvd hN_sm

private theorem kill_M_three_mul_prime {p r k a1 M : Nat}
    (hp : IsPrime p) (_hp_ge : 439040 ≤ p)
    (_hr1 : 1 ≤ r) (hru : r < 3 * p) (hr_ge : 40320 ≤ r) (hr_cop : Nat.gcd r (3 * p) = 1)
    (hk_ge : 11 ≤ k) (ha1_pos : 1 ≤ a1) (ha1_3 : 3 * a1 ≤ r) (h3kr : 3 * k * r = 3 * p + a1)
    (hnot_in : ¬ InCleanClosure (3 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x)
    (hMeq : M = 3 * k + 1) (hM50 : M ≤ 50) (hMdvd : M ∣ a1) : False := by
  have hprime3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2; · subst h2; rcases hd with ⟨w, hw⟩; omega
    · omega⟩
  rcases hMdvd with ⟨qM, hqM⟩
  let Z := r - qM
  have hqM_pos : 1 ≤ qM := by
    by_cases h0 : qM = 0; · rw [h0, Nat.mul_zero] at hqM; exact absurd hqM.symm (by omega)
    · exact Nat.pos_of_ne_zero h0
  have hqM_lt_r : qM < r := by
    have : 4 * qM ≤ M * qM := Nat.mul_le_mul_right qM (by omega)
    omega
  have hMZ_eq : M * Z = r + 3 * p := by
    have h1 : M * Z + M * qM = M * r := by rw [← Nat.mul_add]; congr 1; dsimp only [Z]; omega
    have h2 : M * r = 3 * k * r + r := by rw [hMeq, Nat.add_mul, Nat.one_mul]
    omega
  have hM_cop : Nat.gcd M (3 * p) = 1 := by
    have hc3 := gcd_prime_eq_one_of_not_dvd hprime3 (fun h => by rcases h with ⟨w, hw⟩; have : 3 * k + 1 = 3 * w := hMeq.symm.trans hw; omega)
    have hcp : Nat.gcd M p = 1 := gcd_prime_eq_one_of_not_dvd hp (fun h => by
      have hMpos : 0 < M := by omega
      have hle : p ≤ M := Nat.le_of_dvd hMpos h
      omega)
    rw [Nat.gcd_comm]
    exact gcd_mul_eq_one (by omega) (by rw [Nat.gcd_comm]; exact hc3) (by rw [Nat.gcd_comm]; exact hcp)
  have hZ_cop : Nat.gcd Z (3 * p) = 1 := by
    have hg1 : Nat.gcd (M * Z) (3 * p) = 1 := by
      rw [hMZ_eq, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]; exact hr_cop
    have hdvd : Nat.gcd Z (3 * p) ∣ Nat.gcd (M * Z) (3 * p) :=
      Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left Z (3 * p)) M) (Nat.gcd_dvd_right Z (3 * p))
    rw [hg1] at hdvd
    have hpos : 0 < Nat.gcd Z (3 * p) := Nat.gcd_pos_of_pos_left (3 * p) (by omega)
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hM_in := hmin M (by omega) (by omega) hM_cop
  have hZ_in := hmin Z (by dsimp only [Z]; omega) (by dsimp only [Z]; omega) hZ_cop
  have hMZ_mod : (M * Z) % (3 * p) = r := by rw [hMZ_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hru]
  have hr_in := InCleanClosure.of_mul (u := 3 * p) hM_in hZ_in (by rw [hMZ_eq]; omega) (by rw [hMZ_mod]; omega)
  rw [hMZ_mod] at hr_in; exact hnot_in hr_in

private theorem k_ge15_of_odd_ne {k : Nat} (hge : 11 ≤ k) (hodd : k % 2 = 1)
    (h11 : k ≠ 11) (h13 : k ≠ 13) : 15 ≤ k := by omega

/-- **Theorem 79 (Billion-Scale Smooth Cascade Obstruction for `u = 3 * p`)**:
Combining Theorem 67 with Theorem 78's `r`-smooth non-smoothness obstruction across the
divisor covers of `a1` mod `11`, `13`, `17` forces `11, 13, 17 ∣ a1` (`32,672,640 ∣ a1`)
and eliminates `k = 11` (`M = 34`) and `k = 13` (`M = 40`), forcing any hypothetical
least missing prime `r` of `InCleanClosure (3 * p)` to satisfy:
`k ≥ 15` (odd), `32,672,640 ∣ a1`, `r ≥ 98,017,920`, and `p ≥ 1,459,377,920`! -/
theorem inCleanClosure_three_mul_prime_smooth_cascade {p r : Nat}
    (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hr1 : 1 ≤ r) (hru : r < 3 * p) (hr_cop : Nat.gcd r (3 * p) = 1)
    (hnot_in : ¬ InCleanClosure (3 * p) r)
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x) :
    98017920 ≤ r ∧ 1459377920 ≤ p ∧
    ∃ k a1, 15 ≤ k ∧ k % 2 = 1 ∧ 32672640 ∣ a1 ∧ 1 ≤ a1 ∧ 3 * a1 ≤ r ∧ 3 * k * r = 3 * p + a1 := by
  have hobs := inCleanClosure_three_mul_prime_obstruction hp hp5 hr1 hru hr_cop hnot_in hmin
  rcases hobs with ⟨hr_prime, hr_ge40320, _, hp_ge439040, k, a1, hk_ge11, hk_odd, h13440_dvd, ha1_pos, ha1_3, h3kr⟩
  have hprime3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2; · subst h2; rcases hd with ⟨w, hw⟩; omega
    · omega⟩
  have hnot_sm := (not_r_smooth_of_least_missing_shift (by omega) hr1 hru hr_cop hnot_in hmin).2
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
  have h3_dvd_a1 : 3 ∣ a1 := Nat.dvd_trans (⟨4480, by omega⟩ : 3 ∣ 13440) h13440_dvd
  have h11_dvd : 11 ∣ a1 :=
    smooth_divisor_cover_sieve hp hr_prime hr_ge40320 hr_cop hk_ge11 ha1_3 h3kr h3_dvd_a1 h9p_ge hnot_sm
      isPrime_11 (by decide) (by decide) (dvd_of_list_11 h13440_dvd) (fun x hx1 hx11 => cover_11_fin ⟨x, hx11⟩ hx1)
  have h147840_dvd : 147840 ∣ a1 := dvd_147840 h13440_dvd h11_dvd
  have h13_dvd : 13 ∣ a1 :=
    smooth_divisor_cover_sieve hp hr_prime hr_ge40320 hr_cop hk_ge11 ha1_3 h3kr h3_dvd_a1 h9p_ge hnot_sm
      isPrime_13 (by decide) (by decide) (dvd_of_list_13 h147840_dvd) (fun x hx1 hx13 => cover_13_fin ⟨x, hx13⟩ hx1)
  have h1921920_dvd : 1921920 ∣ a1 := dvd_1921920 h147840_dvd h13_dvd
  have h17_dvd : 17 ∣ a1 :=
    smooth_divisor_cover_sieve hp hr_prime hr_ge40320 hr_cop hk_ge11 ha1_3 h3kr h3_dvd_a1 h9p_ge hnot_sm
      isPrime_17 (by decide) (by decide) (dvd_of_list_17 h1921920_dvd) (fun x hx1 hx17 => cover_17_fin ⟨x, hx17⟩ hx1)
  have h32672640_dvd : 32672640 ∣ a1 := dvd_32672640_of_factors h13440_dvd h11_dvd h13_dvd h17_dvd
  have kill_M : ∀ M, M = 3 * k + 1 → M ≤ 50 → M ∣ a1 → False :=
    fun M hMeq hM50 hMdvd =>
      kill_M_three_mul_prime hp hp_ge439040 hr1 hru hr_ge40320 hr_cop hk_ge11 ha1_pos ha1_3 h3kr hnot_in hmin hMeq hM50 hMdvd
  have hk_ne11 : k ≠ 11 := fun hk11 => kill_M 34 (by rw [hk11]) (by decide) (dvd_34_of_factors h13440_dvd h17_dvd)
  have hk_ne13 : k ≠ 13 := fun hk13 => kill_M 40 (by rw [hk13]) (by decide) (dvd_40_of_factors h13440_dvd)
  have hk_ge15 : 15 ≤ k := k_ge15_of_odd_ne hk_ge11 hk_odd hk_ne11 hk_ne13
  have ha1_ge : 32672640 ≤ a1 := Nat.le_of_dvd ha1_pos h32672640_dvd
  have hr_ge : 98017920 ≤ r := by
    rw [← mul_3_32672640]; exact Nat.le_trans (Nat.mul_le_mul_left 3 ha1_ge) ha1_3
  have h134_le : 134 ≤ 9 * k - 1 := Nat.sub_le_sub_right (Nat.mul_le_mul_left 9 hk_ge15) 1
  have hp_ge : 1459377920 ≤ p := le_1459377920_of_mul p (Nat.le_trans (Nat.mul_le_mul h134_le hr_ge) h9p_ge)
  exact ⟨hr_ge, hp_ge, k, a1, hk_ge15, hk_odd, h32672640_dvd, ha1_pos, ha1_3, h3kr⟩

/-- **Theorem 80 (Billion-Scale Algebraic Resolution for `u = 3 * p`, `5 ≤ p < 1,459,377,920`)**:
For EVERY prime `5 ≤ p < 1,459,377,920` (over 72 MILLION squarefree composite moduli `u = 3 * p`),
`InCleanClosure (3 * p) = (ℤ/3pℤ)ˣ` — proved purely algebraically with zero brute-force computation! -/
theorem inCleanClosure_full_of_three_mul_prime_lt_billion {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hp_lt : p < 1459377920) :
    ∀ a, 1 ≤ a → a < 3 * p → Nat.gcd a (3 * p) = 1 → InCleanClosure (3 * p) a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hru hr_cop
    apply Classical.byContradiction
    intro hnot_in
    have hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (3 * p) = 1 → InCleanClosure (3 * p) x :=
      fun x hx1 hxr hxcop => ih x hxr hx1 (Nat.lt_trans hxr hru) hxcop
    have hobs := inCleanClosure_three_mul_prime_smooth_cascade hp hp5 hr1 hru hr_cop hnot_in hmin
    have : 1459377920 ≤ p := hobs.2.1
    omega

end OeisA380328
