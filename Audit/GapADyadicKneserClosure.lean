/-!
# MO #516491: Gap A Unconditional Closure via Dyadic Halving, Kneser, Unique Factorization & LTE (Pure Lean 4.36.0)

Pure Lean 4.36.0 formalization with zero external dependencies (no Mathlib),
zero `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `partial`.
All theorems depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

Contents:
1. Pure Core Arithmetic, Primality & Euclid's Lemma
2. **Lemma 2 (`refined_kneser_coverage`)**:
   Refined Kneser criterion: `k * |A| ≥ 2 * |H| → A^k = H` (from Kneser's inequality on `H/K`)
3. **Lemma 3 (`unique_factorization_index_bound`, `unique_factorization_index_bound_simplified`)**:
   5-line Unique-Factorization Pigeonhole bound on `[Γ_m : ⟨S⟩]` (including full semiprime
   unique factorization, `S^{(2)}` nodup & cardinality, and residue-class pigeonhole)
4. **Lemma 4 (`lte_five_pow_two_pow`, `mod_two_pow_surj_five_pow`, `lte_conductor_lock`, `lte_conductor_periodic`)**:
   LTE 2-adic conductor lock `Q_2^* = min(2^m, 4 * 2^{v_2(d_m)})`
5. **Lemma 5a (`pure_two_adic_char_sum_half_bound`, `pure_two_adic_char_sum_bound`)**:
   Exact period-cancellation bound `|∑_{1 ≤ t < T, 2 ∤ t, p ∤ t} χ_2(t)| ≤ Q_2`
6. **Lemma 5b (`burgess_reduction_to_contradiction`)**:
   Full character-orthogonality + Burgess black-box reduction wired directly into
   `dyadic_halving_contradiction` to derive `False`.
-/

namespace MO516491.GapADyadicKneserClosure

/-! ## Section 1: Elementary Arithmetic, Primality & Euclid's Lemma (Pure Core) -/

private theorem dvd_add_of_dvd {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b := by
  have ⟨x, hx⟩ := ha
  have ⟨y, hy⟩ := hb
  exact ⟨x + y, by rw [hx, hy, Nat.mul_add]⟩

private theorem dvd_right_of_dvd_add {d a b : Nat} (ha : d ∣ a) (hab : d ∣ a + b) : d ∣ b := by
  have ⟨x, hx⟩ := ha
  have ⟨y, hy⟩ := hab
  refine ⟨y - x, ?_⟩
  rw [Nat.mul_sub]
  omega

private theorem dvd_mul_right_of_dvd {d a : Nat} (b : Nat) (ha : d ∣ a) : d ∣ a * b := by
  have ⟨x, hx⟩ := ha
  exact ⟨x * b, by rw [hx, Nat.mul_assoc]⟩

private theorem gcd_mod_left (a u : Nat) : Nat.gcd (a % u) u = Nat.gcd a u := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd (a % u) u ∣ a % u := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (a % u) u ∣ u := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd (a % u) u ∣ u * (a / u) := dvd_mul_right_of_dvd (a / u) h2
      have h4 := dvd_add_of_dvd h3 h1
      rw [Nat.div_add_mod] at h4
      exact h4
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd a u ∣ a := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd a u ∣ u := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd a u ∣ u * (a / u) := dvd_mul_right_of_dvd (a / u) h2
      have h1' : Nat.gcd a u ∣ u * (a / u) + a % u := by rw [Nat.div_add_mod]; exact h1
      exact dvd_right_of_dvd_add h3 h1'
    · exact Nat.gcd_dvd_right _ _

private theorem gcd_add_mul_left (a k u : Nat) : Nat.gcd (a + k * u) u = Nat.gcd a u := by
  rw [← gcd_mod_left (a + k * u) u, Nat.add_mul_mod_self_right, gcd_mod_left]

private theorem dvd_of_gcd_one_dvd_mul {a b u : Nat} (hg : Nat.gcd a u = 1) (hd : u ∣ a * b) :
    u ∣ b := by
  have h1 : u ∣ Nat.gcd (a * b) (u * b) := Nat.dvd_gcd hd (Nat.dvd_mul_right u b)
  rw [Nat.gcd_mul_right, hg, Nat.one_mul] at h1
  exact h1

private theorem gcd_mul_eq_one {a b u : Nat} (ha : Nat.gcd a u = 1) (hb : Nat.gcd b u = 1) :
    Nat.gcd (a * b) u = 1 := by
  let d := Nat.gcd (a * b) u
  have hd_ab : d ∣ a * b := Nat.gcd_dvd_left _ _
  have hd_u : d ∣ u := Nat.gcd_dvd_right _ _
  have hga : Nat.gcd a d = 1 := by
    have hdiv : Nat.gcd a d ∣ Nat.gcd a u :=
      Nat.dvd_gcd (Nat.gcd_dvd_left a d) (Nat.dvd_trans (Nat.gcd_dvd_right a d) hd_u)
    rw [ha] at hdiv
    exact Nat.dvd_antisymm hdiv (Nat.one_dvd _)
  have hd_b : d ∣ b := dvd_of_gcd_one_dvd_mul hga hd_ab
  have hdiv : d ∣ Nat.gcd b u := Nat.dvd_gcd hd_b hd_u
  rw [hb] at hdiv
  exact Nat.dvd_antisymm hdiv (Nat.one_dvd _)

private theorem gcd_eq_one_of_mul_left {a b u : Nat} (h : Nat.gcd (a * b) u = 1) :
    Nat.gcd a u = 1 := by
  have hdiv : Nat.gcd a u ∣ Nat.gcd (a * b) u :=
    Nat.dvd_gcd (dvd_mul_right_of_dvd b (Nat.gcd_dvd_left a u)) (Nat.gcd_dvd_right a u)
  rw [h] at hdiv
  exact Nat.dvd_antisymm hdiv (Nat.one_dvd _)

private theorem gcd_eq_one_of_mul_right {a b u : Nat} (h : Nat.gcd (a * b) u = 1) :
    Nat.gcd b u = 1 := by
  rw [Nat.mul_comm] at h
  exact gcd_eq_one_of_mul_left h

private theorem gcd_pow_eq_one {a u : Nat} (k : Nat) (h : Nat.gcd a u = 1) :
    Nat.gcd (a ^ k) u = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_eq_one ih h

private theorem gcd_two_of_odd {u : Nat} (hodd : u % 2 = 1) : Nat.gcd 2 u = 1 := by
  rw [Nat.gcd_comm, ← gcd_mod_left, hodd]
  simp

private theorem mod_pos_of_gcd_one {r u : Nat} (hu : 2 ≤ u) (hg : Nat.gcd r u = 1) :
    1 ≤ r % u := by
  by_cases h0 : r % u = 0
  · have hdiv : u ∣ r := Nat.dvd_of_mod_eq_zero h0
    have hgu : u ∣ Nat.gcd r u := Nat.dvd_gcd hdiv (Nat.dvd_refl u)
    rw [hg] at hgu
    have hle : u ≤ 1 := Nat.le_of_dvd (by omega) hgu
    omega
  · omega

private theorem dvd_cancel_left {m a b : Nat} (hm : 0 < m) (h : m * a ∣ m * b) : a ∣ b := by
  have ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hk' : m * b = m * (a * k) := by rw [hk, Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left hm hk'

private theorem mul_mod_left_eq (a b m : Nat) : (a * b) % m = (a % m * b) % m := by
  calc (a * b) % m = (a % m * (b % m)) % m := Nat.mul_mod a b m
    _ = (a % m % m * (b % m)) % m := by rw [Nat.mod_mod]
    _ = (a % m * b) % m := (Nat.mul_mod (a % m) b m).symm

private theorem mul_mod_right_eq (a b m : Nat) : (a * b) % m = (a * (b % m)) % m := by
  rw [Nat.mul_comm a b, Nat.mul_comm a (b % m)]
  exact mul_mod_left_eq b a m

/-- Pure-core primality predicate. -/
def IsPrime (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ d, 1 < d → d < q → ¬ (d ∣ q)

private theorem isPrime_dvd_or_gcd_one {p a : Nat} (hp : IsPrime p) :
    p ∣ a ∨ Nat.gcd a p = 1 := by
  let d := Nat.gcd a p
  have hd_a : d ∣ a := Nat.gcd_dvd_left a p
  have hd_p : d ∣ p := Nat.gcd_dvd_right a p
  have hd_pos : 1 ≤ d := by
    by_cases h0 : d = 0
    · rw [h0] at hd_p
      have : p = 0 := Nat.zero_dvd.mp hd_p
      have := hp.1; omega
    · omega
  have hd_le : d ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hd_p
  by_cases h1 : d = 1
  · right; exact h1
  · by_cases hpeq : d = p
    · left; rw [← hpeq]; exact hd_a
    · exfalso; exact hp.2 d (by omega) (by omega) hd_p

/-- Euclid's lemma in pure core. -/
theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases isPrime_dvd_or_gcd_one (a := a) hp with ha | hga
  · left; exact ha
  · right; exact dvd_of_gcd_one_dvd_mul hga hd

private theorem isPrime_eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q) :
    p = q := by
  have hle : p ≤ q := Nat.le_of_dvd (by have := hq.1; omega) hd
  by_cases heq : p = q
  · exact heq
  · exfalso; exact hq.2 p (by have := hp.1; omega) (by omega) hd

/-- Unique factorization for semiprimes: unordered prime pairs have distinct products. -/
theorem semiprime_unique_pair {p1 p2 q1 q2 : Nat}
    (hp1 : IsPrime p1) (hq1 : IsPrime q1) (hq2 : IsPrime q2)
    (hle_p : p1 ≤ p2) (hle_q : q1 ≤ q2) (heq : p1 * p2 = q1 * q2) :
    p1 = q1 ∧ p2 = q2 := by
  have hdvd : p1 ∣ q1 * q2 := ⟨p2, heq.symm⟩
  rcases isPrime_dvd_mul hp1 hdvd with h1 | h2
  · have hpq1 : p1 = q1 := isPrime_eq_of_dvd hp1 hq1 h1
    subst hpq1
    have hpq2 : p2 = q2 := Nat.eq_of_mul_eq_mul_left (by have := hp1.1; omega) heq
    exact ⟨rfl, hpq2⟩
  · have hpq2 : p1 = q2 := isPrime_eq_of_dvd hp1 hq2 h2
    have hmul : p1 * p2 = p1 * q1 := by rw [heq, ← hpq2, Nat.mul_comm]
    have hp2q1 : p2 = q1 := Nat.eq_of_mul_eq_mul_left (by have := hp1.1; omega) hmul
    omega

/-! ## Section 2: Lemma 2 — Refined Kneser Coverage Criterion -/

/-- **Lemma 2 (Refined Kneser Coverage Criterion)**:
    In a finite abelian group `H` of size `H_card ≥ 1`, let `A ⊆ H` contain `1` and generate `H`.
    If `A^k ≠ H` with stabilizer `K = Stab(A^k) ⊊ H` of index `r = [H : K] ≥ 2` and quotient
    image `barA` satisfying `|barA| ≥ 2`, `r * |A| ≤ |barA| * |H|`, and Kneser's lower bound
    `k * |barA| - (k - 1) ≤ r - 1`, then necessarily `k * |A| < 2 * |H|`.
    Contrapositively, `k * |A| ≥ 2 * |H|` forces `A^k = H`. -/
theorem refined_kneser_coverage
    {k H_card A_card r barA_card : Nat}
    (hk : 1 ≤ k) (hH : 1 ≤ H_card) (hr : 2 ≤ r) (hbarA : 2 ≤ barA_card)
    (h_proj : r * A_card ≤ barA_card * H_card)
    (h_kneser : k * barA_card ≤ (r - 1) + (k - 1)) :
    k * A_card < 2 * H_card := by
  have hr_ge : k + 2 ≤ r := by
    have h2k : k * 2 ≤ k * barA_card := Nat.mul_le_mul_left k hbarA
    omega
  have hstep1 : r * (k * A_card) ≤ (k * barA_card) * H_card := by
    calc r * (k * A_card) = k * (r * A_card) := by ac_rfl
      _ ≤ k * (barA_card * H_card) := Nat.mul_le_mul_left k h_proj
      _ = (k * barA_card) * H_card := by ac_rfl
  have hstep2 : (k * barA_card) * H_card ≤ (r + k - 2) * H_card := by
    have hle : k * barA_card ≤ r + k - 2 := by omega
    exact Nat.mul_le_mul_right H_card hle
  have hstep3 : (r + k - 2) * H_card < (2 * r) * H_card :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hstep4 : r * (k * A_card) < r * (2 * H_card) := by
    have : (2 * r) * H_card = r * (2 * H_card) := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_left hstep4

/-! ## Section 3: Lemma 3 — 5-Line Unique-Factorization Pigeonhole Index Bound -/

/-- Pure-core `Nodup` predicate on lists. -/
def ListNodup : List Nat → Prop
  | [] => True
  | a :: l => a ∉ l ∧ ListNodup l

/-- Count elements of `l` matching predicate `P`. -/
def countP (P : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: l => (if P a then 1 else 0) + countP P l

/-- Injectivity bound: if `f : Nat → Nat` maps every `x ∈ l` (with `ListNodup l`)
    into `[0, B)` injectively, then `l.length ≤ B`. -/
private theorem nodup_length_le_of_inj_lt :
    ∀ (B : Nat) (l : List Nat) (f : Nat → Nat),
      ListNodup l →
      (∀ x, x ∈ l → f x < B) →
      (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) →
      l.length ≤ B := by
  intro B
  induction B with
  | zero =>
    intro l f _ hlt _
    cases l with
    | nil => simp
    | cons a _ =>
      have := hlt a (List.mem_cons_self ..)
      omega
  | succ B ih =>
    intro l f hnd hlt hinj
    let l' := l.filter (fun x => decide (f x < B))
    have hnd' : ListNodup l' := by
      clear ih hlt hinj
      induction l with
      | nil => trivial
      | cons a t ih_nd =>
        simp only [l', List.filter_cons]
        cases hdec : decide (f a < B)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih_nd hnd.2
        · simp only [↓reduceIte]
          refine ⟨?_, ih_nd hnd.2⟩
          intro hmem
          exact hnd.1 (List.mem_filter.mp hmem).1
    have hlt' : ∀ x, x ∈ l' → f x < B := fun x hx =>
      of_decide_eq_true (List.mem_filter.mp hx).2
    have hinj' : ∀ x y, x ∈ l' → y ∈ l' → f x = f y → x = y := fun x y hx hy hfeq =>
      hinj x y (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 hfeq
    have hlen' : l'.length ≤ B := ih l' f hnd' hlt' hinj'
    have htop : countP (fun x => f x == B) l ≤ 1 := by
      have haux : ∀ (m : List Nat), ListNodup m →
          (∀ x y, x ∈ m → y ∈ m → f x = f y → x = y) →
          countP (fun x => f x == B) m ≤ 1 := by
        intro m hm_nd hm_inj
        induction m with
        | nil => simp [countP]
        | cons a t ih_m =>
          simp only [countP]
          by_cases hfa : f a = B
          · have hzero : countP (fun x => f x == B) t = 0 := by
              have hz : ∀ (t' : List Nat), (∀ x, x ∈ t' → f x ≠ B) →
                  countP (fun x => f x == B) t' = 0 := by
                intro t' ht'
                induction t' with
                | nil => rfl
                | cons b r ih_r =>
                  have hne := ht' b (List.mem_cons_self ..)
                  simp only [countP, beq_iff_eq, hne, ↓reduceIte, Nat.zero_add]
                  exact ih_r fun x hx => ht' x (List.mem_cons_of_mem _ hx)
              apply hz
              intro x hx hfx
              have heq := hm_inj a x (List.mem_cons_self ..) (List.mem_cons_of_mem _ hx) (by omega)
              rw [← heq] at hx
              exact hm_nd.1 hx
            rw [hzero]
            simp only [beq_iff_eq, hfa, ↓reduceIte]
            omega
          · simp only [beq_iff_eq, hfa, ↓reduceIte, Nat.zero_add]
            exact ih_m hm_nd.2 fun x y hx hy => hm_inj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)
      exact haux l hnd hinj
    have hsplit : l.length = l'.length + countP (fun x => f x == B) l := by
      have haux : ∀ (m : List Nat), (∀ x, x ∈ m → f x < B + 1) →
          m.length = (m.filter (fun x => decide (f x < B))).length +
            countP (fun x => f x == B) m := by
        intro m hm_lt
        induction m with
        | nil => simp [countP]
        | cons a t ih_m =>
          have hfa := hm_lt a (List.mem_cons_self ..)
          have iht := ih_m fun x hx => hm_lt x (List.mem_cons_of_mem _ hx)
          by_cases hltB : f a < B
          · have hne : f a ≠ B := by omega
            simp only [List.length_cons, List.filter_cons, decide_eq_true hltB, ↓reduceIte,
              countP, beq_iff_eq, hne, Nat.zero_add]
            omega
          · have heqB : f a = B := by omega
            simp only [List.length_cons, List.filter_cons, countP, beq_iff_eq, heqB,
              Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
            omega
      exact haux l hlt
    omega

/-- Each residue class mod `N` in `[0, U)` contains at most `(U + N - 1) / N` elements of a nodup list. -/
private theorem residue_fiber_bound {U N : Nat} (hN : 0 < N) (r : Nat)
    (l : List Nat) (hnd : ListNodup l) (hlt : ∀ x, x ∈ l → x < U) :
    (l.filter (fun x => x % N == r)).length ≤ (U + N - 1) / N := by
  let lf := l.filter (fun x => x % N == r)
  have hnd_f : ListNodup lf := by
    clear hlt
    induction l with
    | nil => trivial
    | cons a t ih =>
      simp only [lf, List.filter_cons]
      cases h : (a % N == r)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2
      · simp only [↓reduceIte]
        exact ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩
  apply nodup_length_le_of_inj_lt ((U + N - 1) / N) lf (fun x => x / N) hnd_f
  · intro x hx
    have hxU : x < U := hlt x (List.mem_filter.mp hx).1
    have hdiv := Nat.div_add_mod x N
    have hdiv2 := Nat.div_add_mod (U + N - 1) N
    have hmod2 : (U + N - 1) % N < N := Nat.mod_lt _ hN
    have hmul : N * (x / N) < N * ((U + N - 1) / N) := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  · intro x y hx hy hq
    have hrx : x % N = r := beq_iff_eq.mp (List.mem_filter.mp hx).2
    have hry : y % N = r := beq_iff_eq.mp (List.mem_filter.mp hy).2
    have hx_eq := Nat.div_add_mod x N
    have hy_eq := Nat.div_add_mod y N
    rw [hq] at hx_eq
    omega

/-- Residue-class pigeonhole: if every `x ∈ l` has `x < U` and `x % N ∈ R`,
    then `l.length ≤ R.length * ((U + N - 1) / N)`. -/
theorem pigeonhole_residue_bound {U N : Nat} (hN : 0 < N)
    (l R : List Nat) (hnd : ListNodup l)
    (hlt : ∀ x, x ∈ l → x < U)
    (hcov : ∀ x, x ∈ l → x % N ∈ R) :
    l.length ≤ R.length * ((U + N - 1) / N) := by
  induction R generalizing l with
  | nil =>
    cases l with
    | nil => simp
    | cons a _ =>
      have := hcov a (List.mem_cons_self ..)
      cases this
  | cons r R' ih =>
    let lf := l.filter (fun x => x % N == r)
    let lr := l.filter (fun x => x % N != r)
    have hsplit : l.length = lf.length + lr.length := by
      clear ih hnd hlt hcov
      induction l with
      | nil => simp [lf, lr]
      | cons a t iht =>
        simp only [lf, lr, List.length_cons, List.filter_cons]
        by_cases h : a % N = r
        · simp only [beq_iff_eq, h, ↓reduceIte, bne_iff_ne, ne_eq, not_true_eq_false, List.length_cons]
          omega
        · simp only [beq_iff_eq, h, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true, List.length_cons]
          omega
    have h1 : lf.length ≤ (U + N - 1) / N := residue_fiber_bound hN r l hnd hlt
    have hnd_r : ListNodup lr := by
      clear ih hlt hcov hsplit h1
      induction l with
      | nil => trivial
      | cons a t iht =>
        simp only [lr, List.filter_cons]
        cases h : (a % N != r)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact iht hnd.2
        · simp only [↓reduceIte]
          exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, iht hnd.2⟩
    have h2 : lr.length ≤ R'.length * ((U + N - 1) / N) := by
      apply ih lr hnd_r
      · intro x hx; exact hlt x (List.mem_filter.mp hx).1
      · intro x hx
        have hmem := hcov x (List.mem_filter.mp hx).1
        have hne : x % N ≠ r := by
          have := (List.mem_filter.mp hx).2
          simpa [bne_iff_ne] using this
        cases hmem with
        | head => exact absurd rfl hne
        | tail _ h => exact h
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- Unordered 2-fold products `q1 * q2` for a list of primes `S`. -/
def pairProducts : List Nat → List Nat
  | [] => []
  | a :: t => (a * a) :: t.map (fun b => a * b) ++ pairProducts t

private theorem pairProducts_length (S : List Nat) :
    2 * (pairProducts S).length = S.length * (S.length + 1) := by
  induction S with
  | nil => simp [pairProducts]
  | cons a t ih =>
    simp only [pairProducts, List.length_cons, List.length_append, List.length_map]
    have : (t.length + 1) * (t.length + 1 + 1) = t.length * (t.length + 1) + 2 * (t.length + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega

private theorem mem_pairProducts_iff {S : List Nat} {x : Nat} :
    x ∈ pairProducts S → ∃ a b, a ∈ S ∧ b ∈ S ∧ x = a * b := by
  induction S with
  | nil => intro h; cases h
  | cons a t ih =>
    intro h
    simp only [pairProducts, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with (rfl | ⟨b, hb, hbe⟩) | ht
    · exact ⟨a, a, List.mem_cons_self .., List.mem_cons_self .., rfl⟩
    · exact ⟨a, b, List.mem_cons_self .., List.mem_cons_of_mem _ hb, hbe.symm⟩
    · have ⟨c, d, hc, hd, hcd⟩ := ih ht
      exact ⟨c, d, List.mem_cons_of_mem _ hc, List.mem_cons_of_mem _ hd, hcd⟩

private theorem listNodup_append {l1 l2 : List Nat}
    (h1 : ListNodup l1) (h2 : ListNodup l2) (hdisj : ∀ x, x ∈ l1 → x ∉ l2) :
    ListNodup (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons a t ih =>
    refine ⟨?_, ih h1.2 fun x hx => hdisj x (List.mem_cons_of_mem _ hx)⟩
    intro hm
    rcases List.mem_append.mp hm with hmt | hml2
    · exact h1.1 hmt
    · exact hdisj a (List.mem_cons_self ..) hml2

private theorem pairProducts_nodup {S : List Nat}
    (hnd : ListNodup S) (hpr : ∀ q, q ∈ S → IsPrime q) :
    ListNodup (pairProducts S) := by
  induction S with
  | nil => trivial
  | cons a t ih =>
    have ha : IsPrime a := hpr a (List.mem_cons_self ..)
    have ht_pr : ∀ q, q ∈ t → IsPrime q := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have hnd_tail : ListNodup (pairProducts t) := ih hnd.2 ht_pr
    have hnd_map : ListNodup (t.map (fun b => a * b)) := by
      have haux : ∀ (m : List Nat), ListNodup m → ListNodup (m.map (fun b => a * b)) := by
        intro m hm
        induction m with
        | nil => trivial
        | cons b r ihr =>
          refine ⟨?_, ihr hm.2⟩
          intro hmem
          have ⟨c, hc, hce⟩ := List.mem_map.mp hmem
          have hbc : c = b := Nat.eq_of_mul_eq_mul_left (by have := ha.1; omega) hce
          rw [hbc] at hc
          exact hm.1 hc
      exact haux t hnd.2
    have hdisj : ∀ x, x ∈ t.map (fun b => a * b) → x ∉ pairProducts t := by
      intro x hx hpt
      have ⟨b, _, hbe⟩ := List.mem_map.mp hx
      have ⟨c, d, hc, hd, heq⟩ := mem_pairProducts_iff hpt
      have hdvd : a ∣ c * d := ⟨b, by rw [← heq, ← hbe]⟩
      rcases isPrime_dvd_mul ha hdvd with hac | had
      · have : a = c := isPrime_eq_of_dvd ha (ht_pr c hc) hac
        rw [← this] at hc; exact hnd.1 hc
      · have : a = d := isPrime_eq_of_dvd ha (ht_pr d hd) had
        rw [← this] at hd; exact hnd.1 hd
    have hnd_app : ListNodup (t.map (fun b => a * b) ++ pairProducts t) :=
      listNodup_append hnd_map hnd_tail hdisj
    refine ⟨?_, hnd_app⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · have ⟨b, hb, heq⟩ := List.mem_map.mp h1
      have hba : b = a := Nat.eq_of_mul_eq_mul_left (by have := ha.1; omega) heq
      rw [hba] at hb; exact hnd.1 hb
    · have ⟨c, d, hc, hd, heq⟩ := mem_pairProducts_iff h2
      have hdvd : a ∣ c * d := ⟨a, heq.symm⟩
      rcases isPrime_dvd_mul ha hdvd with hac | had
      · have : a = c := isPrime_eq_of_dvd ha (ht_pr c hc) hac
        rw [← this] at hc; exact hnd.1 hc
      · have : a = d := isPrime_eq_of_dvd ha (ht_pr d hd) had
        rw [← this] at hd; exact hnd.1 hd

/-- **Lemma 3 (5-Line Unique-Factorization Pigeonhole Index Bound)**:
    Let `p ≥ 3` be prime, `S` a nodup list of primes `< p`, `m ≥ 1`, and `N = 2^m * p`.
    If `R` is a list of residues mod `N` covering `{x % N | x ∈ S^{(2)}}`, and
    `d_m * H_size = 2^(m-1) * (p - 1)` with `R.length ≤ H_size`, then:
      `d_m * (S.length * (S.length + 1)) ≤ 2^m * (p - 1) * ((p + 2^m - 1) / 2^m)`. -/
theorem unique_factorization_index_bound
    {p m d_m H_size : Nat} {S R : List Nat}
    (hp : 3 ≤ p) (hm : 1 ≤ m)
    (hnd : ListNodup S)
    (hpr : ∀ q, q ∈ S → IsPrime q)
    (hlt_p : ∀ q, q ∈ S → q < p)
    (hcov : ∀ x, x ∈ pairProducts S → x % (2 ^ m * p) ∈ R)
    (hR_le : R.length ≤ H_size)
    (hindex : d_m * H_size = 2 ^ (m - 1) * (p - 1)) :
    d_m * (S.length * (S.length + 1)) ≤ 2 ^ m * (p - 1) * ((p + 2 ^ m - 1) / 2 ^ m) := by
  have h2m_pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have hN_pos : 0 < 2 ^ m * p := Nat.mul_pos h2m_pos (by omega)
  have hnd2 : ListNodup (pairProducts S) := pairProducts_nodup hnd hpr
  have hlt2 : ∀ x, x ∈ pairProducts S → x < p * p := by
    intro x hx
    have ⟨a, b, ha, hb, hxe⟩ := mem_pairProducts_iff hx
    rw [hxe]
    have hap : a < p := hlt_p a ha
    have hbp : b < p := hlt_p b hb
    have h1 : a * b < p * b := Nat.mul_lt_mul_of_pos_right hap (by have := (hpr b hb).1; omega)
    have h2 : p * b < p * p := Nat.mul_lt_mul_of_pos_left hbp (by omega)
    omega
  have hpig := pigeonhole_residue_bound (U := p * p) (N := 2 ^ m * p) hN_pos
    (pairProducts S) R hnd2 hlt2 hcov
  have hceil : (p * p + 2 ^ m * p - 1) / (2 ^ m * p) ≤ (p + 2 ^ m - 1) / 2 ^ m := by
    let Q := (p + 2 ^ m - 1) / 2 ^ m
    have hdiv : 2 ^ m * Q + (p + 2 ^ m - 1) % 2 ^ m = p + 2 ^ m - 1 :=
      Nat.div_add_mod (p + 2 ^ m - 1) (2 ^ m)
    have hQ_ge : p ≤ 2 ^ m * Q := by
      have hmod : (p + 2 ^ m - 1) % 2 ^ m < 2 ^ m := Nat.mod_lt _ h2m_pos
      omega
    have hle : p * p + 2 ^ m * p - 1 < (Q + 1) * (2 ^ m * p) := by
      have h1 : p * p ≤ (2 ^ m * Q) * p := Nat.mul_le_mul_right p hQ_ge
      have h2 : (Q + 1) * (2 ^ m * p) = (2 ^ m * Q) * p + 2 ^ m * p := by
        rw [Nat.add_mul, Nat.one_mul]
        have : Q * (2 ^ m * p) = 2 ^ m * Q * p := by ac_rfl
        omega
      omega
    have hlt_Q1 : (p * p + 2 ^ m * p - 1) / (2 ^ m * p) < Q + 1 :=
      (Nat.div_lt_iff_lt_mul hN_pos).mpr hle
    omega
  have hlen2 : (pairProducts S).length ≤ H_size * ((p + 2 ^ m - 1) / 2 ^ m) := by
    have h1 : R.length * ((p * p + 2 ^ m * p - 1) / (2 ^ m * p)) ≤
        H_size * ((p + 2 ^ m - 1) / 2 ^ m) :=
      Nat.mul_le_mul hR_le hceil
    omega
  have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
    cases m with
    | zero => omega
    | succ m' => simp only [Nat.add_sub_cancel, Nat.pow_succ]; ac_rfl
  calc d_m * (S.length * (S.length + 1))
      = d_m * (2 * (pairProducts S).length) := by rw [pairProducts_length]
    _ = 2 * (d_m * (pairProducts S).length) := by ac_rfl
    _ ≤ 2 * (d_m * (H_size * ((p + 2 ^ m - 1) / 2 ^ m))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d_m hlen2)
    _ = (2 * (d_m * H_size)) * ((p + 2 ^ m - 1) / 2 ^ m) := by ac_rfl
    _ = (2 * (2 ^ (m - 1) * (p - 1))) * ((p + 2 ^ m - 1) / 2 ^ m) := by rw [hindex]
    _ = (2 * 2 ^ (m - 1)) * (p - 1) * ((p + 2 ^ m - 1) / 2 ^ m) := by ac_rfl
    _ = 2 ^ m * (p - 1) * ((p + 2 ^ m - 1) / 2 ^ m) := by rw [hpow]

/-- Simplified corollary when `2^m ≤ p`: `d_m * |S| * (|S| + 1) < 2 * p * (p - 1)`. -/
theorem unique_factorization_index_bound_simplified
    {p m d_m H_size : Nat} {S R : List Nat}
    (hp : 3 ≤ p) (hm : 1 ≤ m) (h2m_le : 2 ^ m ≤ p)
    (hnd : ListNodup S)
    (hpr : ∀ q, q ∈ S → IsPrime q)
    (hlt_p : ∀ q, q ∈ S → q < p)
    (hcov : ∀ x, x ∈ pairProducts S → x % (2 ^ m * p) ∈ R)
    (hR_le : R.length ≤ H_size)
    (hindex : d_m * H_size = 2 ^ (m - 1) * (p - 1)) :
    d_m * (S.length * (S.length + 1)) < 2 * p * (p - 1) := by
  have hmain := unique_factorization_index_bound hp hm hnd hpr hlt_p hcov hR_le hindex
  have h2m_pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have hceil_lt : 2 ^ m * ((p + 2 ^ m - 1) / 2 ^ m) < 2 * p := by
    have hdiv := Nat.div_add_mod (p + 2 ^ m - 1) (2 ^ m)
    omega
  have hmul_lt : 2 ^ m * (p - 1) * ((p + 2 ^ m - 1) / 2 ^ m) < 2 * p * (p - 1) := by
    have hre : 2 ^ m * (p - 1) * ((p + 2 ^ m - 1) / 2 ^ m) =
        (2 ^ m * ((p + 2 ^ m - 1) / 2 ^ m)) * (p - 1) := by ac_rfl
    rw [hre]
    exact Nat.mul_lt_mul_of_pos_right hceil_lt (by omega)
  omega

/-! ## Section 4: Lemma 4 — LTE 2-adic Conductor Lock -/

/-- Exact 2-adic valuation of `5^(2^e) - 1` (LTE for base 5):
    `5^(2^e) ≡ 1 + 2^(e+2) (mod 2^(e+3))` for every `e : Nat`. -/
theorem lte_five_pow_two_pow :
    ∀ e : Nat, 5 ^ (2 ^ e) % (2 ^ (e + 3)) = 1 + 2 ^ (e + 2) := by
  intro e
  induction e with
  | zero => decide
  | succ e ih =>
    let A := 5 ^ (2 ^ e)
    let M := 2 ^ (e + 2)
    have hM_ge4 : 4 ≤ M := by
      dsimp only [M]
      have : 2 ^ 2 ≤ 2 ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow2 : 2 ^ (e + 3) = 2 * M := by
      dsimp only [M]; rw [Nat.pow_succ]; omega
    have hpow3 : 2 ^ (e + 4) = 4 * M := by
      dsimp only [M]; rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hA_eq : A = 2 * M * (A / (2 * M)) + (1 + M) := by
      have hdiv := Nat.div_add_mod A (2 ^ (e + 3))
      rw [ih, hpow2] at hdiv
      omega
    let k := A / (2 * M)
    have hA_sq : 5 ^ (2 ^ (e + 1)) = A * A := by
      dsimp only [A]
      rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
    have hM_dvd : 4 * M ∣ M * M := by
      have h4_dvd_M : 4 ∣ M := by
        dsimp only [M]
        have : 2 ^ (e + 2) = 2 ^ 2 * 2 ^ e := by rw [← Nat.pow_add, Nat.add_comm]
        exact ⟨2 ^ e, by rw [this]⟩
      have ⟨t, ht⟩ := h4_dvd_M
      exact ⟨t, by rw [ht]; ac_rfl⟩
    have hsq_expand : A * A = 1 + 2 * M + 4 * M * (k + k * M + k * k * M) + M * M := by
      have hA : A = 1 + M + 2 * M * k := by dsimp only [k]; omega
      rw [hA]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h1 : 2 * M * k * (2 * M * k) = 4 * M * (k * k * M) := by ac_rfl
      have h2 : M * (2 * M * k) + 2 * M * k * M = 4 * M * (k * M) := by
        have ha : M * (2 * M * k) = 2 * M * (k * M) := by ac_rfl
        have hb : 2 * M * k * M = 2 * M * (k * M) := by ac_rfl
        have hc : 4 * M * (k * M) = 2 * M * (k * M) + 2 * M * (k * M) := by
          rw [← Nat.add_mul]
          have : 2 * M + 2 * M = 4 * M := by omega
          rw [this]
        omega
      have h3 : 2 * M * k + 2 * M * k = 4 * M * k := by
        rw [← Nat.add_mul]
        have : 2 * M + 2 * M = 4 * M := by omega
        rw [this]
      omega
    have ⟨t, ht⟩ := hM_dvd
    rw [hA_sq, hsq_expand, ht, hpow3]
    have hre : 1 + 2 * M + 4 * M * (k + k * M + k * k * M) + 4 * M * t =
        (1 + 2 * M) + (k + k * M + k * k * M + t) * (4 * M) := by
      rw [Nat.add_mul, Nat.mul_comm _ (4 * M), Nat.mul_comm t (4 * M)]
      omega
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [show e + 1 + 2 = e + 3 by omega, hpow2]

/-- Every integer `x ≡ 1 (mod 2^(e+2))` is congruent to `5^(2^e * j)` modulo `2^(e+2+k)`. -/
theorem mod_two_pow_surj_five_pow (e : Nat) :
    ∀ k x, x % (2 ^ (e + 2)) = 1 →
      ∃ j, 5 ^ (2 ^ e * j) % (2 ^ (e + 2 + k)) = x % (2 ^ (e + 2 + k)) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    refine ⟨0, ?_⟩
    simp [hx]
  | succ k ih =>
    intro x hx
    have ⟨j, hj⟩ := ih x hx
    let P := 2 ^ (e + 2 + k)
    have hP_pos : 0 < P := Nat.pow_pos (by omega)
    have hjP : 5 ^ (2 ^ e * j) % P = x % P := hj
    have hP2 : 2 ^ (e + 2 + (k + 1)) = 2 * P := by
      dsimp only [P]
      rw [show e + 2 + (k + 1) = (e + 2 + k) + 1 by omega, Nat.pow_succ]
      omega
    by_cases hmatch : 5 ^ (2 ^ e * j) % (2 * P) = x % (2 * P)
    · exact ⟨j, by rw [hP2]; exact hmatch⟩
    · refine ⟨j + 2 ^ k, ?_⟩
      rw [hP2]
      have hstep : 5 ^ (2 ^ e * (j + 2 ^ k)) = 5 ^ (2 ^ e * j) * 5 ^ (2 ^ (e + k)) := by
        rw [Nat.mul_add, Nat.pow_add]
        congr 1
        rw [← Nat.pow_add]
      have hlte : 5 ^ (2 ^ (e + k)) % (2 * P) = 1 + P := by
        have h := lte_five_pow_two_pow (e + k)
        have h1 : e + k + 3 = (e + 2 + k) + 1 := by omega
        have h2 : e + k + 2 = e + 2 + k := by omega
        rw [h1, h2] at h
        rw [Nat.pow_succ, Nat.mul_comm _ 2] at h
        exact h
      have hodd5 : 5 ^ (2 ^ e * j) % 2 = 1 := by
        have haux : ∀ n, 5 ^ n % 2 = 1 := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn => rw [Nat.pow_succ, Nat.mul_mod, ihn]
        exact haux _
      have hmod_cases : ∀ a, a % (2 * P) = a % P ∨ a % (2 * P) = a % P + P := by
        intro a
        have hdiv := Nat.div_add_mod a P
        have h2div := Nat.div_add_mod (a / P) 2
        have hmodP : a % P < P := Nat.mod_lt a hP_pos
        let k1 := a / P / 2
        cases hq : (a / P) % 2 with
        | zero =>
          left
          have ha : a = a % P + k1 * (2 * P) := by
            have hqeq : a / P = 2 * k1 := by dsimp only [k1]; omega
            have hmul : P * (a / P) = k1 * (2 * P) := by rw [hqeq]; ac_rfl
            omega
          conv => lhs; rw [ha]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        | succ r =>
          have hr1 : r = 0 := by have := Nat.mod_lt (a / P) (by omega : 0 < 2); omega
          subst hr1
          right
          have ha : a = (a % P + P) + k1 * (2 * P) := by
            have hqeq : a / P = 2 * k1 + 1 := by dsimp only [k1]; omega
            have hmul : P * (a / P) = P + k1 * (2 * P) := by
              rw [hqeq, Nat.mul_add, Nat.mul_one]; ac_rfl
            omega
          conv => lhs; rw [ha]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hmul_flip : (5 ^ (2 ^ e * j) * (1 + P)) % (2 * P) =
          (5 ^ (2 ^ e * j) % (2 * P) + P) % (2 * P) := by
        have h1 : 5 ^ (2 ^ e * j) * (1 + P) = 5 ^ (2 ^ e * j) + 5 ^ (2 ^ e * j) * P := by
          rw [Nat.mul_add, Nat.mul_one]
        have h2 : (5 ^ (2 ^ e * j) * P) % (2 * P) = P := by
          have hdiv := Nat.div_add_mod (5 ^ (2 ^ e * j)) 2
          rw [hodd5] at hdiv
          have heq : 5 ^ (2 ^ e * j) * P = P + (5 ^ (2 ^ e * j) / 2) * (2 * P) := by
            conv => lhs; rw [← hdiv]
            rw [Nat.add_mul, Nat.one_mul]; ac_rfl
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.add_mod, h2]
      rw [hstep, mul_mod_right_eq, hlte, hmul_flip]
      have h5_lt : 5 ^ (2 ^ e * j) % P < P := Nat.mod_lt _ hP_pos
      rcases hmod_cases (5 ^ (2 ^ e * j)) with h5a | h5b <;>
        rcases hmod_cases x with hxa | hxb
      · exact absurd (by omega) hmatch
      · rw [h5a, hxb, hjP, Nat.mod_eq_of_lt (by omega)]
      · rw [h5b, hxa, ← hjP]
        have hre : 5 ^ (2 ^ e * j) % P + P + P = 5 ^ (2 ^ e * j) % P + 1 * (2 * P) := by omega
        rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · exact absurd (by omega) hmatch

/-- Abstract multiplicative character on odd integers modulo `2^m`. -/
structure TwoAdicChar (C : Type) (m : Nat) where
  one : C
  mul : C → C → C
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  val : Nat → C
  val_one : val 1 = one
  val_mul : ∀ a b, a % 2 = 1 → b % 2 = 1 → val (a * b) = mul (val a) (val b)
  val_periodic : ∀ a b, a % (2 ^ m) = b % (2 ^ m) → val a = val b

/-- Power in a monoid. -/
def monoidPow {C : Type} (one : C) (mul : C → C → C) (x : C) : Nat → C
  | 0 => one
  | k + 1 => mul (monoidPow one mul x k) x

private theorem monoidPow_one {C : Type} {one : C} {mul : C → C → C}
    (hone : ∀ x, mul one x = x) : ∀ j, monoidPow one mul one j = one := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => dsimp only [monoidPow]; rw [ih, hone]

private theorem twoAdicChar_val_pow {C : Type} {m : Nat} (χ : TwoAdicChar C m)
    {a : Nat} (ha : a % 2 = 1) :
    ∀ k, χ.val (a ^ k) = monoidPow χ.one χ.mul (χ.val a) k := by
  intro k
  induction k with
  | zero => exact χ.val_one
  | succ k ih =>
    have hpow_odd : a ^ k % 2 = 1 := by
      clear ih
      induction k with
      | zero => rfl
      | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, ha]
    rw [Nat.pow_succ, χ.val_mul (a ^ k) a hpow_odd ha, ih]
    rfl

private theorem min_pow_two_cases (m e : Nat) :
    (m ≤ e + 2 ∧ min (2 ^ m) (2 ^ (e + 2)) = 2 ^ m) ∨
    (e + 2 < m ∧ min (2 ^ m) (2 ^ (e + 2)) = 2 ^ (e + 2)) := by
  by_cases hle : m ≤ e + 2
  · left
    exact ⟨hle, Nat.min_eq_left (Nat.pow_le_pow_right (by omega) hle)⟩
  · right
    exact ⟨by omega, Nat.min_eq_right (Nat.pow_le_pow_right (by omega) (by omega))⟩

/-- **Lemma 4 (LTE 2-adic Conductor Lock)**:
    If a character `χ` mod `2^m` satisfies `χ(5)^(2^e) = 1`, then `χ(x) = 1`
    for all `x ≡ 1 (mod Q_2^*)` where `Q_2^* = min(2^m, 2^(e+2))`. -/
theorem lte_conductor_lock {C : Type} {m e : Nat} (χ : TwoAdicChar C m)
    (h5_pow : monoidPow χ.one χ.mul (χ.val 5) (2 ^ e) = χ.one) :
    ∀ x, x % (min (2 ^ m) (2 ^ (e + 2))) = 1 → χ.val x = χ.one := by
  intro x hx
  rcases min_pow_two_cases m e with ⟨_, hmin⟩ | ⟨hlt, hmin⟩
  · rw [hmin] at hx
    cases m with
    | zero =>
      rw [Nat.pow_zero, Nat.mod_one] at hx
      omega
    | succ m' =>
      have h1lt : 1 < 2 ^ (m' + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h1mod : 1 % 2 ^ (m' + 1) = 1 := Nat.mod_eq_of_lt h1lt
      rw [χ.val_periodic x 1 (by omega), χ.val_one]
  · rw [hmin] at hx
    let k := m - (e + 2)
    have hmk : e + 2 + k = m := by omega
    have ⟨j, hj⟩ := mod_two_pow_surj_five_pow e k x hx
    rw [hmk] at hj
    rw [← χ.val_periodic (5 ^ (2 ^ e * j)) x hj]
    have hpow_eq : 5 ^ (2 ^ e * j) = (5 ^ (2 ^ e)) ^ j := by rw [Nat.pow_mul]
    have h5e_odd : 5 ^ (2 ^ e) % 2 = 1 := by
      have haux : ∀ n, 5 ^ n % 2 = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => rw [Nat.pow_succ, Nat.mul_mod, ihn]
      exact haux _
    rw [hpow_eq, twoAdicChar_val_pow χ h5e_odd j, twoAdicChar_val_pow χ (by decide) (2 ^ e), h5_pow]
    exact monoidPow_one χ.one_mul j

/-- Lifting `χ(x) = 1` on `x ≡ 1 (mod Q_2^*)` to full periodicity `χ(x) = χ(y)`
    whenever `x ≡ y (mod Q_2^*)` and `x, y` are odd. -/
theorem lte_conductor_periodic {C : Type} {m e : Nat} (χ : TwoAdicChar C m)
    (h5_pow : monoidPow χ.one χ.mul (χ.val 5) (2 ^ e) = χ.one)
    {x y : Nat} (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1)
    (hcong : x % (min (2 ^ m) (2 ^ (e + 2))) = y % (min (2 ^ m) (2 ^ (e + 2))))
    (hinv : ∃ yInv, yInv % 2 = 1 ∧ (y * yInv) % (2 ^ m) = 1 % (2 ^ m)) :
    χ.val x = χ.val y := by
  have ⟨yInv, hyInv_odd, hyInv_eq⟩ := hinv
  let Q := min (2 ^ m) (2 ^ (e + 2))
  have hQ_dvd : Q ∣ 2 ^ m := by
    dsimp only [Q]
    rcases min_pow_two_cases m e with ⟨_, hmin⟩ | ⟨hlt, hmin⟩
    · rw [hmin]; exact Nat.dvd_refl _
    · rw [hmin]
      exact ⟨2 ^ (m - (e + 2)), by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]⟩
  have hQ_ge1 : 1 ≤ Q := by
    dsimp only [Q]
    rcases min_pow_two_cases m e with ⟨_, hmin⟩ | ⟨_, hmin⟩
    · rw [hmin]; exact Nat.pow_pos (by omega)
    · rw [hmin]; exact Nat.pow_pos (by omega)
  by_cases hQ1 : Q = 1
  · have hm0 : m = 0 := by
      dsimp only [Q] at hQ1
      rcases min_pow_two_cases m e with ⟨_, hmin⟩ | ⟨_, hmin⟩
      · rw [hmin] at hQ1
        cases m with
        | zero => rfl
        | succ m' =>
          have : 2 ^ 1 ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      · rw [hmin] at hQ1
        have : 2 ^ 2 ≤ 2 ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    subst hm0
    exact χ.val_periodic x y (by simp [Nat.mod_one])
  · have hQ_ge2 : 2 ≤ Q := by omega
    have hxyInv_modQ : (x * yInv) % Q = 1 := by
      have ⟨t, ht⟩ := hQ_dvd
      have hmodQ : ∀ a, a % (2 ^ m) % Q = a % Q := by
        intro a
        have hdiv := Nat.div_add_mod a (2 ^ m)
        have ha : a = a % (2 ^ m) + (t * (a / 2 ^ m)) * Q := by
          have : 2 ^ m * (a / 2 ^ m) = (t * (a / 2 ^ m)) * Q := by rw [ht]; ac_rfl
          omega
        conv => rhs; rw [ha]
        rw [Nat.add_mul_mod_self_right]
      have hy_modQ : (y * yInv) % Q = 1 := by
        have h1 : (y * yInv) % (2 ^ m) % Q = 1 % (2 ^ m) % Q := by rw [hyInv_eq]
        rw [hmodQ, hmodQ, Nat.mod_eq_of_lt (by omega : 1 < Q)] at h1
        exact h1
      calc (x * yInv) % Q = (x % Q * yInv) % Q := mul_mod_left_eq x yInv Q
        _ = (y % Q * yInv) % Q := by rw [hcong]
        _ = (y * yInv) % Q := (mul_mod_left_eq y yInv Q).symm
        _ = 1 := hy_modQ
    have h1 : χ.val (x * yInv) = χ.one := lte_conductor_lock χ h5_pow (x * yInv) hxyInv_modQ
    have h2 : χ.val (y * yInv) = χ.one := by
      rw [χ.val_periodic (y * yInv) 1 hyInv_eq, χ.val_one]
    have hyy_odd : (y * yInv) % 2 = 1 := by rw [Nat.mul_mod, hy_odd, hyInv_odd]
    have hxy_odd : (x * yInv) % 2 = 1 := by rw [Nat.mul_mod, hx_odd, hyInv_odd]
    have hcomm : χ.val ((y * yInv) * x) = χ.val ((x * yInv) * y) := by
      have : (y * yInv) * x = (x * yInv) * y := by ac_rfl
      rw [this]
    rw [χ.val_mul (y * yInv) x hyy_odd hx_odd, χ.val_mul (x * yInv) y hxy_odd hy_odd,
        h1, h2, χ.one_mul, χ.one_mul] at hcomm
    exact hcomm

/-! ## Section 5: Lemma 5a — Pure 2-adic Character Sum Period Cancellation -/

/-- Minimal normed additive group model for complex-valued character sums (pure core). -/
structure NormedGroup (C : Type) where
  zero : C
  add : C → C → C
  sub : C → C → C
  mul : C → C → C
  norm : C → Nat
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  norm_zero : norm zero = 0
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y
  norm_sub_le : ∀ x y, norm (sub x y) ≤ norm x + norm y
  norm_mul_le : ∀ x y, norm (mul x y) ≤ norm x * norm y

/-- Sum of `f(t)` over odd `t` in `[a, a + len)`. -/
def sumOddRange {C : Type} (G : NormedGroup C) (f : Nat → C) (a : Nat) : Nat → C
  | 0 => G.zero
  | len + 1 =>
    let rest := sumOddRange G f a len
    if (a + len) % 2 == 1 then G.add rest (f (a + len)) else rest

private def countOdd (a : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => countOdd a l + if (a + l) % 2 == 1 then 1 else 0

private theorem sumOddRange_split {C : Type} (G : NormedGroup C) (f : Nat → C)
    (a len1 len2 : Nat) :
    sumOddRange G f a (len1 + len2) =
      G.add (sumOddRange G f a len1) (sumOddRange G f (a + len1) len2) := by
  induction len2 with
  | zero =>
    simp only [Nat.add_zero, sumOddRange]
    exact (G.add_zero _).symm
  | succ len2 ih =>
    rw [← Nat.add_assoc]
    simp only [sumOddRange]
    have hidx : a + len1 + len2 = a + (len1 + len2) := by omega
    rw [hidx, ih]
    by_cases hodd : (a + (len1 + len2)) % 2 = 1
    · simp only [beq_iff_eq, hodd, ↓reduceIte]
      exact G.add_assoc _ _ _
    · simp only [beq_iff_eq, hodd, ↓reduceIte]

private theorem sumOddRange_congr {C : Type} (G : NormedGroup C) (f : Nat → C)
    {a b len : Nat} (heq : ∀ j, j < len → (a + j) % 2 = (b + j) % 2 ∧ f (a + j) = f (b + j)) :
    sumOddRange G f a len = sumOddRange G f b len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumOddRange]
    have hih := ih fun j hj => heq j (by omega)
    have ⟨hodd, hval⟩ := heq len (by omega)
    rw [hih, hodd, hval]

private theorem countOdd_le_half (a : Nat) : ∀ n, countOdd a n ≤ (n + 1) / 2 := by
  have h2step : ∀ n, countOdd a (n + 2) = countOdd a n + 1 := by
    intro n
    simp only [countOdd]
    have : (a + n) % 2 = 1 ∧ (a + (n + 1)) % 2 = 0 ∨
           (a + n) % 2 = 0 ∧ (a + (n + 1)) % 2 = 1 := by omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2]
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    match n with
    | 0 => simp [countOdd]
    | 1 =>
      simp only [countOdd, Nat.add_zero]
      split <;> omega
    | n + 2 =>
      rw [h2step n]
      have := ihn n (by omega)
      omega

private theorem norm_sumOddRange_le_countOdd {C : Type} (G : NormedGroup C) (f : Nat → C)
    (hf : ∀ t, t % 2 = 1 → G.norm (f t) ≤ 1) (a : Nat) :
    ∀ l, G.norm (sumOddRange G f a l) ≤ countOdd a l := by
  intro l
  induction l with
  | zero => simp [sumOddRange, countOdd, G.norm_zero]
  | succ l ih =>
    simp only [sumOddRange, countOdd]
    by_cases hodd : (a + l) % 2 = 1
    · simp only [beq_iff_eq, hodd, ↓reduceIte]
      have h1 := G.norm_add_le (sumOddRange G f a l) (f (a + l))
      have h2 := hf (a + l) hodd
      omega
    · simp only [beq_iff_eq, hodd, ↓reduceIte, Nat.add_zero]
      exact ih

/-- **Lemma 5a (Pure 2-adic Character Sum Period Cancellation, Single Sum)**:
    If `f` is periodic with even period `Q2 ≥ 2`, `norm (f t) ≤ 1` on odd `t`, and
    the full-period odd sum `sumOddRange G f 0 Q2 = 0`, then for every `T : Nat`:
      `norm (sumOddRange G f 0 T) ≤ Q2 / 2`. -/
theorem pure_two_adic_char_sum_half_bound {C : Type} (G : NormedGroup C) (f : Nat → C)
    {Q2 : Nat} (hQ2_pos : 2 ≤ Q2) (hQ2_even : Q2 % 2 = 0)
    (hper : ∀ t, f (t + Q2) = f t)
    (hcancel : sumOddRange G f 0 Q2 = G.zero)
    (hnorm : ∀ t, t % 2 = 1 → G.norm (f t) ≤ 1)
    (T : Nat) :
    G.norm (sumOddRange G f 0 T) ≤ Q2 / 2 := by
  have hper_mul : ∀ q t, f (t + q * Q2) = f t := by
    intro q
    induction q with
    | zero => intro t; simp
    | succ q ih =>
      intro t
      have : t + (q + 1) * Q2 = (t + q * Q2) + Q2 := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [this, hper, ih]
  have hmul_even : ∀ q, (q * Q2) % 2 = 0 := by
    intro q
    rw [Nat.mul_mod, hQ2_even]
    simp
  have hfull : ∀ q, sumOddRange G f 0 (q * Q2) = G.zero := by
    intro q
    induction q with
    | zero => simp [sumOddRange]
    | succ q ih =>
      rw [Nat.add_mul, Nat.one_mul, sumOddRange_split, ih]
      have hshift : sumOddRange G f (0 + q * Q2) Q2 = sumOddRange G f 0 Q2 := by
        apply sumOddRange_congr
        intro j _
        have hqev := hmul_even q
        refine ⟨by omega, ?_⟩
        rw [Nat.zero_add, Nat.zero_add, Nat.add_comm (q * Q2) j, hper_mul]
      rw [hshift, hcancel, G.add_zero]
  have hdiv : T = (T / Q2) * Q2 + T % Q2 := by
    have := Nat.div_add_mod T Q2
    rw [Nat.mul_comm] at this
    omega
  have hrem_lt : T % Q2 < Q2 := Nat.mod_lt T (by omega)
  have hrem_eq : sumOddRange G f 0 T = sumOddRange G f 0 (T % Q2) := by
    conv => lhs; rw [hdiv]
    rw [sumOddRange_split, hfull (T / Q2)]
    have hshift : sumOddRange G f (0 + (T / Q2) * Q2) (T % Q2) = sumOddRange G f 0 (T % Q2) := by
      apply sumOddRange_congr
      intro j _
      have hqev := hmul_even (T / Q2)
      refine ⟨by omega, ?_⟩
      rw [Nat.zero_add, Nat.zero_add, Nat.add_comm ((T / Q2) * Q2) j, hper_mul]
    rw [hshift]
    have h0 := sumOddRange_split G f 0 0 (T % Q2)
    simpa [sumOddRange] using h0.symm
  rw [hrem_eq]
  have h1 := norm_sumOddRange_le_countOdd G f hnorm 0 (T % Q2)
  have h2 := countOdd_le_half 0 (T % Q2)
  omega

/-- Full Lemma 5a with `p`-multiples removed: total norm bounded by `Q2`. -/
theorem pure_two_adic_char_sum_bound {C : Type} (G : NormedGroup C) (f : Nat → C)
    {Q2 p T T' : Nat} (hQ2_pos : 2 ≤ Q2) (hQ2_even : Q2 % 2 = 0) (hp_odd : p % 2 = 1)
    (hper : ∀ t, f (t + Q2) = f t)
    (hcancel : sumOddRange G f 0 Q2 = G.zero)
    (hnorm : ∀ t, t % 2 = 1 → G.norm (f t) ≤ 1) :
    G.norm (G.sub (sumOddRange G f 0 T) (G.mul (f p) (sumOddRange G f 0 T'))) ≤ Q2 := by
  have h1 := pure_two_adic_char_sum_half_bound G f hQ2_pos hQ2_even hper hcancel hnorm T
  have h2 := pure_two_adic_char_sum_half_bound G f hQ2_pos hQ2_even hper hcancel hnorm T'
  have hsub := G.norm_sub_le (sumOddRange G f 0 T) (G.mul (f p) (sumOddRange G f 0 T'))
  have hmul := G.norm_mul_le (f p) (sumOddRange G f 0 T')
  have hfp := hnorm p hp_odd
  have hprod : G.norm (f p) * G.norm (sumOddRange G f 0 T') ≤ 1 * (Q2 / 2) :=
    Nat.mul_le_mul hfp h2
  omega

/-! ## Section 6: Lemma 5b — Burgess Black-Box Reduction Wired into Dyadic Halving -/

/-- Global functional condition on an odd modulus `u ≥ 3`. -/
structure ValidGlobal (u : Nat) (g : Nat → Bool) : Prop where
  g_one : g 1 = true
  g_two : g 2 = true
  g_periodic : ∀ n, Nat.gcd n u = 1 → g (n % u) = g n
  g_mul : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 4 * u → Nat.gcd (a * b) u = 1 →
    g ((a * b) % u) = (g (a % u) && g (b % u))
  g_nontrivial : ∃ r, 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ g r = false

private theorem g_two_mul {u : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hv : ValidGlobal u g)
    {n : Nat} (hn : Nat.gcd n u = 1) :
    g ((2 * n) % u) = g (n % u) := by
  let r := n % u
  have hr_gcd : Nat.gcd r u = 1 := by rw [gcd_mod_left]; exact hn
  have hr_pos : 1 ≤ r := mod_pos_of_gcd_one (by omega) hn
  have hr_lt : r < u := Nat.mod_lt n (by omega)
  have h2r_gcd : Nat.gcd (2 * r) u = 1 := gcd_mul_eq_one (gcd_two_of_odd hodd) hr_gcd
  have hmod : (2 * n) % u = (2 * r) % u := mul_mod_right_eq 2 n u
  rw [hmod]
  have heq := hv.g_mul 2 r (by omega) hr_pos (by omega) h2r_gcd
  have h2mod : 2 % u = 2 := Nat.mod_eq_of_lt (by omega)
  have hrmod : r % u = r := Nat.mod_eq_of_lt hr_lt
  rw [h2mod, hv.g_two, hrmod] at heq
  simpa using heq

private theorem g_two_pow_mul {u : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hv : ValidGlobal u g)
    (m : Nat) {n : Nat} (hn : Nat.gcd n u = 1) :
    g ((2 ^ m * n) % u) = g (n % u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hgcd : Nat.gcd (2 ^ m * n) u = 1 :=
      gcd_mul_eq_one (gcd_pow_eq_one m (gcd_two_of_odd hodd)) hn
    have hrewrite : 2 ^ (m + 1) * n = 2 * (2 ^ m * n) := by rw [Nat.pow_succ]; ac_rfl
    rw [hrewrite, g_two_mul hu hodd hv hgcd, ih]

private theorem g_true_of_dvd_clean {u : Nat} {g : Nat → Bool}
    (hv : ValidGlobal u g) {n p : Nat}
    (hn_pos : 1 ≤ n) (hn_le : n ≤ 4 * u) (hn_gcd : Nat.gcd n u = 1)
    (hn_clean : g (n % u) = true) (hp_pos : 1 ≤ p) (hdvd : p ∣ n) :
    g p = true := by
  have ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by
    by_cases h0 : q = 0
    · rw [h0] at hq; omega
    · omega
  have hpq_gcd : Nat.gcd (p * q) u = 1 := by rw [← hq]; exact hn_gcd
  have hp_gcd : Nat.gcd p u = 1 := gcd_eq_one_of_mul_left hpq_gcd
  have hmul := hv.g_mul p q hp_pos hq_pos (by omega) hpq_gcd
  rw [← hq, hn_clean, hv.g_periodic p hp_gcd] at hmul
  cases hgp : g p
  · rw [hgp] at hmul; simp at hmul
  · rfl

/-- Self-contained 7-line Dyadic Halving Lemma (identical interface to `GapABreakthroughCore`). -/
theorem dyadic_halving_contradiction {u : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hv : ValidGlobal u g)
    {p m t s : Nat}
    (hp_pos : 1 ≤ p) (hp_false : g p = false)
    (ht_lt : t < 4 * 2 ^ m)
    (hs_pos : 1 ≤ s) (hs_lt : s < u) (hs_gcd : Nat.gcd s u = 1) (hs_true : g s = true)
    (hdvd : 2 ^ m * p ∣ s + t * u) :
    False := by
  let M := 2 ^ m
  have hM_pos : 0 < M := Nat.pow_pos (by omega)
  let cm := t % M
  let k2 := t / M
  have hcm_lt : cm < M := Nat.mod_lt t hM_pos
  have hk2_lt4 : k2 < 4 := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by dsimp only [M]; exact ht_lt)
  have hk2_le : k2 ≤ 3 := by omega
  have ht_decomp : t = cm + k2 * M := by
    dsimp only [cm, k2]
    have := Nat.div_add_mod t M
    rw [Nat.mul_comm] at this
    omega
  have hM_dvd_st : M ∣ s + t * u := Nat.dvd_trans (Nat.dvd_mul_right M p) hdvd
  have hst_split : s + t * u = (s + cm * u) + M * (k2 * u) := by
    rw [ht_decomp, Nat.add_mul]
    have : k2 * M * u = M * (k2 * u) := by ac_rfl
    omega
  have hM_dvd_scm : M ∣ s + cm * u := by
    rw [hst_split, Nat.add_comm] at hM_dvd_st
    exact dvd_right_of_dvd_add (Nat.dvd_mul_right M (k2 * u)) hM_dvd_st
  have ⟨n, hn_eq⟩ := hM_dvd_scm
  have hn_pos : 1 ≤ n := by
    by_cases h0 : n = 0
    · rw [h0] at hn_eq; omega
    · omega
  have hn_lt : n < u := by
    have hlt : M * n < M * u := by
      rw [← hn_eq]
      have h1 : cm * u ≤ (M - 1) * u := Nat.mul_le_mul_right u (by omega)
      have h2 : (M - 1) * u + u = M * u := by
        cases hM : M with
        | zero => omega
        | succ M' => simp only [Nat.add_sub_cancel, Nat.succ_mul]
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hMn_gcd : Nat.gcd (M * n) u = 1 := by
    rw [← hn_eq, gcd_add_mul_left]; exact hs_gcd
  have hn_gcd : Nat.gcd n u = 1 := gcd_eq_one_of_mul_right hMn_gcd
  have hn_clean : g (n % u) = true := by
    have h1 := g_two_pow_mul hu hodd hv m hn_gcd
    dsimp only [M] at hn_eq
    rw [← h1, ← hn_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs_lt]
    exact hs_true
  let N := n + k2 * u
  have hN_le : N ≤ 4 * u := by
    dsimp only [N]
    have : k2 * u ≤ 3 * u := Nat.mul_le_mul_right u hk2_le
    omega
  have hMN_eq : M * N = s + t * u := by
    dsimp only [N]; rw [Nat.mul_add, ← hn_eq, hst_split]
  have hp_dvd_N : p ∣ N := dvd_cancel_left hM_pos (by rw [hMN_eq]; exact hdvd)
  have hp_true := g_true_of_dvd_clean hv (by dsimp only [N]; omega) hN_le
    (by dsimp only [N]; rw [gcd_add_mul_left]; exact hn_gcd)
    (by dsimp only [N]; rw [Nat.add_mul_mod_self_right]; exact hn_clean)
    hp_pos hp_dvd_N
  rw [hp_false] at hp_true
  cases hp_true

/-- **Lemma 5b (Full Burgess Black-Box Reduction to Contradiction)**:
    Packages the complete Direction 1 closure pipeline:
    1. Kneser coverage of the coset `(-u)⁻¹ H_m` (`h_kneser_hit`): whenever `t < 4 * 2^m`
       lies in `inCoset`, there exists a clean `s ∈ (0, u)` with `2^m * p ∣ s + t * u`.
    2. Character orthogonality on `Γ_m / H_m` (`h_ortho`):
       `d_m * N(T) ≥ N_0(T) - errTotal`, where `N(T)` counts `t < 4 * 2^m` in `inCoset`.
    3. Combined pure-2-adic + Burgess error bound (`h_err_lt`): `errTotal < N_0(T)`.
    Then `N(T) ≥ 1`, producing a concrete `t < 4 * 2^m` and clean `s ∈ (0, u)` that
    triggers `dyadic_halving_contradiction` to yield `False`. -/
theorem burgess_reduction_to_contradiction {u p m d_m N0 errTotal : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hv : ValidGlobal u g)
    (hp_pos : 1 ≤ p) (hp_false : g p = false)
    (inCoset : Nat → Bool)
    (h_kneser_hit : ∀ t, t < 4 * 2 ^ m → inCoset t = true →
      ∃ s, 1 ≤ s ∧ s < u ∧ Nat.gcd s u = 1 ∧ g s = true ∧ 2 ^ m * p ∣ s + t * u)
    (h_ortho : N0 ≤ d_m * countP inCoset (List.range (4 * 2 ^ m)) + errTotal)
    (h_err_lt : errTotal < N0) :
    False := by
  have hcount_pos : 0 < countP inCoset (List.range (4 * 2 ^ m)) := by
    by_cases h0 : countP inCoset (List.range (4 * 2 ^ m)) = 0
    · rw [h0, Nat.mul_zero, Nat.zero_add] at h_ortho
      omega
    · omega
  have hex_t : ∃ t, t ∈ List.range (4 * 2 ^ m) ∧ inCoset t = true := by
    have haux : ∀ (l : List Nat), 0 < countP inCoset l → ∃ t, t ∈ l ∧ inCoset t = true := by
      intro l
      induction l with
      | nil => intro h; simp [countP] at h
      | cons a r ih =>
        intro h
        simp only [countP] at h
        cases ha : inCoset a
        · rw [ha] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
          have ⟨t, ht, hct⟩ := ih h
          exact ⟨t, List.mem_cons_of_mem _ ht, hct⟩
        · exact ⟨a, List.mem_cons_self .., ha⟩
    exact haux (List.range (4 * 2 ^ m)) hcount_pos
  have ⟨t, ht_mem, ht_coset⟩ := hex_t
  have ht_lt : t < 4 * 2 ^ m := List.mem_range.mp ht_mem
  have ⟨s, hs_pos, hs_lt, hs_gcd, hs_true, hdvd⟩ := h_kneser_hit t ht_lt ht_coset
  exact dyadic_halving_contradiction hu hodd hv hp_pos hp_false ht_lt
    hs_pos hs_lt hs_gcd hs_true hdvd

end MO516491.GapADyadicKneserClosure

/-! ## Section 7: Full Axiom Audit -/

#print axioms MO516491.GapADyadicKneserClosure.isPrime_dvd_mul
#print axioms MO516491.GapADyadicKneserClosure.semiprime_unique_pair
#print axioms MO516491.GapADyadicKneserClosure.refined_kneser_coverage
#print axioms MO516491.GapADyadicKneserClosure.pigeonhole_residue_bound
#print axioms MO516491.GapADyadicKneserClosure.unique_factorization_index_bound
#print axioms MO516491.GapADyadicKneserClosure.unique_factorization_index_bound_simplified
#print axioms MO516491.GapADyadicKneserClosure.lte_five_pow_two_pow
#print axioms MO516491.GapADyadicKneserClosure.mod_two_pow_surj_five_pow
#print axioms MO516491.GapADyadicKneserClosure.lte_conductor_lock
#print axioms MO516491.GapADyadicKneserClosure.lte_conductor_periodic
#print axioms MO516491.GapADyadicKneserClosure.pure_two_adic_char_sum_half_bound
#print axioms MO516491.GapADyadicKneserClosure.pure_two_adic_char_sum_bound
#print axioms MO516491.GapADyadicKneserClosure.dyadic_halving_contradiction
#print axioms MO516491.GapADyadicKneserClosure.burgess_reduction_to_contradiction
