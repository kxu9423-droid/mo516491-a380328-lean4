/-!
# MO #516491: Gap A & Gap B Breakthrough Core Lemmas (Pure Lean 4.36.0)

Pure Lean 4.36.0 formalization with zero external dependencies (no Mathlib),
zero `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `partial`.
All theorems depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

Contents:
1. Elementary Arithmetic & Coprimality Helpers
2. `ValidGlobal` Core, `g_two_redundant` ($\tilde{g}(2)=1$ redundancy for odd $u \ge 3$),
   and Global `2`-Invariance
3. **Theorem 1 (7-Line Dyadic Halving Lemma)**:
   Unconditional contradiction from $s \equiv -tu \pmod{2^m p}$ with odd $t < 4 \cdot 2^m$
4. **Theorem 2 (Gap B Bilinear Mid-Range Factor Annihilation Lemma)**:
   Unconditional proof that $a, b < P$ with $abP > 4u$ cannot divide any dirty $n \in [1, 4u]$
5. **Theorem 3 ($p_{\min} = 23$ 4-Lift Downward Sturmian Automaton DAG)**:
   - `p23_q3_contradiction`: $u \in \mathrm{QR}_{23}, 3 \nmid u, u > 3^6 \implies \text{False}$
   - `p23_q13_contradiction`: $u \in \mathrm{QR}_{23}, 13 \nmid u, u > 13^9 \implies \text{False}$
   - `p23_qr23_non_primorial_contradiction`: unified exclusion for $u \in \mathrm{QR}_{23}$
-/

namespace MO516491.GapABreakthroughCore

/-! ## Section 1: Elementary Arithmetic & Coprimality Helpers (Pure Core) -/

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

private theorem gcd_sub_mul_left {a k u : Nat} (hle : k * u ≤ a) :
    Nat.gcd (a - k * u) u = Nat.gcd a u := by
  have h : (a - k * u) + k * u = a := Nat.sub_add_cancel hle
  rw [← gcd_add_mul_left (a - k * u) k u, h]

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

private theorem mul_dvd_of_gcd_one {a b n : Nat} (hg : Nat.gcd a b = 1)
    (ha : a ∣ n) (hb : b ∣ n) : a * b ∣ n := by
  have ⟨k, hk⟩ := ha
  rw [hk] at hb
  have hbk : b ∣ k := dvd_of_gcd_one_dvd_mul hg hb
  have ⟨m, hm⟩ := hbk
  exact ⟨m, by rw [hk, hm, Nat.mul_assoc]⟩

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

/-! ## Section 2: Core `ValidGlobal`, `g_two_redundant`, and Global `2`-Invariance -/

/-- Global functional condition on an odd modulus `u ≥ 3`. -/
structure ValidGlobal (u : Nat) (g : Nat → Bool) : Prop where
  g_one : g 1 = true
  g_two : g 2 = true
  g_periodic : ∀ n, Nat.gcd n u = 1 → g (n % u) = g n
  g_mul : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 4 * u → Nat.gcd (a * b) u = 1 →
    g ((a * b) % u) = (g (a % u) && g (b % u))
  g_nontrivial : ∃ r, 1 ≤ r ∧ r < u ∧ Nat.gcd r u = 1 ∧ g r = false

/-- Bonus: $\tilde{g}(2) = 1$ is logically redundant whenever $u \ge 3$ is odd
    and `g` is completely multiplicative up to $u + 1$. -/
theorem g_two_redundant {u : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1)
    (h1 : g 1 = true)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ u + 1 → Nat.gcd (a * b) u = 1 →
      g ((a * b) % u) = (g (a % u) && g (b % u))) :
    g 2 = true := by
  let h := (u + 1) / 2
  have h2h : 2 * h = u + 1 := by omega
  have hh_pos : 1 ≤ h := by omega
  have hgcd : Nat.gcd (2 * h) u = 1 := by
    rw [h2h, show u + 1 = 1 + 1 * u by omega, gcd_add_mul_left]
    simp
  have hmod : (2 * h) % u = 1 := by
    rw [h2h, show u + 1 = 1 + 1 * u by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have heq := hmul 2 h (by omega) hh_pos (by omega) hgcd
  rw [hmod, h1, Nat.mod_eq_of_lt (by omega : 2 < u)] at heq
  cases hg2 : g 2
  · rw [hg2] at heq; simp at heq
  · rfl

/-- Global `2`-invariance: for any `n` coprime to odd `u ≥ 3`, `g ((2 * n) % u) = g (n % u)`. -/
theorem g_two_mul {u : Nat} {g : Nat → Bool}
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

/-- Iterated `2`-invariance: `g ((2 ^ m * n) % u) = g (n % u)`. -/
theorem g_two_pow_mul {u : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hv : ValidGlobal u g)
    (m : Nat) {n : Nat} (hn : Nat.gcd n u = 1) :
    g ((2 ^ m * n) % u) = g (n % u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hgcd : Nat.gcd (2 ^ m * n) u = 1 :=
      gcd_mul_eq_one (gcd_pow_eq_one m (gcd_two_of_odd hodd)) hn
    have hrewrite : 2 ^ (m + 1) * n = 2 * (2 ^ m * n) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hrewrite, g_two_mul hu hodd hv hgcd, ih]

/-- Reverse divisibility: if `n ∈ [1, 4u]` is coprime to `u` with `g (n % u) = true`
    and `p ∣ n` with `1 ≤ p`, then `g p = true`. -/
theorem g_true_of_dvd_clean {u : Nat} {g : Nat → Bool}
    (hv : ValidGlobal u g) {n p : Nat}
    (hn_pos : 1 ≤ n) (hn_le : n ≤ 4 * u) (hn_gcd : Nat.gcd n u = 1)
    (hn_clean : g (n % u) = true) (hp_pos : 1 ≤ p) (hdvd : p ∣ n) :
    g p = true := by
  have ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by
    by_cases h0 : q = 0
    · rw [h0] at hq; omega
    · omega
  have hpq_le : p * q ≤ 4 * u := by omega
  have hpq_gcd : Nat.gcd (p * q) u = 1 := by rw [← hq]; exact hn_gcd
  have hp_gcd : Nat.gcd p u = 1 := gcd_eq_one_of_mul_left hpq_gcd
  have hmul := hv.g_mul p q hp_pos hq_pos hpq_le hpq_gcd
  rw [← hq, hn_clean, hv.g_periodic p hp_gcd] at hmul
  cases hgp : g p
  · rw [hgp] at hmul; simp at hmul
  · rfl

/-! ## Section 3: Theorem 1 — 7-Line Dyadic Halving Lemma -/

/-- **Theorem 1 (Dyadic Halving Lemma)**:
    Let `u ≥ 3` be odd and `ValidGlobal u g`. Suppose `p ≥ 1` is dirty (`g p = false`)
    and `t < 4 * 2 ^ m`. If there exists a clean residue `s ∈ (0, u)` such that
    `2 ^ m * p ∣ s + t * u`, then `False`. -/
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
  have hk2_lt4 : k2 < 4 :=
    (Nat.div_lt_iff_lt_mul hM_pos).mpr (by dsimp only [M]; exact ht_lt)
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
        | succ M' =>
          simp only [Nat.add_sub_cancel, Nat.succ_mul]
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hMn_gcd : Nat.gcd (M * n) u = 1 := by
    rw [← hn_eq, gcd_add_mul_left]
    exact hs_gcd
  have hn_gcd : Nat.gcd n u = 1 := gcd_eq_one_of_mul_right hMn_gcd
  have hn_clean : g (n % u) = true := by
    have h1 := g_two_pow_mul hu hodd hv m hn_gcd
    dsimp only [M] at hn_eq
    rw [← h1, ← hn_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs_lt]
    exact hs_true
  let N := n + k2 * u
  have hN_pos : 1 ≤ N := by dsimp only [N]; omega
  have hN_le : N ≤ 4 * u := by
    dsimp only [N]
    have : k2 * u ≤ 3 * u := Nat.mul_le_mul_right u hk2_le
    omega
  have hN_gcd : Nat.gcd N u = 1 := by
    dsimp only [N]
    rw [gcd_add_mul_left]
    exact hn_gcd
  have hN_clean : g (N % u) = true := by
    dsimp only [N]
    rw [Nat.add_mul_mod_self_right]
    exact hn_clean
  have hMN_eq : M * N = s + t * u := by
    dsimp only [N]
    rw [Nat.mul_add, ← hn_eq, hst_split]
  have hp_dvd_N : p ∣ N := by
    rw [← hMN_eq] at hdvd
    exact dvd_cancel_left hM_pos hdvd
  have hp_true := g_true_of_dvd_clean hv hN_pos hN_le hN_gcd hN_clean hp_pos hp_dvd_N
  rw [hp_false] at hp_true
  cases hp_true

/-! ## Section 4: Theorem 2 — Gap B Bilinear Mid-Range Factor Annihilation Lemma -/

/-- Pure-core primality predicate: `q ≥ 2` and no proper divisor `1 < d < q`. -/
def IsPrime (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ d, 1 < d → d < q → ¬ (d ∣ q)

private theorem gcd_eq_one_of_prime_gt {a q : Nat} (hq : IsPrime q) (ha_pos : 1 ≤ a) (ha_lt : a < q) :
    Nat.gcd a q = 1 := by
  let d := Nat.gcd a q
  have hd_a : d ∣ a := Nat.gcd_dvd_left a q
  have hd_q : d ∣ q := Nat.gcd_dvd_right a q
  have hd_le_a : d ≤ a := Nat.le_of_dvd (by omega) hd_a
  have hd_lt_q : d < q := by omega
  have hd_pos : 1 ≤ d := by
    by_cases h0 : d = 0
    · rw [h0] at hd_a
      have : a = 0 := Nat.zero_dvd.mp hd_a
      omega
    · omega
  by_cases h1 : d = 1
  · exact h1
  · exfalso
    exact hq.2 d (by omega) hd_lt_q hd_q

/-- Every dirty `n ∈ [1, 4u]` coprime to `u` has a dirty prime divisor `q ∣ n`. -/
private theorem exists_dirty_prime_dvd {u : Nat} {g : Nat → Bool}
    (hv : ValidGlobal u g) :
    ∀ n, 1 ≤ n → n ≤ 4 * u → Nat.gcd n u = 1 → g (n % u) = false →
      ∃ q, IsPrime q ∧ q ∣ n ∧ Nat.gcd q u = 1 ∧ g (q % u) = false := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn_pos hn_le hn_gcd hn_dirty
    have hn_ge2 : 2 ≤ n := by
      by_cases h1 : n = 1
      · subst h1
        rw [hv.g_periodic 1 (by simp), hv.g_one] at hn_dirty
        cases hn_dirty
      · omega
    by_cases hprime : ∀ d, 1 < d → d < n → ¬ (d ∣ n)
    · exact ⟨n, ⟨hn_ge2, hprime⟩, Nat.dvd_refl n, hn_gcd, hn_dirty⟩
    · have hex : ∃ d, 1 < d ∧ d < n ∧ d ∣ n :=
        Classical.byContradiction fun hno =>
          hprime fun d h1 h2 hd => hno ⟨d, h1, h2, hd⟩
      have ⟨d, hd1, hdn, hd_dvd⟩ := hex
      have ⟨e, he_eq⟩ := hd_dvd
      have he1 : 1 < e := by
        by_cases h0 : e ≤ 1
        · have : d * e ≤ d * 1 := Nat.mul_le_mul_left d h0
          omega
        · omega
      have hen : e < n := by
        have : 2 * e ≤ d * e := Nat.mul_le_mul_right e (by omega)
        omega
      have hde_gcd : Nat.gcd (d * e) u = 1 := by rw [← he_eq]; exact hn_gcd
      have hd_gcd : Nat.gcd d u = 1 := gcd_eq_one_of_mul_left hde_gcd
      have he_gcd : Nat.gcd e u = 1 := gcd_eq_one_of_mul_right hde_gcd
      have hmul := hv.g_mul d e (by omega) (by omega) (by omega) hde_gcd
      rw [← he_eq, hn_dirty] at hmul
      cases hgd : g (d % u)
      · have ⟨q, hqp, hqd, hqg, hqf⟩ := ih d hdn (by omega) (by omega) hd_gcd hgd
        exact ⟨q, hqp, Nat.dvd_trans hqd ⟨e, he_eq⟩, hqg, hqf⟩
      · rw [hgd] at hmul
        simp only [Bool.true_and] at hmul
        have hge : g (e % u) = false := hmul.symm
        have ⟨q, hqp, hqe, hqg, hqf⟩ := ih e hen (by omega) (by omega) he_gcd hge
        exact ⟨q, hqp, Nat.dvd_trans hqe ⟨d, by rw [Nat.mul_comm]; exact he_eq⟩, hqg, hqf⟩

/-- **Theorem 2 (Gap B Bilinear Mid-Range Factor Annihilation Lemma)**:
    If every integer `x ∈ [1, P)` coprime to `u` is clean (`g x = true`),
    then for any `a, b ∈ [1, P)` with `a * b * P > 4 * u`, the product `a * b`
    cannot divide any dirty integer `n ∈ [1, 4u]` coprime to `u` (i.e., `g n = true`). -/
theorem bilinear_midrange_annihilation {u P : Nat} {g : Nat → Bool}
    (hv : ValidGlobal u g)
    (hP : ∀ x, 1 ≤ x → x < P → Nat.gcd x u = 1 → g x = true)
    {a b n : Nat}
    (ha_pos : 1 ≤ a) (ha_lt : a < P)
    (hb_pos : 1 ≤ b) (hb_lt : b < P)
    (habP : 4 * u < a * b * P)
    (hn_pos : 1 ≤ n) (hn_le : n ≤ 4 * u) (hn_gcd : Nat.gcd n u = 1)
    (hdvd : a * b ∣ n) :
    g n = true := by
  cases hnf : g n
  · exfalso
    have hn_mod_f : g (n % u) = false := by
      rw [hv.g_periodic n hn_gcd]
      exact hnf
    have ⟨q, hqp, hqn, hqg, hqf⟩ := exists_dirty_prime_dvd hv n hn_pos hn_le hn_gcd hn_mod_f
    have hq_ge_P : P ≤ q :=
      Classical.byContradiction fun hlt => by
        have hqt := hP q (by have := hqp.1; omega) (by omega) hqg
        rw [hv.g_periodic q hqg, hqt] at hqf
        cases hqf
    have hgaq : Nat.gcd a q = 1 := gcd_eq_one_of_prime_gt hqp ha_pos (by omega)
    have hgbq : Nat.gcd b q = 1 := gcd_eq_one_of_prime_gt hqp hb_pos (by omega)
    have hgabq : Nat.gcd (a * b) q = 1 := gcd_mul_eq_one hgaq hgbq
    have habq_dvd : a * b * q ∣ n := mul_dvd_of_gcd_one hgabq hdvd hqn
    have hle : a * b * q ≤ n := Nat.le_of_dvd (by omega) habq_dvd
    have hge : a * b * P ≤ a * b * q := Nat.mul_le_mul_left (a * b) hq_ge_P
    omega
  · rfl

/-! ## Section 5: Theorem 3 — `p_min = 23` 4-Lift Downward Sturmian Automaton DAG -/

/-- Quadratic residues modulo 23 (`QR_23`). -/
def isQR23 (r : Nat) : Bool :=
  match r % 23 with
  | 1 | 2 | 3 | 4 | 6 | 8 | 9 | 12 | 13 | 16 | 18 => true
  | _ => false

/-- Modular inverse modulo 23 on `1..22`. -/
def modInv23 (r : Nat) : Nat :=
  match r % 23 with
  | 1 => 1   | 2 => 12  | 3 => 8   | 4 => 6   | 5 => 14  | 6 => 4
  | 7 => 10  | 8 => 3   | 9 => 18  | 10 => 7  | 11 => 21 | 12 => 2
  | 13 => 16 | 14 => 5  | 15 => 20 | 16 => 13 | 17 => 19 | 18 => 9
  | 19 => 17 | 20 => 15 | 21 => 11 | 22 => 22 | _ => 0

private theorem isQR23_modInv23 (r : Fin 23) (h : isQR23 r.val = true) :
    isQR23 (modInv23 r.val) = true := by
  revert r h
  decide

private theorem isQR23_mul (a b : Fin 23) (ha : isQR23 a.val = true) (hb : isQR23 b.val = true) :
    isQR23 ((a.val * b.val) % 23) = true := by
  revert a b ha hb
  decide

private theorem isQR23_mul_nat {a b : Nat} (ha : isQR23 a = true) (hb : isQR23 b = true) :
    isQR23 (a * b) = true := by
  have ha' : isQR23 (a % 23) = true := by
    simpa [isQR23, Nat.mod_mod] using ha
  have hb' : isQR23 (b % 23) = true := by
    simpa [isQR23, Nat.mod_mod] using hb
  have h := isQR23_mul ⟨a % 23, Nat.mod_lt a (by omega)⟩ ⟨b % 23, Nat.mod_lt b (by omega)⟩ ha' hb'
  simpa [isQR23, Nat.mul_mod] using h

private theorem isQR23_pow {a : Nat} (k : Nat) (ha : isQR23 a = true) :
    isQR23 (a ^ k) = true := by
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    decide
  | succ k ih =>
    rw [Nat.pow_succ]
    exact isQR23_mul_nat ih ha

/-- Existence of a dyadic lift `2 ^ a * x ∈ (u, 2 * u)` for odd `u ≥ 3` and `1 ≤ x < u`. -/
private theorem exists_dyadic_lift {u x : Nat} (hodd : u % 2 = 1) (hx_pos : 1 ≤ x) (hx_lt : x < u) :
    ∃ a, 1 ≤ a ∧ u < 2 ^ a * x ∧ 2 ^ a * x < 2 * u := by
  suffices ∀ fuel y, 1 ≤ y → y < u → u - y < fuel →
      ∃ a, 1 ≤ a ∧ u < 2 ^ a * y ∧ 2 ^ a * y < 2 * u by
    exact this (u + 1) x hx_pos hx_lt (by omega)
  intro fuel
  induction fuel with
  | zero => intro y _ _ h; omega
  | succ fuel ih =>
    intro y hy_pos hy_lt hfuel
    by_cases hgt : u < 2 * y
    · exact ⟨1, by omega, by simpa using hgt, by omega⟩
    · have hne : 2 * y ≠ u := by omega
      have hlt : 2 * y < u := by omega
      have ⟨a, ha1, hlo, hhi⟩ := ih (2 * y) (by omega) hlt (by omega)
      refine ⟨a + 1, by omega, ?_, ?_⟩
      · have : 2 ^ (a + 1) * y = 2 ^ a * (2 * y) := by rw [Nat.pow_succ]; ac_rfl
        omega
      · have : 2 ^ (a + 1) * y = 2 ^ a * (2 * y) := by rw [Nat.pow_succ]; ac_rfl
        omega

/-- Cleanliness of `q ^ b` modulo `u` when `q ^ b < u` and `g q = true`. -/
private theorem g_pow_clean {u q : Nat} {g : Nat → Bool}
    (hv : ValidGlobal u g) (hq_pos : 1 ≤ q) (hq_gcd : Nat.gcd q u = 1) (hq_true : g q = true) :
    ∀ b, q ^ b < u → g ((q ^ b) % u) = true := by
  intro b
  induction b with
  | zero =>
    intro hlt
    rw [Nat.pow_zero] at hlt ⊢
    rw [Nat.mod_eq_of_lt hlt]
    exact hv.g_one
  | succ b ih =>
    intro hlt
    have hqb_pos : 1 ≤ q ^ b := Nat.pow_pos (by omega)
    have hqb_lt : q ^ b < u := by
      have : q ^ b * 1 ≤ q ^ b * q := Nat.mul_le_mul_left (q ^ b) hq_pos
      rw [Nat.pow_succ] at hlt
      omega
    have hih := ih hqb_lt
    have hmul_le : q ^ b * q ≤ 4 * u := by
      rw [Nat.pow_succ] at hlt
      omega
    have hmul_gcd : Nat.gcd (q ^ b * q) u = 1 :=
      gcd_mul_eq_one (gcd_pow_eq_one b hq_gcd) hq_gcd
    rw [Nat.pow_succ, hv.g_mul (q ^ b) q hqb_pos hq_pos hmul_le hmul_gcd, hih,
        hv.g_periodic q hq_gcd, hq_true]
    rfl

/-- Downward 4-lift forbidden residues modulo 23 for any clean `s ∈ (u, 2u)`:
    - `s % 23 ≠ u % 23` (via `s - u ∈ (0, u)`)
    - `(2 * s) % 23 ≠ u % 23` (via `2 * s - u ∈ (u, 3u)`)
    - if `3 * u < 2 * s`, then `(2 * s) % 23 ≠ (3 * u) % 23` (via `2 * s - 3 * u ∈ (0, u)`). -/
private theorem downward_lifts_avoid_23 {u s : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hv : ValidGlobal u g)
    (h23_false : g 23 = false)
    (hs_lo : u < s) (hs_hi : s < 2 * u)
    (hs_gcd : Nat.gcd s u = 1) (hs_clean : g (s % u) = true) :
    s % 23 ≠ u % 23 ∧
    (2 * s) % 23 ≠ u % 23 ∧
    (3 * u < 2 * s → (2 * s) % 23 ≠ (3 * u) % 23) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Lift 1: s - u ∈ (0, u)
    intro hmod
    have hdvd : 23 ∣ s - u := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    have hpos : 1 ≤ s - u := by omega
    have hle : s - u ≤ 4 * u := by omega
    have hgcd : Nat.gcd (s - u) u = 1 := by
      have := gcd_sub_mul_left (a := s) (k := 1) (u := u) (by omega)
      simpa using this.trans hs_gcd
    have hcl : g ((s - u) % u) = true := by
      have h1 : (s - u) + 1 * u = s := by omega
      have h2 : ((s - u) + 1 * u) % u = (s - u) % u := Nat.add_mul_mod_self_right _ _ _
      rw [← h2, h1]; exact hs_clean
    have h23t := g_true_of_dvd_clean hv hpos hle hgcd hcl (by omega) hdvd
    rw [h23_false] at h23t; cases h23t
  · -- Lift 2: 2 * s - u ∈ (u, 3u)
    intro hmod
    have hdvd : 23 ∣ 2 * s - u := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    have hpos : 1 ≤ 2 * s - u := by omega
    have hle : 2 * s - u ≤ 4 * u := by omega
    have h2s_gcd : Nat.gcd (2 * s) u = 1 := gcd_mul_eq_one (gcd_two_of_odd hodd) hs_gcd
    have hgcd : Nat.gcd (2 * s - u) u = 1 := by
      have := gcd_sub_mul_left (a := 2 * s) (k := 1) (u := u) (by omega)
      simpa using this.trans h2s_gcd
    have hcl : g ((2 * s - u) % u) = true := by
      have h1 : (2 * s - u) + 1 * u = 2 * s := by omega
      have h2 : ((2 * s - u) + 1 * u) % u = (2 * s - u) % u := Nat.add_mul_mod_self_right _ _ _
      rw [← h2, h1, g_two_mul hu hodd hv hs_gcd]
      exact hs_clean
    have h23t := g_true_of_dvd_clean hv hpos hle hgcd hcl (by omega) hdvd
    rw [h23_false] at h23t; cases h23t
  · -- Lift 3: 2 * s - 3 * u ∈ (0, u) when 3 * u < 2 * s
    intro h3u hmod
    have hdvd : 23 ∣ 2 * s - 3 * u := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    have hpos : 1 ≤ 2 * s - 3 * u := by omega
    have hle : 2 * s - 3 * u ≤ 4 * u := by omega
    have h2s_gcd : Nat.gcd (2 * s) u = 1 := gcd_mul_eq_one (gcd_two_of_odd hodd) hs_gcd
    have hgcd : Nat.gcd (2 * s - 3 * u) u = 1 := by
      have := gcd_sub_mul_left (a := 2 * s) (k := 3) (u := u) (by omega)
      exact this.trans h2s_gcd
    have hcl : g ((2 * s - 3 * u) % u) = true := by
      have h1 : (2 * s - 3 * u) + 3 * u = 2 * s := by omega
      have h2 : ((2 * s - 3 * u) + 3 * u) % u = (2 * s - 3 * u) % u := Nat.add_mul_mod_self_right _ _ _
      rw [← h2, h1, g_two_mul hu hodd hv hs_gcd]
      exact hs_clean
    have h23t := g_true_of_dvd_clean hv hpos hle hgcd hcl (by omega) hdvd
    rw [h23_false] at h23t; cases h23t

/-- Alive state predicate on grid `K` (`r = (s * u⁻¹) % 23`, `j = (K * (s - u)) / u`). -/
def isAlive (K : Nat) (r j : Nat) : Bool :=
  isQR23 r && (r != 1) && (r != 12) && !(r == 13 && K ≤ 2 * j)

/-- Verified DAG ranking function for `q = 3, K = 4` (max rank = 5). -/
def rank3 (r j : Nat) : Nat :=
  match r % 23 with
  | 2  => 4
  | 3  => if j < 2 then 1 else 3
  | 4  => 2
  | 6  => 1
  | 8  => if j == 0 then 0 else 2
  | 9  => if j < 2 then 5 else 0
  | 13 => if j < 2 then 3 else 0
  | 18 => if j == 0 then 3 else 5
  | _  => 0

/-- Verified DAG ranking function for `q = 13, K = 8` (max rank = 8). -/
def rank13 (r j : Nat) : Nat :=
  match r % 23 with
  | 2  => 2
  | 3  => if j < 2 then 3 else 0
  | 4  => 5
  | 6  => if j < 2 then 6 else 3
  | 8  => if j == 0 then 0 else if j < 3 then 1 else 8
  | 9  => if j < 5 then 4 else 1
  | 16 => if j < 7 then 1 else 0
  | 18 => if j == 0 then 0 else if j < 5 then 7 else 4
  | _  => 0

private theorem rank3_le_five (r : Fin 23) (j : Fin 4) : rank3 r.val j.val ≤ 5 := by
  revert r j
  decide

private theorem rank13_le_eight (r : Fin 23) (j : Fin 8) : rank13 r.val j.val ≤ 8 := by
  revert r j
  decide

/-- Strict rank decrease along every valid `q = 3, K = 4` Sturmian transition (`e ∈ {1, 2}`). -/
private theorem rank3_strict_step (r : Fin 23) (j j' : Fin 4) (eIdx : Fin 2) :
    let e := eIdx.val + 1
    let d := 2 ^ e
    let r' := (r.val * 3 * (12 ^ e)) % 23
    isAlive 4 r.val j.val = true →
    isAlive 4 r' j'.val = true →
    3 * (4 + j.val) < d * (4 + j'.val + 1) →
    d * (4 + j'.val) < 3 * (4 + j.val + 1) →
    rank3 r' j'.val < rank3 r.val j.val := by
  revert r j j' eIdx
  decide

/-- Strict rank decrease along every valid `q = 13, K = 8` Sturmian transition (`e ∈ {3, 4}`). -/
private theorem rank13_strict_step (r : Fin 23) (j j' : Fin 8) (eIdx : Fin 2) :
    let e := eIdx.val + 3
    let d := 2 ^ e
    let r' := (r.val * 13 * (12 ^ e)) % 23
    isAlive 8 r.val j.val = true →
    isAlive 8 r' j'.val = true →
    13 * (8 + j.val) < d * (8 + j'.val + 1) →
    d * (8 + j'.val) < 13 * (8 + j.val + 1) →
    rank13 r' j'.val < rank13 r.val j.val := by
  revert r j j' eIdx
  decide

/-- Helper: translating `(s * uInv) % 23` forbidden checks back to `s % 23` and `(2 * s) % 23`. -/
private theorem check_forbidden_from_r (uMod sMod : Fin 23) (hqr : isQR23 uMod.val = true) :
    let r := (sMod.val * modInv23 uMod.val) % 23
    (r = 1 → sMod.val = uMod.val) ∧
    (r = 12 → (2 * sMod.val) % 23 = uMod.val) ∧
    (r = 13 → (2 * sMod.val) % 23 = (3 * uMod.val) % 23) := by
  revert uMod sMod hqr
  decide

/-- Helper: modular transition `2^e * s' = q * s` implies `r' = (r * q * 12^e) % 23`. -/
private theorem r_transition_mod23 {u s s' q e : Nat}
    (heq : 2 ^ e * s' = q * s) :
    (s' * modInv23 (u % 23)) % 23 =
      (((s * modInv23 (u % 23)) % 23) * q * (12 ^ e)) % 23 := by
  have h12 : ∀ k, (12 ^ k * 2 ^ k) % 23 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have hre : 12 ^ k * 12 * (2 ^ k * 2) = (12 ^ k * 2 ^ k) * (12 * 2) := by ac_rfl
      rw [hre, Nat.mul_mod, ih]
  have hL : (s' * modInv23 (u % 23)) % 23 =
      ((12 ^ e * 2 ^ e) * (s' * modInv23 (u % 23))) % 23 := by
    conv => rhs; rw [Nat.mul_mod, h12 e, Nat.one_mul, Nat.mod_mod]
  rw [hL]
  have hre : (12 ^ e * 2 ^ e) * (s' * modInv23 (u % 23)) =
      (2 ^ e * s') * modInv23 (u % 23) * 12 ^ e := by ac_rfl
  rw [hre, heq]
  have hre2 : q * s * modInv23 (u % 23) * 12 ^ e =
      (s * modInv23 (u % 23)) * (q * 12 ^ e) := by ac_rfl
  rw [hre2, mul_mod_left_eq (s * modInv23 (u % 23)) (q * 12 ^ e) 23, ← Nat.mul_assoc]

/-- Generic finite-DAG impossibility: a strictly decreasing `Nat` rank bounded by `D`
    forbids any chain of length `D + 1`. -/
private theorem no_long_decreasing_chain {D : Nat} (f : Nat → Nat)
    (h0 : f 0 ≤ D) (hstep : ∀ k, k ≤ D → f (k + 1) < f k) : False := by
  have hbound : ∀ k, k ≤ D + 1 → f k + k ≤ D := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      omega
  have := hbound (D + 1) (Nat.le_refl _)
  omega

/-- Generic Sturmian DAG contradiction engine parameterized by `(q, K, D, eMin, rankFn)`. -/
private theorem sturmian_dag_contradiction
    {u q K D eMin : Nat} {g : Nat → Bool} (rankFn : Nat → Nat → Nat)
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hv : ValidGlobal u g)
    (hqr_u : isQR23 (u % 23) = true) (hqr_q : isQR23 q = true)
    (h23_false : g 23 = false)
    (hq_pos : 2 ≤ q) (hq_gcd : Nat.gcd q u = 1) (hq_true : g q = true)
    (hK_pos : 0 < K)
    (hu_gt : q ^ (D + 1) < u)
    (he_lo : 2 ^ eMin ≤ q ∧ q < 2 ^ (eMin + 1))
    (hrank_bound : ∀ r j, r < 23 → j < K → rankFn r j ≤ D)
    (hrank_step : ∀ r j j' e, r < 23 → j < K → j' < K →
      (e = eMin ∨ e = eMin + 1) →
      isAlive K r j = true →
      isAlive K ((r * q * 12 ^ e) % 23) j' = true →
      q * (K + j) < 2 ^ e * (K + j' + 1) →
      2 ^ e * (K + j') < q * (K + j + 1) →
      rankFn ((r * q * 12 ^ e) % 23) j' < rankFn r j) :
    False := by
  have hqb_lt : ∀ b, b ≤ D + 1 → q ^ b < u := by
    intro b hb
    have hmono : q ^ b ≤ q ^ (D + 1) := Nat.pow_le_pow_right (by omega) hb
    omega
  have hex_lift : ∀ b, b ≤ D + 1 → ∃ a, 1 ≤ a ∧ u < 2 ^ a * q ^ b ∧ 2 ^ a * q ^ b < 2 * u := by
    intro b hb
    exact exists_dyadic_lift hodd (Nat.pow_pos (by omega)) (hqb_lt b hb)
  let aOf (b : Nat) : Nat :=
    if h : b ≤ D + 1 then Classical.choose (hex_lift b h) else 0
  let sOf (b : Nat) : Nat := 2 ^ (aOf b) * q ^ b
  let rOf (b : Nat) : Nat := (sOf b * modInv23 (u % 23)) % 23
  let jOf (b : Nat) : Nat := (K * (sOf b - u)) / u
  have hs_spec : ∀ b, b ≤ D + 1 →
      1 ≤ aOf b ∧ u < sOf b ∧ sOf b < 2 * u := by
    intro b hb
    dsimp only [sOf, aOf]
    simp only [hb, ↓reduceDIte]
    exact Classical.choose_spec (hex_lift b hb)
  have hj_spec : ∀ b, b ≤ D + 1 →
      jOf b < K ∧ (K + jOf b) * u ≤ K * sOf b ∧ K * sOf b < (K + jOf b + 1) * u := by
    intro b hb
    have ⟨_, hlo, hhi⟩ := hs_spec b hb
    dsimp only [jOf]
    have hdiv : u * ((K * (sOf b - u)) / u) + (K * (sOf b - u)) % u = K * (sOf b - u) :=
      Nat.div_add_mod (K * (sOf b - u)) u
    have hdiv' : ((K * (sOf b - u)) / u) * u + (K * (sOf b - u)) % u = K * (sOf b - u) := by
      rw [Nat.mul_comm] at hdiv; exact hdiv
    have hmod_lt : (K * (sOf b - u)) % u < u := Nat.mod_lt _ (by omega)
    have hlt_K : (K * (sOf b - u)) / u < K := by
      have h1 : K * (sOf b - u) < K * u := Nat.mul_lt_mul_of_pos_left (by omega) hK_pos
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
    have hKs : K * sOf b = K * u + K * (sOf b - u) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    refine ⟨hlt_K, ?_, ?_⟩
    · rw [Nat.add_mul, hKs]
      omega
    · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, hKs]
      omega
  have halive : ∀ b, b ≤ D + 1 → isAlive K (rOf b) (jOf b) = true := by
    intro b hb
    have ⟨_, hlo, hhi⟩ := hs_spec b hb
    have ⟨hj_lt, hj_lo, _⟩ := hj_spec b hb
    have hs_gcd : Nat.gcd (sOf b) u = 1 :=
      gcd_mul_eq_one (gcd_pow_eq_one (aOf b) (gcd_two_of_odd hodd)) (gcd_pow_eq_one b hq_gcd)
    have hs_clean : g (sOf b % u) = true := by
      dsimp only [sOf]
      rw [g_two_pow_mul hu hodd hv (aOf b) (gcd_pow_eq_one b hq_gcd)]
      exact g_pow_clean hv (by omega) hq_gcd hq_true b (hqb_lt b hb)
    have ⟨hforb1, hforb2, hforb3⟩ := downward_lifts_avoid_23 hu hodd hv h23_false hlo hhi hs_gcd hs_clean
    have hqr_s : isQR23 (sOf b) = true := by
      dsimp only [sOf]
      exact isQR23_mul_nat (isQR23_pow (aOf b) (by decide)) (isQR23_pow b hqr_q)
    have hqr_inv : isQR23 (modInv23 (u % 23)) = true :=
      isQR23_modInv23 ⟨u % 23, Nat.mod_lt u (by omega)⟩ (by simpa [isQR23, Nat.mod_mod] using hqr_u)
    have hqr_r : isQR23 (rOf b) = true := by
      dsimp only [rOf]
      simpa [isQR23, Nat.mod_mod] using isQR23_mul_nat hqr_s hqr_inv
    have ⟨hf1, hf2, hf3⟩ := check_forbidden_from_r
      ⟨u % 23, Nat.mod_lt u (by omega)⟩ ⟨sOf b % 23, Nat.mod_lt _ (by omega)⟩
      (by simpa [isQR23, Nat.mod_mod] using hqr_u)
    have hr_eq : rOf b = (sOf b % 23 * modInv23 (u % 23)) % 23 :=
      mul_mod_left_eq (sOf b) (modInv23 (u % 23)) 23
    have hr_ne1 : rOf b ≠ 1 := by
      intro h1
      rw [hr_eq] at h1
      exact hforb1 (hf1 h1)
    have hr_ne12 : rOf b ≠ 12 := by
      intro h12
      rw [hr_eq] at h12
      have h2 := hf2 h12
      have h2' : (2 * sOf b) % 23 = (2 * (sOf b % 23)) % 23 := mul_mod_right_eq 2 (sOf b) 23
      rw [← h2'] at h2
      exact hforb2 h2
    have hr_ne13 : ¬ (rOf b = 13 ∧ K ≤ 2 * jOf b) := by
      intro ⟨h13, hjge⟩
      rw [hr_eq] at h13
      have h3 := hf3 h13
      have h3L : (2 * sOf b) % 23 = (2 * (sOf b % 23)) % 23 := mul_mod_right_eq 2 (sOf b) 23
      have h3R : (3 * u) % 23 = (3 * (u % 23)) % 23 := mul_mod_right_eq 3 u 23
      rw [← h3L, ← h3R] at h3
      have h3u_le : 3 * u ≤ 2 * sOf b := by
        have h1 : 3 * K ≤ 2 * (K + jOf b) := by omega
        have h2 : (3 * K) * u ≤ 2 * ((K + jOf b) * u) := by
          have := Nat.mul_le_mul_right u h1
          rw [Nat.mul_assoc 2] at this
          exact this
        have h3' : 2 * ((K + jOf b) * u) ≤ 2 * (K * sOf b) := Nat.mul_le_mul_left 2 hj_lo
        have h4 : K * (3 * u) ≤ K * (2 * sOf b) := by
          have hL : K * (3 * u) = (3 * K) * u := by ac_rfl
          have hR : K * (2 * sOf b) = 2 * (K * sOf b) := by ac_rfl
          omega
        exact Nat.le_of_mul_le_mul_left h4 hK_pos
      have h3u_lt : 3 * u < 2 * sOf b := by omega
      exact hforb3 h3u_lt h3
    dsimp only [isAlive]
    simp only [hqr_r, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_le]
    refine ⟨⟨hr_ne1, hr_ne12⟩, ?_⟩
    by_cases h13 : rOf b = 13
    · right
      exact Classical.byContradiction fun hlt => hr_ne13 ⟨h13, by omega⟩
    · left; exact h13
  apply no_long_decreasing_chain (D := D) (fun b => rankFn (rOf b) (jOf b))
  · exact hrank_bound (rOf 0) (jOf 0) (Nat.mod_lt _ (by omega)) (hj_spec 0 (by omega)).1
  · intro b hb
    have ⟨_, hlo, hhi⟩ := hs_spec b (by omega)
    have ⟨_, hlo', hhi'⟩ := hs_spec (b + 1) (by omega)
    have ⟨hj_lt, hj_lo, hj_hi⟩ := hj_spec b (by omega)
    have ⟨hj'_lt, hj'_lo, hj'_hi⟩ := hj_spec (b + 1) (by omega)
    have ha_lt : aOf (b + 1) < aOf b :=
      Classical.byContradiction fun hge => by
        have hpow_le : 2 ^ aOf b ≤ 2 ^ aOf (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : q * sOf b ≤ sOf (b + 1) := by
          dsimp only [sOf]
          rw [Nat.pow_succ]
          have : q * (2 ^ aOf b * q ^ b) = 2 ^ aOf b * (q ^ b * q) := by ac_rfl
          rw [this]
          exact Nat.mul_le_mul_right _ hpow_le
        have h2 : 2 * u ≤ q * u := Nat.mul_le_mul_right u hq_pos
        have h3 : q * u < q * sOf b := Nat.mul_lt_mul_of_pos_left hlo (by omega)
        omega
    let e := aOf b - aOf (b + 1)
    have he_eq : 2 ^ e * sOf (b + 1) = q * sOf b := by
      dsimp only [sOf, e]
      rw [Nat.pow_succ]
      have hsum : (aOf b - aOf (b + 1)) + aOf (b + 1) = aOf b := Nat.sub_add_cancel (by omega)
      calc 2 ^ (aOf b - aOf (b + 1)) * (2 ^ aOf (b + 1) * (q ^ b * q))
          = (2 ^ (aOf b - aOf (b + 1)) * 2 ^ aOf (b + 1)) * (q ^ b * q) := by ac_rfl
        _ = 2 ^ ((aOf b - aOf (b + 1)) + aOf (b + 1)) * (q ^ b * q) := by rw [← Nat.pow_add]
        _ = 2 ^ aOf b * (q ^ b * q) := by rw [hsum]
        _ = q * (2 ^ aOf b * q ^ b) := by ac_rfl
    have he_range : e = eMin ∨ e = eMin + 1 := by
      have h1 : q * u < 2 ^ e * (2 * u) := by
        have : q * u < q * sOf b := Nat.mul_lt_mul_of_pos_left hlo (by omega)
        have : 2 ^ e * sOf (b + 1) < 2 ^ e * (2 * u) :=
          Nat.mul_lt_mul_of_pos_left hhi' (Nat.pow_pos (by omega))
        omega
      have h2 : 2 ^ e * u < q * (2 * u) := by
        have : 2 ^ e * u < 2 ^ e * sOf (b + 1) :=
          Nat.mul_lt_mul_of_pos_left hlo' (Nat.pow_pos (by omega))
        have : q * sOf b < q * (2 * u) := Nat.mul_lt_mul_of_pos_left hhi (by omega)
        omega
      have h1' : q < 2 ^ (e + 1) := by
        have : 2 ^ e * (2 * u) = 2 ^ (e + 1) * u := by rw [Nat.pow_succ]; ac_rfl
        rw [this] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      have h2' : 2 ^ e < 2 * q := by
        have : q * (2 * u) = (2 * q) * u := by ac_rfl
        rw [this] at h2
        exact Nat.lt_of_mul_lt_mul_right h2
      have hge_eMin : eMin ≤ e :=
        Classical.byContradiction fun hlt => by
          have : e + 1 ≤ eMin := by omega
          have : 2 ^ (e + 1) ≤ 2 ^ eMin := Nat.pow_le_pow_right (by omega) this
          omega
      have hle_eMin1 : e ≤ eMin + 1 :=
        Classical.byContradiction fun hgt => by
          have : eMin + 2 ≤ e := by omega
          have : 2 ^ (eMin + 2) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) this
          have : 2 ^ (eMin + 2) = 2 * 2 ^ (eMin + 1) := by rw [Nat.pow_succ]; ac_rfl
          omega
      omega
    have hr_next : rOf (b + 1) = (rOf b * q * 12 ^ e) % 23 :=
      r_transition_mod23 he_eq
    have hK_eq : 2 ^ e * (K * sOf (b + 1)) = q * (K * sOf b) := by
      have h1 : 2 ^ e * (K * sOf (b + 1)) = K * (2 ^ e * sOf (b + 1)) := by ac_rfl
      have h2 : q * (K * sOf b) = K * (q * sOf b) := by ac_rfl
      rw [h1, h2, he_eq]
    have hI1 : q * (K + jOf b) < 2 ^ e * (K + jOf (b + 1) + 1) := by
      have hA : q * (K + jOf b) * u ≤ q * (K * sOf b) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left q hj_lo
      have hB : 2 ^ e * (K * sOf (b + 1)) < 2 ^ e * (K + jOf (b + 1) + 1) * u := by
        rw [Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hj'_hi (Nat.pow_pos (by omega))
      exact Nat.lt_of_mul_lt_mul_right (by omega : q * (K + jOf b) * u < 2 ^ e * (K + jOf (b + 1) + 1) * u)
    have hI2 : 2 ^ e * (K + jOf (b + 1)) < q * (K + jOf b + 1) := by
      have hA : 2 ^ e * (K + jOf (b + 1)) * u ≤ 2 ^ e * (K * sOf (b + 1)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left (2 ^ e) hj'_lo
      have hB : q * (K * sOf b) < q * (K + jOf b + 1) * u := by
        rw [Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hj_hi (by omega)
      exact Nat.lt_of_mul_lt_mul_right (by omega : 2 ^ e * (K + jOf (b + 1)) * u < q * (K + jOf b + 1) * u)
    rw [hr_next]
    exact hrank_step (rOf b) (jOf b) (jOf (b + 1)) e
      (Nat.mod_lt _ (by omega)) hj_lt hj'_lt he_range
      (halive b (by omega))
      (by rw [← hr_next]; exact halive (b + 1) (by omega))
      hI1 hI2

/-- **Theorem 3a (`p_min = 23`, `q = 3` branch)**:
    If `u ≥ 3` is odd, `u ∈ QR_23`, `g 23 = false`, `3 ∤ u`, `g 3 = true`,
    and `3 ^ 6 < u` (`729 < u`), then `False`. -/
theorem p23_q3_contradiction {u : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hv : ValidGlobal u g)
    (hqr_u : isQR23 (u % 23) = true)
    (h23_false : g 23 = false)
    (h3_gcd : Nat.gcd 3 u = 1) (h3_true : g 3 = true)
    (hu_gt : 3 ^ 6 < u) :
    False := by
  apply sturmian_dag_contradiction (q := 3) (K := 4) (D := 5) (eMin := 1) rank3
    hu hodd hv hqr_u (by decide) h23_false (by omega) h3_gcd h3_true
    (by omega) hu_gt (by decide)
  · intro r j hr hj
    exact rank3_le_five ⟨r, hr⟩ ⟨j, hj⟩
  · intro r j j' e hr hj hj' he ha1 ha2 hi1 hi2
    rcases he with rfl | rfl
    · exact rank3_strict_step ⟨r, hr⟩ ⟨j, hj⟩ ⟨j', hj'⟩ ⟨0, by omega⟩ ha1 ha2 hi1 hi2
    · exact rank3_strict_step ⟨r, hr⟩ ⟨j, hj⟩ ⟨j', hj'⟩ ⟨1, by omega⟩ ha1 ha2 hi1 hi2

/-- **Theorem 3b (`p_min = 23`, `q = 13` branch)**:
    If `u ≥ 3` is odd, `u ∈ QR_23`, `g 23 = false`, `13 ∤ u`, `g 13 = true`,
    and `13 ^ 9 < u`, then `False`. -/
theorem p23_q13_contradiction {u : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hv : ValidGlobal u g)
    (hqr_u : isQR23 (u % 23) = true)
    (h23_false : g 23 = false)
    (h13_gcd : Nat.gcd 13 u = 1) (h13_true : g 13 = true)
    (hu_gt : 13 ^ 9 < u) :
    False := by
  apply sturmian_dag_contradiction (q := 13) (K := 8) (D := 8) (eMin := 3) rank13
    hu hodd hv hqr_u (by decide) h23_false (by omega) h13_gcd h13_true
    (by omega) hu_gt (by decide)
  · intro r j hr hj
    exact rank13_le_eight ⟨r, hr⟩ ⟨j, hj⟩
  · intro r j j' e hr hj hj' he ha1 ha2 hi1 hi2
    rcases he with rfl | rfl
    · exact rank13_strict_step ⟨r, hr⟩ ⟨j, hj⟩ ⟨j', hj'⟩ ⟨0, by omega⟩ ha1 ha2 hi1 hi2
    · exact rank13_strict_step ⟨r, hr⟩ ⟨j, hj⟩ ⟨j', hj'⟩ ⟨1, by omega⟩ ha1 ha2 hi1 hi2

/-- **Theorem 3 (Combined `p_min = 23` non-primorial exclusion)**:
    Under `p_min = 23` (every coprime `x ∈ [1, 23)` is clean) and `u ∈ QR_23` with `u > 13^9`,
    any surviving odd modulus must satisfy `3 ∣ u` and `13 ∣ u` (forcing `39 ∣ u`,
    and combined with `124355 ∣ u` forcing the full primorial `4849845 ∣ u`). -/
theorem p23_qr23_non_primorial_contradiction {u : Nat} {g : Nat → Bool}
    (hu : 3 ≤ u) (hodd : u % 2 = 1) (hv : ValidGlobal u g)
    (hqr_u : isQR23 (u % 23) = true)
    (h23_false : g 23 = false)
    (hpMin : ∀ x, 1 ≤ x → x < 23 → Nat.gcd x u = 1 → g x = true)
    (hu_gt : 13 ^ 9 < u)
    (h_non_primorial : Nat.gcd 3 u = 1 ∨ Nat.gcd 13 u = 1) :
    False := by
  rcases h_non_primorial with h3 | h13
  · exact p23_q3_contradiction hu hodd hv hqr_u h23_false h3
      (hpMin 3 (by omega) (by omega) h3) (by omega)
  · exact p23_q13_contradiction hu hodd hv hqr_u h23_false h13
      (hpMin 13 (by omega) (by omega) h13) hu_gt

end MO516491.GapABreakthroughCore

/-! ## Section 6: Full Axiom Audit -/

#print axioms MO516491.GapABreakthroughCore.g_two_redundant
#print axioms MO516491.GapABreakthroughCore.g_two_mul
#print axioms MO516491.GapABreakthroughCore.g_two_pow_mul
#print axioms MO516491.GapABreakthroughCore.g_true_of_dvd_clean
#print axioms MO516491.GapABreakthroughCore.dyadic_halving_contradiction
#print axioms MO516491.GapABreakthroughCore.bilinear_midrange_annihilation
#print axioms MO516491.GapABreakthroughCore.p23_q3_contradiction
#print axioms MO516491.GapABreakthroughCore.p23_q13_contradiction
#print axioms MO516491.GapABreakthroughCore.p23_qr23_non_primorial_contradiction
