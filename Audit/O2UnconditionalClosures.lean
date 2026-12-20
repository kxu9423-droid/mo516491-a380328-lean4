/-!
# O2UnconditionalClosures.lean

Pure Lean 4.36.0 core (zero imports, zero `sorry`, zero `native_decide`) formalization of
two unconditional elementary theorems for MathOverflow #516491 / OEIS A380328:

1. **Block 1 (`clean_upto_130_general` & `pmin_gt_130_of_105p`)**:
   22-step smooth-shift (`j = 1`) certificate from `{2, 11, 13, 17, 19, 23}` covering all
   22 primes in `[29, 127]` with `s_max = 2747` (threshold `3u > 2747 <=> u >= 916`),
   proving `∀ s ∈ [1, 130], gcd(s, u) = 1 → g s = true` (in particular for `u = 105p`,
   `p > 420` prime, `p_min(u) >= 29`).
   **Honesty note**: This proves `[1, 130] ⊆ C` (`g s = true`), NOT `[1, 130] ⊆ H` (`IsStabilizer`).

2. **Block 2 (`pigeonhole_pmin_sq_lt_3u` & `omega(u) <= 4, 3 ∤ u` corollaries)**:
   Via the modular-inverse involution `f(m) = (-u * m⁻¹) mod P` on `{1, ..., P - 1}`,
   for any valid coloring mod odd `u >= 3` and dirty prime `P` with `P^2 < 3u` whose
   smaller coprime integers are clean, `2 * phi_u u (P - 1) <= P - 1`.
   Combined with exact recursive inclusion-exclusion for `omega(u) <= 4` and `3 ∤ u`
   (`phi(u)/u >= 576/1001`, one-sided error `-7`), this unconditionally rules out
   `P ∈ [94, sqrt(3u))` and in particular `P ∈ [108, sqrt(3u))`.
-/

namespace O2UnconditionalClosures

/-! ## Section 1: Pure Core Arithmetic, Primality, and Unified Coloring Axioms -/

/-- Primality predicate in pure Lean 4 core. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Valid coloring modulo odd `u >= 3` (unified axioms for Block 1 and Block 2). -/
structure IsValidColoring (u : Nat) (g : Nat → Bool) : Prop where
  odd_u : u % 2 = 1
  ge_three : 3 ≤ u
  one_clean : g 1 = true
  period_u : ∀ x : Nat, 1 ≤ x → x < 3 * u → g (x + u) = g x
  mul_clean : ∀ a b : Nat, 1 ≤ a → 1 ≤ b →
    Nat.gcd a u = 1 → Nat.gcd b u = 1 → a * b < 4 * u →
    g (a * b) = (g a && g b)

theorem bezout_nat : ∀ b a : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * a + y * b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    cases b with
    | zero =>
      refine ⟨1, 0, ?_⟩
      simp [Nat.gcd_zero_right]
    | succ b' =>
      have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      obtain ⟨x', y', hxy⟩ := ih (a % (b' + 1)) hlt (b' + 1)
      have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hmod : ((a % (b' + 1) : Nat) : Int) =
          (a : Int) - ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) := by
        have hdiv := Nat.div_add_mod a (b' + 1)
        have hcast : ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) + ((a % (b' + 1) : Nat) : Int) = (a : Int) := by
          exact_mod_cast hdiv
        omega
      refine ⟨y', x' - y' * ((a / (b' + 1) : Nat) : Int), ?_⟩
      rw [hgcd, hxy, hmod]
      have h1 : y' * ((a : Int) - ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int)) =
          y' * (a : Int) - y' * ((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int) := by
        rw [Int.mul_sub]
        have : y' * (((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int)) =
            y' * ((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int) := by ac_rfl
        rw [this]
      have h2 : (x' - y' * ((a / (b' + 1) : Nat) : Int)) * ((b' + 1 : Nat) : Int) =
          x' * ((b' + 1 : Nat) : Int) - y' * ((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int) := by
        rw [Int.sub_mul]
      omega

theorem nat_dvd_of_int_dvd {d n : Nat} (h : (d : Int) ∣ (n : Int)) : d ∣ n := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | ofNat m =>
    refine ⟨m, ?_⟩
    have hk' : ((n : Nat) : Int) = ((d * m : Nat) : Int) := by
      simpa [Int.natCast_mul] using hk
    exact Int.ofNat.inj hk'
  | negSucc m =>
    have h0 : d = 0 ∨ n = 0 := by
      have : (d : Int) * Int.negSucc m ≤ 0 := by
        have h1 : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg d
        have h2 : Int.negSucc m < 0 := Int.negSucc_lt_zero m
        exact Int.mul_nonpos_of_nonneg_of_nonpos h1 (Int.le_of_lt h2)
      omega
    rcases h0 with rfl | rfl
    · omega
    · exact Nat.dvd_zero d

theorem coprime_mul_left {a b u : Nat} (ha : Nat.gcd a u = 1) (hb : Nat.gcd b u = 1) :
    Nat.gcd (a * b) u = 1 := by
  obtain ⟨x, y, hxy⟩ := bezout_nat u a
  obtain ⟨z, w, hzw⟩ := bezout_nat u b
  rw [ha] at hxy
  rw [hb] at hzw
  have h1 : (1 : Int) = (x * a + y * u) * (z * b + w * u) := by
    rw [← hxy, ← hzw]; decide
  have hd_ab : ((Nat.gcd (a * b) u : Nat) : Int) ∣ ((a * b : Nat) : Int) := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left (a * b) u
    exact ⟨k, by exact_mod_cast hk⟩
  have hd_u : ((Nat.gcd (a * b) u : Nat) : Int) ∣ (u : Int) := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (a * b) u
    exact ⟨k, by exact_mod_cast hk⟩
  have hexp : (x * a + y * u) * (z * b + w * u) =
      (x * z) * ((a * b : Nat) : Int) + (x * a * w + y * z * b + y * w * u) * (u : Int) := by
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : x * (a : Int) * (z * (b : Int)) = x * z * ((a : Int) * (b : Int)) := by ac_rfl
    have e2 : x * (a : Int) * (w * (u : Int)) = x * (a : Int) * w * (u : Int) := by ac_rfl
    have e3 : y * (u : Int) * (z * (b : Int)) = y * z * (b : Int) * (u : Int) := by ac_rfl
    have e4 : y * (u : Int) * (w * (u : Int)) = y * w * (u : Int) * (u : Int) := by ac_rfl
    rw [e1, e2, e3, e4, Int.add_mul, Int.add_mul]
    omega
  have hd_one : ((Nat.gcd (a * b) u : Nat) : Int) ∣ (1 : Int) := by
    rw [h1, hexp]
    exact Int.dvd_add (Int.dvd_trans hd_ab (Int.dvd_mul_left _ _))
      (Int.dvd_trans hd_u (Int.dvd_mul_left _ _))
  exact Nat.eq_one_of_dvd_one (nat_dvd_of_int_dvd hd_one)

theorem coprime_of_mul_left {a b u : Nat} (h : Nat.gcd (a * b) u = 1) : Nat.gcd a u = 1 := by
  have hd1 : Nat.gcd a u ∣ a * b := Nat.dvd_trans (Nat.gcd_dvd_left a u) (Nat.dvd_mul_right a b)
  have hd2 : Nat.gcd a u ∣ u := Nat.gcd_dvd_right a u
  have hd : Nat.gcd a u ∣ Nat.gcd (a * b) u := Nat.dvd_gcd hd1 hd2
  rw [h] at hd
  exact Nat.eq_one_of_dvd_one hd

theorem coprime_of_mul_right {a b u : Nat} (h : Nat.gcd (a * b) u = 1) : Nat.gcd b u = 1 := by
  rw [Nat.mul_comm] at h
  exact coprime_of_mul_left h

theorem coprime_of_dvd_left {a b u : Nat} (hdvd : a ∣ b) (h : Nat.gcd b u = 1) : Nat.gcd a u = 1 := by
  obtain ⟨k, rfl⟩ := hdvd
  exact coprime_of_mul_left h

theorem coprime_of_dvd_right {a b u : Nat} (hdvd : a ∣ b) (h : Nat.gcd u b = 1) : Nat.gcd u a = 1 := by
  rw [Nat.gcd_comm] at h ⊢
  exact coprime_of_dvd_left hdvd h

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hgcd1 : Nat.gcd p a = 1 := by
      rcases hp.2 _ hgcd_dvd with h1 | hp'
      · exact h1
      · exfalso
        have : p ∣ a := by rw [← hp']; exact Nat.gcd_dvd_right p a
        exact ha this
    obtain ⟨x, y, hxy⟩ := bezout_nat a p
    rw [hgcd1] at hxy
    have hxy1 : (1 : Int) = x * (p : Int) + y * (a : Int) := by simpa using hxy
    have hb : (b : Int) = x * b * p + y * ((a * b : Nat) : Int) := by
      calc (b : Int) = (1 : Int) * (b : Int) := (Int.one_mul _).symm
        _ = (x * (p : Int) + y * (a : Int)) * (b : Int) := by rw [hxy1]
        _ = x * (p : Int) * (b : Int) + y * (a : Int) * (b : Int) := Int.add_mul _ _ _
        _ = x * (b : Int) * (p : Int) + y * ((a * b : Nat) : Int) := by
            simp only [Int.natCast_mul]
            have e1 : x * (p : Int) * (b : Int) = x * (b : Int) * (p : Int) := by ac_rfl
            have e2 : y * (a : Int) * (b : Int) = y * ((a : Int) * (b : Int)) := by ac_rfl
            rw [e1, e2]
    have hp_ab : (p : Int) ∣ ((a * b : Nat) : Int) := by
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k, by exact_mod_cast hk⟩
    have hp_b : (p : Int) ∣ (b : Int) := by
      rw [hb]
      exact Int.dvd_add (Int.dvd_mul_left _ _) (Int.dvd_trans hp_ab (Int.dvd_mul_left _ _))
    exact nat_dvd_of_int_dvd hp_b

theorem coprime_of_prime_lt {p a : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (halt : a < p) :
    Nat.gcd a p = 1 := by
  have hdvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 _ hdvd with h1 | hp'
  · exact h1
  · exfalso
    have hpa : p ∣ a := by rw [← hp']; exact Nat.gcd_dvd_left a p
    have hle : p ≤ a := Nat.le_of_dvd ha1 hpa
    omega

theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · simp only [IsPrime] at hp
      have hnot : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n := fun h => hp ⟨hn, h⟩
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro d hd
        apply Classical.byContradiction
        intro hne
        apply hno
        refine ⟨d, hd, ?_, ?_⟩
        · intro h1; exact hne (Or.inl h1)
        · intro h2; exact hne (Or.inr h2)
      obtain ⟨d, hdn, hd1, hdn'⟩ := hex
      have hd_pos : 1 ≤ d := by
        cases d with
        | zero =>
          obtain ⟨k, hk⟩ := hdn
          omega
        | succ _ => omega
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hd_ge2 : 2 ≤ d := by omega
      have hd_lt : d < n := by omega
      obtain ⟨p, hpp, hpd⟩ := ih d hd_lt hd_ge2
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

/-! ### Core Coloring Lemmas: Backward Divisibility and Smooth-Shift (`j = 1`) -/

/-- Backward divisibility on `[1, 4u)`: if `q ∣ n < 4u`, `gcd(n, u) = 1`, `g n = true`, then `g q = true`. -/
theorem clean_of_dvd_clean {u q n : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g)
    (hdvd : q ∣ n) (hn1 : 1 ≤ n) (hn4 : n < 4 * u)
    (hcop : Nat.gcd n u = 1) (hgn : g n = true) :
    g q = true := by
  obtain ⟨k, rfl⟩ := hdvd
  have hq1 : 1 ≤ q := by
    cases q with
    | zero => simp at hn1
    | succ _ => omega
  have hk1 : 1 ≤ k := by
    cases k with
    | zero => simp at hn1
    | succ _ => omega
  have hcop_q : Nat.gcd q u = 1 := coprime_of_mul_left hcop
  have hcop_k : Nat.gcd k u = 1 := coprime_of_mul_right hcop
  have hmul := h.mul_clean q k hq1 hk1 hcop_q hcop_k hn4
  rw [hgn] at hmul
  cases hgq : g q
  · rw [hgq] at hmul; simp at hmul
  · rfl

/-- Core `j = 1` smooth-shift lemma: if `1 <= s < 3u`, `gcd(s, u) = 1`, `g s = true`,
    and `q ∣ s + u`, then `g q = true`. -/
theorem smooth_shift_clean {u q s : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g)
    (hs1 : 1 ≤ s) (hs3 : s < 3 * u)
    (hcop : Nat.gcd s u = 1) (hgs : g s = true)
    (hdvd : q ∣ s + u) :
    g q = true := by
  have hsu1 : 1 ≤ s + u := by omega
  have hsu4 : s + u < 4 * u := by omega
  have hcop_su : Nat.gcd (s + u) u = 1 := by
    rw [Nat.gcd_add_self_left]
    exact hcop
  have hgsu : g (s + u) = true := by
    rw [h.period_u s hs1 hs3]
    exact hgs
  exact clean_of_dvd_clean h hdvd hsu1 hsu4 hcop_su hgsu

/-! ## Section 2: Block 1 — Factorized Smooth-Shift Checker & 22-Step Certificate -/

/-- Product of a list of natural numbers. -/
def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

/-- Product of clean coprime numbers below `4u` is clean and coprime to `u`. -/
theorem prodList_clean {u : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g) (S : List Nat)
    (hS : ∀ p ∈ S, 1 ≤ p ∧ Nat.gcd p u = 1 ∧ g p = true) :
    ∀ fs : List Nat,
      (∀ p ∈ fs, p ∈ S) →
      prodList fs < 4 * u →
      1 ≤ prodList fs ∧ Nat.gcd (prodList fs) u = 1 ∧ g (prodList fs) = true := by
  intro fs
  induction fs with
  | nil =>
    intro _ _
    exact ⟨Nat.le_refl 1, Nat.gcd_one_left u, h.one_clean⟩
  | cons p ps ih =>
    intro hmem hlt
    have hpS : p ∈ S := hmem p (List.Mem.head ps)
    obtain ⟨hp1, hpcop, hpg⟩ := hS p hpS
    have hps_mem : ∀ x ∈ ps, x ∈ S := fun x hx => hmem x (List.Mem.tail p hx)
    have hprod_ge : prodList ps ≤ p * prodList ps := by
      have : 1 * prodList ps ≤ p * prodList ps := Nat.mul_le_mul_right (prodList ps) hp1
      simpa using this
    have hps_lt : prodList ps < 4 * u := Nat.lt_of_le_of_lt hprod_ge hlt
    obtain ⟨hps1, hpscop, hpsg⟩ := ih hps_mem hps_lt
    have hmul_pos : 1 ≤ p * prodList ps := Nat.mul_le_mul hp1 hps1
    have hmul_cop : Nat.gcd (p * prodList ps) u = 1 := coprime_mul_left hpcop hpscop
    have hmul_g : g (p * prodList ps) = true := by
      rw [h.mul_clean p (prodList ps) hp1 hps1 hpcop hpscop hlt, hpg, hpsg]
      rfl
    exact ⟨hmul_pos, hmul_cop, hmul_g⟩

/-- Verified Boolean checker for a single residue witness `fs` (factorization of `s_r`). -/
def checkWitness (S : List Nat) (q maxVal r : Nat) (fs : List Nat) : Bool :=
  fs.all (fun p => S.contains p) &&
  decide (1 ≤ prodList fs) &&
  decide (prodList fs ≤ maxVal) &&
  decide (prodList fs % q = r)

/-- Verified Boolean checker for witnesses covering `r, r+1, ..., r + ws.length - 1`. -/
def checkWitnessList (S : List Nat) (q maxVal r : Nat) : List (List Nat) → Bool
  | [] => true
  | fs :: rest => checkWitness S q maxVal r fs && checkWitnessList S q maxVal (r + 1) rest

/-- Verified Boolean checker for a complete smooth-shift step for target `q`. -/
def checkStep (S : List Nat) (q maxVal : Nat) (ws : List (List Nat)) : Bool :=
  decide (ws.length = q - 1) && checkWitnessList S q maxVal 1 ws

theorem mem_of_contains : ∀ {S : List Nat} {p : Nat}, S.contains p = true → p ∈ S := by
  intro S p h
  simpa using h

theorem mem_of_all_contains {S : List Nat} :
    ∀ {fs : List Nat}, fs.all (fun p => S.contains p) = true → ∀ p ∈ fs, p ∈ S := by
  intro fs hall p hp
  exact mem_of_contains (List.all_eq_true.mp hall p hp)

theorem checkWitnessList_get {S : List Nat} {q maxVal : Nat} :
    ∀ {r : Nat} {ws : List (List Nat)},
      checkWitnessList S q maxVal r ws = true →
      ∀ target : Nat, r ≤ target → target < r + ws.length →
        ∃ fs : List Nat, checkWitness S q maxVal target fs = true := by
  intro r ws hcheck
  induction ws generalizing r with
  | nil =>
    intro target h1 h2
    simp at h2
    omega
  | cons fs rest ih =>
    intro target h1 h2
    simp only [checkWitnessList, Bool.and_eq_true] at hcheck
    by_cases heq : target = r
    · subst heq
      exact ⟨fs, hcheck.1⟩
    · have hlt1 : r + 1 ≤ target := by omega
      have hlt2 : target < (r + 1) + rest.length := by simp at h2; omega
      exact ih hcheck.2 target hlt1 hlt2

/-- Soundness of `checkStep`: if all residues `1..q-1` have `S`-smooth witnesses `<= maxVal < 3u`,
    then `g q = true`. -/
theorem checkStep_sound {u q maxVal : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g)
    (S : List Nat) (ws : List (List Nat))
    (hS : ∀ p ∈ S, 1 ≤ p ∧ Nat.gcd p u = 1 ∧ g p = true)
    (hmax : maxVal < 3 * u)
    (hq2 : 2 ≤ q)
    (hqcop : Nat.gcd q u = 1)
    (hchk : checkStep S q maxVal ws = true) :
    g q = true := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hlen, hlist⟩ := hchk
  have huq_ne : u % q ≠ 0 := by
    intro h0
    have hdvd : q ∣ u := Nat.dvd_of_mod_eq_zero h0
    have hgcd : Nat.gcd q u = q := Nat.gcd_eq_left hdvd
    omega
  have huq_lt : u % q < q := Nat.mod_lt u (by omega)
  let r := q - u % q
  have hr1 : 1 ≤ r := by omega
  have hrlt : r < 1 + ws.length := by omega
  obtain ⟨fs, hfs⟩ := checkWitnessList_get hlist r hr1 hrlt
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at hfs
  obtain ⟨⟨⟨hall, hs1⟩, hsmax⟩, hsmod⟩ := hfs
  have hmem : ∀ p ∈ fs, p ∈ S := mem_of_all_contains hall
  have hs3 : prodList fs < 3 * u := Nat.lt_of_le_of_lt hsmax hmax
  have hs4 : prodList fs < 4 * u := by omega
  obtain ⟨_, hscop, hsg⟩ := prodList_clean h S hS fs hmem hs4
  have hdvd : q ∣ prodList fs + u := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hsmod]
    have hsum : r + u % q = q := by omega
    rw [hsum, Nat.mod_self]
  exact smooth_shift_clean h hs1 hs3 hscop hsg hdvd

/-! ### Embedded 22-Step Smooth-Shift Certificate Data (`s_max = 2747`, `u >= 916`) -/

def S0 : List Nat := [2, 11, 13, 17, 19, 23]
def ws_29 : List (List Nat) := [[], [2], [2, 2, 2, 2, 2], [2, 2], [2, 17], [2, 2, 2, 2, 2, 2], [2, 2, 2, 19], [2, 2, 2], [2, 19], [2, 2, 17], [11], [2, 2, 2, 2, 2, 2, 2], [13], [2, 2, 2, 2, 19], [2, 2, 11], [2, 2, 2, 2], [17], [2, 2, 19], [19], [2, 2, 2, 17], [11, 23], [2, 11], [23], [13, 13], [2, 11, 13], [2, 13], [11, 13], [17, 17]]
def ws_31 : List (List Nat) := [[], [2], [2, 17], [2, 2], [11, 23], [2, 2, 17], [2, 19], [2, 2, 2], [11, 29], [17, 17], [11], [2, 2, 2, 17], [13], [2, 2, 19], [2, 23], [2, 2, 2, 2], [17], [2, 11, 29], [19], [13, 23], [2, 2, 13], [2, 11], [23], [2, 2, 2, 2, 17], [2, 11, 11], [2, 13], [2, 29], [11, 11], [29], [2, 2, 23]]
def ws_37 : List (List Nat) := [[], [2], [13, 23], [2, 2], [2, 2, 29], [2, 13, 23], [2, 2, 11], [2, 2, 2], [2, 23], [11, 11], [11], [17, 29], [13], [2, 2, 2, 11], [2, 2, 13], [2, 2, 2, 2], [17], [2, 2, 23], [19], [2, 11, 11], [2, 29], [2, 11], [23], [11, 19], [2, 31], [2, 13], [2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 11], [29], [2, 2, 2, 13], [31], [2, 2, 2, 2, 2], [13, 31], [2, 17], [2, 2, 2, 2, 23], [2, 2, 2, 23]]
def ws_41 : List (List Nat) := [[], [2], [2, 2, 11], [2, 2], [2, 23], [2, 2, 2, 11], [11, 23], [2, 2, 2], [2, 2, 2, 37], [2, 2, 23], [11], [2, 2, 2, 2, 11], [13], [2, 11, 23], [19, 31], [2, 2, 2, 2], [17], [19, 29], [19], [11, 13], [2, 31], [2, 11], [23], [2, 2, 2, 2, 2, 11], [2, 2, 37], [2, 13], [2, 2, 17], [2, 2, 11, 23], [29], [13, 37], [31], [2, 2, 2, 2, 2], [2, 37], [2, 17], [2, 2, 19], [17, 19], [37], [2, 19], [11, 11], [2, 11, 13]]
def ws_43 : List (List Nat) := [[], [2], [2, 23], [2, 2], [2, 2, 2, 2, 2, 23], [2, 2, 23], [2, 2, 2, 17], [2, 2, 2], [2, 2, 13], [2, 2, 2, 2, 2, 2, 23], [11], [2, 2, 2, 23], [13], [11, 13], [2, 29], [2, 2, 2, 2], [17], [2, 2, 2, 13], [19], [11, 37], [2, 2, 2, 2, 2, 2], [2, 11], [23], [2, 2, 2, 2, 23], [2, 2, 17], [2, 13], [2, 11, 11], [2, 11, 13], [29], [2, 2, 29], [31], [2, 2, 2, 2, 2], [2, 2, 19], [2, 17], [11, 11], [2, 2, 2, 2, 13], [37], [2, 19], [2, 41], [13, 13], [41], [2, 2, 2, 2, 2, 2, 2]]
def ws_47 : List (List Nat) := [[], [2], [11, 43], [2, 2], [2, 2, 13], [29, 31], [2, 2, 37], [2, 2, 2], [2, 13, 13], [2, 2, 2, 13], [11], [13, 19], [13], [2, 2, 2, 37], [2, 31], [2, 2, 2, 2], [17], [11, 23], [19], [2, 2, 2, 2, 13], [2, 2, 17], [2, 11], [23], [2, 13, 19], [19, 31], [2, 13], [2, 37], [13, 13], [29], [2, 2, 31], [31], [2, 2, 2, 2, 2], [13, 17], [2, 17], [2, 41], [2, 11, 23], [37], [2, 19], [2, 43], [2, 2, 2, 2, 2, 13], [41], [2, 2, 2, 17], [43], [2, 2, 11], [2, 2, 23], [2, 23]]
def ws_53 : List (List Nat) := [[], [2], [2, 11, 17], [2, 2], [2, 29], [13, 29], [2, 2, 2, 2, 17], [2, 2, 2], [2, 31], [2, 2, 29], [11], [2, 13, 29], [13], [2, 2, 2, 2, 2, 17], [2, 2, 17], [2, 2, 2, 2], [17], [2, 2, 31], [19], [2, 2, 2, 29], [2, 37], [2, 11], [23], [17, 17], [2, 2, 2, 23], [2, 13], [11, 41], [11, 17], [29], [2, 2, 2, 17], [31], [2, 2, 2, 2, 2], [2, 43], [2, 17], [2, 2, 2, 11], [2, 2, 2, 31], [37], [2, 19], [2, 2, 23], [2, 2, 2, 2, 29], [41], [2, 2, 37], [43], [2, 2, 11], [2, 2, 2, 2, 2, 13], [2, 23], [47], [2, 17, 17], [2, 2, 2, 2, 13], [11, 19], [2, 2, 2, 13], [2, 2, 13]]
def ws_59 : List (List Nat) := [[], [2], [2, 31], [2, 2], [2, 2, 2, 2, 2, 2], [2, 2, 31], [2, 2, 2, 23], [2, 2, 2], [2, 2, 17], [2, 2, 2, 2, 2, 2, 2], [11], [2, 2, 2, 31], [13], [2, 2, 2, 2, 23], [2, 37], [2, 2, 2, 2], [17], [2, 2, 2, 17], [19], [2, 2, 2, 2, 2, 2, 2, 2], [17, 29], [2, 11], [23], [11, 29], [11, 13], [2, 13], [2, 43], [17, 19], [29], [2, 2, 37], [31], [2, 2, 2, 2, 2], [2, 2, 23], [2, 17], [2, 47], [2, 2, 2, 2, 17], [37], [2, 19], [17, 37], [2, 2, 2, 2, 2, 2, 2, 2, 2], [41], [2, 17, 29], [43], [2, 2, 11], [2, 2, 2, 13], [2, 23], [47], [2, 11, 29], [2, 2, 2, 43], [2, 11, 13], [13, 13], [2, 2, 13], [53], [2, 2, 43], [2, 2, 2, 29], [2, 17, 19], [2, 2, 29], [2, 29]]
def ws_61 : List (List Nat) := [[], [2], [2, 2, 2, 2, 2, 2], [2, 2], [2, 2, 47], [2, 2, 2, 2, 2, 2, 2], [2, 2, 17], [2, 2, 2], [11, 23], [2, 2, 2, 47], [11], [2, 2, 2, 2, 2, 2, 2, 2], [13], [2, 2, 2, 17], [2, 2, 19], [2, 2, 2, 2], [17], [17, 19], [19], [2, 2, 2, 2, 47], [2, 41], [2, 11], [23], [11, 41], [2, 43], [2, 13], [2, 2, 2, 11], [2, 2, 2, 2, 17], [29], [2, 2, 2, 19], [31], [2, 2, 2, 2, 2], [2, 47], [2, 17], [13, 59], [11, 31], [37], [2, 19], [2, 2, 2, 43], [19, 31], [41], [2, 2, 41], [43], [2, 2, 11], [2, 53], [2, 23], [47], [29, 29], [2, 2, 2, 29], [2, 2, 43], [2, 19, 19], [2, 2, 13], [53], [2, 2, 2, 2, 11], [2, 2, 29], [19, 19], [2, 59], [2, 29], [59], [11, 11]]
def ws_67 : List (List Nat) := [[], [2], [2, 13, 13], [2, 2], [11, 37], [11, 31], [2, 37], [2, 2, 2], [2, 2, 19], [2, 11, 37], [11], [13, 37], [13], [2, 2, 37], [2, 41], [2, 2, 2, 2], [17], [2, 2, 2, 19], [19], [13, 17], [2, 2, 2, 11], [2, 11], [23], [17, 29], [2, 2, 23], [2, 13], [2, 47], [2, 2, 2, 37], [29], [2, 2, 41], [31], [2, 2, 2, 2, 2], [2, 2, 2, 2, 23], [2, 17], [13, 13], [2, 2, 2, 2, 19], [37], [2, 19], [2, 53], [2, 13, 17], [41], [2, 2, 2, 2, 11], [43], [2, 2, 11], [2, 17, 23], [2, 23], [47], [11, 47], [2, 2, 29], [2, 2, 2, 23], [2, 59], [2, 2, 13], [53], [11, 11], [2, 61], [17, 23], [2, 2, 31], [2, 29], [59], [2, 2, 2, 41], [61], [2, 31], [23, 61], [2, 2, 2, 2, 2, 2], [17, 59], [2, 2, 2, 2, 2, 23]]
def ws_71 : List (List Nat) := [[], [2], [2, 37], [2, 2], [2, 2, 19], [2, 2, 37], [2, 17, 19], [2, 2, 2], [2, 11, 23], [2, 2, 2, 19], [11], [2, 2, 2, 37], [13], [2, 2, 17, 19], [2, 43], [2, 2, 2, 2], [17], [17, 47], [19], [2, 2, 2, 2, 19], [2, 2, 23], [2, 11], [23], [2, 2, 2, 2, 37], [11, 41], [2, 13], [13, 13], [23, 29], [29], [2, 2, 43], [31], [2, 2, 2, 2, 2], [2, 2, 2, 13], [2, 17], [2, 53], [17, 23], [37], [2, 19], [17, 19], [11, 23], [41], [2, 2, 2, 23], [43], [2, 2, 11], [2, 2, 29], [2, 23], [47], [13, 31], [2, 2, 2, 2, 43], [11, 11], [2, 61], [2, 2, 13], [53], [2, 13, 13], [2, 2, 67], [19, 59], [2, 2, 2, 2, 2, 2, 2], [2, 29], [59], [2, 2, 2, 43], [61], [2, 31], [2, 67], [2, 2, 2, 2, 2, 2], [2, 2, 2, 17], [2, 2, 2, 2, 13], [67], [2, 2, 17], [2, 2, 2, 53], [2, 2, 53]]
def ws_73 : List (List Nat) := [[], [2], [2, 2, 19], [2, 2], [19, 31], [2, 2, 2, 19], [13, 23], [2, 2, 2], [2, 41], [23, 29], [11], [2, 2, 2, 2, 19], [13], [2, 13, 23], [2, 2, 2, 11], [2, 2, 2, 2], [17], [2, 2, 41], [19], [2, 23, 29], [2, 47], [2, 11], [23], [2, 2, 2, 2, 2, 19], [2, 2, 61], [2, 13], [11, 29], [13, 19], [29], [2, 2, 2, 2, 11], [31], [2, 2, 2, 2, 2], [2, 53], [2, 17], [11, 43], [2, 2, 2, 41], [37], [2, 19], [2, 2, 13, 19], [19, 29], [41], [2, 2, 47], [43], [2, 2, 11], [2, 59], [2, 23], [47], [11, 11], [2, 61], [2, 2, 2, 61], [2, 2, 31], [2, 2, 13], [53], [2, 11, 29], [2, 2, 2, 2, 2, 2, 2], [2, 13, 19], [2, 2, 2, 71], [2, 29], [59], [2, 2, 2, 2, 2, 11], [61], [2, 31], [2, 2, 2, 17], [2, 2, 2, 2, 2, 2], [2, 2, 71], [2, 2, 53], [67], [2, 2, 17], [2, 71], [11, 13], [71], [19, 23]]
def ws_79 : List (List Nat) := [[], [2], [2, 41], [2, 2], [2, 11, 11], [2, 2, 41], [2, 43], [2, 2, 2], [2, 2, 2, 11], [13, 19], [11], [2, 2, 2, 41], [13], [2, 2, 43], [2, 47], [2, 2, 2, 2], [17], [2, 2, 2, 2, 11], [19], [2, 13, 19], [2, 2, 2, 2, 2, 13], [2, 11], [23], [2, 2, 2, 2, 41], [2, 2, 2, 13], [2, 13], [2, 53], [2, 2, 2, 43], [29], [2, 2, 47], [31], [2, 2, 2, 2, 2], [2, 11, 41], [2, 17], [2, 2, 2, 2, 17], [2, 2, 2, 2, 2, 11], [37], [2, 19], [2, 59], [2, 2, 13, 19], [41], [11, 11], [43], [2, 2, 11], [2, 2, 31], [2, 23], [47], [2, 2, 2, 2, 2, 41], [2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 13], [11, 19], [2, 2, 13], [53], [2, 2, 53], [2, 67], [11, 41], [2, 2, 2, 17], [2, 29], [59], [2, 2, 2, 47], [61], [2, 31], [2, 71], [2, 2, 2, 2, 2, 2], [17, 41], [2, 2, 11, 41], [67], [2, 2, 17], [2, 2, 37], [2, 2, 2, 2, 2, 17], [71], [2, 2, 2, 2, 2, 2, 11], [73], [2, 37], [17, 23], [2, 2, 19], [2, 2, 2, 59], [2, 2, 59]]
def ws_83 : List (List Nat) := [[], [2], [2, 43], [2, 2], [2, 2, 2, 11], [2, 2, 43], [2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2], [2, 2, 23], [2, 2, 2, 2, 11], [11], [2, 2, 2, 43], [13], [2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 29], [2, 2, 2, 2], [17], [2, 2, 2, 23], [19], [2, 2, 2, 2, 2, 11], [2, 2, 2, 13], [2, 11], [23], [2, 2, 2, 2, 43], [13, 53], [2, 13], [2, 13, 17], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [29], [13, 47], [31], [2, 2, 2, 2, 2], [2, 2, 29], [2, 17], [2, 59], [2, 2, 2, 2, 23], [37], [2, 19], [2, 61], [17, 17], [41], [2, 2, 2, 2, 13], [43], [2, 2, 11], [2, 2, 2, 2, 2, 2, 2], [2, 23], [47], [17, 37], [2, 2, 2, 2, 29], [13, 23], [2, 67], [2, 2, 13], [53], [2, 2, 13, 17], [13, 17], [11, 73], [2, 2, 2, 59], [2, 29], [59], [11, 13], [61], [2, 31], [2, 73], [2, 2, 2, 2, 2, 2], [2, 2, 37], [2, 2, 2, 29], [67], [2, 2, 17], [2, 2, 2, 19], [2, 2, 59], [71], [2, 2, 2, 2, 2, 23], [73], [2, 37], [2, 79], [2, 2, 19], [29, 37], [2, 2, 61], [79], [2, 17, 17], [2, 2, 41], [2, 41]]
def ws_89 : List (List Nat) := [[], [2], [2, 2, 23], [2, 2], [2, 47], [2, 2, 2, 23], [2, 17, 29], [2, 2, 2], [11, 17], [2, 2, 47], [11], [2, 2, 2, 2, 23], [13], [19, 71], [2, 2, 2, 13], [2, 2, 2, 2], [17], [2, 11, 17], [19], [2, 2, 2, 47], [13, 29], [2, 11], [23], [2, 2, 2, 2, 2, 23], [2, 2, 73], [2, 13], [2, 2, 29], [11, 43], [29], [2, 2, 2, 2, 13], [31], [2, 2, 2, 2, 2], [2, 61], [2, 17], [2, 2, 31], [13, 37], [37], [2, 19], [2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 47], [41], [2, 13, 29], [43], [2, 2, 11], [2, 67], [2, 23], [47], [17, 29], [2, 2, 79], [2, 2, 2, 73], [11, 37], [2, 2, 13], [53], [11, 13], [19, 31], [17, 19], [2, 73], [2, 29], [59], [2, 2, 2, 2, 2, 13], [61], [2, 31], [2, 2, 2, 19], [2, 2, 2, 2, 2, 2], [2, 2, 83], [2, 2, 61], [67], [2, 2, 17], [2, 79], [2, 2, 2, 31], [71], [11, 47], [73], [2, 37], [2, 2, 41], [2, 2, 19], [2, 83], [2, 2, 2, 2, 2, 2, 2, 2], [79], [13, 13], [19, 23], [2, 41], [83], [23, 23], [2, 2, 2, 2, 2, 11], [2, 43], [2, 2, 2, 2, 11], [2, 2, 2, 11]]
def ws_97 : List (List Nat) := [[], [2], [17, 23], [2, 2], [2, 2, 2, 37], [2, 17, 23], [2, 2, 2, 13], [2, 2, 2], [2, 53], [2, 2, 2, 2, 37], [11], [13, 83], [13], [2, 2, 2, 2, 13], [11, 19], [2, 2, 2, 2], [17], [2, 2, 53], [19], [19, 47], [2, 59], [2, 11], [23], [11, 11], [2, 61], [2, 13], [2, 2, 31], [11, 29], [29], [2, 11, 19], [31], [2, 2, 2, 2, 2], [2, 2, 2, 89], [2, 17], [2, 19, 29], [2, 2, 2, 53], [37], [2, 19], [2, 2, 2, 17], [11, 83], [41], [2, 2, 59], [43], [2, 2, 11], [2, 71], [2, 23], [47], [2, 11, 11], [2, 73], [2, 2, 61], [2, 2, 37], [2, 2, 13], [53], [2, 2, 2, 31], [2, 2, 2, 19], [2, 11, 29], [2, 2, 2, 2, 2, 23], [2, 29], [59], [2, 2, 11, 19], [61], [2, 31], [11, 41], [2, 2, 2, 2, 2, 2], [2, 2, 89], [19, 29], [67], [2, 2, 17], [2, 83], [19, 19], [71], [13, 13], [73], [2, 37], [2, 2, 43], [2, 2, 19], [2, 2, 2, 2, 23], [2, 2, 2, 2, 17], [79], [31, 37], [2, 89], [2, 41], [83], [2, 2, 2, 59], [2, 2, 2, 47], [2, 43], [2, 2, 2, 23], [2, 2, 2, 11], [89], [11, 17], [2, 2, 47], [2, 2, 23], [13, 37], [2, 47], [17, 17], [2, 2, 11, 11]]
def ws_101 : List (List Nat) := [[], [2], [2, 2, 2, 13], [2, 2], [2, 53], [2, 2, 2, 2, 13], [11, 19], [2, 2, 2], [19, 43], [2, 2, 53], [11], [2, 2, 2, 2, 2, 13], [13], [2, 11, 19], [2, 2, 29], [2, 2, 2, 2], [17], [11, 11, 11], [19], [11, 11], [2, 61], [2, 11], [23], [23, 23], [2, 2, 2, 41], [2, 13], [2, 2, 2, 2, 2, 2, 2], [13, 41], [29], [2, 2, 2, 29], [31], [2, 2, 2, 2, 2], [2, 67], [2, 17], [2, 2, 2, 17], [31, 37], [37], [2, 19], [2, 2, 2, 2, 2, 17], [2, 11, 11], [41], [11, 13], [43], [2, 2, 11], [2, 73], [2, 23], [47], [2, 23, 23], [2, 2, 2, 2, 2, 11], [2, 2, 2, 2, 41], [2, 2, 2, 19], [2, 2, 13], [53], [2, 2, 2, 2, 2, 2, 2, 2], [2, 11, 53], [2, 13, 41], [2, 79], [2, 29], [59], [2, 2, 2, 2, 29], [61], [2, 31], [2, 2, 41], [2, 2, 2, 2, 2, 2], [2, 83], [2, 2, 67], [67], [2, 2, 17], [11, 43], [2, 2, 2, 2, 17], [71], [19, 41], [73], [2, 37], [2, 2, 2, 2, 11], [2, 2, 19], [2, 89], [11, 53], [79], [2, 2, 11, 11], [2, 17, 41], [2, 41], [83], [2, 11, 13], [2, 2, 97], [2, 43], [2, 2, 47], [2, 2, 2, 11], [89], [2, 2, 73], [17, 41], [2, 2, 23], [2, 97], [2, 47], [2, 2, 2, 2, 2, 2, 2, 11], [11, 73], [97], [2, 2, 2, 2, 2, 2, 11], [2, 13, 31], [13, 31]]
def ws_103 : List (List Nat) := [[], [2], [2, 53], [2, 2], [17, 73], [2, 2, 53], [2, 2, 79], [2, 2, 2], [2, 29, 41], [11, 29], [11], [2, 2, 2, 53], [13], [17, 19], [2, 59], [2, 2, 2, 2], [17], [11, 11], [19], [2, 11, 29], [2, 2, 31], [2, 11], [23], [2, 2, 2, 2, 53], [2, 2, 2, 2, 2, 2, 2], [2, 13], [2, 2, 11, 17], [2, 17, 19], [29], [2, 2, 59], [31], [2, 2, 2, 2, 2], [2, 2, 2, 17], [2, 17], [2, 2, 2, 43], [2, 11, 11], [37], [2, 19], [2, 71], [11, 13], [41], [2, 2, 2, 31], [43], [2, 2, 11], [2, 2, 37], [2, 23], [47], [19, 73], [2, 2, 2, 19], [2, 2, 2, 2, 2, 2, 2, 2], [23, 47], [2, 2, 13], [53], [2, 2, 2, 11, 17], [2, 79], [29, 41], [2, 2, 11, 13], [2, 29], [59], [2, 2, 2, 59], [61], [2, 31], [2, 83], [2, 2, 2, 2, 2, 2], [2, 11, 17], [13, 13], [67], [2, 2, 17], [2, 2, 43], [2, 2, 2, 2, 43], [71], [2, 2, 11, 11], [73], [2, 37], [2, 89], [2, 2, 19], [2, 2, 2, 2, 37], [2, 2, 71], [79], [2, 11, 13], [2, 2, 2, 23], [2, 41], [83], [11, 17], [2, 2, 47], [2, 43], [2, 2, 2, 101], [2, 2, 2, 11], [89], [2, 2, 2, 37], [2, 97], [2, 2, 23], [13, 23], [2, 47], [2, 2, 101], [13, 47], [97], [2, 2, 2, 2, 19], [2, 101], [2, 2, 2, 2, 2, 2, 2, 2, 2], [101], [29, 71]]
def ws_107 : List (List Nat) := [[], [2], [2, 2, 2, 2, 47], [2, 2], [2, 13, 29], [2, 2, 2, 2, 2, 47], [13, 17], [2, 2, 2], [2, 2, 29], [2, 2, 13, 29], [11], [29, 41], [13], [11, 11], [2, 61], [2, 2, 2, 2], [17], [2, 2, 2, 29], [19], [11, 31], [2, 2, 2, 2, 2, 2, 2], [2, 11], [23], [13, 43], [23, 29], [2, 13], [2, 67], [2, 11, 11], [29], [2, 2, 61], [31], [2, 2, 2, 2, 2], [13, 19], [2, 17], [2, 71], [11, 13], [37], [2, 19], [2, 73], [19, 19], [41], [2, 2, 2, 2, 2, 2, 2, 2], [43], [2, 2, 11], [2, 2, 2, 19], [2, 23], [47], [11, 53], [2, 2, 2, 73], [17, 47], [2, 79], [2, 2, 13], [53], [2, 2, 67], [2, 2, 2, 47], [13, 29], [2, 2, 41], [2, 29], [59], [2, 2, 2, 61], [61], [2, 31], [2, 13, 23], [2, 2, 2, 2, 2, 2], [2, 2, 43], [2, 13, 19], [67], [2, 2, 17], [2, 2, 2, 2, 11], [2, 2, 71], [71], [2, 11, 13], [73], [2, 37], [17, 17], [2, 2, 19], [2, 2, 2, 23], [2, 2, 73], [79], [11, 17], [2, 2, 47], [2, 41], [83], [2, 2, 2, 2, 2, 2, 2, 2, 2], [13, 23], [2, 43], [2, 97], [2, 2, 2, 11], [89], [2, 2, 2, 2, 19], [2, 2, 103], [2, 2, 23], [13, 73], [2, 47], [2, 101], [2, 11, 53], [97], [2, 2, 2, 2, 73], [2, 103], [2, 17, 47], [101], [11, 19], [103], [2, 2, 2, 13], [2, 2, 53], [2, 53]]
def ws_109 : List (List Nat) := [[], [2], [13, 17], [2, 2], [2, 2, 83], [2, 13, 17], [2, 2, 29], [2, 2, 2], [2, 59], [2, 2, 2, 83], [11], [11, 11], [13], [2, 2, 2, 29], [2, 2, 31], [2, 2, 2, 2], [17], [2, 2, 59], [19], [23, 53], [19, 47], [2, 11], [23], [2, 11, 11], [2, 67], [2, 13], [2, 2, 2, 17], [2, 2, 2, 2, 29], [29], [2, 2, 2, 31], [31], [2, 2, 2, 2, 2], [2, 71], [2, 17], [11, 23], [2, 2, 2, 59], [37], [2, 19], [2, 2, 37], [11, 73], [41], [17, 73], [43], [2, 2, 11], [13, 37], [2, 23], [47], [2, 2, 11, 11], [2, 79], [2, 2, 67], [2, 11, 37], [2, 2, 13], [53], [2, 2, 2, 2, 17], [2, 2, 41], [2, 2, 2, 2, 2, 29], [2, 83], [2, 29], [59], [13, 13], [61], [2, 31], [2, 2, 43], [2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 79], [2, 2, 71], [67], [2, 2, 17], [2, 89], [2, 11, 23], [71], [2, 2, 2, 2, 59], [73], [2, 37], [2, 2, 2, 23], [2, 2, 19], [2, 2, 101], [11, 17], [79], [11, 37], [13, 23], [2, 41], [83], [17, 37], [2, 97], [2, 43], [2, 2, 2, 79], [2, 2, 2, 11], [89], [2, 13, 37], [2, 11, 19], [2, 2, 23], [2, 101], [2, 47], [23, 61], [2, 2, 2, 11, 11], [97], [2, 2, 79], [2, 2, 2, 2, 13], [11, 19], [101], [2, 2, 11, 37], [103], [2, 2, 2, 13], [2, 107], [2, 53], [107], [2, 2, 2, 2, 2, 17]]
def ws_113 : List (List Nat) := [[], [2], [2, 2, 29], [2, 2], [2, 59], [2, 2, 2, 29], [2, 2, 11, 13], [2, 2, 2], [2, 61], [2, 2, 59], [11], [2, 2, 2, 2, 29], [13], [2, 2, 2, 11, 13], [2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2], [17], [2, 2, 61], [19], [2, 2, 2, 59], [2, 67], [2, 11], [23], [19, 31], [19, 37], [2, 13], [11, 23], [31, 41], [29], [11, 13], [31], [2, 2, 2, 2, 2], [2, 73], [2, 17], [2, 2, 37], [2, 2, 2, 61], [37], [2, 19], [2, 2, 2, 19], [2, 2, 2, 2, 59], [41], [2, 2, 67], [43], [2, 2, 11], [2, 79], [2, 23], [47], [2, 19, 31], [2, 2, 97], [29, 29], [2, 2, 41], [2, 2, 13], [53], [2, 11, 23], [2, 2, 2, 2, 67], [13, 13], [2, 2, 2, 2, 53], [2, 29], [59], [2, 11, 13], [61], [2, 31], [2, 2, 2, 2, 11], [2, 2, 2, 2, 2, 2], [2, 89], [2, 2, 73], [67], [2, 2, 17], [11, 109], [2, 2, 2, 37], [71], [2, 2, 2, 2, 61], [73], [2, 37], [2, 2, 47], [2, 2, 19], [2, 2, 2, 2, 2, 13], [2, 2, 2, 2, 19], [79], [13, 67], [2, 97], [2, 41], [83], [2, 2, 2, 67], [2, 2, 2, 53], [2, 43], [31, 83], [2, 2, 2, 11], [89], [2, 2, 79], [2, 2, 2, 2, 41], [2, 2, 23], [2, 103], [2, 47], [2, 2, 2, 2, 13], [11, 19], [97], [19, 23], [2, 2, 53], [17, 79], [101], [2, 2, 2, 41], [103], [2, 2, 2, 13], [2, 109], [2, 53], [107], [13, 17], [109], [17, 53], [2, 2, 13, 13], [2, 13, 13]]
def ws_127 : List (List Nat) := [[], [2], [2, 11, 29], [2, 2], [13, 59], [2, 2, 11, 29], [2, 67], [2, 2, 2], [2, 2, 2, 17], [17, 23], [11], [17, 53], [13], [2, 2, 67], [2, 71], [2, 2, 2, 2], [17], [2, 2, 2, 2, 17], [19], [2, 17, 23], [2, 2, 37], [2, 11], [23], [11, 83], [2, 2, 2, 19], [2, 13], [2, 2, 2, 2, 89], [2, 2, 2, 67], [29], [2, 2, 71], [31], [2, 2, 2, 2, 2], [31, 83], [2, 17], [17, 17], [2, 2, 2, 2, 2, 17], [37], [2, 19], [2, 83], [2, 2, 17, 23], [41], [13, 13], [43], [2, 2, 11], [2, 2, 43], [2, 23], [47], [2, 11, 83], [2, 2, 2, 2, 11], [2, 2, 2, 2, 19], [2, 89], [2, 2, 13], [53], [13, 53], [2, 2, 109], [19, 23], [2, 2, 2, 23], [2, 29], [59], [11, 17], [61], [2, 31], [13, 83], [2, 2, 2, 2, 2, 2], [11, 29], [17, 101], [67], [2, 2, 17], [17, 19], [11, 41], [71], [31, 31], [73], [2, 37], [2, 101], [2, 2, 19], [2, 2, 2, 89], [2, 2, 83], [79], [41, 67], [2, 2, 2, 2, 13], [2, 41], [83], [2, 13, 13], [2, 2, 53], [2, 43], [2, 107], [2, 2, 2, 11], [89], [2, 2, 2, 43], [2, 109], [2, 2, 23], [29, 47], [2, 47], [11, 101], [17, 43], [97], [2, 2, 2, 2, 2, 11], [2, 113], [13, 37], [101], [2, 2, 89], [103], [2, 2, 2, 13], [2, 2, 2, 29], [2, 53], [107], [2, 13, 53], [109], [2, 2, 2, 109], [2, 2, 13, 29], [17, 29], [113], [2, 2, 2, 2, 23], [2, 11, 11], [2, 2, 29], [2, 2, 61], [2, 59], [2, 13, 29], [13, 19], [11, 11], [2, 61], [13, 29], [2, 2, 31], [2, 11, 23], [11, 23]]
def S22 : List Nat := [2, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]
def factors130 : List (List Nat) := [[], [], [2], [], [2, 2], [], [], [], [2, 2, 2], [], [], [11], [], [13], [], [], [2, 2, 2, 2], [17], [], [19], [], [], [2, 11], [23], [], [], [2, 13], [], [], [29], [], [31], [2, 2, 2, 2, 2], [], [2, 17], [], [], [37], [2, 19], [], [], [41], [], [43], [2, 2, 11], [], [2, 23], [47], [], [], [], [], [2, 2, 13], [53], [], [], [], [], [2, 29], [59], [], [61], [2, 31], [], [2, 2, 2, 2, 2, 2], [], [], [67], [2, 2, 17], [], [], [71], [], [73], [2, 37], [], [2, 2, 19], [], [], [79], [], [], [2, 41], [83], [], [], [2, 43], [], [2, 2, 2, 11], [89], [], [], [2, 2, 23], [], [2, 47], [], [], [97], [], [], [], [101], [], [103], [2, 2, 2, 13], [], [2, 53], [107], [], [109], [], [], [], [113], [], [], [2, 2, 29], [], [2, 59], [], [], [11, 11], [2, 61], [], [2, 2, 31], [], [], [127], [2, 2, 2, 2, 2, 2, 2], [], []]

/-- Cumulative prime bases `S1 .. S21` matching the 22-step induction. -/
def S1  : List Nat := S0  ++ [29]
def S2  : List Nat := S1  ++ [31]
def S3  : List Nat := S2  ++ [37]
def S4  : List Nat := S3  ++ [41]
def S5  : List Nat := S4  ++ [43]
def S6  : List Nat := S5  ++ [47]
def S7  : List Nat := S6  ++ [53]
def S8  : List Nat := S7  ++ [59]
def S9  : List Nat := S8  ++ [61]
def S10 : List Nat := S9  ++ [67]
def S11 : List Nat := S10 ++ [71]
def S12 : List Nat := S11 ++ [73]
def S13 : List Nat := S12 ++ [79]
def S14 : List Nat := S13 ++ [83]
def S15 : List Nat := S14 ++ [89]
def S16 : List Nat := S15 ++ [97]
def S17 : List Nat := S16 ++ [101]
def S18 : List Nat := S17 ++ [103]
def S19 : List Nat := S18 ++ [107]
def S20 : List Nat := S19 ++ [109]
def S21 : List Nat := S20 ++ [113]

set_option maxRecDepth 2000 in
/-- Kernel-checked (`rfl`, zero `native_decide`) verification of all 22 smooth-shift steps
    with global `s_max = 2747`. -/
theorem step_29_ok  : checkStep S0  29  2747 ws_29  = true := rfl
theorem step_31_ok  : checkStep S1  31  2747 ws_31  = true := rfl
theorem step_37_ok  : checkStep S2  37  2747 ws_37  = true := rfl
theorem step_41_ok  : checkStep S3  41  2747 ws_41  = true := rfl
theorem step_43_ok  : checkStep S4  43  2747 ws_43  = true := rfl
theorem step_47_ok  : checkStep S5  47  2747 ws_47  = true := rfl
theorem step_53_ok  : checkStep S6  53  2747 ws_53  = true := rfl
theorem step_59_ok  : checkStep S7  59  2747 ws_59  = true := rfl
theorem step_61_ok  : checkStep S8  61  2747 ws_61  = true := rfl
theorem step_67_ok  : checkStep S9  67  2747 ws_67  = true := rfl
theorem step_71_ok  : checkStep S10 71  2747 ws_71  = true := rfl
theorem step_73_ok  : checkStep S11 73  2747 ws_73  = true := rfl
theorem step_79_ok  : checkStep S12 79  2747 ws_79  = true := rfl
theorem step_83_ok  : checkStep S13 83  2747 ws_83  = true := rfl
theorem step_89_ok  : checkStep S14 89  2747 ws_89  = true := rfl
theorem step_97_ok  : checkStep S15 97  2747 ws_97  = true := rfl
theorem step_101_ok : checkStep S16 101 2747 ws_101 = true := rfl
theorem step_103_ok : checkStep S17 103 2747 ws_103 = true := rfl
theorem step_107_ok : checkStep S18 107 2747 ws_107 = true := rfl
theorem step_109_ok : checkStep S19 109 2747 ws_109 = true := rfl
theorem step_113_ok : checkStep S20 113 2747 ws_113 = true := rfl
set_option maxRecDepth 2000 in
theorem step_127_ok : checkStep S21 127 2747 ws_127 = true := rfl

theorem S22_eq : S22 = S21 ++ [127] := rfl

theorem extend_clean_set {u q : Nat} {g : Nat → Bool} {S : List Nat}
    (hS : ∀ p ∈ S, 1 ≤ p ∧ Nat.gcd p u = 1 ∧ g p = true)
    (hq1 : 1 ≤ q) (hqcop : Nat.gcd q u = 1) (hqg : g q = true) :
    ∀ p ∈ S ++ [q], 1 ≤ p ∧ Nat.gcd p u = 1 ∧ g p = true := by
  intro p hp
  rcases List.mem_append.mp hp with hpS | hpq
  · exact hS p hpS
  · simp only [List.mem_singleton] at hpq
    subst hpq
    exact ⟨hq1, hqcop, hqg⟩

/-- All 28 primes in `S22 = {2, 11, 13, 17, 19, 23, 29, ..., 127}` are clean whenever
    `u >= 916`, all `q ∈ S22` are coprime to `u`, and the base set `S0` is clean. -/
theorem clean_S22_of_base {u : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g)
    (hu : 916 ≤ u)
    (hcop : ∀ q ∈ S22, Nat.gcd q u = 1)
    (hbase : ∀ q ∈ S0, g q = true) :
    ∀ p ∈ S22, 1 ≤ p ∧ Nat.gcd p u = 1 ∧ g p = true := by
  have hmax : 2747 < 3 * u := by omega
  have hS0 : ∀ p ∈ S0, 1 ≤ p ∧ Nat.gcd p u = 1 ∧ g p = true := by
    intro p hp
    have hp1 : 1 ≤ p := by
      simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at hp
      omega
    have hpS22 : p ∈ S22 := by
      simp only [S0, S22, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      omega
    exact ⟨hp1, hcop p hpS22, hbase p hp⟩
  have c29  : Nat.gcd 29  u = 1 := hcop 29  (by decide)
  have c31  : Nat.gcd 31  u = 1 := hcop 31  (by decide)
  have c37  : Nat.gcd 37  u = 1 := hcop 37  (by decide)
  have c41  : Nat.gcd 41  u = 1 := hcop 41  (by decide)
  have c43  : Nat.gcd 43  u = 1 := hcop 43  (by decide)
  have c47  : Nat.gcd 47  u = 1 := hcop 47  (by decide)
  have c53  : Nat.gcd 53  u = 1 := hcop 53  (by decide)
  have c59  : Nat.gcd 59  u = 1 := hcop 59  (by decide)
  have c61  : Nat.gcd 61  u = 1 := hcop 61  (by decide)
  have c67  : Nat.gcd 67  u = 1 := hcop 67  (by decide)
  have c71  : Nat.gcd 71  u = 1 := hcop 71  (by decide)
  have c73  : Nat.gcd 73  u = 1 := hcop 73  (by decide)
  have c79  : Nat.gcd 79  u = 1 := hcop 79  (by decide)
  have c83  : Nat.gcd 83  u = 1 := hcop 83  (by decide)
  have c89  : Nat.gcd 89  u = 1 := hcop 89  (by decide)
  have c97  : Nat.gcd 97  u = 1 := hcop 97  (by decide)
  have c101 : Nat.gcd 101 u = 1 := hcop 101 (by decide)
  have c103 : Nat.gcd 103 u = 1 := hcop 103 (by decide)
  have c107 : Nat.gcd 107 u = 1 := hcop 107 (by decide)
  have c109 : Nat.gcd 109 u = 1 := hcop 109 (by decide)
  have c113 : Nat.gcd 113 u = 1 := hcop 113 (by decide)
  have c127 : Nat.gcd 127 u = 1 := hcop 127 (by decide)
  have hS1  := extend_clean_set hS0  (by decide) c29  (checkStep_sound h S0  ws_29  hS0  hmax (by decide) c29  step_29_ok)
  have hS2  := extend_clean_set hS1  (by decide) c31  (checkStep_sound h S1  ws_31  hS1  hmax (by decide) c31  step_31_ok)
  have hS3  := extend_clean_set hS2  (by decide) c37  (checkStep_sound h S2  ws_37  hS2  hmax (by decide) c37  step_37_ok)
  have hS4  := extend_clean_set hS3  (by decide) c41  (checkStep_sound h S3  ws_41  hS3  hmax (by decide) c41  step_41_ok)
  have hS5  := extend_clean_set hS4  (by decide) c43  (checkStep_sound h S4  ws_43  hS4  hmax (by decide) c43  step_43_ok)
  have hS6  := extend_clean_set hS5  (by decide) c47  (checkStep_sound h S5  ws_47  hS5  hmax (by decide) c47  step_47_ok)
  have hS7  := extend_clean_set hS6  (by decide) c53  (checkStep_sound h S6  ws_53  hS6  hmax (by decide) c53  step_53_ok)
  have hS8  := extend_clean_set hS7  (by decide) c59  (checkStep_sound h S7  ws_59  hS7  hmax (by decide) c59  step_59_ok)
  have hS9  := extend_clean_set hS8  (by decide) c61  (checkStep_sound h S8  ws_61  hS8  hmax (by decide) c61  step_61_ok)
  have hS10 := extend_clean_set hS9  (by decide) c67  (checkStep_sound h S9  ws_67  hS9  hmax (by decide) c67  step_67_ok)
  have hS11 := extend_clean_set hS10 (by decide) c71  (checkStep_sound h S10 ws_71  hS10 hmax (by decide) c71  step_71_ok)
  have hS12 := extend_clean_set hS11 (by decide) c73  (checkStep_sound h S11 ws_73  hS11 hmax (by decide) c73  step_73_ok)
  have hS13 := extend_clean_set hS12 (by decide) c79  (checkStep_sound h S12 ws_79  hS12 hmax (by decide) c79  step_79_ok)
  have hS14 := extend_clean_set hS13 (by decide) c83  (checkStep_sound h S13 ws_83  hS13 hmax (by decide) c83  step_83_ok)
  have hS15 := extend_clean_set hS14 (by decide) c89  (checkStep_sound h S14 ws_89  hS14 hmax (by decide) c89  step_89_ok)
  have hS16 := extend_clean_set hS15 (by decide) c97  (checkStep_sound h S15 ws_97  hS15 hmax (by decide) c97  step_97_ok)
  have hS17 := extend_clean_set hS16 (by decide) c101 (checkStep_sound h S16 ws_101 hS16 hmax (by decide) c101 step_101_ok)
  have hS18 := extend_clean_set hS17 (by decide) c103 (checkStep_sound h S17 ws_103 hS17 hmax (by decide) c103 step_103_ok)
  have hS19 := extend_clean_set hS18 (by decide) c107 (checkStep_sound h S18 ws_107 hS18 hmax (by decide) c107 step_107_ok)
  have hS20 := extend_clean_set hS19 (by decide) c109 (checkStep_sound h S19 ws_109 hS19 hmax (by decide) c109 step_109_ok)
  have hS21 := extend_clean_set hS20 (by decide) c113 (checkStep_sound h S20 ws_113 hS20 hmax (by decide) c113 step_113_ok)
  have hS22 := extend_clean_set hS21 (by decide) c127 (checkStep_sound h S21 ws_127 hS21 hmax (by decide) c127 step_127_ok)
  rw [S22_eq]
  exact hS22

/-- Checker that `factors130` provides a valid `S22`-factorization for every `s ∈ [1, 130]`
    coprime to `105`. -/
def checkFactors130Aux (idx : Nat) : List (List Nat) → Bool
  | [] => true
  | fs :: rest =>
    (if 1 ≤ idx && Nat.gcd idx 105 == 1 then
      fs.all (fun p => S22.contains p) && decide (prodList fs = idx)
     else true) &&
    checkFactors130Aux (idx + 1) rest

def checkFactors130 : Bool :=
  decide (factors130.length = 131) && checkFactors130Aux 0 factors130

set_option maxRecDepth 2000 in
theorem factors130_ok : checkFactors130 = true := rfl

theorem checkFactors130Aux_get :
    ∀ {idx : Nat} {ls : List (List Nat)},
      checkFactors130Aux idx ls = true →
      ∀ s : Nat, idx ≤ s → s < idx + ls.length → 1 ≤ s → Nat.gcd s 105 = 1 →
        ∃ fs : List Nat, (∀ p ∈ fs, p ∈ S22) ∧ prodList fs = s := by
  intro idx ls hchk
  induction ls generalizing idx with
  | nil =>
    intro s h1 h2 _ _
    simp at h2
    omega
  | cons fs rest ih =>
    intro s h1 h2 hs1 hcop
    simp only [checkFactors130Aux, Bool.and_eq_true] at hchk
    by_cases heq : s = idx
    · subst heq
      have hcur := hchk.1
      simp [hs1, hcop] at hcur
      exact ⟨fs, hcur.1, hcur.2⟩
    · have hlt1 : idx + 1 ≤ s := by omega
      have hlt2 : s < (idx + 1) + rest.length := by simp at h2; omega
      exact ih hchk.2 s hlt1 hlt2 hs1 hcop

/-- **Block 1 General Theorem**: For any odd `u >= 916` divisible by `105` (`3, 5, 7 ∣ u`),
    if every prime in `S22` is coprime to `u` and the base set `{2, 11, 13, 17, 19, 23}`
    is clean, then every `s ∈ [1, 130]` coprime to `u` is clean (`g s = true`).
    Note: This proves `[1, 130] ⊆ C` (`g s = true`), NOT `IsStabilizer` (`H`). -/
theorem clean_upto_130_general {u : Nat} {g : Nat → Bool}
    (h : IsValidColoring u g)
    (hu : 916 ≤ u)
    (h105 : 105 ∣ u)
    (hcop : ∀ q ∈ S22, Nat.gcd q u = 1)
    (hbase : ∀ q ∈ S0, g q = true) :
    ∀ s : Nat, 1 ≤ s → s ≤ 130 → Nat.gcd s u = 1 → g s = true := by
  have hS22 := clean_S22_of_base h hu hcop hbase
  have hchk := factors130_ok
  simp only [checkFactors130, Bool.and_eq_true, decide_eq_true_eq] at hchk
  intro s hs1 hs130 hscop
  have hscop105 : Nat.gcd s 105 = 1 := coprime_of_dvd_right h105 hscop
  have hslt : s < 0 + factors130.length := by omega
  obtain ⟨fs, hmem, hprod⟩ := checkFactors130Aux_get hchk.2 s (Nat.zero_le s) hslt hs1 hscop105
  have hlt4 : prodList fs < 4 * u := by rw [hprod]; omega
  obtain ⟨_, _, hclean⟩ := prodList_clean h S22 hS22 fs hmem hlt4
  rw [hprod] at hclean
  exact hclean

theorem S22_bound_and_coprime105 :
    ∀ q ∈ S22, 1 ≤ q ∧ q ≤ 127 ∧ Nat.gcd q 105 = 1 := by
  intro q hq
  have hall : S22.all (fun x => decide (1 ≤ x) && decide (x ≤ 127) && decide (Nat.gcd x 105 = 1)) = true := rfl
  have h1 := List.all_eq_true.mp hall q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

/-- **Block 1 Main Corollary (`pmin_gt_130_of_105p`)**:
    For any prime `p > 420`, `u = 105 * p`, and valid coloring `g` with `p_min(u) >= 29`,
    every `s ∈ [1, 130]` coprime to `105 * p` satisfies `g s = true` (hence `p_min(105p) >= 131`).
    Note: Proves `[1, 130] ⊆ C`, NOT `IsStabilizer` (`H`). -/
theorem pmin_gt_130_of_105p {p : Nat} {g : Nat → Bool}
    (hp : IsPrime p)
    (hp420 : 420 < p)
    (h : IsValidColoring (105 * p) g)
    (hmin29 : ∀ m : Nat, 1 ≤ m → m < 29 → Nat.gcd m (105 * p) = 1 → g m = true) :
    ∀ s : Nat, 1 ≤ s → s ≤ 130 → Nat.gcd s (105 * p) = 1 → g s = true := by
  have hu : 916 ≤ 105 * p := by omega
  have h105 : 105 ∣ 105 * p := Nat.dvd_mul_right 105 p
  have hcop : ∀ q ∈ S22, Nat.gcd q (105 * p) = 1 := by
    intro q hq
    obtain ⟨hq1, hq127, hq105⟩ := S22_bound_and_coprime105 q hq
    have hqp : Nat.gcd q p = 1 := coprime_of_prime_lt hp hq1 (by omega)
    rw [Nat.gcd_comm]
    exact coprime_mul_left (by rw [Nat.gcd_comm]; exact hq105) (by rw [Nat.gcd_comm]; exact hqp)
  have hbase : ∀ q ∈ S0, g q = true := by
    intro q hq
    have hq_bounds : 1 ≤ q ∧ q < 29 ∧ q ∈ S22 := by
      simp only [S0, S22, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      omega
    exact hmin29 q hq_bounds.1 hq_bounds.2.1 (hcop q hq_bounds.2.2)
  exact clean_upto_130_general h hu h105 hcop hbase

/-- Immediate restatement: any dirty integer coprime to `105 * p` is at least `131`. -/
theorem pmin_ge_131_of_105p {p m : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hp420 : 420 < p)
    (h : IsValidColoring (105 * p) g)
    (hmin29 : ∀ k : Nat, 1 ≤ k → k < 29 → Nat.gcd k (105 * p) = 1 → g k = true)
    (hm1 : 1 ≤ m) (hmcop : Nat.gcd m (105 * p) = 1) (hmdirty : g m = false) :
    131 ≤ m := by
  apply Classical.byContradiction
  intro hlt
  have hclean := pmin_gt_130_of_105p hp hp420 h hmin29 m hm1 (by omega) hmcop
  rw [hclean] at hmdirty
  cases hmdirty

/-! ## Section 3: Block 2 — 5-Line Pigeonhole Theorem (`pigeonhole_pmin_sq_lt_3u`) -/

/-- Count of integers `m ∈ {1, ..., N}` coprime to `u`. -/
def phi_u (u : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => phi_u u n + if Nat.gcd (n + 1) u = 1 then 1 else 0

/-- Non-empty positive list `[1, 2, ..., N]`. -/
def posRange (N : Nat) : List Nat :=
  (List.range N).map (· + 1)

theorem posRange_succ (N : Nat) : posRange (N + 1) = posRange N ++ [N + 1] := by
  simp [posRange, List.range_succ, List.map_append]

theorem posRange_length (N : Nat) : (posRange N).length = N := by
  simp [posRange]

theorem mem_posRange {N x : Nat} : x ∈ posRange N ↔ 1 ≤ x ∧ x ≤ N := by
  simp only [posRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

theorem posRange_nodup : ∀ N : Nat, (posRange N).Nodup := by
  intro N
  induction N with
  | zero => simp [posRange]
  | succ N ih =>
    rw [posRange_succ]
    refine List.nodup_append.mpr ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    have hle := (mem_posRange.mp ha).2
    omega

theorem filter_posRange_length_eq_phi_u (u : Nat) :
    ∀ N : Nat, ((posRange N).filter (fun m => decide (Nat.gcd m u = 1))).length = phi_u u N := by
  intro N
  induction N with
  | zero => simp [posRange, phi_u]
  | succ N ih =>
    rw [posRange_succ, List.filter_append, List.length_append, ih]
    simp only [phi_u, List.filter_cons, List.filter_nil]
    by_cases h : Nat.gcd (N + 1) u = 1
    · simp [h]
    · simp [h]

theorem nodup_filter_aux {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnod
    obtain ⟨hnot, htnod⟩ := List.nodup_cons.mp hnod
    simp only [List.filter_cons]
    cases p a
    · exact ih htnod
    · refine List.nodup_cons.mpr ⟨?_, ih htnod⟩
      intro ha
      exact hnot (List.mem_filter.mp ha).1

theorem nodup_map_on_aux {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
    intro hinj hnod
    obtain ⟨hnot, htnod⟩ := List.nodup_cons.mp hnod
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih (fun x hx y hy => hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy)) htnod⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have heq : y = a := hinj y (List.Mem.tail a hy) a (List.Mem.head t) hfy
    subst heq
    exact hnot hy

/-- Length bound for a duplicate-free sublist of a list. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _
    exact Nat.zero_le _
  | cons a t ih =>
    intro l2 hnod hsub
    have ha : a ∈ l2 := hsub a (List.Mem.head t)
    have hnod_t : t.Nodup := (List.nodup_cons.mp hnod).2
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnod).1
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not_t (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.Mem.tail a hx))
    have hlen' : t.length ≤ (l2.erase a).length := ih hnod_t hsub'
    have herase : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha
    have hpos : 1 ≤ l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- Involution Pigeonhole Principle:
    If `f` is an involution on a duplicate-free list `S`, and `2 * |(S.filter A)| > |S|`,
    then there exists `m ∈ S` with `A m = true` and `A (f m) = true`. -/
theorem involution_pigeonhole {S : List Nat} {f : Nat → Nat} {A : Nat → Bool}
    (hnod : S.Nodup)
    (hclosed : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hbig : S.length < 2 * (S.filter A).length) :
    ∃ m ∈ S, A m = true ∧ A (f m) = true := by
  apply Classical.byContradiction
  intro hno
  let B := S.filter A
  let B' := B.map f
  have hB_sub : ∀ x ∈ B, x ∈ S := fun x hx => (List.mem_filter.mp hx).1
  have hB_A : ∀ x ∈ B, A x = true := fun x hx => (List.mem_filter.mp hx).2
  have hB_nod : B.Nodup := nodup_filter_aux A hnod
  have hB'_nod : B'.Nodup := by
    refine nodup_map_on_aux ?_ hB_nod
    intro x hx y hy hxy
    have hxS := hB_sub x hx
    have hyS := hB_sub y hy
    calc x = f (f x) := (hinv x hxS).symm
      _ = f (f y) := by rw [hxy]
      _ = y := hinv y hyS
  have hdisj : ∀ x ∈ B, ∀ y ∈ B', x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    obtain ⟨m, hmB, hfm⟩ := List.mem_map.mp hy
    have hmS := hB_sub m hmB
    have hmA := hB_A m hmB
    have hfmA : A (f m) = true := by rw [hfm]; exact hB_A x hx
    exact hno ⟨m, hmS, hmA, hfmA⟩
  have hBB'_nod : (B ++ B').Nodup := List.nodup_append.mpr ⟨hB_nod, hB'_nod, hdisj⟩
  have hBB'_sub : ∀ z ∈ B ++ B', z ∈ S := by
    intro z hz
    rcases List.mem_append.mp hz with hzB | hzB'
    · exact hB_sub z hzB
    · obtain ⟨m, hmB, rfl⟩ := List.mem_map.mp hzB'
      exact hclosed m (hB_sub m hmB)
  have hle := nodup_length_le_of_subset hBB'_nod hBB'_sub
  rw [List.length_append, List.length_map] at hle
  change (S.filter A).length + (S.filter A).length ≤ S.length at hle
  omega

/-- Existence of the modular partner `n ∈ [1, P - 1]` satisfying `(m * n + u) % P = 0`. -/
theorem exists_mod_partner {u P m : Nat}
    (hP : IsPrime P) (hcop : Nat.gcd P u = 1) (hm1 : 1 ≤ m) (hmlt : m < P) :
    ∃ n : Nat, 1 ≤ n ∧ n < P ∧ (m * n + u) % P = 0 := by
  have hmcop : Nat.gcd m P = 1 := coprime_of_prime_lt hP hm1 hmlt
  obtain ⟨x, y, hxy⟩ := bezout_nat P m
  rw [hmcop] at hxy
  have hPpos : (0 : Int) < (P : Int) := by have := hP.1; omega
  let z : Int := (-(u : Int) * x) % (P : Int)
  have hz_nonneg : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have hz_lt : z < (P : Int) := Int.emod_lt_of_pos _ hPpos
  let n : Nat := z.toNat
  have hn_cast : (n : Int) = z := Int.toNat_of_nonneg hz_nonneg
  have hn_lt : n < P := by omega
  have hz_mod : (P : Int) ∣ z - (-(u : Int) * x) := by
    have hdiv : (P : Int) * ((-(u : Int) * x) / (P : Int)) + z = -(u : Int) * x :=
      Int.mul_ediv_add_emod (-(u : Int) * x) (P : Int)
    refine ⟨-((-(u : Int) * x) / (P : Int)), ?_⟩
    have hneg : (P : Int) * -((-(u : Int) * x) / (P : Int)) = -((P : Int) * ((-(u : Int) * x) / (P : Int))) :=
      Int.mul_neg _ _
    omega
  have hmul_eq : (m : Int) * (-(u : Int) * x) + (u : Int) = (u : Int) * y * (P : Int) := by
    have hxm : x * (m : Int) = 1 - y * (P : Int) := by omega
    calc (m : Int) * (-(u : Int) * x) + (u : Int)
        = -(u : Int) * (x * (m : Int)) + (u : Int) := by ac_rfl
      _ = -(u : Int) * (1 - y * (P : Int)) + (u : Int) := by rw [hxm]
      _ = (u : Int) * y * (P : Int) := by
          rw [Int.mul_sub, Int.mul_one]
          have e : -(u : Int) * (y * (P : Int)) = -((u : Int) * y * (P : Int)) := by
            rw [Int.neg_mul, Int.mul_assoc]
          rw [e]; omega
  have hdiff : ((m * n + u : Nat) : Int) =
      (m : Int) * (z - (-(u : Int) * x)) + ((m : Int) * (-(u : Int) * x) + (u : Int)) := by
    simp only [Int.natCast_add, Int.natCast_mul, hn_cast]
    rw [Int.mul_sub]
    omega
  have hdvd_int : (P : Int) ∣ ((m * n + u : Nat) : Int) := by
    rw [hdiff, hmul_eq]
    exact Int.dvd_add (Int.dvd_trans hz_mod (Int.dvd_mul_left _ _)) (Int.dvd_mul_left _ _)
  have hdvd_nat : P ∣ m * n + u := nat_dvd_of_int_dvd hdvd_int
  have hmod0 : (m * n + u) % P = 0 := Nat.mod_eq_zero_of_dvd hdvd_nat
  have hn1 : 1 ≤ n := by
    by_cases hn0 : n = 0
    · exfalso
      rw [hn0, Nat.mul_zero, Nat.zero_add] at hdvd_nat
      have hgcd : Nat.gcd P u = P := Nat.gcd_eq_left hdvd_nat
      have := hP.1
      omega
    · omega
  exact ⟨n, hn1, hn_lt, hmod0⟩

theorem mod_partner_unique {u P m n1 n2 : Nat}
    (hP : IsPrime P) (hm1 : 1 ≤ m) (hmlt : m < P)
    (hn1_1 : 1 ≤ n1) (hn1_lt : n1 < P) (h1 : (m * n1 + u) % P = 0)
    (hn2_1 : 1 ≤ n2) (hn2_lt : n2 < P) (h2 : (m * n2 + u) % P = 0) :
    n1 = n2 := by
  have hd1 : P ∣ m * n1 + u := Nat.dvd_of_mod_eq_zero h1
  have hd2 : P ∣ m * n2 + u := Nat.dvd_of_mod_eq_zero h2
  have hnot_m : ¬ P ∣ m := fun h => by have := Nat.le_of_dvd hm1 h; omega
  rcases Nat.le_total n1 n2 with hle | hle
  · have hsub : (m * n2 + u) - (m * n1 + u) = m * (n2 - n1) := by
      rw [Nat.mul_sub_left_distrib]
      have : m * n1 ≤ m * n2 := Nat.mul_le_mul_left m hle
      omega
    have hdsub : P ∣ m * (n2 - n1) := by
      rw [← hsub]
      exact Nat.dvd_sub hd2 hd1
    rcases prime_dvd_mul hP hdsub with hm | hdiff
    · exact absurd hm hnot_m
    · cases h0 : n2 - n1 with
      | zero => omega
      | succ k =>
        rw [h0] at hdiff
        have := Nat.le_of_dvd (Nat.succ_pos k) hdiff
        omega
  · have hsub : (m * n1 + u) - (m * n2 + u) = m * (n1 - n2) := by
      rw [Nat.mul_sub_left_distrib]
      have : m * n2 ≤ m * n1 := Nat.mul_le_mul_left m hle
      omega
    have hdsub : P ∣ m * (n1 - n2) := by
      rw [← hsub]
      exact Nat.dvd_sub hd1 hd2
    rcases prime_dvd_mul hP hdsub with hm | hdiff
    · exact absurd hm hnot_m
    · cases h0 : n1 - n2 with
      | zero => omega
      | succ k =>
        rw [h0] at hdiff
        have := Nat.le_of_dvd (Nat.succ_pos k) hdiff
        omega

/-- **Block 2 Core Theorem (`pigeonhole_pmin_sq_lt_3u`)**:
    For any valid coloring `g` mod odd `u >= 3` and dirty prime `P` coprime to `u`
    with `P^2 < 3u` such that all `m ∈ [1, P-1]` coprime to `u` are clean,
    we have `2 * phi_u u (P - 1) <= P - 1`.
    (Note: `3 ∤ u` is not even needed here; it is only used in the `omega(u) <= 4` corollary.) -/
theorem pigeonhole_pmin_sq_lt_3u
    (u P : Nat) (g : Nat → Bool)
    (hval : IsValidColoring u g)
    (hP : IsPrime P)
    (hcop : Nat.gcd P u = 1)
    (hsq : P * P < 3 * u)
    (hmin : ∀ m : Nat, 1 ≤ m → m < P → Nat.gcd m u = 1 → g m = true)
    (hdirty : g P = false) :
    2 * phi_u u (P - 1) ≤ P - 1 := by
  apply Classical.byContradiction
  intro hgt
  let S := posRange (P - 1)
  let A : Nat → Bool := fun m => decide (Nat.gcd m u = 1)
  have hSlen : S.length = P - 1 := posRange_length (P - 1)
  have hAlen : (S.filter A).length = phi_u u (P - 1) := filter_posRange_length_eq_phi_u u (P - 1)
  have hbig : S.length < 2 * (S.filter A).length := by omega
  let f : Nat → Nat := fun m =>
    if hm : 1 ≤ m ∧ m < P then
      Classical.choose (exists_mod_partner hP hcop hm.1 hm.2)
    else 0
  have hf_spec : ∀ m, 1 ≤ m → m < P → 1 ≤ f m ∧ f m < P ∧ (m * f m + u) % P = 0 := by
    intro m hm1 hmlt
    have hm : 1 ≤ m ∧ m < P := ⟨hm1, hmlt⟩
    simp only [f, hm]
    exact Classical.choose_spec (exists_mod_partner hP hcop hm1 hmlt)
  have hclosed : ∀ x ∈ S, f x ∈ S := by
    intro x hx
    obtain ⟨hx1, hxle⟩ := mem_posRange.mp hx
    have hP2 := hP.1
    obtain ⟨hfx1, hfxlt, _⟩ := hf_spec x hx1 (by omega)
    exact mem_posRange.mpr ⟨hfx1, by omega⟩
  have hinv : ∀ x ∈ S, f (f x) = x := by
    intro x hx
    obtain ⟨hx1, hxle⟩ := mem_posRange.mp hx
    have hP2 := hP.1
    have hxlt : x < P := by omega
    obtain ⟨hfx1, hfxlt, hfxmod⟩ := hf_spec x hx1 hxlt
    obtain ⟨hffx1, hffxlt, hffxmod⟩ := hf_spec (f x) hfx1 hfxlt
    have hfxmod' : (f x * x + u) % P = 0 := by rw [Nat.mul_comm]; exact hfxmod
    exact mod_partner_unique hP hfx1 hfxlt hffx1 hffxlt hffxmod hx1 hxlt hfxmod'
  obtain ⟨m, hmS, hmA, hfmA⟩ := involution_pigeonhole (posRange_nodup (P - 1)) hclosed hinv hbig
  obtain ⟨hm1, hmle⟩ := mem_posRange.mp hmS
  have hP2 := hP.1
  have hmlt : m < P := by omega
  obtain ⟨hn1, hnlt, hmod0⟩ := hf_spec m hm1 hmlt
  let n := f m
  have hmcop : Nat.gcd m u = 1 := of_decide_eq_true hmA
  have hncop : Nat.gcd n u = 1 := of_decide_eq_true hfmA
  have hgm : g m = true := hmin m hm1 hmlt hmcop
  have hgn : g n = true := hmin n hn1 hnlt hncop
  have hmn1 : 1 ≤ m * n := Nat.mul_le_mul hm1 hn1
  have hmn_lt_sq : m * n < P * P := Nat.mul_lt_mul_of_lt_of_lt hmlt hnlt
  have hmn3 : m * n < 3 * u := Nat.lt_trans hmn_lt_sq hsq
  have hmn4 : m * n < 4 * u := by omega
  have hmncop : Nat.gcd (m * n) u = 1 := coprime_mul_left hmcop hncop
  have hgmn : g (m * n) = true := by
    rw [hval.mul_clean m n hm1 hn1 hmcop hncop hmn4, hgm, hgn]
    rfl
  have hdvd : P ∣ m * n + u := Nat.dvd_of_mod_eq_zero hmod0
  have hgP : g P = true := smooth_shift_clean hval hmn1 hmn3 hmncop hgmn hdvd
  rw [hgP] at hdirty
  cases hdirty

/-! ## Section 4: Block 2 Corollary — Exact Inclusion-Exclusion for `omega(u) <= 4, 3 ∤ u` -/

/-- Count of integers `m ∈ {1, ..., X}` not divisible by any `q ∈ L`. -/
def notDivAll (L : List Nat) (m : Nat) : Bool :=
  L.all (fun q => decide (¬ q ∣ m))

def countNotDiv (L : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countNotDiv L n + if notDivAll L (n + 1) then 1 else 0

/-- Exact recursive inclusion-exclusion sum over `L`. -/
def ieSum : List Nat → Nat → Int
  | [], X => (X : Int)
  | q :: qs, X => ieSum qs X - ieSum qs (X / q)

/-- Product `D(L) = ∏ q` and totient numerator `Φ(L) = ∏ (q - 1)`. -/
def prodD : List Nat → Int
  | [] => 1
  | q :: qs => (q : Int) * prodD qs

def prodPhi : List Nat → Int
  | [] => 1
  | q :: qs => ((q - 1 : Nat) : Int) * prodPhi qs

/-- If `∀ p, IsPrime p → p ∣ u → p ∈ L`, then `notDivAll L m = true → gcd(m, u) = 1`. -/
theorem coprime_of_notDivAll {u m : Nat} {L : List Nat}
    (hfac : ∀ p : Nat, IsPrime p → p ∣ u → p ∈ L)
    (hnd : notDivAll L m = true) :
    Nat.gcd m u = 1 := by
  by_cases h1 : Nat.gcd m u = 1
  · exact h1
  · exfalso
    have hge2 : 2 ≤ Nat.gcd m u := by
      cases h0 : Nat.gcd m u with
      | zero =>
        have hu0 : u = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
        have h2dvd : 2 ∣ u := by rw [hu0]; exact Nat.dvd_zero 2
        have h2p : IsPrime 2 := by
          refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
          have hdle := Nat.le_of_dvd (by decide) hd
          have hdpos : 1 ≤ d := by cases d with | zero => simp at hd | succ _ => omega
          omega
        have h2L : 2 ∈ L := hfac 2 h2p h2dvd
        have h2nd : ¬ 2 ∣ m := of_decide_eq_true (List.all_eq_true.mp hnd 2 h2L)
        have hm0 : m = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
        exact False.elim (h2nd (by rw [hm0]; exact Nat.dvd_zero 2))
      | succ k =>
        cases k with
        | zero => exact False.elim (h1 h0)
        | succ _ => omega
    obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd (Nat.gcd m u) hge2
    have hpm : p ∣ m := Nat.dvd_trans hpdvd (Nat.gcd_dvd_left m u)
    have hpu : p ∣ u := Nat.dvd_trans hpdvd (Nat.gcd_dvd_right m u)
    have hpL : p ∈ L := hfac p hp hpu
    have hnot : ¬ p ∣ m := of_decide_eq_true (List.all_eq_true.mp hnd p hpL)
    exact hnot hpm

theorem countNotDiv_le_phi_u {u : Nat} {L : List Nat}
    (hfac : ∀ p : Nat, IsPrime p → p ∣ u → p ∈ L) :
    ∀ X : Nat, countNotDiv L X ≤ phi_u u X := by
  intro X
  induction X with
  | zero => exact Nat.le_refl 0
  | succ X ih =>
    simp only [countNotDiv, phi_u]
    cases hnd : notDivAll L (X + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have hcop := coprime_of_notDivAll hfac hnd
      simp [hcop]
      omega

/-- Key recurrence for `countNotDiv`: when `q` is prime and coprime to all primes in `qs`,
    `countNotDiv (q :: qs) X + countNotDiv qs (X / q) = countNotDiv qs X`. -/
theorem countNotDiv_cons_add {q : Nat} {qs : List Nat}
    (hq : IsPrime q)
    (hqs : ∀ p ∈ qs, IsPrime p ∧ p ≠ q) :
    ∀ X : Nat, countNotDiv (q :: qs) X + countNotDiv qs (X / q) = countNotDiv qs X := by
  intro X
  induction X with
  | zero =>
    simp [countNotDiv]
  | succ X ih =>
    simp only [countNotDiv]
    have hq_pos : 0 < q := by have := hq.1; omega
    by_cases hdiv : q ∣ (X + 1)
    · have hnd_q : notDivAll (q :: qs) (X + 1) = false := by
        simp [notDivAll, hdiv]
      obtain ⟨k, hk⟩ := hdiv
      have hk_pos : 1 ≤ k := by
        cases k with
        | zero => omega
        | succ _ => omega
      have hdiv_succ : (X + 1) / q = k := by
        rw [hk, Nat.mul_div_cancel_left k hq_pos]
      have hdiv_prev : X / q = k - 1 := by
        have hX : X = q * (k - 1) + (q - 1) := by
          have : q * k = q * (k - 1) + q := by
            cases k with
            | zero => omega
            | succ k' => simp [Nat.mul_succ]
          omega
        rw [hX, Nat.mul_add_div hq_pos]
        have : (q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
        omega
      have hnd_eq : notDivAll qs (X + 1) = notDivAll qs k := by
        suffices h : ∀ l : List Nat, (∀ p ∈ l, IsPrime p ∧ p ≠ q) →
            notDivAll l (q * k) = notDivAll l k by
          rw [hk]; exact h qs hqs
        intro l hl
        induction l with
        | nil => rfl
        | cons p ps ih_l =>
          obtain ⟨hp, hpne⟩ := hl p (List.Mem.head ps)
          have hps := ih_l (fun r hr => hl r (List.Mem.tail p hr))
          simp only [notDivAll, List.all_cons] at hps ⊢
          rw [hps]
          congr 1
          have hiff : (¬ p ∣ q * k) ↔ (¬ p ∣ k) := by
            constructor
            · intro h hpk; exact h (Nat.dvd_trans hpk (Nat.dvd_mul_left k q))
            · intro h hpg
              rcases prime_dvd_mul hp hpg with hpq | hpk
              · rcases hq.2 p hpq with h1 | heq
                · have := hp.1; omega
                · exact hpne heq
              · exact h hpk
          by_cases hpk : p ∣ k
          · have : p ∣ q * k := Nat.dvd_trans hpk (Nat.dvd_mul_left k q)
            simp [hpk, this]
          · have : ¬ p ∣ q * k := hiff.mpr hpk
            simp [hpk, this]
      have hcnt_succ : countNotDiv qs ((X + 1) / q) =
          countNotDiv qs (X / q) + if notDivAll qs k then 1 else 0 := by
        rw [hdiv_succ, hdiv_prev]
        cases k with
        | zero => omega
        | succ k' => simp [countNotDiv]
      rw [hnd_q, hcnt_succ, hnd_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have hnd_eq : notDivAll (q :: qs) (X + 1) = notDivAll qs (X + 1) := by
        simp [notDivAll, hdiv]
      have hdiv_eq : (X + 1) / q = X / q := by
        have hmod_ne : (X + 1) % q ≠ 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
        have h1 := Nat.div_add_mod X q
        have hlt1 := Nat.mod_lt X hq_pos
        have hstep : X % q + 1 < q := by
          by_cases he : X % q + 1 = q
          · exfalso
            have : (X + 1) % q = 0 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by have := hq.1; omega : 1 < q), he, Nat.mod_self]
            exact hmod_ne this
          · omega
        have hX1 : X + 1 = q * (X / q) + (X % q + 1) := by omega
        calc (X + 1) / q
            = (q * (X / q) + (X % q + 1)) / q := by rw [hX1]
          _ = X / q + (X % q + 1) / q := Nat.mul_add_div hq_pos (X / q) (X % q + 1)
          _ = X / q + 0 := by rw [Nat.div_eq_of_lt hstep]
          _ = X / q := Nat.add_zero _
      rw [hnd_eq, hdiv_eq]
      omega

/-- Exact identity: `(countNotDiv L X : Int) = ieSum L X` for duplicate-free prime lists `L`. -/
theorem countNotDiv_eq_ieSum :
    ∀ (L : List Nat), L.Nodup → (∀ p ∈ L, IsPrime p) →
      ∀ X : Nat, (countNotDiv L X : Int) = ieSum L X := by
  intro L
  induction L with
  | nil =>
    intro _ _ X
    induction X with
    | zero => rfl
    | succ X ih =>
      simp only [countNotDiv, notDivAll, List.all_nil, ↓reduceIte, ieSum] at ih ⊢
      omega
  | cons q qs ih =>
    intro hnod hpr X
    obtain ⟨hq_not, hqs_nod⟩ := List.nodup_cons.mp hnod
    have hq : IsPrime q := hpr q (List.Mem.head qs)
    have hqs_pr : ∀ p ∈ qs, IsPrime p := fun p hp => hpr p (List.Mem.tail q hp)
    have hqs_ne : ∀ p ∈ qs, IsPrime p ∧ p ≠ q := fun p hp =>
      ⟨hqs_pr p hp, fun heq => hq_not (heq ▸ hp)⟩
    have hrec := countNotDiv_cons_add hq hqs_ne X
    have ih1 := ih hqs_nod hqs_pr X
    have ih2 := ih hqs_nod hqs_pr (X / q)
    simp only [ieSum]
    omega

/-- Error coefficients `(a_k, b_k)` for `-a_k * D(L) <= D(L) * ieSum L X - Φ(L) * X <= b_k * D(L)`. -/
def errLow : Nat → Int
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | _ => 7

def errHigh : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | _ => 8

theorem prodD_pos : ∀ L : List Nat, (∀ q ∈ L, 1 ≤ q) → 0 < prodD L := by
  intro L
  induction L with
  | nil => intro _; simp [prodD]
  | cons q qs ih =>
    intro h
    have hq : 1 ≤ q := h q (List.Mem.head qs)
    have hqs : 0 < prodD qs := ih (fun r hr => h r (List.Mem.tail q hr))
    simp only [prodD]
    exact Int.mul_pos (by omega) hqs

theorem prodPhi_le_prodD : ∀ L : List Nat, (∀ q ∈ L, 1 ≤ q) → 0 ≤ prodPhi L ∧ prodPhi L ≤ prodD L := by
  intro L
  induction L with
  | nil => intro _; simp [prodPhi, prodD]
  | cons q qs ih =>
    intro h
    have hq : 1 ≤ q := h q (List.Mem.head qs)
    obtain ⟨h1, h2⟩ := ih (fun r hr => h r (List.Mem.tail q hr))
    simp only [prodPhi, prodD]
    constructor
    · exact Int.mul_nonneg (by omega) h1
    · have hqle : ((q - 1 : Nat) : Int) ≤ (q : Int) := by omega
      have step1 : ((q - 1 : Nat) : Int) * prodPhi qs ≤ ((q - 1 : Nat) : Int) * prodD qs :=
        Int.mul_le_mul_of_nonneg_left h2 (by omega)
      have step2 : ((q - 1 : Nat) : Int) * prodD qs ≤ (q : Int) * prodD qs :=
        Int.mul_le_mul_of_nonneg_right hqle (by omega)
      exact Int.le_trans step1 step2

/-- Exact recursive inclusion-exclusion error bound for `L.length <= 4`:
    `-errLow L.length * prodD L <= prodD L * ieSum L X - prodPhi L * X <= errHigh L.length * prodD L`.
    In particular for `L.length <= 4`: `-7 * D(L) <= D(L) * ieSum L X - Φ(L) * X <= 8 * D(L)`. -/
theorem ieSum_error_bounds :
    ∀ (L : List Nat), L.length ≤ 4 → (∀ q ∈ L, 1 ≤ q) → ∀ X : Nat,
      -errLow L.length * prodD L ≤ prodD L * ieSum L X - prodPhi L * (X : Int) ∧
      prodD L * ieSum L X - prodPhi L * (X : Int) ≤ errHigh L.length * prodD L := by
  intro L
  induction L with
  | nil =>
    intro _ _ X
    simp [errLow, errHigh, prodD, prodPhi, ieSum]
  | cons q qs ih =>
    intro hlen hpos X
    have hq1 : 1 ≤ q := hpos q (List.Mem.head qs)
    have hqs_pos : ∀ r ∈ qs, 1 ≤ r := fun r hr => hpos r (List.Mem.tail q hr)
    have hqs_len : qs.length ≤ 4 := by simp at hlen; omega
    obtain ⟨hL1, hH1⟩ := ih hqs_len hqs_pos X
    obtain ⟨hL2, hH2⟩ := ih hqs_len hqs_pos (X / q)
    obtain ⟨hPhi_nonneg, hPhi_le_D⟩ := prodPhi_le_prodD qs hqs_pos
    have hD_pos : 0 < prodD qs := prodD_pos qs hqs_pos
    have hmod_id : (X : Int) - (q : Int) * ((X / q : Nat) : Int) = ((X % q : Nat) : Int) := by
      have hdiv := Nat.div_add_mod X q
      have hcast : (q : Int) * ((X / q : Nat) : Int) + ((X % q : Nat) : Int) = (X : Int) := by
        exact_mod_cast hdiv
      omega
    have hq_sub : ((q - 1 : Nat) : Int) = (q : Int) - 1 := by omega
    have hE_eq :
        prodD (q :: qs) * ieSum (q :: qs) X - prodPhi (q :: qs) * (X : Int) =
        (q : Int) * (prodD qs * ieSum qs X - prodPhi qs * (X : Int))
        - (q : Int) * (prodD qs * ieSum qs (X / q) - prodPhi qs * ((X / q : Nat) : Int))
        + prodPhi qs * ((X % q : Nat) : Int) := by
      simp only [prodD, prodPhi, ieSum, hq_sub]
      rw [← hmod_id]
      have e1 : (q : Int) * prodD qs * (ieSum qs X - ieSum qs (X / q)) =
          (q : Int) * (prodD qs * ieSum qs X) - (q : Int) * (prodD qs * ieSum qs (X / q)) := by
        rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
      have e2 : ((q : Int) - 1) * prodPhi qs * (X : Int) =
          (q : Int) * (prodPhi qs * (X : Int)) - prodPhi qs * (X : Int) := by
        rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_assoc]
      have e3 : prodPhi qs * ((X : Int) - (q : Int) * ((X / q : Nat) : Int)) =
          prodPhi qs * (X : Int) - (q : Int) * (prodPhi qs * ((X / q : Nat) : Int)) := by
        rw [Int.mul_sub]
        have : prodPhi qs * ((q : Int) * ((X / q : Nat) : Int)) =
            (q : Int) * (prodPhi qs * ((X / q : Nat) : Int)) := by ac_rfl
        rw [this]
      rw [e1, e2, e3, Int.mul_sub, Int.mul_sub]
      omega
    have hrem_nonneg : 0 ≤ prodPhi qs * ((X % q : Nat) : Int) :=
      Int.mul_nonneg hPhi_nonneg (Int.natCast_nonneg _)
    have hrem_lt : prodPhi qs * ((X % q : Nat) : Int) ≤ (q : Int) * prodD qs := by
      have hmod_le : ((X % q : Nat) : Int) ≤ (q : Int) := by
        have := Nat.mod_lt X (by omega : 0 < q)
        omega
      have s1 : prodPhi qs * ((X % q : Nat) : Int) ≤ prodPhi qs * (q : Int) :=
        Int.mul_le_mul_of_nonneg_left hmod_le hPhi_nonneg
      have s2 : prodPhi qs * (q : Int) ≤ prodD qs * (q : Int) :=
        Int.mul_le_mul_of_nonneg_right hPhi_le_D (by omega)
      have s3 : prodD qs * (q : Int) = (q : Int) * prodD qs := Int.mul_comm _ _
      omega
    have hq_nonneg : (0 : Int) ≤ (q : Int) := by omega
    have hqL1 : (q : Int) * (-errLow qs.length * prodD qs) ≤
        (q : Int) * (prodD qs * ieSum qs X - prodPhi qs * (X : Int)) :=
      Int.mul_le_mul_of_nonneg_left hL1 hq_nonneg
    have hqH1 : (q : Int) * (prodD qs * ieSum qs X - prodPhi qs * (X : Int)) ≤
        (q : Int) * (errHigh qs.length * prodD qs) :=
      Int.mul_le_mul_of_nonneg_left hH1 hq_nonneg
    have hqL2 : (q : Int) * (-errLow qs.length * prodD qs) ≤
        (q : Int) * (prodD qs * ieSum qs (X / q) - prodPhi qs * ((X / q : Nat) : Int)) :=
      Int.mul_le_mul_of_nonneg_left hL2 hq_nonneg
    have hqH2 : (q : Int) * (prodD qs * ieSum qs (X / q) - prodPhi qs * ((X / q : Nat) : Int)) ≤
        (q : Int) * (errHigh qs.length * prodD qs) :=
      Int.mul_le_mul_of_nonneg_left hH2 hq_nonneg
    have herr_step :
        errLow (qs.length + 1) = errLow qs.length + errHigh qs.length ∧
        errHigh (qs.length + 1) = errLow qs.length + errHigh qs.length + 1 := by
      have hlen' : qs.length ≤ 3 := by simp at hlen; omega
      match hk : qs.length with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | _ + 4 => omega
    rw [hE_eq]
    simp only [List.length_cons, prodD]
    rw [herr_step.1, herr_step.2]
    have h1 : (q : Int) * (-errLow qs.length * prodD qs) = -errLow qs.length * ((q : Int) * prodD qs) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    have h2 : (q : Int) * (errHigh qs.length * prodD qs) = errHigh qs.length * ((q : Int) * prodD qs) := by
      ac_rfl
    have h3 : -(errLow qs.length + errHigh qs.length) * ((q : Int) * prodD qs) =
        -errLow qs.length * ((q : Int) * prodD qs) - errHigh qs.length * ((q : Int) * prodD qs) := by
      rw [Int.neg_add, Int.add_mul, Int.neg_mul, Int.neg_mul]; omega
    have h4 : (errLow qs.length + errHigh qs.length + 1) * ((q : Int) * prodD qs) =
        errHigh qs.length * ((q : Int) * prodD qs) - (-errLow qs.length * ((q : Int) * prodD qs)) +
        (q : Int) * prodD qs := by
      rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.neg_mul]; omega
    rw [h1] at hqL1 hqL2
    rw [h2] at hqH1 hqH2
    constructor <;> omega

/-! ### Lower Bound `1001 * prodPhi L >= 576 * prodD L` for `<= 4` Distinct Primes `>= 5` -/

theorem not_prime_6 : ¬ IsPrime 6 := by
  intro h; rcases h.2 2 (by decide) with h1 | h2 <;> omega

theorem not_prime_8 : ¬ IsPrime 8 := by
  intro h; rcases h.2 2 (by decide) with h1 | h2 <;> omega

theorem not_prime_9 : ¬ IsPrime 9 := by
  intro h; rcases h.2 3 (by decide) with h1 | h2 <;> omega

theorem not_prime_10 : ¬ IsPrime 10 := by
  intro h; rcases h.2 2 (by decide) with h1 | h2 <;> omega

theorem not_prime_12 : ¬ IsPrime 12 := by
  intro h; rcases h.2 2 (by decide) with h1 | h2 <;> omega

theorem prime_ge5_ge7_of_ne5 {q : Nat} (hq : IsPrime q) (h5 : 5 ≤ q) (hne : q ≠ 5) : 7 ≤ q := by
  by_cases h6 : q = 6
  · subst h6; exact absurd hq not_prime_6
  · omega

theorem prime_ge7_ge11_of_ne7 {q : Nat} (hq : IsPrime q) (h7 : 7 ≤ q) (hne : q ≠ 7) : 11 ≤ q := by
  by_cases h8 : q = 8
  · subst h8; exact absurd hq not_prime_8
  · by_cases h9 : q = 9
    · subst h9; exact absurd hq not_prime_9
    · by_cases h10 : q = 10
      · subst h10; exact absurd hq not_prime_10
      · omega

theorem prime_ge11_ge13_of_ne11 {q : Nat} (hq : IsPrime q) (h11 : 11 ≤ q) (hne : q ≠ 11) : 13 ≤ q := by
  by_cases h12 : q = 12
  · subst h12; exact absurd hq not_prime_12
  · omega

theorem ratio_mono_prime (a b : Nat) (ha : 1 ≤ a) (hle : a ≤ b) :
    ((a - 1 : Nat) : Int) * (b : Int) ≤ (a : Int) * ((b - 1 : Nat) : Int) := by
  have ha' : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
  have hb' : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
  rw [ha', hb', Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  omega

/-- Helper: `4` ordered primes `a < b < c < d` with `5 <= a` satisfy `5 <= a, 7 <= b, 11 <= c, 13 <= d`. -/
theorem four_primes_ratio {a b c d : Nat}
    (_ha : IsPrime a) (hb : IsPrime b) (hc : IsPrime c) (hd : IsPrime d)
    (h5 : 5 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    576 * ((a : Int) * b * c * d) ≤
    1001 * (((a - 1 : Nat) : Int) * ((b - 1 : Nat) : Int) * ((c - 1 : Nat) : Int) * ((d - 1 : Nat) : Int)) := by
  have hb7 : 7 ≤ b := prime_ge5_ge7_of_ne5 hb (by omega) (by omega)
  have hc11 : 11 ≤ c := prime_ge7_ge11_of_ne7 hc (by omega) (by omega)
  have hd13 : 13 ≤ d := prime_ge11_ge13_of_ne11 hd (by omega) (by omega)
  have ra : 4 * (a : Int) ≤ 5 * ((a - 1 : Nat) : Int) := ratio_mono_prime 5 a (by decide) h5
  have rb : 6 * (b : Int) ≤ 7 * ((b - 1 : Nat) : Int) := ratio_mono_prime 7 b (by decide) hb7
  have rc : 10 * (c : Int) ≤ 11 * ((c - 1 : Nat) : Int) := ratio_mono_prime 11 c (by decide) hc11
  have rd : 12 * (d : Int) ≤ 13 * ((d - 1 : Nat) : Int) := ratio_mono_prime 13 d (by decide) hd13
  have r1 : (4 * (a : Int)) * (6 * (b : Int)) ≤ (5 * ((a - 1 : Nat) : Int)) * (7 * ((b - 1 : Nat) : Int)) :=
    Int.mul_le_mul ra rb (by omega) (by omega)
  have r2 : (10 * (c : Int)) * (12 * (d : Int)) ≤ (11 * ((c - 1 : Nat) : Int)) * (13 * ((d - 1 : Nat) : Int)) :=
    Int.mul_le_mul rc rd (by omega) (by omega)
  have r3 : ((4 * (a : Int)) * (6 * (b : Int))) * ((10 * (c : Int)) * (12 * (d : Int))) ≤
      ((5 * ((a - 1 : Nat) : Int)) * (7 * ((b - 1 : Nat) : Int))) *
      ((11 * ((c - 1 : Nat) : Int)) * (13 * ((d - 1 : Nat) : Int))) :=
    Int.mul_le_mul r1 r2 (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg (by omega) (by omega))
  have lhs_eq : ((4 * (a : Int)) * (6 * (b : Int))) * ((10 * (c : Int)) * (12 * (d : Int))) =
      5 * (576 * ((a : Int) * b * c * d)) := by
    have : ((4 : Int) * 6 * 10 * 12) = 5 * 576 := by decide
    calc ((4 * (a : Int)) * (6 * (b : Int))) * ((10 * (c : Int)) * (12 * (d : Int)))
        = ((4 : Int) * 6 * 10 * 12) * ((a : Int) * b * c * d) := by ac_rfl
      _ = (5 * 576) * ((a : Int) * b * c * d) := by rw [this]
      _ = 5 * (576 * ((a : Int) * b * c * d)) := by ac_rfl
  have rhs_eq : ((5 * ((a - 1 : Nat) : Int)) * (7 * ((b - 1 : Nat) : Int))) *
      ((11 * ((c - 1 : Nat) : Int)) * (13 * ((d - 1 : Nat) : Int))) =
      5 * (1001 * (((a - 1 : Nat) : Int) * ((b - 1 : Nat) : Int) * ((c - 1 : Nat) : Int) * ((d - 1 : Nat) : Int))) := by
    have : ((5 : Int) * 7 * 11 * 13) = 5 * 1001 := by decide
    calc ((5 * ((a - 1 : Nat) : Int)) * (7 * ((b - 1 : Nat) : Int))) *
          ((11 * ((c - 1 : Nat) : Int)) * (13 * ((d - 1 : Nat) : Int)))
        = ((5 : Int) * 7 * 11 * 13) *
          (((a - 1 : Nat) : Int) * ((b - 1 : Nat) : Int) * ((c - 1 : Nat) : Int) * ((d - 1 : Nat) : Int)) := by ac_rfl
      _ = (5 * 1001) *
          (((a - 1 : Nat) : Int) * ((b - 1 : Nat) : Int) * ((c - 1 : Nat) : Int) * ((d - 1 : Nat) : Int)) := by rw [this]
      _ = 5 * (1001 * (((a - 1 : Nat) : Int) * ((b - 1 : Nat) : Int) * ((c - 1 : Nat) : Int) * ((d - 1 : Nat) : Int))) := by ac_rfl
  rw [lhs_eq, rhs_eq] at r3
  omega

/-- Insertion sort preserving `length`, membership, `Nodup`, `prodD`, and `prodPhi`. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

theorem insertSorted_length (x : Nat) : ∀ l : List Nat, (insertSorted x l).length = l.length + 1 := by
  intro l
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSorted]
    split <;> simp [ih]

theorem sortList_length : ∀ l : List Nat, (sortList l).length = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortList, insertSorted_length, ih]

theorem mem_insertSorted {x z : Nat} : ∀ l : List Nat, z ∈ insertSorted x l ↔ z = x ∨ z ∈ l := by
  intro l
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)

theorem mem_sortList {z : Nat} : ∀ l : List Nat, z ∈ sortList l ↔ z ∈ l := by
  intro l
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => simp [sortList, mem_insertSorted, ih]

theorem insertSorted_prodD (x : Nat) : ∀ l : List Nat, prodD (insertSorted x l) = (x : Int) * prodD l := by
  intro l
  induction l with
  | nil => simp [insertSorted, prodD]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp [prodD]
    · simp only [prodD, ih]; ac_rfl

theorem sortList_prodD : ∀ l : List Nat, prodD (sortList l) = prodD l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortList, insertSorted_prodD, prodD, ih]

theorem insertSorted_prodPhi (x : Nat) :
    ∀ l : List Nat, prodPhi (insertSorted x l) = ((x - 1 : Nat) : Int) * prodPhi l := by
  intro l
  induction l with
  | nil => simp [insertSorted, prodPhi]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp [prodPhi]
    · simp only [prodPhi, ih]; ac_rfl

theorem sortList_prodPhi : ∀ l : List Nat, prodPhi (sortList l) = prodPhi l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortList, insertSorted_prodPhi, prodPhi, ih]

def IsSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≤ y ∧ IsSorted (y :: rest)

theorem insertSorted_sorted (x : Nat) : ∀ l : List Nat, IsSorted l → IsSorted (insertSorted x l) := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons y ys ih =>
    intro hs
    simp only [insertSorted]
    split
    · rename_i hle
      exact ⟨hle, hs⟩
    · rename_i hgt
      cases ys with
      | nil =>
        simp only [insertSorted, IsSorted]
        exact ⟨by omega, trivial⟩
      | cons z zs =>
        have h1 : y ≤ z := hs.1
        have h2 : IsSorted (z :: zs) := hs.2
        have h3 := ih h2
        simp only [insertSorted] at h3 ⊢
        by_cases hxz : x ≤ z
        · simp only [hxz, ↓reduceIte] at h3 ⊢
          exact ⟨by omega, h3⟩
        · simp only [hxz, ↓reduceIte] at h3 ⊢
          exact ⟨h1, h3⟩

theorem sortList_sorted : ∀ l : List Nat, IsSorted (sortList l) := by
  intro l
  induction l with
  | nil => trivial
  | cons x xs ih => exact insertSorted_sorted x (sortList xs) ih

theorem insertSorted_nodup {x : Nat} :
    ∀ l : List Nat, l.Nodup → x ∉ l → (insertSorted x l).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp [insertSorted]
  | cons y ys ih =>
    intro hnod hnot
    obtain ⟨hynot, hysnod⟩ := List.nodup_cons.mp hnod
    have hxy : x ≠ y := fun h => hnot (h ▸ List.Mem.head ys)
    have hxys : x ∉ ys := fun h => hnot (List.Mem.tail y h)
    simp only [insertSorted]
    split
    · exact List.nodup_cons.mpr ⟨hnot, hnod⟩
    · refine List.nodup_cons.mpr ⟨?_, ih hysnod hxys⟩
      intro hy
      rcases (mem_insertSorted ys).mp hy with rfl | hy'
      · exact hxy rfl
      · exact hynot hy'

theorem sortList_nodup : ∀ l : List Nat, l.Nodup → (sortList l).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro hnod
    obtain ⟨hxnot, hxsnod⟩ := List.nodup_cons.mp hnod
    exact insertSorted_nodup (sortList xs) (ih hxsnod) (fun h => hxnot ((mem_sortList xs).mp h))

/-- For any duplicate-free list `L` of `<= 4` primes all `>= 5`, `576 * D(L) <= 1001 * Φ(L)`. -/
theorem phi_ratio_ge_576_1001 (L : List Nat)
    (hlen : L.length ≤ 4) (hnod : L.Nodup) (hpr : ∀ q ∈ L, IsPrime q ∧ 5 ≤ q) :
    576 * prodD L ≤ 1001 * prodPhi L := by
  rw [← sortList_prodD L, ← sortList_prodPhi L]
  have hslen : (sortList L).length ≤ 4 := by rw [sortList_length]; exact hlen
  have hsnod : (sortList L).Nodup := sortList_nodup L hnod
  have hssort : IsSorted (sortList L) := sortList_sorted L
  have hspr : ∀ q ∈ sortList L, IsPrime q ∧ 5 ≤ q := fun q hq => hpr q ((mem_sortList L).mp hq)
  match hs : sortList L with
  | [] =>
    simp [prodD, prodPhi]
  | [a] =>
    rw [hs] at hspr
    obtain ⟨_, ha5⟩ := hspr a (by simp)
    simp only [prodD, prodPhi, Int.mul_one]
    have ra : 4 * (a : Int) ≤ 5 * ((a - 1 : Nat) : Int) := ratio_mono_prime 5 a (by decide) ha5
    omega
  | [a, b] =>
    rw [hs] at hspr hsnod hssort
    obtain ⟨ha, ha5⟩ := hspr a (by simp)
    obtain ⟨hb, hb5⟩ := hspr b (by simp)
    have hne : a ≠ b := by
      have := (List.nodup_cons.mp hsnod).1
      intro h; exact this (by simp [h])
    have hab : a < b := by have := hssort.1; omega
    have hb7 : 7 ≤ b := prime_ge5_ge7_of_ne5 hb hb5 (by omega)
    have ra : 4 * (a : Int) ≤ 5 * ((a - 1 : Nat) : Int) := ratio_mono_prime 5 a (by decide) ha5
    have rb : 6 * (b : Int) ≤ 7 * ((b - 1 : Nat) : Int) := ratio_mono_prime 7 b (by decide) hb7
    have r1 : (4 * (a : Int)) * (6 * (b : Int)) ≤ (5 * ((a - 1 : Nat) : Int)) * (7 * ((b - 1 : Nat) : Int)) :=
      Int.mul_le_mul ra rb (by omega) (by omega)
    simp only [prodD, prodPhi, Int.mul_one]
    have e1 : (4 * (a : Int)) * (6 * (b : Int)) = 24 * ((a : Int) * b) := by ac_rfl
    have e2 : (5 * ((a - 1 : Nat) : Int)) * (7 * ((b - 1 : Nat) : Int)) =
        35 * (((a - 1 : Nat) : Int) * ((b - 1 : Nat) : Int)) := by ac_rfl
    rw [e1, e2] at r1
    have hpos : 0 ≤ (a : Int) * (b : Int) := Int.mul_nonneg (by omega) (by omega)
    omega
  | [a, b, c] =>
    rw [hs] at hspr hsnod hssort
    obtain ⟨ha, ha5⟩ := hspr a (by simp)
    obtain ⟨hb, hb5⟩ := hspr b (by simp)
    obtain ⟨hc, hc5⟩ := hspr c (by simp)
    have hne1 : a ≠ b := by
      have := (List.nodup_cons.mp hsnod).1
      intro h; exact this (by simp [h])
    have hne2 : b ≠ c := by
      have := (List.nodup_cons.mp (List.nodup_cons.mp hsnod).2).1
      intro h; exact this (by simp [h])
    have hab : a < b := by have := hssort.1; omega
    have hbc : b < c := by have := hssort.2.1; omega
    have hb7 : 7 ≤ b := prime_ge5_ge7_of_ne5 hb hb5 (by omega)
    have hc11 : 11 ≤ c := prime_ge7_ge11_of_ne7 hc (by omega) (by omega)
    have ra : 4 * (a : Int) ≤ 5 * ((a - 1 : Nat) : Int) := ratio_mono_prime 5 a (by decide) ha5
    have rb : 6 * (b : Int) ≤ 7 * ((b - 1 : Nat) : Int) := ratio_mono_prime 7 b (by decide) hb7
    have rc : 10 * (c : Int) ≤ 11 * ((c - 1 : Nat) : Int) := ratio_mono_prime 11 c (by decide) hc11
    have r1 : (4 * (a : Int)) * (6 * (b : Int)) ≤ (5 * ((a - 1 : Nat) : Int)) * (7 * ((b - 1 : Nat) : Int)) :=
      Int.mul_le_mul ra rb (by omega) (by omega)
    have r2 : ((4 * (a : Int)) * (6 * (b : Int))) * (10 * (c : Int)) ≤
        ((5 * ((a - 1 : Nat) : Int)) * (7 * ((b - 1 : Nat) : Int))) * (11 * ((c - 1 : Nat) : Int)) :=
      Int.mul_le_mul r1 rc (by omega) (Int.mul_nonneg (by omega) (by omega))
    simp only [prodD, prodPhi, Int.mul_one]
    have e1 : ((4 * (a : Int)) * (6 * (b : Int))) * (10 * (c : Int)) =
        240 * ((a : Int) * ((b : Int) * (c : Int))) := by ac_rfl
    have e2 : ((5 * ((a - 1 : Nat) : Int)) * (7 * ((b - 1 : Nat) : Int))) * (11 * ((c - 1 : Nat) : Int)) =
        385 * (((a - 1 : Nat) : Int) * (((b - 1 : Nat) : Int) * ((c - 1 : Nat) : Int))) := by ac_rfl
    rw [e1, e2] at r2
    have hpos : 0 ≤ (a : Int) * ((b : Int) * (c : Int)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    omega
  | [a, b, c, d] =>
    rw [hs] at hspr hsnod hssort
    obtain ⟨ha, ha5⟩ := hspr a (by simp)
    obtain ⟨hb, hb5⟩ := hspr b (by simp)
    obtain ⟨hc, hc5⟩ := hspr c (by simp)
    obtain ⟨hd, hd5⟩ := hspr d (by simp)
    have hne1 : a ≠ b := by
      have := (List.nodup_cons.mp hsnod).1
      intro h; exact this (by simp [h])
    have hne2 : b ≠ c := by
      have := (List.nodup_cons.mp (List.nodup_cons.mp hsnod).2).1
      intro h; exact this (by simp [h])
    have hne3 : c ≠ d := by
      have := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hsnod).2).2).1
      intro h; exact this (by simp [h])
    have hab : a < b := by have := hssort.1; omega
    have hbc : b < c := by have := hssort.2.1; omega
    have hcd : c < d := by have := hssort.2.2.1; omega
    have h4 := four_primes_ratio ha hb hc hd ha5 hab hbc hcd
    simp only [prodD, prodPhi, Int.mul_one]
    have e1 : (a : Int) * ((b : Int) * ((c : Int) * (d : Int))) = (a : Int) * b * c * d := by ac_rfl
    have e2 : ((a - 1 : Nat) : Int) * (((b - 1 : Nat) : Int) * (((c - 1 : Nat) : Int) * ((d - 1 : Nat) : Int))) =
        ((a - 1 : Nat) : Int) * ((b - 1 : Nat) : Int) * ((c - 1 : Nat) : Int) * ((d - 1 : Nat) : Int) := by ac_rfl
    rw [e1, e2]
    exact h4
  | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hs] at hslen
    simp at hslen

/-- For `u` odd with `3 ∤ u` and `omega(u) <= 4` (represented by `L` of `<= 4` distinct primes `>= 5`
    covering all prime factors of `u`), we have `2 * phi_u u X > X` for every `X >= 93`
    (and in particular for every `X >= 107`). -/
theorem two_phi_u_gt_of_omega4_not3
    {u X : Nat} {L : List Nat}
    (hlen : L.length ≤ 4)
    (hnod : L.Nodup)
    (hpr : ∀ q ∈ L, IsPrime q ∧ 5 ≤ q)
    (hfac : ∀ p : Nat, IsPrime p → p ∣ u → p ∈ L)
    (hX : 93 ≤ X) :
    X < 2 * phi_u u X := by
  have hpos : ∀ q ∈ L, 1 ≤ q := fun q hq => by have := (hpr q hq).2; omega
  have hDpos : 0 < prodD L := prodD_pos L hpos
  have hratio : 576 * prodD L ≤ 1001 * prodPhi L := phi_ratio_ge_576_1001 L hlen hnod hpr
  have herr := (ieSum_error_bounds L hlen hpos X).1
  have herr_le : errLow L.length ≤ 7 := by
    match hk : L.length with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | _ + 5 => omega
  have hlow7 : -7 * prodD L ≤ prodD L * ieSum L X - prodPhi L * (X : Int) := by
    have h1 : -7 * prodD L ≤ -errLow L.length * prodD L :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    exact Int.le_trans h1 herr
  have hie_eq : (countNotDiv L X : Int) = ieSum L X :=
    countNotDiv_eq_ieSum L hnod (fun q hq => (hpr q hq).1) X
  have hcnt_le : countNotDiv L X ≤ phi_u u X := countNotDiv_le_phi_u hfac X
  have hmul1 : 2002 * (prodD L * ieSum L X) ≥ 2002 * (prodPhi L * (X : Int)) - 14014 * prodD L := by
    omega
  have hmul2 : 2 * (576 * prodD L) * (X : Int) ≤ 2 * (1001 * prodPhi L) * (X : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg X)
  have hmul2' : 1152 * (X : Int) * prodD L ≤ 2002 * (prodPhi L * (X : Int)) := by
    have h1152 : (2 : Int) * 576 = 1152 := by decide
    have h2002 : (2 : Int) * 1001 = 2002 := by decide
    have e1 : 2 * (576 * prodD L) * (X : Int) = 1152 * (X : Int) * prodD L := by
      calc 2 * (576 * prodD L) * (X : Int) = ((2 : Int) * 576) * (X : Int) * prodD L := by ac_rfl
        _ = 1152 * (X : Int) * prodD L := by rw [h1152]
    have e2 : 2 * (1001 * prodPhi L) * (X : Int) = 2002 * (prodPhi L * (X : Int)) := by
      calc 2 * (1001 * prodPhi L) * (X : Int) = ((2 : Int) * 1001) * (prodPhi L * (X : Int)) := by ac_rfl
        _ = 2002 * (prodPhi L * (X : Int)) := by rw [h2002]
    rw [e1, e2] at hmul2
    exact hmul2
  have hstrict : (1001 * (X : Int)) * prodD L < (1152 * (X : Int) - 14014) * prodD L := by
    have hgap : 1001 * (X : Int) < 1152 * (X : Int) - 14014 := by omega
    exact Int.mul_lt_mul_of_pos_right hgap hDpos
  have hcomb : (1001 * (X : Int)) * prodD L < (2002 * ieSum L X) * prodD L := by
    have e1 : (1152 * (X : Int) - 14014) * prodD L = 1152 * (X : Int) * prodD L - 14014 * prodD L := by
      rw [Int.sub_mul]
    have e2 : (2002 * ieSum L X) * prodD L = 2002 * (prodD L * ieSum L X) := by ac_rfl
    omega
  have hcancel : 1001 * (X : Int) < 2002 * ieSum L X := by
    apply Classical.byContradiction
    intro hle
    have h1 : (2002 * ieSum L X) * prodD L ≤ (1001 * (X : Int)) * prodD L :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  rw [← hie_eq] at hcancel
  omega

/-- **Block 2 Tight Corollary (`pmin_omega4_not3_ge_94_excluded`)**:
    For any odd `u >= 3` with `3 ∤ u` and `omega(u) <= 4` (captured by `L` of `<= 4` distinct primes `>= 5`
    covering all prime factors of `u`), no minimal dirty prime `P` can lie in `[94, sqrt(3u))`. -/
theorem pmin_omega4_not3_ge_94_excluded
    (u P : Nat) (g : Nat → Bool) (L : List Nat)
    (hval : IsValidColoring u g)
    (hlen : L.length ≤ 4) (hnod : L.Nodup) (hpr : ∀ q ∈ L, IsPrime q ∧ 5 ≤ q)
    (hfac : ∀ p : Nat, IsPrime p → p ∣ u → p ∈ L)
    (hP : IsPrime P) (hcop : Nat.gcd P u = 1)
    (hsq : P * P < 3 * u)
    (hmin : ∀ m : Nat, 1 ≤ m → m < P → Nat.gcd m u = 1 → g m = true)
    (hdirty : g P = false)
    (hP94 : 94 ≤ P) :
    False := by
  have hle := pigeonhole_pmin_sq_lt_3u u P g hval hP hcop hsq hmin hdirty
  have hgt := two_phi_u_gt_of_omega4_not3 hlen hnod hpr hfac (by omega : 93 ≤ P - 1)
  omega

/-- **Block 2 Explicit Corollary (`pmin_omega4_not3_ge_108_excluded`)**:
    Explicit `P >= 108` version (corresponding to the conservative `|E(X)| <= 8` bound):
    for any odd `u >= 3` with `3 ∤ u` and `omega(u) <= 4`, no minimal dirty prime `P`
    can lie in `[108, sqrt(3u))`. -/
theorem pmin_omega4_not3_ge_108_excluded
    (u P : Nat) (g : Nat → Bool) (L : List Nat)
    (hval : IsValidColoring u g)
    (hlen : L.length ≤ 4) (hnod : L.Nodup) (hpr : ∀ q ∈ L, IsPrime q ∧ 5 ≤ q)
    (hfac : ∀ p : Nat, IsPrime p → p ∣ u → p ∈ L)
    (hP : IsPrime P) (hcop : Nat.gcd P u = 1)
    (hsq : P * P < 3 * u)
    (hmin : ∀ m : Nat, 1 ≤ m → m < P → Nat.gcd m u = 1 → g m = true)
    (hdirty : g P = false)
    (hP108 : 108 ≤ P) :
    False :=
  pmin_omega4_not3_ge_94_excluded u P g L hval hlen hnod hpr hfac hP hcop hsq hmin hdirty (by omega)

end O2UnconditionalClosures

/-! ## Section 5: Complete Axiom Audit -/

#print axioms O2UnconditionalClosures.smooth_shift_clean
#print axioms O2UnconditionalClosures.clean_S22_of_base
#print axioms O2UnconditionalClosures.clean_upto_130_general
#print axioms O2UnconditionalClosures.pmin_gt_130_of_105p
#print axioms O2UnconditionalClosures.pmin_ge_131_of_105p
#print axioms O2UnconditionalClosures.pigeonhole_pmin_sq_lt_3u
#print axioms O2UnconditionalClosures.two_phi_u_gt_of_omega4_not3
#print axioms O2UnconditionalClosures.pmin_omega4_not3_ge_94_excluded
#print axioms O2UnconditionalClosures.pmin_omega4_not3_ge_108_excluded
