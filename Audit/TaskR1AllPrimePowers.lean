/-
  Task R1-B: Zero-Exception Unconditional Proof for All Odd Prime Powers u = p^m
  (MathOverflow #516491 / OEIS A380328)

  Single-file, zero-import, fully self-contained Lean 4.36.0 formalization.
  Uses only the Lean 4.36.0 Init prelude.
-/

-- ============================================================================
-- Section 1: Core Definitions
-- ============================================================================

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

structure ValidColoring (u : Nat) (g : Nat → Bool) : Prop where
  one_clean : g 1 = true
  period_u  : ∀ x : Nat, 1 ≤ x → x < 3 * u → g (x + u) = g x
  mul_clean : ∀ a b : Nat, 1 ≤ a → 1 ≤ b →
    Nat.gcd a u = 1 → Nat.gcd b u = 1 → a * b < 4 * u →
    g (a * b) = (g a && g b)

-- ============================================================================
-- Section 2: Elementary Number Theory & Bezout (Zero-Import)
-- ============================================================================

theorem bezout_int (a b : Nat) :
    ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    cases a with
    | zero =>
      refine ⟨0, 1, ?_⟩
      simp [Nat.gcd_zero_left]
    | succ a' =>
      let r := b % (a' + 1)
      have hr : r < a' + 1 := Nat.mod_lt b (Nat.succ_pos a')
      obtain ⟨x', y', hxy⟩ := ih r hr (a' + 1)
      let q := b / (a' + 1)
      have hdiv : (a' + 1) * q + r = b := Nat.div_add_mod b (a' + 1)
      have hgcd : Nat.gcd (a' + 1) b = Nat.gcd r (a' + 1) := Nat.gcd_rec (a' + 1) b
      refine ⟨y' - (q : Int) * x', x', ?_⟩
      rw [hgcd, ← hxy]
      have hdivI : ((a' + 1 : Nat) : Int) * (q : Int) + (r : Int) = (b : Int) := by
        exact_mod_cast hdiv
      have hr_eq : (r : Int) = (b : Int) - ((a' + 1 : Nat) : Int) * (q : Int) := by omega
      rw [hr_eq]
      rw [Int.sub_mul, Int.mul_sub]
      rw [Int.mul_assoc ((a' + 1 : Nat) : Int) (q : Int) x']
      omega

theorem dvd_nat_of_dvd_int {d n : Nat} (h : (d : Int) ∣ (n : Int)) : d ∣ n := by
  obtain ⟨k, hk⟩ := h
  have hd_nonneg : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg d
  have hn_nonneg : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  cases d with
  | zero =>
    simp at hk
    have : n = 0 := by omega
    subst this
    exact ⟨0, rfl⟩
  | succ d' =>
    have hk_nonneg : 0 ≤ k := by
      cases k with
      | ofNat m => exact Int.natCast_nonneg m
      | negSucc m =>
        have hpos : (0 : Int) < ((d' + 1 : Nat) : Int) := by omega
        have hneg : ((d' + 1 : Nat) : Int) * Int.negSucc m < 0 := by
          have : Int.negSucc m < 0 := Int.negSucc_lt_zero m
          exact Int.mul_neg_of_pos_of_neg hpos this
        omega
    refine ⟨k.toNat, ?_⟩
    have hk_eq : (k.toNat : Int) = k := Int.toNat_of_nonneg hk_nonneg
    have : (n : Int) = (((d' + 1) * k.toNat : Nat) : Int) := by
      push_cast
      rw [hk_eq]
      exact hk
    exact_mod_cast this

theorem coprime_dvd_of_dvd_mul {a b c : Nat}
    (hg : Nat.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c := by
  obtain ⟨x, y, hxy⟩ := bezout_int a b
  rw [hg] at hxy
  obtain ⟨k, hk⟩ := hd
  have h1 : (a : Int) * (x * (c : Int)) + (b : Int) * (c : Int) * y = (c : Int) := by
    have := congrArg (fun z : Int => z * (c : Int)) hxy
    simp only [Int.add_mul] at this
    have ht1 : (a : Int) * x * (c : Int) = (a : Int) * (x * (c : Int)) := by
      exact Int.mul_assoc _ _ _
    have ht2 : (b : Int) * y * (c : Int) = (b : Int) * (c : Int) * y := by
      rw [Int.mul_assoc, Int.mul_comm y (c : Int), ← Int.mul_assoc]
    omega
  have hkI : (b : Int) * (c : Int) = (a : Int) * (k : Int) := by exact_mod_cast hk
  rw [hkI, Int.mul_assoc] at h1
  rw [← Int.mul_add] at h1
  exact dvd_nat_of_dvd_int ⟨x * (c : Int) + (k : Int) * y, h1.symm⟩

theorem prime_not_dvd_imp_gcd_one {p a : Nat}
    (hp : IsPrime p) (hnd : ¬ p ∣ a) : Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | h2
  · exact h1
  · exfalso
    apply hnd
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_mul {p a b : Nat}
    (hp : IsPrime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    exact coprime_dvd_of_dvd_mul (prime_not_dvd_imp_gcd_one hp ha) hd

theorem coprime_mul_right {a b c : Nat}
    (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) : Nat.gcd a (b * c) = 1 := by
  let g := Nat.gcd a (b * c)
  have hga : g ∣ a := Nat.gcd_dvd_left a (b * c)
  have hgbc : g ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hgb1 : Nat.gcd g b = 1 := by
    have h1 : Nat.gcd g b ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left g b) hga
    have h2 : Nat.gcd g b ∣ b := Nat.gcd_dvd_right g b
    have h3 : Nat.gcd g b ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
    rw [hb] at h3
    exact Nat.dvd_one.mp h3
  have hgc : g ∣ c := coprime_dvd_of_dvd_mul hgb1 hgbc
  have h3 : g ∣ Nat.gcd a c := Nat.dvd_gcd hga hgc
  rw [hc] at h3
  exact Nat.dvd_one.mp h3

theorem coprime_pow_right {a b m : Nat}
    (hb : Nat.gcd a b = 1) : Nat.gcd a (b ^ m) = 1 := by
  induction m with
  | zero =>
    simp [Nat.gcd_one_right]
  | succ m ih =>
    rw [Nat.pow_succ]
    exact coprime_mul_right ih hb

theorem prime_dvd_pow {p a m : Nat}
    (hp : IsPrime p) (hd : p ∣ a ^ m) : p ∣ a := by
  induction m with
  | zero =>
    simp at hd
    have hp2 := hp.1
    omega
  | succ m ih =>
    rw [Nat.pow_succ] at hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · exact ih h1
    · exact h2

theorem gcd_prime_pow_eq_one_iff {p m a : Nat}
    (hp : IsPrime p) (hm : 1 ≤ m) :
    Nat.gcd a (p ^ m) = 1 ↔ ¬ p ∣ a := by
  constructor
  · intro hg hd
    have hpm : p ∣ p ^ m := by
      cases m with
      | zero => omega
      | succ m' =>
        rw [Nat.pow_succ]
        exact ⟨p ^ m', Nat.mul_comm _ _⟩
    have : p ∣ Nat.gcd a (p ^ m) := Nat.dvd_gcd hd hpm
    rw [hg] at this
    have := Nat.dvd_one.mp this
    have := hp.1
    omega
  · intro hnd
    have h1 : Nat.gcd a p = 1 := by
      rw [Nat.gcd_comm]
      exact prime_not_dvd_imp_gcd_one hp hnd
    exact coprime_pow_right h1

theorem dvd_prime_pow_iff_of_dvd {p m d : Nat}
    (hp : IsPrime p) (hpm : p ∣ p ^ m) (hd : Nat.gcd d (p ^ m) = 1) :
    ¬ p ∣ d := by
  intro hpd
  have h : p ∣ Nat.gcd d (p ^ m) := Nat.dvd_gcd hpd hpm
  rw [hd] at h
  have h1 : p = 1 := Nat.dvd_one.mp h
  have hp2 := hp.1
  omega

theorem dvd_of_dvd_mul_right_not_dvd {p a b : Nat}
    (hp : IsPrime p) (hd : p ∣ a * b) (hnb : ¬ p ∣ b) : p ∣ a := by
  rcases prime_dvd_mul hp hd with ha | hb
  · exact ha
  · exact False.elim (hnb hb)

theorem prime_not_dvd_two {p : Nat} (_hp : IsPrime p) (hp3 : 3 ≤ p) : ¬ p ∣ 2 := by
  intro h
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h
  omega

theorem prime_not_dvd_pow2 {p n : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) : ¬ p ∣ 2 ^ n := by
  intro h
  exact prime_not_dvd_two hp hp3 (prime_dvd_pow hp h)

theorem prime_odd_of_ge_three {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) : p % 2 = 1 := by
  have hne : p % 2 ≠ 0 := by
    intro h0
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.2 2 hd with h1 | h2 <;> omega
  omega

theorem dvd_of_add_dvd {p a b : Nat} (hab : p ∣ a + b) (ha : p ∣ a) : p ∣ b := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨j, hj⟩ := ha
  refine ⟨k - j, ?_⟩
  have h : p * j + b = p * k := by rw [← hj]; exact hk
  have hle : p * j ≤ p * k := by omega
  have hsub : p * (k - j) = p * k - p * j := Nat.mul_sub_left_distrib p k j
  omega

theorem exists_mod_inv_neg_u {P u a : Nat}
    (hP : IsPrime P) (hPnu : ¬ P ∣ u) (ha1 : 1 ≤ a) (ha2 : a < P) :
    ∃ b : Nat, 1 ≤ b ∧ b < P ∧ P ∣ (a * b + u) := by
  have hPa : ¬ P ∣ a := by
    intro h
    have hle : P ≤ a := Nat.le_of_dvd (by omega) h
    omega
  have hg : Nat.gcd a P = 1 := by
    rw [Nat.gcd_comm]
    exact prime_not_dvd_imp_gcd_one hP hPa
  obtain ⟨x, y, hxy⟩ := bezout_int a P
  rw [hg] at hxy
  have hPpos : (0 : Int) < (P : Int) := by
    have := hP.1
    omega
  have hPne : (P : Int) ≠ 0 := by omega
  let z : Int := (-(u : Int) * x) % (P : Int)
  have hz_nn : 0 ≤ z := Int.emod_nonneg (-(u : Int) * x) hPne
  have hz_lt : z < (P : Int) := Int.emod_lt_of_pos (-(u : Int) * x) hPpos
  let b : Nat := z.toNat
  have hb_eq : (b : Int) = z := Int.toNat_of_nonneg hz_nn
  have hb_lt : b < P := by
    have : (b : Int) < (P : Int) := by rw [hb_eq]; exact hz_lt
    exact_mod_cast this
  have hdvd_int : (P : Int) ∣ (((a * b + u : Nat) : Int)) := by
    have hdivz : (P : Int) * ((-(u : Int) * x) / (P : Int)) + z = -(u : Int) * x :=
      Int.mul_ediv_add_emod (-(u : Int) * x) (P : Int)
    have hax : (a : Int) * x = 1 - (P : Int) * y := by omega
    refine ⟨(u : Int) * y - (a : Int) * ((-(u : Int) * x) / (P : Int)), ?_⟩
    push_cast
    rw [hb_eq]
    have h1 : (a : Int) * z = (a : Int) * (-(u : Int) * x) - (a : Int) * ((P : Int) * ((-(u : Int) * x) / (P : Int))) := by
      have hz_eq : z = -(u : Int) * x - (P : Int) * ((-(u : Int) * x) / (P : Int)) := by omega
      rw [hz_eq, Int.mul_sub]
    have h2 : (a : Int) * (-(u : Int) * x) = -(u : Int) * ((a : Int) * x) := by
      rw [Int.mul_comm (-(u : Int)) x, ← Int.mul_assoc, Int.mul_comm ((a : Int) * x) (-(u : Int))]
    rw [h1, h2, hax]
    rw [Int.mul_sub, Int.mul_one]
    rw [Int.mul_sub]
    have h3 : -(u : Int) * ((P : Int) * y) = -((P : Int) * ((u : Int) * y)) := by
      rw [Int.neg_mul, Int.mul_comm (P : Int) y, ← Int.mul_assoc, Int.mul_comm ((u : Int) * y) (P : Int)]
    have h4 : (a : Int) * ((P : Int) * ((-(u : Int) * x) / (P : Int))) =
              (P : Int) * ((a : Int) * ((-(u : Int) * x) / (P : Int))) := by
      rw [← Int.mul_assoc, Int.mul_comm (a : Int) (P : Int), Int.mul_assoc]
    rw [h3, h4]
    omega
  have hdvd : P ∣ (a * b + u) := dvd_nat_of_dvd_int hdvd_int
  have hb_pos : 1 ≤ b := by
    by_cases h0 : b = 0
    · exfalso
      rw [h0] at hdvd
      simp at hdvd
      exact hPnu hdvd
    · omega
  exact ⟨b, hb_pos, hb_lt, hdvd⟩

theorem exists_pow2_bracket (k : Nat) (hk : 1 ≤ k) :
    ∃ B : Nat, 1 ≤ B ∧ 2 ^ (B - 1) ≤ k ∧ k < 2 ^ B := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h1 : k = 1
    · subst h1
      exact ⟨1, by omega, by simp, by simp⟩
    · have hk2 : 2 ≤ k := by omega
      have hhalf_pos : 1 ≤ k / 2 := by omega
      have hhalf_lt : k / 2 < k := by omega
      obtain ⟨B, hB1, hlo, hhi⟩ := ih (k / 2) hhalf_lt hhalf_pos
      refine ⟨B + 1, by omega, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel]
        have : 2 ^ B = 2 ^ (B - 1) * 2 := by
          cases B with
          | zero => omega
          | succ B' => simp [Nat.pow_succ]
        rw [this]
        omega
      · rw [Nat.pow_succ]
        omega

-- ============================================================================
-- Section 3: Constructive Minimal Search & List Pigeonhole (Zero Classical)
-- ============================================================================

def findFirst (f : Nat → Bool) : Nat → Option Nat
  | 0 => if f 0 then some 0 else none
  | n + 1 =>
    match findFirst f n with
    | some k => some k
    | none => if f (n + 1) then some (n + 1) else none

theorem findFirst_sound {f : Nat → Bool} {n k : Nat}
    (h : findFirst f n = some k) : k ≤ n ∧ f k = true := by
  induction n with
  | zero =>
    unfold findFirst at h
    cases hf0 : f 0 with
    | true =>
      rw [hf0] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl 0, hf0⟩
    | false =>
      rw [hf0] at h
      simp at h
  | succ n ih =>
    unfold findFirst at h
    cases hf : findFirst f n with
    | some m =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      have ⟨hle, ht⟩ := ih hf
      exact ⟨Nat.le_succ_of_le hle, ht⟩
    | none =>
      rw [hf] at h
      cases hfn : f (n + 1) with
      | true =>
        rw [hfn] at h
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.le_refl (n + 1), hfn⟩
      | false =>
        rw [hfn] at h
        simp at h

theorem findFirst_none_iff {f : Nat → Bool} {n : Nat} :
    findFirst f n = none → ∀ x ≤ n, f x = false := by
  induction n with
  | zero =>
    intro h x hx
    have : x = 0 := by omega
    subst this
    unfold findFirst at h
    cases hf0 : f 0 with
    | false => rfl
    | true => rw [hf0] at h; simp at h
  | succ n ih =>
    intro h x hx
    unfold findFirst at h
    cases hf : findFirst f n with
    | some m => rw [hf] at h; simp at h
    | none =>
      rw [hf] at h
      by_cases hxn : x ≤ n
      · exact ih hf x hxn
      · have : x = n + 1 := by omega
        subst this
        cases hfn : f (n + 1) with
        | false => rfl
        | true => rw [hfn] at h; simp at h

theorem findFirst_min {f : Nat → Bool} {n k j : Nat}
    (h : findFirst f n = some k) (hj : j < k) : f j = false := by
  induction n with
  | zero =>
    unfold findFirst at h
    cases hf0 : f 0 with
    | true =>
      rw [hf0] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      omega
    | false =>
      rw [hf0] at h
      simp at h
  | succ n ih =>
    unfold findFirst at h
    cases hf : findFirst f n with
    | some m =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ih hf
    | none =>
      rw [hf] at h
      cases hfn : f (n + 1) with
      | true =>
        rw [hfn] at h
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        exact findFirst_none_iff hf j (by omega)
      | false =>
        rw [hfn] at h
        simp at h

theorem findFirst_exists_of_witness {f : Nat → Bool} {n w : Nat}
    (hw : w ≤ n) (hf : f w = true) : ∃ k : Nat, findFirst f n = some k := by
  induction n with
  | zero =>
    have : w = 0 := by omega
    subst this
    unfold findFirst
    rw [hf]
    exact ⟨0, rfl⟩
  | succ n ih =>
    unfold findFirst
    cases h : findFirst f n with
    | some k => exact ⟨k, rfl⟩
    | none =>
      by_cases hwn : w ≤ n
      · obtain ⟨k, hk⟩ := ih hwn
        rw [h] at hk
        cases hk
      · have : w = n + 1 := by omega
        subst this
        rw [hf]
        exact ⟨n + 1, rfl⟩

-- Range [1, ..., n] (stored in descending order: n :: (n-1) :: ... :: 1 :: [])
def range1 : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: range1 n

theorem mem_range1 {n x : Nat} : x ∈ range1 n ↔ 1 ≤ x ∧ x ≤ n := by
  induction n with
  | zero =>
    simp [range1]
    omega
  | succ n ih =>
    simp only [range1, List.mem_cons, ih]
    omega

theorem length_range1 (n : Nat) : (range1 n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [range1, ih]

def NoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

theorem nodup_range1 (n : Nat) : NoDup (range1 n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih⟩
    intro hmem
    have := (mem_range1 (n := n) (x := n + 1)).mp hmem
    omega

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : NoDup l) :
    NoDup (l.filter p) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    simp only [NoDup] at h
    simp only [List.filter]
    split
    · refine ⟨?_, ih h.2⟩
      intro hmem
      have := (List.mem_filter.mp hmem).1
      exact h.1 this
    · exact ih h.2

theorem nodup_map_of_inj {α β : Type} (f : α → β) {l : List α}
    (h : NoDup l) (hinj : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) :
    NoDup (l.map f) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    simp only [NoDup] at h
    refine ⟨?_, ih h.2 (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hxy : y = x := hinj y x (List.mem_cons_of_mem x hy) (List.mem_cons_self ..) hfy
    subst hxy
    exact h.1 hy

theorem nodup_subset_length_le {l1 l2 : List Nat}
    (hnd : NoDup l1) (hsub : ∀ x, x ∈ l1 → x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [NoDup] at hnd
    have hx : x ∈ l2 := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y, y ∈ xs → y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
      have hy2 : y ∈ l2 := hsub y (List.mem_cons_of_mem x hy)
      exact (List.mem_erase_of_ne hne).mpr hy2
    have hle : xs.length ≤ (l2.erase x).length := ih hnd.2 hsub'
    have hlen : (l2.erase x).length = l2.length - 1 := List.length_erase_of_mem hx
    have hpos : 1 ≤ l2.length := by
      cases l2 with
      | nil => cases hx
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

theorem count_div_range1 (p n : Nat) (hp : 1 ≤ p) :
    ((range1 n).filter (fun x => decide (x % p = 0))).length = n / p := by
  induction n with
  | zero =>
    simp [range1]
  | succ n ih =>
    have hstep : (n + 1) / p = n / p + (if (n + 1) % p = 0 then 1 else 0) := by
      have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have hlt : n % p < p := Nat.mod_lt n (by omega)
      by_cases heq : (n + 1) % p = 0
      · simp only [heq, ↓reduceIte]
        have hnp1_eq : n + 1 = p * (n / p) + (n % p + 1) := by omega
        have hmod_le : n % p + 1 ≤ p := by omega
        have hmod_eq : n % p + 1 = p := by
          by_cases hlt1 : n % p + 1 < p
          · have hmod : (n + 1) % p = n % p + 1 := by
              rw [hnp1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
            omega
          · omega
        have hnp1 : n + 1 = p * (n / p + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hnp1, Nat.mul_div_cancel_left _ (by omega)]
      · simp only [heq, ↓reduceIte, Nat.add_zero]
        have hmod_lt : n % p + 1 < p := by
          by_cases hge : n % p + 1 ≥ p
          · have hmod : n % p + 1 = p := by omega
            have hnp1 : n + 1 = p * (n / p + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              omega
            have : (n + 1) % p = 0 := by
              rw [hnp1]
              exact Nat.mul_mod_right p (n / p + 1)
            exact False.elim (heq this)
          · omega
        have hnp1 : n + 1 = p * (n / p) + (n % p + 1) := by omega
        rw [hnp1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
    simp only [range1, List.filter]
    by_cases h0 : (n + 1) % p = 0
    · simp only [h0, ↓reduceIte] at hstep
      have hd : decide ((n + 1) % p = 0) = true := decide_eq_true h0
      simp [hd, ih, hstep]
    · simp only [h0, ↓reduceIte, Nat.add_zero] at hstep
      have hd : decide ((n + 1) % p = 0) = false := decide_eq_false h0
      simp [hd, ih, hstep]

theorem filter_split_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter (fun x => !p x)).length + (l.filter p).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter, List.length_cons]
    cases hp : p x <;> simp <;> omega

-- ============================================================================
-- Section 4: Problem Lemmas & Top-Level Theorems
-- ============================================================================

theorem two_in_stabilizer {u : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (_hu : 3 ≤ u) (hu_odd : u % 2 = 1)
    (h2 : g 2 = true) (x : Nat) (hx1 : 1 ≤ x) (hx2 : x < u)
    (hxg : Nat.gcd x u = 1) : g ((2 * x) % u) = g x := by
  have h2g : Nat.gcd 2 u = 1 := by
    have hnd : ¬ 2 ∣ u := by
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    exact prime_not_dvd_imp_gcd_one ⟨by omega, fun d hd => by
      have : d ≤ 2 := Nat.le_of_dvd (by omega) hd
      have : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      omega⟩ hnd
  have hmul : g (2 * x) = g x := by
    have := hg.mul_clean 2 x (by omega) hx1 h2g hxg (by omega)
    rw [h2, Bool.true_and] at this
    exact this
  by_cases hlt : 2 * x < u
  · have hmod : (2 * x) % u = 2 * x := Nat.mod_eq_of_lt hlt
    rw [hmod]
    exact hmul
  · have hmod : (2 * x) % u = 2 * x - u := by
      have h1 : 2 * x = u + (2 * x - u) := by omega
      have h2 : 2 * x - u < u := by omega
      calc (2 * x) % u = (u + (2 * x - u)) % u := congrArg (· % u) h1
        _ = (2 * x - u) % u := Nat.add_mod_left u _
        _ = 2 * x - u := Nat.mod_eq_of_lt h2
    rw [hmod]
    have hp := hg.period_u (2 * x - u) (by omega) (by omega)
    have hadd : (2 * x - u) + u = 2 * x := by omega
    rw [hadd] at hp
    rw [← hp]
    exact hmul

theorem exists_min_dirty_prime {p m : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hm : 1 ≤ m) (hg : ValidColoring (p ^ m) g)
    {a0 : Nat} (ha0_lo : 1 ≤ a0) (ha0_hi : a0 < p ^ m)
    (ha0_g : Nat.gcd a0 (p ^ m) = 1) (ha0_bad : g a0 = false) :
    ∃ P : Nat, 2 ≤ P ∧ P < p ^ m ∧ Nat.gcd P (p ^ m) = 1 ∧
      ¬ p ∣ P ∧ g P = false ∧ IsPrime P ∧
      (∀ x : Nat, 1 ≤ x → x < P → ¬ p ∣ x → g x = true) := by
  let u := p ^ m
  let isDirty : Nat → Bool := fun x =>
    decide (1 ≤ x) && decide (x < u) && decide (Nat.gcd x u = 1) && !g x
  have hw : isDirty a0 = true := by
    simp [isDirty, u, ha0_lo, ha0_hi, ha0_g, ha0_bad]
  obtain ⟨P, hP⟩ := findFirst_exists_of_witness (f := isDirty) (n := u) (w := a0) (by omega) hw
  have ⟨_, hP_true⟩ := findFirst_sound hP
  simp only [isDirty, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hP_true
  have hP1 : 1 ≤ P := hP_true.1.1.1
  have hPu : P < u := hP_true.1.1.2
  have hPg : Nat.gcd P u = 1 := hP_true.1.2
  have hPb : g P = false := hP_true.2
  have hP2 : 2 ≤ P := by
    by_cases h1 : P = 1
    · subst h1
      rw [hg.one_clean] at hPb
      cases hPb
    · omega
  have hPnp : ¬ p ∣ P := (gcd_prime_pow_eq_one_iff hp hm).mp hPg
  have hmin : ∀ x : Nat, 1 ≤ x → x < P → ¬ p ∣ x → g x = true := by
    intro x hx1 hxP hxnp
    have hxg : Nat.gcd x u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr hxnp
    have hxf : isDirty x = false := findFirst_min hP hxP
    simp only [isDirty] at hxf
    have hxu : x < u := by omega
    simp [hx1, hxu, hxg] at hxf
    exact hxf
  have hP_prime : IsPrime P := by
    refine ⟨hP2, ?_⟩
    intro d hd
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdP : d = P
      · exact Or.inr hdP
      · exfalso
        obtain ⟨e, he⟩ := hd
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨e, he⟩ (by omega)
        have hd_lt : d < P := by
          have : d ≤ P := Nat.le_of_dvd (by omega) ⟨e, he⟩
          omega
        have he_pos : 1 ≤ e := by
          cases e with
          | zero => simp at he; omega
          | succ e' => omega
        have he_lt : e < P := by
          have : e ≤ P := by
            have h : e ∣ P := ⟨d, by rw [Nat.mul_comm]; exact he⟩
            exact Nat.le_of_dvd (by omega) h
          by_cases h : e = P
          · rw [h] at he
            have : d * P = 1 * P := by omega
            have : d = 1 := Nat.eq_of_mul_eq_mul_right (by omega) this
            exact False.elim (hd1 this)
          · omega
        have hdnp : ¬ p ∣ d := fun hpd => hPnp (Nat.dvd_trans hpd ⟨e, he⟩)
        have henp : ¬ p ∣ e := fun hpe => hPnp (Nat.dvd_trans hpe ⟨d, by rw [Nat.mul_comm]; exact he⟩)
        have hdg : Nat.gcd d u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr hdnp
        have heg : Nat.gcd e u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr henp
        have hdc : g d = true := hmin d hd_pos hd_lt hdnp
        have hec : g e = true := hmin e he_pos he_lt henp
        have hmul := hg.mul_clean d e hd_pos he_pos hdg heg (by rw [← he]; omega)
        rw [← he, hdc, hec] at hmul
        rw [hPb] at hmul
        cases hmul
  exact ⟨P, hP2, hPu, hPg, hPnp, hPb, hP_prime, hmin⟩

theorem mod_inv_div_p {p m P a b : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hm : 1 ≤ m) (hg : ValidColoring (p ^ m) g)
    (hP_bad : g P = false) (hP_np : ¬ p ∣ P)
    (hmin : ∀ x : Nat, 1 ≤ x → x < P → ¬ p ∣ x → g x = true)
    (ha1 : 1 ≤ a) (haP : a < P) (hanp : ¬ p ∣ a)
    (hb1 : 1 ≤ b) (hbP : b < P)
    (hprod : a * b < 3 * p ^ m) (hdvd : P ∣ (a * b + p ^ m)) :
    p ∣ b := by
  let u := p ^ m
  by_cases hpb : p ∣ b
  · exact hpb
  · exfalso
    have hag : Nat.gcd a u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr hanp
    have hbg : Nat.gcd b u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr hpb
    have ha_clean : g a = true := hmin a ha1 haP hanp
    have hb_clean : g b = true := hmin b hb1 hbP hpb
    have hab_pos : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
    have hclean_ab : g (a * b) = true := by
      have := hg.mul_clean a b ha1 hb1 hag hbg (by omega)
      rw [ha_clean, hb_clean] at this
      exact this
    have hclean_shift : g (a * b + u) = true := by
      rw [hg.period_u (a * b) hab_pos hprod]
      exact hclean_ab
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by
      cases k with
      | zero => simp at hk; omega
      | succ k' => omega
    have hP_pos : 1 ≤ P := by omega
    have hpm_dvd_u : p ∣ u := by
      cases m with
      | zero => omega
      | succ m' =>
        change p ∣ p ^ (m' + 1)
        rw [Nat.pow_succ]
        exact ⟨p ^ m', Nat.mul_comm _ _⟩
    have hknp : ¬ p ∣ k := by
      intro hpk
      have hpkP : p ∣ P * k := Nat.dvd_trans hpk ⟨P, Nat.mul_comm _ _⟩
      rw [← hk] at hpkP
      have hpab : p ∣ a * b := dvd_of_add_dvd (by rw [Nat.add_comm]; exact hpkP) hpm_dvd_u
      rcases prime_dvd_mul hp hpab with hpa | hpb'
      · exact hanp hpa
      · exact hpb hpb'
    have hkg : Nat.gcd k u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr hknp
    have hPg : Nat.gcd P u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr hP_np
    have hbad_shift : g (a * b + u) = false := by
      have := hg.mul_clean P k hP_pos hk_pos hPg hkg (by rw [← hk]; omega)
      rw [← hk, hP_bad, Bool.false_and] at this
      exact this
    rw [hclean_shift] at hbad_shift
    cases hbad_shift

theorem mod_inv_pigeonhole_lower_bound {p m P : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) (hg : ValidColoring (p ^ m) g)
    (hP2 : 2 ≤ P) (hPg : Nat.gcd P (p ^ m) = 1) (hPnp : ¬ p ∣ P)
    (hP_bad : g P = false) (hP_prime : IsPrime P)
    (hmin : ∀ x : Nat, 1 ≤ x → x < P → ¬ p ∣ x → g x = true) :
    3 * p ^ m ≤ (P - 1) * (P - 1) := by
  let u := p ^ m
  by_cases hge : 3 * u ≤ (P - 1) * (P - 1)
  · exact hge
  · exfalso
    have hlt : (P - 1) * (P - 1) < 3 * u := by omega
    have hPnu : ¬ P ∣ u := by
      intro hd
      have : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hd
      rw [hPg] at this
      have := Nat.dvd_one.mp this
      omega
    -- Constructive map sigma(a) = smallest b in [1, P-1] with P | (a*b + u)
    let sigma : Nat → Nat := fun a =>
      let pred : Nat → Bool := fun b =>
        decide (1 ≤ b) && decide (b < P) && decide (P ∣ (a * b + u))
      match findFirst pred P with
      | some b => b
      | none => 0
    have hsigma_spec : ∀ a : Nat, 1 ≤ a → a < P →
        1 ≤ sigma a ∧ sigma a < P ∧ P ∣ (a * sigma a + u) := by
      intro a ha1 haP
      obtain ⟨w, hw1, hwP, hwdvd⟩ := exists_mod_inv_neg_u hP_prime hPnu ha1 haP
      let pred : Nat → Bool := fun b =>
        decide (1 ≤ b) && decide (b < P) && decide (P ∣ (a * b + u))
      have hw_true : pred w = true := by
        simp [pred, hw1, hwP, hwdvd]
      obtain ⟨b, hb⟩ := findFirst_exists_of_witness (f := pred) (n := P) (w := w) (by omega) hw_true
      have ⟨_, hb_true⟩ := findFirst_sound hb
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hb_true
      show 1 ≤ (match findFirst pred P with | some b => b | none => 0) ∧
           (match findFirst pred P with | some b => b | none => 0) < P ∧
           P ∣ (a * (match findFirst pred P with | some b => b | none => 0) + u)
      rw [hb]
      exact ⟨hb_true.1.1, hb_true.1.2, hb_true.2⟩
    have hsigma_inj : ∀ a1 a2 : Nat,
        1 ≤ a1 → a1 < P → 1 ≤ a2 → a2 < P → sigma a1 = sigma a2 → a1 = a2 := by
      intro a1 a2 h1lo h1hi h2lo h2hi heq
      have ⟨hb1, hbP, hd1⟩ := hsigma_spec a1 h1lo h1hi
      have ⟨_, _, hd2⟩ := hsigma_spec a2 h2lo h2hi
      rw [← heq] at hd2
      let b := sigma a1
      by_cases hle : a1 ≤ a2
      · have hdiff : P ∣ (a2 - a1) * b := by
          have heq_add : a1 * b + u + (a2 - a1) * b = a2 * b + u := by
            have : (a1 + (a2 - a1)) * b = a2 * b := by
              have : a1 + (a2 - a1) = a2 := by omega
              rw [this]
            rw [Nat.add_mul] at this
            omega
          exact dvd_of_add_dvd (by rw [heq_add]; exact hd2) hd1
        rcases prime_dvd_mul hP_prime hdiff with hda | hdb
        · by_cases heq' : a2 - a1 = 0
          · omega
          · have := Nat.le_of_dvd (by omega) hda
            omega
        · have := Nat.le_of_dvd (by omega) hdb
          omega
      · have hdiff : P ∣ (a1 - a2) * b := by
          have heq_add : a2 * b + u + (a1 - a2) * b = a1 * b + u := by
            have : (a2 + (a1 - a2)) * b = a1 * b := by
              have : a2 + (a1 - a2) = a1 := by omega
              rw [this]
            rw [Nat.add_mul] at this
            omega
          exact dvd_of_add_dvd (by rw [heq_add]; exact hd1) hd2
        rcases prime_dvd_mul hP_prime hdiff with hda | hdb
        · by_cases heq' : a1 - a2 = 0
          · omega
          · have := Nat.le_of_dvd (by omega) hda
            omega
        · have := Nat.le_of_dvd (by omega) hdb
          omega
    -- Define S = {a in [1, P-1] : p nmid a} and M = {b in [1, P-1] : p | b}
    let dom := range1 (P - 1)
    let isDivP : Nat → Bool := fun x => decide (x % p = 0)
    let S := dom.filter (fun x => !isDivP x)
    let M := dom.filter isDivP
    have hS_nodup : NoDup S := nodup_filter _ (nodup_range1 (P - 1))
    have hS_map_nodup : NoDup (S.map sigma) := by
      apply nodup_map_of_inj sigma hS_nodup
      intro a1 a2 h1 h2 heq
      have h1d := (mem_range1 (n := P - 1) (x := a1)).mp (List.mem_filter.mp h1).1
      have h2d := (mem_range1 (n := P - 1) (x := a2)).mp (List.mem_filter.mp h2).1
      exact hsigma_inj a1 a2 h1d.1 (by omega) h2d.1 (by omega) heq
    have hsub : ∀ y : Nat, y ∈ S.map sigma → y ∈ M := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      have ⟨ha_dom, ha_nd⟩ := List.mem_filter.mp ha
      have ⟨ha1, haP1⟩ := (mem_range1 (n := P - 1) (x := a)).mp ha_dom
      have haP : a < P := by omega
      have hanp : ¬ p ∣ a := by
        intro hd
        have h0 : a % p = 0 := Nat.mod_eq_zero_of_dvd hd
        simp [isDivP, h0] at ha_nd
      have ⟨hb1, hbP, hdvd⟩ := hsigma_spec a ha1 haP
      have hprod : a * sigma a < 3 * u := by
        have h1 : a * sigma a ≤ (P - 1) * sigma a := Nat.mul_le_mul_right _ haP1
        have h2 : (P - 1) * sigma a ≤ (P - 1) * (P - 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hpb : p ∣ sigma a :=
        mod_inv_div_p hp hm hg hP_bad hPnp hmin ha1 haP hanp hb1 hbP hprod hdvd
      have hb_dom : sigma a ∈ dom := (mem_range1 (n := P - 1) (x := sigma a)).mpr ⟨hb1, by omega⟩
      have hb_mod : sigma a % p = 0 := Nat.mod_eq_zero_of_dvd hpb
      exact List.mem_filter.mpr ⟨hb_dom, by simp [isDivP, hb_mod]⟩
    have hcard_le : S.length ≤ M.length := by
      have := nodup_subset_length_le hS_map_nodup hsub
      rw [List.length_map] at this
      exact this
    have hsum : S.length + M.length = P - 1 := by
      have := filter_split_length isDivP dom
      rw [length_range1] at this
      exact this
    have hM_eq : M.length = (P - 1) / p := count_div_range1 p (P - 1) (by omega)
    have hdiv_le : p * ((P - 1) / p) ≤ P - 1 := by
      have := Nat.div_add_mod (P - 1) p
      omega
    have h3_le : 3 * ((P - 1) / p) ≤ P - 1 := by
      calc 3 * ((P - 1) / p) ≤ p * ((P - 1) / p) := Nat.mul_le_mul_right _ hp3
        _ ≤ P - 1 := hdiv_le
    omega

-- Helper: consequences of first shift k1 * P = u + r1
theorem min_dirty_prime_lt_half {p m P : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) (hg : ValidColoring (p ^ m) g)
    (hP2 : 2 ≤ P) (hPu : P < p ^ m) (hPg : Nat.gcd P (p ^ m) = 1) (hPnp : ¬ p ∣ P)
    (hP_bad : g P = false) (hP_prime : IsPrime P)
    (hmin : ∀ x : Nat, 1 ≤ x → x < P → ¬ p ∣ x → g x = true) :
    2 * P < p ^ m := by
  let u := p ^ m
  have hsq : 3 * u ≤ (P - 1) * (P - 1) :=
    mod_inv_pigeonhole_lower_bound hp hp3 hm hg hP2 hPg hPnp hP_bad hP_prime hmin
  let r1 := P - u % P
  let k1 := u / P + 1
  have hmod_lt : u % P < P := Nat.mod_lt u (by omega)
  have hr1_pos : 1 ≤ r1 := by omega
  have hr1_lt : r1 < P := by
    by_cases h0 : u % P = 0
    · exfalso
      have hPu_dvd : P ∣ u := Nat.dvd_of_mod_eq_zero h0
      have : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hPu_dvd
      rw [hPg] at this
      have := Nat.dvd_one.mp this
      omega
    · omega
  have hk1_eq : k1 * P = u + r1 := by
    have hdm : P * (u / P) + u % P = u := Nat.div_add_mod u P
    have hk : k1 * P = P * (u / P) + P := by
      show (u / P + 1) * P = P * (u / P) + P
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hr1_prod : 1 * r1 < 3 * u := by omega
  have hr1_dvd_sum : P ∣ (1 * r1 + u) := by
    refine ⟨k1, ?_⟩
    rw [Nat.one_mul, Nat.add_comm, Nat.mul_comm]
    exact hk1_eq.symm
  have hp_dvd_r1 : p ∣ r1 :=
    mod_inv_div_p (a := 1) (b := r1) hp hm hg hP_bad hPnp hmin (by omega) (by omega)
      (by intro h; have := Nat.le_of_dvd (by omega) h; omega) hr1_pos hr1_lt hr1_prod hr1_dvd_sum
  have hp_dvd_u : p ∣ u := by
    cases m with
    | zero => omega
    | succ m' =>
      change p ∣ p ^ (m' + 1)
      rw [Nat.pow_succ]
      exact ⟨p ^ m', Nat.mul_comm _ _⟩
  have hp_dvd_k1P : p ∣ k1 * P := by
    rw [hk1_eq]
    exact Nat.dvd_add hp_dvd_u hp_dvd_r1
  have hp_dvd_k1 : p ∣ k1 := dvd_of_dvd_mul_right_not_dvd hp hp_dvd_k1P hPnp
  have hk1_ge_p : p ≤ k1 := Nat.le_of_dvd (Nat.succ_pos (u / P)) hp_dvd_k1
  have hkm1_eq : (k1 - 1) * P + P = u + r1 := by
    have : (k1 - 1 + 1) * P = k1 * P := by
      have : k1 - 1 + 1 = k1 := by omega
      rw [this]
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have h2P_le : 2 * P ≤ (k1 - 1) * P := Nat.mul_le_mul_right P (by omega)
  omega

-- Helper: 2-adic divisibility induction 2^n | r1 for all 2^n <= 2*k1
theorem pow2_dvd_r1 {p m P k1 r1 : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) (hg : ValidColoring (p ^ m) g)
    (hP_odd : P % 2 = 1) (hP_np : ¬ p ∣ P) (hP_bad : g P = false)
    (hmin : ∀ x : Nat, 1 ≤ x → x < P → ¬ p ∣ x → g x = true)
    (hr1_pos : 1 ≤ r1) (hr1_lt : r1 < P) (hp_dvd_r1 : p ∣ r1)
    (hk1_ge3 : 3 ≤ k1) (hk1_eq : k1 * P = p ^ m + r1) :
    ∀ n : Nat, 2 ^ n ≤ 2 * k1 → 2 ^ n ∣ r1 := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨r1, by simp⟩
  | succ n ih =>
    intro hle
    have hpow_succ : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    have h2n_le_k1 : 2 ^ n ≤ k1 := by omega
    have hd_n : 2 ^ n ∣ r1 := ih (by omega)
    obtain ⟨s, hs⟩ := hd_n
    have hs_pos : 1 ≤ s := by
      cases s with
      | zero => simp at hs; omega
      | succ s' => omega
    have hp_dvd_s : p ∣ s := by
      have : p ∣ 2 ^ n * s := by rw [← hs]; exact hp_dvd_r1
      rw [Nat.mul_comm] at this
      exact dvd_of_dvd_mul_right_not_dvd hp this (prime_not_dvd_pow2 hp hp3)
    by_cases hseven : 2 ∣ s
    · obtain ⟨t, ht⟩ := hseven
      refine ⟨t, ?_⟩
      rw [hs, ht, hpow_succ, Nat.mul_assoc]
    · exfalso
      have hs_odd : s % 2 = 1 := by
        have : s % 2 ≠ 0 := fun h0 => hseven (Nat.dvd_of_mod_eq_zero h0)
        omega
      let a := 2 ^ (n + 1)
      let b := (s + P) / 2
      have hsum_even : (s + P) % 2 = 0 := by omega
      have h2b : 2 * b = s + P := by
        have := Nat.div_add_mod (s + P) 2
        omega
      have ha_pos : 1 ≤ a := Nat.pow_pos (by omega)
      have ha_lt : a < P := by
        have hp_le_s : p ≤ s := Nat.le_of_dvd hs_pos hp_dvd_s
        have h3_le_s : 3 ≤ s := by omega
        have h2n3 : 2 ^ n * 3 ≤ 2 ^ n * s := Nat.mul_le_mul_left (2 ^ n) h3_le_s
        rw [← hs] at h2n3
        show 2 ^ (n + 1) < P
        rw [hpow_succ]
        omega
      have ha_np : ¬ p ∣ a := prime_not_dvd_pow2 hp hp3
      have hb_pos : 1 ≤ b := by omega
      have hs_le_r1 : s ≤ r1 := by
        rw [hs]
        have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by omega)
        have hle' : 1 * s ≤ 2 ^ n * s := Nat.mul_le_mul_right s hpos
        rw [Nat.one_mul] at hle'
        exact hle'
      have hb_lt : b < P := by omega
      have hab_eq : a * b = r1 + 2 ^ n * P := by
        calc a * b = 2 ^ n * 2 * b := by show 2 ^ (n + 1) * b = 2 ^ n * 2 * b; rw [hpow_succ]
          _ = 2 ^ n * (2 * b) := Nat.mul_assoc _ _ _
          _ = 2 ^ n * (s + P) := by rw [h2b]
          _ = 2 ^ n * s + 2 ^ n * P := Nat.mul_add _ _ _
          _ = r1 + 2 ^ n * P := by rw [← hs]
      have hab_lt : a * b < 3 * p ^ m := by
        have h1 : 2 ^ n * P ≤ k1 * P := Nat.mul_le_mul_right P h2n_le_k1
        have h2 : 4 * r1 < 4 * P := by omega
        have h3 : 4 * P ≤ 2 * k1 * P := Nat.mul_le_mul_right P (by omega)
        have h4 : 3 * r1 + (r1 + 2 ^ n * P) < 3 * (k1 * P) := by
          have h3k : 3 * (k1 * P) = k1 * P + 2 * k1 * P := by
            have hadd : 3 * k1 = k1 + 2 * k1 := by omega
            calc 3 * (k1 * P) = (3 * k1) * P := (Nat.mul_assoc _ _ _).symm
              _ = (k1 + 2 * k1) * P := by rw [hadd]
              _ = k1 * P + 2 * k1 * P := Nat.add_mul _ _ _
          omega
        rw [hk1_eq] at h4
        rw [hab_eq]
        omega
      have hab_dvd : P ∣ (a * b + p ^ m) := by
        refine ⟨k1 + 2 ^ n, ?_⟩
        rw [hab_eq]
        have : r1 + 2 ^ n * P + p ^ m = (p ^ m + r1) + 2 ^ n * P := by omega
        rw [this, ← hk1_eq, Nat.mul_comm P (k1 + 2 ^ n), Nat.add_mul]
      have hpb : p ∣ b :=
        mod_inv_div_p hp hm hg hP_bad hP_np hmin ha_pos ha_lt ha_np hb_pos hb_lt hab_lt hab_dvd
      have hp_2b : p ∣ s + P := by
        rw [← h2b]
        exact Nat.dvd_trans hpb ⟨2, Nat.mul_comm _ _⟩
      exact hP_np (dvd_of_add_dvd hp_2b hp_dvd_s)

theorem high_region_2adic_shift_knockout {p m P : Nat} {g : Nat → Bool}
    (hp : IsPrime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) (hg : ValidColoring (p ^ m) g)
    (hP2 : 2 ≤ P) (hPu : P < p ^ m) (hPg : Nat.gcd P (p ^ m) = 1) (hPnp : ¬ p ∣ P)
    (hP_bad : g P = false)
    (hmin : ∀ x : Nat, 1 ≤ x → x < P → ¬ p ∣ x → g x = true)
    (hsq : 3 * p ^ m ≤ (P - 1) * (P - 1)) : False := by
  let u := p ^ m
  have hP5 : 5 ≤ P := by
    have hu3 : 3 ≤ u := by
      cases m with
      | zero => omega
      | succ m' =>
        change 3 ≤ p ^ (m' + 1)
        rw [Nat.pow_succ]
        have hpm_pos : 1 ≤ p ^ m' := Nat.pow_pos (by omega)
        calc 3 ≤ 1 * p := by omega
          _ ≤ p ^ m' * p := Nat.mul_le_mul_right p hpm_pos
    have : 9 ≤ (P - 1) * (P - 1) := by omega
    by_cases h4 : P ≤ 4
    · have hPm1 : P - 1 = 3 := by
        by_cases hle2 : P - 1 ≤ 2
        · have : (P - 1) * (P - 1) ≤ 4 := Nat.mul_le_mul hle2 hle2
          omega
        · omega
      have hP4 : P = 4 := by omega
      have h2_lt : 2 < P := by omega
      have h2_np : ¬ p ∣ 2 := prime_not_dvd_two hp hp3
      have h2_clean : g 2 = true := hmin 2 (by omega) h2_lt h2_np
      have h2g : Nat.gcd 2 u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr h2_np
      have h4_eq : 2 * 2 = P := by omega
      have := hg.mul_clean 2 2 (by omega) (by omega) h2g h2g (by omega)
      rw [h4_eq, h2_clean, hP_bad] at this
      cases this
    · omega
  have hP_prime_or_odd : P % 2 = 1 := by
    by_cases h0 : P % 2 = 0
    · exfalso
      have h2d : 2 ∣ P := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨q, hq⟩ := h2d
      have hq_pos : 1 ≤ q := by omega
      have hq_lt : q < P := by omega
      have h2_np : ¬ p ∣ 2 := prime_not_dvd_two hp hp3
      have hq_np : ¬ p ∣ q := fun hpq => hPnp (Nat.dvd_trans hpq ⟨2, by rw [Nat.mul_comm]; exact hq⟩)
      have h2g : Nat.gcd 2 u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr h2_np
      have hqg : Nat.gcd q u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr hq_np
      have h2c : g 2 = true := hmin 2 (by omega) (by omega) h2_np
      have hqc : g q = true := hmin q hq_pos hq_lt hq_np
      have := hg.mul_clean 2 q (by omega) hq_pos h2g hqg (by rw [← hq]; omega)
      rw [← hq, h2c, hqc, hP_bad] at this
      cases this
    · omega
  let r1 := P - u % P
  let k1 := u / P + 1
  have hmod_lt : u % P < P := Nat.mod_lt u (by omega)
  have hr1_pos : 1 ≤ r1 := by omega
  have hr1_lt : r1 < P := by
    by_cases h0 : u % P = 0
    · exfalso
      have hPu_dvd : P ∣ u := Nat.dvd_of_mod_eq_zero h0
      have : P ∣ Nat.gcd P u := Nat.dvd_gcd (Nat.dvd_refl P) hPu_dvd
      rw [hPg] at this
      have := Nat.dvd_one.mp this
      omega
    · omega
  have hk1_eq : k1 * P = u + r1 := by
    have hdm : P * (u / P) + u % P = u := Nat.div_add_mod u P
    have hk : k1 * P = P * (u / P) + P := by
      show (u / P + 1) * P = P * (u / P) + P
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hp_dvd_r1 : p ∣ r1 :=
    mod_inv_div_p (a := 1) (b := r1) hp hm hg hP_bad hPnp hmin (by omega) (by omega)
      (by intro h; have := Nat.le_of_dvd (by omega) h; omega)
      hr1_pos hr1_lt (by omega)
      ⟨k1, by rw [Nat.one_mul, Nat.add_comm, Nat.mul_comm]; exact hk1_eq.symm⟩
  have hp_dvd_u : p ∣ u := by
    cases m with
    | zero => omega
    | succ m' =>
      change p ∣ p ^ (m' + 1)
      rw [Nat.pow_succ]
      exact ⟨p ^ m', Nat.mul_comm _ _⟩
  have hp_dvd_k1P : p ∣ k1 * P := by
    rw [hk1_eq]
    exact Nat.dvd_add hp_dvd_u hp_dvd_r1
  have hp_dvd_k1 : p ∣ k1 := dvd_of_dvd_mul_right_not_dvd hp hp_dvd_k1P hPnp
  have hk1_ge_p : p ≤ k1 := Nat.le_of_dvd (Nat.succ_pos (u / P)) hp_dvd_k1
  have hk1_ge3 : 3 ≤ k1 := by omega
  have hk1_lt_P : k1 < P := by
    have h3 : 3 * (k1 * P) ≤ (P - 1) * (P - 1) + 3 * (P - 1) := by
      rw [hk1_eq]; omega
    have h4 : (P - 1) * (P - 1) + 3 * (P - 1) < 3 * (P * P) := by
      have hPm1_le : P - 1 ≤ P := by omega
      have h1 : (P - 1) * (P - 1) ≤ P * P := Nat.mul_le_mul hPm1_le hPm1_le
      have h2 : 3 * (P - 1) < 2 * (P * P) := by
        have : P ≤ P * P := by
          calc P = 1 * P := (Nat.one_mul P).symm
            _ ≤ P * P := Nat.mul_le_mul_right P (by omega)
        have : 3 * (P - 1) < 2 * P * P := by
          have : 3 * (P - 1) < 3 * P := by omega
          have : 3 * P ≤ 2 * P * P := by
            have : 3 ≤ 2 * P := by omega
            calc 3 * P ≤ (2 * P) * P := Nat.mul_le_mul_right P this
              _ = 2 * P * P := rfl
          omega
        rw [Nat.mul_assoc] at this
        exact this
      omega
    have h5 : 3 * (k1 * P) < 3 * (P * P) := by omega
    have h6 : k1 * P < P * P := by omega
    by_cases hge : P ≤ k1
    · have := Nat.mul_le_mul_right P hge
      omega
    · omega
  -- Bracket 2^(B-1) < k1 < 2^B
  obtain ⟨B, hB1, hlo, hhi⟩ := exists_pow2_bracket k1 (by omega)
  have hlo_strict : 2 ^ (B - 1) < k1 := by
    by_cases heq : 2 ^ (B - 1) = k1
    · exfalso
      rw [← heq] at hp_dvd_k1
      exact prime_not_dvd_pow2 hp hp3 hp_dvd_k1
    · omega
  have h2B_eq : 2 ^ B = 2 ^ (B - 1) * 2 := by
    cases B with
    | zero => omega
    | succ B' => simp [Nat.pow_succ]
  have h2B_lt_2k1 : 2 ^ B < 2 * k1 := by omega
  -- Stage 5: 2^B | r1
  have h2B_dvd_r1 : 2 ^ B ∣ r1 :=
    pow2_dvd_r1 hp hp3 hm hg hP_prime_or_odd hPnp hP_bad hmin hr1_pos hr1_lt hp_dvd_r1 hk1_ge3 hk1_eq B (by omega)
  obtain ⟨q, hq⟩ := h2B_dvd_r1
  have hq_pos : 1 ≤ q := by
    cases q with
    | zero => simp at hq; omega
    | succ q' => omega
  have h2B_pos : 2 ≤ 2 ^ B := by
    have : 1 ≤ 2 ^ (B - 1) := Nat.pow_pos (by omega)
    omega
  have h2B_lt_P : 2 ^ B < P := by
    have : 2 ^ B ≤ r1 := by
      rw [hq]
      calc 2 ^ B = 2 ^ B * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ B * q := Nat.mul_le_mul_left _ hq_pos
    omega
  have h2B_np : ¬ p ∣ 2 ^ B := prime_not_dvd_pow2 hp hp3
  have h2B_g : Nat.gcd (2 ^ B) u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr h2B_np
  have h2B_clean : g (2 ^ B) = true := hmin (2 ^ B) (by omega) h2B_lt_P h2B_np
  have hp_dvd_q : p ∣ q := by
    have : p ∣ 2 ^ B * q := by rw [← hq]; exact hp_dvd_r1
    rw [Nat.mul_comm] at this
    exact dvd_of_dvd_mul_right_not_dvd hp this h2B_np
  have hq_lt_P : q < P := by
    have : 2 * q ≤ 2 ^ B * q := Nat.mul_le_mul_right q h2B_pos
    omega
  have hPq_pos : 1 ≤ P - q := by omega
  have hPq_lt : P - q < P := by omega
  have hPq_np : ¬ p ∣ P - q := by
    intro h
    have hsum : (P - q) + q = P := by omega
    exact hPnp (by rw [← hsum]; exact Nat.dvd_add h hp_dvd_q)
  have hPq_g : Nat.gcd (P - q) u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr hPq_np
  have hPq_clean : g (P - q) = true := hmin (P - q) hPq_pos hPq_lt hPq_np
  -- Stage 6: j = 2^B - k1, j * P + u = 2^B * (P - q)
  let j := 2 ^ B - k1
  have hj_pos : 1 ≤ j := by omega
  have hj_lt_k1 : j < k1 := by omega
  have hj_lt_P : j < P := by omega
  have hj_np : ¬ p ∣ j := by
    intro h
    have hsum : j + k1 = 2 ^ B := by omega
    exact h2B_np (by rw [← hsum]; exact Nat.dvd_add h hp_dvd_k1)
  have hj_g : Nat.gcd j u = 1 := (gcd_prime_pow_eq_one_iff hp hm).mpr hj_np
  have hj_clean : g j = true := hmin j hj_pos hj_lt_P hj_np
  have hjP_pos : 1 ≤ j * P := Nat.mul_pos (by omega) (by omega)
  have hjP_lt_u : j * P < u := by
    have h1 : j * P ≤ (k1 - 1) * P := Nat.mul_le_mul_right P (by omega)
    have h2 : (k1 - 1) * P + P = k1 * P := by
      have : (k1 - 1 + 1) * P = k1 * P := by
        have : k1 - 1 + 1 = k1 := by omega
        rw [this]
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  have hjP_bad : g (j * P) = false := by
    have := hg.mul_clean j P hj_pos (by omega) hj_g hPg (by omega)
    rw [hj_clean, hP_bad] at this
    exact this
  have hshift_bad : g (j * P + u) = false := by
    rw [hg.period_u (j * P) hjP_pos (by omega)]
    exact hjP_bad
  have hknock_eq : j * P + u = 2 ^ B * (P - q) := by
    have hsum1 : j * P + u + 2 ^ B * q = 2 ^ B * P := by
      rw [← hq]
      have : j * P + u + r1 = j * P + (u + r1) := Nat.add_assoc _ _ _
      rw [this, ← hk1_eq, ← Nat.add_mul]
      have : j + k1 = 2 ^ B := by omega
      rw [this]
    have hsum2 : 2 ^ B * (P - q) + 2 ^ B * q = 2 ^ B * P := by
      rw [← Nat.mul_add]
      have : P - q + q = P := by omega
      rw [this]
    exact Nat.add_right_cancel (hsum1.trans hsum2.symm)
  have hshift_clean : g (j * P + u) = true := by
    have := hg.mul_clean (2 ^ B) (P - q) (by omega) hPq_pos h2B_g hPq_g (by rw [← hknock_eq]; omega)
    rw [← hknock_eq, h2B_clean, hPq_clean] at this
    exact this
  rw [hshift_clean] at hshift_bad
  cases hshift_bad

-- Ultimate Theorem: Zero-Exception Full Clean Closure for ALL Odd Prime Powers
theorem all_odd_prime_powers_full_clean_closure :
    ∀ (p m : Nat), IsPrime p → 3 ≤ p → 1 ≤ m →
      ∀ (g : Nat → Bool), ValidColoring (p ^ m) g →
        ∀ a : Nat, 1 ≤ a → a < p ^ m → Nat.gcd a (p ^ m) = 1 → g a = true := by
  intro p m hp hp3 hm g hg a ha1 hau hag
  cases hga : g a with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨P, hP2, hPu, hPg, hPnp, hPb, hP_prime, hmin⟩ :=
      exists_min_dirty_prime hp hm hg ha1 hau hag hga
    have hsq : 3 * p ^ m ≤ (P - 1) * (P - 1) :=
      mod_inv_pigeonhole_lower_bound hp hp3 hm hg hP2 hPg hPnp hPb hP_prime hmin
    exact high_region_2adic_shift_knockout hp hp3 hm hg hP2 hPu hPg hPnp hPb hmin hsq

-- ============================================================================
-- Section 5: Axiom Audit
-- ============================================================================

#print axioms exists_min_dirty_prime
#print axioms mod_inv_pigeonhole_lower_bound
#print axioms min_dirty_prime_lt_half
#print axioms two_in_stabilizer
#print axioms high_region_2adic_shift_knockout
#print axioms all_odd_prime_powers_full_clean_closure
