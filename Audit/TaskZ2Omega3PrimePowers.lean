/-
  Task Z2: Unconditional Zero-Exception Closure for ALL Odd omega(u) = 3
  Prime-Power Moduli u = p1^a1 * p2^a2 * p3^a3 (3 <= p1 < p2 < p3, a1, a2, a3 >= 1)
  (MathOverflow #516491 / OEIS A380328)

  Single-file, zero-import, fully self-contained Lean 4.36.0 formalization.
  Strictly uses only the four original ValidColoring axioms.
-/

set_option maxRecDepth 4000

namespace TaskZ2Omega3PrimePowers

-- ============================================================================
-- Section 1: Core Definitions & Elementary Number Theory (0 Imports)
-- ============================================================================

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

structure ValidColoring (u : Nat) (g : Nat → Bool) : Prop where
  one_clean : g 1 = true
  mul_clean : ∀ a b : Nat, 1 ≤ a → 1 ≤ b → a * b < 4 * u →
    g a = true → g b = true → g (a * b) = true
  dvd_clean : ∀ d n : Nat, 1 ≤ d → d ≤ n → n < 4 * u →
    d ∣ n → g n = true → g d = true
  period_u  : ∀ x : Nat, 1 ≤ x → x + u < 4 * u → g (x + u) = g x

def InC (u : Nat) (g : Nat → Bool) (x : Nat) : Prop :=
  1 ≤ x ∧ x < u ∧ Nat.gcd x u = 1 ∧ g x = true

def InD (u : Nat) (g : Nat → Bool) (x : Nat) : Prop :=
  1 ≤ x ∧ x < u ∧ Nat.gcd x u = 1 ∧ g x = false

def InH (u : Nat) (g : Nat → Bool) (h : Nat) : Prop :=
  Nat.gcd h u = 1 ∧ ∀ a : Nat, InC u g a → InC u g ((h * a) % u)

def HasCosetBound (u : Nat) (g : Nat → Bool) (M : Nat) : Prop :=
  ∀ a : Nat, 1 ≤ a → a < u → Nat.gcd a u = 1 →
    ∃ h : Nat, InH u g h ∧ 1 ≤ (h * a) % u ∧ (h * a) % u ≤ M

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
      rw [hr_eq, Int.sub_mul, Int.mul_sub, Int.mul_assoc ((a' + 1 : Nat) : Int) (q : Int) x']
      omega

theorem dvd_nat_of_dvd_int {d n : Nat} (h : (d : Int) ∣ (n : Int)) : d ∣ n := by
  obtain ⟨k, hk⟩ := h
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
        have hneg : ((d' + 1 : Nat) : Int) * Int.negSucc m < 0 :=
          Int.mul_neg_of_pos_of_neg hpos (Int.negSucc_lt_zero m)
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
    have ht1 : (a : Int) * x * (c : Int) = (a : Int) * (x * (c : Int)) := Int.mul_assoc _ _ _
    have ht2 : (b : Int) * y * (c : Int) = (b : Int) * (c : Int) * y := by
      rw [Int.mul_assoc, Int.mul_comm y (c : Int), ← Int.mul_assoc]
    omega
  have hkI : (b : Int) * (c : Int) = (a : Int) * (k : Int) := by exact_mod_cast hk
  rw [hkI, Int.mul_assoc, ← Int.mul_add] at h1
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
  · exact Or.inr (coprime_dvd_of_dvd_mul (prime_not_dvd_imp_gcd_one hp ha) hd)

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (hd : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at hd
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · exact ih h1
    · exact h2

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
    exact Nat.eq_one_of_dvd_one h3
  have hgc : g ∣ c := coprime_dvd_of_dvd_mul hgb1 hgbc
  have h4 : g ∣ Nat.gcd a c := Nat.dvd_gcd hga hgc
  rw [hc] at h4
  exact Nat.eq_one_of_dvd_one h4

theorem coprime_mul_left {a b c : Nat}
    (ha : Nat.gcd a c = 1) (hb : Nat.gcd b c = 1) : Nat.gcd (a * b) c = 1 := by
  rw [Nat.gcd_comm]
  exact coprime_mul_right (by rw [Nat.gcd_comm]; exact ha) (by rw [Nat.gcd_comm]; exact hb)

theorem coprime_pow_left {a k c : Nat} (ha : Nat.gcd a c = 1) : Nat.gcd (a ^ k) c = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact coprime_mul_left ih ha

theorem coprime_pow_right {a b k : Nat} (hb : Nat.gcd a b = 1) : Nat.gcd a (b ^ k) = 1 := by
  rw [Nat.gcd_comm]
  exact coprime_pow_left (by rw [Nat.gcd_comm]; exact hb)

theorem coprime_of_dvd_left {a b c : Nat} (hd : a ∣ b) (hb : Nat.gcd b c = 1) :
    Nat.gcd a c = 1 := by
  have h1 : Nat.gcd a c ∣ b := Nat.dvd_trans (Nat.gcd_dvd_left a c) hd
  have h2 : Nat.gcd a c ∣ c := Nat.gcd_dvd_right a c
  have h3 : Nat.gcd a c ∣ Nat.gcd b c := Nat.dvd_gcd h1 h2
  rw [hb] at h3
  exact Nat.eq_one_of_dvd_one h3

theorem gcd_mod_eq {a u : Nat} : Nat.gcd (a % u) u = Nat.gcd a u := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        intro d hd
        apply Classical.byContradiction
        intro hne
        apply hno
        exact ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
      obtain ⟨d, hdn, hd1, hdn'⟩ := hex
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hd_ge2 : 2 ≤ d := by omega
      have hd_lt : d < n := by omega
      obtain ⟨p, hp', hpd⟩ := ih d hd_lt hd_ge2
      exact ⟨p, hp', Nat.dvd_trans hpd hdn⟩

theorem mod_inv_exists {a m : Nat} (hm : 2 ≤ m) (hg : Nat.gcd a m = 1) :
    ∃ y : Nat, 1 ≤ y ∧ y < m ∧ (a * y) % m = 1 := by
  obtain ⟨x, z, hxz⟩ := bezout_int a m
  rw [hg] at hxz
  let r : Int := x % (m : Int)
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg x (by omega)
  have hr_lt : r < (m : Int) := Int.emod_lt_of_pos x hm_pos
  let y : Nat := r.toNat
  have hy_eq : (y : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hy_lt : y < m := by omega
  have hmod : ((a * y : Nat) : Int) % (m : Int) = 1 := by
    have h1 : ((a : Int) * (y : Int)) % (m : Int) = ((a : Int) * x) % (m : Int) := by
      rw [hy_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : (a : Int) * x = 1 - (m : Int) * z := by omega
    have h3 : (1 - (m : Int) * z) % (m : Int) = (1 : Int) % (m : Int) := by
      have : 1 - (m : Int) * z = 1 + (-z) * (m : Int) := by
        rw [Int.neg_mul, Int.mul_comm z (m : Int)]; omega
      rw [this, Int.add_mul_emod_self_right]
    have h4 : (1 : Int) % (m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    push_cast
    rw [h1, h2, h3, h4]
  have hy_mod : (a * y) % m = 1 := by exact_mod_cast hmod
  have hy_ge1 : 1 ≤ y := by
    by_cases h0 : y = 0
    · rw [h0, Nat.mul_zero, Nat.zero_mod] at hy_mod; omega
    · omega
  exact ⟨y, hy_ge1, hy_lt, hy_mod⟩

-- Tail-recursive modular exponentiation
def modPowAcc (b e m acc : Nat) : Nat :=
  match e with
  | 0 => acc % m
  | e' + 1 => modPowAcc b e' m ((acc * b) % m)

theorem modPowAcc_eq (b e m acc : Nat) :
    modPowAcc b e m acc = (acc * b ^ e) % m := by
  induction e generalizing acc with
  | zero => simp [modPowAcc]
  | succ e ih =>
    simp only [modPowAcc]
    rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_succ']

def modPow (b e m : Nat) : Nat := modPowAcc b e m 1

theorem modPow_eq (b e m : Nat) : modPow b e m = b ^ e % m := by
  unfold modPow
  rw [modPowAcc_eq, Nat.one_mul]

theorem inj_fin_surj (m : Nat) :
    ∀ f : Nat → Nat,
      (∀ i, i < m → f i < m) →
      (∀ i j, i < m → j < m → f i = f j → i = j) →
      ∀ y, y < m → ∃ i, i < m ∧ f i = y := by
  induction m with
  | zero => intro _ _ _ y hy; omega
  | succ m ih =>
    intro f hlt hinj y hy
    by_cases hlast : f m = y
    · exact ⟨m, Nat.lt_succ_self m, hlast⟩
    · by_cases hfm : f m = m
      · have hy' : y < m := by omega
        have hlt' : ∀ i, i < m → f i < m := by
          intro i hi
          have h1 := hlt i (by omega)
          have hne : f i ≠ m := by
            intro heq
            have := hinj i m (by omega) (Nat.lt_succ_self m) (by rw [heq, hfm])
            omega
          omega
        obtain ⟨i, hi, hfi⟩ := ih f hlt' (fun i j hi hj h => hinj i j (by omega) (by omega) h) y hy'
        exact ⟨i, by omega, hfi⟩
      · let swap (z : Nat) : Nat := if z = f m then m else if z = m then f m else z
        let g (i : Nat) : Nat := swap (f i)
        have hfm_lt : f m < m := by have := hlt m (Nat.lt_succ_self m); omega
        have hswap_inj : ∀ a b, swap a = swap b → a = b := by
          intro a b hab
          simp only [swap] at hab
          by_cases ha1 : a = f m
          · simp only [ha1, ↓reduceIte] at hab
            by_cases hb1 : b = f m
            · omega
            · simp only [hb1, ↓reduceIte] at hab
              by_cases hb2 : b = m <;> simp only [hb2, ↓reduceIte] at hab <;> omega
          · simp only [ha1, ↓reduceIte] at hab
            by_cases ha2 : a = m
            · simp only [ha2, ↓reduceIte] at hab
              by_cases hb1 : b = f m
              · simp only [hb1, ↓reduceIte] at hab; omega
              · simp only [hb1, ↓reduceIte] at hab
                by_cases hb2 : b = m <;> simp only [hb2, ↓reduceIte] at hab <;> omega
            · simp only [ha2, ↓reduceIte] at hab
              by_cases hb1 : b = f m
              · simp only [hb1, ↓reduceIte] at hab; omega
              · simp only [hb1, ↓reduceIte] at hab
                by_cases hb2 : b = m <;> simp only [hb2, ↓reduceIte] at hab <;> omega
        have hg_lt : ∀ i, i < m → g i < m := by
          intro i hi
          have hfi_lt := hlt i (by omega)
          have hne_fm : f i ≠ f m := by
            intro heq
            have := hinj i m (by omega) (Nat.lt_succ_self m) heq
            omega
          simp only [g, swap, hne_fm, ↓reduceIte]
          split <;> omega
        have hg_inj : ∀ i j, i < m → j < m → g i = g j → i = j := by
          intro i j hi hj h
          exact hinj i j (by omega) (by omega) (hswap_inj _ _ h)
        let y' := swap y
        have hy'_lt : y' < m := by
          simp only [y', swap]
          have hne : y ≠ f m := fun h => hlast h.symm
          simp only [hne, ↓reduceIte]
          split <;> omega
        obtain ⟨i, hi, hgi⟩ := ih g hg_lt hg_inj y' hy'_lt
        have hfi : f i = y := hswap_inj (f i) y hgi
        exact ⟨i, by omega, hfi⟩

theorem pigeonhole_repeat (m : Nat) (f : Nat → Nat) (hlt : ∀ i, i ≤ m → f i < m) :
    ∃ i j : Nat, i < j ∧ j ≤ m ∧ f i = f j := by
  apply Classical.byContradiction
  intro hno
  have hinj : ∀ i j, i < m → j < m → f i = f j → i = j := by
    intro i j hi hj h
    apply Classical.byContradiction
    intro hne
    by_cases hlt_ij : i < j
    · exact hno ⟨i, j, hlt_ij, by omega, h⟩
    · exact hno ⟨j, i, by omega, by omega, h.symm⟩
  obtain ⟨i, hi, hfi⟩ := inj_fin_surj m f (fun i hi => hlt i (by omega)) hinj (f m) (hlt m (Nat.le_refl m))
  exact hno ⟨i, m, hi, Nat.le_refl m, hfi⟩

theorem exists_min_nat (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ m, P m ∧ ∀ y, P y → m ≤ y := by
  obtain ⟨n, hn⟩ := hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ y, y < n ∧ P y
    · obtain ⟨y, hyn, hy⟩ := hlt
      exact ih y hyn hy
    · refine ⟨n, hn, ?_⟩
      intro y hy
      apply Classical.byContradiction
      intro hgt
      exact hlt ⟨y, by omega, hy⟩

-- ============================================================================
-- Section 2: Module 0 — Universal Exponent-Free Foundation
-- ============================================================================

theorem period_u_mul {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    (r k : Nat) (hr1 : 1 ≤ r) (hru : r < u) (hk : k ≤ 3) :
    g (r + k * u) = g r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : r + (k + 1) * u = (r + k * u) + u := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [h1]
    have hge : 1 ≤ r + k * u := by omega
    have hlt : (r + k * u) + u < 4 * u := by
      have : k ≤ 2 := by omega
      have hku : k * u ≤ 2 * u := Nat.mul_le_mul_right u this
      omega
    rw [hg.period_u (r + k * u) hge hlt]
    exact ih (by omega)

theorem period_u_mod {u : Nat} {g : Nat → Bool} (hg : ValidColoring u g)
    (n : Nat) (hn1 : 1 ≤ n) (hn4 : n < 4 * u) (hmod : 1 ≤ n % u) :
    g n = g (n % u) := by
  have hu : 1 ≤ u := by
    by_cases h0 : u = 0
    · subst h0; omega
    · omega
  let q := n / u
  have hdiv : n = n % u + q * u := by
    dsimp only [q]
    have := Nat.div_add_mod n u
    rw [Nat.mul_comm] at this
    omega
  have hq : q ≤ 3 := by
    have : q * u ≤ n := by omega
    by_cases hq4 : 4 ≤ q
    · have : 4 * u ≤ q * u := Nat.mul_le_mul_right u hq4
      omega
    · omega
  conv => lhs; rw [hdiv]
  exact period_u_mul hg (n % u) q hmod (Nat.mod_lt n (by omega)) hq

theorem thm_two_clean {u : Nat} {g : Nat → Bool} (hu3 : 3 ≤ u) (hodd : u % 2 = 1)
    (hg : ValidColoring u g) : g 2 = true := by
  have h1 : g (1 + u) = g 1 := hg.period_u 1 (by omega) (by omega)
  rw [hg.one_clean] at h1
  have hdvd : 2 ∣ 1 + u := ⟨(u + 1) / 2, by omega⟩
  exact hg.dvd_clean 2 (1 + u) (by omega) (by omega) (by omega) hdvd h1

theorem thm_two_in_H {u : Nat} {g : Nat → Bool} (hu3 : 3 ≤ u) (hodd : u % 2 = 1)
    (hg : ValidColoring u g) : InH u g 2 := by
  have hg2 : Nat.gcd 2 u = 1 := by
    have hprime2 : IsPrime 2 := ⟨Nat.le_refl 2, fun d hd => by
      have h1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      have h2 : d ≤ 2 := Nat.le_of_dvd (by omega) hd
      omega⟩
    exact prime_not_dvd_imp_gcd_one hprime2 (fun ⟨k, hk⟩ => by omega)
  refine ⟨hg2, ?_⟩
  intro a ha
  have h2a_lt : 2 * a < 4 * u := by have := ha.2.1; omega
  have hg2a : g (2 * a) = true :=
    hg.mul_clean 2 a (by omega) ha.1 h2a_lt (thm_two_clean hu3 hodd hg) ha.2.2.2
  have hcop : Nat.gcd (2 * a) u = 1 := coprime_mul_left hg2 ha.2.2.1
  have hmod_cop : Nat.gcd ((2 * a) % u) u = 1 := by rw [gcd_mod_eq]; exact hcop
  have hmod_ge1 : 1 ≤ (2 * a) % u := by
    by_cases h0 : (2 * a) % u = 0
    · rw [h0, Nat.gcd_zero_left] at hmod_cop; omega
    · omega
  have hg_mod : g ((2 * a) % u) = true := by
    rw [← period_u_mod hg (2 * a) (by have := ha.1; omega) h2a_lt hmod_ge1]
    exact hg2a
  exact ⟨hmod_ge1, Nat.mod_lt _ (by omega), hmod_cop, hg_mod⟩

theorem H_one {u : Nat} {g : Nat → Bool} : InH u g 1 := by
  refine ⟨Nat.gcd_one_left u, ?_⟩
  intro a ha
  rw [Nat.one_mul, Nat.mod_eq_of_lt ha.2.1]
  exact ha

theorem H_mul {u : Nat} {g : Nat → Bool} {h₁ h₂ : Nat}
    (hh₁ : InH u g h₁) (hh₂ : InH u g h₂) : InH u g (h₁ * h₂) := by
  refine ⟨coprime_mul_left hh₁.1 hh₂.1, ?_⟩
  intro a ha
  have h1 := hh₁.2 ((h₂ * a) % u) (hh₂.2 a ha)
  have heq : (h₁ * ((h₂ * a) % u)) % u = (h₁ * h₂ * a) % u := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
  rw [heq] at h1
  exact h1

theorem H_pow {u : Nat} {g : Nat → Bool} {h : Nat} (hh : InH u g h) (k : Nat) :
    InH u g (h ^ k) := by
  induction k with
  | zero => exact H_one
  | succ k ih =>
    rw [Nat.pow_succ]
    exact H_mul ih hh

theorem H_mod_eq {u : Nat} {g : Nat → Bool} {h₁ h₂ : Nat}
    (hh₁ : InH u g h₁) (heq : h₁ % u = h₂ % u) : InH u g h₂ := by
  have hcop : Nat.gcd h₂ u = 1 := by
    rw [← gcd_mod_eq, ← heq, gcd_mod_eq]; exact hh₁.1
  refine ⟨hcop, ?_⟩
  intro a ha
  have hm : (h₂ * a) % u = (h₁ * a) % u := by
    rw [Nat.mul_mod, ← heq, ← Nat.mul_mod]
  rw [hm]
  exact hh₁.2 a ha

theorem H_inv {u : Nat} {g : Nat → Bool} (hu2 : 2 ≤ u) {h : Nat} (hh : InH u g h) :
    ∃ h' : Nat, InH u g h' ∧ (h * h') % u = 1 := by
  have hlt : ∀ i, i ≤ u → h ^ i % u < u := fun i _ => Nat.mod_lt _ (by omega)
  obtain ⟨i, j, hij, _, heq⟩ := pigeonhole_repeat u (fun k => h ^ k % u) hlt
  let d := j - i
  have hd1 : 1 ≤ d := by omega
  have hj_eq : j = i + d := by omega
  have hdvd_diff : u ∣ (h ^ i * h ^ d - h ^ i) := by
    have h1 : h ^ j = h ^ i * h ^ d := by rw [hj_eq, Nat.pow_add]
    have hle : h ^ i ≤ h ^ i * h ^ d := by
      have hpos : 1 ≤ h ^ d := by
        cases h with
        | zero =>
          have := hh.1
          rw [Nat.gcd_zero_left] at this; omega
        | succ _ => exact Nat.one_le_pow d _ (by omega)
      exact Nat.le_mul_of_pos_right _ hpos
    have hmod_eq : (h ^ i * h ^ d) % u = h ^ i % u := by rw [← h1]; exact heq.symm
    have hsub : (h ^ i * h ^ d - h ^ i) % u = 0 := by
      have hA := Nat.div_add_mod (h ^ i * h ^ d) u
      have hB := Nat.div_add_mod (h ^ i) u
      rw [hmod_eq] at hA
      have hq : h ^ i / u ≤ (h ^ i * h ^ d) / u := Nat.div_le_div_right hle
      have hdiff : h ^ i * h ^ d - h ^ i = u * ((h ^ i * h ^ d) / u - h ^ i / u) := by
        rw [Nat.mul_sub]; omega
      rw [hdiff, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hsub
  have hfac : h ^ i * h ^ d - h ^ i = h ^ i * (h ^ d - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
  rw [hfac] at hdvd_diff
  have hcop_hi : Nat.gcd u (h ^ i) = 1 := by
    rw [Nat.gcd_comm]; exact coprime_pow_left hh.1
  have hdvd_d : u ∣ h ^ d - 1 := coprime_dvd_of_dvd_mul hcop_hi hdvd_diff
  have hd_pos : 1 ≤ h ^ d := by
    cases h with
    | zero =>
      have := hh.1; rw [Nat.gcd_zero_left] at this; omega
    | succ _ => exact Nat.one_le_pow d _ (by omega)
  have hmod1 : h ^ d % u = 1 := by
    obtain ⟨k, hk⟩ := hdvd_d
    have : h ^ d = 1 + u * k := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h ^ (d - 1), H_pow hh (d - 1), ?_⟩
  have : h * h ^ (d - 1) = h ^ d := by
    have : d = (d - 1) + 1 := by omega
    conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [this]
  exact hmod1

theorem H_subset_C {u : Nat} {g : Nat → Bool} (hu2 : 2 ≤ u) (hg : ValidColoring u g)
    {h : Nat} (hh : InH u g h) : InC u g (h % u) := by
  have h1 : InC u g 1 := ⟨Nat.le_refl 1, by omega, Nat.gcd_one_left u, hg.one_clean⟩
  have h2 := hh.2 1 h1
  rw [Nat.mul_one] at h2
  exact h2

theorem D_closed_under_H {u : Nat} {g : Nat → Bool} (hu2 : 2 ≤ u)
    {h x : Nat} (hh : InH u g h) (hx : InD u g x) : InD u g ((h * x) % u) := by
  have hcop : Nat.gcd ((h * x) % u) u = 1 := by
    rw [gcd_mod_eq]; exact coprime_mul_left hh.1 hx.2.2.1
  have hge1 : 1 ≤ (h * x) % u := by
    by_cases h0 : (h * x) % u = 0
    · rw [h0, Nat.gcd_zero_left] at hcop; omega
    · omega
  have hfalse : g ((h * x) % u) = false := by
    apply Classical.byContradiction
    intro hne
    have htrue : g ((h * x) % u) = true := by
      cases hval : g ((h * x) % u) with
      | true => rfl
      | false => exact absurd hval hne
    have hinC : InC u g ((h * x) % u) := ⟨hge1, Nat.mod_lt _ (by omega), hcop, htrue⟩
    obtain ⟨h', hh', hinv⟩ := H_inv hu2 hh
    have hback := hh'.2 ((h * x) % u) hinC
    have heq : (h' * ((h * x) % u)) % u = x := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm h' h]
      rw [Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx.2.1]
    rw [heq] at hback
    have := hback.2.2.2
    have := hx.2.2.2
    simp_all
  exact ⟨hge1, Nat.mod_lt _ (by omega), hcop, hfalse⟩

theorem thm_min_D_prime {u P : Nat} {g : Nat → Bool}
    (hu3 : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y) :
    IsPrime P ∧ P % 2 = 1 := by
  have hP_ne1 : P ≠ 1 := by
    intro h1; subst h1; have := hP.2.2.2; rw [hg.one_clean] at this; exact Bool.noConfusion this
  have hP_ne2 : P ≠ 2 := by
    intro h2; subst h2; have := hP.2.2.2; rw [thm_two_clean hu3 hodd hg] at this
    exact Bool.noConfusion this
  have hP3 : 3 ≤ P := by have := hP.1; omega
  have hprime : IsPrime P := by
    refine ⟨by omega, ?_⟩
    intro d hd
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdP : d = P
      · exact Or.inr hdP
      · exfalso
        obtain ⟨k, hk⟩ := hd
        have hd_ge2 : 2 ≤ d := by
          have := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ (by omega); omega
        have hd_lt : d < P := by
          have := Nat.le_of_dvd (by omega) ⟨k, hk⟩; omega
        have hk_ge2 : 2 ≤ k := by
          cases k with
          | zero => simp at hk; omega
          | succ k' =>
            cases k' with
            | zero => simp at hk; exact absurd hk.symm hdP
            | succ _ => omega
        have hk_lt : k < P := by
          have : d * k = P := hk.symm
          have : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd_ge2
          omega
        have hcop_d : Nat.gcd d u = 1 := coprime_of_dvd_left ⟨k, hk⟩ hP.2.2.1
        have hcop_k : Nat.gcd k u = 1 := coprime_of_dvd_left ⟨d, by rw [Nat.mul_comm]; exact hk⟩ hP.2.2.1
        have hgd : g d = true := by
          cases hval : g d with
          | true => rfl
          | false =>
            have hle := hmin d ⟨by omega, by have := hP.2.1; omega, hcop_d, hval⟩
            omega
        have hgk : g k = true := by
          cases hval : g k with
          | true => rfl
          | false =>
            have hle := hmin k ⟨by omega, by have := hP.2.1; omega, hcop_k, hval⟩
            omega
        have hdk_lt : d * k < 4 * u := by have := hP.2.1; omega
        have hgp := hg.mul_clean d k (by omega) (by omega) hdk_lt hgd hgk
        rw [← hk] at hgp
        rw [hP.2.2.2] at hgp
        exact Bool.noConfusion hgp
  have hPodd : P % 2 = 1 := by
    by_cases he : P % 2 = 0
    · have h2d : 2 ∣ P := Nat.dvd_of_mod_eq_zero he
      rcases hprime.2 2 h2d with h1 | h2
      · omega
      · omega
    · omega
  exact ⟨hprime, hPodd⟩

-- Lemma 0.2: M(<2>) <= (u - 1) / 2
theorem exists_pow2_in_upper_half (u d : Nat) (hodd : u % 2 = 1) (hd1 : 1 ≤ d) (hdu : d < u) :
    ∃ k : Nat, u < 2 * (2 ^ k * d) ∧ 2 ^ k * d < u := by
  have haux : ∀ fuel x : Nat, 1 ≤ x → x < u → u - x ≤ fuel →
      ∃ k : Nat, u < 2 * (2 ^ k * x) ∧ 2 ^ k * x < u := by
    intro fuel
    induction fuel with
    | zero => intro x _ hx hle; omega
    | succ fuel ih =>
      intro x hx1 hxu hle
      by_cases hbig : u < 2 * x
      · exact ⟨0, by simp; omega, by simp; exact hxu⟩
      · have h2x_lt : 2 * x < u := by omega
        obtain ⟨k, hk1, hk2⟩ := ih (2 * x) (by omega) h2x_lt (by omega)
        refine ⟨k + 1, ?_, ?_⟩
        · have : 2 ^ (k + 1) * x = 2 ^ k * (2 * x) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
          rw [this]; exact hk1
        · have : 2 ^ (k + 1) * x = 2 ^ k * (2 * x) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
          rw [this]; exact hk2
  exact haux (u - d) d hd1 hdu (Nat.le_refl _)

theorem thm_M_two_le {u : Nat} {g : Nat → Bool} (hu3 : 3 ≤ u) (hodd : u % 2 = 1)
    (hg : ValidColoring u g) : HasCosetBound u g ((u - 1) / 2) := by
  intro a ha1 hau _
  let d := u - a
  obtain ⟨k, hk1, hk2⟩ := exists_pow2_in_upper_half u d hodd (by omega) (by omega)
  refine ⟨2 ^ k, H_pow (thm_two_in_H hu3 hodd hg) k, ?_, ?_⟩
  · have hsum : 2 ^ k * a + 2 ^ k * d = 2 ^ k * u := by
      rw [← Nat.mul_add]; congr 1; omega
    have hmod : (2 ^ k * a) % u = u - 2 ^ k * d := by
      have h1 : 2 ^ k * a = (u - 2 ^ k * d) + (2 ^ k - 1) * u := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have hmul : (2 ^ k - 1) * u + u = 2 ^ k * u := by
          rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left u hpos; omega
        omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · have hsum : 2 ^ k * a + 2 ^ k * d = 2 ^ k * u := by
      rw [← Nat.mul_add]; congr 1; omega
    have hmod : (2 ^ k * a) % u = u - 2 ^ k * d := by
      have h1 : 2 ^ k * a = (u - 2 ^ k * d) + (2 ^ k - 1) * u := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have hmul : (2 ^ k - 1) * u + u = 2 ^ k * u := by
          rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left u hpos; omega
        omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

-- Lemma 0.3: Hyperbolic P-M(H) bounds & Absorption Lemma
theorem thm_P_le_M {u P M : Nat} {g : Nat → Bool}
    (hu2 : 2 ≤ u) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hM : HasCosetBound u g M) : P ≤ M := by
  obtain ⟨h, hh, _, hle⟩ := hM P hP.1 hP.2.1 hP.2.2.1
  have hD := D_closed_under_H hu2 hh hP
  have hPle := hmin ((h * P) % u) hD
  omega

theorem thm_four_u_le_M_mul_P {u P M : Nat} {g : Nat → Bool}
    (hu2 : 2 ≤ u) (hg : ValidColoring u g) (hP : InD u g P)
    (hM : HasCosetBound u g M) : 4 * u ≤ M * P := by
  obtain ⟨pinv, hp1, hpu, hpinv⟩ := mod_inv_exists hu2 hP.2.2.1
  have hcop_pinv : Nat.gcd pinv u = 1 := by
    have : Nat.gcd (P * pinv) u = 1 := by
      rw [← gcd_mod_eq, hpinv]; exact Nat.gcd_one_left u
    exact coprime_of_dvd_left ⟨P, Nat.mul_comm P pinv⟩ this
  obtain ⟨h, hh, hm1, hmle⟩ := hM pinv hp1 hpu hcop_pinv
  let m := (h * pinv) % u
  have hm_ge1 : 1 ≤ m := hm1
  have hmp_mod : (m * P) % u = h % u := by
    dsimp only [m]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm pinv P]
    rw [Nat.mul_mod, hpinv, Nat.mul_one, Nat.mod_mod]
  have hC : InC u g (h % u) := H_subset_C hu2 hg hh
  have hmP_ge : 4 * u ≤ m * P := by
    apply Classical.byContradiction
    intro hlt
    have hlt' : m * P < 4 * u := by omega
    have hmP_ge1 : 1 ≤ m * P := Nat.mul_pos hm_ge1 hP.1
    have hmod_ge1 : 1 ≤ (m * P) % u := by rw [hmp_mod]; exact hC.1
    have hgmP : g (m * P) = true := by
      rw [period_u_mod hg (m * P) hmP_ge1 hlt' hmod_ge1, hmp_mod]
      exact hC.2.2.2
    have hgP : g P = true :=
      hg.dvd_clean P (m * P) hP.1 (Nat.le_mul_of_pos_left P hm_ge1) hlt' ⟨m, Nat.mul_comm m P⟩ hgmP
    rw [hP.2.2.2] at hgP
    exact Bool.noConfusion hgP
  have hle2 : m * P ≤ M * P := Nat.mul_le_mul_right P hmle
  omega

theorem thm_hyperbolic_M_sq {u P M : Nat} {g : Nat → Bool}
    (hu2 : 2 ≤ u) (hg : ValidColoring u g) (hP : InD u g P)
    (hmin : ∀ y, InD u g y → P ≤ y) (hM : HasCosetBound u g M) :
    4 * u ≤ M * M := by
  have h1 := thm_P_le_M hu2 hP hmin hM
  have h2 := thm_four_u_le_M_mul_P hu2 hg hP hM
  have h3 : M * P ≤ M * M := Nat.mul_le_mul_left M h1
  omega

theorem thm_absorption {u M s : Nat} {g : Nat → Bool}
    (hu2 : 2 ≤ u) (hg : ValidColoring u g)
    (hM : HasCosetBound u g M) (hs : InC u g s) (hsM : s * M < 4 * u) :
    InH u g s := by
  refine ⟨hs.2.2.1, ?_⟩
  intro a ha
  obtain ⟨h, hh, hx1, hxle⟩ := hM a ha.1 ha.2.1 ha.2.2.1
  let x := (h * a) % u
  have hxC : InC u g x := hh.2 a ha
  have hsx_lt : s * x < 4 * u := by
    have : s * x ≤ s * M := Nat.mul_le_mul_left s hxle
    omega
  have hgsx : g (s * x) = true :=
    hg.mul_clean s x hs.1 hx1 hsx_lt hs.2.2.2 hxC.2.2.2
  have hcop_sx : Nat.gcd (s * x) u = 1 := coprime_mul_left hs.2.2.1 hxC.2.2.1
  have hmod_cop : Nat.gcd ((s * x) % u) u = 1 := by rw [gcd_mod_eq]; exact hcop_sx
  have hmod_ge1 : 1 ≤ (s * x) % u := by
    by_cases h0 : (s * x) % u = 0
    · rw [h0, Nat.gcd_zero_left] at hmod_cop; omega
    · omega
  have hgsx_mod : g ((s * x) % u) = true := by
    rw [← period_u_mod hg (s * x) (Nat.mul_pos hs.1 hx1) hsx_lt hmod_ge1]
    exact hgsx
  have hsxC : InC u g ((s * x) % u) := ⟨hmod_ge1, Nat.mod_lt _ (by omega), hmod_cop, hgsx_mod⟩
  obtain ⟨h', hh', hinv⟩ := H_inv hu2 hh
  have hfinal := hh'.2 ((s * x) % u) hsxC
  have heq' : (h' * ((s * x) % u)) % u = (s * a) % u := by
    have hstep1 : (h' * ((s * x) % u)) % u = (h' * (s * x)) % u := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hstep2 : (h' * (s * x)) % u = (s * (h' * x)) % u := by
      have : h' * (s * x) = s * (h' * x) := by
        rw [← Nat.mul_assoc, Nat.mul_comm h' s, Nat.mul_assoc]
      rw [this]
    have hstep3 : (h' * x) % u = a % u := by
      dsimp only [x]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm h' h]
      rw [Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
    rw [hstep1, hstep2, Nat.mul_mod s (h' * x), hstep3, ← Nat.mul_mod]
  rw [heq'] at hfinal
  exact hfinal

-- Corollary 0.4: P >= 11 and auto-injection of {3, 5, 7} \ {p1, p2, p3} into H(u)
theorem thm_P_ge_11 {u P : Nat} {g : Nat → Bool}
    (hu3 : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y) : 11 ≤ P := by
  have hM := thm_M_two_le hu3 hodd hg
  have h4 := thm_four_u_le_M_mul_P (by omega) hg hP hM
  have ⟨hPprime, hPodd⟩ := thm_min_D_prime hu3 hodd hg hP hmin
  have hP9 : 9 ≤ P := by
    have hhalf : ((u - 1) / 2) * 2 = u - 1 := by omega
    by_cases hle8 : P ≤ 8
    · have : ((u - 1) / 2) * P ≤ ((u - 1) / 2) * 8 := Nat.mul_le_mul_left _ hle8
      omega
    · omega
  have hne9 : P ≠ 9 := by
    intro h9; subst h9
    rcases hPprime.2 3 ⟨3, rfl⟩ with h1 | h2 <;> omega
  omega

theorem thm_auto_prime_in_H {u P q : Nat} {g : Nat → Bool}
    (hu3 : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hq : IsPrime q) (hqle : q ≤ 7) (hnd : ¬ q ∣ u) : InH u g q := by
  have hP11 := thm_P_ge_11 hu3 hodd hg hP hmin
  have hcop : Nat.gcd q u = 1 := prime_not_dvd_imp_gcd_one hq hnd
  have hqu : q < u := by have := hP.2.1; omega
  have hqC : InC u g q := by
    refine ⟨by have := hq.1; omega, hqu, hcop, ?_⟩
    cases hval : g q with
    | true => rfl
    | false =>
      have := hmin q ⟨by have := hq.1; omega, hqu, hcop, hval⟩
      omega
  have hM := thm_M_two_le hu3 hodd hg
  have hqM : q * ((u - 1) / 2) < 4 * u := by
    have : q * ((u - 1) / 2) ≤ 7 * ((u - 1) / 2) := Nat.mul_le_mul_right _ hqle
    omega
  exact thm_absorption (by omega) hg hM hqC hqM

-- Lemma 0.5: Four-Window H(u)-Shift Lemma
theorem thm_shift_a_not_coprime {u P h s a x : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g)
    (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hh : InH u g h) (ha1 : 1 ≤ a) (haP : a * P < 4 * u)
    (hx1 : 1 ≤ x) (hxP : x < P) (heq : a * P = s * u + h * x) :
    Nat.gcd a u ≠ 1 := by
  intro hcop_a
  have hcop_aP : Nat.gcd (a * P) u = 1 := coprime_mul_left hcop_a hP.2.2.1
  have hmod_eq : (a * P) % u = (h * x) % u := by
    rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right]
  have hcop_hx : Nat.gcd (h * x) u = 1 := by
    rw [← gcd_mod_eq, ← hmod_eq, gcd_mod_eq]; exact hcop_aP
  have hcop_x : Nat.gcd x u = 1 := coprime_of_dvd_left ⟨h, Nat.mul_comm h x⟩ hcop_hx
  have hxC : InC u g x := by
    refine ⟨hx1, by have := hP.2.1; omega, hcop_x, ?_⟩
    cases hval : g x with
    | true => rfl
    | false =>
      have := hmin x ⟨hx1, by have := hP.2.1; omega, hcop_x, hval⟩
      omega
  have hhxC : InC u g ((h * x) % u) := hh.2 x hxC
  have hmod_ge1 : 1 ≤ (a * P) % u := by rw [hmod_eq]; exact hhxC.1
  have hgaP : g (a * P) = true := by
    rw [period_u_mod hg (a * P) (Nat.mul_pos ha1 hP.1) haP hmod_ge1, hmod_eq]
    exact hhxC.2.2.2
  have hgP : g P = true :=
    hg.dvd_clean P (a * P) hP.1 (Nat.le_mul_of_pos_left P ha1) haP ⟨a, Nat.mul_comm a P⟩ hgaP
  rw [hP.2.2.2] at hgP
  exact Bool.noConfusion hgP

theorem thm_shift_b_not_coprime {u P h s b x : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g)
    (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hh : InH u g h) (hb1 : 1 ≤ b) (hbP : b * P < 4 * u)
    (hx1 : 1 ≤ x) (hxP : x < P) (heq : b * P + s * u = h * x) :
    Nat.gcd b u ≠ 1 := by
  intro hcop_b
  have hcop_bP : Nat.gcd (b * P) u = 1 := coprime_mul_left hcop_b hP.2.2.1
  have hmod_eq : (b * P) % u = (h * x) % u := by
    rw [← heq, Nat.add_mul_mod_self_right]
  have hcop_hx : Nat.gcd (h * x) u = 1 := by
    rw [← gcd_mod_eq, ← hmod_eq, gcd_mod_eq]; exact hcop_bP
  have hcop_x : Nat.gcd x u = 1 := coprime_of_dvd_left ⟨h, Nat.mul_comm h x⟩ hcop_hx
  have hxC : InC u g x := by
    refine ⟨hx1, by have := hP.2.1; omega, hcop_x, ?_⟩
    cases hval : g x with
    | true => rfl
    | false =>
      have := hmin x ⟨hx1, by have := hP.2.1; omega, hcop_x, hval⟩
      omega
  have hhxC : InC u g ((h * x) % u) := hh.2 x hxC
  have hmod_ge1 : 1 ≤ (b * P) % u := by rw [hmod_eq]; exact hhxC.1
  have hgbP : g (b * P) = true := by
    rw [period_u_mod hg (b * P) (Nat.mul_pos hb1 hP.1) hbP hmod_ge1, hmod_eq]
    exact hhxC.2.2.2
  have hgP : g P = true :=
    hg.dvd_clean P (b * P) hP.1 (Nat.le_mul_of_pos_left P hb1) hbP ⟨b, Nat.mul_comm b P⟩ hgbP
  rw [hP.2.2.2] at hgP
  exact Bool.noConfusion hgP



-- ============================================================================
-- Section 3: Module 1 — Kernel Lifting Closure (K1, K2, K3)
-- ============================================================================

private def ltePoly (c pt n : Nat) : Nat :=
  1 + n * c * pt + (n * (n - 1) / 2) * (c * c) * (pt * pt)

private theorem tri_succ (n : Nat) :
    (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      have hL : (k + 1 + 1) * (k + 1) = (k + 1) * (k + 1) + (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hR : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [h1, Nat.add_mul_div_left _ _ (by omega)]

theorem lte_poly_expand (c pt n : Nat) :
    ∃ q : Nat, (1 + c * pt) ^ n = ltePoly c pt n + q * (pt * pt * pt) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [ltePoly]
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    rw [Nat.pow_succ, hq]
    let T := n * (n - 1) / 2
    have htri : (n + 1) * n / 2 = T + n := tri_succ n
    refine ⟨q * (1 + c * pt) + T * c * c * c, ?_⟩
    dsimp only [ltePoly]
    simp only [Nat.add_sub_cancel]
    rw [htri]
    have hA : (1 + n * c * pt + T * (c * c) * (pt * pt)) * (1 + c * pt) =
        (1 + (n + 1) * c * pt + (T + n) * (c * c) * (pt * pt)) +
        T * c * c * c * (pt * pt * pt) := by
      have t1 : (1 + n * c * pt + T * (c * c) * (pt * pt)) * (1 + c * pt) =
          1 + n * c * pt + T * (c * c) * (pt * pt) +
          (1 * (c * pt) + (n * c * pt) * (c * pt) + (T * (c * c) * (pt * pt)) * (c * pt)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
      rw [t1]
      have t2 : (n + 1) * c * pt = n * c * pt + c * pt := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have t3 : (T + n) * (c * c) * (pt * pt) = T * (c * c) * (pt * pt) + n * (c * c) * (pt * pt) := by
        rw [Nat.add_mul, Nat.add_mul]
      have t4 : (n * c * pt) * (c * pt) = n * (c * c) * (pt * pt) := by ac_rfl
      have t5 : (T * (c * c) * (pt * pt)) * (c * pt) = T * c * c * c * (pt * pt * pt) := by ac_rfl
      rw [t2, t3, t4, t5, Nat.one_mul]
      omega
    rw [Nat.add_mul]
    have hA' : (1 + n * c * pt + n * (n - 1) / 2 * (c * c) * (pt * pt)) * (1 + c * pt) =
        (1 + (n + 1) * c * pt + (T + n) * (c * c) * (pt * pt)) +
        T * c * c * c * (pt * pt * pt) := hA
    rw [hA']
    have hB : q * (pt * pt * pt) * (1 + c * pt) = q * (1 + c * pt) * (pt * pt * pt) := by ac_rfl
    rw [hB, Nat.add_mul]
    dsimp only [T] at *
    rw [Nat.add_assoc, Nat.add_comm (n * (n - 1) / 2 * c * c * c * (pt * pt * pt))]; congr 1; rw [← Nat.add_mul]

theorem lte_pow_mod_succ (p t c n : Nat) (ht : 1 ≤ t) :
    ∃ q : Nat, (1 + c * p ^ t) ^ n = 1 + n * c * p ^ t + q * p ^ (t + 1) := by
  obtain ⟨q0, hq0⟩ := lte_poly_expand c (p ^ t) n
  have hdvd1 : p ^ (t + 1) ∣ p ^ t * p ^ t := by
    have : p ^ t * p ^ t = p ^ (t + 1) * p ^ (t - 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    exact ⟨p ^ (t - 1), this⟩
  have hdvd2 : p ^ (t + 1) ∣ p ^ t * p ^ t * p ^ t :=
    Nat.dvd_trans hdvd1 ⟨p ^ t, rfl⟩
  obtain ⟨k1, hk1⟩ := hdvd1
  obtain ⟨k2, hk2⟩ := hdvd2
  refine ⟨(n * (n - 1) / 2) * (c * c) * k1 + q0 * k2, ?_⟩
  rw [hq0]
  dsimp only [ltePoly]
  rw [hk2, hk1]
  have h1 : (n * (n - 1) / 2) * (c * c) * (p ^ (t + 1) * k1) =
      (n * (n - 1) / 2) * (c * c) * k1 * p ^ (t + 1) := by ac_rfl
  have h2 : q0 * (p ^ (t + 1) * k2) = q0 * k2 * p ^ (t + 1) := by ac_rfl
  rw [h1, h2, Nat.add_mul]
  omega

theorem lte_step {p t x : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) (ht : 1 ≤ t)
    (hx1 : 1 ≤ x) (hd1 : p ^ t ∣ (x - 1)) (hnd : ¬ p ^ (t + 1) ∣ (x - 1)) :
    p ^ (t + 1) ∣ (x ^ p - 1) ∧ ¬ p ^ (t + 2) ∣ (x ^ p - 1) := by
  obtain ⟨c, hc⟩ := hd1
  have hxe : x = 1 + c * p ^ t := by rw [Nat.mul_comm] at hc; omega
  have hpndc : ¬ p ∣ c := by
    intro ⟨k, hk⟩
    apply hnd
    refine ⟨k, ?_⟩
    rw [Nat.pow_succ]
    have : x - 1 = p ^ t * (p * k) := by rw [hc, hk]
    rw [this]; ac_rfl
  obtain ⟨q0, hq0⟩ := lte_poly_expand c (p ^ t) p
  have hodd : p % 2 = 1 := by
    by_cases he : p % 2 = 0
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
    · omega
  have htri_p : p * (p - 1) / 2 = p * ((p - 1) / 2) := by
    have : p - 1 = 2 * ((p - 1) / 2) := by omega
    conv => lhs; rw [this, ← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
    exact Nat.mul_div_right _ (by omega)
  have hdvd_mid : p ^ (t + 2) ∣ (p * (p - 1) / 2) * (c * c) * (p ^ t * p ^ t) := by
    rw [htri_p]
    have hpow : p * (p ^ t * p ^ t) = p ^ (t + 2) * p ^ (t - 1) := by
      rw [← Nat.pow_add, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    refine ⟨((p - 1) / 2) * (c * c) * p ^ (t - 1), ?_⟩
    calc p * ((p - 1) / 2) * (c * c) * (p ^ t * p ^ t)
        = (p * (p ^ t * p ^ t)) * (((p - 1) / 2) * (c * c)) := by ac_rfl
      _ = p ^ (t + 2) * p ^ (t - 1) * (((p - 1) / 2) * (c * c)) := by rw [hpow]
      _ = p ^ (t + 2) * (((p - 1) / 2) * (c * c) * p ^ (t - 1)) := by ac_rfl
  have hdvd_hi : p ^ (t + 2) ∣ q0 * (p ^ t * p ^ t * p ^ t) := by
    have hpow : p ^ t * p ^ t * p ^ t = p ^ (t + 2) * p ^ (2 * t - 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    refine ⟨q0 * p ^ (2 * t - 2), ?_⟩
    rw [hpow]; ac_rfl
  obtain ⟨m1, hm1⟩ := hdvd_mid
  obtain ⟨m2, hm2⟩ := hdvd_hi
  have hxp : x ^ p - 1 = c * p ^ (t + 1) + p ^ (t + 2) * (m1 + m2) := by
    have h1 : x ^ p = 1 + c * p ^ (t + 1) + p ^ (t + 2) * (m1 + m2) := by
      rw [hxe, hq0]
      dsimp only [ltePoly]
      rw [hm1, hm2, Nat.mul_add]
      have hterm : p * c * p ^ t = c * p ^ (t + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hterm]; omega
    omega
  constructor
  · refine ⟨c + p * (m1 + m2), ?_⟩
    rw [hxp, Nat.mul_add]
    have hpow2 : p ^ (t + 2) = p ^ (t + 1) * p := Nat.pow_succ p (t + 1)
    rw [hpow2]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have hA : p ^ (t + 1) * c = c * p ^ (t + 1) := Nat.mul_comm _ _
    have hB : p ^ (t + 1) * (p * m1) = p ^ (t + 1) * p * m1 := by ac_rfl
    have hC : p ^ (t + 1) * (p * m2) = p ^ (t + 1) * p * m2 := by ac_rfl
    rw [hA, hB, hC]
  · intro ⟨k, hk⟩
    rw [hxp] at hk
    have hsub : c * p ^ (t + 1) = p ^ (t + 2) * (k - (m1 + m2)) := by
      rw [Nat.mul_sub]; omega
    have hpow_pos : 0 < p ^ (t + 1) := Nat.pow_pos (by omega)
    have hmul_eq : p ^ (t + 1) * c = p ^ (t + 1) * (p * (k - (m1 + m2))) := by
      rw [Nat.mul_comm, hsub, Nat.pow_succ]; ac_rfl
    have hc_eq : c = p * (k - (m1 + m2)) := Nat.eq_of_mul_eq_mul_left hpow_pos hmul_eq
    exact hpndc ⟨k - (m1 + m2), hc_eq⟩

theorem lte_exact_val {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) :
    ∀ (k t x e : Nat), 1 ≤ t → 1 ≤ x →
      p ^ t ∣ (x - 1) → ¬ p ^ (t + 1) ∣ (x - 1) →
      p ^ (t + k) ∣ (x ^ e - 1) → p ^ k ∣ e := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _; simp
  | succ k ih =>
    intro t x e ht hx1 hd1 hnd hde
    obtain ⟨c, hc⟩ := hd1
    have hxe : x = 1 + c * p ^ t := by rw [Nat.mul_comm] at hc; omega
    have hpndc : ¬ p ∣ c := by
      intro ⟨m, hm⟩
      apply hnd
      refine ⟨m, ?_⟩
      rw [Nat.pow_succ, hc, hm]; ac_rfl
    have hde1 : p ^ (t + 1) ∣ (x ^ e - 1) := by
      have : p ^ (t + 1) ∣ p ^ (t + (k + 1)) := by
        refine ⟨p ^ k, ?_⟩
        rw [← Nat.pow_add]; congr 1; omega
      exact Nat.dvd_trans this hde
    have hpe : p ∣ e := by
      obtain ⟨q, hq⟩ := lte_pow_mod_succ p t c e ht
      have hxge : 1 ≤ x ^ e := Nat.one_le_pow e x hx1
      have hsub : x ^ e - 1 = e * c * p ^ t + q * p ^ (t + 1) := by
        rw [hxe] at *; omega
      rw [hsub] at hde1
      obtain ⟨m, hm⟩ := hde1
      have h1 : e * c * p ^ t = p ^ (t + 1) * (m - q) := by
        rw [Nat.mul_sub]; have : q * p ^ (t + 1) = p ^ (t + 1) * q := Nat.mul_comm _ _; omega
      have h2 : p ^ t * (e * c) = p ^ t * (p * (m - q)) := by
        rw [Nat.mul_comm, h1, Nat.pow_succ]; ac_rfl
      have h3 : e * c = p * (m - q) := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) h2
      rcases prime_dvd_mul hp ⟨m - q, h3⟩ with h | h
      · exact h
      · exact absurd h hpndc
    obtain ⟨e', he'⟩ := hpe
    have hstep := lte_step hp hp3 ht hx1 ⟨c, hc⟩ hnd
    have hxp1 : 1 ≤ x ^ p := Nat.one_le_pow p x hx1
    have hpow_eq : x ^ e = (x ^ p) ^ e' := by rw [he', Nat.pow_mul]
    rw [hpow_eq] at hde
    have hpow_idx : t + (k + 1) = (t + 1) + k := by omega
    rw [hpow_idx] at hde
    have hd_e' := ih (t + 1) (x ^ p) e' (by omega) hxp1 hstep.1 hstep.2 hde
    obtain ⟨m, hm⟩ := hd_e'
    refine ⟨m, ?_⟩
    rw [he', hm, Nat.pow_succ]; ac_rfl

theorem dvd_pow2_sub_one_of_modPow {e d : Nat} (h : modPow 2 e d = 1) :
    d ∣ (2 ^ e - 1) := by
  rw [modPow_eq] at h
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
  have hdiv := Nat.div_add_mod (2 ^ e) d
  rw [h] at hdiv
  exact ⟨2 ^ e / d, by omega⟩

theorem not_dvd_pow2_sub_one_of_modPow {e d : Nat} (hd : 2 ≤ d) (h : modPow 2 e d ≠ 1) :
    ¬ d ∣ (2 ^ e - 1) := by
  rw [modPow_eq] at h
  intro ⟨k, hk⟩
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
  have h2 : 2 ^ e = 1 + d * k := by omega
  apply h
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

-- Lemma 1.1: Kernel Swallowing Lemma
theorem thm_kernel_swallow {u u₀ m e₀ : Nat} {g : Nat → Bool}
    (hu3 : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hu₀ : 2 ≤ u₀) (_hm : 1 ≤ m) (hu_eq : u = u₀ * m)
    (he₀ : 2 ^ e₀ % u₀ = 1)
    (hord : ∀ e : Nat, 1 ≤ e → e < m → 2 ^ (e * e₀) % u ≠ 1) :
    ∀ x : Nat, x < u → x % u₀ = 1 → InH u g x := by
  let f (j : Nat) : Nat := (2 ^ (j * e₀) % u) / u₀
  have hmod_u₀ : ∀ j : Nat, (2 ^ (j * e₀) % u) % u₀ = 1 := by
    intro j
    have hdvd : u₀ ∣ u := ⟨m, hu_eq⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    rw [Nat.mul_comm, Nat.pow_mul]
    induction j with
    | zero => simp; exact Nat.mod_eq_of_lt (by omega)
    | succ j ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, he₀, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hflt : ∀ j, j < m → f j < m := by
    intro j _
    dsimp only [f]
    have hlt_u : 2 ^ (j * e₀) % u < u₀ * m := by
      have h1 := Nat.mod_lt (2 ^ (j * e₀)) (by omega : 0 < u)
      omega
    exact Nat.div_lt_of_lt_mul hlt_u
  have hfinj : ∀ i j, i < m → j < m → f i = f j → i = j := by
    intro i j hi hj hfeq
    have hmod_eq : 2 ^ (i * e₀) % u = 2 ^ (j * e₀) % u := by
      have hA := Nat.div_add_mod (2 ^ (i * e₀) % u) u₀
      have hB := Nat.div_add_mod (2 ^ (j * e₀) % u) u₀
      rw [hmod_u₀ i] at hA
      rw [hmod_u₀ j] at hB
      dsimp only [f] at hfeq
      rw [hfeq] at hA
      omega
    apply Classical.byContradiction
    intro hne
    have hcase : ∀ a b, a < b → b < m → 2 ^ (a * e₀) % u = 2 ^ (b * e₀) % u → False := by
      intro a b hab hbm hEq
      let d := b - a
      have hd1 : 1 ≤ d := by omega
      have hdm : d < m := by omega
      have hb_eq : b * e₀ = a * e₀ + d * e₀ := by
        rw [← Nat.add_mul]; congr 1; omega
      have hle : 2 ^ (a * e₀) ≤ 2 ^ (a * e₀) * 2 ^ (d * e₀) :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 2 (by omega))
      have hmod2 : (2 ^ (a * e₀) * 2 ^ (d * e₀)) % u = 2 ^ (a * e₀) % u := by
        rw [← Nat.pow_add, ← hb_eq]; exact hEq.symm
      have hdvd : u ∣ (2 ^ (a * e₀) * (2 ^ (d * e₀) - 1)) := by
        rw [Nat.mul_sub, Nat.mul_one]
        have hA := Nat.div_add_mod (2 ^ (a * e₀) * 2 ^ (d * e₀)) u
        have hB := Nat.div_add_mod (2 ^ (a * e₀)) u
        rw [hmod2] at hA
        have hq := Nat.div_le_div_right (c := u) hle
        refine ⟨(2 ^ (a * e₀) * 2 ^ (d * e₀)) / u - 2 ^ (a * e₀) / u, ?_⟩
        rw [Nat.mul_sub]; omega
      have hcop2 : Nat.gcd u (2 ^ (a * e₀)) = 1 := by
        rw [Nat.gcd_comm]
        exact coprime_pow_left (thm_two_in_H hu3 hodd hg).1
      have hdvd_d : u ∣ (2 ^ (d * e₀) - 1) := coprime_dvd_of_dvd_mul hcop2 hdvd
      obtain ⟨k, hk⟩ := hdvd_d
      have hpos : 1 ≤ 2 ^ (d * e₀) := Nat.one_le_pow _ 2 (by omega)
      have hmod1 : 2 ^ (d * e₀) % u = 1 := by
        have : 2 ^ (d * e₀) = 1 + u * k := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      exact hord d hd1 hdm hmod1
    by_cases hlt : i < j
    · exact hcase i j hlt hj hmod_eq
    · exact hcase j i (by omega) hi hmod_eq.symm
  intro x hxu hx1
  have hq_lt : x / u₀ < m := by
    have : x < u₀ * m := by rw [hu_eq] at hxu; exact hxu
    exact Nat.div_lt_of_lt_mul this
  obtain ⟨j, _, hfj⟩ := inj_fin_surj m f hflt hfinj (x / u₀) hq_lt
  have hxeq : 2 ^ (j * e₀) % u = x := by
    have hA := Nat.div_add_mod (2 ^ (j * e₀) % u) u₀
    have hB := Nat.div_add_mod x u₀
    rw [hmod_u₀ j] at hA
    rw [hx1] at hB
    dsimp only [f] at hfj
    rw [hfj] at hA
    omega
  have h2H : InH u g (2 ^ (j * e₀)) := H_pow (thm_two_in_H hu3 hodd hg) (j * e₀)
  exact H_mod_eq h2H (by rw [hxeq, Nat.mod_eq_of_lt hxu])

-- Fast chunk-streaming witness checker (zero Nat.gcd, zero huge powers)
def checkWitWord (u0 p1 p2 p3 g1 g2 M a w : Nat) : Bool :=
  if a == 0 || a ≥ u0 || a % p1 == 0 || a % p2 == 0 || a % p3 == 0 then true
  else
    let e0 := w % 64
    let e1 := (w / 64) % 64
    let e2 := (w / 4096) % 16
    let h := (modPow 2 e0 u0 * modPow g1 e1 u0 * modPow g2 e2 u0) % u0
    let r := (h * a) % u0
    1 ≤ r && r ≤ M

def checkChunk16 (u0 p1 p2 p3 g1 g2 M a chunk : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    checkWitWord u0 p1 p2 p3 g1 g2 M a (chunk % 65536) &&
    checkChunk16 u0 p1 p2 p3 g1 g2 M (a + 1) (chunk / 65536) k

def checkWitChunks (u0 p1 p2 p3 g1 g2 M : Nat) (chunks : List Nat) : Bool :=
  go 0 chunks
where
  go (base : Nat) : List Nat → Bool
    | [] => base ≥ u0
    | c :: cs => checkChunk16 u0 p1 p2 p3 g1 g2 M base c 16 && go (base + 16) cs

theorem checkChunk16_sound (u0 p1 p2 p3 g1 g2 M : Nat) :
    ∀ k base chunk, checkChunk16 u0 p1 p2 p3 g1 g2 M base chunk k = true →
      ∀ a, base ≤ a → a < base + k →
        ∃ w : Nat, checkWitWord u0 p1 p2 p3 g1 g2 M a w = true := by
  intro k
  induction k with
  | zero => intro base _ _ a h1 h2; omega
  | succ k ih =>
    intro base chunk h a h1 h2
    unfold checkChunk16 at h
    simp only [Bool.and_eq_true] at h
    by_cases ha : a = base
    · subst ha; exact ⟨chunk % 65536, h.1⟩
    · exact ih (base + 1) (chunk / 65536) h.2 a (by omega) (by omega)

theorem checkWitChunks_go_sound (u0 p1 p2 p3 g1 g2 M : Nat) :
    ∀ chunks base, checkWitChunks.go u0 p1 p2 p3 g1 g2 M base chunks = true →
      ∀ a, base ≤ a → a < u0 →
        ∃ w : Nat, checkWitWord u0 p1 p2 p3 g1 g2 M a w = true := by
  intro chunks
  induction chunks with
  | nil =>
    intro base h a h1 h2
    unfold checkWitChunks.go at h
    simp only [decide_eq_true_eq] at h
    omega
  | cons c cs ih =>
    intro base h a h1 h2
    unfold checkWitChunks.go at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : a < base + 16
    · exact checkChunk16_sound u0 p1 p2 p3 g1 g2 M 16 base c h.1 a h1 hlt
    · exact ih (base + 16) h.2 a (by omega) h2

theorem thm_coset_bound_lift {u u₀ p1 p2 p3 g1 g2 M : Nat} {g : Nat → Bool}
    (hu3 : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hu₀ : 2 ≤ u₀) (hdvd : u₀ ∣ u)
    (hp1 : 2 ≤ p1 ∧ p1 ∣ u₀) (hp2 : 2 ≤ p2 ∧ p2 ∣ u₀) (hp3 : 2 ≤ p3 ∧ p3 ∣ u₀)
    (hker : ∀ x : Nat, x < u → x % u₀ = 1 → InH u g x)
    (hg1 : InH u g g1) (hg2 : InH u g g2)
    (chunks : List Nat) (hchk : checkWitChunks u₀ p1 p2 p3 g1 g2 M chunks = true) :
    HasCosetBound u g M := by
  intro a ha1 hau hcop
  let a0 := a % u₀
  have hcop0 : Nat.gcd a0 u₀ = 1 := by
    have h1 : Nat.gcd a u₀ = 1 := by
      have : Nat.gcd a u₀ ∣ Nat.gcd a u :=
        Nat.dvd_gcd (Nat.gcd_dvd_left a u₀) (Nat.dvd_trans (Nat.gcd_dvd_right a u₀) hdvd)
      rw [hcop] at this
      exact Nat.eq_one_of_dvd_one this
    dsimp only [a0]; rw [gcd_mod_eq]; exact h1
  have ha0_pos : 1 ≤ a0 := by
    by_cases h0 : a0 = 0
    · rw [h0, Nat.gcd_zero_left] at hcop0; omega
    · omega
  have ha0_lt : a0 < u₀ := Nat.mod_lt a (by omega)
  have hnd : ∀ p, 2 ≤ p → p ∣ u₀ → a0 % p ≠ 0 := by
    intro p hp2 hpu hmod0
    have hpa : p ∣ a0 := Nat.dvd_of_mod_eq_zero hmod0
    have : p ∣ Nat.gcd a0 u₀ := Nat.dvd_gcd hpa hpu
    rw [hcop0] at this
    have := Nat.le_of_dvd (by omega) this; omega
  obtain ⟨w, hw⟩ := checkWitChunks_go_sound u₀ p1 p2 p3 g1 g2 M chunks 0 hchk a0 (by omega) ha0_lt
  unfold checkWitWord at hw
  have hc1 : (a0 == 0) = false := by simp; omega
  have hc2 : decide (a0 ≥ u₀) = false := by simp; omega
  have hc3 : (a0 % p1 == 0) = false := by simp; exact hnd p1 hp1.1 hp1.2
  have hc4 : (a0 % p2 == 0) = false := by simp; exact hnd p2 hp2.1 hp2.2
  have hc5 : (a0 % p3 == 0) = false := by simp; exact hnd p3 hp3.1 hp3.2
  rw [hc1, hc2, hc3, hc4, hc5] at hw
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hw
  let e0 := w % 64
  let e1 := (w / 64) % 64
  let e2 := (w / 4096) % 16
  let h_raw := 2 ^ e0 * g1 ^ e1 * g2 ^ e2
  have hh_raw_H : InH u g h_raw :=
    H_mul (H_mul (H_pow (thm_two_in_H hu3 hodd hg) e0) (H_pow hg1 e1)) (H_pow hg2 e2)
  have hh_mod : h_raw % u₀ = (modPow 2 e0 u₀ * modPow g1 e1 u₀ * modPow g2 e2 u₀) % u₀ := by
    dsimp only [h_raw]
    rw [modPow_eq, modPow_eq, modPow_eq]
    rw [Nat.mul_mod (2 ^ e0 * g1 ^ e1) (g2 ^ e2), Nat.mul_mod (2 ^ e0) (g1 ^ e1)]
    rw [Nat.mul_mod ((2 ^ e0 % u₀) * (g1 ^ e1 % u₀)) (g2 ^ e2 % u₀), Nat.mod_mod]
  let r0 := (h_raw * a) % u₀
  have hr0_eq : r0 = ((modPow 2 e0 u₀ * modPow g1 e1 u₀ * modPow g2 e2 u₀) % u₀ * a0) % u₀ := by
    dsimp only [r0, a0]
    rw [Nat.mul_mod, ← hh_mod, ← Nat.mul_mod]
  have hr0_1 : 1 ≤ r0 := by rw [hr0_eq]; exact hw.1
  have hr0_le : r0 ≤ M := by rw [hr0_eq]; exact hw.2
  have hr0_lt_u : r0 < u := by
    have : r0 < u₀ := Nat.mod_lt _ (by omega)
    have : u₀ ≤ u := Nat.le_of_dvd (by omega) hdvd
    omega
  have hcop_ha : Nat.gcd (h_raw * a) u = 1 := coprime_mul_left hh_raw_H.1 hcop
  obtain ⟨inv, _, _, hinv⟩ := mod_inv_exists (by omega) hcop_ha
  let z := (r0 * inv) % u
  have hz_lt : z < u := Nat.mod_lt _ (by omega)
  have hz_mod : z % u₀ = 1 := by
    dsimp only [z]
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have h1 : (h_raw * a * inv) % u₀ = 1 := by
      have htmp : (h_raw * a * inv) % u % u₀ = 1 % u₀ := by rw [hinv]
      rw [Nat.mod_mod_of_dvd _ hdvd] at htmp
      rw [Nat.mod_eq_of_lt (by omega : 1 < u₀)] at htmp
      exact htmp
    have h2 : (r0 * inv) % u₀ = ((h_raw * a) % u₀ * inv) % u₀ := rfl
    rw [h2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h1]
  have hzH : InH u g z := hker z hz_lt hz_mod
  refine ⟨z * h_raw, H_mul hzH hh_raw_H, ?_, ?_⟩
  · have heq : (z * h_raw * a) % u = r0 := by
      dsimp only [z]
      rw [Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_assoc r0 inv (h_raw * a), Nat.mul_comm inv (h_raw * a)]
      rw [Nat.mul_mod r0 ((h_raw * a) * inv), hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hr0_lt_u]
    rw [heq]; exact hr0_1
  · have heq : (z * h_raw * a) % u = r0 := by
      dsimp only [z]
      rw [Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_assoc r0 inv (h_raw * a), Nat.mul_comm inv (h_raw * a)]
      rw [Nat.mul_mod r0 ((h_raw * a) * inv), hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hr0_lt_u]
    rw [heq]; exact hr0_le

-- Witness tables for Module 1 base moduli
def wit105_2 : List Nat := [
  0x0,
  0x90000000200000000000b000000000005000b000000000007000000000000,
  0x400040000000a000500000003000000000006000700000000000b00000007,
  0x8000100000001000100000000000000000001000a0000000000000000,
  0x20000000000050000000600040000000800000000000a0003000000000006,
  0x300000003000000000005000900000004000000000002000200000000,
  0x900080000000700000000000000060000,
]
def wit315_2 : List Nat := [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x50000000000000000000000000000000000000000000000000000,
  0x300000000000300000003000300000000000b0000000700000000000a0000,
  0x4000400000000000400000008000700000006000000000003000000000003,
  0x100090000000000000000000900050000000500050000000700000000,
  0x10001000000000001000000010001000000010001000000000000,
  0x1000000000001000100000000000100000000000100000001000100000001,
  0x100000000000000010000000000010000000100000000000100010000,
  0x400000004000000000004000000000000000b000000060001000000010001,
  0x200000000000a000000000006000600000000000500000005000900000000,
  0x200020000000200000000000200020000000000020000000200020000,
  0x6000000050005000000000000000000020002000000000000000000020002,
  0x300000003000300000003000000000003000300000000000700000006,
  0x400000000000400040000000400000000000700060000000000030000,
  0x80007000000060000000000000005000000000008,
]
def wit315_2_11 : List Nat := [
  0x0,
  0x4b0000004000000000000b00000000010001400000000000c5000001460008,
  0x460108000001400041000000030000000000c4000700000000014500000007,
  0x4a004300000105004000000000000000000105000a0000000000000000,
  0x20000000000c3000000060080000000c000000000014400c7000000000006,
  0x4500000107000000000005014000000040000000000148000200000000,
  0x1020000008701040000000900840000000700000000000000820000,
  0xc3000000000049000000420100000000000104000000480000000000850000,
  0x14000c00000000000c9000000830143000000c6000000000087000000000005,
  0x10102000000000000000000c200800000004600050000008b00000000,
  0x400040000000000100000000c60147000000010001000000000000,
  0xc8000000000044010600000000010600000000004700000042000400000008,
  0x8300000000000000060000000001490000000300000000008100c10000,
  0x88000000c40000000001010000000000000086000001030088000000850008,
  0x20000000001030000000000810047000000000141000000ca008400000000,
  0xc200c00000010700000000004800430000000000410000010000c70000,
  0xcb0000008900c50000000000000000008000860000000000000000014a0004,
  0x14b000000c00108000000440000000000c8000300000000008200000142,
  0x800000000001090045000000040000000000c0008a0000000000800000,
  0x10101000000010b000000000000010a0000000000c1,
]
def wit165_2_7 : List Nat := [
  0x0,
  0x4000000c50044000000400000000000030000000000000000000000000000,
  0x5000200000000000200000145000000000085004400000000008000000081,
  0x300800000004100c40000004300000000000700c00000000000400000,
  0x1040000000000840000004300400000004000000000004300c2000000000080,
  0x400000001000100000001000000000001000000000001014400000000,
  0x1000000004100060000000300c00000004500000000008000400000,
  0x2000000000002000001050000000000400040000000c30000000000810042,
  0x40000000000082000001010042000000c1004600000041000000000002,
  0x10301400000000000000000008301020000004700420000000300000000,
  0x1430142000001410000,
]
def wit495_2_7 : List Nat := [
  0x0,
  0x4000000c50104000000c00000000001810000000000000000000000000000,
  0x501800000000000820000014500000000020301c200000000020300000004,
  0x300800000014200c40000010300000000008d00c00000000000c60000,
  0x104000000000202000001c10040000000400000000002020148000000000003,
  0x40000010d0080000000420000000000810000000000c1014400000000,
  0x18600000041008c000000c401cc000000cb0000000000c5014c0000,
  0x20000000000020000000d0000000001c40141000000c300000000018d0102,
  0x400000000000820000010102010000014701c4000000c7000000000002,
  0x10301c6000000000000000002010188000000cd01c00000004400000000,
  0x8300800000000001800000010000c00000014301c8000001410000,
  0x85000000000003000000000000010c000000800183000000c0004100000000,
  0x1cb00000000008500ca0000000000440000008100c40000014b01400000,
  0x2420000004300000000018500040000000000400000008b00880000000000c3,
  0x4301c30000014000000000008400c200000000018100000104018c00000101,
  0x1000000000001000000000001004c00000000000c00000000010a0000,
  0x6000000830146000001c300000000008000c6000000000182000000010001,
  0x105000000000040004000000149000000000081014300000000010000000200,
  0x1870042000001cd00cc0000014d00000000008000430000000000c20000,
  0x830102000001c500c80000000300000000000001c0000000000200,
  0x84000001800101000001c90142000001c7000000000189014000000000,
  0x860000004500820000014000860000000000000000018400c10000,
  0x44000000000080000001820100000002430044000000400000000000890000,
  0x700840000000000810000018300020000000000020000004d00000000010b,
  0x430240000000000080000000c3010600000041014a0000014400000000,
  0x10201ca00000000018a000000000084000000c90004000001c00000,
  0x45000000000100004000000000008a000000870046000001c00000000000c2,
  0x24100000000010700420000000000080000008201840000000300c00000,
  0x460000004100000000018001c10000000001030000018b0000000000050100,
  0x470042000001c20000000000000006000000000108000000090083000000c1,
  0x4b004a0000004900000000000b004800000000000000000109000a0000,
]
def wit825_2_7 : List Nat := [
  0x0,
  0x1820000014b000c000000050000000002070000000000000000000000000000,
  0x8b0206000000000140000000d3000000000013004400000000008000000049,
  0x181018c00000041014a0000000b00000000020b00040000000002440000,
  0x210000000000012000000430208000000070000000000c90240000000000048,
  0x8a000002050200000000420000000000c20000000000c100d200000000,
  0x8e00000185020a000000030146000001c300000000024300c60000,
  0x880000000001800000018b000000000040004000000149000000000213000a,
  0x60000000000820000000900c800000253024a00000245000000000047,
  0x20f0048000000000000000000110188000000cd00420000020700000000,
  0x14300c10000000002020000010000c0000000d1024e000001c70000,
  0x850000000000890000000000000204000002490082000001c3004100000000,
  0x14500000000010b01c2000000000044000001c70242000000c501040000,
  0x2420000004300000000008d0142000000000184000002090002000000000002,
  0x2470040000000400000000001c10148000000000181000000c3021200000009,
  0x870000000001c5000000000102025000000000018a0000000000840000,
  0x6000002010252000002490000000000c502440000000000040000010d0046,
  0x930000000000050186000001cf0000000000810188000000000008000000c7,
  0x1870100000001cd00cc0000004100000000010502060000000001480000,
  0x18f020e00000047014e000000030000000000000184000000000010,
  0x1800000008501460000004b00d00000024d00000000009101c600000000,
  0x192000001030142000000c002040000000000000000020100800000,
  0xca0000000002480000008100040000005301c2000000400000000001810000,
  0x1850084000000000081000001110088000000000108000001cb000000000203,
  0x4300500000000001c600000241000e0000014200c40000010300000000,
  0x1014400000000010400000000010a000001c10182000000c50000,
  0x45000000000183014c00000000020800000001000100000001000000000001,
  0x24100000000018d004200000000020c00000245008c0000014100c00000,
  0x1c4000000c700000000018000c00000000000c2000002110000000002090008,
  0x24b02460000008900000000000000400000000002000000008f01c000000147,
  0x24f01c80000004900000000018900ce00000000000000000083000a0000,
  0x1c80000010500860000000000000000008301c4000000000144000002030101,
  0x18200c400000243004400000143000000000003000000000000010c00000045,
  0x5010e0000000002000000025100000000008502480000000001c20000,
  0x1400000014900800000018701d00000018900000000000702020000000000c6,
  0x920000000001900000014f00040000018500000000010101ce00000000,
  0x18200000193010400000205000000000081000000000147004c0000,
  0x1c00000000001860000008201120000010901cc000000cb0000000000050040,
  0x200020000000000020000010500000000018301000000005100000000000f,
  0x1c000000000018e0000020d0246000000c100460000014d00000000,
  0xb024c000000000000000002010090000001c500c8000000c10000,
  0x1c90106000000000084000001450204000001c9004a000000cf,
  0x20300000000010f0000000000000086000001c302000000004501440000,
  0x820000004d0000000001910150000000000102000001410100000001d10140,
  0x1010052000001c100000000011300c000000000004000000183018000000000,
  0xc900c20000014000000000024700c20000000000800000000301060000,
  0x1c40000014500000000010700000000020501ca00000000000c000000000202,
  0x41018400000083004e0000015100000000008001d200000000011000000087,
  0xd0000000000c30141000000c300000000010701020000000001000000,
  0x1080000010100420000004f0152000001d30000000001c50180000000000240,
  0x10901020000015301c00000018100000000000000c400000000,
  0x14301420000014100000000010301400000,
]
def wit2475_2_7 : List Nat := [
  0x0,
  0x1960000017301cb0000024f00000000022f0000000000000000000000000000,
  0xb3022e000000000140000000d300000000003b006c0000000000ca00000208,
  0x19501a0000000550172000001ca00000000021f024e00000000018d0000,
  0x22400000000003a0000006b01ce000002430000000000c90268000000000207,
  0xb20000022d0210000000420000000001400000000000c100d200000000,
  0xa200000108021e0000024d015a000001eb00000000018c00da0000,
  0x4e0000000001940000019f00000000008b00540000017100000000023b01c9,
  0x2420000000000820000001d00c800000267027200000259000000000206,
  0x2230070000000000000000000390188000000cd006a000001cd00000000,
  0x8c01400000000001850000010000c0000000d10276000001ef0000,
  0x850000000000b1000000000000022c0000020f0096000001d7004100000000,
  0x15900000000013301ea000000000044000001c7018b000000d900ca0000,
  0x242000000430000000000a101560000000001070000021d001600000000024c,
  0x247008a000000530000000001c1017000000000018100000089023a000001c8,
  0x4d0000000001c5000000000193025000000000019e0000000000980000,
  0x60000014a02660000027100000000000e025800000000002c000001210205,
  0x930000000002410186000001f700000000008100d100000000001c000000c7,
  0x1870100000001cd00cc0000006900000000008801cc00000000010e0000,
  0x1a302220000006f017600000003000000000000014a000000000038,
  0x1ca00000099008f0000007300d0000002750000000000a501ee00000000,
  0x1a600000103008b00000140014d0000000000000000018400460000,
  0xf200000000020e0000009500180000007b01d6000000400000000001a90000,
  0x19900840000000000810000011100b0000000000108000001df00000000022b,
  0x4300780000000001c60000018a0022000001d300d8000000c900000000,
  0x150158000000000118000000000132000001e900cb000000d90000,
  0x45000000000106016000000000021c000000150092000001c000000000024b,
  0x2410000000001b5004200000000020c0000020b00a00000015500c00000,
  0x1d8000000ef00000000018000d40000000000880000023900000000020901c7,
  0x24b0246000000890000000000000052000000000228000000b701c00000016f,
  0x24f01dc0000004900000000019d00f600000000000000000097000a0000,
  0x18e00000105004c0000000000000000000601c4000000000144000002030192,
  0x200000d000002570092000000c600000000002b000000000000012000000204,
  0x5010e000000000149000002650000000000ad02700000000001880000,
  0x140000001490080000000d001e40000014f00000000001b02020000000000c6,
  0x920000000001900000014f02400000018500000000011501f600000000,
  0x196000001bb0087000001cb00000000008100000000010d00600000,
  0x1c000000000018600000100013a0000005201cc000000cb0000000000530068,
  0x200020000000000020000012d00000000014900c600000051000000000037,
  0x1d00000000001a200000221018f000000d5006e0000017500000000,
  0x1f02740000000000000000020100a4000001ed00dc000000440000,
  0x1c900cc0000000000980000008e0187000001f10072000000cf,
  0x14c000000000123000000000000009a000001c301830000004501580000,
  0x48000000750000000001a501780000000001020000008a0110000001f90140,
  0x101007a000001d5000000000113010a000000000040000001ab01a800000000,
  0xf100d60000014000000000020d00c200000000009400000017011a0000,
  0x18a000000c800000000010700000000020501de00000000000c00000000022a,
  0x20001980000008300620000015100000000008001e6000000000110000000af,
  0x2100000000004601d2000000d700000000012f00c80000000001000000,
  0x11c00000115004200000077017a000001fb0000000001c50180000000000189,
  0x13101020000015301e8000000ca00000000000000d800000000,
  0x120000004d00140000015701420000015500000000011701400000,
  0x140000009100100000000d00140000000000000000004b024a,
  0x2700440000000000800000004901050000015f02480000000500000000021b,
  0x20b001200000000020a0000009f0206000000000154000000fb00000000,
  0x8f024000000000000e0000018101b400000041014a0000000b0000,
  0xc200000000008700e6000000000238000000000012000000570208000001c6,
  0x1d700000000024300ee00000000008a00000219024a000000d300000000,
  0x8e0000015d00000000022702460000000000b600000199023200000003016e,
  0x253024a0000024500000000004700880000000001030000018b000000000051,
  0xf500420000015000000000000000060000000000960000000900110000,
  0x9000000f9024e000001db00000000020f004800000000000000000025019c,
  0x1920005000001c300c000000000000000000143015200000000020200000191,
  0x18d0208000000c501040000004b00000000009d00000000000002040000,
  0x18400000209002a0000000000100000014500000000011f01c2000000000203,
  0x2000000000c02120000000902560000009100000000008d00c500000000,
  0x1b20000000000ac0000026f00400000004000000000018701480000,
  0x26c0000000000040000010d000c000002460000000001480000000001800264,
  0xa9014e0000000000300000008d001a00000201027a0000025d0000000000c5,
  0x1190206000000000148000000bb0000000001c400cf000001e300000000,
  0x184000000000010000001af0114000001f500e0000000550000,
  0x26100000000009101c60000000000000000018f02360000005b014e00000009,
  0x215008000000000018000000085010c0000005f00e40000,
  0x145000000d100000000019500000000000001ba000000860108000000c001ca,
  0x51000001cb00000000021700ca00000000024800000081005200000067,
  0x1c000ec0000004c00000000018502430000000001000000013900880000,
  0x10a000001d50148000000c5000000000009005000000000010f000002410036,
  0x1000100000001000000000001000000000001016c00000000012c00000000,
  0x18e00b40000014100d40000006d00000000019701740000000002300000,
  0xc2000002250000000001cf0244000002690000000001a10056000000000220,
  0x200000000a301090000015b01ec000000db000000000211004300000000,
  0x83001e00000273025a0000004f000000000000008c0000,
  0x1d800000000008d0000018601010000027701f00000007100000000018900ce,
  0x1700000000000001340000004501c8000000cb008600000000000000000097,
  0x9902480000000001c200000182008a0000024300440000015700000000,
  0x7014b00000000000f0000002d01220000000001c6000002510000,
  0x14b00000000010101ce0000000000890000010f00940000018701f8000000d2,
  0x4700000000009000740000000000a60000000001a40000017700040000,
  0x1e0000000f300000000001900400000000001aa000001a701040000014e0000,
  0xcc01000000007900000000002301d400000000019a00000082011200000109,
  0xc100460000016100000000009301c10000000000160000011900000000,
  0xb8000001d900f0000000d5000000000000020a0000000001b60000020d020c,
  0x1450204000001dd004a000000f700000000000b024c00000000000000000229,
  0x18902000000009300c70000000000000000018f01060000000000070000,
  0x11600000141014a000001e501500000020300000000010f00000000000000ae,
  0x5400000197018000000000008200000061000000000191015000000000,
  0x300000003012e000000c70052000001c100000000013b00c00000,
  0x1f2000000000020000000000202000000dd0045000001d100000000019000d6,
  0x11101fa0000000001240000009b01c4000001590000000000cd000000000188,
  0x11b01020000000001140000004101ac0000004900760000017900000000,
  0x18b00c90000000002060000000d0000000000d70141000000c30000,
  0x1810000000000000047000000000130000001010201000000630152000001e7,
  0x14100000000010301540000000000000000011d01160000017b01c00000,
  0x600000000000000000011000e00000000004c00000013004e000001430156,
  0x14b000c00000013000000000207000000000000002800000080004a00000249,
  0xc3000000e700000000001300580000000000900000000f01820000,
  0x18c0000008f015e0000024700000000023300040000000002440000008b021a,
  0x2600000043015100000007000000000012025400000000004800000104,
  0x2050200000000c000000000015300000000000a00fa0000000002100000,
  0x8e00000185020a000000110146000001c300000000020900c600000000009e,
  0x180000001b3000000000040004000000149000000000213000a00000000,
  0xaa00000031008e0000027b025e0000026d00000000000d02470000,
  0x5c0000000000000000001101b0000000e100560000020700000000000001c5,
  0x10900c1000000000216000001800086000000e50262000001c7000000000237,
  0x8900000000000002180000024900820000014600d20000000000000000,
  0x10b01d600000000000a000001100242000000ed004d000002440000,
  0x570000000000b501420000000001980000023100020000000000020000016d,
  0x8d00000000010a015c000000000212000000c3022600000245026a0000,
  0x1d9000000000102027800000000018a0000000000840000025b0050,
  0x1c702520000024900000000008b024400000000001800000135004600000087,
  0x5014c000001cf000000000095018800000000000800000010002e0000,
  0x83000001e100f400000041000000000105014f000000000091000000a70000,
  0x1b7020e000000470162000001c200000000000000cd0000000000240000019b,
  0x801460000004b00f80000024d0000000000b901da0000000000000000,
  0x192000001170142000001510204000000000000000002010094000000000190,
  0x1910000000400040000005301c2000000c0000000000181000000000000,
  0x11200000125009c0000000000ce000001f300000000020300de0000,
  0x6400000000018c00000207000e0000014200c4000001030000000001ad004a,
  0x4f014400000000010400000000011e000001c1018200000048000000000202,
  0x183014c0000000002080000002900800000000700000000000f00000000,
  0x18d009000000000023400000245008c000000c400e8000000590000,
  0xc700000000020000c000000000000b00000211000000000152000800000255,
  0x24800000000000000400000000002140000008f01860000014701c40000,
  0x1c80000005d0000000001b100e2000000000000000000ab00320000025f026e,
  0x4e024500000000000000000083014700000000010a00000217018000000263,
  0x26b005800000143000000000003000000000000010c0000000b01110000,
  0x13600000000020000000279000000000085025c00000000010b0000021300c4,
  0x9200a80000014d01d00000018900000000002f01c800000000008c00000019,
  0x1b80000016301c3000000ce00000000008401e20000000001060000,
  0x18200000193011800000205000000000240000000000147004c0000000000ba,
  0x1ae000001130126000000cf01f4000000df000000000005005400000000,
  0x500000010500000000018300490000006500000000000f01430000,
  0x1c000000000018e000002350246000000e9005a0000014d0000000000800008,
  0x330260000000000000000002150090000001c500c8000000c1000000000000,
  0x112004f0000000000840000010b0218000001c9005e000000e300000000,
  0x13700000000000000860000010c0214000000590144000000000000,
  0x4d0000000001b90164000000000085000001070100000001d1018a000001c9,
  0x14400000000012700d00000000000060000018301940000000002410000,
  0xc2000001c000000000024700ea0000000000800000005101060000004a0066,
  0x14500000000005000000000021901ca000000000034000000000216000000c9,
  0x242004e0000016500000000010001d200000000013800000087010d0000,
  0xc301c0000000eb000000000107004b000000000128000000070184,
  0x12900080000004f0166000001d300000000010e014600000000024000000035,
  0x109012a0000016701d40000014700000000000000c40000000001080000,
  0x16b016a0000016900000000012b0168000000000000,
]
def wit195_2_7 : List Nat := [
  0x0,
  0x0,
  0x0,
  0x4000400000004000400000004000000000000200000000000000020000,
  0x3000000030080000000030041000000410000000000800043000000000080,
  0x8100000080000000000040004000000040000000000006008100000000,
  0x10000000100010000000000010000000100000000000100c10000,
  0x41000000000080000000030001000000010001000000010000000000010001,
  0x4000000000000700000004008000000042004200000044000000000041,
  0x200020000000000020000000200020000000200020000004000000000,
  0x400040000000000000000001000005000000800045000000420000,
  0x14000000000008000470000000000410000000001010000004600c000000080,
  0xc001410000,
]
def wit585_2_7 : List Nat := [
  0x0,
  0x0,
  0x0,
  0x14200c20000014000c0000000050000000000c000000000000001420000,
  0x3000000030003000000030145000000c300000000004400c5000000000042,
  0xb0000000500000000004000400000004000000000000600c000000000,
  0x8300000105004200000000008300000101000000000141004b0000,
  0x41000000000141000000c10083000000060083000000c00000000000c20004,
  0xc2000000000089000001080043000000c4014000000044000000000041,
  0x200020000000000020000000200020000000200020000014400000000,
  0x400040000000000000000000080005000000c500c7000001410000,
  0x4800000000000a00c900000000000400000000008b00000046004300000008,
  0x8200000000008001000000000000430000008101400000004a00cb0000,
  0x3000000000000000000820103000000000104000000410041000000410000,
  0x8000050000008200000000008100c00000000000c20000008000c100000003,
  0x4000400000004000000000014000000000000000c00000008200430000,
  0x1020000008100c3000001450000000000800043000000000100000000400040,
  0x800000000000c1010100000081000000000088004400000000010700000042,
  0x100010000000000010000000100000000000101430000000001030000,
  0xc0000001000001000000010001000000010000000000010001000000000001,
  0x70000000400c00000014600c4000000c6000000000080014000000000,
  0xc30000008001000000008401020000004000000000000000400000,
  0x30000000000000000008a0109000000800045000000420000000000840007,
  0x800047000000000041000000000009000000c8014200000080000000000003,
  0x420042000000000080000000440082000000c00049000000ca00000000,
  0x1000081000000000082000001400080000000040000000001040000,
  0x45000000000103008200000000004000000040004000000040004000000000,
  0x200000000000200000000000000020000010400810000010200820000,
  0x41000000410000000000c10147000000000080000000c00100000000020002,
  0x14300800000000400000000010a0081000000000085000000c40080000000c0,
  0xc00000004300000000008300c10000000000810000004200000000,
  0x105000001000040000000400000000000400040000000000100000000830140,
  0x86008000000042004200000148000000000100000300000000008000000003,
  0x1010084000000c00080000000c2000000000000014400000000010b0000,
  0x1000087000000430149000000c00000000001060100000000000041,
  0x800000000001010000014a00c000000100000000000085008000000000,
  0x142014100000140000000000102014b0000,
]
def wit195_2_7_11 : List Nat := [
  0x4100000000310000000000010100420000000000800000008100000000,
  0x3047000001410040000000000000000011403007000000001041000030420100,
  0x2007104700003006300100001004000000001040004600000000304100000007,
  0x30460004000010060140000000c100000000304400000000000000020000,
  0x2080000030c010c10000004521400000100000000000304020c0000000000006,
  0x200600001046000000001080300500003000000000002001100300000000,
  0x11410000104230430000000031010000004300000000000120460000,
  0x10070000000030450000000321000000300210050000004700000000314000c0,
  0x10810000000020020000208130c1000021411001000020c1000000000005,
  0x21013003000000003141000010c010430000308000440000204700000000,
  0x10443081000000000000000020032000000010022040000011000000,
  0x2043000000002005204200000000104500000000200400002041110100003004,
  0x204520440000,
]

-- Kernel reflection checks for all 10 Module 1 base moduli
theorem chk_105_2 : checkWitChunks 105 3 5 7 1 1 17 wit105_2 = true := by decide +kernel
theorem chk_315_2 : checkWitChunks 315 3 5 7 1 1 107 wit315_2 = true := by decide +kernel
theorem chk_315_2_11 : checkWitChunks 315 3 5 7 11 1 13 wit315_2_11 = true := by decide +kernel
theorem chk_165_2_7 : checkWitChunks 165 3 5 11 7 1 19 wit165_2_7 = true := by decide +kernel
theorem chk_495_2_7 : checkWitChunks 495 3 5 11 7 1 19 wit495_2_7 = true := by decide +kernel
theorem chk_825_2_7 : checkWitChunks 825 3 5 11 7 1 19 wit825_2_7 = true := by decide +kernel
theorem chk_2475_2_7 : checkWitChunks 2475 3 5 11 7 1 19 wit2475_2_7 = true := by decide +kernel
theorem chk_195_2_7 : checkWitChunks 195 3 5 13 7 1 47 wit195_2_7 = true := by decide +kernel
theorem chk_585_2_7 : checkWitChunks 585 3 5 13 7 1 47 wit585_2_7 = true := by decide +kernel
theorem chk_195_2_7_11 : checkWitChunks 195 3 5 13 7 11 1 wit195_2_7_11 = true := by decide +kernel

-- Small primality proofs
theorem prime_3 : IsPrime 3 := ⟨by omega, fun d hd => by
  have h1 := Nat.pos_of_dvd_of_pos hd (by omega); have h2 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hd3 : d = 3
    · exact Or.inr hd3
    · exfalso; have : d = 2 := by omega
      subst this; omega⟩

theorem prime_5 : IsPrime 5 := ⟨by omega, fun d hd => by
  have h1 := Nat.pos_of_dvd_of_pos hd (by omega); have h2 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hd5 : d = 5
    · exact Or.inr hd5
    · exfalso; have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases this with rfl | rfl | rfl <;> omega⟩

theorem prime_7 : IsPrime 7 := ⟨by omega, fun d hd => by
  have h1 := Nat.pos_of_dvd_of_pos hd (by omega); have h2 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hd7 : d = 7
    · exact Or.inr hd7
    · exfalso; have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega⟩

theorem prime_11 : IsPrime 11 := ⟨by omega, fun d hd => by
  have h1 := Nat.pos_of_dvd_of_pos hd (by omega); have h2 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hd11 : d = 11
    · exact Or.inr hd11
    · exfalso
      have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

theorem prime_13 : IsPrime 13 := ⟨by omega, fun d hd => by
  have h1 := Nat.pos_of_dvd_of_pos hd (by omega); have h2 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hd13 : d = 13
    · exact Or.inr hd13
    · exfalso
      have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

theorem dvd_mul_of_coprime {a b n : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by
  obtain ⟨k, hk⟩ := ha
  rw [hk] at hb
  have hbk : b ∣ k := coprime_dvd_of_dvd_mul (by rw [Nat.gcd_comm]; exact hcop) hb
  obtain ⟨m, hm⟩ := hbk
  exact ⟨m, by rw [hk, hm, Nat.mul_assoc]⟩

theorem coprime_prime_pows {p q a b : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd (p ^ a) (q ^ b) = 1 := by
  apply coprime_pow_left
  apply coprime_pow_right
  apply prime_not_dvd_imp_gcd_one hp
  intro hd
  rcases hq.2 p hd with h1 | h2
  · have := hp.1; omega
  · exact hne h2

theorem odd_pow {p a : Nat} (hodd : p % 2 = 1) : p ^ a % 2 = 1 := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hodd]

theorem odd_mul {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1) : (x * y) % 2 = 1 := by
  rw [Nat.mul_mod, hx, hy]

-- Helper to rewrite p^(t + (a - t)) = p^a cleanly
theorem pow_add_sub_eq {p a t : Nat} (h : t ≤ a) : p ^ (t + (a - t)) = p ^ a := by
  congr 1; omega

-- Theorem 1.3 (K1): u = 3^a * 5^b * 7^c (a, b, c >= 1)
theorem thm_K1_closed (a b c : Nat) (g : Nat → Bool)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hg : ValidColoring (3 ^ a * 5 ^ b * 7 ^ c) g) :
    ∀ x : Nat, InD (3 ^ a * 5 ^ b * 7 ^ c) g x → False := by
  intro x hx
  let u := 3 ^ a * 5 ^ b * 7 ^ c
  have hu3 : 3 ≤ u := by
    have h3 : 3 ≤ 3 ^ a := by calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) ha
    have h5 : 1 ≤ 5 ^ b := Nat.one_le_pow b 5 (by omega)
    have h7 : 1 ≤ 7 ^ c := Nat.one_le_pow c 7 (by omega)
    have : 3 * 1 * 1 ≤ 3 ^ a * 5 ^ b * 7 ^ c := Nat.mul_le_mul (Nat.mul_le_mul h3 h5) h7
    omega
  have hodd : u % 2 = 1 := odd_mul (odd_mul (odd_pow (by decide)) (odd_pow (by decide))) (odd_pow (by decide))
  obtain ⟨P, hP, hmin⟩ := exists_min_nat (InD u g) ⟨x, hx⟩
  have hv3_1 : 3 ^ 2 ∣ (2 ^ 12 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
  have hv3_2 : ¬ 3 ^ 3 ∣ (2 ^ 12 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
  have hv5_1 : 5 ^ 1 ∣ (2 ^ 12 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
  have hv5_2 : ¬ 5 ^ 2 ∣ (2 ^ 12 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
  have hv7_1 : 7 ^ 1 ∣ (2 ^ 12 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
  have hv7_2 : ¬ 7 ^ 2 ∣ (2 ^ 12 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
  have h2_12_ge1 : 1 ≤ 2 ^ 12 := Nat.one_le_pow 12 2 (by omega)
  by_cases ha1 : a = 1
  · let m := 5 ^ (b - 1) * 7 ^ (c - 1)
    have hm1 : 1 ≤ m := Nat.mul_pos (Nat.one_le_pow _ 5 (by omega)) (Nat.one_le_pow _ 7 (by omega))
    have hu_eq : u = 105 * m := by
      dsimp only [u, m]; rw [ha1, Nat.pow_one]
      have hb_eq : 5 ^ b = 5 * 5 ^ (b - 1) := by
        have h : b = (b - 1) + 1 := by omega
        conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      have hc_eq : 7 ^ c = 7 * 7 ^ (c - 1) := by
        have h : c = (c - 1) + 1 := by omega
        conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      rw [hb_eq, hc_eq]
      calc 3 * (5 * 5 ^ (b - 1)) * (7 * 7 ^ (c - 1))
          = (3 * 5 * 7) * (5 ^ (b - 1) * 7 ^ (c - 1)) := by ac_rfl
        _ = 105 * (5 ^ (b - 1) * 7 ^ (c - 1)) := rfl
    have hord : ∀ e, 1 ≤ e → e < m → 2 ^ (e * 12) % u ≠ 1 := by
      intro e he1 hem hmod
      have hdvd_u : u ∣ (2 ^ (e * 12) - 1) := by
        have hpos := Nat.one_le_pow (e * 12) 2 (by omega)
        have hdiv := Nat.div_add_mod (2 ^ (e * 12)) u
        rw [hmod] at hdiv; exact ⟨2 ^ (e * 12) / u, by omega⟩
      have hpow_eq : 2 ^ (e * 12) = (2 ^ 12) ^ e := by rw [Nat.mul_comm, Nat.pow_mul]
      rw [hpow_eq] at hdvd_u
      have hd5 : 5 ^ b ∣ ((2 ^ 12) ^ e - 1) := Nat.dvd_trans ⟨3 ^ a * 7 ^ c, by dsimp only [u]; ac_rfl⟩ hdvd_u
      have hd7 : 7 ^ c ∣ ((2 ^ 12) ^ e - 1) := Nat.dvd_trans ⟨3 ^ a * 5 ^ b, by dsimp only [u]; ac_rfl⟩ hdvd_u
      have hbe : 5 ^ (b - 1) ∣ e := lte_exact_val prime_5 (by omega) (b - 1) 1 (2 ^ 12) e (by omega) h2_12_ge1 hv5_1 hv5_2 (by rw [pow_add_sub_eq hb]; exact hd5)
      have hce : 7 ^ (c - 1) ∣ e := lte_exact_val prime_7 (by omega) (c - 1) 1 (2 ^ 12) e (by omega) h2_12_ge1 hv7_1 hv7_2 (by rw [pow_add_sub_eq hc]; exact hd7)
      have hme : m ∣ e := dvd_mul_of_coprime (coprime_prime_pows prime_5 prime_7 (by omega)) hbe hce
      have := Nat.le_of_dvd (by omega) hme; omega
    have hker := thm_kernel_swallow hu3 hodd hg (by omega) hm1 hu_eq (by rw [← modPow_eq]; decide) hord
    have hM := thm_coset_bound_lift hu3 hodd hg (by omega) ⟨m, hu_eq⟩ ⟨by omega, ⟨35, rfl⟩⟩ ⟨by omega, ⟨21, rfl⟩⟩ ⟨by omega, ⟨15, rfl⟩⟩ hker H_one H_one wit105_2 chk_105_2
    have hsq := thm_hyperbolic_M_sq (by omega) hg hP hmin hM
    have hu_ge : 105 ≤ u := by rw [hu_eq]; exact Nat.le_mul_of_pos_right 105 hm1
    omega
  · have ha2 : 2 ≤ a := by omega
    let m := 3 ^ (a - 2) * 5 ^ (b - 1) * 7 ^ (c - 1)
    have hm1 : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ 3 (by omega)) (Nat.one_le_pow _ 5 (by omega))) (Nat.one_le_pow _ 7 (by omega))
    have hu_eq : u = 315 * m := by
      dsimp only [u, m]
      have ha_eq : 3 ^ a = 9 * 3 ^ (a - 2) := by
        have h : a = (a - 2) + 2 := by omega
        conv => lhs; rw [h, Nat.pow_add, Nat.mul_comm]
      have hb_eq : 5 ^ b = 5 * 5 ^ (b - 1) := by
        have h : b = (b - 1) + 1 := by omega
        conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      have hc_eq : 7 ^ c = 7 * 7 ^ (c - 1) := by
        have h : c = (c - 1) + 1 := by omega
        conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      rw [ha_eq, hb_eq, hc_eq]
      calc 9 * 3 ^ (a - 2) * (5 * 5 ^ (b - 1)) * (7 * 7 ^ (c - 1))
          = (9 * 5 * 7) * (3 ^ (a - 2) * 5 ^ (b - 1) * 7 ^ (c - 1)) := by ac_rfl
        _ = 315 * (3 ^ (a - 2) * 5 ^ (b - 1) * 7 ^ (c - 1)) := rfl
    have hord : ∀ e, 1 ≤ e → e < m → 2 ^ (e * 12) % u ≠ 1 := by
      intro e he1 hem hmod
      have hdvd_u : u ∣ (2 ^ (e * 12) - 1) := by
        have hpos := Nat.one_le_pow (e * 12) 2 (by omega)
        have hdiv := Nat.div_add_mod (2 ^ (e * 12)) u
        rw [hmod] at hdiv; exact ⟨2 ^ (e * 12) / u, by omega⟩
      have hpow_eq : 2 ^ (e * 12) = (2 ^ 12) ^ e := by rw [Nat.mul_comm, Nat.pow_mul]
      rw [hpow_eq] at hdvd_u
      have hd3 : 3 ^ a ∣ ((2 ^ 12) ^ e - 1) := Nat.dvd_trans ⟨5 ^ b * 7 ^ c, by dsimp only [u]; ac_rfl⟩ hdvd_u
      have hd5 : 5 ^ b ∣ ((2 ^ 12) ^ e - 1) := Nat.dvd_trans ⟨3 ^ a * 7 ^ c, by dsimp only [u]; ac_rfl⟩ hdvd_u
      have hd7 : 7 ^ c ∣ ((2 ^ 12) ^ e - 1) := Nat.dvd_trans ⟨3 ^ a * 5 ^ b, by dsimp only [u]; ac_rfl⟩ hdvd_u
      have hae : 3 ^ (a - 2) ∣ e := lte_exact_val prime_3 (by omega) (a - 2) 2 (2 ^ 12) e (by omega) h2_12_ge1 hv3_1 hv3_2 (by rw [pow_add_sub_eq ha2]; exact hd3)
      have hbe : 5 ^ (b - 1) ∣ e := lte_exact_val prime_5 (by omega) (b - 1) 1 (2 ^ 12) e (by omega) h2_12_ge1 hv5_1 hv5_2 (by rw [pow_add_sub_eq hb]; exact hd5)
      have hce : 7 ^ (c - 1) ∣ e := lte_exact_val prime_7 (by omega) (c - 1) 1 (2 ^ 12) e (by omega) h2_12_ge1 hv7_1 hv7_2 (by rw [pow_add_sub_eq hc]; exact hd7)
      have h35 : 3 ^ (a - 2) * 5 ^ (b - 1) ∣ e := dvd_mul_of_coprime (coprime_prime_pows prime_3 prime_5 (by omega)) hae hbe
      have hcop35_7 : Nat.gcd (3 ^ (a - 2) * 5 ^ (b - 1)) (7 ^ (c - 1)) = 1 :=
        coprime_mul_left (coprime_prime_pows prime_3 prime_7 (by omega)) (coprime_prime_pows prime_5 prime_7 (by omega))
      have hme : m ∣ e := dvd_mul_of_coprime hcop35_7 h35 hce
      have := Nat.le_of_dvd (by omega) hme; omega
    have hker := thm_kernel_swallow hu3 hodd hg (by omega) hm1 hu_eq (by rw [← modPow_eq]; decide) hord
    have hM1 := thm_coset_bound_lift hu3 hodd hg (by omega) ⟨m, hu_eq⟩ ⟨by omega, ⟨105, rfl⟩⟩ ⟨by omega, ⟨63, rfl⟩⟩ ⟨by omega, ⟨45, rfl⟩⟩ hker H_one H_one wit315_2 chk_315_2
    have hu_ge : 315 ≤ u := by rw [hu_eq]; exact Nat.le_mul_of_pos_right 315 hm1
    have h4u := thm_four_u_le_M_mul_P (by omega) hg hP hM1
    have hP_ge12 : 12 ≤ P := by omega
    have hcop11 : Nat.gcd 11 u = 1 :=
      coprime_mul_right (coprime_mul_right (coprime_pow_right (prime_not_dvd_imp_gcd_one prime_11 (fun ⟨k, hk⟩ => by omega)))
        (coprime_pow_right (prime_not_dvd_imp_gcd_one prime_11 (fun ⟨k, hk⟩ => by omega))))
        (coprime_pow_right (prime_not_dvd_imp_gcd_one prime_11 (fun ⟨k, hk⟩ => by omega)))
    have h11C : InC u g 11 := by
      refine ⟨by omega, by omega, hcop11, ?_⟩
      cases hval : g 11 with
      | true => rfl
      | false => have := hmin 11 ⟨by omega, by omega, hcop11, hval⟩; omega
    have h11H : InH u g 11 := thm_absorption (by omega) hg hM1 h11C (by omega)
    have hM2 := thm_coset_bound_lift hu3 hodd hg (by omega) ⟨m, hu_eq⟩ ⟨by omega, ⟨105, rfl⟩⟩ ⟨by omega, ⟨63, rfl⟩⟩ ⟨by omega, ⟨45, rfl⟩⟩ hker h11H H_one wit315_2_11 chk_315_2_11
    have hsq := thm_hyperbolic_M_sq (by omega) hg hP hmin hM2
    omega

-- Theorem 1.3 (K2): u = 3^a * 5^b * 11^c (a, b, c >= 1)
theorem hyperbolic_contra {u M B : Nat} (hsq : 4 * u ≤ M * M) (hu : B ≤ u) (hM : M * M < 4 * B) : False := by
  omega

theorem thm_lte_order_3primes {p1 p2 p3 : Nat} (a b c k1 k2 k3 t1 t2 t3 e0 : Nat)
    (hp1 : IsPrime p1) (hp1_3 : 3 ≤ p1)
    (hp2 : IsPrime p2) (hp2_3 : 3 ≤ p2)
    (hp3 : IsPrime p3) (hp3_3 : 3 ≤ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (ht1 : 1 ≤ t1) (ht2 : 1 ≤ t2) (ht3 : 1 ≤ t3)
    (hk1 : k1 = 0 ∨ t1 + k1 = a) (hk2 : k2 = 0 ∨ t2 + k2 = b) (hk3 : k3 = 0 ∨ t3 + k3 = c)
    (hv1 : p1 ^ t1 ∣ (2 ^ e0 - 1)) (hn1 : ¬ p1 ^ (t1 + 1) ∣ (2 ^ e0 - 1))
    (hv2 : p2 ^ t2 ∣ (2 ^ e0 - 1)) (hn2 : ¬ p2 ^ (t2 + 1) ∣ (2 ^ e0 - 1))
    (hv3 : p3 ^ t3 ∣ (2 ^ e0 - 1)) (hn3 : ¬ p3 ^ (t3 + 1) ∣ (2 ^ e0 - 1)) :
    ∀ e, 1 ≤ e → e < p1 ^ k1 * p2 ^ k2 * p3 ^ k3 →
      2 ^ (e * e0) % (p1 ^ a * p2 ^ b * p3 ^ c) ≠ 1 := by
  intro e he1 hem hmod
  let u := p1 ^ a * p2 ^ b * p3 ^ c
  have hdvd_u : u ∣ (2 ^ (e * e0) - 1) := by
    have hpos := Nat.one_le_pow (e * e0) 2 (by omega)
    have hdiv := Nat.div_add_mod (2 ^ (e * e0)) u
    rw [hmod] at hdiv; exact ⟨2 ^ (e * e0) / u, by omega⟩
  rw [Nat.mul_comm e e0, Nat.pow_mul] at hdvd_u
  have hx1 : 1 ≤ 2 ^ e0 := Nat.one_le_pow e0 2 (by omega)
  have hd1 : p1 ^ k1 ∣ e := by
    rcases hk1 with rfl | h
    · simp
    · have hda : p1 ^ a ∣ ((2 ^ e0) ^ e - 1) := Nat.dvd_trans ⟨p2 ^ b * p3 ^ c, by dsimp only [u]; ac_rfl⟩ hdvd_u
      exact lte_exact_val hp1 hp1_3 k1 t1 (2 ^ e0) e ht1 hx1 hv1 hn1 (by rw [h]; exact hda)
  have hd2 : p2 ^ k2 ∣ e := by
    rcases hk2 with rfl | h
    · simp
    · have hdb : p2 ^ b ∣ ((2 ^ e0) ^ e - 1) := Nat.dvd_trans ⟨p1 ^ a * p3 ^ c, by dsimp only [u]; ac_rfl⟩ hdvd_u
      exact lte_exact_val hp2 hp2_3 k2 t2 (2 ^ e0) e ht2 hx1 hv2 hn2 (by rw [h]; exact hdb)
  have hd3 : p3 ^ k3 ∣ e := by
    rcases hk3 with rfl | h
    · simp
    · have hdc : p3 ^ c ∣ ((2 ^ e0) ^ e - 1) := Nat.dvd_trans ⟨p1 ^ a * p2 ^ b, by dsimp only [u]; ac_rfl⟩ hdvd_u
      exact lte_exact_val hp3 hp3_3 k3 t3 (2 ^ e0) e ht3 hx1 hv3 hn3 (by rw [h]; exact hdc)
  have h12_d : p1 ^ k1 * p2 ^ k2 ∣ e :=
    dvd_mul_of_coprime (coprime_prime_pows hp1 hp2 h12) hd1 hd2
  have hcop12_3 : Nat.gcd (p1 ^ k1 * p2 ^ k2) (p3 ^ k3) = 1 :=
    coprime_mul_left (coprime_prime_pows hp1 hp3 h13) (coprime_prime_pows hp2 hp3 h23)
  have hme : p1 ^ k1 * p2 ^ k2 * p3 ^ k3 ∣ e := dvd_mul_of_coprime hcop12_3 h12_d hd3
  have := Nat.le_of_dvd (by omega) hme; omega

theorem thm_K2_closed (a b c : Nat) (g : Nat → Bool)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hg : ValidColoring (3 ^ a * 5 ^ b * 11 ^ c) g) :
    ∀ x : Nat, InD (3 ^ a * 5 ^ b * 11 ^ c) g x → False := by
  intro x hx
  let u := 3 ^ a * 5 ^ b * 11 ^ c
  have hu3 : 3 ≤ u := by
    have h3 : 3 ≤ 3 ^ a := by calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) ha
    have h5 : 1 ≤ 5 ^ b := Nat.one_le_pow b 5 (by omega)
    have h11 : 1 ≤ 11 ^ c := Nat.one_le_pow c 11 (by omega)
    have : 3 * 1 * 1 ≤ 3 ^ a * 5 ^ b * 11 ^ c := Nat.mul_le_mul (Nat.mul_le_mul h3 h5) h11
    omega
  have hodd : u % 2 = 1 := odd_mul (odd_mul (odd_pow (by decide)) (odd_pow (by decide))) (odd_pow (by decide))
  obtain ⟨P, hP, hmin⟩ := exists_min_nat (InD u g) ⟨x, hx⟩
  have h7nd : ¬ 7 ∣ u := by
    intro hd
    rcases prime_dvd_mul prime_7 hd with h35 | h11
    · rcases prime_dvd_mul prime_7 h35 with h3 | h5
      · have := prime_dvd_pow prime_7 h3; rcases this with ⟨k, hk⟩; omega
      · have := prime_dvd_pow prime_7 h5; rcases this with ⟨k, hk⟩; omega
    · have := prime_dvd_pow prime_7 h11; rcases this with ⟨k, hk⟩; omega
  have h7H : InH u g 7 := thm_auto_prime_in_H hu3 hodd hg hP hmin prime_7 (by omega) h7nd
  by_cases ha1 : a = 1
  · have hv3_1 : 3 ^ 1 ∣ (2 ^ 20 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
    have hv3_2 : ¬ 3 ^ 2 ∣ (2 ^ 20 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
    have hv5_1 : 5 ^ 2 ∣ (2 ^ 20 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
    have hv5_2 : ¬ 5 ^ 3 ∣ (2 ^ 20 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
    have hv11_1 : 11 ^ 1 ∣ (2 ^ 20 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
    have hv11_2 : ¬ 11 ^ 2 ∣ (2 ^ 20 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
    by_cases hb1 : b = 1
    · let m := 3 ^ 0 * 5 ^ 0 * 11 ^ (c - 1)
      have hm1 : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ 11 (by omega))
      have hu_eq : u = 165 * m := by
        dsimp only [u, m]; rw [ha1, hb1, Nat.pow_one, Nat.pow_one, Nat.pow_zero, Nat.one_mul]
        have hc_eq : 11 ^ c = 11 * 11 ^ (c - 1) := by
          have h : c = (c - 1) + 1 := by omega
          conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
        rw [hc_eq]
        calc 3 * 5 * (11 * 11 ^ (c - 1))
            = (3 * 5 * 11) * 11 ^ (c - 1) := by ac_rfl
          _ = 165 * 11 ^ (c - 1) := rfl
      have hord := thm_lte_order_3primes a b c 0 0 (c - 1) 1 2 1 20 prime_3 (by omega) prime_5 (by omega) prime_11 (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl rfl) (Or.inl rfl) (Or.inr (by omega))
        hv3_1 hv3_2 hv5_1 hv5_2 hv11_1 hv11_2
      have hker := thm_kernel_swallow hu3 hodd hg (by omega) hm1 hu_eq (by rw [← modPow_eq]; decide) hord
      have hM := thm_coset_bound_lift hu3 hodd hg (by omega) ⟨m, hu_eq⟩ ⟨by omega, ⟨55, rfl⟩⟩ ⟨by omega, ⟨33, rfl⟩⟩ ⟨by omega, ⟨15, rfl⟩⟩ hker h7H H_one wit165_2_7 chk_165_2_7
      have hsq := thm_hyperbolic_M_sq (by omega) hg hP hmin hM
      have hu_ge : 165 ≤ u := by rw [hu_eq]; exact Nat.le_mul_of_pos_right 165 hm1
      exact hyperbolic_contra hsq hu_ge (by decide)
    · have hb2 : 2 ≤ b := by omega
      let m := 3 ^ 0 * 5 ^ (b - 2) * 11 ^ (c - 1)
      have hm1 : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow _ 5 (by omega))) (Nat.one_le_pow _ 11 (by omega))
      have hu_eq : u = 825 * m := by
        dsimp only [u, m]; rw [ha1, Nat.pow_one, Nat.pow_zero, Nat.one_mul]
        have hb_eq : 5 ^ b = 25 * 5 ^ (b - 2) := by
          have h : b = (b - 2) + 2 := by omega
          conv => lhs; rw [h, Nat.pow_add, Nat.mul_comm]
        have hc_eq : 11 ^ c = 11 * 11 ^ (c - 1) := by
          have h : c = (c - 1) + 1 := by omega
          conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
        rw [hb_eq, hc_eq]
        calc 3 * (25 * 5 ^ (b - 2)) * (11 * 11 ^ (c - 1))
            = (3 * 25 * 11) * (5 ^ (b - 2) * 11 ^ (c - 1)) := by ac_rfl
          _ = 825 * (5 ^ (b - 2) * 11 ^ (c - 1)) := rfl
      have hord := thm_lte_order_3primes a b c 0 (b - 2) (c - 1) 1 2 1 20 prime_3 (by omega) prime_5 (by omega) prime_11 (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl rfl) (Or.inr (by omega)) (Or.inr (by omega))
        hv3_1 hv3_2 hv5_1 hv5_2 hv11_1 hv11_2
      have hker := thm_kernel_swallow hu3 hodd hg (by omega) hm1 hu_eq (by rw [← modPow_eq]; decide) hord
      have hM := thm_coset_bound_lift hu3 hodd hg (by omega) ⟨m, hu_eq⟩ ⟨by omega, ⟨275, rfl⟩⟩ ⟨by omega, ⟨165, rfl⟩⟩ ⟨by omega, ⟨75, rfl⟩⟩ hker h7H H_one wit825_2_7 chk_825_2_7
      have hsq := thm_hyperbolic_M_sq (by omega) hg hP hmin hM
      have hu_ge : 825 ≤ u := by rw [hu_eq]; exact Nat.le_mul_of_pos_right 825 hm1
      exact hyperbolic_contra hsq hu_ge (by decide)
  · have ha2 : 2 ≤ a := by omega
    have hv3_60_1 : 3 ^ 2 ∣ (2 ^ 60 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
    have hv3_60_2 : ¬ 3 ^ 3 ∣ (2 ^ 60 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
    have hv5_60_1 : 5 ^ 2 ∣ (2 ^ 60 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
    have hv5_60_2 : ¬ 5 ^ 3 ∣ (2 ^ 60 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
    have hv11_60_1 : 11 ^ 1 ∣ (2 ^ 60 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
    have hv11_60_2 : ¬ 11 ^ 2 ∣ (2 ^ 60 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
    by_cases hb1 : b = 1
    · let m := 3 ^ (a - 2) * 5 ^ 0 * 11 ^ (c - 1)
      have hm1 : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ 3 (by omega)) (by omega)) (Nat.one_le_pow _ 11 (by omega))
      have hu_eq : u = 495 * m := by
        dsimp only [u, m]; rw [hb1, Nat.pow_one, Nat.pow_zero, Nat.mul_one]
        have ha_eq : 3 ^ a = 9 * 3 ^ (a - 2) := by
          have h : a = (a - 2) + 2 := by omega
          conv => lhs; rw [h, Nat.pow_add, Nat.mul_comm]
        have hc_eq : 11 ^ c = 11 * 11 ^ (c - 1) := by
          have h : c = (c - 1) + 1 := by omega
          conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
        rw [ha_eq, hc_eq]
        calc 9 * 3 ^ (a - 2) * 5 * (11 * 11 ^ (c - 1))
            = (9 * 5 * 11) * (3 ^ (a - 2) * 11 ^ (c - 1)) := by ac_rfl
          _ = 495 * (3 ^ (a - 2) * 11 ^ (c - 1)) := rfl
      have hord := thm_lte_order_3primes a b c (a - 2) 0 (c - 1) 2 2 1 60 prime_3 (by omega) prime_5 (by omega) prime_11 (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by omega)) (Or.inl rfl) (Or.inr (by omega))
        hv3_60_1 hv3_60_2 hv5_60_1 hv5_60_2 hv11_60_1 hv11_60_2
      have hker := thm_kernel_swallow hu3 hodd hg (by omega) hm1 hu_eq (by rw [← modPow_eq]; decide) hord
      have hM := thm_coset_bound_lift hu3 hodd hg (by omega) ⟨m, hu_eq⟩ ⟨by omega, ⟨165, rfl⟩⟩ ⟨by omega, ⟨99, rfl⟩⟩ ⟨by omega, ⟨45, rfl⟩⟩ hker h7H H_one wit495_2_7 chk_495_2_7
      have hsq := thm_hyperbolic_M_sq (by omega) hg hP hmin hM
      have hu_ge : 495 ≤ u := by rw [hu_eq]; exact Nat.le_mul_of_pos_right 495 hm1
      exact hyperbolic_contra hsq hu_ge (by decide)
    · have hb2 : 2 ≤ b := by omega
      let m := 3 ^ (a - 2) * 5 ^ (b - 2) * 11 ^ (c - 1)
      have hm1 : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ 3 (by omega)) (Nat.one_le_pow _ 5 (by omega))) (Nat.one_le_pow _ 11 (by omega))
      have hu_eq : u = 2475 * m := by
        dsimp only [u, m]
        have ha_eq : 3 ^ a = 9 * 3 ^ (a - 2) := by
          have h : a = (a - 2) + 2 := by omega
          conv => lhs; rw [h, Nat.pow_add, Nat.mul_comm]
        have hb_eq : 5 ^ b = 25 * 5 ^ (b - 2) := by
          have h : b = (b - 2) + 2 := by omega
          conv => lhs; rw [h, Nat.pow_add, Nat.mul_comm]
        have hc_eq : 11 ^ c = 11 * 11 ^ (c - 1) := by
          have h : c = (c - 1) + 1 := by omega
          conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
        rw [ha_eq, hb_eq, hc_eq]
        calc 9 * 3 ^ (a - 2) * (25 * 5 ^ (b - 2)) * (11 * 11 ^ (c - 1))
            = (9 * 25 * 11) * (3 ^ (a - 2) * 5 ^ (b - 2) * 11 ^ (c - 1)) := by ac_rfl
          _ = 2475 * (3 ^ (a - 2) * 5 ^ (b - 2) * 11 ^ (c - 1)) := rfl
      have hord := thm_lte_order_3primes a b c (a - 2) (b - 2) (c - 1) 2 2 1 60 prime_3 (by omega) prime_5 (by omega) prime_11 (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
        hv3_60_1 hv3_60_2 hv5_60_1 hv5_60_2 hv11_60_1 hv11_60_2
      have hker := thm_kernel_swallow hu3 hodd hg (by omega) hm1 hu_eq (by rw [← modPow_eq]; decide) hord
      have hM := thm_coset_bound_lift hu3 hodd hg (by omega) ⟨m, hu_eq⟩ ⟨by omega, ⟨825, rfl⟩⟩ ⟨by omega, ⟨495, rfl⟩⟩ ⟨by omega, ⟨225, rfl⟩⟩ hker h7H H_one wit2475_2_7 chk_2475_2_7
      have hsq := thm_hyperbolic_M_sq (by omega) hg hP hmin hM
      have hu_ge : 2475 ≤ u := by rw [hu_eq]; exact Nat.le_mul_of_pos_right 2475 hm1
      exact hyperbolic_contra hsq hu_ge (by decide)

theorem thm_K3_closed (a b c : Nat) (g : Nat → Bool)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hg : ValidColoring (3 ^ a * 5 ^ b * 13 ^ c) g) :
    ∀ x : Nat, InD (3 ^ a * 5 ^ b * 13 ^ c) g x → False := by
  intro x hx
  let u := 3 ^ a * 5 ^ b * 13 ^ c
  have hu3 : 3 ≤ u := by
    have h3 : 3 ≤ 3 ^ a := by calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) ha
    have h5 : 1 ≤ 5 ^ b := Nat.one_le_pow b 5 (by omega)
    have h13 : 1 ≤ 13 ^ c := Nat.one_le_pow c 13 (by omega)
    have : 3 * 1 * 1 ≤ 3 ^ a * 5 ^ b * 13 ^ c := Nat.mul_le_mul (Nat.mul_le_mul h3 h5) h13
    omega
  have hodd : u % 2 = 1 := odd_mul (odd_mul (odd_pow (by decide)) (odd_pow (by decide))) (odd_pow (by decide))
  obtain ⟨P, hP, hmin⟩ := exists_min_nat (InD u g) ⟨x, hx⟩
  have h7nd : ¬ 7 ∣ u := by
    intro hd
    rcases prime_dvd_mul prime_7 hd with h35 | h13
    · rcases prime_dvd_mul prime_7 h35 with h3 | h5
      · have := prime_dvd_pow prime_7 h3; rcases this with ⟨k, hk⟩; omega
      · have := prime_dvd_pow prime_7 h5; rcases this with ⟨k, hk⟩; omega
    · have := prime_dvd_pow prime_7 h13; rcases this with ⟨k, hk⟩; omega
  have h7H : InH u g 7 := thm_auto_prime_in_H hu3 hodd hg hP hmin prime_7 (by omega) h7nd
  have hv3_1 : 3 ^ 2 ∣ (2 ^ 12 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
  have hv3_2 : ¬ 3 ^ 3 ∣ (2 ^ 12 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
  have hv5_1 : 5 ^ 1 ∣ (2 ^ 12 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
  have hv5_2 : ¬ 5 ^ 2 ∣ (2 ^ 12 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
  have hv13_1 : 13 ^ 1 ∣ (2 ^ 12 - 1) := dvd_pow2_sub_one_of_modPow (by decide)
  have hv13_2 : ¬ 13 ^ 2 ∣ (2 ^ 12 - 1) := not_dvd_pow2_sub_one_of_modPow (by decide) (by decide)
  have h2_12_ge1 : 1 ≤ 2 ^ 12 := Nat.one_le_pow 12 2 (by omega)
  by_cases ha1 : a = 1
  · let m := 5 ^ (b - 1) * 13 ^ (c - 1)
    have hm1 : 1 ≤ m := Nat.mul_pos (Nat.one_le_pow _ 5 (by omega)) (Nat.one_le_pow _ 13 (by omega))
    have hu_eq : u = 195 * m := by
      dsimp only [u, m]; rw [ha1, Nat.pow_one]
      have hb_eq : 5 ^ b = 5 * 5 ^ (b - 1) := by
        have h : b = (b - 1) + 1 := by omega
        conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      have hc_eq : 13 ^ c = 13 * 13 ^ (c - 1) := by
        have h : c = (c - 1) + 1 := by omega
        conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      rw [hb_eq, hc_eq]
      calc 3 * (5 * 5 ^ (b - 1)) * (13 * 13 ^ (c - 1))
          = (3 * 5 * 13) * (5 ^ (b - 1) * 13 ^ (c - 1)) := by ac_rfl
        _ = 195 * (5 ^ (b - 1) * 13 ^ (c - 1)) := rfl
    have hord : ∀ e, 1 ≤ e → e < m → 2 ^ (e * 12) % u ≠ 1 := by
      intro e he1 hem hmod
      have hdvd_u : u ∣ (2 ^ (e * 12) - 1) := by
        have hpos := Nat.one_le_pow (e * 12) 2 (by omega)
        have hdiv := Nat.div_add_mod (2 ^ (e * 12)) u
        rw [hmod] at hdiv; exact ⟨2 ^ (e * 12) / u, by omega⟩
      rw [Nat.mul_comm e 12, Nat.pow_mul] at hdvd_u
      have hd5 : 5 ^ b ∣ ((2 ^ 12) ^ e - 1) := Nat.dvd_trans ⟨3 ^ a * 13 ^ c, by dsimp only [u]; ac_rfl⟩ hdvd_u
      have hd13 : 13 ^ c ∣ ((2 ^ 12) ^ e - 1) := Nat.dvd_trans ⟨3 ^ a * 5 ^ b, by dsimp only [u]; ac_rfl⟩ hdvd_u
      have hbe : 5 ^ (b - 1) ∣ e := lte_exact_val prime_5 (by omega) (b - 1) 1 (2 ^ 12) e (by omega) h2_12_ge1 hv5_1 hv5_2 (by rw [pow_add_sub_eq hb]; exact hd5)
      have hce : 13 ^ (c - 1) ∣ e := lte_exact_val prime_13 (by omega) (c - 1) 1 (2 ^ 12) e (by omega) h2_12_ge1 hv13_1 hv13_2 (by rw [pow_add_sub_eq hc]; exact hd13)
      have hme : m ∣ e := dvd_mul_of_coprime (coprime_prime_pows prime_5 prime_13 (by omega)) hbe hce
      have := Nat.le_of_dvd (by omega) hme; omega
    have hker := thm_kernel_swallow hu3 hodd hg (by omega) hm1 hu_eq (by rw [← modPow_eq]; decide) hord
    have hM1 := thm_coset_bound_lift hu3 hodd hg (by omega) ⟨m, hu_eq⟩ ⟨by omega, ⟨65, rfl⟩⟩ ⟨by omega, ⟨39, rfl⟩⟩ ⟨by omega, ⟨15, rfl⟩⟩ hker h7H H_one wit195_2_7 chk_195_2_7
    by_cases hm_eq1 : m = 1
    · have hu195 : u = 195 := by rw [hu_eq, hm_eq1, Nat.mul_one]
      have h4u := thm_four_u_le_M_mul_P (by omega) hg hP hM1
      have hP17 : 17 ≤ P := by omega
      have hcop11 : Nat.gcd 11 u = 1 := by rw [hu195]; decide
      have h11C : InC u g 11 := by
        refine ⟨by omega, by omega, hcop11, ?_⟩
        cases hval : g 11 with
        | true => rfl
        | false => have := hmin 11 ⟨by omega, by omega, hcop11, hval⟩; omega
      have h11H : InH u g 11 := thm_absorption (by omega) hg hM1 h11C (by omega)
      have hM2 := thm_coset_bound_lift hu3 hodd hg (by omega) ⟨m, hu_eq⟩ ⟨by omega, ⟨65, rfl⟩⟩ ⟨by omega, ⟨39, rfl⟩⟩ ⟨by omega, ⟨15, rfl⟩⟩ hker h7H h11H wit195_2_7_11 chk_195_2_7_11
      have hsq := thm_hyperbolic_M_sq (by omega) hg hP hmin hM2
      omega
    · have hm5 : 5 ≤ m := by
        dsimp only [m] at hm_eq1 ⊢
        by_cases hb1 : b = 1
        · have hc2 : 2 ≤ c := by
            by_cases hc1 : c = 1
            · rw [hb1, hc1] at hm_eq1; simp at hm_eq1
            · omega
          have h13 : 13 ≤ 13 ^ (c - 1) := by calc 13 = 13 ^ 1 := rfl
            _ ≤ 13 ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [hb1]; simp; omega
        · have hb2 : 2 ≤ b := by omega
          have h5 : 5 ≤ 5 ^ (b - 1) := by calc 5 = 5 ^ 1 := rfl
            _ ≤ 5 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h13 : 1 ≤ 13 ^ (c - 1) := Nat.one_le_pow _ 13 (by omega)
          have : 5 * 1 ≤ 5 ^ (b - 1) * 13 ^ (c - 1) := Nat.mul_le_mul h5 h13
          omega
      have hu_ge : 975 ≤ u := by rw [hu_eq]; have : 195 * 5 ≤ 195 * m := Nat.mul_le_mul_left 195 hm5; omega
      have hsq := thm_hyperbolic_M_sq (by omega) hg hP hmin hM1
      omega
  · have ha2 : 2 ≤ a := by omega
    let m := 3 ^ (a - 2) * 5 ^ (b - 1) * 13 ^ (c - 1)
    have hm1 : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ 3 (by omega)) (Nat.one_le_pow _ 5 (by omega))) (Nat.one_le_pow _ 13 (by omega))
    have hu_eq : u = 585 * m := by
      dsimp only [u, m]
      have ha_eq : 3 ^ a = 9 * 3 ^ (a - 2) := by
        have h : a = (a - 2) + 2 := by omega
        conv => lhs; rw [h, Nat.pow_add, Nat.mul_comm]
      have hb_eq : 5 ^ b = 5 * 5 ^ (b - 1) := by
        have h : b = (b - 1) + 1 := by omega
        conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      have hc_eq : 13 ^ c = 13 * 13 ^ (c - 1) := by
        have h : c = (c - 1) + 1 := by omega
        conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
      rw [ha_eq, hb_eq, hc_eq]
      calc 9 * 3 ^ (a - 2) * (5 * 5 ^ (b - 1)) * (13 * 13 ^ (c - 1))
          = (9 * 5 * 13) * (3 ^ (a - 2) * 5 ^ (b - 1) * 13 ^ (c - 1)) := by ac_rfl
        _ = 585 * (3 ^ (a - 2) * 5 ^ (b - 1) * 13 ^ (c - 1)) := rfl
    have hord : ∀ e, 1 ≤ e → e < m → 2 ^ (e * 12) % u ≠ 1 := by
      intro e he1 hem hmod
      have hdvd_u : u ∣ (2 ^ (e * 12) - 1) := by
        have hpos := Nat.one_le_pow (e * 12) 2 (by omega)
        have hdiv := Nat.div_add_mod (2 ^ (e * 12)) u
        rw [hmod] at hdiv; exact ⟨2 ^ (e * 12) / u, by omega⟩
      rw [Nat.mul_comm e 12, Nat.pow_mul] at hdvd_u
      have hd3 : 3 ^ a ∣ ((2 ^ 12) ^ e - 1) := Nat.dvd_trans ⟨5 ^ b * 13 ^ c, by dsimp only [u]; ac_rfl⟩ hdvd_u
      have hd5 : 5 ^ b ∣ ((2 ^ 12) ^ e - 1) := Nat.dvd_trans ⟨3 ^ a * 13 ^ c, by dsimp only [u]; ac_rfl⟩ hdvd_u
      have hd13 : 13 ^ c ∣ ((2 ^ 12) ^ e - 1) := Nat.dvd_trans ⟨3 ^ a * 5 ^ b, by dsimp only [u]; ac_rfl⟩ hdvd_u
      have hae : 3 ^ (a - 2) ∣ e := lte_exact_val prime_3 (by omega) (a - 2) 2 (2 ^ 12) e (by omega) h2_12_ge1 hv3_1 hv3_2 (by rw [pow_add_sub_eq ha2]; exact hd3)
      have hbe : 5 ^ (b - 1) ∣ e := lte_exact_val prime_5 (by omega) (b - 1) 1 (2 ^ 12) e (by omega) h2_12_ge1 hv5_1 hv5_2 (by rw [pow_add_sub_eq hb]; exact hd5)
      have hce : 13 ^ (c - 1) ∣ e := lte_exact_val prime_13 (by omega) (c - 1) 1 (2 ^ 12) e (by omega) h2_12_ge1 hv13_1 hv13_2 (by rw [pow_add_sub_eq hc]; exact hd13)
      have h35 : 3 ^ (a - 2) * 5 ^ (b - 1) ∣ e := dvd_mul_of_coprime (coprime_prime_pows prime_3 prime_5 (by omega)) hae hbe
      have hcop35_13 : Nat.gcd (3 ^ (a - 2) * 5 ^ (b - 1)) (13 ^ (c - 1)) = 1 :=
        coprime_mul_left (coprime_prime_pows prime_3 prime_13 (by omega)) (coprime_prime_pows prime_5 prime_13 (by omega))
      have hme : m ∣ e := dvd_mul_of_coprime hcop35_13 h35 hce
      have := Nat.le_of_dvd (by omega) hme; omega
    have hker := thm_kernel_swallow hu3 hodd hg (by omega) hm1 hu_eq (by rw [← modPow_eq]; decide) hord
    have hM := thm_coset_bound_lift hu3 hodd hg (by omega) ⟨m, hu_eq⟩ ⟨by omega, ⟨195, rfl⟩⟩ ⟨by omega, ⟨117, rfl⟩⟩ ⟨by omega, ⟨45, rfl⟩⟩ hker h7H H_one wit585_2_7 chk_585_2_7
    have hsq := thm_hyperbolic_M_sq (by omega) hg hP hmin hM
    have hu_ge : 585 ≤ u := by rw [hu_eq]; exact Nat.le_mul_of_pos_right 585 hm1
    omega


/-!
===========================================================================
SECTION 4: MODULE 2 (m₁ = 3 REDUCTION & 4-REGIME CLASSIFICATION)
===========================================================================
-/

theorem not_coprime_exists_prime {x u : Nat} (hnc : Nat.gcd x u ≠ 1) (hu : 1 ≤ u) :
    ∃ p, IsPrime p ∧ p ∣ x ∧ p ∣ u := by
  have hg_pos : 1 ≤ Nat.gcd x u := Nat.gcd_pos_of_pos_right x hu
  have hg2 : 2 ≤ Nat.gcd x u := by omega
  have ⟨p, hp, hpg⟩ := exists_prime_dvd hg2
  exact ⟨p, hp, Nat.dvd_trans hpg (Nat.gcd_dvd_left x u), Nat.dvd_trans hpg (Nat.gcd_dvd_right x u)⟩

theorem prime_dvd_mul_pow {p q k : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q ^ k) :
    p = q := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at hd
    have := Nat.le_of_dvd (by omega) hd
    have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · exact ih h1
    · rcases hq.2 p h2 with h1 | hpeq
      · have := hp.1; omega
      · exact hpeq

theorem prime_dvd_3prime_prod {p p1 p2 p3 a1 a2 a3 : Nat}
    (hp : IsPrime p) (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3)
    (hd : p ∣ p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :
    p = p1 ∨ p = p2 ∨ p = p3 := by
  rcases prime_dvd_mul hp hd with h12 | h3
  · rcases prime_dvd_mul hp h12 with h1 | h2
    · left; exact prime_dvd_mul_pow hp hp1 h1
    · right; left; exact prime_dvd_mul_pow hp hp2 h2
  · right; right; exact prime_dvd_mul_pow hp hp3 h3

theorem prime_2 : IsPrime 2 := ⟨by omega, fun d hd => by
  have h1 := Nat.le_of_dvd (by omega) hd
  have h0 : d ≠ 0 := by intro h; rw [h] at hd; rcases hd with ⟨k, hk⟩; simp at hk
  omega⟩

theorem prime_3' : IsPrime 3 := ⟨by omega, fun d hd => by
  have h1 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd0 : d = 0
  · subst hd0; simp at hk
  · by_cases hd1 : d = 1
    · left; exact hd1
    · by_cases hd2 : d = 2
      · subst hd2; omega
      · right; omega⟩

theorem prime_5' : IsPrime 5 := ⟨by omega, fun d hd => by
  have h1 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd1 : d = 1
  · left; exact hd1
  · by_cases hd5 : d = 5
    · right; exact hd5
    · have : d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega⟩

theorem prime_7' : IsPrime 7 := ⟨by omega, fun d hd => by
  have h1 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd1 : d = 1
  · left; exact hd1
  · by_cases hd7 : d = 7
    · right; exact hd7
    · have : d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

theorem prime_11' : IsPrime 11 := ⟨by omega, fun d hd => by
  have h1 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd1 : d = 1
  · left; exact hd1
  · by_cases hd11 : d = 11
    · right; exact hd11
    · have : d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

theorem prime_13' : IsPrime 13 := ⟨by omega, fun d hd => by
  have h1 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd1 : d = 1
  · left; exact hd1
  · by_cases hd13 : d = 13
    · right; exact hd13
    · have : d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

theorem thm_m1_basic {u P : Nat} {g : Nat → Bool}
    (hP : InD u g P) (hP11 : 11 ≤ P) :
    let m1 := (u + P - 1) / P
    let x1 := m1 * P - u
    let K := (4 * u - 1) / P
    1 ≤ x1 ∧ x1 < P ∧ m1 * P = u + x1 ∧ 2 ≤ m1 ∧ 4 * m1 - 4 ≤ K ∧ K * P < 4 * u := by
  intro m1 x1 K
  have hPu : P < u := hP.2.1
  have hPpos : 0 < P := by omega
  have hnd : ¬ P ∣ u := by
    intro hd
    have hgp := Nat.gcd_eq_left hd
    have := hP.2.2.1
    rw [hgp] at this; omega
  have hdiv := Nat.div_add_mod (u + P - 1) P
  have hmod_lt : (u + P - 1) % P < P := Nat.mod_lt _ hPpos
  have hdiv' : P * m1 + (u + P - 1) % P = u + P - 1 := hdiv
  have hm1P_ge : u ≤ m1 * P := by
    have : P * m1 = m1 * P := Nat.mul_comm P m1
    omega
  have hm1P_gt : u < m1 * P := by
    by_cases heq : m1 * P = u
    · exact False.elim (hnd ⟨m1, by rw [Nat.mul_comm]; exact heq.symm⟩)
    · omega
  have hm1P_lt : m1 * P < u + P := by
    have : P * m1 = m1 * P := Nat.mul_comm P m1
    omega
  have hx1_1 : 1 ≤ x1 := by dsimp only [x1]; omega
  have hx1_lt : x1 < P := by dsimp only [x1]; omega
  have hm1P_eq : m1 * P = u + x1 := by dsimp only [x1]; omega
  have hm1_ge2 : 2 ≤ m1 := by
    by_cases hle1 : m1 ≤ 1
    · have : m1 * P ≤ 1 * P := Nat.mul_le_mul_right P hle1
      omega
    · omega
  have h4u_ge : (4 * m1 - 4) * P ≤ 4 * u - 1 := by
    have h4x : 4 * x1 ≤ 4 * P - 4 := by omega
    have h4eq : 4 * m1 * P = 4 * u + 4 * x1 := by
      calc 4 * m1 * P = 4 * (m1 * P) := by rw [Nat.mul_assoc]
        _ = 4 * (u + x1) := by rw [hm1P_eq]
        _ = 4 * u + 4 * x1 := by rw [Nat.mul_add]
    have hsub : (4 * m1 - 4) * P = 4 * m1 * P - 4 * P := Nat.sub_mul (4 * m1) 4 P
    omega
  have hK_ge : 4 * m1 - 4 ≤ K := by
    dsimp only [K]
    exact (Nat.le_div_iff_mul_le hPpos).mpr h4u_ge
  have hKP_lt : K * P < 4 * u := by
    have h1 : K * P ≤ 4 * u - 1 := Nat.div_mul_le_self (4 * u - 1) P
    omega
  exact ⟨hx1_1, hx1_lt, hm1P_eq, hm1_ge2, hK_ge, hKP_lt⟩

theorem thm_m1_not_in_H {u P : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y) (hP11 : 11 ≤ P) :
    ¬ InH u g ((u + P - 1) / P) := by
  intro hmH
  let m1 := (u + P - 1) / P
  let x1 := m1 * P - u
  have hbas := thm_m1_basic hP hP11
  dsimp only [] at hbas
  have ⟨hx1_1, hx1_lt, hm1P_eq, hm1_ge2, _, _⟩ := hbas
  change 1 ≤ x1 at hx1_1
  change x1 < P at hx1_lt
  change m1 * P = u + x1 at hm1P_eq
  change 2 ≤ m1 at hm1_ge2
  have hcop_m1P : Nat.gcd (m1 * P) u = 1 := coprime_mul_left hmH.1 hP.2.2.1
  have hcop_x1 : Nat.gcd x1 u = 1 := by
    have h1 : Nat.gcd (u + x1) u = Nat.gcd x1 u := by
      rw [Nat.add_comm, Nat.gcd_add_self_left]
    rw [← h1, ← hm1P_eq]; exact hcop_m1P
  have hgx1 : g x1 = true := by
    cases hval : g x1 with
    | true => rfl
    | false =>
      have := hmin x1 ⟨hx1_1, by have := hP.2.1; omega, hcop_x1, hval⟩
      omega
  have hm1P_lt : m1 * P < 4 * u := by have := hP.2.1; omega
  have hgm1P : g (m1 * P) = true := by
    rw [hm1P_eq, Nat.add_comm, hg.period_u x1 hx1_1 (by have := hP.2.1; omega), hgx1]
  have hgP : g P = true :=
    hg.dvd_clean P (m1 * P) hP.1 (Nat.le_mul_of_pos_left P (by omega)) hm1P_lt ⟨m1, Nat.mul_comm m1 P⟩ hgm1P
  rw [hP.2.2.2] at hgP
  exact Bool.noConfusion hgP

theorem thm_m1_eq_3_bounds {u P : Nat} {g : Nat → Bool}
    (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y) (hP11 : 11 ≤ P)
    (hm1_3 : (u + P - 1) / P = 3)
    (h57 : InH u g 5 ∨ InH u g 7) :
    let x1 := 3 * P - u
    let K := (4 * u - 1) / P
    (2 * x1) / P = 0 ∧ (3 * x1) / P = 0 ∧ 10 ≤ K := by
  intro x1 K
  have hbas := thm_m1_basic hP hP11
  rw [hm1_3] at hbas
  have ⟨hx1_1, hx1_lt, h3P_eq, _, _, _⟩ := hbas
  have h2P_lt : 2 * P < u := by omega
  have h8P_lt : 8 * P < 3 * u := by
    apply Classical.byContradiction
    intro hge
    have hne8 : 3 * u ≠ 8 * P := by omega
    have hlt8 : 3 * u < 8 * P := by omega
    by_cases h7 : 7 * P < 3 * u
    · let y := 8 * P - 3 * u
      have hy1 : 1 ≤ y := by omega
      have hyP : y < P := by omega
      have hy_eq : 8 * P = 3 * u + y := by omega
      have hcop8 : Nat.gcd 8 u = 1 := by
        have h2 : Nat.gcd 2 u = 1 := by
          rw [Nat.gcd_rec, hodd]; decide
        exact coprime_mul_left (coprime_mul_left h2 h2) h2
      have hcop_y : Nat.gcd y u = 1 := by
        have h1 : Nat.gcd (8 * P) u = 1 := coprime_mul_left hcop8 hP.2.2.1
        rw [hy_eq, ← gcd_mod_eq, Nat.add_comm, Nat.add_mul_mod_self_right, gcd_mod_eq] at h1
        exact h1
      have hgy : g y = true := by
        cases hval : g y with
        | true => rfl
        | false => have := hmin y ⟨hy1, by have := hP.2.1; omega, hcop_y, hval⟩; omega
      have h8P_lt4u : 8 * P < 4 * u := by omega
      have hg8P : g (8 * P) = true := by
        have h1 : g (y + u) = g y := hg.period_u y hy1 (by omega)
        have h2 : g (y + u + u) = g (y + u) := hg.period_u (y + u) (by omega) (by omega)
        have h3 : g (y + u + u + u) = g (y + u + u) := hg.period_u (y + u + u) (by omega) (by omega)
        have heq3 : 8 * P = y + u + u + u := by omega
        rw [heq3, h3, h2, h1, hgy]
      have hgP : g P = true :=
        hg.dvd_clean P (8 * P) hP.1 (by omega) h8P_lt4u ⟨8, by omega⟩ hg8P
      rw [hP.2.2.2] at hgP; exact Bool.noConfusion hgP
    · have hne7 : 3 * u ≠ 7 * P := by
        intro heq
        have hd : P ∣ 3 * u := ⟨7, by rw [heq, Nat.mul_comm]⟩
        have hPprime : IsPrime P := (thm_min_D_prime (by have := hP.2.1; omega) hodd hg hP hmin).1
        have hP_dvd_u : P ∣ u := by
          rcases prime_dvd_mul hPprime hd with hP3 | hPu
          · have := Nat.le_of_dvd (by omega) hP3; omega
          · exact hPu
        have := Nat.gcd_eq_left hP_dvd_u
        rw [hP.2.2.1] at this; omega
      have h3u_lt7 : 3 * u < 7 * P := by omega
      rcases h57 with h5H | h7H
      · have h2u_lt5 : 2 * u < 5 * P := by omega
        let y := 5 * P - 2 * u
        have hy1 : 1 ≤ y := by omega
        have hyP : y < P := by omega
        have hy_eq : 5 * P = 2 * u + y := by omega
        have hcop_y : Nat.gcd y u = 1 := by
          have h1 : Nat.gcd (5 * P) u = 1 := coprime_mul_left h5H.1 hP.2.2.1
          rw [hy_eq, ← gcd_mod_eq, Nat.add_comm, Nat.add_mul_mod_self_right, gcd_mod_eq] at h1
          exact h1
        have hgy : g y = true := by
          cases hval : g y with
          | true => rfl
          | false => have := hmin y ⟨hy1, by have := hP.2.1; omega, hcop_y, hval⟩; omega
        have h5P_lt4u : 5 * P < 4 * u := by omega
        have hg5P : g (5 * P) = true := by
          have h1 : g (y + u) = g y := hg.period_u y hy1 (by omega)
          have h2 : g (y + u + u) = g (y + u) := hg.period_u (y + u) (by omega) (by omega)
          have heq2 : 5 * P = y + u + u := by omega
          rw [heq2, h2, h1, hgy]
        have hgP : g P = true :=
          hg.dvd_clean P (5 * P) hP.1 (by omega) h5P_lt4u ⟨5, by omega⟩ hg5P
        rw [hP.2.2.2] at hgP; exact Bool.noConfusion hgP
      · let y := 7 * P - 3 * u
        have hy1 : 1 ≤ y := by omega
        have hyP : y < P := by omega
        have hy_eq : 7 * P = 3 * u + y := by omega
        have hcop_y : Nat.gcd y u = 1 := by
          have h1 : Nat.gcd (7 * P) u = 1 := coprime_mul_left h7H.1 hP.2.2.1
          rw [hy_eq, ← gcd_mod_eq, Nat.add_comm, Nat.add_mul_mod_self_right, gcd_mod_eq] at h1
          exact h1
        have hgy : g y = true := by
          cases hval : g y with
          | true => rfl
          | false => have := hmin y ⟨hy1, by have := hP.2.1; omega, hcop_y, hval⟩; omega
        have h7P_lt4u : 7 * P < 4 * u := by omega
        have hg7P : g (7 * P) = true := by
          have h1 : g (y + u) = g y := hg.period_u y hy1 (by omega)
          have h2 : g (y + u + u) = g (y + u) := hg.period_u (y + u) (by omega) (by omega)
          have h3 : g (y + u + u + u) = g (y + u + u) := hg.period_u (y + u + u) (by omega) (by omega)
          have heq3 : 7 * P = y + u + u + u := by omega
          rw [heq3, h3, h2, h1, hgy]
        have hgP : g P = true :=
          hg.dvd_clean P (7 * P) hP.1 (by omega) h7P_lt4u ⟨7, by omega⟩ hg7P
        rw [hP.2.2.2] at hgP; exact Bool.noConfusion hgP
  have h3x : 3 * x1 < P := by dsimp only [x1]; omega
  have hc2 : (2 * x1) / P = 0 := Nat.div_eq_of_lt (by omega)
  have hc3 : (3 * x1) / P = 0 := Nat.div_eq_of_lt h3x
  have hK10 : 10 ≤ K := by
    dsimp only [K]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  exact ⟨hc2, hc3, hK10⟩

theorem thm_4regime_classify {u P : Nat} {g : Nat → Bool}
    (hP : InD u g P) (hP11 : 11 ≤ P) :
    let m1 := (u + P - 1) / P
    let x1 := m1 * P - u
    let c2 := (2 * x1) / P
    let c3 := (3 * x1) / P
    let K := (4 * u - 1) / P
    (c2 = 0 ∧ c3 = 0 ∧ 4 * m1 - 2 ≤ K) ∨
    (c2 = 0 ∧ c3 = 1 ∧ 4 * m1 - 2 ≤ K) ∨
    (c2 = 1 ∧ c3 = 1 ∧ 4 * m1 - 3 ≤ K) ∨
    (c2 = 1 ∧ c3 = 2 ∧ 4 * m1 - 4 ≤ K) := by
  intro m1 x1 c2 c3 K
  have ⟨hx1_1, hx1_lt, hm1P_eq, hm1_ge2, hK_ge4, _⟩ := thm_m1_basic hP hP11
  have h4eq : 4 * m1 * P = 4 * u + 4 * x1 := by
    calc 4 * m1 * P = 4 * (m1 * P) := by rw [Nat.mul_assoc]
      _ = 4 * (u + x1) := by rw [hm1P_eq]
      _ = 4 * u + 4 * x1 := by rw [Nat.mul_add]
  have hPpos : 0 < P := by omega
  by_cases h1 : 3 * x1 < P
  · left
    have hc2 : c2 = 0 := Nat.div_eq_of_lt (by omega)
    have hc3 : c3 = 0 := Nat.div_eq_of_lt h1
    have hK2 : 4 * m1 - 2 ≤ K := by
      dsimp only [K]
      apply (Nat.le_div_iff_mul_le hPpos).mpr
      have hsub : (4 * m1 - 2) * P = 4 * m1 * P - 2 * P := Nat.sub_mul (4 * m1) 2 P
      omega
    exact ⟨hc2, hc3, hK2⟩
  · by_cases h2 : 2 * x1 < P
    · right; left
      have hc2 : c2 = 0 := Nat.div_eq_of_lt h2
      have hc3 : c3 = 1 := by
        dsimp only [c3]
        have h1' : 1 ≤ 3 * x1 / P := (Nat.le_div_iff_mul_le hPpos).mpr (by omega)
        have h2' : 3 * x1 / P < 2 := (Nat.div_lt_iff_lt_mul hPpos).mpr (by omega)
        omega
      have hK2 : 4 * m1 - 2 ≤ K := by
        dsimp only [K]
        apply (Nat.le_div_iff_mul_le hPpos).mpr
        have hsub : (4 * m1 - 2) * P = 4 * m1 * P - 2 * P := Nat.sub_mul (4 * m1) 2 P
        omega
      exact ⟨hc2, hc3, hK2⟩
    · by_cases h3 : 3 * x1 < 2 * P
      · right; right; left
        have hc2 : c2 = 1 := by
          dsimp only [c2]
          have h1' : 1 ≤ 2 * x1 / P := (Nat.le_div_iff_mul_le hPpos).mpr (by omega)
          have h2' : 2 * x1 / P < 2 := (Nat.div_lt_iff_lt_mul hPpos).mpr (by omega)
          omega
        have hc3 : c3 = 1 := by
          dsimp only [c3]
          have h1' : 1 ≤ 3 * x1 / P := (Nat.le_div_iff_mul_le hPpos).mpr (by omega)
          have h2' : 3 * x1 / P < 2 := (Nat.div_lt_iff_lt_mul hPpos).mpr h3
          omega
        have hK3 : 4 * m1 - 3 ≤ K := by
          dsimp only [K]
          apply (Nat.le_div_iff_mul_le hPpos).mpr
          have hsub : (4 * m1 - 3) * P = 4 * m1 * P - 3 * P := Nat.sub_mul (4 * m1) 3 P
          omega
        exact ⟨hc2, hc3, hK3⟩
      · right; right; right
        have hc2 : c2 = 1 := by
          dsimp only [c2]
          have h1' : 1 ≤ 2 * x1 / P := (Nat.le_div_iff_mul_le hPpos).mpr (by omega)
          have h2' : 2 * x1 / P < 2 := (Nat.div_lt_iff_lt_mul hPpos).mpr (by change x1 < P at hx1_lt; omega)
          omega
        have hc3 : c3 = 2 := by
          dsimp only [c3]
          have h1' : 2 ≤ 3 * x1 / P := (Nat.le_div_iff_mul_le hPpos).mpr (by omega)
          have h2' : 3 * x1 / P < 3 := (Nat.div_lt_iff_lt_mul hPpos).mpr (by change x1 < P at hx1_lt; omega)
          omega
        exact ⟨hc2, hc3, hK_ge4⟩

/-!
===========================================================================
SECTION 5: PURE-CLIQUE CONCRETE & SYMBOLIC ENGINES + SOUNDNESS
===========================================================================
-/

def smoothC (fam : Nat) : Nat :=
  if fam == 0 then 3869835264
  else if fam == 1 || fam == 2 then 35568925701120000000
  else 2126918925135345297116160000000

def isForbidSmooth (fam n : Nat) : Bool :=
  n != 0 && smoothC fam % n == 0

def notDivFixed (fam x : Nat) : Bool :=
  if fam == 0 then true
  else if fam == 1 then x % 3 != 0
  else if fam == 2 then x % 3 != 0 && x % 7 != 0
  else x % 3 != 0 && x % 5 != 0

structure FamilySpec (fam u q1 q2 q3 : Nat) : Prop where
  hq1 : IsPrime q1
  hq2 : IsPrime q2
  hq3 : IsPrime q3
  hprimes : ∀ p, IsPrime p → p ∣ u → p = q1 ∨ p = q2 ∨ p = q3
  hfam :
    (fam = 0 ∧ 5 ≤ q1 ∧ 5 ≤ q2 ∧ 5 ≤ q3) ∨
    (fam = 1 ∧ q1 = 3 ∧ 11 ≤ q2 ∧ 11 ≤ q3) ∨
    (fam = 2 ∧ q1 = 3 ∧ q2 = 7 ∧ 11 ≤ q3) ∨
    (fam = 3 ∧ q1 = 3 ∧ q2 = 5 ∧ 17 ≤ q3)

def IsFreePrime (fam q1 q2 q3 p : Nat) : Prop :=
  if fam = 0 then p = q1 ∨ p = q2 ∨ p = q3
  else if fam = 1 then p = q2 ∨ p = q3
  else p = q3

theorem smoothC_prime_bound {fam p : Nat} (hp : IsPrime p) (hd : p ∣ smoothC fam) :
    (fam = 0 ∧ (p = 2 ∨ p = 3)) ∨
    ((fam = 1 ∨ fam = 2) ∧ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)) ∨
    (fam ≠ 0 ∧ fam ≠ 1 ∧ fam ≠ 2 ∧ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)) := by
  by_cases h0 : fam = 0
  · left; refine ⟨h0, ?_⟩
    rw [h0] at hd; dsimp only [smoothC] at hd; simp at hd
    have heq : (3869835264 : Nat) = 2 ^ 16 * 3 ^ 10 := by decide
    rw [heq] at hd
    rcases prime_dvd_mul hp hd with h2 | h3
    · left; exact prime_dvd_mul_pow hp prime_2 h2
    · right; exact prime_dvd_mul_pow hp prime_3' h3
  · by_cases h12 : fam = 1 ∨ fam = 2
    · right; left; refine ⟨h12, ?_⟩
      have hsc : smoothC fam = 2 ^ 16 * 3 ^ 10 * 5 ^ 7 * 7 ^ 6 := by
        rcases h12 with rfl | rfl <;> decide
      rw [hsc] at hd
      rcases prime_dvd_mul hp hd with h123 | h7
      · rcases prime_dvd_mul hp h123 with h12' | h5
        · rcases prime_dvd_mul hp h12' with h2 | h3
          · left; exact prime_dvd_mul_pow hp prime_2 h2
          · right; left; exact prime_dvd_mul_pow hp prime_3' h3
        · right; right; left; exact prime_dvd_mul_pow hp prime_5' h5
      · right; right; right; exact prime_dvd_mul_pow hp prime_7' h7
    · right; right
      have h1 : fam ≠ 1 := fun h => h12 (Or.inl h)
      have h2 : fam ≠ 2 := fun h => h12 (Or.inr h)
      refine ⟨h0, h1, h2, ?_⟩
      have hsc : smoothC fam = 2 ^ 16 * 3 ^ 10 * 5 ^ 7 * 7 ^ 6 * 11 ^ 5 * 13 ^ 5 := by
        unfold smoothC
        have b0 : (fam == 0) = false := beq_false_of_ne h0
        have b1 : (fam == 1) = false := beq_false_of_ne h1
        have b2 : (fam == 2) = false := beq_false_of_ne h2
        rw [b0, b1, b2]; decide
      rw [hsc] at hd
      rcases prime_dvd_mul hp hd with h11' | h13
      · rcases prime_dvd_mul hp h11' with h7' | h11
        · rcases prime_dvd_mul hp h7' with h5' | h7
          · rcases prime_dvd_mul hp h5' with h3' | h5
            · rcases prime_dvd_mul hp h3' with h2' | h3
              · left; exact prime_dvd_mul_pow hp prime_2 h2'
              · right; left; exact prime_dvd_mul_pow hp prime_3' h3
            · right; right; left; exact prime_dvd_mul_pow hp prime_5' h5
          · right; right; right; left; exact prime_dvd_mul_pow hp prime_7' h7
        · right; right; right; right; left; exact prime_dvd_mul_pow hp prime_11' h11
      · right; right; right; right; right; exact prime_dvd_mul_pow hp prime_13' h13

theorem isForbidSmooth_no_free_prime {fam u q1 q2 q3 n p : Nat}
    (hspec : FamilySpec fam u q1 q2 q3) (hp : IsPrime p)
    (hfree : IsFreePrime fam q1 q2 q3 p) (hsm : isForbidSmooth fam n = true)
    (hpn : p ∣ n) : False := by
  unfold isForbidSmooth at hsm
  have ⟨_, hmod⟩ := Bool.and_eq_true_iff.mp hsm
  have hmod0 : smoothC fam % n = 0 := beq_iff_eq.mp hmod
  have hndvd : n ∣ smoothC fam := Nat.dvd_of_mod_eq_zero hmod0
  have hp_sc : p ∣ smoothC fam := Nat.dvd_trans hpn hndvd
  have hbd := smoothC_prime_bound hp hp_sc
  rcases hspec.hfam with ⟨rfl, hq1, hq2, hq3⟩ | ⟨rfl, _, hq2, hq3⟩ | ⟨rfl, _, _, hq3⟩ | ⟨rfl, _, _, hq3⟩
  · unfold IsFreePrime at hfree; simp at hfree
    rcases hbd with ⟨_, h23⟩ | ⟨h12, _⟩ | ⟨hne, _⟩
    · rcases hfree with rfl | rfl | rfl <;> omega
    · rcases h12 with h | h <;> omega
    · exact hne rfl
  · unfold IsFreePrime at hfree; simp at hfree
    rcases hbd with ⟨h0, _⟩ | ⟨_, h27⟩ | ⟨_, hne1, _⟩
    · omega
    · rcases hfree with rfl | rfl <;> omega
    · exact hne1 rfl
  · unfold IsFreePrime at hfree; simp at hfree
    rcases hbd with ⟨h0, _⟩ | ⟨_, h27⟩ | ⟨_, _, hne2, _⟩
    · omega
    · subst hfree; omega
    · exact hne2 rfl
  · unfold IsFreePrime at hfree; simp at hfree
    rcases hbd with ⟨h0, _⟩ | ⟨h12, _⟩ | ⟨_, _, _, h213⟩
    · omega
    · rcases h12 with h | h <;> omega
    · subst hfree; omega

theorem not_coprime_exists_free_prime {fam u q1 q2 q3 x : Nat}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u)
    (hnc : Nat.gcd x u ≠ 1) (hndf : notDivFixed fam x = true) :
    ∃ p, IsPrime p ∧ IsFreePrime fam q1 q2 q3 p ∧ p ∣ x := by
  have ⟨p, hp, hpx, hpu⟩ := not_coprime_exists_prime hnc hu
  have hpin := hspec.hprimes p hp hpu
  refine ⟨p, hp, ?_, hpx⟩
  rcases hspec.hfam with ⟨rfl, _, _, _⟩ | ⟨rfl, hq1, _, _⟩ | ⟨rfl, hq1, hq2, _⟩ | ⟨rfl, hq1, hq2, _⟩
  · unfold IsFreePrime; simp; exact hpin
  · unfold IsFreePrime; simp
    unfold notDivFixed at hndf; simp at hndf
    rcases hpin with rfl | h2 | h3
    · rw [hq1] at hpx; exact False.elim (hndf (Nat.mod_eq_zero_of_dvd hpx))
    · left; exact h2
    · right; exact h3
  · unfold IsFreePrime; simp
    unfold notDivFixed at hndf; simp at hndf
    rcases hpin with rfl | rfl | h3
    · rw [hq1] at hpx; exact False.elim (hndf.1 (Nat.mod_eq_zero_of_dvd hpx))
    · rw [hq2] at hpx; exact False.elim (hndf.2 (Nat.mod_eq_zero_of_dvd hpx))
    · exact h3
  · unfold IsFreePrime; simp
    unfold notDivFixed at hndf; simp at hndf
    rcases hpin with rfl | rfl | h3
    · rw [hq1] at hpx; exact False.elim (hndf.1 (Nat.mod_eq_zero_of_dvd hpx))
    · rw [hq2] at hpx; exact False.elim (hndf.2 (Nat.mod_eq_zero_of_dvd hpx))
    · exact h3

-- Pigeonhole lemmas for 2, 3, 4 elements into 1, 2, 3 free primes
theorem clique2_contra {fam u q1 q2 q3 x1 x2 : Nat}
    (hspec : FamilySpec fam u q1 q2 q3) (hfam : fam = 2 ∨ fam = 3)
    (hp1 : ∃ p, IsPrime p ∧ IsFreePrime fam q1 q2 q3 p ∧ p ∣ x1)
    (hp2 : ∃ p, IsPrime p ∧ IsFreePrime fam q1 q2 q3 p ∧ p ∣ x2)
    (h12 : ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ x1 → p ∣ x2 → False) : False := by
  rcases hp1 with ⟨p1, hpr1, hf1, hd1⟩
  rcases hp2 with ⟨p2, _, hf2, hd2⟩
  have heq1 : p1 = q3 := by rcases hfam with rfl | rfl <;> (unfold IsFreePrime at hf1; simp at hf1; exact hf1)
  have heq2 : p2 = q3 := by rcases hfam with rfl | rfl <;> (unfold IsFreePrime at hf2; simp at hf2; exact hf2)
  subst heq1; rw [heq2] at hd2
  exact h12 p1 hpr1 hf1 hd1 hd2

theorem clique3_contra {fam u q1 q2 q3 x1 x2 x3 : Nat}
    (hspec : FamilySpec fam u q1 q2 q3) (hfam : fam = 1)
    (hp1 : ∃ p, IsPrime p ∧ IsFreePrime fam q1 q2 q3 p ∧ p ∣ x1)
    (hp2 : ∃ p, IsPrime p ∧ IsFreePrime fam q1 q2 q3 p ∧ p ∣ x2)
    (hp3 : ∃ p, IsPrime p ∧ IsFreePrime fam q1 q2 q3 p ∧ p ∣ x3)
    (h12 : ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ x1 → p ∣ x2 → False)
    (h13 : ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ x1 → p ∣ x3 → False)
    (h23 : ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ x2 → p ∣ x3 → False) : False := by
  subst hfam
  rcases hp1 with ⟨p1, hpr1, hf1, hd1⟩
  rcases hp2 with ⟨p2, hpr2, hf2, hd2⟩
  rcases hp3 with ⟨p3, _, hf3, hd3⟩
  unfold IsFreePrime at hf1 hf2 hf3; simp at hf1 hf2 hf3
  rcases hf1 with rfl | rfl <;> rcases hf2 with h2 | h2 <;> rcases hf3 with h3 | h3
  · rw [h2] at hd2; exact h12 p1 hpr1 (by unfold IsFreePrime; simp) hd1 hd2
  · rw [h2] at hd2; exact h12 p1 hpr1 (by unfold IsFreePrime; simp) hd1 hd2
  · rw [h3] at hd3; exact h13 p1 hpr1 (by unfold IsFreePrime; simp) hd1 hd3
  · rw [h2] at hd2; rw [h3] at hd3; exact h23 q3 hspec.hq3 (by unfold IsFreePrime; simp) hd2 hd3
  · rw [h2] at hd2; rw [h3] at hd3; exact h23 q2 hspec.hq2 (by unfold IsFreePrime; simp) hd2 hd3
  · rw [h3] at hd3; exact h13 p1 hpr1 (by unfold IsFreePrime; simp) hd1 hd3
  · rw [h2] at hd2; exact h12 p1 hpr1 (by unfold IsFreePrime; simp) hd1 hd2
  · rw [h2] at hd2; exact h12 p1 hpr1 (by unfold IsFreePrime; simp) hd1 hd2

theorem clique4_contra {fam u q1 q2 q3 x1 x2 x3 x4 : Nat}
    (hspec : FamilySpec fam u q1 q2 q3) (hfam : fam = 0)
    (hp1 : ∃ p, IsPrime p ∧ IsFreePrime fam q1 q2 q3 p ∧ p ∣ x1)
    (hp2 : ∃ p, IsPrime p ∧ IsFreePrime fam q1 q2 q3 p ∧ p ∣ x2)
    (hp3 : ∃ p, IsPrime p ∧ IsFreePrime fam q1 q2 q3 p ∧ p ∣ x3)
    (hp4 : ∃ p, IsPrime p ∧ IsFreePrime fam q1 q2 q3 p ∧ p ∣ x4)
    (h12 : ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ x1 → p ∣ x2 → False)
    (h13 : ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ x1 → p ∣ x3 → False)
    (h14 : ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ x1 → p ∣ x4 → False)
    (h23 : ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ x2 → p ∣ x3 → False)
    (h24 : ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ x2 → p ∣ x4 → False)
    (h34 : ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ x3 → p ∣ x4 → False) : False := by
  subst hfam
  rcases hp1 with ⟨p1, hpr1, hf1, hd1⟩
  rcases hp2 with ⟨p2, hpr2, hf2, hd2⟩
  rcases hp3 with ⟨p3, hpr3, hf3, hd3⟩
  rcases hp4 with ⟨p4, _, hf4, hd4⟩
  unfold IsFreePrime at hf1 hf2 hf3 hf4; simp at hf1 hf2 hf3 hf4
  by_cases e12 : p1 = p2
  · subst e12; exact h12 p1 hpr1 (by unfold IsFreePrime; simp; exact hf1) hd1 hd2
  · by_cases e13 : p1 = p3
    · subst e13; exact h13 p1 hpr1 (by unfold IsFreePrime; simp; exact hf1) hd1 hd3
    · by_cases e14 : p1 = p4
      · subst e14; exact h14 p1 hpr1 (by unfold IsFreePrime; simp; exact hf1) hd1 hd4
      · by_cases e23 : p2 = p3
        · subst e23; exact h23 p2 hpr2 (by unfold IsFreePrime; simp; exact hf2) hd2 hd3
        · by_cases e24 : p2 = p4
          · subst e24; exact h24 p2 hpr2 (by unfold IsFreePrime; simp; exact hf2) hd2 hd4
          · by_cases e34 : p3 = p4
            · subst e34; exact h34 p3 hpr3 (by unfold IsFreePrime; simp; exact hf3) hd3 hd4
            · rcases hf1 with rfl | rfl | rfl <;> rcases hf2 with rfl | rfl | rfl <;>
              rcases hf3 with rfl | rfl | rfl <;> rcases hf4 with rfl | rfl | rfl <;>
              first | exact e12 rfl | exact e13 rfl | exact e14 rfl | exact e23 rfl | exact e24 rfl | exact e34 rfl

-- Concrete Shift Bridge & CTree Checker
theorem thm_concrete_shift_bridge {u P h s T : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (hh : InH u g h) (hh1 : 1 ≤ h) (hs1 : 1 ≤ s) (hs3 : s ≤ 3)
    (hT : (T * P + ((u + P - 1) / P * P - u)) % h = 0) :
    let m1 := (u + P - 1) / P
    let x1 := m1 * P - u
    let cs := (s * x1) / P
    let a := (s * m1 - cs) + (s * T + cs) % h
    (1 ≤ a → a * P < 4 * u → Nat.gcd a u ≠ 1) ∧
    (a < h → (h - a) * P < 4 * u → Nat.gcd (h - a) u ≠ 1) := by
  intro m1 x1 cs a
  have ⟨hx1_1, hx1_lt, hm1P_eq, hm1_ge2, _, _⟩ := thm_m1_basic hP hP11
  let xs := (s * x1) % P
  have hPpos : 0 < P := by omega
  have hxs_lt : xs < P := Nat.mod_lt _ hPpos
  have hxs_pos : 1 ≤ xs := by
    by_cases h0 : xs = 0
    · have hPdvd : P ∣ s * x1 := Nat.dvd_of_mod_eq_zero h0
      rcases prime_dvd_mul hPprime hPdvd with hPs | hPx
      · have := Nat.le_of_dvd (by omega) hPs; omega
      · have hx1_pos : 0 < x1 := by change 1 ≤ x1 at hx1_1; omega
        have hx1_lt' : x1 < P := hx1_lt
        have := Nat.le_of_dvd hx1_pos hPx; omega
    · omega
  have hsx_eq : s * x1 = cs * P + xs := by
    have := Nat.div_add_mod (s * x1) P
    dsimp only [cs, xs]; rw [Nat.mul_comm P _] at this; exact this.symm
  have hcs_le : cs ≤ s * m1 := by
    have h1 : cs * P ≤ s * x1 := by omega
    have h2 : s * x1 < s * P := Nat.mul_lt_mul_of_pos_left hx1_lt (by omega)
    have h3 : cs < s := by
      by_cases hge : s ≤ cs
      · have := Nat.mul_le_mul_right P hge; omega
      · omega
    have h4 : s ≤ s * m1 := Nat.le_mul_of_pos_right s (by omega)
    omega
  let r := (s * T + cs) % h
  have hr_lt : r < h := Nat.mod_lt _ (by omega)
  have ha_mul : a * P = s * u + (xs + r * P) := by
    have hmsP : (s * m1 - cs) * P = s * u + xs := by
      rw [Nat.sub_mul]
      have h1 : s * m1 * P = s * u + s * x1 := by
        calc s * m1 * P = s * (m1 * P) := by rw [Nat.mul_assoc]
          _ = s * (u + x1) := by rw [hm1P_eq]
          _ = s * u + s * x1 := by rw [Nat.mul_add]
      omega
    dsimp only [a, r]
    rw [Nat.add_mul, hmsP, Nat.add_assoc]
  have hdvd_hx : h ∣ (xs + r * P) := by
    have hT_dvd : h ∣ (T * P + x1) := Nat.dvd_of_mod_eq_zero hT
    rcases hT_dvd with ⟨kT, hkT⟩
    have hdiv_r := Nat.div_add_mod (s * T + cs) h
    let q := (s * T + cs) / h
    have hr_eq : s * T + cs = h * q + r := by dsimp only [q, r]; exact hdiv_r.symm
    have hsum : xs + r * P + (h * q) * P = s * (T * P + x1) := by
      calc xs + r * P + (h * q) * P
          = xs + (h * q + r) * P := by rw [Nat.add_mul]; ac_rfl
        _ = xs + (s * T + cs) * P := by rw [← hr_eq]
        _ = (xs + cs * P) + s * T * P := by rw [Nat.add_mul]; ac_rfl
        _ = s * x1 + s * (T * P) := by rw [Nat.add_comm xs, ← hsx_eq, Nat.mul_assoc]
        _ = s * (T * P + x1) := by rw [Nat.add_comm, ← Nat.mul_add]
    rw [hkT] at hsum
    have hq_le : q * P ≤ s * kT := by
      have : h * (q * P) ≤ h * (s * kT) := by
        have h1 : (h * q) * P = h * (q * P) := Nat.mul_assoc h q P
        have h2 : s * (h * kT) = h * (s * kT) := by ac_rfl
        omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    refine ⟨s * kT - q * P, ?_⟩
    rw [Nat.mul_sub]
    have h1 : (h * q) * P = h * (q * P) := Nat.mul_assoc h q P
    have h2 : s * (h * kT) = h * (s * kT) := by ac_rfl
    omega
  rcases hdvd_hx with ⟨x, hx_eq⟩
  have hx1_pos : 1 ≤ x := by
    cases x with
    | zero => simp at hx_eq; omega
    | succ _ => omega
  have hx_lt_P : x < P := by
    have h1 : xs + r * P < h * P := by
      have hr1 : r + 1 ≤ h := by omega
      have h2 : (r + 1) * P ≤ h * P := Nat.mul_le_mul_right P hr1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    rw [hx_eq] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  constructor
  · intro ha1 haP
    exact thm_shift_a_not_coprime hg hP hmin hh ha1 haP hx1_pos hx_lt_P (by rw [ha_mul, hx_eq])
  · intro hah hbP
    have hb1 : 1 ≤ h - a := by omega
    have hPx1 : 1 ≤ P - x := by omega
    have hPxlt : P - x < P := by omega
    have hbeq : (h - a) * P + s * u = h * (P - x) := by
      rw [Nat.sub_mul, Nat.mul_sub]
      have haP_le : a * P ≤ h * P := Nat.mul_le_mul_right P (by omega)
      have hsu_le : s * u ≤ a * P := by omega
      omega
    exact thm_shift_b_not_coprime hg hP hmin hh hb1 hbP hPx1 hPxlt hbeq

def evalConcreteW (m1 c2 c3 K M T w : Nat) : Nat :=
  let isB := w % 2 == 1
  let s := (w / 2) % 4
  let h := w / 8
  if s < 1 || s > 3 || h == 0 || M % h != 0 then 0
  else
    let cs := if s == 1 then 0 else if s == 2 then c2 else c3
    let ms := s * m1 - cs
    let a := ms + (s * T + cs) % h
    if isB then
      if h > a && h - a <= K then h - a else 0
    else
      if 1 <= a && a <= K then a else 0

theorem thm_evalConcreteW_not_coprime {u P M T K w : Nat} {g : Nat → Bool}
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (hMH : ∀ h, h ∣ M → InH u g h)
    (hT : (T * P + ((u + P - 1) / P * P - u)) % M = 0)
    (hK_le : K ≤ (4 * u - 1) / P)
    (hnez : evalConcreteW ((u + P - 1) / P) ((2 * ((u + P - 1) / P * P - u)) / P)
              ((3 * ((u + P - 1) / P * P - u)) / P) K M T w ≠ 0) :
    Nat.gcd (evalConcreteW ((u + P - 1) / P) ((2 * ((u + P - 1) / P * P - u)) / P)
              ((3 * ((u + P - 1) / P * P - u)) / P) K M T w) u ≠ 1 := by
  let m1 := (u + P - 1) / P
  let x1 := m1 * P - u
  let c2 := (2 * x1) / P
  let c3 := (3 * x1) / P
  have ⟨_, hx1_lt, _, _, _, hKP_lt⟩ := thm_m1_basic hP hP11
  have hK_P : K * P < 4 * u := by
    have : K * P ≤ (4 * u - 1) / P * P := Nat.mul_le_mul_right P hK_le
    omega
  unfold evalConcreteW at hnez ⊢
  dsimp only [] at hnez ⊢
  let isB := w % 2 == 1
  let s := (w / 2) % 4
  let h := w / 8
  split at hnez
  · contradiction
  · rename_i hguard
    have hs1 : 1 ≤ s := by
      dsimp only [s]
      by_cases hlt : (w / 2) % 4 < 1
      · simp [hlt] at hguard
      · omega
    have hs3 : s ≤ 3 := by
      dsimp only [s]
      by_cases hgt : (w / 2) % 4 > 3
      · simp [hgt] at hguard
      · omega
    have hh1 : 1 ≤ h := by
      dsimp only [h]
      by_cases h0 : w / 8 = 0
      · simp [h0] at hguard
      · omega
    have hhM : h ∣ M := by
      have hmod0 : M % h = 0 := by
        dsimp only [h]
        by_cases hne : M % (w / 8) ≠ 0
        · have : (M % (w / 8) != 0) = true := bne_iff_ne.mpr hne
          simp [this] at hguard
        · omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    have hcs_eq : (if s == 1 then 0 else if s == 2 then c2 else c3) = (s * x1) / P := by
      have : s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases this with hs | hs | hs
      · rw [hs]; simp; exact (Nat.div_eq_of_lt (by omega)).symm
      · rw [hs]; rfl
      · rw [hs]; rfl
    have hTh : (T * P + x1) % h = 0 := by
      have hMdvd : M ∣ (T * P + x1) := Nat.dvd_of_mod_eq_zero hT
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hhM hMdvd)
    have ⟨hbrA, hbrB⟩ := thm_concrete_shift_bridge hg hP hmin hPprime hP11 (hMH h hhM) hh1 hs1 hs3 hTh
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    rw [hcs_eq] at hnez ⊢
    cases hisB : (w % 2 == 1)
    · simp only [hisB, Bool.false_eq_true, ↓reduceIte] at hnez ⊢
      split at hnez
      · rename_i hcond
        simp only [hcond, ↓reduceIte]
        have ⟨ha1, haK⟩ := Bool.and_eq_true_iff.mp hcond
        have ha1' : 1 ≤ s * m1 - s * x1 / P + (s * T + s * x1 / P) % h := of_decide_eq_true ha1
        have haK' : s * m1 - s * x1 / P + (s * T + s * x1 / P) % h ≤ K := of_decide_eq_true haK
        have haP : (s * m1 - s * x1 / P + (s * T + s * x1 / P) % h) * P < 4 * u := by
          have := Nat.mul_le_mul_right P haK'; omega
        exact hbrA ha1' haP
      · contradiction
    · simp only [hisB, ↓reduceIte] at hnez ⊢
      split at hnez
      · rename_i hcond
        simp only [hcond, ↓reduceIte]
        have ⟨hha, hbK⟩ := Bool.and_eq_true_iff.mp hcond
        have hha' : s * m1 - s * x1 / P + (s * T + s * x1 / P) % h < h := of_decide_eq_true hha
        have hbK' : h - (s * m1 - s * x1 / P + (s * T + s * x1 / P) % h) ≤ K := of_decide_eq_true hbK
        have hbP : (h - (s * m1 - s * x1 / P + (s * T + s * x1 / P) % h)) * P < 4 * u := by
          have := Nat.mul_le_mul_right P hbK'; omega
        exact hbrB hha' hbP
      · contradiction

inductive CTree where
  | L (p : Nat)
  | S (cs : List CTree)

inductive M1Cert where
  | M3 (t : CTree)
  | MU
  | M4 (t1 t2 t3 t4 : CTree)

def checkConcreteClique (fam m1 c2 c3 K M T payload : Nat) : Bool :=
  if fam == 2 || fam == 3 then
    let w1 := payload % 32768
    let w2 := (payload / 32768) % 32768
    let x1 := evalConcreteW m1 c2 c3 K M T w1
    let x2 := evalConcreteW m1 c2 c3 K M T w2
    x1 != 0 && x2 != 0 && notDivFixed fam x1 && notDivFixed fam x2 &&
    isForbidSmooth fam (Nat.gcd x1 x2)
  else if fam == 1 then
    let w1 := payload % 32768
    let p1 := payload / 32768
    let w2 := p1 % 32768
    let w3 := (p1 / 32768) % 32768
    let x1 := evalConcreteW m1 c2 c3 K M T w1
    let x2 := evalConcreteW m1 c2 c3 K M T w2
    let x3 := evalConcreteW m1 c2 c3 K M T w3
    x1 != 0 && x2 != 0 && x3 != 0 &&
    notDivFixed fam x1 && notDivFixed fam x2 && notDivFixed fam x3 &&
    isForbidSmooth fam (Nat.gcd x1 x2) &&
    isForbidSmooth fam (Nat.gcd x1 x3) &&
    isForbidSmooth fam (Nat.gcd x2 x3)
  else
    let w1 := payload % 32768
    let p1 := payload / 32768
    let w2 := p1 % 32768
    let p2 := p1 / 32768
    let w3 := p2 % 32768
    let w4 := (p2 / 32768) % 32768
    let x1 := evalConcreteW m1 c2 c3 K M T w1
    let x2 := evalConcreteW m1 c2 c3 K M T w2
    let x3 := evalConcreteW m1 c2 c3 K M T w3
    let x4 := evalConcreteW m1 c2 c3 K M T w4
    x1 != 0 && x2 != 0 && x3 != 0 && x4 != 0 &&
    isForbidSmooth fam (Nat.gcd x1 x2) &&
    isForbidSmooth fam (Nat.gcd x1 x3) &&
    isForbidSmooth fam (Nat.gcd x1 x4) &&
    isForbidSmooth fam (Nat.gcd x2 x3) &&
    isForbidSmooth fam (Nat.gcd x2 x4) &&
    isForbidSmooth fam (Nat.gcd x3 x4)

mutual
def checkCTree (fam m1 c2 c3 K : Nat) : List Nat → Nat → CTree → Bool
  | [], _, _ => false
  | M :: _, T, CTree.L tok =>
    if tok % 8 == 1 then
      let x := evalConcreteW m1 c2 c3 K M T (tok / 8)
      x != 0 && notDivFixed fam x && isForbidSmooth fam x
    else if tok % 8 == 2 then
      checkConcreteClique fam m1 c2 c3 K M T (tok / 8)
    else false
  | M :: rest, T, CTree.S cs =>
    match rest with
    | [] => false
    | M_nxt :: _ =>
      M != 0 && M_nxt % M == 0 && checkCList fam m1 c2 c3 K M rest T (M_nxt / M) 0 cs

def checkCList (fam m1 c2 c3 K M : Nat) (rest : List Nat) (T : Nat) : Nat → Nat → List CTree → Bool
  | 0, _, [] => true
  | k + 1, j, c :: cs =>
    checkCTree fam m1 c2 c3 K rest (T + j * M) c && checkCList fam m1 c2 c3 K M rest T k (j + 1) cs
  | _, _, _ => false
end

def checkM1List (fam : Nat) (Ms : List Nat) : List Nat → List M1Cert → Bool
  | [], [] => true
  | m1 :: ms, M1Cert.M3 t :: cs => m1 == 3 && checkCTree fam 3 0 0 10 Ms 0 t && checkM1List fam Ms ms cs
  | m1 :: ms, M1Cert.MU :: cs => m1 != 3 && notDivFixed fam m1 && isForbidSmooth fam m1 && checkM1List fam Ms ms cs
  | m1 :: ms, M1Cert.M4 t1 t2 t3 t4 :: cs =>
    m1 != 3 &&
    checkCTree fam m1 0 0 (4 * m1 - 2) Ms 0 t1 &&
    checkCTree fam m1 0 1 (4 * m1 - 2) Ms 0 t2 &&
    checkCTree fam m1 1 1 (4 * m1 - 3) Ms 0 t3 &&
    checkCTree fam m1 1 2 (4 * m1 - 4) Ms 0 t4 &&
    checkM1List fam Ms ms cs
  | _, _ => false

theorem thm_checkConcreteClique_sound {fam u q1 q2 q3 P M T K payload : Nat} {g : Nat → Bool}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u)
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (hMH : ∀ h, h ∣ M → InH u g h)
    (hT : (T * P + ((u + P - 1) / P * P - u)) % M = 0)
    (hK_le : K ≤ (4 * u - 1) / P)
    (hchk : checkConcreteClique fam ((u + P - 1) / P) ((2 * ((u + P - 1) / P * P - u)) / P)
              ((3 * ((u + P - 1) / P * P - u)) / P) K M T payload = true) : False := by
  let m1 := (u + P - 1) / P
  let x1_0 := m1 * P - u
  let c2 := (2 * x1_0) / P
  let c3 := (3 * x1_0) / P
  have hgcd_contra : ∀ a b, isForbidSmooth fam (Nat.gcd a b) = true →
      ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ a → p ∣ b → False := by
    intro a b hsm p hp hfree hpa hpb
    exact isForbidSmooth_no_free_prime hspec hp hfree hsm (Nat.dvd_gcd hpa hpb)
  unfold checkConcreteClique at hchk
  rcases hspec.hfam with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩
  · simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte, Nat.reduceBEq] at hchk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
    have hf1 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h1) rfl
    have hf2 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h2) rfl
    have hf3 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h3) rfl
    have hf4 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h4) rfl
    exact clique4_contra hspec rfl hf1 hf2 hf3 hf4
      (hgcd_contra _ _ h12) (hgcd_contra _ _ h13) (hgcd_contra _ _ h14)
      (hgcd_contra _ _ h23) (hgcd_contra _ _ h24) (hgcd_contra _ _ h34)
  · simp only [beq_self_eq_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte,
               Nat.reduceBEq] at hchk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hd1⟩, hd2⟩, hd3⟩, h12⟩, h13⟩, h23⟩
    have hf1 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h1) hd1
    have hf2 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h2) hd2
    have hf3 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h3) hd3
    exact clique3_contra hspec rfl hf1 hf2 hf3
      (hgcd_contra _ _ h12) (hgcd_contra _ _ h13) (hgcd_contra _ _ h23)
  · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hchk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨h1, h2⟩, hd1⟩, hd2⟩, h12⟩
    have hf1 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h1) hd1
    have hf2 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h2) hd2
    exact clique2_contra hspec (Or.inl rfl) hf1 hf2 (hgcd_contra _ _ h12)
  · simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hchk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨h1, h2⟩, hd1⟩, hd2⟩, h12⟩
    have hf1 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h1) hd1
    have hf2 := not_coprime_exists_free_prime hspec hu (thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le h2) hd2
    exact clique2_contra hspec (Or.inr rfl) hf1 hf2 (hgcd_contra _ _ h12)

theorem coprime_of_dvd_right {a b c : Nat} (hbc : b ∣ c) (hac : Nat.gcd a c = 1) :
    Nat.gcd a b = 1 := by
  rw [Nat.gcd_comm] at hac ⊢
  exact coprime_of_dvd_left hbc hac

theorem mod_lift_exists {P x1 M M_nxt T : Nat} (hMpos : 1 ≤ M) (hdvd : M ∣ M_nxt)
    (hP2 : 2 ≤ P) (hcop : Nat.gcd P M_nxt = 1) (hT : (T * P + x1) % M = 0) :
    ∃ j, j < M_nxt / M ∧ ((T + j * M) * P + x1) % M_nxt = 0 := by
  have hMn_pos : 1 ≤ M_nxt := by
    rcases hdvd with ⟨s, hs⟩
    by_cases hs0 : s = 0
    · subst hs0; simp at hs; rw [hs, Nat.gcd_zero_right] at hcop; omega
    · rw [hs]; exact Nat.mul_pos hMpos (by omega)
  by_cases hMn1 : M_nxt = 1
  · refine ⟨0, ?_, by rw [hMn1]; exact Nat.mod_one _⟩
    have hM1 : M = 1 := by have := Nat.le_of_dvd (by omega) hdvd; omega
    rw [hMn1, hM1]; decide
  · have hMn2 : 2 ≤ M_nxt := by omega
    have ⟨invP', _, _, hinv'⟩ := mod_inv_exists hMn2 hcop
    let T_full := (invP' * (M_nxt - x1 % M_nxt)) % M_nxt
    have hTf : (T_full * P + x1) % M_nxt = 0 := by
      have h1 : (T_full * P) % M_nxt = (M_nxt - x1 % M_nxt) % M_nxt := by
        dsimp only [T_full]
        calc (invP' * (M_nxt - x1 % M_nxt)) % M_nxt * P % M_nxt
            = (invP' * (M_nxt - x1 % M_nxt) * P) % M_nxt := Nat.mod_mul_mod _ _ _
          _ = ((M_nxt - x1 % M_nxt) * (P * invP')) % M_nxt := by congr 1; ac_rfl
          _ = ((M_nxt - x1 % M_nxt) % M_nxt * ((P * invP') % M_nxt)) % M_nxt := Nat.mul_mod _ _ _
          _ = ((M_nxt - x1 % M_nxt) % M_nxt * 1) % M_nxt := by rw [hinv']
          _ = (M_nxt - x1 % M_nxt) % M_nxt := by rw [Nat.mul_one, Nat.mod_mod]
      rw [Nat.add_mod, h1, ← Nat.add_mod]
      have hxm : x1 % M_nxt < M_nxt := Nat.mod_lt x1 (by omega)
      rw [← Nat.add_mod_mod]
      have hsum : M_nxt - x1 % M_nxt + x1 % M_nxt = M_nxt := by omega
      rw [hsum, Nat.mod_self]
    have hTf_M : (T_full * P + x1) % M = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hTf))
    -- Now T_full ≡ T (mod M) since (T_full - T) * P ≡ 0 (mod M) and gcd(P, M) = 1
    have hcopM : Nat.gcd P M = 1 := coprime_of_dvd_right hdvd hcop
    have hmod_eq : T_full % M = T % M := by
      have h1 : (T_full * P) % M = (T * P) % M := by
        have hA : (T_full * P + x1) % M = 0 := hTf_M
        have hB : (T * P + x1) % M = 0 := hT
        rw [Nat.add_mod] at hA hB
        have hltA : (T_full * P) % M < M := Nat.mod_lt _ (by omega)
        have hltB : (T * P) % M < M := Nat.mod_lt _ (by omega)
        have hltx : x1 % M < M := Nat.mod_lt _ (by omega)
        by_cases hx0 : x1 % M = 0
        · rw [hx0, Nat.add_zero, Nat.mod_eq_of_lt hltA] at hA
          rw [hx0, Nat.add_zero, Nat.mod_eq_of_lt hltB] at hB
          omega
        · have hA1 : (T_full * P) % M + x1 % M = M := by
            have hle : (T_full * P) % M + x1 % M < 2 * M := by omega
            have hd := Nat.dvd_of_mod_eq_zero hA
            rcases hd with ⟨k, hk⟩
            cases k with
            | zero => omega
            | succ k => cases k with
              | zero => omega
              | succ k =>
                have : 2 * M ≤ M * (k + 1 + 1) :=
                  Nat.le_trans (Nat.le_of_eq (Nat.mul_comm 2 M)) (Nat.mul_le_mul_left M (by omega))
                omega
          have hB1 : (T * P) % M + x1 % M = M := by
            have hle : (T * P) % M + x1 % M < 2 * M := by omega
            have hd := Nat.dvd_of_mod_eq_zero hB
            rcases hd with ⟨k, hk⟩
            cases k with
            | zero => omega
            | succ k => cases k with
              | zero => omega
              | succ k =>
                have : 2 * M ≤ M * (k + 1 + 1) :=
                  Nat.le_trans (Nat.le_of_eq (Nat.mul_comm 2 M)) (Nat.mul_le_mul_left M (by omega))
                omega
          omega
      -- Cancel P mod M using invP'
      have hinvM : (P * invP') % M = 1 % M := by
        have hd : M ∣ (P * invP' - 1) := by
          have h1' : M_nxt ∣ (P * invP' - 1) := by
            have hpos : 1 ≤ P * invP' := by
              by_cases h0 : P * invP' = 0
              · rw [h0] at hinv'; simp at hinv'
              · omega
            have hdiv := Nat.div_add_mod (P * invP') M_nxt
            rw [hinv'] at hdiv; exact ⟨P * invP' / M_nxt, by omega⟩
          exact Nat.dvd_trans hdvd h1'
        rcases hd with ⟨k, hk⟩
        have hpos : 1 ≤ P * invP' := by
          by_cases h0 : P * invP' = 0
          · rw [h0] at hinv'; simp at hinv'
          · omega
        have heq : P * invP' = M * k + 1 := by omega
        rw [heq, Nat.mul_comm M k, Nat.add_comm, Nat.add_mul_mod_self_right]
      calc T_full % M = (T_full * 1) % M := by rw [Nat.mul_one]
        _ = ((T_full % M) * (1 % M)) % M := by rw [Nat.mul_mod]
        _ = ((T_full % M) * ((P * invP') % M)) % M := by rw [← hinvM]
        _ = (T_full * (P * invP')) % M := by rw [← Nat.mul_mod]
        _ = ((T_full * P) * invP') % M := by rw [Nat.mul_assoc]
        _ = (((T_full * P) % M) * (invP' % M)) % M := by rw [Nat.mul_mod]
        _ = (((T * P) % M) * (invP' % M)) % M := by rw [h1]
        _ = ((T * P) * invP') % M := by rw [← Nat.mul_mod]
        _ = (T * (P * invP')) % M := by rw [Nat.mul_assoc]
        _ = ((T % M) * ((P * invP') % M)) % M := by rw [Nat.mul_mod]
        _ = ((T % M) * (1 % M)) % M := by rw [hinvM]
        _ = (T * 1) % M := by rw [← Nat.mul_mod]
        _ = T % M := by rw [Nat.mul_one]
    -- Write T_full ≡ T + j * M (mod M_nxt) with j < M_nxt / M
    have hstep_pos : 1 ≤ M_nxt / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.one_mul]; exact Nat.le_of_dvd (by omega) hdvd)
    let j := ((T_full + M_nxt - T % M_nxt) % M_nxt) / M
    have hdiff_modM : (T_full + M_nxt - T % M_nxt) % M = 0 := by
      have hTM : (T % M_nxt) % M = T % M := Nat.mod_mod_of_dvd T hdvd
      have hlt : T % M_nxt < M_nxt := Nat.mod_lt T (by omega)
      have hdiv1 := Nat.div_add_mod T_full M
      have hdiv2 := Nat.div_add_mod (T % M_nxt) M
      have hdiv3 := Nat.div_add_mod M_nxt M
      have hM_dvd : M_nxt % M = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [hM_dvd, Nat.add_zero] at hdiv3
      have hsub : T_full + M_nxt - T % M_nxt = M * (T_full / M + M_nxt / M - (T % M_nxt) / M) := by
        rw [Nat.mul_sub, Nat.mul_add]
        have hle : M * ((T % M_nxt) / M) ≤ M * (T_full / M) + M * (M_nxt / M) := by omega
        omega
      rw [hsub, Nat.mul_mod_right]
    have hj_lt : j < M_nxt / M := by
      dsimp only [j]
      have hlt : (T_full + M_nxt - T % M_nxt) % M_nxt < M_nxt := Nat.mod_lt _ (by omega)
      have hMn_eq : M * (M_nxt / M) = M_nxt := Nat.mul_div_cancel' hdvd
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; omega)
    refine ⟨j, hj_lt, ?_⟩
    have hjM : j * M = (T_full + M_nxt - T % M_nxt) % M_nxt := by
      dsimp only [j]
      have hmod0 : ((T_full + M_nxt - T % M_nxt) % M_nxt) % M = 0 := by
        rw [Nat.mod_mod_of_dvd _ hdvd]; exact hdiff_modM
      rw [Nat.mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod0)
    have hT_eq : (T + j * M) % M_nxt = T_full % M_nxt := by
      rw [Nat.add_mod, hjM, Nat.mod_mod, Nat.add_mod_mod]
      have hlt : T % M_nxt < M_nxt := Nat.mod_lt T (by omega)
      have hsum : T % M_nxt + (T_full + M_nxt - T % M_nxt) = T_full + M_nxt := by omega
      rw [hsum, Nat.add_mod_right]
    rw [Nat.add_mod, Nat.mul_mod, hT_eq, ← Nat.mul_mod, ← Nat.add_mod]
    exact hTf

mutual
theorem thm_checkCTree_sound {fam u q1 q2 q3 P K : Nat} {g : Nat → Bool}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u)
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (hK_le : K ≤ (4 * u - 1) / P) :
    ∀ (Ms : List Nat) (T : Nat) (t : CTree),
      (∀ M, M ∈ Ms → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1) →
      (match Ms with | [] => True | M :: _ => (T * P + ((u + P - 1) / P * P - u)) % M = 0) →
      checkCTree fam ((u + P - 1) / P) ((2 * ((u + P - 1) / P * P - u)) / P)
        ((3 * ((u + P - 1) / P * P - u)) / P) K Ms T t = true → False
  | [], _, _, _, _, hchk => by simp [checkCTree] at hchk
  | M :: rest, T, CTree.L tok, hMs, hT, hchk => by
    unfold checkCTree at hchk
    have ⟨hMH, _⟩ := hMs M (List.Mem.head rest)
    dsimp only [] at hT
    split at hchk
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
      rcases hchk with ⟨⟨hnez, hndf⟩, hsm⟩
      have hnc := thm_evalConcreteW_not_coprime hg hP hmin hPprime hP11 hMH hT hK_le hnez
      have ⟨p, hp, hfree, hpx⟩ := not_coprime_exists_free_prime hspec hu hnc hndf
      exact isForbidSmooth_no_free_prime hspec hp hfree hsm hpx
    · split at hchk
      · exact thm_checkConcreteClique_sound hspec hu hg hP hmin hPprime hP11 hMH hT hK_le hchk
      · exact Bool.noConfusion hchk
  | M :: rest, T, CTree.S cs, hMs, hT, hchk => by
    unfold checkCTree at hchk
    cases rest with
    | nil => exact Bool.noConfusion hchk
    | cons M_nxt rest' =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hM0, hMdvd0⟩, hlist⟩
      have hMpos : 1 ≤ M := by omega
      have hdvd : M ∣ M_nxt := Nat.dvd_of_mod_eq_zero hMdvd0
      have ⟨_, hcop_nxt⟩ := hMs M_nxt (List.Mem.tail M (List.Mem.head rest'))
      have ⟨j, hj_lt, hTj⟩ := mod_lift_exists hMpos hdvd (by omega) hcop_nxt hT
      have hMs' : ∀ M', M' ∈ (M_nxt :: rest') → (∀ h, h ∣ M' → InH u g h) ∧ Nat.gcd P M' = 1 :=
        fun M' hm => hMs M' (List.Mem.tail M hm)
      exact thm_checkCList_sound hspec hu hg hP hmin hPprime hP11 hK_le M (M_nxt :: rest') T (M_nxt / M) 0 cs hMs' hlist j (by omega) (by omega) hTj

theorem thm_checkCList_sound {fam u q1 q2 q3 P K : Nat} {g : Nat → Bool}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u)
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (hK_le : K ≤ (4 * u - 1) / P)
    (M : Nat) (rest : List Nat) (T : Nat) :
    ∀ (k j0 : Nat) (cs : List CTree),
      (∀ M', M' ∈ rest → (∀ h, h ∣ M' → InH u g h) ∧ Nat.gcd P M' = 1) →
      checkCList fam ((u + P - 1) / P) ((2 * ((u + P - 1) / P * P - u)) / P)
        ((3 * ((u + P - 1) / P * P - u)) / P) K M rest T k j0 cs = true →
      ∀ j, j0 ≤ j → j < j0 + k →
      (match rest with | [] => True | M' :: _ => ((T + j * M) * P + ((u + P - 1) / P * P - u)) % M' = 0) →
      False
  | 0, _, [], _, _, _, hge, hlt, _ => by omega
  | 0, _, _ :: _, _, hchk, _, _, _, _ => by simp [checkCList] at hchk
  | _ + 1, _, [], _, hchk, _, _, _, _ => by simp [checkCList] at hchk
  | k + 1, j0, c :: cs, hMs, hchk, j, hge, hlt, hTj => by
    unfold checkCList at hchk
    have ⟨hc, hcs⟩ := Bool.and_eq_true_iff.mp hchk
    by_cases heq : j = j0
    · subst heq
      exact thm_checkCTree_sound hspec hu hg hP hmin hPprime hP11 hK_le rest (T + j * M) c hMs hTj hc
    · exact thm_checkCList_sound hspec hu hg hP hmin hPprime hP11 hK_le M rest T k (j0 + 1) cs hMs hcs j (by omega) (by omega) hTj
end

theorem hT0_of_head1 {P x1 : Nat} : ∀ (Ms : List Nat), Ms.head? = some 1 →
    match Ms with | [] => True | M :: _ => (0 * P + x1) % M = 0
  | [], _ => trivial
  | M :: _, h => by simp [List.head?] at h; rw [h]; exact Nat.mod_one _

theorem thm_checkM1List_sound {fam u q1 q2 q3 P : Nat} {g : Nat → Bool}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u) (hodd : u % 2 = 1)
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (h57 : (u + P - 1) / P = 3 → InH u g 5 ∨ InH u g 7)
    (Ms : List Nat) (hMs : ∀ M, M ∈ Ms → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1)
    (hMs1 : Ms.head? = some 1) :
    ∀ (ms : List Nat) (cs : List M1Cert),
      checkM1List fam Ms ms cs = true →
      (u + P - 1) / P ∈ ms → False
  | [], [], _, hmem => by cases hmem
  | [], _ :: _, hchk, _ => by simp [checkM1List] at hchk
  | _ :: _, [], hchk, _ => by simp [checkM1List] at hchk
  | m1 :: ms, M1Cert.M3 t :: cs, hchk, hmem => by
    unfold checkM1List at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hm3, ht⟩, hrest⟩
    cases hmem with
    | head =>
      have ⟨hc2, hc3, hK10⟩ := thm_m1_eq_3_bounds hodd hg hP hmin hP11 hm3 (h57 hm3)
      have hT0 := hT0_of_head1 (P := P) (x1 := (u + P - 1) / P * P - u) Ms hMs1
      have ht' : checkCTree fam ((u + P - 1) / P) ((2 * ((u + P - 1) / P * P - u)) / P)
          ((3 * ((u + P - 1) / P * P - u)) / P) 10 Ms 0 t = true := by
        rw [hm3, hc2, hc3]; exact ht
      exact thm_checkCTree_sound hspec hu hg hP hmin hPprime hP11 hK10 Ms 0 t hMs hT0 ht'
    | tail _ hmem' =>
      exact thm_checkM1List_sound hspec hu hodd hg hP hmin hPprime hP11 h57 Ms hMs hMs1 ms cs hrest hmem'
  | m1 :: ms, M1Cert.MU :: cs, hchk, hmem => by
    unfold checkM1List at hchk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    rcases hchk with ⟨⟨⟨_, hndf⟩, hsm⟩, hrest⟩
    cases hmem with
    | head =>
      -- m1 = (u + P - 1) / P: since m1 * P = u + x1 < 4 * u and 1 ∈ H, gcd(m1, u) ≠ 1!
      have h1H : InH u g 1 := H_one
      have ⟨hx1_1, hx1_lt, hm1P_eq, hm1_ge2, _, _⟩ := thm_m1_basic hP hP11
      have hnc : Nat.gcd ((u + P - 1) / P) u ≠ 1 :=
        thm_shift_a_not_coprime hg hP hmin h1H (by omega) (by have := hP.2.1; omega) hx1_1 hx1_lt
          (by rw [Nat.one_mul, Nat.one_mul]; exact hm1P_eq)
      have ⟨p, hp, hfree, hpm⟩ := not_coprime_exists_free_prime hspec hu hnc hndf
      exact isForbidSmooth_no_free_prime hspec hp hfree hsm hpm
    | tail _ hmem' =>
      exact thm_checkM1List_sound hspec hu hodd hg hP hmin hPprime hP11 h57 Ms hMs hMs1 ms cs hrest hmem'
  | m1 :: ms, M1Cert.M4 t1 t2 t3 t4 :: cs, hchk, hmem => by
    unfold checkM1List at hchk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨_, ht1⟩, ht2⟩, ht3⟩, ht4⟩, hrest⟩
    cases hmem with
    | head =>
      have hT0 := hT0_of_head1 (P := P) (x1 := (u + P - 1) / P * P - u) Ms hMs1
      rcases thm_4regime_classify hP hP11 with ⟨hc2, hc3, hK⟩ | ⟨hc2, hc3, hK⟩ | ⟨hc2, hc3, hK⟩ | ⟨hc2, hc3, hK⟩
      · have ht' : checkCTree fam ((u + P - 1) / P) ((2 * ((u + P - 1) / P * P - u)) / P)
            ((3 * ((u + P - 1) / P * P - u)) / P) (4 * ((u + P - 1) / P) - 2) Ms 0 t1 = true := by
          rw [hc2, hc3]; exact ht1
        exact thm_checkCTree_sound hspec hu hg hP hmin hPprime hP11 hK Ms 0 t1 hMs hT0 ht'
      · have ht' : checkCTree fam ((u + P - 1) / P) ((2 * ((u + P - 1) / P * P - u)) / P)
            ((3 * ((u + P - 1) / P * P - u)) / P) (4 * ((u + P - 1) / P) - 2) Ms 0 t2 = true := by
          rw [hc2, hc3]; exact ht2
        exact thm_checkCTree_sound hspec hu hg hP hmin hPprime hP11 hK Ms 0 t2 hMs hT0 ht'
      · have ht' : checkCTree fam ((u + P - 1) / P) ((2 * ((u + P - 1) / P * P - u)) / P)
            ((3 * ((u + P - 1) / P * P - u)) / P) (4 * ((u + P - 1) / P) - 3) Ms 0 t3 = true := by
          rw [hc2, hc3]; exact ht3
        exact thm_checkCTree_sound hspec hu hg hP hmin hPprime hP11 hK Ms 0 t3 hMs hT0 ht'
      · have ht' : checkCTree fam ((u + P - 1) / P) ((2 * ((u + P - 1) / P * P - u)) / P)
            ((3 * ((u + P - 1) / P * P - u)) / P) (4 * ((u + P - 1) / P) - 4) Ms 0 t4 = true := by
          rw [hc2, hc3]; exact ht4
        exact thm_checkCTree_sound hspec hu hg hP hmin hPprime hP11 hK Ms 0 t4 hMs hT0 ht'
    | tail _ hmem' =>
      exact thm_checkM1List_sound hspec hu hodd hg hP hmin hPprime hP11 h57 Ms hMs hMs1 ms cs hrest hmem'

/-!
---------------------------------------------------------------------------
SECTION 5B: SYMBOLIC ENGINE (STree) & SOUNDNESS
---------------------------------------------------------------------------
-/

inductive STree where
  | LA (p : Nat)
  | LB (pool : List Nat) (tris : List Nat)
  | LCD (pool : List Nat) (edges : Nat) (ne : Nat)
  | SE (c00 c01 c02 c10 c11 c12 : Option STree)
  | SM (cs : List STree)
  | SL (c1 c2 : STree)
  | STau (c1 c2 : Option STree)
  | LD (cs0 cs1 : List STree)

def absDiff (a b : Nat) : Nat := if a >= b then a - b else b - a

structure SymForm where
  isB : Bool
  s : Nat
  r : Nat
  e : Nat
  kb : Nat

def evalSymW (L_lo L_hi t_lo t_hi D S margin_D e2 e3 M T w : Nat) : Option SymForm :=
  let isB := w % 2 == 1
  let s := (w / 2) % 4
  let h := w / 8
  if s < 1 || s > 3 || h == 0 || M % h != 0 then none
  else
    let e := if s == 1 then 0 else if s == 2 then e2 else e3
    let r := (s * T + e) % h
    if isB then
      let kb := h + e - r
      if s * L_hi * S + s * t_hi < kb * D && kb * D + margin_D <= (4 + s) * L_lo * S + s * t_lo then
        some ⟨true, s, r, e, kb⟩
      else none
    else
      if e * D < s * L_lo * S + s * t_lo + r * D && r * D + s * t_hi + margin_D <= (4 - s) * L_lo * S + e * D then
        some ⟨false, s, r, e, 0⟩
      else none

def symNotDivP (f : SymForm) (p rp : Nat) : Bool :=
  if f.isB then (f.s * rp) % p != f.kb % p
  else (f.s * rp + f.r) % p != f.e % p

def mask3 (f : SymForm) : Nat :=
  if f.s == 3 then
    if (if f.isB then f.kb % 3 == 0 else f.r % 3 == f.e % 3) then 0 else 7
  else
    let t := (if f.isB then f.kb else f.e + 3 - f.r % 3) % 3
    let bad := (if f.s == 1 then t else (2 * t) % 3)
    7 - (if bad == 0 then 1 else if bad == 1 then 2 else 4)

def mask5 (f : SymForm) : Nat :=
  let t := (if f.isB then f.kb else f.e + 5 - f.r % 5) % 5
  let inv := if f.s == 1 then 1 else if f.s == 2 then 3 else 2
  let bad := (t * inv) % 5
  31 - (1 <<< bad)

def mask7 (f : SymForm) : Nat :=
  let t := (if f.isB then f.kb else f.e + 7 - f.r % 7) % 7
  let inv := if f.s == 1 then 1 else if f.s == 2 then 4 else 5
  let bad := (t * inv) % 7
  127 - (1 <<< bad)

def symDet (f1 f2 : SymForm) : Nat :=
  match f1.isB, f2.isB with
  | false, false => absDiff (f1.s * f2.r + f2.s * f1.e) (f2.s * f1.r + f1.s * f2.e)
  | false, true  => f2.s * f1.r + f1.s * f2.kb - f2.s * f1.e
  | true, false  => f1.s * f2.r + f2.s * f1.kb - f1.s * f2.e
  | true, true   => absDiff (f1.s * f2.kb) (f2.s * f1.kb)

def symPairOk (fam : Nat) (f1 f2 : SymForm) : Bool :=
  let det := symDet f1 f2
  det > 0 && isForbidSmooth fam det

def evalPool (fam L_lo L_hi t_lo t_hi D S margin_D e2 e3 M T : Nat) : List Nat → Option (List (SymForm × Nat × Nat))
  | [] => some []
  | w :: ws =>
    match evalSymW L_lo L_hi t_lo t_hi D S margin_D e2 e3 M T w with
    | none => none
    | some f =>
      match evalPool fam L_lo L_hi t_lo t_hi D S margin_D e2 e3 M T ws with
      | none => none
      | some rest =>
        let m3 := mask3 f
        let mp := if fam == 1 then 0 else if fam == 2 then mask7 f else mask5 f
        some ((f, m3, mp) :: rest)

def nthOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOpt xs n

def checkTrisMask (fs : List (SymForm × Nat × Nat)) : List Nat → Nat → Bool
  | [], acc => acc == 7
  | iw :: rest, acc =>
    match nthOpt fs (iw % 16), nthOpt fs ((iw / 16) % 16), nthOpt fs ((iw / 256) % 16) with
    | some (f1, m1, _), some (f2, m2, _), some (f3, m3, _) =>
      symPairOk 1 f1 f2 && symPairOk 1 f1 f3 && symPairOk 1 f2 f3 &&
      checkTrisMask fs rest (acc ||| (m1 &&& m2 &&& m3))
    | _, _, _ => false

def checkEdgesMask (fam fullP2 : Nat) (fs : List (SymForm × Nat × Nat)) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, a0, a1, a2 => a0 == fullP2 && a1 == fullP2 && a2 == fullP2
  | k + 1, ev, a0, a1, a2 =>
    let b := ev % 256
    match nthOpt fs (b % 16), nthOpt fs (b / 16) with
    | some (f1, m3_1, mp_1), some (f2, m3_2, mp_2) =>
      if symPairOk fam f1 f2 then
        let e3 := m3_1 &&& m3_2
        let ep := mp_1 &&& mp_2
        let na0 := if e3 &&& 1 != 0 then a0 ||| ep else a0
        let na1 := if e3 &&& 2 != 0 then a1 ||| ep else a1
        let na2 := if e3 &&& 4 != 0 then a2 ||| ep else a2
        checkEdgesMask fam fullP2 fs k (ev / 256) na0 na1 na2
      else false
    | _, _ => false

def eValid (U_min t_lo t_hi D e2 e3 : Nat) : Bool :=
  !(2 * t_hi * U_min + D < e2 * D * U_min || 2 * t_lo >= (e2 + 1) * D) &&
  !(3 * t_hi * U_min + 2 * D < e3 * D * U_min || 3 * t_lo >= (e3 + 1) * D)

mutual
def checkSTree (fam U_min : Nat) (sched : List (Nat × Nat)) (L_lo L_hi t_lo t_hi D T : Nat) (hasE : Bool) (e2 e3 : Nat) : STree → Bool
  | STree.LA payload =>
    match sched with
    | [] => false
    | (cur_d, cur_M) :: _ =>
      if !hasE || fam != 0 then false else
      let S := 2 ^ cur_d; let margin_D := (4 * D) / U_min
      let w1 := payload % 32768; let p1 := payload / 32768
      let w2 := p1 % 32768; let p2 := p1 / 32768
      let w3 := p2 % 32768; let w4 := (p2 / 32768) % 32768
      match evalSymW L_lo L_hi t_lo t_hi D S margin_D e2 e3 cur_M T w1,
            evalSymW L_lo L_hi t_lo t_hi D S margin_D e2 e3 cur_M T w2,
            evalSymW L_lo L_hi t_lo t_hi D S margin_D e2 e3 cur_M T w3,
            evalSymW L_lo L_hi t_lo t_hi D S margin_D e2 e3 cur_M T w4 with
      | some f1, some f2, some f3, some f4 =>
        symPairOk 0 f1 f2 && symPairOk 0 f1 f3 && symPairOk 0 f1 f4 &&
        symPairOk 0 f2 f3 && symPairOk 0 f2 f4 && symPairOk 0 f3 f4
      | _, _, _, _ => false
  | STree.LB pool tris =>
    match sched with
    | [] => false
    | (cur_d, cur_M) :: _ =>
      if !hasE || fam != 1 then false else
      let S := 2 ^ cur_d; let margin_D := (4 * D) / U_min
      match evalPool 1 L_lo L_hi t_lo t_hi D S margin_D e2 e3 cur_M T pool with
      | none => false
      | some fs => checkTrisMask fs tris 0
  | STree.LCD pool ev ne =>
    match sched with
    | [] => false
    | (cur_d, cur_M) :: _ =>
      if !hasE || (fam != 2 && fam != 3) then false else
      let S := 2 ^ cur_d; let margin_D := (4 * D) / U_min
      match evalPool fam L_lo L_hi t_lo t_hi D S margin_D e2 e3 cur_M T pool with
      | none => false
      | some fs =>
        let fullP2 := if fam == 2 then 127 else 31
        checkEdgesMask fam fullP2 fs ne ev 0 0 0
  | STree.SE c00 c01 c02 c10 c11 c12 =>
    checkOptE fam U_min sched L_lo L_hi t_lo t_hi D T 0 0 c00 &&
    checkOptE fam U_min sched L_lo L_hi t_lo t_hi D T 0 1 c01 &&
    checkOptE fam U_min sched L_lo L_hi t_lo t_hi D T 0 2 c02 &&
    checkOptE fam U_min sched L_lo L_hi t_lo t_hi D T 1 0 c10 &&
    checkOptE fam U_min sched L_lo L_hi t_lo t_hi D T 1 1 c11 &&
    checkOptE fam U_min sched L_lo L_hi t_lo t_hi D T 1 2 c12
  | STree.SM cs =>
    match sched with
    | (cur_d, cur_M) :: (nxt_d, nxt_M) :: rest =>
      nxt_d == cur_d && cur_M != 0 && nxt_M % cur_M == 0 &&
      checkSM fam U_min ((nxt_d, nxt_M) :: rest) L_lo L_hi t_lo t_hi D T hasE e2 e3 cur_M (nxt_M / cur_M) 0 cs
    | _ => false
  | STree.SL c1 c2 =>
    let Lm := L_lo + L_hi; let D2 := D * 2
    checkSTree fam U_min sched (2 * L_lo) Lm (2 * t_lo) (2 * t_hi) D2 T hasE e2 e3 c1 &&
    checkSTree fam U_min sched Lm (2 * L_hi) (2 * t_lo) (2 * t_hi) D2 T hasE e2 e3 c2
  | STree.STau c1 c2 =>
    let tm := t_lo + t_hi; let D2 := D * 2
    checkOptTau fam U_min sched (2 * L_lo) (2 * L_hi) (2 * t_lo) tm D2 T hasE e2 e3 c1 &&
    checkOptTau fam U_min sched (2 * L_lo) (2 * L_hi) tm (2 * t_hi) D2 T hasE e2 e3 c2
  | STree.LD cs0 cs1 =>
    match sched with
    | (cur_d, cur_M) :: (nxt_d, nxt_M) :: rest =>
      if nxt_d != cur_d + 1 || cur_M == 0 || nxt_M % (2 * cur_M) != 0 then false else
      let step := nxt_M / (2 * cur_M); let D2 := D * 2
      let a0_0 := t_lo; let a1_0 := if t_hi < D / 2 then t_hi else D / 2
      let a0_1 := if t_lo > D / 2 then t_lo else D / 2; let a1_1 := if t_hi < D then t_hi else D
      (if a0_0 < a1_0 then checkSLD fam U_min ((nxt_d, nxt_M) :: rest) (2 * L_lo) (2 * L_hi) (4 * a0_0) (4 * a1_0) D2 (2 * T) (2 * cur_M) step 0 cs0 else cs0.isEmpty) &&
      (if a0_1 < a1_1 then checkSLD fam U_min ((nxt_d, nxt_M) :: rest) (2 * L_lo) (2 * L_hi) (2 * (2 * a0_1 - D)) (2 * (2 * a1_1 - D)) D2 (2 * T + 1) (2 * cur_M) step 0 cs1 else cs1.isEmpty)
    | _ => false

def checkOptE (fam U_min : Nat) (sched : List (Nat × Nat)) (L_lo L_hi t_lo t_hi D T ce2 ce3 : Nat) : Option STree → Bool
  | none => !eValid U_min t_lo t_hi D ce2 ce3
  | some c => checkSTree fam U_min sched L_lo L_hi t_lo t_hi D T true ce2 ce3 c

def checkOptTau (fam U_min : Nat) (sched : List (Nat × Nat)) (L_lo L_hi t_lo t_hi D T : Nat) (hasE : Bool) (e2 e3 : Nat) : Option STree → Bool
  | none => hasE && !eValid U_min t_lo t_hi D e2 e3
  | some c => checkSTree fam U_min sched L_lo L_hi t_lo t_hi D T hasE e2 e3 c

def checkSM (fam U_min : Nat) (sched : List (Nat × Nat)) (L_lo L_hi t_lo t_hi D T : Nat) (hasE : Bool) (e2 e3 cur_M : Nat) : Nat → Nat → List STree → Bool
  | 0, _, [] => true
  | k + 1, j, c :: cs =>
    checkSTree fam U_min sched L_lo L_hi t_lo t_hi D (T + j * cur_M) hasE e2 e3 c &&
    checkSM fam U_min sched L_lo L_hi t_lo t_hi D T hasE e2 e3 cur_M k (j + 1) cs
  | _, _, _ => false

def checkSLD (fam U_min : Nat) (sched : List (Nat × Nat)) (L_lo L_hi t2_lo t2_hi D2 Tbase stepM : Nat) : Nat → Nat → List STree → Bool
  | 0, _, [] => true
  | k + 1, j, c :: cs =>
    checkSTree fam U_min sched L_lo L_hi t2_lo t2_hi D2 (Tbase + j * stepM) false 0 0 c &&
    checkSLD fam U_min sched L_lo L_hi t2_lo t2_hi D2 Tbase stepM k (j + 1) cs
  | _, _, _ => false
end

-- Symbolic value & validity predicate
def symVal (X U : Nat) (f : SymForm) : Nat :=
  if f.isB then f.kb * U - f.s * X
  else f.s * X + f.r * U - f.e * U

structure SymValid (u X U : Nat) (f : SymForm) : Prop where
  hs1 : 1 ≤ f.s
  hs3 : f.s ≤ 3
  hpos : 1 ≤ symVal X U f
  hnc : Nat.gcd (symVal X U f) u ≠ 1
  heq : if f.isB then symVal X U f + f.s * X = f.kb * U
        else symVal X U f + f.e * U = f.s * X + f.r * U

theorem thm_eValid_true {U U_min t_rem t_lo t_hi D c2 c3 : Nat}
    (hUmin : 1 ≤ U_min) (hUge : U_min ≤ U) (hDpos : 1 ≤ D)
    (ht_lo : t_lo * U ≤ t_rem * D) (ht_hi : t_rem * D < t_hi * U)
    (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 2) :
    eValid U_min t_lo t_hi D ((2 * t_rem + c2) / U) ((3 * t_rem + c3) / U) = true := by
  let e2 := (2 * t_rem + c2) / U
  let e3 := (3 * t_rem + c3) / U
  have hUpos : 0 < U := by omega
  have he2_lo : e2 * U ≤ 2 * t_rem + c2 := Nat.div_mul_le_self _ U
  have he2_hi : 2 * t_rem + c2 < (e2 + 1) * U := by
    have hdm := Nat.div_add_mod (2 * t_rem + c2) U
    have hml := Nat.mod_lt (2 * t_rem + c2) hUpos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm e2 U]; dsimp only [e2]; omega
  have he3_lo : e3 * U ≤ 3 * t_rem + c3 := Nat.div_mul_le_self _ U
  have he3_hi : 3 * t_rem + c3 < (e3 + 1) * U := by
    have hdm := Nat.div_add_mod (3 * t_rem + c3) U
    have hml := Nat.mod_lt (3 * t_rem + c3) hUpos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm e3 U]; dsimp only [e3]; omega
  have h2a : ¬ (2 * t_hi * U_min + D < e2 * D * U_min) := by
    intro hlt
    have h1 : e2 * D * U_min * U ≤ (2 * t_rem * D + D) * U_min := by
      have : e2 * U * D ≤ (2 * t_rem + 1) * D := Nat.mul_le_mul_right D (by omega)
      have : e2 * U * D * U_min ≤ (2 * t_rem + 1) * D * U_min := Nat.mul_le_mul_right U_min this
      rw [Nat.add_mul, Nat.one_mul] at this
      have heq : e2 * D * U_min * U = e2 * U * D * U_min := by ac_rfl
      omega
    have h2 : (2 * t_rem * D + D) * U_min < (2 * t_hi * U + D) * U_min := by
      apply Nat.mul_lt_mul_of_pos_right _ (by omega)
      have : 2 * t_rem * D = 2 * (t_rem * D) := Nat.mul_assoc 2 t_rem D
      have : 2 * t_hi * U = 2 * (t_hi * U) := Nat.mul_assoc 2 t_hi U
      omega
    have h3 : (2 * t_hi * U + D) * U_min ≤ (2 * t_hi * U_min + D) * U := by
      rw [Nat.add_mul, Nat.add_mul]
      have hA : 2 * t_hi * U * U_min = 2 * t_hi * U_min * U := by ac_rfl
      have hB : D * U_min ≤ D * U := Nat.mul_le_mul_left D hUge
      omega
    have h4 : (2 * t_hi * U_min + D) * U < e2 * D * U_min * U := Nat.mul_lt_mul_of_pos_right hlt hUpos
    omega
  have h2b : ¬ (2 * t_lo ≥ (e2 + 1) * D) := by
    intro hge
    have h1 : (e2 + 1) * D * U ≤ 2 * t_lo * U := Nat.mul_le_mul_right U hge
    have h2 : 2 * t_lo * U ≤ 2 * t_rem * D := by
      calc 2 * t_lo * U = 2 * (t_lo * U) := Nat.mul_assoc 2 t_lo U
        _ ≤ 2 * (t_rem * D) := Nat.mul_le_mul_left 2 ht_lo
        _ = 2 * t_rem * D := (Nat.mul_assoc 2 t_rem D).symm
    have h3 : 2 * t_rem * D < (e2 + 1) * U * D := by
      apply Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h4 : (e2 + 1) * U * D = (e2 + 1) * D * U := by ac_rfl
    omega
  have h3a : ¬ (3 * t_hi * U_min + 2 * D < e3 * D * U_min) := by
    intro hlt
    have h1 : e3 * D * U_min * U ≤ (3 * t_rem * D + 2 * D) * U_min := by
      have : e3 * U * D ≤ (3 * t_rem + 2) * D := Nat.mul_le_mul_right D (by omega)
      have : e3 * U * D * U_min ≤ (3 * t_rem + 2) * D * U_min := Nat.mul_le_mul_right U_min this
      rw [Nat.add_mul] at this
      have heq : e3 * D * U_min * U = e3 * U * D * U_min := by ac_rfl
      omega
    have h2 : (3 * t_rem * D + 2 * D) * U_min < (3 * t_hi * U + 2 * D) * U_min := by
      apply Nat.mul_lt_mul_of_pos_right _ (by omega)
      have : 3 * t_rem * D = 3 * (t_rem * D) := Nat.mul_assoc 3 t_rem D
      have : 3 * t_hi * U = 3 * (t_hi * U) := Nat.mul_assoc 3 t_hi U
      omega
    have h3 : (3 * t_hi * U + 2 * D) * U_min ≤ (3 * t_hi * U_min + 2 * D) * U := by
      rw [Nat.add_mul, Nat.add_mul]
      have hA : 3 * t_hi * U * U_min = 3 * t_hi * U_min * U := by ac_rfl
      have hB : 2 * D * U_min ≤ 2 * D * U := Nat.mul_le_mul_left (2 * D) hUge
      omega
    have h4 : (3 * t_hi * U_min + 2 * D) * U < e3 * D * U_min * U := Nat.mul_lt_mul_of_pos_right hlt hUpos
    omega
  have h3b : ¬ (3 * t_lo ≥ (e3 + 1) * D) := by
    intro hge
    have h1 : (e3 + 1) * D * U ≤ 3 * t_lo * U := Nat.mul_le_mul_right U hge
    have h2 : 3 * t_lo * U ≤ 3 * t_rem * D := by
      calc 3 * t_lo * U = 3 * (t_lo * U) := Nat.mul_assoc 3 t_lo U
        _ ≤ 3 * (t_rem * D) := Nat.mul_le_mul_left 3 ht_lo
        _ = 3 * t_rem * D := (Nat.mul_assoc 3 t_rem D).symm
    have h3 : 3 * t_rem * D < (e3 + 1) * U * D := by
      apply Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h4 : (e3 + 1) * U * D = (e3 + 1) * D * U := by ac_rfl
    omega
  unfold eValid
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩

theorem thm_evalSymW_sound {u P U U_min L_lo L_hi t_lo t_hi D S M T T_full w : Nat} {g : Nat → Bool} {f : SymForm}
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (hUH : InH u g U) (hMH : ∀ h, h ∣ M → InH u g h)
    (hUmin : 1 ≤ U_min) (hUge : U_min ≤ U) (hDpos : 1 ≤ D) (hDdiv : U_min ∣ 4 * D)
    (hL_lo : L_lo * (U * S) ≤ ((u + P - 1) / P) * D)
    (hL_hi : ((u + P - 1) / P) * D < L_hi * (U * S))
    (ht_lo : t_lo * U ≤ (T_full % U) * D)
    (ht_hi : (T_full % U) * D < t_hi * U)
    (hTf_eq : T_full / U = T)
    (hTf_mod : (T_full * P + ((u + P - 1) / P * P - u)) % (U * M) = 0)
    (heval : evalSymW L_lo L_hi t_lo t_hi D S ((4 * D) / U_min)
      ((2 * (T_full % U) + (2 * ((u + P - 1) / P * P - u)) / P) / U)
      ((3 * (T_full % U) + (3 * ((u + P - 1) / P * P - u)) / P) / U) M T w = some f) :
    SymValid u ((u + P - 1) / P + T_full % U) U f := by
  let m1 := (u + P - 1) / P
  let x1 := m1 * P - u
  let t_rem := T_full % U
  let X := m1 + t_rem
  let margin_D := (4 * D) / U_min
  have hmargin : margin_D * U_min = 4 * D := by
    rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hDdiv
  have hmargin_U : 4 * D ≤ margin_D * U := by
    have := Nat.mul_le_mul_left margin_D hUge; omega
  have hbas := thm_m1_basic hP hP11
  dsimp only [] at hbas
  have ⟨hx1_1, hx1_lt, hm1P_eq, hm1_ge2, hK_ge4, hKP_lt⟩ := hbas
  change 1 ≤ x1 at hx1_1
  change x1 < P at hx1_lt
  change m1 * P = u + x1 at hm1P_eq
  change 2 ≤ m1 at hm1_ge2
  change 4 * m1 - 4 ≤ (4 * u - 1) / P at hK_ge4
  have hK4P : (4 * m1 - 4) * P < 4 * u := by
    have := Nat.mul_le_mul_right P hK_ge4; omega
  unfold evalSymW at heval
  dsimp only [] at heval
  let isB := w % 2 == 1
  let s := (w / 2) % 4
  let h := w / 8
  split at heval
  · contradiction
  · rename_i hguard
    have hs1 : 1 ≤ s := by
      dsimp only [s]
      by_cases hlt : (w / 2) % 4 < 1
      · simp [hlt] at hguard
      · omega
    have hs3 : s ≤ 3 := by
      dsimp only [s]
      by_cases hgt : (w / 2) % 4 > 3
      · simp [hgt] at hguard
      · omega
    have hh1 : 1 ≤ h := by
      dsimp only [h]
      by_cases h0 : w / 8 = 0
      · simp [h0] at hguard
      · omega
    have hhM : h ∣ M := by
      have hmod0 : M % h = 0 := by
        dsimp only [h]
        by_cases hne : M % (w / 8) ≠ 0
        · have : (M % (w / 8) != 0) = true := bne_iff_ne.mpr hne
          simp [this] at hguard
        · omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    have hUpos : 0 < U := by omega
    have hTfull_eq : T_full = T * U + t_rem := by
      have := Nat.div_add_mod T_full U
      rw [hTf_eq, Nat.mul_comm U T] at this; exact this.symm
    let cs := (s * x1) / P
    let es := (s * t_rem + cs) / U
    have he_eq : (if s == 1 then 0 else if s == 2 then (2 * t_rem + 2 * x1 / P) / U
                  else (3 * t_rem + 3 * x1 / P) / U) = es := by
      have : s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases this with hs | hs | hs
      · dsimp only [es, cs]; rw [hs]; simp only [beq_self_eq_true, ↓reduceIte]
        have hc1 : 1 * x1 / P = 0 := Nat.div_eq_of_lt (by omega)
        rw [Nat.one_mul, hc1, Nat.add_zero]
        exact (Nat.div_eq_of_lt (Nat.mod_lt T_full hUpos)).symm
      · dsimp only [es, cs]; rw [hs]; rfl
      · dsimp only [es, cs]; rw [hs]; rfl
    rw [he_eq] at heval
    let r := (s * T + es) % h
    have hr_lt : r < h := Nat.mod_lt _ (by omega)
    have hUh_H : InH u g (U * h) := H_mul hUH (hMH h hhM)
    have hUh_1 : 1 ≤ U * h := Nat.mul_pos (by omega) hh1
    have hTf_Uh : (T_full * P + x1) % (U * h) = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.mul_dvd_mul_left U hhM) (Nat.dvd_of_mod_eq_zero hTf_mod))
    have ⟨hbrA, hbrB⟩ := thm_concrete_shift_bridge hg hP hmin hPprime hP11 hUh_H hUh_1 hs1 hs3 hTf_Uh
    -- Compute (s * T_full + cs) % (U * h)
    have hrem_eq : (s * T_full + cs) % (U * h) = r * U + (s * t_rem + cs) % U := by
      have hdecomp : s * T_full + cs = (s * T + es) * U + (s * t_rem + cs) % U := by
        have h1 : s * t_rem + cs = es * U + (s * t_rem + cs) % U := by
          have := Nat.div_add_mod (s * t_rem + cs) U
          dsimp only [es]; rw [Nat.mul_comm U _] at this; exact this.symm
        calc s * T_full + cs = s * (T * U + t_rem) + cs := by rw [hTfull_eq]
          _ = s * T * U + (s * t_rem + cs) := by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
          _ = s * T * U + (es * U + (s * t_rem + cs) % U) := by rw [← h1]
          _ = (s * T + es) * U + (s * t_rem + cs) % U := by rw [Nat.add_mul, Nat.add_assoc]
      rw [hdecomp]
      have hq := Nat.div_add_mod (s * T + es) h
      let q := (s * T + es) / h
      have hst : s * T + es = h * q + r := by dsimp only [q, r]; exact hq.symm
      rw [hst, Nat.add_mul, Nat.add_assoc]
      have h1 : h * q * U = (U * h) * q := by ac_rfl
      rw [h1, Nat.add_comm ((U * h) * q), Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      have hm_lt : (s * t_rem + cs) % U < U := Nat.mod_lt _ hUpos
      have hr1 : (r + 1) * U ≤ h * U := Nat.mul_le_mul_right U (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm h U] at hr1
      omega
    have hes_le : es * U ≤ s * t_rem + cs := Nat.div_mul_le_self _ U
    have hcs_le_sm1 : cs ≤ s * m1 := by
      have h1 : cs * P ≤ s * x1 := Nat.div_mul_le_self _ P
      have h2 : s * x1 < s * P := Nat.mul_lt_mul_of_pos_left hx1_lt (by omega)
      have h3 : cs < s := by
        by_cases hge : s ≤ cs
        · have := Nat.mul_le_mul_right P hge; omega
        · omega
      have h4 : s ≤ s * m1 := Nat.le_mul_of_pos_right s (by omega)
      omega
    have ha_exact : (s * m1 - cs) + (s * T_full + cs) % (U * h) = s * X + r * U - es * U := by
      rw [hrem_eq]
      have hmod_eq : (s * t_rem + cs) % U = s * t_rem + cs - es * U := by
        have := Nat.div_add_mod (s * t_rem + cs) U
        dsimp only [es]; rw [Nat.mul_comm U _] at this; omega
      rw [hmod_eq]
      have hXeq : s * X = s * m1 + s * t_rem := by dsimp only [X]; rw [Nat.mul_add]
      omega
    cases hisB : (w % 2 == 1)
    · simp only [hisB, Bool.false_eq_true, ↓reduceIte] at heval
      split at heval
      · rename_i hcond
        injection heval with hf; subst hf
        have ⟨hlo_b, hhi_b⟩ := Bool.and_eq_true_iff.mp hcond
        have hlo : es * D < s * L_lo * S + s * t_lo + r * D := of_decide_eq_true hlo_b
        have hhi : r * D + s * t_hi + margin_D ≤ (4 - s) * L_lo * S + es * D := of_decide_eq_true hhi_b
        have hX_lo : (s * L_lo * S + s * t_lo) * U ≤ s * X * D := by
          rw [Nat.add_mul]
          have h1 : s * L_lo * S * U = s * (L_lo * (U * S)) := by ac_rfl
          have h2 : s * t_lo * U = s * (t_lo * U) := by ac_rfl
          have h3 : s * X * D = s * (m1 * D) + s * (t_rem * D) := by
            dsimp only [X]; rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
          have hA : s * (L_lo * (U * S)) ≤ s * (m1 * D) := Nat.mul_le_mul_left s hL_lo
          have hB : s * (t_lo * U) ≤ s * (t_rem * D) := Nat.mul_le_mul_left s ht_lo
          omega
        have ha_pos : 1 ≤ s * X + r * U - es * U := by
          have h1 : es * U * D < (s * X + r * U) * D := by
            rw [Nat.add_mul]
            have hlt : es * D * U < (s * L_lo * S + s * t_lo + r * D) * U := Nat.mul_lt_mul_of_pos_right hlo hUpos
            rw [Nat.add_mul] at hlt
            have hA : es * U * D = es * D * U := by ac_rfl
            have hB : r * U * D = r * D * U := by ac_rfl
            omega
          have hlt2 : es * U < s * X + r * U := Nat.lt_of_mul_lt_mul_right h1
          omega
        have ha_le : s * X + r * U - es * U ≤ 4 * m1 - 4 := by
          have h1 : (s * X + r * U - es * U + 4) * D ≤ 4 * m1 * D := by
            have hsub : (s * X + r * U - es * U) * D + es * U * D = s * X * D + r * U * D := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul]
            have hXeq : s * X * D = s * m1 * D + s * t_rem * D := by
              dsimp only [X]; rw [Nat.mul_add, Nat.add_mul]
            have h4eq : 4 * m1 * D = s * m1 * D + (4 - s) * m1 * D := by
              have : 4 * m1 = s * m1 + (4 - s) * m1 := by
                rw [← Nat.add_mul]; congr 1; omega
              rw [this, Nat.add_mul]
            have hL4 : (4 - s) * L_lo * S * U ≤ (4 - s) * m1 * D := by
              have hA : (4 - s) * L_lo * S * U = (4 - s) * (L_lo * (U * S)) := by ac_rfl
              have hB : (4 - s) * m1 * D = (4 - s) * (m1 * D) := Nat.mul_assoc _ _ _
              rw [hA, hB]; exact Nat.mul_le_mul_left (4 - s) hL_lo
            have ht4 : s * t_rem * D ≤ s * t_hi * U := by
              have hA : s * t_rem * D = s * (t_rem * D) := Nat.mul_assoc _ _ _
              have hB : s * t_hi * U = s * (t_hi * U) := Nat.mul_assoc _ _ _
              rw [hA, hB]; exact Nat.mul_le_mul_left s (Nat.le_of_lt ht_hi)
            have hhiU := Nat.mul_le_mul_right U hhi
            rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hhiU
            have hA : r * U * D = r * D * U := by ac_rfl
            have hB : es * U * D = es * D * U := by ac_rfl
            rw [Nat.add_mul]; omega
          have h2 : s * X + r * U - es * U + 4 ≤ 4 * m1 := Nat.le_of_mul_le_mul_right h1 (by omega)
          omega
        have haP : (s * X + r * U - es * U) * P < 4 * u := by
          have := Nat.mul_le_mul_right P ha_le; omega
        have hnc : Nat.gcd (s * X + r * U - es * U) u ≠ 1 := by
          rw [← ha_exact]; exact hbrA (by rw [ha_exact]; exact ha_pos) (by rw [ha_exact]; exact haP)
        refine ⟨hs1, hs3, ?_, ?_, ?_⟩
        · dsimp only [symVal]; exact ha_pos
        · dsimp only [symVal]; exact hnc
        · have hle : es * U ≤ s * X + r * U := by omega
          dsimp only [symVal]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.sub_add_cancel hle
      · contradiction
    · simp only [hisB, ↓reduceIte] at heval
      split at heval
      · rename_i hcond
        injection heval with hf; subst hf
        have ⟨hlo_b, hhi_b⟩ := Bool.and_eq_true_iff.mp hcond
        let kb := h + es - r
        have hlo : s * L_hi * S + s * t_hi < kb * D := of_decide_eq_true hlo_b
        have hhi : kb * D + margin_D ≤ (4 + s) * L_lo * S + s * t_lo := of_decide_eq_true hhi_b
        have hX_hi : s * X * D < (s * L_hi * S + s * t_hi) * U := by
          rw [Nat.add_mul]
          have h1 : s * L_hi * S * U = s * (L_hi * (U * S)) := by ac_rfl
          have h2 : s * t_hi * U = s * (t_hi * U) := by ac_rfl
          have h3 : s * X * D = s * (m1 * D) + s * (t_rem * D) := by
            dsimp only [X]; rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
          have hA : s * (m1 * D) < s * (L_hi * (U * S)) := Nat.mul_lt_mul_of_pos_left hL_hi (by omega)
          have hB : s * (t_rem * D) < s * (t_hi * U) := Nat.mul_lt_mul_of_pos_left ht_hi (by omega)
          omega
        have hb_pos : 1 ≤ kb * U - s * X := by
          have h1 : s * X * D < kb * U * D := by
            have hlt : (s * L_hi * S + s * t_hi) * U < kb * D * U := Nat.mul_lt_mul_of_pos_right hlo hUpos
            have hA : kb * U * D = kb * D * U := by ac_rfl
            omega
          have h2 : s * X < kb * U := Nat.lt_of_mul_lt_mul_right h1
          omega
        have hb_le : kb * U - s * X ≤ 4 * m1 - 4 := by
          have h1 : (kb * U - s * X + 4) * D ≤ 4 * m1 * D := by
            have hsub : (kb * U - s * X) * D + s * X * D = kb * U * D := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have hXeq : s * X * D = s * m1 * D + s * t_rem * D := by
              dsimp only [X]; rw [Nat.mul_add, Nat.add_mul]
            have h4eq : (4 + s) * m1 * D = 4 * m1 * D + s * m1 * D := by
              rw [Nat.add_mul, Nat.add_mul]
            have hL4 : (4 + s) * L_lo * S * U ≤ (4 + s) * m1 * D := by
              have hA : (4 + s) * L_lo * S * U = (4 + s) * (L_lo * (U * S)) := by ac_rfl
              have hB : (4 + s) * m1 * D = (4 + s) * (m1 * D) := Nat.mul_assoc _ _ _
              rw [hA, hB]; exact Nat.mul_le_mul_left (4 + s) hL_lo
            have ht4 : s * t_lo * U ≤ s * t_rem * D := by
              have hA : s * t_lo * U = s * (t_lo * U) := Nat.mul_assoc _ _ _
              have hB : s * t_rem * D = s * (t_rem * D) := Nat.mul_assoc _ _ _
              rw [hA, hB]; exact Nat.mul_le_mul_left s ht_lo
            have hhiU := Nat.mul_le_mul_right U hhi
            rw [Nat.add_mul, Nat.add_mul] at hhiU
            have hA : kb * U * D = kb * D * U := by ac_rfl
            rw [Nat.add_mul]; omega
          have h2 : kb * U - s * X + 4 ≤ 4 * m1 := Nat.le_of_mul_le_mul_right h1 (by omega)
          omega
        have ha_lt_Uh : (s * m1 - cs) + (s * T_full + cs) % (U * h) < U * h := by
          rw [ha_exact]
          have hkbU : kb * U = U * h + es * U - r * U := by
            dsimp only [kb]
            have : (h + es - r) * U = (h + es) * U - r * U := Nat.sub_mul _ _ _
            rw [this, Nat.add_mul, Nat.mul_comm h U]
          omega
        have hb_exact : U * h - ((s * m1 - cs) + (s * T_full + cs) % (U * h)) = kb * U - s * X := by
          rw [ha_exact]
          have hkbU : kb * U = U * h + es * U - r * U := by
            dsimp only [kb]
            have : (h + es - r) * U = (h + es) * U - r * U := Nat.sub_mul _ _ _
            rw [this, Nat.add_mul, Nat.mul_comm h U]
          have hru_le : r * U ≤ U * h := by
            have := Nat.mul_le_mul_right U (by omega : r ≤ h); rw [Nat.mul_comm h U] at this; exact this
          have hes_le_sxr : es * U ≤ s * X + r * U := by
            have : es * U ≤ s * t_rem + cs := hes_le
            have : s * X = s * m1 + s * t_rem := by dsimp only [X]; rw [Nat.mul_add]
            omega
          omega
        have hbP : (kb * U - s * X) * P < 4 * u := by
          have := Nat.mul_le_mul_right P hb_le; omega
        have hnc : Nat.gcd (kb * U - s * X) u ≠ 1 := by
          rw [← hb_exact]; exact hbrB ha_lt_Uh (by rw [hb_exact]; exact hbP)
        refine ⟨hs1, hs3, ?_, ?_, ?_⟩
        · dsimp only [symVal]; exact hb_pos
        · dsimp only [symVal]; exact hnc
        · have hle : s * X ≤ kb * U := by omega
          dsimp only [symVal]; simp only [↓reduceIte]; exact Nat.sub_add_cancel hle
      · contradiction

theorem dvd_absDiff {q a b : Nat} (h1 : q ∣ a) (h2 : q ∣ b) : q ∣ absDiff a b := by
  unfold absDiff
  split
  · exact Nat.dvd_sub h1 h2
  · exact Nat.dvd_sub h2 h1

theorem dvd_of_add_eq {q a b c d : Nat} (ha : q ∣ a) (hb : q ∣ b) (heq : a + c = b + d) :
    q ∣ absDiff c d := by
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  unfold absDiff
  split
  · rename_i hge
    refine ⟨kb - ka, ?_⟩
    rw [Nat.mul_sub]; omega
  · refine ⟨ka - kb, ?_⟩
    rw [Nat.mul_sub]; omega

theorem dvd_of_mul_pow2 {q k d : Nat} (hq : IsPrime q) (hq2 : q ≠ 2) (hd : q ∣ d * 2 ^ k) :
    q ∣ d := by
  rcases prime_dvd_mul hq hd with h1 | h2
  · exact h1
  · exact False.elim (hq2 (prime_dvd_mul_pow hq prime_2 h2))

theorem thm_symDet_dvd {u X k q : Nat} {f1 f2 : SymForm}
    (hq : IsPrime q) (hq2 : q ≠ 2)
    (hv1 : SymValid u X (2 ^ k) f1) (hv2 : SymValid u X (2 ^ k) f2)
    (hd1 : q ∣ symVal X (2 ^ k) f1) (hd2 : q ∣ symVal X (2 ^ k) f2) :
    q ∣ symDet f1 f2 := by
  let U := 2 ^ k
  let v1 := symVal X U f1
  let v2 := symVal X U f2
  have heq1 := hv1.heq
  have heq2 := hv2.heq
  unfold symDet
  cases hb1 : f1.isB <;> cases hb2 : f2.isB
  · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at heq1
    simp only [hb2, Bool.false_eq_true, ↓reduceIte] at heq2
    have hcomb : f2.s * v1 + (f1.s * f2.r + f2.s * f1.e) * U =
                 f1.s * v2 + (f2.s * f1.r + f1.s * f2.e) * U := by
      have hA : f2.s * (v1 + f1.e * U) = f2.s * (f1.s * X + f1.r * U) := congrArg (f2.s * ·) heq1
      have hB : f1.s * (v2 + f2.e * U) = f1.s * (f2.s * X + f2.r * U) := congrArg (f1.s * ·) heq2
      rw [Nat.mul_add, Nat.mul_add] at hA; rw [Nat.mul_add, Nat.mul_add] at hB
      have hX : f2.s * (f1.s * X) = f1.s * (f2.s * X) := by ac_rfl
      rw [Nat.add_mul, Nat.add_mul]
      have h1 : f1.s * f2.r * U = f1.s * (f2.r * U) := Nat.mul_assoc _ _ _
      have h2 : f2.s * f1.e * U = f2.s * (f1.e * U) := Nat.mul_assoc _ _ _
      have h3 : f2.s * f1.r * U = f2.s * (f1.r * U) := Nat.mul_assoc _ _ _
      have h4 : f1.s * f2.e * U = f1.s * (f2.e * U) := Nat.mul_assoc _ _ _
      omega
    have hdU : q ∣ absDiff ((f1.s * f2.r + f2.s * f1.e) * U) ((f2.s * f1.r + f1.s * f2.e) * U) :=
      dvd_of_add_eq (Nat.dvd_mul_left_of_dvd hd1 f2.s) (Nat.dvd_mul_left_of_dvd hd2 f1.s) hcomb
    have habs : absDiff ((f1.s * f2.r + f2.s * f1.e) * U) ((f2.s * f1.r + f1.s * f2.e) * U) =
                absDiff (f1.s * f2.r + f2.s * f1.e) (f2.s * f1.r + f1.s * f2.e) * U := by
      unfold absDiff
      by_cases hge : f1.s * f2.r + f2.s * f1.e ≥ f2.s * f1.r + f1.s * f2.e
      · have hgeU : (f1.s * f2.r + f2.s * f1.e) * U ≥ (f2.s * f1.r + f1.s * f2.e) * U := Nat.mul_le_mul_right U hge
        simp only [hgeU, hge, ↓reduceIte, Nat.sub_mul]
      · have hltU : ¬ ((f1.s * f2.r + f2.s * f1.e) * U ≥ (f2.s * f1.r + f1.s * f2.e) * U) := by
          intro hgeU; have := Nat.le_of_mul_le_mul_right hgeU (Nat.one_le_pow k 2 (by omega)); omega
        simp only [hltU, hge, ↓reduceIte, Nat.sub_mul]
    rw [habs] at hdU
    exact dvd_of_mul_pow2 hq hq2 hdU
  · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at heq1
    simp only [hb2, ↓reduceIte] at heq2
    have hcomb : f2.s * v1 + f1.s * v2 + (f2.s * f1.e) * U = (f2.s * f1.r + f1.s * f2.kb) * U := by
      have hA : f2.s * (v1 + f1.e * U) = f2.s * (f1.s * X + f1.r * U) := congrArg (f2.s * ·) heq1
      have hB : f1.s * (v2 + f2.s * X) = f1.s * (f2.kb * U) := congrArg (f1.s * ·) heq2
      rw [Nat.mul_add, Nat.mul_add] at hA; rw [Nat.mul_add] at hB
      have hX : f2.s * (f1.s * X) = f1.s * (f2.s * X) := by ac_rfl
      rw [Nat.add_mul]
      have h1 : f2.s * f1.e * U = f2.s * (f1.e * U) := Nat.mul_assoc _ _ _
      have h2 : f2.s * f1.r * U = f2.s * (f1.r * U) := Nat.mul_assoc _ _ _
      have h3 : f1.s * f2.kb * U = f1.s * (f2.kb * U) := Nat.mul_assoc _ _ _
      omega
    have hle : f2.s * f1.e ≤ f2.s * f1.r + f1.s * f2.kb := by
      have : (f2.s * f1.e) * U ≤ (f2.s * f1.r + f1.s * f2.kb) * U := by omega
      exact Nat.le_of_mul_le_mul_right this (Nat.one_le_pow k 2 (by omega))
    have hsub : f2.s * v1 + f1.s * v2 = (f2.s * f1.r + f1.s * f2.kb - f2.s * f1.e) * U := by
      rw [Nat.sub_mul]; omega
    have hdU : q ∣ (f2.s * f1.r + f1.s * f2.kb - f2.s * f1.e) * U := by
      rw [← hsub]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hd1 f2.s) (Nat.dvd_mul_left_of_dvd hd2 f1.s)
    exact dvd_of_mul_pow2 hq hq2 hdU
  · simp only [hb1, ↓reduceIte] at heq1
    simp only [hb2, Bool.false_eq_true, ↓reduceIte] at heq2
    have hcomb : f1.s * v2 + f2.s * v1 + (f1.s * f2.e) * U = (f1.s * f2.r + f2.s * f1.kb) * U := by
      have hA : f1.s * (v2 + f2.e * U) = f1.s * (f2.s * X + f2.r * U) := congrArg (f1.s * ·) heq2
      have hB : f2.s * (v1 + f1.s * X) = f2.s * (f1.kb * U) := congrArg (f2.s * ·) heq1
      rw [Nat.mul_add, Nat.mul_add] at hA; rw [Nat.mul_add] at hB
      have hX : f1.s * (f2.s * X) = f2.s * (f1.s * X) := by ac_rfl
      rw [Nat.add_mul]
      have h1 : f1.s * f2.e * U = f1.s * (f2.e * U) := Nat.mul_assoc _ _ _
      have h2 : f1.s * f2.r * U = f1.s * (f2.r * U) := Nat.mul_assoc _ _ _
      have h3 : f2.s * f1.kb * U = f2.s * (f1.kb * U) := Nat.mul_assoc _ _ _
      omega
    have hle : f1.s * f2.e ≤ f1.s * f2.r + f2.s * f1.kb := by
      have : (f1.s * f2.e) * U ≤ (f1.s * f2.r + f2.s * f1.kb) * U := by omega
      exact Nat.le_of_mul_le_mul_right this (Nat.one_le_pow k 2 (by omega))
    have hsub : f1.s * v2 + f2.s * v1 = (f1.s * f2.r + f2.s * f1.kb - f1.s * f2.e) * U := by
      rw [Nat.sub_mul]; omega
    have hdU : q ∣ (f1.s * f2.r + f2.s * f1.kb - f1.s * f2.e) * U := by
      rw [← hsub]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hd2 f1.s) (Nat.dvd_mul_left_of_dvd hd1 f2.s)
    exact dvd_of_mul_pow2 hq hq2 hdU
  · simp only [hb1, ↓reduceIte] at heq1
    simp only [hb2, ↓reduceIte] at heq2
    have hcomb : f2.s * v1 + (f1.s * f2.kb) * U = f1.s * v2 + (f2.s * f1.kb) * U := by
      have hA : f2.s * (v1 + f1.s * X) = f2.s * (f1.kb * U) := congrArg (f2.s * ·) heq1
      have hB : f1.s * (v2 + f2.s * X) = f1.s * (f2.kb * U) := congrArg (f1.s * ·) heq2
      rw [Nat.mul_add] at hA hB
      have hX : f2.s * (f1.s * X) = f1.s * (f2.s * X) := by ac_rfl
      have h1 : f1.s * f2.kb * U = f1.s * (f2.kb * U) := Nat.mul_assoc _ _ _
      have h2 : f2.s * f1.kb * U = f2.s * (f1.kb * U) := Nat.mul_assoc _ _ _
      omega
    have hdU : q ∣ absDiff ((f1.s * f2.kb) * U) ((f2.s * f1.kb) * U) :=
      dvd_of_add_eq (Nat.dvd_mul_left_of_dvd hd1 f2.s) (Nat.dvd_mul_left_of_dvd hd2 f1.s) hcomb
    have habs : absDiff ((f1.s * f2.kb) * U) ((f2.s * f1.kb) * U) =
                absDiff (f1.s * f2.kb) (f2.s * f1.kb) * U := by
      unfold absDiff
      by_cases hge : f1.s * f2.kb ≥ f2.s * f1.kb
      · have hgeU : (f1.s * f2.kb) * U ≥ (f2.s * f1.kb) * U := Nat.mul_le_mul_right U hge
        simp only [hgeU, hge, ↓reduceIte, Nat.sub_mul]
      · have hltU : ¬ ((f1.s * f2.kb) * U ≥ (f2.s * f1.kb) * U) := by
          intro hgeU; have := Nat.le_of_mul_le_mul_right hgeU (Nat.one_le_pow k 2 (by omega)); omega
        simp only [hltU, hge, ↓reduceIte, Nat.sub_mul]
    rw [habs] at hdU
    exact dvd_of_mul_pow2 hq hq2 hdU

theorem exists_rp_for_pow2 {X k p : Nat} (hp : IsPrime p) (hp2 : p ≠ 2) :
    ∃ rp, rp < p ∧ (rp * 2 ^ k) % p = X % p := by
  have hcop : Nat.gcd (2 ^ k) p = 1 := by
    have h2p : Nat.gcd 2 p = 1 := by
      rw [Nat.gcd_comm]
      exact prime_not_dvd_imp_gcd_one hp (fun hd => hp2 (by have := Nat.le_of_dvd (by omega) hd; have := hp.1; omega))
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; exact coprime_mul_left ih h2p
  have ⟨invU, _, _, hinv⟩ := mod_inv_exists hp.1 hcop
  refine ⟨(X * invU) % p, Nat.mod_lt _ (by have := hp.1; omega), ?_⟩
  calc ((X * invU) % p * 2 ^ k) % p
      = (X * invU * 2 ^ k) % p := by rw [Nat.mod_mul_mod]
    _ = (X * (2 ^ k * invU)) % p := by ac_rfl
    _ = ((X % p) * ((2 ^ k * invU) % p)) % p := by rw [Nat.mul_mod]
    _ = ((X % p) * 1) % p := by rw [hinv]
    _ = X % p := by rw [Nat.mul_one, Nat.mod_mod]

theorem thm_symNotDivP_sound {u X k p rp : Nat} {f : SymForm}
    (hp : IsPrime p) (hp2 : p ≠ 2)
    (hrp : (rp * 2 ^ k) % p = X % p)
    (hv : SymValid u X (2 ^ k) f)
    (hnd : symNotDivP f p rp = true) :
    ¬ p ∣ symVal X (2 ^ k) f := by
  intro hd
  let U := 2 ^ k
  have hheq := hv.heq
  unfold symNotDivP at hnd
  cases hb : f.isB
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hheq hnd
    have hne : (f.s * rp + f.r) % p ≠ f.e % p := by simpa [bne_iff_ne] using hnd
    have hmod : ((f.s * rp + f.r) * U) % p = (f.e * U) % p := by
      have h1 : (symVal X U f + f.e * U) % p = (f.s * X + f.r * U) % p := congrArg (· % p) hheq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod] at h1
      rw [h1, Nat.add_mul, Nat.add_mod, Nat.add_mod (f.s * X)]
      have hX : (f.s * X) % p = (f.s * rp * U) % p := by
        calc (f.s * X) % p = ((f.s % p) * (X % p)) % p := by rw [Nat.mul_mod]
          _ = ((f.s % p) * ((rp * U) % p)) % p := by rw [← hrp]
          _ = (f.s * (rp * U)) % p := by rw [← Nat.mul_mod]
          _ = (f.s * rp * U) % p := by rw [Nat.mul_assoc]
      rw [hX]
    -- Cancel U = 2^k mod p
    have hdU : p ∣ absDiff (f.s * rp + f.r) f.e * U := by
      have hdif : p ∣ absDiff ((f.s * rp + f.r) * U) (f.e * U) := by
        unfold absDiff
        by_cases hge : (f.s * rp + f.r) * U ≥ f.e * U
        · simp only [hge, ↓reduceIte]
          have hdiv1 := Nat.div_add_mod ((f.s * rp + f.r) * U) p
          have hdiv2 := Nat.div_add_mod (f.e * U) p
          refine ⟨((f.s * rp + f.r) * U) / p - (f.e * U) / p, ?_⟩
          rw [Nat.mul_sub]; omega
        · simp only [hge, ↓reduceIte]
          have hdiv1 := Nat.div_add_mod ((f.s * rp + f.r) * U) p
          have hdiv2 := Nat.div_add_mod (f.e * U) p
          refine ⟨(f.e * U) / p - ((f.s * rp + f.r) * U) / p, ?_⟩
          rw [Nat.mul_sub]; omega
      have habs : absDiff ((f.s * rp + f.r) * U) (f.e * U) = absDiff (f.s * rp + f.r) f.e * U := by
        unfold absDiff
        by_cases hge : f.s * rp + f.r ≥ f.e
        · have hgeU := Nat.mul_le_mul_right U hge
          simp only [hgeU, hge, ↓reduceIte, Nat.sub_mul]
        · have hltU : ¬ ((f.s * rp + f.r) * U ≥ f.e * U) := by
            intro hgeU; have := Nat.le_of_mul_le_mul_right hgeU (Nat.one_le_pow k 2 (by omega)); omega
          simp only [hltU, hge, ↓reduceIte, Nat.sub_mul]
      rw [← habs]; exact hdif
    have hda : p ∣ absDiff (f.s * rp + f.r) f.e := dvd_of_mul_pow2 hp hp2 hdU
    unfold absDiff at hda
    rcases hda with ⟨m, hm⟩
    by_cases hge : f.s * rp + f.r ≥ f.e
    · simp only [hge, ↓reduceIte] at hm
      have heq : f.s * rp + f.r = f.e + p * m := by omega
      rw [heq, Nat.add_mul_mod_self_left] at hne; exact hne rfl
    · simp only [hge, ↓reduceIte] at hm
      have heq : f.e = f.s * rp + f.r + p * m := by omega
      rw [heq, Nat.add_mul_mod_self_left] at hne; exact hne rfl
  · simp only [hb, ↓reduceIte] at hheq hnd
    have hne : (f.s * rp) % p ≠ f.kb % p := by simpa [bne_iff_ne] using hnd
    have hmod : (f.s * rp * U) % p = (f.kb * U) % p := by
      have h1 : (symVal X U f + f.s * X) % p = (f.kb * U) % p := congrArg (· % p) hheq
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod] at h1
      rw [← h1]
      calc (f.s * rp * U) % p = (f.s * (rp * U)) % p := by rw [Nat.mul_assoc]
        _ = ((f.s % p) * ((rp * U) % p)) % p := by rw [Nat.mul_mod]
        _ = ((f.s % p) * (X % p)) % p := by rw [hrp]
        _ = (f.s * X) % p := by rw [← Nat.mul_mod]
    have hdU : p ∣ absDiff (f.s * rp) f.kb * U := by
      have hdif : p ∣ absDiff (f.s * rp * U) (f.kb * U) := by
        unfold absDiff
        by_cases hge : f.s * rp * U ≥ f.kb * U
        · simp only [hge, ↓reduceIte]
          have hdiv1 := Nat.div_add_mod (f.s * rp * U) p
          have hdiv2 := Nat.div_add_mod (f.kb * U) p
          refine ⟨(f.s * rp * U) / p - (f.kb * U) / p, ?_⟩
          rw [Nat.mul_sub]; omega
        · simp only [hge, ↓reduceIte]
          have hdiv1 := Nat.div_add_mod (f.s * rp * U) p
          have hdiv2 := Nat.div_add_mod (f.kb * U) p
          refine ⟨(f.kb * U) / p - (f.s * rp * U) / p, ?_⟩
          rw [Nat.mul_sub]; omega
      have habs : absDiff (f.s * rp * U) (f.kb * U) = absDiff (f.s * rp) f.kb * U := by
        unfold absDiff
        by_cases hge : f.s * rp ≥ f.kb
        · have hgeU := Nat.mul_le_mul_right U hge
          simp only [hgeU, hge, ↓reduceIte, Nat.sub_mul]
        · have hltU : ¬ (f.s * rp * U ≥ f.kb * U) := by
            intro hgeU; have := Nat.le_of_mul_le_mul_right hgeU (Nat.one_le_pow k 2 (by omega)); omega
          simp only [hltU, hge, ↓reduceIte, Nat.sub_mul]
      rw [← habs]; exact hdif
    have hda : p ∣ absDiff (f.s * rp) f.kb := dvd_of_mul_pow2 hp hp2 hdU
    unfold absDiff at hda
    rcases hda with ⟨m, hm⟩
    by_cases hge : f.s * rp ≥ f.kb
    · simp only [hge, ↓reduceIte] at hm
      have heq : f.s * rp = f.kb + p * m := by omega
      rw [heq, Nat.add_mul_mod_self_left] at hne; exact hne rfl
    · simp only [hge, ↓reduceIte] at hm
      have heq : f.kb = f.s * rp + p * m := by omega
      rw [heq, Nat.add_mul_mod_self_left] at hne; exact hne rfl

-- Fast factored soundness for mask3, mask5, mask7 (at most 4*7*7 = 196 cases, <10ms)
def mask3Core (s t : Nat) : Nat :=
  if s == 3 then
    if t == 0 then 0 else 7
  else
    let bad := if s == 1 then t else (2 * t) % 3
    7 - (if bad == 0 then 1 else if bad == 1 then 2 else 4)

def mask5Core (s t : Nat) : Nat :=
  let inv := if s == 1 then 1 else if s == 2 then 3 else 2
  31 - (1 <<< ((t * inv) % 5))

def mask7Core (s t : Nat) : Nat :=
  let inv := if s == 1 then 1 else if s == 2 then 4 else 5
  127 - (1 <<< ((t * inv) % 7))

theorem mask3Core_sound : ∀ (s : Fin 4) (t rp : Fin 3),
    1 ≤ s.val → ((mask3Core s.val t.val &&& (1 <<< rp.val)) != 0) = true →
    (s.val * rp.val) % 3 ≠ t.val := by decide

theorem mask5Core_sound : ∀ (s : Fin 4) (t rp : Fin 5),
    1 ≤ s.val → ((mask5Core s.val t.val &&& (1 <<< rp.val)) != 0) = true →
    (s.val * rp.val) % 5 ≠ t.val := by decide

theorem mask7Core_sound : ∀ (s : Fin 4) (t rp : Fin 7),
    1 ≤ s.val → ((mask7Core s.val t.val &&& (1 <<< rp.val)) != 0) = true →
    (s.val * rp.val) % 7 ≠ t.val := by decide

theorem symNotDivP_of_ne_t (f : SymForm) (p rp : Nat) (hp : 1 ≤ p)
    (hne : (f.s * rp) % p ≠ (if f.isB then f.kb else f.e + p - f.r % p) % p) :
    symNotDivP f p rp = true := by
  unfold symNotDivP
  cases hB : f.isB with
  | true =>
    simp only [hB, ↓reduceIte] at hne ⊢
    exact bne_iff_ne.mpr hne
  | false =>
    simp only [hB, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    apply bne_iff_ne.mpr
    intro heq
    apply hne
    have h1 : (f.s * rp + f.r) % p = ((f.s * rp) % p + f.r % p) % p := Nat.add_mod _ _ _
    have hlt1 : (f.s * rp) % p < p := Nat.mod_lt _ (by omega)
    have hlt2 : f.r % p < p := Nat.mod_lt _ (by omega)
    have hlt3 : f.e % p < p := Nat.mod_lt _ (by omega)
    have hdiv_e := Nat.div_add_mod f.e p
    have hsub : (f.e + p - f.r % p) % p = (f.e % p + p - f.r % p) % p := by
      have : f.e + p - f.r % p = p * (f.e / p) + (f.e % p + p - f.r % p) := by omega
      rw [this, Nat.mul_add_mod]
    rw [hsub]
    rw [h1] at heq
    have hcase : (f.s * rp) % p + f.r % p < p ∨ p ≤ (f.s * rp) % p + f.r % p := by omega
    rcases hcase with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at heq
      have : f.e % p + p - f.r % p = p + (f.s * rp) % p := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]
    · have hmod2 : ((f.s * rp) % p + f.r % p) % p = (f.s * rp) % p + f.r % p - p := by
        have hlt2p : (f.s * rp) % p + f.r % p - p < p := by omega
        conv => lhs; rw [show (f.s * rp) % p + f.r % p = p + ((f.s * rp) % p + f.r % p - p) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2p]
      rw [hmod2] at heq
      have : f.e % p + p - f.r % p = (f.s * rp) % p := by omega
      rw [this, Nat.mod_eq_of_lt hlt1]

theorem mask3_eq_core (f : SymForm) :
    mask3 f = mask3Core f.s ((if f.isB then f.kb else f.e + 3 - f.r % 3) % 3) := by
  unfold mask3 mask3Core
  by_cases hs : (f.s == 3) = true
  · simp only [hs, ↓reduceIte]
    cases hB : f.isB with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hiff : (f.r % 3 == f.e % 3) = (((f.e + 3 - f.r % 3) % 3) == 0) := by
        have h1 : f.r % 3 < 3 := Nat.mod_lt _ (by omega)
        have h2 : f.e % 3 < 3 := Nat.mod_lt _ (by omega)
        have hdiv := Nat.div_add_mod f.e 3
        have hsub : (f.e + 3 - f.r % 3) % 3 = (f.e % 3 + 3 - f.r % 3) % 3 := by
          have : f.e + 3 - f.r % 3 = 3 * (f.e / 3) + (f.e % 3 + 3 - f.r % 3) := by omega
          rw [this, Nat.mul_add_mod]
        rw [hsub]
        cases hre : (f.r % 3 == f.e % 3) with
        | true =>
          have heq := beq_iff_eq.mp hre
          have : f.e % 3 + 3 - f.r % 3 = 3 := by omega
          rw [this]; decide
        | false =>
          have hne : f.r % 3 ≠ f.e % 3 := fun h => by rw [beq_iff_eq.mpr h] at hre; exact Bool.noConfusion hre
          symm; apply beq_false_of_ne; omega
      rw [hiff]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]

theorem thm_mask3_sound {f : SymForm} {rp : Nat} (hs1 : 1 ≤ f.s) (hs3 : f.s ≤ 3) (hrp : rp < 3)
    (hbit : ((mask3 f &&& (1 <<< rp)) != 0) = true) : symNotDivP f 3 rp = true := by
  rw [mask3_eq_core] at hbit
  let t := (if f.isB then f.kb else f.e + 3 - f.r % 3) % 3
  have hne := mask3Core_sound ⟨f.s, by omega⟩ ⟨t, Nat.mod_lt _ (by omega)⟩ ⟨rp, hrp⟩ hs1 hbit
  exact symNotDivP_of_ne_t f 3 rp (by omega) hne

theorem thm_mask5_sound {f : SymForm} {rp : Nat} (hs1 : 1 ≤ f.s) (hs3 : f.s ≤ 3) (hrp : rp < 5)
    (hbit : ((mask5 f &&& (1 <<< rp)) != 0) = true) : symNotDivP f 5 rp = true := by
  let t := (if f.isB then f.kb else f.e + 5 - f.r % 5) % 5
  have hne := mask5Core_sound ⟨f.s, by omega⟩ ⟨t, Nat.mod_lt _ (by omega)⟩ ⟨rp, hrp⟩ hs1 hbit
  exact symNotDivP_of_ne_t f 5 rp (by omega) hne

theorem thm_mask7_sound {f : SymForm} {rp : Nat} (hs1 : 1 ≤ f.s) (hs3 : f.s ≤ 3) (hrp : rp < 7)
    (hbit : ((mask7 f &&& (1 <<< rp)) != 0) = true) : symNotDivP f 7 rp = true := by
  let t := (if f.isB then f.kb else f.e + 7 - f.r % 7) % 7
  have hne := mask7Core_sound ⟨f.s, by omega⟩ ⟨t, Nat.mod_lt _ (by omega)⟩ ⟨rp, hrp⟩ hs1 hbit
  exact symNotDivP_of_ne_t f 7 rp (by omega) hne

-- Bitwise helpers for mask accumulation
theorem bit_set_of_ne_zero {m b : Nat} (h : ((m &&& (1 <<< b)) != 0) = true) : m.testBit b = true := by
  have hne : m &&& (1 <<< b) ≠ 0 := by simpa [bne_iff_ne] using h
  cases ht : m.testBit b
  · exfalso; apply hne
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hib : i = b
    · subst hib; rw [ht]; simp
    · have : (b ≤ i && Nat.testBit 1 (i - b)) = false := by
        by_cases hle : b ≤ i
        · have hpos : i - b ≠ 0 := by omega
          have : Nat.testBit 1 (i - b) = false := by
            cases hsub : i - b with
            | zero => omega
            | succ n =>
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have h2p : 2 ≤ 2 ^ (n + 1) := by
                have := Nat.one_le_pow n 2 (by omega)
                rw [Nat.pow_succ]; omega
              rw [Nat.div_eq_of_lt (by omega)]; rfl
          simp [hle, this]
        · simp [hle]
      simp [this]
  · rfl

theorem bit_ne_zero_of_testBit {m b : Nat} (h : m.testBit b = true) : ((m &&& (1 <<< b)) != 0) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro h0
  have hb := congrArg (fun x => x.testBit b) h0
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit, h] at hb
  simp at hb

theorem testBit_7 {r : Nat} (hr : r < 3) : Nat.testBit 7 r = true := by
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem testBit_31 {r : Nat} (hr : r < 5) : Nat.testBit 31 r = true := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem testBit_127 {r : Nat} (hr : r < 7) : Nat.testBit 127 r = true := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem nthOpt_mem {α : Type} : ∀ (xs : List α) (n : Nat) (x : α), nthOpt xs n = some x → x ∈ xs
  | [], _, _, h => by simp [nthOpt] at h
  | y :: _, 0, x, h => by simp [nthOpt] at h; subst h; exact List.Mem.head _
  | y :: xs, n + 1, x, h => List.Mem.tail y (nthOpt_mem xs n x h)

theorem evalPool_sound {fam L_lo L_hi t_lo t_hi D S margin_D e2 e3 M T : Nat} :
    ∀ (pool : List Nat) (fs : List (SymForm × Nat × Nat)),
      evalPool fam L_lo L_hi t_lo t_hi D S margin_D e2 e3 M T pool = some fs →
      ∀ f m3 mp, (f, m3, mp) ∈ fs →
        (∃ w, evalSymW L_lo L_hi t_lo t_hi D S margin_D e2 e3 M T w = some f) ∧
        m3 = mask3 f ∧
        mp = (if fam = 1 then 0 else if fam = 2 then mask7 f else mask5 f)
  | [], fs, h => by
    simp [evalPool] at h; subst h; intro _ _ _ hm; cases hm
  | w :: ws, fs, h => by
    unfold evalPool at h
    cases hew : evalSymW L_lo L_hi t_lo t_hi D S margin_D e2 e3 M T w with
    | none => rw [hew] at h; simp at h
    | some f0 =>
      rw [hew] at h
      cases hep : evalPool fam L_lo L_hi t_lo t_hi D S margin_D e2 e3 M T ws with
      | none => rw [hep] at h; simp at h
      | some rest =>
        rw [hep] at h; simp at h; subst h
        intro f m3 mp hm
        cases hm with
        | head => exact ⟨⟨w, hew⟩, rfl, rfl⟩
        | tail _ hm' => exact evalPool_sound ws rest hep f m3 mp hm'

theorem symPairOk_contra {fam u q1 q2 q3 X k : Nat} {f1 f2 : SymForm}
    (hspec : FamilySpec fam u q1 q2 q3)
    (hv1 : SymValid u X (2 ^ k) f1) (hv2 : SymValid u X (2 ^ k) f2)
    (hok : symPairOk fam f1 f2 = true) :
    ∀ p, IsPrime p → IsFreePrime fam q1 q2 q3 p → p ∣ symVal X (2 ^ k) f1 → p ∣ symVal X (2 ^ k) f2 → False := by
  intro p hp hfree hd1 hd2
  unfold symPairOk at hok
  have ⟨_, hsm⟩ := Bool.and_eq_true_iff.mp hok
  have hp2 : p ≠ 2 := by
    rcases hspec.hfam with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, _, h2, h3⟩ | ⟨rfl, _, _, h3⟩ | ⟨rfl, _, _, h3⟩
    · unfold IsFreePrime at hfree; simp at hfree; rcases hfree with rfl | rfl | rfl <;> omega
    · unfold IsFreePrime at hfree; simp at hfree; rcases hfree with rfl | rfl <;> omega
    · unfold IsFreePrime at hfree; simp at hfree; subst hfree; omega
    · unfold IsFreePrime at hfree; simp at hfree; subst hfree; omega
  have hdet := thm_symDet_dvd hp hp2 hv1 hv2 hd1 hd2
  exact isForbidSmooth_no_free_prime hspec hp hfree hsm hdet

theorem checkTrisMask_sound (fs : List (SymForm × Nat × Nat)) (r1 : Nat) (hr1 : r1 < 3) :
    ∀ (tris : List Nat) (acc : Nat),
      checkTrisMask fs tris acc = true →
      acc.testBit r1 = false →
      ∃ f1 m1 p1 f2 m2 p2 f3 m3 p3,
        (f1, m1, p1) ∈ fs ∧ (f2, m2, p2) ∈ fs ∧ (f3, m3, p3) ∈ fs ∧
        symPairOk 1 f1 f2 = true ∧ symPairOk 1 f1 f3 = true ∧ symPairOk 1 f2 f3 = true ∧
        m1.testBit r1 = true ∧ m2.testBit r1 = true ∧ m3.testBit r1 = true
  | [], acc, hchk, hacc => by
    unfold checkTrisMask at hchk
    have heq : acc = 7 := beq_iff_eq.mp hchk
    rw [heq, testBit_7 hr1] at hacc; exact Bool.noConfusion hacc
  | iw :: rest, acc, hchk, hacc => by
    unfold checkTrisMask at hchk
    cases h1 : nthOpt fs (iw % 16) with
    | none => rw [h1] at hchk; simp at hchk
    | some x1 =>
      cases h2 : nthOpt fs ((iw / 16) % 16) with
      | none => rw [h1, h2] at hchk; simp at hchk
      | some x2 =>
        cases h3 : nthOpt fs ((iw / 256) % 16) with
        | none => rw [h1, h2, h3] at hchk; simp at hchk
        | some x3 =>
          rw [h1, h2, h3] at hchk
          rcases x1 with ⟨f1, m1, p1⟩
          rcases x2 with ⟨f2, m2, p2⟩
          rcases x3 with ⟨f3, m3, p3⟩
          simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨⟨h12, h13⟩, h23⟩, hrest⟩
          by_cases hcov : (m1 &&& m2 &&& m3).testBit r1 = true
          · rw [Nat.testBit_and, Nat.testBit_and] at hcov
            simp only [Bool.and_eq_true] at hcov
            exact ⟨f1, m1, p1, f2, m2, p2, f3, m3, p3,
              nthOpt_mem _ _ _ h1, nthOpt_mem _ _ _ h2, nthOpt_mem _ _ _ h3,
              h12, h13, h23, hcov.1.1, hcov.1.2, hcov.2⟩
          · have hcov_f : (m1 &&& m2 &&& m3).testBit r1 = false := by
              cases hb : (m1 &&& m2 &&& m3).testBit r1
              · rfl
              · exact False.elim (hcov hb)
            have hacc' : (acc ||| (m1 &&& m2 &&& m3)).testBit r1 = false := by
              rw [Nat.testBit_or, hacc, hcov_f]; rfl
            exact checkTrisMask_sound fs r1 hr1 rest (acc ||| (m1 &&& m2 &&& m3)) hrest hacc'

theorem checkEdgesMask_sound (fam fullP2 : Nat) (fs : List (SymForm × Nat × Nat))
    (r1 r2 : Nat) (hr1 : r1 < 3) (hfull : fullP2.testBit r2 = true) :
    ∀ (k ev a0 a1 a2 : Nat),
      checkEdgesMask fam fullP2 fs k ev a0 a1 a2 = true →
      (if r1 = 0 then a0.testBit r2 else if r1 = 1 then a1.testBit r2 else a2.testBit r2) = false →
      ∃ f1 m3_1 mp_1 f2 m3_2 mp_2,
        (f1, m3_1, mp_1) ∈ fs ∧ (f2, m3_2, mp_2) ∈ fs ∧
        symPairOk fam f1 f2 = true ∧
        m3_1.testBit r1 = true ∧ m3_2.testBit r1 = true ∧
        mp_1.testBit r2 = true ∧ mp_2.testBit r2 = true
  | 0, _, a0, a1, a2, hchk, hacc => by
    unfold checkEdgesMask at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨h0, h1⟩, h2⟩
    have : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp [h0, hfull] at hacc
    · simp [h1, hfull] at hacc
    · simp [h2, hfull] at hacc
  | k + 1, ev, a0, a1, a2, hchk, hacc => by
    unfold checkEdgesMask at hchk
    dsimp only [] at hchk
    cases h1 : nthOpt fs (ev % 256 % 16) with
    | none => rw [h1] at hchk; simp at hchk
    | some x1 =>
      cases h2 : nthOpt fs (ev % 256 / 16) with
      | none => rw [h1, h2] at hchk; simp at hchk
      | some x2 =>
        rw [h1, h2] at hchk
        dsimp only [] at hchk
        rcases x1 with ⟨f1, m3_1, mp_1⟩
        rcases x2 with ⟨f2, m3_2, mp_2⟩
        dsimp only [] at hchk
        split at hchk
        · rename_i hpair
          let e3 := m3_1 &&& m3_2
          let ep := mp_1 &&& mp_2
          by_cases hcov : e3.testBit r1 = true ∧ ep.testBit r2 = true
          · rw [Nat.testBit_and] at hcov
            have hm3 := Bool.and_eq_true_iff.mp hcov.1
            have hmp := Bool.and_eq_true_iff.mp (by rw [← Nat.testBit_and]; exact hcov.2)
            exact ⟨f1, m3_1, mp_1, f2, m3_2, mp_2,
              nthOpt_mem _ _ _ h1, nthOpt_mem _ _ _ h2, hpair, hm3.1, hm3.2, hmp.1, hmp.2⟩
          · have hacc' : (if r1 = 0 then (if (e3 &&& 1 != 0) = true then a0 ||| ep else a0).testBit r2
                          else if r1 = 1 then (if (e3 &&& 2 != 0) = true then a1 ||| ep else a1).testBit r2
                          else (if (e3 &&& 4 != 0) = true then a2 ||| ep else a2).testBit r2) = false := by
              have : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 := by omega
              rcases this with rfl | rfl | rfl
              · simp only [↓reduceIte] at hacc ⊢
                split
                · rename_i hb1
                  have he30 : e3.testBit 0 = true := bit_set_of_ne_zero hb1
                  have hep_f : ep.testBit r2 = false := by
                    cases hb : ep.testBit r2
                    · rfl
                    · exact False.elim (hcov ⟨he30, hb⟩)
                  rw [Nat.testBit_or, hacc, hep_f]; rfl
                · exact hacc
              · simp only [Nat.reduceEqDiff, ↓reduceIte] at hacc ⊢
                split
                · rename_i hb2
                  have he31 : e3.testBit 1 = true := bit_set_of_ne_zero hb2
                  have hep_f : ep.testBit r2 = false := by
                    cases hb : ep.testBit r2
                    · rfl
                    · exact False.elim (hcov ⟨he31, hb⟩)
                  rw [Nat.testBit_or, hacc, hep_f]; rfl
                · exact hacc
              · simp only [Nat.reduceEqDiff, ↓reduceIte] at hacc ⊢
                split
                · rename_i hb4
                  have he32 : e3.testBit 2 = true := bit_set_of_ne_zero hb4
                  have hep_f : ep.testBit r2 = false := by
                    cases hb : ep.testBit r2
                    · rfl
                    · exact False.elim (hcov ⟨he32, hb⟩)
                  rw [Nat.testBit_or, hacc, hep_f]; rfl
                · exact hacc
            exact checkEdgesMask_sound fam fullP2 fs r1 r2 hr1 hfull k (ev / 256) _ _ _ hchk hacc'
        · exact Bool.noConfusion hchk

-- Helper for U = 2^k in H(u)
theorem pow2_in_H {u : Nat} {g : Nat → Bool} (h2H : InH u g 2) : ∀ k, InH u g (2 ^ k)
  | 0 => H_one
  | k + 1 => by rw [Nat.pow_succ]; exact H_mul (pow2_in_H h2H k) h2H

-- Helper for d -> d + 1 lift of T_full mod (U * M) -> mod (U' * M_nxt)
theorem sym_d_lift_exists {P x1 U' cur_M nxt_M T T_full : Nat}
    (hP2 : 2 ≤ P) (hU'pos : 1 ≤ U') (hMpos : 1 ≤ cur_M) (hdvd : 2 * cur_M ∣ nxt_M)
    (hcop : Nat.gcd P (U' * nxt_M) = 1)
    (hTf_div : T_full / (2 * U') = T)
    (hTf_mod : (T_full * P + x1) % (2 * U' * cur_M) = 0) :
    ∃ j, j < nxt_M / (2 * cur_M) ∧
      ∃ T_full',
        T_full' % U' = (T_full % (2 * U')) % U' ∧
        T_full' / U' = (2 * T + (T_full % (2 * U')) / U') + j * (2 * cur_M) ∧
        (T_full' * P + x1) % (U' * nxt_M) = 0 := by
  have h2U'M_eq : 2 * U' * cur_M = U' * (2 * cur_M) := by ac_rfl
  rw [h2U'M_eq] at hTf_mod
  have hM1 : 1 ≤ U' * (2 * cur_M) := Nat.mul_pos hU'pos (by omega)
  have hdvdU : U' * (2 * cur_M) ∣ U' * nxt_M := Nat.mul_dvd_mul_left U' hdvd
  have ⟨j, hj_lt, hTj⟩ := mod_lift_exists hM1 hdvdU hP2 hcop hTf_mod
  have hdiv_eq : (U' * nxt_M) / (U' * (2 * cur_M)) = nxt_M / (2 * cur_M) :=
    Nat.mul_div_mul_left nxt_M (2 * cur_M) (by omega)
  rw [hdiv_eq] at hj_lt
  let T_full' := T_full + j * (U' * (2 * cur_M))
  refine ⟨j, hj_lt, T_full', ?_, ?_, hTj⟩
  · -- T_full' % U' = (T_full % (2 * U')) % U'
    have h1 : j * (U' * (2 * cur_M)) = U' * (j * (2 * cur_M)) := by ac_rfl
    dsimp only [T_full']
    rw [h1, Nat.add_mul_mod_self_left]
    exact (Nat.mod_mod_of_dvd T_full ⟨2, Nat.mul_comm 2 U'⟩).symm
  · -- T_full' / U' = 2 * T + b + j * (2 * cur_M)
    have h1 : j * (U' * (2 * cur_M)) = (j * (2 * cur_M)) * U' := by ac_rfl
    dsimp only [T_full']
    rw [h1, Nat.add_mul_div_right _ _ (by omega)]
    have hdecomp : T_full = (2 * T) * U' + T_full % (2 * U') := by
      have := Nat.div_add_mod T_full (2 * U')
      rw [hTf_div] at this
      have h2 : 2 * U' * T = 2 * T * U' := by ac_rfl
      omega
    have hdiv2 : T_full / U' = 2 * T + (T_full % (2 * U')) / U' := by
      conv => lhs; rw [hdecomp]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
    omega

-- Main Symbolic Tree Soundness (pure structural mutual induction on STree!)
mutual
theorem thm_checkSTree_sound {fam u q1 q2 q3 P U_min k_top d_init : Nat} {g : Nat → Bool}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u)
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P) (h2H : InH u g 2) (hUmin : 1 ≤ U_min) :
    ∀ (sched : List (Nat × Nat)) (L_lo L_hi t_lo t_hi D T : Nat) (hasE : Bool) (e2 e3 : Nat) (t : STree),
      (∀ d M, (d, M) ∈ sched → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ d_init ≤ d ∧ d - d_init ≤ k_top ∧ U_min ≤ 2 ^ (k_top - (d - d_init))) →
      1 ≤ D → 2 ∣ D → U_min ∣ 4 * D →
      (match sched with
       | [] => False
       | (cur_d, cur_M) :: _ =>
         let U := 2 ^ (k_top - (cur_d - d_init))
         ∃ T_full,
           L_lo * (U * 2 ^ cur_d) ≤ ((u + P - 1) / P) * D ∧
           ((u + P - 1) / P) * D < L_hi * (U * 2 ^ cur_d) ∧
           t_lo * U ≤ (T_full % U) * D ∧
           (T_full % U) * D < t_hi * U ∧
           T_full / U = T ∧
           (T_full * P + ((u + P - 1) / P * P - u)) % (U * cur_M) = 0 ∧
           (hasE = true →
             e2 = (2 * (T_full % U) + (2 * ((u + P - 1) / P * P - u)) / P) / U ∧
             e3 = (3 * (T_full % U) + (3 * ((u + P - 1) / P * P - u)) / P) / U)) →
      checkSTree fam U_min sched L_lo L_hi t_lo t_hi D T hasE e2 e3 t = true → False
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv, _ => False.elim hinv
  | (cur_d, cur_M) :: rest, L_lo, L_hi, t_lo, t_hi, D, T, hasE, e2, e3, STree.LA payload, hsched, hDpos, hDeven_in, hDdiv, hinv, hchk => by
    unfold checkSTree at hchk
    dsimp only [] at hchk hinv
    rcases hinv with ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, hE⟩
    have ⟨hMH, _, _, _, hUge⟩ := hsched cur_d cur_M (List.Mem.head rest)
    split at hchk
    · exact Bool.noConfusion hchk
    · rename_i hne
      have hhasE : hasE = true := by cases hasE <;> simp_all
      have hfam0 : fam = 0 := by
        by_cases h0 : fam = 0
        · exact h0
        · have : (fam != 0) = true := by simp [h0]
          simp [this] at hne
      have ⟨he2, he3⟩ := hE hhasE
      subst he2; subst he3
      let k := k_top - (cur_d - d_init)
      let U := 2 ^ k
      let X := (u + P - 1) / P + T_full % U
      have hUH : InH u g U := pow2_in_H h2H k
      cases hw1 : evalSymW L_lo L_hi t_lo t_hi D (2 ^ cur_d) (4 * D / U_min) _ _ cur_M T (payload % 32768) with
      | none => rw [hw1] at hchk; simp at hchk
      | some f1 =>
        cases hw2 : evalSymW L_lo L_hi t_lo t_hi D (2 ^ cur_d) (4 * D / U_min) _ _ cur_M T (payload / 32768 % 32768) with
        | none => rw [hw1, hw2] at hchk; simp at hchk
        | some f2 =>
          cases hw3 : evalSymW L_lo L_hi t_lo t_hi D (2 ^ cur_d) (4 * D / U_min) _ _ cur_M T (payload / 32768 / 32768 % 32768) with
          | none => rw [hw1, hw2, hw3] at hchk; simp at hchk
          | some f3 =>
            cases hw4 : evalSymW L_lo L_hi t_lo t_hi D (2 ^ cur_d) (4 * D / U_min) _ _ cur_M T (payload / 32768 / 32768 / 32768 % 32768) with
            | none => rw [hw1, hw2, hw3, hw4] at hchk; simp at hchk
            | some f4 =>
              rw [hw1, hw2, hw3, hw4] at hchk
              simp only [Bool.and_eq_true] at hchk
              rcases hchk with ⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
              have hv1 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw1
              have hv2 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw2
              have hv3 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw3
              have hv4 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw4
              subst hfam0
              have hf1 := not_coprime_exists_free_prime hspec hu hv1.hnc rfl
              have hf2 := not_coprime_exists_free_prime hspec hu hv2.hnc rfl
              have hf3 := not_coprime_exists_free_prime hspec hu hv3.hnc rfl
              have hf4 := not_coprime_exists_free_prime hspec hu hv4.hnc rfl
              exact clique4_contra hspec rfl hf1 hf2 hf3 hf4
                (symPairOk_contra hspec hv1 hv2 h12) (symPairOk_contra hspec hv1 hv3 h13) (symPairOk_contra hspec hv1 hv4 h14)
                (symPairOk_contra hspec hv2 hv3 h23) (symPairOk_contra hspec hv2 hv4 h24) (symPairOk_contra hspec hv3 hv4 h34)
  | (cur_d, cur_M) :: rest, L_lo, L_hi, t_lo, t_hi, D, T, hasE, e2, e3, STree.LB pool tris, hsched, hDpos, hDeven_in, hDdiv, hinv, hchk => by
    unfold checkSTree at hchk
    dsimp only [] at hchk hinv
    rcases hinv with ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, hE⟩
    have ⟨hMH, _, _, _, hUge⟩ := hsched cur_d cur_M (List.Mem.head rest)
    split at hchk
    · exact Bool.noConfusion hchk
    · rename_i hne
      have hhasE : hasE = true := by cases hasE <;> simp_all
      have hfam1 : fam = 1 := by
        by_cases h1 : fam = 1
        · exact h1
        · have : (fam != 1) = true := by simp [h1]
          simp [this] at hne
      have ⟨he2, he3⟩ := hE hhasE
      subst he2; subst he3; subst hfam1
      let k := k_top - (cur_d - d_init)
      let U := 2 ^ k
      let X := (u + P - 1) / P + T_full % U
      have hUH : InH u g U := pow2_in_H h2H k
      cases hep : evalPool 1 L_lo L_hi t_lo t_hi D (2 ^ cur_d) (4 * D / U_min) _ _ cur_M T pool with
      | none => rw [hep] at hchk; simp at hchk
      | some fs =>
        rw [hep] at hchk
        have ⟨r1, hr1, hr1eq⟩ := exists_rp_for_pow2 (X := X) (k := k) prime_3' (by omega)
        have ⟨f1, m1, _, f2, m2, _, f3, m3, _, hm1, hm2, hm3, h12, h13, h23, hb1, hb2, hb3⟩ :=
          checkTrisMask_sound fs r1 hr1 tris 0 hchk (by simp)
        have ⟨⟨w1, hw1⟩, em1, _⟩ := evalPool_sound pool fs hep f1 m1 _ hm1
        have ⟨⟨w2, hw2⟩, em2, _⟩ := evalPool_sound pool fs hep f2 m2 _ hm2
        have ⟨⟨w3, hw3⟩, em3, _⟩ := evalPool_sound pool fs hep f3 m3 _ hm3
        have hv1 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw1
        have hv2 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw2
        have hv3 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw3
        have hnd1 : ¬ 3 ∣ symVal X U f1 := thm_symNotDivP_sound prime_3' (by omega) hr1eq hv1 (thm_mask3_sound hv1.hs1 hv1.hs3 hr1 (bit_ne_zero_of_testBit (em1 ▸ hb1)))
        have hnd2 : ¬ 3 ∣ symVal X U f2 := thm_symNotDivP_sound prime_3' (by omega) hr1eq hv2 (thm_mask3_sound hv2.hs1 hv2.hs3 hr1 (bit_ne_zero_of_testBit (em2 ▸ hb2)))
        have hnd3 : ¬ 3 ∣ symVal X U f3 := thm_symNotDivP_sound prime_3' (by omega) hr1eq hv3 (thm_mask3_sound hv3.hs1 hv3.hs3 hr1 (bit_ne_zero_of_testBit (em3 ▸ hb3)))
        have hnf1 : notDivFixed 1 (symVal X U f1) = true := by unfold notDivFixed; simp [bne_iff_ne]; intro h; exact hnd1 (Nat.dvd_of_mod_eq_zero h)
        have hnf2 : notDivFixed 1 (symVal X U f2) = true := by unfold notDivFixed; simp [bne_iff_ne]; intro h; exact hnd2 (Nat.dvd_of_mod_eq_zero h)
        have hnf3 : notDivFixed 1 (symVal X U f3) = true := by unfold notDivFixed; simp [bne_iff_ne]; intro h; exact hnd3 (Nat.dvd_of_mod_eq_zero h)
        have hf1 := not_coprime_exists_free_prime hspec hu hv1.hnc hnf1
        have hf2 := not_coprime_exists_free_prime hspec hu hv2.hnc hnf2
        have hf3 := not_coprime_exists_free_prime hspec hu hv3.hnc hnf3
        exact clique3_contra hspec rfl hf1 hf2 hf3
          (symPairOk_contra hspec hv1 hv2 h12) (symPairOk_contra hspec hv1 hv3 h13) (symPairOk_contra hspec hv2 hv3 h23)
  | (cur_d, cur_M) :: rest, L_lo, L_hi, t_lo, t_hi, D, T, hasE, e2, e3, STree.LCD pool ev ne, hsched, hDpos, hDeven_in, hDdiv, hinv, hchk => by
    unfold checkSTree at hchk
    dsimp only [] at hchk hinv
    rcases hinv with ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, hE⟩
    have ⟨hMH, _, _, _, hUge⟩ := hsched cur_d cur_M (List.Mem.head rest)
    split at hchk
    · exact Bool.noConfusion hchk
    · rename_i hne
      have hhasE : hasE = true := by cases hasE <;> simp_all
      have hfam23 : fam = 2 ∨ fam = 3 := by
        by_cases h2 : fam = 2
        · left; exact h2
        · by_cases h3 : fam = 3
          · right; exact h3
          · have b2 : (fam != 2) = true := by simp [h2]
            have b3 : (fam != 3) = true := by simp [h3]
            simp [b2, b3] at hne
      have ⟨he2, he3⟩ := hE hhasE
      subst he2; subst he3
      let k := k_top - (cur_d - d_init)
      let U := 2 ^ k
      let X := (u + P - 1) / P + T_full % U
      have hUH : InH u g U := pow2_in_H h2H k
      cases hep : evalPool fam L_lo L_hi t_lo t_hi D (2 ^ cur_d) (4 * D / U_min) _ _ cur_M T pool with
      | none => rw [hep] at hchk; simp at hchk
      | some fs =>
        rw [hep] at hchk
        have ⟨r1, hr1, hr1eq⟩ := exists_rp_for_pow2 (X := X) (k := k) prime_3' (by omega)
        rcases hfam23 with rfl | rfl
        · -- fam = 2 (p2 = 7, fullP2 = 127)
          simp only [beq_self_eq_true, ↓reduceIte] at hchk
          have ⟨r2, hr2, hr2eq⟩ := exists_rp_for_pow2 (X := X) (k := k) prime_7' (by omega)
          have ⟨f1, m3_1, mp_1, f2, m3_2, mp_2, hm1, hm2, h12, hb3_1, hb3_2, hbp_1, hbp_2⟩ :=
            checkEdgesMask_sound 2 127 fs r1 r2 hr1 (testBit_127 hr2) ne ev 0 0 0 hchk (by split <;> simp)
          have ⟨⟨w1, hw1⟩, em3_1, emp_1⟩ := evalPool_sound pool fs hep f1 m3_1 mp_1 hm1
          have ⟨⟨w2, hw2⟩, em3_2, emp_2⟩ := evalPool_sound pool fs hep f2 m3_2 mp_2 hm2
          simp only [Nat.reduceEqDiff, ↓reduceIte] at emp_1 emp_2
          have hv1 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw1
          have hv2 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw2
          have hnd3_1 : ¬ 3 ∣ symVal X U f1 := thm_symNotDivP_sound prime_3' (by omega) hr1eq hv1 (thm_mask3_sound hv1.hs1 hv1.hs3 hr1 (bit_ne_zero_of_testBit (em3_1 ▸ hb3_1)))
          have hnd3_2 : ¬ 3 ∣ symVal X U f2 := thm_symNotDivP_sound prime_3' (by omega) hr1eq hv2 (thm_mask3_sound hv2.hs1 hv2.hs3 hr1 (bit_ne_zero_of_testBit (em3_2 ▸ hb3_2)))
          have hnd7_1 : ¬ 7 ∣ symVal X U f1 := thm_symNotDivP_sound prime_7' (by omega) hr2eq hv1 (thm_mask7_sound hv1.hs1 hv1.hs3 hr2 (bit_ne_zero_of_testBit (emp_1 ▸ hbp_1)))
          have hnd7_2 : ¬ 7 ∣ symVal X U f2 := thm_symNotDivP_sound prime_7' (by omega) hr2eq hv2 (thm_mask7_sound hv2.hs1 hv2.hs3 hr2 (bit_ne_zero_of_testBit (emp_2 ▸ hbp_2)))
          have hnf1 : notDivFixed 2 (symVal X U f1) = true := by
            unfold notDivFixed; simp [Bool.and_eq_true, bne_iff_ne]
            exact ⟨fun h => hnd3_1 (Nat.dvd_of_mod_eq_zero h), fun h => hnd7_1 (Nat.dvd_of_mod_eq_zero h)⟩
          have hnf2 : notDivFixed 2 (symVal X U f2) = true := by
            unfold notDivFixed; simp [Bool.and_eq_true, bne_iff_ne]
            exact ⟨fun h => hnd3_2 (Nat.dvd_of_mod_eq_zero h), fun h => hnd7_2 (Nat.dvd_of_mod_eq_zero h)⟩
          exact clique2_contra hspec (Or.inl rfl)
            (not_coprime_exists_free_prime hspec hu hv1.hnc hnf1)
            (not_coprime_exists_free_prime hspec hu hv2.hnc hnf2)
            (symPairOk_contra hspec hv1 hv2 h12)
        · -- fam = 3 (p2 = 5, fullP2 = 31)
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hchk
          have ⟨r2, hr2, hr2eq⟩ := exists_rp_for_pow2 (X := X) (k := k) prime_5' (by omega)
          have ⟨f1, m3_1, mp_1, f2, m3_2, mp_2, hm1, hm2, h12, hb3_1, hb3_2, hbp_1, hbp_2⟩ :=
            checkEdgesMask_sound 3 31 fs r1 r2 hr1 (testBit_31 hr2) ne ev 0 0 0 hchk (by split <;> simp)
          have ⟨⟨w1, hw1⟩, em3_1, emp_1⟩ := evalPool_sound pool fs hep f1 m3_1 mp_1 hm1
          have ⟨⟨w2, hw2⟩, em3_2, emp_2⟩ := evalPool_sound pool fs hep f2 m3_2 mp_2 hm2
          simp only [Nat.reduceEqDiff, ↓reduceIte] at emp_1 emp_2
          have hv1 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw1
          have hv2 := thm_evalSymW_sound hg hP hmin hPprime hP11 hUH hMH hUmin hUge hDpos hDdiv hLlo hLhi htlo hthi hTfdiv hTfmod hw2
          have hnd3_1 : ¬ 3 ∣ symVal X U f1 := thm_symNotDivP_sound prime_3' (by omega) hr1eq hv1 (thm_mask3_sound hv1.hs1 hv1.hs3 hr1 (bit_ne_zero_of_testBit (em3_1 ▸ hb3_1)))
          have hnd3_2 : ¬ 3 ∣ symVal X U f2 := thm_symNotDivP_sound prime_3' (by omega) hr1eq hv2 (thm_mask3_sound hv2.hs1 hv2.hs3 hr1 (bit_ne_zero_of_testBit (em3_2 ▸ hb3_2)))
          have hnd5_1 : ¬ 5 ∣ symVal X U f1 := thm_symNotDivP_sound prime_5' (by omega) hr2eq hv1 (thm_mask5_sound hv1.hs1 hv1.hs3 hr2 (bit_ne_zero_of_testBit (emp_1 ▸ hbp_1)))
          have hnd5_2 : ¬ 5 ∣ symVal X U f2 := thm_symNotDivP_sound prime_5' (by omega) hr2eq hv2 (thm_mask5_sound hv2.hs1 hv2.hs3 hr2 (bit_ne_zero_of_testBit (emp_2 ▸ hbp_2)))
          have hnf1 : notDivFixed 3 (symVal X U f1) = true := by
            unfold notDivFixed; simp [Bool.and_eq_true, bne_iff_ne]
            exact ⟨fun h => hnd3_1 (Nat.dvd_of_mod_eq_zero h), fun h => hnd5_1 (Nat.dvd_of_mod_eq_zero h)⟩
          have hnf2 : notDivFixed 3 (symVal X U f2) = true := by
            unfold notDivFixed; simp [Bool.and_eq_true, bne_iff_ne]
            exact ⟨fun h => hnd3_2 (Nat.dvd_of_mod_eq_zero h), fun h => hnd5_2 (Nat.dvd_of_mod_eq_zero h)⟩
          exact clique2_contra hspec (Or.inr rfl)
            (not_coprime_exists_free_prime hspec hu hv1.hnc hnf1)
            (not_coprime_exists_free_prime hspec hu hv2.hnc hnf2)
            (symPairOk_contra hspec hv1 hv2 h12)
  | (cur_d, cur_M) :: rest, L_lo, L_hi, t_lo, t_hi, D, T, hasE, e2, e3, STree.SE c00 c01 c02 c10 c11 c12, hsched, hDpos, hDeven_in, hDdiv, hinv, hchk => by
    unfold checkSTree at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩
    dsimp only [] at hinv
    rcases hinv with ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, _⟩
    have ⟨_, _, _, _, hUge⟩ := hsched cur_d cur_M (List.Mem.head rest)
    let U := 2 ^ (k_top - (cur_d - d_init))
    let t_rem := T_full % U
    let x1 := (u + P - 1) / P * P - u
    have ⟨_, hx1_lt, _, _, _, _⟩ := thm_m1_basic hP hP11
    have hc2_le : (2 * x1) / P ≤ 1 := by
      have : (2 * x1) / P < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
    have hc3_le : (3 * x1) / P ≤ 2 := by
      have : (3 * x1) / P < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
    have ht_lt : t_rem < U := Nat.mod_lt _ (by omega)
    have he2_le : (2 * t_rem + (2 * x1) / P) / U ≤ 1 := by
      have : (2 * t_rem + (2 * x1) / P) / U < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
    have he3_le : (3 * t_rem + (3 * x1) / P) / U ≤ 2 := by
      have : (3 * t_rem + (3 * x1) / P) / U < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
    have hev := thm_eValid_true hUmin hUge hDpos htlo hthi hc2_le hc3_le
    let te2 := (2 * t_rem + (2 * x1) / P) / U
    let te3 := (3 * t_rem + (3 * x1) / P) / U
    have hcases2 : te2 = 0 ∨ te2 = 1 := by
      cases h : te2 with
      | zero => left; rfl
      | succ n => cases n with
        | zero => right; rfl
        | succ m => exfalso; have : te2 ≤ 1 := he2_le; rw [h] at this; omega
    have hcases3 : te3 = 0 ∨ te3 = 1 ∨ te3 = 2 := by
      cases h : te3 with
      | zero => left; rfl
      | succ n => cases n with
        | zero => right; left; rfl
        | succ m => cases m with
          | zero => right; right; rfl
          | succ r => exfalso; have : te3 ≤ 2 := he3_le; rw [h] at this; omega
    rcases hcases2 with hte2 | hte2 <;> rcases hcases3 with hte3 | hte3 | hte3
    · exact thm_checkOptE_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, cur_M) :: rest) L_lo L_hi t_lo t_hi D T 0 0 c00 hsched hDpos hDeven_in hDdiv ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, fun _ => ⟨hte2.symm, hte3.symm⟩⟩ (by dsimp only [te2, te3] at hte2 hte3; rw [hte2, hte3] at hev; exact hev) h00
    · exact thm_checkOptE_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, cur_M) :: rest) L_lo L_hi t_lo t_hi D T 0 1 c01 hsched hDpos hDeven_in hDdiv ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, fun _ => ⟨hte2.symm, hte3.symm⟩⟩ (by dsimp only [te2, te3] at hte2 hte3; rw [hte2, hte3] at hev; exact hev) h01
    · exact thm_checkOptE_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, cur_M) :: rest) L_lo L_hi t_lo t_hi D T 0 2 c02 hsched hDpos hDeven_in hDdiv ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, fun _ => ⟨hte2.symm, hte3.symm⟩⟩ (by dsimp only [te2, te3] at hte2 hte3; rw [hte2, hte3] at hev; exact hev) h02
    · exact thm_checkOptE_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, cur_M) :: rest) L_lo L_hi t_lo t_hi D T 1 0 c10 hsched hDpos hDeven_in hDdiv ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, fun _ => ⟨hte2.symm, hte3.symm⟩⟩ (by dsimp only [te2, te3] at hte2 hte3; rw [hte2, hte3] at hev; exact hev) h10
    · exact thm_checkOptE_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, cur_M) :: rest) L_lo L_hi t_lo t_hi D T 1 1 c11 hsched hDpos hDeven_in hDdiv ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, fun _ => ⟨hte2.symm, hte3.symm⟩⟩ (by dsimp only [te2, te3] at hte2 hte3; rw [hte2, hte3] at hev; exact hev) h11
    · exact thm_checkOptE_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, cur_M) :: rest) L_lo L_hi t_lo t_hi D T 1 2 c12 hsched hDpos hDeven_in hDdiv ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, fun _ => ⟨hte2.symm, hte3.symm⟩⟩ (by dsimp only [te2, te3] at hte2 hte3; rw [hte2, hte3] at hev; exact hev) h12
  | (cur_d, cur_M) :: rest, L_lo, L_hi, t_lo, t_hi, D, T, hasE, e2, e3, STree.SM cs, hsched, hDpos, hDeven_in, hDdiv, hinv, hchk => by
    unfold checkSTree at hchk
    cases rest with
    | nil => exact Bool.noConfusion hchk
    | cons nxt rest' =>
      rcases nxt with ⟨nxt_d, nxt_M⟩
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hchk
      rcases hchk with ⟨⟨⟨hd_eq, hM0⟩, hMdvd0⟩, hsm⟩
      dsimp only [] at hinv
      rcases hinv with ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, hE⟩
      subst nxt_d
      have hsched' : ∀ d M, (d, M) ∈ ((cur_d, nxt_M) :: rest') → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ d_init ≤ d ∧ d - d_init ≤ k_top ∧ U_min ≤ 2 ^ (k_top - (d - d_init)) :=
        fun d M hm => hsched d M (List.Mem.tail _ hm)
      have ⟨_, hcop_nxt, _, _, _⟩ := hsched' cur_d nxt_M (List.Mem.head rest')
      let U := 2 ^ (k_top - (cur_d - d_init))
      have hUpos : 1 ≤ U := Nat.one_le_pow _ 2 (by omega)
      have hcopU : Nat.gcd P U = 1 := by
        have hP2 : Nat.gcd P 2 = 1 := prime_not_dvd_imp_gcd_one hPprime (by intro hd; have := Nat.le_of_dvd (by omega) hd; omega)
        dsimp only [U]
        generalize k_top - (cur_d - d_init) = n
        induction n with
        | zero => simp
        | succ m ih => rw [Nat.pow_succ]; exact coprime_mul_right ih hP2
      have hcop_Unxt : Nat.gcd P (U * nxt_M) = 1 := coprime_mul_right hcopU hcop_nxt
      have hUM_pos : 1 ≤ U * cur_M := Nat.mul_pos hUpos (by omega)
      have hdvd_U : U * cur_M ∣ U * nxt_M := Nat.mul_dvd_mul_left U (Nat.dvd_of_mod_eq_zero hMdvd0)
      have ⟨j, hj_lt, hTj⟩ := mod_lift_exists hUM_pos hdvd_U (by omega) hcop_Unxt hTfmod
      have hdiv_eq : (U * nxt_M) / (U * cur_M) = nxt_M / cur_M := Nat.mul_div_mul_left nxt_M cur_M (by omega)
      rw [hdiv_eq] at hj_lt
      let T_full' := T_full + j * (U * cur_M)
      have hrem' : T_full' % U = T_full % U := by
        have h1 : j * (U * cur_M) = U * (j * cur_M) := by ac_rfl
        dsimp only [T_full']; rw [h1, Nat.add_mul_mod_self_left]
      have hdiv' : T_full' / U = T + j * cur_M := by
        have h1 : j * (U * cur_M) = (j * cur_M) * U := by ac_rfl
        dsimp only [T_full']; rw [h1, Nat.add_mul_div_right _ _ (by omega), hTfdiv]
      exact thm_checkSM_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, nxt_M) :: rest') L_lo L_hi t_lo t_hi D T hasE e2 e3 cur_M (nxt_M / cur_M) 0 cs hsched' hDpos hDeven_in hDdiv hsm j (by omega) (by omega)
        ⟨T_full', hLlo, hLhi, by rw [hrem']; exact htlo, by rw [hrem']; exact hthi, hdiv', hTj, by rw [hrem']; exact hE⟩
  | (cur_d, cur_M) :: rest, L_lo, L_hi, t_lo, t_hi, D, T, hasE, e2, e3, STree.SL c1 c2, hsched, hDpos, hDeven_in, hDdiv, hinv, hchk => by
    unfold checkSTree at hchk
    have ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hchk
    dsimp only [] at hinv
    rcases hinv with ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, hE⟩
    let U := 2 ^ (k_top - (cur_d - d_init))
    let m1 := (u + P - 1) / P
    change L_lo * (U * 2 ^ cur_d) ≤ m1 * D at hLlo
    change m1 * D < L_hi * (U * 2 ^ cur_d) at hLhi
    change t_lo * U ≤ (T_full % U) * D at htlo
    change (T_full % U) * D < t_hi * U at hthi
    have hD2pos : 1 ≤ D * 2 := by omega
    have hD2div : U_min ∣ 4 * (D * 2) := by
      have : 4 * (D * 2) = 4 * D * 2 := by ac_rfl
      rw [this]; exact Nat.dvd_mul_right_of_dvd hDdiv 2
    have htlo2 : (2 * t_lo) * U ≤ (T_full % U) * (D * 2) := by
      have h1 : (2 * t_lo) * U = 2 * (t_lo * U) := Nat.mul_assoc 2 t_lo U
      have h2 : (T_full % U) * (D * 2) = 2 * ((T_full % U) * D) := by ac_rfl
      omega
    have hthi2 : (T_full % U) * (D * 2) < (2 * t_hi) * U := by
      have h1 : (2 * t_hi) * U = 2 * (t_hi * U) := Nat.mul_assoc 2 t_hi U
      have h2 : (T_full % U) * (D * 2) = 2 * ((T_full % U) * D) := by ac_rfl
      omega
    by_cases hmid : m1 * (D * 2) < (L_lo + L_hi) * (U * 2 ^ cur_d)
    · have hLlo2 : (2 * L_lo) * (U * 2 ^ cur_d) ≤ m1 * (D * 2) := by
        have h1 : (2 * L_lo) * (U * 2 ^ cur_d) = 2 * (L_lo * (U * 2 ^ cur_d)) := Nat.mul_assoc _ _ _
        have h2 : m1 * (D * 2) = 2 * (m1 * D) := by ac_rfl
        omega
      exact thm_checkSTree_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, cur_M) :: rest) (2 * L_lo) (L_lo + L_hi) (2 * t_lo) (2 * t_hi) (D * 2) T hasE e2 e3 c1 hsched hD2pos ⟨D, Nat.mul_comm D 2⟩ hD2div ⟨T_full, hLlo2, hmid, htlo2, hthi2, hTfdiv, hTfmod, hE⟩ hc1
    · have hLhi2 : m1 * (D * 2) < (2 * L_hi) * (U * 2 ^ cur_d) := by
        have h1 : (2 * L_hi) * (U * 2 ^ cur_d) = 2 * (L_hi * (U * 2 ^ cur_d)) := Nat.mul_assoc _ _ _
        have h2 : m1 * (D * 2) = 2 * (m1 * D) := by ac_rfl
        omega
      exact thm_checkSTree_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, cur_M) :: rest) (L_lo + L_hi) (2 * L_hi) (2 * t_lo) (2 * t_hi) (D * 2) T hasE e2 e3 c2 hsched hD2pos ⟨D, Nat.mul_comm D 2⟩ hD2div ⟨T_full, Nat.le_of_not_lt hmid, hLhi2, htlo2, hthi2, hTfdiv, hTfmod, hE⟩ hc2
  | (cur_d, cur_M) :: rest, L_lo, L_hi, t_lo, t_hi, D, T, hasE, e2, e3, STree.STau c1 c2, hsched, hDpos, hDeven_in, hDdiv, hinv, hchk => by
    unfold checkSTree at hchk
    have ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hchk
    dsimp only [] at hinv
    rcases hinv with ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, hE⟩
    let U := 2 ^ (k_top - (cur_d - d_init))
    let m1 := (u + P - 1) / P
    change L_lo * (U * 2 ^ cur_d) ≤ m1 * D at hLlo
    change m1 * D < L_hi * (U * 2 ^ cur_d) at hLhi
    change t_lo * U ≤ (T_full % U) * D at htlo
    change (T_full % U) * D < t_hi * U at hthi
    have hD2pos : 1 ≤ D * 2 := by omega
    have hD2div : U_min ∣ 4 * (D * 2) := by
      have : 4 * (D * 2) = 4 * D * 2 := by ac_rfl
      rw [this]; exact Nat.dvd_mul_right_of_dvd hDdiv 2
    have hLlo2 : (2 * L_lo) * (U * 2 ^ cur_d) ≤ m1 * (D * 2) := by
      have h1 : (2 * L_lo) * (U * 2 ^ cur_d) = 2 * (L_lo * (U * 2 ^ cur_d)) := Nat.mul_assoc _ _ _
      have h2 : m1 * (D * 2) = 2 * (m1 * D) := by ac_rfl
      omega
    have hLhi2 : m1 * (D * 2) < (2 * L_hi) * (U * 2 ^ cur_d) := by
      have h1 : (2 * L_hi) * (U * 2 ^ cur_d) = 2 * (L_hi * (U * 2 ^ cur_d)) := Nat.mul_assoc _ _ _
      have h2 : m1 * (D * 2) = 2 * (m1 * D) := by ac_rfl
      omega
    by_cases hmid : (T_full % U) * (D * 2) < (t_lo + t_hi) * U
    · have htlo2 : (2 * t_lo) * U ≤ (T_full % U) * (D * 2) := by
        have h1 : (2 * t_lo) * U = 2 * (t_lo * U) := Nat.mul_assoc _ _ _
        have h2 : (T_full % U) * (D * 2) = 2 * ((T_full % U) * D) := by ac_rfl
        omega
      exact thm_checkOptTau_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, cur_M) :: rest) (2 * L_lo) (2 * L_hi) (2 * t_lo) (t_lo + t_hi) (D * 2) T hasE e2 e3 c1 hsched hD2pos ⟨D, Nat.mul_comm D 2⟩ hD2div ⟨T_full, hLlo2, hLhi2, htlo2, hmid, hTfdiv, hTfmod, hE⟩ hc1
    · have hthi2 : (T_full % U) * (D * 2) < (2 * t_hi) * U := by
        have h1 : (2 * t_hi) * U = 2 * (t_hi * U) := Nat.mul_assoc _ _ _
        have h2 : (T_full % U) * (D * 2) = 2 * ((T_full % U) * D) := by ac_rfl
        omega
      exact thm_checkOptTau_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d, cur_M) :: rest) (2 * L_lo) (2 * L_hi) (t_lo + t_hi) (2 * t_hi) (D * 2) T hasE e2 e3 c2 hsched hD2pos ⟨D, Nat.mul_comm D 2⟩ hD2div ⟨T_full, hLlo2, hLhi2, Nat.le_of_not_lt hmid, hthi2, hTfdiv, hTfmod, hE⟩ hc2
  | (cur_d, cur_M) :: rest, L_lo, L_hi, t_lo, t_hi, D, T, hasE, e2, e3, STree.LD cs0 cs1, hsched, hDpos, hDeven_in, hDdiv, hinv, hchk => by
    unfold checkSTree at hchk
    cases rest with
    | nil => exact Bool.noConfusion hchk
    | cons nxt rest' =>
      rcases nxt with ⟨nxt_d, nxt_M⟩
      dsimp only [] at hchk
      split at hchk
      · exact Bool.noConfusion hchk
      · rename_i hguard
        have hd_eq : nxt_d = cur_d + 1 := by
          by_cases h : nxt_d = cur_d + 1
          · exact h
          · exfalso; apply hguard; simp [bne_iff_ne, h]
        have hMpos : 1 ≤ cur_M := by
          by_cases h : cur_M = 0
          · exfalso; apply hguard; simp [h]
          · omega
        have hdvd : 2 * cur_M ∣ nxt_M := by
          have h0 : nxt_M % (2 * cur_M) = 0 := by
            by_cases h : nxt_M % (2 * cur_M) = 0
            · exact h
            · exfalso; apply hguard; simp [bne_iff_ne, h]
          exact Nat.dvd_of_mod_eq_zero h0
        have ⟨hc0, hc1⟩ := Bool.and_eq_true_iff.mp hchk
        dsimp only [] at hinv
        rcases hinv with ⟨T_full, hLlo, hLhi, htlo, hthi, hTfdiv, hTfmod, _⟩
        subst hd_eq
        have hsched' : ∀ d M, (d, M) ∈ ((cur_d + 1, nxt_M) :: rest') → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ d_init ≤ d ∧ d - d_init ≤ k_top ∧ U_min ≤ 2 ^ (k_top - (d - d_init)) :=
          fun d M hm => hsched d M (List.Mem.tail _ hm)
        have ⟨_, _, hdi_cur, _, _⟩ := hsched cur_d cur_M (List.Mem.head _)
        have ⟨_, hcop_nxt, _, hkd_nxt, _⟩ := hsched' (cur_d + 1) nxt_M (List.Mem.head rest')
        let k' := k_top - (cur_d + 1 - d_init)
        let U' := 2 ^ k'
        have hk_eq : k_top - (cur_d - d_init) = k' + 1 := by dsimp only [k']; omega
        have hU_eq : 2 ^ (k_top - (cur_d - d_init)) = 2 * U' := by
          rw [hk_eq, Nat.pow_succ, Nat.mul_comm]
        have hUS_eq : U' * 2 ^ (cur_d + 1) = 2 ^ (k_top - (cur_d - d_init)) * 2 ^ cur_d := by
          rw [hU_eq, Nat.pow_succ]; ac_rfl
        have hU'pos : 1 ≤ U' := Nat.one_le_pow k' 2 (by omega)
        have hcopU' : Nat.gcd P U' = 1 := by
          have hP2 : Nat.gcd P 2 = 1 := prime_not_dvd_imp_gcd_one hPprime (by intro hd; have := Nat.le_of_dvd (by omega) hd; omega)
          dsimp only [U', k']
          generalize k_top - (cur_d + 1 - d_init) = n
          induction n with
          | zero => simp
          | succ m ih => rw [Nat.pow_succ]; exact coprime_mul_right ih hP2
        have hcop_U'nxt : Nat.gcd P (U' * nxt_M) = 1 := coprime_mul_right hcopU' hcop_nxt
        rw [hU_eq] at hTfdiv hTfmod htlo hthi
        have ⟨j, hj_lt, T_full', hrem', hdiv', hmod'⟩ := sym_d_lift_exists (by omega) hU'pos hMpos hdvd hcop_U'nxt hTfdiv hTfmod
        have hD2pos : 1 ≤ D * 2 := by omega
        have hD2div : U_min ∣ 4 * (D * 2) := by
          have : 4 * (D * 2) = 4 * D * 2 := by ac_rfl
          rw [this]; exact Nat.dvd_mul_right_of_dvd hDdiv 2
        have hDeven : 2 * (D / 2) = D := Nat.mul_div_cancel' hDeven_in
        have hLlo2 : (2 * L_lo) * (U' * 2 ^ (cur_d + 1)) ≤ ((u + P - 1) / P) * (D * 2) := by
          rw [hUS_eq]
          have h1 : (2 * L_lo) * (2 ^ (k_top - (cur_d - d_init)) * 2 ^ cur_d) = 2 * (L_lo * (2 ^ (k_top - (cur_d - d_init)) * 2 ^ cur_d)) := Nat.mul_assoc _ _ _
          have h2 : ((u + P - 1) / P) * (D * 2) = 2 * (((u + P - 1) / P) * D) := by ac_rfl
          omega
        have hLhi2 : ((u + P - 1) / P) * (D * 2) < (2 * L_hi) * (U' * 2 ^ (cur_d + 1)) := by
          rw [hUS_eq]
          have h1 : (2 * L_hi) * (2 ^ (k_top - (cur_d - d_init)) * 2 ^ cur_d) = 2 * (L_hi * (2 ^ (k_top - (cur_d - d_init)) * 2 ^ cur_d)) := Nat.mul_assoc _ _ _
          have h2 : ((u + P - 1) / P) * (D * 2) = 2 * (((u + P - 1) / P) * D) := by ac_rfl
          omega
        let t_old := T_full % (2 * U')
        change t_lo * (2 * U') ≤ t_old * D at htlo
        change t_old * D < t_hi * (2 * U') at hthi
        change T_full' % U' = t_old % U' at hrem'
        have ht_old_lt : t_old < 2 * U' := Nat.mod_lt _ (by omega)
        by_cases hb : t_old < U'
        · have hb0 : t_old / U' = 0 := Nat.div_eq_of_lt hb
          have hrem0 : T_full' % U' = t_old := by rw [hrem']; exact Nat.mod_eq_of_lt hb
          have ha0_lt : t_lo < (if t_hi < D / 2 then t_hi else D / 2) := by
            have h1 : t_lo * (2 * U') ≤ t_old * D := htlo
            have h2 : t_old * D < U' * D := Nat.mul_lt_mul_of_pos_right hb (by omega)
            split
            · have : t_lo * (2 * U') < t_hi * (2 * U') := by omega
              exact Nat.lt_of_mul_lt_mul_right this
            · have : t_lo * (2 * U') < (D / 2) * (2 * U') := by
                have : (D / 2) * (2 * U') = U' * (2 * (D / 2)) := by ac_rfl
                rw [this, hDeven]; exact Nat.lt_of_le_of_lt h1 h2
              exact Nat.lt_of_mul_lt_mul_right this
          simp only [ha0_lt, ↓reduceIte] at hc0
          have ht2lo : (4 * t_lo) * U' ≤ (T_full' % U') * (D * 2) := by
            rw [hrem0]
            have h1 : (4 * t_lo) * U' = 2 * (t_lo * (2 * U')) := by ac_rfl
            have h2 : t_old * (D * 2) = 2 * (t_old * D) := by ac_rfl
            omega
          have ht2hi : (T_full' % U') * (D * 2) < (4 * (if t_hi < D / 2 then t_hi else D / 2)) * U' := by
            rw [hrem0]
            split
            · have h1 : (4 * t_hi) * U' = 2 * (t_hi * (2 * U')) := by ac_rfl
              have h2 : t_old * (D * 2) = 2 * (t_old * D) := by ac_rfl
              omega
            · have h1 : (4 * (D / 2)) * U' = 2 * (U' * (2 * (D / 2))) := by
                have : 4 * (D / 2) = 2 * (2 * (D / 2)) := by omega
                rw [this]; ac_rfl
              rw [h1, hDeven]
              have h2 : t_old * (D * 2) = 2 * (t_old * D) := by ac_rfl
              have h3 : t_old * D < U' * D := Nat.mul_lt_mul_of_pos_right hb (by omega)
              omega
          rw [hb0, Nat.add_zero] at hdiv'
          exact thm_checkSLD_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d + 1, nxt_M) :: rest') (2 * L_lo) (2 * L_hi) (4 * t_lo) (4 * (if t_hi < D / 2 then t_hi else D / 2)) (D * 2) (2 * T) (2 * cur_M) (nxt_M / (2 * cur_M)) 0 cs0 hsched' hD2pos ⟨D, Nat.mul_comm D 2⟩ hD2div hc0 j (by omega) (by omega)
            ⟨T_full', hLlo2, hLhi2, ht2lo, ht2hi, hdiv', hmod', fun h => Bool.noConfusion h⟩
        · have hb1 : t_old / U' = 1 := by
            have h1 : 1 ≤ t_old / U' := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            have h2 : t_old / U' < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
            omega
          have hrem1 : T_full' % U' = t_old - U' := by
            rw [hrem']
            have : t_old = (t_old - U') + U' := by omega
            conv => lhs; rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have ha1_lt : (if t_lo > D / 2 then t_lo else D / 2) < (if t_hi < D then t_hi else D) := by
            have h1 : U' * D ≤ t_old * D := Nat.mul_le_mul_right D (by omega)
            have h2 : t_old * D < t_hi * (2 * U') := hthi
            have h3 : t_lo * (2 * U') ≤ t_old * D := htlo
            have h4 : t_old * D < (2 * U') * D := Nat.mul_lt_mul_of_pos_right ht_old_lt (by omega)
            have hD2U : (D / 2) * (2 * U') = U' * D := by
              calc (D / 2) * (2 * U') = U' * (2 * (D / 2)) := by ac_rfl
                _ = U' * D := by rw [hDeven]
            have hDU : D * (2 * U') = (2 * U') * D := Nat.mul_comm D (2 * U')
            split <;> split
            · exact Nat.lt_of_mul_lt_mul_right (by omega : t_lo * (2 * U') < t_hi * (2 * U'))
            · exact Nat.lt_of_mul_lt_mul_right (by omega : t_lo * (2 * U') < D * (2 * U'))
            · exact Nat.lt_of_mul_lt_mul_right (by omega : (D / 2) * (2 * U') < t_hi * (2 * U'))
            · omega
          simp only [ha1_lt, ↓reduceIte] at hc1
          have ht2lo : (2 * (2 * (if t_lo > D / 2 then t_lo else D / 2) - D)) * U' ≤ (T_full' % U') * (D * 2) := by
            rw [hrem1]
            have hsub : (t_old - U') * (D * 2) = 2 * (t_old * D) - 2 * (U' * D) := by
              rw [Nat.sub_mul]
              have h1 : t_old * (D * 2) = 2 * (t_old * D) := by ac_rfl
              have h2 : U' * (D * 2) = 2 * (U' * D) := by ac_rfl
              rw [h1, h2]
            rw [hsub]
            split
            · rename_i hgt
              have h2a : D ≤ 2 * t_lo := by omega
              have h1 : 2 * (2 * t_lo - D) * U' = 2 * (t_lo * (2 * U')) - 2 * (U' * D) := by
                rw [Nat.mul_sub, Nat.sub_mul]
                have hA : 2 * (2 * t_lo) * U' = 2 * (t_lo * (2 * U')) := by ac_rfl
                have hB : 2 * D * U' = 2 * (U' * D) := by ac_rfl
                omega
              omega
            · have : 2 * (D / 2) - D = 0 := by omega
              rw [this]; simp
          have ht2hi : (T_full' % U') * (D * 2) < (2 * (2 * (if t_hi < D then t_hi else D) - D)) * U' := by
            rw [hrem1]
            have hsub : (t_old - U') * (D * 2) = 2 * (t_old * D) - 2 * (U' * D) := by
              rw [Nat.sub_mul]
              have h1 : t_old * (D * 2) = 2 * (t_old * D) := by ac_rfl
              have h2 : U' * (D * 2) = 2 * (U' * D) := by ac_rfl
              rw [h1, h2]
            rw [hsub]
            have h1 : U' * D ≤ t_old * D := Nat.mul_le_mul_right D (by omega)
            split
            · rename_i hltD
              have h2th : D ≤ 2 * t_hi := by
                have hD2U : (D / 2) * (2 * U') = U' * D := by
                  calc (D / 2) * (2 * U') = U' * (2 * (D / 2)) := by ac_rfl
                    _ = U' * D := by rw [hDeven]
                have : (D / 2) * (2 * U') < t_hi * (2 * U') := by omega
                have : D / 2 < t_hi := Nat.lt_of_mul_lt_mul_right this
                omega
              have hA : 2 * (2 * t_hi - D) * U' = 2 * (t_hi * (2 * U')) - 2 * (U' * D) := by
                rw [Nat.mul_sub, Nat.sub_mul]
                have hX : 2 * (2 * t_hi) * U' = 2 * (t_hi * (2 * U')) := by ac_rfl
                have hY : 2 * D * U' = 2 * (U' * D) := by ac_rfl
                omega
              omega
            · have hA : 2 * (2 * D - D) * U' = 2 * (U' * D) := by
                have : 2 * D - D = D := by omega
                rw [this]; ac_rfl
              have h4 : t_old * D < 2 * (U' * D) := by
                have := Nat.mul_lt_mul_of_pos_right ht_old_lt (by omega : 0 < D)
                have : 2 * U' * D = 2 * (U' * D) := Nat.mul_assoc 2 U' D
                omega
              omega
          rw [hb1] at hdiv'
          exact thm_checkSLD_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin ((cur_d + 1, nxt_M) :: rest') (2 * L_lo) (2 * L_hi) (2 * (2 * (if t_lo > D / 2 then t_lo else D / 2) - D)) (2 * (2 * (if t_hi < D then t_hi else D) - D)) (D * 2) (2 * T + 1) (2 * cur_M) (nxt_M / (2 * cur_M)) 0 cs1 hsched' hD2pos ⟨D, Nat.mul_comm D 2⟩ hD2div hc1 j (by omega) (by omega)
            ⟨T_full', hLlo2, hLhi2, ht2lo, ht2hi, hdiv', hmod', fun h => Bool.noConfusion h⟩

theorem thm_checkOptE_sound {fam u q1 q2 q3 P U_min k_top d_init : Nat} {g : Nat → Bool}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u)
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P) (h2H : InH u g 2) (hUmin : 1 ≤ U_min)
    (sched : List (Nat × Nat)) (L_lo L_hi t_lo t_hi D T ce2 ce3 : Nat) :
    ∀ (opt : Option STree),
      (∀ d M, (d, M) ∈ sched → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ d_init ≤ d ∧ d - d_init ≤ k_top ∧ U_min ≤ 2 ^ (k_top - (d - d_init))) →
      1 ≤ D → 2 ∣ D → U_min ∣ 4 * D →
      (match sched with
       | [] => False
       | (cur_d, cur_M) :: _ =>
         let U := 2 ^ (k_top - (cur_d - d_init))
         ∃ T_full,
           L_lo * (U * 2 ^ cur_d) ≤ ((u + P - 1) / P) * D ∧
           ((u + P - 1) / P) * D < L_hi * (U * 2 ^ cur_d) ∧
           t_lo * U ≤ (T_full % U) * D ∧
           (T_full % U) * D < t_hi * U ∧
           T_full / U = T ∧
           (T_full * P + ((u + P - 1) / P * P - u)) % (U * cur_M) = 0 ∧
           (true = true →
             ce2 = (2 * (T_full % U) + (2 * ((u + P - 1) / P * P - u)) / P) / U ∧
             ce3 = (3 * (T_full % U) + (3 * ((u + P - 1) / P * P - u)) / P) / U)) →
      eValid U_min t_lo t_hi D ce2 ce3 = true →
      checkOptE fam U_min sched L_lo L_hi t_lo t_hi D T ce2 ce3 opt = true → False
  | none, _, _, _, _, _, hev, hchk => by unfold checkOptE at hchk; rw [hev] at hchk; exact Bool.noConfusion hchk
  | some c, hsched, hDpos, hDeven, hDdiv, hinv, _, hchk =>
    thm_checkSTree_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin sched L_lo L_hi t_lo t_hi D T true ce2 ce3 c hsched hDpos hDeven hDdiv hinv hchk

theorem thm_checkOptTau_sound {fam u q1 q2 q3 P U_min k_top d_init : Nat} {g : Nat → Bool}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u)
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P) (h2H : InH u g 2) (hUmin : 1 ≤ U_min)
    (sched : List (Nat × Nat)) (L_lo L_hi t_lo t_hi D T : Nat) (hasE : Bool) (e2 e3 : Nat) :
    ∀ (opt : Option STree),
      (∀ d M, (d, M) ∈ sched → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ d_init ≤ d ∧ d - d_init ≤ k_top ∧ U_min ≤ 2 ^ (k_top - (d - d_init))) →
      1 ≤ D → 2 ∣ D → U_min ∣ 4 * D →
      (match sched with
       | [] => False
       | (cur_d, cur_M) :: _ =>
         let U := 2 ^ (k_top - (cur_d - d_init))
         ∃ T_full,
           L_lo * (U * 2 ^ cur_d) ≤ ((u + P - 1) / P) * D ∧
           ((u + P - 1) / P) * D < L_hi * (U * 2 ^ cur_d) ∧
           t_lo * U ≤ (T_full % U) * D ∧
           (T_full % U) * D < t_hi * U ∧
           T_full / U = T ∧
           (T_full * P + ((u + P - 1) / P * P - u)) % (U * cur_M) = 0 ∧
           (hasE = true →
             e2 = (2 * (T_full % U) + (2 * ((u + P - 1) / P * P - u)) / P) / U ∧
             e3 = (3 * (T_full % U) + (3 * ((u + P - 1) / P * P - u)) / P) / U)) →
      checkOptTau fam U_min sched L_lo L_hi t_lo t_hi D T hasE e2 e3 opt = true → False
  | none, hsched, hDpos, _, _, hinv, hchk => by
    unfold checkOptTau at hchk
    have ⟨hhasE, hnev⟩ := Bool.and_eq_true_iff.mp hchk
    cases sched with
    | nil => exact hinv
    | cons dm rest =>
      rcases dm with ⟨cur_d, cur_M⟩
      dsimp only [] at hinv
      rcases hinv with ⟨T_full, _, _, htlo, hthi, _, _, hE⟩
      have ⟨_, _, _, _, hUge⟩ := hsched cur_d cur_M (List.Mem.head rest)
      have ⟨he2, he3⟩ := hE hhasE
      have ⟨_, hx1_lt, _, _, _, _⟩ := thm_m1_basic hP hP11
      have hc2_le : (2 * ((u + P - 1) / P * P - u)) / P ≤ 1 := by
        have : (2 * ((u + P - 1) / P * P - u)) / P < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
      have hc3_le : (3 * ((u + P - 1) / P * P - u)) / P ≤ 2 := by
        have : (3 * ((u + P - 1) / P * P - u)) / P < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
      have hev := thm_eValid_true hUmin hUge hDpos htlo hthi hc2_le hc3_le
      rw [← he2, ← he3] at hev
      rw [hev] at hnev; exact Bool.noConfusion hnev
  | some c, hsched, hDpos, hDeven, hDdiv, hinv, hchk =>
    thm_checkSTree_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin sched L_lo L_hi t_lo t_hi D T hasE e2 e3 c hsched hDpos hDeven hDdiv hinv hchk

theorem thm_checkSM_sound {fam u q1 q2 q3 P U_min k_top d_init : Nat} {g : Nat → Bool}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u)
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P) (h2H : InH u g 2) (hUmin : 1 ≤ U_min)
    (sched : List (Nat × Nat)) (L_lo L_hi t_lo t_hi D T : Nat) (hasE : Bool) (e2 e3 cur_M : Nat) :
    ∀ (k j0 : Nat) (cs : List STree),
      (∀ d M, (d, M) ∈ sched → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ d_init ≤ d ∧ d - d_init ≤ k_top ∧ U_min ≤ 2 ^ (k_top - (d - d_init))) →
      1 ≤ D → 2 ∣ D → U_min ∣ 4 * D →
      checkSM fam U_min sched L_lo L_hi t_lo t_hi D T hasE e2 e3 cur_M k j0 cs = true →
      ∀ j, j0 ≤ j → j < j0 + k →
      (match sched with
       | [] => False
       | (cur_d, nxt_M) :: _ =>
         let U := 2 ^ (k_top - (cur_d - d_init))
         ∃ T_full,
           L_lo * (U * 2 ^ cur_d) ≤ ((u + P - 1) / P) * D ∧
           ((u + P - 1) / P) * D < L_hi * (U * 2 ^ cur_d) ∧
           t_lo * U ≤ (T_full % U) * D ∧
           (T_full % U) * D < t_hi * U ∧
           T_full / U = T + j * cur_M ∧
           (T_full * P + ((u + P - 1) / P * P - u)) % (U * nxt_M) = 0 ∧
           (hasE = true →
             e2 = (2 * (T_full % U) + (2 * ((u + P - 1) / P * P - u)) / P) / U ∧
             e3 = (3 * (T_full % U) + (3 * ((u + P - 1) / P * P - u)) / P) / U)) → False
  | 0, _, [], _, _, _, _, _, _, hge, hlt, _ => by omega
  | 0, _, _ :: _, _, _, _, _, hchk, _, _, _, _ => by simp [checkSM] at hchk
  | _ + 1, _, [], _, _, _, _, hchk, _, _, _, _ => by simp [checkSM] at hchk
  | k + 1, j0, c :: cs, hsched, hDpos, hDeven, hDdiv, hchk, j, hge, hlt, hinv => by
    unfold checkSM at hchk
    have ⟨hc, hcs⟩ := Bool.and_eq_true_iff.mp hchk
    by_cases heq : j = j0
    · subst heq
      exact thm_checkSTree_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin sched L_lo L_hi t_lo t_hi D (T + j * cur_M) hasE e2 e3 c hsched hDpos hDeven hDdiv hinv hc
    · exact thm_checkSM_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin sched L_lo L_hi t_lo t_hi D T hasE e2 e3 cur_M k (j0 + 1) cs hsched hDpos hDeven hDdiv hcs j (by omega) (by omega) hinv

theorem thm_checkSLD_sound {fam u q1 q2 q3 P U_min k_top d_init : Nat} {g : Nat → Bool}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u)
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P) (h2H : InH u g 2) (hUmin : 1 ≤ U_min)
    (sched : List (Nat × Nat)) (L_lo L_hi t2_lo t2_hi D2 Tbase stepM : Nat) :
    ∀ (k j0 : Nat) (cs : List STree),
      (∀ d M, (d, M) ∈ sched → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ d_init ≤ d ∧ d - d_init ≤ k_top ∧ U_min ≤ 2 ^ (k_top - (d - d_init))) →
      1 ≤ D2 → 2 ∣ D2 → U_min ∣ 4 * D2 →
      checkSLD fam U_min sched L_lo L_hi t2_lo t2_hi D2 Tbase stepM k j0 cs = true →
      ∀ j, j0 ≤ j → j < j0 + k →
      (match sched with
       | [] => False
       | (cur_d, nxt_M) :: _ =>
         let U := 2 ^ (k_top - (cur_d - d_init))
         ∃ T_full,
           L_lo * (U * 2 ^ cur_d) ≤ ((u + P - 1) / P) * D2 ∧
           ((u + P - 1) / P) * D2 < L_hi * (U * 2 ^ cur_d) ∧
           t2_lo * U ≤ (T_full % U) * D2 ∧
           (T_full % U) * D2 < t2_hi * U ∧
           T_full / U = Tbase + j * stepM ∧
           (T_full * P + ((u + P - 1) / P * P - u)) % (U * nxt_M) = 0 ∧
           (false = true →
             0 = (2 * (T_full % U) + (2 * ((u + P - 1) / P * P - u)) / P) / U ∧
             0 = (3 * (T_full % U) + (3 * ((u + P - 1) / P * P - u)) / P) / U)) → False
  | 0, _, [], _, _, _, _, _, _, hge, hlt, _ => by omega
  | 0, _, _ :: _, _, _, _, _, hchk, _, _, _, _ => by simp [checkSLD] at hchk
  | _ + 1, _, [], _, _, _, _, hchk, _, _, _, _ => by simp [checkSLD] at hchk
  | k + 1, j0, c :: cs, hsched, hDpos, hDeven, hDdiv, hchk, j, hge, hlt, hinv => by
    unfold checkSLD at hchk
    have ⟨hc, hcs⟩ := Bool.and_eq_true_iff.mp hchk
    by_cases heq : j = j0
    · subst heq
      exact thm_checkSTree_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin sched L_lo L_hi t2_lo t2_hi D2 (Tbase + j * stepM) false 0 0 c hsched hDpos hDeven hDdiv hinv hc
    · exact thm_checkSLD_sound hspec hu hg hP hmin hPprime hP11 h2H hUmin sched L_lo L_hi t2_lo t2_hi D2 Tbase stepM k (j0 + 1) cs hsched hDpos hDeven hDdiv hcs j (by omega) (by omega) hinv
end


/-!
===========================================================================
SECTION 5B: CONCRETE & SYMBOLIC CERTIFICATES (FAMILIES A, B, C, D)
===========================================================================
-/

section Certificates
set_option maxRecDepth 200000

def rangeLen : Nat → Nat → List Nat
  | _, 0 => []
  | a, k + 1 => a :: rangeLen (a + 1) k

def rangeList (a b : Nat) : List Nat :=
  if a > b then [] else rangeLen a (b - a + 1)

theorem mem_rangeLen (k : Nat) : ∀ a n, a ≤ n → n < a + k → n ∈ rangeLen a k := by
  induction k with
  | zero => intro a n h1 h2; omega
  | succ k ih =>
    intro a n h1 h2
    dsimp [rangeLen]
    by_cases heq : n = a
    · subst heq; exact List.Mem.head _
    · exact List.Mem.tail _ (ih (a + 1) n (by omega) (by omega))

theorem mem_rangeList (a b n : Nat) (h1 : a ≤ n) (h2 : n ≤ b) : n ∈ rangeList a b := by
  unfold rangeList
  have hnot : ¬ (a > b) := by omega
  rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h))]
  exact mem_rangeLen (b - a + 1) a n h1 (by omega)


open CTree M1Cert STree

def ms_cA : List Nat := [1,2,6,12,36,72,144,288,576,1152]
def ms_cB : List Nat := [1,2,10,70,140,280,560,1120]
def ms_cC : List Nat := [1,2,4,20,40,200,400,800,1600,3200]
def ms_cD : List Nat := [1,2,4,8,56,112,224,448,896,6272,100352]

def cert_cA : List M1Cert := [
  M4 (S [S [L 409,S [L 10696289639989330,L 27584788242628690],L 209],L 145]) (S [S [L 409,S [L 10696289639989330,L 27584788242628690],L 209],L 145]) (L 97) (L 97),
  MU,
  M4 (S [S [S [S [L 601,L 41097846273344282,L 21392733887791898],L 273],L 209,L 209],L 145]) (S [S [S [S [L 601,L 41097846273344282,L 21392733887791898],L 273],L 209,L 209],L 145]) (S [S [S [S [L 601,L 81909321304638234,L 21392733887791898],L 273],L 209,L 209],L 145]) (S [S [S [L 3940752755786522,L 273],L 209,L 209],L 145]),
  MU,
  MU,
  M4 (S [S [S [L 793,L 273],L 209,S [S [L 1177,L 20829577780133970,L 81628172749635666],L 273]],S [S [L 793,L 27584839780139090],L 6192878989082706,L 209]]) (S [S [S [L 793,L 273],L 209,L 3941079177494610],S [S [L 793,L 27584839780139090],L 3941079175397458,L 209]]) (S [S [S [L 793,L 273],L 209,L 3378129224073298],L 3940752757882962]) (S [S [S [L 793,L 273],L 209,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [L 793,L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 209],L 145]) (L 113) (L 113) (S [S [S [L 793,L 3378541543030866],L 7881402433929298,L 209],L 145]),
  MU,
  M4 (S [S [S [S [S [L 81909304173266074,L 81909785161106586],L 593,L 81628396100517970],L 10696890937507922],L 225,S [S [L 1177,L 20829577775941914,L 41095776103301202],L 14074040900124754]],S [S [S [L 1177,L 20829302898034970,L 21392733889888338],L 273],L 401,L 401]]) (S [S [S [S [L 3943149347538074,L 593,L 81628396100517970],L 10696890937507922],L 225,L 3941079177494610],S [S [S [L 1177,L 20829302898034970,L 21392733889888338],L 273],L 401,L 401]]) (S [S [S [S [L 3943149347538074,L 593,L 21392201328623698],L 10696890937507922],L 225,L 3378129224073298],L 3940752757882962]) (S [S [S [S [L 3943149347538074,L 593,L 21392201328623698],L 3941491496452178],L 225,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [L 1177,L 41095982257539354,L 81628396100517970],L 273],L 209,L 401],S [S [S [L 1177,L 2329,L 81628396085837906],L 6192741550129234],L 6192878989082706,L 209]]) (S [S [S [S [L 1177,L 41095982257539354,L 81628396100517970],L 273],L 209,L 401],S [S [S [L 1177,L 2329,L 81628396085837906],L 3940941736443986],L 3941079175397458,L 209]]) (L 97) (L 97),
  M4 (S [S [S [S [L 1177,L 2329,L 81628396100517970],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 209],L 145]) (S [S [S [S [L 1177,L 2329,L 81628396100517970],L 3941491496452178],L 3940890198933586,L 209],L 145]) (S [S [S [S [L 1177,L 2329,L 21392201328623698],L 3378541543030866],L 7881402433929298,L 209],L 145]) (S [S [S [S [L 1177,L 2329,L 21392201328623698],L 3378541543030866],L 7881402433929298,L 209],L 145]),
  MU,
  M4 (S [S [S [S [L 1177,L 41095982257539354,L 81628396100517970],L 10696890937507922],S [L 10696289639989330,S [L 20829371617511706,L 81628585066496082,L 27585183379619922]],L 209],L 145]) (S [S [S [S [L 1177,L 41095982257539354,L 81628396100517970],L 3941491496452178],S [L 10696289639989330,S [L 20829371617511706,L 81628585066496082,L 27585183379619922]],L 209],L 145]) (S [S [S [S [L 1177,L 41095982257539354,L 21392201328623698],L 3378541543030866],L 7881402433929298,L 209],L 145]) (S [S [S [S [L 1177,L 41095982257539354,L 21392201328623698],L 3378541543030866],L 7881402433929298,L 209],L 145]),
  MU,
  M4 (S [S [S [S [S [L 162974097491101210,L 54606712420174106],L 41095982257539354,L 81628396100517970],L 10696890937507922],S [L 10696289639989330,L 785],S [S [L 14073972176455962,L 2329,L 41095776103301202],L 14074040900124754]],S [S [S [L 2329,L 2329,L 21392733889888338],L 27584839780139090],L 6192878989082706,L 401]]) (S [S [S [S [S [L 162974097491101210,L 54606712420174106],L 41095982257539354,L 81628396100517970],L 10696890937507922],S [L 10696289639989330,L 785],L 3941079177494610],S [S [S [L 2329,L 2329,L 21392733889888338],L 27584839780139090],L 3941079175397458,L 401]]) (S [S [S [S [L 3940752755788058,L 41095982257539354,L 21392201328623698],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [L 3940752755788058,L 41095982257539354,L 21392201328623698],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 6192552571568210]),
  M4 (S [S [S [S [L 2329,L 2329,L 81628396100517970],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 401],S [S [S [S [L 1561,L 162694202990790938],L 2329,L 593],L 785],L 6192878989082706,L 7881522690916434]]) (S [S [S [S [L 2329,L 2329,L 81628396100517970],L 3941491496452178],L 3940890198933586,L 401],S [S [S [S [L 1561,L 162694202990790938],L 2329,L 593],L 785],L 3941079175397458,L 7881522690916434]]) (S [S [S [S [L 2329,L 2329,L 81628396100517970],L 3941491496452178],L 7881402433929298,L 401],L 3940752757882962]) (S [S [S [S [L 2329,L 2329,L 81628396100517970],L 3941491496452178],L 7881402433929298,L 401],L 3940752757882962]),
  M4 (S [S [S [S [S [L 1561,L 162694202988693786],L 2329,L 593],L 785],S [L 10696289639989330,L 7882141168304210],S [S [S [L 162974441014823194,L 54606574981220634],L 41095776103301202,L 41095776103301202],L 14074040900124754]],L 177]) (S [S [S [S [S [L 1561,L 162694202988693786],L 2329,L 593],L 785],L 3940890198933586,L 3941079177494610],S [S [S [S [L 1561,L 54606712422271258],L 2329,L 21394589315760210],L 273],L 401,L 14073972178550866]]) (S [S [S [S [L 3940752755788058,L 2329,L 593],L 785],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [L 3940752755788058,L 2329,L 593],L 785],L 7881402433929298,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [L 1561,L 54606712420174106],L 2329,L 21394589330440274],L 273],L 209,S [S [L 14073972176455962,L 20829577780133970,L 1169],L 273]],S [S [S [L 6192604109080858,L 2329,L 81628378905968722],L 27584839780139090],L 6192878989082706,L 209]]) (S [S [S [S [S [L 1561,L 54606712420174106],L 2329,L 21394589330440274],L 273],L 209,S [S [L 14073972176455962,L 20829577780133970,L 1169],L 273]],S [S [S [S [L 1561,L 529],L 2329,L 81628378905968722],L 27584839780139090],S [L 10696341177499730,L 27584977219092562],L 209]]) (S [S [S [S [L 3940752755788058,L 2329,L 81627846344704082],L 273],L 209,L 3378129224073298],L 3940752757882962]) (L 113),
  M4 (S [S [S [S [S [L 1561,L 529],L 2329,L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 209],L 145]) (S [S [S [S [S [L 1561,L 529],L 2329,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 209],L 145]) (S [S [S [S [L 3940752755788058,L 2329,L 81627846344704082],L 3941491496452178],L 3940890198933586,L 209],L 145]) (S [S [S [S [L 3940752755788058,L 2329,L 81627846344704082],L 3941491496452178],L 3940890198933586,L 209],L 145]),
  MU,
  M4 (S [S [S [S [S [S [L 162974097516267802,L 108654314585065754],L 54606712420174106],S [L 41095913554837586,L 162693790688608338],L 21394589330440274],L 273],L 209,S [S [L 14073972176455962,L 593,L 81628172749635666],L 273]],S [S [S [S [L 6197423064484122,L 162694202990790938],L 41095982259634258,L 593],L 785],L 6192878989082706,L 209]]) (S [S [S [S [S [L 3945623248701722,L 54606712420174106],S [L 41095913554837586,L 162693790688608338],L 21394589330440274],L 273],L 209,L 3941079177494610],S [S [S [S [L 3945623250798874,L 162694202990790938],L 41095982259634258,L 593],L 785],L 3941079175397458,L 209]]) (S [S [S [S [L 3940752755788058,S [L 41095913554837586,L 162693790688608338],L 21394589330440274],L 273],L 209,L 3378129224073298],L 3940752757882962]) (S [S [S [S [L 3940752755788058,L 3941903823798354,L 21394589330440274],L 273],L 209,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [L 162974097516267802,L 162975128209590554],L 162694202988693786],S [L 162974578470551634,L 162693790688608338],L 593],L 785],S [L 10696289639989330,L 7882141168304210],L 209],L 145]) (S [S [S [S [S [L 3945623248701722,L 162694202988693786],L 3941903823798354,L 593],L 785],S [L 10696289639989330,L 7882141168304210],L 209],L 145]) (S [S [S [S [L 3940752755788058,L 3378953870377042,L 593],L 785],L 7881402433929298,L 209],L 145]) (S [S [S [S [L 3940752755788058,L 3378953870377042,L 593],L 785],L 7881402433929298,L 209],L 145]),
  MU,
  M4 (S [S [S [S [L 2329,S [L 529,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 785],L 401],S [S [S [S [L 6197423064484122,L 54606712422271258],L 593,L 21394589315760210],L 6192741550129234],L 6192878989082706,L 14073972178550866]]) (S [S [S [S [L 2329,L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 401],S [S [S [S [L 3945623250798874,L 54606712422271258],L 593,L 21394589315760210],L 3940941736443986],L 3941079175397458,L 14073972178550866]]) (S [S [S [S [L 2329,L 3941903823798354,L 3380190820958290],L 3941491496452178],L 3940890198933586,L 401],L 3940752757882962]) (S [S [S [S [L 2329,L 3941903823798354,L 3380190820958290],L 3941491496452178],L 3940890198933586,L 401],L 3940752757882962]),
  M4 (S [S [S [S [S [S [L 162974097516267802,L 162975128209590554],L 54606712420174106],L 593,L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [L 2329,L 593,L 41095776103301202],L 14074040900124754]],S [S [S [L 2329,L 41095982259634258,L 593],L 273],L 401,L 14073972178550866]]) (S [S [S [S [S [S [L 162974097516267802,L 162975128209590554],L 54606712420174106],L 593,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 3941079177494610],S [S [S [L 2329,L 41095982259634258,L 593],L 273],L 401,L 14073972178550866]]) (S [S [S [S [L 3940752755788058,L 593,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [L 3940752755788058,L 593,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 6192552571568210]),
  M4 (S [S [S [S [L 2329,S [L 41095913554837586,L 162693790688608338],L 593],L 273],L 209,S [S [L 2329,L 20829577780133970,L 81628172749635666],L 273]],S [S [S [S [L 6197423064484122,L 162694202990790938],L 41095982259634258,L 6193085147512914],L 27584839780139090],L 6192878989082706,L 209]]) (S [S [S [S [L 2329,L 3941903823798354,L 593],L 273],L 209,L 3941079177494610],S [S [S [S [L 3945623250798874,L 162694202990790938],L 41095982259634258,L 3941285333827666],L 27584839780139090],L 3941079175397458,L 209]]) (S [S [S [S [L 2329,L 3378953870377042,L 593],L 273],L 209,L 3378129224073298],L 3940752757882962]) (S [S [S [S [L 2329,L 3378953870377042,L 593],L 273],L 209,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [L 162974097516267802,L 162975128209590554],L 162694202988693786],S [L 18577984120689178,L 162693790688608338],S [L 81628378903876122,L 54606781154328658]],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 209],L 145]) (S [S [S [S [S [L 3945623248701722,L 162694202988693786],L 3941903823798354,L 3943140774379602],L 3941491496452178],L 3940890198933586,L 209],L 145]) (S [S [S [S [L 3940752755788058,L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 209],L 145]) (S [S [S [S [L 3940752755788058,L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 209],L 145]),
  MU,
  M4 (S [S [S [S [L 2329,L 593,L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 14078722414477394,L 54606574985412690],L 20829577780133970,L 41095776103301202],L 14074040900124754]],S [S [S [L 2329,L 41095982259634258,L 81628378905968722],L 273],L 401,L 14073972178550866]]) (S [S [S [S [L 2329,L 593,L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 3941079177494610],S [S [S [L 2329,L 41095982259634258,L 81628378905968722],L 273],L 401,L 14073972178550866]]) (S [S [S [S [L 2329,L 593,L 21394589330440274],L 10696890937507922],L 3940890195263570,L 3378129224073298],L 3940752757882962]) (S [S [S [S [L 2329,L 593,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [L 2329,S [L 18577984120689178,L 162693790688608338],L 21394589330440274],L 273],L 209,S [S [S [L 19703677873291346,L 162692966042304594],L 20829577780133970,L 41095776103301202],L 273]],S [S [S [L 2329,L 41095982259634258,L 81628378905968722],L 27584839780139090],L 6192878989082706,L 209]]) (S [S [S [S [L 2329,L 3941903823798354,L 21394589330440274],L 273],L 209,L 3941079177494610],S [S [S [L 2329,L 41095982259634258,L 81628378905968722],L 27584839780139090],L 3941079175397458,L 209]]) (S [S [S [S [L 2329,L 3378953870377042,L 3380190820958290],L 273],L 209,L 3378129224073298],L 3940752757882962]) (S [S [S [S [L 2329,L 3378953870377042,L 3380190820958290],L 273],L 209,L 3378129224073298],L 6192552571568210]),
  M4 (S [S [S [S [L 2329,S [L 41095913554842138,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 209],L 145]) (S [S [S [S [L 2329,L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 209],L 145]) (S [S [S [S [L 2329,L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 209],L 145]) (S [S [S [S [L 2329,L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 209],L 145]),
  MU,
  M4 (S [S [S [S [S [S [L 325103684151938074,L 324825438841475610],L 162694203003371602],S [L 18577984120689178,S [L 41095982257540122,L 108650595160162386]],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,S [L 609,L 81628585066496082,L 27585183379619922]],S [S [S [L 14073972176458266,L 54606574985412690],L 20829577780133970,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 54606712422269010],L 41095982259634258,L 81628378905968722],L 27584839780139090],L 6192878989082706,L 14073972178550866]]) (S [S [S [S [S [S [L 325103684151938074,L 324825438841475610],L 162694203003371602],S [L 18577984120689178,S [L 41095982257540122,L 108650595160162386]],L 21394589330440274],L 3941491496452178],S [L 10696289639989330,S [L 609,L 81628585066496082,L 27585183379619922]],L 3941079177494610],S [S [S [S [L 3940804295397914,L 54606712422269010],L 41095982259634258,L 81628378905968722],L 27584839780139090],S [L 10696341177499730,L 27584977219092562],L 14073972178550866]]) (S [S [S [S [S [S [L 3377785771658266,L 3381015437906458],L 162694203003371602],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [L 325103684151938074,L 108650457704436250],L 162694203003371602],S [L 18577984120689178,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 14073972176458266,L 1553],L 1169,L 1169],L 785]],S [S [S [S [L 6192604109083162,L 54606712422269010],L 41095982259634258,L 609],L 27584839780139090],L 6192878989082706,L 14073972178550866]]) (S [S [S [S [S [S [L 325103684151938074,L 108650457704436250],L 162694203003371602],L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 3941079177494610],S [S [S [S [L 3940804295397914,L 54606712422269010],L 41095982259634258,L 609],L 27584839780139090],L 3941079175397458,L 14073972178550866]]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3941903823798354,L 3380190820958290],L 3941491496452178],L 3940890198933586,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3941903823798354,L 3380190820958290],L 3941491496452178],S [S [S [L 4633,L 54606712424366162],L 41095982261731410,L 2321],L 7882141168304210],L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [L 3097,L 108650457704436250],L 162694203003371602],S [L 41095913538064922,L 162693790688608338],L 609],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 14073972176458266,L 162692966042304594],L 20829577780133970,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 4633,L 162693103479160914],L 6193085147512914,L 2321],L 27584839780139090],L 6192878989082706,L 14073972178550866]]) (S [S [S [S [S [S [L 3097,L 108650457704436250],L 162694203003371602],L 3941903823798354,L 609],L 3941491496452178],L 3940890198933586,L 3941079177494610],S [S [S [S [L 4633,L 162693103479160914],L 3941285333827666,L 2321],L 27584839780139090],L 3941079175397458,L 14073972178550866]]) (S [S [S [S [S [S [L 3097,L 108650457704436250],L 162694203003371602],L 3941903823798354,L 609],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [S [L 3097,L 108650457704436250],L 162694203003371602],L 3941903823798354,L 609],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 6192552571568210]),
  M4 (S [S [S [S [S [L 4633,L 162694203003371602],S [L 41095913554842138,L 162693790688608338],L 2321],L 10696890937507922],L 225,S [S [S [L 14073972176458266,L 54606574985412690],L 20829577780133970,L 81628172749635666],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 162694202990788690],L 41095982259634258,L 6193085147512914],L 27584839780139090],L 6192878989082706,L 225]]) (S [S [S [S [S [L 4633,L 162694203003371602],L 3941903823798354,L 2321],L 10696890937507922],L 225,L 3941079177494610],S [S [S [S [L 3940804295397914,L 162694202990788690],L 41095982259634258,L 3941285333827666],L 27584839780139090],L 3941079175397458,L 225]]) (S [S [S [S [S [L 4633,L 162694203003371602],L 3378953870377042,L 2321],L 3378541543030866],L 225,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 4633,L 162694203003371602],L 3378953870377042,L 2321],L 3378541543030866],L 225,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [L 325103684151938074,L 108650457704436250],L 162694203003371602],S [L 18577984120689178,L 162693790688608338],S [L 81628378903876122,L 54606781154328658]],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 4633,L 4625],L 593,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 1553],L 1169,L 593],L 785],L 6192878989082706,L 14073972178550866]]) (S [S [S [S [S [S [L 325103684151938074,L 108650457704436250],L 162694203003371602],L 3941903823798354,L 3943140774379602],L 3941491496452178],L 3940890198933586,L 3941079177494610],S [S [S [S [L 3940804295397914,L 1553],L 1169,L 593],L 785],L 3941079175397458,L 14073972178550866]]) (L 97) (L 97),
  M4 (S [S [S [S [S [S [L 3097,L 324825438841475610],L 1553],L 1169,L 593],L 785],S [L 305,S [S [S [L 325104233758593562,L 108649976668099098],L 20829715219087442],L 81628585066496082,L 27585183379619922]],S [S [S [L 14073972176458266,L 54606574985412690],L 41095776103301202,L 41095776103301202],L 305]],S [S [S [S [L 6192604109083162,L 54606712422269010],L 41095982259634258,L 21394589315760210],L 6192741550129234],L 6192878989082706,L 14073972178550866]]) (S [S [S [S [S [S [L 3097,L 324825438841475610],L 1553],L 1169,L 593],L 785],S [L 305,S [S [S [L 325104233758593562,L 108649976668099098],L 20829715219087442],L 81628585066496082,L 27585183379619922]],L 3941079177494610],S [S [S [S [L 3940804295397914,L 54606712422269010],L 41095982259634258,L 21394589315760210],L 10696341177499730],S [L 10696341177499730,L 27584977219092562],L 14073972178550866]]) (S [S [S [S [S [S [L 3097,L 3381015437906458],L 1553],L 1169,L 593],L 785],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 1553],L 1169,L 593],L 785],L 7881402433929298,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [L 325103684151938074,L 108650457704436250],L 162694203003371602],S [L 18577984120689178,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 14073972176458266,L 54606574985412690],L 20829577780133970,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 529],L 41095982259634258,L 81628378905968722],L 27584839780139090],L 6192878989082706,L 401]]) (L 113) (L 113) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3941903823798354,L 3380190820958290],L 3941491496452178],L 3940890198933586,L 3378129224073298],L 177]),
  M4 (S [S [S [S [S [S [L 3097,L 108650457704436250],L 529],S [L 4633,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 401],S [S [S [S [L 4633,L 4625],L 593,L 81628378905968722],L 27584839780139090],L 6192878989082706,L 14073972178550866]]) (S [S [S [S [S [S [L 3097,L 108650457704436250],L 529],L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 401],S [S [S [S [L 4633,L 4625],L 593,L 81628378905968722],L 27584839780139090],L 3941079175397458,L 14073972178550866]]) (S [S [S [S [S [L 3940752755790362,L 529],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 401],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 529],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 401],L 6192552571568210]),
  M4 (S [S [S [S [S [L 4633,L 4625],L 593,L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 19703677869101594,L 54606574985412690],L 20829577780133970,L 81628172749635666],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 162694202990788690],L 41095982259634258,L 6193085147512914],L 273],L 401,L 7881522690916434]]) (S [S [S [S [S [L 4633,L 4625],L 593,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 3941079177494610],S [S [S [S [L 3940804295397914,L 162694202990788690],L 41095982259634258,L 3941285333827666],L 273],L 401,L 7881522690916434]]) (S [S [S [S [S [L 4633,L 4625],L 593,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 4633,L 4625],L 593,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [L 3097,L 1041],L 162694203003371602],S [L 41095913538064922,L 162693790688608338],S [L 4633,L 54606781154328658]],L 273],L 209,S [S [S [L 14073972176458266,L 54606574985412690],L 20829577780133970,L 41095776103301202],L 273]],S [S [S [S [L 6192604109083162,L 54606712422269010],L 41095982259634258,L 81628378905968722],L 27584839780139090],L 6192878989082706,L 209]]) (S [S [S [S [S [S [L 3097,L 1041],L 162694203003371602],L 3941903823798354,L 3943140774379602],L 273],L 209,L 3941079177494610],S [S [S [S [L 3940804295397914,L 54606712422269010],L 41095982259634258,L 81628378905968722],L 27584839780139090],L 3941079175397458,L 209]]) (S [S [S [S [S [S [L 3097,L 1041],L 162694203003371602],L 3941903823798354,L 3943140774379602],L 273],L 209,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [S [L 3097,L 1041],L 162694203003371602],L 3941903823798354,L 3943140774379602],L 273],L 209,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [L 3097,L 324825438841475610],L 162694203003371602],S [L 18577984120689178,S [L 3097,L 108650595160162386]],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,S [L 21392733891985490,L 81628585066496082,L 27585183379619922]],L 209],L 145]) (S [S [S [S [S [S [L 3097,L 324825438841475610],L 162694203003371602],S [L 18577984120689178,S [L 3097,L 108650595160162386]],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,S [L 21392733891985490,L 81628585066496082,L 27585183379619922]],L 209],L 145]) (S [S [S [S [S [S [L 3097,L 3381015437906458],L 162694203003371602],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 209],L 145]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 209],L 145]),
  MU,
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 216737948272955930],L 108650457704436250],L 162694203003371602],S [L 18577984120689178,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 14073972176458266,L 162692966042304594],L 21392527733555282,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 529],L 41095982259634258,L 21394589315760210],L 6192741550129234],L 6192878989082706,L 401]]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 162694203003371602],L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 3941079177494610],S [S [S [S [L 3940804295397914,L 529],L 41095982259634258,L 21394589315760210],L 3940941736443986],L 3941079175397458,L 401]]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 6192552571568210]),
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 216745653444284954],L 108650457704436250],L 529],S [L 529,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 401],S [S [S [S [L 6192604109083162,L 162694202990788690],L 593,L 6193085147512914],L 27584839780139090],L 6192878989082706,L 7881522690916434]]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 529],L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 401],S [S [S [S [L 3940804295397914,L 162694202990788690],L 593,L 3941285333827666],L 27584839780139090],L 3941079175397458,L 7881522690916434]]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 529],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 401],L 3940752757882962]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 529],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 401],L 3940752757882962]),
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 108650457704436250],L 162694203003371602],L 593,S [S [L 325104714811703378,L 324824614224527442],L 54606781154328658]],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 19703677873295898,L 54606574985412690],L 20829577780133970,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 1553],L 1169,L 81628378905968722],L 273],L 401,L 14073972178550866]]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 162694203003371602],L 593,S [S [L 325104714811703378,L 324824614224527442],L 54606781154328658]],L 10696890937507922],L 3940890198933586,L 3941079177494610],S [S [S [S [L 3940804295397914,L 1553],L 1169,L 81628378905968722],L 273],L 401,L 14073972178550866]]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 593,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 593,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 324825438841475610],L 1553],L 1169,L 21394589330440274],L 273],L 209,S [S [S [L 4633,L 54606574985412690],L 20829577780133970,L 41095776103301202],L 273]],S [S [S [S [L 6192604109083162,L 162693103479160914],L 6193085147512914,L 81628378905968722],L 27584839780139090],L 6192878989082706,L 209]]) (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 324825438841475610],L 1553],L 1169,L 21394589330440274],L 273],L 209,L 3941079177494610],S [S [S [S [L 3940804295397914,L 162693103479160914],L 3941285333827666,L 81628378905968722],L 27584839780139090],S [L 10696341177499730,L 27584977219092562],L 209]]) (S [S [S [S [S [S [L 3387621097607706,L 3381015437906458],L 1553],L 1169,L 3380190820958290],L 273],L 209,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 1553],L 1169,L 3380190820958290],L 273],L 209,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 108650457704436250],L 162694203003371602],S [L 41095913538064922,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 209],L 145]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 162694203003371602],L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 209],L 145]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 209],L 145]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 209],L 145]),
  MU,
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 108650457704436250],L 162694203003371602],S [L 41095913554842138,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 14073972176458266,L 54606574985412690],L 20829577780133970,L 81628172749635666],L 14074040900124754]],S [S [S [S [L 4633,L 162694202990788690],L 41095982259634258,L 6193085147512914],L 27584839780139090],L 6192878989082706,L 7881522690916434]]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 162694203003371602],L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 3941079177494610],S [S [S [S [L 4633,L 162694202990788690],L 41095982259634258,L 3941285333827666],L 27584839780139090],L 3941079175397458,L 7881522690916434]]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [L 4633,L 162694203003371602],S [L 4633,L 162693790688608338],S [S [L 1041,L 324824614224527442],L 54606781154328658]],L 10696890937507922],S [L 10696289639989330,L 785],S [S [S [L 4633,L 1553],L 1169,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 54606712422269010],L 41095982259634258,L 2321],L 6192741550129234],L 6192878989082706,L 14073972178550866]]) (S [S [S [S [S [L 4633,L 162694203003371602],L 3941903823798354,L 3943140774379602],L 3941491496452178],L 3940890198933586,L 3941079177494610],S [S [S [S [L 3940804295397914,L 54606712422269010],L 41095982259634258,L 2321],L 3940941736443986],L 3941079175397458,L 14073972178550866]]) (S [S [S [S [S [L 4633,L 162694203003371602],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 4633,L 162694203003371602],L 3378953870377042,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 3089],L 162694203003371602],S [L 4633,S [L 41095982257546266,L 3089]],L 2321],L 10696890937507922],S [L 10696289639989330,S [L 21392733891985490,L 81628585066496082,L 27585183379619922]],S [S [S [L 14073972176458266,L 54606574985412690],L 593,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 54606712422269010],L 41095982259634258,L 593],L 785],L 6192878989082706,L 14073972178550866]]) (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 3089],L 162694203003371602],S [L 4633,S [L 41095982257546266,L 3089]],L 2321],L 3941491496452178],S [L 10696289639989330,S [L 21392733891985490,L 81628585066496082,L 27585183379619922]],L 3941079177494610],S [S [S [S [L 3940804295397914,L 54606712422269010],L 41095982259634258,L 593],L 785],S [L 10696341177499730,L 27584977219092562],L 14073972178550866]]) (S [S [S [S [S [S [L 3387621097607706,L 3089],L 162694203003371602],L 3378953870377042,L 2321],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3378953870377042,L 2321],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 108650457704436250],L 162694203003371602],S [L 4633,L 162693790688608338],L 593],L 785],S [L 10696289639989330,L 7882141168304210],S [S [S [L 14073972176458266,L 54606574985412690],L 20829577780133970,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 54606712422269010],L 41095982259634258,L 81628378905968722],L 27584839780139090],L 6192878989082706,L 14073972178550866]]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 162694203003371602],L 3941903823798354,L 593],L 785],L 3940890198933586,L 3941079177494610],S [S [S [S [L 3940804295397914,L 54606712422269010],L 41095982259634258,L 81628378905968722],L 27584839780139090],L 3941079175397458,L 14073972178550866]]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3941903823798354,L 593],L 785],L 3940890198933586,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3941903823798354,L 593],L 785],L 3940890198933586,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 216737948272955930],L 108650457704436250],L 162694203003371602],S [L 4633,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 4633,L 162692966042304594],L 20829577780133970,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 4633,L 529],L 1169,L 81628378905968722],L 27584839780139090],L 6192878989082706,L 401]]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 162694203003371602],L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 3941079177494610],S [S [S [S [L 4633,L 529],L 1169,L 81628378905968722],L 27584839780139090],L 3941079175397458,L 401]]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 162694203003371602],L 3378953870377042,L 21394589330440274],L 3941491496452178],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [S [S [L 325103684202271258,L 216737948272955930],L 108650457704436250],L 162694203003371602],L 3378953870377042,L 21394589330440274],L 3940752762077266],L 7881402433929298,L 3378129224073298],L 6192552571568210]),
  M4 (S [S [S [S [S [L 4633,L 529],L 1169,L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 401],S [S [S [S [L 6192604109083162,L 162694202990788690],L 593,L 6193085147512914],L 27584839780139090],L 6192878989082706,L 7881522690916434]]) (S [S [S [S [S [L 4633,L 529],L 1169,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 401],S [S [S [S [L 3940804295397914,L 162694202990788690],L 593,L 3941285333827666],L 27584839780139090],L 3941079175397458,L 7881522690916434]]) (S [S [S [S [S [L 4633,L 529],L 1169,L 21394589330440274],L 3378541543030866],L 7881402433929298,L 401],L 3940752757882962]) (S [S [S [S [S [L 4633,L 529],L 1169,L 21394589330440274],L 3378541543030866],L 7881402433929298,L 401],L 3940752757882962]),
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 216745653444284954],L 108650457704436250],L 162694203003371602],L 593,S [S [L 36592382630175770,L 324824614224527442],L 54606781154328658]],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 14073972176458266,L 54606574985412690],L 20829577780133970,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 6192604109083162,L 54606712422269010],L 41095982259634258,L 81628378905968722],L 273],L 401,L 14073972178550866]]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 162694203003371602],L 593,L 3943140774379602],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],S [S [S [L 14073972176458266,L 54606574985412690],L 20829577780133970,L 41095776103301202],L 14074040900124754]],S [S [S [S [L 3940804295397914,L 54606712422269010],L 41095982259634258,L 81628378905968722],L 273],L 401,L 14073972178550866]]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 162694203003371602],L 593,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [S [L 3950571051029018,L 108650457704436250],L 162694203003371602],L 593,L 3380190820958290],L 3378541543030866],L 7881402433929298,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 324825438841475610],L 162694203003371602],S [L 41095913554837586,S [L 41095982257546266,L 108650595160162386]],L 21394589330440274],L 273],L 209,S [S [S [L 4633,L 54606574985412690],L 20829577780133970,L 1169],L 273]],S [S [S [S [L 4633,L 54606712422269010],L 41095982259634258,L 81628378905968722],L 27584839780139090],L 6192878989082706,L 209]]) (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 324825438841475610],L 162694203003371602],S [L 41095913554837586,S [L 41095982257546266,L 108650595160162386]],L 21394589330440274],L 273],L 209,L 3941079177494610],S [S [S [S [L 4633,L 54606712422269010],L 41095982259634258,L 81628378905968722],L 27584839780139090],S [L 10696341177499730,L 27584977219092562],L 209]]) (S [S [S [S [S [S [S [L 325103684202271258,L 325105814306558490],L 3381015437906458],L 162694203003371602],L 3378953870377042,L 3380190820958290],L 273],L 209,L 3378129224073298],L 3940752757882962]) (S [S [S [S [S [L 3940752755790362,L 162694203003371602],L 3378953870377042,L 3380190820958290],L 273],L 209,L 3378129224073298],L 3940752757882962]),
  M4 (S [S [S [S [S [L 4633,L 162694203003371602],S [L 41095913554837586,L 162693790688608338],L 21394589330440274],L 10696890937507922],S [L 10696289639989330,L 7882141168304210],L 209],L 145]) (S [S [S [S [S [L 4633,L 162694203003371602],L 3941903823798354,L 21394589330440274],L 3941491496452178],L 3940890198933586,L 209],L 145]) (S [S [S [S [S [L 4633,L 162694203003371602],L 3941903823798354,L 3380190820958290],L 3941491496452178],L 3940890198933586,L 209],L 145]) (S [S [S [S [S [L 4633,L 162694203003371602],S [L 41095913554837586,L 162693790688608338],L 3380190820958290],L 3941491496452178],L 3940890198933586,L 209],L 145])
]
def cert_cB : List M1Cert := [
  M3 (S [S [L 697,L 337,L 337,L 345,L 353],L 145]),
  MU,
  M4 (S [S [L 665,L 665,L 337,L 337,L 657],L 145]) (S [S [L 665,L 665,L 337,L 337,L 657],L 145]) (S [S [L 665,L 665,L 337,L 337,L 657],L 145]) (L 113),
  MU,
  MU,
  M4 (S [S [L 665,L 369,S [L 921,L 2297,L 2265,L 515407090106,L 2430962500050,L 2265,L 465],L 337,L 395148526226],L 145]) (S [S [L 665,L 369,S [L 921,L 2297,L 2265,L 515407090106,L 2430962500050,L 2265,L 465],L 337,L 120270619282],L 145]) (S [S [L 665,L 369,L 395140137298,L 337,L 120270619282],L 145]) (L 113),
  MU,
  M4 (S [S [S [L 2297,L 4537,L 2265,L 921,L 465,L 2422391439442,L 2439557152850],L 395148001362,L 353,L 738755870802,L 337],S [S [L 921,L 4537,L 2257,L 465,L 2281,L 2265,L 465],L 337,L 657,L 188989571154,L 657]]) (L 113) (L 113) (S [S [S [L 2297,L 4537,L 2265,L 921,L 465,L 2422391439442,L 120274813010],L 120270094418,L 353,L 120280580178,L 337],L 177]),
  M4 (S [S [S [L 921,L 4537,L 2257,L 465,L 2281,L 2265,L 465],L 337,L 337,S [L 4537,L 2265,L 4505,L 913,L 465,L 921,L 532605829458],L 657],S [S [L 921,L 4537,L 2265,L 188983284154,L 913,L 2265,L 188993765522],L 353,L 189000056978,L 337,L 337]]) (L 113) (L 113) (S [S [S [L 921,L 4537,L 2257,L 465,L 2281,L 2265,L 465],L 337,L 337,L 120262230354,L 657],L 177]),
  M4 (S [S [S [L 921,L 4537,L 2265,L 2422364180922,L 913,L 2265,L 2422376759378],L 369,L 377968132178,L 337,L 337],L 145]) (S [S [S [L 921,L 4537,L 2265,L 120261710266,L 913,L 2265,L 2422376759378],L 369,L 377968132178,L 337,L 337],L 145]) (L 97) (L 97),
  MU,
  M4 (S [S [S [L 2281,L 2265,L 2257,L 4537,L 465,L 2265,L 2257],S [L 2281,L 2265,L 465,L 497,L 2422372567258,L 913,L 481],S [L 2265,L 4836207100242,L 913,L 481,L 360792459482,L 2265,L 465],L 337,L 369],L 145]) (S [S [S [L 2281,L 2265,L 2257,L 4537,L 465,L 2265,L 2257],L 395140661586,L 395140661586,L 337,L 689],L 145]) (S [S [S [L 2281,L 2265,L 2257,L 4537,L 465,L 2265,L 2257],L 120262230354,L 120262230354,L 337,L 689],L 145]) (S [S [S [L 2281,L 2265,L 2257,L 4537,L 465,L 2265,L 2257],L 120262230354,L 120262230354,L 337,L 689],L 145]),
  MU,
  M4 (S [S [S [L 2281,L 2265,L 2422376759378,L 4836148379730,L 498218830042,L 913,L 481],L 395148001362,L 395148525650,L 738755870802,L 337],S [S [L 4537,L 2265,L 4505,L 465,L 188993765458,L 2265,L 515411279954],L 337,L 689,L 188989571154,L 377978617938]]) (L 113) (L 113) (L 113),
  M4 (S [S [S [L 4537,L 2265,L 4505,L 465,L 4827559494098,L 2265,L 2422377284050],L 337,L 369,S [L 515407087834,L 2265,L 4537,L 2265,L 4497,L 738808824146,L 913],L 395148526226],S [S [L 2265,L 979267747986,L 913,L 2257,L 979257264346,L 2265,L 2422376759442],L 188990095506,L 189000056978,L 337,L 369]]) (S [S [S [L 4537,L 2265,L 4505,L 465,L 532579615186,L 2265,L 2422377284050],L 337,L 369,L 738738045266,L 120270619282],S [S [L 2265,L 979267747986,L 913,L 2257,L 979257264346,L 2265,L 2422376759442],L 120270618770,L 120280580242,L 337,L 369]]) (L 97) (L 97),
  M4 (S [S [S [L 2265,L 979267747922,L 465,L 2257,L 979255167194,L 2265,L 2422376759378],S [L 4537,L 2265,L 465,L 395152195666,L 395210915922,L 979267747922,L 465],L 377968132178,L 337,L 395148001362],L 145]) (L 113) (L 113) (L 120262230098),
  MU,
  M4 (S [S [S [L 4537,L 2265,L 515470004634,L 2439556632986,L 497,L 4827573125586,L 465],L 369,L 337,S [L 2265,L 2422376759634,L 497,L 979263555802,L 465,L 2273,L 2422391439698],L 395148526226],L 177]) (S [S [S [L 4537,L 2265,L 515470004634,L 120274293146,L 497,L 120288969170,L 465],L 369,L 337,L 738738045266,L 120270619282],S [S [L 4537,L 465,L 913,L 120333009042,L 2265,L 2422376759442,L 497],L 120270618770,L 120280580242,L 657,L 337]]) (S [S [S [L 4537,L 2265,L 515470004634,L 103094423962,L 497,L 103109099986,L 465],L 369,L 337,L 120262230354,L 377960268434],L 120262230162]) (S [S [S [L 4537,L 2265,L 515470004634,L 103094423962,L 497,L 103109099986,L 465],L 369,L 337,L 120262230354,L 377960268434],L 120262230162]),
  M4 (S [S [S [L 4537,L 465,L 465,L 2456795218002,L 2265,L 2422376759378,L 2422376759378],S [L 395284580570,L 2265,L 4836148379730,L 4505,L 4497,L 465,L 465],L 377968132178,L 657,L 337],L 188983279698]) (S [S [S [L 4537,L 465,L 465,L 2456795218002,L 2265,L 2422376759378,L 2422376759378],L 395140661330,L 377968132178,L 657,L 337],L 120263802962]) (L 120262230098) (L 113),
  M4 (S [S [S [L 4537,L 2265,L 2422376759378,L 465,L 2265,L 2422391439442,L 2439557152850],L 337,L 353,L 738755870802,L 704385646674],L 177]) (S [S [S [L 4537,L 2265,L 2422376759378,L 465,L 2265,L 2422391439442,L 2439557152850],L 337,L 353,L 120280580178,L 704385646674],S [S [L 120261707994,L 2265,L 2422509142098,L 4505,L 4497,L 465,L 465],L 377968132178,L 657,L 337,L 657]]) (S [S [S [L 4537,L 2265,L 2422376759378,L 465,L 2265,L 2422391439442,L 2439557152850],L 337,L 353,L 120280580178,L 704385646674],S [S [L 120261707994,L 2265,L 2422509142098,L 4505,L 4497,L 465,L 465],L 377968132178,L 657,L 337,L 657]]) (S [S [S [L 4537,L 2265,L 2422376759378,L 465,L 2265,L 2422391439442,L 2439557152850],L 337,L 353,L 120280580178,L 704385646674],L 188982231122]),
  M4 (S [S [S [S [L 1817,L 1391578319066],L 2265,L 515470004634,L 4505,L 4497,L 465,L 465],S [L 395284578642,L 945,L 465,L 4505,L 2265,L 2422391439698,L 2439557153106],L 337,L 337,L 657],L 145]) (S [S [S [L 120406673626,L 2265,L 515470004634,L 4505,L 4497,L 465,L 465],L 395140661586,L 337,L 337,L 657],L 145]) (S [S [S [L 103226804442,L 2265,L 103153144218,L 4505,L 4497,L 465,L 465],L 120262230354,L 337,L 337,L 657],L 145]) (L 113),
  MU,
  M4 (S [S [S [S [L 1817,L 273],L 497,L 465,L 4505,L 2265,L 2422391439442,L 2439557152850],L 337,L 369,L 657,L 704385646674],S [S [L 2265,L 515425960018,L 2422364180890,L 497,L 465,L 465,L 515411279954],L 377968132178,L 189000056914,L 337,L 657]]) (S [S [S [S [L 1817,L 273],L 497,L 465,L 4505,L 2265,L 2422391439442,L 2439557152850],L 337,L 369,L 657,L 704385646674],S [S [L 2265,L 515425960018,L 2422364180890,L 497,L 465,L 465,L 515411279954],L 377968132178,L 120280580178,L 337,L 657]]) (S [S [S [S [L 1817,L 273],L 497,L 465,L 4505,L 2265,L 2422391439442,L 2439557152850],L 337,L 369,L 657,L 704385646674],S [S [L 2265,L 515425960018,L 2422364180890,L 497,L 465,L 465,L 515411279954],L 377968132178,L 120280580178,L 337,L 657]]) (S [S [S [L 120406671442,L 497,L 465,L 4505,L 2265,L 2422391439442,L 2439557152850],L 337,L 369,L 657,L 704385646674],L 188982231122]),
  M4 (S [S [S [L 2265,S [L 326447399186,L 1975701210002],L 515470004634,L 2439556632986,L 465,L 465,L 515470000594],S [S [L 9681003872530,L 1941472805202],L 465,L 465,L 498227220890,L 2265,L 2422391439698,L 2439557153106],S [L 2265,L 2422372569498,L 979263558042,L 2422377283922,L 4827554251218,L 465,L 465],L 337,L 657],L 145]) (L 113) (L 113) (S [S [S [L 2265,L 120262230930,L 103153144218,L 497,L 465,L 465,L 103153140178],L 120262230354,L 120262230354,L 337,L 657],L 145]),
  MU,
  M4 (S [S [S [S [L 9681003872338,L 4836142088274],L 465,L 465,L 498218832282,L 2265,L 2422391439442,L 2439557152850],L 395148001362,L 395148525650,L 657,L 337],S [S [L 2265,L 913,L 4505,L 4505,L 465,L 4497,L 2422376759378],L 337,L 189000056914,L 188989571154,L 377978617938]]) (S [S [S [L 120406671442,L 465,L 465,L 498218832282,L 2265,L 2422391439442,L 2439557152850],L 120270094418,L 120270618706,L 657,L 337],S [S [L 2265,L 913,L 4505,L 4505,L 465,L 4497,L 2422376759378],L 337,L 120280580178,L 120270094418,L 377978617938]]) (S [S [S [L 120406671442,L 465,L 465,L 498218832282,L 2265,L 2422391439442,L 2439557152850],L 120270094418,L 120270618706,L 657,L 337],S [S [L 2265,L 913,L 4505,L 4505,L 465,L 4497,L 2422376759378],L 337,L 120280580178,L 120270094418,L 377978617938]]) (S [S [S [L 120406671442,L 465,L 465,L 498218832282,L 2265,L 2422391439442,L 2439557152850],L 120270094418,L 120270618706,L 657,L 337],L 188982231122]),
  M4 (S [S [S [L 2265,L 913,L 4505,L 4505,L 465,L 4497,L 515470000594],L 337,S [L 2265,L 2422372569498,L 4505,L 2257,L 465,L 465,L 945],L 689,L 395148526226],S [S [L 2265,L 498220929434,L 979257266586,L 189052485778,L 515425960082,L 465,L 465],L 188990095506,L 657,L 337,L 188989571218]]) (S [S [S [L 2265,L 913,L 4505,L 4505,L 465,L 4497,L 515470000594],L 337,L 395140661586,L 689,L 120270619282],S [S [L 2265,L 498220929434,L 979257266586,L 120333009042,L 515425960082,L 465,L 465],L 120270618770,L 657,L 337,L 120270094482]]) (S [S [S [L 2265,L 913,L 4505,L 4505,L 465,L 4497,L 103153140178],L 337,L 120262230354,L 689,L 377960268434],L 120262230162]) (S [S [S [L 2265,L 913,L 4505,L 4505,L 465,L 4497,L 103153140178],L 337,L 120262230354,L 120262230354,L 377960268434],L 120262230162]),
  M4 (S [S [S [L 2265,L 498218832282,L 498218832282,L 2456795218002,L 515425960018,L 465,L 465],S [L 2265,L 515425960018,L 465,L 4505,L 4827617165394,L 979267747922,L 2422376759378],L 337,L 337,L 395148001362],L 145]) (S [S [S [L 2265,L 498218832282,L 498218832282,L 120333008978,L 515425960018,L 465,L 465],L 395140661330,L 337,L 337,L 120270094418],L 145]) (L 120262230098) (L 120262230098)
]
def cert_cC : List M1Cert := [
  M3 (S [S [L 281,L 273],L 145]),
  MU,
  M4 (S [S [S [L 1337,L 337,L 12058978,L 665,S [L 537,L 529]],L 273],S [S [L 5768474,L 5767826,L 1305,L 665,L 337],S [L 665,L 1337,L 5768466,L 5767826,L 337]]]) (S [S [S [L 1337,L 337,L 3670370,L 665,L 42467442],L 273],S [S [L 3671322,L 3670674,L 1305,L 665,L 337],L 9961586]]) (L 3670114) (L 113),
  M4 (S [S [S [S [L 537,L 561],L 11534674,L 1305,L 665,L 337],S [L 665,L 337,L 9962770,L 11534674,L 337]],L 145]) (L 113) (L 113) (L 3670114),
  MU,
  M4 (S [S [S [L 665,L 12058962,L 11534994,S [L 17301842,S [L 1617,L 105644370,L 1625,L 106692946,L 52953426]],L 337],L 9961746],L 145]) (S [S [S [L 665,L 12058962,L 11534994,L 3670354,L 337],L 3670290],L 145]) (L 3670114) (L 113),
  MU,
  M4 (S [S [S [S [L 84672594,L 84410450],L 1305,L 1305,L 11010130,L 21495890],L 8912978],L 5767250]) (L 113) (L 113) (L 3670098),
  M4 (S [S [S [L 1305,L 1305,L 657,S [L 529,L 84410738],L 22544722],S [L 9961842,L 1305,L 9962770,L 337,L 657]],L 5767314]) (S [S [S [L 1305,L 1305,L 657,S [L 529,L 84410738],L 22544722],S [L 9961842,L 1305,L 9962770,L 337,L 657]],S [S [S [L 2617,L 17301650],L 21495954,L 337,L 1297,L 21495954],L 9961618]]) (S [S [S [L 1305,L 1305,L 657,L 12058722,L 3146066],L 9961570],L 3145874]) (L 3670114),
  M4 (S [S [S [S [L 2617,L 17301586],L 11010130,L 337,L 1297,L 21495890],L 9961554],L 177]) (L 3670098) (L 97) (L 97),
  M4 (S [S [S [S [S [L 3257,L 52955674,L 84674130,L 3225,L 1625],L 18352658],L 1305,L 21496146,L 337,L 657],L 273],S [S [L 1305,L 1305,L 11534994,L 11534674,L 337],L 5767442]]) (S [S [S [S [L 3672602,L 3672594],L 1305,L 21496146,L 337,L 657],L 273],S [S [L 1305,L 1305,L 11534994,L 11534674,L 337],L 3670290]]) (S [S [S [S [L 3672602,L 3672594],L 1305,L 21496146,L 337,L 657],L 273],S [S [L 1305,L 1305,L 11534994,L 11534674,L 337],L 3670290]]) (L 113),
  M4 (S [S [S [L 1305,L 1305,L 11534994,L 12058962,L 337],L 9961746],L 145]) (S [S [S [L 1305,L 1305,L 11534994,L 3670354,L 337],L 3670290],L 145]) (L 3670114) (L 3670114),
  MU,
  M4 (S [S [S [S [L 84672594,L 84410450],L 11534418,L 337,L 11010130,L 21495890],L 8912978],L 5767250]) (L 113) (L 113) (S [S [S [S [L 84672594,L 84410450],L 11534418,L 337,L 11010130,L 21495890],L 8912978],L 177]),
  M4 (S [S [S [L 1305,S [L 18350418,S [L 3225,L 1617,L 211550546,L 52953426,L 105382226]],L 11534994,L 337,L 42467666],L 273],L 5767314]) (S [S [S [L 1305,L 3670354,L 11534994,L 337,L 42467666],L 273],L 3670162]) (S [S [S [L 1305,L 3670354,L 11534994,L 337,L 42467666],L 273],L 3670162]) (S [S [S [L 1305,L 3670354,L 11534994,L 337,L 42467666],L 273],L 3670162]),
  M4 (S [S [S [L 1305,L 11010130,L 11010130,L 42467410,L 337],L 9961554],L 145]) (S [S [S [L 1305,L 11010130,L 11010130,L 42467410,L 337],L 9961554],L 145]) (L 3145810) (L 3145810),
  MU,
  M4 (S [S [S [S [S [L 1625,L 84678970,L 52955674,L 52955674,L 52955674],L 529],L 337,L 11534994,L 369,L 42467666],L 9961746],L 177]) (S [S [S [S [L 3672602,L 529],L 337,L 11534994,L 369,L 42467666],L 3670290],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [L 211550290,L 52953170,L 105381970,L 3225,L 1617],L 17301586],L 11010130,L 337,L 42467410,L 11010130],L 9961554],L 4718674]) (L 3670098) (L 3145810) (L 113),
  M4 (S [S [S [S [L 2624026,L 84410450],L 12058706,L 11010130,L 337,L 21495890],L 273],S [S [S [L 2585,L 84410450],L 22544466,L 657,L 11010130,L 337],L 8912978]]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [L 2585,L 18352658],S [L 18350450,S [L 3225,L 12060242,L 6457,L 6425,L 12061842]],L 657,L 12058962,L 337],L 9961746],L 145]) (S [S [S [S [L 2585,L 3672594],L 12058738,L 657,L 3670354,L 337],L 3670290],L 145]) (L 3670114) (S [S [S [S [L 2585,L 3148306],L 12058722,L 657,L 3146066,L 337],L 3146002],L 145]),
  MU,
  M4 (S [S [S [S [S [L 2627898,L 6457,L 52953170,L 3225,L 54001746],L 84410450],L 369,L 11010130,L 42467410,L 657],L 305],L 5767250]) (S [S [S [S [S [L 2627898,L 6457,L 52953170,L 3225,L 54001746],L 84410450],L 369,L 11010130,L 42467410,L 657],L 305],S [S [S [S [L 211552794,L 53479962,L 1617,L 52955674,L 52955674],L 17301586],L 21495890,L 369,L 11010130,L 42467410],L 8912978]]) (S [S [S [S [S [L 2627898,L 6457,L 52953170,L 3225,L 54001746],L 84410450],L 369,L 11010130,L 42467410,L 657],L 305],S [S [S [S [L 211552794,L 53479962,L 1617,L 52955674,L 52955674],L 17301586],L 21495890,L 369,L 11010130,L 42467410],L 8912978]]) (L 3670098),
  M4 (S [S [S [S [S [L 211552794,L 53479962,L 1617,L 52955674,L 52955674],L 84410898],L 12058962,L 12058978,L 12058962,L 22545682],L 9961746],S [S [S [S [L 6457,L 6425,L 421268626,L 3225,L 5768786],L 529],L 657,L 5767506,L 1297,L 21496146],S [L 5767522,L 21496146,L 5768466,L 657,L 42467666]]]) (L 113) (L 113) (L 3670114),
  M4 (S [S [S [S [S [L 6457,L 6425,L 421268626,L 3225,L 210241106],L 529],L 337,L 12058962,L 1297,L 21496146],S [L 9961842,L 21496146,L 9962770,L 337,L 42467666]],L 5767314]) (S [S [S [S [S [L 6457,L 6425,L 421268626,L 3225,L 3671634],L 529],L 337,L 3670354,L 1297,L 21496146],L 9961586],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [L 2624026,L 85459026],L 11534418,L 337,L 11010130,L 22544466],L 8912978],L 5767250]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [L 2585,L 2577],L 12058962,L 11534994,L 337,L 42467666],L 273],S [S [S [S [L 4721818,L 4725018,L 105382034,L 54001810,L 52953234],L 18350226],L 22544530,L 11010194,L 42467474,L 337],S [L 11534482,L 337,L 42467474,L 22544530,L 11010194]]]) (S [S [S [S [L 2585,L 2577],L 3670354,L 11534994,L 337,L 42467666],L 273],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [L 2624666,L 2627866,L 105381970,L 54001746,L 52953170],L 18350162],L 11534418,L 11010130,L 42467410,L 337],L 9961554],L 145]) (L 3670098) (L 3145810) (L 3145810),
  MU,
  M4 (S [S [S [S [S [L 6457,L 105383522,L 421267026,L 52959514,L 54003282],L 84410898],L 12058962,L 11534994,L 369,L 22544722],S [L 369,L 9961810,L 9962770,L 42467666,L 11534994]],L 177]) (S [S [S [S [S [L 6457,L 105383522,L 421267026,L 52959514,L 54003282],L 84410898],L 12058962,L 11534994,L 369,L 22544722],S [L 369,L 9961810,L 9962770,L 42467666,L 11534994]],S [S [S [S [L 3225,L 4725018,L 3217,L 210501778,L 52953234],L 17301650],L 21495954,L 11010194,L 42467474,L 657],L 305]]) (S [S [S [S [S [L 6457,L 53477474,L 421267026,L 52959514,L 3147346],L 84410898],L 3146066,L 3146386,L 369,L 3146066],L 9961570],L 3145874]) (L 3670114),
  M4 (S [S [S [S [S [L 3225,L 2627866,L 3217,L 210501714,L 52953170],L 17301586],L 11010130,L 11010130,L 42467410,L 657],L 9961554],L 5767250]) (L 3670098) (L 3145810) (L 113),
  M4 (S [S [S [S [L 2585,L 2609],L 12058978,L 21496146,L 42467666,L 22545042],L 9961746],S [S [S [L 2585,L 529],L 657,L 11534994,L 11534674,L 42467666],L 5767442]]) (S [S [S [S [L 2585,L 2609],L 3670370,L 21496146,L 42467666,L 3670674],L 3670290],S [S [S [L 2585,L 529],L 657,L 11534994,L 11534674,L 42467666],L 3670290]]) (S [S [S [S [L 2585,L 2609],L 3670370,L 21496146,L 42467666,L 3670674],L 3670290],S [S [S [L 2585,L 529],L 657,L 11534994,L 11534674,L 42467666],L 3670290]]) (S [S [S [S [L 2585,L 2609],L 3670370,L 21496146,L 42467666,L 3670674],L 3670290],L 5767282]),
  M4 (S [S [S [S [L 2585,L 529],L 337,L 11534994,L 12058962,L 42467666],L 9961746],L 5767314]) (S [S [S [S [L 2585,L 529],L 337,L 11534994,L 3670354,L 42467666],L 3670290],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [L 2624666,L 2627866,L 105381970,L 210501714,L 52953170],L 17301586],L 11010130,L 337,L 43515986,L 11010130],L 9961554],L 4718674]) (L 3670098) (L 3145810) (L 3145810),
  M4 (S [S [S [S [L 2585,L 84410450],L 11534418,L 11010130,L 337,L 21495890],L 273],L 5767250]) (L 3670098) (L 3670098) (S [S [S [S [L 2585,L 84410450],L 11534418,L 11010130,L 337,L 21495890],L 273],L 5767250]),
  M4 (S [S [S [S [L 2585,L 84410898],S [L 18350418,L 85459282],L 11534994,L 12058962,L 337],S [L 12058898,L 337,L 43516178,L 11010322,L 21496082]],L 145]) (S [S [S [S [L 2585,L 84410898],L 3670354,L 11534994,L 3670354,L 337],L 3670290],L 145]) (S [S [S [S [L 2585,L 84410898],L 3670354,L 11534994,L 3670354,L 337],L 3670290],L 145]) (S [S [S [S [L 2585,L 84410898],L 3670354,L 11534994,L 3670354,L 337],L 3670290],L 145]),
  MU,
  M4 (S [S [S [S [S [L 210501714,L 2627866,L 2634298,L 52953170,L 1649],L 84410450],L 369,L 11010130,L 11010130,L 21495890],L 305],L 5767250]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [L 3225,L 53480594,L 52965946,L 52959514,L 54003282],L 84410898],L 369,L 657,L 12058962,L 42467666],L 305],L 5767314]) (L 113) (L 113) (L 3670114),
  M4 (S [S [S [S [S [L 421265490,L 2627866,L 2634298,L 2627866,L 52953170],L 17301586],L 11010130,L 11010130,L 42467410,L 11010130],L 9961554],L 4718674]) (L 113) (L 113) (L 3145810),
  M4 (S [S [S [S [S [L 421265490,L 6425,L 105381970,L 1617,L 210239570],L 2577],L 12058706,L 11010130,L 11010130,L 657],L 8912978],S [S [S [S [L 3225,L 105381970,L 12857,L 52953170,S [S [L 10297,L 10257],L 34078802]],L 84410450],L 22544466,L 21495890,L 11010130,L 11010130],L 8912978]]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [L 3225,L 53480594,L 12857,L 54003282,S [S [L 10297,L 10257],L 52954130]],L 18352658],S [L 18350450,L 85459314],L 12059282,L 12058962,L 42467666],L 9961746],L 5767314]) (S [S [S [S [S [L 3225,L 53480594,L 12857,L 3671634,L 3671634],L 3672594],L 12058738,L 3670674,L 3670354,L 42467666],L 3670290],L 3670162]) (L 3670114) (S [S [S [S [S [L 3225,L 3148946,L 12857,L 3147346,L 3147346],L 3148306],L 12058722,L 3146386,L 3146066,L 42467666],L 3146002],L 3145874]),
  M4 (S [S [S [S [S [L 3225,L 52953170,L 2634298,L 2627866,L 210239570],L 529],L 337,L 12058706,L 42467410,L 11010130],S [L 12058706,L 11010130,L 43515986,L 337,L 1297]],L 4718674]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [L 210501714,L 2627866,L 2634298,L 52953170,L 210239570],L 84410450],L 11534418,L 337,L 42467410,L 21495890],L 9961554],L 5767250]) (S [S [S [S [S [L 210501714,L 2627866,L 2634298,L 52953170,L 210239570],L 84410450],L 11534418,L 337,L 42467410,L 21495890],L 9961554],S [S [S [S [L 3225,L 105381970,L 12857,L 6425,L 52953170],L 17301586],L 21495890,L 11534418,L 337,L 1297],L 273]]) (S [S [S [S [S [L 210501714,L 2627866,L 2634298,L 52953170,L 210239570],L 84410450],L 11534418,L 337,L 42467410,L 21495890],L 9961554],S [S [S [S [L 3225,L 105381970,L 12857,L 6425,L 52953170],L 17301586],L 21495890,L 11534418,L 337,L 1297],L 273]]) (L 3670098),
  M4 (S [S [S [S [S [L 3225,L 53480594,L 12857,L 6425,L 54003282],L 84410898],L 12058962,L 12058978,L 337,L 1297],L 273],S [S [S [S [L 3225,L 1617,L 420229690,L 53483802,L 210241106],L 5767698],L 5767826,L 5767506,L 11535634,L 337],S [L 5767522,L 337,L 5768466,L 5767826,L 42467666]]]) (S [S [S [S [S [L 3225,L 53480594,L 12857,L 6425,L 3671634],L 84410898],L 12058962,L 3670370,L 337,L 1297],L 273],S [S [S [S [L 3225,L 1617,L 420229690,L 53483802,L 210241106],L 3670546],L 3670674,L 12058962,L 11535634,L 337],L 9961586]]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [L 3225,L 1617,L 420229690,L 53483802,L 210241106],L 18350610],L 11534674,L 12058962,L 12059922,L 337],S [L 9961842,L 337,L 9962770,L 11534674,L 42467666]],L 145]) (S [S [S [S [S [L 3225,L 1617,L 420229690,L 53483802,L 210241106],L 3670546],L 11534674,L 3670354,L 3671314,L 337],L 9961586],L 145]) (L 3670114) (L 3670114),
  MU,
  M4 (S [S [S [S [S [L 420229690,L 420218466,L 106436882,L 52959514,L 54003282],L 84410898],L 12058962,L 11534994,L 43516242,L 42467666],L 9961746],S [S [S [S [L 4731450,L 6425,L 12857,L 54001810,L 52953234],L 561],L 22544530,L 689,L 1297,L 11010194],S [L 11534482,L 11010194,L 42467474,L 22544530,L 689]]]) (S [S [S [S [S [L 420229690,L 420218466,L 3676434,L 52959514,L 3671634],L 84410898],L 3670354,L 11534994,L 3670354,L 42467666],L 3670290],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [L 2634298,L 6425,L 12857,L 54001746,L 52953170],L 561],L 11534418,L 369,L 1297,L 11010130],L 9961554],L 4718674]) (L 3670098) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [L 210514490,L 52953170,L 12857,L 52953170,L 210239570],L 84410450],L 11534418,L 21495890,L 369,L 21495890],L 8912978],L 177]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [L 210514490,L 420220050,L 210241106,L 52959514,L 1617],L 84410898],L 12058962,L 11534994,L 43516274,L 22544722],S [L 9961842,L 9961810,L 1297,L 42467666,L 11534994]],L 5767314]) (S [S [S [S [S [L 210514490,L 420220050,L 210241106,L 52959514,L 1617],L 84410898],L 12058962,L 11534994,L 43516274,L 22544722],S [L 9961842,L 9961810,L 1297,L 42467666,L 11534994]],S [S [S [S [L 420216978,L 6425,L 420216978,L 6425,L 52953234],L 17301650],L 21495954,L 11010194,L 42467474,L 21495954],L 9961618]]) (S [S [S [S [S [L 210514490,L 420220050,L 3147346,L 52959514,L 1617],L 84410898],L 3146066,L 3146386,L 12058722,L 3146066],L 9961570],L 3145874]) (L 113),
  M4 (S [S [S [S [S [L 420216914,L 6425,L 420216914,L 6425,L 52953170],L 17301586],L 11010130,L 11010130,L 42467410,L 21495890],L 9961554],L 5767250]) (L 3670098) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [L 12857,L 6425,L 12825,L 53478994,L 54008082],L 18352658],L 12058978,L 657,L 42467666,L 22545042],L 9961746],S [S [S [S [L 210514490,L 420220050,L 210241106,L 5773594,L 5768786],L 5767698],L 5767826,L 11534994,L 11534674,L 42467666],L 5767442]]) (S [S [S [S [S [L 12857,L 6425,L 12825,L 53478994,L 3676434],L 3672594],L 3670370,L 657,L 42467666,L 3670674],L 3670290],S [S [S [S [L 210514490,L 420220050,L 210241106,L 3676442,L 3671634],L 3670546],L 3670674,L 11534994,L 11534674,L 42467666],L 3670290]]) (S [S [S [S [S [L 12857,L 6425,L 12825,L 53478994,L 3676434],L 3672594],L 3670370,L 657,L 42467666,L 3670674],L 3670290],S [S [S [S [L 210514490,L 420220050,L 210241106,L 3676442,L 3671634],L 3670546],L 3670674,L 11534994,L 11534674,L 42467666],L 3670290]]) (S [S [S [S [S [L 12857,L 6425,L 12825,L 53478994,L 3676434],L 3672594],L 3670370,L 657,L 42467666,L 3670674],L 3670290],L 5767282]),
  M4 (S [S [S [S [S [L 210514490,L 420220050,L 210241106,L 54008090,L 54003282],L 85459474],L 12058962,L 11534994,L 12058962,L 42467666],L 9961746],L 5767314]) (S [S [S [S [S [L 210514490,L 420220050,L 210241106,L 3676442,L 3671634],L 3670546],L 3670354,L 11534994,L 3670354,L 42467666],L 3670290],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [L 2634298,L 6425,L 420216914,L 2627866,L 52953170],L 17301586],L 11010130,L 11010130,L 43515986,L 657],L 9961554],L 4718674]) (L 3670098) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [L 210514490,L 6425,L 1617,L 52953170,S [L 840695890,L 34078802]],L 84410450],L 11534418,L 11010130,L 11010130,L 21495890],L 8912978],L 5767250]) (L 3670098) (L 3670098) (S [S [S [S [S [L 210514490,L 6425,L 1617,L 52953170,S [L 840695890,L 34078802]],L 84410450],L 11534418,L 11010130,L 11010130,L 21495890],L 8912978],L 5767250]),
  M4 (S [S [S [S [S [L 12857,L 3217,L 106432082,L 6425,L 419956338],L 529],L 337,L 11534994,L 12058962,L 42467666],S [L 12058898,L 8913234,L 43516178,L 337,L 21496082]],L 5767314]) (S [S [S [S [S [L 12857,L 3217,L 3671634,L 6425,L 54001778],L 529],L 337,L 11534994,L 3670354,L 42467666],L 3670290],L 3670162]) (S [S [S [S [S [L 12857,L 3217,L 3671634,L 6425,L 54001778],L 529],L 337,L 11534994,L 3670354,L 42467666],L 3670290],L 3670162]) (S [S [S [S [S [L 12857,L 3217,L 3671634,L 6425,L 54001778],L 529],L 337,L 11534994,L 3670354,L 42467666],L 3670290],L 3670162]),
  M4 (S [S [S [S [S [L 2634298,L 52953170,L 2634266,L 2627866,L 52953170],L 17301586],L 353,L 337,L 42467410,L 11010130],L 9961554],L 4718674]) (S [S [S [S [S [L 2634298,L 52953170,L 2634266,L 2627866,L 52953170],L 17301586],L 353,L 337,L 42467410,L 11010130],L 9961554],L 4718674]) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [L 2627866,L 54001746,L 2634266,L 52953170,L 210239570],L 84410450],L 11534418,L 353,L 337,L 21495890],L 273],L 5767250]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [L 210514490,L 105394714,L 210241106,L 52959514,L 54003282],L 84410898],L 12058962,L 11534994,L 12058962,L 337],L 9961746],L 145]) (S [S [S [S [S [L 210514490,L 105394714,L 210241106,L 52959514,L 3671634],L 84410898],L 3670354,L 11534994,L 3670354,L 337],L 3670290],L 145]) (L 97) (L 97)
]
def cert_cD : List M1Cert := [
  M3 (S [S [L 281,S [S [L 473,L 473,L 465,L 465,L 953,L 489,L 465],S [L 953,L 489,L 465,L 473,L 473,L 465,L 465]]],L 145]),
  M4 (S [S [S [S [L 473,L 473,L 465,L 465,L 1849,L 1817,L 465],S [L 1849,L 1817,L 465,L 473,L 473,L 465,L 465]],L 273],L 177]) (L 113) (L 113) (L 113),
  M4 (S [S [S [L 537,L 561],L 273],L 145]) (S [S [S [L 537,L 561],L 273],L 145]) (L 97) (L 97),
  MU,
  MU,
  M4 (S [S [S [S [L 1849,L 1817,L 465,L 3641,L 921,L 1817,L 59245026],L 529],L 273],L 177]) (L 113) (L 113) (S [S [S [S [L 1849,L 1817,L 465,L 3641,L 921,L 1817,L 15728738],L 529],L 273],L 177]),
  M4 (S [S [S [S [L 921,L 3641,L 921,L 465,L 465,L 913,L 465],L 529],L 305],L 145]) (S [S [S [S [L 921,L 3641,L 921,L 465,L 465,L 913,L 465],L 529],L 305],L 145]) (L 3670114) (L 113),
  MU,
  M4 (S [S [S [S [L 921,L 1817,L 465,L 3641,L 465,L 1817,L 1809],L 529],L 273],L 145]) (S [S [S [S [L 921,L 1817,L 465,L 3641,L 465,L 1817,L 1809],L 529],L 273],L 145]) (S [S [S [S [L 921,L 1817,L 465,L 3641,L 465,L 1817,L 1809],L 529],L 273],L 145]) (L 3670114),
  MU,
  MU,
  M4 (S [S [S [S [L 3641,L 465,L 59245010,L 16256538,L 15729106,L 1817,L 497],L 561],L 9961746],L 145]) (L 113) (L 113) (L 3670114),
  MU,
  M4 (S [S [S [S [L 1817,L 118227026,L 15204434,L 59244626,L 1817,L 465,L 15204434],S [L 1817,L 465,L 3641,L 1817,L 117964882,L 15204434,L 59244626]],L 8912978],L 177]) (S [S [S [S [L 1817,L 118227026,L 15204434,L 59244626,L 1817,L 465,L 15204434],S [L 1817,L 465,L 3641,L 1817,L 117964882,L 15204434,L 59244626]],L 8912978],S [S [S [L 3641,L 1817,L 3609,L 3609,L 465,L 15204434,L 59244626],L 529],L 305]]) (S [S [S [S [L 1817,L 118227026,L 15204434,L 59244626,L 1817,L 465,L 15204434],S [L 1817,L 465,L 3641,L 1817,L 117964882,L 15204434,L 59244626]],L 8912978],S [S [S [L 3641,L 1817,L 3609,L 3609,L 465,L 15204434,L 59244626],L 529],L 305]]) (L 113),
  M4 (S [S [S [S [L 3641,L 1817,L 3609,L 3609,L 465,L 117965266,L 15730450],L 529],L 305],S [S [S [L 118227090,L 1817,L 497,L 3609,L 15204498,L 29884562,L 30933138],L 17301650],S [S [L 1817,L 465,L 3641,L 3609,L 117964946,L 117964946,L 59244690],L 18350226]]]) (S [S [S [S [L 3641,L 1817,L 3609,L 3609,L 465,L 3670482,L 15730450],L 529],L 305],L 3670162]) (S [S [S [S [L 3641,L 1817,L 3609,L 3609,L 465,L 3670482,L 15730450],L 529],L 305],L 3670162]) (L 113),
  M4 (S [S [S [S [L 118227026,L 1817,S [L 7225,S [S [L 135004242,L 134742098],L 67633234]],L 3609,L 15204434,L 29884498,L 15728722],L 17301586],L 9961554],L 5767250]) (L 113) (L 113) (L 3145810),
  M4 (S [S [S [S [L 1817,L 913,L 465,L 1809,L 1817,L 913,L 465],L 561],L 273],S [S [S [L 1817,L 465,L 15207962,L 3609,L 117965282,L 465,L 5768978],L 18350258],L 5767442]]) (S [S [S [S [L 1817,L 913,L 465,L 1809,L 1817,L 913,L 465],L 561],L 273],S [S [S [L 1817,L 465,L 15207962,L 3609,L 117965282,L 465,L 3671826],S [L 15732250,L 465,L 3671826,L 1817,L 465,L 59245010,L 15729554]],L 3670290]]) (S [S [S [S [L 1817,L 913,L 465,L 1809,L 1817,L 913,L 465],L 561],L 273],S [S [S [L 1817,L 465,L 15207962,L 3609,L 117965282,L 465,L 3671826],S [L 15732250,L 465,L 3671826,L 1817,L 465,L 59245010,L 15729554]],L 3670290]]) (S [S [S [S [L 1817,L 913,L 465,L 1809,L 1817,L 913,L 465],L 561],L 273],L 5767282]),
  M4 (S [S [S [S [L 1817,L 465,L 15207962,L 3609,L 117965282,L 465,L 15730450],S [L 15732250,L 465,L 15730450,L 1817,L 465,L 59245010,L 18350994]],S [S [S [L 236716306,L 1073],L 29884690,L 8916506,L 465,L 1817,L 1841,L 465],S [L 1817,L 1841,L 3609,S [L 235667730,S [L 67633426,S [L 135004434,L 134742290]]],L 29884690,L 15728914,L 465]]],L 145]) (S [S [S [S [L 1817,L 465,L 15207962,L 3609,L 117965282,L 465,L 15730450],L 18350194],L 3670290],L 145]) (L 3670114) (L 3670114),
  MU,
  M4 (S [S [S [S [S [L 236716114,L 1073],L 29884498,L 2625050,L 465,L 1817,L 465,L 15204434],L 18350162],L 9961554],S [S [S [L 1817,L 913,L 3609,L 3609,L 465,L 3601,L 1809],L 529],L 273]]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [L 1817,L 913,L 3609,L 3609,L 465,L 3601,L 1809],L 529],L 273],S [S [S [L 5770778,L 465,L 5768978,L 3609,L 5767634,L 15729554,L 117965714],L 5767698],S [S [L 1817,L 465,L 3609,L 15729554,L 117965714,L 5770770,L 465],L 561]]]) (S [S [S [S [L 1817,L 913,L 3609,L 3609,L 465,L 3601,L 1809],L 529],L 273],S [S [S [L 3673626,L 465,L 3671826,L 3609,L 3670482,L 15729554,L 3670930],L 3670546],L 9961586]]) (L 3670114) (S [S [S [S [L 1817,L 913,L 3609,L 3609,L 465,L 3601,L 1809],L 529],L 273],L 5767266]),
  M4 (S [S [S [S [S [L 236719642,L 35130906],L 465,S [L 235669266,L 35129106],L 3609,S [S [L 2073,L 2097],L 35127762],L 15729554,L 117965266],L 18350610],L 305],L 145]) (S [S [S [S [L 3673626,L 465,L 3671826,L 3609,L 3670482,L 15729554,L 117965266],L 3670546],L 305],L 145]) (L 97) (L 97),
  MU,
  M4 (S [S [S [S [L 1817,L 465,L 3609,L 16253842,L 117965266,L 465,L 15730450],S [L 16253394,L 465,L 59245074,L 1817,L 465,L 17301970,L 29884946]],L 9961746],L 145]) (S [S [S [S [L 1817,L 465,L 3609,L 16253842,L 117965266,L 465,L 15730450],S [L 16253394,L 465,L 59245074,L 1817,L 465,L 17301970,L 29884946]],L 9961746],L 145]) (S [S [S [S [L 1817,L 465,L 3609,L 3146642,L 3146194,L 465,L 3147538],L 3146258],L 3146002],L 145]) (L 3670114),
  MU,
  M4 (S [S [S [S [S [L 235667538,L 34078802],L 2625050,L 3609,L 465,L 15728722,L 497,L 1809],L 561],L 8912978],L 177]) (L 3670098) (L 3670098) (S [S [S [S [S [L 235667538,L 34078802],L 2625050,L 3609,L 465,L 15728722,L 497,L 1809],L 561],L 8912978],L 5767250]),
  M4 (S [S [S [S [L 3609,L 29884882,L 465,L 3609,L 15729106,L 497,S [L 16260122,L 1073]],L 18350610],L 273],L 177]) (S [S [S [S [L 3609,L 29884882,L 465,L 3609,L 15729106,L 497,L 16253042],L 3670546],L 273],L 3670162]) (L 3670114) (L 113),
  M4 (S [S [S [S [S [L 2628666,L 35127378],L 465,L 59244626,L 3609,L 497,L 29884498,L 15204434],L 18350162],S [S [L 2625050,L 15204434,L 3609,L 29884498,L 15204434,L 117964882,L 465],L 17301586]],L 145]) (L 3670098) (L 3145810) (L 113),
  MU,
  M4 (S [S [S [S [S [L 7225,L 34082330],L 29884882,L 3609,L 16253842,L 497,L 117965266,L 15730450],L 18350610],S [S [S [L 7225,L 7185],L 3609,L 497,L 1841,L 15732242,L 9963282,L 29884882],S [L 15732250,L 9963282,L 3609,S [L 7193,L 235405618],L 117965714,L 497,L 1841]]],S [S [S [L 3609,L 3609,L 16253074,L 913,L 15204498,L 29884562,L 117964946],L 17301650],S [S [L 16253074,L 913,L 3609,L 29884562,L 30933138,L 117964946,L 1809],L 561]]]) (L 113) (L 113) (S [S [S [S [L 3673626,L 29884882,L 3609,L 3670930,L 15729106,L 117965266,L 15730450],L 3670546],S [S [L 497,L 3609,L 15729106,L 1841,L 15732242,L 3671826,L 29884882],L 18350194]],L 177]),
  M4 (S [S [S [S [L 3609,L 3609,L 60293202,L 913,L 15204434,L 29884498,L 15728722],L 17301586],L 305],L 5767250]) (L 3670098) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [L 7225,L 7185],L 3609,S [L 235667922,L 34079186],L 1841,L 15732242,L 15729554,L 117965266],S [L 15732250,L 15729554,L 3609,L 119013938,L 117965714,L 117965266,L 1841]],L 9961746],S [S [S [S [L 7225,L 1041],L 913,L 3609,L 15729554,L 15732242,L 117965266,L 1809],L 561],L 5767442]]) (L 113) (L 113) (S [S [S [S [S [L 7225,L 7185],L 3609,L 497,L 1841,L 15732242,L 15729554,L 117965266],L 18350194],L 3670290],L 177]),
  M4 (S [S [S [S [S [L 7225,L 1041],L 913,L 3609,L 60294034,L 15732242,L 117965266,L 1809],L 561],S [S [S [L 235667730,L 34078994],L 29884690,L 3609,L 15204626,L 481,L 60293394,L 913],S [L 3609,L 60293394,L 913,L 119013650,L 29884690,L 15728914,L 15204626]]],L 5767314]) (S [S [S [S [S [L 7225,L 1041],L 913,L 3609,L 3670930,L 15732242,L 117965266,L 1809],L 561],L 3670290],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [L 2625050,L 3609,L 59244626,L 29884498,L 15204434,L 913,L 3633],L 17301586],L 9961554],L 177]) (S [S [S [S [L 2625050,L 3609,L 59244626,L 29884498,L 15204434,L 913,L 3633],L 17301586],L 9961554],L 4718674]) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [L 235667538,L 34078802],L 29884498,L 3609,L 15204434,L 481,L 15204434,L 465],L 18350162],L 9961554],S [S [S [L 2625050,L 29884498,L 3609,L 913,L 15204434,L 465,L 945],L 561],L 8912978]]) (L 3670098) (L 3670098) (L 113),
  M4 (S [S [S [S [S [L 235671066,L 34082330],L 30933906,L 3609,L 913,L 117965266,L 465,L 497],L 561],L 9961746],S [S [S [L 3609,L 3609,L 1809,L 1809,L 465,L 913,L 3601],L 529],S [S [L 3609,L 15729106,L 465,L 913,L 117965714,L 5770770,L 59245010],L 5767698]]]) (S [S [S [S [L 3673626,L 3670930,L 3609,L 913,L 117965266,L 465,L 497],L 561],L 3670290],S [S [S [L 3609,L 3609,L 1809,L 1809,L 465,L 913,L 3601],L 529],L 9961586]]) (L 97) (L 97),
  M4 (S [S [S [S [L 3609,L 3609,L 1809,L 1809,L 465,L 913,L 3601],L 529],S [S [L 3609,L 9961938,L 465,L 913,L 117965266,L 9965074,L 59245010],L 9962002]],L 177]) (S [S [S [S [L 3609,L 3609,L 1809,L 1809,L 465,L 913,L 3601],L 529],L 9961586],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [L 235667538,L 1041],L 3609,L 1841,L 465,L 497,L 15204434,L 15204434],L 18350162],L 8912978],L 5767250]) (L 3670098) (L 3670098) (L 113),
  M4 (S [S [S [S [L 3609,L 30933458,L 465,L 913,L 117965266,L 117965266,L 15730450],S [L 16253394,L 3609,L 59245074,L 3633,L 17301970,L 465,L 913]],L 273],L 5767314]) (S [S [S [S [L 3609,L 30933458,L 465,L 913,L 117965266,L 117965266,L 15730450],S [L 16253394,L 3609,L 59245074,L 3633,L 17301970,L 465,L 913]],L 273],S [S [S [L 3609,L 465,L 497,L 15204498,L 15204498,L 117964946,L 913],L 17301650],L 9961618]]) (S [S [S [S [L 3609,L 3146194,L 465,L 913,L 117965266,L 117965266,L 3147538],L 3146258],L 273],L 3145874]) (L 3670114),
  M4 (S [S [S [S [L 3609,L 465,L 59244626,L 15204434,L 3633,L 117964882,L 465],L 17301586],L 9961554],L 145]) (L 113) (L 113) (L 3670098),
  MU,
  M4 (S [S [S [S [L 3609,L 29884882,L 59245010,L 60293618,L 465,L 945,L 119013874],L 529],L 9961746],L 5767314]) (S [S [S [S [L 3609,L 29884882,L 59245010,L 16253042,L 465,L 945,L 16253042],L 529],L 3670290],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [S [L 471597138,L 2097],L 35127378],L 3609,L 59244626,L 465,L 497,L 29884498,L 465],L 18350162],S [S [L 3609,L 465,L 1809,L 29884498,L 465,L 3601,L 3633],L 529]],L 4718674]) (L 3670098) (L 97) (L 97),
  M4 (S [S [S [S [S [S [L 471597138,L 68681810],L 235405394],L 3609,L 465,L 497,L 117964882,L 465,L 15204434],S [L 16253010,L 465,L 15204434,L 3633,L 117964882,L 465,L 497]],L 273],L 5767250]) (S [S [S [S [S [S [L 471597138,L 68681810],L 235405394],L 3609,L 465,L 497,L 117964882,L 465,L 15204434],S [L 16253010,L 465,L 15204434,L 3633,L 117964882,L 465,L 497]],L 273],S [S [S [L 3609,L 465,L 1809,L 29884498,L 465,L 3601,L 3633],L 529],L 9961554]]) (S [S [S [S [S [S [L 471597138,L 68681810],L 235405394],L 3609,L 465,L 497,L 117964882,L 465,L 15204434],S [L 16253010,L 465,L 15204434,L 3633,L 117964882,L 465,L 497]],L 273],S [S [S [L 3609,L 465,L 1809,L 29884498,L 465,L 3601,L 3633],L 529],L 9961554]]) (L 3670098),
  M4 (S [S [S [S [L 3609,L 465,L 1809,L 16253842,L 465,L 3601,L 3633],L 529],S [S [S [L 9968666,L 235406354],L 9962386,L 465,L 59245010,L 15732242,L 9963282,L 465],S [L 3609,L 9963282,L 465,L 119013682,L 117965714,L 465,L 59245010]]],L 145]) (L 113) (L 113) (S [S [S [S [L 3609,L 465,L 1809,L 3670930,L 465,L 3601,L 3633],L 529],S [S [L 497,L 3670930,L 465,L 59245010,L 15732242,L 3671826,L 465],L 18350194]],L 145]),
  MU,
  M4 (S [S [S [S [S [S [L 471604250,L 68688922],L 235406354],S [L 35128210,S [S [L 4121,L 4145],L 68682642]],L 465,L 59245010,L 15732242,L 15729554,L 465],L 561],L 273],S [S [S [S [L 5774362,L 235406354],L 465,L 59245010,L 1841,L 15732242,L 465,L 5768978],L 18350258],L 5767442]]) (S [S [S [S [S [L 3677210,L 235406354],L 3670930,L 465,L 59245010,L 15732242,L 15729554,L 465],L 561],L 273],S [S [S [S [L 3677210,L 235406354],L 465,L 59245010,L 1841,L 15732242,L 465,L 3671826],S [L 3609,L 465,L 3671826,L 3673618,L 465,L 59245010,L 1841]],L 3670290]]) (S [S [S [S [S [L 3677210,L 235406354],L 3670930,L 465,L 59245010,L 15732242,L 15729554,L 465],L 561],L 273],S [S [S [S [L 3677210,L 235406354],L 465,L 59245010,L 1841,L 15732242,L 465,L 3671826],S [L 3609,L 465,L 3671826,L 3673618,L 465,L 59245010,L 1841]],L 3670290]]) (S [S [S [S [S [L 3677210,L 235406354],L 3670930,L 465,L 59245010,L 15732242,L 15729554,L 465],L 561],L 273],L 5767282]),
  M4 (S [S [S [S [S [S [L 471604250,L 2097],L 235406354],L 465,L 59245010,L 1841,L 15732242,L 465,L 15730450],S [L 3609,L 465,L 15730450,L 18353682,L 465,L 59245010,L 1841]],S [S [S [L 235667730,L 34078994],L 29884690,L 15728914,L 465,L 15728914,L 60293394,L 465],S [L 15728914,L 60293394,L 465,L 119013650,L 29884690,L 117965074,L 465]]],L 145]) (S [S [S [S [S [L 3677210,L 235406354],L 465,L 59245010,L 1841,L 15732242,L 465,L 15730450],L 18350194],L 3670290],L 145]) (L 3670114) (L 3670114),
  MU,
  M4 (S [S [S [S [S [L 235667538,L 34078802],L 945,L 60293202,L 465,L 15728722,L 15204434,L 15204434],L 18350162],L 9961554],S [S [S [L 3609,L 29884498,L 465,L 913,L 15204434,L 15204434,L 59244626],L 17301586],L 273]]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [L 3609,L 30933906,L 465,L 913,L 117965266,L 117965266,L 15730450],L 18350610],L 273],S [S [S [L 3609,L 465,L 5768978,L 59245010,L 5767634,L 15729554,L 945],L 561],S [S [L 16253106,L 15729106,L 59245010,L 15729554,L 945,L 5770770,L 465],L 5767698]]]) (S [S [S [S [L 3609,L 3670930,L 465,L 913,L 117965266,L 117965266,L 15730450],L 3670546],L 273],S [S [S [L 3609,L 465,L 3671826,L 59245010,L 3670482,L 15729554,L 945],L 3670546],L 9961586]]) (L 3670114) (S [S [S [S [L 3609,L 3146642,L 465,L 913,L 117965266,L 117965266,L 3147538],L 3146258],L 273],L 5767266]),
  M4 (S [S [S [S [L 3609,L 465,S [L 59251738,L 235407122],L 59245010,S [S [L 470548946,L 67633618],L 7185],L 15729554,L 497],L 561],S [S [S [S [L 470562874,L 14353],L 9968658],L 9961938,L 59245010,L 15729554,L 497,L 9965074,L 465],L 9962002]],L 145]) (S [S [S [S [L 3609,L 465,L 3671826,L 59245010,L 3670482,L 15729554,L 497],L 561],L 9961586],L 145]) (L 3670114) (L 3670114),
  MU,
  M4 (S [S [S [S [S [S [L 470562874,L 14353],L 35134482],L 30933458,L 59245010,L 16253842,L 497,L 117965266,L 1809],S [L 497,L 15204882,L 1809,L 119013906,L 17301970,L 17301970,L 29884946]],L 9961746],L 5767314]) (S [S [S [S [S [S [L 470562874,L 14353],L 35134482],L 30933458,L 59245010,L 16253842,L 497,L 117965266,L 1809],S [L 497,L 15204882,L 1809,L 119013906,L 17301970,L 17301970,L 29884946]],L 9961746],S [S [S [S [S [L 470548626,L 67633298],L 1073],L 15204498,L 59244690,L 497,L 15204498,L 3601,L 913],L 17301650],L 9961618]]) (S [S [S [S [S [S [L 3160122,L 14353],L 35134482],L 3146194,L 59245010,L 3146642,L 497,L 117965266,L 1809],L 3146258],L 3146002],L 3145874]) (L 113),
  M4 (S [S [S [S [S [S [L 470548562,L 67633234],L 1073],L 15204434,L 59244626,L 497,L 15204434,L 3601,L 465],L 17301586],L 305],L 4718674]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [L 2628634,L 34078802],L 29884498,L 15204434,L 15204434,L 3601,L 465,L 59244626],L 18350162],L 8912978],L 5767250]) (L 113) (L 113) (S [S [S [S [S [L 2628634,L 34078802],L 29884498,L 497,L 15204434,L 3601,L 465,L 59244626],L 18350162],L 8912978],L 177]),
  M4 (S [S [S [S [S [L 7193,L 235406354],L 29884882,L 59245010,L 497,L 465,L 30933490,L 119013874],L 529],L 305],L 5767314]) (S [S [S [S [S [L 7193,L 235406354],L 29884882,L 59245010,L 497,L 465,L 16253042,L 16253042],L 529],L 305],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [S [L 2635834,L 2065],L 35127378],L 15204434,L 1809,L 465,L 16253010,L 29884498,L 15204434],L 18350162],S [S [S [L 7193,L 34078802],L 465,L 59244626,L 29884498,L 15204434,L 117964882,L 15204434],L 17301586]],L 4718674]) (L 113) (L 97) (L 97),
  M4 (S [S [S [S [S [S [L 2635834,L 68681810],L 7217],L 945,L 465,L 59244626,L 117964882,L 15204434,L 15204434],S [L 16253010,L 15204434,L 15204434,L 119013458,L 3601,L 465,L 59244626]],L 273],L 5767250]) (S [S [S [S [S [S [L 2635834,L 68681810],L 7217],L 945,L 465,L 59244626,L 117964882,L 15204434,L 15204434],S [L 16253010,L 15204434,L 15204434,L 119013458,L 3601,L 465,L 59244626]],L 273],S [S [S [S [L 7193,L 34078802],L 465,L 59244626,L 29884498,L 15204434,L 15204434,L 59244626],L 17301586],L 9961554]]) (S [S [S [S [S [S [L 2635834,L 68681810],L 7217],L 945,L 465,L 59244626,L 117964882,L 15204434,L 15204434],S [L 16253010,L 15204434,L 15204434,L 119013458,L 3601,L 465,L 59244626]],L 273],S [S [S [S [L 7193,L 34078802],L 465,L 59244626,L 29884498,L 15204434,L 15204434,L 59244626],L 17301586],L 9961554]]) (L 3670098),
  M4 (S [S [S [S [S [L 7193,L 235406354],L 465,L 60294930,L 16253842,L 15729106,L 117965266,L 15730450],L 18350610],S [S [S [L 9968666,L 7185],L 9962386,L 15729106,L 59245010,L 15732242,L 1809,L 465],S [L 9961954,L 1809,L 465,L 119013682,L 117965714,L 117965266,L 59245010]]],L 145]) (S [S [S [S [S [L 7193,L 235406354],L 465,L 3671826,L 3670930,L 15729106,L 117965266,L 15730450],L 3670546],L 9961586],L 145]) (S [S [S [S [S [L 7193,L 235406354],L 465,L 3671826,L 3670930,L 15729106,L 117965266,L 15730450],L 3670546],L 9961586],L 145]) (S [S [S [S [S [L 7193,L 235406354],L 465,L 3671826,L 3670930,L 15729106,L 117965266,L 15730450],L 3670546],S [S [L 16253042,L 3670930,L 15729106,L 59245010,L 15732242,L 1809,L 465],L 18350194]],L 145]),
  MU,
  M4 (S [S [S [S [S [S [L 235681850,L 68688922],L 7185],S [L 35128210,S [S [L 29913146,L 134742930],L 68682642]],S [L 15211546,L 34079186],L 59245010,L 15732242,L 913,L 117965266],S [L 18350562,L 913,L 16253394,L 119013938,L 117965714,L 117965266,L 59245010]],L 9961746],L 177]) (S [S [S [S [S [L 3677210,L 7185],L 3670930,L 3670482,L 59245010,L 15732242,L 913,L 117965266],L 18350194],L 3670290],S [S [S [S [L 3677210,L 235406354],L 29884882,L 59245010,L 15729554,L 3601,L 117965266,L 3671826],S [L 497,L 3670482,L 3671826,L 3673618,L 29884882,L 59245010,L 3633]],L 305]]) (S [S [S [S [S [L 3677210,L 7185],L 3670930,L 3670482,L 59245010,L 15732242,L 913,L 117965266],L 18350194],L 3670290],S [S [S [S [L 3677210,L 235406354],L 29884882,L 59245010,L 15729554,L 3601,L 117965266,L 3671826],S [L 497,L 3670482,L 3671826,L 3673618,L 29884882,L 59245010,L 3633]],L 305]]) (S [S [S [S [S [L 3677210,L 7185],L 3670930,L 3670482,L 59245010,L 15732242,L 913,L 117965266],L 18350194],L 3670290],L 5767282]),
  M4 (S [S [S [S [S [S [L 14393,L 67640346],L 235406354],L 945,L 59245010,L 60294034,L 3601,L 117965266,L 15730450],S [L 18350562,L 16253394,L 15730450,L 18353682,L 945,L 59245010,L 3633]],S [S [S [L 7193,L 34078994],L 29884690,L 1841,L 15204626,L 15728914,L 60293394,L 1809],S [L 15728914,L 60293394,L 1809,L 119013650,L 3601,L 3601,L 15204626]]],L 5767314]) (S [S [S [S [S [L 3677210,L 235406354],L 945,L 59245010,L 3670930,L 3601,L 117965266,L 15730450],L 18350194],L 3670290],L 3670162]) (L 3670114) (L 113),
  M4 (S [S [S [S [S [S [L 2635834,L 67633234],L 35127378],L 15204434,L 59244626,L 913,L 15204434,L 29884498,L 15204434],L 17301586],L 9961554],L 4718674]) (S [S [S [S [S [S [L 2635834,L 67633234],L 35127378],L 15204434,L 59244626,L 913,L 15204434,L 29884498,L 15204434],L 17301586],L 9961554],L 4718674]) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [L 7193,L 34078802],L 29884498,L 1841,L 15204434,L 15728722,L 15204434,L 1809],L 561],L 9961554],S [S [S [S [L 2628634,L 1041],L 913,L 15204434,L 29884498,L 15204434,L 497,L 59244626],L 17301586],L 8912978]]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [S [L 235681850,L 470293530],L 1041],L 913,L 60293586,L 16253842,L 117965266,L 497,L 481],L 18350610],L 9961746],L 177]) (S [S [S [S [S [L 3677210,L 1041],L 913,L 3670482,L 3670930,L 117965266,L 497,L 481],L 3670546],L 3670290],S [S [S [S [S [L 14393,L 14353],L 35127410],L 3670482,L 3671826,L 59245010,L 497,L 481,L 3633],L 3670546],L 305]]) (L 3670114) (S [S [S [S [S [L 3152922,L 1041],L 913,L 3146194,L 3146642,L 117965266,L 497,L 481],L 3146258],L 3146002],L 5767266]),
  M4 (S [S [S [S [S [S [L 14393,L 14353],L 236454962],S [L 15211546,L 235405778],S [L 7193,L 235407122],L 59245010,S [S [L 470548946,L 67633618],L 235405778],L 481,L 3633],L 18350610],S [S [S [S [L 14393,L 2065],L 7185],L 9961938,L 1809,L 481,L 3601,L 3601,L 59245010],L 9962002]],L 5767314]) (S [S [S [S [S [S [L 14393,L 14353],L 35127410],L 3670482,L 3671826,L 59245010,L 3670482,L 481,L 3633],L 3670546],L 9961586],L 3670162]) (L 3670114) (L 113),
  M4 (S [S [S [S [S [L 2628634,L 34078802],L 29884498,L 15204434,L 15204434,L 481,L 15204434,L 465],L 18350162],L 8912978],L 5767250]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [S [L 14393,L 2065],L 7185],L 30933458,L 1809,L 16253842,L 3601,L 465,L 15730450],S [L 16253394,L 465,L 59245074,L 119013906,L 17301970,L 1809,L 29884946]],L 9961746],L 5767314]) (S [S [S [S [S [S [L 14393,L 2065],L 7185],L 30933458,L 1809,L 16253842,L 3601,L 465,L 15730450],S [L 16253394,L 465,L 59245074,L 119013906,L 17301970,L 1809,L 29884946]],L 9961746],S [S [S [S [S [L 470548626,L 67633298],L 35127442],L 15204498,L 59244690,L 15204498,L 465,L 117964946,L 3601],L 529],L 9961618]]) (L 97) (L 97),
  M4 (S [S [S [S [S [S [L 470548562,L 67633234],L 35127378],L 15204434,L 59244626,L 15204434,L 465,L 117964882,L 3601],L 529],L 9961554],L 4718674]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [L 2628634,L 34078802],L 29884498,L 1841,L 465,L 117964882,L 15204434,L 59244626],L 18350162],L 305],L 5767250]) (L 3670098) (L 3670098) (S [S [S [S [S [L 2628634,L 34078802],L 29884498,L 1841,L 465,L 117964882,L 15204434,L 59244626],L 18350162],L 8912978],L 5767250]),
  M4 (S [S [S [S [S [S [L 470555674,L 2065],L 235406354],L 29884882,L 465,L 60293618,L 117965266,L 30933490,L 119013874],L 18350610],L 273],L 5767314]) (L 113) (L 113) (L 3670114),
  M4 (S [S [S [S [S [S [L 470548562,L 67633234],L 35127378],L 465,L 59244626,L 15204434,L 16253010,L 913,L 15204434],L 18350162],S [S [S [L 2628634,L 1073],L 15204434,L 59244626,L 913,L 15204434,L 1841,L 465],L 17301586]],L 145]) (L 3670098) (L 3145810) (L 3145810),
  MU,
  M4 (S [S [S [S [S [S [L 470555674,L 67640346],L 1073],L 29884882,L 60294930,L 913,L 15729106,L 945,L 1809],L 18350610],S [S [S [L 7193,L 1041],L 913,L 15729106,L 1809,L 3601,L 9963282,L 3601],S [L 9961954,L 9963282,L 29884882,L 119013682,L 913,L 117965266,L 1809]]],S [S [S [S [S [S [L 941359250,L 135790738],L 470286482],L 236454034],L 30933138,L 16253074,L 15204498,L 15204498,L 913,L 117964946],L 17301650],S [S [L 16253074,L 15204498,L 15204498,L 913,L 117964946,L 3601,L 59244690],L 18350226]]]) (S [S [S [S [S [L 3677210,L 1073],L 29884882,L 3671826,L 913,L 15729106,L 945,L 1809],L 3670546],L 9961586],L 3670162]) (S [S [S [S [S [L 3677210,L 1073],L 29884882,L 3671826,L 913,L 15729106,L 945,L 1809],L 3670546],L 9961586],L 3670162]) (S [S [S [S [S [L 3677210,L 1073],L 29884882,L 3671826,L 913,L 15729106,L 945,L 1809],L 3670546],S [S [L 16253042,L 913,L 15729106,L 1809,L 3601,L 3671826,L 3601],L 18350194]],L 3670162]),
  M4 (S [S [S [S [S [S [S [L 941359186,L 135790674],L 470286418],L 236453970],L 30933074,L 60293202,L 15204434,L 497,L 913,L 117964882],L 17301586],L 9961554],L 5767250]) (L 3670098) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [L 7193,L 1041],L 913,S [L 7193,L 1041],L 1809,L 3601,L 15729554,L 3601],S [L 18350562,L 15729554,L 16253394,L 119013938,L 913,L 117965266,L 1809]],L 305],S [S [S [S [L 5774362,L 235406354],L 29884882,L 497,L 913,L 15732242,L 3601,L 5768978],L 18350258],L 5767442]]) (S [S [S [S [S [L 7193,L 1041],L 913,L 3670482,L 1809,L 3601,L 15729554,L 3601],L 18350194],L 305],S [S [S [S [L 3677210,L 235406354],L 29884882,L 497,L 913,L 15732242,L 3601,L 3671826],S [L 3670498,L 3670482,L 3671826,L 3673618,L 29884882,L 497,L 913]],L 3670290]]) (S [S [S [S [S [L 7193,L 1041],L 913,L 3670482,L 1809,L 3601,L 15729554,L 3601],L 18350194],L 305],S [S [S [S [L 3677210,L 235406354],L 29884882,L 497,L 913,L 15732242,L 3601,L 3671826],S [L 3670498,L 3670482,L 3671826,L 3673618,L 29884882,L 497,L 913]],L 3670290]]) (S [S [S [S [S [L 7193,L 1041],L 913,L 3670482,L 1809,L 3601,L 15729554,L 3601],L 18350194],L 3670290],L 5767282]),
  M4 (S [S [S [S [S [S [L 14361,L 67640346],L 235406354],L 29884882,L 59245010,L 913,L 15732242,L 3601,L 15730450],S [L 18350562,L 16253394,L 15730450,L 18353682,L 29884882,L 59245010,L 913]],S [S [S [L 8920090,L 1041],L 913,L 15728914,L 15204626,L 15728914,L 60293394,L 8913362],S [L 15728914,L 60293394,L 8913362,L 119013650,L 913,L 117965074,L 15204626]]],L 5767314]) (L 113) (L 113) (L 3670114),
  M4 (S [S [S [S [S [S [L 470548562,L 2065],L 35127378],L 945,L 1809,L 29884498,L 3633,L 29884498,L 465],L 17301586],L 9961554],L 4718674]) (S [S [S [S [S [S [L 470548562,L 2065],L 35127378],L 945,L 1809,L 29884498,L 3633,L 29884498,L 465],L 17301586],L 9961554],L 4718674]) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [L 2628634,L 1041],L 913,L 60293202,L 15204434,L 15728722,L 465,L 15204434],L 18350162],L 9961554],S [S [S [S [L 7193,L 7217],L 29884498,L 15204434,L 29884498,L 465,L 15204434,L 1809],L 529],L 8912978]]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [L 7193,L 7217],L 30933906,L 60293586,L 16253842,L 465,L 117965266,L 1809],L 529],L 9961746],S [S [S [S [S [L 5781530,L 470288402],L 35127474],L 5767634,L 5768978,L 465,L 5767634,L 497,L 913],L 5767698],S [S [L 16253106,L 465,L 59245010,L 497,L 913,L 5770770,L 59245010],L 529]]]) (S [S [S [S [S [L 7193,L 7217],L 3670930,L 3670482,L 3670930,L 465,L 117965266,L 1809],L 529],L 3670290],S [S [S [S [S [L 3684378,L 470288402],L 35127410],L 3670482,L 3671826,L 465,L 3670482,L 497,L 913],L 3670546],L 9961586]]) (L 3670114) (S [S [S [S [S [L 7193,L 7217],L 3146642,L 3146194,L 3146642,L 465,L 117965266,L 1809],L 529],L 3146002],L 5767266]),
  M4 (S [S [S [S [S [S [S [L 941373466,L 135804954],L 470288402],L 236454962],S [L 15211546,L 235405778],S [L 7193,L 235407122],L 465,S [S [L 470548946,L 67633618],L 235405778],L 497,L 465],L 18350610],S [S [S [S [L 9975834,L 470288402],L 7185],L 465,L 59245010,L 497,L 465,L 9965074,L 59245010],L 529]],L 177]) (S [S [S [S [S [S [L 3684378,L 470288402],L 35127410],L 3670482,L 3671826,L 465,L 3670482,L 497,L 465],L 3670546],L 9961586],L 3670162]) (L 97) (L 97),
  M4 (S [S [S [S [S [L 7193,L 34078802],L 29884498,L 465,L 15204434,L 117964882,L 465,L 15204434],L 18350162],L 273],L 5767250]) (L 3670098) (L 3670098) (L 113),
  M4 (S [S [S [S [S [S [S [L 941373466,L 470552594],L 470288402],L 7185],L 465,L 59245010,L 16253842,L 465,L 117965266,L 15730450],L 529],L 9961746],L 145]) (S [S [S [S [S [S [S [L 941373466,L 470552594],L 470288402],L 7185],L 465,L 59245010,L 16253842,L 465,L 117965266,L 15730450],L 529],L 9961746],L 145]) (S [S [S [S [S [S [L 3160090,L 3147794],L 7185],L 465,L 59245010,L 3146642,L 465,L 117965266,L 3147538],L 529],L 3146002],L 145]) (L 3670114),
  MU,
  M4 (S [S [S [S [S [L 2628634,L 34078802],L 29884498,L 465,L 15204434,L 3601,L 15204434,L 59244626],L 18350162],L 273],L 5767250]) (L 3670098) (L 3670098) (S [S [S [S [S [L 2628634,L 34078802],L 29884498,L 465,L 15204434,L 3601,L 15204434,L 59244626],L 18350162],L 273],L 5767250]),
  M4 (S [S [S [S [S [L 7193,L 1041],L 465,L 59245010,L 1841,L 117965266,L 30933490,L 119013874],L 18350610],L 9961746],L 145]) (S [S [S [S [S [L 7193,L 1041],L 465,L 59245010,L 1841,L 117965266,L 16253042,L 16253042],L 3670546],L 3670290],L 145]) (L 3670114) (L 3670114),
  MU,
  M4 (S [S [S [S [S [S [S [L 941359186,L 4145],L 68681810],L 235405394],L 945,L 15204434,L 59244626,L 117964882,L 913,L 465],S [L 16253010,L 913,L 465,L 119013458,L 3601,L 15204434,L 59244626]],L 8912978],L 5767250]) (S [S [S [S [S [S [S [L 941359186,L 4145],L 68681810],L 235405394],L 945,L 15204434,L 59244626,L 117964882,L 913,L 465],S [L 16253010,L 913,L 465,L 119013458,L 3601,L 15204434,L 59244626]],L 8912978],S [S [S [S [L 2628634,L 34078802],L 15204434,L 59244626,L 29884498,L 15204434,L 465,L 59244626],L 17301586],L 9961554]]) (S [S [S [S [S [S [S [L 941359186,L 4145],L 68681810],L 235405394],L 945,L 15204434,L 59244626,L 117964882,L 913,L 465],S [L 16253010,L 913,L 465,L 119013458,L 3601,L 15204434,L 59244626]],L 8912978],S [S [S [S [L 2628634,L 34078802],L 15204434,L 59244626,L 29884498,L 15204434,L 465,L 59244626],L 17301586],L 9961554]]) (L 3670098),
  M4 (S [S [S [S [S [S [L 470555674,L 67640346],L 235406354],L 29884882,L 60294930,L 16253842,L 15729106,L 465,L 15730450],L 18350610],S [S [S [L 9968666,L 235406354],L 9962386,L 15729106,L 465,L 15732242,L 9963282,L 3601],S [L 9961954,L 9963282,L 29884882,L 119013682,L 117965714,L 117965266,L 465]]],S [S [S [S [S [S [L 941359250,L 135790738],L 470286482],L 7217],L 30933138,L 16253074,L 913,L 465,L 29884562,L 945],L 529],S [S [L 16253074,L 913,L 465,L 29884562,L 3601,L 117964946,L 59244690],L 18350226]]]) (S [S [S [S [S [L 3677210,L 235406354],L 29884882,L 3671826,L 3670930,L 15729106,L 465,L 15730450],L 3670546],L 9961586],L 3670162]) (S [S [S [S [S [L 3677210,L 235406354],L 29884882,L 3671826,L 3670930,L 15729106,L 465,L 15730450],L 3670546],L 9961586],L 3670162]) (S [S [S [S [S [L 3677210,L 235406354],L 29884882,L 3671826,L 3670930,L 15729106,L 465,L 15730450],L 3670546],S [S [L 16253042,L 3670930,L 15729106,L 465,L 15732242,L 3671826,L 3601],L 18350194]],L 3670162]),
  M4 (S [S [S [S [S [S [S [L 941359186,L 135790674],L 470286418],L 7217],L 30933074,L 60293202,L 913,L 465,L 29884498,L 497],L 529],L 9961554],L 5767250]) (L 3670098) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [S [S [L 941366298,L 134749210],L 68688922],L 235406354],S [L 35128210,S [S [L 940311442,L 134742930],L 470287250]],S [L 7193,L 34079186],L 465,L 15732242,L 497,L 3601],S [L 18350562,L 497,L 16253394,L 119013938,L 117965714,L 117965266,L 465]],L 9961746],L 177]) (S [S [S [S [S [L 3677210,L 235406354],L 3670930,L 3670482,L 465,L 15732242,L 497,L 3601],L 18350194],L 3670290],S [S [S [S [L 7193,L 1041],L 913,L 465,L 15729554,L 3601,L 117965266,L 3671826],S [L 497,L 3670482,L 3671826,L 3673618,L 913,L 465,L 117965714]],L 273]]) (S [S [S [S [S [L 3677210,L 235406354],L 3670930,L 3670482,L 465,L 15732242,L 497,L 3601],L 18350194],L 3670290],S [S [S [S [L 7193,L 1041],L 913,L 465,L 15729554,L 3601,L 117965266,L 3671826],S [L 497,L 3670482,L 3671826,L 3673618,L 913,L 465,L 117965714]],L 273]]) (S [S [S [S [S [L 3677210,L 235406354],L 3670930,L 3670482,L 465,L 15732242,L 497,L 3601],L 18350194],L 3670290],L 5767282]),
  M4 (S [S [S [S [S [L 7193,L 1041],L 913,L 465,L 60294034,L 3601,L 117965266,L 15730450],S [L 18350562,L 16253394,L 15730450,L 18353682,L 913,L 465,L 117965714]],L 273],L 5767314]) (S [S [S [S [S [L 7193,L 1041],L 913,L 465,L 3670930,L 3601,L 117965266,L 15730450],L 18350194],L 273],L 3670162]) (L 3670114) (L 113),
  M4 (S [S [S [S [S [S [L 470548562,L 67633234],L 35127378],L 465,L 59244626,L 1809,L 15204434,L 29884498,L 15204434],L 17301586],L 9961554],L 145]) (S [S [S [S [S [S [L 470548562,L 67633234],L 35127378],L 465,L 59244626,L 1809,L 15204434,L 29884498,L 15204434],L 17301586],L 9961554],L 145]) (L 3145810) (L 3145810),
  MU,
  M4 (S [S [S [S [S [L 7193,L 236454930],L 30933906,L 60293586,L 16253842,L 117965266,L 465,L 15730450],L 18350610],L 9961746],S [S [S [S [S [L 5781530,L 470288402],L 1073],L 5767634,L 5768978,L 59245010,L 465,L 913,L 117965714],L 529],S [S [L 16253106,L 15729106,L 465,L 913,L 117965714,L 5770770,L 3633],L 5767698]]]) (S [S [S [S [S [L 7193,L 3671058],L 3670930,L 3670482,L 3670930,L 117965266,L 465,L 15730450],L 3670546],L 3670290],S [S [S [S [S [L 3684378,L 470288402],L 1073],L 3670482,L 3671826,L 59245010,L 465,L 913,L 117965714],L 529],L 9961586]]) (L 3670114) (S [S [S [S [S [L 7193,L 3146770],L 3146642,L 3146194,L 3146642,L 117965266,L 465,L 3147538],L 3146258],L 3146002],L 5767266]),
  M4 (S [S [S [S [S [S [S [L 941373466,L 135804954],L 470288402],L 1073],S [L 7193,L 235405778],S [S [L 68683538,S [S [L 8217,L 8241],L 135792402]],L 1073],L 59245010,L 465,L 913,L 117965266],L 529],S [S [S [S [L 9975834,L 470288402],L 9968658],L 9961938,L 465,L 913,L 117965266,L 9965074,L 3633],L 9962002]],L 5767314]) (S [S [S [S [S [S [L 3684378,L 470288402],L 1073],L 3670482,L 3671826,L 59245010,L 465,L 913,L 117965266],L 529],L 9961586],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [L 7193,L 34078802],L 29884498,L 15204434,L 465,L 497,L 15204434,L 1809],L 18350162],L 8912978],L 5767250]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [S [S [L 941373466,L 4145],L 470288402],L 35134482],L 30933458,L 465,L 913,L 117965266,L 117965266,L 3633],S [L 16253394,L 15204882,L 59245074,L 119013906,L 17301970,L 465,L 913]],L 273],L 5767314]) (S [S [S [S [S [S [S [L 941373466,L 4145],L 470288402],L 35134482],L 30933458,L 465,L 913,L 117965266,L 117965266,L 3633],S [L 16253394,L 15204882,L 59245074,L 119013906,L 17301970,L 465,L 913]],L 273],S [S [S [S [S [L 14361,L 67633298],L 35127442],L 465,L 497,L 15204498,L 15204498,L 3601,L 29884562],L 17301650],L 9961618]]) (S [S [S [S [S [S [L 3160090,L 3147794],L 3152914],L 3146194,L 465,L 913,L 117965266,L 117965266,L 3633],L 3146258],L 273],L 3145874]) (L 3670114),
  M4 (S [S [S [S [S [S [L 14361,L 67633234],L 35127378],L 465,L 59244626,L 15204434,L 15204434,L 3601,L 15204434],L 17301586],L 9961554],L 145]) (L 113) (L 113) (L 3670098),
  MU,
  M4 (S [S [S [S [S [L 7193,L 235406354],L 29884882,L 1809,L 60293618,L 117965266,L 30933490,L 119013874],L 18350610],L 9961746],L 5767314]) (S [S [S [S [S [L 7193,L 235406354],L 29884882,L 1809,L 16253042,L 117965266,L 16253042,L 16253042],L 3670546],L 3670290],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [S [L 470548562,L 67633234],L 35127378],L 15204434,L 1841,L 15204434,L 16253010,L 29884498,L 465],L 18350162],S [S [S [L 7193,L 34078802],L 15204434,L 59244626,L 29884498,L 465,L 117964882,L 1809],L 529]],L 4718674]) (L 3670098) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [S [S [L 941359186,L 134742098],L 68681810],L 235405394],L 30933074,L 15204434,L 59244626,L 117964882,L 465,L 15204434],S [L 16253010,L 465,L 15204434,L 119013458,L 3601,L 15204434,L 59244626]],L 8912978],L 5767250]) (S [S [S [S [S [S [S [L 941359186,L 134742098],L 68681810],L 235405394],L 30933074,L 15204434,L 59244626,L 117964882,L 465,L 15204434],S [L 16253010,L 465,L 15204434,L 119013458,L 3601,L 15204434,L 59244626]],L 8912978],S [S [S [S [L 7193,L 34078802],L 15204434,L 59244626,L 29884498,L 465,L 15204434,L 1809],L 529],L 9961554]]) (S [S [S [S [S [S [S [L 941359186,L 134742098],L 68681810],L 235405394],L 30933074,L 15204434,L 59244626,L 117964882,L 465,L 15204434],S [L 16253010,L 465,L 15204434,L 119013458,L 3601,L 15204434,L 59244626]],L 8912978],S [S [S [S [L 7193,L 34078802],L 15204434,L 59244626,L 29884498,L 465,L 15204434,L 1809],L 529],L 9961554]]) (L 3670098),
  M4 (S [S [S [S [S [L 7193,L 235406354],L 29884882,L 60294930,L 16253842,L 465,L 117965266,L 1809],L 529],S [S [S [L 7193,L 1073],L 9962386,L 465,L 59245010,L 15732242,L 1841,L 29884882],S [L 9961954,L 1841,L 29884882,L 119013682,L 117965714,L 465,L 59245010]]],S [S [S [S [S [S [L 28729,L 135790738],L 2097],L 236454034],L 30933138,L 16253074,L 465,L 15204498,L 913,L 117964946],L 17301650],S [S [L 16253074,L 465,L 15204498,L 913,L 3601,L 117964946,L 59244690],L 18350226]]]) (S [S [S [S [S [L 7193,L 235406354],L 29884882,L 3671826,L 3670930,L 465,L 117965266,L 1809],L 529],L 9961586],L 3670162]) (S [S [S [S [S [L 7193,L 235406354],L 29884882,L 3671826,L 3670930,L 465,L 117965266,L 1809],L 529],L 9961586],L 3670162]) (S [S [S [S [S [L 7193,L 235406354],L 29884882,L 3671826,L 3670930,L 465,L 117965266,L 1809],L 529],S [S [L 16253042,L 3670930,L 465,L 59245010,L 15732242,L 1841,L 29884882],L 18350194]],L 3670162]),
  M4 (S [S [S [S [S [S [S [L 28729,L 135790674],L 2097],L 236453970],L 30933074,L 60293202,L 465,L 15204434,L 913,L 117964882],L 17301586],L 9961554],L 5767250]) (L 3670098) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [L 7193,L 1073],S [L 1073,S [S [L 940311442,L 134742930],L 14353]],L 465,L 59245010,L 15732242,L 945,L 117965266],S [L 18350562,L 945,L 16253394,L 119013938,L 117965714,L 465,L 59245010]],L 273],S [S [S [S [L 7193,L 235406354],L 465,L 59245010,L 913,L 3601,L 117965266,L 5768978],L 18350258],L 5767442]]) (S [S [S [S [S [L 7193,L 1073],L 3670930,L 465,L 59245010,L 15732242,L 945,L 117965266],L 18350194],L 273],S [S [S [S [L 7193,L 235406354],L 465,L 59245010,L 913,L 3601,L 117965266,L 3671826],S [L 3670498,L 3670482,L 3671826,L 3673618,L 465,L 59245010,L 913]],L 3670290]]) (S [S [S [S [S [L 7193,L 1073],L 3670930,L 465,L 59245010,L 15732242,L 945,L 117965266],L 18350194],L 273],S [S [S [S [L 7193,L 235406354],L 465,L 59245010,L 913,L 3601,L 117965266,L 3671826],S [L 3670498,L 3670482,L 3671826,L 3673618,L 465,L 59245010,L 913]],L 3670290]]) (S [S [S [S [S [L 7193,L 1073],L 3670930,L 465,L 59245010,L 15732242,L 945,L 117965266],L 18350194],L 273],L 5767282]),
  M4 (S [S [S [S [S [L 7193,L 235406354],L 465,L 59245010,L 913,L 3601,L 117965266,L 15730450],S [L 497,L 16253394,L 15730450,L 18353682,L 465,L 59245010,L 913]],S [S [S [S [S [L 8941626,L 940048658],S [L 134742290,S [L 268960018,S [L 411853370,L 8963130,L 103809298,L 1646002450,L 6289,L 103285010,L 103285010]]]],L 1041],L 913,L 497,L 15204626,L 15728914,L 60293394,L 465],S [L 15728914,L 60293394,L 465,L 119013650,L 913,L 497,L 15204626]]],L 145]) (S [S [S [S [S [L 7193,L 235406354],L 465,L 59245010,L 913,L 3601,L 117965266,L 15730450],L 18350194],L 3670290],L 145]) (L 3670114) (L 3670114),
  MU,
  M4 (S [S [S [S [S [S [S [L 2650170,L 940048466],S [L 134742098,L 940048466]],L 1041],L 913,L 60293202,L 15204434,L 15728722,L 15204434,L 497],L 561],L 9961554],S [S [S [S [S [S [L 2650170,L 28689],L 68681810],L 34078802],L 945,L 15204434,L 29884498,L 15204434,L 3601,L 59244626],L 17301586],L 8912978]]) (L 113) (L 113) (L 3670098),
  M4 (S [S [S [S [S [S [S [L 940339258,L 28689],L 68696082],L 236454930],L 945,L 60293586,L 16253842,L 117965266,L 3601,L 15730450],L 18350610],L 9961746],L 177]) (S [S [S [S [S [S [S [L 940339258,L 28689],L 3684370],L 3671058],L 945,L 3670482,L 16253842,L 117965266,L 3601,L 15730450],L 3670546],L 3670290],S [S [S [S [S [L 3684378,L 470288402],L 35127410],L 3670482,L 3671826,L 59245010,L 497,L 15729554,L 913],L 3670546],L 305]]) (L 3670114) (S [S [S [S [S [S [S [L 3174458,L 28689],L 3160082],L 3146770],L 945,L 3146194,L 3146642,L 117965266,L 3601,L 3147538],L 3146258],L 3146002],L 5767266]),
  M4 (S [S [S [S [S [S [S [L 470577210,L 135804954],L 470288402],L 236454962],S [L 35127762,L 235405778],S [S [L 68683538,S [S [L 8217,L 268961554],L 135792402]],L 235407122],L 59245010,S [S [L 14361,L 67633618],L 235405778],L 15729554,L 465],L 18350610],S [S [S [S [L 9975834,L 470288402],L 9968658],L 9961938,L 59245010,L 15729554,L 465,L 9965074,L 59245010],L 529]],L 5767314]) (S [S [S [S [S [S [L 3684378,L 470288402],L 35127410],L 3670482,L 3671826,L 59245010,L 3670482,L 15729554,L 465],L 3670546],L 9961586],L 3670162]) (L 3670114) (L 113),
  M4 (S [S [S [S [S [S [S [L 940310610,L 134742098],L 2097],L 34078802],L 29884498,L 15204434,L 1841,L 117964882,L 465,L 497],L 561],L 8912978],L 5767250]) (L 3670098) (L 3670098) (L 3670098),
  M4 (S [S [S [S [S [S [S [L 470577210,L 134756378],L 470288402],L 35134482],L 30933458,L 59245010,L 16253842,L 465,L 497,L 15730450],L 529],L 9961746],L 177]) (S [S [S [S [S [S [S [L 470577210,L 134756378],L 470288402],L 35134482],L 30933458,L 59245010,L 16253842,L 465,L 497,L 15730450],L 529],L 9961746],S [S [S [S [S [L 4732954,L 67633298],L 35127442],L 15204498,L 59244690,L 465,L 497,L 117964946,L 29884562],L 17301650],L 305]]) (S [S [S [S [S [S [L 3160090,L 470288402],L 3152914],L 3146194,L 59245010,L 3146642,L 465,L 497,L 3147538],L 529],L 3146002],L 3145874]) (L 3670114),
  M4 (S [S [S [S [S [S [L 2635802,L 67633234],L 35127378],L 945,L 59244626,L 465,L 15204434,L 117964882,L 15204434],L 17301586],L 9961554],L 4718674]) (L 3670098) (L 3670098) (L 113),
  M4 (S [S [S [S [S [S [S [L 28729,L 28689],L 68681810],L 34078802],L 29884498,L 465,L 1809,L 117964882,L 15204434,L 59244626],L 18350162],L 273],L 5767250]) (L 3670098) (L 3670098) (S [S [S [S [S [S [S [L 28729,L 28689],L 68681810],L 34078802],L 29884498,L 465,L 1809,L 117964882,L 15204434,L 59244626],L 18350162],L 273],L 5767250]),
  M4 (S [S [S [S [S [S [L 14361,L 470288402],L 1041],L 465,L 59245010,L 60293618,L 117965266,L 30933490,L 497],L 561],L 9961746],L 145]) (S [S [S [S [S [S [L 14361,L 470288402],L 1041],L 465,L 59245010,L 16253042,L 117965266,L 16253042,L 497],L 561],L 3670290],L 145]) (L 3670114) (L 3670114),
  MU,
  M4 (S [S [S [S [S [S [S [L 2650170,L 4113],L 68681810],L 235405394],L 30933074,L 15204434,L 59244626,L 3601,L 15204434,L 465],S [L 16253010,L 15204434,L 465,L 119013458,L 117964882,L 15204434,L 59244626]],L 8912978],L 5767250]) (S [S [S [S [S [S [S [L 2650170,L 4113],L 68681810],L 235405394],L 30933074,L 15204434,L 59244626,L 3601,L 15204434,L 465],S [L 16253010,L 15204434,L 465,L 119013458,L 117964882,L 15204434,L 59244626]],L 8912978],S [S [S [S [S [L 2635802,L 67633234],L 34078802],L 15204434,L 59244626,L 29884498,L 15204434,L 465,L 1809],L 17301586],L 9961554]]) (S [S [S [S [S [S [S [L 2650170,L 4113],L 68681810],L 235405394],L 30933074,L 15204434,L 59244626,L 3601,L 15204434,L 465],S [L 16253010,L 15204434,L 465,L 119013458,L 117964882,L 15204434,L 59244626]],L 8912978],S [S [S [S [S [L 2635802,L 67633234],L 34078802],L 15204434,L 59244626,L 29884498,L 15204434,L 465,L 1809],L 17301586],L 9961554]]) (L 113),
  M4 (S [S [S [S [S [S [S [L 470577210,L 940062746],L 471336978],L 235406354],L 29884882,L 60294930,L 16253842,L 15729106,L 465,L 1809],L 18350610],S [S [S [S [S [L 940339258,L 940052498],L 68682034],L 235406354],L 9962386,L 15729106,L 465,L 15732242,L 9963282,L 29884882],S [L 9961954,L 9963282,L 29884882,L 119013682,L 117965714,L 3601,L 465]]],S [S [S [S [S [S [L 4747322,L 135790738],L 14385],L 236454034],L 30933138,L 1841,L 15204498,L 465,L 29884562,L 117964946],L 529],S [S [L 16253074,L 15204498,L 465,L 29884562,L 117964946,L 117964946,L 59244690],L 18350226]]]) (S [S [S [S [S [S [L 3684378,L 3672082],L 235406354],L 29884882,L 3671826,L 3670930,L 15729106,L 465,L 1809],L 3670546],L 9961586],L 3670162]) (S [S [S [S [S [S [L 3684378,L 3672082],L 235406354],L 29884882,L 3671826,L 3670930,L 15729106,L 465,L 1809],L 3670546],L 9961586],L 3670162]) (S [S [S [S [S [S [L 3684378,L 3672082],L 235406354],L 29884882,L 3671826,L 3670930,L 15729106,L 465,L 1809],L 3670546],S [S [L 16253042,L 3670930,L 15729106,L 465,L 15732242,L 3671826,L 29884882],L 18350194]],L 3670162]),
  M4 (S [S [S [S [S [S [S [L 2650170,L 135790674],L 14385],L 236453970],L 30933074,L 1841,L 15204434,L 465,L 29884498,L 117964882],L 529],L 9961554],L 5767250]) (L 3670098) (L 3145810) (L 3145810),
  M4 (S [S [S [S [S [S [S [L 940339258,L 940052498],L 471337010],L 235406354],S [L 35128210,S [S [L 940311442,L 134742930],L 470287250]],S [S [L 15218714,L 470286802],L 34079186],L 465,L 15732242,L 15729554,L 117965266],S [L 18350562,L 15729554,L 16253394,L 119013938,L 117965714,L 3601,L 465]],L 9961746],S [S [S [S [S [L 14361,L 470288402],L 7185],L 29884882,L 465,L 15729554,L 15732242,L 117965266,L 5768978],L 18350258],L 273]]) (S [S [S [S [S [S [S [L 940339258,L 940052498],L 471335026],L 235406354],L 3670930,L 3670482,L 465,L 15732242,L 15729554,L 117965266],L 18350194],L 3670290],S [S [S [S [S [L 14361,L 470288402],L 7185],L 29884882,L 465,L 15729554,L 15732242,L 117965266,L 3671826],S [L 3670498,L 3670482,L 3671826,L 3601,L 29884882,L 465,L 117965714]],L 273]]) (S [S [S [S [S [S [S [L 940339258,L 940052498],L 471335026],L 235406354],L 3670930,L 3670482,L 465,L 15732242,L 15729554,L 117965266],L 18350194],L 3670290],S [S [S [S [S [L 14361,L 470288402],L 7185],L 29884882,L 465,L 15729554,L 15732242,L 117965266,L 3671826],S [L 3670498,L 3670482,L 3671826,L 3601,L 29884882,L 465,L 117965714]],L 273]]) (S [S [S [S [S [S [S [L 940339258,L 940052498],L 68681842],L 235406354],L 3670930,L 3670482,L 465,L 15732242,L 15729554,L 117965266],L 18350194],L 3670290],L 5767282]),
  M4 (S [S [S [S [S [S [L 14361,L 470288402],L 7185],L 29884882,L 465,L 60294034,L 15732242,L 117965266,L 15730450],S [L 18350562,L 16253394,L 15730450,L 3601,L 29884882,L 465,L 117965714]],L 273],L 5767314]) (S [S [S [S [S [S [L 14361,L 470288402],L 7185],L 29884882,L 465,L 3670930,L 15732242,L 117965266,L 15730450],L 18350194],L 273],L 3670162]) (L 3670114) (L 3670114),
  M4 (S [S [S [S [S [S [L 2635802,L 2065],L 35127378],L 465,L 1809,L 29884498,L 15204434,L 29884498,L 15204434],L 17301586],L 9961554],L 145]) (S [S [S [S [S [S [L 2635802,L 2065],L 35127378],L 465,L 1809,L 29884498,L 15204434,L 29884498,L 15204434],L 17301586],L 9961554],L 145]) (L 3145810) (L 3145810)
]

theorem chk_cA : checkM1List 0 ms_cA (rangeList 5 63) cert_cA = true := by decide +kernel
theorem chk_cB : checkM1List 1 ms_cB (3 :: rangeList 5 31) cert_cB = true := by decide +kernel
theorem chk_cC : checkM1List 2 ms_cC (3 :: rangeList 5 63) cert_cC = true := by decide +kernel
theorem chk_cD : checkM1List 3 ms_cD (3 :: rangeList 5 127) cert_cD = true := by decide +kernel

def sched_sA : List (Nat × Nat) := [(3,1),(3,2),(3,6),(3,18),(3,36),(3,72),(3,144),(4,288),(5,576),(5,1152),(5,3456)]
def sched_sB : List (Nat × Nat) := [(2,1),(2,2),(2,10),(2,70),(2,140),(2,280),(3,560)]
def sched_sC : List (Nat × Nat) := [(3,1),(3,2),(3,10),(3,20),(3,40),(3,200),(3,400),(4,800),(5,1600)]
def sched_sD : List (Nat × Nat) := [(4,1),(4,2),(4,14),(4,28),(4,56),(4,224),(4,448),(5,896),(5,6272),(6,12544)]

def cert_sA_0 : STree := SE (some (SM [SM [SM [SM [LA 5172208999956490,LA 1337111367188490],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau (some (LD [SE (some (LA 2674118581616650)) (some (LA 2674118581616650)) none none none none] [])) (some (LD [SE (some (LA 2674118581616650)) (some (LA 2674118581616650)) none none none none] []))) (LA 4574047830114314)) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau (some (LD [SE (some (LA 2674118581616650)) (some (LA 2674118581616650)) none none none none] [])) (some (LD [SE (some (LA 2674118581616650)) (some (LA 2674118581616650)) none none none none] []))) (LA 5136997783535626)) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [LA 1337036204998666,LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],LA 1337036204998666],SM [LA 1337036204998666,SM [LA 6861057784872970,LA 3448139332517898]]],SM [SM [SM [SM [SL (LA 3483306524737546) (LA 2462959734161418),SL (LA 3483306524737546) (LA 2462959734161418)],SM [SL (LA 2357406617894922) (LA 6825907773308938),SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 10238860585402378))]],LA 1759255112515594],SM [LA 1759255112515594,SM [SM [SL (LA 2638881594605578) (LA 2462959734161418),SL (LA 2638881594605578) (LA 2462959734161418)],SM [SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 13616560305930250)),SL (LA 2357406617894922) (LA 6825907773308938)]]],LA 2674091737284634]],SM [SM [SM [SM [SM [LA 5172243360481298,SL (LA 3483333369626642) (LA 6861110400614418)],SM [SL (LA 5172208999956498) (LA 6825874487836690),SL (LA 5172208999956498) (LA 4574074674151442)]],LA 774092693766154],LA 2674170121224210,SM [SM [SM [SL (SL (SL (STau (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])) (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] []))) (STau (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])) (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])))) (LA 4574047830605842)) (LA 4574047830605842),SL (SL (SL (STau (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])) (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] []))) (STau (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])) (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])))) (LA 5136997784027154)) (LA 5136997784027154)],SM [SL (LA 4609259046273042) (LA 6861109326053394),SL (SL (SL (LA 3483324779167762) (STau (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])) (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])))) (LA 6861058859958290)) (LA 6861109326053394)]],LA 2603680042385418]],LA 774109873635338,LA 985190336364554]])) (some (SM [SM [SM [SM [LA 5172208999956490,LA 1337111367188490],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau none (some (LD [SE (some (LA 2674118581616650)) (some (LA 2674118581616650)) none none none none] []))) (LA 4574047830114314)) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau none (some (LD [SE (some (LA 2674118581616650)) (some (LA 2674118581616650)) none none none none] []))) (LA 5136997783535626)) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [LA 1337036204998666,LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],LA 1337036204998666],SM [LA 1337036204998666,SM [LA 6861057784872970,LA 3448139332517898]]],SM [SM [SM [SM [SL (LA 3483306524737546) (LA 2462959734161418),SL (LA 3483306524737546) (LA 2462959734161418)],SM [SL (LA 2357406617894922) (LA 6825907773308938),SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 10238860585402378))]],LA 1759255112515594],SM [LA 1759255112515594,SM [SM [SL (LA 2638881594605578) (LA 2462959734161418),SL (LA 2638881594605578) (LA 2462959734161418)],SM [SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 13616560305930250)),SL (LA 2357406617894922) (LA 6825907773308938)]]],LA 2674091737284634]],SM [SM [SM [SM [SM [LA 5172243360481298,SL (LA 3483333369626642) (LA 6861110400614418)],LA 492687511846930],LA 1337042647187466],LA 2674170121224210,SM [SM [LA 492687511846930,SM [SL (LA 4609259046273042) (LA 6861109326053394),SL (SL (SL (LA 3483324779167762) (STau none (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])))) (LA 6861058859958290)) (LA 6861109326053394)]],LA 2603680042385418]],SM [SM [LA 1337042647187466,LA 3448122152386570],LA 5136972012650506,LA 2674065966432266],LA 985190336364554]])) none none none none
theorem chk_sA_0 : checkSTree 0 4 sched_sA 24 48 0 8 48 0 false 0 0 cert_sA_0 = true := by decide +kernel
def cert_sA_1 : STree := SE (some (SM [SM [SM [SM [LA 5172208999956490,LA 1337111367188490],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau (some (LD [SE none (some (LA 2674118581616650)) (some (LA 2674118581616650)) none (some (LA 2674118581616650)) (some (LA 2674118581616650))] [])) (some (LD [SE none none none none (some (LA 2674118581616650)) (some (LA 2674118581616650))] []))) (LA 4574047830114314)) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau (some (LD [SE none (some (LA 2674118581616650)) (some (LA 2674118581616650)) none (some (LA 2674118581616650)) (some (LA 2674118581616650))] [])) (some (LD [SE none none none none (some (LA 2674118581616650)) (some (LA 2674118581616650))] []))) (LA 5136997783535626)) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [LA 1337036204998666,LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],LA 1337036204998666],SM [LA 1337036204998666,SM [LA 6861057784872970,LA 3448139332517898]]],SM [SM [SM [SM [SL (LA 3483306524737546) (LA 2462959734161418),SL (LA 3483306524737546) (LA 2462959734161418)],SM [SL (LA 2357406617894922) (LA 6825907773308938),SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 10238860585402378))]],LA 1759255112515594],SM [LA 1759255112515594,SM [SM [SL (LA 2638881594605578) (LA 2462959734161418),SL (LA 2638881594605578) (LA 2462959734161418)],SM [SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 13616560305930250)),SL (LA 2357406617894922) (LA 6825907773308938)]]],LA 2674091737284634]],SM [SM [SM [SM [SM [LA 5172243360481298,SL (LA 3483333369626642) (LA 6861110400614418)],SM [SL (LA 5172208999956498) (LA 6825874487836690),SL (LA 5172208999956498) (LA 4574074674151442)]],LA 774092693766154],LA 2674170121224210,SM [SM [SM [SL (SL (SL (STau (some (LD [SE none (some (LA 1337036204998666)) (some (LA 2674118581616666)) none (some (LA 1337036204998666)) (some (LA 2674118581616666))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (LA 2674118581616666))] []))) (STau (some (LD [SE none (some (LA 1337036204998666)) (some (LA 492790593159194)) none (some (LA 1337036204998666)) (some (LA 492790593159194))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (LA 492790593159194))] [])))) (LA 4574047830605842)) (LA 4574047830605842),SL (SL (SL (STau (some (LD [SE none (some (LA 1337036204998666)) (some (LA 2674118581616666)) none (some (LA 1337036204998666)) (some (LA 2674118581616666))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (LA 2674118581616666))] []))) (STau (some (LD [SE none (some (LA 1337036204998666)) (some (LA 492790593159194)) none (some (LA 1337036204998666)) (some (LA 492790593159194))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (LA 492790593159194))] [])))) (LA 5136997784027154)) (LA 5136997784027154)],SM [SL (LA 4609259046273042) (LA 6861109326053394),SL (SL (SL (LA 3483324779167762) (STau (some (LD [SE none (some (LA 1337036204998666)) (some (STau none (some (LD [SE none none none none none (some (LA 422266153009162))] [])))) none (some (LA 1337036204998666)) (some (STau none (some (LD [SE none none none none none (some (LA 422266153009162))] []))))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none]))))] [])))) (LA 6861058859958290)) (LA 6861109326053394)]],LA 2603680042385418]],LA 774109873635338,LA 985190336364554]])) (some (SM [SM [SM [SM [LA 5172208999956490,LA 1337111367188490],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau (some (LD [SE none (some (LA 2674118581616650)) (some (LA 2674118581616650)) none (some (LA 2674118581616650)) (some (LA 2674118581616650))] [])) (some (LD [SE none none none none (some (LA 2674118581616650)) (some (LA 2674118581616650))] []))) (LA 4574047830114314)) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau (some (LD [SE none (some (LA 2674118581616650)) (some (LA 2674118581616650)) none (some (LA 2674118581616650)) (some (LA 2674118581616650))] [])) (some (LD [SE none none none none (some (LA 2674118581616650)) (some (LA 2674118581616650))] []))) (LA 5136997783535626)) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [LA 1337036204998666,LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],LA 1337036204998666],SM [LA 1337036204998666,SM [LA 6861057784872970,LA 3448139332517898]]],SM [SM [SM [SM [SL (LA 3483306524737546) (LA 2462959734161418),SL (LA 3483306524737546) (LA 2462959734161418)],SM [SL (LA 2357406617894922) (LA 6825907773308938),SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 10238860585402378))]],LA 1759255112515594],SM [LA 1759255112515594,SM [SM [SL (LA 2638881594605578) (LA 2462959734161418),SL (LA 2638881594605578) (LA 2462959734161418)],SM [SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 13616560305930250)),SL (LA 2357406617894922) (LA 6825907773308938)]]],LA 2674091737284634]],SM [SM [SM [SM [SM [LA 5172243360481298,SL (LA 3483333369626642) (LA 6861110400614418)],LA 492687511846930],LA 1337042647187466],LA 2674170121224210,SM [SM [LA 492687511846930,SM [SL (LA 4609259046273042) (LA 6861109326053394),SL (SL (SL (LA 3483324779167762) (STau (some (LD [SE none (some (LA 1337036204998666)) (some (STau none (some (LD [SE none none none none none (some (LA 422266153009162))] [])))) none (some (LA 1337036204998666)) (some (STau none (some (LD [SE none none none none none (some (LA 422266153009162))] []))))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none]))))] [])))) (LA 6861058859958290)) (LA 6861109326053394)]],LA 2603680042385418]],SM [SM [LA 1337042647187466,LA 3448122152386570],LA 5136972012650506,LA 2674065966432266],LA 985190336364554]])) none none none none
theorem chk_sA_1 : checkSTree 0 4 sched_sA 24 48 8 16 48 0 false 0 0 cert_sA_1 = true := by decide +kernel
def cert_sA_2 : STree := SE none (some (SM [SM [SM [SM [LA 5172208999956490,SM [SM [SL (SL (LA 3448123226652682) (LA 1337111367188490)) (LA 1337111367188490),SL (SL (LA 3448123226652682) (LA 1337111367188490)) (LA 1337111367188490)],SM [SL (SL (LA 2322223319810058) (LA 1337077007450122)) (LA 1337077007450122),SL (SL (LA 2322223319810058) (LA 1337077007450122)) (LA 1337077007450122)]]],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 2674118581616650))] [])) (some (LD [SE none none none none none (some (LA 2674118581616650))] []))) (LA 4574047830114314)) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 2674118581616650))] [])) (some (LD [SE none none none none none (some (LA 2674118581616650))] []))) (LA 5136997783535626)) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [SM [SM [LA 5172243360481306,SL (LA 5172208999956506) (LA 1337036204998666)],SM [SL (LA 5172208999956506) (LA 1337077007187978),SL (LA 5172208999956506) (LA 1337077007187978)]],LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],SM [SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 422266153009162))] [])) (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 1337036204998666)) (LA 1337036204998666)) (LA 1337036204998666),SL (SL (LA 4609259046273050) (LA 1337036204998666)) (LA 1337036204998666)],LA 2603714402385930]],SM [SM [SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 422266153009162))] [])) (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 1337077007187978)) (LA 1337077007187978)) (LA 1337077007187978),SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 422266153009162))] [])) (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 1337077007187978)) (LA 1337077007187978)) (LA 1337077007187978)],SM [SL (SL (LA 4609259046273050) (LA 1337036204998666)) (LA 1337036204998666),SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 422266153009162))] [])) (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 1337036204998666)) (LA 1337036204998666)) (LA 1337036204998666)]],SM [LA 6861057784872970,LA 3448139332517898]]],SM [SM [SM [SM [SL (LA 3483306524737546) (LA 6861110401663026),SL (LA 3483306524737546) (SL (LA 3483306524737546) (LA 2462959734161418))],SM [SL (LA 2357406617894922) (LA 6825907773308938),SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 10238860585402378))]],LA 1759255112515594],SM [LA 1759255112515594,SM [SM [SL (LA 2638881594605578) (SL (LA 2638881594605578) (LA 2462959734161418)),SL (LA 2638881594605578) (SL (LA 2638881594605578) (LA 2462959734161418))],SM [SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 13616560305930250)),SL (LA 2357406617894922) (LA 6825907773308938)]]],LA 2674091737284634]],SM [SM [SM [SM [SM [LA 5172243360481298,SL (LA 3483333369626642) (LA 6861110400614418)],LA 492687511846930],LA 1337042647187466],LA 2674170121224210,SM [SM [LA 492687511846930,SM [SL (LA 4609259046273042) (LA 6861109326053394),SL (SL (SL (STau (some (LA 3483324779167762)) (some (LD [SE none none none none none (some (STau (some (LA 2674118581616666)) (some (LD [] [SE none none none none none (some (LA 985190336364554))]))))] []))) (STau (some (LD [SE none none none none none (some (STau (some (LD [] [SE none (some (LA 985190336364554)) (some (LA 985190336364554)) none (some (LA 985190336364554)) (some (LA 985190336364554))])) (some (LD [] [SE none none none none (some (LA 985190336364554)) (some (LA 985190336364554))]))))] [])) (some (LD [SE none none none none none (some (STau (some (LD [] [SE none none none none none (some (LA 985190336364554))])) (some (LD [] [SE none none none none none (some (LA 985190336364554))]))))] [])))) (LA 6861058859958290)) (LA 6861109326053394)]],LA 2603680042385418]],SM [SM [LA 1337042647187466,LA 3448122152386570],LA 5136972012650506,LA 2674065966432266],LA 985190336364554]])) (some (SM [SM [SM [SM [LA 5172208999956490,SM [SM [SL (SL (LA 3448123226652682) (SL (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))) (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))))) (SL (SL (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))) (LA 6825873413046282)) (LA 6825873413046282)),SL (SL (LA 3448123226652682) (SL (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))) (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))))) (SL (SL (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))) (LA 6825873413046282)) (LA 6825873413046282))],SM [SL (SL (LA 2322223319810058) (LA 2462976914292746)) (LA 2462976914292746),SL (SL (LA 2322223319810058) (LA 2462976914292746)) (LA 2462976914292746)]]],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LA 2674118581616650))] []))) (LA 4574047830114314)) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LA 2674118581616650))] []))) (LA 5136997783535626)) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [SM [SM [LA 5172243360481306,SL (LA 5172208999956506) (LA 6861110400614426)],SM [SL (LA 5172208999956506) (LA 2462976914030602),SL (LA 5172208999956506) (LA 2462976914030602)]],LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],SM [SM [SL (SL (LA 492653150797834) (LA 2674118581616666)) (LA 2674118581616666),SL (SL (LA 492653150797834) (LA 2674118581616666)) (LA 2674118581616666)],LA 2603714402385930]],SM [SM [SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 2462976914030602)) (LA 2462976914030602)) (LA 2462976914030602),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 2462976914030602)) (LA 2462976914030602)) (LA 2462976914030602)],SM [SL (SL (LA 492653150797834) (LA 6861093220745242)) (LA 6861109326053402),SL (SL (LA 492653150797834) (LA 492790593159194)) (LA 6861109326053402)]],SM [LA 6861057784872970,LA 3448139332517898]]],SM [SM [SM [SM [SL (LA 3483306524737546) (LA 6861110401663026),SL (LA 3483306524737546) (SL (LA 3483306524737546) (LA 2462959734161418))],SM [SL (LA 2357406617894922) (LA 6825907773308938),SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 10238860585402378))]],LA 1759255112515594],SM [LA 1759255112515594,SM [SM [SL (LA 2638881594605578) (SL (LA 2638881594605578) (LA 2462959734161418)),SL (LA 2638881594605578) (SL (LA 2638881594605578) (LA 2462959734161418))],SM [SL (LA 2357406617894922) (SL (LA 2357406617894922) (LA 13616560305930250)),SL (LA 2357406617894922) (LA 6825907773308938)]]],LA 2674091737284634]],SM [SM [SM [SM [SM [LA 5172243360481298,SL (LA 3483333369626642) (LA 6861110400614418)],LA 774162488557586],LA 1337042647187466],LA 2674170121224210,SM [SM [LA 774162488557586,SM [SL (LA 4609259046273042) (LA 6861109326053394),SL (SL (SL (STau none (some (LD [SE none none none none none (some (STau (some (LA 2674118581616666)) (some (LD [] [SE none none none none none (some (LA 985190336364554))]))))] []))) (STau none (some (LD [SE none none none none none (some (STau (some (LD [] [SE none none none none none (some (LA 985190336364554))])) (some (LD [] [SE none none none none none (some (LA 985190336364554))]))))] [])))) (LA 6861058859958290)) (LA 6861109326053394)]],LA 2603680042385418]],SM [SM [LA 1337042647187466,LA 3448122152386570],LA 5136972012650506,LA 2674065966432266],LA 985190336364554]])) none (some (SM [SM [SM [SM [LA 5172208999956490,SM [SM [SL (SL (LA 3448123226652682) (LA 1337111367188490)) (LA 1337111367188490),SL (SL (LA 3448123226652682) (LA 1337111367188490)) (LA 1337111367188490)],SM [SL (SL (LA 2322223319810058) (LA 1337077007450122)) (LA 1337077007450122),SL (SL (LA 2322223319810058) (LA 1337077007450122)) (LA 1337077007450122)]]],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 2674118581616650))] [])) (some (LD [SE none none none none none (some (LA 2674118581616650))] []))) (LA 4574047830114314)) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 2674118581616650))] [])) (some (LD [SE none none none none none (some (LA 2674118581616650))] []))) (LA 5136997783535626)) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [SM [SM [LA 5172243360481306,SL (LA 5172208999956506) (LA 1337036204998666)],SM [SL (LA 5172208999956506) (LA 1337077007187978),SL (LA 5172208999956506) (LA 1337077007187978)]],LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],SM [SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 422266153009162))] [])) (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 1337036204998666)) (LA 1337036204998666)) (LA 1337036204998666),SL (SL (LA 4609259046273050) (LA 1337036204998666)) (LA 1337036204998666)],LA 2603714402385930]],SM [SM [SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 422266153009162))] [])) (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 1337077007187978)) (LA 1337077007187978)) (LA 1337077007187978),SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 422266153009162))] [])) (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 1337077007187978)) (LA 1337077007187978)) (LA 1337077007187978)],SM [SL (SL (LA 4609259046273050) (LA 1337036204998666)) (LA 1337036204998666),SL (SL (SL (STau (some (LD [SE none none none none none (some (LA 422266153009162))] [])) (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 1337036204998666)) (LA 1337036204998666)) (LA 1337036204998666)]],SM [LA 6861057784872970,LA 3448139332517898]]],LA 422266153009162],LA 492594094735370])) (some (SM [SM [SM [SM [LA 5172208999956490,SM [SM [SL (SL (LA 3448123226652682) (SL (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))) (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))))) (SL (SL (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))) (LA 6825873413046282)) (LA 6825873413046282)),SL (SL (LA 3448123226652682) (SL (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))) (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))))) (SL (SL (STau none (some (LD [SE none none none none none (some (LA 2463114354294794))] []))) (LA 6825873413046282)) (LA 6825873413046282))],SM [SL (SL (LA 2322223319810058) (LA 2462976914292746)) (LA 2462976914292746),SL (SL (LA 2322223319810058) (LA 2462976914292746)) (LA 2462976914292746)]]],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LA 2674118581616650))] []))) (LA 4574047830114314)) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LA 2674118581616650))] []))) (LA 5136997783535626)) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [SM [SM [LA 5172243360481306,SL (LA 5172208999956506) (LA 6861110400614426)],SM [SL (LA 5172208999956506) (LA 2462976914030602),SL (LA 5172208999956506) (LA 2462976914030602)]],LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],SM [SM [SL (SL (LA 492653150797834) (LA 2674118581616666)) (LA 2674118581616666),SL (SL (LA 492653150797834) (LA 2674118581616666)) (LA 2674118581616666)],LA 2603714402385930]],SM [SM [SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 2462976914030602)) (LA 2462976914030602)) (LA 2462976914030602),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LA 422266153009162))] []))) (LA 2462976914030602)) (LA 2462976914030602)) (LA 2462976914030602)],SM [SL (SL (LA 492653150797834) (LA 6861093220745242)) (LA 6861109326053402),SL (SL (LA 492653150797834) (LA 492790593159194)) (LA 6861109326053402)]],SM [LA 6861057784872970,LA 3448139332517898]]],LA 422266153009162],LA 774069071446026]))
theorem chk_sA_2 : checkSTree 0 4 sched_sA 24 48 16 24 48 0 false 0 0 cert_sA_2 = true := by decide +kernel
def cert_sA_3 : STree := SE none none none none (some (SM [SM [SM [SM [LA 5172208999956490,SM [SM [SL (SL (LA 3448123226652682) (LA 1337111367188490)) (LA 1337111367188490),SL (SL (LA 3448123226652682) (LA 1337111367188490)) (LA 1337111367188490)],SM [SL (SL (LA 2322223319810058) (LA 1337077007450122)) (LA 1337077007450122),SL (SL (LA 2322223319810058) (LA 1337077007450122)) (LA 1337077007450122)]]],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau (some (LD [] [SE (some (LA 2674118581616658)) (some (LA 2674118581616658)) none none none none])) (some (LD [] [SE (some (LA 2674118581616658)) (some (LA 2674118581616658)) none none none none]))) (STau (some (LD [] [SE (some (LA 9077674301784082)) (some (LA 9077674301784082)) none none none none])) (some (LD [] [SE (some (LA 9077674301784082)) (some (LA 9077674301784082)) none none none none])))) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau (some (LD [] [SE (some (LA 2674118581616658)) (some (LA 2674118581616658)) none none none none])) (some (LD [] [SE (some (LA 2674118581616658)) (some (LA 2674118581616658)) none none none none]))) (STau (some (LD [] [SE (some (LA 10203574208626706)) (some (LA 10203574208626706)) none none none none])) (some (LD [] [SE (some (LA 10203574208626706)) (some (LA 10203574208626706)) none none none none])))) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [SM [SM [LA 5172243360481306,SL (LA 5172208999956506) (LA 1337036204998666)],SM [SL (LA 5172208999956506) (LA 1337077007187978),SL (LA 5172208999956506) (LA 1337077007187978)]],LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],SM [SM [SL (SL (SL (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none]))) (LA 6861058859958298)) (LA 1337036204998666)) (LA 1337036204998666),SL (SL (LA 4609259046273050) (LA 1337036204998666)) (LA 1337036204998666)],LA 2603714402385930]],SM [SM [SM [SL (SL (SL (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none]))) (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])))) (LA 1337077007187978)) (LA 1337077007187978),SL (SL (SL (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none]))) (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])))) (LA 1337077007187978)) (LA 1337077007187978)],SM [SL (SL (LA 4609259046273050) (LA 1337036204998666)) (LA 1337036204998666),SL (SL (SL (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none]))) (LA 6861058859958298)) (LA 1337036204998666)) (LA 1337036204998666)]],SM [LA 6861057784872970,LA 3448139332517898]]],LA 422266153009162],LA 492594094735370])) (some (SM [SM [SM [SM [LA 5172208999956490,SM [SM [SL (SL (LA 3448123226652682) (SL (STau (some (LD [] [SE (some (LA 2463114354294802)) (some (STau none (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])))) none none none none])) (some (LD [] [SE (some (LA 2463114354294802)) (some (STau (some (LD [SE none (some (LA 1337036204998666)) (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 15305514324688922],SM [LA 15305514324688922,LA 7740874325557274,LA 20372217450528794]])) none (some (LA 1337036204998666)) (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 15305514324688922],SM [LA 15305514324688922,LA 7740874325557274,LA 20372217450528794]]))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 15305514324688922],SM [LA 15305514324688922,LA 7740874325557274,LA 20372217450528794]]))] [])))) none none none none]))) (STau (some (LD [] [SE (some (LA 2463114354294802)) (some (STau none (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])))) none none none none])) (some (LD [] [SE (some (LA 2463114354294802)) (some (STau (some (LD [SE none (some (LA 1337036204998666)) (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 15305514324688922],SM [LA 15305514324688922,LA 7740874325557274,LA 20372217450528794]])) none (some (LA 1337036204998666)) (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 15305514324688922],SM [LA 15305514324688922,LA 7740874325557274,LA 20372217450528794]]))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 15305514324688922],SM [LA 15305514324688922,LA 7740874325557274,LA 20372217450528794]]))] [])))) none none none none]))))) (SL (SL (STau (some (LD [] [SE (some (LA 2463114354294802)) (some (STau none (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])))) none none none none])) (some (LD [] [SE (some (LA 2463114354294802)) (some (STau (some (LD [SE none (some (LA 1337036204998666)) (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 20372218526662682],LA 36276190373314690])) none (some (LA 1337036204998666)) (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 20372218526662682],LA 36276190373314690]))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 20372218526662682],LA 36276190373314690]))] [])))) none none none none]))) (STau (some (LD [] [SE (some (LA 13581375934365714)) (some (LA 13581375934365714)) none none none none])) (some (LD [] [SE (some (LA 13581375934365714)) (some (LA 13581375934365714)) none none none none])))) (LA 6825873413046282)),SL (SL (LA 3448123226652682) (SL (STau (some (LD [] [SE (some (LA 2463114354294802)) (some (STau none (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])))) none none none none])) (some (LD [] [SE (some (LA 2463114354294802)) (some (STau (some (LD [SE none (some (LA 1337036204998666)) (some (SM [SM [LA 20372217450528794,LA 15305514324688922,LA 7740874325557274],LA 493683958939778])) none (some (LA 1337036204998666)) (some (SM [SM [LA 20372217450528794,LA 15305514324688922,LA 7740874325557274],LA 493683958939778]))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (SM [SM [LA 20372217450528794,LA 15305514324688922,LA 7740874325557274],LA 493683958939778]))] [])))) none none none none]))) (STau (some (LD [] [SE (some (LA 2463114354294802)) (some (STau none (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])))) none none none none])) (some (LD [] [SE (some (LA 2463114354294802)) (some (STau (some (LD [SE none (some (LA 1337036204998666)) (some (SM [SM [LA 20372217450528794,LA 15305514324688922,LA 7740874325557274],LA 493683958939778])) none (some (LA 1337036204998666)) (some (SM [SM [LA 20372217450528794,LA 15305514324688922,LA 7740874325557274],LA 493683958939778]))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (SM [SM [LA 20372217450528794,LA 15305514324688922,LA 7740874325557274],LA 493683958939778]))] [])))) none none none none]))))) (SL (SL (STau (some (LD [] [SE (some (LA 2463114354294802)) (some (STau none (some (LD [SE (some (LA 1337036204998666)) (some (LA 1337036204998666)) none none none none] [])))) none none none none])) (some (LD [] [SE (some (LA 2463114354294802)) (some (STau (some (LD [SE none (some (LA 1337036204998666)) (some (SM [SM [LA 20372217450528794,LA 20372218526662682,LA 7740874325557274],LA 493683958939778])) none (some (LA 1337036204998666)) (some (SM [SM [LA 20372217450528794,LA 20372218526662682,LA 7740874325557274],LA 493683958939778]))] [])) (some (LD [SE none none none none (some (LA 1337036204998666)) (some (SM [SM [LA 20372217450528794,LA 20372218526662682,LA 7740874325557274],LA 493683958939778]))] [])))) none none none none]))) (STau (some (LD [] [SE (some (LA 13581375934365714)) (some (LA 13581375934365714)) none none none none])) (some (LD [] [SE (some (LA 13581375934365714)) (some (LA 13581375934365714)) none none none none])))) (LA 6825873413046282))],SM [SL (SL (LA 2322223319810058) (LA 2462976914292746)) (LA 2462976914292746),SL (SL (LA 2322223319810058) (LA 2462976914292746)) (LA 2462976914292746)]]],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau (some (LD [] [SE (some (LA 2674118581616658)) (some (LA 2674118581616658)) none none none none])) (some (LD [] [SE (some (LA 2674118581616658)) (some (LA 2674118581616658)) none none none none]))) (STau (some (LD [] [SE (some (LA 9077674301784082)) (some (LA 9077674301784082)) none none none none])) (some (LD [] [SE (some (LA 9077674301784082)) (some (LA 9077674301784082)) none none none none])))) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau (some (LD [] [SE (some (LA 2674118581616658)) (some (LA 2674118581616658)) none none none none])) (some (LD [] [SE (some (LA 2674118581616658)) (some (LA 2674118581616658)) none none none none]))) (STau (some (LD [] [SE (some (LA 10203574208626706)) (some (LA 10203574208626706)) none none none none])) (some (LD [] [SE (some (LA 10203574208626706)) (some (LA 10203574208626706)) none none none none])))) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [SM [SM [LA 5172243360481306,SL (LA 5172208999956506) (LA 6861110400614426)],SM [SL (LA 5172208999956506) (LA 2462976914030602),SL (LA 5172208999956506) (LA 2462976914030602)]],LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],SM [SM [SL (SL (LA 492653150797834) (LA 2674118581616666)) (LA 2674118581616666),SL (SL (LA 492653150797834) (LA 2674118581616666)) (LA 2674118581616666)],LA 2603714402385930]],SM [SM [SM [SL (SL (SL (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none]))) (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])))) (LA 2462976914030602)) (LA 2462976914030602),SL (SL (SL (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none]))) (STau (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])) (some (LD [] [SE (some (LA 985190336364554)) (some (LA 985190336364554)) none none none none])))) (LA 2462976914030602)) (LA 2462976914030602)],SM [SL (SL (LA 492653150797834) (LA 6861093220745242)) (LA 6861109326053402),SL (SL (LA 492653150797834) (LA 492790593159194)) (LA 6861109326053402)]],SM [LA 6861057784872970,LA 3448139332517898]]],LA 422266153009162],LA 774069071446026]))
theorem chk_sA_3 : checkSTree 0 4 sched_sA 24 48 24 32 48 0 false 0 0 cert_sA_3 = true := by decide +kernel
def cert_sA_4 : STree := SE none none none none none (some (SM [SM [SM [SM [LA 5172208999956490,SM [SM [SL (SL (LA 3448123226652682) (SL (STau (some (LD [] [SE none (some (STau (some (LD [SE none none none none none (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 15305514324688922],SM [LA 15305514324688922,LA 7740874325557274,LA 20372217450528794]]))] [])) (some (LD [SE none none none none none (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 15305514324688922],SM [LA 15305514324688922,LA 7740874325557274,LA 20372217450528794]]))] [])))) (some (STau none (some (LD [SE none none none none none (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 15305514324688922],SM [LA 15305514324688922,LA 7740874325557274,LA 20372217450528794]]))] [])))) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))]))) (STau (some (LD [] [SE none (some (STau (some (LD [SE none none none none none (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 15305514324688922],SM [LA 15305514324688922,LA 7740874325557274,LA 20372217450528794]]))] [])) (some (LD [SE none none none none none (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 20372218526662682],SM [LA 20372218526662682,LA 7740874325557274,LA 20372217450528794]]))] [])))) (some (STau none (some (LD [SE none none none none none (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 20372218526662682],SM [LA 20372218526662682,LA 7740874325557274,LA 20372217450528794]]))] [])))) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))]))))) (SL (SL (STau (some (LD [] [SE none (some (STau (some (LD [SE none none none none none (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 20372218526662682],LA 36276190373314690]))] [])) (some (LD [SE none none none none none (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 20372218526662682],LA 36276190373314690]))] [])))) (some (STau none (some (LD [SE none none none none none (some (SM [SM [LA 7740874325557274,LA 20372217450528794,LA 20372218526662682],LA 36276190373314690]))] [])))) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))]))) (STau (some (LD [] [SE none (some (LA 13581375934365714)) (some (LA 13581375934365714)) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))])))) (LA 6825873413046282)),SL (SL (LA 3448123226652682) (SL (STau (some (LD [] [SE none (some (STau (some (LD [SE none none none none none (some (SM [SM [LA 20372217450528794,LA 15305514324688922,LA 7740874325557274],LA 493683958939778]))] [])) (some (LD [SE none none none none none (some (SM [SM [LA 20372217450528794,LA 15305514324688922,LA 7740874325557274],LA 493683958939778]))] [])))) (some (STau none (some (LD [SE none none none none none (some (SM [SM [LA 20372217450528794,LA 15305514324688922,LA 7740874325557274],LA 493683958939778]))] [])))) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))]))) (STau (some (LD [] [SE none (some (STau (some (LD [SE none none none none none (some (SM [SM [LA 20372217450528794,LA 15305514324688922,LA 7740874325557274],LA 493683958939778]))] [])) (some (LD [SE none none none none none (some (SM [SM [LA 20372217450528794,LA 20372218526662682,LA 7740874325557274],LA 493683958939778]))] [])))) (some (STau none (some (LD [SE none none none none none (some (SM [SM [LA 20372217450528794,LA 20372218526662682,LA 7740874325557274],LA 493683958939778]))] [])))) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))]))))) (SL (SL (STau (some (LD [] [SE none (some (STau (some (LD [SE none none none none none (some (SM [SM [LA 20372217450528794,LA 20372218526662682,LA 7740874325557274],LA 493683958939778]))] [])) (some (LD [SE none none none none none (some (SM [SM [LA 20372217450528794,LA 20372218526662682,LA 7740874325557274],LA 493683958939778]))] [])))) (some (STau none (some (LD [SE none none none none none (some (SM [SM [LA 20372217450528794,LA 20372218526662682,LA 7740874325557274],LA 493683958939778]))] [])))) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))]))) (STau (some (LD [] [SE none (some (LA 13581375934365714)) (some (LA 13581375934365714)) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))])))) (LA 6825873413046282))],SM [SL (SL (LA 2322223319810058) (SL (STau (some (LD [] [SE none (some (LA 4714845448503314)) (some (LA 4714845448503314)) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))]))) (LA 2462976914292746))) (LA 2462976914292746),SL (SL (LA 2322223319810058) (SL (STau (some (LD [] [SE none (some (LA 4714845448503314)) (some (LA 4714845448503314)) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))]))) (LA 2462976914292746))) (LA 2462976914292746)]]],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau (some (LD [] [SE none (some (LA 2674118581616658)) (some (LA 2674118581616658)) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))]))) (STau (some (LD [] [SE none (some (LA 9077674301784082)) (some (LA 9077674301784082)) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))])))) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau (some (LD [] [SE none (some (LA 2674118581616658)) (some (LA 2674118581616658)) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))]))) (STau (some (LD [] [SE none (some (LA 10203574208626706)) (some (LA 10203574208626706)) none (some (LA 492594094735370)) (some (LA 774069071446026))])) (some (LD [] [SE none none none none (some (LA 492594094735370)) (some (LA 774069071446026))])))) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (LA 3483324779167754) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [SM [SM [LA 5172243360481306,SL (LA 5172208999956506) (LA 6861110400614426)],SM [SL (LA 5172208999956506) (LA 2462976914030602),SL (LA 5172208999956506) (LA 2462976914030602)]],LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],SM [SM [SL (SL (LA 492653150797834) (LA 2674118581616666)) (LA 2674118581616666),SL (SL (LA 492653150797834) (LA 2674118581616666)) (LA 2674118581616666)],LA 2603714402385930]],SM [SM [SM [SL (SL (SL (STau (some (LD [] [SE none (some (LA 985190336364554)) (some (LA 985190336364554)) none (some (LA 985190336364554)) (some (LA 985190336364554))])) (some (LD [] [SE none none none none (some (LA 985190336364554)) (some (LA 985190336364554))]))) (STau (some (LD [] [SE none (some (LA 985190336364554)) (some (LA 985190336364554)) none (some (LA 985190336364554)) (some (LA 985190336364554))])) (some (LD [] [SE none none none none (some (LA 985190336364554)) (some (LA 985190336364554))])))) (SL (STau (some (LD [] [SE none (some (LA 985190336364554)) (some (LA 985190336364554)) none (some (LA 985190336364554)) (some (LA 985190336364554))])) (some (LD [] [SE none none none none (some (LA 985190336364554)) (some (LA 985190336364554))]))) (LA 2462976914030602))) (LA 2462976914030602),SL (SL (SL (STau (some (LD [] [SE none (some (LA 985190336364554)) (some (LA 985190336364554)) none (some (LA 985190336364554)) (some (LA 985190336364554))])) (some (LD [] [SE none none none none (some (LA 985190336364554)) (some (LA 985190336364554))]))) (STau (some (LD [] [SE none (some (LA 985190336364554)) (some (LA 985190336364554)) none (some (LA 985190336364554)) (some (LA 985190336364554))])) (some (LD [] [SE none none none none (some (LA 985190336364554)) (some (LA 985190336364554))])))) (SL (STau (some (LD [] [SE none (some (LA 985190336364554)) (some (LA 985190336364554)) none (some (LA 985190336364554)) (some (LA 985190336364554))])) (some (LD [] [SE none none none none (some (LA 985190336364554)) (some (LA 985190336364554))]))) (LA 2462976914030602))) (LA 2462976914030602)],SM [SL (SL (LA 492653150797834) (LA 6861093220745242)) (LA 6861109326053402),SL (SL (LA 492653150797834) (LA 492790593159194)) (LA 6861109326053402)]],SM [LA 6861057784872970,LA 3448139332517898]]],LA 422266153009162],LA 774069071446026]))
theorem chk_sA_4 : checkSTree 0 4 sched_sA 24 48 32 40 48 0 false 0 0 cert_sA_4 = true := by decide +kernel
def cert_sA_5 : STree := SE none none none none none (some (SM [SM [SM [SM [SM [SM [LA 5172243360481290,SL (LA 3483333369626634) (LA 6861110400614410)],SM [SL (LA 5172208999956490) (LA 6825874487836682),SL (LA 5172208999956490) (LA 4574074674151434)]],SM [SM [SL (SL (SL (LA 3448123226652682) (STau (some (LA 3448123226652682)) (some (LD [] [SE none none none none none (some (LA 774069071446026))])))) (SL (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))) (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))))) (SL (SL (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))) (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))])))) (LA 6825873413046282)),SL (SL (SL (LA 3448123226652682) (STau (some (LA 3448123226652682)) (some (LD [] [SE none none none none none (some (LA 774069071446026))])))) (SL (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))) (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))))) (SL (SL (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))) (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))])))) (LA 6825873413046282))],SM [SL (SL (SL (LA 2322223319810058) (STau (some (LA 2322223319810058)) (some (LD [] [SE none none none none none (some (LA 774069071446026))])))) (SL (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))) (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))))) (LA 2462976914292746),SL (SL (SL (LA 2322223319810058) (STau (some (LA 2322223319810058)) (some (LD [] [SE none none none none none (some (LA 774069071446026))])))) (SL (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))) (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))))) (LA 2462976914292746)]]],LA 2674170121224202,SM [SM [SM [SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))) (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))])))) (LA 4574047830605834)) (LA 4574047830605834),SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))]))) (STau (some (LD [] [SE none none none none none (some (LA 774069071446026))])) (some (LD [] [SE none none none none none (some (LA 774069071446026))])))) (LA 5136997784027146)) (LA 5136997784027146)],SM [SL (LA 4609259046273034) (LA 6861109326053386),SL (SL (SL (LA 3483324779167754) (STau (some (LA 3483324779167754)) (some (LD [] [SE none none none none none (some (LA 774069071446026))])))) (LA 6861058859958282)) (LA 6861109326053386)]],LA 3448147922714634]],SM [SM [SM [SM [LA 5172243360481306,SL (SL (LA 5172208999956506) (LA 6861110400614426)) (LA 6861110400614426)],SM [SL (SL (LA 5172208999956506) (SL (LA 5172208999956506) (LA 6825874487836698))) (LA 2462976914030602),SL (SL (LA 5172208999956506) (SL (LA 5172208999956506) (LA 4574074674151450))) (LA 2462976914030602)]],LA 5172207924609034],SM [SM [LA 6861032015069194,LA 2603714402385930],SM [SM [SL (SL (SL (LA 492653150797834) (LA 492790593159194)) (LA 2674118581616666)) (LA 2674118581616666),SL (SL (SL (LA 492653150797834) (LA 6861093220745242)) (LA 2674118581616666)) (LA 2674118581616666)],LA 2603714402385930]],SM [SM [SM [SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LA 985190336364554))])) (some (LD [] [SE none none none none none (some (LA 985190336364554))]))) (STau (some (LD [] [SE none none none none none (some (LA 985190336364554))])) (some (LD [] [SE none none none none none (some (LA 985190336364554))])))) (SL (STau (some (LD [] [SE none none none none none (some (LA 985190336364554))])) (some (LD [] [SE none none none none none (some (LA 985190336364554))]))) (LA 4574047830605850))) (LA 2462976914030602),SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LA 985190336364554))])) (some (LD [] [SE none none none none none (some (LA 985190336364554))]))) (STau (some (LD [] [SE none none none none none (some (LA 985190336364554))])) (some (LD [] [SE none none none none none (some (LA 985190336364554))])))) (SL (STau (some (LD [] [SE none none none none none (some (LA 985190336364554))])) (some (LD [] [SE none none none none none (some (LA 985190336364554))]))) (LA 5136997784027162))) (LA 2462976914030602)],SM [SL (SL (SL (LA 492653150797834) (LA 6861093220745242)) (LA 6861093220745242)) (LA 6861109326053402),SL (SL (SL (LA 492653150797834) (LA 492790593159194)) (LA 492790593159194)) (LA 6861109326053402)]],SM [LA 6861057784872970,LA 3448139332517898]]],LA 422266153009162],LA 774069071446026]))
theorem chk_sA_5 : checkSTree 0 4 sched_sA 24 48 40 48 48 0 false 0 0 cert_sA_5 = true := by decide +kernel
def cert_sB_0 : STree := SE (some (SM [SM [SM [SM [SM [SL (LB [43,67,61,10,35,59] [528,1347]) (LB [10,119,167,43,59,67] [528,1347]),SL (LB [43,66,61,10,35,59] [528,1347]) (LB [10,119,167,43,59,83] [528,1347])],SM [SL (LB [43,61,87,10,34,59] [528,1347]) (LB [10,66,38,34,43,59] [528,1347]),LB [10,34,59,43,67] [528,1072,561]]],SM [SM [SL (LB [10,58,67,34,43,59] [528,1347]) (LB [10,58,67,34,43,83] [528,1347]),SL (LB [34,59,87,10,43,58] [528,1347]) (LB [10,58,66,34,43,83] [528,1347])],SM [SL (LB [43,67,87,10,35,58] [528,1347]) (LB [10,58,285,43,67,83] [528,1347]),SL (LB [10,35,58,43,66] [528,560,1073]) (LB [10,58,285,43,66,83] [528,1347])]],SM [SM [SL (LB [43,66,115,10,35,87] [528,1347]) (LB [43,66,115,10,58,83] [528,1347]),SL (LB [43,67,87,10,35] [528,579]) (LB [43,67,60,10,58,83] [528,1347])],SM [LB [10,34,67,43,115] [528,560,1073],SL (LB [43,115,87,10,34] [528,579]) (LB [10,58,38,34,43,83] [528,1347])]],SM [SM [SL (LB [10,34,87,43] [528,560,561]) (LB [10,66,115,34,43,83] [528,1347]),SL (LB [10,67,87,34,43] [528,579]) (LB [10,67,115,34,43,83] [528,1347])],SM [SL (LB [35,58,87,10,43,66] [528,1347]) (LB [10,115,167,43,58,66] [528,1347]),SL (LB [35,58,87,10,43,67] [528,1347]) (LB [10,115,167,43,58,67] [528,1347])]],LB [10,60,62,43,58] [528,579],SM [LB [10,34,59,43,58] [528,1072,1073],SM [SL (LB [10,59,87,35,43,58] [528,1347]) (LB [10,59,167,43,58,67] [528,1347]),SL (LB [10,59,87,35,43,58] [528,1347]) (LB [10,59,167,43,58,66] [528,1347])]],SM [SM [SL (LB [10,35,60,43,58] [528,1072,1073]) (LB [10,167,231,43,58,83] [528,1347]),SL (LB [43,58,67,10,35,60] [528,1347]) (LB [10,167,231,43,58,67] [528,1347])],LB [10,34,60,43,58] [528,1072,1073]]],LB [10,42,46,83] [528,560,561],SM [SM [SM [SL (LB [10,83,44,35,42,60] [528,1347]) (LB [10,83,44,42,115,60] [528,1347]),SL (LB [10,83,44,35,42,67] [528,1347]) (LB [10,83,44,42,67,115] [528,1347])],LB [10,83,44,34,42,60] [528,1347]],SM [SM [SL (SL (SL (LB [10,83,44,34,42,87] [528,1347]) (LB [10,66,83,34,59,119] [528,1347])) (LB [10,66,83,34,59,119] [528,1347])) (LB [10,66,83,34,42,115] [528,1347]),SL (SL (SL (LB [10,67,44,34,42,87] [528,1347]) (LB [10,67,44,34,59,119] [528,1347])) (LB [10,67,44,34,59,119] [528,1347])) (LB [10,67,44,34,42,115] [528,1347])],SM [SL (LB [10,83,44,35,42,61] [528,1347]) (LB [10,83,44,59,115,119] [528,1347]),SL (LB [10,83,44,35,42,67] [528,1347]) (LB [10,83,44,42,67,115] [528,1347])]],SM [SM [SL (LB [10,58,83,35,42,67] [528,1347]) (LB [10,58,83,42,67,283] [528,1347]),SL (SL (SL (LB [10,58,83,35,42,87] [528,1347]) (STau (some (LB [10,58,83,35,42,87] [528,1347])) (some (LD [SE (some (LB [10,42,58,67,82,283] [528,1347])) (some (LB [10,42,58,67,82,283] [528,1347])) none none none none] [])))) (LB [10,58,83,35,42,283] [528,1347])) (LB [10,58,83,42,283,46] [528,1347])],SM [SL (LB [10,58,83,34,42,59] [528,1347]) (LB [10,58,66,34,42,38] [528,1347]),SL (LB [10,58,67,34,42,59] [528,1347]) (LB [10,58,67,34,42,38] [528,1347])]],SM [LB [10,83,44,34,42,115] [528,1347],SM [SL (LB [10,83,44,35,42,67] [528,1347]) (LB [10,58,83,42,67,60] [528,1347]),SL (LB [10,83,44,35,42,115] [528,1347]) (LB [10,58,83,42,115,60] [528,1347])]],LB [10,83,44,42,58,59] [528,1347],LB [10,83,44,42,58,287] [528,1347],SM [SM [LB [10,59,44,42,58,67] [528,1347],SL (LB [10,59,44,35,42,58] [528,1347]) (LB [10,59,44,42,58,114] [528,1347])],LB [10,59,44,34,42,58] [528,1347]]],SM [SM [SM [SL (LB [34,43,119,10,42,115] [528,1347]) (LB [10,58,38,34,42,115] [528,1347]),LB [10,34,67,42,115] [528,560,1073]],SM [SL (LB [42,66,115,10,35,119] [528,1347]) (SL (LB [42,66,115,10,35,58] [528,1347]) (SL (LB [42,66,115,10,35,58] [528,1347]) (STau (some (LD [SE (some (LB [10,114,60,42,58,130] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [10,114,60,42,58,130] [528,1347])) (some (LB [10,114,60,42,58,130] [528,1347])) none none none none] []))))),SL (LB [10,35,119,42,67] [528,1072,1073]) (SL (LB [42,67,60,10,35,58] [528,1347]) (SL (LB [42,67,60,10,35,58] [528,1347]) (STau (some (LD [SE (some (LB [10,114,60,42,58,131] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [10,114,60,42,58,131] [528,1347])) (some (LB [10,114,60,42,58,131] [528,1347])) none none none none] [])))))]],SM [SM [SL (LB [42,59,67,10,35,58] [528,1347]) (LB [10,82,115,42,58,59] [528,1347]),SL (LB [42,59,66,10,35,58] [528,1347]) (LB [10,82,115,42,58,59] [528,1347])],SM [SL (LB [10,34,43,42,59] [528,1072,561]) (LB [10,66,115,34,42,59] [528,1347]),LB [10,34,67,42,59] [528,1072,1073]]],LB [10,283,60,42,58,62] [528,1347],SM [SM [SL (LB [10,35,59,42,66] [528,560,1073]) (LB [10,59,82,42,66,114] [528,1347]),SL (LB [10,35,59,42,67] [528,560,1073]) (LB [10,59,82,42,67,114] [528,1347])],SM [SL (LB [10,34,43,42,59] [528,1072,561]) (LB [10,59,82,34,42,114] [528,1347]),SL (LB [10,34,43,42,59] [528,1072,561]) (LB [10,59,66,34,42,114] [528,1347])]],SM [LB [10,34,60,42,58] [528,1072,1073],SM [SL (LB [10,35,60,42,58] [528,1072,1073]) (LB [42,58,285,10,82,115] [528,1347]),SL (LB [42,58,67,10,35,60] [528,1347]) (LB [42,58,67,10,82,115] [528,1347])]],SM [SM [SL (LB [42,67,61,10,35,59] [528,1347]) (LB [10,82,119,42,59,67] [528,1347]),SL (LB [42,66,61,10,35,59] [528,1347]) (LB [10,82,119,42,59,115] [528,1347])],SM [SL (LB [34,43,59,10,42,61] [528,1347]) (LB [10,66,38,34,42,59] [528,1347]),LB [10,34,59,42,67] [528,1072,561]]],SM [SM [SL (LB [10,58,67,34,42,43] [528,1347]) (LB [10,58,67,34,42,163] [528,1347]),SL (LB [10,34,43,42,58] [528,1072,561]) (LB [10,58,66,34,42,163] [528,1347])],SM [SL (LB [10,35,58,42,67] [528,560,1073]) (SL (LB [10,58,82,35,42,67] [528,1347]) (SL (LB [10,58,82,35,42,67] [528,1347]) (LB [10,58,82,42,67,114] [528,1347]))),SL (LB [10,35,58,42,66] [528,560,1073]) (LB [10,58,82,42,66,62] [528,1347])]]],SM [SM [SM [SL (LB [10,42,59,35,58,67] [528,1347]) (LB [10,42,59,58,67,82] [528,1347]),LB [10,42,59,58,66,44] [528,1347]],LB [10,42,59,34,58,44] [528,1347]],SM [LB [10,34,42,58,44] [528,800,1073],SM [SL (LB [10,35,42,58,67] [528,800,1073]) (LB [10,42,163,58,67,82] [528,1347]),SL (LB [10,35,42,58,44] [528,800,1073]) (LB [10,42,163,58,82,115] [528,1347])]],SM [SM [SL (LB [35,59,44,10,42,66] [528,1347]) (LB [10,42,163,59,82,44] [528,1347]),SL (LB [35,59,44,10,67,61] [528,1347]) (LB [10,42,163,59,67,82] [528,1347])],SM [LB [10,42,67,34,59,44] [528,1347],SL (SL (SL (STau (some (LD [SE (some (LB [42,66,115,10,59,284] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [42,66,115,10,59,231] [528,1347])) (some (LB [10,14,231,42,59,115] [528,1347])) none none none none] []))) (LB [10,42,66,34,59,44] [528,1347])) (LB [10,42,66,34,59,44] [528,1347])) (LB [10,42,66,34,59,82] [528,1347])]],SM [SM [SL (SL (SL (STau (some (LD [SE (some (LB [42,66,115,58,285,287] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [42,66,115,58,285,287] [528,1347])) (some (LB [42,66,115,58,285,287] [528,1347])) none none none none] []))) (LB [10,42,66,34,59,44] [528,1347])) (LB [10,42,66,34,59,44] [528,1347])) (LB [10,42,66,34,82,44] [528,1347]),SL (LB [10,42,67,34,59,44] [528,1347]) (LB [10,42,67,34,82,44] [528,1347])],SM [SL (LB [10,35,42,66,44] [528,800,1073]) (LB [10,42,163,66,82,44] [528,1347]),SL (SL (SL (LB [10,35,42,67,71] [528,1072,1073]) (STau (some (LB [10,35,42,67,71] [528,1072,1073])) (some (LD [SE (some (LB [42,67,60,58,285,287] [528,1347])) (some (LB [42,67,60,58,285,287] [528,1347])) none none none none] [])))) (LB [10,42,163,35,67,167] [528,1347])) (LB [10,42,163,67,82,167] [528,1347])]],SM [SM [SL (LB [10,42,285,35,67,119] [528,1347]) (LB [10,42,58,67,82,167] [528,1347]),SL (LB [10,42,285,35,66,115] [528,1347]) (LB [10,42,58,66,82,115] [528,1347])],SM [SL (LB [10,42,285,34,115,119] [528,1347]) (LB [10,42,58,34,82,115] [528,1347]),SL (LB [10,42,67,34,115,119] [528,1347]) (LB [10,42,58,34,82,115] [528,1347])]],SM [SM [SL (SL (SL (LB [10,42,67,34,59,119] [528,1347]) (STau (some (LB [10,42,67,34,59,119] [528,1347])) (some (LD [SE (some (LB [10,82,131,42,58,282] [528,1347])) (some (LB [10,82,131,42,58,282] [528,1347])) none none none none] [])))) (SL (STau (some (LD [SE (some (LB [10,82,131,42,58,282] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [10,82,131,42,58,282] [528,1347])) (some (LB [10,82,131,42,58,282] [528,1347])) none none none none] []))) (STau (some (LB [10,42,67,34,44,38] [528,1347])) (some (LD [SE (some (LB [10,82,131,42,58,282] [528,1347])) (some (LB [10,82,131,42,58,282] [528,1347])) none none none none] []))))) (LB [10,42,67,34,82,44] [528,1347]),SL (SL (SL (LB [10,34,42,59,119] [528,800,1073]) (STau (some (LB [10,42,66,34,59,119] [528,1347])) (some (LD [SE (some (LB [10,82,130,42,58,282] [528,1347])) (some (LB [10,82,130,42,58,282] [528,1347])) none none none none] [])))) (SL (STau (some (LD [SE (some (LB [10,82,130,42,58,282] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [10,82,130,42,58,282] [528,1347])) (some (LB [10,82,130,42,58,282] [528,1347])) none none none none] []))) (STau (some (LB [10,42,66,34,44,38] [528,1347])) (some (LD [SE (some (LB [10,82,130,42,58,282] [528,1347])) (some (LB [10,82,130,42,58,282] [528,1347])) none none none none] []))))) (LB [10,42,66,34,82,44] [528,1347])],SM [LB [10,42,58,59,67] [528,784,1074],LB [10,42,58,59,66] [528,784,1074]]],LB [10,42,60,58,44,62] [528,1347]]],SM [SM [SM [SM [SL (LB [10,59,83,18,43,67] [528,1347]) (LB [10,59,83,18,67,115] [528,1347]),LB [10,59,83,18,66,22] [528,1347]],SM [SL (LB [10,34,59,18,43,119] [528,1347]) (LB [10,34,59,18,66,115] [528,1347]),LB [10,34,59,18,67,22] [528,1347]]],LB [10,83,22,18,58,60] [528,1347],SM [SM [LB [10,83,22,18,59,66] [528,1347],SL (LB [10,83,22,18,43,59] [528,1347]) (LB [10,83,22,18,59,114] [528,1347])],SM [LB [10,34,83,18,59,67] [528,1347],SL (LB [10,34,83,18,43,59] [528,1347]) (LB [10,34,83,18,59,66] [528,1347])]],SM [SM [SL (SL (SL (STau (some (LD [SE (some (LB [10,58,163,34,83,60] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [10,58,163,34,83,60] [528,1347])) (some (LB [14,38,46] [528])) none none none none] []))) (STau (some (LD [SE (some (LB [10,58,163,34,83,227] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [10,58,163,34,83,227] [528,1347])) (some (LB [14,38,46] [528])) none none none none] [])))) (LB [10,34,83,18,43,115] [528,1347])) (LB [22,62,231] [528]),LB [10,34,83,18,67,22] [528,1347]],SM [LB [10,58,83,18,66,22] [528,1347],SL (LB [10,58,83,18,43,67] [528,1347]) (LB [10,58,83,18,67,115] [528,1347])]],SM [SM [SL (LB [10,83,22,18,43,67] [528,1347]) (LB [10,58,83,18,67,167] [528,1347]),LB [10,83,22,18,66] [528,579]],SM [SL (SL (SL (STau (some (LD [SE (some (LB [10,66,163,34,58,285] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [10,66,163,34,58,285] [528,1347])) (some (LB [14,38,46] [528])) none none none none] []))) (STau (some (LD [SE (some (LB [10,66,114,34,58,285] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [10,66,114,34,58,285] [528,1347])) (some (LB [14,38,46] [528])) none none none none] [])))) (LB [10,34,58,18,43,287] [528,1347])) (LB [10,34,58,18,66,60] [528,1347]),LB [10,34,83,18,67,22] [528,1347]]],LB [10,83,22,18,58,59] [528,1347],LB [10,83,60,18,58,22] [528,1347]],LB [10,42,22,18,83,44] [528,1347],LB [18,43,22,10,82] [528,579],LB [10,18,22,42] [528,560,561],SM [LB [10,44,22,18,42,58] [528,1347],LB [10,115,44,18,42,58] [528,1347],SM [LB [10,59,44,18,42,167] [528,1347],SM [LB [10,34,59,18,42,67] [528,1347],SL (LB [10,34,59,18,22,119] [528,1347]) (LB [10,34,59,18,42,66] [528,1347])]],LB [10,44,22,18,42,60] [528,1347],SM [LB [10,44,22,18,42,167] [528,1347],SM [SL (LB [10,34,44,18,42,61] [528,1347]) (LB [10,34,44,18,42,66] [528,1347]),LB [10,34,44,18,42,67] [528,1347]]],SM [SM [LB [10,34,44,18,42,67] [528,1347],SL (LB [10,34,44,18,42,59] [528,1347]) (LB [22,46,231] [528])],LB [10,58,44,18,42,167] [528,1347]],SM [LB [10,44,22,18,42,167] [528,1347],SM [LB [10,34,44,18,42,67] [528,1347],SL (SL (SL (STau (some (LD [SE (some (LB [10,42,66,34,58,82] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [10,42,66,34,58,82] [528,1347])) (some (LB [14,38,62] [528])) none none none none] []))) (STau (some (LD [SE (some (LB [10,42,66,34,58,82] [528,1347])) none none none none none] [])) (some (LD [SE (some (LB [10,42,66,34,58,82] [528,1347])) (some (LB [14,38,62] [528])) none none none none] [])))) (SL (STau (some (LD [SE (some (LB [38,46,62] [528])) none none none none none] [])) (some (LD [SE (some (LB [10,42,66,34,58,82] [528,1347])) (some (LB [14,38,62] [528])) none none none none] []))) (LB [10,34,58,18,42,66] [528,1347]))) (LB [10,34,58,18,42,66] [528,1347])]]]]])) none none none none none
theorem chk_sB_0 : checkSTree 1 8 sched_sB 24 48 0 8 48 0 false 0 0 cert_sB_0 = true := by decide +kernel
def cert_sB_1 : STree := SE (some (SM [SM [SM [LB [10,43,119,59] [528,560,561],SM [SM [SL (LB [10,58,67,34,43,59] [528,1347]) (LB [10,58,67,34,43,83] [528,1347]),SL (LB [10,34,58,43,59] [528,560,1073]) (LB [10,58,66,34,43,83] [528,1347])],SM [SL (LB [10,35,58,43,67] [528,560,1073]) (LB [10,58,285,43,67,83] [528,1347]),SL (LB [10,35,58,43,66] [528,560,1073]) (LB [10,58,285,43,66,83] [528,1347])]],SM [SM [SL (SL (LB [43,66,115,10,35,87] [528,1347]) (LB [43,66,115,10,35,58] [528,1347])) (LB [43,66,115,10,58,83] [528,1347]),SL (SL (LB [43,67,87,10,35] [528,579]) (LB [10,35,58,43,67] [528,1072,1073])) (LB [43,67,167,10,58,83] [528,1347])],SM [LB [10,34,67,43,115] [528,560,1073],SL (SL (LB [43,115,87,10,34] [528,579]) (LB [10,34,58,43,115,83] [528,1072,1329])) (LB [10,34,58,43,115,83] [528,1072,1329])]],SM [SM [SL (SL (LB [10,34,87,43] [528,560,561]) (LB [10,66,115,34,43,83] [528,1347])) (LB [10,66,115,34,43,83] [528,1347]),SL (SL (LB [10,67,87,34,43] [528,579]) (LB [10,67,115,34,43,83] [528,1347])) (LB [10,67,115,34,43,83] [528,1347])],SM [SL (LB [10,35,58,43,66] [528,1072,561]) (LB [10,115,167,43,58,66] [528,1347]),SL (LB [10,35,58,43,67] [528,1072,561]) (LB [10,115,167,43,58,67] [528,1347])]],SM [SM [SL (LB [10,35,58,43,67] [528,1072,561]) (LB [10,60,62,43,58,83] [528,1347]),SL (LB [10,35,58,43,66] [528,1072,561]) (LB [10,60,62,43,58,66] [528,1347])],SM [SL (SL (LB [34,58,87,10,43] [528,579]) (LB [10,66,60,34,43,58] [528,1347])) (LB [10,66,60,34,43,58] [528,1347]),LB [10,34,58,43,67] [528,1072,561]]],SM [LB [10,34,59,43,58] [528,1072,1073],SM [SL (LB [43,58,67,10,35,59] [528,1347]) (LB [10,59,167,43,58,67] [528,1347]),SL (LB [43,58,66,10,35,59] [528,1347]) (LB [10,59,167,43,58,66] [528,1347])]],SM [SM [SL (LB [10,35,60,43,58] [528,1072,1073]) (LB [10,167,231,43,58,83] [528,1347]),SL (LB [43,58,67,10,35,60] [528,1347]) (LB [10,167,231,43,58,67] [528,1347])],LB [10,34,60,43,58] [528,1072,1073]]],SM [SM [LB [59,83,167,10,34] [528,579],SM [SL (LB [10,35,42,59,67] [528,1072,801]) (LB [59,67,46,10,42,115] [528,1347]),SL (LB [59,66,83,10,35,42] [528,1347]) (LB [59,66,83,10,42,115] [528,1347])]],SM [SM [LB [42,58,285,10,66,83] [528,1347],SL (SL (LB [35,42,58,10,43,67] [528,1347]) (LB [10,60,46,35,42,58] [528,1347])) (LB [10,60,46,42,58,285] [528,1347])],LB [34,58,285,10,83,167] [528,1347]],LB [10,42,59,58,83] [528,560,1073],LB [10,42,60,58,83] [528,1072,1073],LB [42,59,119,10,83] [528,579],SM [SM [LB [10,42,58,66,83] [528,800,1073],SL (SL (LB [10,43,58,35,42,67] [528,1347]) (LB [10,58,46,35,42,67] [528,1347])) (LB [10,58,46,42,67] [528,579])],LB [10,34,58,83,167] [528,1072,1073]],SM [LB [10,34,167,83] [528,560,561],SM [SL (LB [10,35,42,66,83] [528,1072,801]) (LB [10,42,58,66,83] [528,800,1073]),SL (SL (LB [10,43,119,35,42,67] [528,1347]) (LB [10,35,42,58,67] [528,1072,1057])) (LB [10,42,58,67,46] [528,800,1073])]]],SM [SM [SM [SL (LB [10,35,83,42,60] [528,560,1073]) (LB [10,83,44,42,115,60] [528,1347]),SL (LB [10,35,83,42,67] [528,1072,1073]) (LB [10,83,44,42,67,115] [528,1347])],LB [10,34,83,42,60] [528,560,1073]],SM [LB [10,83,119,34,59] [528,579],SM [SL (LB [10,83,119,35,42,61] [528,1347]) (LB [10,83,44,59,115,119] [528,1347]),LB [10,83,119,59,67] [528,579]]],SM [SM [SL (LB [10,58,83,35,42,67] [528,1347]) (LB [10,58,83,42,67,283] [528,1347]),SL (SL (SL (LB [10,58,83,35,42,87] [528,1347]) (STau (some (LD [SE none (some (LB [10,42,58,67,82,283] [528,1347])) none none (some (LB [10,42,58,67,82,283] [528,1347])) none] [])) (some (LB [10,58,83,35,42,283] [528,1347])))) (LB [10,58,83,35,42,283] [528,1347])) (SL (LB [10,58,83,35,42,283] [528,1347]) (LB [10,58,83,42,163,283] [528,1347]))],SM [SL (LB [10,58,83,34,42,59] [528,1347]) (SL (LB [10,58,66,34,42,59] [528,1347]) (LB [10,58,66,34,42,38] [528,1347])),SL (LB [10,58,67,34,42,59] [528,1347]) (SL (LB [10,58,67,34,42,59] [528,1347]) (LB [10,58,67,34,42,38] [528,1347]))]],SM [LB [10,34,83,42,115] [528,560,1073],SM [SL (LB [10,35,83,42,67] [528,1072,1073]) (SL (LB [10,58,83,35,42,67] [528,1347]) (LB [10,58,83,42,67,163] [528,1347])),SL (LB [10,35,83,42,115] [528,560,1073]) (SL (LB [10,58,83,35,42,115] [528,1347]) (LB [10,58,83,42,115,163] [528,1347]))]],LB [10,42,59,58,83] [528,1072,561],SM [LB [10,34,58,42,83] [528,1072,561],SM [SL (LB [35,58,287,10,42,83] [528,1347]) (LB [10,83,44,42,58,231] [528,1347]),SL (LB [35,58,287,10,42,67] [528,1347]) (LB [10,83,44,42,58,231] [528,1347])]],SM [SM [SL (LB [42,58,67,10,35,59] [528,1347]) (LB [10,59,44,42,58,67] [528,1347]),SL (LB [10,35,59,42,58] [528,1072,1073]) (LB [10,59,44,42,58,114] [528,1347])],LB [10,34,59,42,58] [528,1072,1073]]],SM [SM [SM [SL (LB [10,34,43,42,115] [528,1072,561]) (LB [42,115,163,10,34,58] [528,1347]),LB [10,34,67,42,115] [528,560,1073]],SM [SL (SL (LB [42,66,115,10,35,119] [528,1347]) (LB [42,66,115,10,35,58] [528,1347])) (SL (LB [42,66,115,10,35,58] [528,1347]) (SL (STau (some (LD [SE none (some (LB [10,114,60,42,58,130] [528,1347])) none none (some (LB [10,114,60,42,58,130] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,114,60,42,58,130] [528,1347])) (some (LB [14,46,287] [528]))] []))) (STau (some (LD [SE none (some (LB [10,114,60,42,58,130] [528,1347])) none none (some (LB [10,114,60,42,58,130] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,114,60,42,58,130] [528,1347])) (some (LB [14,46,287] [528]))] []))))),SL (SL (LB [10,35,119,42,67] [528,1072,1073]) (LB [42,67,287,10,35,58] [528,1347])) (SL (LB [42,67,287,10,35,58] [528,1347]) (SL (STau (some (LD [SE none (some (LB [10,114,60,42,58,131] [528,1347])) none none (some (LB [10,114,60,42,58,131] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,114,60,42,58,131] [528,1347])) (some (LB [14,46,287] [528]))] []))) (STau (some (LD [SE none (some (LB [10,114,60,42,58,131] [528,1347])) none none (some (LB [10,114,60,42,58,131] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,114,60,42,58,131] [528,1347])) (some (LB [14,46,287] [528]))] [])))))]],SM [SM [SL (LB [42,59,67,10,35,58] [528,1347]) (LB [10,82,115,42,58,59] [528,1347]),SL (LB [42,59,66,10,35,58] [528,1347]) (LB [10,82,115,42,58,59] [528,1347])],SM [SL (LB [10,34,43,42,59] [528,1072,561]) (LB [10,66,115,34,42,59] [528,1347]),LB [10,34,67,42,59] [528,1072,1073]]],SM [LB [10,34,58,42,283] [528,1072,561],SM [SL (LB [10,35,58,42,67] [528,1072,561]) (LB [10,82,283,42,58,62] [528,1347]),LB [10,42,66,58,283] [528,1072,561]]],SM [SM [SL (LB [10,35,59,42,66] [528,560,1073]) (LB [10,59,82,42,66,114] [528,1347]),SL (LB [10,35,59,42,67] [528,560,1073]) (LB [10,59,82,42,67,114] [528,1347])],SM [SL (LB [10,34,43,42,59] [528,1072,561]) (LB [10,59,82,34,42,114] [528,1347]),SL (LB [10,34,43,42,59] [528,1072,561]) (LB [10,59,66,34,42,114] [528,1347])]],SM [LB [10,34,60,42,58] [528,1072,1073],SM [SL (LB [10,35,60,42,58] [528,1072,1073]) (LB [42,58,285,10,82,115] [528,1347]),SL (LB [42,58,67,10,35,60] [528,1347]) (LB [42,58,67,10,82,115] [528,1347])]],SM [SM [LB [10,42,67,59,119] [528,1072,561],SL (LB [35,59,119,10,42,66] [528,1347]) (LB [10,82,119,42,59,115] [528,1347])],SM [SL (LB [34,43,59,10,42,61] [528,1347]) (LB [10,66,119,34,42,59] [528,1347]),LB [10,67,119,34,42,59] [528,1347]]],SM [SM [SL (LB [10,58,67,34,42,43] [528,1347]) (LB [10,58,67,34,42,163] [528,1347]),SL (LB [10,34,43,42,58] [528,1072,561]) (LB [10,58,66,34,42,163] [528,1347])],SM [SL (LB [10,35,58,42,67] [528,560,1073]) (SL (LB [10,58,82,35,42,67] [528,1347]) (SL (STau (some (LD [SE none (some (LB [14,46,62] [528])) none none (some (LB [14,46,62] [528])) none] [])) (some (LD [SE none none none none (some (LB [14,46,62] [528])) (some (LB [14,46,62] [528]))] []))) (LB [10,58,82,42,67,114] [528,1347]))),SL (LB [10,35,58,42,66] [528,560,1073]) (SL (LB [10,58,82,35,42,66] [528,1347]) (LB [10,58,82,42,66,62] [528,1347]))]]],SM [SM [SM [SL (LB [10,42,59,35,58,67] [528,1347]) (LB [10,42,59,58,67,82] [528,1347]),LB [10,42,59,58,66,44] [528,1347]],LB [10,42,59,34,58,44] [528,1347]],SM [LB [10,34,42,58,44] [528,800,1073],SM [SL (LB [10,35,42,58,67] [528,800,1073]) (LB [10,42,163,58,67,82] [528,1347]),SL (LB [10,35,42,58,44] [528,800,1073]) (LB [10,42,163,58,82,115] [528,1347])]],SM [SM [SL (LB [35,59,44,10,42,66] [528,1347]) (LB [10,42,163,59,82,44] [528,1347]),LB [10,42,59,67,119] [528,1072,1074]],SM [LB [10,42,67,34,59,44] [528,1347],SL (LB [34,59,44,10,61,119] [528,1347]) (LB [10,42,66,34,59,82] [528,1347])]],SM [SM [SL (SL (SL (STau (some (LD [SE none (some (LB [42,66,115,58,285,287] [528,1347])) none none (some (LB [42,66,115,58,285,287] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [42,66,115,58,285,287] [528,1347])) (some (LB [10,58,14,42,66,115] [528,1347]))] []))) (STau (some (LB [10,42,66,34,59,44] [528,1347])) (some (LD [SE none none none none (some (LB [10,58,130,42,66,115] [528,1347])) (some (LB [10,58,130,42,66,115] [528,1347]))] [])))) (LB [10,42,66,34,59,44] [528,1347])) (LB [10,42,66,34,82,44] [528,1347]),SL (LB [10,42,67,34,59,44] [528,1347]) (LB [10,42,67,34,82,44] [528,1347])],SM [SL (LB [10,35,42,66,44] [528,800,1073]) (LB [10,42,163,66,82,44] [528,1347]),SL (SL (SL (LB [10,35,42,67,71] [528,1072,1073]) (STau (some (LD [SE none (some (LB [10,58,327,42,67,60] [528,1347])) none none (some (LB [10,58,327,42,67,12] [528,1347])) none] [])) (some (LB [10,42,167,35,67] [528,579])))) (LB [10,42,163,35,67,167] [528,1347])) (LB [10,42,163,67,82,167] [528,1347])]],SM [SM [SL (SL (LB [10,42,285,35,67,119] [528,1347]) (LB [10,42,58,35,67,167] [528,1347])) (LB [10,42,58,67,82,167] [528,1347]),SL (LB [10,42,285,35,66,115] [528,1347]) (LB [10,42,58,66,82,115] [528,1347])],SM [SL (SL (LB [10,42,285,34,115,119] [528,1347]) (SL (LB [10,42,58,34,115,119] [528,1347]) (STau (some (LB [10,42,58,34,115,119] [528,1347])) (some (LD [SE none none none none (some (LB [10,82,114,42,58,66] [528,1347])) (some (LB [10,82,114,42,58,66] [528,1347]))] []))))) (LB [10,42,58,34,82,115] [528,1347]),SL (SL (LB [10,42,67,34,115,119] [528,1347]) (SL (LB [10,42,58,34,115,119] [528,1347]) (STau (some (LB [10,42,58,34,115,119] [528,1347])) (some (LD [SE none none none none (some (LB [10,82,114,42,58,66] [528,1347])) (some (LB [10,82,114,42,58,66] [528,1347]))] []))))) (LB [10,42,58,34,82,115] [528,1347])]],SM [SM [SL (SL (SL (LB [10,42,67,34,59,119] [528,1347]) (STau (some (LD [SE none (some (LB [10,82,131,42,58,282] [528,1347])) none none (some (LB [10,82,131,42,58,282] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,82,131,42,58,282] [528,1347])) (some (LB [10,82,131,42,58,282] [528,1347]))] [])))) (SL (STau (some (LD [SE none (some (LB [10,82,131,42,58,282] [528,1347])) none none (some (LB [10,82,131,42,58,282] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,82,131,42,58,282] [528,1347])) (some (LB [10,82,131,42,58,282] [528,1347]))] []))) (STau (some (LD [SE none (some (LB [10,82,131,42,58,282] [528,1347])) none none (some (LB [10,82,131,42,58,282] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,82,131,42,58,282] [528,1347])) (some (LB [10,82,131,42,58,282] [528,1347]))] []))))) (LB [10,42,67,34,82,44] [528,1347]),SL (SL (SL (LB [10,34,42,59,119] [528,800,1073]) (STau (some (LD [SE none (some (LB [10,82,130,42,58,282] [528,1347])) none none (some (LB [10,82,130,42,58,282] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,82,130,42,58,282] [528,1347])) (some (LB [10,82,130,42,58,282] [528,1347]))] [])))) (SL (STau (some (LD [SE none (some (LB [10,82,130,42,58,282] [528,1347])) none none (some (LB [10,82,130,42,58,282] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,82,130,42,58,282] [528,1347])) (some (LB [10,82,130,42,58,282] [528,1347]))] []))) (STau (some (LD [SE none (some (LB [10,82,130,42,58,282] [528,1347])) none none (some (LB [10,82,130,42,58,282] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,82,130,42,58,282] [528,1347])) (some (LB [10,82,130,42,58,282] [528,1347]))] []))))) (LB [10,42,66,34,82,44] [528,1347])],SM [LB [10,42,58,59,67] [528,784,1074],LB [10,42,58,59,66] [528,784,1074]]],SM [SM [LB [10,42,58,66,44] [528,784,1074],SL (SL (SL (LB [35,58,44,10,67,71] [528,1347]) (LB [10,42,60,35,58,44] [528,1347])) (LB [10,42,163,35,58,44] [528,1347])) (LB [10,42,163,58,82,44] [528,1347])],SM [LB [10,42,67,34,58,44] [528,1347],SL (SL (SL (STau (some (LB [10,42,60,34,58,44] [528,1347])) (some (LD [SE none none none none (some (LB [10,58,82,42,66,114] [528,1347])) (some (LB [10,58,82,42,66,114] [528,1347]))] []))) (LB [10,42,60,34,58,44] [528,1347])) (LB [10,42,66,34,58,44] [528,1347])) (LB [10,42,66,34,58,82] [528,1347])]]]],SM [SM [SM [SM [SL (LB [10,59,83,18,43,67] [528,1347]) (LB [10,59,83,18,67,115] [528,1347]),SL (LB [10,59,83,18,43,66] [528,1347]) (LB [10,59,83,18,66,115] [528,1347])],SM [SL (LB [10,34,59,18,43,119] [528,1347]) (LB [10,34,59,18,66,115] [528,1347]),SL (LB [10,34,59,18,43,67] [528,1347]) (LB [10,34,59,18,67,115] [528,1347])]],SM [LB [10,34,83,18,58,60] [528,1347],SM [LB [10,18,58,67,83,60] [528,1072,1313],LB [10,18,58,66,83] [528,1072,801]]],SM [SM [LB [10,18,83,59,66] [528,1072,1073],SL (LB [10,18,83,43,59] [528,1072,1073]) (LB [10,83,22,18,59,114] [528,1347])],SM [LB [10,34,83,18,59,67] [528,1347],SL (LB [10,34,83,18,43,59] [528,1347]) (LB [10,34,83,18,59,66] [528,1347])]],SM [SM [SL (SL (SL (STau (some (LD [SE none (some (LB [14,38,46] [528])) none none (some (LB [14,38,46] [528])) none] [])) (some (LD [SE none none none none (some (LB [10,58,163,34,83,12] [528,1347])) (some (LB [10,58,163,34,83,12] [528,1347]))] []))) (STau (some (LD [SE none (some (LB [14,38,46] [528])) none none (some (LB [14,38,46] [528])) none] [])) (some (LB [10,34,83,18,43,115] [528,1347])))) (LB [10,34,83,18,43,115] [528,1347])) (LB [10,34,83,18,66,115] [528,1347]),SL (LB [10,34,83,18,43,67] [528,1347]) (LB [10,34,83,18,67,115] [528,1347])],SM [SL (LB [10,58,83,18,43,66] [528,1347]) (LB [10,58,83,18,66,115] [528,1347]),SL (LB [10,58,83,18,43,67] [528,1347]) (LB [10,58,83,18,67,115] [528,1347])]],SM [SM [SL (LB [10,18,83,43,67] [528,1072,1073]) (LB [10,58,83,18,67,167] [528,1347]),SL (LB [10,18,83,43,66] [528,1072,1073]) (LB [10,58,83,18,66,22] [528,1347])],SM [SL (SL (SL (STau (some (LD [SE none (some (LB [14,38,46] [528])) none none (some (LB [14,38,46] [528])) none] [])) (some (LD [SE none none none none (some (LB [10,66,163,34,58,285] [528,1347])) (some (LB [10,66,163,34,58,285] [528,1347]))] []))) (STau (some (LD [SE none (some (LB [14,38,46] [528])) none none (some (LB [14,38,46] [528])) none] [])) (some (LD [SE none none none none (some (LB [14,38,46] [528])) (some (LB [14,46,70] [528]))] [])))) (LB [10,34,58,18,43,287] [528,1347])) (LB [10,34,58,18,66,22] [528,1347]),SL (LB [10,34,83,18,43,67] [528,1347]) (LB [10,34,58,18,67,22] [528,1347])]],SM [LB [10,34,83,18,58,59] [528,1347],SM [LB [10,18,59,58,67] [528,1072,561],LB [10,18,59,58,66] [528,1072,561]]],SM [SM [SL (LB [43,58,119,10,18,83] [528,1347]) (LB [10,83,60,18,58,22] [528,1347]),LB [10,18,83,58,67] [528,1072,1073]],SM [LB [10,34,83,18,58,67] [528,1347],SL (LB [10,34,83,18,43,58] [528,1347]) (LB [10,34,83,18,58,66] [528,1347])]]],LB [10,18,42,83,44] [528,800,1073],SM [LB [10,18,43,58,115] [528,1072,801],SM [LB [10,34,59,18,43,82] [528,1347],SM [SL (SL (LB [10,35,59,18,43,66] [528,1347]) (LB [18,43,22,10,66] [528,579])) (LB [18,43,22,10,66] [528,579]),LB [10,18,43,59,67] [528,1072,1057]]],LB [18,43,58,10,82,60] [528,1347],LB [10,18,43,59,82] [528,1072,801],LB [10,18,43,58,82] [528,1072,1057],SM [LB [10,18,34,82,43] [528,800,833],SM [SL (SL (LB [10,35,287,18,43,66] [528,1347]) (LB [18,43,22,10,58,66] [528,1347])) (LB [18,43,22,10,58,66] [528,1347]),LB [10,18,43,67,82] [528,1072,801]]],LB [10,18,43,58,82] [528,1072,801]],SM [SM [LB [42,59,287,10,18,34] [528,1347],SM [SL (LB [42,59,66,10,18,61] [528,1347]) (LB [10,22,287,18,42,59] [528,1347]),SL (LB [42,59,287,10,18,61] [528,1347]) (LB [10,22,287,18,42,59] [528,1347])]],SM [SM [LB [10,18,58,42,67] [528,560,1073],LB [10,18,58,42,66] [528,560,1073]],SM [SL (LB [10,18,34,42,59] [528,800,1073]) (LB [10,34,22,18,42,66] [528,1347]),LB [10,18,34,42,67] [528,800,1073]]],SM [LB [10,18,34,42,283] [528,800,1073],SM [LB [10,18,283,42,67] [528,1072,1073],LB [10,18,283,42,66] [528,1072,1073]]],SM [SM [LB [10,18,59,42,66] [528,1072,561],LB [10,18,59,42,67] [528,1072,561]],LB [10,18,34,42,59] [528,800,1073]],LB [42,58,285,10,18,115] [528,1347],SM [SM [LB [10,18,59,42,67] [528,560,1073],LB [10,18,59,42,66] [528,560,1073]],SM [SL (SL (SL (STau (some (LD [SE none (some (LB [14,38,231] [528])) none none (some (LB [14,38,231] [528])) none] [])) (some (LD [SE none none none none (some (LB [10,66,83,34,42,12] [528,1347])) (some (LB [14,62,231] [528]))] []))) (STau (some (LB [10,34,43,18,42,22] [528,1347])) (some (LD [SE none none none none (some (LB [14,38,231] [528])) (some (LB [14,46,62] [528]))] [])))) (LB [10,34,59,18,42,22] [528,1347])) (LB [10,34,59,18,42,66] [528,1347]),LB [10,34,59,18,42,67] [528,1347]]],LB [10,18,58,42,60] [528,1072,561]],SM [SM [SM [LB [18,42,59,10,58,67] [528,1347],LB [18,42,59,10,58,66] [528,1347]],LB [18,42,59,10,34,58] [528,1347]],LB [10,18,42,58,115] [528,1072,801],SM [SM [SL (LB [18,42,167,59,119] [528,579]) (LB [10,59,44,18,42,66] [528,1347]),SL (LB [18,42,167,10,59,67] [528,1347]) (LB [10,59,44,18,42,163] [528,1347])],SM [LB [10,34,59,18,42,67] [528,1347],SL (SL (SL (STau (some (LD [SE none (some (LB [14,38,231] [528])) none none (some (LB [14,38,231] [528])) none] [])) (some (LD [SE none none none none (some (LB [10,42,66,34,82,44] [528,1347])) (some (LB [14,46,231] [528]))] []))) (STau (some (LB [10,34,59,18,22,119] [528,1347])) (some (LD [SE none none none none (some (LB [14,38,231] [528])) (some (LB [14,46,70] [528]))] [])))) (LB [10,34,59,18,22,119] [528,1347])) (LB [10,34,59,18,42,66] [528,1347])]],SM [LB [10,18,34,60,42] [528,800,833],SM [LB [10,18,42,66,60] [528,1072,801],LB [10,18,42,67,60] [528,1072,1057]]],SM [SM [SL (SL (LB [18,42,61,10,35,59] [528,1347]) (LB [10,44,22,18,42,163] [528,1347])) (LB [10,44,22,18,42,114] [528,1347]),LB [10,18,42,59,66] [528,1072,1057]],SM [SL (LB [18,42,61,10,34,59] [528,1347]) (LB [10,34,44,18,42,66] [528,1347]),LB [18,42,67,10,34,59] [528,1347]]],SM [SM [SL (LB [18,42,67,10,34,59] [528,1347]) (LB [10,34,44,18,42,67] [528,1347]),SL (LB [10,18,34,59,42] [528,800,833]) (LB [10,34,44,18,42,66] [528,1347])],SM [SL (LB [18,42,167,10,58,59] [528,1347]) (LB [10,58,44,18,42,115] [528,1347]),LB [10,18,42,58,66] [528,1072,1057]]],SM [SM [SL (SL (LB [18,42,167,10,35,66] [528,1347]) (LB [22,167,231] [528])) (LB [10,58,44,18,42,66] [528,1347]),SL (SL (LB [18,42,167,10,35,67] [528,1347]) (LB [22,167,231] [528])) (LB [10,58,44,18,42,163] [528,1347])],SM [SL (SL (SL (STau (some (LB [10,34,44,18,42,67] [528,1347])) (some (LD [SE none none none none (some (LB [10,42,66,34,58,82] [528,1347])) (some (LB [14,46,62] [528]))] []))) (LB [10,34,44,18,42,67] [528,1347])) (LB [10,34,58,18,42,67] [528,1347])) (LB [10,34,58,18,42,67] [528,1347]),SL (SL (SL (STau (some (LD [SE none (some (LB [14,38,62] [528])) none none (some (LB [14,38,62] [528])) none] [])) (some (LD [SE none none none none (some (LB [10,42,66,34,58,82] [528,1347])) (some (LB [14,46,62] [528]))] []))) (STau (some (LD [SE none (some (LB [14,38,62] [528])) none none (some (LB [14,38,62] [528])) none] [])) (some (LD [SE none none none none (some (LB [14,38,62] [528])) (some (LB [14,46,62] [528]))] [])))) (SL (STau (some (LD [SE none (some (LB [14,38,62] [528])) none none (some (LB [14,38,62] [528])) none] [])) (some (LD [SE none none none none (some (LB [14,38,62] [528])) (some (LB [14,46,62] [528]))] []))) (LB [10,34,58,18,42,66] [528,1347]))) (LB [10,34,58,18,42,66] [528,1347])]]]]])) (some (SM [SM [SM [LB [10,43,14,59] [528,560,561],SM [LB [10,58,14,34,43] [528,579],SM [SL (LB [10,58,14,35,43,67] [528,1347]) (LB [10,58,285,43,67,83] [528,1347]),SL (LB [10,58,14,35,43,66] [528,1347]) (LB [10,58,285,43,66,83] [528,1347])]],SM [SM [SL (SL (LB [10,14,87,35,43,66] [528,1347]) (LB [43,66,115,10,35,58] [528,1347])) (LB [43,66,115,10,58,83] [528,1347]),SL (SL (LB [10,14,87,35,43,67] [528,1347]) (LB [10,35,58,43,67] [528,1072,1073])) (LB [43,67,167,10,58,83] [528,1347])],LB [10,34,14,43,115] [528,1072,1073]],LB [10,43,14,58] [528,560,561],LB [10,43,14,58] [528,560,561],SM [LB [43,58,14,10,34,59] [528,1347],SM [SL (LB [43,58,67,10,35,59] [528,1347]) (LB [10,59,167,43,58,67] [528,1347]),SL (LB [43,58,66,10,35,59] [528,1347]) (LB [10,59,167,43,58,66] [528,1347])]],SM [SM [SL (LB [10,35,60,43,58] [528,1072,1073]) (LB [10,14,231,43,58,83] [528,1347]),LB [43,58,67,10,60,14] [528,1347]],LB [34,60,14,10,43,58] [528,1347]]],SM [LB [10,42,14,59,83] [528,1072,1073],SM [SM [LB [42,58,285,10,66,83] [528,1347],SL (SL (LB [10,43,14,35,42,58] [528,1347]) (LB [10,60,46,35,42,58] [528,1347])) (LB [10,60,46,42,58,285] [528,1347])],LB [34,58,285,10,83,167] [528,1347]],LB [10,42,59,58,83] [528,560,1073],LB [42,60,14,10,58,83] [528,1347],LB [42,59,14,10,83,119] [528,1347],SM [SM [LB [10,58,14,42,66,83] [528,1347],SL (LB [10,58,14,35,42,67] [528,1347]) (LB [14,46,287] [528])],LB [10,58,14,34,83,167] [528,1347]],SM [LB [10,34,14,83,167] [528,1072,1073],SM [LB [10,42,14,66,83] [528,1072,1073],SL (SL (LB [10,43,14,35,42,67] [528,1347]) (LB [10,14,46,35,42,67] [528,1347])) (LB [10,14,46,42,67] [528,579])]]],SM [SM [SM [SL (LB [10,35,83,42,60] [528,560,1073]) (LB [10,83,44,42,115,60] [528,1347]),SL (LB [10,35,83,42,67] [528,1072,1073]) (LB [10,83,44,42,67,115] [528,1347])],LB [34,60,14,10,42,83] [528,1347]],SM [LB [10,83,119,34,59,14] [528,1347],SM [SL (LB [10,83,119,35,42,61] [528,1347]) (LB [10,83,44,59,115,119] [528,1347]),LB [10,83,119,59,67] [528,579]]],SM [SM [SL (LB [10,58,83,35,42,67] [528,1347]) (LB [10,58,83,42,67,283] [528,1347]),SL (SL (SL (LB [10,58,83,35,42,87] [528,1347]) (STau (some (LD [SE none (some (LB [10,42,58,67,82,283] [528,1347])) none none (some (LB [10,42,58,67,82,283] [528,1347])) none] [])) (some (LB [10,58,83,35,42,283] [528,1347])))) (LB [10,58,83,35,42,283] [528,1347])) (SL (LB [10,58,83,35,42,283] [528,1347]) (LB [10,58,83,42,163,283] [528,1347]))],SM [SL (LB [10,58,83,34,42,59] [528,1347]) (SL (LB [10,58,66,34,42,59] [528,1347]) (LB [10,58,66,34,42,38] [528,1347])),SL (LB [10,58,67,34,42,59] [528,1347]) (SL (LB [10,58,67,34,42,59] [528,1347]) (LB [10,58,67,34,42,38] [528,1347]))]],SM [LB [10,34,83,42,115] [528,560,1073],SM [SL (LB [10,35,83,42,67] [528,1072,1073]) (SL (LB [10,58,83,35,42,67] [528,1347]) (LB [10,58,83,42,67,163] [528,1347])),SL (LB [10,35,83,42,115] [528,560,1073]) (SL (LB [10,58,83,35,42,115] [528,1347]) (LB [10,58,83,42,115,163] [528,1347]))]],LB [10,42,59,58,83] [528,1072,561],SM [LB [34,58,14,10,42,83] [528,1347],SM [SL (LB [35,58,287,10,42,83] [528,1347]) (LB [10,83,44,42,58,231] [528,1347]),SL (LB [35,58,287,10,42,67] [528,1347]) (LB [10,83,44,42,58,231] [528,1347])]],SM [SM [SL (LB [42,58,67,10,35,59] [528,1347]) (LB [10,59,44,42,58,67] [528,1347]),SL (LB [10,35,59,42,58] [528,1072,1073]) (LB [10,59,44,42,58,114] [528,1347])],LB [10,34,59,42,58] [528,1072,1073]]],SM [SM [LB [10,34,14,42,115] [528,1072,1073],SM [SL (SL (LB [10,14,119,35,42,66] [528,1347]) (LB [42,66,115,10,35,58] [528,1347])) (SL (LB [42,66,115,10,35,58] [528,1347]) (SL (STau (some (LD [SE none (some (LB [10,114,60,42,58,130] [528,1347])) none none (some (LB [10,114,60,42,58,130] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,114,60,42,58,130] [528,1347])) (some (LB [14,46,287] [528]))] []))) (STau (some (LD [SE none (some (LB [10,114,60,42,58,130] [528,1347])) none none (some (LB [10,114,60,42,58,130] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,114,60,42,58,130] [528,1347])) (some (LB [14,46,287] [528]))] []))))),SL (SL (LB [10,14,119,35,42,67] [528,1347]) (LB [42,67,287,10,35,58] [528,1347])) (SL (LB [42,67,287,10,35,58] [528,1347]) (SL (STau (some (LD [SE none (some (LB [10,114,60,42,58,131] [528,1347])) none none (some (LB [10,114,60,42,58,131] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,114,60,42,58,131] [528,1347])) (some (LB [14,46,287] [528]))] []))) (STau (some (LD [SE none (some (LB [10,114,60,42,58,131] [528,1347])) none none (some (LB [10,114,60,42,58,131] [528,1347])) none] [])) (some (LD [SE none none none none (some (LB [10,114,60,42,58,131] [528,1347])) (some (LB [14,46,287] [528]))] [])))))]],LB [42,59,14,10,58] [528,579],LB [10,42,283,58,14] [528,560,1073],SM [SM [SL (LB [10,35,59,42,66] [528,560,1073]) (LB [10,59,82,42,66,114] [528,1347]),SL (LB [10,35,59,42,67] [528,560,1073]) (LB [10,59,82,42,67,114] [528,1347])],LB [10,34,59,42,14] [528,560,1073]],LB [10,42,58,60,14] [528,1072,801],LB [10,42,14,59] [528,560,561],SM [LB [10,58,14,34,42] [528,579],SM [SL (LB [10,58,14,35,42,67] [528,1347]) (SL (LB [10,58,82,35,42,67] [528,1347]) (LB [10,58,82,42,14,62] [528,1347])),SL (LB [10,58,14,35,42,66] [528,1347]) (SL (LB [10,58,82,35,42,66] [528,1347]) (LB [10,58,82,42,66,62] [528,1347]))]]],SM [LB [10,42,59,58,44,14] [528,1347],SM [LB [10,42,14,34,58,44] [528,1347],SM [SL (LB [10,42,14,35,58,67] [528,1347]) (LB [10,42,163,58,67,82] [528,1347]),SL (LB [10,42,14,35,58,44] [528,1347]) (LB [10,42,163,58,82,115] [528,1347])]],LB [10,42,14,59,44] [528,579],SM [LB [10,42,14,34,44] [528,579],SM [SL (LB [10,42,14,35,66,44] [528,1347]) (LB [10,42,163,66,82,44] [528,1347]),SL (SL (SL (LB [10,42,14,35,67,71] [528,1347]) (STau (some (LD [SE none (some (LB [10,58,327,42,67,60] [528,1347])) none none (some (LB [10,58,327,42,67,12] [528,1347])) none] [])) (some (LB [10,42,14,35,67,167] [528,1347])))) (LB [10,42,163,35,67,167] [528,1347])) (LB [10,42,163,67,82,167] [528,1347])]],SM [SM [SL (SL (LB [10,42,285,35,67,119] [528,1347]) (LB [10,42,58,35,67,167] [528,1347])) (LB [10,42,58,67,82,167] [528,1347]),SL (LB [10,42,285,35,66,115] [528,1347]) (LB [10,42,58,66,82,115] [528,1347])],LB [10,42,285,34,44,14] [528,1347]],LB [10,42,14,58,59] [528,579],LB [10,42,14,58,44] [528,579]]],SM [SM [SM [SM [LB [10,59,83,18,67,14] [528,1347],LB [10,59,83,18,66,14] [528,1347]],SM [SL (LB [10,34,59,18,43,119] [528,1347]) (LB [10,34,59,18,66,115] [528,1347]),LB [10,34,59,18,67,14] [528,1347]]],LB [10,18,58,60,14] [528,1072,801],LB [10,18,83,59,14] [528,560,1073],SM [SM [SL (SL (SL (STau (some (LD [SE none (some (LB [14,38,46] [528])) none none (some (LB [14,38,46] [528])) none] [])) (some (LD [SE none none none none (some (LB [10,58,163,34,83,12] [528,1347])) (some (LB [10,58,163,34,83,12] [528,1347]))] []))) (STau (some (LB [10,34,83,18,14,38] [528,1347])) (some (LB [10,34,83,18,43,115] [528,1347])))) (LB [10,34,83,18,43,115] [528,1347])) (LB [14,38,231] [528]),LB [10,34,83,18,67,14] [528,1347]],SM [LB [10,58,83,18,66,14] [528,1347],LB [10,58,83,18,67,14] [528,1347]]],SM [SM [LB [10,18,83,67,14] [528,560,1073],LB [10,18,83,66,14] [528,560,1073]],SM [SL (SL (SL (STau (some (LD [SE none (some (LB [14,38,46] [528])) none none (some (LB [14,38,46] [528])) none] [])) (some (LD [SE none none none none (some (LB [10,66,163,34,58,285] [528,1347])) (some (LB [10,66,163,34,58,285] [528,1347]))] []))) (STau (some (LB [10,34,58,18,14,38] [528,1347])) (some (LD [SE none none none none (some (LB [14,38,46] [528])) (some (LB [14,46,70] [528]))] [])))) (LB [14,38,287] [528])) (LB [14,38,287] [528]),LB [10,34,83,18,67,14] [528,1347]]],LB [18,59,14,10,58] [528,579],LB [10,18,83,58,14] [528,560,1073]],LB [10,42,14,18,83,44] [528,1347],LB [18,43,14,10,82] [528,579],LB [10,18,14,42] [528,560,561],SM [LB [18,42,59,10,58,14] [528,1347],LB [10,18,42,58,115] [528,1072,801],SM [SM [LB [10,18,42,66,14] [528,1072,801],LB [10,18,42,59,67,14] [528,1072,1345]],SM [LB [10,34,59,18,42,67] [528,1347],SL (LB [10,34,59,18,14,119] [528,1347]) (LB [10,34,59,18,42,66] [528,1347])]],LB [10,18,42,60,14] [528,1072,801],LB [10,18,42,59,14] [528,1072,1073],SM [SM [LB [10,34,14,18,42,67] [528,1347],SL (LB [10,34,14,18,42,59] [528,1347]) (LB [14,38,231] [528])],SM [LB [10,58,14,18,67] [528,579],LB [10,58,14,18,42,66] [528,1347]]],SM [SM [LB [10,18,42,66,14] [528,1072,801],LB [10,18,42,67,14] [528,1072,1073]],SM [LB [10,34,14,18,42,67] [528,1347],SL (SL (SL (STau (some (LD [SE none (some (LB [14,38,62] [528])) none none (some (LB [14,38,62] [528])) none] [])) (some (LD [SE none none none none (some (LB [10,42,66,34,58,82] [528,1347])) (some (LB [14,46,62] [528]))] []))) (STau (some (LB [10,34,58,18,14,38] [528,1347])) (some (LD [SE none none none none (some (LB [14,38,62] [528])) (some (LB [14,46,62] [528]))] [])))) (LB [10,34,58,18,14,38] [528,1347])) (LB [10,34,58,18,42,66] [528,1347])]]]]])) none none none none
theorem chk_sB_1 : checkSTree 1 8 sched_sB 24 48 8 16 48 0 false 0 0 cert_sB_1 = true := by decide +kernel
def cert_sB_2 : STree := SE none (some (SM [SM [SM [LB [10,43,14,59] [528,560,561],SM [LB [10,58,14,34,43] [528,579],SM [SL (LB [10,58,14,35,43,67] [528,1347]) (LB [10,58,285,43,67,83] [528,1347]),SL (LB [10,58,14,35,43,66] [528,1347]) (LB [10,58,285,43,66,83] [528,1347])]],SM [SM [SL (SL (LB [10,14,87,35,43,66] [528,1347]) (LB [43,66,115,10,35,58] [528,1347])) (LB [43,66,115,10,58,83] [528,1347]),SL (SL (LB [10,14,87,35,43,67] [528,1347]) (LB [10,35,58,43,67] [528,1072,1073])) (LB [43,67,167,10,58,83] [528,1347])],LB [10,34,14,43,115] [528,1072,1073]],LB [10,43,14,58] [528,560,561],LB [10,43,14,58] [528,560,561],SM [LB [43,58,14,10,34,59] [528,1347],SM [SL (LB [43,58,67,10,35,59] [528,1347]) (LB [10,59,167,43,58,67] [528,1347]),SL (LB [43,58,66,10,35,59] [528,1347]) (LB [10,59,167,43,58,66] [528,1347])]],SM [SM [SL (LB [10,35,60,43,58] [528,1072,1073]) (LB [10,14,231,43,58,83] [528,1347]),LB [43,58,67,10,60,14] [528,1347]],LB [34,60,14,10,43,58] [528,1347]]],SM [LB [10,42,14,59,83] [528,1072,1073],SM [SM [LB [42,58,285,10,66,83] [528,1347],SL (SL (SL (LB [10,43,14,35,42,58] [528,1347]) (STau (some (LB [10,43,60,35,42,58] [528,1347])) (some (LD [SE none none none none none (some (LB [10,58,44,42,67,114] [528,1347]))] [])))) (SL (STau (some (LD [SE none none none none none (some (LB [10,58,44,42,67,114] [528,1347]))] [])) (some (LD [SE none none none none none (some (LB [10,58,44,42,67,114] [528,1347]))] []))) (STau (some (LB [10,60,46,35,42,58] [528,1347])) (some (LB [10,60,231,35,42,58] [528,1347]))))) (LB [10,60,46,42,58,285] [528,1347])],LB [34,58,285,10,83,167] [528,1347]],LB [10,42,59,58,83] [528,560,1073],LB [42,60,14,10,58,83] [528,1347],LB [42,59,14,10,83,119] [528,1347],SM [SM [LB [10,58,14,42,66,83] [528,1347],SL (LB [10,58,14,35,42,67] [528,1347]) (LB [14,46,287] [528])],LB [10,58,14,34,83,167] [528,1347]],SM [LB [10,34,14,83,167] [528,1072,1073],SM [LB [10,42,14,66,83] [528,1072,1073],SL (SL (LB [10,14,119,35,42,67] [528,1347]) (LB [10,35,42,58,67] [528,1072,1057])) (LB [10,14,46,42,67] [528,579])]]],SM [SM [SM [SL (LB [10,35,83,42,60] [528,560,1073]) (LB [10,83,44,42,115,60] [528,1347]),SL (LB [10,35,83,42,67] [528,1072,1073]) (LB [10,83,44,42,67,115] [528,1347])],LB [34,60,14,10,42,83] [528,1347]],SM [LB [10,83,119,34,59,14] [528,1347],SM [SL (LB [10,83,119,35,59] [528,579]) (LB [10,83,44,59,115,119] [528,1347]),LB [10,83,119,59,67] [528,579]]],SM [SM [SL (LB [10,58,83,35,42,67] [528,1347]) (LB [10,58,83,42,67,283] [528,1347]),SL (SL (SL (STau (some (LD [SE none none none none none (some (LB [10,42,58,67,12,60] [528,1347]))] [])) (some (LD [SE none none none none none (some (LB [10,42,58,67,12,60] [528,1347]))] []))) (LB [10,58,83,35,42,283] [528,1347])) (LB [10,58,83,35,42,283] [528,1347])) (SL (SL (LB [10,58,83,35,42,283] [528,1347]) (LB [10,58,83,42,163,283] [528,1347])) (LB [10,58,83,42,163,283] [528,1347]))],SM [SL (LB [10,58,83,34,42,59] [528,1347]) (SL (SL (LB [10,58,66,34,42,59] [528,1347]) (STau (some (LB [10,58,66,34,42,59] [528,1347])) (some (LD [SE none none none none none (some (LB [10,42,58,66,82,282] [528,1347]))] [])))) (SL (STau (some (LD [SE none none none none none (some (LB [14,46,62] [528]))] [])) (some (LD [SE none none none none none (some (LB [10,42,58,66,82,282] [528,1347]))] []))) (LB [10,58,66,34,42,114] [528,1347]))),SL (LB [10,58,67,34,42,59] [528,1347]) (SL (SL (LB [10,58,67,34,42,59] [528,1347]) (STau (some (LB [10,58,67,34,42,59] [528,1347])) (some (LD [SE none none none none none (some (LB [10,42,58,66,82,282] [528,1347]))] [])))) (SL (STau (some (LD [SE none none none none none (some (LB [14,46,62] [528]))] [])) (some (LD [SE none none none none none (some (LB [10,42,58,66,82,282] [528,1347]))] []))) (LB [10,58,67,34,42,114] [528,1347])))]],SM [LB [10,34,83,42,115] [528,560,1073],SM [SL (LB [10,35,83,42,67] [528,1072,1073]) (SL (SL (LB [10,58,83,35,42,67] [528,1347]) (LB [10,58,83,42,67,163] [528,1347])) (LB [10,58,83,42,67,163] [528,1347])),SL (LB [10,35,83,42,115] [528,560,1073]) (SL (SL (LB [10,58,83,35,42,115] [528,1347]) (LB [10,58,83,42,115,163] [528,1347])) (LB [10,58,83,42,115,163] [528,1347]))]],LB [10,42,59,58,83] [528,1072,561],SM [LB [34,58,14,10,42,83] [528,1347],SM [SL (LB [35,58,287,10,42,83] [528,1347]) (LB [10,83,44,42,58,231] [528,1347]),SL (LB [35,58,287,10,42,67] [528,1347]) (LB [10,83,44,42,58,231] [528,1347])]],SM [SM [SL (LB [42,58,67,10,35,59] [528,1347]) (LB [10,59,44,42,58,67] [528,1347]),SL (LB [10,35,59,42,58] [528,1072,1073]) (LB [10,59,44,42,58,114] [528,1347])],LB [10,34,59,42,58] [528,1072,1073]]],SM [SM [LB [10,34,14,42,115] [528,1072,1073],SM [SL (SL (LB [10,14,119,35,42,66] [528,1347]) (LB [42,66,115,10,35,58] [528,1347])) (SL (SL (LB [42,66,115,10,35,58] [528,1347]) (STau (some (LB [42,66,115,10,35,58] [528,1347])) (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] [])))) (SL (STau (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] [])) (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] []))) (STau (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] [])) (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] []))))),SL (SL (LB [10,14,119,35,42,67] [528,1347]) (LB [42,67,287,10,35,58] [528,1347])) (SL (SL (LB [42,67,287,10,35,58] [528,1347]) (STau (some (LB [42,67,60,10,35,58] [528,1347])) (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] [])))) (SL (STau (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] [])) (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] []))) (STau (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] [])) (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] [])))))]],LB [42,59,14,10,58] [528,579],LB [10,42,283,58,14] [528,560,1073],SM [SM [SL (LB [10,35,59,42,66] [528,560,1073]) (LB [10,59,82,42,66,114] [528,1347]),SL (LB [10,35,59,42,67] [528,560,1073]) (LB [10,59,82,42,67,114] [528,1347])],LB [10,34,59,42,14] [528,560,1073]],LB [10,42,58,60,14] [528,1072,801],LB [10,42,14,59] [528,560,561],SM [LB [10,58,14,34,42] [528,579],SM [SL (LB [10,58,14,35,42,67] [528,1347]) (SL (SL (LB [10,58,82,35,42,67] [528,1347]) (STau (some (LB [10,58,82,35,42,67] [528,1347])) (some (LD [SE none none none none none (some (LB [10,58,162,42,131,46] [528,1347]))] [])))) (SL (STau (some (LD [SE none none none none none (some (LB [14,46,62] [528]))] [])) (some (LD [SE none none none none none (some (LB [10,58,162,42,131,46] [528,1347]))] []))) (LB [10,58,82,42,67,114] [528,1347]))),SL (LB [10,58,14,35,42,66] [528,1347]) (SL (SL (LB [10,58,82,35,42,66] [528,1347]) (STau (some (LB [10,58,82,35,42,66] [528,1347])) (some (LD [SE none none none none none (some (LB [10,58,162,42,12,60] [528,1347]))] [])))) (SL (STau (some (LD [SE none none none none none (some (LB [14,46,62] [528]))] [])) (some (LD [SE none none none none none (some (LB [10,58,162,42,12,60] [528,1347]))] []))) (LB [10,58,82,42,66,114] [528,1347])))]]],SM [LB [10,42,59,58,44,14] [528,1347],SM [LB [10,42,14,34,58,44] [528,1347],SM [SL (LB [10,42,14,35,58,67] [528,1347]) (LB [10,42,163,58,67,82] [528,1347]),SL (LB [10,42,14,35,58,44] [528,1347]) (LB [10,42,163,58,82,115] [528,1347])]],LB [10,42,14,59,44] [528,579],SM [LB [10,42,14,34,44] [528,579],SM [SL (LB [10,42,14,35,66,44] [528,1347]) (LB [10,42,163,66,82,44] [528,1347]),SL (SL (SL (STau (some (LD [SE none none none none none (some (LB [10,58,14,42,67,12] [528,1347]))] [])) (some (LD [SE none none none none none (some (LB [10,58,14,42,67,12] [528,1347]))] []))) (LB [10,42,14,35,67,167] [528,1347])) (LB [10,42,163,35,67,167] [528,1347])) (LB [10,42,163,67,82,167] [528,1347])]],SM [SM [SL (SL (LB [10,42,285,35,67,119] [528,1347]) (LB [10,42,58,35,67,167] [528,1347])) (LB [10,42,58,67,82,167] [528,1347]),SL (LB [10,42,285,35,66,115] [528,1347]) (LB [10,42,58,66,82,115] [528,1347])],LB [10,42,14,34,44] [528,579]],LB [10,42,14,58,59] [528,579],LB [10,42,14,58,44] [528,579]]],SM [SM [SM [SM [LB [10,59,83,18,67,14] [528,1347],LB [10,59,83,18,66,14] [528,1347]],SM [SL (LB [10,34,59,18,43,119] [528,1347]) (LB [10,34,59,18,66,115] [528,1347]),LB [10,34,59,18,67,14] [528,1347]]],LB [10,18,58,60,14] [528,1072,801],LB [10,18,83,59,14] [528,560,1073],SM [SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LB [10,58,163,34,83,12] [528,1347]))] [])) (some (LD [SE none none none none none (some (LB [10,58,163,34,83,12] [528,1347]))] []))) (LB [10,34,83,18,43,115] [528,1347])) (LB [10,34,83,18,43,115] [528,1347])) (LB [14,38,231] [528]),LB [10,34,83,18,67,14] [528,1347]],SM [LB [10,58,83,18,66,14] [528,1347],LB [10,58,83,18,67,14] [528,1347]]],SM [SM [LB [10,18,83,67,14] [528,560,1073],LB [10,18,83,66,14] [528,560,1073]],SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LB [10,66,163,34,58,285] [528,1347]))] [])) (some (LD [SE none none none none none (some (LB [10,66,163,34,83,12] [528,1347]))] []))) (STau (some (LD [SE none none none none none (some (LB [10,66,114,34,58,46] [528,1347]))] [])) (some (LD [SE none none none none none (some (LB [10,66,114,34,58,46] [528,1347]))] [])))) (LB [10,34,58,18,43,287] [528,1347])) (LB [14,38,287] [528]),LB [10,34,83,18,67,14] [528,1347]]],LB [18,59,14,10,58] [528,579],LB [10,18,83,58,14] [528,560,1073]],LB [10,42,14,18,83,44] [528,1347],LB [18,43,14,10,82] [528,579],LB [10,18,14,42] [528,560,561],SM [LB [18,42,59,10,58,14] [528,1347],LB [10,18,42,58,115] [528,1072,801],SM [SM [LB [10,18,42,66,14] [528,1072,801],LB [10,18,42,59,67,14] [528,1072,1345]],SM [LB [10,34,59,18,42,67] [528,1347],SL (LB [10,34,59,18,14,119] [528,1347]) (LB [10,34,59,18,42,66] [528,1347])]],LB [10,18,42,60,14] [528,1072,801],LB [10,18,42,59,14] [528,1072,1073],SM [SM [LB [10,34,14,18,42,67] [528,1347],SL (LB [10,34,14,18,42,59] [528,1347]) (LB [14,38,231] [528])],SM [LB [10,58,14,18,67] [528,579],LB [10,58,14,18,42,66] [528,1347]]],SM [SM [LB [10,18,42,66,14] [528,1072,801],LB [10,18,42,67,14] [528,1072,1073]],SM [LB [10,34,14,18,42,67] [528,1347],SL (SL (SL (STau (some (LD [SE none none none none none (some (LB [14,46,62] [528]))] [])) (some (LD [SE none none none none none (some (LB [10,42,66,34,58,82] [528,1347]))] []))) (STau (some (LD [SE none none none none none (some (LB [14,46,62] [528]))] [])) (some (LD [SE none none none none none (some (LB [14,46,62] [528]))] [])))) (SL (STau (some (LD [SE none none none none none (some (LB [14,46,62] [528]))] [])) (some (LD [SE none none none none none (some (LB [14,46,62] [528]))] []))) (LB [10,34,58,18,42,66] [528,1347]))) (LB [10,34,58,18,42,66] [528,1347])]]]]])) none none (some (SM [SM [SM [LB [43,12,14,10,59] [528,579],LB [10,58,14,43,12] [528,579],SM [SM [SL (SL (LB [10,14,87,35,43,66] [528,1347]) (LB [43,66,115,10,35,58] [528,1347])) (LB [43,66,115,10,58,83] [528,1347]),SL (SL (LB [10,14,87,35,43,67] [528,1347]) (LB [43,67,12,10,35,58] [528,1347])) (LB [43,67,12,10,58,83] [528,1347])],LB [43,115,12,10,34,14] [528,1347]],LB [43,12,14,10,58] [528,579],LB [43,12,14,10,58] [528,579],SM [LB [43,58,12,10,34,59] [528,1347],SM [SL (LB [43,58,67,10,35,59] [528,1347]) (LB [10,59,167,43,58,67] [528,1347]),SL (LB [43,58,66,10,35,59] [528,1347]) (LB [10,59,167,43,58,66] [528,1347])]],LB [43,58,12,10,60,14] [528,1347]],LB [10,42,14,83,12] [528,1072,1073],SM [LB [10,42,83,60,14,12] [528,1072,849],SM [LB [10,83,119,34,42,12] [528,1347],SM [SL (LB [10,83,119,35,42,12] [528,1347]) (LB [10,83,44,42,115,12] [528,1347]),LB [10,83,119,42,67,12] [528,1347]]],SM [SM [LB [10,58,83,42,67,12] [528,1347],SL (LB [10,58,83,35,42,12] [528,1347]) (LB [10,58,83,42,283,12] [528,1347])],LB [10,58,83,34,42,12] [528,1347]],SM [LB [42,115,12,10,34,83] [528,1347],SM [SL (LB [42,67,12,10,35,83] [528,1347]) (LB [10,58,83,42,67,12] [528,1347]),SL (LB [42,115,12,10,35,83] [528,1347]) (LB [10,58,83,42,115,12] [528,1347])]],LB [42,59,12,10,58,83] [528,1347],SM [LB [34,58,14,10,42,83] [528,1347],SM [SL (LB [35,58,287,10,42,83] [528,1347]) (LB [10,83,44,42,58,231] [528,1347]),LB [42,67,12,10,58,14] [528,1347]]],SM [SM [SL (LB [42,58,67,10,35,59] [528,1347]) (LB [10,59,44,42,58,67] [528,1347]),SL (LB [42,58,12,10,35,59] [528,1347]) (LB [10,59,44,42,58,114] [528,1347])],LB [42,58,12,10,34,59] [528,1347]]],SM [SM [LB [42,115,12,10,34,14] [528,1347],SM [SL (SL (LB [10,14,119,35,42,66] [528,1347]) (LB [42,66,115,10,35,58] [528,1347])) (SL (SL (LB [42,66,115,10,35,58] [528,1347]) (STau none (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] [])))) (SL (STau none (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] []))) (STau none (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] []))))),SL (SL (LB [10,14,119,35,42,67] [528,1347]) (LB [42,67,12,10,35,58] [528,1347])) (SL (SL (LB [42,67,12,10,35,58] [528,1347]) (STau none (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] [])))) (SL (STau none (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] []))) (STau none (some (LD [SE none none none none none (some (LB [14,46,287] [528]))] [])))))]],LB [42,59,12,10,58,14] [528,1347],LB [42,12,14,10,58,283] [528,1347],SM [SM [SL (LB [42,66,12,10,35,59] [528,1347]) (LB [10,59,82,42,66,114] [528,1347]),SL (LB [42,67,12,10,35,59] [528,1347]) (LB [10,59,82,42,67,114] [528,1347])],LB [42,12,14,10,34,59] [528,1347]],LB [42,58,12,10,60,14] [528,1347],LB [42,12,14,10,59] [528,579],LB [10,58,14,42,12] [528,579]],LB [10,42,14,12,44] [528,579]],SM [SM [LB [10,59,83,18,12,14] [528,1347],LB [18,58,12,10,60,14] [528,1347],LB [18,12,14,10,59,83] [528,1347],LB [10,58,83,18,12,14] [528,1347],SM [SM [LB [18,12,14,10,67,83] [528,1347],LB [18,12,14,10,66,83] [528,1347]],LB [10,34,83,18,12,14] [528,1347]],LB [18,59,12,10,58,14] [528,1347],LB [18,12,14,10,58,83] [528,1347]],LB [10,42,14,18,83,44] [528,1347],LB [18,43,12,10,82,14] [528,1347],LB [18,12,14,10,42] [528,579],SM [LB [18,42,59,10,58,14] [528,1347],LB [18,42,12,10,58,115] [528,1347],SM [SM [LB [18,42,12,10,66,14] [528,1347],LB [18,42,12,10,59,67] [528,1347]],LB [10,34,59,18,42,12] [528,1347]],LB [18,42,12,10,60,14] [528,1347],LB [18,42,12,10,59,14] [528,1347],LB [10,58,14,18,42,12] [528,1347],SM [SM [LB [18,42,12,10,66,14] [528,1347],LB [18,42,12,10,67,14] [528,1347]],LB [10,34,14,18,42,12] [528,1347]]]]])) none
theorem chk_sB_2 : checkSTree 1 8 sched_sB 24 48 16 24 48 0 false 0 0 cert_sB_2 = true := by decide +kernel
def cert_sB_3 : STree := SE none none none none (some (SM [SM [SM [LB [43,12,14,10,59,83] [528,1347],LB [10,58,14,43,12] [528,579],SM [SM [SL (LB [43,66,115,10,35,83] [528,1347]) (LB [10,58,283,43,66,83] [528,1347]),SL (LB [43,67,12,10,35,83] [528,1347]) (LB [10,58,283,43,67,83] [528,1347])],LB [43,115,12,10,34,83] [528,1347]],LB [43,12,14,10,58,83] [528,1347],SM [SM [SL (LB [43,67,12,10,35,83] [528,1347]) (LB [10,60,167,43,58,83] [528,1347]),SL (LB [43,66,12,10,35,83] [528,1347]) (LB [10,60,167,43,58,66] [528,1347])],LB [43,12,14,10,34,83] [528,1347]],LB [43,58,12,10,59,83] [528,1347],LB [43,58,12,10,83,60] [528,1347]],LB [10,42,14,83,12] [528,1072,1073],SM [LB [10,42,83,115,60] [528,800,1073],SM [LB [34,59,14,10,42,83] [528,1347],SM [SL (LB [10,83,119,35,42,12] [528,1347]) (LB [10,83,44,42,115,12] [528,1347]),LB [42,67,12,10,59,83] [528,1347]]],SM [SM [LB [10,58,83,42,67,12] [528,1347],SL (LB [10,58,83,35,42,12] [528,1347]) (LB [10,58,83,42,283,12] [528,1347])],LB [10,58,83,34,42,12] [528,1347]],SM [LB [42,115,12,10,34,83] [528,1347],SM [SL (LB [42,67,12,10,35,83] [528,1347]) (LB [10,58,83,42,67,12] [528,1347]),SL (LB [42,115,12,10,35,83] [528,1347]) (LB [10,58,83,42,115,12] [528,1347])]],LB [42,59,12,10,58,83] [528,1347],SM [LB [10,34,83,42,12] [528,560,1073],SM [SL (LB [10,35,83,42,12] [528,560,1073]) (LB [10,83,44,42,58,231] [528,1347]),SL (LB [42,67,12,10,35,83] [528,1347]) (LB [10,83,44,42,58,231] [528,1347])]],SM [SM [SL (LB [42,58,67,10,35,59] [528,1347]) (LB [10,59,44,42,58,67] [528,1347]),SL (LB [42,58,12,10,35,59] [528,1347]) (LB [10,59,44,42,58,12] [528,1347])],LB [42,58,12,10,34,59] [528,1347]]],SM [SM [LB [42,115,12,10,34,14] [528,1347],SM [SL (SL (LB [10,14,119,35,42,66] [528,1347]) (LB [42,66,115,10,35,58] [528,1347])) (SL (SL (LB [42,66,115,10,35,58] [528,1347]) (STau (some (LD [] [SE (some (LB [22,46,287] [528])) none none none none none])) (some (LD [] [SE (some (LB [22,46,287] [528])) (some (LB [14,62,287] [528])) none none none none])))) (SL (STau (some (LD [] [SE (some (LB [22,46,287] [528])) none none none none none])) (some (LD [] [SE (some (LB [22,46,287] [528])) (some (LB [14,62,287] [528])) none none none none]))) (LB [42,66,115,58,285,287] [528,1347]))),SL (SL (LB [10,14,119,35,42,67] [528,1347]) (LB [42,67,12,10,35,58] [528,1347])) (SL (SL (LB [42,67,12,10,35,58] [528,1347]) (STau (some (LD [] [SE (some (LB [22,46,287] [528])) none none none none none])) (some (LD [] [SE (some (LB [22,46,287] [528])) (some (LB [14,62,287] [528])) none none none none])))) (SL (STau (some (LD [] [SE (some (LB [22,46,287] [528])) none none none none none])) (some (LD [] [SE (some (LB [22,46,287] [528])) (some (LB [14,62,287] [528])) none none none none]))) (LB [42,67,12,58,285,287] [528,1347])))]],LB [42,59,12,10,58,14] [528,1347],SM [LB [42,12,14,10,34] [528,579],SM [SL (LB [42,67,12,10,35,283] [528,1347]) (LB [10,82,283,42,58,14] [528,1347]),SL (LB [42,66,12,10,35,283] [528,1347]) (LB [10,82,283,42,58,66] [528,1347])]],SM [SM [SL (LB [42,66,12,10,35,59] [528,1347]) (LB [10,59,82,42,66,12] [528,1347]),SL (LB [42,67,12,10,35,59] [528,1347]) (LB [10,59,82,42,67,12] [528,1347])],LB [42,12,14,10,34,59] [528,1347]],LB [42,58,12,10,115,60] [528,1347],LB [42,12,14,10,59] [528,579],LB [10,58,14,42,12] [528,579]],LB [10,42,14,12,44] [528,579]],SM [SM [LB [10,59,83,18,12,14] [528,1347],LB [18,58,12,10,60,14] [528,1347],LB [18,12,14,10,59,83] [528,1347],LB [10,58,83,18,12,14] [528,1347],SM [SM [LB [18,12,14,10,67,83] [528,1347],SL (LB [18,12,14,10,43,83] [528,1347]) (LB [10,58,83,18,66,14] [528,1347])],LB [10,34,83,18,12,14] [528,1347]],LB [18,59,12,10,58,14] [528,1347],SM [SM [SL (LB [18,12,14,10,43,83] [528,1347]) (LB [10,83,60,18,58,14] [528,1347]),LB [18,12,14,10,67,83] [528,1347]],LB [10,34,83,18,12,14] [528,1347]]],LB [10,42,14,18,83,44] [528,1347],SM [SM [SM [SL (SL (SL (LB [10,35,115,18,43,12] [528,1347]) (LB [18,43,12,10,58,115] [528,1347])) (LB [10,115,60,18,43,58] [528,1347])) (LB [10,115,163,18,43,58] [528,1347]),LB [18,43,12,10,67,115] [528,1347]],LB [10,34,115,18,43,12] [528,1347]],SM [LB [10,34,59,18,43,12] [528,1347],SM [SL (SL (SL (LB [10,35,59,18,43,12] [528,1347]) (LB [18,43,12,10,66,14] [528,1347])) (LB [18,43,12,10,66,14] [528,1347])) (LB [10,59,163,18,43,66] [528,1347]),LB [18,43,12,10,59,67] [528,1347]]],LB [18,43,58,10,283,60] [528,1347],LB [18,43,12,10,59,14] [528,1347],LB [10,58,14,18,43,12] [528,1347],SM [LB [10,34,14,18,43,12] [528,1347],SM [SL (SL (LB [10,14,287,18,43,12] [528,1347]) (LB [18,43,12,10,58,66] [528,1347])) (LB [10,58,163,18,43,66] [528,1347]),LB [18,43,12,10,67,14] [528,1347]]],LB [18,43,12,10,58,14] [528,1347]],LB [18,12,14,10,42] [528,579],SM [LB [18,42,59,10,58,14] [528,1347],SM [LB [10,34,115,18,42,12] [528,1347],SM [LB [18,42,12,10,67,115] [528,1347],SL (SL (SL (LB [10,35,115,18,42,12] [528,1347]) (LB [18,42,163,10,58,115] [528,1347])) (LB [10,115,44,18,42,58] [528,1347])) (LB [10,115,44,18,42,58] [528,1347])]],SM [SM [SL (SL (LB [14,119,167] [528]) (LB [10,59,44,18,42,66] [528,1347])) (LB [10,59,44,18,42,66] [528,1347]),LB [18,42,12,10,59,67] [528,1347]],LB [10,34,59,18,42,12] [528,1347]],LB [18,42,12,10,60,14] [528,1347],LB [18,42,12,10,59,14] [528,1347],LB [10,58,14,18,42,12] [528,1347],SM [SM [SL (SL (SL (LB [10,35,14,18,42,12] [528,1347]) (LB [18,42,163,10,66,14] [528,1347])) (LB [14,167,231] [528])) (LB [10,58,227,18,42,66] [528,1347]),LB [18,42,12,10,67,14] [528,1347]],LB [10,34,14,18,42,12] [528,1347]]]]])) (some (SM [SM [SM [LB [10,43,12,59,83] [528,1072,1073],SM [LB [34,83,14,10,43,58] [528,1347],SM [LB [43,67,12,10,83,14] [528,1347],LB [43,66,12,10,83,14] [528,1347]]],LB [43,115,12,10,83,14] [528,1347],LB [10,14,62,43,58,83] [528,1347],SM [SM [LB [43,67,12,10,83,14] [528,1347],LB [43,66,12,10,83,14] [528,1347]],LB [34,83,14,10,43,12] [528,1347]],LB [10,59,14,43,58,12] [528,1347],LB [43,58,12,10,83,60] [528,1347]],LB [10,42,14,83,12] [528,1072,1073],LB [10,83,14,42,12] [528,579],SM [SM [LB [42,115,12,10,34,14] [528,1347],SM [SL (LB [42,66,115,10,35,14] [528,1347]) (LB [10,58,14,42,66,115] [528,1347]),SL (LB [42,67,12,10,35,14] [528,1347]) (LB [10,58,14,42,67,12] [528,1347])]],LB [10,14,62,42,58,59] [528,1347],LB [10,283,14,42,12] [528,579],LB [10,59,14,42,12] [528,579],LB [42,58,12,10,115,60] [528,1347],SM [SM [SL (LB [10,14,119,35,42,59] [528,1347]) (LB [10,82,14,42,59,67] [528,1347]),SL (LB [10,14,119,35,42,59] [528,1347]) (LB [10,82,14,42,59,115] [528,1347])],LB [42,12,14,10,34,59] [528,1347]],SM [LB [42,12,14,10,34,58] [528,1347],SM [SL (LB [42,67,12,10,35,58] [528,1347]) (LB [10,58,82,42,67,12] [528,1347]),SL (LB [42,66,12,10,35,58] [528,1347]) (LB [10,58,82,42,66,12] [528,1347])]]],LB [10,42,46,12,44,14] [528,1347]],LB [10,14,22,18,12] [528,323]]))
theorem chk_sB_3 : checkSTree 1 8 sched_sB 24 48 24 32 48 0 false 0 0 cert_sB_3 = true := by decide +kernel
def cert_sB_4 : STree := SE none none none none none (some (SM [SM [SM [LB [10,43,12,59,83] [528,1072,1073],SM [LB [34,83,14,10,43,58] [528,1347],SM [LB [43,67,12,10,83,14] [528,1347],LB [43,66,12,10,83,14] [528,1347]]],LB [43,115,12,10,83,14] [528,1347],LB [10,14,62,43,58,83] [528,1347],SM [SM [LB [43,67,12,10,83,14] [528,1347],LB [43,66,12,10,83,14] [528,1347]],LB [34,83,14,10,43,12] [528,1347]],LB [10,59,14,43,58,12] [528,1347],LB [43,58,12,10,83,60] [528,1347]],LB [10,42,14,83,12] [528,1072,1073],LB [10,83,14,42,12] [528,579],SM [SM [LB [42,115,12,10,34,14] [528,1347],SM [SL (LB [42,66,115,10,35,14] [528,1347]) (LB [10,58,14,42,66,115] [528,1347]),SL (LB [42,67,12,10,35,14] [528,1347]) (LB [10,58,14,42,67,12] [528,1347])]],LB [10,14,62,42,58,59] [528,1347],LB [10,283,14,42,12] [528,579],LB [10,59,14,42,12] [528,579],LB [42,58,12,10,115,60] [528,1347],SM [SM [SL (LB [10,14,119,35,42,59] [528,1347]) (LB [10,82,14,42,59,67] [528,1347]),SL (LB [10,14,119,35,42,59] [528,1347]) (LB [10,82,14,42,59,115] [528,1347])],LB [42,12,14,10,34,59] [528,1347]],SM [LB [42,12,14,10,34,58] [528,1347],SM [SL (LB [42,67,12,10,35,58] [528,1347]) (LB [10,58,82,42,67,12] [528,1347]),SL (LB [42,66,12,10,35,58] [528,1347]) (LB [10,58,82,42,66,12] [528,1347])]]],LB [10,42,46,12,44,14] [528,1347]],LB [10,14,22,18,12] [528,323]]))
theorem chk_sB_4 : checkSTree 1 8 sched_sB 24 48 32 40 48 0 false 0 0 cert_sB_4 = true := by decide +kernel
def cert_sB_5 : STree := SE none none none none none (some (SM [SM [SM [SM [SM [LB [10,59,83,67,12] [528,1072,561],LB [66,12,14,10,59,83] [528,1347]],LB [34,59,83,10,12,14] [528,1347]],SM [LB [34,83,14,10,58,12] [528,1347],SM [SL (LB [43,67,12,10,83,14] [528,1347]) (LB [10,58,285,67,83,167] [528,1347]),LB [66,12,14,10,83] [528,579]]],SM [SM [LB [66,115,12,10,83,14] [528,1347],SL (LB [43,67,12,10,83,14] [528,1347]) (LB [10,58,283,67,83,167] [528,1347])],LB [34,83,14,10,115,12] [528,1347]],LB [58,83,14,10,12] [528,579],SM [SM [SL (LB [43,67,12,10,83,14] [528,1347]) (LB [10,60,167,58,83] [528,579]),LB [66,12,14,10,83] [528,579]],LB [34,83,14,10,12] [528,579]],LB [10,59,14,58,12] [528,579],LB [10,14,119,58,83,60] [528,1347]],LB [10,42,14,83,12] [528,1072,1073],LB [10,83,14,42,12] [528,579],SM [SM [LB [42,115,12,10,34,14] [528,1347],SM [SL (SL (LB [42,66,115,10,35,14] [528,1347]) (LB [10,58,14,42,66,115] [528,1347])) (LB [10,58,14,42,66,115] [528,1347]),SL (SL (LB [42,67,12,10,35,14] [528,1347]) (LB [10,58,14,42,67,12] [528,1347])) (LB [10,58,14,42,67,12] [528,1347])]],LB [42,12,14,10,58] [528,579],LB [10,283,14,42,12] [528,579],LB [10,59,14,42,12] [528,579],LB [10,14,119,42,58,12] [528,1347],SM [SM [SL (LB [10,14,119,42,59,67] [528,1347]) (LB [10,82,14,42,59,67] [528,1347]),SL (LB [10,14,119,42,66,12] [528,1347]) (LB [10,82,14,42,59,115] [528,1347])],LB [42,12,14,10,34,59] [528,1347]],SM [LB [42,12,14,10,34,58] [528,1347],SM [SL (SL (LB [42,67,12,10,35,58] [528,1347]) (LB [10,58,82,42,67,12] [528,1347])) (LB [10,58,82,42,67,12] [528,1347]),SL (SL (LB [42,66,12,10,35,58] [528,1347]) (LB [10,58,82,42,66,12] [528,1347])) (LB [10,58,82,42,66,12] [528,1347])]]],LB [10,42,12,44,14] [528,784,1074]],SM [LB [10,83,14,18,12] [528,579],LB [18,12,14,10,42,83] [528,1347],SM [LB [10,115,14,18,12] [528,579],LB [10,59,14,18,12] [528,579],LB [18,58,12,10,283,60] [528,1347],SM [LB [18,12,14,10,34,59] [528,1347],SM [SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])) (some (LD [] [SE none none none none none (some (LB [10,34,59,18,115,12] [528,1347]))]))) (LB [18,43,12,10,59,82] [528,1347])) (LB [10,14,22,18,43,59] [528,1347])) (LB [10,14,22,18,59,82] [528,1347]),SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])) (some (LD [] [SE none none none none none (some (LB [10,34,59,18,115,12] [528,1347]))]))) (LB [18,43,12,10,59,66] [528,1347])) (LB [10,14,22,18,43,59] [528,1347])) (LB [10,14,22,18,59,66] [528,1347])]],SM [SM [SL (SL (LB [18,43,12,10,58,59] [528,1347]) (LB [10,58,285,18,43,66] [528,1347])) (LB [10,58,163,18,66,115] [528,1347]),LB [18,12,14,10,58,67] [528,1347]],SM [SL (SL (LB [18,43,12,10,34,59] [528,1347]) (LB [10,34,285,18,43,82] [528,1347])) (LB [10,34,285,18,82,115] [528,1347]),SL (SL (LB [18,43,12,10,34,59] [528,1347]) (LB [10,34,285,18,43,82] [528,1347])) (LB [10,34,285,18,66,82] [528,1347])]],SM [SM [SL (SL (SL (LB [10,14,287,18,43,12] [528,1347]) (LB [18,43,12,10,34,82] [528,1347])) (LB [10,34,58,18,43,82] [528,1347])) (LB [10,34,58,18,66,82] [528,1347]),SL (SL (SL (LB [10,14,287,18,43,12] [528,1347]) (LB [18,43,12,10,34,82] [528,1347])) (LB [10,34,58,18,43,82] [528,1347])) (LB [10,34,58,18,82,22] [528,1347])],SM [SL (SL (SL (LB [10,14,287,18,43,12] [528,1347]) (STau (some (LB [14,22,231] [528])) (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])))) (LB [14,22,231] [528])) (LB [14,22,231] [528]),SL (SL (SL (LB [10,14,287,18,43,67] [528,1347]) (LB [18,43,12,10,67,82] [528,1347])) (LB [14,22,231] [528])) (LB [14,22,231] [528])]],LB [18,12,14,10,58] [528,579]],LB [18,12,14,10,42] [528,579],SM [LB [18,42,12,10,58,14] [528,1347],LB [10,115,14,18,42,12] [528,1347],LB [10,59,14,18,42,12] [528,1347],LB [18,42,12,10,60,14] [528,1347],SM [SM [SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])) (some (LD [] [SE none none none none none (some (LB [10,34,59,18,42,12] [528,1347]))]))) (STau (some (LB [10,14,22,18,42,163] [528,1347])) (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])))) (LB [10,14,22,18,42,163] [528,1347])) (LB [10,14,22,18,42,114] [528,1347]),SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])) (some (LD [] [SE none none none none none (some (LB [10,34,59,18,42,12] [528,1347]))]))) (LB [18,42,163,10,59,66] [528,1347])) (LB [10,14,22,18,42,66] [528,1347])) (LB [10,14,22,18,42,66] [528,1347])],LB [18,42,12,10,34,59] [528,1347]],SM [SM [SL (SL (LB [18,42,67,10,34,59] [528,1347]) (LB [10,34,22,18,42,67] [528,1347])) (LB [10,34,44,18,42,115] [528,1347]),SL (SL (LB [18,42,12,10,34,59] [528,1347]) (LB [10,34,22,18,42,115] [528,1347])) (LB [10,34,44,18,42,66] [528,1347])],SM [LB [18,42,12,10,58,67] [528,1347],SL (SL (LB [18,42,12,10,58,59] [528,1347]) (LB [10,58,22,18,42,66] [528,1347])) (LB [10,58,44,18,42,66] [528,1347])]],SM [SM [SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])) (some (LD [] [SE none none none none none (some (LB [10,34,58,18,42,12] [528,1347]))]))) (LB [18,42,163,66,167,231] [528,1347])) (LB [14,22,231] [528])) (LB [14,22,231] [528]),SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])) (some (LD [] [SE none none none none none (some (LB [10,34,58,18,42,12] [528,1347]))]))) (LB [18,42,163,67,167,231] [528,1347])) (LB [14,22,231] [528])) (LB [14,22,231] [528])],SM [SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])) (some (LD [] [SE none none none none none (some (LB [10,34,58,18,42,66] [528,1347]))]))) (STau (some (LB [10,34,22,18,42,67] [528,1347])) (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])))) (LB [10,34,58,18,42,67] [528,1347])) (LB [10,34,58,18,42,12] [528,1347]),SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])) (some (LD [] [SE none none none none none (some (LB [10,34,58,18,42,66] [528,1347]))]))) (STau (some (LB [10,34,22,18,42,12] [528,1347])) (some (LD [] [SE none none none none none (some (LB [14,22,38] [528]))])))) (LB [10,34,58,18,42,12] [528,1347])) (LB [10,34,58,18,42,66] [528,1347])]]]]]))
theorem chk_sB_5 : checkSTree 1 8 sched_sB 24 48 40 48 48 0 false 0 0 cert_sB_5 = true := by decide +kernel
def cert_sC_0 : STree := SE (some (SM [SM [SM [SM [SM [SM [SL (LCD [167,207,10,67,83] 1128411664 4) (LCD [207,327,83,131,10,205] 5517840 3),SL (LCD [167,207,10,67,83] 1128411664 4) (LCD [207,327,10,83,205] 1128411664 4)],SM [SL (LCD [67,204,10,167,83,130] 5517840 3) (LCD [10,202,83,327,163,204] 1347695120 4),SL (LCD [67,204,131,167,10,83] 877933072 4) (LCD [10,202,83,131,163,204] 1347695120 4)],SM [SL (LCD [131,202,10,205,67,167,83] 1683239440 4) (LCD [131,202,10,327,163] 1110716944 4),SL (LCD [202,167,10,205,67,83] 1410609680 4) (LCD [10,327,83,130,163,202] 353262383632 5)],SM [SL (LCD [10,167,83,130,67] 1075065360 4) (LCD [10,327,83,130,163] 78384476688 5),SL (LCD [131,167,10,67,83] 21178790064656 6) (LCD [10,327,83,131,163] 1075065360 4)],SM [SL (LCD [131,167,10,203,67,202] 1381249552 4) (LCD [202,327,10,203,83,131] 5517840 3),LCD [10,203,83,130,202] 22279106867728 6]],SM [SM [SL (SL (SL (LCD [10,131,66,167,83,43] 228257444368 5) (LCD [10,131,66,163,83,167] 1398026768 4)) (LCD [10,131,66,163,83,167] 1398026768 4)) (LCD [10,131,66,163,83,407,70] 1666462224 4),SL (SL (SL (LCD [10,167,43,66,83] 78384476688 5) (LCD [130,167,66,83,10,163] 91069100560 5)) (LCD [130,167,66,83,10,163] 91069100560 5)) (LCD [10,130,66,163,83,407,70] 1666462224 4)],SM [SL (LCD [10,203,66,202,83,167] 1398026768 4) (LCD [203,70,66,83,10,130,163,202] 1985229328 4),SL (LCD [10,131,66,202,83,167] 1398026768 4) (LCD [203,70,66,83,10,131,163,202] 1985229328 4)],SM [SL (LCD [167,207,10,131,66,83] 5517840 3) (LCD [163,207,10,131,83,203] 5517840 3),SL (LCD [167,207,10,66,83] 1128411664 4) (LCD [163,207,10,130,83,203] 5517840 3)],SM [SL (SL (SL (LCD [10,167,43,66,83,204] 353262383632 5) (LCD [130,167,66,83,163,204,10] 911487504 4)) (LCD [130,167,66,83,163,204,10] 911487504 4)) (LCD [204,70,10,130,83,202,66] 1179922960 4),SL (SL (SL (LCD [10,131,66,204,83,167,43] 911487504 4) (LCD [10,131,66,163,83,167,204] 1666462224 4)) (LCD [10,131,66,163,83,167,204] 1666462224 4)) (LCD [204,70,10,131,83,202,66] 1179922960 4)],SM [SL (LCD [202,167,10,131,66,83] 1410609680 4) (LCD [10,131,66,163,83,202] 1398026768 4),SL (LCD [202,167,10,205,66,83] 1410609680 4) (LCD [10,130,66,163,83,202] 357561545232 5)]]],SM [SM [LCD [162,38,10,203,34,83] 5517840 3,LCD [38,207,34,83,10,162] 341062160 4,LCD [162,38,34,83,10,204] 1410609680 4,SM [LCD [162,38,34,83,10,202,131] 1683239440 4,SL (SL (LCD [130,38,10,67,34,83] 5517840 3) (LCD [130,38,34,83,10,202,203] 1683239440 4)) (LCD [130,38,34,83,10,202,203] 1683239440 4)],SM [SL (SL (LCD [130,38,10,67,34,83] 5517840 3) (SL (LCD [130,38,10,67,34,83] 5517840 3) (STau (some (LD [SE (some (LCD [258,70,10,202,66,163] 1112814096 4)) (some (LCD [14,70,10,202,66,163] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [258,70,10,202,66,163] 1112814096 4)) (some (LCD [14,70,10,202,66,163] 5517840 3)) none none none none] []))))) (SL (SL (STau (some (LD [SE (some (LCD [70,807,10,202,66,163] 5517840 3)) (some (LCD [70,807,10,202,66,163] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [70,807,10,202,66,163] 5517840 3)) (some (LCD [70,807,10,202,66,163] 5517840 3)) none none none none] []))) (LCD [38,407,10,323,34,83] 5517840 3)) (LCD [38,407,10,323,34,83] 5517840 3)),LCD [162,38,34,83,10,131] 1410609680 4]],LCD [162,38,10,66,34,83] 5517840 3]],SM [LCD [38,46,10,34,163] 20903912157712 6,SM [SM [SM [SL (LCD [10,46,42,203,66,83] 5517840 3) (LCD [46,70,42,203,10,66] 5517840 3),LCD [10,131,203,46,42,66] 91542008336 5],SM [SL (LCD [46,207,10,131,42,66] 5517840 3) (LCD [46,70,10,131,42,66] 5517840 3),SL (LCD [46,207,10,205,42,66] 5517840 3) (LCD [46,70,10,205,42,66] 5517840 3)],SM [SL (LCD [10,46,66,83,42] 1075065360 4) (LCD [46,70,10,204,42,66] 5517840 3),SL (LCD [10,131,66,83,42,46] 1347695120 4) (LCD [46,70,10,131,42,66] 5517840 3)],SM [LCD [10,131,42,46,66,202,203] 87515476496 5,SL (LCD [10,203,42,46,66,83] 5517840 3) (LCD [46,70,10,203,42,66] 5517840 3)],SM [SL (LCD [10,46,66,83,42] 1075065360 4) (LCD [46,407,10,70,42,66] 5517840 3),SL (LCD [10,131,66,83,42,46] 1347695120 4) (LCD [46,407,10,131,42,66] 5517840 3)]],SM [SM [SL (LCD [131,46,10,202,42,67,203] 435205321232 5) (LCD [131,46,10,202,42,162,203] 434668450320 5),SL (LCD [10,203,42,130,67,46] 5517840 3) (LCD [162,46,42,130,202,10] 1158951440 4)],SM [SL (LCD [10,46,42,130,67] 1075065360 4) (SL (LCD [46,407,42,130,10,67] 5517840 3) (SL (LCD [46,407,42,130,10,67] 5517840 3) (STau (some (LD [SE (some (LCD [46,807,10,44,42,202] 5517840 3)) (some (LCD [46,807,14,206] 12816 2)) none none none none] [])) (some (LD [SE (some (LCD [46,807,10,44,42,202] 5517840 3)) (some (LCD [46,807,14,206] 12816 2)) none none none none] []))))),SL (LCD [131,46,10,67,42] 21114365555216 6) (SL (LCD [46,407,42,403,10,67] 5517840 3) (SL (LCD [46,407,42,403,10,67] 5517840 3) (STau (some (LD [SE (some (LCD [46,807,10,44,42,202] 5517840 3)) (some (LCD [46,807,14,206] 12816 2)) none none none none] [])) (some (LD [SE (some (LCD [46,807,10,44,42,202] 5517840 3)) (some (LCD [46,807,14,206] 12816 2)) none none none none] [])))))],SM [SL (LCD [131,46,10,67,42,203] 81911886352 5) (SL (LCD [131,46,162,42,203,10,67] 1698894352 4) (SL (LCD [131,46,162,42,203,10,67] 1698894352 4) (STau (some (LD [SE (some (LCD [202,46,42,403,259,10,44] 1695822352 4)) (some (LCD [14,46,10,44,42,204] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [202,46,42,403,259,10,44] 1695822352 4)) (some (LCD [14,46,10,44,42,204] 5517840 3)) none none none none] []))))),SL (LCD [130,203,10,46,67] 1110716944 4) (SL (LCD [130,203,162,46,10,67,42] 1448358416 4) (SL (LCD [130,203,162,46,10,67,42] 1448358416 4) (STau (some (LD [SE (some (LCD [202,46,258,403,10,44,42,204] 1985229328 4)) (some (LCD [14,46,10,44,42,204] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [202,46,258,403,10,44,42,204] 1985229328 4)) (some (LCD [14,46,10,44,42,204] 5517840 3)) none none none none] [])))))],SM [SL (LCD [46,207,10,205,42,67] 5517840 3) (LCD [10,205,203,46,42,130] 5517840 3),SL (LCD [46,207,10,205,42,67] 5517840 3) (SL (LCD [10,205,131,46,42,67,162] 1700016656 4) (LCD [46,407,10,205,42,131] 341062160 4))],SM [SL (LCD [131,46,10,67,42] 21114365555216 6) (SL (LCD [131,46,10,204,67,162,42] 1179922960 4) (LCD [131,46,10,204,162,42,202] 1695822352 4)),SL (LCD [10,46,42,130,67] 1075065360 4) (SL (LCD [162,46,42,130,67,10] 1158951440 4) (LCD [162,46,42,130,202,10,204] 1695822352 4))]]]],SM [LCD [10,44,42,46,163] 284276568592 5,LCD [10,44,34,38,42] 1110716944 4],SM [LCD [10,82,34,38,42,163] 341062160 4,SM [SM [SM [SL (SL (LCD [10,82,131,135,42,67] 1079259664 4) (LCD [42,327,10,82,131,203,67] 1179922960 4)) (LCD [42,327,10,82,131,203,162] 1683239440 4),SL (SL (SL (STau (some (LD [SE (some (LCD [131,46,10,202,42,162,203] 434668450320 5)) (some (LCD [14,46,10,203,42,202,131] 374616592 4)) none none none none] [])) (some (LD [SE (some (LCD [131,46,10,202,42,162,203] 434668450320 5)) (some (LCD [14,46,10,203,42,202,131] 374616592 4)) none none none none] []))) (STau (some (LD [SE (some (LCD [131,46,10,202,42,162,203] 434668450320 5)) (some (LCD [14,46,10,203,42,202,131] 374616592 4)) none none none none] [])) (some (LD [SE (some (LCD [131,46,10,202,42,162,203] 434668450320 5)) (some (LCD [14,46,10,203,42,202,131] 374616592 4)) none none none none] [])))) (SL (STau (some (LD [SE (some (LCD [42,647,162,46,10,202,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [42,647,162,46,10,202,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [42,647,162,46,10,202,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [42,647,162,46,10,202,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] []))))) (LCD [42,327,10,82,130,323,162,204] 1985229328 4)],SM [SL (LCD [10,82,42,205,130,203,67] 911487504 4) (LCD [42,327,10,82,130,203,162] 1448358416 4),SL (LCD [10,82,42,205,131,203] 5517840 3) (LCD [42,327,10,82,131,203] 5517840 3)],SM [SL (SL (LCD [10,82,131,135,42,67] 1079259664 4) (LCD [42,327,10,82,131,323,67] 1179922960 4)) (LCD [42,327,10,82,131,323,162] 1683239440 4),SL (SL (SL (STau (some (LD [SE (some (LCD [131,46,10,204,162,258,42,202] 1985229328 4)) (some (LCD [14,46,10,204,42,202,131] 374616592 4)) none none none none] [])) (some (LD [SE (some (LCD [131,46,10,204,162,258,42,202] 1985229328 4)) (some (LCD [14,46,10,204,42,202,131] 374616592 4)) none none none none] []))) (STau (some (LD [SE (some (LCD [131,46,10,204,162,258,42,202] 1985229328 4)) (some (LCD [14,46,10,204,42,202,131] 374616592 4)) none none none none] [])) (some (LD [SE (some (LCD [131,46,10,204,162,258,42,202] 1985229328 4)) (some (LCD [14,46,10,204,42,202,131] 374616592 4)) none none none none] [])))) (SL (STau (some (LD [SE (some (LCD [42,647,162,46,10,258,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [42,647,162,46,10,258,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [42,647,162,46,10,258,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [42,647,162,46,10,258,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] []))))) (SL (LCD [42,327,10,82,130,323,67,162] 1985229328 4) (SL (LCD [42,327,10,82,130,323,67,162] 1985229328 4) (STau (some (LD [SE (some (LCD [10,402,42,647,162,258,202,322] 1985229328 4)) (some (LCD [14,647,10,162,202,322] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [10,402,42,647,162,258,202,322] 1985229328 4)) (some (LCD [14,647,10,162,202,322] 5517840 3)) none none none none] [])))))],SM [SL (LCD [10,82,42,67,203,130] 89349551174160 6) (LCD [42,327,10,82,130,202,162] 1448358416 4),SL (SL (LCD [135,207,42,203,10,131] 5517840 3) (LCD [42,327,10,82,131,202] 5517840 3)) (LCD [42,327,10,82,131,202] 5517840 3)],SM [SL (LCD [10,82,42,207,131,205] 1079259664 4) (LCD [42,327,10,82,131,203,162] 1683239440 4),SL (LCD [10,82,42,207,67,205,130] 418227958288 5) (SL (LCD [207,327,10,82,67,205] 5517840 3) (SL (LCD [42,327,10,82,130,203,67,162] 1985229328 4) (STau (some (LD [SE (some (LCD [42,647,162,46,10,258,203] 911487504 4)) (some (LCD [14,647,10,162,203,46] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [42,647,162,46,10,258,203] 911487504 4)) (some (LCD [14,647,10,162,203,46] 5517840 3)) none none none none] [])))))]],SM [SM [LCD [10,82,42,66,131,203] 71826118029840 6,SL (SL (SL (STau (some (LD [SE (some (STau (some (LD [SE (some (LCD [46,807,10,44,42,202] 5517840 3)) (some (LCD [46,807,14,206] 12816 2)) none none none none] [])) (some (LD [SE (some (LCD [46,807,10,44,42,202] 5517840 3)) (some (LCD [46,807,14,206] 12816 2)) none none none none] [])))) (some (LCD [46,407,10,14,42,130] 5517840 3)) none none none none] [])) (some (LD [SE (some (STau (some (LD [SE none (some (LCD [46,807,14,206] 12816 2)) (some (LCD [46,807,14,206] 12816 2)) none (some (LCD [46,807,14,206] 12816 2)) (some (LCD [46,807,14,206] 12816 2))] [])) (some (LD [SE none none none none (some (LCD [46,807,14,206] 12816 2)) (some (LCD [46,807,14,206] 12816 2))] [])))) (some (LCD [46,407,10,14,42,130] 5517840 3)) none none none none] []))) (LCD [82,207,42,66,203,10,130] 1695822352 4)) (LCD [10,82,42,66,130,202,203] 358131970576 5)) (LCD [82,70,42,66,162,203,10,130] 1985229328 4)],SM [SL (SL (SL (STau (some (LD [SE (some (LCD [46,407,10,205,42,130] 5517840 3)) (some (LCD [14,46,10,205,42,130,203] 374616592 4)) none none none none] [])) (some (LD [SE (some (LCD [46,407,10,205,42,130] 5517840 3)) (some (LCD [14,46,10,205,42,130,203] 374616592 4)) none none none none] []))) (LCD [10,82,42,66,205,207,130] 1616130576 4)) (LCD [10,82,42,66,205,207,130] 1616130576 4)) (LCD [82,70,42,66,10,130,162] 426851447312 5),SL (LCD [131,207,42,66,205,10,82] 1695822352 4) (LCD [82,70,42,66,10,131,162] 426851447312 5)],SM [SL (SL (SL (STau (some (LD [SE (some (LCD [162,46,42,130,202,10] 1158951440 4)) (some (LCD [14,46,10,203,130,202] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [162,46,42,130,202,10] 1158951440 4)) (some (LCD [14,46,10,203,130,202] 5517840 3)) none none none none] []))) (LCD [10,82,42,66,131,203,204] 426851447312 5)) (LCD [10,82,42,66,131,203,204] 426851447312 5)) (LCD [82,70,42,66,162,204,10,131] 1985229328 4),SL (SL (SL (STau (some (LD [SE (some (LCD [162,46,42,130,202,10] 1158951440 4)) (some (LCD [14,46,10,203,130,202] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [162,46,42,130,202,10] 1158951440 4)) (some (LCD [14,46,10,203,130,202] 5517840 3)) none none none none] []))) (LCD [130,203,42,66,10,82,204] 426851447312 5)) (LCD [130,203,42,66,10,82,204] 426851447312 5)) (LCD [82,70,42,66,162,204,10,130] 1985229328 4)],SM [SL (SL (SL (STau (some (LD [SE (some (STau (some (LD [SE (some (LCD [202,46,258,403,10,44,42,803] 1985229328 4)) (some (LCD [14,46,10,44,42,803] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [202,46,258,403,10,44,42,803] 1985229328 4)) (some (LCD [14,46,10,44,42,803] 5517840 3)) none none none none] [])))) (some (LCD [14,46,130,203,10,162] 72626704 4)) none none none none] [])) (some (LD [SE (some (STau (some (LD [SE none (some (LCD [14,46,10,44,42,803] 5517840 3)) (some (LCD [14,46,10,44,258,403] 5517840 3)) none (some (LCD [14,46,10,44,42,803] 5517840 3)) (some (LCD [14,46,10,44,258,403] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,44,42,803] 5517840 3)) (some (LCD [14,46,10,44,258,403] 5517840 3))] [])))) (some (LCD [14,46,130,203,10,162] 72626704 4)) none none none none] []))) (LCD [66,205,10,82,130,42,203] 289461645840 5)) (LCD [42,407,10,82,203,66,205] 1695822352 4)) (LCD [70,407,10,130,66,162] 5517840 3),SL (LCD [66,205,10,82,131,203,42] 1448358416 4) (LCD [70,407,10,131,66,162] 5517840 3)],SM [SL (SL (SL (STau (some (LD [SE (some (LCD [162,46,42,130,202,10,259] 1695822352 4)) (some (LCD [14,46,10,259,130,202] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [162,46,42,130,202,10,259] 1695822352 4)) (some (LCD [14,46,10,259,130,202] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [162,46,42,130,202,10,259] 1695822352 4)) (some (LCD [14,46,10,259,130,202] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [162,46,42,130,202,10,259] 1695822352 4)) (some (LCD [14,46,10,259,130,202] 5517840 3)) none none none none] [])))) (SL (STau (some (LD [SE (some (LCD [46,134,10,259,42,130] 5517840 3)) (some (LCD [46,134,10,259,42,130] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [46,134,10,259,42,130] 5517840 3)) (some (LCD [46,134,10,259,42,130] 5517840 3)) none none none none] []))) (LCD [82,70,42,66,10,131] 81911886352 5))) (LCD [82,70,42,66,10,131,162] 426851447312 5),SL (SL (SL (STau (some (LD [SE (some (LCD [162,46,42,130,202,10,204] 1695822352 4)) (some (LCD [14,46,10,204,130,202] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [162,46,42,130,202,10,204] 1695822352 4)) (some (LCD [14,46,10,204,130,202] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [162,46,42,130,202,10,258] 1695822352 4)) (some (LCD [14,46,10,258,130,202] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [162,46,42,130,202,10,258] 1695822352 4)) (some (LCD [14,46,10,258,130,202] 5517840 3)) none none none none] [])))) (SL (STau (some (LD [SE (some (LCD [46,134,10,258,42,130] 5517840 3)) (some (LCD [46,134,10,258,42,130] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [46,134,10,258,42,130] 5517840 3)) (some (LCD [46,134,10,258,42,130] 5517840 3)) none none none none] []))) (LCD [82,70,42,66,10,130] 81911886352 5))) (LCD [82,70,42,66,10,130,162] 426851447312 5)]]]],SM [SM [SM [LCD [42,407,82,44,10,163,203] 232235741712 5,SM [SL (LCD [10,42,82,131,67,163] 223947797008 5) (LCD [10,42,82,131,163,46,44] 1448358416 4),SL (SL (LCD [44,167,10,42,67,163,82] 1683239440 4) (SL (STau (some (LD [SE (some (LCD [10,202,131,86,42,162] 5517840 3)) (some (LCD [14,86,10,82,42,162,204] 1683239440 4)) none none none none] [])) (some (LD [SE (some (LCD [10,202,131,86,42,162] 5517840 3)) (some (LCD [14,86,10,82,42,162,204] 1683239440 4)) none none none none] []))) (LCD [67,46,10,42,82,44] 5517840 3))) (LCD [10,42,82,44,163,46] 357863535120 5)],SM [SL (SL (LCD [44,167,10,42,67,163,82] 1683239440 4) (LCD [67,202,10,42,82,44] 5517840 3)) (LCD [202,46,10,42,82,44] 5517840 3),SL (LCD [10,42,82,131,67,163] 223947797008 5) (LCD [202,46,10,42,82,131] 5517840 3)],SM [SL (LCD [10,42,67,205,82,131] 1381249552 4) (LCD [203,46,10,42,163,205,82,131] 1985229328 4),SL (SL (LCD [44,167,10,42,67,205] 5517840 3) (LCD [10,42,67,205,82,44,203] 1649685008 4)) (LCD [203,46,10,42,163,205,82,44] 1985229328 4)],SM [SL (LCD [10,42,82,44,67,163,203] 1683239440 4) (LCD [10,42,82,44,163,46] 357863535120 5),SL (LCD [10,42,82,131,67,163,203] 1683239440 4) (LCD [10,42,82,131,163,46,44] 1448358416 4)]],SM [LCD [10,42,66,205,82,163,44] 224987984400 5,SM [SL (LCD [10,42,82,44,66,131,203] 421784728080 5) (LCD [10,42,66,46,82,44] 877933072 4),SL (LCD [10,42,82,44,66,163,203] 421784728080 5) (LCD [10,42,66,46,82,44] 877933072 4)],LCD [42,407,66,203,10,82] 357839376 4,SM [SL (SL (SL (STau (some (LD [SE (some (STau (some (LD [SE (some (LCD [10,402,42,647,162,258,202,322] 1985229328 4)) (some (LCD [14,647,10,162,202,322] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [10,402,42,647,162,258,202,322] 1985229328 4)) (some (LCD [14,647,10,162,202,322] 5517840 3)) none none none none] [])))) (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) none none none none] [])) (some (LD [SE (some (STau (some (LD [SE none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3)) none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3))] [])))) (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) none none none none] []))) (STau (some (LD [SE (some (STau (some (LD [SE (some (LCD [46,166,10,402,42,258] 5517840 3)) (some (LCD [14,647,46,166] 12816 2)) none none none none] [])) (some (LD [SE (some (LCD [46,166,10,402,42,258] 5517840 3)) (some (LCD [14,647,46,166] 12816 2)) none none none none] [])))) (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) none none none none] [])) (some (LD [SE (some (STau (some (LD [SE none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3)) none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3))] [])))) (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) none none none none] [])))) (SL (STau (some (LD [SE (some (LCD [10,202,204,86,42,130,82] 1448358416 4)) (some (LCD [14,86,10,82,42,130] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [10,202,204,86,42,130,82] 1448358416 4)) (some (LCD [14,86,10,82,42,130] 5517840 3)) none none none none] []))) (LCD [10,42,66,46,82,44] 877933072 4))) (LCD [10,42,66,46,82,44] 877933072 4),SL (SL (SL (STau (some (LD [SE (some (STau (some (LD [SE (some (LCD [10,402,42,647,162,258,202,322] 1985229328 4)) (some (LCD [14,647,10,162,202,322] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [10,402,42,647,162,258,202,322] 1985229328 4)) (some (LCD [14,647,10,162,202,322] 5517840 3)) none none none none] [])))) (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) none none none none] [])) (some (LD [SE (some (STau (some (LD [SE none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3)) none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3))] [])))) (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) none none none none] []))) (STau (some (LD [SE (some (STau (some (LD [SE (some (LCD [46,166,10,402,42,258] 5517840 3)) (some (LCD [14,647,46,166] 12816 2)) none none none none] [])) (some (LD [SE (some (LCD [46,166,10,402,42,258] 5517840 3)) (some (LCD [14,647,46,166] 12816 2)) none none none none] [])))) (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) none none none none] [])) (some (LD [SE (some (STau (some (LD [SE none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3)) none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3))] [])))) (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) none none none none] [])))) (SL (STau (some (LD [SE (some (LCD [10,202,204,86,42,130,82] 1448358416 4)) (some (LCD [14,86,10,82,42,130] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [10,202,204,86,42,130,82] 1448358416 4)) (some (LCD [14,86,10,82,42,130] 5517840 3)) none none none none] []))) (LCD [10,42,66,46,82,44] 877933072 4))) (LCD [10,42,66,46,82,44] 877933072 4)],SM [SL (SL (SL (STau (some (LD [SE (some (STau (some (LD [SE (some (LCD [42,647,162,46,10,258,203] 911487504 4)) (some (LCD [14,647,10,162,203,46] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [42,647,162,46,10,258,203] 911487504 4)) (some (LCD [14,647,10,162,203,46] 5517840 3)) none none none none] [])))) (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) none none none none] [])) (some (LD [SE (some (STau (some (LD [SE none (some (LCD [14,647,10,162,203,46] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3)) none (some (LCD [14,647,10,162,203,12] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,203,12] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3))] [])))) (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) none none none none] []))) (STau (some (LD [SE (some (STau (some (LD [SE (some (LCD [46,166,10,403,42,258] 5517840 3)) (some (LCD [14,647,46,166] 12816 2)) none none none none] [])) (some (LD [SE (some (LCD [46,166,10,403,42,258] 5517840 3)) (some (LCD [14,647,46,166] 12816 2)) none none none none] [])))) (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) none none none none] [])) (some (LD [SE (some (STau (some (LD [SE none (some (LCD [14,647,10,162,203,802] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3)) none (some (LCD [14,647,10,162,203,802] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,203,802] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3))] [])))) (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) none none none none] [])))) (LCD [10,42,66,202,82,44] 877933072 4)) (LCD [202,46,10,42,82,44] 5517840 3),SL (SL (SL (STau (some (LD [SE (some (STau (some (LD [SE (some (LCD [42,647,162,46,10,258,203] 911487504 4)) (some (LCD [14,647,10,162,203,46] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [42,647,162,46,10,258,203] 911487504 4)) (some (LCD [14,647,10,162,203,46] 5517840 3)) none none none none] [])))) (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) none none none none] [])) (some (LD [SE (some (STau (some (LD [SE none (some (LCD [14,647,10,162,203,46] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3)) none (some (LCD [14,647,10,162,203,12] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,203,12] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3))] [])))) (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) none none none none] []))) (STau (some (LD [SE (some (STau (some (LD [SE (some (LCD [46,166,10,403,42,258] 5517840 3)) (some (LCD [14,647,46,166] 12816 2)) none none none none] [])) (some (LD [SE (some (LCD [46,166,10,403,42,258] 5517840 3)) (some (LCD [14,647,46,166] 12816 2)) none none none none] [])))) (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) none none none none] [])) (some (LD [SE (some (STau (some (LD [SE none (some (LCD [14,647,10,162,203,802] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3)) none (some (LCD [14,647,10,162,203,802] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,203,802] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3))] [])))) (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) none none none none] [])))) (LCD [10,42,66,202,82,44] 877933072 4)) (LCD [202,46,10,42,82,44] 5517840 3)]]],SM [SM [SM [LCD [38,327,34,82,10,131] 5517840 3,SL (SL (LCD [38,327,10,67,34,82] 5517840 3) (SL (LCD [38,327,10,67,34,82] 5517840 3) (LCD [38,327,10,46,34,82] 5517840 3))) (LCD [38,327,10,46,34,82] 5517840 3)],SM [SL (SL (LCD [38,327,10,67,34,82] 5517840 3) (SL (LCD [38,327,10,67,34,82] 5517840 3) (LCD [38,327,10,46,34,82] 5517840 3))) (LCD [38,327,10,46,34,82] 5517840 3),LCD [38,327,34,82,10,131] 5517840 3],SM [LCD [38,327,34,82,10,131] 5517840 3,SL (SL (LCD [38,327,10,67,34,82] 5517840 3) (SL (LCD [38,327,10,67,34,82] 5517840 3) (LCD [38,327,10,46,34,82] 5517840 3))) (LCD [38,327,10,46,34,82] 5517840 3)],LCD [38,327,10,203,34,82] 5517840 3,SM [LCD [38,327,34,82,10,131] 5517840 3,SL (SL (LCD [38,327,10,67,34,82] 5517840 3) (SL (LCD [38,327,10,67,34,82] 5517840 3) (LCD [38,327,10,46,34,82] 5517840 3))) (LCD [38,327,10,46,34,82] 5517840 3)]],LCD [42,38,34,82,44,10,66] 1695822352 4]]],SM [SM [SM [SM [LCD [83,22,163,205,18,10] 1158951440 4,SM [SL (LCD [83,22,67,163,18,10] 1158951440 4) (LCD [83,22,18,202,163,204] 1381249552 4),SL (LCD [83,22,67,163,18,10] 1158951440 4) (LCD [83,22,18,202,163,204] 1381249552 4)],SM [SL (LCD [83,22,18,205,67,163] 5517840 3) (LCD [83,22,18,327,163] 1110716944 4),SL (LCD [83,22,18,205,67,163] 5517840 3) (LCD [83,22,18,327,163] 1110716944 4)],SM [SL (LCD [83,22,67,163,18,10] 1158951440 4) (LCD [83,22,18,403,163,327] 5517840 3),SL (LCD [83,22,67,163,18,10] 1158951440 4) (LCD [83,22,18,403,163,327] 5517840 3)],SM [LCD [83,22,18,203,10,131,163] 233577918992 5,LCD [83,22,18,203,10,130,163] 233577918992 5]],SM [SM [SL (SL (LCD [22,167,18,131,10,66,163] 374616592 4) (SL (STau (some (LCD [22,167,18,131,10,66,163] 374616592 4)) (some (LD [SE (some (LCD [38,46,10,204,34,259] 5517840 3)) (some (LCD [14,38,10,204,259,323] 5517840 3)) none none none none] []))) (LCD [66,22,18,131,10,83,163,407] 1985229328 4))) (LCD [66,22,18,131,10,83,163,407] 1985229328 4),SL (SL (LCD [22,167,10,18,163,66] 87279481360 5) (SL (STau (some (LCD [22,167,10,18,163,66] 87279481360 5)) (some (LD [SE (some (LCD [38,46,10,204,34,323] 5517840 3)) (some (LCD [14,38,10,204,258,323] 5517840 3)) none none none none] []))) (LCD [66,22,18,130,10,83,163,407] 1985229328 4))) (LCD [66,22,130,403,10,18,163,407] 1985229328 4)],SM [SL (SL (LCD [22,167,18,203,10,66,163] 374616592 4) (LCD [66,22,10,203,18,130,163,202] 1985229328 4)) (LCD [66,22,10,203,18,130,163,202] 1985229328 4),SL (SL (LCD [22,167,18,131,10,66,163] 374616592 4) (LCD [66,22,10,203,18,131,163,202] 1985229328 4)) (LCD [66,22,10,203,18,131,163,202] 1985229328 4)],LCD [66,22,83,163,205,10,18] 1698894352 4,SM [SL (SL (LCD [22,167,10,18,163,66] 87279481360 5) (LCD [66,22,18,130,10,83,204] 1683239440 4)) (LCD [66,22,18,130,10,83,204] 1683239440 4),SL (SL (LCD [22,167,18,131,10,66,163] 374616592 4) (LCD [66,22,18,131,10,83,204] 1683239440 4)) (LCD [66,22,18,131,10,83,204] 1683239440 4)],LCD [66,22,10,202,18,83,163] 1683239440 4]],SM [SM [SM [SL (SL (LCD [22,207,10,34,18,203] 5517840 3) (LCD [83,22,18,203,130,10,34] 1695822352 4)) (LCD [83,22,18,203,130,323,10,34] 1985229328 4),SL (SL (LCD [22,207,10,34,18,131] 5517840 3) (LCD [83,22,18,131,10,34,162,203] 1985229328 4)) (LCD [83,22,18,131,10,34,162,203] 1985229328 4)],SM [SL (LCD [83,22,18,131,10,34,205,207] 1985229328 4) (LCD [83,22,18,131,10,34,162,323] 1985229328 4),SL (LCD [83,22,18,207,205] 1110716944 4) (LCD [83,22,18,323,130,205] 1112814096 4)],SM [SL (SL (SL (LCD [83,22,18,67,10,34] 81911886352 5) (LCD [83,22,130,204,18,10] 1158951440 4)) (LCD [83,22,130,204,18,10] 1158951440 4)) (LCD [83,22,18,202,130,204] 5517840 3),SL (SL (SL (LCD [83,22,18,67,10,34,131] 83254063632 5) (LCD [83,22,18,131,10,34,162,204] 1985229328 4)) (LCD [83,22,18,131,10,34,162,204] 1985229328 4)) (LCD [83,22,18,131,10,34,162,202] 1985229328 4)],SM [SL (LCD [83,22,18,131,10,34,203,205] 1985229328 4) (LCD [83,22,18,131,10,34,162,203] 1985229328 4),SL (LCD [83,22,18,205,10,34,203] 233577918992 5) (LCD [83,22,18,323,130,203] 5517840 3)],SM [SL (SL (SL (LCD [83,22,18,67,10,34] 81911886352 5) (LCD [83,22,18,130,10,34] 81911886352 5)) (LCD [83,22,18,130,10,34] 81911886352 5)) (LCD [83,22,130,407,18,323] 5517840 3),SL (SL (SL (LCD [83,22,18,67,10,34,131] 83254063632 5) (LCD [83,22,18,131,10,34,162] 374616592 4)) (LCD [83,22,18,131,10,34,162] 374616592 4)) (LCD [83,22,162,407,18,323] 5517840 3)]],LCD [83,22,18,66,10,34] 81911886352 5]],LCD [10,42,18,22,44] 1110716944 4,SM [SM [LCD [18,327,66,22,10,163] 5517840 3,SM [LCD [18,207,82,22,10,163] 5517840 3,LCD [82,22,10,163,18,204] 1112814096 4,SM [SL (LCD [82,22,10,130,18,163,67] 1683239440 4) (LCD [22,407,18,203,130,163] 5517840 3),SL (LCD [82,22,10,131,18,67] 1410609680 4) (LCD [22,407,18,203,10,131,82] 1448358416 4)],SM [SL (LCD [82,22,10,131,18,67] 1410609680 4) (SL (SL (LCD [82,22,10,131,18,67] 1410609680 4) (LCD [22,86,10,131,18,82] 341062160 4)) (LCD [22,86,10,131,18,82] 341062160 4)),SL (LCD [82,22,10,130,18,163,67] 1683239440 4) (SL (SL (LCD [82,22,10,130,18,163,67] 1683239440 4) (LCD [22,86,10,130,18,82] 341062160 4)) (LCD [22,86,10,130,18,82] 341062160 4))],LCD [82,22,10,163,18,202] 5517840 3]],SM [LCD [82,22,10,34,18,66] 877933072 4,SM [LCD [82,22,10,34,18,202] 1112814096 4,LCD [18,207,82,22,10,34] 5517840 3,LCD [82,22,10,34,18,204] 5517840 3,SM [SL (SL (SL (LCD [34,205,82,22,18,43] 5517840 3) (LCD [18,203,34,205,82,130] 5517840 3)) (LCD [18,203,34,205,82,130] 5517840 3)) (LCD [22,407,18,203,34,130] 5517840 3),LCD [82,22,10,34,18,131] 1410609680 4],SM [LCD [82,22,10,34,18,131] 1410609680 4,SL (SL (SL (LCD [82,22,10,34,18,43] 5517840 3) (LCD [82,22,10,34,18,130] 1410609680 4)) (LCD [82,22,10,34,18,130] 1410609680 4)) (LCD [82,22,10,34,18,162,130] 1683239440 4)]]]],LCD [10,22,18,82,42] 78384476688 5,LCD [22,46,10,82,18,42] 5517840 3]])) (some (SM [SM [SM [SM [SM [SM [LCD [14,207,83,131,10] 335819280 4,SL (LCD [14,207,10,167,67,83] 5517840 3) (LCD [14,207,10,327,83,203] 5517840 3)],SM [SL (LCD [67,204,10,14,83,130] 5517840 3) (LCD [10,202,83,327,163,204] 1347695120 4),SL (LCD [67,204,131,167,10,14] 5517840 3) (LCD [10,202,83,131,163,204] 1347695120 4)],SM [SL (LCD [131,202,10,205,67,167,83] 1683239440 4) (LCD [131,202,10,14,163,327] 5517840 3),SL (LCD [202,167,10,205,67,83] 1410609680 4) (LCD [10,14,83,130,163,327,202] 1649685008 4)],SM [SL (LCD [10,14,67,167,83,130] 5517840 3) (LCD [10,14,83,130,163,327] 1381249552 4),SL (LCD [131,167,10,14,67,83] 1410609680 4) (LCD [10,14,83,131,163,327] 5517840 3)],SM [SL (LCD [131,167,10,203,67,202] 1381249552 4) (LCD [202,327,10,203,83,131] 5517840 3),LCD [10,203,83,130,202] 22279106867728 6]],SM [SM [SL (SL (SL (LCD [43,14,10,167,83,131,66] 1179922960 4) (LCD [131,14,66,83,10,167,163] 1448358416 4)) (LCD [131,14,66,83,10,167,163] 1448358416 4)) (LCD [14,70,10,407,66,83] 5517840 3),SL (SL (SL (LCD [43,14,10,167,83] 1110716944 4) (LCD [130,167,66,83,10,14,163] 374616592 4)) (LCD [130,167,66,83,10,14,163] 374616592 4)) (LCD [14,70,10,130,66,83] 5517840 3)],SM [SL (LCD [10,203,66,202,83,167] 1398026768 4) (LCD [14,70,10,130,66,83] 5517840 3),SL (LCD [131,14,66,83,10,203,202,167] 1985229328 4) (LCD [14,70,66,163,10,83] 5517840 3)],LCD [14,207,10,66,83] 1128411664 4,SM [SL (SL (SL (LCD [43,14,10,167,83] 1110716944 4) (LCD [130,167,66,83,10,14,163,204] 1985229328 4)) (LCD [130,167,66,83,10,14,163,204] 1985229328 4)) (LCD [14,70,10,130,66,83] 5517840 3),SL (SL (SL (LCD [43,14,10,167,83,131,66] 1179922960 4) (LCD [131,14,66,83,10,167,163,204] 1985229328 4)) (LCD [131,14,66,83,10,167,163,204] 1985229328 4)) (LCD [14,70,10,202,66,83] 5517840 3)],SM [LCD [131,14,66,83,10,202] 91069100560 5,SL (LCD [202,167,10,205,66,83] 1410609680 4) (LCD [14,70,10,130,66,83] 5517840 3)]]],LCD [14,38,10,83,162,34] 227668144656 5],SM [LCD [14,38,10,46,34] 822358544 4,SM [SM [LCD [14,46,10,66,42,203] 357839376 4,SM [SL (LCD [14,46,10,205,66,83] 5517840 3) (LCD [14,46,10,205,66,323] 5517840 3),SL (LCD [14,46,10,205,66,83] 5517840 3) (LCD [14,46,10,205,66,323] 5517840 3)],SM [SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [14,46,10,204,66,323] 5517840 3),SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [14,46,10,204,66,323] 5517840 3)],LCD [14,46,10,203,66,202] 5517840 3,SM [SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [46,407,14,70] 12816 2),SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [46,407,14,70] 12816 2)]],SM [LCD [14,46,10,203,42,202] 357839376 4,SM [SL (LCD [14,46,10,67,130] 1128411664 4) (LCD [46,407,10,14,42,130] 5517840 3),LCD [14,46,10,42,131] 85950857744 5],LCD [14,46,10,42,203] 87024599568 5,SM [SL (LCD [14,46,10,205,67,130] 5517840 3) (LCD [14,46,10,205,42,130,203] 374616592 4),LCD [14,46,10,205,42,131] 352596496 4],SM [LCD [14,46,10,42,131] 85950857744 5,SL (LCD [14,46,10,67,130] 1128411664 4) (SL (LCD [14,46,10,204,67,130] 5517840 3) (LCD [14,46,10,204,130,202] 5517840 3))]]]],SM [LCD [14,46,10,44,42,163] 5517840 3,LCD [14,38,10,44,34,42] 357839376 4],SM [LCD [14,38,10,82,42,163] 5517840 3,SM [SM [SM [SL (LCD [10,82,42,14,67,131,203] 1700016656 4) (LCD [42,327,10,82,131,203,162] 1683239440 4),SL (SL (SL (STau none (some (LD [SE (some (LCD [131,46,10,202,42,162,203] 434668450320 5)) (some (LCD [14,46,10,203,42,202,131] 374616592 4)) none none none none] []))) (STau none (some (LD [SE (some (LCD [131,46,10,202,42,162,203] 434668450320 5)) (some (LCD [14,46,10,203,42,202,131] 374616592 4)) none none none none] [])))) (SL (STau none (some (LD [SE (some (LCD [42,647,162,46,10,202,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] []))) (STau none (some (LD [SE (some (LCD [42,647,162,46,10,202,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] []))))) (LCD [42,327,10,82,130,323,162,204] 1985229328 4)],SM [LCD [203,14,10,82,42,130] 1410609680 4,SL (LCD [203,14,10,82,42,205] 5517840 3) (LCD [42,327,203,14,10,82] 5517840 3)],SM [SL (SL (LCD [14,135,10,82,42,67] 5517840 3) (LCD [42,327,10,82,131,323,67] 1179922960 4)) (LCD [42,327,10,82,131,323,162] 1683239440 4),SL (SL (SL (STau none (some (LD [SE (some (LCD [131,46,10,204,162,258,42,202] 1985229328 4)) (some (LCD [14,46,10,204,42,202,131] 374616592 4)) none none none none] []))) (STau none (some (LD [SE (some (LCD [131,46,10,204,162,258,42,202] 1985229328 4)) (some (LCD [14,46,10,204,42,202,131] 374616592 4)) none none none none] [])))) (SL (STau none (some (LD [SE (some (LCD [42,647,162,46,10,258,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] []))) (STau none (some (LD [SE (some (LCD [42,647,162,46,10,258,131] 911487504 4)) (some (LCD [14,647,10,162,131,46] 5517840 3)) none none none none] []))))) (LCD [42,327,10,82,130,323,162,14] 1985229328 4)],SM [SL (LCD [10,82,42,14,67,203,130] 911487504 4) (LCD [42,327,10,82,130,202,162] 1448358416 4),SL (SL (LCD [14,135,10,82,42,67] 5517840 3) (LCD [42,327,10,82,131,202] 5517840 3)) (LCD [42,327,10,82,131,202] 5517840 3)],SM [LCD [10,82,42,14,131,205] 1079259664 4,SL (LCD [14,207,10,82,42,67] 5517840 3) (LCD [42,327,10,82,130,203,162,14] 1985229328 4)]],SM [SM [LCD [131,14,42,66,10,82,203] 426851447312 5,SL (SL (LCD [14,207,42,66,10,82] 72626704 4) (LCD [10,82,42,66,130,202,203] 358131970576 5)) (LCD [14,70,10,130,42,66] 5517840 3)],SM [SL (LCD [14,207,10,82,42,66] 5517840 3) (LCD [14,70,10,130,42,66] 5517840 3),SL (LCD [14,207,10,82,42,66] 5517840 3) (LCD [14,70,10,203,42,66] 5517840 3)],SM [SL (SL (SL (STau none (some (LD [SE (some (LCD [162,46,42,130,202,10] 1158951440 4)) (some (LCD [14,46,10,203,130,202] 5517840 3)) none none none none] []))) (LCD [131,14,42,66,10,82,204] 426851447312 5)) (LCD [131,14,42,66,10,82,204] 426851447312 5)) (LCD [14,70,10,203,42,66] 5517840 3),SL (SL (SL (STau none (some (LD [SE (some (LCD [162,46,42,130,202,10] 1158951440 4)) (some (LCD [14,46,10,203,130,202] 5517840 3)) none none none none] []))) (LCD [130,203,42,66,10,82,204] 426851447312 5)) (LCD [130,203,42,66,10,82,204] 426851447312 5)) (LCD [14,70,10,130,42,66] 5517840 3)],LCD [203,14,10,82,42,66] 5517840 3,SM [SL (SL (SL (STau none (some (LD [SE (some (LCD [162,46,42,130,202,10,259] 1695822352 4)) (some (LCD [14,46,10,259,130,202] 5517840 3)) none none none none] []))) (STau none (some (LD [SE (some (LCD [162,46,42,130,202,10,259] 1695822352 4)) (some (LCD [14,46,10,259,130,202] 5517840 3)) none none none none] [])))) (SL (STau none (some (LD [SE (some (LCD [46,134,10,259,42,130] 5517840 3)) (some (LCD [46,134,10,259,42,130] 5517840 3)) none none none none] []))) (LCD [14,70,42,66,10,82,131] 1683239440 4))) (LCD [14,70,42,66,10,82,131] 1683239440 4),SL (SL (SL (STau none (some (LD [SE (some (LCD [162,46,42,130,202,10,204] 1695822352 4)) (some (LCD [14,46,10,204,130,202] 5517840 3)) none none none none] []))) (STau none (some (LD [SE (some (LCD [162,46,42,130,202,10,258] 1695822352 4)) (some (LCD [14,46,10,258,130,202] 5517840 3)) none none none none] [])))) (SL (STau none (some (LD [SE (some (LCD [46,134,10,258,42,130] 5517840 3)) (some (LCD [46,134,10,258,42,130] 5517840 3)) none none none none] []))) (LCD [14,70,10,130,42,66] 5517840 3))) (LCD [14,70,10,130,42,66] 5517840 3)]]]],LCD [10,42,82,44,14] 73951841628688 6],SM [SM [SM [SM [LCD [163,14,10,83,18,205] 1410609680 4,SM [SL (LCD [130,14,163,10,83,18,67] 1698894352 4) (LCD [14,327,10,83,18,204] 5517840 3),SL (LCD [163,14,10,83,18,131,67] 1683239440 4) (LCD [14,327,10,83,18,204] 5517840 3)],SM [SL (LCD [131,202,163,14,18,205] 5517840 3) (LCD [14,327,10,83,18,163] 341062160 4),SL (LCD [130,14,18,205,67,163,10] 1179922960 4) (LCD [14,327,10,83,18,163] 341062160 4)],SM [SL (LCD [130,14,163,10,83,18,67] 1698894352 4) (LCD [14,327,10,83,18,403] 5517840 3),SL (LCD [163,14,10,83,18,131,67] 1683239440 4) (LCD [14,327,10,83,18,403] 5517840 3)],LCD [163,14,10,83,18,203] 877933072 4],LCD [163,14,10,83,18,66] 1410609680 4],LCD [14,38,10,34,18] 335819280 4],LCD [10,42,18,14,44] 1110716944 4,LCD [10,14,18,82] 55182277939728 6,LCD [14,46,18,82,10,42] 341062160 4,LCD [14,46,10,44,18,42] 5517840 3]])) none none none none
theorem chk_sC_0 : checkSTree 2 4 sched_sC 24 48 0 8 48 0 false 0 0 cert_sC_0 = true := by decide +kernel
def cert_sC_1 : STree := SE (some (SM [SM [SM [SM [SM [SM [SL (LCD [167,207,10,67,83] 1128411664 4) (LCD [203,327,163,205,10,83] 1410609680 4),SL (LCD [167,207,10,67,83] 1128411664 4) (LCD [203,327,163,205,10,83] 1410609680 4)],SM [SL (LCD [67,204,10,167,83,130] 5517840 3) (LCD [10,202,83,327,163,204] 1347695120 4),SL (LCD [67,204,131,167,10,83] 877933072 4) (LCD [10,202,83,131,163,204] 1347695120 4)],SM [SL (LCD [131,202,10,205,67,167,83] 1683239440 4) (LCD [131,202,10,327,163] 1110716944 4),SL (LCD [202,167,10,205,67,83] 1410609680 4) (LCD [10,327,83,130,163,202] 353262383632 5)],SM [SL (LCD [10,167,83,130,67] 1075065360 4) (LCD [10,327,83,130,163] 78384476688 5),SL (LCD [131,167,10,67,83] 21178790064656 6) (LCD [10,327,83,131,163] 1075065360 4)],SM [SL (LCD [131,167,10,203,67,202] 1381249552 4) (LCD [202,327,10,203,83,131] 5517840 3),LCD [10,203,83,130,202] 22279106867728 6]],SM [SM [SL (SL (SL (LCD [10,131,66,167,83,43] 228257444368 5) (LCD [10,131,66,163,83,167] 1398026768 4)) (LCD [10,131,66,163,83,167] 1398026768 4)) (LCD [10,131,66,163,83,407,70] 1666462224 4),SL (SL (SL (LCD [10,167,43,66,83] 78384476688 5) (LCD [130,167,66,83,10,163] 91069100560 5)) (LCD [130,167,66,83,10,163] 91069100560 5)) (LCD [10,130,66,163,83,407,70] 1666462224 4)],SM [SL (LCD [10,203,66,202,83,167] 1398026768 4) (LCD [203,70,66,83,10,130,163,202] 1985229328 4),SL (LCD [10,131,66,202,83,167] 1398026768 4) (LCD [203,70,66,83,10,131,163,202] 1985229328 4)],SM [SL (LCD [167,207,10,131,66,83] 5517840 3) (LCD [10,131,66,163,83,203] 1398026768 4),SL (LCD [167,207,10,66,83] 1128411664 4) (LCD [10,130,66,163,83,203] 1398026768 4)],SM [SL (SL (SL (LCD [10,167,43,66,83,204] 353262383632 5) (LCD [130,167,66,83,163,204,10] 911487504 4)) (LCD [130,167,66,83,163,204,10] 911487504 4)) (LCD [204,70,10,130,83,202,66] 1179922960 4),SL (SL (SL (LCD [10,131,66,204,83,167,43] 911487504 4) (LCD [10,131,66,163,83,167,204] 1666462224 4)) (LCD [10,131,66,163,83,167,204] 1666462224 4)) (LCD [204,70,10,131,83,202,66] 1179922960 4)],SM [SL (LCD [202,167,10,131,66,83] 1410609680 4) (LCD [10,131,66,163,83,202] 1398026768 4),SL (LCD [202,167,10,205,66,83] 1410609680 4) (LCD [10,130,66,163,83,202] 357561545232 5)]]],SM [SM [LCD [162,38,10,203,34,83] 5517840 3,SM [LCD [162,38,34,83,10,131] 1410609680 4,SL (LCD [38,207,34,83,10,130] 341062160 4) (LCD [130,38,34,83,10,203,205] 1683239440 4)],LCD [162,38,34,83,10,204] 1410609680 4,SM [LCD [162,38,34,83,10,202,131] 1683239440 4,SL (SL (LCD [130,38,10,67,34,83] 5517840 3) (LCD [130,38,34,83,10,202,203] 1683239440 4)) (LCD [130,38,34,83,10,202,203] 1683239440 4)],SM [SL (SL (LCD [130,38,10,67,34,83] 5517840 3) (SL (LCD [130,38,10,67,34,83] 5517840 3) (STau (some (LD [SE none (some (LCD [14,70,10,202,66,163] 5517840 3)) (some (LCD [14,70,10,202,66,163,258] 1700016656 4)) none (some (LCD [14,70,10,202,66,163] 5517840 3)) (some (LCD [14,70,10,202,66,163,258] 1700016656 4))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,202,66,163] 5517840 3)) (some (LCD [14,70,10,202,66,163,258] 1700016656 4))] []))))) (SL (SL (STau (some (LD [SE none (some (LCD [70,807,10,202,66,163] 5517840 3)) (some (LCD [70,807,10,202,66,163] 5517840 3)) none (some (LCD [70,807,10,202,66,163] 5517840 3)) (some (LCD [70,807,10,202,66,163] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [70,807,10,202,66,163] 5517840 3)) (some (LCD [70,807,10,202,66,163] 5517840 3))] []))) (LCD [38,407,10,323,34,83] 5517840 3)) (LCD [38,407,10,323,34,83] 5517840 3)),LCD [162,38,34,83,10,131] 1410609680 4]],LCD [162,38,10,66,34,83] 5517840 3]],SM [LCD [38,46,10,34,163] 20903912157712 6,SM [SM [SM [SL (LCD [10,46,42,203,66,83] 5517840 3) (LCD [46,70,42,203,10,66] 5517840 3),LCD [10,131,203,46,42,66] 91542008336 5],SM [SL (LCD [10,205,42,46,66,83] 5517840 3) (LCD [46,70,10,131,42,66] 5517840 3),SL (LCD [10,205,42,46,66,83] 5517840 3) (LCD [46,70,10,205,42,66] 5517840 3)],SM [SL (LCD [10,46,66,83,42] 1075065360 4) (LCD [46,70,10,204,42,66] 5517840 3),SL (LCD [10,131,66,83,42,46] 1347695120 4) (LCD [46,70,10,131,42,66] 5517840 3)],SM [LCD [10,131,42,46,66,202,203] 87515476496 5,SL (LCD [10,203,42,46,66,83] 5517840 3) (LCD [46,70,10,203,42,66] 5517840 3)],SM [SL (LCD [10,46,66,83,42] 1075065360 4) (LCD [46,407,10,70,42,66] 5517840 3),SL (LCD [10,131,66,83,42,46] 1347695120 4) (LCD [46,407,10,131,42,66] 5517840 3)]],SM [SM [SL (LCD [131,46,10,202,42,67,203] 435205321232 5) (LCD [131,46,10,202,42,162,203] 434668450320 5),SL (LCD [10,203,42,130,67,46] 5517840 3) (LCD [162,46,42,130,202,10] 1158951440 4)],SM [SL (LCD [10,46,42,130,67] 1075065360 4) (SL (LCD [46,407,42,130,10,67] 5517840 3) (SL (LCD [46,407,42,130,10,67] 5517840 3) (STau (some (LD [SE none (some (LCD [46,807,14,206] 12816 2)) (some (LCD [46,807,14,206] 12816 2)) none (some (LCD [46,807,14,206] 12816 2)) (some (LCD [46,807,14,206] 12816 2))] [])) (some (LD [SE none none none none (some (LCD [46,807,14,206] 12816 2)) (some (LCD [46,807,14,206] 12816 2))] []))))),SL (LCD [131,46,10,67,42] 21114365555216 6) (SL (LCD [46,407,42,403,10,67] 5517840 3) (SL (LCD [46,407,42,403,10,67] 5517840 3) (STau (some (LD [SE none (some (LCD [46,807,14,206] 12816 2)) (some (LCD [46,807,14,206] 12816 2)) none (some (LCD [46,807,14,206] 12816 2)) (some (LCD [46,807,14,206] 12816 2))] [])) (some (LD [SE none none none none (some (LCD [46,807,14,206] 12816 2)) (some (LCD [46,807,14,206] 12816 2))] [])))))],SM [SL (LCD [131,46,10,67,42,203] 81911886352 5) (SL (LCD [131,46,162,42,203,10,67] 1698894352 4) (SL (LCD [131,46,162,42,203,10,67] 1698894352 4) (STau (some (LD [SE none (some (LCD [14,46,10,44,42,204] 5517840 3)) (some (LCD [14,46,10,44,403,204] 5517840 3)) none (some (LCD [14,46,10,44,42,204] 5517840 3)) (some (LCD [14,46,10,44,403,204] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,44,42,204] 5517840 3)) (some (LCD [14,46,10,44,403,204] 5517840 3))] []))))),SL (LCD [130,203,10,46,67] 1110716944 4) (SL (LCD [130,203,162,46,10,67,42] 1448358416 4) (SL (LCD [130,203,162,46,10,67,42] 1448358416 4) (STau (some (LD [SE none (some (LCD [14,46,10,44,42,204] 5517840 3)) (some (LCD [14,46,10,44,258,403] 5517840 3)) none (some (LCD [14,46,10,44,42,204] 5517840 3)) (some (LCD [14,46,10,44,258,403] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,44,42,204] 5517840 3)) (some (LCD [14,46,10,44,258,403] 5517840 3))] [])))))],SM [SL (LCD [10,205,42,130,67,46] 5517840 3) (LCD [10,205,203,46,42,130] 5517840 3),SL (LCD [10,205,131,46,42,67] 894710288 4) (SL (LCD [10,205,131,46,42,67,162] 1700016656 4) (LCD [46,407,10,205,42,131] 341062160 4))],SM [SL (LCD [131,46,10,67,42] 21114365555216 6) (SL (LCD [131,46,10,204,67,162,42] 1179922960 4) (LCD [131,46,10,204,162,42,202] 1695822352 4)),SL (LCD [10,46,42,130,67] 1075065360 4) (SL (LCD [162,46,42,130,67,10] 1158951440 4) (LCD [162,46,42,130,202,10,204] 1695822352 4))]]]],SM [LCD [10,44,42,46,163] 284276568592 5,LCD [10,44,34,38,42] 1110716944 4],SM [LCD [10,82,34,38,42,163] 341062160 4,SM [SM [SM [SL (SL (SL (LCD [10,82,131,135,42,67] 1079259664 4) (LCD [10,82,42,67,203,204,131] 71894837506576 6)) (LCD [42,327,10,82,131,203,67] 1179922960 4)) (LCD [42,327,10,82,131,203,162] 1683239440 4),SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,203,42,202,131] 374616592 4)) (some (LCD [14,46,10,203,42,202] 5517840 3)) none (some (LCD [14,46,10,203,202,12] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,203,202,12] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,46,10,203,42,202,131] 374616592 4)) (some (LCD [14,46,10,203,42,202] 5517840 3)) none (some (LCD [14,46,10,203,202,12] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,203,202,12] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3)) none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3)) none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] []))))) (LCD [42,327,10,82,130,323,162,204] 1985229328 4)],SM [SL (LCD [10,82,42,205,130,203,67] 911487504 4) (LCD [42,327,10,82,130,203,162] 1448358416 4),SL (LCD [10,82,42,205,131,203] 5517840 3) (LCD [42,327,10,82,131,203] 5517840 3)],SM [SL (SL (SL (LCD [10,82,131,135,42,67] 1079259664 4) (STau (some (LCD [10,82,131,135,42,67] 1079259664 4)) (some (LD [SE none none none none (some (LCD [14,46,10,204,202,259] 5517840 3)) (some (LCD [14,46,10,204,42,202] 5517840 3))] [])))) (LCD [42,327,10,82,131,323,67] 1179922960 4)) (LCD [42,327,10,82,131,323,162] 1683239440 4),SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,204,42,202,131] 374616592 4)) (some (LCD [14,46,10,204,42,202] 5517840 3)) none (some (LCD [14,46,10,204,202,12] 5517840 3)) (some (LCD [14,46,10,204,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,204,202,12] 5517840 3)) (some (LCD [14,46,10,204,42,202] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,46,10,204,42,202,131] 374616592 4)) (some (LCD [14,46,10,204,42,202] 5517840 3)) none (some (LCD [14,46,10,204,202,12] 5517840 3)) (some (LCD [14,46,10,204,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,204,202,12] 5517840 3)) (some (LCD [14,46,10,204,42,202] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3)) none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3)) none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3))] []))))) (SL (LCD [42,327,10,82,130,323,67,162] 1985229328 4) (SL (LCD [42,327,10,82,130,323,67,162] 1985229328 4) (STau (some (LD [SE none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3)) none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,202,322] 5517840 3)) (some (LCD [14,46,10,402,42,202] 5517840 3))] [])))))],SM [SL (LCD [10,82,42,67,203,130] 89349551174160 6) (LCD [42,327,10,82,130,202,162] 1448358416 4),SL (SL (LCD [67,207,82,42,203,10,131] 1698894352 4) (LCD [42,327,10,82,131,202] 5517840 3)) (LCD [42,327,10,82,131,202] 5517840 3)],SM [SL (LCD [10,82,42,207,131,205] 1079259664 4) (LCD [42,327,10,82,131,203,162] 1683239440 4),SL (LCD [10,82,42,207,67,205,130] 418227958288 5) (SL (LCD [42,327,10,82,130,203,67,162] 1985229328 4) (SL (LCD [42,327,10,82,130,203,67,162] 1985229328 4) (STau (some (LD [SE none (some (LCD [14,647,10,162,203,46] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3)) none (some (LCD [14,647,10,162,203,12] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,203,12] 5517840 3)) (some (LCD [14,46,10,403,42,258] 5517840 3))] [])))))]],SM [SM [LCD [10,82,42,66,131,203] 71826118029840 6,SL (SL (SL (STau (some (LD [SE none (some (LCD [46,407,10,14,42,130] 5517840 3)) (some (LCD [46,407,10,14,42,130] 5517840 3)) none (some (LCD [46,407,10,14,42,130] 5517840 3)) (some (LCD [46,407,10,14,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [46,407,10,14,42,130] 5517840 3)) (some (LCD [46,407,10,14,42,130] 5517840 3))] []))) (LCD [82,207,42,66,203,10,130] 1695822352 4)) (LCD [10,82,42,66,130,202,203] 358131970576 5)) (LCD [82,70,42,66,162,203,10,130] 1985229328 4)],SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,205,42,130,203] 374616592 4)) (some (LCD [14,407,10,162,42,130] 5517840 3)) none (some (LCD [14,46,10,205,42,130,203,12] 1985229328 4)) (some (LCD [14,407,10,162,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,205,42,130,203,12] 1985229328 4)) (some (LCD [14,407,10,162,42,130] 5517840 3))] []))) (LCD [10,82,42,66,205,207,130] 1616130576 4)) (LCD [10,82,42,66,205,207,130] 1616130576 4)) (LCD [82,70,42,66,10,130,162] 426851447312 5),SL (LCD [131,207,42,66,205,10,82] 1695822352 4) (LCD [82,70,42,66,10,131,162] 426851447312 5)],SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3)) none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3))] []))) (LCD [10,82,42,66,131,203,204] 426851447312 5)) (LCD [10,82,42,66,131,203,204] 426851447312 5)) (LCD [82,70,42,66,162,204,10,131] 1985229328 4),SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3)) none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3))] []))) (LCD [130,203,42,66,10,82,204] 426851447312 5)) (LCD [130,203,42,66,10,82,204] 426851447312 5)) (LCD [82,70,42,66,162,204,10,130] 1985229328 4)],SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,130,203,10,162] 72626704 4)) (some (LCD [14,46,42,130,10,162] 72626704 4)) none (some (LCD [14,46,130,203,10,12] 5517840 3)) (some (LCD [14,46,42,130,10,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,130,203,10,12] 5517840 3)) (some (LCD [14,46,42,130,10,12] 5517840 3))] []))) (LCD [66,205,10,82,130,42,203] 289461645840 5)) (LCD [42,407,10,82,203,66,205] 1695822352 4)) (LCD [70,407,10,130,66,162] 5517840 3),SL (LCD [66,205,10,82,131,203,42] 1448358416 4) (LCD [70,407,10,131,66,162] 5517840 3)],SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3)) none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3)) none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3)) none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [46,134,10,259,42,130] 5517840 3)) (some (LCD [46,134,10,259,42,130] 5517840 3)) none (some (LCD [46,134,10,259,42,130] 5517840 3)) (some (LCD [46,134,10,259,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [46,134,10,259,42,130] 5517840 3)) (some (LCD [46,134,10,259,42,130] 5517840 3))] []))))) (LCD [82,70,42,66,10,131,162] 426851447312 5),SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,204,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3)) none (some (LCD [14,46,10,204,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,204,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3)) none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3)) none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [46,134,10,258,42,130] 5517840 3)) (some (LCD [46,134,10,258,42,130] 5517840 3)) none (some (LCD [46,134,10,258,42,130] 5517840 3)) (some (LCD [46,134,10,258,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [46,134,10,258,42,130] 5517840 3)) (some (LCD [46,134,10,258,42,130] 5517840 3))] []))))) (LCD [82,70,42,66,10,130,162] 426851447312 5)]]]],SM [SM [SM [LCD [42,407,82,44,10,163,203] 232235741712 5,SM [SL (LCD [10,42,82,131,67,163] 223947797008 5) (LCD [10,42,82,131,163,46,44] 1448358416 4),SL (SL (SL (LCD [44,167,10,42,67,163,82] 1683239440 4) (STau (some (LCD [44,167,10,42,67,163,82] 1683239440 4)) (some (LD [SE none none none none (some (LCD [10,202,162,14,42,12,82,323] 1985229328 4)) (some (LCD [10,202,42,162,12,14,82,323] 1985229328 4))] [])))) (SL (STau (some (LD [SE none (some (LCD [10,202,162,14,42,204,82,323] 1985229328 4)) (some (LCD [10,202,42,162,131,204,82,323] 1985229328 4)) none (some (LCD [10,202,162,14,42,12,82,323] 1985229328 4)) (some (LCD [10,202,42,162,131,204,82,323] 1985229328 4))] [])) (some (LD [SE none none none none (some (LCD [10,202,162,14,42,12,82,323] 1985229328 4)) (some (LCD [10,202,42,162,131,204,82,323] 1985229328 4))] []))) (STau (some (LD [SE none (some (LCD [14,86,10,82,42,162,204] 1683239440 4)) (some (LCD [14,166,10,82,42,162] 5517840 3)) none (some (LCD [14,86,10,82,42,12] 5517840 3)) (some (LCD [14,166,10,82,42,162] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,86,10,82,42,12] 5517840 3)) (some (LCD [14,166,10,82,42,162] 5517840 3))] []))))) (LCD [10,42,82,44,163,46] 357863535120 5)],SM [SL (SL (SL (LCD [44,167,10,42,67,163,82] 1683239440 4) (STau (some (LCD [44,167,10,42,67,163,82] 1683239440 4)) (some (LD [SE none none none none (some (LCD [162,14,10,82,131,203,42,12] 1985229328 4)) (some (LCD [203,14,42,162,131,205] 5517840 3))] [])))) (LCD [67,202,10,42,82,44] 5517840 3)) (LCD [202,46,10,42,82,44] 5517840 3),SL (LCD [10,42,82,131,67,163] 223947797008 5) (LCD [202,46,10,42,82,131] 5517840 3)],SM [SL (LCD [10,42,67,205,82,131] 1381249552 4) (LCD [203,46,10,42,163,205,82,131] 1985229328 4),SL (SL (SL (LCD [44,167,10,42,67,205] 5517840 3) (STau (some (LCD [44,167,10,42,67,205] 5517840 3)) (some (LD [SE none none none none (some (LCD [162,14,10,82,131,203,42,403] 1985229328 4)) (some (LCD [323,14,42,162,131,203,403] 1649685008 4))] [])))) (LCD [10,42,67,205,82,44,203] 1649685008 4)) (LCD [203,46,10,42,163,205,82,44] 1985229328 4)],SM [SL (LCD [10,42,82,44,67,163,203] 1683239440 4) (LCD [10,42,82,44,163,46] 357863535120 5),SL (LCD [10,42,82,131,67,163,203] 1683239440 4) (LCD [10,42,82,131,163,46,44] 1448358416 4)]],SM [LCD [10,42,66,205,82,163,44] 224987984400 5,SM [SL (LCD [10,42,82,44,66,131,203] 421784728080 5) (LCD [10,42,66,46,82,44] 877933072 4),SL (LCD [10,42,82,44,66,163,203] 421784728080 5) (LCD [10,42,66,46,82,44] 877933072 4)],LCD [42,407,66,203,10,82] 357839376 4,SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4)) none (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] [])) (some (LD [SE none none none none (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] []))) (STau (some (LD [SE none (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4)) none (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] [])) (some (LD [SE none none none none (some (LCD [10,202,162,14,42,130,82] 1448358416 4)) (some (LCD [10,202,42,130,82,259,162,14] 1985229328 4))] [])))) (SL (STau (some (LD [SE none (some (LCD [10,202,162,14,42,130,82] 1448358416 4)) (some (LCD [10,202,42,130,82,259,162,204] 1985229328 4)) none (some (LCD [10,202,162,14,42,130,82] 1448358416 4)) (some (LCD [10,202,42,130,82,259,162,204] 1985229328 4))] [])) (some (LD [SE none none none none (some (LCD [10,202,162,14,42,130,82] 1448358416 4)) (some (LCD [10,202,42,130,82,259,162,204] 1985229328 4))] []))) (STau (some (LD [SE none (some (LCD [14,86,10,82,42,130] 5517840 3)) (some (LCD [14,134,10,82,42,130] 5517840 3)) none (some (LCD [14,86,10,82,42,130] 5517840 3)) (some (LCD [14,134,10,82,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,86,10,82,42,130] 5517840 3)) (some (LCD [14,134,10,82,42,130] 5517840 3))] []))))) (LCD [10,42,66,46,82,44] 877933072 4),SL (SL (SL (STau (some (LD [SE none (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4)) none (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] [])) (some (LD [SE none none none none (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] []))) (STau (some (LD [SE none (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4)) none (some (LCD [10,202,42,327,82,130,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] [])) (some (LD [SE none none none none (some (LCD [10,202,162,14,42,130,82] 1448358416 4)) (some (LCD [10,202,42,130,82,258,162,14] 1985229328 4))] [])))) (SL (STau (some (LD [SE none (some (LCD [10,202,162,14,42,130,82] 1448358416 4)) (some (LCD [10,202,42,130,82,258,162,204] 1985229328 4)) none (some (LCD [10,202,162,14,42,130,82] 1448358416 4)) (some (LCD [10,202,42,130,82,258,162,204] 1985229328 4))] [])) (some (LD [SE none none none none (some (LCD [10,202,162,14,42,130,82] 1448358416 4)) (some (LCD [10,202,42,130,82,258,162,204] 1985229328 4))] []))) (STau (some (LD [SE none (some (LCD [14,86,10,82,42,130] 5517840 3)) (some (LCD [14,134,10,82,42,130] 5517840 3)) none (some (LCD [14,86,10,82,42,130] 5517840 3)) (some (LCD [14,134,10,82,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,86,10,82,42,130] 5517840 3)) (some (LCD [14,134,10,82,42,130] 5517840 3))] []))))) (LCD [10,42,66,46,82,44] 877933072 4)],SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4)) none (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] [])) (some (LD [SE none none none none (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] []))) (STau (some (LD [SE none (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4)) none (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] [])) (some (LD [SE none none none none (some (LCD [162,14,10,82,130,203,42] 1179922960 4)) (some (LCD [203,14,42,130,10,82,162] 374616592 4))] [])))) (LCD [10,42,66,202,82,44] 877933072 4)) (LCD [202,46,10,42,82,44] 5517840 3),SL (SL (SL (STau (some (LD [SE none (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4)) none (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] [])) (some (LD [SE none none none none (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] []))) (STau (some (LD [SE none (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4)) none (some (LCD [42,327,10,82,130,203,162,14] 1985229328 4)) (some (LCD [14,327,10,82,42,130,162] 106181136 4))] [])) (some (LD [SE none none none none (some (LCD [162,14,10,82,130,203,42] 1179922960 4)) (some (LCD [203,14,42,130,10,82,162] 374616592 4))] [])))) (LCD [10,42,66,202,82,44] 877933072 4)) (LCD [202,46,10,42,82,44] 5517840 3)]]],SM [SM [SM [LCD [38,327,34,82,10,131] 5517840 3,SL (SL (LCD [38,327,10,67,34,82] 5517840 3) (SL (LCD [38,327,10,67,34,82] 5517840 3) (STau (some (LD [SE none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,647,14,166] 12816 2)) none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,647,14,166] 12816 2))] [])) (some (LD [SE none none none none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,647,14,166] 12816 2))] []))))) (LCD [38,327,10,46,34,82] 5517840 3)],SM [SL (SL (LCD [38,327,10,67,34,82] 5517840 3) (SL (LCD [38,327,10,67,34,82] 5517840 3) (STau (some (LD [SE none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,407,14,166] 12816 2)) none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,407,14,166] 12816 2))] [])) (some (LD [SE none none none none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,407,14,166] 12816 2))] []))))) (LCD [38,327,10,46,34,82] 5517840 3),LCD [38,327,34,82,10,131] 5517840 3],SM [LCD [38,327,34,82,10,131] 5517840 3,SL (SL (LCD [38,327,10,67,34,82] 5517840 3) (SL (LCD [38,327,10,67,34,82] 5517840 3) (STau (some (LD [SE none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,647,14,166] 12816 2)) none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,647,14,166] 12816 2))] [])) (some (LD [SE none none none none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,647,14,166] 12816 2))] []))))) (LCD [38,327,10,46,34,82] 5517840 3)],LCD [38,327,10,203,34,82] 5517840 3,SM [LCD [38,327,34,82,10,131] 5517840 3,SL (SL (LCD [38,327,10,67,34,82] 5517840 3) (SL (LCD [38,327,10,67,34,82] 5517840 3) (STau (some (LD [SE none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,647,14,166] 12816 2)) none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,647,14,166] 12816 2))] [])) (some (LD [SE none none none none (some (LCD [70,647,14,86] 12816 2)) (some (LCD [70,647,14,166] 12816 2))] []))))) (LCD [38,327,10,46,34,82] 5517840 3)]],LCD [42,38,34,82,44,10,66] 1695822352 4]]],SM [SM [SM [SM [LCD [83,22,163,205,18,10] 1158951440 4,SM [SL (LCD [83,22,67,163,18,10] 1158951440 4) (LCD [83,22,18,202,163,204] 1381249552 4),SL (LCD [83,22,67,163,18,10] 1158951440 4) (LCD [83,22,18,202,163,204] 1381249552 4)],SM [SL (LCD [83,22,18,205,67,163] 5517840 3) (LCD [83,22,18,327,163] 1110716944 4),SL (LCD [83,22,18,205,67,163] 5517840 3) (LCD [83,22,18,327,163] 1110716944 4)],SM [SL (LCD [83,22,67,163,18,10] 1158951440 4) (LCD [83,22,18,403,163,327] 5517840 3),SL (LCD [83,22,67,163,18,10] 1158951440 4) (LCD [83,22,18,403,163,327] 5517840 3)],SM [LCD [83,22,18,203,10,131,163] 233577918992 5,LCD [83,22,18,203,10,130,163] 233577918992 5]],SM [SM [SL (SL (LCD [22,167,18,131,10,66,163] 374616592 4) (SL (STau (some (LD [SE none (some (LCD [14,38,10,204,259,323] 5517840 3)) (some (LCD [14,46,10,163,34,130] 5517840 3)) none (some (LCD [14,38,10,204,259,323] 5517840 3)) (some (LCD [14,46,10,163,34,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,204,259,323] 5517840 3)) (some (LCD [14,46,10,163,34,130] 5517840 3))] []))) (LCD [66,22,18,131,10,83,163,407] 1985229328 4))) (LCD [66,22,18,131,10,83,163,407] 1985229328 4),SL (SL (LCD [22,167,10,18,163,66] 87279481360 5) (SL (STau (some (LD [SE none (some (LCD [14,38,10,204,258,323] 5517840 3)) (some (LCD [14,46,10,163,34,130] 5517840 3)) none (some (LCD [14,38,10,204,258,323] 5517840 3)) (some (LCD [14,46,10,163,34,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,204,258,323] 5517840 3)) (some (LCD [14,46,10,163,34,130] 5517840 3))] []))) (LCD [66,22,18,130,10,83,163,407] 1985229328 4))) (LCD [66,22,130,403,10,18,163,407] 1985229328 4)],SM [SL (SL (LCD [22,167,18,203,10,66,163] 374616592 4) (LCD [66,22,10,203,18,130,163,202] 1985229328 4)) (LCD [66,22,10,203,18,130,163,202] 1985229328 4),SL (SL (LCD [22,167,18,131,10,66,163] 374616592 4) (LCD [66,22,10,203,18,131,163,202] 1985229328 4)) (LCD [66,22,10,203,18,131,163,202] 1985229328 4)],LCD [66,22,83,163,205,10,18] 1698894352 4,SM [SL (SL (LCD [22,167,10,18,163,66] 87279481360 5) (LCD [66,22,18,130,10,83,204] 1683239440 4)) (LCD [66,22,18,130,10,83,204] 1683239440 4),SL (SL (LCD [22,167,18,131,10,66,163] 374616592 4) (LCD [66,22,18,131,10,83,204] 1683239440 4)) (LCD [66,22,18,131,10,83,204] 1683239440 4)],LCD [66,22,10,202,18,83,163] 1683239440 4]],SM [SM [SM [SL (SL (LCD [22,207,10,34,18,203] 5517840 3) (LCD [83,22,18,203,130,10,34] 1695822352 4)) (LCD [83,22,18,203,130,323,10,34] 1985229328 4),SL (SL (LCD [22,207,10,34,18,131] 5517840 3) (LCD [83,22,18,131,10,34,162,203] 1985229328 4)) (LCD [83,22,18,131,10,34,162,203] 1985229328 4)],SM [SL (LCD [83,22,18,131,10,34,205,207] 1985229328 4) (LCD [83,22,18,131,10,34,162,323] 1985229328 4),SL (LCD [83,22,18,207,205] 1110716944 4) (LCD [83,22,18,323,130,205] 1112814096 4)],SM [SL (SL (SL (LCD [83,22,18,67,10,34] 81911886352 5) (LCD [83,22,130,204,18,10] 1158951440 4)) (LCD [83,22,130,204,18,10] 1158951440 4)) (LCD [83,22,18,202,130,204] 5517840 3),SL (SL (SL (LCD [83,22,18,67,10,34,131] 83254063632 5) (LCD [83,22,18,131,10,34,162,204] 1985229328 4)) (LCD [83,22,18,131,10,34,162,204] 1985229328 4)) (LCD [83,22,18,131,10,34,162,202] 1985229328 4)],SM [SL (LCD [83,22,18,131,10,34,203,205] 1985229328 4) (LCD [83,22,18,131,10,34,162,203] 1985229328 4),SL (LCD [83,22,18,205,10,34,203] 233577918992 5) (LCD [83,22,18,323,130,203] 5517840 3)],SM [SL (SL (SL (LCD [83,22,18,67,10,34] 81911886352 5) (LCD [83,22,18,130,10,34] 81911886352 5)) (LCD [83,22,18,130,10,34] 81911886352 5)) (LCD [83,22,130,407,18,323] 5517840 3),SL (SL (SL (LCD [83,22,18,67,10,34,131] 83254063632 5) (LCD [83,22,18,131,10,34,162] 374616592 4)) (LCD [83,22,18,131,10,34,162] 374616592 4)) (LCD [83,22,162,407,18,323] 5517840 3)]],LCD [83,22,18,66,10,34] 81911886352 5]],LCD [10,42,18,22,44] 1110716944 4,SM [SM [SM [SM [LCD [66,22,10,163,18,131] 5517840 3,SL (LCD [18,327,66,22,10,163] 5517840 3) (LCD [22,407,18,130,10,163,66] 1448358416 4)],SM [SL (LCD [18,327,66,22,10,163] 5517840 3) (LCD [66,22,10,163,18,130] 1112814096 4),LCD [66,22,10,163,18,131] 5517840 3],LCD [66,22,10,163,18,202] 5517840 3,SM [SL (LCD [18,207,66,22,10,163] 5517840 3) (LCD [66,22,10,163,18,130] 1112814096 4),LCD [66,22,10,163,18,131] 5517840 3],LCD [66,22,10,163,18,204] 1112814096 4],SM [SM [SL (LCD [18,207,82,22,10,130] 5517840 3) (SL (LCD [18,207,82,22,10,130] 5517840 3) (LCD [22,86,10,130,18,82] 341062160 4)),SL (LCD [18,207,82,22,10,131] 5517840 3) (SL (LCD [18,207,82,22,10,131] 5517840 3) (LCD [22,86,10,131,18,82] 341062160 4))],LCD [82,22,10,163,18,204] 1112814096 4,SM [SL (LCD [82,22,10,130,18,163,67] 1683239440 4) (LCD [22,407,18,203,130,163] 5517840 3),SL (LCD [82,22,10,131,18,67] 1410609680 4) (LCD [22,407,18,203,10,131,82] 1448358416 4)],SM [SL (LCD [82,22,10,131,18,67] 1410609680 4) (SL (SL (LCD [82,22,10,131,18,67] 1410609680 4) (STau (some (LD [SE none (some (LCD [14,38,10,202,204,166] 5517840 3)) (some (LCD [14,166,10,259,34,162] 5517840 3)) none (some (LCD [14,38,10,202,204,166] 5517840 3)) (some (LCD [14,166,10,259,34,162] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,202,204,166] 5517840 3)) (some (LCD [14,166,10,259,34,162] 5517840 3))] [])))) (LCD [22,86,10,131,18,82] 341062160 4)),SL (LCD [82,22,10,130,18,163,67] 1683239440 4) (SL (SL (LCD [82,22,10,130,18,163,67] 1683239440 4) (STau (some (LD [SE none (some (LCD [14,38,10,202,204,166] 5517840 3)) (some (LCD [14,166,10,323,34,162] 5517840 3)) none (some (LCD [14,38,10,202,204,166] 5517840 3)) (some (LCD [14,166,10,323,34,162] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,202,204,166] 5517840 3)) (some (LCD [14,166,10,323,34,162] 5517840 3))] [])))) (LCD [22,86,10,130,18,82] 341062160 4))],LCD [82,22,10,163,18,202] 5517840 3]],SM [LCD [82,22,10,34,18,66] 877933072 4,SM [LCD [82,22,10,34,18,202] 1112814096 4,SM [SL (LCD [18,207,82,22,10,34] 5517840 3) (LCD [82,22,10,34,18,162,130] 1683239440 4),LCD [82,22,10,34,18,131] 1410609680 4],LCD [82,22,10,34,18,204] 5517840 3,SM [SL (SL (SL (LCD [34,205,82,22,18,43] 5517840 3) (LCD [18,203,34,205,82,130] 5517840 3)) (LCD [18,203,34,205,82,130] 5517840 3)) (LCD [22,407,18,203,34,130] 5517840 3),LCD [82,22,10,34,18,131] 1410609680 4],SM [LCD [82,22,10,34,18,131] 1410609680 4,SL (SL (SL (LCD [82,22,10,34,18,43] 5517840 3) (LCD [82,22,10,34,18,130] 1410609680 4)) (LCD [82,22,10,34,18,130] 1410609680 4)) (LCD [82,22,10,34,18,162,130] 1683239440 4)]]]],LCD [10,22,18,82,42] 78384476688 5,LCD [22,46,10,82,18,42] 5517840 3]])) (some (SM [SM [SM [SM [SM [SM [SL (LCD [14,207,10,167,67,83] 5517840 3) (LCD [203,327,10,14,163,205] 5517840 3),SL (LCD [14,207,10,167,67,83] 5517840 3) (LCD [203,327,10,14,163,205] 5517840 3)],SM [SL (LCD [67,204,10,14,83,130] 5517840 3) (LCD [10,202,83,327,163,204] 1347695120 4),SL (LCD [67,204,131,167,10,14] 5517840 3) (LCD [10,202,83,131,163,204] 1347695120 4)],SM [SL (LCD [131,202,10,205,67,167,83] 1683239440 4) (LCD [131,202,10,14,163,327] 5517840 3),SL (LCD [202,167,10,205,67,83] 1410609680 4) (LCD [10,14,83,130,163,327,202] 1649685008 4)],SM [SL (LCD [10,14,67,167,83,130] 5517840 3) (LCD [10,14,83,130,163,327] 1381249552 4),SL (LCD [131,167,10,14,67,83] 1410609680 4) (LCD [10,14,83,131,163,327] 5517840 3)],SM [SL (LCD [131,167,10,203,67,202] 1381249552 4) (LCD [202,327,10,203,83,131] 5517840 3),LCD [10,203,83,130,202] 22279106867728 6]],SM [SM [SL (SL (SL (LCD [43,14,10,167,83,131,66] 1179922960 4) (LCD [131,14,66,83,10,167,163] 1448358416 4)) (LCD [131,14,66,83,10,167,163] 1448358416 4)) (LCD [14,70,10,407,66,83] 5517840 3),SL (SL (SL (LCD [43,14,10,167,83] 1110716944 4) (LCD [130,167,66,83,10,14,163] 374616592 4)) (LCD [130,167,66,83,10,14,163] 374616592 4)) (LCD [14,70,10,130,66,83] 5517840 3)],SM [SL (LCD [10,203,66,202,83,167] 1398026768 4) (LCD [14,70,10,130,66,83] 5517840 3),SL (LCD [131,14,66,83,10,203,202,167] 1985229328 4) (LCD [14,70,66,163,10,83] 5517840 3)],SM [SL (LCD [14,207,10,167,66,83] 5517840 3) (LCD [14,70,66,163,10,83] 5517840 3),SL (LCD [14,207,10,167,66,83] 5517840 3) (LCD [14,70,10,130,66,83] 5517840 3)],SM [SL (SL (SL (LCD [43,14,10,167,83] 1110716944 4) (LCD [130,167,66,83,10,14,163,204] 1985229328 4)) (LCD [130,167,66,83,10,14,163,204] 1985229328 4)) (LCD [14,70,10,130,66,83] 5517840 3),SL (SL (SL (LCD [43,14,10,167,83,131,66] 1179922960 4) (LCD [131,14,66,83,10,167,163,204] 1985229328 4)) (LCD [131,14,66,83,10,167,163,204] 1985229328 4)) (LCD [14,70,10,202,66,83] 5517840 3)],SM [LCD [131,14,66,83,10,202] 91069100560 5,SL (LCD [202,167,10,205,66,83] 1410609680 4) (LCD [14,70,10,130,66,83] 5517840 3)]]],LCD [14,38,10,83,162,34] 227668144656 5],SM [LCD [14,38,10,46,34] 822358544 4,SM [SM [LCD [14,46,10,66,42,203] 357839376 4,SM [SL (LCD [14,46,10,205,66,83] 5517840 3) (LCD [14,46,10,205,66,323] 5517840 3),SL (LCD [14,46,10,205,66,83] 5517840 3) (LCD [14,46,10,205,66,323] 5517840 3)],SM [SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [14,46,10,204,66,323] 5517840 3),SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [14,46,10,204,66,323] 5517840 3)],LCD [14,46,10,203,66,202] 5517840 3,SM [SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [46,407,14,70] 12816 2),SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [46,407,14,70] 12816 2)]],SM [LCD [14,46,10,203,42,202] 357839376 4,SM [SL (LCD [14,46,10,67,130] 1128411664 4) (LCD [46,407,10,14,42,130] 5517840 3),LCD [14,46,10,42,131] 85950857744 5],LCD [14,46,10,42,203] 87024599568 5,SM [SL (LCD [14,46,10,205,67,130] 5517840 3) (LCD [14,46,10,205,42,130,203] 374616592 4),LCD [14,46,10,205,42,131] 352596496 4],SM [LCD [14,46,10,42,131] 85950857744 5,SL (LCD [14,46,10,67,130] 1128411664 4) (SL (LCD [14,46,10,204,67,130] 5517840 3) (LCD [14,46,10,204,130,202] 5517840 3))]]]],SM [LCD [14,46,10,44,42,163] 5517840 3,LCD [14,38,10,44,34,42] 357839376 4],SM [LCD [14,38,10,82,42,163] 5517840 3,SM [SM [SM [SL (LCD [10,82,42,14,67,131,203] 1700016656 4) (LCD [42,327,10,82,131,203,162] 1683239440 4),SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,203,42,202,131] 374616592 4)) (some (LCD [14,46,10,203,42,202] 5517840 3)) none (some (LCD [14,46,10,203,202,12] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,203,202,12] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,46,10,203,42,202,131] 374616592 4)) (some (LCD [14,46,10,203,42,202] 5517840 3)) none (some (LCD [14,46,10,203,202,12] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,203,202,12] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3)) none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3)) none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,203,42,202] 5517840 3))] []))))) (LCD [42,327,10,82,130,323,162,204] 1985229328 4)],SM [LCD [203,14,10,82,42,130] 1410609680 4,SL (LCD [203,14,10,82,42,205] 5517840 3) (LCD [42,327,203,14,10,82] 5517840 3)],SM [SL (SL (SL (LCD [14,135,10,82,42,67] 5517840 3) (STau (some (LCD [14,135,10,82,42,67] 5517840 3)) (some (LD [SE none none none none (some (LCD [14,46,10,204,202,259] 5517840 3)) (some (LCD [14,46,10,204,42,202] 5517840 3))] [])))) (LCD [42,327,10,82,131,323,67] 1179922960 4)) (LCD [42,327,10,82,131,323,162] 1683239440 4),SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,204,42,202,131] 374616592 4)) (some (LCD [14,46,10,204,42,202] 5517840 3)) none (some (LCD [14,46,10,204,202,12] 5517840 3)) (some (LCD [14,46,10,204,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,204,202,12] 5517840 3)) (some (LCD [14,46,10,204,42,202] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,46,10,204,42,202,131] 374616592 4)) (some (LCD [14,46,10,204,42,202] 5517840 3)) none (some (LCD [14,46,10,204,202,12] 5517840 3)) (some (LCD [14,46,10,204,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,204,202,12] 5517840 3)) (some (LCD [14,46,10,204,42,202] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3)) none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3)) none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,647,10,162,131,46] 5517840 3)) (some (LCD [14,46,10,643,42,202] 5517840 3))] []))))) (LCD [42,327,10,82,130,323,162,14] 1985229328 4)],SM [SL (LCD [10,82,42,14,67,203,130] 911487504 4) (LCD [42,327,10,82,130,202,162] 1448358416 4),SL (SL (LCD [14,207,42,203,10,131] 5517840 3) (LCD [42,327,10,82,131,202] 5517840 3)) (LCD [42,327,10,82,131,202] 5517840 3)],SM [LCD [10,82,42,14,131,205] 1079259664 4,SL (LCD [14,207,10,82,42,67] 5517840 3) (LCD [42,327,10,82,130,203,162,14] 1985229328 4)]],SM [SM [LCD [131,14,42,66,10,82,203] 426851447312 5,SL (SL (LCD [14,207,42,66,10,82] 72626704 4) (LCD [10,82,42,66,130,202,203] 358131970576 5)) (LCD [14,70,10,130,42,66] 5517840 3)],SM [SL (LCD [14,207,10,82,42,66] 5517840 3) (LCD [14,70,10,130,42,66] 5517840 3),SL (LCD [14,207,10,82,42,66] 5517840 3) (LCD [14,70,10,203,42,66] 5517840 3)],SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3)) none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3))] []))) (LCD [131,14,42,66,10,82,204] 426851447312 5)) (LCD [131,14,42,66,10,82,204] 426851447312 5)) (LCD [14,70,10,203,42,66] 5517840 3),SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3)) none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,203,130,202] 5517840 3)) (some (LCD [14,46,10,203,42,130] 5517840 3))] []))) (LCD [130,203,42,66,10,82,204] 426851447312 5)) (LCD [130,203,42,66,10,82,204] 426851447312 5)) (LCD [14,70,10,130,42,66] 5517840 3)],LCD [203,14,10,82,42,66] 5517840 3,SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3)) none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3)) none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3)) none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,259,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [46,134,10,259,42,130] 5517840 3)) (some (LCD [46,134,10,259,42,130] 5517840 3)) none (some (LCD [46,134,10,259,42,130] 5517840 3)) (some (LCD [46,134,10,259,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [46,134,10,259,42,130] 5517840 3)) (some (LCD [46,134,10,259,42,130] 5517840 3))] []))))) (LCD [14,70,42,66,10,82,131] 1683239440 4),SL (SL (SL (STau (some (LD [SE none (some (LCD [14,46,10,204,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3)) none (some (LCD [14,46,10,204,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,204,130,202] 5517840 3)) (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3)) none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3)) none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,46,10,258,130,202] 5517840 3)) (some (LCD [14,46,10,258,42,130] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [46,134,10,258,42,130] 5517840 3)) (some (LCD [46,134,10,258,42,130] 5517840 3)) none (some (LCD [46,134,10,258,42,130] 5517840 3)) (some (LCD [46,134,10,258,42,130] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [46,134,10,258,42,130] 5517840 3)) (some (LCD [46,134,10,258,42,130] 5517840 3))] []))))) (LCD [14,70,10,130,42,66] 5517840 3)]]]],LCD [10,42,82,44,14] 73951841628688 6],SM [SM [SM [SM [LCD [163,14,10,83,18,205] 1410609680 4,SM [SL (LCD [130,14,163,10,83,18,67] 1698894352 4) (LCD [14,327,10,83,18,204] 5517840 3),SL (LCD [163,14,10,83,18,131,67] 1683239440 4) (LCD [14,327,10,83,18,204] 5517840 3)],SM [SL (LCD [131,202,163,14,18,205] 5517840 3) (LCD [14,327,10,83,18,163] 341062160 4),SL (LCD [130,14,18,205,67,163,10] 1179922960 4) (LCD [14,327,10,83,18,163] 341062160 4)],SM [SL (LCD [130,14,163,10,83,18,67] 1698894352 4) (LCD [14,327,10,83,18,403] 5517840 3),SL (LCD [163,14,10,83,18,131,67] 1683239440 4) (LCD [14,327,10,83,18,403] 5517840 3)],LCD [163,14,10,83,18,203] 877933072 4],LCD [163,14,10,83,18,66] 1410609680 4],LCD [14,38,10,34,18] 335819280 4],LCD [10,42,18,14,44] 1110716944 4,LCD [10,14,18,82] 55182277939728 6,LCD [14,46,18,82,10,42] 341062160 4,LCD [14,46,10,44,18,42] 5517840 3]])) none none none none
theorem chk_sC_1 : checkSTree 2 4 sched_sC 24 48 8 16 48 0 false 0 0 cert_sC_1 = true := by decide +kernel
def cert_sC_2 : STree := SE none (some (SM [SM [SM [SM [SM [SM [SL (LCD [14,207,10,167,67,83] 5517840 3) (LCD [203,327,10,14,163,205] 5517840 3),SL (LCD [14,207,10,167,67,83] 5517840 3) (LCD [203,327,10,14,163,205] 5517840 3)],SM [SL (LCD [67,204,10,14,83,130] 5517840 3) (LCD [10,202,83,327,163,204] 1347695120 4),SL (LCD [67,204,131,167,10,14] 5517840 3) (LCD [10,202,83,131,163,204] 1347695120 4)],SM [SL (LCD [131,202,10,205,67,167,83] 1683239440 4) (LCD [131,202,10,14,163,327] 5517840 3),SL (LCD [202,167,10,205,67,83] 1410609680 4) (LCD [10,14,83,130,163,327,202] 1649685008 4)],SM [SL (LCD [10,14,67,167,83,130] 5517840 3) (LCD [10,14,83,130,163,327] 1381249552 4),SL (LCD [131,167,10,14,67,83] 1410609680 4) (LCD [10,14,83,131,163,327] 5517840 3)],SM [SL (LCD [131,167,10,203,67,202] 1381249552 4) (LCD [202,327,10,203,83,131] 5517840 3),LCD [10,203,83,130,202] 22279106867728 6]],SM [SM [SL (SL (SL (STau (some (LCD [43,14,10,167,83,131,66] 1179922960 4)) (some (LD [SE none none none none none (some (LCD [259,14,130,163,10,202,12,204] 1985229328 4))] []))) (LCD [131,14,66,83,10,167,163] 1448358416 4)) (LCD [131,14,66,83,10,167,163] 1448358416 4)) (LCD [131,14,66,83,10,407,163] 1448358416 4),SL (SL (SL (STau (some (LCD [43,14,10,167,83] 1110716944 4)) (some (LD [SE none none none none none (some (LCD [10,202,12,204,130,163,14] 87515476496 5))] []))) (LCD [130,167,66,83,10,14,163] 374616592 4)) (LCD [130,167,66,83,10,14,163] 374616592 4)) (LCD [10,130,66,163,83,407] 1398026768 4)],SM [SL (LCD [10,203,66,202,83,167] 1398026768 4) (LCD [10,130,66,163,83,203,202] 426314576400 5),SL (LCD [131,14,66,83,10,203,202,167] 1985229328 4) (LCD [131,14,66,83,10,203,163,202] 1985229328 4)],SM [SL (LCD [14,207,10,167,66,83] 5517840 3) (LCD [131,14,66,83,163,205,10] 911487504 4),SL (LCD [14,207,10,167,66,83] 5517840 3) (LCD [10,130,66,163,83,203] 1398026768 4)],SM [SL (SL (SL (STau (some (LCD [43,14,10,167,83] 1110716944 4)) (some (LD [SE none none none none none (some (LCD [10,14,130,202,163,327,12] 374616592 4))] []))) (LCD [130,167,66,83,10,14,163,204] 1985229328 4)) (LCD [130,167,66,83,10,14,163,204] 1985229328 4)) (LCD [10,130,66,163,83,202,204] 426314576400 5),SL (SL (SL (STau (some (LCD [43,14,10,167,83,131,66] 1179922960 4)) (some (LD [SE none none none none none (some (LCD [259,14,130,163,10,327,12] 374616592 4))] []))) (LCD [131,14,66,83,10,167,163,204] 1985229328 4)) (LCD [131,14,66,83,10,167,163,204] 1985229328 4)) (LCD [131,14,66,83,10,202,163,204] 1985229328 4)],SM [LCD [131,14,66,83,10,202] 91069100560 5,SL (LCD [202,167,10,205,66,83] 1410609680 4) (LCD [10,130,66,163,202,14,83] 1616130576 4)]]],SM [SM [LCD [34,14,10,203,162,83] 224500265488 5,SM [SL (LCD [14,207,131,162,10,83] 5517840 3) (LCD [14,38,131,205,10,83] 5517840 3),SL (LCD [14,207,10,83,130] 1128411664 4) (LCD [14,38,10,83,205] 1128411664 4)],LCD [34,14,162,204,10,83] 1410609680 4,SM [SL (LCD [34,14,10,131,83,202,162,205] 1985229328 4) (LCD [14,38,83,202,10,131] 5517840 3),SL (LCD [34,14,10,205,83,130] 229043745296 5) (LCD [14,38,83,202,10,203] 5517840 3)],SM [SL (SL (LCD [34,14,10,67,130,83] 297481155088 5) (LCD [14,38,10,83,130,34] 227668144656 5)) (LCD [38,407,10,14,34,83] 5517840 3),SL (SL (LCD [34,14,10,67,131,162] 1398026768 4) (LCD [14,38,10,83,131] 1128411664 4)) (LCD [38,407,10,14,34,83] 5517840 3)]],LCD [34,14,10,66,162,83] 297481155088 5]],SM [SM [SM [SM [SL (LCD [14,46,10,163,83,131] 5517840 3) (LCD [46,327,14,38] 12816 2),SL (LCD [14,46,10,163,83,130] 5517840 3) (LCD [46,327,14,38] 12816 2)],SM [SL (LCD [14,46,10,163,83,130] 5517840 3) (LCD [46,327,14,38] 12816 2),SL (LCD [14,46,10,163,83,131] 5517840 3) (LCD [46,327,14,38] 12816 2)],LCD [14,46,10,163,34,202] 357839376 4,SM [SL (LCD [14,46,10,163,83,130] 5517840 3) (LCD [46,327,14,38] 12816 2),SL (LCD [14,46,10,163,83,131] 5517840 3) (LCD [46,327,14,38] 12816 2)],LCD [14,46,10,163,34,203] 357839376 4],SM [SM [SL (LCD [14,46,10,66,83,131] 5517840 3) (LCD [46,407,14,38] 12816 2),SL (LCD [14,46,10,66,34,83] 357839376 4) (LCD [46,407,14,38] 12816 2)],LCD [14,46,10,66,34,203] 357839376 4,SM [SL (LCD [14,46,10,66,83,131] 5517840 3) (LCD [14,38,10,66,203,46] 5517840 3),SL (LCD [14,46,10,66,34,83] 357839376 4) (LCD [14,38,10,66,203,46] 5517840 3)],SM [SL (LCD [14,46,10,66,34,83] 357839376 4) (LCD [14,38,10,66,34,130] 357839376 4),SL (LCD [14,46,10,66,83,131] 5517840 3) (LCD [14,38,10,66,34,131] 357839376 4)],LCD [14,46,10,66,34,202] 357839376 4]],SM [SM [LCD [14,46,10,66,42,203] 357839376 4,SM [SL (LCD [14,46,10,205,66,83] 5517840 3) (LCD [14,46,10,205,66,323] 5517840 3),SL (LCD [14,46,10,205,66,83] 5517840 3) (LCD [14,46,10,205,66,323] 5517840 3)],SM [SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [14,46,10,204,66,323] 5517840 3),SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [14,46,10,204,66,323] 5517840 3)],LCD [14,46,10,203,66,202] 5517840 3,SM [SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [46,407,10,14,42,66] 5517840 3),SL (LCD [14,46,66,83,10,42] 341062160 4) (LCD [46,407,10,131,42,66] 5517840 3)]],SM [LCD [14,46,10,203,42,202] 357839376 4,SM [SL (LCD [14,46,10,67,130] 1128411664 4) (LCD [46,407,10,14,42,130] 5517840 3),LCD [14,46,10,42,131] 85950857744 5],LCD [14,46,10,42,203] 87024599568 5,SM [SL (LCD [14,46,10,205,67,130] 5517840 3) (LCD [14,46,10,205,42,130,203] 374616592 4),LCD [14,46,10,205,42,131] 352596496 4],SM [LCD [14,46,10,42,131] 85950857744 5,SL (LCD [14,46,10,67,130] 1128411664 4) (SL (LCD [14,46,10,204,67,130] 5517840 3) (LCD [14,46,10,204,130,202] 5517840 3))]]]],SM [SM [LCD [14,327,10,44,42,163] 228511199760 5,SM [LCD [14,407,10,44,42,163] 228511199760 5,LCD [10,44,42,203,14,163] 23318757388816 6,SM [LCD [10,44,130,14,42,163] 86978605584 5,SL (LCD [205,14,10,44,42,67] 5517840 3) (LCD [14,46,10,203,42,131] 5517840 3)],SM [SL (LCD [10,44,42,67,14,131] 23447606407696 6) (LCD [14,46,10,44,42,131] 5517840 3),LCD [10,44,130,14,42,163] 86978605584 5],SM [LCD [202,14,130,163,10,42] 228259541520 5,SL (LCD [42,207,202,14,10,131,67] 1448358416 4) (LCD [14,46,10,44,42,131] 5517840 3)]]],SM [SM [LCD [34,14,10,66,42,203] 5517840 3,SM [LCD [34,14,10,66,42,44,131] 1683239440 4,SL (SL (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,42,82,70] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,42,82,70] 5517840 3))] []))) (LCD [14,38,10,66,34,42] 357839376 4)) (LCD [14,38,10,66,34,42] 357839376 4)) (LCD [14,38,10,66,42,130] 5517840 3)],SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,42,82,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,42,82,202] 5517840 3))] []))) (LCD [14,38,10,66,34,42] 357839376 4)) (LCD [14,38,10,66,34,42] 357839376 4)) (LCD [14,38,10,66,42,130] 5517840 3),LCD [34,14,10,66,42,44,131] 1683239440 4],LCD [34,14,10,66,42,202,203] 1683239440 4,LCD [14,407,66,44,34,42] 357839376 4],SM [LCD [34,14,10,44,42,202,203] 1683239440 4,LCD [14,407,10,44,34,42] 91083780624 5,LCD [34,14,10,44,42,203] 5517840 3,SM [LCD [34,14,10,44,42,130] 5517840 3,LCD [34,14,10,131,44,42] 297246274064 5],SM [LCD [34,14,10,131,44,42] 297246274064 5,LCD [34,14,10,44,42,130] 5517840 3]]]],SM [LCD [34,14,10,82,42,163] 877933072 4,SM [SM [SM [SL (LCD [10,82,42,14,67,131,203] 1700016656 4) (LCD [42,327,10,82,131,203,162] 1683239440 4),SL (SL (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,202] 5517840 3))] []))) (STau (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,202] 5517840 3))] [])))) (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,202] 5517840 3))] []))) (STau (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,202] 5517840 3))] []))))) (LCD [42,327,10,82,130,323,162,204] 1985229328 4)],SM [LCD [203,14,10,82,42,130] 1410609680 4,SL (LCD [203,14,10,82,42,67] 1112814096 4) (LCD [42,327,203,14,10,82] 5517840 3)],SM [SL (SL (SL (LCD [14,135,10,82,42,67] 5517840 3) (STau (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,202] 5517840 3))] [])))) (LCD [42,327,10,82,131,323,67] 1179922960 4)) (LCD [42,327,10,82,131,323,162] 1683239440 4),SL (SL (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,202] 5517840 3))] []))) (STau (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,202] 5517840 3))] [])))) (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,643,42,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,643,42,202] 5517840 3))] []))) (STau (some (LD [SE none none none none none (some (LCD [14,46,10,643,42,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,643,42,202] 5517840 3))] []))))) (LCD [42,327,10,82,130,323,162,14] 1985229328 4)],SM [SL (LCD [10,82,42,14,67,203,130] 911487504 4) (LCD [42,327,10,82,130,202,162] 1448358416 4),SL (SL (LCD [14,207,42,203,10,131] 5517840 3) (LCD [42,327,10,82,131,202] 5517840 3)) (LCD [42,327,10,82,131,202] 5517840 3)],SM [LCD [10,82,42,14,131,205] 1079259664 4,SL (LCD [14,207,10,82,42,67] 5517840 3) (LCD [42,327,10,82,130,203,162,14] 1985229328 4)]],SM [SM [LCD [131,14,42,66,10,82,203] 426851447312 5,SL (SL (LCD [14,207,42,66,10,82] 72626704 4) (LCD [10,82,42,66,130,202,203] 358131970576 5)) (LCD [162,14,10,82,130,202,42,66] 1985229328 4)],SM [SL (LCD [14,207,10,82,42,66] 5517840 3) (LCD [162,14,10,82,130,203,42,66] 1985229328 4),SL (LCD [14,207,10,82,42,66] 5517840 3) (LCD [131,14,42,66,162,10,82] 1695822352 4)],SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,130] 5517840 3))] []))) (LCD [131,14,42,66,10,82,204] 426851447312 5)) (LCD [131,14,42,66,10,82,204] 426851447312 5)) (LCD [131,14,42,66,162,204,10,82] 1985229328 4),SL (SL (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,130] 5517840 3))] []))) (LCD [130,203,42,66,10,82,204] 426851447312 5)) (LCD [130,203,42,66,10,82,204] 426851447312 5)) (LCD [130,203,162,14,10,82,42,66] 1985229328 4)],LCD [203,14,10,82,42,66] 5517840 3,SM [SL (SL (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] [])))) (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] []))))) (LCD [131,14,42,66,162,10,82] 1695822352 4),SL (SL (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau (some (LD [SE none none none none none (some (LCD [14,46,10,258,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,258,42,130] 5517840 3))] [])))) (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,258,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,258,42,130] 5517840 3))] []))) (STau (some (LD [SE none none none none none (some (LCD [14,46,10,258,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,258,42,130] 5517840 3))] []))))) (LCD [162,14,10,82,130,42,66] 289461645840 5)]]]],LCD [10,42,82,44,14] 73951841628688 6],SM [SM [SM [SM [LCD [163,14,10,83,18,205] 1410609680 4,SM [SL (LCD [130,14,163,10,83,18,67] 1698894352 4) (LCD [14,327,10,83,18,204] 5517840 3),SL (LCD [163,14,10,83,18,131,67] 1683239440 4) (LCD [14,327,10,83,18,204] 5517840 3)],SM [SL (LCD [131,202,163,14,10,18,67] 1700016656 4) (LCD [14,327,10,83,18,163] 341062160 4),SL (LCD [130,14,163,10,83,18,67] 1698894352 4) (LCD [14,327,10,83,18,163] 341062160 4)],SM [SL (LCD [130,14,163,10,83,18,67] 1698894352 4) (LCD [14,327,10,83,18,403] 5517840 3),SL (LCD [163,14,10,83,18,131,67] 1683239440 4) (LCD [14,327,10,83,18,403] 5517840 3)],LCD [163,14,10,83,18,203] 877933072 4],LCD [163,14,10,83,18,66] 1410609680 4],LCD [14,38,10,34,18] 335819280 4],LCD [10,42,18,14,44] 1110716944 4,LCD [10,14,18,82] 55182277939728 6,LCD [14,46,18,82,10,42] 341062160 4,SM [LCD [82,14,18,42,163,10,44] 1695822352 4,LCD [14,38,10,34,18,42] 5517840 3]]])) (some (SM [SM [SM [SM [SM [SM [SL (LCD [14,167,10,207,67] 3420688 3) (LCD [83,14,10,327,163,205] 5517840 3),SL (LCD [14,167,10,207,67,130] 5517840 3) (LCD [83,14,10,327,163,205] 5517840 3)],SM [SL (LCD [14,167,67,204,10,130] 5517840 3) (LCD [83,14,10,202,163,204] 1381249552 4),SL (LCD [14,167,67,204,10,83,131] 1683239440 4) (LCD [83,14,10,202,163,204] 1381249552 4)],SM [SL (LCD [14,167,10,205,67,83,131] 1683239440 4) (LCD [83,14,10,327,163] 1110716944 4),SL (LCD [14,167,10,205,67,130] 5517840 3) (LCD [83,14,10,327,163] 1110716944 4)],SM [SL (LCD [14,167,10,67,130] 1128411664 4) (LCD [83,14,10,327,163] 1110716944 4),SL (LCD [14,167,10,67,83,131] 352596496 4) (LCD [83,14,10,327,163] 1110716944 4)],SM [SL (LCD [14,167,10,203,67,202] 5517840 3) (LCD [83,14,202,327,10,203] 5517840 3),LCD [83,14,10,203,202,130] 1158951440 4]],SM [SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [259,14,130,163,10,202,12,204] 1985229328 4))] []))) (LCD [14,167,10,131,66,83,163] 374616592 4)) (LCD [14,167,10,131,66,83,163] 374616592 4)) (LCD [66,14,10,131,83,163,407] 1695822352 4),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [10,202,12,204,130,163,14] 87515476496 5))] []))) (LCD [14,167,10,130,66,83,163] 95898710544 5)) (LCD [14,167,10,130,66,83,163] 95898710544 5)) (LCD [66,14,10,130,83,163,407] 1695822352 4)],SM [SL (LCD [14,167,10,203,66,83,202] 374616592 4) (LCD [66,14,10,130,83,203,163,202] 1985229328 4),SL (LCD [14,167,10,131,66,83,202] 374616592 4) (LCD [66,14,10,131,83,203,163,202] 1985229328 4)],SM [SL (LCD [14,167,10,131,66,83,207] 1632907792 4) (LCD [66,14,10,131,83,203,163] 1448358416 4),SL (LCD [14,167,10,207,66,83] 827601424 4) (LCD [66,14,10,130,83,203,163] 1448358416 4)],SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [10,14,130,202,163,327,12] 374616592 4))] []))) (LCD [14,167,163,204,10,83,130] 1683239440 4)) (LCD [14,167,163,204,10,83,130] 1683239440 4)) (LCD [66,14,10,130,83,202,163,204] 1985229328 4),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [259,14,130,163,10,327,12] 374616592 4))] []))) (LCD [14,167,10,131,163,204] 5517840 3)) (LCD [14,167,10,131,163,204] 5517840 3)) (LCD [66,14,10,131,83,202,163,204] 1985229328 4)],SM [SL (LCD [14,167,10,131,66,83,202] 374616592 4) (LCD [66,14,10,131,83,202,163] 1448358416 4),SL (LCD [14,167,10,205,66,83,202] 374616592 4) (LCD [66,14,10,130,83,163,202] 1695822352 4)]]],LCD [83,14,10,162,34] 21114365555216 6],LCD [14,46,10,42] 20903907963408 6,SM [SM [LCD [10,327,42,14,163,44] 341062160 4,SM [LCD [10,407,42,14,163,44] 341062160 4,LCD [42,14,10,44,163,203] 224748778000 5,SM [LCD [42,14,10,44,130,163] 1112814096 4,SL (LCD [42,14,10,44,131,205] 307507728 4) (LCD [14,46,10,203,131,407] 5517840 3)],SM [SL (LCD [42,14,10,44,67,131] 229043745296 5) (LCD [14,46,10,44,42,131] 357839376 4),LCD [42,14,10,44,130,163] 1112814096 4],SM [LCD [42,14,10,202,130,163] 5517840 3,SL (LCD [14,207,10,202,67,131] 5517840 3) (LCD [14,46,10,202,42,131] 357839376 4)]]],SM [SM [SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,42,82,203] 5517840 3))] []))) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,10,66,34,130] 5517840 3),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,42,82,203] 5517840 3))] []))) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,10,66,34,162] 5517840 3)],SM [SL (LCD [34,205,42,14,10,66] 5517840 3) (LCD [14,46,10,66,34,162] 5517840 3),SL (LCD [34,205,42,14,10,66] 5517840 3) (LCD [14,46,10,66,34,130] 5517840 3)],SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,42,82,202] 5517840 3))] []))) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,10,66,34,130] 5517840 3),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,42,82,202] 5517840 3))] []))) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,10,66,34,162] 5517840 3)],LCD [42,14,10,66,34,203] 5517840 3,SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,70,807] 12816 2))] []))) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,327,407] 12816 2),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,70,807] 12816 2))] []))) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,10,66,34,42] 341062160 4)) (LCD [14,46,327,407] 12816 2)]],SM [LCD [42,14,10,202,34,203] 1381249552 4,SM [LCD [10,407,42,14,34,130,44] 1683239440 4,LCD [10,407,42,14,34,131,44] 1683239440 4],SM [LCD [42,14,10,44,34,131] 1410609680 4,LCD [42,14,10,44,34,130] 1410609680 4],SM [LCD [42,14,10,44,34,130] 1410609680 4,LCD [42,14,10,44,34,131] 1410609680 4],SM [LCD [42,14,10,44,34,131] 1410609680 4,LCD [42,14,10,44,34,130] 1410609680 4]]]],SM [LCD [10,82,34,14,42,163] 341062160 4,SM [SM [SM [SL (LCD [10,82,42,14,67,131,203] 1700016656 4) (LCD [14,327,10,82,131,162] 5517840 3),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,202] 5517840 3))] []))) (LCD [10,82,42,14,130,204] 228729303568 5)) (LCD [14,327,10,82,42,67,204] 106181136 4)) (LCD [14,327,10,82,162,204] 5517840 3)],SM [SL (SL (LCD [205,14,10,82,130,203] 5517840 3) (SL (LCD [14,327,10,82,42,67,205] 1700016656 4) (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,643,42,258] 5517840 3))] []))))) (LCD [14,327,10,82,162,203] 5517840 3),LCD [10,82,42,14,131,203] 5517840 3],SM [SL (LCD [10,82,42,14,67,131] 211801092624 5) (LCD [14,327,10,82,131,162] 5517840 3),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,202] 5517840 3))] []))) (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,202] 5517840 3))] [])))) (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,643,42,202] 5517840 3))] []))) (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,643,42,202] 5517840 3))] []))))) (LCD [14,327,10,82,42,130,162] 106181136 4)],LCD [10,82,42,14,203] 57386168496656 6,SM [LCD [10,82,42,14,131,205] 1079259664 4,SL (LCD [14,207,10,82,42,67] 5517840 3) (LCD [14,327,10,82,42,130,162] 106181136 4)]],SM [LCD [66,14,10,82,42,203] 83014857232 5,LCD [66,14,10,82,42,205] 357892764176 5,SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,130] 5517840 3))] []))) (LCD [66,14,10,82,131,203,42,204] 1985229328 4)) (LCD [66,14,10,82,131,203,42,204] 1985229328 4)) (LCD [66,14,10,82,131,203,42,162] 1985229328 4),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,203,42,130] 5517840 3))] []))) (LCD [66,14,130,203,10,82,42,204] 1985229328 4)) (LCD [66,14,130,203,10,82,42,204] 1985229328 4)) (LCD [66,14,130,203,10,82,42,162] 1985229328 4)],LCD [66,14,10,82,42,203] 357892764176 5,SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] [])))) (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] []))))) (LCD [66,14,10,82,131,42,162] 289461645840 5),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,258,42,130] 5517840 3))] [])))) (SL (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,258,42,130] 5517840 3))] []))) (STau none (some (LD [SE none none none none none (some (LCD [14,46,10,258,42,130] 5517840 3))] []))))) (LCD [66,14,10,82,130,42,162] 289461645840 5)]]]],LCD [14,46,10,42,82,44] 341062160 4],LCD [14,22,10,18] 20903907963408 6])) none (some (SM [SM [SM [SM [SM [SM [LCD [10,14,83,131,12] 1075065360 4,LCD [10,14,83,130,12] 1075065360 4],SM [LCD [10,14,83,130,12,204] 5517840 3,LCD [10,14,83,131,12,204] 5517840 3],LCD [10,14,83,202,12] 1075065360 4,SM [LCD [10,14,83,130,12] 1075065360 4,LCD [10,14,83,131,12] 1075065360 4],SM [LCD [202,12,10,203,83,131] 5517840 3,LCD [202,12,10,203,83,130] 5517840 3]],SM [SM [LCD [131,14,66,83,10,12] 91069100560 5,SL (LCD [10,14,66,12,83,167] 324284944 4) (LCD [10,130,66,163,83,407] 1398026768 4)],LCD [202,12,10,203,83,66] 224500265488 5,SM [LCD [131,14,66,83,10,12] 91069100560 5,SL (LCD [14,207,10,167,66,83] 5517840 3) (LCD [10,130,66,163,83,203] 1398026768 4)],SM [SL (LCD [10,14,66,12,83,167,204] 1666462224 4) (LCD [10,130,66,163,83,202,12,204] 1985229328 4),LCD [131,14,66,83,12,204,10] 911487504 4],LCD [10,14,66,12,83,202] 357839376 4]],LCD [34,14,162,12,10,83] 341062160 4],LCD [14,46,10,12,42] 81906643472 5,SM [LCD [10,44,42,12,14,163] 73758853313040 6,LCD [34,14,10,44,42,12] 5517840 3],SM [LCD [34,14,10,82,42,12] 5517840 3,SM [SM [LCD [10,82,42,12,203,14] 91540017918480 6,LCD [203,14,10,82,42,12] 5517840 3,SM [SL (SL (SL (LCD [14,135,10,82,42,67] 5517840 3) (STau (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,202] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,202] 5517840 3))] [])))) (LCD [42,327,10,82,131,323,67] 1179922960 4)) (LCD [42,327,10,82,131,323,162] 1683239440 4),LCD [10,82,42,12,130,14] 1398026768 4],SM [LCD [10,82,42,12,130,14,203] 911487504 4,SL (SL (LCD [14,207,42,203,10,131] 5517840 3) (LCD [42,327,10,82,131,202] 5517840 3)) (LCD [42,327,10,82,131,202] 5517840 3)],LCD [10,82,42,12,14,205] 74016551350800 6],SM [SM [LCD [131,14,42,66,203,12,10,82] 1985229328 4,SL (SL (LCD [14,207,42,66,10,82] 72626704 4) (LCD [10,82,42,66,130,202,203,12] 1985229328 4)) (LCD [162,14,10,82,130,202,42,66] 1985229328 4)],LCD [10,82,42,66,12,14,205] 417959522832 5,LCD [10,82,42,66,12,14,203] 418227958288 5,LCD [203,14,10,82,42,66] 5517840 3,SM [LCD [131,14,42,66,12,10,82] 1695822352 4,SL (SL (SL (STau (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] [])) (some (LD [SE none none none none none (some (LCD [14,46,10,204,42,130] 5517840 3))] []))) (LCD [10,82,42,66,12,14,130] 418227958288 5)) (LCD [10,82,42,66,12,14,130] 418227958288 5)) (LCD [162,14,10,82,130,42,66] 289461645840 5)]]]],LCD [10,42,82,44,12,14] 1347695120 4],SM [SM [LCD [163,14,10,83,18,12] 5517840 3,LCD [14,38,10,34,18,12] 5517840 3],LCD [10,42,18,14,44,12] 1379152400 4,LCD [10,14,18,12,82] 1075065360 4,LCD [14,46,18,82,10,42] 341062160 4,LCD [82,14,18,42,12,10,44] 1695822352 4]])) (some (SM [SM [SM [SM [SM [SM [SL (LCD [14,167,10,207,67,12] 5517840 3) (LCD [83,14,10,327,163,205] 5517840 3),SL (LCD [14,167,10,207,67,130] 5517840 3) (LCD [83,14,10,327,163,205] 5517840 3)],SM [LCD [83,14,12,204,10,130] 1410609680 4,LCD [83,14,12,204,10,131] 1410609680 4],SM [LCD [83,14,10,12,131,202] 81911886352 5,LCD [83,14,10,12,130,202] 81911886352 5],SM [SL (LCD [14,167,67,12,10,130] 5517840 3) (LCD [83,14,10,327,163] 1110716944 4),SL (LCD [14,167,67,12,10,83,131] 1683239440 4) (LCD [83,14,10,327,163] 1110716944 4)],LCD [83,14,202,12,10,203] 5517840 3],SM [SM [SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [259,14,130,163,10,202,12,204] 1985229328 4))] []))) (LCD [14,167,10,131,66,83,163] 374616592 4)) (LCD [14,167,10,131,66,83,163] 374616592 4)) (LCD [66,14,10,131,83,163,407] 1695822352 4),SL (SL (SL (STau none (some (LD [SE none none none none none (some (LCD [10,202,12,204,130,163,14] 87515476496 5))] []))) (LCD [14,167,10,130,66,83,163] 95898710544 5)) (LCD [14,167,10,130,66,83,163] 95898710544 5)) (LCD [66,14,10,130,83,163,407] 1695822352 4)],LCD [66,14,10,203,83,202,12] 1695822352 4,SM [SL (LCD [14,167,10,131,66,83,207] 1632907792 4) (LCD [66,14,10,131,83,203,163] 1448358416 4),SL (LCD [14,167,10,207,66,83] 827601424 4) (LCD [66,14,10,130,83,203,163] 1448358416 4)],SM [SL (LCD [14,167,12,204,10,83] 341062160 4) (LCD [66,14,10,130,83,202,163,204] 1985229328 4),LCD [66,14,10,131,83,12,204] 1695822352 4],SM [SL (LCD [14,167,10,131,66,83,202] 374616592 4) (LCD [66,14,10,131,83,202,163] 1448358416 4),SL (LCD [14,167,10,205,66,83,202] 374616592 4) (LCD [66,14,10,130,83,163,202] 1695822352 4)]]],LCD [83,14,162,12,10,34] 341062160 4],LCD [14,46,10,42,12] 1128411664 4,SM [SM [LCD [10,327,42,14,163,44] 341062160 4,SM [LCD [10,407,42,14,163,44] 341062160 4,LCD [42,14,10,44,163,203] 224748778000 5,SM [LCD [42,14,10,44,130,163] 1112814096 4,SL (LCD [42,14,10,44,131,205] 307507728 4) (LCD [14,46,10,203,131,407] 5517840 3)],SM [SL (LCD [42,14,10,44,67,131] 229043745296 5) (LCD [14,46,10,44,42,131] 357839376 4),LCD [42,14,10,44,130,163] 1112814096 4],SM [LCD [42,14,10,202,130,163] 5517840 3,SL (LCD [14,207,10,202,67,131] 5517840 3) (LCD [14,46,10,202,42,131] 357839376 4)]]],LCD [42,14,10,44,34,12] 1410609680 4],LCD [10,82,42,12,14] 73947563438608 6,LCD [14,46,10,42,82,44] 341062160 4],LCD [14,22,18,12,10] 335819280 4]))
theorem chk_sC_2 : checkSTree 2 4 sched_sC 24 48 16 24 48 0 false 0 0 cert_sC_2 = true := by decide +kernel
def cert_sC_3 : STree := SE none none none none (some (SM [SM [SM [SM [SM [SM [LCD [10,14,83,131,12] 1075065360 4,LCD [10,14,83,130,12] 1075065360 4],SM [LCD [10,14,83,130,12,204] 5517840 3,LCD [10,14,83,131,12,204] 5517840 3],LCD [10,14,83,202,12] 1075065360 4,SM [LCD [10,14,83,130,12] 1075065360 4,LCD [10,14,83,131,12] 1075065360 4],SM [LCD [202,12,10,203,83,131] 5517840 3,LCD [202,12,10,203,83,130] 5517840 3]],SM [SM [LCD [131,14,66,83,10,12] 91069100560 5,SL (SL (LCD [10,14,66,12,83,167] 324284944 4) (SL (LCD [130,167,66,83,10,14,163] 374616592 4) (STau (some (LCD [130,167,66,83,10,14,163] 374616592 4)) (some (LD [] [SE (some (LCD [10,130,18,258,163,202,204] 280789004816 5)) (some (LCD [130,14,18,258,163,202,10,204] 1985229328 4)) none none none none]))))) (LCD [10,130,66,163,83,407] 1398026768 4)],LCD [202,12,10,203,83,66] 224500265488 5,SM [LCD [131,14,66,83,10,12] 91069100560 5,SL (LCD [14,207,66,12,10,83] 5517840 3) (LCD [10,130,66,163,83,203] 1398026768 4)],SM [SL (SL (LCD [10,14,66,12,83,167,204] 1666462224 4) (SL (LCD [130,167,66,83,10,14,163,204] 1985229328 4) (STau (some (LCD [130,167,66,83,10,14,163,204] 1985229328 4)) (some (LD [] [SE (some (LCD [10,130,18,258,163,402,202,323] 1985229328 4)) (some (LCD [130,14,18,258,163,402,10,202] 1985229328 4)) none none none none]))))) (LCD [10,130,66,163,83,202,12,204] 1985229328 4),LCD [131,14,66,83,12,204,10] 911487504 4],LCD [10,14,66,12,83,202] 357839376 4]],LCD [34,14,162,12,10,83] 341062160 4],LCD [14,46,10,12,42] 81906643472 5,SM [LCD [10,44,42,12,14,163] 73758853313040 6,LCD [34,14,10,44,42,12] 5517840 3],SM [LCD [34,14,10,82,42,12] 5517840 3,SM [SM [LCD [10,82,42,12,203,14] 91540017918480 6,LCD [203,14,10,82,42,12] 5517840 3,SM [SL (SL (SL (LCD [14,135,10,82,42,67] 5517840 3) (LCD [42,327,10,82,131,67] 1158951440 4)) (LCD [42,327,10,82,131,323,67] 1179922960 4)) (LCD [42,327,10,82,131,323,162] 1683239440 4),LCD [10,82,42,12,130,14] 1398026768 4],SM [LCD [10,82,42,12,130,14,203] 911487504 4,SL (SL (SL (LCD [14,135,10,82,42,67] 5517840 3) (LCD [42,327,10,82,131,202] 5517840 3)) (LCD [42,327,10,82,131,202] 5517840 3)) (LCD [42,327,10,82,131,202] 5517840 3)],LCD [10,82,42,12,14,205] 74016551350800 6],SM [SM [LCD [131,14,42,66,203,12,10,82] 1985229328 4,SL (SL (SL (LCD [14,207,42,66,10,82] 72626704 4) (LCD [10,82,42,66,203,12,14,202] 486947435024 5)) (LCD [10,82,42,66,130,202,203,12] 1985229328 4)) (LCD [162,14,10,82,130,202,42,66] 1985229328 4)],LCD [10,82,42,66,12,14,205] 417959522832 5,LCD [10,82,42,66,12,14,203] 418227958288 5,LCD [203,14,10,82,42,66] 5517840 3,SM [LCD [131,14,42,66,12,10,82] 1695822352 4,SL (SL (SL (STau (some (LD [] [SE (some (LCD [22,46,10,42,18,44] 5517840 3)) (some (LCD [14,206,10,42,18,44] 5517840 3)) none none none none])) (some (LD [] [SE (some (LCD [22,46,10,42,18,44] 5517840 3)) (some (LCD [14,206,10,42,18,44] 5517840 3)) none none none none]))) (STau (some (LD [] [SE (some (LCD [22,46,10,42,18,258] 5517840 3)) (some (LCD [14,206,10,42,18,258] 5517840 3)) none none none none])) (some (LD [] [SE (some (LCD [22,46,10,42,18,258] 5517840 3)) (some (LCD [14,206,10,42,18,258] 5517840 3)) none none none none])))) (LCD [10,82,42,66,12,14,130] 418227958288 5)) (LCD [162,14,10,82,130,42,66] 289461645840 5)]]]],LCD [10,42,82,44,12,14] 1347695120 4],SM [SM [LCD [163,14,10,83,18,12] 5517840 3,LCD [14,38,10,34,18,12] 5517840 3],LCD [10,42,18,14,44,12] 1379152400 4,LCD [10,14,18,12,82] 1075065360 4,LCD [14,46,18,82,10,42] 341062160 4,LCD [82,14,18,42,12,10,44] 1695822352 4]])) (some (SM [SM [SM [SM [SM [SM [SL (LCD [83,14,10,207,67,12] 5517840 3) (LCD [83,14,10,327,163,205] 5517840 3),SL (LCD [83,14,10,207,67,12] 5517840 3) (LCD [83,14,10,327,163,205] 5517840 3)],SM [LCD [83,14,12,204,10,130] 1410609680 4,LCD [83,14,12,204,10,131] 1410609680 4],SM [LCD [83,14,10,12,131,202] 81911886352 5,LCD [83,14,10,12,130,202] 81911886352 5],SM [SL (LCD [83,14,67,12,10,130] 1410609680 4) (LCD [83,14,10,327,163] 1110716944 4),SL (LCD [83,14,67,12,10,131] 1410609680 4) (LCD [83,14,10,327,163] 1110716944 4)],LCD [83,14,202,12,10,203] 5517840 3],SM [SM [SL (SL (SL (STau (some (LD [] [SE (some (LCD [259,22,10,130,163,327,204] 1649685008 4)) (some (LCD [14,327,18,259,10,204] 5517840 3)) none none none none])) (some (LD [] [SE (some (LCD [259,22,10,130,163,327,204] 1649685008 4)) (some (LCD [14,327,18,259,10,204] 5517840 3)) none none none none]))) (LCD [14,167,10,131,66,83,163] 374616592 4)) (SL (LCD [14,167,10,131,66,83,163] 374616592 4) (STau (some (LCD [14,167,10,131,66,83,163] 374616592 4)) (some (LD [] [SE (some (LCD [259,22,10,130,204,18,163] 426900599312 5)) (some (LCD [130,14,18,259,163,202,10,204] 1985229328 4)) none none none none]))))) (LCD [66,14,10,131,83,163,407] 1695822352 4),SL (SL (SL (STau (some (LD [] [SE (some (LCD [10,130,18,22,163,327,204] 1616130576 4)) (some (LCD [14,327,10,18,204] 1128411664 4)) none none none none])) (some (LD [] [SE (some (LCD [10,130,18,22,163,327,204] 1616130576 4)) (some (LCD [14,327,10,18,204] 1128411664 4)) none none none none]))) (LCD [14,167,10,163,83] 81906643472 5)) (SL (LCD [14,167,10,130,66,83,163] 95898710544 5) (STau (some (LCD [14,167,10,130,66,83,163] 95898710544 5)) (some (LD [] [SE (some (LCD [10,130,18,258,163,202,204] 280789004816 5)) (some (LCD [130,14,18,258,163,202,10,204] 1985229328 4)) none none none none]))))) (LCD [66,14,10,130,83,163,407] 1695822352 4)],LCD [66,14,10,203,83,202,12] 1695822352 4,SM [SL (SL (LCD [14,167,10,131,66,83,207] 1632907792 4) (LCD [66,14,10,131,83,163,205] 1695822352 4)) (LCD [66,14,10,131,83,203,163] 1448358416 4),SL (SL (LCD [14,167,10,207,66,83] 827601424 4) (LCD [66,14,10,130,83,163,205] 1695822352 4)) (LCD [66,14,10,130,83,203,163] 1448358416 4)],SM [SL (SL (LCD [14,167,12,204,10,83] 341062160 4) (LCD [66,14,10,130,83,163,204] 1695822352 4)) (LCD [66,14,10,130,83,202,163,204] 1985229328 4),LCD [66,14,10,131,83,12,204] 1695822352 4],SM [SL (SL (LCD [14,167,10,131,66,83,202] 374616592 4) (LCD [66,14,10,131,83,202,163] 1448358416 4)) (LCD [66,14,10,131,83,202,163] 1448358416 4),SL (SL (LCD [14,167,10,205,66,83,202] 374616592 4) (LCD [66,14,10,130,83,205,163,202] 1985229328 4)) (LCD [66,14,10,130,83,163,202] 1695822352 4)]]],LCD [83,14,162,12,10,34] 341062160 4],LCD [14,46,10,42,12] 1128411664 4,SM [SM [LCD [10,327,42,14,163,44] 341062160 4,SM [LCD [10,407,42,14,163,44] 341062160 4,LCD [42,14,10,44,163,203] 224748778000 5,SM [LCD [42,14,10,44,130,163] 1112814096 4,SL (LCD [42,14,10,44,131,205] 307507728 4) (LCD [14,46,10,203,131,407] 5517840 3)],SM [SL (LCD [42,14,10,44,67,131] 229043745296 5) (LCD [14,46,10,44,42,131] 357839376 4),LCD [42,14,10,44,130,163] 1112814096 4],SM [LCD [42,14,10,202,130,163] 5517840 3,SL (LCD [14,207,10,202,67,131] 5517840 3) (LCD [14,46,10,202,42,131] 357839376 4)]]],LCD [42,14,10,44,34,12] 1410609680 4],LCD [10,82,42,12,14] 73947563438608 6,LCD [14,46,10,42,82,44] 341062160 4],LCD [14,22,18,12,10] 335819280 4]))
theorem chk_sC_3 : checkSTree 2 4 sched_sC 24 48 24 32 48 0 false 0 0 cert_sC_3 = true := by decide +kernel
def cert_sC_4 : STree := SE none none none none none (some (SM [SM [SM [SM [SM [SM [SL (LCD [83,14,10,207,67,12] 5517840 3) (LCD [83,14,10,327,163,205] 5517840 3),SL (LCD [83,14,10,207,67,12] 5517840 3) (LCD [83,14,10,327,163,205] 5517840 3)],SM [LCD [83,14,12,204,10,130] 1410609680 4,LCD [83,14,12,204,10,131] 1410609680 4],SM [LCD [83,14,10,12,131,202] 81911886352 5,LCD [83,14,10,12,130,202] 81911886352 5],SM [SL (LCD [83,14,67,12,10,130] 1410609680 4) (LCD [83,14,10,327,163] 1110716944 4),SL (LCD [83,14,67,12,10,131] 1410609680 4) (LCD [83,14,10,327,163] 1110716944 4)],LCD [83,14,202,12,10,203] 5517840 3],SM [SM [SL (SL (SL (STau (some (LD [] [SE none (some (LCD [14,327,18,259,10,204] 5517840 3)) (some (LCD [14,327,10,130,18,163] 5517840 3)) none (some (LCD [14,327,18,259,10,204] 5517840 3)) (some (LCD [14,327,10,130,18,163] 5517840 3))])) (some (LD [] [SE none none none none (some (LCD [14,327,18,259,10,204] 5517840 3)) (some (LCD [14,327,10,130,18,163] 5517840 3))]))) (LCD [14,167,10,131,66,83,163] 374616592 4)) (SL (LCD [14,167,10,131,66,83,163] 374616592 4) (STau (some (LD [] [SE none (some (LCD [130,14,204,807,18,259] 5517840 3)) (some (LCD [14,22,18,259,10,204] 5517840 3)) none (some (LCD [130,14,204,807,18,259] 5517840 3)) (some (LCD [14,22,18,259,10,204] 5517840 3))])) (some (LD [] [SE none none none none (some (LCD [130,14,204,807,18,259] 5517840 3)) (some (LCD [14,22,18,259,10,204] 5517840 3))]))))) (LCD [66,14,10,131,83,163,407] 1695822352 4),SL (SL (SL (STau (some (LD [] [SE none (some (LCD [14,327,10,18,204] 1128411664 4)) (some (LCD [14,327,10,130,18,163] 5517840 3)) none (some (LCD [14,327,18,12,10,204] 5517840 3)) (some (LCD [14,327,10,130,18,163] 5517840 3))])) (some (LD [] [SE none none none none (some (LCD [14,327,18,12,10,204] 5517840 3)) (some (LCD [14,327,10,130,18,163] 5517840 3))]))) (LCD [14,167,10,163,83] 81906643472 5)) (SL (LCD [14,167,10,130,66,83,163] 95898710544 5) (STau (some (LD [] [SE none (some (LCD [130,14,204,807,18,258] 5517840 3)) (some (LCD [14,22,18,807,10,204] 5517840 3)) none (some (LCD [130,14,204,807,18,258] 5517840 3)) (some (LCD [14,22,18,12,10,204] 5517840 3))])) (some (LD [] [SE none none none none (some (LCD [130,14,204,807,18,258] 5517840 3)) (some (LCD [14,22,18,12,10,204] 5517840 3))]))))) (LCD [66,14,10,130,83,163,407] 1695822352 4)],LCD [66,14,10,203,83,202,12] 1695822352 4,SM [SL (SL (LCD [14,167,10,131,66,83,207] 1632907792 4) (LCD [66,14,10,131,83,163,205] 1695822352 4)) (LCD [66,14,10,131,83,203,163] 1448358416 4),SL (SL (LCD [14,167,10,207,66,83] 827601424 4) (LCD [66,14,10,130,83,163,205] 1695822352 4)) (LCD [66,14,10,130,83,203,163] 1448358416 4)],SM [SL (SL (LCD [14,167,12,204,10,83] 341062160 4) (LCD [66,14,10,130,83,163,204] 1695822352 4)) (LCD [66,14,10,130,83,202,163,204] 1985229328 4),LCD [66,14,10,131,83,12,204] 1695822352 4],SM [SL (SL (LCD [14,167,10,131,66,83,202] 374616592 4) (LCD [66,14,10,131,83,202,163] 1448358416 4)) (LCD [66,14,10,131,83,202,163] 1448358416 4),SL (SL (LCD [14,167,10,205,66,83,202] 374616592 4) (LCD [66,14,10,130,83,205,163,202] 1985229328 4)) (LCD [66,14,10,130,83,163,202] 1695822352 4)]]],LCD [83,14,162,12,10,34] 341062160 4],LCD [10,14,42,12] 55182277939728 6,SM [SM [LCD [10,327,42,14,163,44] 341062160 4,SM [LCD [10,407,42,14,163,44] 341062160 4,LCD [42,14,10,44,163,203] 224748778000 5,SM [LCD [42,14,10,44,130,163] 1112814096 4,SL (LCD [42,14,10,44,131,205] 307507728 4) (LCD [14,46,10,203,131,407] 5517840 3)],SM [SL (LCD [42,14,10,44,67,131] 229043745296 5) (LCD [14,46,10,44,42,131] 357839376 4),LCD [42,14,10,44,130,163] 1112814096 4],SM [LCD [42,14,10,202,130,163] 5517840 3,SL (LCD [14,207,10,202,67,131] 5517840 3) (LCD [14,46,10,202,42,131] 357839376 4)]]],LCD [42,14,10,44,34,12] 1410609680 4],LCD [10,82,42,12,14] 73947563438608 6,LCD [14,46,10,42,82,44] 341062160 4],LCD [14,22,18,12,10] 335819280 4]))
theorem chk_sC_4 : checkSTree 2 4 sched_sC 24 48 32 40 48 0 false 0 0 cert_sC_4 = true := by decide +kernel
def cert_sC_5 : STree := SE none none none none none (some (SM [SM [SM [SM [SM [SM [SL (LCD [83,14,10,207,67,12] 5517840 3) (LCD [83,14,10,327,163,205] 5517840 3),SL (LCD [83,14,10,207,67,12] 5517840 3) (LCD [83,14,10,327,163,205] 5517840 3)],SM [LCD [83,14,12,204,10,130] 1410609680 4,LCD [83,14,12,204,10,131] 1410609680 4],SM [LCD [83,14,10,12,131,202] 81911886352 5,LCD [83,14,10,12,130,202] 81911886352 5],SM [SL (LCD [83,14,67,12,10,130] 1410609680 4) (LCD [83,14,10,327,163] 1110716944 4),SL (LCD [83,14,67,12,10,131] 1410609680 4) (LCD [83,14,10,327,163] 1110716944 4)],LCD [83,14,202,12,10,203] 5517840 3],SM [SM [SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LCD [14,327,10,130,18,163] 5517840 3))])) (some (LD [] [SE none none none none none (some (LCD [14,327,10,130,18,163] 5517840 3))]))) (LCD [14,167,10,131,66,83,163] 374616592 4)) (SL (LCD [14,167,10,131,66,83,163] 374616592 4) (LCD [66,14,10,131,83,163,407] 1695822352 4))) (LCD [66,14,10,131,83,163,407] 1695822352 4),SL (SL (SL (STau (some (LD [] [SE none none none none none (some (LCD [14,327,10,130,18,163] 5517840 3))])) (some (LD [] [SE none none none none none (some (LCD [14,327,10,130,18,163] 5517840 3))]))) (LCD [14,167,10,163,83] 81906643472 5)) (SL (LCD [14,167,10,130,66,83,163] 95898710544 5) (LCD [66,14,10,130,83,163,407] 1695822352 4))) (LCD [66,14,10,130,83,163,407] 1695822352 4)],LCD [66,14,10,203,83,202,12] 1695822352 4,SM [SL (SL (LCD [14,167,10,131,66,83,207] 1632907792 4) (LCD [66,14,10,131,83,163,205] 1695822352 4)) (LCD [66,14,10,131,83,203,163] 1448358416 4),SL (SL (LCD [14,167,10,207,66,83] 827601424 4) (LCD [66,14,10,130,83,163,205] 1695822352 4)) (LCD [66,14,10,130,83,203,163] 1448358416 4)],SM [SL (SL (LCD [14,167,12,204,10,83] 341062160 4) (LCD [66,14,10,130,83,163,204] 1695822352 4)) (LCD [66,14,10,130,83,202,163,204] 1985229328 4),LCD [66,14,10,131,83,12,204] 1695822352 4],SM [SL (SL (LCD [14,167,10,131,66,83,202] 374616592 4) (LCD [66,14,10,131,83,202,163] 1448358416 4)) (LCD [66,14,10,131,83,202,163] 1448358416 4),SL (SL (LCD [14,167,10,205,66,83,202] 374616592 4) (LCD [66,14,10,130,83,205,163,202] 1985229328 4)) (LCD [66,14,10,130,83,163,202] 1695822352 4)]]],LCD [83,14,162,12,10,34] 341062160 4],LCD [10,14,42,12] 55182277939728 6,SM [SM [LCD [10,327,42,14,163,44] 341062160 4,SM [LCD [10,407,42,14,163,44] 341062160 4,LCD [42,14,10,44,163,203] 224748778000 5,SM [LCD [42,14,10,44,130,163] 1112814096 4,SL (LCD [42,14,10,44,131,205] 307507728 4) (LCD [14,46,10,203,131,407] 5517840 3)],SM [SL (LCD [42,14,10,44,67,131] 229043745296 5) (LCD [14,46,10,44,42,131] 357839376 4),LCD [42,14,10,44,130,163] 1112814096 4],SM [LCD [42,14,10,202,130,163] 5517840 3,SL (LCD [14,207,10,202,67,131] 5517840 3) (LCD [14,46,10,202,42,131] 357839376 4)]]],LCD [42,14,10,44,34,12] 1410609680 4],LCD [10,82,42,12,14] 73947563438608 6,LCD [14,46,10,42,82,44] 341062160 4],LCD [14,22,18,12,10] 335819280 4]))
theorem chk_sC_5 : checkSTree 2 4 sched_sC 24 48 40 48 48 0 false 0 0 cert_sC_5 = true := by decide +kernel
def cert_sD_0 : STree := SE (some (SM [SM [SM [SM [SM [SM [SL (LCD [115,259,131,227,10] 22214175109648 6) (LCD [455,519,10,451,227,259] 227668144656 5),SL (LCD [115,259,131,227,10] 22214175109648 6) (LCD [227,514,259,455,10,451] 877933072 4)],SM [SL (SL (SL (LCD [10,231,130,227,115] 1075065360 4) (LCD [130,455,10,258,115,227] 1410609680 4)) (LCD [134,455,10,258,115,227,130] 1448358416 4)) (LCD [134,455,10,258,227,451] 5517840 3),SL (SL (SL (LCD [10,231,130,227,115] 1075065360 4) (LCD [130,455,10,258,115,227] 1410609680 4)) (LCD [134,455,10,258,227,515] 5517840 3)) (LCD [134,455,10,258,227,451] 5517840 3)],SM [SL (SL (SL (LCD [115,258,131,231,10,227] 877933072 4) (LCD [115,258,10,455,131,227] 5517840 3)) (LCD [115,258,10,455,131,227] 5517840 3)) (LCD [10,455,258,451,227] 1075065360 4),SL (SL (SL (LCD [115,258,131,231,10,227] 877933072 4) (LCD [115,258,10,455,131,227] 5517840 3)) (LCD [115,258,10,515,131,455] 5517840 3)) (LCD [10,515,258,451,227,455] 1347695120 4)],SM [SL (SL (SL (LCD [10,259,130,227,115,231] 1347695120 4) (LCD [130,455,10,259,115,227] 224748778000 5)) (LCD [134,455,10,227,115,130] 227935531536 5)) (LCD [134,455,10,227,451] 1128411664 4),SL (LCD [10,519,130,227,115,259] 1410609680 4) (LCD [134,455,10,227,451] 1128411664 4)]],LCD [10,70,66,227] 55182277939728 6],SM [SM [SM [SL (LCD [130,38,10,66,259,34,115] 1695822352 4) (LCD [134,903,34,130,66,259] 5517840 3),SL (LCD [130,38,10,66,259,34,115] 1695822352 4) (LCD [134,903,34,130,66,259] 5517840 3)],SM [SL (LCD [38,519,10,66,34,115] 5517840 3) (LCD [34,515,259,38,10,66] 5517840 3),SL (LCD [226,38,10,66,259,34,115] 1695822352 4) (SL (SL (LCD [226,38,10,66,259,451,34,115] 1985229328 4) (STau (some (LD [SE (some (LCD [450,70,10,130,515,899,66,1026] 1985229328 4)) (some (LCD [14,70,10,130,66,1026] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [450,70,10,130,515,899,66,1026] 1985229328 4)) (some (LCD [14,70,10,130,66,1026] 5517840 3)) none none none none] [])))) (LCD [226,38,10,66,259,451,34,514] 1985229328 4))],SM [SL (LCD [130,38,10,66,34,115] 357892764176 5) (LCD [134,903,34,130,66,451] 5517840 3),LCD [130,38,10,66,34,515] 83014857232 5],LCD [226,38,10,66,258,34] 1158951440 4],SM [SM [SL (LCD [226,38,10,130,34,259,115] 374616592 4) (SL (SL (LCD [226,38,10,130,34,259,115] 374616592 4) (STau (some (LD [SE (some (SM [LCD [70,398,10,1575,258,394] 5517840 3,LCD [66,791,10,258,450,515,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4,STau (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])),LCD [395,70,66,394,258,786] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3])) (some (LCD [14,70,66,515,10,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [70,398,10,1575,258,394] 5517840 3,LCD [66,791,10,258,450,515,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4,STau (some (LD [SE none (some (LCD [14,134,10,786,394,514] 5517840 3)) (some (LCD [14,134,10,786,130,394] 5517840 3)) none (some (LCD [14,134,10,786,394,514] 5517840 3)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,134,10,786,394,514] 5517840 3)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])),LCD [395,70,66,394,258,786] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3])) (some (LCD [14,70,66,515,10,258] 5517840 3)) none none none none] [])))) (SL (STau (some (LD [SE (some (SM [LCD [70,398,10,1575,258,394] 5517840 3,LCD [66,791,10,258,450,515,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4,STau (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])),LCD [395,70,66,394,258,786] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3])) (some (LCD [14,70,66,515,10,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [70,398,10,1575,258,394] 5517840 3,LCD [66,791,10,258,450,515,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4,STau (some (LD [SE none (some (LCD [134,3591,14,398] 12816 2)) (some (LCD [14,134,10,786,130,394] 5517840 3)) none (some (LCD [134,3591,14,398] 12816 2)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [134,3591,14,398] 12816 2)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])),LCD [395,70,66,394,258,786] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3])) (some (LCD [14,70,66,515,10,258] 5517840 3)) none none none none] []))) (LCD [38,903,10,450,34,130] 5517840 3))),SL (LCD [226,38,10,130,34,259,115] 374616592 4) (SL (SL (LCD [226,38,10,130,34,259,115,515] 1985229328 4) (STau (some (LD [SE (some (SM [LCD [66,787,394,1027,258,70] 5517840 3,LCD [395,70,66,394,258,786] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3,LCD [70,398,10,1027,258,394] 5517840 3,LCD [66,791,10,258,450,515,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4])) (some (LCD [14,70,10,1027,66,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [66,787,394,1027,258,70] 5517840 3,LCD [395,70,66,394,258,786] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3,LCD [70,398,10,1027,258,394] 5517840 3,LCD [66,791,10,258,450,515,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4])) (some (LCD [14,70,10,1027,66,258] 5517840 3)) none none none none] [])))) (SL (STau (some (LD [SE (some (SM [LCD [66,787,394,1027,258,70] 5517840 3,LCD [395,70,66,394,258,786] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3,LCD [70,398,10,1027,258,394] 5517840 3,LCD [66,791,10,258,450,515,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4])) (some (LCD [14,70,10,1027,66,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [66,787,394,1027,258,70] 5517840 3,LCD [395,70,66,394,258,786] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3,LCD [70,398,10,1027,258,394] 5517840 3,LCD [66,791,10,258,450,515,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4])) (some (LCD [14,70,10,1027,66,258] 5517840 3)) none none none none] []))) (LCD [38,903,10,450,34,130] 5517840 3)))],SM [SL (LCD [10,259,226,38,34,115] 894710288 4) (SL (SL (LCD [10,259,226,38,34,115,514] 1700016656 4) (STau (some (LD [SE (some (SM [LCD [10,515,66,791,395,1026] 5517840 3,LCD [10,515,450,70,66,394,787] 1700016656 4,LCD [10,515,394,70,396,1575] 5517840 3,LCD [10,515,66,787,1026,70] 5517840 3,LCD [10,515,450,70,66,394,395,786] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3,LCD [70,398,10,515,394,1575] 5517840 3])) (some (SM [LCD [14,70,10,515,66,791] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,515,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2])) none none none none] [])) (some (LD [SE (some (SM [LCD [10,515,66,791,395,1026] 5517840 3,LCD [10,515,450,70,66,394,787] 1700016656 4,LCD [10,515,394,70,396,1575] 5517840 3,LCD [10,515,66,787,1026,70] 5517840 3,LCD [10,515,450,70,66,394,395,786] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3,LCD [70,398,10,515,394,1575] 5517840 3])) (some (SM [LCD [14,70,10,515,66,791] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,515,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2])) none none none none] [])))) (SL (STau (some (LD [SE (some (SM [LCD [10,515,66,791,395,1026] 5517840 3,LCD [10,515,450,70,66,394,787] 1700016656 4,LCD [10,515,394,70,396,1575] 5517840 3,LCD [10,515,66,787,1026,70] 5517840 3,LCD [10,515,450,70,66,394,395,786] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3,LCD [70,398,10,515,394,1575] 5517840 3])) (some (SM [LCD [14,70,10,515,66,791] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,515,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2])) none none none none] [])) (some (LD [SE (some (SM [LCD [10,515,66,791,395,1026] 5517840 3,LCD [10,515,450,70,66,394,787] 1700016656 4,LCD [10,515,394,70,396,1575] 5517840 3,LCD [10,515,66,787,1026,70] 5517840 3,LCD [10,515,450,70,66,394,395,786] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3,LCD [70,398,10,515,394,1575] 5517840 3])) (some (SM [LCD [14,70,10,515,66,791] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,515,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2])) none none none none] []))) (STau (some (LD [SE (some (LCD [70,454,10,515,66,450] 341062160 4)) (some (LCD [14,70,10,515,66,454] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [70,454,10,515,66,450] 341062160 4)) (some (LCD [14,70,10,515,66,454] 5517840 3)) none none none none] []))))),SL (LCD [10,259,226,38,34,115] 894710288 4) (SL (SL (LCD [38,519,10,259,34,115] 5517840 3) (LCD [38,519,10,259,34,515] 5517840 3)) (LCD [38,519,10,259,34,515] 5517840 3))],SM [SL (LCD [38,519,115,515,10,34,226] 1700016656 4) (SL (SL (LCD [38,519,34,258,115,515] 5517840 3) (STau (some (LD [SE (some (SM [LCD [70,1031,66,514,394,787] 5517840 3,LCD [70,1031,66,514,396,1575] 5517840 3,STau (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])),LCD [70,1031,66,394,786,1027] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3,LCD [1031,1575,70,398] 12816 2,LCD [70,1031,66,514,395,1027] 5517840 3])) (some (LCD [14,70,10,1031,66,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [70,1031,66,514,394,787] 5517840 3,LCD [70,1031,66,514,396,1575] 5517840 3,STau (some (LD [SE none (some (LCD [14,134,10,786,394,514] 5517840 3)) (some (LCD [14,134,10,786,130,394] 5517840 3)) none (some (LCD [14,134,10,786,394,514] 5517840 3)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,134,10,786,394,514] 5517840 3)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])),LCD [70,1031,66,394,786,1027] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3,LCD [1031,1575,70,398] 12816 2,LCD [70,1031,66,514,395,1027] 5517840 3])) (some (LCD [14,70,10,1031,66,258] 5517840 3)) none none none none] [])))) (SL (STau (some (LD [SE (some (SM [LCD [70,1031,66,514,394,787] 5517840 3,LCD [70,1031,66,514,396,1575] 5517840 3,STau (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])),LCD [70,1031,66,394,786,1027] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3,LCD [1031,1575,70,398] 12816 2,LCD [70,1031,66,514,395,1027] 5517840 3])) (some (LCD [14,70,10,1031,66,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [70,1031,66,514,394,787] 5517840 3,LCD [70,1031,66,514,396,1575] 5517840 3,STau (some (LD [SE none (some (LCD [134,3591,14,398] 12816 2)) (some (LCD [14,134,10,786,130,394] 5517840 3)) none (some (LCD [134,3591,14,398] 12816 2)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [134,3591,14,398] 12816 2)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])),LCD [70,1031,66,394,786,1027] 5517840 3,LCD [70,398,10,394,66,258] 5517840 3,LCD [1031,1575,70,398] 12816 2,LCD [70,1031,66,514,395,1027] 5517840 3])) (some (LCD [14,70,10,1031,66,258] 5517840 3)) none none none none] []))) (LCD [38,903,10,450,34,130] 5517840 3))),SL (LCD [226,38,10,130,34,115] 91607937552 5) (SL (SL (LCD [226,38,10,130,34,258,115] 374616592 4) (STau (some (LD [SE (some (SM [LCD [70,398,10,394,66,258] 5517840 3,LCD [70,398,10,1575,258,394] 5517840 3,LCD [66,791,10,258,450,514,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4,STau (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])),LCD [394,514,395,70,258,786] 5517840 3])) (some (LCD [14,70,66,514,10,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [70,398,10,394,66,258] 5517840 3,LCD [70,398,10,1575,258,394] 5517840 3,LCD [66,791,10,258,450,514,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4,STau (some (LD [SE none (some (LCD [14,134,10,786,394,514] 5517840 3)) (some (LCD [14,134,10,786,130,394] 5517840 3)) none (some (LCD [14,134,10,786,394,514] 5517840 3)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,134,10,786,394,514] 5517840 3)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])),LCD [394,514,395,70,258,786] 5517840 3])) (some (LCD [14,70,66,514,10,258] 5517840 3)) none none none none] [])))) (SL (STau (some (LD [SE (some (SM [LCD [70,398,10,394,66,258] 5517840 3,LCD [70,398,10,1575,258,394] 5517840 3,LCD [66,791,10,258,450,514,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4,STau (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [134,398,10,396,130,394] 5517840 3)) (some (LCD [14,134,10,786,394,514] 5517840 3)) none none none none] [])),LCD [394,514,395,70,258,786] 5517840 3])) (some (LCD [14,70,66,514,10,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [70,398,10,394,66,258] 5517840 3,LCD [70,398,10,1575,258,394] 5517840 3,LCD [66,791,10,258,450,514,395] 374616592 4,LCD [450,70,10,258,66,395,394,787] 1985229328 4,LCD [258,787,394,70,10,66,396] 911487504 4,STau (some (LD [SE none (some (LCD [134,3591,14,398] 12816 2)) (some (LCD [14,134,10,786,130,394] 5517840 3)) none (some (LCD [134,3591,14,398] 12816 2)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [134,3591,14,398] 12816 2)) (some (LCD [14,134,10,786,130,394] 5517840 3))] [])),LCD [394,514,395,70,258,786] 5517840 3])) (some (LCD [14,70,66,514,10,258] 5517840 3)) none none none none] []))) (LCD [38,903,10,450,34,130] 5517840 3)))],SM [SL (LCD [226,38,10,258,115,34] 1158951440 4) (SL (SL (LCD [226,515,10,258,115,38,34] 1179922960 4) (STau (some (LD [SE (some (SM [LCD [394,1027,514,1575,10,787,66,396] 1985229328 4,LCD [66,787,10,394,514,70,450,1027] 1985229328 4,LCD [395,70,66,394,450,786,10,514] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3,LCD [70,398,10,514,394,1575] 5517840 3,LCD [66,791,10,514,70,395,450] 91893150224 5,LCD [450,1027,514,787,10,394,66] 1448358416 4])) (some (SM [LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3])) none none none none] [])) (some (LD [SE (some (SM [LCD [394,1027,514,1575,10,787,66,396] 1985229328 4,LCD [66,787,10,394,514,70,450,1027] 1985229328 4,LCD [395,70,66,394,450,786,10,514] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3,LCD [70,398,10,514,394,1575] 5517840 3,LCD [66,791,10,514,70,395,450] 91893150224 5,LCD [450,1027,514,787,10,394,66] 1448358416 4])) (some (SM [LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3])) none none none none] [])))) (SL (STau (some (LD [SE (some (SM [LCD [394,1027,514,1575,10,787,66,396] 1985229328 4,LCD [66,787,10,394,514,70,450,1027] 1985229328 4,LCD [395,70,66,394,450,786,10,514] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3,LCD [70,398,10,514,394,1575] 5517840 3,LCD [66,791,10,514,70,395,450] 91893150224 5,LCD [450,1027,514,787,10,394,66] 1448358416 4])) (some (SM [LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3])) none none none none] [])) (some (LD [SE (some (SM [LCD [394,1027,514,1575,10,787,66,396] 1985229328 4,LCD [66,787,10,394,514,70,450,1027] 1985229328 4,LCD [395,70,66,394,450,786,10,514] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3,LCD [70,398,10,514,394,1575] 5517840 3,LCD [66,791,10,514,70,395,450] 91893150224 5,LCD [450,1027,514,787,10,394,66] 1448358416 4])) (some (SM [LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3])) none none none none] []))) (STau (some (LD [SE (some (LCD [70,454,10,898,66,450] 341062160 4)) (some (LCD [14,70,10,514,66,454] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [70,454,10,898,66,450] 341062160 4)) (some (LCD [14,70,10,514,66,454] 5517840 3)) none none none none] []))))),SL (LCD [226,38,10,258,115,34] 1158951440 4) (SL (SL (LCD [226,38,10,258,115,34] 1158951440 4) (STau (some (LD [SE (some (SM [LCD [70,398,10,514,394,1575] 5517840 3,LCD [66,791,10,514,70,395,450] 91893150224 5,LCD [450,70,514,787,10,394,66] 1448358416 4,LCD [394,70,514,1575,10,787,66,396] 1985229328 4,LCD [66,787,10,394,514,70,450,396] 1985229328 4,LCD [395,70,66,394,450,786,10,514] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3])) (some (SM [LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3])) none none none none] [])) (some (LD [SE (some (SM [LCD [70,398,10,514,394,1575] 5517840 3,LCD [66,791,10,514,70,395,450] 91893150224 5,LCD [450,70,514,787,10,394,66] 1448358416 4,LCD [394,70,514,1575,10,787,66,396] 1985229328 4,LCD [66,787,10,394,514,70,450,396] 1985229328 4,LCD [395,70,66,394,450,786,10,514] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3])) (some (SM [LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3])) none none none none] [])))) (SL (STau (some (LD [SE (some (SM [LCD [70,398,10,514,394,1575] 5517840 3,LCD [66,791,10,514,70,395,450] 91893150224 5,LCD [450,70,514,787,10,394,66] 1448358416 4,LCD [394,70,514,1575,10,787,66,396] 1985229328 4,LCD [66,787,10,394,514,70,450,396] 1985229328 4,LCD [395,70,66,394,450,786,10,514] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3])) (some (SM [LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3])) none none none none] [])) (some (LD [SE (some (SM [LCD [70,398,10,514,394,1575] 5517840 3,LCD [66,791,10,514,70,395,450] 91893150224 5,LCD [450,70,514,787,10,394,66] 1448358416 4,LCD [394,70,514,1575,10,787,66,396] 1985229328 4,LCD [66,787,10,394,514,70,450,396] 1985229328 4,LCD [395,70,66,394,450,786,10,514] 1985229328 4,LCD [70,398,10,394,66,786] 5517840 3])) (some (SM [LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3])) none none none none] []))) (STau (some (LD [SE (some (LCD [70,454,10,898,66,450] 341062160 4)) (some (LCD [14,70,10,514,66,454] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [70,454,10,898,66,450] 341062160 4)) (some (LCD [14,70,10,514,66,454] 5517840 3)) none none none none] [])))))]]]],SM [SM [LCD [38,455,10,34,227] 17498837520 5,SM [SM [LCD [130,38,10,66,227,34,515] 1695822352 4,SL (SL (SL (STau (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])))) (SL (STau (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [62,262,58,258,130,451] 5517840 3)) (some (LCD [14,70,62,262] 12816 2)) none none none none] [])) (some (LD [SE (some (LCD [62,262,58,258,130,451] 5517840 3)) (some (LCD [14,70,62,262] 12816 2)) none none none none] []))))) (LCD [38,134,10,66,34,130,227] 425542824464 5)],LCD [227,38,10,66,34,258] 1410609680 4,SM [SL (SL (SL (STau (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])))) (SL (STau (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] []))) (LCD [10,450,130,38,34,515,66,227] 1985229328 4))) (LCD [38,134,66,259,34,130,515] 1683239440 4),SL (SL (SL (STau (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])))) (SL (STau (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,258] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [62,262,58,258,130,451] 5517840 3)) (some (LCD [14,70,62,262] 12816 2)) none none none none] [])) (some (LD [SE (some (LCD [62,262,58,258,130,451] 5517840 3)) (some (LCD [14,70,62,262] 12816 2)) none none none none] []))))) (LCD [38,134,66,259,34,130] 341062160 4)],SM [SL (LCD [38,519,10,66,34,227] 341062160 4) (LCD [10,450,34,515,227,38] 5517840 3),SL (SL (SL (LCD [227,38,10,66,34,115,131] 1683239440 4) (STau (some (LD [SE (some (LCD [62,70,130,227,58,451] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,451] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])))) (SL (STau (some (LD [SE (some (LCD [62,70,130,227,58,451] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,130,227,58,451] 72626704 4)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [62,70,10,130,58,451] 356550717968 5)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,10,130,58,451] 356550717968 5)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] []))))) (SL (SL (STau (some (LD [SE (some (LCD [62,70,10,130,58,451] 356550717968 5)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,10,130,58,451] 356550717968 5)) (some (LCD [14,70,10,130,58,62] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [62,70,58,1026,10,130,451] 1700016656 4)) (some (LCD [14,70,10,130,58,1026] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,70,58,1026,10,130,451] 1700016656 4)) (some (LCD [14,70,10,130,58,1026] 5517840 3)) none none none none] [])))) (LCD [10,450,227,38,34,514] 5517840 3))]]],SM [SM [SM [SL (SL (LCD [10,115,58,131,226] 73947563438608 6) (LCD [58,903,515,131,451,10,226] 1698894352 4)) (LCD [58,903,515,10,226,451] 362174157328 5),SL (SL (LCD [10,115,58,131,226] 73947563438608 6) (LCD [58,903,10,226,131,451] 81911886352 5)) (LCD [58,903,10,226,451] 21178790064656 6)],SM [SL (LCD [10,519,58,130,226,259] 1410609680 4) (LCD [226,134,10,451,58,130,515] 1649685008 4),SL (SL (LCD [10,115,58,130,259,226] 91608737395216 6) (SL (LCD [226,134,10,115,58,130] 1112814096 4) (STau (some (LD [SE (some (LCD [62,262,58,258,10,60,450,515] 1985229328 4)) (some (LCD [14,62,58,258,450,515] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,262,58,258,10,60,450,515] 1985229328 4)) (some (LCD [14,62,58,258,450,515] 5517840 3)) none none none none] []))))) (SL (SL (STau (some (LD [SE (some (LCD [62,262,58,258,10,60,450,515] 1985229328 4)) (some (LCD [14,62,58,258,450,515] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,262,58,258,10,60,450,515] 1985229328 4)) (some (LCD [14,62,58,258,450,515] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (LCD [62,262,58,258,10,60,450,515] 1985229328 4)) (some (LCD [14,62,58,258,450,515] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [62,262,58,258,10,60,450,515] 1985229328 4)) (some (LCD [14,62,58,258,450,515] 5517840 3)) none none none none] [])))) (LCD [226,134,10,451,58,130,514] 1649685008 4))],SM [SL (LCD [58,131,226,259,10] 57329559286288 6) (LCD [58,519,226,259,10,451] 1410609680 4),SL (LCD [58,131,226,259,10] 57329559286288 6) (LCD [58,514,226,259,10,903,451] 1683239440 4)],SM [SL (SL (LCD [10,115,58,130,226] 18930576239112720 7) (LCD [226,134,10,258,58,130] 5517840 3)) (LCD [226,134,10,258,58,130] 5517840 3),SL (SL (LCD [10,115,58,130,226] 18930576239112720 7) (LCD [134,519,10,258,58,451] 5517840 3)) (LCD [134,519,10,258,58,451] 5517840 3)]],LCD [10,70,66,226,58] 1075065360 4]],SM [LCD [10,62,58,60,227] 21114365555216 6,LCD [38,62,34,60,10,226,58] 1448358416 4],SM [LCD [38,62,10,58,34,60] 5517840 3,SM [LCD [62,455,10,451,66,226] 5517840 3,SM [LCD [10,58,226,60,62,258] 297447469584 5,LCD [58,259,130,62,10,60,226] 1448358416 4,LCD [259,62,10,58,226,60] 361100358160 5,LCD [130,62,10,58,60,226] 296675848720 5]]],SM [SM [SM [LCD [10,259,58,114,227] 1387973185914286608 8,SM [SL (LCD [58,227,114,131,10,259] 88047704355344 6) (LCD [10,118,58,259,114,519,227] 1649685008 4),SL (LCD [58,227,114,131,10,259] 88047704355344 6) (LCD [10,118,58,259,114,514,227] 1649685008 4)],SM [SL (SL (LCD [58,455,10,114,227] 21178790064656 6) (LCD [58,134,10,258,114,451,227] 1683239440 4)) (LCD [118,134,258,451,58,114,227] 1700016656 4),SL (SL (LCD [58,455,10,114,227] 21178790064656 6) (LCD [134,519,10,258,227,515] 5517840 3)) (LCD [118,134,114,519,258,451] 5517840 3)],SM [SL (LCD [58,258,114,131,10,227] 361652040208 5) (LCD [10,118,58,258,114,227,451] 1683239440 4),SL (LCD [58,258,114,131,10,227] 361652040208 5) (LCD [10,118,58,258,114,227,451] 1683239440 4)]],SM [LCD [114,70,10,227,58,66,259] 1649685008 4,LCD [114,70,10,130,58,66] 5517840 3,LCD [114,70,10,227,58,66,258] 1649685008 4,LCD [114,70,10,130,58,66] 5517840 3]],LCD [10,38,34,114,58,226] 877933072 4],SM [LCD [10,58,34,38,114,227] 349003067920 5,SM [LCD [10,58,114,62,451] 57458881016336 6,LCD [62,70,10,58,66,114] 91603743248 5]],SM [SM [LCD [62,70,10,60,58,66] 5517840 3,SM [SM [SL (LCD [114,62,58,130,227,10,259] 1695822352 4) (LCD [62,118,10,60,58,130] 5517840 3),SL (LCD [10,519,58,114,259,130,227] 1698894352 4) (LCD [62,118,10,60,58,130] 5517840 3)],SM [SL (LCD [114,62,58,131,10,259] 356789793296 5) (LCD [62,118,10,60,58,514] 341062160 4),SL (LCD [114,62,58,131,10,259] 356789793296 5) (LCD [62,519,10,60,58,118] 5517840 3)],SM [SL (LCD [114,62,58,130,227,10,60] 1695822352 4) (LCD [62,118,10,258,58,130] 5517840 3),SL (LCD [114,62,58,130,227,10,60] 1695822352 4) (LCD [62,118,10,258,58,130] 5517840 3)],SM [SL (LCD [114,62,58,131,10,258] 357863535120 5) (LCD [62,118,10,60,58,258] 72626704 4),SL (LCD [114,62,58,131,10,258] 357863535120 5) (LCD [62,118,10,60,58,258] 72626704 4)]]],LCD [38,62,10,58,114,60,34] 3531843187216 6]],SM [SM [SM [LCD [22,455,10,227,18] 335819280 4,SM [SM [SL (LCD [22,519,18,515,10,66] 5517840 3) (LCD [22,70,10,227,18,66] 5517840 3),SL (LCD [115,22,10,227,18,130] 1112814096 4) (LCD [22,70,10,227,18,66] 5517840 3)],LCD [10,227,18,22,66,258] 349003067920 5,LCD [10,227,18,22,66,130,259] 417691087376 5,SM [LCD [22,519,10,227,18,66] 5517840 3,SL (LCD [115,22,10,227,18,66] 1410609680 4) (LCD [22,70,10,227,18,66] 5517840 3)]]],SM [LCD [22,70,10,34,18,66] 13225964048 5,SM [SM [SL (LCD [10,226,115,22,18,34,130] 1683239440 4) (SL (SL (STau (some (LD [SE (some (SM [LCD [38,398,10,450,34,258] 5517840 3,LCD [10,450,34,258,66,515,395,38] 1985229328 4,LCD [10,450,34,258,66,395,394,787] 1985229328 4,LCD [38,1575,10,66,34,258] 5517840 3,LCD [10,450,394,38,34,258,66] 1448358416 4,LCD [10,450,34,258,66,394,395,786] 1985229328 4,LCD [38,398,34,394,66,258] 5517840 3])) (some (LCD [14,38,10,66,34,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [38,398,10,450,34,258] 5517840 3,LCD [10,450,34,258,66,515,395,38] 1985229328 4,LCD [10,450,34,258,66,395,394,787] 1985229328 4,LCD [38,1575,10,66,34,258] 5517840 3,LCD [10,450,394,38,34,258,66] 1448358416 4,LCD [10,450,34,258,66,394,395,786] 1985229328 4,LCD [38,398,34,394,66,258] 5517840 3])) (some (LCD [14,38,10,66,34,258] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (SM [LCD [38,398,10,450,34,258] 5517840 3,LCD [10,450,34,258,66,515,395,38] 1985229328 4,LCD [10,450,34,258,66,395,394,787] 1985229328 4,LCD [38,1575,10,66,34,258] 5517840 3,LCD [10,450,394,38,34,258,66] 1448358416 4,LCD [10,450,34,258,66,394,395,786] 1985229328 4,LCD [38,398,34,394,66,258] 5517840 3])) (some (LCD [14,38,10,66,34,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [38,398,10,450,34,258] 5517840 3,LCD [10,450,34,258,66,515,395,38] 1985229328 4,LCD [10,450,34,258,66,395,394,787] 1985229328 4,LCD [38,1575,10,66,34,258] 5517840 3,LCD [10,450,394,38,34,258,66] 1448358416 4,LCD [10,450,34,258,66,394,395,786] 1985229328 4,LCD [38,398,34,394,66,258] 5517840 3])) (some (LCD [14,38,10,66,34,258] 5517840 3)) none none none none] [])))) (LCD [22,903,34,259,18,130] 5517840 3)),SL (LCD [10,226,115,22,18,34,130] 1683239440 4) (LCD [10,226,515,22,18,130,34] 1448358416 4)],SM [SL (LCD [10,226,18,259,115,22] 5517840 3) (SL (SL (STau (some (LD [SE (some (LCD [10,450,34,515,66,38,1026] 1448358416 4)) (some (LCD [14,38,10,66,34,515] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [10,450,34,515,66,38,1026] 1448358416 4)) (some (LCD [14,38,10,66,34,515] 5517840 3)) none none none none] []))) (LCD [10,226,18,259,34,22,514] 1448358416 4)) (LCD [10,226,18,259,34,22,514] 1448358416 4)),LCD [22,519,18,259,10,34] 89403920 4],SM [LCD [10,226,18,130,34,22,515] 1448358416 4,SL (LCD [10,226,115,22,18,34,130] 1683239440 4) (SL (SL (STau (some (LD [SE (some (SM [LCD [38,398,34,394,66,258] 5517840 3,LCD [38,398,10,450,34,258] 5517840 3,LCD [10,450,34,258,66,514,395,38] 1985229328 4,LCD [10,450,34,258,66,395,394,787] 1985229328 4,LCD [38,1575,10,66,34,258] 5517840 3,LCD [10,450,394,38,34,258,66] 1448358416 4,LCD [10,450,34,258,66,394,395,786] 1985229328 4])) (some (LCD [14,38,10,66,34,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [38,398,34,394,66,258] 5517840 3,LCD [38,398,10,450,34,258] 5517840 3,LCD [10,450,34,258,66,514,395,38] 1985229328 4,LCD [10,450,34,258,66,395,394,787] 1985229328 4,LCD [38,1575,10,66,34,258] 5517840 3,LCD [10,450,394,38,34,258,66] 1448358416 4,LCD [10,450,34,258,66,394,395,786] 1985229328 4])) (some (LCD [14,38,10,66,34,258] 5517840 3)) none none none none] []))) (STau (some (LD [SE (some (SM [LCD [38,398,34,394,66,258] 5517840 3,LCD [38,398,10,450,34,258] 5517840 3,LCD [10,450,34,258,66,514,395,38] 1985229328 4,LCD [10,450,34,258,66,395,394,787] 1985229328 4,LCD [38,1575,10,66,34,258] 5517840 3,LCD [10,450,394,38,34,258,66] 1448358416 4,LCD [10,450,34,258,66,394,395,786] 1985229328 4])) (some (LCD [14,38,10,66,34,258] 5517840 3)) none none none none] [])) (some (LD [SE (some (SM [LCD [38,398,34,394,66,258] 5517840 3,LCD [38,398,10,450,34,258] 5517840 3,LCD [10,450,34,258,66,514,395,38] 1985229328 4,LCD [10,450,34,258,66,395,394,787] 1985229328 4,LCD [38,1575,10,66,34,258] 5517840 3,LCD [10,450,394,38,34,258,66] 1448358416 4,LCD [10,450,34,258,66,394,395,786] 1985229328 4])) (some (LCD [14,38,10,66,34,258] 5517840 3)) none none none none] [])))) (LCD [22,903,34,899,18,130] 5517840 3))],LCD [10,226,18,258,22,34] 288924774928 5]]],LCD [22,62,10,58,18] 335819280 4,LCD [10,60,18,22,58] 211564114448 5,SM [SM [LCD [22,70,34,227,18,66] 341062160 4,SM [LCD [18,259,10,34,227,22,114] 1448358416 4,LCD [114,22,10,34,130,227,18] 1179922960 4,LCD [114,22,10,34,227,18,258] 1695822352 4,LCD [114,22,10,34,130,227,18] 1179922960 4]],SM [LCD [22,455,10,226,18,66] 5517840 3,SM [SM [SL (SL (SL (STau (some (LD [SE (some (LCD [38,230,10,259,34,226] 341062160 4)) (some (LCD [14,230,10,259,34,226] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [38,230,10,259,34,226] 341062160 4)) (some (LCD [14,230,10,259,34,226] 5517840 3)) none none none none] []))) (LCD [22,118,10,131,18,114] 341062160 4)) (LCD [22,118,10,131,18,114] 341062160 4)) (LCD [22,118,10,226,18,903] 5517840 3),SL (SL (SL (STau (some (LD [SE (some (LCD [38,230,10,259,34,226] 341062160 4)) (some (LCD [14,230,10,259,34,226] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [38,230,10,259,34,226] 341062160 4)) (some (LCD [14,230,10,259,34,226] 5517840 3)) none none none none] []))) (LCD [22,118,10,131,18,114] 341062160 4)) (LCD [22,118,10,131,18,515] 5517840 3)) (LCD [22,118,10,226,18,515] 5517840 3)],SM [SL (SL (SL (STau (some (LD [SE (some (LCD [38,230,10,450,34,226] 341062160 4)) (some (LCD [14,230,10,450,34,226] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [38,230,10,450,34,226] 341062160 4)) (some (LCD [14,230,10,450,34,226] 5517840 3)) none none none none] []))) (LCD [22,118,10,226,18,114] 341062160 4)) (LCD [22,118,10,226,18,114] 341062160 4)) (LCD [22,118,10,226,18,114] 341062160 4),SL (LCD [18,519,10,130,226,114,259] 1695822352 4) (LCD [22,118,10,226,18,515] 5517840 3)],LCD [114,22,10,226,18,259] 357892764176 5,SM [LCD [22,519,10,226,18,114] 341062160 4,SL (SL (SL (STau (some (LD [SE (some (LCD [38,230,10,450,34,226] 341062160 4)) (some (LCD [14,230,10,450,34,226] 5517840 3)) none none none none] [])) (some (LD [SE (some (LCD [38,230,10,450,34,226] 341062160 4)) (some (LCD [14,230,10,450,34,226] 5517840 3)) none none none none] []))) (LCD [22,118,10,226,18,258] 5517840 3)) (LCD [22,118,10,226,18,258] 5517840 3)) (LCD [22,118,10,226,18,258] 5517840 3)]]]],SM [LCD [58,22,10,114,18,227] 1410609680 4,SM [LCD [22,70,34,114,18,58] 341062160 4,SM [LCD [58,22,10,34,18,258] 5517840 3,LCD [58,22,114,259,10,18,130] 1700016656 4,LCD [18,259,58,22,10,34] 5517840 3,LCD [58,22,10,34,18,114,130] 1683239440 4]]],LCD [22,62,18,58,114,60] 5517840 3,LCD [22,62,10,58,18,60] 5517840 3]])) (some (SM [SM [SM [SM [SM [SM [SL (LCD [10,14,131,227,115,259] 1079259664 4) (LCD [14,455,10,519,227,451] 5517840 3),SL (LCD [10,14,131,227,115,259] 1079259664 4) (LCD [14,455,227,514,10,451] 5517840 3)],SM [SL (SL (SL (LCD [14,231,10,115,227] 1128411664 4) (LCD [14,455,10,258,115,227] 5517840 3)) (LCD [14,455,10,258,115,227] 5517840 3)) (LCD [14,455,10,258,227,451] 5517840 3),SL (SL (SL (LCD [14,231,10,115,227] 1128411664 4) (LCD [14,455,10,258,115,227] 5517840 3)) (LCD [14,455,10,258,115,227] 5517840 3)) (LCD [14,455,10,258,227,451] 5517840 3)],SM [SL (LCD [115,258,10,14,131,227] 5517840 3) (LCD [14,455,258,451,10,227] 5517840 3),SL (LCD [115,258,10,14,131,227] 5517840 3) (LCD [14,455,10,515,227,258] 5517840 3)],SM [SL (LCD [130,14,10,259,115,227] 224748778000 5) (LCD [14,455,10,259,227,451] 5517840 3),SL (LCD [14,519,10,259,115,227,130] 370245120528 5) (LCD [14,455,10,259,227,451] 5517840 3)]],LCD [14,70,10,66,227] 1128411664 4],LCD [14,38,10,34,226] 3586599825936 6],SM [LCD [14,38,10,34,227] 12919779856 5,LCD [10,14,58,226] 55182277939728 6],LCD [14,62,10,58,60] 17498837520 5,SM [LCD [14,62,10,58,34,60] 5517840 3,LCD [14,62,10,58,226,60] 5517840 3],SM [SM [SM [LCD [114,14,10,227,259,58] 297246274064 5,SM [SL (LCD [114,14,10,227,131,58,259] 434685227536 5) (LCD [14,118,451,519,58,114,227] 1683239440 4),SL (LCD [114,14,10,227,131,58,259] 434685227536 5) (LCD [14,118,10,451,58,259,227,114] 237906440720 5)],SM [SL (SL (LCD [58,455,114,14,10,227] 341062160 4) (LCD [14,134,10,258,58,227,114] 1448358416 4)) (LCD [14,118,58,134,258,451] 5517840 3),SL (SL (LCD [58,455,114,14,10,227] 341062160 4) (LCD [14,519,10,258,58,227] 5517840 3)) (LCD [14,519,118,134] 12816 2)],SM [SL (LCD [58,258,114,14,10,131,227] 1683239440 4) (LCD [14,118,58,258,10,451,114] 1448358416 4),SL (LCD [58,258,114,14,10,131,227] 1683239440 4) (LCD [14,118,58,258,10,451,114] 1448358416 4)]],SM [LCD [14,70,58,66,10,259] 5517840 3,LCD [14,70,10,130,58,66] 5517840 3,LCD [14,70,58,66,10,258] 5517840 3,LCD [14,70,10,130,58,66] 5517840 3]],LCD [14,38,58,226,10,34] 5517840 3],SM [LCD [14,38,10,227,34,114] 5517840 3,SM [LCD [14,62,10,58,114,451] 87309824528 5,LCD [14,70,10,62,66,114] 5517840 3]],LCD [14,62,10,60,58] 335819280 4],SM [SM [SM [SM [LCD [14,455,10,18,259,227] 14261957136 5,LCD [14,455,10,18,130,227] 20904985899536 6,LCD [14,455,10,18,258,227] 87279481360 5,LCD [14,455,18,259,10,130,227] 1683239440 4],LCD [227,14,18,66,10] 20968905126416 6],LCD [14,38,10,226,18] 335819280 4],LCD [14,62,10,18,58] 20903912157712 6,LCD [14,62,10,60,18,58] 5517840 3,SM [LCD [14,38,10,227,18,114] 72626704 4,LCD [10,226,114,14,18] 54100015198736 6],LCD [10,114,18,14,58] 1110716944 4,LCD [14,62,18,58,10,114,60] 1700016656 4,LCD [14,62,10,58,18,60] 5517840 3]])) none none none none
theorem chk_sD_0 : checkSTree 3 4 sched_sD 24 48 0 8 48 0 false 0 0 cert_sD_0 = true := by decide +kernel
def cert_sD_1 : STree := SE (some (SM [SM [SM [SM [SM [SM [SL (LCD [115,259,131,227,10] 22214175109648 6) (LCD [455,519,10,451,227,259] 227668144656 5),SL (LCD [115,259,131,227,10] 22214175109648 6) (LCD [227,514,259,455,10,451] 877933072 4)],SM [SL (SL (SL (STau (some (LCD [10,231,130,227,115] 1075065360 4)) (some (LD [SE none none none none (some (LCD [258,903,10,14,227,451] 1410609680 4)) (some (LCD [14,903,10,227,451] 1128411664 4))] []))) (LCD [130,455,10,258,115,227] 1410609680 4)) (LCD [134,455,10,258,115,227,130] 1448358416 4)) (LCD [134,455,10,258,227,451] 5517840 3),SL (SL (SL (STau (some (LCD [10,231,130,227,115] 1075065360 4)) (some (LD [SE none none none none (some (LCD [258,903,10,14,227,451] 1410609680 4)) (some (LCD [14,903,10,227,451] 1128411664 4))] []))) (LCD [130,455,10,258,115,227] 1410609680 4)) (LCD [134,455,10,258,227,515] 5517840 3)) (LCD [134,455,10,258,227,451] 5517840 3)],SM [SL (SL (SL (STau (some (LCD [115,258,131,231,10,227] 877933072 4)) (some (LD [SE none none none none (some (LCD [227,514,10,14,451,903] 5517840 3)) (some (LCD [14,903,227,514,10,259] 5517840 3))] []))) (LCD [115,258,10,455,131,227] 5517840 3)) (LCD [115,258,10,455,131,227] 5517840 3)) (LCD [10,455,258,451,227] 1075065360 4),SL (SL (SL (STau (some (LCD [115,258,131,231,10,227] 877933072 4)) (some (LD [SE none none none none (some (LCD [227,514,10,14,451,903] 5517840 3)) (some (LCD [14,903,227,514,10,259] 5517840 3))] []))) (LCD [115,258,10,455,131,227] 5517840 3)) (LCD [115,258,10,515,131,455] 5517840 3)) (LCD [10,515,258,451,227,455] 1347695120 4)],SM [SL (SL (SL (STau (some (LCD [10,259,130,227,115,231] 1347695120 4)) (some (LD [SE none none none none (some (LCD [258,903,10,515,14,227,451] 229332103696 5)) (some (LCD [14,903,10,515,227,451] 5517840 3))] []))) (LCD [130,455,10,259,115,227] 224748778000 5)) (LCD [134,455,10,227,115,130] 227935531536 5)) (LCD [134,455,10,227,451] 1128411664 4),SL (LCD [10,519,130,227,115,259] 1410609680 4) (LCD [134,455,10,227,451] 1128411664 4)]],LCD [10,70,66,227] 55182277939728 6],SM [SM [SM [SL (LCD [130,38,10,66,259,34,115] 1695822352 4) (LCD [134,903,34,130,66,259] 5517840 3),SL (LCD [130,38,10,66,259,34,115] 1695822352 4) (LCD [134,903,34,130,66,259] 5517840 3)],SM [SL (LCD [38,519,10,66,34,115] 5517840 3) (LCD [34,515,259,38,10,66] 5517840 3),SL (LCD [226,38,10,66,259,34,115] 1695822352 4) (SL (SL (LCD [226,38,10,66,259,451,34,115] 1985229328 4) (STau (some (LD [SE none (some (LCD [14,70,10,130,66,1026] 5517840 3)) (some (LCD [14,70,10,130,66,450,1026] 1683239440 4)) none (some (LCD [14,70,10,130,66,1026] 5517840 3)) (some (LCD [14,70,10,130,66,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,66,1026] 5517840 3)) (some (LCD [14,70,10,130,66,12] 5517840 3))] [])))) (LCD [226,38,10,66,259,451,34,514] 1985229328 4))],SM [SL (LCD [130,38,10,66,34,115] 357892764176 5) (LCD [134,903,34,130,66,451] 5517840 3),LCD [130,38,10,66,34,515] 83014857232 5],LCD [226,38,10,66,258,34] 1158951440 4],SM [SM [SL (LCD [226,38,10,130,34,259,115] 374616592 4) (SL (SL (LCD [226,38,10,130,34,259,115] 374616592 4) (STau (some (LD [SE none (some (LCD [14,70,66,515,10,258] 5517840 3)) (some (LCD [14,70,10,66,258] 1128411664 4)) none (some (LCD [14,70,66,515,10,258] 5517840 3)) (some (LCD [14,70,66,12,10,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,66,515,10,258] 5517840 3)) (some (LCD [14,70,66,12,10,258] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,70,66,515,10,258] 5517840 3)) (some (LCD [70,1799,10,14,66,258] 5517840 3)) none (some (LCD [14,70,66,515,10,258] 5517840 3)) (some (LCD [70,1799,10,14,66,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,66,515,10,258] 5517840 3)) (some (LCD [70,1799,10,14,66,258] 5517840 3))] []))) (LCD [38,903,10,450,34,130] 5517840 3))),SL (LCD [226,38,10,130,34,259,115] 374616592 4) (SL (SL (LCD [226,38,10,130,34,259,115,515] 1985229328 4) (STau (some (LD [SE none (some (LCD [14,70,10,1027,66,258] 5517840 3)) (some (LCD [14,70,10,1027,66,258] 5517840 3)) none (some (LCD [14,70,10,1027,66,258] 5517840 3)) (some (LCD [14,70,10,1027,66,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,1027,66,258] 5517840 3)) (some (LCD [14,70,10,1027,66,258] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,70,10,1027,66,258] 5517840 3)) (some (LCD [70,1799,10,1027,66,258] 5517840 3)) none (some (LCD [14,70,10,1027,66,258] 5517840 3)) (some (LCD [70,1799,10,1027,66,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,1027,66,258] 5517840 3)) (some (LCD [70,1799,10,1027,66,258] 5517840 3))] []))) (LCD [38,903,10,450,34,130] 5517840 3)))],SM [SL (LCD [10,259,226,38,34,115] 894710288 4) (SL (SL (LCD [10,259,226,38,34,115,514] 1700016656 4) (STau (some (LD [SE none (some (SM [LCD [14,70,10,515,66,791] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,515,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2])) (some (LCD [14,70,10,515,66,450] 72626704 4)) none (some (LCD [14,70,10,515,66,12] 5517840 3)) (some (LCD [14,70,10,515,66,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,515,66,12] 5517840 3)) (some (LCD [14,70,10,515,66,12] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (SM [LCD [14,70,10,515,66,791] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,515,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2])) (some (LCD [14,70,10,515,66,450] 72626704 4)) none (some (LCD [14,70,10,515,66,12] 5517840 3)) (some (LCD [14,70,10,515,66,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,515,66,12] 5517840 3)) (some (LCD [14,70,10,515,66,12] 5517840 3))] []))) (STau (some (LD [SE none (some (SM [LCD [14,70,10,515,66,791] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,515,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,515,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2])) (some (LCD [14,70,10,515,66,450] 72626704 4)) none (some (LCD [14,70,10,515,66,12] 5517840 3)) (some (LCD [14,70,10,515,66,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,515,66,12] 5517840 3)) (some (LCD [14,70,10,515,66,12] 5517840 3))] []))))),SL (LCD [10,259,226,38,34,115] 894710288 4) (SL (SL (LCD [38,519,10,259,34,115] 5517840 3) (LCD [38,519,10,259,34,515] 5517840 3)) (LCD [38,519,10,259,34,515] 5517840 3))],SM [SL (LCD [38,519,115,515,10,34,226] 1700016656 4) (SL (SL (LCD [38,519,34,258,115,515] 5517840 3) (STau (some (LD [SE none (some (LCD [14,70,10,1031,66,258] 5517840 3)) (some (LCD [14,70,10,1031,66,258] 5517840 3)) none (some (LCD [14,70,10,1031,66,258] 5517840 3)) (some (LCD [14,70,10,1031,66,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,1031,66,258] 5517840 3)) (some (LCD [14,70,10,1031,66,258] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,70,10,1031,66,258] 5517840 3)) (some (LCD [70,1799,14,1031] 12816 2)) none (some (LCD [14,70,10,1031,66,258] 5517840 3)) (some (LCD [70,1799,14,1031] 12816 2))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,1031,66,258] 5517840 3)) (some (LCD [70,1799,14,1031] 12816 2))] []))) (LCD [38,903,10,450,34,130] 5517840 3))),SL (LCD [226,38,10,130,34,115] 91607937552 5) (SL (SL (LCD [226,38,10,130,34,258,115] 374616592 4) (STau (some (LD [SE none (some (LCD [14,70,66,514,10,258] 5517840 3)) (some (LCD [14,70,66,514,10,258] 5517840 3)) none (some (LCD [14,70,66,514,10,258] 5517840 3)) (some (LCD [14,70,66,514,10,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,66,514,10,258] 5517840 3)) (some (LCD [14,70,66,514,10,258] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,70,66,514,10,258] 5517840 3)) (some (LCD [70,1799,10,14,66,258] 5517840 3)) none (some (LCD [14,70,66,514,10,258] 5517840 3)) (some (LCD [70,1799,10,14,66,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,66,514,10,258] 5517840 3)) (some (LCD [70,1799,10,14,66,258] 5517840 3))] []))) (LCD [38,903,10,450,34,130] 5517840 3)))],SM [SL (LCD [226,38,10,258,115,34] 1158951440 4) (SL (SL (LCD [226,515,10,258,115,38,34] 1179922960 4) (STau (some (LD [SE none (some (SM [LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3])) (some (LCD [14,70,10,66,514,450] 3655323496976 6)) none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,66,12,10,514] 341062160 4))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,66,12,10,514] 341062160 4))] [])))) (SL (STau (some (LD [SE none (some (SM [LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3])) (some (LCD [14,70,10,66,514,450] 3655323496976 6)) none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,66,12,10,514] 341062160 4))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,66,12,10,514] 341062160 4))] []))) (STau (some (LD [SE none (some (SM [LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3,LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3])) (some (LCD [14,70,10,898,66,450] 72626704 4)) none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,10,898,66,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,10,898,66,12] 5517840 3))] []))))),SL (LCD [226,38,10,258,115,34] 1158951440 4) (SL (SL (LCD [226,38,10,258,115,34] 1158951440 4) (STau (some (LD [SE none (some (SM [LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3])) (some (LCD [14,70,10,66,514,450] 3655323496976 6)) none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,66,12,10,514] 341062160 4))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,66,12,10,514] 341062160 4))] [])))) (SL (STau (some (LD [SE none (some (SM [LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3])) (some (LCD [14,70,10,66,514,450] 3655323496976 6)) none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,66,12,10,514] 341062160 4))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,66,12,10,514] 341062160 4))] []))) (STau (some (LD [SE none (some (SM [LCD [14,70,398,1575] 12816 2,LCD [14,70,10,514,66,791] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,514,66,396] 5517840 3,LCD [14,70,10,394,66,787] 5517840 3,LCD [14,70,10,514,66,394] 5517840 3,LCD [14,70,10,394,66,786] 5517840 3])) (some (LCD [14,70,10,898,66,450] 72626704 4)) none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,10,898,66,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,514,66,12] 5517840 3)) (some (LCD [14,70,10,898,66,12] 5517840 3))] [])))))]]]],SM [SM [LCD [38,455,10,34,227] 17498837520 5,SM [SM [LCD [130,38,10,66,227,34,515] 1695822352 4,SL (SL (SL (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))))) (LCD [38,134,10,66,34,130,227] 425542824464 5)],LCD [227,38,10,66,34,258] 1410609680 4,SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))) (LCD [10,450,130,38,34,515,66,227] 1985229328 4))) (LCD [38,134,66,259,34,130,515] 1683239440 4),SL (SL (SL (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,258] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))))) (LCD [38,134,66,259,34,130] 341062160 4)],SM [SL (LCD [38,519,10,66,34,227] 341062160 4) (LCD [10,450,34,515,227,38] 5517840 3),SL (SL (SL (LCD [227,38,10,66,34,115,131] 1683239440 4) (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,451] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])))) (SL (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,451] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,451] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))))) (SL (SL (STau (some (LD [SE none (some (LCD [14,70,10,130,58,62] 5517840 3)) (some (LCD [14,70,10,130,58,451] 72626704 4)) none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,12] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,70,10,130,58,1026] 5517840 3)) (some (LCD [14,70,10,130,58,451,1026] 1683239440 4)) none (some (LCD [14,70,10,130,58,1026] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,70,10,130,58,1026] 5517840 3)) (some (LCD [14,70,10,130,58,12] 5517840 3))] [])))) (LCD [10,450,227,38,34,514] 5517840 3))]]],SM [SM [SM [SL (SL (LCD [10,115,58,131,226] 73947563438608 6) (LCD [58,903,515,131,451,10,226] 1698894352 4)) (LCD [58,903,515,10,226,451] 362174157328 5),SL (SL (LCD [10,115,58,131,226] 73947563438608 6) (LCD [58,903,10,226,131,451] 81911886352 5)) (LCD [58,903,10,226,451] 21178790064656 6)],SM [SL (LCD [10,519,58,130,226,259] 1410609680 4) (LCD [226,134,10,451,58,130,515] 1649685008 4),SL (SL (LCD [10,115,58,130,259,226] 91608737395216 6) (SL (LCD [226,134,10,115,58,130] 1112814096 4) (STau (some (LD [SE none (some (LCD [14,62,58,258,450,515] 5517840 3)) (some (LCD [14,262,58,899,10,60] 5517840 3)) none (some (LCD [14,62,58,258,450,515] 5517840 3)) (some (LCD [14,262,58,899,10,60] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,62,58,258,450,515] 5517840 3)) (some (LCD [14,262,58,899,10,60] 5517840 3))] []))))) (SL (SL (STau (some (LD [SE none (some (LCD [14,62,58,258,450,515] 5517840 3)) (some (LCD [14,262,58,899,10,60] 5517840 3)) none (some (LCD [14,62,58,258,450,515] 5517840 3)) (some (LCD [14,262,58,899,10,60] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,62,58,258,450,515] 5517840 3)) (some (LCD [14,262,58,899,10,60] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,62,58,258,450,515] 5517840 3)) (some (LCD [14,262,58,899,10,60] 5517840 3)) none (some (LCD [14,62,58,258,450,515] 5517840 3)) (some (LCD [14,262,58,899,10,60] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,62,58,258,450,515] 5517840 3)) (some (LCD [14,262,58,899,10,60] 5517840 3))] [])))) (LCD [226,134,10,451,58,130,514] 1649685008 4))],SM [SL (LCD [58,131,226,259,10] 57329559286288 6) (LCD [58,519,226,259,10,451] 1410609680 4),SL (LCD [58,131,226,259,10] 57329559286288 6) (LCD [58,514,226,259,10,903,451] 1683239440 4)],SM [SL (SL (LCD [10,115,58,130,226] 18930576239112720 7) (LCD [226,134,10,258,58,130] 5517840 3)) (LCD [226,134,10,258,58,130] 5517840 3),SL (SL (LCD [10,115,58,130,226] 18930576239112720 7) (LCD [134,519,10,258,58,451] 5517840 3)) (LCD [134,519,10,258,58,451] 5517840 3)]],LCD [10,70,66,226,58] 1075065360 4]],SM [LCD [10,62,58,60,227] 21114365555216 6,LCD [38,62,34,60,10,226,58] 1448358416 4],SM [LCD [38,62,10,58,34,60] 5517840 3,SM [LCD [62,455,10,451,66,226] 5517840 3,SM [LCD [10,58,226,60,62,258] 297447469584 5,LCD [58,259,130,62,10,60,226] 1448358416 4,LCD [259,62,10,58,226,60] 361100358160 5,LCD [130,62,10,58,60,226] 296675848720 5]]],SM [SM [SM [LCD [10,259,58,114,227] 1387973185914286608 8,SM [SL (LCD [58,227,114,131,10,259] 88047704355344 6) (LCD [10,118,58,259,114,519,227] 1649685008 4),SL (LCD [58,227,114,131,10,259] 88047704355344 6) (LCD [10,118,58,259,114,514,227] 1649685008 4)],SM [SL (SL (LCD [58,455,10,114,227] 21178790064656 6) (LCD [58,134,10,258,114,451,227] 1683239440 4)) (LCD [118,134,258,451,58,114,227] 1700016656 4),SL (SL (LCD [58,455,10,114,227] 21178790064656 6) (LCD [134,519,10,258,227,515] 5517840 3)) (LCD [118,134,114,519,258,451] 5517840 3)],SM [SL (LCD [58,258,114,131,10,227] 361652040208 5) (LCD [10,118,58,258,114,227,451] 1683239440 4),SL (LCD [58,258,114,131,10,227] 361652040208 5) (LCD [10,118,58,258,114,227,451] 1683239440 4)]],SM [LCD [114,70,10,227,58,66,259] 1649685008 4,LCD [114,70,10,130,58,66] 5517840 3,LCD [114,70,10,227,58,66,258] 1649685008 4,LCD [114,70,10,130,58,66] 5517840 3]],LCD [10,38,34,114,58,226] 877933072 4],SM [LCD [10,58,34,38,114,227] 349003067920 5,SM [LCD [10,58,114,62,451] 57458881016336 6,LCD [62,70,10,58,66,114] 91603743248 5]],SM [SM [LCD [62,70,10,60,58,66] 5517840 3,SM [SM [SL (LCD [114,62,58,130,227,10,259] 1695822352 4) (LCD [62,118,10,60,58,130] 5517840 3),SL (LCD [10,519,58,114,259,130,227] 1698894352 4) (LCD [62,118,10,60,58,130] 5517840 3)],SM [SL (LCD [114,62,58,131,10,259] 356789793296 5) (LCD [62,118,10,60,58,514] 341062160 4),SL (LCD [114,62,58,131,10,259] 356789793296 5) (LCD [62,519,10,60,58,118] 5517840 3)],SM [SL (LCD [114,62,58,130,227,10,60] 1695822352 4) (LCD [62,118,10,258,58,130] 5517840 3),SL (LCD [114,62,58,130,227,10,60] 1695822352 4) (LCD [62,118,10,258,58,130] 5517840 3)],SM [SL (LCD [114,62,58,131,10,258] 357863535120 5) (LCD [62,118,10,60,58,258] 72626704 4),SL (LCD [114,62,58,131,10,258] 357863535120 5) (LCD [62,118,10,60,58,258] 72626704 4)]]],LCD [38,62,10,58,114,60,34] 3531843187216 6]],SM [SM [SM [LCD [22,455,10,227,18] 335819280 4,SM [SM [SL (LCD [22,519,18,515,10,66] 5517840 3) (LCD [22,70,10,227,18,66] 5517840 3),SL (LCD [115,22,10,227,18,130] 1112814096 4) (LCD [22,70,10,227,18,66] 5517840 3)],LCD [10,227,18,22,66,258] 349003067920 5,LCD [10,227,18,22,66,130,259] 417691087376 5,SM [SL (LCD [22,519,10,227,18,66] 5517840 3) (LCD [22,70,10,227,18,66] 5517840 3),SL (LCD [115,22,10,227,18,66] 1410609680 4) (LCD [22,70,10,227,18,66] 5517840 3)]]],SM [LCD [22,70,10,34,18,66] 13225964048 5,SM [SM [SL (LCD [10,226,115,22,18,34,130] 1683239440 4) (SL (SL (STau (some (LD [SE none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3)) none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3)) none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3))] [])))) (LCD [22,903,34,259,18,130] 5517840 3)),SL (LCD [10,226,115,22,18,34,130] 1683239440 4) (LCD [10,226,515,22,18,130,34] 1448358416 4)],SM [SL (LCD [10,226,18,259,115,22] 5517840 3) (SL (SL (STau (some (LD [SE none (some (LCD [14,38,10,66,34,515] 5517840 3)) (some (LCD [14,62,10,450,34,515] 5517840 3)) none (some (LCD [14,38,10,66,34,515] 5517840 3)) (some (LCD [14,62,10,450,34,515] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,66,34,515] 5517840 3)) (some (LCD [14,62,10,450,34,515] 5517840 3))] []))) (LCD [10,226,18,259,34,22,514] 1448358416 4)) (LCD [10,226,18,259,34,22,514] 1448358416 4)),LCD [22,519,18,259,10,34] 89403920 4],SM [LCD [10,226,18,130,34,22,515] 1448358416 4,SL (LCD [10,226,115,22,18,34,130] 1683239440 4) (SL (SL (STau (some (LD [SE none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3)) none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3))] []))) (STau (some (LD [SE none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3)) none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,66,34,258] 5517840 3)) (some (LCD [14,62,10,450,34,258] 5517840 3))] [])))) (LCD [22,903,34,899,18,130] 5517840 3))],LCD [10,226,18,258,22,34] 288924774928 5]]],LCD [22,62,10,58,18] 335819280 4,LCD [10,60,18,22,58] 211564114448 5,SM [SM [LCD [22,70,34,227,18,66] 341062160 4,SM [LCD [18,259,10,34,227,22,114] 1448358416 4,LCD [114,22,10,34,130,227,18] 1179922960 4,LCD [114,22,10,34,227,18,258] 1695822352 4,LCD [114,22,10,34,130,227,18] 1179922960 4]],SM [SM [SM [SL (LCD [22,455,10,226,18,66] 5517840 3) (LCD [22,70,10,226,18,66] 5517840 3),SL (LCD [22,455,10,226,18,66] 5517840 3) (LCD [22,70,10,226,18,66] 5517840 3)],LCD [114,22,10,66,18,130,226,259] 1985229328 4,LCD [114,22,10,66,18,451,226,259] 1985229328 4,SM [SL (LCD [22,455,10,226,18,66] 5517840 3) (LCD [22,70,10,226,18,66] 5517840 3),SL (LCD [22,455,10,226,18,66] 5517840 3) (LCD [22,70,10,226,18,66] 5517840 3)]],SM [SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [14,38,10,259,34,226] 72626704 4)) (some (LCD [10,259,34,226,514,14] 1381249552 4)) none (some (LCD [14,38,10,259,34,12] 5517840 3)) (some (LCD [10,259,34,226,514,14,12] 1649685008 4))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,259,34,12] 5517840 3)) (some (LCD [10,259,34,226,514,14,12] 1649685008 4))] []))) (LCD [22,118,10,131,18,114] 341062160 4)) (LCD [22,118,10,131,18,114] 341062160 4)) (LCD [22,118,10,226,18,903] 5517840 3),SL (SL (SL (STau (some (LD [SE none (some (LCD [14,38,10,259,34,226] 72626704 4)) (some (LCD [10,259,34,226,514,14] 1381249552 4)) none (some (LCD [14,38,10,259,34,12] 5517840 3)) (some (LCD [10,259,34,226,514,14,12] 1649685008 4))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,259,34,12] 5517840 3)) (some (LCD [10,259,34,226,514,14,12] 1649685008 4))] []))) (LCD [22,118,10,131,18,114] 341062160 4)) (LCD [22,118,10,131,18,515] 5517840 3)) (LCD [22,118,10,226,18,515] 5517840 3)],SM [SL (SL (SL (STau (some (LD [SE none (some (LCD [14,38,10,450,34,226] 72626704 4)) (some (LCD [226,515,10,258,450,14,34] 1448358416 4)) none (some (LCD [14,38,10,450,34,12] 5517840 3)) (some (LCD [226,515,10,258,12,14] 5517840 3))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,450,34,12] 5517840 3)) (some (LCD [226,515,10,258,12,14] 5517840 3))] []))) (LCD [22,118,10,226,18,114] 341062160 4)) (LCD [22,118,10,226,18,114] 341062160 4)) (LCD [22,118,10,226,18,114] 341062160 4),SL (SL (LCD [18,519,10,130,226,114,259] 1695822352 4) (LCD [22,118,10,226,18,114] 341062160 4)) (LCD [22,118,10,226,18,515] 5517840 3)],LCD [114,22,10,226,18,259] 357892764176 5,SM [LCD [22,519,10,226,18,114] 341062160 4,SL (SL (SL (STau (some (LD [SE none (some (LCD [14,38,10,450,34,226] 72626704 4)) (some (LCD [10,258,34,226,450,14] 357863535120 5)) none (some (LCD [14,38,10,450,34,12] 5517840 3)) (some (LCD [10,258,34,226,12,14] 1398026768 4))] [])) (some (LD [SE none none none none (some (LCD [14,38,10,450,34,12] 5517840 3)) (some (LCD [10,258,34,226,12,14] 1398026768 4))] []))) (LCD [22,118,10,226,18,258] 5517840 3)) (LCD [22,118,10,226,18,258] 5517840 3)) (LCD [22,118,10,226,18,258] 5517840 3)]]]],SM [LCD [58,22,10,114,18,227] 1410609680 4,SM [LCD [22,70,34,114,18,58] 341062160 4,SM [LCD [58,22,10,34,18,258] 5517840 3,LCD [58,22,114,259,10,18,130] 1700016656 4,LCD [18,259,58,22,10,34] 5517840 3,LCD [58,22,10,34,18,114,130] 1683239440 4]]],LCD [22,62,18,58,114,60] 5517840 3,LCD [22,62,10,58,18,60] 5517840 3]])) (some (SM [SM [SM [SM [SM [SM [SL (LCD [10,14,131,227,115,259] 1079259664 4) (LCD [14,455,10,519,227,451] 5517840 3),SL (LCD [10,14,131,227,115,259] 1079259664 4) (LCD [14,455,227,514,10,451] 5517840 3)],SM [SL (SL (SL (STau (some (LCD [14,231,10,115,227] 1128411664 4)) (some (LD [SE none none none none (some (LCD [258,903,10,14,227,451] 1410609680 4)) (some (LCD [14,903,10,227,451] 1128411664 4))] []))) (LCD [14,455,10,258,115,227] 5517840 3)) (LCD [14,455,10,258,115,227] 5517840 3)) (LCD [14,455,10,258,227,451] 5517840 3),SL (SL (SL (STau (some (LCD [14,231,10,115,227] 1128411664 4)) (some (LD [SE none none none none (some (LCD [258,903,10,14,227,451] 1410609680 4)) (some (LCD [14,903,10,227,451] 1128411664 4))] []))) (LCD [14,455,10,258,115,227] 5517840 3)) (LCD [14,455,10,258,115,227] 5517840 3)) (LCD [14,455,10,258,227,451] 5517840 3)],SM [SL (LCD [115,258,10,14,131,227] 5517840 3) (LCD [14,455,258,451,10,227] 5517840 3),SL (LCD [115,258,10,14,131,227] 5517840 3) (LCD [14,455,10,515,227,258] 5517840 3)],SM [SL (LCD [130,14,10,259,115,227] 224748778000 5) (LCD [14,455,10,259,227,451] 5517840 3),SL (LCD [14,519,10,259,115,227,130] 370245120528 5) (LCD [14,455,10,259,227,451] 5517840 3)]],LCD [14,70,10,66,227] 1128411664 4],LCD [14,38,10,34,226] 3586599825936 6],SM [LCD [14,38,10,34,227] 12919779856 5,LCD [10,14,58,226] 55182277939728 6],LCD [14,62,10,58,60] 17498837520 5,SM [LCD [14,62,10,58,34,60] 5517840 3,LCD [14,62,10,58,226,60] 5517840 3],SM [SM [SM [LCD [114,14,10,227,259,58] 297246274064 5,SM [SL (LCD [114,14,10,227,131,58,259] 434685227536 5) (LCD [14,118,451,519,58,114,227] 1683239440 4),SL (LCD [114,14,10,227,131,58,259] 434685227536 5) (LCD [14,118,10,451,58,259,227,114] 237906440720 5)],SM [SL (SL (LCD [58,455,114,14,10,227] 341062160 4) (LCD [14,134,10,258,58,227,114] 1448358416 4)) (LCD [14,118,58,134,258,451] 5517840 3),SL (SL (LCD [58,455,114,14,10,227] 341062160 4) (LCD [14,519,10,258,58,227] 5517840 3)) (LCD [14,519,118,134] 12816 2)],SM [SL (LCD [58,258,114,14,10,131,227] 1683239440 4) (LCD [14,118,58,258,10,451,114] 1448358416 4),SL (LCD [58,258,114,14,10,131,227] 1683239440 4) (LCD [14,118,58,258,10,451,114] 1448358416 4)]],SM [LCD [14,70,58,66,10,259] 5517840 3,LCD [14,70,10,130,58,66] 5517840 3,LCD [14,70,58,66,10,258] 5517840 3,LCD [14,70,10,130,58,66] 5517840 3]],LCD [14,38,58,226,10,34] 5517840 3],SM [LCD [14,38,10,227,34,114] 5517840 3,SM [LCD [14,62,10,58,114,451] 87309824528 5,LCD [14,70,10,62,66,114] 5517840 3]],LCD [14,62,10,60,58] 335819280 4],SM [SM [SM [SM [LCD [14,455,10,18,259,227] 14261957136 5,LCD [14,455,10,18,130,227] 20904985899536 6,LCD [14,455,10,18,258,227] 87279481360 5,LCD [14,455,18,259,10,130,227] 1683239440 4],LCD [227,14,18,66,10] 20968905126416 6],LCD [14,38,10,226,18] 335819280 4],LCD [14,62,10,18,58] 20903912157712 6,LCD [14,62,10,60,18,58] 5517840 3,SM [LCD [14,38,10,227,18,114] 72626704 4,LCD [10,226,114,14,18] 54100015198736 6],LCD [10,114,18,14,58] 1110716944 4,LCD [14,62,18,58,10,114,60] 1700016656 4,LCD [14,62,10,58,18,60] 5517840 3]])) none none none none
theorem chk_sD_1 : checkSTree 3 4 sched_sD 24 48 8 16 48 0 false 0 0 cert_sD_1 = true := by decide +kernel
def cert_sD_2 : STree := SE none (some (SM [SM [SM [SM [SM [SM [SL (LCD [14,455,131,227,10,115] 5517840 3) (LCD [14,455,10,519,227,451] 5517840 3),SL (LCD [14,455,131,227,10,115] 5517840 3) (LCD [14,455,227,514,10,451] 5517840 3)],SM [SL (LCD [14,455,10,115,227] 1128411664 4) (LCD [14,455,10,258,227,451] 5517840 3),SL (LCD [14,455,10,115,227] 1128411664 4) (LCD [14,455,10,258,227,451] 5517840 3)],LCD [14,455,10,227,258] 1128411664 4,SM [SL (LCD [14,455,10,259,115,227] 5517840 3) (LCD [14,455,10,259,227,451] 5517840 3),SL (LCD [14,455,10,259,115,227] 5517840 3) (LCD [14,455,10,259,227,451] 5517840 3)]],LCD [14,70,10,66,227] 1128411664 4],LCD [14,38,10,34,226] 3586599825936 6],SM [LCD [14,38,10,34,227] 12919779856 5,LCD [10,14,58,226] 55182277939728 6],LCD [14,62,10,58,60] 17498837520 5,SM [LCD [14,62,10,58,34,60] 5517840 3,LCD [14,62,10,58,226,60] 5517840 3],SM [SM [SM [LCD [114,14,10,227,259,58] 297246274064 5,SM [SL (LCD [114,14,10,227,131,58,259] 434685227536 5) (LCD [14,519,58,227,10,114,451] 1683239440 4),SL (LCD [114,14,10,227,131,58,259] 434685227536 5) (LCD [114,14,10,227,451,58,259] 434685227536 5)],SM [SL (SL (LCD [58,455,114,14,10,227] 341062160 4) (LCD [114,14,10,227,258,451,58] 911487504 4)) (LCD [14,134,10,258,58,227,114] 1448358416 4),SL (SL (LCD [14,519,10,455,58,227] 5517840 3) (LCD [14,519,10,258,58,227] 5517840 3)) (LCD [14,519,10,258,58,227] 5517840 3)],SM [SL (LCD [58,258,114,14,10,131,227] 1683239440 4) (LCD [58,258,114,14,10,451] 5517840 3),SL (LCD [58,258,114,14,10,131,227] 1683239440 4) (LCD [58,258,114,14,10,451] 5517840 3)]],SM [LCD [14,70,58,66,10,259] 5517840 3,LCD [14,70,10,130,58,66] 5517840 3,LCD [14,70,58,66,10,258] 5517840 3,LCD [14,70,10,130,58,66] 5517840 3]],LCD [14,38,58,226,10,34] 5517840 3],SM [LCD [14,38,10,227,34,114] 5517840 3,SM [LCD [14,62,10,58,114,451] 87309824528 5,LCD [14,70,10,62,66,114] 5517840 3]],LCD [14,62,10,60,58] 335819280 4],SM [SM [SM [SM [LCD [14,455,10,18,259,227] 14261957136 5,LCD [14,455,10,18,130,227] 20904985899536 6,LCD [14,455,10,18,258,227] 87279481360 5,LCD [14,455,18,259,10,130,227] 1683239440 4],LCD [227,14,18,66,10] 20968905126416 6],LCD [14,38,10,226,18] 335819280 4],LCD [14,62,10,18,58] 20903912157712 6,LCD [14,62,10,60,18,58] 5517840 3,SM [LCD [14,38,10,227,18,114] 72626704 4,LCD [10,226,114,14,18] 54100015198736 6],LCD [10,114,18,14,58] 1110716944 4,LCD [14,62,18,58,10,114,60] 1700016656 4,LCD [14,62,10,58,18,60] 5517840 3]])) (some (SM [SM [SM [SM [SM [SM [SL (LCD [14,455,131,227,10,115,259] 1683239440 4) (LCD [14,455,10,519,227,451] 5517840 3),SL (LCD [14,455,131,227,10,115,259] 1683239440 4) (LCD [14,455,227,514,10,451] 5517840 3)],SM [SL (LCD [14,455,10,227,115,130] 227935531536 5) (LCD [14,134,10,258,130,227] 5517840 3),SL (LCD [14,455,10,227,115,130] 227935531536 5) (LCD [14,134,10,258,130,227] 5517840 3)],LCD [14,455,10,227,258] 81906643472 5,SM [SL (LCD [14,455,10,227,115,130] 227935531536 5) (LCD [14,134,10,455,130,227] 5517840 3),SL (LCD [14,455,10,519,227] 3420688 3) (LCD [14,134,10,455,130,227] 5517840 3)]],LCD [14,70,10,66,227] 1128411664 4],SM [LCD [14,70,10,34,66,226] 3655323496976 6,SM [SM [SL (LCD [115,14,34,226,10,259,130] 1683239440 4) (SL (SL (LCD [115,14,34,226,10,259,130] 1683239440 4) (STau none (some (LD [SE none none none none none (some (LCD [14,70,66,12,10,258] 5517840 3))] [])))) (LCD [14,903,34,259,10,130] 5517840 3)),SL (LCD [115,14,34,226,10,259,130] 1683239440 4) (LCD [515,14,34,226,130,259,10] 1179922960 4)],SM [SL (LCD [10,259,115,14,34,226] 5517840 3) (LCD [10,259,34,226,514,14] 1381249552 4),SL (LCD [10,259,115,14,34,226] 5517840 3) (LCD [14,519,10,259,34,226] 72626704 4)],SM [LCD [14,519,34,226,10,130,515] 106181136 4,SL (LCD [115,14,34,226,10,130] 1410609680 4) (SL (SL (LCD [115,14,34,226,10,258,130] 1683239440 4) (STau none (some (LD [SE none none none none none (some (LCD [14,70,66,514,10,258] 5517840 3))] [])))) (LCD [14,903,10,34,130] 1128411664 4))],LCD [10,258,34,226,14] 71757130117648 6]]],LCD [14,62,10,58] 20903907963408 6,LCD [10,14,58,60] 55182277939728 6,SM [LCD [14,62,10,34,60] 1128411664 4,LCD [14,62,10,58,226,60] 1410478608 4],SM [LCD [58,14,10,114,227] 21178790064656 6,LCD [58,14,34,114,10,226] 1410609680 4],LCD [14,62,10,58,114] 335819280 4,SM [SM [LCD [14,62,10,60,58,66] 5517840 3,SM [LCD [14,62,10,60,58,130] 5517840 3,SM [SL (LCD [14,62,10,60,58,131] 5517840 3) (LCD [14,118,10,114,58,514] 5517840 3),SL (LCD [14,62,10,60,58,131] 5517840 3) (LCD [14,118,62,519] 12816 2)],LCD [14,62,10,60,58,130] 5517840 3,LCD [14,62,10,60,58,258] 341062160 4]],SM [SM [LCD [14,62,10,451,58,130] 5517840 3,SM [SL (LCD [14,62,10,258,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3),SL (LCD [14,62,10,258,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3)],LCD [14,62,10,451,58,130] 5517840 3,SM [SL (LCD [14,62,10,259,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3),SL (LCD [14,62,10,259,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3)]],LCD [14,62,10,60,58,70] 5517840 3]]],SM [SM [SM [LCD [14,22,455,10,18] 67313936 4,LCD [14,22,10,66,18,227] 82980385296 5],LCD [14,22,10,226,18,38] 1359229456 4],LCD [14,22,10,62,18] 822358544 4,LCD [14,22,10,60,58,62] 5517840 3,LCD [14,22,10,114,18] 21114361360912 6,LCD [14,22,10,114,18,58] 357839376 4,LCD [14,22,10,118,58] 3420688 3,LCD [22,62,10,58,18,60] 5517840 3]])) none (some (SM [SM [SM [SM [LCD [14,455,10,227,12] 1128411664 4,LCD [14,70,66,12,10,227] 5517840 3],LCD [14,38,10,34,12] 1128411664 4],SM [LCD [14,38,10,34,12] 1128411664 4,LCD [10,14,226,12,58] 78384476688 5],LCD [14,62,58,12,10,60] 85209616 4,LCD [14,62,10,58,12,60] 5517840 3,SM [SM [SM [LCD [114,14,10,227,58,12,259] 1649685008 4,SM [SL (LCD [114,14,10,227,58,12,131] 1649685008 4) (LCD [14,519,58,227,10,114,451] 1683239440 4),SL (LCD [114,14,10,227,58,12,131] 1649685008 4) (LCD [114,14,10,227,58,12,451] 1649685008 4)],SM [SL (SL (LCD [58,455,114,14,10,227] 341062160 4) (LCD [114,14,10,227,58,12,258] 1649685008 4)) (LCD [14,134,10,258,227,12] 5517840 3),SL (SL (LCD [14,519,10,455,58,227] 5517840 3) (LCD [14,519,10,258,58,227] 5517840 3)) (LCD [14,519,10,258,58,227] 5517840 3)],SM [SL (LCD [58,258,114,14,10,131,227] 1683239440 4) (LCD [58,258,114,14,10,451] 5517840 3),SL (LCD [58,258,114,14,10,131,227] 1683239440 4) (LCD [58,258,114,14,10,451] 5517840 3)]],SM [LCD [14,70,58,66,10,259] 5517840 3,LCD [14,70,10,130,58,66] 5517840 3,LCD [14,70,58,66,10,258] 5517840 3,LCD [14,70,10,130,58,66] 5517840 3]],LCD [14,38,58,226,10,34] 5517840 3],LCD [14,62,114,12,10,58] 341062160 4,LCD [14,62,10,60,58,12] 72626704 4],SM [SM [SM [SM [LCD [14,455,18,12,10,227,259] 374616592 4,LCD [14,455,18,12,10,130,227] 1683239440 4,LCD [14,455,18,12,10,227,258] 374616592 4,LCD [14,455,18,259,10,130,227] 1683239440 4],LCD [227,14,18,12,66,10] 1158951440 4],LCD [14,38,10,226,18,12] 72626704 4],LCD [14,62,18,12,10,58] 341062160 4,LCD [14,62,10,60,18,58] 5517840 3,SM [LCD [14,38,10,227,18,114] 72626704 4,LCD [114,12,10,226,14,18] 288924774928 5],LCD [10,114,18,12,58,14] 1381249552 4,LCD [14,62,18,58,10,114,60] 1700016656 4,LCD [14,62,10,58,18,12] 5517840 3]])) (some (SM [SM [SM [SM [LCD [14,455,10,227,12] 1128411664 4,LCD [14,70,66,12,10,227] 5517840 3],LCD [10,14,34,226,12] 82679443984 5],LCD [14,62,10,58,12] 1128411664 4,LCD [10,14,58,12,60] 1075065360 4,LCD [14,62,12,60,10,58] 341062160 4,SM [LCD [58,14,10,114,227,12] 81911886352 5,LCD [58,14,34,114,10,226] 1410609680 4],LCD [14,62,10,58,114,12] 5517840 3,SM [SM [LCD [14,62,10,60,58,66] 5517840 3,SM [LCD [14,62,10,60,58,130] 5517840 3,SM [SL (LCD [14,62,10,60,58,131] 5517840 3) (LCD [14,118,10,114,58,514] 5517840 3),SL (LCD [14,62,10,60,58,131] 5517840 3) (LCD [14,118,62,519] 12816 2)],LCD [14,62,10,60,58,130] 5517840 3,LCD [14,62,10,60,58,258,12] 1683239440 4]],SM [SM [LCD [14,62,10,451,58,130] 5517840 3,SM [SL (LCD [14,62,10,258,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3),SL (LCD [14,62,10,258,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3)],LCD [14,62,10,451,58,130] 5517840 3,SM [SL (LCD [14,62,10,259,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3),SL (LCD [14,62,10,259,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3)]],LCD [14,62,10,60,58,70] 5517840 3]]],LCD [14,22,10,12,18] 21114361360912 6]))
theorem chk_sD_2 : checkSTree 3 4 sched_sD 24 48 16 24 48 0 false 0 0 cert_sD_2 = true := by decide +kernel
def cert_sD_3 : STree := SE none none none none (some (SM [SM [SM [SM [LCD [14,455,10,227,12] 1128411664 4,LCD [14,70,66,12,10,227] 5517840 3],LCD [14,38,10,34,12] 1128411664 4],SM [LCD [14,38,10,34,12] 1128411664 4,LCD [10,14,226,12,58] 78384476688 5],LCD [14,62,58,12,10,60] 85209616 4,LCD [14,62,10,58,12,60] 5517840 3,SM [SM [SM [LCD [114,14,10,227,58,12,259] 1649685008 4,SM [SL (LCD [114,14,10,227,58,12,131] 1649685008 4) (LCD [14,519,58,227,10,114,451] 1683239440 4),SL (LCD [114,14,10,227,58,12,131] 1649685008 4) (LCD [114,14,10,227,58,12,451] 1649685008 4)],SM [SL (SL (SL (LCD [58,455,114,14,10,227] 341062160 4) (LCD [114,14,10,227,58,12,258] 1649685008 4)) (LCD [114,14,10,227,58,12,258] 1649685008 4)) (LCD [14,134,10,258,227,12] 5517840 3),SL (SL (SL (LCD [14,519,10,455,58,227] 5517840 3) (LCD [14,519,10,258,58,227] 5517840 3)) (LCD [14,519,10,258,58,227] 5517840 3)) (LCD [14,519,10,258,58,227] 5517840 3)],SM [SL (LCD [58,258,114,14,10,131,227] 1683239440 4) (LCD [58,258,114,14,10,451] 5517840 3),SL (LCD [58,258,114,14,10,131,227] 1683239440 4) (LCD [58,258,114,14,10,451] 5517840 3)]],SM [LCD [14,70,58,66,10,259] 5517840 3,LCD [14,70,10,130,58,66] 5517840 3,LCD [14,70,58,66,10,258] 5517840 3,LCD [14,70,10,130,58,66] 5517840 3]],LCD [14,38,58,226,10,34] 5517840 3],LCD [14,62,114,12,10,58] 341062160 4,LCD [14,62,10,60,58,12] 72626704 4],SM [SM [SM [SM [LCD [14,455,18,12,10,227,259] 374616592 4,LCD [14,455,18,12,10,130,227] 1683239440 4,LCD [14,455,18,12,10,227,258] 374616592 4,LCD [14,455,18,259,10,130,227] 1683239440 4],LCD [227,14,18,12,66,10] 1158951440 4],LCD [14,38,10,226,18,12] 72626704 4],LCD [14,62,18,12,10,58] 341062160 4,LCD [14,62,10,60,18,58] 5517840 3,SM [LCD [14,38,10,227,18,114] 72626704 4,LCD [114,12,10,226,14,18] 288924774928 5],LCD [10,114,18,12,58,14] 1381249552 4,LCD [14,62,18,58,10,114,60] 1700016656 4,LCD [14,62,10,58,18,12] 5517840 3]])) (some (SM [SM [SM [SM [LCD [14,455,10,227,12] 1128411664 4,LCD [14,70,66,12,10,227] 5517840 3],LCD [10,14,34,226,12] 82679443984 5],LCD [14,62,10,58,12] 1128411664 4,LCD [10,14,58,12,60] 1075065360 4,LCD [14,62,12,60,10,58] 341062160 4,SM [LCD [58,14,10,114,227,12] 81911886352 5,LCD [58,14,34,114,10,226] 1410609680 4],LCD [14,62,10,58,114,12] 5517840 3,SM [SM [LCD [14,62,10,60,58,66] 5517840 3,SM [LCD [14,62,10,60,58,130] 5517840 3,SM [SL (LCD [14,62,10,60,58,131] 5517840 3) (LCD [14,118,10,114,58,514] 5517840 3),SL (LCD [14,62,10,60,58,131] 5517840 3) (LCD [14,118,62,519] 12816 2)],LCD [14,62,10,60,58,130] 5517840 3,LCD [14,62,10,60,58,258,12] 1683239440 4]],SM [SM [LCD [14,62,10,451,58,130] 5517840 3,SM [SL (LCD [14,62,10,258,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3),SL (LCD [14,62,10,258,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3)],LCD [14,62,10,451,58,130] 5517840 3,SM [SL (LCD [14,62,10,259,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3),SL (LCD [14,62,10,259,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3)]],LCD [14,62,10,60,58,70] 5517840 3]]],LCD [14,22,10,12,18] 21114361360912 6]))
theorem chk_sD_3 : checkSTree 3 4 sched_sD 24 48 24 32 48 0 false 0 0 cert_sD_3 = true := by decide +kernel
def cert_sD_4 : STree := SE none none none none none (some (SM [SM [SM [SM [LCD [14,455,10,227,12] 1128411664 4,LCD [14,70,66,12,10,227] 5517840 3],LCD [10,14,34,226,12] 82679443984 5],LCD [14,62,10,58,12] 1128411664 4,LCD [10,14,58,12,60] 1075065360 4,LCD [14,62,12,60,10,58] 341062160 4,SM [LCD [58,14,10,114,227,12] 81911886352 5,LCD [58,14,34,114,10,226] 1410609680 4],LCD [14,62,10,58,114,12] 5517840 3,SM [SM [LCD [14,62,10,60,58,66] 5517840 3,SM [LCD [14,62,10,60,58,130] 5517840 3,SM [SL (LCD [14,62,10,60,58,131] 5517840 3) (LCD [14,118,10,114,58,514] 5517840 3),SL (LCD [14,62,10,60,58,131] 5517840 3) (LCD [14,118,62,519] 12816 2)],LCD [14,62,10,60,58,130] 5517840 3,LCD [14,62,10,60,58,258,12] 1683239440 4]],SM [SM [LCD [14,62,10,451,58,130] 5517840 3,SM [SL (LCD [14,62,10,258,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3),SL (LCD [14,62,10,258,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3)],LCD [14,62,10,451,58,130] 5517840 3,SM [SL (LCD [14,62,10,259,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3),SL (LCD [14,62,10,259,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3)]],LCD [14,62,10,60,58,70] 5517840 3]]],LCD [14,22,10,12,18] 21114361360912 6]))
theorem chk_sD_4 : checkSTree 3 4 sched_sD 24 48 32 40 48 0 false 0 0 cert_sD_4 = true := by decide +kernel
def cert_sD_5 : STree := SE none none none none none (some (SM [SM [SM [SM [LCD [14,455,10,227,12] 1128411664 4,LCD [14,70,66,12,10,227] 5517840 3],LCD [10,14,34,226,12] 82679443984 5],LCD [14,62,10,58,12] 1128411664 4,LCD [10,14,58,12,60] 1075065360 4,LCD [14,62,12,60,10,58] 341062160 4,SM [LCD [58,14,10,114,227,12] 81911886352 5,LCD [58,14,34,114,10,226] 1410609680 4],LCD [14,62,10,58,114,12] 5517840 3,SM [SM [LCD [14,62,10,60,58,66] 5517840 3,SM [LCD [14,62,10,60,58,130] 5517840 3,SM [SL (LCD [14,62,10,60,58,131] 5517840 3) (LCD [14,118,10,114,58,514] 5517840 3),SL (LCD [14,62,10,60,58,131] 5517840 3) (LCD [14,118,62,519] 12816 2)],LCD [14,62,10,60,58,130] 5517840 3,LCD [14,62,10,60,58,258,12] 1683239440 4]],SM [SM [LCD [14,62,10,451,58,130] 5517840 3,SM [SL (LCD [14,62,10,258,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3),SL (LCD [14,62,10,258,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3)],LCD [14,62,10,451,58,130] 5517840 3,SM [SL (LCD [14,62,10,259,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3),SL (LCD [14,62,10,259,34,58,131] 106181136 4) (LCD [14,118,10,114,34,58] 5517840 3)]],LCD [14,62,10,60,58,70] 5517840 3]]],LCD [14,22,10,12,18] 21114361360912 6]))
theorem chk_sD_5 : checkSTree 3 4 sched_sD 24 48 40 48 48 0 false 0 0 cert_sD_5 = true := by decide +kernel

end Certificates

/-!
===========================================================================
SECTION 6: TOP-LEVEL CLOSURE (FAMILIES A, B, C, D & MASTER THEOREM)
===========================================================================
-/

theorem inH_of_primes_inH {u : Nat} {g : Nat → Bool} :
    ∀ h, 1 ≤ h → (∀ p, IsPrime p → p ∣ h → InH u g p) → InH u g h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 hpr
    by_cases h1 : n = 1
    · subst h1; exact H_one
    · have ⟨p, hp, hpn⟩ := exists_prime_dvd (by omega : 2 ≤ n)
      rcases hpn with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by cases k with | zero => simp at hk; omega | succ _ => omega
      have hklt : k < n := by
        have hp2 := hp.1
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp2
        omega
      have hpH : InH u g p := hpr p hp ⟨k, hk⟩
      have hkH : InH u g k := ih k hklt hk1 (fun q hq hqk =>
        hpr q hq (Nat.dvd_trans hqk ⟨p, by rw [Nat.mul_comm]; exact hk⟩))
      rw [hk]
      exact H_mul hpH hkH

theorem prime_dvd_2_3_pow {p a b : Nat} (hp : IsPrime p) (hd : p ∣ 2 ^ a * 3 ^ b) :
    p = 2 ∨ p = 3 := by
  rcases prime_dvd_mul hp hd with h1 | h2
  · left; exact prime_dvd_mul_pow hp prime_2 h1
  · right; exact prime_dvd_mul_pow hp prime_3' h2

theorem prime_dvd_2_5_7_pow {p a b c : Nat} (hp : IsPrime p) (hd : p ∣ 2 ^ a * 5 ^ b * 7 ^ c) :
    p = 2 ∨ p = 5 ∨ p = 7 := by
  rcases prime_dvd_mul hp hd with h12 | h3
  · rcases prime_dvd_mul hp h12 with h1 | h2
    · left; exact prime_dvd_mul_pow hp prime_2 h1
    · right; left; exact prime_dvd_mul_pow hp prime_5' h2
  · right; right; exact prime_dvd_mul_pow hp prime_7' h3

theorem prime_dvd_2_5_pow {p a b : Nat} (hp : IsPrime p) (hd : p ∣ 2 ^ a * 5 ^ b) :
    p = 2 ∨ p = 5 := by
  rcases prime_dvd_mul hp hd with h1 | h2
  · left; exact prime_dvd_mul_pow hp prime_2 h1
  · right; exact prime_dvd_mul_pow hp prime_5' h2

theorem prime_dvd_2_7_pow {p a b : Nat} (hp : IsPrime p) (hd : p ∣ 2 ^ a * 7 ^ b) :
    p = 2 ∨ p = 7 := by
  rcases prime_dvd_mul hp hd with h1 | h2
  · left; exact prime_dvd_mul_pow hp prime_2 h1
  · right; exact prime_dvd_mul_pow hp prime_7' h2

theorem smooth_M_ok {u P M B : Nat} {g : Nat → Bool}
    (hPprime : IsPrime P) (hP11 : 11 ≤ P) (hMpos : 1 ≤ M) (hMB : M ∣ B)
    (hB : ∀ p, IsPrime p → p ∣ B → InH u g p ∧ p ≤ 7) :
    (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 := by
  constructor
  · intro h hhM
    have hhpos : 1 ≤ h := by
      cases h with
      | zero => simp at hhM; omega
      | succ _ => omega
    exact inH_of_primes_inH h hhpos (fun p hp hph =>
      (hB p hp (Nat.dvd_trans (Nat.dvd_trans hph hhM) hMB)).1)
  · apply prime_not_dvd_imp_gcd_one hPprime
    intro hPM
    have hP7 := (hB P hPprime (Nat.dvd_trans hPM hMB)).2
    omega

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

theorem pow2_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : a + 1 ≤ b := h
  have h2 := pow2_mono h1
  rw [Nat.pow_succ] at h2
  have h3 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
  omega

theorem pow2_lt_cancel {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_cases hle : b ≤ a
  · have := pow2_mono hle; omega
  · omega

theorem thm_sym_top_sound {fam u q1 q2 q3 P U_min s_min d_init max_d : Nat} {g : Nat → Bool}
    (hspec : FamilySpec fam u q1 q2 q3) (hu : 1 ≤ u)
    (hg : ValidColoring u g) (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y)
    (hPprime : IsPrime P) (hP11 : 11 ≤ P) (h2H : InH u g 2)
    (hUmin_eq : U_min = 2 ^ s_min) (hsmin : 2 ≤ s_min) (hUdiv : U_min ∣ 192)
    (hdimax : d_init ≤ max_d) (hd1 : 1 ≤ max_d)
    (hm1_ge : 2 ^ (max_d - 1) * U_min ≤ (u + P - 1) / P)
    (sched : List (Nat × Nat)) (hhead : sched.head? = some (d_init, 1))
    (hsched_basic : ∀ d M, (d, M) ∈ sched →
      (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ d_init ≤ d ∧ d ≤ max_d)
    (c0 c1 c2 c3 c4 c5 : STree)
    (hc0 : checkSTree fam U_min sched 24 48 0 8 48 0 false 0 0 c0 = true)
    (hc1 : checkSTree fam U_min sched 24 48 8 16 48 0 false 0 0 c1 = true)
    (hc2 : checkSTree fam U_min sched 24 48 16 24 48 0 false 0 0 c2 = true)
    (hc3 : checkSTree fam U_min sched 24 48 24 32 48 0 false 0 0 c3 = true)
    (hc4 : checkSTree fam U_min sched 24 48 32 40 48 0 false 0 0 c4 = true)
    (hc5 : checkSTree fam U_min sched 24 48 40 48 48 0 false 0 0 c5 = true) :
    False := by
  let m1 := (u + P - 1) / P
  let x1 := m1 * P - u
  have hUmin_pos : 1 ≤ U_min := by rw [hUmin_eq]; exact Nat.one_le_pow s_min 2 (by omega)
  have ⟨e, he_gt, he_min⟩ := exists_min_nat (fun k => m1 < 2 ^ k) ⟨m1, nat_lt_two_pow m1⟩
  have hlow_pow : 2 ^ (max_d - 1 + s_min) ≤ m1 := by
    rw [Nat.pow_add, ← hUmin_eq]; exact hm1_ge
  have he_lb : max_d + s_min ≤ e := by
    have hlt : 2 ^ (max_d - 1 + s_min) < 2 ^ e := by omega
    have := pow2_lt_cancel hlt
    omega
  have he_ge1 : 1 ≤ e := by omega
  have hm1_ge_half : 2 ^ (e - 1) ≤ m1 := by
    by_cases hlt : m1 < 2 ^ (e - 1)
    · have := he_min (e - 1) hlt; omega
    · omega
  let k_top := e - d_init
  have hk_add : k_top + d_init = e := by dsimp only [k_top]; omega
  have hsched_full : ∀ d M, (d, M) ∈ sched →
      (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ d_init ≤ d ∧ d - d_init ≤ k_top ∧
      U_min ≤ 2 ^ (k_top - (d - d_init)) := by
    intro d M hmem
    have ⟨hMH, hcop, hdi, hdmax⟩ := hsched_basic d M hmem
    refine ⟨hMH, hcop, hdi, by dsimp only [k_top]; omega, ?_⟩
    rw [hUmin_eq]
    exact pow2_mono (by dsimp only [k_top]; omega)
  cases sched with
  | nil => simp [List.head?] at hhead
  | cons hd rest =>
    have hhd : hd = (d_init, 1) := by simp [List.head?] at hhead; exact hhead
    subst hhd
    let U := 2 ^ k_top
    have hk_ge2 : 2 ≤ k_top := by dsimp only [k_top]; omega
    have hU2 : 2 ≤ U := by
      have : 2 ^ 1 ≤ 2 ^ k_top := pow2_mono (by omega)
      simpa using this
    have hcopP2 : Nat.gcd P 2 = 1 :=
      prime_not_dvd_imp_gcd_one hPprime (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    have hcopPU : Nat.gcd P U = 1 := coprime_pow_right hcopP2
    have ⟨inv, _, _, hinv_mod⟩ := mod_inv_exists hU2 hcopPU
    let r := (U - x1 % U) % U
    let T_full := (inv * r) % U
    have hTf_lt : T_full < U := Nat.mod_lt _ (by omega)
    have hTf_mod_eq : T_full % U = T_full := Nat.mod_eq_of_lt hTf_lt
    have hTf_div_eq : T_full / U = 0 := Nat.div_eq_of_lt hTf_lt
    have hTf_cong : (T_full * P + x1) % (U * 1) = 0 := by
      rw [Nat.mul_one]
      have h1 : (T_full * P) % U = r % U := by
        calc (T_full * P) % U
            = (((inv * r) % U) * P) % U := rfl
          _ = ((inv * r) * P) % U := by rw [Nat.mod_mul_mod]
          _ = ((P * inv) * r) % U := by congr 1; ac_rfl
          _ = (((P * inv) % U) * r) % U := by rw [Nat.mod_mul_mod]
          _ = (1 * r) % U := by rw [hinv_mod]
          _ = r % U := by rw [Nat.one_mul]
      have h2 : (T_full * P + x1) % U = (r + x1 % U) % U := by
        rw [Nat.add_mod, h1, Nat.mod_mod, ← Nat.add_mod]
      rw [h2]
      have hxlt : x1 % U < U := Nat.mod_lt _ (by omega)
      have h3 : (r + x1 % U) % U = ((U - x1 % U) + x1 % U) % U := by
        dsimp only [r]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h3, Nat.sub_add_cancel (Nat.le_of_lt hxlt), Nat.mod_self]
    have hUS_eq : U * 2 ^ d_init = 2 ^ e := by
      dsimp only [U]; rw [← Nat.pow_add, hk_add]
    have hLlo : 24 * (U * 2 ^ d_init) ≤ m1 * 48 := by
      rw [hUS_eq]
      have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
        have : e = (e - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      omega
    have hLhi : m1 * 48 < 48 * (U * 2 ^ d_init) := by
      rw [hUS_eq]; omega
    have hsub_zero : k_top - (d_init - d_init) = k_top := by omega
    have hmk : ∀ t_lo t_hi c,
        t_lo * U ≤ T_full * 48 → T_full * 48 < t_hi * U →
        checkSTree fam U_min ((d_init, 1) :: rest) 24 48 t_lo t_hi 48 0 false 0 0 c = true →
        False := by
      intro t_lo t_hi c hlo hhi hchk
      apply thm_checkSTree_sound (k_top := k_top) (d_init := d_init) hspec hu hg hP hmin hPprime hP11 h2H hUmin_pos
        ((d_init, 1) :: rest) 24 48 t_lo t_hi 48 0 false 0 0 c hsched_full (by omega) ⟨24, rfl⟩ hUdiv _ hchk
      dsimp only []
      rw [hsub_zero]
      exact ⟨T_full, hLlo, hLhi, by rw [hTf_mod_eq]; exact hlo, by rw [hTf_mod_eq]; exact hhi,
        hTf_div_eq, hTf_cong, fun h => Bool.noConfusion h⟩
    by_cases h1 : T_full * 48 < 8 * U
    · exact hmk 0 8 c0 (by omega) h1 hc0
    · by_cases h2 : T_full * 48 < 16 * U
      · exact hmk 8 16 c1 (by omega) h2 hc1
      · by_cases h3 : T_full * 48 < 24 * U
        · exact hmk 16 24 c2 (by omega) h3 hc2
        · by_cases h4 : T_full * 48 < 32 * U
          · exact hmk 24 32 c3 (by omega) h4 hc3
          · by_cases h5 : T_full * 48 < 40 * U
            · exact hmk 32 40 c4 (by omega) h5 hc4
            · exact hmk 40 48 c5 (by omega) (by omega) hc5

theorem thm_familyA_closed {u q1 q2 q3 P : Nat} {g : Nat → Bool}
    (hu3 : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y) (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hq3 : IsPrime q3)
    (hprimes : ∀ p, IsPrime p → p ∣ u → p = q1 ∨ p = q2 ∨ p = q3)
    (h51 : 5 ≤ q1) (h52 : 5 ≤ q2) (h53 : 5 ≤ q3) :
    False := by
  have hspec : FamilySpec 0 u q1 q2 q3 := ⟨hq1, hq2, hq3, hprimes, Or.inl ⟨rfl, h51, h52, h53⟩⟩
  have h2H : InH u g 2 := thm_two_in_H hu3 hodd hg
  have h3nd : ¬ 3 ∣ u := fun h => by
    rcases hprimes 3 prime_3' h with rfl | rfl | rfl <;> omega
  have h3H : InH u g 3 := thm_auto_prime_in_H hu3 hodd hg hP hmin prime_3' (by omega) h3nd
  have hB : ∀ p, IsPrime p → p ∣ 2 ^ 7 * 3 ^ 3 → InH u g p ∧ p ≤ 7 := fun p hp hd => by
    rcases prime_dvd_2_3_pow hp hd with rfl | rfl
    · exact ⟨h2H, by omega⟩
    · exact ⟨h3H, by omega⟩
  have hMs : ∀ M, M ∈ ms_cA → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 := by
    intro M hM
    have hok : ∀ M ∈ ms_cA, 1 ≤ M ∧ M ∣ 2 ^ 7 * 3 ^ 3 := by decide
    have ⟨hpos, hdvd⟩ := hok M hM
    exact smooth_M_ok hPprime hP11 hpos hdvd hB
  have hsched : ∀ d M, (d, M) ∈ sched_sA →
      (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ 3 ≤ d ∧ d ≤ 5 := by
    intro d M hmem
    have hok : ∀ x ∈ sched_sA, 1 ≤ x.2 ∧ x.2 ∣ 2 ^ 7 * 3 ^ 3 ∧ 3 ≤ x.1 ∧ x.1 ≤ 5 := by decide
    have ⟨hpos, hdvd, hlo, hhi⟩ := hok (d, M) hmem
    have ⟨hMH, hcop⟩ := smooth_M_ok hPprime hP11 hpos hdvd hB
    exact ⟨hMH, hcop, hlo, hhi⟩
  let m1 := (u + P - 1) / P
  have ⟨_, _, _, hm1_ge2, _, _⟩ := thm_m1_basic hP hP11
  have hm1_notH := thm_m1_not_in_H hg hP hmin hP11
  by_cases h2 : m1 = 2
  · exact hm1_notH (by show InH u g m1; rw [h2]; exact h2H)
  · by_cases h3 : m1 = 3
    · exact hm1_notH (by show InH u g m1; rw [h3]; exact h3H)
    · by_cases h4 : m1 = 4
      · exact hm1_notH (by show InH u g m1; rw [h4]; exact H_mul h2H h2H)
      · by_cases hlt : m1 ≤ 63
        · exact thm_checkM1List_sound hspec (by omega) hodd hg hP hmin hPprime hP11
            (fun hm3 => False.elim (h3 hm3)) ms_cA hMs rfl (rangeList 5 63) cert_cA chk_cA
            (mem_rangeList 5 63 m1 (by omega) hlt)
        · exact thm_sym_top_sound (U_min := 4) (s_min := 2) (d_init := 3) (max_d := 5)
            hspec (by omega) hg hP hmin hPprime hP11 h2H rfl (by omega) ⟨48, rfl⟩ (by omega) (by omega)
            (by omega) sched_sA rfl hsched cert_sA_0 cert_sA_1 cert_sA_2 cert_sA_3 cert_sA_4 cert_sA_5
            chk_sA_0 chk_sA_1 chk_sA_2 chk_sA_3 chk_sA_4 chk_sA_5

theorem thm_familyB_closed {u q1 q2 q3 P : Nat} {g : Nat → Bool}
    (hu3 : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y) (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hq3 : IsPrime q3)
    (hprimes : ∀ p, IsPrime p → p ∣ u → p = q1 ∨ p = q2 ∨ p = q3)
    (hq1_3 : q1 = 3) (h112 : 11 ≤ q2) (h113 : 11 ≤ q3) :
    False := by
  have hspec : FamilySpec 1 u q1 q2 q3 := ⟨hq1, hq2, hq3, hprimes, Or.inr (Or.inl ⟨rfl, hq1_3, h112, h113⟩)⟩
  have h2H : InH u g 2 := thm_two_in_H hu3 hodd hg
  have h5nd : ¬ 5 ∣ u := fun h => by
    rcases hprimes 5 prime_5' h with rfl | rfl | rfl <;> omega
  have h7nd : ¬ 7 ∣ u := fun h => by
    rcases hprimes 7 prime_7' h with rfl | rfl | rfl <;> omega
  have h5H : InH u g 5 := thm_auto_prime_in_H hu3 hodd hg hP hmin prime_5' (by omega) h5nd
  have h7H : InH u g 7 := thm_auto_prime_in_H hu3 hodd hg hP hmin prime_7' (by omega) h7nd
  have hB : ∀ p, IsPrime p → p ∣ 2 ^ 5 * 5 ^ 1 * 7 ^ 1 → InH u g p ∧ p ≤ 7 := fun p hp hd => by
    rcases prime_dvd_2_5_7_pow hp hd with rfl | rfl | rfl
    · exact ⟨h2H, by omega⟩
    · exact ⟨h5H, by omega⟩
    · exact ⟨h7H, by omega⟩
  have hMs : ∀ M, M ∈ ms_cB → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 := by
    intro M hM
    have hok : ∀ M ∈ ms_cB, 1 ≤ M ∧ M ∣ 2 ^ 5 * 5 ^ 1 * 7 ^ 1 := by decide
    have ⟨hpos, hdvd⟩ := hok M hM
    exact smooth_M_ok hPprime hP11 hpos hdvd hB
  have hsched : ∀ d M, (d, M) ∈ sched_sB →
      (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ 2 ≤ d ∧ d ≤ 3 := by
    intro d M hmem
    have hok : ∀ x ∈ sched_sB, 1 ≤ x.2 ∧ x.2 ∣ 2 ^ 5 * 5 ^ 1 * 7 ^ 1 ∧ 2 ≤ x.1 ∧ x.1 ≤ 3 := by decide
    have ⟨hpos, hdvd, hlo, hhi⟩ := hok (d, M) hmem
    have ⟨hMH, hcop⟩ := smooth_M_ok hPprime hP11 hpos hdvd hB
    exact ⟨hMH, hcop, hlo, hhi⟩
  let m1 := (u + P - 1) / P
  have ⟨_, _, _, hm1_ge2, _, _⟩ := thm_m1_basic hP hP11
  have hm1_notH := thm_m1_not_in_H hg hP hmin hP11
  by_cases h2 : m1 = 2
  · exact hm1_notH (by show InH u g m1; rw [h2]; exact h2H)
  · by_cases h4 : m1 = 4
    · exact hm1_notH (by show InH u g m1; rw [h4]; exact H_mul h2H h2H)
    · by_cases h3 : m1 = 3
      · exact thm_checkM1List_sound hspec (by omega) hodd hg hP hmin hPprime hP11
          (fun _ => Or.inl h5H) ms_cB hMs rfl (3 :: rangeList 5 31) cert_cB chk_cB
          (h3 ▸ List.Mem.head _)
      · by_cases hlt : m1 ≤ 31
        · exact thm_checkM1List_sound hspec (by omega) hodd hg hP hmin hPprime hP11
            (fun _ => Or.inl h5H) ms_cB hMs rfl (3 :: rangeList 5 31) cert_cB chk_cB
            (List.Mem.tail _ (mem_rangeList 5 31 m1 (by omega) hlt))
        · exact thm_sym_top_sound (U_min := 8) (s_min := 3) (d_init := 2) (max_d := 3)
            hspec (by omega) hg hP hmin hPprime hP11 h2H rfl (by omega) ⟨24, rfl⟩ (by omega) (by omega)
            (by omega) sched_sB rfl hsched cert_sB_0 cert_sB_1 cert_sB_2 cert_sB_3 cert_sB_4 cert_sB_5
            chk_sB_0 chk_sB_1 chk_sB_2 chk_sB_3 chk_sB_4 chk_sB_5

theorem thm_familyC_closed {u q1 q2 q3 P : Nat} {g : Nat → Bool}
    (hu3 : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y) (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hq3 : IsPrime q3)
    (hprimes : ∀ p, IsPrime p → p ∣ u → p = q1 ∨ p = q2 ∨ p = q3)
    (hq1_3 : q1 = 3) (hq2_7 : q2 = 7) (h113 : 11 ≤ q3) :
    False := by
  have hspec : FamilySpec 2 u q1 q2 q3 := ⟨hq1, hq2, hq3, hprimes, Or.inr (Or.inr (Or.inl ⟨rfl, hq1_3, hq2_7, h113⟩))⟩
  have h2H : InH u g 2 := thm_two_in_H hu3 hodd hg
  have h5nd : ¬ 5 ∣ u := fun h => by
    rcases hprimes 5 prime_5' h with rfl | rfl | rfl <;> omega
  have h5H : InH u g 5 := thm_auto_prime_in_H hu3 hodd hg hP hmin prime_5' (by omega) h5nd
  have hB : ∀ p, IsPrime p → p ∣ 2 ^ 7 * 5 ^ 2 → InH u g p ∧ p ≤ 7 := fun p hp hd => by
    rcases prime_dvd_2_5_pow hp hd with rfl | rfl
    · exact ⟨h2H, by omega⟩
    · exact ⟨h5H, by omega⟩
  have hMs : ∀ M, M ∈ ms_cC → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 := by
    intro M hM
    have hok : ∀ M ∈ ms_cC, 1 ≤ M ∧ M ∣ 2 ^ 7 * 5 ^ 2 := by decide
    have ⟨hpos, hdvd⟩ := hok M hM
    exact smooth_M_ok hPprime hP11 hpos hdvd hB
  have hsched : ∀ d M, (d, M) ∈ sched_sC →
      (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ 3 ≤ d ∧ d ≤ 5 := by
    intro d M hmem
    have hok : ∀ x ∈ sched_sC, 1 ≤ x.2 ∧ x.2 ∣ 2 ^ 7 * 5 ^ 2 ∧ 3 ≤ x.1 ∧ x.1 ≤ 5 := by decide
    have ⟨hpos, hdvd, hlo, hhi⟩ := hok (d, M) hmem
    have ⟨hMH, hcop⟩ := smooth_M_ok hPprime hP11 hpos hdvd hB
    exact ⟨hMH, hcop, hlo, hhi⟩
  let m1 := (u + P - 1) / P
  have ⟨_, _, _, hm1_ge2, _, _⟩ := thm_m1_basic hP hP11
  have hm1_notH := thm_m1_not_in_H hg hP hmin hP11
  by_cases h2 : m1 = 2
  · exact hm1_notH (by show InH u g m1; rw [h2]; exact h2H)
  · by_cases h4 : m1 = 4
    · exact hm1_notH (by show InH u g m1; rw [h4]; exact H_mul h2H h2H)
    · by_cases h3 : m1 = 3
      · exact thm_checkM1List_sound hspec (by omega) hodd hg hP hmin hPprime hP11
          (fun _ => Or.inl h5H) ms_cC hMs rfl (3 :: rangeList 5 63) cert_cC chk_cC
          (h3 ▸ List.Mem.head _)
      · by_cases hlt : m1 ≤ 63
        · exact thm_checkM1List_sound hspec (by omega) hodd hg hP hmin hPprime hP11
            (fun _ => Or.inl h5H) ms_cC hMs rfl (3 :: rangeList 5 63) cert_cC chk_cC
            (List.Mem.tail _ (mem_rangeList 5 63 m1 (by omega) hlt))
        · exact thm_sym_top_sound (U_min := 4) (s_min := 2) (d_init := 3) (max_d := 5)
            hspec (by omega) hg hP hmin hPprime hP11 h2H rfl (by omega) ⟨48, rfl⟩ (by omega) (by omega)
            (by omega) sched_sC rfl hsched cert_sC_0 cert_sC_1 cert_sC_2 cert_sC_3 cert_sC_4 cert_sC_5
            chk_sC_0 chk_sC_1 chk_sC_2 chk_sC_3 chk_sC_4 chk_sC_5

theorem thm_familyD_closed {u q1 q2 q3 P : Nat} {g : Nat → Bool}
    (hu3 : 3 ≤ u) (hodd : u % 2 = 1) (hg : ValidColoring u g)
    (hP : InD u g P) (hmin : ∀ y, InD u g y → P ≤ y) (hPprime : IsPrime P) (hP11 : 11 ≤ P)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hq3 : IsPrime q3)
    (hprimes : ∀ p, IsPrime p → p ∣ u → p = q1 ∨ p = q2 ∨ p = q3)
    (hq1_3 : q1 = 3) (hq2_5 : q2 = 5) (h173 : 17 ≤ q3) :
    False := by
  have hspec : FamilySpec 3 u q1 q2 q3 := ⟨hq1, hq2, hq3, hprimes, Or.inr (Or.inr (Or.inr ⟨rfl, hq1_3, hq2_5, h173⟩))⟩
  have h2H : InH u g 2 := thm_two_in_H hu3 hodd hg
  have h7nd : ¬ 7 ∣ u := fun h => by
    rcases hprimes 7 prime_7' h with rfl | rfl | rfl <;> omega
  have h7H : InH u g 7 := thm_auto_prime_in_H hu3 hodd hg hP hmin prime_7' (by omega) h7nd
  have hB : ∀ p, IsPrime p → p ∣ 2 ^ 11 * 7 ^ 2 → InH u g p ∧ p ≤ 7 := fun p hp hd => by
    rcases prime_dvd_2_7_pow hp hd with rfl | rfl
    · exact ⟨h2H, by omega⟩
    · exact ⟨h7H, by omega⟩
  have hMs : ∀ M, M ∈ ms_cD → (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 := by
    intro M hM
    have hok : ∀ M ∈ ms_cD, 1 ≤ M ∧ M ∣ 2 ^ 11 * 7 ^ 2 := by decide
    have ⟨hpos, hdvd⟩ := hok M hM
    exact smooth_M_ok hPprime hP11 hpos hdvd hB
  have hsched : ∀ d M, (d, M) ∈ sched_sD →
      (∀ h, h ∣ M → InH u g h) ∧ Nat.gcd P M = 1 ∧ 4 ≤ d ∧ d ≤ 6 := by
    intro d M hmem
    have hok : ∀ x ∈ sched_sD, 1 ≤ x.2 ∧ x.2 ∣ 2 ^ 11 * 7 ^ 2 ∧ 4 ≤ x.1 ∧ x.1 ≤ 6 := by decide
    have ⟨hpos, hdvd, hlo, hhi⟩ := hok (d, M) hmem
    have ⟨hMH, hcop⟩ := smooth_M_ok hPprime hP11 hpos hdvd hB
    exact ⟨hMH, hcop, hlo, hhi⟩
  let m1 := (u + P - 1) / P
  have ⟨_, _, _, hm1_ge2, _, _⟩ := thm_m1_basic hP hP11
  have hm1_notH := thm_m1_not_in_H hg hP hmin hP11
  by_cases h2 : m1 = 2
  · exact hm1_notH (by show InH u g m1; rw [h2]; exact h2H)
  · by_cases h4 : m1 = 4
    · exact hm1_notH (by show InH u g m1; rw [h4]; exact H_mul h2H h2H)
    · by_cases h3 : m1 = 3
      · exact thm_checkM1List_sound hspec (by omega) hodd hg hP hmin hPprime hP11
          (fun _ => Or.inr h7H) ms_cD hMs rfl (3 :: rangeList 5 127) cert_cD chk_cD
          (h3 ▸ List.Mem.head _)
      · by_cases hlt : m1 ≤ 127
        · exact thm_checkM1List_sound hspec (by omega) hodd hg hP hmin hPprime hP11
            (fun _ => Or.inr h7H) ms_cD hMs rfl (3 :: rangeList 5 127) cert_cD chk_cD
            (List.Mem.tail _ (mem_rangeList 5 127 m1 (by omega) hlt))
        · exact thm_sym_top_sound (U_min := 4) (s_min := 2) (d_init := 4) (max_d := 6)
            hspec (by omega) hg hP hmin hPprime hP11 h2H rfl (by omega) ⟨48, rfl⟩ (by omega) (by omega)
            (by omega) sched_sD rfl hsched cert_sD_0 cert_sD_1 cert_sD_2 cert_sD_3 cert_sD_4 cert_sD_5
            chk_sD_0 chk_sD_1 chk_sD_2 chk_sD_3 chk_sD_4 chk_sD_5

theorem odd_of_prime_ge3 {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases h0 : p % 2 = 0
  · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.2 2 h2p with h | h <;> omega
  · omega

theorem prime_not_4 : ¬ IsPrime 4 := fun h => by
  rcases h.2 2 ⟨2, rfl⟩ with h1 | h2 <;> omega
theorem prime_not_6 : ¬ IsPrime 6 := fun h => by
  rcases h.2 2 ⟨3, rfl⟩ with h1 | h2 <;> omega
theorem prime_not_8 : ¬ IsPrime 8 := fun h => by
  rcases h.2 2 ⟨4, rfl⟩ with h1 | h2 <;> omega
theorem prime_not_9 : ¬ IsPrime 9 := fun h => by
  rcases h.2 3 ⟨3, rfl⟩ with h1 | h2 <;> omega
theorem prime_not_10 : ¬ IsPrime 10 := fun h => by
  rcases h.2 2 ⟨5, rfl⟩ with h1 | h2 <;> omega
theorem prime_not_12 : ¬ IsPrime 12 := fun h => by
  rcases h.2 2 ⟨6, rfl⟩ with h1 | h2 <;> omega
theorem prime_not_14 : ¬ IsPrime 14 := fun h => by
  rcases h.2 2 ⟨7, rfl⟩ with h1 | h2 <;> omega
theorem prime_not_15 : ¬ IsPrime 15 := fun h => by
  rcases h.2 3 ⟨5, rfl⟩ with h1 | h2 <;> omega
theorem prime_not_16 : ¬ IsPrime 16 := fun h => by
  rcases h.2 2 ⟨8, rfl⟩ with h1 | h2 <;> omega

theorem thm_all_omega3_prime_powers_closed
    (p1 p2 p3 a1 a2 a3 : Nat) (g : Nat → Bool)
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3)
    (h3p1 : 3 ≤ p1) (hp12 : p1 < p2) (hp23 : p2 < p3)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hg : ValidColoring (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) g) :
    ∀ x : Nat, 1 ≤ x → x < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 →
      Nat.gcd x (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) = 1 → g x = true := by
  let u := p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  intro x hx1 hxu hcop
  cases hgx : g x with
  | true => rfl
  | false =>
    exfalso
    have hD_ex : ∃ y, InD u g y := ⟨x, hx1, hxu, hcop, hgx⟩
    have hodd : u % 2 = 1 :=
      odd_mul (odd_mul (odd_pow (odd_of_prime_ge3 hp1 h3p1))
                       (odd_pow (odd_of_prime_ge3 hp2 (by omega))))
              (odd_pow (odd_of_prime_ge3 hp3 (by omega)))
    have hp1a : 3 ≤ p1 ^ a1 := by
      have : p1 ^ 1 ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) ha1
      simp at this; omega
    have hp2a : 1 ≤ p2 ^ a2 := Nat.one_le_pow a2 p2 (by omega)
    have hp3a : 1 ≤ p3 ^ a3 := Nat.one_le_pow a3 p3 (by omega)
    have hu3 : 3 ≤ u := by
      have h1 : 3 * 1 ≤ p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hp1a hp2a
      have h2 : (3 * 1) * 1 ≤ (p1 ^ a1 * p2 ^ a2) * p3 ^ a3 := Nat.mul_le_mul h1 hp3a
      omega
    have hprimes : ∀ p, IsPrime p → p ∣ u → p = p1 ∨ p = p2 ∨ p = p3 :=
      fun p hp hd => prime_dvd_3prime_prod hp hp1 hp2 hp3 hd
    have ⟨P, hP, hmin⟩ := exists_min_nat (fun y => InD u g y) hD_ex
    have hPprime : IsPrime P := (thm_min_D_prime hu3 hodd hg hP hmin).1
    have hP11 : 11 ≤ P := thm_P_ge_11 hu3 hodd hg hP hmin
    by_cases h5p1 : 5 ≤ p1
    · exact thm_familyA_closed hu3 hodd hg hP hmin hPprime hP11 hp1 hp2 hp3 hprimes
        h5p1 (by omega) (by omega)
    · have hp1_eq : p1 = 3 := by
        by_cases h4 : p1 = 4
        · subst h4; exact False.elim (prime_not_4 hp1)
        · omega
      by_cases h11p2 : 11 ≤ p2
      · exact thm_familyB_closed hu3 hodd hg hP hmin hPprime hP11 hp1 hp2 hp3 hprimes
          hp1_eq h11p2 (by omega)
      · have hp2_cases : p2 = 5 ∨ p2 = 7 := by
          have : p2 = 4 ∨ p2 = 5 ∨ p2 = 6 ∨ p2 = 7 ∨ p2 = 8 ∨ p2 = 9 ∨ p2 = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact False.elim (prime_not_4 hp2)
          · exact Or.inl rfl
          · exact False.elim (prime_not_6 hp2)
          · exact Or.inr rfl
          · exact False.elim (prime_not_8 hp2)
          · exact False.elim (prime_not_9 hp2)
          · exact False.elim (prime_not_10 hp2)
        rcases hp2_cases with hp2_5 | hp2_7
        · by_cases h17p3 : 17 ≤ p3
          · exact thm_familyD_closed hu3 hodd hg hP hmin hPprime hP11 hp1 hp2 hp3 hprimes
              hp1_eq hp2_5 h17p3
          · have hp3_cases : p3 = 7 ∨ p3 = 11 ∨ p3 = 13 := by
              have : p3 = 6 ∨ p3 = 7 ∨ p3 = 8 ∨ p3 = 9 ∨ p3 = 10 ∨ p3 = 11 ∨ p3 = 12 ∨ p3 = 13 ∨ p3 = 14 ∨ p3 = 15 ∨ p3 = 16 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact False.elim (prime_not_6 hp3)
              · exact Or.inl rfl
              · exact False.elim (prime_not_8 hp3)
              · exact False.elim (prime_not_9 hp3)
              · exact False.elim (prime_not_10 hp3)
              · exact Or.inr (Or.inl rfl)
              · exact False.elim (prime_not_12 hp3)
              · exact Or.inr (Or.inr rfl)
              · exact False.elim (prime_not_14 hp3)
              · exact False.elim (prime_not_15 hp3)
              · exact False.elim (prime_not_16 hp3)
            rcases hp3_cases with rfl | rfl | rfl
            · subst hp1_eq; subst hp2_5
              exact thm_K1_closed a1 a2 a3 g ha1 ha2 ha3 hg x ⟨hx1, hxu, hcop, hgx⟩
            · subst hp1_eq; subst hp2_5
              exact thm_K2_closed a1 a2 a3 g ha1 ha2 ha3 hg x ⟨hx1, hxu, hcop, hgx⟩
            · subst hp1_eq; subst hp2_5
              exact thm_K3_closed a1 a2 a3 g ha1 ha2 ha3 hg x ⟨hx1, hxu, hcop, hgx⟩
        · have h11p3 : 11 ≤ p3 := by
            by_cases hlt : p3 < 11
            · have : p3 = 8 ∨ p3 = 9 ∨ p3 = 10 := by omega
              rcases this with rfl | rfl | rfl
              · exact False.elim (prime_not_8 hp3)
              · exact False.elim (prime_not_9 hp3)
              · exact False.elim (prime_not_10 hp3)
            · omega
          exact thm_familyC_closed hu3 hodd hg hP hmin hPprime hP11 hp1 hp2 hp3 hprimes
            hp1_eq hp2_7 h11p3

#print axioms thm_two_in_H
#print axioms thm_P_ge_11
#print axioms thm_K1_closed
#print axioms thm_K2_closed
#print axioms thm_K3_closed
#print axioms thm_checkCTree_sound
#print axioms thm_checkSTree_sound
#print axioms thm_familyA_closed
#print axioms thm_familyB_closed
#print axioms thm_familyC_closed
#print axioms thm_familyD_closed
#print axioms thm_all_omega3_prime_powers_closed

end TaskZ2Omega3PrimePowers
