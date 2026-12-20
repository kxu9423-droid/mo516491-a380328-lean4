import OeisA380328.Basic
import OeisA380328.FifteenPrimeComplete
import OeisA380328.GeneralThreePrimeUnconditional

/-!
# Complete Unconditional Resolution of ALL Three-Prime Moduli (`ω(u) = 3`)

This module closes the sole remaining narrow band `3 ≤ q1 < q2 < p < 4 * q1 * q2` with
`(q1, q2) ∉ {(3, 5), (3, 7)}`, and combines it with `FifteenPrimeComplete` (`u = 15p`) and
`GeneralThreePrimeUnconditional` (`u = 21p` and `p > 4 * q1 * q2`) to deliver the
100% unconditional resolution of **every** squarefree odd three-prime modulus `u = q1 * q2 * p`:

- **Section 1**: 3-prime inclusion-exclusion `countCop3`, `pigeonhole_cop3_inv`, and
  `narrow_band_lower_half_contradict` (kills all `p < r ≤ 4 * q1 * q2` with `8 * r^2 ≤ 27 * u`).
- **Section 2**: 3-prime negative-branch solvers (`solve_neg_M1_3u_three_primes_four` &
  `solve_neg_M1_3u_three_primes_27_8`).
- **Section 3**: 3-prime `M ≥ 3` factoring, `stabilizer_cascade_step_three_primes`, and
  `stabilizer_cascade_to_bound_three_primes`.
- **Section 4**: Grand unconditional theorems `inCleanClosure_full_of_three_prime` and
  `divisibility_of_three_prime` for ALL distinct odd primes `3 ≤ q1 < q2 < p`.
-/

namespace OeisA380328

/-! ## Section 1: 3-Prime Inclusion-Exclusion & Pigeonhole (`8 * r^2 ≤ 27 * u`) -/

theorem odd_of_prime_ge3_t3 {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases he : p % 2 = 0
  · have h2 := hp.2 2 (Nat.dvd_of_mod_eq_zero he); omega
  · omega

private theorem coprime_of_distinct_primes_t3 {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) : Nat.gcd p q = 1 := by
  have hd1 := Nat.gcd_dvd_left p q
  have hd2 := Nat.gcd_dvd_right p q
  rcases hp.2 _ hd1 with h1 | h2
  · exact h1
  · rw [h2] at hd2
    rcases hq.2 _ hd2 with h3 | h4
    · have := hp.1; omega
    · exact absurd h4 hne

theorem coprime_q1q2p_iff_t3 {q1 q2 p x : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p) :
    Nat.gcd x (q1 * q2 * p) = 1 ↔ (x % q1 ≠ 0 ∧ x % q2 ≠ 0 ∧ x % p ≠ 0) := by
  constructor
  · intro hcop
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · have hd1 : q1 ∣ x := Nat.dvd_of_mod_eq_zero h1
      have hd2 : q1 ∣ q1 * q2 * p := ⟨q2 * p, by rw [Nat.mul_assoc]⟩
      have hg := Nat.dvd_gcd hd1 hd2; rw [hcop] at hg
      have := Nat.le_of_dvd (by omega) hg; have := hq1.1; omega
    · have hd1 : q2 ∣ x := Nat.dvd_of_mod_eq_zero h2
      have hd2 : q2 ∣ q1 * q2 * p := ⟨q1 * p, by rw [Nat.mul_comm q1 q2, Nat.mul_assoc]⟩
      have hg := Nat.dvd_gcd hd1 hd2; rw [hcop] at hg
      have := Nat.le_of_dvd (by omega) hg; have := hq2.1; omega
    · have hd1 : p ∣ x := Nat.dvd_of_mod_eq_zero h3
      have hd2 : p ∣ q1 * q2 * p := ⟨q1 * q2, by rw [Nat.mul_comm]⟩
      have hg := Nat.dvd_gcd hd1 hd2; rw [hcop] at hg
      have := Nat.le_of_dvd (by omega) hg; have := hp.1; omega
  · rintro ⟨h1, h2, h3⟩
    have hc1 : Nat.gcd x q1 = 1 := by
      rcases hq1.2 _ (Nat.gcd_dvd_right x q1) with ha | hb
      · exact ha
      · exfalso; have hd := Nat.gcd_dvd_left x q1; rw [hb] at hd
        exact h1 (Nat.mod_eq_zero_of_dvd hd)
    have hc2 : Nat.gcd x q2 = 1 := by
      rcases hq2.2 _ (Nat.gcd_dvd_right x q2) with ha | hb
      · exact ha
      · exfalso; have hd := Nat.gcd_dvd_left x q2; rw [hb] at hd
        exact h2 (Nat.mod_eq_zero_of_dvd hd)
    have hc3 : Nat.gcd x p = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_right x p) with ha | hb
      · exact ha
      · exfalso; have hd := Nat.gcd_dvd_left x p; rw [hb] at hd
        exact h3 (Nat.mod_eq_zero_of_dvd hd)
    have hmul : ∀ a b : Nat, Nat.gcd x a = 1 → Nat.gcd x b = 1 → Nat.gcd x (a * b) = 1 := by
      intro a b ha hb
      rw [Nat.gcd_comm]
      have h1' : Nat.Coprime a x := by rw [Nat.Coprime, Nat.gcd_comm]; exact ha
      have h2' : Nat.Coprime b x := by rw [Nat.Coprime, Nat.gcd_comm]; exact hb
      exact Nat.Coprime.mul_left h1' h2'
    exact hmul (q1 * q2) p (hmul q1 q2 hc1 hc2) hc3

private def countCop3 (q1 q2 p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countCop3 q1 q2 p n +
      if (n + 1) % q1 != 0 && (n + 1) % q2 != 0 && (n + 1) % p != 0 then 1 else 0

private def cop3List (q1 q2 p : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    if (n + 1) % q1 != 0 && (n + 1) % q2 != 0 && (n + 1) % p != 0
    then (n + 1) :: cop3List q1 q2 p n
    else cop3List q1 q2 p n

private theorem cop3List_length (q1 q2 p : Nat) : ∀ n, (cop3List q1 q2 p n).length = countCop3 q1 q2 p n
  | 0 => rfl
  | n + 1 => by
    simp only [cop3List, countCop3]
    split <;> simp [cop3List_length q1 q2 p n]

private theorem mem_cop3List_iff {q1 q2 p n x : Nat} :
    x ∈ cop3List q1 q2 p n ↔ 1 ≤ x ∧ x ≤ n ∧ x % q1 ≠ 0 ∧ x % q2 ≠ 0 ∧ x % p ≠ 0 := by
  induction n with
  | zero => simp [cop3List]; omega
  | succ m ih =>
    simp only [cop3List]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2, h3, h4, h5⟩)
        · exact ⟨by omega, by omega, hc.1.1, hc.1.2, hc.2⟩
        · exact ⟨h1, by omega, h3, h4, h5⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        by_cases heq : x = m + 1
        · exact Or.inl heq
        · exact Or.inr ⟨h1, by omega, h3, h4, h5⟩
    · rename_i hc
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, by omega, h3, h4, h5⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        by_cases heq : x = m + 1
        · exfalso; subst heq
          apply hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          exact ⟨⟨h3, h4⟩, h5⟩
        · exact ⟨h1, by omega, h3, h4, h5⟩

private theorem cop3List_nodup (q1 q2 p : Nat) : ∀ n, (cop3List q1 q2 p n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    simp only [cop3List]
    split
    · rw [List.nodup_cons]
      refine ⟨fun hm => ?_, cop3List_nodup q1 q2 p n⟩
      have := (mem_cop3List_iff.mp hm).2.1; omega
    · exact cop3List_nodup q1 q2 p n

private theorem length_le_of_nodup_subset_t3 {L U : List Nat}
    (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ U) : L.length ≤ U.length := by
  induction L generalizing U with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have haU : a ∈ U := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ U.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (U.erase a).length + 1 = U.length := by
      have := List.length_erase_of_mem haU
      have hpos : 1 ≤ U.length := List.length_pos_of_mem haU
      omega
    simp only [List.length_cons]
    omega

private theorem div_step_t3 (n d : Nat) (hd : 1 ≤ d) :
    (n + 1) / d = n / d + if (n + 1) % d = 0 then 1 else 0 := by
  have h1 := Nat.div_add_mod (n + 1) d
  have h2 := Nat.div_add_mod n d
  have hm1 := Nat.mod_lt (n + 1) (by omega : 0 < d)
  have hm2 := Nat.mod_lt n (by omega : 0 < d)
  split
  · rename_i h0
    have heq : d * ((n + 1) / d) = d * (n / d) + (n % d + 1) := by omega
    by_cases hlt' : n % d + 1 < d
    · have : d * ((n + 1) / d - n / d) = n % d + 1 := by rw [Nat.mul_sub_left_distrib]; omega
      have hpos : 1 ≤ (n + 1) / d - n / d := by
        by_cases hz : (n + 1) / d - n / d = 0
        · rw [hz, Nat.mul_zero] at this; omega
        · omega
      have : d * 1 ≤ d * ((n + 1) / d - n / d) := Nat.mul_le_mul_left d hpos
      omega
    · have : d * ((n + 1) / d) = d * (n / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) this
  · rename_i hne
    have hlt : n % d + 1 < d := by
      by_cases hge : d ≤ n % d + 1
      · have hmod : (n + 1) % d = 0 := by
          have : n + 1 = d * (n / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this, Nat.mul_mod_right]
        exact absurd hmod hne
      · omega
    have hdiv : (n + 1) / d = n / d := by
      have hmul := Nat.div_add_mod (n + 1) d
      by_cases hlt1 : (n + 1) / d < n / d
      · have : d * ((n + 1) / d + 1) ≤ d * (n / d) := Nat.mul_le_mul_left d hlt1
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · by_cases hgt1 : n / d < (n + 1) / d
        · have : d * (n / d + 1) ≤ d * ((n + 1) / d) := Nat.mul_le_mul_left d hgt1
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        · omega
    omega

private theorem mod_mul_zero_iff_t3 {a b x : Nat} (hcop : Nat.gcd a b = 1) :
    x % (a * b) = 0 ↔ x % a = 0 ∧ x % b = 0 := by
  constructor
  · intro h
    have hd : a * b ∣ x := Nat.dvd_of_mod_eq_zero h
    exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨b, rfl⟩ hd),
           Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨a, Nat.mul_comm a b⟩ hd)⟩
  · rintro ⟨ha, hb⟩
    have hda : a ∣ x := Nat.dvd_of_mod_eq_zero ha
    have hdb : b ∣ x := Nat.dvd_of_mod_eq_zero hb
    have hcop' : Nat.Coprime a b := hcop
    exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop' hda hdb)

private theorem countCop3_ie {q1 q2 p : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ p) (h23 : q2 ≠ p) (n : Nat) :
    countCop3 q1 q2 p n + n / q1 + n / q2 + n / p + n / (q1 * q2 * p) =
      n + n / (q1 * q2) + n / (q1 * p) + n / (q2 * p) := by
  have hc12 := coprime_of_distinct_primes_t3 hq1 hq2 h12
  have hc13 := coprime_of_distinct_primes_t3 hq1 hp h13
  have hc23 := coprime_of_distinct_primes_t3 hq2 hp h23
  have hc12_3 : Nat.gcd (q1 * q2) p = 1 := Nat.Coprime.mul_left hc13 hc23
  have hq1_pos : 1 ≤ q1 := by have := hq1.1; omega
  have hq2_pos : 1 ≤ q2 := by have := hq2.1; omega
  have hp_pos : 1 ≤ p := by have := hp.1; omega
  have h12_pos : 1 ≤ q1 * q2 := Nat.mul_pos hq1_pos hq2_pos
  have h13_pos : 1 ≤ q1 * p := Nat.mul_pos hq1_pos hp_pos
  have h23_pos : 1 ≤ q2 * p := Nat.mul_pos hq2_pos hp_pos
  have h123_pos : 1 ≤ q1 * q2 * p := Nat.mul_pos h12_pos hp_pos
  induction n with
  | zero => simp [countCop3]
  | succ m ih =>
    simp only [countCop3]
    rw [div_step_t3 m q1 hq1_pos, div_step_t3 m q2 hq2_pos, div_step_t3 m p hp_pos,
        div_step_t3 m (q1 * q2) h12_pos, div_step_t3 m (q1 * p) h13_pos,
        div_step_t3 m (q2 * p) h23_pos, div_step_t3 m (q1 * q2 * p) h123_pos]
    have hm12 := mod_mul_zero_iff_t3 hc12 (x := m + 1)
    have hm13 := mod_mul_zero_iff_t3 hc13 (x := m + 1)
    have hm23 := mod_mul_zero_iff_t3 hc23 (x := m + 1)
    have hm123 := mod_mul_zero_iff_t3 hc12_3 (x := m + 1)
    by_cases d1 : (m + 1) % q1 = 0 <;>
    by_cases d2 : (m + 1) % q2 = 0 <;>
    by_cases d3 : (m + 1) % p = 0 <;>
    simp [d1, d2, d3, hm12, hm13, hm23, hm123] <;> omega

private theorem nat_div_antitone_t3 {n a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) : n / b ≤ n / a := by
  have h1 : a * (n / b) ≤ b * (n / b) := Nat.mul_le_mul_right _ hab
  have h2 : b * (n / b) ≤ n := Nat.mul_div_le n b
  have h3 : a * (n / b) ≤ n := Nat.le_trans h1 h2
  have h4 := Nat.div_add_mod n a
  have h5 := Nat.mod_lt n (by omega : 0 < a)
  by_cases hgt : n / a < n / b
  · have : a * (n / a + 1) ≤ a * (n / b) := Nat.mul_le_mul_left a hgt
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  · omega

private theorem countCop3_ge_drop_t3 {q1 q2 p : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ p) (h23 : q2 ≠ p) (n : Nat) :
    n + n / (q1 * q2) ≤ countCop3 q1 q2 p n + n / q1 + n / q2 + n / p := by
  have hie := countCop3_ie hq1 hq2 hp h12 h13 h23 n
  have hq1_pos : 1 ≤ q1 := by have := hq1.1; omega
  have hq2_pos : 1 ≤ q2 := by have := hq2.1; omega
  have hp_pos : 1 ≤ p := by have := hp.1; omega
  have hle : q1 * p ≤ q1 * q2 * p := by
    have : q1 * p * 1 ≤ q1 * p * q2 := Nat.mul_le_mul_left (q1 * p) hq2_pos
    have heq : q1 * p * q2 = q1 * q2 * p := by rw [Nat.mul_assoc, Nat.mul_comm p q2, ← Nat.mul_assoc]
    omega
  have hdle : n / (q1 * q2 * p) ≤ n / (q1 * p) :=
    nat_div_antitone_t3 (Nat.mul_pos hq1_pos hp_pos) hle
  have h0 : 0 ≤ n / (q2 * p) := Nat.zero_le _
  have hsum : n + n / (q1 * q2) + n / (q1 * q2 * p) ≤
      n + n / (q1 * q2) + n / (q1 * p) + n / (q2 * p) := by omega
  omega

private theorem countCop3_ge_simple_t3 {q1 q2 p : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ p) (h23 : q2 ≠ p) (n : Nat) :
    n ≤ countCop3 q1 q2 p n + n / q1 + n / q2 + n / p := by
  have h := countCop3_ge_drop_t3 hq1 hq2 hp h12 h13 h23 n
  exact Nat.le_trans (Nat.le_add_right _ _) h

private theorem nodup_map_of_inj_on_t3 {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have hab := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb
    exact hnd.1 (hab ▸ hb)

private theorem countCop3_ge_drop2_t3 {q1 q2 p : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ p) (h23 : q2 ≠ p) (n : Nat) :
    n + n / (q1 * q2) + n / (q1 * p) ≤ countCop3 q1 q2 p n + n / q1 + n / q2 + n / p := by
  have hie := countCop3_ie hq1 hq2 hp h12 h13 h23 n
  have hq1_pos : 1 ≤ q1 := by have := hq1.1; omega
  have hq2_pos : 1 ≤ q2 := by have := hq2.1; omega
  have hp_pos : 1 ≤ p := by have := hp.1; omega
  have hle : q2 * p ≤ q1 * q2 * p := by
    have : 1 * (q2 * p) ≤ q1 * (q2 * p) := Nat.mul_le_mul_right (q2 * p) hq1_pos
    rw [Nat.one_mul, ← Nat.mul_assoc] at this
    exact this
  have hdle : n / (q1 * q2 * p) ≤ n / (q2 * p) :=
    nat_div_antitone_t3 (Nat.mul_pos hq2_pos hp_pos) hle
  omega

private theorem mul_div_le_of_le_t3 {n a b : Nat} (hab : a ≤ b) : a * (n / b) ≤ n :=
  Nat.le_trans (Nat.mul_le_mul_right _ hab) (Nat.mul_div_le n b)

private theorem div_mul_ge_sub_t3 (n a : Nat) (ha : 1 ≤ a) : n ≤ a * (n / a) + (a - 1) := by
  have h1 := Nat.div_add_mod n a
  have h2 := Nat.mod_lt n (by omega : 0 < a)
  omega

private def checkTwoGt311 (n : Nat) : Bool :=
  n < 2 * (n + n / 33 - n / 3 - n / 11 - n / 13)

private theorem checkTwoGt311_range :
    (List.range 21).all (fun i => checkTwoGt311 (13 + i)) = true := by decide

private theorem lin_two_gt_of_bound {n c d1 d2 d3 D K : Nat}
    (hn : 1 ≤ n) (hge : n ≤ c + d1 + d2 + d3)
    (hsum : D * (d1 + d2 + d3) ≤ K * n) (hDK : 2 * K < D) :
    n < 2 * c := by
  have h1 : D * n ≤ D * c + D * (d1 + d2 + d3) := by
    calc D * n ≤ D * (c + (d1 + d2 + d3)) := Nat.mul_le_mul_left D (by omega)
      _ = D * c + D * (d1 + d2 + d3) := Nat.mul_add D c _
  have h2 : 2 * K * n < D * n := by
    have : 2 * K + 1 ≤ D := hDK
    have hmul := Nat.mul_le_mul_right n this
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h3 : D * n ≤ D * c + K * n := by omega
  have h4 : 2 * (D * n) ≤ 2 * (D * c) + 2 * (K * n) := by omega
  have h5 : D * n < 2 * (D * c) := by
    have : 2 * (K * n) = 2 * K * n := (Nat.mul_assoc 2 K n).symm
    omega
  have h6 : D * n < D * (2 * c) := by
    have : 2 * (D * c) = D * (2 * c) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 D, Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left h6

private theorem countCop3_two_gt {q1 q2 p r : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hr : p < r) :
    r - 1 < 2 * countCop3 q1 q2 p (r - 1) := by
  have hge := countCop3_ge_drop_t3 hq1 hq2 hp (by omega) (by omega) (by omega) (r - 1)
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  have hpo := odd_of_prime_ge3_t3 hp (by omega)
  have hn_pos : 1 ≤ r - 1 := by omega
  by_cases hq1_ge5 : 5 ≤ q1
  · have hq2_ge7 : 7 ≤ q2 := by omega
    have hp_ge11 : 11 ≤ p := by
      have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
      omega
    have m1 : 5 * ((r - 1) / q1) ≤ r - 1 := mul_div_le_of_le_t3 hq1_ge5
    have m2 : 7 * ((r - 1) / q2) ≤ r - 1 := mul_div_le_of_le_t3 hq2_ge7
    have m3 : 11 * ((r - 1) / p) ≤ r - 1 := mul_div_le_of_le_t3 hp_ge11
    have hsum : 385 * ((r - 1) / q1 + (r - 1) / q2 + (r - 1) / p) ≤ 167 * (r - 1) := by
      generalize (r - 1) / q1 = d1 at m1 ⊢
      generalize (r - 1) / q2 = d2 at m2 ⊢
      generalize (r - 1) / p = d3 at m3 ⊢
      omega
    exact lin_two_gt_of_bound hn_pos (countCop3_ge_simple_t3 hq1 hq2 hp (by omega) (by omega) (by omega) (r - 1)) hsum (by omega)
  · have hq1_eq3 : q1 = 3 := by omega
    subst hq1_eq3
    have hq2_ge11 : 11 ≤ q2 := by
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
    have hp_ge13 : 13 ≤ p := by omega
    by_cases hq2_11 : q2 = 11
    · subst hq2_11
      by_cases hn34 : 34 ≤ r - 1
      · have m1 : 3 * ((r - 1) / 3) ≤ r - 1 := Nat.mul_div_le (r - 1) 3
        have m2 : 11 * ((r - 1) / 11) ≤ r - 1 := Nat.mul_div_le (r - 1) 11
        have m3 : 13 * ((r - 1) / p) ≤ r - 1 := mul_div_le_of_le_t3 hp_ge13
        have m12 : r - 1 ≤ 33 * ((r - 1) / 33) + 32 := div_mul_ge_sub_t3 (r - 1) 33 (by omega)
        generalize (r - 1) / 3 = d1 at m1 hge
        generalize (r - 1) / 11 = d2 at m2 hge
        generalize (r - 1) / p = d3 at m3 hge
        generalize (r - 1) / 33 = d12 at m12 hge
        generalize countCop3 3 11 p (r - 1) = c at hge ⊢
        omega
      · have hd3 : (r - 1) / p ≤ (r - 1) / 13 := nat_div_antitone_t3 (by omega) hp_ge13
        have hmem : (r - 1) - 13 ∈ List.range 21 := List.mem_range.mpr (by omega)
        have hchk := List.all_eq_true.mp checkTwoGt311_range ((r - 1) - 13) hmem
        have heq : 13 + ((r - 1) - 13) = r - 1 := by omega
        rw [heq] at hchk
        simp only [checkTwoGt311, decide_eq_true_eq] at hchk
        generalize (r - 1) / 3 = d1 at hge hchk
        generalize (r - 1) / 11 = d2 at hge hchk
        generalize (r - 1) / 13 = d3' at hd3 hchk
        generalize (r - 1) / p = d3 at hge hd3
        generalize (r - 1) / 33 = d12 at hge hchk
        omega
    · have hq2_ge13 : 13 ≤ q2 := by omega
      have hp_ge17 : 17 ≤ p := by
        have h15 : p ≠ 15 := fun h => by subst h; have := hp.2 3 ⟨5, rfl⟩; omega
        omega
      have m1 : 3 * ((r - 1) / 3) ≤ r - 1 := Nat.mul_div_le (r - 1) 3
      have m2 : 13 * ((r - 1) / q2) ≤ r - 1 := mul_div_le_of_le_t3 hq2_ge13
      have m3 : 17 * ((r - 1) / p) ≤ r - 1 := mul_div_le_of_le_t3 hp_ge17
      have hsum : 663 * ((r - 1) / 3 + (r - 1) / q2 + (r - 1) / p) ≤ 311 * (r - 1) := by
        generalize (r - 1) / 3 = d1 at m1 ⊢
        generalize (r - 1) / q2 = d2 at m2 ⊢
        generalize (r - 1) / p = d3 at m3 ⊢
        omega
      exact lin_two_gt_of_bound hn_pos (countCop3_ge_simple_t3 hq1 hq2 hp (by omega) (by omega) (by omega) (r - 1)) hsum (by omega)

private def checkEightNinths31117 (r : Nat) : Bool :=
  let a := (8 * r) / 9
  let b := r - 1
  let ca := a + a / 33 - a / 3 - a / 11 - a / 17
  let cb := b + b / 33 - b / 3 - b / 11 - b / 17
  b < ca + cb

private theorem checkEightNinths31117_range :
    (List.range 25).all (fun i => checkEightNinths31117 (37 + i)) = true := by decide

private def checkEightNinths31113 (r : Nat) : Bool :=
  let a := (8 * r) / 9
  let b := r - 1
  let ca := a + a / 33 + a / 39 - a / 3 - a / 11 - a / 13
  let cb := b + b / 33 + b / 39 - b / 3 - b / 11 - b / 13
  b < ca + cb

private theorem checkEightNinths31113_range :
    (List.range 50).all (fun i => checkEightNinths31113 (37 + i)) = true := by decide

private theorem countCop3_eight_ninths_gt {q1 q2 p r : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hr37 : 37 ≤ r) :
    r - 1 < countCop3 q1 q2 p ((8 * r) / 9) + countCop3 q1 q2 p (r - 1) := by
  have hab9 : 8 * (r - 1) ≤ 9 * ((8 * r) / 9) := by
    have h1 := Nat.div_add_mod (8 * r) 9
    have h2 := Nat.mod_lt (8 * r) (by omega : 0 < 9)
    omega
  have hge1 := countCop3_ge_drop_t3 hq1 hq2 hp (by omega) (by omega) (by omega) ((8 * r) / 9)
  have hge2 := countCop3_ge_drop_t3 hq1 hq2 hp (by omega) (by omega) (by omega) (r - 1)
  have hs1 := countCop3_ge_simple_t3 hq1 hq2 hp (by omega) (by omega) (by omega) ((8 * r) / 9)
  have hs2 := countCop3_ge_simple_t3 hq1 hq2 hp (by omega) (by omega) (by omega) (r - 1)
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  have hpo := odd_of_prime_ge3_t3 hp (by omega)
  by_cases hq1_ge5 : 5 ≤ q1
  · have hq2_ge7 : 7 ≤ q2 := by omega
    have hp_ge11 : 11 ≤ p := by
      have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
      omega
    have m1a := mul_div_le_of_le_t3 (n := (8 * r) / 9) hq1_ge5
    have m2a := mul_div_le_of_le_t3 (n := (8 * r) / 9) hq2_ge7
    have m3a := mul_div_le_of_le_t3 (n := (8 * r) / 9) hp_ge11
    have m1b := mul_div_le_of_le_t3 (n := r - 1) hq1_ge5
    have m2b := mul_div_le_of_le_t3 (n := r - 1) hq2_ge7
    have m3b := mul_div_le_of_le_t3 (n := r - 1) hp_ge11
    generalize (8 * r) / 9 = a at hab9 hs1 m1a m2a m3a ⊢
    have hb36 : 36 ≤ r - 1 := by omega
    generalize r - 1 = b at hb36 hab9 hs2 m1b m2b m3b ⊢
    generalize a / q1 = d1a at hs1 m1a
    generalize a / q2 = d2a at hs1 m2a
    generalize a / p = d3a at hs1 m3a
    generalize b / q1 = d1b at hs2 m1b
    generalize b / q2 = d2b at hs2 m2b
    generalize b / p = d3b at hs2 m3b
    generalize countCop3 q1 q2 p a = ca at hs1 ⊢
    generalize countCop3 q1 q2 p b = cb at hs2 ⊢
    omega
  · have hq1_eq3 : q1 = 3 := by omega
    subst hq1_eq3
    have hq2_ge11 : 11 ≤ q2 := by
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
    by_cases hq2_11 : q2 = 11
    · subst hq2_11
      by_cases hp_13 : p = 13
      · subst hp_13
        have h2a := countCop3_ge_drop2_t3 hq1 hq2 hp (by omega) (by omega) (by omega) ((8 * r) / 9)
        have h2b := countCop3_ge_drop2_t3 hq1 hq2 hp (by omega) (by omega) (by omega) (r - 1)
        by_cases hr87 : 87 ≤ r
        · have m1a : 3 * (((8 * r) / 9) / 3) ≤ (8 * r) / 9 := Nat.mul_div_le _ 3
          have m2a : 11 * (((8 * r) / 9) / 11) ≤ (8 * r) / 9 := Nat.mul_div_le _ 11
          have m3a : 13 * (((8 * r) / 9) / 13) ≤ (8 * r) / 9 := Nat.mul_div_le _ 13
          have m12a := div_mul_ge_sub_t3 ((8 * r) / 9) 33 (by omega)
          have m13a := div_mul_ge_sub_t3 ((8 * r) / 9) 39 (by omega)
          have m1b : 3 * ((r - 1) / 3) ≤ r - 1 := Nat.mul_div_le _ 3
          have m2b : 11 * ((r - 1) / 11) ≤ r - 1 := Nat.mul_div_le _ 11
          have m3b : 13 * ((r - 1) / 13) ≤ r - 1 := Nat.mul_div_le _ 13
          have m12b := div_mul_ge_sub_t3 (r - 1) 33 (by omega)
          have m13b := div_mul_ge_sub_t3 (r - 1) 39 (by omega)
          generalize (8 * r) / 9 = a at hab9 h2a m1a m2a m3a m12a m13a ⊢
          generalize a / 3 = d1a at h2a m1a
          generalize a / 11 = d2a at h2a m2a
          generalize a / 13 = d3a at h2a m3a
          generalize a / 33 = d12a at h2a m12a
          generalize a / 39 = d13a at h2a m13a
          generalize (r - 1) / 3 = d1b at h2b m1b
          generalize (r - 1) / 11 = d2b at h2b m2b
          generalize (r - 1) / 13 = d3b at h2b m3b
          generalize (r - 1) / 33 = d12b at h2b m12b
          generalize (r - 1) / 39 = d13b at h2b m13b
          generalize countCop3 3 11 13 a = ca at h2a ⊢
          generalize countCop3 3 11 13 (r - 1) = cb at h2b ⊢
          omega
        · have hmem : r - 37 ∈ List.range 50 := List.mem_range.mpr (by omega)
          have hchk := List.all_eq_true.mp checkEightNinths31113_range (r - 37) hmem
          have heq : 37 + (r - 37) = r := by omega
          rw [heq] at hchk
          simp only [checkEightNinths31113, decide_eq_true_eq] at hchk
          generalize (8 * r) / 9 = a at h2a hchk ⊢
          generalize a / 3 = d1a at h2a hchk
          generalize a / 11 = d2a at h2a hchk
          generalize a / 13 = d3a at h2a hchk
          generalize a / 33 = d12a at h2a hchk
          generalize a / 39 = d13a at h2a hchk
          generalize (r - 1) / 3 = d1b at h2b hchk
          generalize (r - 1) / 11 = d2b at h2b hchk
          generalize (r - 1) / 13 = d3b at h2b hchk
          generalize (r - 1) / 33 = d12b at h2b hchk
          generalize (r - 1) / 39 = d13b at h2b hchk
          omega
      · have hp_ge17 : 17 ≤ p := by
          have h15 : p ≠ 15 := fun h => by subst h; have := hp.2 3 ⟨5, rfl⟩; omega
          omega
        by_cases hr62 : 62 ≤ r
        · have m1a : 3 * (((8 * r) / 9) / 3) ≤ (8 * r) / 9 := Nat.mul_div_le _ 3
          have m2a : 11 * (((8 * r) / 9) / 11) ≤ (8 * r) / 9 := Nat.mul_div_le _ 11
          have m3a := mul_div_le_of_le_t3 (n := (8 * r) / 9) hp_ge17
          have m12a := div_mul_ge_sub_t3 ((8 * r) / 9) 33 (by omega)
          have m1b : 3 * ((r - 1) / 3) ≤ r - 1 := Nat.mul_div_le _ 3
          have m2b : 11 * ((r - 1) / 11) ≤ r - 1 := Nat.mul_div_le _ 11
          have m3b := mul_div_le_of_le_t3 (n := r - 1) hp_ge17
          have m12b := div_mul_ge_sub_t3 (r - 1) 33 (by omega)
          generalize (8 * r) / 9 = a at hab9 hge1 m1a m2a m3a m12a ⊢
          generalize a / 3 = d1a at hge1 m1a
          generalize a / 11 = d2a at hge1 m2a
          generalize a / p = d3a at hge1 m3a
          generalize a / 33 = d12a at hge1 m12a
          generalize (r - 1) / 3 = d1b at hge2 m1b
          generalize (r - 1) / 11 = d2b at hge2 m2b
          generalize (r - 1) / p = d3b at hge2 m3b
          generalize (r - 1) / 33 = d12b at hge2 m12b
          generalize countCop3 3 11 p a = ca at hge1 ⊢
          generalize countCop3 3 11 p (r - 1) = cb at hge2 ⊢
          omega
        · have d3a := nat_div_antitone_t3 (n := (8 * r) / 9) (by omega) hp_ge17
          have d3b := nat_div_antitone_t3 (n := r - 1) (by omega) hp_ge17
          have hmem : r - 37 ∈ List.range 25 := List.mem_range.mpr (by omega)
          have hchk := List.all_eq_true.mp checkEightNinths31117_range (r - 37) hmem
          have heq : 37 + (r - 37) = r := by omega
          rw [heq] at hchk
          simp only [checkEightNinths31117, decide_eq_true_eq] at hchk
          generalize (8 * r) / 9 = a at hge1 d3a hchk ⊢
          generalize a / 3 = d1a at hge1 hchk
          generalize a / 11 = d2a at hge1 hchk
          generalize a / 17 = d3a' at d3a hchk
          generalize a / p = d3a_v at hge1 d3a
          generalize a / 33 = d12a at hge1 hchk
          generalize (r - 1) / 3 = d1b at hge2 hchk
          generalize (r - 1) / 11 = d2b at hge2 hchk
          generalize (r - 1) / 17 = d3b' at d3b hchk
          generalize (r - 1) / p = d3b_v at hge2 d3b
          generalize (r - 1) / 33 = d12b at hge2 hchk
          omega
    · by_cases hq2_13 : q2 = 13
      · subst hq2_13
        have hp_ge17 : 17 ≤ p := by
          have h15 : p ≠ 15 := fun h => by subst h; have := hp.2 3 ⟨5, rfl⟩; omega
          omega
        have m1a : 3 * (((8 * r) / 9) / 3) ≤ (8 * r) / 9 := Nat.mul_div_le _ 3
        have m2a : 13 * (((8 * r) / 9) / 13) ≤ (8 * r) / 9 := Nat.mul_div_le _ 13
        have m3a := mul_div_le_of_le_t3 (n := (8 * r) / 9) hp_ge17
        have m12a := div_mul_ge_sub_t3 ((8 * r) / 9) 39 (by omega)
        have m1b : 3 * ((r - 1) / 3) ≤ r - 1 := Nat.mul_div_le _ 3
        have m2b : 13 * ((r - 1) / 13) ≤ r - 1 := Nat.mul_div_le _ 13
        have m3b := mul_div_le_of_le_t3 (n := r - 1) hp_ge17
        have m12b := div_mul_ge_sub_t3 (r - 1) 39 (by omega)
        generalize (8 * r) / 9 = a at hab9 hge1 m1a m2a m3a m12a ⊢
        generalize a / 3 = d1a at hge1 m1a
        generalize a / 13 = d2a at hge1 m2a
        generalize a / p = d3a at hge1 m3a
        generalize a / 39 = d12a at hge1 m12a
        generalize (r - 1) / 3 = d1b at hge2 m1b
        generalize (r - 1) / 13 = d2b at hge2 m2b
        generalize (r - 1) / p = d3b at hge2 m3b
        generalize (r - 1) / 39 = d12b at hge2 m12b
        generalize countCop3 3 13 p a = ca at hge1 ⊢
        generalize countCop3 3 13 p (r - 1) = cb at hge2 ⊢
        omega
      · have hq2_ge17 : 17 ≤ q2 := by
          have h15 : q2 ≠ 15 := fun h => by subst h; have := hq2.2 3 ⟨5, rfl⟩; omega
          omega
        have hp_ge19 : 19 ≤ p := by omega
        have m1a : 3 * (((8 * r) / 9) / 3) ≤ (8 * r) / 9 := Nat.mul_div_le _ 3
        have m2a := mul_div_le_of_le_t3 (n := (8 * r) / 9) hq2_ge17
        have m3a := mul_div_le_of_le_t3 (n := (8 * r) / 9) hp_ge19
        have m1b : 3 * ((r - 1) / 3) ≤ r - 1 := Nat.mul_div_le _ 3
        have m2b := mul_div_le_of_le_t3 (n := r - 1) hq2_ge17
        have m3b := mul_div_le_of_le_t3 (n := r - 1) hp_ge19
        generalize (8 * r) / 9 = a at hab9 hs1 m1a m2a m3a ⊢
        generalize a / 3 = d1a at hs1 m1a
        generalize a / q2 = d2a at hs1 m2a
        generalize a / p = d3a at hs1 m3a
        generalize (r - 1) / 3 = d1b at hs2 m1b
        generalize (r - 1) / q2 = d2b at hs2 m2b
        generalize (r - 1) / p = d3b at hs2 m3b
        generalize countCop3 3 q2 p a = ca at hs1 ⊢
        generalize countCop3 3 q2 p (r - 1) = cb at hs2 ⊢
        omega

private theorem mod_inv_prime_t3 {r x : Nat} (hr : IsPrime r) (hx1 : 1 ≤ x) (hxr : x < r) :
    ∃ y, 1 ≤ y ∧ y < r ∧ (x * y) % r = 1 := by
  have hr2 : 2 ≤ r := hr.1
  have hcop : Nat.gcd x r = 1 := by
    rcases hr.2 _ (Nat.gcd_dvd_right x r) with h1 | h2
    · exact h1
    · exfalso
      have hd := Nat.gcd_dvd_left x r; rw [h2] at hd
      have := Nat.le_of_dvd (by omega) hd; omega
  have hinj : ∀ a b, 1 ≤ a → a < r → 1 ≤ b → b < r → (a * x) % r = (b * x) % r → a = b := by
    intro a b ha1 har hb1 hbr heq
    by_cases hlt : a < b
    · exfalso
      have hd : r ∣ (b - a) * x := by
        have h1 := Nat.div_add_mod (b * x) r
        have h2 := Nat.div_add_mod (a * x) r
        have hsub : (b - a) * x = r * ((b * x) / r - (a * x) / r) := by
          rw [Nat.sub_mul, Nat.mul_sub_left_distrib]
          have : a * x ≤ b * x := Nat.mul_le_mul_right x (by omega)
          have hq : (a * x) / r ≤ (b * x) / r := by
            by_cases hgt : (b * x) / r < (a * x) / r
            · have : r * ((b * x) / r + 1) ≤ r * ((a * x) / r) := Nat.mul_le_mul_left r hgt
              rw [Nat.mul_add, Nat.mul_one] at this; omega
            · omega
          omega
        exact ⟨_, hsub⟩
      have hcop' : Nat.Coprime r x := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
      have hdba : r ∣ (b - a) := Nat.Coprime.dvd_of_dvd_mul_right hcop' hd
      have := Nat.le_of_dvd (by omega) hdba; omega
    · by_cases hgt : b < a
      · exfalso
        have hd : r ∣ (a - b) * x := by
          have h1 := Nat.div_add_mod (a * x) r
          have h2 := Nat.div_add_mod (b * x) r
          have hsub : (a - b) * x = r * ((a * x) / r - (b * x) / r) := by
            rw [Nat.sub_mul, Nat.mul_sub_left_distrib]
            have : b * x ≤ a * x := Nat.mul_le_mul_right x (by omega)
            have hq : (b * x) / r ≤ (a * x) / r := by
              by_cases hgt' : (a * x) / r < (b * x) / r
              · have : r * ((a * x) / r + 1) ≤ r * ((b * x) / r) := Nat.mul_le_mul_left r hgt'
                rw [Nat.mul_add, Nat.mul_one] at this; omega
              · omega
            omega
          exact ⟨_, hsub⟩
        have hcop' : Nat.Coprime r x := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
        have hdab : r ∣ (a - b) := Nat.Coprime.dvd_of_dvd_mul_right hcop' hd
        have := Nat.le_of_dvd (by omega) hdab; omega
      · omega
  have hnz : ∀ a, 1 ≤ a → a < r → 1 ≤ (a * x) % r := by
    intro a ha1 har
    by_cases hz : (a * x) % r = 0
    · exfalso
      have hd : r ∣ a * x := Nat.dvd_of_mod_eq_zero hz
      have hcop' : Nat.Coprime r x := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
      have hda : r ∣ a := Nat.Coprime.dvd_of_dvd_mul_right hcop' hd
      have := Nat.le_of_dvd (by omega) hda; omega
    · omega
  let L := (List.range (r - 1)).map (fun i => ((i + 1) * x) % r)
  let U := (List.range (r - 1)).map (· + 1)
  have hlenL : L.length = r - 1 := by simp [L]
  have hlenU : U.length = r - 1 := by simp [U]
  have hnodup : L.Nodup := by
    apply nodup_map_of_inj_on_t3 List.nodup_range
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have := hinj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) heq
    omega
  have hsub : ∀ v ∈ L, v ∈ U := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    rw [List.mem_map]
    have h1 := hnz (i + 1) (by omega) (by omega)
    have hlt := Nat.mod_lt ((i + 1) * x) (by omega : 0 < r)
    exact ⟨((i + 1) * x) % r - 1, List.mem_range.mpr (by omega), by omega⟩
  have h1U : 1 ∈ U := by
    rw [List.mem_map]; exact ⟨0, List.mem_range.mpr (by omega), rfl⟩
  have h1_mem : 1 ∈ L := by
    apply Classical.byContradiction
    intro hnot
    have hsub' : ∀ v ∈ L, v ∈ U.erase 1 := by
      intro v hv
      exact (List.mem_erase_of_ne (fun heq => by subst heq; exact hnot hv)).mpr (hsub v hv)
    have hle := length_le_of_nodup_subset_t3 hnodup hsub'
    have her := List.length_erase_of_mem h1U
    omega
  rw [List.mem_map] at h1_mem
  rcases h1_mem with ⟨i, hi, heq⟩
  rw [List.mem_range] at hi
  exact ⟨i + 1, by omega, by omega, by rw [Nat.mul_comm]; exact heq⟩

private theorem pigeonhole_cop3_inv {q1 q2 p u r lim : Nat}
    (hr : IsPrime r) (hr_cop : Nat.gcd r u = 1)
    (hlim : lim ≤ r - 1)
    (hcnt : r - 1 < countCop3 q1 q2 p lim + countCop3 q1 q2 p (r - 1)) :
    ∃ x y, 1 ≤ x ∧ x ≤ r - 1 ∧ x % q1 ≠ 0 ∧ x % q2 ≠ 0 ∧ x % p ≠ 0 ∧
      1 ≤ y ∧ y ≤ lim ∧ y % q1 ≠ 0 ∧ y % q2 ≠ 0 ∧ y % p ≠ 0 ∧
      r ∣ x * y + u := by
  have hr2 : 2 ≤ r := hr.1
  have hu_ne0 : u % r ≠ 0 := by
    intro h0
    have hd : r ∣ u := Nat.dvd_of_mod_eq_zero h0
    have hg : r ∣ Nat.gcd r u := Nat.dvd_gcd (Nat.dvd_refl r) hd
    rw [hr_cop] at hg
    have := Nat.le_of_dvd (by omega) hg; omega
  have hinv_exists : ∀ y, 1 ≤ y → y < r → ∃ x, 1 ≤ x ∧ x < r ∧ r ∣ x * y + u := by
    intro y hy1 hyr
    rcases mod_inv_prime_t3 hr hy1 hyr with ⟨inv, hinv1, hinvr, hmod⟩
    let w := (u * inv) % r
    have hw_ne0 : w ≠ 0 := by
      intro hz
      have hd : r ∣ u * inv := Nat.dvd_of_mod_eq_zero hz
      have hcop_u : Nat.Coprime r u := hr_cop
      have hdi : r ∣ inv := Nat.Coprime.dvd_of_dvd_mul_left hcop_u hd
      have := Nat.le_of_dvd (by omega) hdi; omega
    have hw_lt : w < r := Nat.mod_lt _ (by omega)
    let x := r - w
    refine ⟨x, by omega, by omega, ?_⟩
    have h1 : (x * y + u) % r = 0 := by
      have hxy : (x * y + w * y) % r = 0 := by
        have : x * y + w * y = r * y := by rw [← Nat.add_mul]; congr 1; omega
        rw [this, Nat.mul_mod_right]
      have hwy : (w * y) % r = u % r := by
        change (((u * inv) % r) * y) % r = u % r
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod,
            Nat.mul_comm inv y, hmod, Nat.mul_one, Nat.mod_mod]
      have hadd : ((x * y + u) % r) = ((x * y) % r + u % r) % r := Nat.add_mod _ _ _
      rw [hadd, ← hwy, ← Nat.add_mod, hxy]
    exact Nat.dvd_of_mod_eq_zero h1
  let f : Nat → Nat := fun y =>
    if hy : 1 ≤ y ∧ y < r then Classical.choose (hinv_exists y hy.1 hy.2) else 0
  have hf_spec : ∀ y, 1 ≤ y → y < r → 1 ≤ f y ∧ f y < r ∧ r ∣ f y * y + u := by
    intro y hy1 hyr
    simp only [f, hy1, hyr, and_self, dite_true]
    exact Classical.choose_spec (hinv_exists y hy1 hyr)
  have hf_inj : ∀ y1 y2, 1 ≤ y1 → y1 < r → 1 ≤ y2 → y2 < r → f y1 = f y2 → y1 = y2 := by
    intro y1 y2 h1a h1b h2a h2b heq
    have hs1 := hf_spec y1 h1a h1b
    have hs2 := hf_spec y2 h2a h2b
    rw [heq] at hs1
    have hx_cop : Nat.Coprime r (f y2) := by
      rcases hr.2 _ (Nat.gcd_dvd_left r (f y2)) with ha | hb
      · exact ha
      · exfalso; have hd := Nat.gcd_dvd_right r (f y2); rw [hb] at hd
        have := Nat.le_of_dvd (by omega) hd; omega
    by_cases hlt : y1 < y2
    · exfalso
      have hd : r ∣ f y2 * (y2 - y1) := by
        rcases hs1.2.2 with ⟨k1, hk1⟩
        rcases hs2.2.2 with ⟨k2, hk2⟩
        have hmul : f y2 * y1 ≤ f y2 * y2 := Nat.mul_le_mul_left (f y2) (by omega)
        have hk : k1 ≤ k2 := by
          by_cases hgt : k2 < k1
          · have : r * (k2 + 1) ≤ r * k1 := Nat.mul_le_mul_left r hgt
            rw [Nat.mul_add, Nat.mul_one] at this; omega
          · omega
        refine ⟨k2 - k1, ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
      have hdy : r ∣ y2 - y1 := Nat.Coprime.dvd_of_dvd_mul_left hx_cop hd
      have := Nat.le_of_dvd (by omega) hdy; omega
    · by_cases hgt : y2 < y1
      · exfalso
        have hd : r ∣ f y2 * (y1 - y2) := by
          rcases hs1.2.2 with ⟨k1, hk1⟩
          rcases hs2.2.2 with ⟨k2, hk2⟩
          have hmul : f y2 * y2 ≤ f y2 * y1 := Nat.mul_le_mul_left (f y2) (by omega)
          have hk : k2 ≤ k1 := by
            by_cases hgt' : k1 < k2
            · have : r * (k1 + 1) ≤ r * k2 := Nat.mul_le_mul_left r hgt'
              rw [Nat.mul_add, Nat.mul_one] at this; omega
            · omega
          refine ⟨k1 - k2, ?_⟩
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
        have hdy : r ∣ y1 - y2 := Nat.Coprime.dvd_of_dvd_mul_left hx_cop hd
        have := Nat.le_of_dvd (by omega) hdy; omega
      · omega
  let A := (cop3List q1 q2 p lim).map f
  let B := cop3List q1 q2 p (r - 1)
  have hA_nd : A.Nodup := by
    apply nodup_map_of_inj_on_t3 (cop3List_nodup q1 q2 p lim)
    intro y1 hy1 y2 hy2 heq
    have h1 := mem_cop3List_iff.mp hy1
    have h2 := mem_cop3List_iff.mp hy2
    exact hf_inj y1 y2 h1.1 (by omega) h2.1 (by omega) heq
  have hB_nd : B.Nodup := cop3List_nodup q1 q2 p (r - 1)
  have hlenAB : r - 1 < (A ++ B).length := by
    rw [List.length_append, List.length_map, cop3List_length, cop3List_length]; exact hcnt
  let U := (List.range (r - 1)).map (· + 1)
  have hsubAB : ∀ z ∈ A ++ B, z ∈ U := by
    intro z hz
    rw [List.mem_append] at hz
    rcases hz with hzA | hzB
    · rw [List.mem_map] at hzA
      rcases hzA with ⟨y, hy, rfl⟩
      have h1 := mem_cop3List_iff.mp hy
      have hs := hf_spec y h1.1 (by omega)
      rw [List.mem_map]
      exact ⟨f y - 1, List.mem_range.mpr (by omega), by omega⟩
    · have h1 := mem_cop3List_iff.mp hzB
      rw [List.mem_map]
      exact ⟨z - 1, List.mem_range.mpr (by omega), by omega⟩
  have hnot_nd : ¬ (A ++ B).Nodup := by
    intro hnd
    have hle := length_le_of_nodup_subset_t3 hnd hsubAB
    have hUlen : U.length = r - 1 := by simp [U]
    omega
  have hinter : ∃ z, z ∈ A ∧ z ∈ B := by
    apply Classical.byContradiction
    intro hnone
    apply hnot_nd
    rw [List.nodup_append]
    refine ⟨hA_nd, hB_nd, fun a ha b hb heq => ?_⟩
    exact hnone ⟨a, ha, heq ▸ hb⟩
  rcases hinter with ⟨x, hxA, hxB⟩
  rw [List.mem_map] at hxA
  rcases hxA with ⟨y, hy, rfl⟩
  have hy_spec := mem_cop3List_iff.mp hy
  have hx_spec := mem_cop3List_iff.mp hxB
  have hfs := hf_spec y hy_spec.1 (by omega)
  exact ⟨f y, y, hx_spec.1, hx_spec.2.1, hx_spec.2.2.1, hx_spec.2.2.2.1, hx_spec.2.2.2.2,
    hy_spec.1, hy_spec.2.1, hy_spec.2.2.1, hy_spec.2.2.2.1, hy_spec.2.2.2.2, hfs.2.2⟩

theorem gcd_mul_eq_one_t3 {a b u : Nat}
    (ha : Nat.gcd a u = 1) (hb : Nat.gcd b u = 1) : Nat.gcd (a * b) u = 1 := by
  have h1 : Nat.Coprime a u := ha
  have h2 : Nat.Coprime b u := hb
  exact Nat.Coprime.mul_left h1 h2

private theorem inCleanClosure_of_pigeonhole_cop3 {q1 q2 p r lim : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (hr : IsPrime r) (hru : r < q1 * q2 * p)
    (hr_cop : Nat.gcd r (q1 * q2 * p) = 1)
    (hlim : lim ≤ r - 1)
    (hcnt : r - 1 < countCop3 q1 q2 p lim + countCop3 q1 q2 p (r - 1))
    (hprod : (r - 1) * lim < 3 * (q1 * q2 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (q1 * q2 * p) = 1 → InCleanClosure (q1 * q2 * p) x) :
    InCleanClosure (q1 * q2 * p) r := by
  let u := q1 * q2 * p
  have hu_ge : 3 ≤ u := by
    have h1 := hq1.1; have h2 := hq2.1; have h3 := hp.1
    have : 2 * 2 * 2 ≤ q1 * q2 * p := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    omega
  rcases pigeonhole_cop3_inv (u := u) hr hr_cop hlim hcnt with
    ⟨x, y, hx1, hxr, hx1', hx2', hx3', hy1, hyl, hy1', hy2', hy3', hdvd⟩
  have hx_cop : Nat.gcd x u = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hx1', hx2', hx3'⟩
  have hy_cop : Nat.gcd y u = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hy1', hy2', hy3'⟩
  have hx_in : InCleanClosure u x := hmin x hx1 (by omega) hx_cop
  have hy_in : InCleanClosure u y := hmin y hy1 (by omega) hy_cop
  have hxy_lt : x * y < 3 * u := Nat.lt_of_le_of_lt (Nat.mul_le_mul hxr hyl) hprod
  have hxy_ne0 : (x * y) % u ≠ 0 := by
    have hcop_xy := gcd_mul_eq_one_t3 hx_cop hy_cop
    intro h0
    have hud : u ∣ x * y := Nat.dvd_of_mod_eq_zero h0
    have hg : u ∣ Nat.gcd (x * y) u := Nat.dvd_gcd hud (Nat.dvd_refl _)
    rw [hcop_xy] at hg
    have := Nat.le_of_dvd (by omega) hg; omega
  have hxy_in : InCleanClosure u ((x * y) % u) :=
    InCleanClosure.of_mul hx_in hy_in (by omega) hxy_ne0
  have hq_lt3 : (x * y) / u < 3 := Nat.div_lt_of_lt_mul (by omega : x * y < u * 3)
  have hdiv_eq : (x * y) % u + ((x * y) / u + 1) * u = x * y + u := by
    have hdm : u * ((x * y) / u) + (x * y) % u = x * y := Nat.div_add_mod (x * y) u
    have hmul : ((x * y) / u + 1) * u = u * ((x * y) / u) + u := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hr_dvd' : r ∣ (x * y) % u + ((x * y) / u + 1) * u := by rw [hdiv_eq]; exact hdvd
  have hstep := InCleanClosure.of_dvd hxy_in (by omega : (x * y) / u + 1 ≤ 3) hr_dvd'
    (by rw [Nat.mod_eq_of_lt hru]; have := hr.1; omega)
  rwa [Nat.mod_eq_of_lt hru] at hstep

/-- **Section 1 Main Result**: Kills every missing prime `r > p` with `8 * r^2 ≤ 27 * u`. -/
theorem narrow_band_lower_half_contradict {q1 q2 p r : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hr : IsPrime r) (hpr : p < r) (hru : r < q1 * q2 * p)
    (hr_cop : Nat.gcd r (q1 * q2 * p) = 1)
    (h8r2 : 8 * (r * r) ≤ 27 * (q1 * q2 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (q1 * q2 * p) = 1 → InCleanClosure (q1 * q2 * p) x) :
    InCleanClosure (q1 * q2 * p) r := by
  by_cases hsmall : (r - 1) * (r - 1) < 3 * (q1 * q2 * p)
  · have hcnt := countCop3_two_gt hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hpr
    exact inCleanClosure_of_pigeonhole_cop3 hq1 hq2 hp hr hru hr_cop (Nat.le_refl _)
      (by omega) hsmall hmin
  · -- `3 * u ≤ (r - 1)^2` and `u ≥ 385` => `(r - 1)^2 ≥ 1155` => `r ≥ 35`; since `r` is prime, `r ≥ 37`!
    have hu_ge385 : 385 ≤ q1 * q2 * p := by
      have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
      have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
      have hpo := odd_of_prime_ge3_t3 hp (by omega)
      by_cases h5 : 5 ≤ q1
      · have hq2_7 : 7 ≤ q2 := by omega
        have hp_11 : 11 ≤ p := by
          have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
          omega
        have : 5 * 7 * 11 ≤ q1 * q2 * p := Nat.mul_le_mul (Nat.mul_le_mul h5 hq2_7) hp_11
        omega
      · have hq1_3' : q1 = 3 := by omega
        subst hq1_3'
        have hq2_11 : 11 ≤ q2 := by
          have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
          omega
        have hp_13 : 13 ≤ p := by omega
        have : 3 * 11 * 13 ≤ 3 * q2 * p := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hq2_11) hp_13
        omega
    have hr37 : 37 ≤ r := by
      have h34 : ¬ (r - 1 ≤ 33) := by
        intro hle
        have : (r - 1) * (r - 1) ≤ 33 * 33 := Nat.mul_le_mul hle hle
        omega
      have hr35 : 35 ≤ r := by omega
      have h35 : r ≠ 35 := fun h => by subst h; have := hr.2 5 ⟨7, rfl⟩; omega
      have h36 : r ≠ 36 := fun h => by subst h; have := hr.2 2 ⟨18, rfl⟩; omega
      omega
    have hcnt := countCop3_eight_ninths_gt hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hr37
    have hprod : (r - 1) * ((8 * r) / 9) < 3 * (q1 * q2 * p) := by
      have h9 : 9 * ((8 * r) / 9) ≤ 8 * r := Nat.mul_div_le (8 * r) 9
      have h1 : 9 * ((r - 1) * ((8 * r) / 9)) = (r - 1) * (9 * ((8 * r) / 9)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 9 (r - 1), Nat.mul_assoc]
      have h2 : (r - 1) * (9 * ((8 * r) / 9)) ≤ (r - 1) * (8 * r) :=
        Nat.mul_le_mul_left (r - 1) h9
      have h3 : (r - 1) * (8 * r) < 8 * (r * r) := by
        have : (r - 1) * (8 * r) + 8 * r = 8 * (r * r) := by
          calc (r - 1) * (8 * r) + 8 * r = (r - 1) * (8 * r) + 1 * (8 * r) := by rw [Nat.one_mul]
            _ = (r - 1 + 1) * (8 * r) := (Nat.add_mul _ _ _).symm
            _ = r * (8 * r) := by rw [Nat.sub_add_cancel (by omega)]
            _ = 8 * (r * r) := by rw [← Nat.mul_assoc, Nat.mul_comm r 8, Nat.mul_assoc]
        omega
      omega
    exact inCleanClosure_of_pigeonhole_cop3 hq1 hq2 hp hr hru hr_cop (by omega) hcnt hprod hmin


/-! ## Section 2: 3-Prime Negative-Branch Solvers (`4 * u` and `(27 / 8) * u`) -/

theorem isStabilizer_one_t3 {u : Nat} (hu : 2 ≤ u) : IsStabilizer u 1 :=
  ⟨by omega, by omega, Nat.gcd_one_left u, fun a ha _ hau _ => by
    rw [Nat.one_mul, Nat.mod_eq_of_lt hau]; exact ha⟩

theorem isStabilizer_pow_two_t3 {u : Nat} (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1) (e : Nat)
    (he : 2 ^ e < u) : IsStabilizer u (2 ^ e) := by
  have hst2 : IsStabilizer u 2 := isStabilizer_two hu3 hu_odd
  have hp := isStabilizer_pow (by omega) hst2 e
  rwa [Nat.mod_eq_of_lt he] at hp

theorem isStabilizer_mul_lt_t3 {u h1 h2 : Nat} (hu : 2 ≤ u)
    (hs1 : IsStabilizer u h1) (hs2 : IsStabilizer u h2) (hlt : h1 * h2 < u) :
    IsStabilizer u (h1 * h2) := by
  have hm := isStabilizer_mul hu hs1 hs2
  rwa [Nat.mod_eq_of_lt hlt] at hm

/-- Positive `(w, k)` win: if `k * d < u`, `w ∣ (u - k * d)`, `w` and `k` are stabilizers,
    and `den * (B + 1) * ((u - k * d) / w) ≤ num * u`, then `∃ g` stabilizer achieving the bound. -/
theorem neg_pos_win_t3 {u B num den a d g0 c1 k w : Nat}
    (hu3 : 3 ≤ u) (hd1 : 1 ≤ d) (hw_pos : 1 ≤ w)
    (hst_g0 : IsStabilizer u g0) (hst_k : IsStabilizer u k) (hst_w : IsStabilizer u w)
    (hx : (g0 * a) % u + d = c1 * u)
    (hkd_lt : k * d < u) (hdvd : w ∣ (u - k * d))
    (hbound : den * (B + 1) * ((u - k * d) / w) ≤ num * u) :
    ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
  rcases isStabilizer_inv (by omega) hst_w with ⟨winv, hst_winv, hwinv_mod⟩
  let g := (winv * ((k * g0) % u)) % u
  have hst_g : IsStabilizer u g :=
    isStabilizer_mul (by omega) hst_winv (isStabilizer_mul (by omega) hst_k hst_g0)
  let y := (u - k * d) / w
  have hwy : w * y = u - k * d := Nat.mul_div_cancel' hdvd
  have hkd_pos : 1 ≤ k * d := Nat.mul_pos hst_k.1 hd1
  have hy_lt : y < u := by
    have : 1 * y ≤ w * y := Nat.mul_le_mul_right y hw_pos
    rw [Nat.one_mul, hwy] at this
    omega
  have hkg_mod : (k * g0 * a) % u = (u - k * d) % u := by
    have h1 : (k * ((g0 * a) % u) + k * d) % u = 0 := by
      have : k * ((g0 * a) % u) + k * d = (k * c1) * u := by
        rw [← Nat.mul_add, hx, ← Nat.mul_assoc]
      rw [this, Nat.mul_mod_left]
    have h2 : (k * ((g0 * a) % u)) % u = (k * g0 * a) % u := by
      rw [Nat.mul_assoc k g0 a, mul_mod_eq]
    have h3 : ((k * g0 * a) % u + k * d) % u = 0 := by
      rw [Nat.add_mod, ← h2, Nat.mod_mod, ← Nat.add_mod, h1]
    have hlt_a : (k * g0 * a) % u < u := Nat.mod_lt _ (by omega)
    have hsum : (k * g0 * a) % u + k * d = u ∨ (k * g0 * a) % u + k * d = 0 := by
      have hdm := Nat.div_add_mod ((k * g0 * a) % u + k * d) u
      rw [h3, Nat.add_zero] at hdm
      match hq : ((k * g0 * a) % u + k * d) / u with
      | 0 => rw [hq, Nat.mul_zero] at hdm; exact Or.inr hdm.symm
      | 1 => rw [hq, Nat.mul_one] at hdm; exact Or.inl hdm.symm
      | n + 2 =>
        rw [hq] at hdm
        have h2u : u * 2 ≤ u * (n + 2) := Nat.mul_le_mul_left u (by omega)
        change u * (n + 2) = _ at hdm
        omega
    rcases hsum with heq | h0
    · rw [Nat.mod_eq_of_lt (by omega : u - k * d < u)]; omega
    · have : k * d = 0 := by omega
      rw [this, Nat.sub_zero, Nat.mod_self]; omega
  have hga_eq : (g * a) % u = y := by
    have hstep1 : (g * a) % u = (winv * ((k * g0 * a) % u)) % u := by
      change (((winv * ((k * g0) % u)) % u) * a) % u = _
      rw [mod_mul_eq, Nat.mul_assoc, ← mul_mod_eq, mod_mul_eq, mul_mod_eq]
    rw [hstep1, hkg_mod, mul_mod_eq, ← hwy, ← Nat.mul_assoc, ← mod_mul_eq, hwinv_mod,
        Nat.one_mul, Nat.mod_eq_of_lt hy_lt]
  exact ⟨g, hst_g, by rw [hga_eq]; exact hbound⟩

/-- Negative `(w, k)` descent: if `u < k * d`, `w ∣ (k * d - u)`, `w` and `k` are stabilizers,
    and `d' = (k * d - u) / w < d`, then `g'` has `(g' * a) % u + d' = c' * u`. -/
theorem neg_desc_step_t3 {u a d g0 c1 k w : Nat}
    (hu3 : 3 ≤ u) (_hd1 : 1 ≤ d) (_hw_pos : 1 ≤ w)
    (hst_g0 : IsStabilizer u g0) (hst_k : IsStabilizer u k) (hst_w : IsStabilizer u w)
    (hx : (g0 * a) % u + d = c1 * u)
    (hkd_gt : u < k * d) (hdvd : w ∣ (k * d - u))
    (hdesc : (k * d - u) / w < d) :
    ∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer u g' ∧ (g' * a) % u + d' = c' * u := by
  have hw_cop : Nat.gcd w u = 1 := hst_w.2.2.1
  rcases isStabilizer_inv (by omega) hst_w with ⟨winv, hst_winv, hwinv_mod⟩
  let g' := (winv * ((k * g0) % u)) % u
  have hst_g' : IsStabilizer u g' :=
    isStabilizer_mul (by omega) hst_winv (isStabilizer_mul (by omega) hst_k hst_g0)
  let d' := (k * d - u) / w
  have hwd' : w * d' = k * d - u := Nat.mul_div_cancel' hdvd
  have hd'_pos : 1 ≤ d' := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hwd'; omega
  have hmod0 : (g' * a + d') % u = 0 := by
    have h1 : (w * (g' * a + d')) % u = 0 := by
      have hwga : (w * (g' * a)) % u = (k * g0 * a) % u := by
        change (w * (((winv * ((k * g0) % u)) % u) * a)) % u = _
        rw [← Nat.mul_assoc, ← mod_mul_eq (w * ((winv * ((k * g0) % u)) % u)) a u,
            mul_mod_eq, ← Nat.mul_assoc, ← mod_mul_eq (w * winv) ((k * g0) % u) u,
            Nat.mul_comm w winv, hwinv_mod, Nat.one_mul, Nat.mod_mod, mod_mul_eq]
      have hadd : (w * (g' * a + d')) % u = ((w * (g' * a)) % u + (w * d') % u) % u := by
        rw [Nat.mul_add, Nat.add_mod]
      rw [hadd, hwga, hwd']
      have hkg : (k * g0 * a) % u = (k * ((g0 * a) % u)) % u := by
        rw [Nat.mul_assoc k g0 a, mul_mod_eq]
      rw [hkg, ← Nat.add_mod]
      have heq : k * ((g0 * a) % u) + (k * d - u) + u = (k * c1) * u := by
        have hsum : k * ((g0 * a) % u) + k * d = (k * c1) * u := by
          rw [← Nat.mul_add, hx, ← Nat.mul_assoc]
        omega
      have hkc : 1 ≤ k * c1 := by
        by_cases h0 : k * c1 = 0
        · rw [h0, Nat.zero_mul] at heq; omega
        · omega
      have hsub : k * ((g0 * a) % u) + (k * d - u) = (k * c1 - 1) * u := by
        rw [Nat.sub_mul, Nat.one_mul]; omega
      rw [hsub, Nat.mul_mod_left]
    have hdvd_w : u ∣ w * (g' * a + d') := Nat.dvd_of_mod_eq_zero h1
    have hcop_uw : Nat.Coprime u w := by rw [Nat.Coprime, Nat.gcd_comm]; exact hw_cop
    exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.dvd_of_dvd_mul_left hcop_uw hdvd_w)
  have hmod0' : ((g' * a) % u + d') % u = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod0
  rcases Nat.dvd_of_mod_eq_zero hmod0' with ⟨c', hc'⟩
  exact ⟨d', g', c', hd'_pos, hdesc, hst_g', by rw [hc', Nat.mul_comm]⟩

/-- Stripping a stabilizer divisor `w ∣ d` (`2 ≤ w`) strictly reduces `d` to `d / w < d`. -/
theorem neg_strip_factor_t3 {u a d g0 c1 w : Nat}
    (hu3 : 3 ≤ u) (hd1 : 1 ≤ d) (hw2 : 2 ≤ w)
    (hst_g0 : IsStabilizer u g0) (hst_w : IsStabilizer u w)
    (hx : (g0 * a) % u + d = c1 * u) (hdvd : w ∣ d) :
    ∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer u g' ∧ (g' * a) % u + d' = c' * u := by
  have hw_cop : Nat.gcd w u = 1 := hst_w.2.2.1
  rcases isStabilizer_inv (by omega) hst_w with ⟨winv, hst_winv, hwinv_mod⟩
  let g' := (winv * g0) % u
  have hst_g' : IsStabilizer u g' := isStabilizer_mul (by omega) hst_winv hst_g0
  let d' := d / w
  have hwd' : w * d' = d := Nat.mul_div_cancel' hdvd
  have hd'_pos : 1 ≤ d' := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hwd'; omega
  have hd'_lt : d' < d := by
    have : 2 * d' ≤ w * d' := Nat.mul_le_mul_right d' hw2
    omega
  have hmod0 : ((g' * a) % u + d') % u = 0 := by
    have h1 : (w * (g' * a + d')) % u = 0 := by
      have hwga : (w * (g' * a)) % u = (g0 * a) % u := by
        change (w * (((winv * g0) % u) * a)) % u = _
        rw [← Nat.mul_assoc, ← mod_mul_eq (w * ((winv * g0) % u)) a u,
            mul_mod_eq, ← Nat.mul_assoc, ← mod_mul_eq (w * winv) g0 u,
            Nat.mul_comm w winv, hwinv_mod, Nat.one_mul, mod_mul_eq]
      rw [Nat.mul_add, Nat.add_mod, hwga, hwd', ← Nat.add_mod]
      rw [Nat.add_mod, ← Nat.add_mod]
      have hsum : ((g0 * a) % u + d) % u = 0 := by rw [hx, Nat.mul_mod_left]
      rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hsum
    have hdvd_w : u ∣ w * (g' * a + d') := Nat.dvd_of_mod_eq_zero h1
    have hcop_uw : Nat.Coprime u w := by rw [Nat.Coprime, Nat.gcd_comm]; exact hw_cop
    have hu_dvd := Nat.Coprime.dvd_of_dvd_mul_left hcop_uw hdvd_w
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hu_dvd
  rcases Nat.dvd_of_mod_eq_zero hmod0 with ⟨c', hc'⟩
  exact ⟨d', g', c', hd'_pos, hd'_lt, hst_g', by rw [hc', Nat.mul_comm]⟩

/-- Smoothness checker: `isSmoothT3 lo n = true` iff `n ≥ 1` has no prime factor `≥ lo`
    (for `lo ≤ 13`, strips factors `2, 3, 5, 7, 11` that are `< lo`). -/
private def stripPrime (p : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if p ≤ 1 then n else if n % p == 0 then stripPrime p fuel (n / p) else n

def isSmoothT3 (lo n : Nat) : Bool :=
  if n == 0 then false
  else
    let n1 := if 2 < lo then stripPrime 2 10 n else n
    let n2 := if 3 < lo then stripPrime 3 8 n1 else n1
    let n3 := if 5 < lo then stripPrime 5 6 n2 else n2
    let n4 := if 7 < lo then stripPrime 7 5 n3 else n3
    let n5 := if 11 < lo then stripPrime 11 4 n4 else n4
    n5 == 1

private theorem not_dvd_of_stripPrime {q p fuel n : Nat}
    (hq : IsPrime q) (hpq : p < q) (hd : q ∣ n) : q ∣ stripPrime p fuel n := by
  induction fuel generalizing n with
  | zero => exact hd
  | succ f ih =>
    simp only [stripPrime]
    split
    · exact hd
    · split
      · rename_i h1 hmod
        simp only [beq_iff_eq] at hmod
        apply ih
        have hpd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpd
        have hcop : Nat.Coprime q p := by
          rcases hq.2 _ (Nat.gcd_dvd_left q p) with ha | hb
          · exact ha
          · exfalso; have hd2 := Nat.gcd_dvd_right q p; rw [hb] at hd2
            have := Nat.le_of_dvd (by omega) hd2; omega
        rw [← hmul] at hd
        exact Nat.Coprime.dvd_of_dvd_mul_left hcop hd
      · exact hd

theorem not_dvd_of_isSmoothT3 {q lo n : Nat}
    (hq : IsPrime q) (hlo : lo ≤ q) (hsm : isSmoothT3 lo n = true) : ¬ (q ∣ n) := by
  intro hd
  unfold isSmoothT3 at hsm
  split at hsm
  · cases hsm
  · dsimp only at hsm
    simp only [beq_iff_eq] at hsm
    let n1 := if 2 < lo then stripPrime 2 10 n else n
    let n2 := if 3 < lo then stripPrime 3 8 n1 else n1
    let n3 := if 5 < lo then stripPrime 5 6 n2 else n2
    let n4 := if 7 < lo then stripPrime 7 5 n3 else n3
    let n5 := if 11 < lo then stripPrime 11 4 n4 else n4
    have h1 : q ∣ n1 := by
      dsimp only [n1]; split
      · exact not_dvd_of_stripPrime hq (by omega) hd
      · exact hd
    have h2 : q ∣ n2 := by
      dsimp only [n2]; split
      · exact not_dvd_of_stripPrime hq (by omega) h1
      · exact h1
    have h3 : q ∣ n3 := by
      dsimp only [n3]; split
      · exact not_dvd_of_stripPrime hq (by omega) h2
      · exact h2
    have h4 : q ∣ n4 := by
      dsimp only [n4]; split
      · exact not_dvd_of_stripPrime hq (by omega) h3
      · exact h3
    have h5 : q ∣ n5 := by
      dsimp only [n5]; split
      · exact not_dvd_of_stripPrime hq (by omega) h4
      · exact h4
    change n5 = 1 at hsm
    rw [hsm] at h5
    have hle := Nat.le_of_dvd (by omega) h5
    have := hq.1
    omega

/-- Two distinct naturals `a < b` cannot both be divisible by `q` if `¬ (q ∣ b - a)`. -/
theorem not_both_mod_zero_of_not_dvd {q a b : Nat} (hab : a < b)
    (hnd : ¬ (q ∣ (b - a))) (ha : a % q = 0) (hb : b % q = 0) : False := by
  have hda : q ∣ a := Nat.dvd_of_mod_eq_zero ha
  have hdb : q ∣ b := Nat.dvd_of_mod_eq_zero hb
  rcases hda with ⟨ka, hka⟩
  rcases hdb with ⟨kb, hkb⟩
  apply hnd
  refine ⟨kb - ka, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Pigeonhole on a 3-element smooth-difference triple. -/
theorem exists_coprime_of_smooth_triple {q1 q2 p lo a b c : Nat}
    (hq2 : IsPrime q2) (hp : IsPrime p) (hlo2 : lo ≤ q2) (hlop : lo ≤ p)
    (hab : a < b) (hbc : b < c)
    (ha1 : a % q1 ≠ 0) (hb1 : b % q1 ≠ 0) (hc1 : c % q1 ≠ 0)
    (s1 : isSmoothT3 lo (b - a) = true)
    (s2 : isSmoothT3 lo (c - b) = true)
    (s3 : isSmoothT3 lo (c - a) = true) :
    (a % q1 ≠ 0 ∧ a % q2 ≠ 0 ∧ a % p ≠ 0) ∨
    (b % q1 ≠ 0 ∧ b % q2 ≠ 0 ∧ b % p ≠ 0) ∨
    (c % q1 ≠ 0 ∧ c % q2 ≠ 0 ∧ c % p ≠ 0) := by
  have nd2_ab := not_dvd_of_isSmoothT3 hq2 hlo2 s1
  have nd2_bc := not_dvd_of_isSmoothT3 hq2 hlo2 s2
  have nd2_ac := not_dvd_of_isSmoothT3 hq2 hlo2 s3
  have ndp_ab := not_dvd_of_isSmoothT3 hp hlop s1
  have ndp_bc := not_dvd_of_isSmoothT3 hp hlop s2
  have ndp_ac := not_dvd_of_isSmoothT3 hp hlop s3
  by_cases ha2 : a % q2 = 0
  · have hb2 : b % q2 ≠ 0 := fun h => not_both_mod_zero_of_not_dvd hab nd2_ab ha2 h
    have hc2 : c % q2 ≠ 0 := fun h => not_both_mod_zero_of_not_dvd (by omega) nd2_ac ha2 h
    by_cases hbp : b % p = 0
    · have hcp : c % p ≠ 0 := fun h => not_both_mod_zero_of_not_dvd hbc ndp_bc hbp h
      exact Or.inr (Or.inr ⟨hc1, hc2, hcp⟩)
    · exact Or.inr (Or.inl ⟨hb1, hb2, hbp⟩)
  · by_cases hap : a % p = 0
    · have hbp : b % p ≠ 0 := fun h => not_both_mod_zero_of_not_dvd hab ndp_ab hap h
      have hcp : c % p ≠ 0 := fun h => not_both_mod_zero_of_not_dvd (by omega) ndp_ac hap h
      by_cases hb2 : b % q2 = 0
      · have hc2 : c % q2 ≠ 0 := fun h => not_both_mod_zero_of_not_dvd hbc nd2_bc hb2 h
        exact Or.inr (Or.inr ⟨hc1, hc2, hcp⟩)
      · exact Or.inr (Or.inl ⟨hb1, hb2, hbp⟩)
    · exact Or.inl ⟨ha1, ha2, hap⟩

/-- Pigeonhole on a 4-element smooth-difference quadruple. -/
theorem exists_coprime_of_smooth_quad {q1 q2 p lo a b c d : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (hlo1 : lo ≤ q1) (hlo2 : lo ≤ q2) (hlop : lo ≤ p)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (sab : isSmoothT3 lo (b - a) = true) (sac : isSmoothT3 lo (c - a) = true)
    (sad : isSmoothT3 lo (d - a) = true) (sbc : isSmoothT3 lo (c - b) = true)
    (sbd : isSmoothT3 lo (d - b) = true) (scd : isSmoothT3 lo (d - c) = true) :
    (a % q1 ≠ 0 ∧ a % q2 ≠ 0 ∧ a % p ≠ 0) ∨
    (b % q1 ≠ 0 ∧ b % q2 ≠ 0 ∧ b % p ≠ 0) ∨
    (c % q1 ≠ 0 ∧ c % q2 ≠ 0 ∧ c % p ≠ 0) ∨
    (d % q1 ≠ 0 ∧ d % q2 ≠ 0 ∧ d % p ≠ 0) := by
  by_cases ha1 : a % q1 = 0
  · have hb1 : b % q1 ≠ 0 := fun h => not_both_mod_zero_of_not_dvd hab (not_dvd_of_isSmoothT3 hq1 hlo1 sab) ha1 h
    have hc1 : c % q1 ≠ 0 := fun h => not_both_mod_zero_of_not_dvd (by omega) (not_dvd_of_isSmoothT3 hq1 hlo1 sac) ha1 h
    have hd1 : d % q1 ≠ 0 := fun h => not_both_mod_zero_of_not_dvd (by omega) (not_dvd_of_isSmoothT3 hq1 hlo1 sad) ha1 h
    rcases exists_coprime_of_smooth_triple hq2 hp hlo2 hlop hbc hcd hb1 hc1 hd1 sbc scd sbd with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · by_cases hb1 : b % q1 = 0
    · have hc1 : c % q1 ≠ 0 := fun h => not_both_mod_zero_of_not_dvd hbc (not_dvd_of_isSmoothT3 hq1 hlo1 sbc) hb1 h
      have hd1 : d % q1 ≠ 0 := fun h => not_both_mod_zero_of_not_dvd (by omega) (not_dvd_of_isSmoothT3 hq1 hlo1 sbd) hb1 h
      rcases exists_coprime_of_smooth_triple hq2 hp hlo2 hlop (by omega) hcd ha1 hc1 hd1 sac scd sad with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · by_cases hc1 : c % q1 = 0
      · have hd1 : d % q1 ≠ 0 := fun h => not_both_mod_zero_of_not_dvd hcd (not_dvd_of_isSmoothT3 hq1 hlo1 scd) hc1 h
        rcases exists_coprime_of_smooth_triple hq2 hp hlo2 hlop hab (by omega) ha1 hb1 hd1 sab sbd sad with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases exists_coprime_of_smooth_triple hq2 hp hlo2 hlop hab hbc ha1 hb1 hc1 sab sbc sac with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))

/-- Modular inverse of `d` mod `w` when `Nat.gcd d w = 1` and `2 ≤ w`. -/
private theorem mod_inv_coprime_t3 {d w : Nat} (hw : 2 ≤ w) (hcop : Nat.gcd d w = 1) :
    ∃ x, 1 ≤ x ∧ x < w ∧ (x * d) % w = 1 := by
  have hinj : ∀ a b, a < w → b < w → (a * d) % w = (b * d) % w → a = b := by
    intro a b haw hbw heq
    have hcop' : Nat.Coprime w d := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
    by_cases hlt : a < b
    · exfalso
      have hd : w ∣ (b - a) * d := by
        have h1 := Nat.div_add_mod (b * d) w
        have h2 := Nat.div_add_mod (a * d) w
        have hmul : a * d ≤ b * d := Nat.mul_le_mul_right d (by omega)
        have hq : (a * d) / w ≤ (b * d) / w := by
          by_cases hgt : (b * d) / w < (a * d) / w
          · have := Nat.mul_le_mul_left w hgt; rw [Nat.mul_succ] at this; omega
          · omega
        refine ⟨(b * d) / w - (a * d) / w, ?_⟩
        rw [Nat.sub_mul, Nat.mul_sub_left_distrib]; omega
      have hba := Nat.Coprime.dvd_of_dvd_mul_right hcop' hd
      have := Nat.le_of_dvd (by omega) hba; omega
    · by_cases hgt : b < a
      · exfalso
        have hd : w ∣ (a - b) * d := by
          have h1 := Nat.div_add_mod (a * d) w
          have h2 := Nat.div_add_mod (b * d) w
          have hmul : b * d ≤ a * d := Nat.mul_le_mul_right d (by omega)
          have hq : (b * d) / w ≤ (a * d) / w := by
            by_cases hgt' : (a * d) / w < (b * d) / w
            · have := Nat.mul_le_mul_left w hgt'; rw [Nat.mul_succ] at this; omega
            · omega
          refine ⟨(a * d) / w - (b * d) / w, ?_⟩
          rw [Nat.sub_mul, Nat.mul_sub_left_distrib]; omega
        have hab := Nat.Coprime.dvd_of_dvd_mul_right hcop' hd
        have := Nat.le_of_dvd (by omega) hab; omega
      · omega
  let L := (List.range w).map (fun i => (i * d) % w)
  let U := List.range w
  have hnd : L.Nodup := by
    apply nodup_map_of_inj_on_t3 List.nodup_range
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    exact hinj i j hi hj heq
  have hsub : ∀ v ∈ L, v ∈ U := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨i, _, rfl⟩
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have h1U : 1 ∈ U := List.mem_range.mpr (by omega)
  have h1L : 1 ∈ L := by
    apply Classical.byContradiction
    intro hnot
    have hsub' : ∀ v ∈ L, v ∈ U.erase 1 := fun v hv =>
      (List.mem_erase_of_ne (fun heq => by subst heq; exact hnot hv)).mpr (hsub v hv)
    have hle := length_le_of_nodup_subset_t3 hnd hsub'
    have hL : L.length = w := by simp [L]
    have hU : U.length = w := by simp [U]
    have her := List.length_erase_of_mem h1U
    omega
  rw [List.mem_map] at h1L
  rcases h1L with ⟨i, hi, heq⟩
  rw [List.mem_range] at hi
  have hi1 : 1 ≤ i := by
    by_cases h0 : i = 0
    · rw [h0, Nat.zero_mul, Nat.zero_mod] at heq; omega
    · omega
  exact ⟨i, hi1, hi, heq⟩

/-- Given `Nat.gcd d w = 1`, `Nat.gcd w u = 1`, `2 ≤ w`, there exists `k0 ∈ [1, w - 1]` with `(k0 * d) % w = u % w`. -/
theorem exists_k0_mod_eq_t3 {d u w : Nat} (hw : 2 ≤ w)
    (hcop_d : Nat.gcd d w = 1) (hcop_u : Nat.gcd w u = 1) :
    ∃ k0, 1 ≤ k0 ∧ k0 < w ∧ (k0 * d) % w = u % w := by
  rcases mod_inv_coprime_t3 hw hcop_d with ⟨inv, _, _, hinv⟩
  let k0 := (u * inv) % w
  have hk0_lt : k0 < w := Nat.mod_lt _ (by omega)
  have hk0_pos : 1 ≤ k0 := by
    by_cases h0 : k0 = 0
    · exfalso
      have hdvd : w ∣ u * inv := Nat.dvd_of_mod_eq_zero h0
      have hcop_wu : Nat.Coprime w u := hcop_u
      have hdinv : w ∣ inv := Nat.Coprime.dvd_of_dvd_mul_left hcop_wu hdvd
      have hd1 : w ∣ inv * d := Nat.dvd_trans hdinv (Nat.dvd_mul_right inv d)
      have h1 : (inv * d) % w = 0 := Nat.mod_eq_zero_of_dvd hd1
      omega
    · omega
  refine ⟨k0, hk0_pos, hk0_lt, ?_⟩
  change (((u * inv) % w) * d) % w = u % w
  rw [mod_mul_eq, Nat.mul_assoc, ← mul_mod_eq, hinv, Nat.mul_one]

/-- Positive win from a single odd `w` coprime to `u` with `3 * w ≤ B + 1`, `7 * w * d ≤ u`,
    and `den * (B + 1) ≤ num * w`. -/
theorem odd_w_five_stabs_win_t3 {q1 q2 p B num den a d g0 c1 w : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hw2 : 2 ≤ w) (hwB : w ≤ B) (hw_odd : w % 2 = 1)
    (hw1 : w % q1 ≠ 0) (hw2' : w % q2 ≠ 0) (hwp : w % p ≠ 0)
    (h7w : 7 * w ≤ 2 * (B + 1)) (h7wd : 7 * w * d ≤ q1 * q2 * p)
    (hcop_dw : Nat.gcd d w = 1)
    (hden_w : den * (B + 1) ≤ num * w) :
    ∃ g, IsStabilizer (q1 * q2 * p) g ∧ den * (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ num * (q1 * q2 * p) := by
  let u := q1 * q2 * p
  have hw_cop : Nat.gcd w u = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hw1, hw2', hwp⟩
  have hst_w : IsStabilizer u w := hstab w (by omega) hwB hw_cop
  have hst2 : IsStabilizer u 2 := isStabilizer_two hu3 hu_odd
  have hd_pos : 1 ≤ d := by
    by_cases h0 : d = 0
    · rw [h0, Nat.gcd_zero_left] at hcop_dw; omega
    · omega
  rcases exists_k0_mod_eq_t3 (u := u) hw2 hcop_dw hw_cop with ⟨k0, hk0_1, hk0_lt, hk0_mod⟩
  have hwin_j : ∀ j, j < 7 → (j ≤ 2 ∨ (k0 + j * w) % 2 = 0) →
      (k0 + j * w) % q1 ≠ 0 → (k0 + j * w) % q2 ≠ 0 → (k0 + j * w) % p ≠ 0 →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro j hj hpar h1 h2 h3
    let k := k0 + j * w
    have hk_lt_7w : k < 7 * w := by
      have : j * w ≤ 6 * w := Nat.mul_le_mul_right w (by omega)
      omega
    have hkd_lt : k * d < u := by
      have : k * d < 7 * w * d := Nat.mul_lt_mul_of_pos_right hk_lt_7w hd_pos
      omega
    have hk_lt_u : k < u := by
      have : k * 1 ≤ k * d := Nat.mul_le_mul_left k hd_pos
      omega
    have hk_cop : Nat.gcd k u = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨h1, h2, h3⟩
    have hst_k : IsStabilizer u k := by
      rcases hpar with hj2 | heven
      · have hkB : k ≤ B := by
          have : j * w ≤ 2 * w := Nat.mul_le_mul_right w hj2
          omega
        exact hstab k (by omega) hkB hk_cop
      · let m := k / 2
        have h2m : 2 * m = k := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)
        have hmB : m ≤ B := by
          have : k ≤ 6 * w + (w - 1) := by
            have : j * w ≤ 6 * w := Nat.mul_le_mul_right w (by omega)
            omega
          omega
        have hm_cop : Nat.gcd m u = 1 := by
          have hdvd : m ∣ k := ⟨2, by omega⟩
          have hg : Nat.gcd m u ∣ Nat.gcd k u := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left m u) hdvd) (Nat.gcd_dvd_right m u)
          rw [hk_cop] at hg
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hg) (Nat.pos_of_ne_zero (fun hz => by
            have := Nat.gcd_eq_zero_iff.mp hz; omega))
        have hst_m : IsStabilizer u m := hstab m (by omega) hmB hm_cop
        rw [← h2m]
        exact isStabilizer_mul_lt_t3 (by omega) hst2 hst_m (by omega)
    have hdvd_w : w ∣ (u - k * d) := by
      have hkd_mod : (k * d) % w = u % w := by
        change ((k0 + j * w) * d) % w = u % w
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm w d, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, hk0_mod]
      have h1' := Nat.div_add_mod u w
      have h2' := Nat.div_add_mod (k * d) w
      have hq : (k * d) / w ≤ u / w := by
        by_cases hgt : u / w < (k * d) / w
        · have := Nat.mul_le_mul_left w hgt; rw [Nat.mul_succ] at this; omega
        · omega
      refine ⟨u / w - (k * d) / w, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have hbound : den * (B + 1) * ((u - k * d) / w) ≤ num * u := by
      have hy_le : w * ((u - k * d) / w) ≤ u := by
        have := Nat.mul_div_le (u - k * d) w; omega
      have hmul1 : w * (den * (B + 1) * ((u - k * d) / w)) ≤ w * (num * u) := by
        calc w * (den * (B + 1) * ((u - k * d) / w))
            = (den * (B + 1)) * (w * ((u - k * d) / w)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm w (den * (B + 1)), Nat.mul_assoc]
          _ ≤ (num * w) * u := Nat.mul_le_mul hden_w hy_le
          _ = w * (num * u) := by rw [Nat.mul_comm num w, Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left hmul1 (by omega)
    exact neg_pos_win_t3 hu3 hd_pos (by omega) hst_g0 hst_k hst_w hx hkd_lt hdvd_w hbound
  have hnot_both : ∀ q, IsPrime q → w % q ≠ 0 → ∀ j1 j2, j1 < j2 → j2 - j1 < q →
      (k0 + j1 * w) % q = 0 → (k0 + j2 * w) % q = 0 → False := by
    intro q hq hwq j1 j2 hlt hdiff h1 h2
    have hnd : ¬ (q ∣ (k0 + j2 * w) - (k0 + j1 * w)) := by
      intro hd
      have heq : (k0 + j2 * w) - (k0 + j1 * w) = (j2 - j1) * w := by
        rw [Nat.sub_mul]
        have : j1 * w ≤ j2 * w := Nat.mul_le_mul_right w (by omega)
        omega
      rw [heq] at hd
      have hcop_qw : Nat.Coprime q w := by
        rcases hq.2 _ (Nat.gcd_dvd_left q w) with ha | hb
        · exact ha
        · exfalso; have hd2 := Nat.gcd_dvd_right q w; rw [hb] at hd2
          exact hwq (Nat.mod_eq_zero_of_dvd hd2)
      have hdj := Nat.Coprime.dvd_of_dvd_mul_right hcop_qw hd
      have := Nat.le_of_dvd (by omega) hdj; omega
    have hlt2 : k0 + j1 * w < k0 + j2 * w := by
      have : j1 * w < j2 * w := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      omega
    exact not_both_mod_zero_of_not_dvd hlt2 hnd h1 h2
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  have hpo := odd_of_prime_ge3_t3 hp (by omega)
  have hq2_7 : 7 ≤ q2 := by
    by_cases h5 : 5 ≤ q1
    · omega
    · have h3 : q1 = 3 := by omega
      subst h3
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
  have hp_11 : 11 ≤ p := by
    have h9 : p ≠ 9 := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
    omega
  have hpick3 : ∀ a1 a2 a3, a1 < a2 → a2 < a3 → a3 < 7 →
      (a1 ≤ 2 ∨ (k0 + a1 * w) % 2 = 0) →
      (a2 ≤ 2 ∨ (k0 + a2 * w) % 2 = 0) →
      (a3 ≤ 2 ∨ (k0 + a3 * w) % 2 = 0) →
      (k0 + a1 * w) % q1 ≠ 0 → (k0 + a2 * w) % q1 ≠ 0 → (k0 + a3 * w) % q1 ≠ 0 →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro a1 a2 a3 h12' h23' ha3 p1 p2 p3 c1' c2' c3'
    by_cases h1q2 : (k0 + a1 * w) % q2 = 0
    · have h2q2 : (k0 + a2 * w) % q2 ≠ 0 := fun h => hnot_both q2 hq2 hw2' a1 a2 h12' (by omega) h1q2 h
      have h3q2 : (k0 + a3 * w) % q2 ≠ 0 := fun h => hnot_both q2 hq2 hw2' a1 a3 (by omega) (by omega) h1q2 h
      by_cases h2p : (k0 + a2 * w) % p = 0
      · have h3p : (k0 + a3 * w) % p ≠ 0 := fun h => hnot_both p hp hwp a2 a3 h23' (by omega) h2p h
        exact hwin_j a3 ha3 p3 c3' h3q2 h3p
      · exact hwin_j a2 (by omega) p2 c2' h2q2 h2p
    · by_cases h1p : (k0 + a1 * w) % p = 0
      · have h2p : (k0 + a2 * w) % p ≠ 0 := fun h => hnot_both p hp hwp a1 a2 h12' (by omega) h1p h
        have h3p : (k0 + a3 * w) % p ≠ 0 := fun h => hnot_both p hp hwp a1 a3 (by omega) (by omega) h1p h
        by_cases h2q2 : (k0 + a2 * w) % q2 = 0
        · have h3q2 : (k0 + a3 * w) % q2 ≠ 0 := fun h => hnot_both q2 hq2 hw2' a2 a3 h23' (by omega) h2q2 h
          exact hwin_j a3 ha3 p3 c3' h3q2 h3p
        · exact hwin_j a2 (by omega) p2 c2' h2q2 h2p
      · exact hwin_j a1 (by omega) p1 c1' h1q2 h1p
  by_cases hk0_odd : k0 % 2 = 1
  · have hp0 : 0 ≤ 2 ∨ (k0 + 0 * w) % 2 = 0 := Or.inl (by omega)
    have hp1 : 1 ≤ 2 ∨ (k0 + 1 * w) % 2 = 0 := Or.inl (by omega)
    have hp2 : 2 ≤ 2 ∨ (k0 + 2 * w) % 2 = 0 := Or.inl (by omega)
    have hp3 : 3 ≤ 2 ∨ (k0 + 3 * w) % 2 = 0 := Or.inr (by omega)
    have hp5 : 5 ≤ 2 ∨ (k0 + 5 * w) % 2 = 0 := Or.inr (by omega)
    by_cases h0 : (k0 + 0 * w) % q1 = 0
    · have h1 : (k0 + 1 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 0 1 (by omega) (by omega) h0 h
      have h2 : (k0 + 2 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 0 2 (by omega) (by omega) h0 h
      by_cases h3 : (k0 + 3 * w) % q1 = 0
      · have h5 : (k0 + 5 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 3 5 (by omega) (by omega) h3 h
        exact hpick3 1 2 5 (by omega) (by omega) (by omega) hp1 hp2 hp5 h1 h2 h5
      · exact hpick3 1 2 3 (by omega) (by omega) (by omega) hp1 hp2 hp3 h1 h2 h3
    · by_cases h1 : (k0 + 1 * w) % q1 = 0
      · have h2 : (k0 + 2 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 1 2 (by omega) (by omega) h1 h
        have h3 : (k0 + 3 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 1 3 (by omega) (by omega) h1 h
        exact hpick3 0 2 3 (by omega) (by omega) (by omega) hp0 hp2 hp3 h0 h2 h3
      · by_cases h2 : (k0 + 2 * w) % q1 = 0
        · have h3 : (k0 + 3 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 2 3 (by omega) (by omega) h2 h
          exact hpick3 0 1 3 (by omega) (by omega) (by omega) hp0 hp1 hp3 h0 h1 h3
        · exact hpick3 0 1 2 (by omega) (by omega) (by omega) hp0 hp1 hp2 h0 h1 h2
  · have hk0_even : k0 % 2 = 0 := by omega
    have hp0 : 0 ≤ 2 ∨ (k0 + 0 * w) % 2 = 0 := Or.inl (by omega)
    have hp1 : 1 ≤ 2 ∨ (k0 + 1 * w) % 2 = 0 := Or.inl (by omega)
    have hp2 : 2 ≤ 2 ∨ (k0 + 2 * w) % 2 = 0 := Or.inl (by omega)
    have hp4 : 4 ≤ 2 ∨ (k0 + 4 * w) % 2 = 0 := Or.inr (by omega)
    have hp6 : 6 ≤ 2 ∨ (k0 + 6 * w) % 2 = 0 := Or.inr (by omega)
    by_cases h0 : (k0 + 0 * w) % q1 = 0
    · have h1 : (k0 + 1 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 0 1 (by omega) (by omega) h0 h
      have h2 : (k0 + 2 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 0 2 (by omega) (by omega) h0 h
      by_cases h4 : (k0 + 4 * w) % q1 = 0
      · have h6 : (k0 + 6 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 4 6 (by omega) (by omega) h4 h
        exact hpick3 1 2 6 (by omega) (by omega) (by omega) hp1 hp2 hp6 h1 h2 h6
      · exact hpick3 1 2 4 (by omega) (by omega) (by omega) hp1 hp2 hp4 h1 h2 h4
    · by_cases h1 : (k0 + 1 * w) % q1 = 0
      · have h2 : (k0 + 2 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 1 2 (by omega) (by omega) h1 h
        by_cases h4 : (k0 + 4 * w) % q1 = 0
        · have h6 : (k0 + 6 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 4 6 (by omega) (by omega) h4 h
          exact hpick3 0 2 6 (by omega) (by omega) (by omega) hp0 hp2 hp6 h0 h2 h6
        · exact hpick3 0 2 4 (by omega) (by omega) (by omega) hp0 hp2 hp4 h0 h2 h4
      · by_cases h2 : (k0 + 2 * w) % q1 = 0
        · have h4 : (k0 + 4 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hw1 2 4 (by omega) (by omega) h2 h
          exact hpick3 0 1 4 (by omega) (by omega) (by omega) hp0 hp1 hp4 h0 h1 h4
        · exact hpick3 0 1 2 (by omega) (by omega) (by omega) hp0 hp1 hp2 h0 h1 h2

/-- O(1) `p`-safe `w` check. -/
def isPSafeAux (q1 q2 p w : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, m =>
    if 3 * w ≤ m * p then true
    else
      let k0 := (m * p) % w
      let ok := if k0 == 0 then true
                else
                  let t0 := k0
                  let t1 := k0 + w
                  let t2 := k0 + 2 * w
                  (t0 % q1 != 0 && t0 % q2 != 0 && t0 % p != 0) ||
                  (t1 % q1 != 0 && t1 % q2 != 0 && t1 % p != 0) ||
                  (t2 % q1 != 0 && t2 % q2 != 0 && t2 % p != 0)
      if ok then isPSafeAux q1 q2 p w fuel (m + 1) else false

def isPSafe (q1 q2 p w : Nat) : Bool :=
  w % q1 != 0 && w % q2 != 0 && w % p != 0 && isPSafeAux q1 q2 p w (3 * w) 1

theorem isPSafeAux_sound {q1 q2 p w : Nat} :
    ∀ fuel m, isPSafeAux q1 q2 p w fuel m = true →
      ∀ m', m ≤ m' → m' < m + fuel → m' * p < 3 * w → (m' * p) % w ≠ 0 →
        let k0 := (m' * p) % w
        (k0 % q1 ≠ 0 ∧ k0 % q2 ≠ 0 ∧ k0 % p ≠ 0) ∨
        ((k0 + w) % q1 ≠ 0 ∧ (k0 + w) % q2 ≠ 0 ∧ (k0 + w) % p ≠ 0) ∨
        ((k0 + 2 * w) % q1 ≠ 0 ∧ (k0 + 2 * w) % q2 ≠ 0 ∧ (k0 + 2 * w) % p ≠ 0) := by
  intro fuel
  induction fuel with
  | zero => intro m _ m' h1 h2; omega
  | succ f ih =>
    intro m haux m' hm1 hm2 hlt hnz
    unfold isPSafeAux at haux
    split at haux
    · rename_i hge
      have : m * p ≤ m' * p := Nat.mul_le_mul_right p hm1
      omega
    · dsimp only at haux
      by_cases heq : m' = m
      · subst heq
        have hnz' : ((m' * p) % w == 0) = false := by
          cases h : ((m' * p) % w == 0)
          · rfl
          · exfalso; exact hnz (beq_iff_eq.mp h)
        simp only [hnz', Bool.false_eq_true, ↓reduceIte] at haux
        cases hok : ((m' * p % w % q1 != 0 && m' * p % w % q2 != 0 && m' * p % w % p != 0) ||
            ((m' * p % w + w) % q1 != 0 && (m' * p % w + w) % q2 != 0 && (m' * p % w + w) % p != 0) ||
            ((m' * p % w + 2 * w) % q1 != 0 && (m' * p % w + 2 * w) % q2 != 0 && (m' * p % w + 2 * w) % p != 0))
        · rw [hok] at haux; simp at haux
        · simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
          rcases hok with (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩
          · exact Or.inl ⟨a, b, c⟩
          · exact Or.inr (Or.inl ⟨a, b, c⟩)
          · exact Or.inr (Or.inr ⟨a, b, c⟩)
      · cases hok : (if (m * p % w == 0) = true then true else
            (m * p % w % q1 != 0 && m * p % w % q2 != 0 && m * p % w % p != 0) ||
            ((m * p % w + w) % q1 != 0 && (m * p % w + w) % q2 != 0 && (m * p % w + w) % p != 0) ||
            ((m * p % w + 2 * w) % q1 != 0 && (m * p % w + 2 * w) % q2 != 0 && (m * p % w + 2 * w) % p != 0))
        · rw [hok] at haux; simp at haux
        · rw [hok] at haux; simp only [↓reduceIte] at haux
          exact ih (m + 1) haux m' (by omega) (by omega) hlt hnz

/-- Positive win from any `p`-safe `w` with `3 * w ≤ B + 1`, `(B + 1) * d < u`, `den * (B + 1) ≤ num * w`. -/
theorem p_safe_w_win_t3 {q1 q2 p B num den a d g0 c1 w : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p)
    (hu3 : 3 ≤ q1 * q2 * p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hw2 : 2 ≤ w) (hwB : w ≤ B) (h3w : 3 * w ≤ B + 1)
    (hBd : (B + 1) * d < q1 * q2 * p)
    (hcop_dw : Nat.gcd d w = 1)
    (hden_w : den * (B + 1) ≤ num * w)
    (hsafe : isPSafe q1 q2 p w = true) :
    ∃ g, IsStabilizer (q1 * q2 * p) g ∧ den * (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ num * (q1 * q2 * p) := by
  let u := q1 * q2 * p
  unfold isPSafe at hsafe
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hsafe
  rcases hsafe with ⟨⟨⟨hw1, hw2'⟩, hwp⟩, haux⟩
  have hw_cop : Nat.gcd w u = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hw1, hw2', hwp⟩
  have hst_w : IsStabilizer u w := hstab w (by omega) hwB hw_cop
  rcases exists_k0_mod_eq_t3 (u := u) hw2 hcop_dw hw_cop with ⟨k0, hk0_1, hk0_lt, hk0_mod⟩
  have hwin_j : ∀ j, j ≤ 2 →
      (k0 + j * w) % q1 ≠ 0 → (k0 + j * w) % q2 ≠ 0 → (k0 + j * w) % p ≠ 0 →
      ∃ g, IsStabilizer u g ∧ den * (B + 1) * ((g * a) % u) ≤ num * u := by
    intro j hj h1 h2 h3
    let k := k0 + j * w
    have hkB : k ≤ B := by
      have : j * w ≤ 2 * w := Nat.mul_le_mul_right w hj
      omega
    have hk_cop : Nat.gcd k u = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨h1, h2, h3⟩
    have hst_k : IsStabilizer u k := hstab k (by omega) hkB hk_cop
    have hkd_lt : k * d < u := by
      have : k * d ≤ (B + 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hdvd_w : w ∣ (u - k * d) := by
      have hkd_mod : (k * d) % w = u % w := by
        change ((k0 + j * w) * d) % w = u % w
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm w d, ← Nat.mul_assoc, Nat.add_mul_mod_self_right, hk0_mod]
      have h1' := Nat.div_add_mod u w
      have h2' := Nat.div_add_mod (k * d) w
      have hq : (k * d) / w ≤ u / w := by
        by_cases hgt : u / w < (k * d) / w
        · have := Nat.mul_le_mul_left w hgt; rw [Nat.mul_succ] at this; omega
        · omega
      refine ⟨u / w - (k * d) / w, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have hbound : den * (B + 1) * ((u - k * d) / w) ≤ num * u := by
      have hy_le : w * ((u - k * d) / w) ≤ u := by
        have := Nat.mul_div_le (u - k * d) w; omega
      have hmul1 : w * (den * (B + 1) * ((u - k * d) / w)) ≤ w * (num * u) := by
        calc w * (den * (B + 1) * ((u - k * d) / w))
            = (den * (B + 1)) * (w * ((u - k * d) / w)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm w (den * (B + 1)), Nat.mul_assoc]
          _ ≤ (num * w) * u := Nat.mul_le_mul hden_w hy_le
          _ = w * (num * u) := by rw [Nat.mul_comm num w, Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left hmul1 (by omega)
    exact neg_pos_win_t3 hu3 (Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.gcd_zero_left] at hcop_dw; omega) (by omega) hst_g0 hst_k hst_w hx hkd_lt hdvd_w hbound
  by_cases hp_hit : k0 % p = 0 ∨ (k0 + w) % p = 0 ∨ (k0 + 2 * w) % p = 0
  · have hm_ex : ∃ m', 1 ≤ m' ∧ m' * p < 3 * w ∧ (m' * p) % w = k0 := by
      rcases hp_hit with h0 | h1 | h2
      · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨m', hm'⟩
        refine ⟨m', ?_, ?_, ?_⟩
        · by_cases hz : m' = 0; · rw [hz, Nat.mul_zero] at hm'; omega
          · omega
        · rw [Nat.mul_comm, ← hm']; omega
        · rw [Nat.mul_comm, ← hm', Nat.mod_eq_of_lt hk0_lt]
      · rcases Nat.dvd_of_mod_eq_zero h1 with ⟨m', hm'⟩
        refine ⟨m', ?_, ?_, ?_⟩
        · by_cases hz : m' = 0; · rw [hz, Nat.mul_zero] at hm'; omega
          · omega
        · rw [Nat.mul_comm, ← hm']; omega
        · rw [Nat.mul_comm, ← hm', Nat.add_mod_right, Nat.mod_eq_of_lt hk0_lt]
      · rcases Nat.dvd_of_mod_eq_zero h2 with ⟨m', hm'⟩
        refine ⟨m', ?_, ?_, ?_⟩
        · by_cases hz : m' = 0; · rw [hz, Nat.mul_zero] at hm'; omega
          · omega
        · rw [Nat.mul_comm, ← hm']; omega
        · rw [Nat.mul_comm, ← hm', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk0_lt]
    rcases hm_ex with ⟨m', hm'1, hm'lt, hm'mod⟩
    have hm'lt_f : m' < 1 + 3 * w := by
      have : m' * 1 ≤ m' * p := Nat.mul_le_mul_left m' (by have := hp.1; omega)
      omega
    have hres := isPSafeAux_sound (3 * w) 1 haux m' hm'1 hm'lt_f hm'lt (by omega)
    rw [hm'mod] at hres
    rcases hres with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · exact hwin_j 0 (by omega) (by simpa using a1) (by simpa using a2) (by simpa using a3)
    · exact hwin_j 1 (by omega) (by simpa using a1) (by simpa using a2) (by simpa using a3)
    · exact hwin_j 2 (by omega) a1 a2 a3
  · have hp0 : (k0 + 0 * w) % p ≠ 0 := by intro h; exact hp_hit (Or.inl (by simpa using h))
    have hp1 : (k0 + 1 * w) % p ≠ 0 := by intro h; exact hp_hit (Or.inr (Or.inl (by simpa using h)))
    have hp2 : (k0 + 2 * w) % p ≠ 0 := by intro h; exact hp_hit (Or.inr (Or.inr h))
    have hnot_both : ∀ q, IsPrime q → 3 ≤ q → w % q ≠ 0 → ∀ j1 j2, j1 < j2 → j2 ≤ 2 →
        (k0 + j1 * w) % q = 0 → (k0 + j2 * w) % q = 0 → False := by
      intro q hq hq3 hwq j1 j2 hlt hj2 h1 h2
      have hnd : ¬ (q ∣ (k0 + j2 * w) - (k0 + j1 * w)) := by
        intro hd
        have heq : (k0 + j2 * w) - (k0 + j1 * w) = (j2 - j1) * w := by
          rw [Nat.sub_mul]
          have : j1 * w ≤ j2 * w := Nat.mul_le_mul_right w (by omega)
          omega
        rw [heq] at hd
        have hcop_qw : Nat.Coprime q w := by
          rcases hq.2 _ (Nat.gcd_dvd_left q w) with ha | hb
          · exact ha
          · exfalso; have hd2 := Nat.gcd_dvd_right q w; rw [hb] at hd2
            exact hwq (Nat.mod_eq_zero_of_dvd hd2)
        have hdj := Nat.Coprime.dvd_of_dvd_mul_right hcop_qw hd
        have := Nat.le_of_dvd (by omega) hdj; omega
      have hlt2 : k0 + j1 * w < k0 + j2 * w := by
        have : j1 * w < j2 * w := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        omega
      exact not_both_mod_zero_of_not_dvd hlt2 hnd h1 h2
    by_cases h0q1 : (k0 + 0 * w) % q1 = 0
    · have h1q1 : (k0 + 1 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hq1_3 hw1 0 1 (by omega) (by omega) h0q1 h
      have h2q1 : (k0 + 2 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hq1_3 hw1 0 2 (by omega) (by omega) h0q1 h
      by_cases h1q2 : (k0 + 1 * w) % q2 = 0
      · have h2q2 : (k0 + 2 * w) % q2 ≠ 0 := fun h => hnot_both q2 hq2 (by omega) hw2' 1 2 (by omega) (by omega) h1q2 h
        exact hwin_j 2 (by omega) h2q1 h2q2 hp2
      · exact hwin_j 1 (by omega) h1q1 h1q2 hp1
    · by_cases h0q2 : (k0 + 0 * w) % q2 = 0
      · have h1q2 : (k0 + 1 * w) % q2 ≠ 0 := fun h => hnot_both q2 hq2 (by omega) hw2' 0 1 (by omega) (by omega) h0q2 h
        have h2q2 : (k0 + 2 * w) % q2 ≠ 0 := fun h => hnot_both q2 hq2 (by omega) hw2' 0 2 (by omega) (by omega) h0q2 h
        by_cases h1q1 : (k0 + 1 * w) % q1 = 0
        · have h2q1 : (k0 + 2 * w) % q1 ≠ 0 := fun h => hnot_both q1 hq1 hq1_3 hw1 1 2 (by omega) (by omega) h1q1 h
          exact hwin_j 2 (by omega) h2q1 h2q2 hp2
        · exact hwin_j 1 (by omega) h1q1 h1q2 hp1
      · exact hwin_j 0 (by omega) h0q1 h0q2 hp0


/-! ### Section 2B: Case A (`u ≤ (B + 1) * d ≤ 3 * u`, `d` odd, `B ≥ 12` even, `B + 1` prime) -/

/-- Helper: if `k ∈ [1, B]` is coprime to `u` and valid for some `e ∈ {0, 1, 2, 3}` in Case A,
    then either we get a positive `4 * u` win or a strict negative descent `d' < d`. -/
private theorem caseA_k_win_or_desc_t3 {q1 q2 p B a d g0 c1 k : Nat}
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hp : IsPrime p)
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hB12 : 12 ≤ B) (hB_lt_u : B + 1 < q1 * q2 * p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hd1 : 1 ≤ d) (hr0_pos : 1 ≤ (q1 * q2 * p) % d)
    (hk1 : 1 ≤ k) (hkB : k ≤ B)
    (hkq1 : k % q1 ≠ 0) (hkq2 : k % q2 ≠ 0) (hkp : k % p ≠ 0)
    (he : ∃ e, e ≤ 3 ∧
      ((k ≤ (q1 * q2 * p) / d ∧
        ((q1 * q2 * p) % d + ((q1 * q2 * p) / d - k) * d) % (2 ^ e) = 0 ∧
        (B + 1) * ((q1 * q2 * p) / d - k + 1) ≤ 4 * (2 ^ e) * ((q1 * q2 * p) / d)) ∨
       ((q1 * q2 * p) / d < k ∧
        k - (q1 * q2 * p) / d ≤ 2 ^ e ∧
        (2 ^ e) ∣ ((k - (q1 * q2 * p) / d) * d - (q1 * q2 * p) % d)))) :
    (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
    (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧
      (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
  have hdm : d * ((q1 * q2 * p) / d) + (q1 * q2 * p) % d = q1 * q2 * p := Nat.div_add_mod (q1 * q2 * p) d
  have hr0_lt : (q1 * q2 * p) % d < d := Nat.mod_lt (q1 * q2 * p) (by omega)
  have hk_cop : Nat.gcd k (q1 * q2 * p) = 1 := (coprime_q1q2p_iff_t3 hq1 hq2 hp).mpr ⟨hkq1, hkq2, hkp⟩
  have hst_k : IsStabilizer (q1 * q2 * p) k := hstab k hk1 hkB hk_cop
  rcases he with ⟨e, he3, hpos | hneg⟩
  · rcases hpos with ⟨hk_le, hmod0, hbd⟩
    have hw_le8 : 2 ^ e ≤ 8 := by
      match e with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | n + 4 => omega
    have hw_pos : 1 ≤ 2 ^ e := Nat.pow_pos (by omega)
    have hst_w : IsStabilizer (q1 * q2 * p) (2 ^ e) := isStabilizer_pow_two_t3 hu3 hu_odd e (by omega)
    have hsub_eq : q1 * q2 * p - k * d = (q1 * q2 * p) % d + ((q1 * q2 * p) / d - k) * d := by
      have hmul : k * d + ((q1 * q2 * p) / d - k) * d = d * ((q1 * q2 * p) / d) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hk_le, Nat.mul_comm]
      omega
    have hkd_lt : k * d < q1 * q2 * p := by
      have : k * d ≤ d * ((q1 * q2 * p) / d) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left d hk_le
      omega
    have hdvd_w : 2 ^ e ∣ (q1 * q2 * p - k * d) := by
      rw [hsub_eq]; exact Nat.dvd_of_mod_eq_zero hmod0
    have hbound : 1 * (B + 1) * ((q1 * q2 * p - k * d) / (2 ^ e)) ≤ 4 * (q1 * q2 * p) := by
      rw [Nat.one_mul]
      have hle1 : q1 * q2 * p - k * d ≤ ((q1 * q2 * p) / d - k + 1) * d := by
        rw [hsub_eq, Nat.add_mul, Nat.one_mul]; omega
      have hmul_le : (2 ^ e) * ((B + 1) * ((q1 * q2 * p - k * d) / (2 ^ e))) ≤ (2 ^ e) * (4 * (q1 * q2 * p)) := by
        have h1 : (2 ^ e) * ((q1 * q2 * p - k * d) / (2 ^ e)) = q1 * q2 * p - k * d := Nat.mul_div_cancel' hdvd_w
        calc (2 ^ e) * ((B + 1) * ((q1 * q2 * p - k * d) / (2 ^ e)))
            = (B + 1) * ((2 ^ e) * ((q1 * q2 * p - k * d) / (2 ^ e))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ e) (B + 1), Nat.mul_assoc]
          _ = (B + 1) * (q1 * q2 * p - k * d) := by rw [h1]
          _ ≤ (B + 1) * (((q1 * q2 * p) / d - k + 1) * d) := Nat.mul_le_mul_left (B + 1) hle1
          _ = ((B + 1) * ((q1 * q2 * p) / d - k + 1)) * d := (Nat.mul_assoc _ _ _).symm
          _ ≤ (4 * (2 ^ e) * ((q1 * q2 * p) / d)) * d := Nat.mul_le_mul_right d hbd
          _ = (2 ^ e) * (4 * (d * ((q1 * q2 * p) / d))) := by
              rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm ((q1 * q2 * p) / d) d]
              rw [← Nat.mul_assoc 4 (2 ^ e), Nat.mul_comm 4 (2 ^ e), Nat.mul_assoc]
          _ ≤ (2 ^ e) * (4 * (q1 * q2 * p)) := Nat.mul_le_mul_left (2 ^ e) (Nat.mul_le_mul_left 4 (by omega))
      exact Nat.le_of_mul_le_mul_left hmul_le hw_pos
    rcases neg_pos_win_t3 hu3 hd1 hw_pos hst_g0 hst_k hst_w hx hkd_lt hdvd_w hbound with ⟨g, hsg, hgb⟩
    rw [Nat.one_mul] at hgb
    exact Or.inl ⟨g, hsg, hgb⟩
  · rcases hneg with ⟨hkm_lt, hs_le, hdvd_s⟩
    have hw_le8 : 2 ^ e ≤ 8 := by
      match e with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | n + 4 => omega
    have hw_pos : 1 ≤ 2 ^ e := Nat.pow_pos (by omega)
    have hst_w : IsStabilizer (q1 * q2 * p) (2 ^ e) := isStabilizer_pow_two_t3 hu3 hu_odd e (by omega)
    have hsub_eq : k * d - q1 * q2 * p = (k - (q1 * q2 * p) / d) * d - (q1 * q2 * p) % d := by
      have hmul : d * ((q1 * q2 * p) / d) + (k - (q1 * q2 * p) / d) * d = k * d := by
        rw [Nat.mul_comm d ((q1 * q2 * p) / d), ← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
      have hsd_gt : (q1 * q2 * p) % d < (k - (q1 * q2 * p) / d) * d := by
        have : 1 * d ≤ (k - (q1 * q2 * p) / d) * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.one_mul] at this; omega
      omega
    have hkd_gt : q1 * q2 * p < k * d := by
      have : ((q1 * q2 * p) / d + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((q1 * q2 * p) / d) d] at this
      omega
    have hdvd_w : 2 ^ e ∣ (k * d - q1 * q2 * p) := by rw [hsub_eq]; exact hdvd_s
    have hdesc : (k * d - q1 * q2 * p) / (2 ^ e) < d := by
      have hlt : k * d - q1 * q2 * p < (2 ^ e) * d := by
        rw [hsub_eq]
        have : (k - (q1 * q2 * p) / d) * d ≤ (2 ^ e) * d := Nat.mul_le_mul_right d hs_le
        omega
      exact Nat.div_lt_of_lt_mul hlt
    exact Or.inr (neg_desc_step_t3 hu3 hd1 hw_pos hst_g0 hst_k hst_w hx hkd_gt hdvd_w hdesc)

private def isCaseAZone2Idx (dMod r0Mod idx : Nat) : Bool :=
  (List.range 4).any fun e =>
    let w := 2 ^ e
    if idx ≤ 7 then
      let t := 7 - idx
      t < w && (r0Mod + t * dMod) % w == 0
    else
      let s := idx - 7
      s ≤ w && (s * dMod + 8 * w - r0Mod) % w == 0

def hasSmoothTripleT3 (lo : Nat) (xs : List Nat) : Bool :=
  xs.any fun a =>
    xs.any fun b =>
      a < b && isSmoothT3 lo (b - a) &&
      xs.any fun c =>
        b < c && isSmoothT3 lo (c - b) && isSmoothT3 lo (c - a)

def hasSmoothQuadT3 (lo : Nat) (xs : List Nat) : Bool :=
  xs.any fun a =>
    xs.any fun b =>
      a < b && isSmoothT3 lo (b - a) &&
      xs.any fun c =>
        b < c && isSmoothT3 lo (c - b) && isSmoothT3 lo (c - a) &&
        xs.any fun d =>
          c < d && isSmoothT3 lo (d - c) && isSmoothT3 lo (d - b) && isSmoothT3 lo (d - a)

private def checkZone2All : Bool :=
  [1, 3, 5, 7].all fun dMod =>
    (List.range 8).all fun r0Mod =>
      let S := (List.range 16).filter (fun idx => isCaseAZone2Idx dMod r0Mod idx)
      let ok3 := (List.range 3).all fun r3 =>
        hasSmoothTripleT3 11 (S.filter (fun idx => (r3 + idx) % 3 != 0))
      let ok5 := (List.range 5).all fun r5 =>
        hasSmoothTripleT3 7 (S.filter (fun idx => (r5 + idx) % 5 != 0))
      let ok7 := hasSmoothQuadT3 7 S
      ok3 && ok5 && ok7

private theorem checkZone2All_ok : checkZone2All = true := by decide

theorem hasSmoothTripleT3_spec {lo : Nat} {xs : List Nat}
    (h : hasSmoothTripleT3 lo xs = true) :
    ∃ a b c, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ a < b ∧ b < c ∧
      isSmoothT3 lo (b - a) = true ∧ isSmoothT3 lo (c - b) = true ∧ isSmoothT3 lo (c - a) = true := by
  unfold hasSmoothTripleT3 at h
  rw [List.any_eq_true] at h
  rcases h with ⟨a, ha, hb⟩
  rw [List.any_eq_true] at hb
  rcases hb with ⟨b, hb_mem, hc⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hab, sab⟩, hc⟩
  rw [List.any_eq_true] at hc
  rcases hc with ⟨c, hc_mem, hc'⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  exact ⟨a, b, c, ha, hb_mem, hc_mem, hab, hc'.1.1, sab, hc'.1.2, hc'.2⟩

theorem hasSmoothQuadT3_spec {lo : Nat} {xs : List Nat}
    (h : hasSmoothQuadT3 lo xs = true) :
    ∃ a b c d, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ a < b ∧ b < c ∧ c < d ∧
      isSmoothT3 lo (b - a) = true ∧ isSmoothT3 lo (c - a) = true ∧ isSmoothT3 lo (d - a) = true ∧
      isSmoothT3 lo (c - b) = true ∧ isSmoothT3 lo (d - b) = true ∧ isSmoothT3 lo (d - c) = true := by
  unfold hasSmoothQuadT3 at h
  rw [List.any_eq_true] at h
  rcases h with ⟨a, ha, hb⟩
  rw [List.any_eq_true] at hb
  rcases hb with ⟨b, hb_mem, hc⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hab, sab⟩, hc⟩
  rw [List.any_eq_true] at hc
  rcases hc with ⟨c, hc_mem, hd⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  rcases hd with ⟨⟨⟨hbc, sbc⟩, sac⟩, hd⟩
  rw [List.any_eq_true] at hd
  rcases hd with ⟨d, hd_mem, hd'⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
  exact ⟨a, b, c, d, ha, hb_mem, hc_mem, hd_mem, hab, hbc, hd'.1.1.1, sab, sac, hd'.2, sbc, hd'.1.2, hd'.1.1.2⟩

/-- Helper: `2^e ∣ (s * d - r0)` from `(s * (d % 8) + 8 * 2^e - (r0 % 8)) % 2^e = 0` when `e ≤ 3`, `r0 < s * d`. -/
private theorem dvd_pow2_sub_of_mod8_t3 {e s d r0 : Nat} (he : e ≤ 3) (hlt : r0 < s * d)
    (hmod : (s * (d % 8) + 8 * (2 ^ e) - r0 % 8) % (2 ^ e) = 0) :
    2 ^ e ∣ (s * d - r0) := by
  have hw_dvd8 : 2 ^ e ∣ 8 := by
    match e with
    | 0 => exact ⟨8, rfl⟩
    | 1 => exact ⟨4, rfl⟩
    | 2 => exact ⟨2, rfl⟩
    | 3 => exact ⟨1, rfl⟩
    | n + 4 => omega
  have hw_pos : 1 ≤ 2 ^ e := Nat.pow_pos (by omega)
  have hd_mod : d % (2 ^ e) = (d % 8) % (2 ^ e) := (Nat.mod_mod_of_dvd d hw_dvd8).symm
  have hr_mod : r0 % (2 ^ e) = (r0 % 8) % (2 ^ e) := (Nat.mod_mod_of_dvd r0 hw_dvd8).symm
  have hsd_mod : (s * d) % (2 ^ e) = (s * (d % 8)) % (2 ^ e) := by
    rw [Nat.mul_mod, hd_mod, ← Nat.mul_mod]
  have hlt8 : r0 % 8 < 8 := Nat.mod_lt r0 (by omega)
  have hsum_eq : (s * (d % 8) + 8 * (2 ^ e) - r0 % 8) + r0 % 8 = s * (d % 8) + 8 * (2 ^ e) := by omega
  have h1 : (s * (d % 8)) % (2 ^ e) = (r0 % 8) % (2 ^ e) := by
    have hadd : ((s * (d % 8) + 8 * (2 ^ e) - r0 % 8) + r0 % 8) % (2 ^ e) = (r0 % 8) % (2 ^ e) := by
      rw [Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod]
    rw [hsum_eq, Nat.add_mul_mod_self_right] at hadd
    exact hadd
  have h2 : (s * d) % (2 ^ e) = r0 % (2 ^ e) := by rw [hsd_mod, h1, ← hr_mod]
  have hdm1 := Nat.div_add_mod (s * d) (2 ^ e)
  have hdm2 := Nat.div_add_mod r0 (2 ^ e)
  have hq : r0 / (2 ^ e) ≤ (s * d) / (2 ^ e) := by
    by_cases hgt : (s * d) / (2 ^ e) < r0 / (2 ^ e)
    · have := Nat.mul_le_mul_left (2 ^ e) hgt; rw [Nat.mul_succ] at this; omega
    · omega
  refine ⟨(s * d) / (2 ^ e) - r0 / (2 ^ e), ?_⟩
  rw [Nat.mul_sub_left_distrib]; omega

private theorem mod_pow2_add_of_mod8_t3 {e t d r0 : Nat} (he : e ≤ 3)
    (hmod : (r0 % 8 + t * (d % 8)) % (2 ^ e) = 0) :
    (r0 + t * d) % (2 ^ e) = 0 := by
  have hw_dvd8 : 2 ^ e ∣ 8 := by
    match e with
    | 0 => exact ⟨8, rfl⟩
    | 1 => exact ⟨4, rfl⟩
    | 2 => exact ⟨2, rfl⟩
    | 3 => exact ⟨1, rfl⟩
    | n + 4 => omega
  have hd_mod : d % (2 ^ e) = (d % 8) % (2 ^ e) := (Nat.mod_mod_of_dvd d hw_dvd8).symm
  have hr_mod : r0 % (2 ^ e) = (r0 % 8) % (2 ^ e) := (Nat.mod_mod_of_dvd r0 hw_dvd8).symm
  rw [Nat.add_mod, hr_mod, Nat.mul_mod t d, hd_mod, ← Nat.mul_mod, ← Nat.add_mod]
  exact hmod

/-- **Case A Zone 2**: `u ≤ (B + 1) * d ≤ 3 * u`, `8 ≤ u / d ≤ B - 8`, `d` odd. -/
private theorem solve_caseA_zone2_t3 {q1 q2 p B a d g0 c1 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hB12 : 12 ≤ B) (hB_lt_u : B + 1 < q1 * q2 * p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr0_pos : 1 ≤ (q1 * q2 * p) % d)
    (hBd_le : (B + 1) * d ≤ 3 * (q1 * q2 * p))
    (hkm_lo : 8 ≤ (q1 * q2 * p) / d) (hkm_hi : (q1 * q2 * p) / d + 8 ≤ B) :
    (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
    (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧
      (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
  have hdm : d * ((q1 * q2 * p) / d) + (q1 * q2 * p) % d = q1 * q2 * p := Nat.div_add_mod (q1 * q2 * p) d
  have hr0_lt : (q1 * q2 * p) % d < d := Nat.mod_lt (q1 * q2 * p) (by omega)
  have hB_le_3km : B + 1 ≤ 3 * ((q1 * q2 * p) / d) + 2 := by
    have hu_lt : q1 * q2 * p < ((q1 * q2 * p) / d + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((q1 * q2 * p) / d) d]; omega
    have hmul : (B + 1) * d < 3 * ((q1 * q2 * p) / d + 1) * d := by
      rw [Nat.mul_assoc]; omega
    have hlt : B + 1 < 3 * ((q1 * q2 * p) / d + 1) := Nat.lt_of_mul_lt_mul_right hmul
    omega
  have hidx_win : ∀ idx, idx < 16 → isCaseAZone2Idx (d % 8) (((q1 * q2 * p) % d) % 8) idx = true →
      ((q1 * q2 * p) / d - 7 + idx) % q1 ≠ 0 → ((q1 * q2 * p) / d - 7 + idx) % q2 ≠ 0 → ((q1 * q2 * p) / d - 7 + idx) % p ≠ 0 →
      (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
      (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧ (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
    intro idx hidx_lt hval h1 h2 h3
    unfold isCaseAZone2Idx at hval
    rw [List.any_eq_true] at hval
    rcases hval with ⟨e, he_mem, he_ok⟩
    rw [List.mem_range] at he_mem
    apply caseA_k_win_or_desc_t3 hq1 hq2 hp hu_odd hu3 hB12 hB_lt_u hstab hst_g0 hx hd1 hr0_pos
      (by omega) (by omega) h1 h2 h3
    refine ⟨e, by omega, ?_⟩
    split at he_ok
    · rename_i hle7
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he_ok
      left
      refine ⟨by omega, ?_, ?_⟩
      · have hsub : (q1 * q2 * p) / d - ((q1 * q2 * p) / d - 7 + idx) = 7 - idx := by omega
        rw [hsub]
        exact mod_pow2_add_of_mod8_t3 (by omega) he_ok.2
      · have hsub : (q1 * q2 * p) / d - ((q1 * q2 * p) / d - 7 + idx) + 1 ≤ 2 ^ e := by omega
        have hm1 : (B + 1) * ((q1 * q2 * p) / d - ((q1 * q2 * p) / d - 7 + idx) + 1) ≤ (B + 1) * (2 ^ e) :=
          Nat.mul_le_mul_left (B + 1) hsub
        have hm2 : (B + 1) * (2 ^ e) ≤ (4 * ((q1 * q2 * p) / d)) * (2 ^ e) :=
          Nat.mul_le_mul_right (2 ^ e) (by omega)
        have heq : (4 * ((q1 * q2 * p) / d)) * (2 ^ e) = 4 * (2 ^ e) * ((q1 * q2 * p) / d) := by
          rw [Nat.mul_assoc, Nat.mul_comm ((q1 * q2 * p) / d) (2 ^ e), ← Nat.mul_assoc]
        omega
    · rename_i hgt7
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he_ok
      right
      refine ⟨by omega, by omega, ?_⟩
      have hsub : ((q1 * q2 * p) / d - 7 + idx) - (q1 * q2 * p) / d = idx - 7 := by omega
      rw [hsub]
      have hlt_r0 : (q1 * q2 * p) % d < (idx - 7) * d := by
        have : 1 * d ≤ (idx - 7) * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.one_mul] at this; omega
      exact dvd_pow2_sub_of_mod8_t3 (by omega) hlt_r0 he_ok.2
  have hd_mem : d % 8 ∈ [1, 3, 5, 7] := by
    have : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hr_mem : ((q1 * q2 * p) % d) % 8 ∈ List.range 8 := List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp checkZone2All_ok (d % 8) hd_mem) (((q1 * q2 * p) % d) % 8) hr_mem
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hok3, hok5⟩, hok7⟩
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  by_cases hq1_3' : q1 = 3
  · subst hq1_3'
    have hq2_11 : 11 ≤ q2 := by
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
    have hr3_mem : ((3 * q2 * p) / d - 7) % 3 ∈ List.range 3 := List.mem_range.mpr (Nat.mod_lt _ (by omega))
    have ht := List.all_eq_true.mp hok3 (((3 * q2 * p) / d - 7) % 3) hr3_mem
    rcases hasSmoothTripleT3_spec ht with ⟨a1, b1, c1', ha, hb, hc, hab, hbc, s1, s2, s3⟩
    rw [List.mem_filter] at ha hb hc
    rcases ha with ⟨haS, ha3⟩; rcases hb with ⟨hbS, hb3⟩; rcases hc with ⟨hcS, hc3⟩
    rw [List.mem_filter] at haS hbS hcS
    simp only [List.mem_range, bne_iff_ne, ne_eq] at haS hbS hcS ha3 hb3 hc3
    have ha3' : ((3 * q2 * p) / d - 7 + a1) % 3 ≠ 0 := by rw [Nat.add_mod]; omega
    have hb3' : ((3 * q2 * p) / d - 7 + b1) % 3 ≠ 0 := by rw [Nat.add_mod]; omega
    have hc3' : ((3 * q2 * p) / d - 7 + c1') % 3 ≠ 0 := by rw [Nat.add_mod]; omega
    have hsub1 : ((3 * q2 * p) / d - 7 + b1) - ((3 * q2 * p) / d - 7 + a1) = b1 - a1 := by omega
    have hsub2 : ((3 * q2 * p) / d - 7 + c1') - ((3 * q2 * p) / d - 7 + b1) = c1' - b1 := by omega
    have hsub3 : ((3 * q2 * p) / d - 7 + c1') - ((3 * q2 * p) / d - 7 + a1) = c1' - a1 := by omega
    rcases exists_coprime_of_smooth_triple (q1 := 3) (q2 := q2) (p := p) (lo := 11)
        (a := (3 * q2 * p) / d - 7 + a1) (b := (3 * q2 * p) / d - 7 + b1) (c := (3 * q2 * p) / d - 7 + c1')
        hq2 hp hq2_11 (by omega) (by omega) (by omega) ha3' hb3' hc3'
        (by rw [hsub1]; exact s1) (by rw [hsub2]; exact s2) (by rw [hsub3]; exact s3) with h | h | h
    · exact hidx_win a1 haS.1 haS.2 h.1 h.2.1 h.2.2
    · exact hidx_win b1 hbS.1 hbS.2 h.1 h.2.1 h.2.2
    · exact hidx_win c1' hcS.1 hcS.2 h.1 h.2.1 h.2.2
  · by_cases hq1_5 : q1 = 5
    · subst hq1_5
      have hq2_7 : 7 ≤ q2 := by omega
      have hr5_mem : ((5 * q2 * p) / d - 7) % 5 ∈ List.range 5 := List.mem_range.mpr (Nat.mod_lt _ (by omega))
      have ht := List.all_eq_true.mp hok5 (((5 * q2 * p) / d - 7) % 5) hr5_mem
      rcases hasSmoothTripleT3_spec ht with ⟨a1, b1, c1', ha, hb, hc, hab, hbc, s1, s2, s3⟩
      rw [List.mem_filter] at ha hb hc
      rcases ha with ⟨haS, ha5⟩; rcases hb with ⟨hbS, hb5⟩; rcases hc with ⟨hcS, hc5⟩
      rw [List.mem_filter] at haS hbS hcS
      simp only [List.mem_range, bne_iff_ne, ne_eq] at haS hbS hcS ha5 hb5 hc5
      have ha5' : ((5 * q2 * p) / d - 7 + a1) % 5 ≠ 0 := by rw [Nat.add_mod]; omega
      have hb5' : ((5 * q2 * p) / d - 7 + b1) % 5 ≠ 0 := by rw [Nat.add_mod]; omega
      have hc5' : ((5 * q2 * p) / d - 7 + c1') % 5 ≠ 0 := by rw [Nat.add_mod]; omega
      have hsub1 : ((5 * q2 * p) / d - 7 + b1) - ((5 * q2 * p) / d - 7 + a1) = b1 - a1 := by omega
      have hsub2 : ((5 * q2 * p) / d - 7 + c1') - ((5 * q2 * p) / d - 7 + b1) = c1' - b1 := by omega
      have hsub3 : ((5 * q2 * p) / d - 7 + c1') - ((5 * q2 * p) / d - 7 + a1) = c1' - a1 := by omega
      rcases exists_coprime_of_smooth_triple (q1 := 5) (q2 := q2) (p := p) (lo := 7)
          (a := (5 * q2 * p) / d - 7 + a1) (b := (5 * q2 * p) / d - 7 + b1) (c := (5 * q2 * p) / d - 7 + c1')
          hq2 hp hq2_7 (by omega) (by omega) (by omega) ha5' hb5' hc5'
          (by rw [hsub1]; exact s1) (by rw [hsub2]; exact s2) (by rw [hsub3]; exact s3) with h | h | h
      · exact hidx_win a1 haS.1 haS.2 h.1 h.2.1 h.2.2
      · exact hidx_win b1 hbS.1 hbS.2 h.1 h.2.1 h.2.2
      · exact hidx_win c1' hcS.1 hcS.2 h.1 h.2.1 h.2.2
    · have hq1_7 : 7 ≤ q1 := by omega
      rcases hasSmoothQuadT3_spec hok7 with ⟨a1, b1, c1', d1, ha, hb, hc, hd', hab, hbc, hcd, sab, sac, sad, sbc, sbd, scd⟩
      rw [List.mem_filter] at ha hb hc hd'
      simp only [List.mem_range] at ha hb hc hd'
      have hsab : ((q1 * q2 * p) / d - 7 + b1) - ((q1 * q2 * p) / d - 7 + a1) = b1 - a1 := by omega
      have hsac : ((q1 * q2 * p) / d - 7 + c1') - ((q1 * q2 * p) / d - 7 + a1) = c1' - a1 := by omega
      have hsad : ((q1 * q2 * p) / d - 7 + d1) - ((q1 * q2 * p) / d - 7 + a1) = d1 - a1 := by omega
      have hsbc : ((q1 * q2 * p) / d - 7 + c1') - ((q1 * q2 * p) / d - 7 + b1) = c1' - b1 := by omega
      have hsbd : ((q1 * q2 * p) / d - 7 + d1) - ((q1 * q2 * p) / d - 7 + b1) = d1 - b1 := by omega
      have hscd : ((q1 * q2 * p) / d - 7 + d1) - ((q1 * q2 * p) / d - 7 + c1') = d1 - c1' := by omega
      rcases exists_coprime_of_smooth_quad (lo := 7)
          (a := (q1 * q2 * p) / d - 7 + a1) (b := (q1 * q2 * p) / d - 7 + b1)
          (c := (q1 * q2 * p) / d - 7 + c1') (d := (q1 * q2 * p) / d - 7 + d1)
          hq1 hq2 hp hq1_7 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hsab]; exact sab) (by rw [hsac]; exact sac) (by rw [hsad]; exact sad)
          (by rw [hsbc]; exact sbc) (by rw [hsbd]; exact sbd) (by rw [hscd]; exact scd) with h | h | h | h
      · exact hidx_win a1 ha.1 ha.2 h.1 h.2.1 h.2.2
      · exact hidx_win b1 hb.1 hb.2 h.1 h.2.1 h.2.2
      · exact hidx_win c1' hc.1 hc.2 h.1 h.2.1 h.2.2
      · exact hidx_win d1 hd'.1 hd'.2 h.1 h.2.1 h.2.2

/-- **Case A Zone 3a**: `B ≥ 63`, `B - 7 ≤ u / d ≤ B`, `d` odd. Pure positive win! -/
private theorem solve_caseA_zone3a_t3 {q1 q2 p B a d g0 c1 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hB63 : 63 ≤ B) (hB_lt_u : B + 1 < q1 * q2 * p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr0_pos : 1 ≤ (q1 * q2 * p) % d)
    (hkm_lo : B - 7 ≤ (q1 * q2 * p) / d) (hkm_hi : (q1 * q2 * p) / d ≤ B) :
    (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
    (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧
      (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
  have hwin_t : ∀ t, t ≤ 6 → (t ≤ 2 ∨ ((q1 * q2 * p) % d + t * d) % 2 = 0) →
      ((q1 * q2 * p) / d - t) % q1 ≠ 0 → ((q1 * q2 * p) / d - t) % q2 ≠ 0 → ((q1 * q2 * p) / d - t) % p ≠ 0 →
      (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
      (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧ (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
    intro t ht hpar h1 h2 h3
    apply caseA_k_win_or_desc_t3 hq1 hq2 hp hu_odd hu3 (by omega) hB_lt_u hstab hst_g0 hx hd1 hr0_pos
      (by omega) (by omega) h1 h2 h3
    rcases hpar with ht2 | heven
    · refine ⟨0, by omega, Or.inl ⟨by omega, Nat.mod_one _, ?_⟩⟩
      have hsub : (q1 * q2 * p) / d - ((q1 * q2 * p) / d - t) + 1 ≤ 3 := by omega
      have : (B + 1) * ((q1 * q2 * p) / d - ((q1 * q2 * p) / d - t) + 1) ≤ (B + 1) * 3 :=
        Nat.mul_le_mul_left (B + 1) hsub
      omega
    · refine ⟨1, by omega, Or.inl ⟨by omega, ?_, ?_⟩⟩
      · have hsub : (q1 * q2 * p) / d - ((q1 * q2 * p) / d - t) = t := by omega
        rw [hsub]; exact heven
      · have hsub : (q1 * q2 * p) / d - ((q1 * q2 * p) / d - t) + 1 ≤ 7 := by omega
        have : (B + 1) * ((q1 * q2 * p) / d - ((q1 * q2 * p) / d - t) + 1) ≤ (B + 1) * 7 :=
          Nat.mul_le_mul_left (B + 1) hsub
        omega
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  have hq2_7 : 7 ≤ q2 := by
    by_cases h5 : 5 ≤ q1
    · omega
    · have h3 : q1 = 3 := by omega
      subst h3
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
  have hnot_both : ∀ q, IsPrime q → 7 ≤ q → ∀ t1 t2, t1 < t2 → t2 ≤ 6 →
      ((q1 * q2 * p) / d - t2) % q = 0 → ((q1 * q2 * p) / d - t1) % q = 0 → False := by
    intro q _ hq7 t1 t2 hlt ht2 h2 h1
    apply not_both_mod_zero_of_not_dvd (q := q) (a := (q1 * q2 * p) / d - t2) (b := (q1 * q2 * p) / d - t1) (by omega) _ h2 h1
    intro hd
    have hsub : ((q1 * q2 * p) / d - t1) - ((q1 * q2 * p) / d - t2) = t2 - t1 := by omega
    rw [hsub] at hd
    have := Nat.le_of_dvd (by omega) hd; omega
  have hpick3 : ∀ t1 t2 t3, t1 < t2 → t2 < t3 → t3 ≤ 6 →
      (t1 ≤ 2 ∨ ((q1 * q2 * p) % d + t1 * d) % 2 = 0) →
      (t2 ≤ 2 ∨ ((q1 * q2 * p) % d + t2 * d) % 2 = 0) →
      (t3 ≤ 2 ∨ ((q1 * q2 * p) % d + t3 * d) % 2 = 0) →
      ((q1 * q2 * p) / d - t1) % q1 ≠ 0 → ((q1 * q2 * p) / d - t2) % q1 ≠ 0 → ((q1 * q2 * p) / d - t3) % q1 ≠ 0 →
      (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
      (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧ (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
    intro t1 t2 t3 h12' h23' ht3 p1 p2 p3 c1' c2' c3'
    by_cases h1q2 : ((q1 * q2 * p) / d - t1) % q2 = 0
    · have h2q2 : ((q1 * q2 * p) / d - t2) % q2 ≠ 0 := fun h => hnot_both q2 hq2 hq2_7 t1 t2 h12' (by omega) h h1q2
      have h3q2 : ((q1 * q2 * p) / d - t3) % q2 ≠ 0 := fun h => hnot_both q2 hq2 hq2_7 t1 t3 (by omega) ht3 h h1q2
      by_cases h2p : ((q1 * q2 * p) / d - t2) % p = 0
      · have h3p : ((q1 * q2 * p) / d - t3) % p ≠ 0 := fun h => hnot_both p hp (by omega) t2 t3 h23' ht3 h h2p
        exact hwin_t t3 ht3 p3 c3' h3q2 h3p
      · exact hwin_t t2 (by omega) p2 c2' h2q2 h2p
    · by_cases h1p : ((q1 * q2 * p) / d - t1) % p = 0
      · have h2p : ((q1 * q2 * p) / d - t2) % p ≠ 0 := fun h => hnot_both p hp (by omega) t1 t2 h12' (by omega) h h1p
        have h3p : ((q1 * q2 * p) / d - t3) % p ≠ 0 := fun h => hnot_both p hp (by omega) t1 t3 (by omega) ht3 h h1p
        by_cases h2q2 : ((q1 * q2 * p) / d - t2) % q2 = 0
        · have h3q2 : ((q1 * q2 * p) / d - t3) % q2 ≠ 0 := fun h => hnot_both q2 hq2 hq2_7 t2 t3 h23' ht3 h h2q2
          exact hwin_t t3 ht3 p3 c3' h3q2 h3p
        · exact hwin_t t2 (by omega) p2 c2' h2q2 h2p
      · exact hwin_t t1 (by omega) p1 c1' h1q2 h1p
  have hnb_q1 : ∀ t1 t2, t1 < t2 → t2 ≤ 6 → t2 - t1 < q1 →
      ((q1 * q2 * p) / d - t2) % q1 = 0 → ((q1 * q2 * p) / d - t1) % q1 = 0 → False := by
    intro t1 t2 hlt ht2 hd h2 h1
    apply not_both_mod_zero_of_not_dvd (q := q1) (a := (q1 * q2 * p) / d - t2) (b := (q1 * q2 * p) / d - t1) (by omega) _ h2 h1
    intro hdvd
    have hsub : ((q1 * q2 * p) / d - t1) - ((q1 * q2 * p) / d - t2) = t2 - t1 := by omega
    rw [hsub] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd; omega
  by_cases hr0_odd : ((q1 * q2 * p) % d) % 2 = 1
  · have hp0 : 0 ≤ 2 ∨ ((q1 * q2 * p) % d + 0 * d) % 2 = 0 := Or.inl (by omega)
    have hp1 : 1 ≤ 2 ∨ ((q1 * q2 * p) % d + 1 * d) % 2 = 0 := Or.inl (by omega)
    have hp2 : 2 ≤ 2 ∨ ((q1 * q2 * p) % d + 2 * d) % 2 = 0 := Or.inl (by omega)
    have hp3 : 3 ≤ 2 ∨ ((q1 * q2 * p) % d + 3 * d) % 2 = 0 := Or.inr (by omega)
    have hp5 : 5 ≤ 2 ∨ ((q1 * q2 * p) % d + 5 * d) % 2 = 0 := Or.inr (by omega)
    by_cases h0 : ((q1 * q2 * p) / d - 0) % q1 = 0
    · have h1 : ((q1 * q2 * p) / d - 1) % q1 ≠ 0 := fun h => hnb_q1 0 1 (by omega) (by omega) (by omega) h h0
      have h2 : ((q1 * q2 * p) / d - 2) % q1 ≠ 0 := fun h => hnb_q1 0 2 (by omega) (by omega) (by omega) h h0
      by_cases h3 : ((q1 * q2 * p) / d - 3) % q1 = 0
      · have h5 : ((q1 * q2 * p) / d - 5) % q1 ≠ 0 := fun h => hnb_q1 3 5 (by omega) (by omega) (by omega) h h3
        exact hpick3 1 2 5 (by omega) (by omega) (by omega) hp1 hp2 hp5 h1 h2 h5
      · exact hpick3 1 2 3 (by omega) (by omega) (by omega) hp1 hp2 hp3 h1 h2 h3
    · by_cases h1 : ((q1 * q2 * p) / d - 1) % q1 = 0
      · have h2 : ((q1 * q2 * p) / d - 2) % q1 ≠ 0 := fun h => hnb_q1 1 2 (by omega) (by omega) (by omega) h h1
        have h3 : ((q1 * q2 * p) / d - 3) % q1 ≠ 0 := fun h => hnb_q1 1 3 (by omega) (by omega) (by omega) h h1
        exact hpick3 0 2 3 (by omega) (by omega) (by omega) hp0 hp2 hp3 h0 h2 h3
      · by_cases h2 : ((q1 * q2 * p) / d - 2) % q1 = 0
        · have h3 : ((q1 * q2 * p) / d - 3) % q1 ≠ 0 := fun h => hnb_q1 2 3 (by omega) (by omega) (by omega) h h2
          exact hpick3 0 1 3 (by omega) (by omega) (by omega) hp0 hp1 hp3 h0 h1 h3
        · exact hpick3 0 1 2 (by omega) (by omega) (by omega) hp0 hp1 hp2 h0 h1 h2
  · have hr0_even : ((q1 * q2 * p) % d) % 2 = 0 := by omega
    have hp0 : 0 ≤ 2 ∨ ((q1 * q2 * p) % d + 0 * d) % 2 = 0 := Or.inl (by omega)
    have hp1 : 1 ≤ 2 ∨ ((q1 * q2 * p) % d + 1 * d) % 2 = 0 := Or.inl (by omega)
    have hp2 : 2 ≤ 2 ∨ ((q1 * q2 * p) % d + 2 * d) % 2 = 0 := Or.inl (by omega)
    have hp4 : 4 ≤ 2 ∨ ((q1 * q2 * p) % d + 4 * d) % 2 = 0 := Or.inr (by omega)
    have hp6 : 6 ≤ 2 ∨ ((q1 * q2 * p) % d + 6 * d) % 2 = 0 := Or.inr (by omega)
    by_cases h0 : ((q1 * q2 * p) / d - 0) % q1 = 0
    · have h1 : ((q1 * q2 * p) / d - 1) % q1 ≠ 0 := fun h => hnb_q1 0 1 (by omega) (by omega) (by omega) h h0
      have h2 : ((q1 * q2 * p) / d - 2) % q1 ≠ 0 := fun h => hnb_q1 0 2 (by omega) (by omega) (by omega) h h0
      by_cases h4 : ((q1 * q2 * p) / d - 4) % q1 = 0
      · have h6 : ((q1 * q2 * p) / d - 6) % q1 ≠ 0 := fun h => hnb_q1 4 6 (by omega) (by omega) (by omega) h h4
        exact hpick3 1 2 6 (by omega) (by omega) (by omega) hp1 hp2 hp6 h1 h2 h6
      · exact hpick3 1 2 4 (by omega) (by omega) (by omega) hp1 hp2 hp4 h1 h2 h4
    · by_cases h1 : ((q1 * q2 * p) / d - 1) % q1 = 0
      · have h2 : ((q1 * q2 * p) / d - 2) % q1 ≠ 0 := fun h => hnb_q1 1 2 (by omega) (by omega) (by omega) h h1
        by_cases h4 : ((q1 * q2 * p) / d - 4) % q1 = 0
        · have h6 : ((q1 * q2 * p) / d - 6) % q1 ≠ 0 := fun h => hnb_q1 4 6 (by omega) (by omega) (by omega) h h4
          exact hpick3 0 2 6 (by omega) (by omega) (by omega) hp0 hp2 hp6 h0 h2 h6
        · exact hpick3 0 2 4 (by omega) (by omega) (by omega) hp0 hp2 hp4 h0 h2 h4
      · by_cases h2 : ((q1 * q2 * p) / d - 2) % q1 = 0
        · have h4 : ((q1 * q2 * p) / d - 4) % q1 ≠ 0 := fun h => hnb_q1 2 4 (by omega) (by omega) (by omega) h h2
          exact hpick3 0 1 4 (by omega) (by omega) (by omega) hp0 hp1 hp4 h0 h1 h4
        · exact hpick3 0 1 2 (by omega) (by omega) (by omega) hp0 hp1 hp2 h0 h1 h2

private def isCaseASmallBValid (B km dMod r0Mod k : Nat) : Bool :=
  (List.range 4).any fun e =>
    let w := 2 ^ e
    if k ≤ km then
      let t := km - k
      (r0Mod + t * dMod) % w == 0 && (B + 1) * (t + 1) ≤ 4 * w * km
    else
      let s := k - km
      s ≤ w && (s * dMod + 8 * w - r0Mod) % w == 0

private def checkCaseASmallBOne (B km dMod r0Mod : Nat) : Bool :=
  let lo := if km > 12 then km - 12 else 1
  let hi := min B (km + 8)
  let S := ((List.range (hi + 1 - lo)).map (· + lo)).filter (fun k => isCaseASmallBValid B km dMod r0Mod k)
  let rem3 := S.filter (fun k => k % 3 != 0)
  let ok3 := rem3.any (fun k => k < 11) || hasSmoothTripleT3 11 (rem3.take 7)
  let rem5 := S.filter (fun k => k % 5 != 0)
  let ok5 := rem5.any (fun k => k < 7) || hasSmoothTripleT3 7 (rem5.take 7)
  let ok7 := S.any (fun k => k < 7) || hasSmoothQuadT3 7 (S.take 7)
  ok3 && ok5 && ok7

private def checkCaseASmallBPart1 : Bool :=
  [12, 16, 18, 22, 28, 30].all fun B =>
    let kmLo := max 1 ((B + 1) / 3)
    (List.range (B + 1 - kmLo)).all fun off =>
      let km := kmLo + off
      [1, 3, 5, 7].all fun dMod =>
        (List.range 8).all fun r0Mod =>
          checkCaseASmallBOne B km dMod r0Mod

private def checkCaseASmallBPart2 : Bool :=
  [36, 40, 42, 46, 52, 58, 60].all fun B =>
    let kmLo := B - 7
    (List.range (B + 1 - kmLo)).all fun off =>
      let km := kmLo + off
      [1, 3, 5, 7].all fun dMod =>
        (List.range 8).all fun r0Mod =>
          checkCaseASmallBOne B km dMod r0Mod

set_option maxHeartbeats 800000 in
private theorem checkCaseASmallBPart1_ok : checkCaseASmallBPart1 = true := by decide

set_option maxHeartbeats 800000 in
private theorem checkCaseASmallBPart2_ok : checkCaseASmallBPart2 = true := by decide

private theorem prime_le61_mem_t3 {B : Nat} (hB12 : 12 ≤ B) (hB62 : B ≤ 62) (hBp : IsPrime (B + 1)) :
    B ∈ [12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60] := by
  have hchk : ∀ n ∈ List.range 51,
      let b := 12 + n
      (decide (b ∈ [12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60])) ||
      ((List.range b).any fun d => 2 ≤ d && d < b + 1 && (b + 1) % d == 0) := by
    decide
  have hmem : B - 12 ∈ List.range 51 := List.mem_range.mpr (by omega)
  have hr := hchk (B - 12) hmem
  have heq : 12 + (B - 12) = B := by omega
  dsimp only at hr
  rw [heq] at hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
  rcases hr with hin | hcomp
  · exact hin
  · exfalso
    rw [List.any_eq_true] at hcomp
    rcases hcomp with ⟨d, _, hd⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
    rcases hBp.2 d (Nat.dvd_of_mod_eq_zero hd.2) with h1 | h2 <;> omega

theorem mem_of_mem_take_t3 {α : Type} {n : Nat} {l : List α} {x : α} (h : x ∈ l.take n) : x ∈ l := by
  induction n generalizing l with
  | zero => simp at h
  | succ k ih =>
    cases l with
    | nil => simp at h
    | cons a t =>
      simp only [List.take_succ_cons, List.mem_cons] at h ⊢
      rcases h with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr (ih ht)

/-- **Case A Small `B`**: `12 ≤ B ≤ 62`, `B + 1` prime, `u ≤ (B + 1) * d ≤ 3 * u`,
    and either `B < 36` or `B - 7 ≤ u / d`. -/
private theorem solve_caseA_smallB_t3 {q1 q2 p B a d g0 c1 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hB12 : 12 ≤ B) (hB62 : B ≤ 62) (hBp : IsPrime (B + 1)) (hB_lt_u : B + 1 < q1 * q2 * p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr0_pos : 1 ≤ (q1 * q2 * p) % d)
    (hBd_ge : q1 * q2 * p ≤ (B + 1) * d) (hBd_le : (B + 1) * d ≤ 3 * (q1 * q2 * p))
    (hkm_case : B < 36 ∨ B - 7 ≤ (q1 * q2 * p) / d) :
    (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
    (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧
      (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
  have hdm : d * ((q1 * q2 * p) / d) + (q1 * q2 * p) % d = q1 * q2 * p := Nat.div_add_mod (q1 * q2 * p) d
  have hr0_lt : (q1 * q2 * p) % d < d := Nat.mod_lt (q1 * q2 * p) (by omega)
  have hkm_le_B : (q1 * q2 * p) / d ≤ B := by
    have : d * ((q1 * q2 * p) / d) < (B + 1) * d := by omega
    rw [Nat.mul_comm d ((q1 * q2 * p) / d)] at this
    have := Nat.lt_of_mul_lt_mul_right this; omega
  have hkm_ge_div : (B + 1) / 3 ≤ (q1 * q2 * p) / d := by
    have hu_lt : q1 * q2 * p < ((q1 * q2 * p) / d + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((q1 * q2 * p) / d) d]; omega
    have hmul : (B + 1) * d < 3 * ((q1 * q2 * p) / d + 1) * d := by rw [Nat.mul_assoc]; omega
    have := Nat.lt_of_mul_lt_mul_right hmul; omega
  have hB_mem := prime_le61_mem_t3 hB12 hB62 hBp
  have hd_mem : d % 8 ∈ [1, 3, 5, 7] := by
    have : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hr_mem : ((q1 * q2 * p) % d) % 8 ∈ List.range 8 := List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hchk : checkCaseASmallBOne B ((q1 * q2 * p) / d) (d % 8) (((q1 * q2 * p) % d) % 8) = true := by
    by_cases hB36 : B < 36
    · have hB_mem1 : B ∈ [12, 16, 18, 22, 28, 30] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB_mem ⊢
        rcases hB_mem with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      have hchkB := List.all_eq_true.mp checkCaseASmallBPart1_ok B hB_mem1
      have hoff : (q1 * q2 * p) / d - max 1 ((B + 1) / 3) ∈ List.range (B + 1 - max 1 ((B + 1) / 3)) :=
        List.mem_range.mpr (by omega)
      have hchkK := List.all_eq_true.mp hchkB _ hoff
      have heq : max 1 ((B + 1) / 3) + ((q1 * q2 * p) / d - max 1 ((B + 1) / 3)) = (q1 * q2 * p) / d := by omega
      dsimp only at hchkK; rw [heq] at hchkK
      exact List.all_eq_true.mp (List.all_eq_true.mp hchkK (d % 8) hd_mem) (((q1 * q2 * p) % d) % 8) hr_mem
    · have hB_mem2 : B ∈ [36, 40, 42, 46, 52, 58, 60] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB_mem ⊢
        rcases hB_mem with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      have hkm_lo : B - 7 ≤ (q1 * q2 * p) / d := by rcases hkm_case with h | h <;> omega
      have hchkB := List.all_eq_true.mp checkCaseASmallBPart2_ok B hB_mem2
      have hoff : (q1 * q2 * p) / d - (B - 7) ∈ List.range (B + 1 - (B - 7)) :=
        List.mem_range.mpr (by omega)
      have hchkK := List.all_eq_true.mp hchkB _ hoff
      have heq : (B - 7) + ((q1 * q2 * p) / d - (B - 7)) = (q1 * q2 * p) / d := by omega
      dsimp only at hchkK; rw [heq] at hchkK
      exact List.all_eq_true.mp (List.all_eq_true.mp hchkK (d % 8) hd_mem) (((q1 * q2 * p) % d) % 8) hr_mem
  unfold checkCaseASmallBOne at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hok3, hok5⟩, hok7⟩
  have hk_win : ∀ k, 1 ≤ k → k ≤ B → isCaseASmallBValid B ((q1 * q2 * p) / d) (d % 8) (((q1 * q2 * p) % d) % 8) k = true →
      k % q1 ≠ 0 → k % q2 ≠ 0 → k % p ≠ 0 →
      (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
      (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧ (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
    intro k hk1 hkB hval h1 h2 h3
    unfold isCaseASmallBValid at hval
    rw [List.any_eq_true] at hval
    rcases hval with ⟨e, he_mem, he_ok⟩
    rw [List.mem_range] at he_mem
    apply caseA_k_win_or_desc_t3 hq1 hq2 hp hu_odd hu3 hB12 hB_lt_u hstab hst_g0 hx hd1 hr0_pos hk1 hkB h1 h2 h3
    refine ⟨e, by omega, ?_⟩
    split at he_ok
    · rename_i hk_le
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he_ok
      exact Or.inl ⟨hk_le, mod_pow2_add_of_mod8_t3 (by omega) he_ok.1, he_ok.2⟩
    · rename_i hk_gt
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he_ok
      have hlt_r0 : (q1 * q2 * p) % d < (k - (q1 * q2 * p) / d) * d := by
        have : 1 * d ≤ (k - (q1 * q2 * p) / d) * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.one_mul] at this; omega
      exact Or.inr ⟨by omega, he_ok.1, dvd_pow2_sub_of_mod8_t3 (by omega) hlt_r0 he_ok.2⟩
  let lo := if (q1 * q2 * p) / d > 12 then (q1 * q2 * p) / d - 12 else 1
  let hi := min B ((q1 * q2 * p) / d + 8)
  have hlo1 : 1 ≤ lo := by dsimp only [lo]; split <;> omega
  have hhiB : hi ≤ B := Nat.min_le_left _ _
  have hmemS : ∀ k, k ∈ ((List.range (hi + 1 - lo)).map (· + lo)).filter
      (fun k => isCaseASmallBValid B ((q1 * q2 * p) / d) (d % 8) (((q1 * q2 * p) % d) % 8) k) →
      1 ≤ k ∧ k ≤ B ∧ isCaseASmallBValid B ((q1 * q2 * p) / d) (d % 8) (((q1 * q2 * p) % d) % 8) k = true := by
    intro k hk
    rw [List.mem_filter, List.mem_map] at hk
    rcases hk with ⟨⟨i, hi_mem, rfl⟩, hv⟩
    rw [List.mem_range] at hi_mem
    exact ⟨by omega, by omega, hv⟩
  have hq1o := odd_of_prime_ge3_t3 hq1 hq1_3
  have hq2o := odd_of_prime_ge3_t3 hq2 (by omega)
  by_cases hq1_3' : q1 = 3
  · subst hq1_3'
    have hq2_11 : 11 ≤ q2 := by
      have h9 : q2 ≠ 9 := fun h => by subst h; have := hq2.2 3 ⟨3, rfl⟩; omega
      omega
    simp only [Bool.or_eq_true] at hok3
    rcases hok3 with hsmall | htri
    · rw [List.any_eq_true] at hsmall
      rcases hsmall with ⟨k, hk_mem, hk_lt⟩
      rw [List.mem_filter] at hk_mem
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq] at hk_mem hk_lt
      rcases hmemS k hk_mem.1 with ⟨hk1, hkB, hval⟩
      exact hk_win k hk1 hkB hval hk_mem.2
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · rcases hasSmoothTripleT3_spec htri with ⟨a1, b1, c1', ha, hb, hc, hab, hbc, s1, s2, s3⟩
      have ha' := mem_of_mem_take_t3 ha
      have hb' := mem_of_mem_take_t3 hb
      have hc' := mem_of_mem_take_t3 hc
      rw [List.mem_filter] at ha' hb' hc'
      simp only [bne_iff_ne, ne_eq] at ha' hb' hc'
      rcases hmemS a1 ha'.1 with ⟨ha1, haB, hav⟩
      rcases hmemS b1 hb'.1 with ⟨hb1, hbB, hbv⟩
      rcases hmemS c1' hc'.1 with ⟨hc1, hcB, hcv⟩
      rcases exists_coprime_of_smooth_triple (q1 := 3) (lo := 11) hq2 hp hq2_11 (by omega) hab hbc
          ha'.2 hb'.2 hc'.2 s1 s2 s3 with h | h | h
      · exact hk_win a1 ha1 haB hav h.1 h.2.1 h.2.2
      · exact hk_win b1 hb1 hbB hbv h.1 h.2.1 h.2.2
      · exact hk_win c1' hc1 hcB hcv h.1 h.2.1 h.2.2
  · by_cases hq1_5 : q1 = 5
    · subst hq1_5
      have hq2_7 : 7 ≤ q2 := by omega
      simp only [Bool.or_eq_true] at hok5
      rcases hok5 with hsmall | htri
      · rw [List.any_eq_true] at hsmall
        rcases hsmall with ⟨k, hk_mem, hk_lt⟩
        rw [List.mem_filter] at hk_mem
        simp only [bne_iff_ne, ne_eq, decide_eq_true_eq] at hk_mem hk_lt
        rcases hmemS k hk_mem.1 with ⟨hk1, hkB, hval⟩
        exact hk_win k hk1 hkB hval hk_mem.2
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      · rcases hasSmoothTripleT3_spec htri with ⟨a1, b1, c1', ha, hb, hc, hab, hbc, s1, s2, s3⟩
        have ha' := mem_of_mem_take_t3 ha
        have hb' := mem_of_mem_take_t3 hb
        have hc' := mem_of_mem_take_t3 hc
        rw [List.mem_filter] at ha' hb' hc'
        simp only [bne_iff_ne, ne_eq] at ha' hb' hc'
        rcases hmemS a1 ha'.1 with ⟨ha1, haB, hav⟩
        rcases hmemS b1 hb'.1 with ⟨hb1, hbB, hbv⟩
        rcases hmemS c1' hc'.1 with ⟨hc1, hcB, hcv⟩
        rcases exists_coprime_of_smooth_triple (q1 := 5) (lo := 7) hq2 hp hq2_7 (by omega) hab hbc
            ha'.2 hb'.2 hc'.2 s1 s2 s3 with h | h | h
        · exact hk_win a1 ha1 haB hav h.1 h.2.1 h.2.2
        · exact hk_win b1 hb1 hbB hbv h.1 h.2.1 h.2.2
        · exact hk_win c1' hc1 hcB hcv h.1 h.2.1 h.2.2
    · have hq1_7 : 7 ≤ q1 := by omega
      simp only [Bool.or_eq_true] at hok7
      rcases hok7 with hsmall | hquad
      · rw [List.any_eq_true] at hsmall
        rcases hsmall with ⟨k, hk_mem, hk_lt⟩
        simp only [decide_eq_true_eq] at hk_lt
        rcases hmemS k hk_mem with ⟨hk1, hkB, hval⟩
        exact hk_win k hk1 hkB hval
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      · rcases hasSmoothQuadT3_spec hquad with ⟨a1, b1, c1', d1, ha, hb, hc, hd', hab, hbc, hcd, sab, sac, sad, sbc, sbd, scd⟩
        rcases hmemS a1 (mem_of_mem_take_t3 ha) with ⟨ha1, haB, hav⟩
        rcases hmemS b1 (mem_of_mem_take_t3 hb) with ⟨hb1, hbB, hbv⟩
        rcases hmemS c1' (mem_of_mem_take_t3 hc) with ⟨hc1, hcB, hcv⟩
        rcases hmemS d1 (mem_of_mem_take_t3 hd') with ⟨hd1', hdB, hdv⟩
        rcases exists_coprime_of_smooth_quad (lo := 7) hq1 hq2 hp hq1_7 (by omega) (by omega)
            hab hbc hcd sab sac sad sbc sbd scd with h | h | h | h
        · exact hk_win a1 ha1 haB hav h.1 h.2.1 h.2.2
        · exact hk_win b1 hb1 hbB hbv h.1 h.2.1 h.2.2
        · exact hk_win c1' hc1 hcB hcv h.1 h.2.1 h.2.2
        · exact hk_win d1 hd1' hdB hdv h.1 h.2.1 h.2.2

/-- **Case A Complete**: `u ≤ (B + 1) * d ≤ 3 * u`, `B ≥ 12`, `B + 1` prime, `d` odd. -/
theorem solve_caseA_t3 {q1 q2 p B a d g0 c1 : Nat}
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1)
    (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p)
    (hne35 : ¬ (q1 = 3 ∧ q2 = 5)) (hne37 : ¬ (q1 = 3 ∧ q2 = 7))
    (hu_odd : (q1 * q2 * p) % 2 = 1) (hu3 : 3 ≤ q1 * q2 * p)
    (hB12 : 12 ≤ B) (hBp : IsPrime (B + 1)) (hB_lt_u : B + 1 < q1 * q2 * p)
    (hstab : ∀ s, 1 ≤ s → s ≤ B → Nat.gcd s (q1 * q2 * p) = 1 → IsStabilizer (q1 * q2 * p) s)
    (hst_g0 : IsStabilizer (q1 * q2 * p) g0)
    (hx : (g0 * a) % (q1 * q2 * p) + d = c1 * (q1 * q2 * p))
    (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) (hr0_pos : 1 ≤ (q1 * q2 * p) % d)
    (hBd_ge : q1 * q2 * p ≤ (B + 1) * d) (hBd_le : (B + 1) * d ≤ 3 * (q1 * q2 * p)) :
    (∃ g, IsStabilizer (q1 * q2 * p) g ∧ (B + 1) * ((g * a) % (q1 * q2 * p)) ≤ 4 * (q1 * q2 * p)) ∨
    (∃ d' g' c', 1 ≤ d' ∧ d' < d ∧ IsStabilizer (q1 * q2 * p) g' ∧
      (g' * a) % (q1 * q2 * p) + d' = c' * (q1 * q2 * p)) := by
  have hdm : d * ((q1 * q2 * p) / d) + (q1 * q2 * p) % d = q1 * q2 * p := Nat.div_add_mod (q1 * q2 * p) d
  have hr0_lt : (q1 * q2 * p) % d < d := Nat.mod_lt (q1 * q2 * p) (by omega)
  have hkm_le_B : (q1 * q2 * p) / d ≤ B := by
    have : d * ((q1 * q2 * p) / d) < (B + 1) * d := by omega
    rw [Nat.mul_comm d ((q1 * q2 * p) / d)] at this
    have := Nat.lt_of_mul_lt_mul_right this; omega
  by_cases hB36 : B < 36
  · exact solve_caseA_smallB_t3 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hu_odd hu3 hB12 (by omega)
      hBp hB_lt_u hstab hst_g0 hx hd1 hd_odd hr0_pos hBd_ge hBd_le (Or.inl hB36)
  · have hkm_ge8 : 8 ≤ (q1 * q2 * p) / d := by
      have hu_lt : q1 * q2 * p < ((q1 * q2 * p) / d + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((q1 * q2 * p) / d) d]; omega
      have hmul : (B + 1) * d < 3 * ((q1 * q2 * p) / d + 1) * d := by rw [Nat.mul_assoc]; omega
      have := Nat.lt_of_mul_lt_mul_right hmul; omega
    by_cases hkm_hi : (q1 * q2 * p) / d + 8 ≤ B
    · exact solve_caseA_zone2_t3 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hu_odd hu3 hB12 hB_lt_u
        hstab hst_g0 hx hd1 hd_odd hr0_pos hBd_le hkm_ge8 hkm_hi
    · by_cases hB63 : 63 ≤ B
      · exact solve_caseA_zone3a_t3 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hu_odd hu3 hB63
          hB_lt_u hstab hst_g0 hx hd1 hd_odd hr0_pos (by omega) hkm_le_B
      · exact solve_caseA_smallB_t3 hq1 hq1_3 hq2 h12 hp h23 hne35 hne37 hu_odd hu3 hB12 (by omega)
          hBp hB_lt_u hstab hst_g0 hx hd1 hd_odd hr0_pos hBd_ge hBd_le (Or.inr (by omega))

end OeisA380328
