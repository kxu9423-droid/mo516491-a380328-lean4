/-
  AnalyticSkeletonAudit.lean
  ==============================================================================
  MathOverflow #516491 (OEIS A380328) — Layer-2 Parameterized Analytic Skeleton
  Audit in Pure Lean 4.36.0 (Zero Mathlib, Zero Global `axiom`, Zero `sorry`).

  Honesty & Architecture Principle:
  Classical analytic number theory inputs (Burgess bound, Iwaniec linear sieve,
  Buchstab asymptotics, Landau–Page theorem, Montgomery large sieve, Selberg 4D
  sieve, Heath-Brown 1986 three-base Artin, Hooley 1967 GRH Artin, Wigert
  divisor bound) are NOT claimed unconditionally in Lean; they are encapsulated
  as explicit `structure` hypothesis interfaces with exact quantifiers, constant
  dependencies, and validity domains.

  This file 100% machine-verifies every reduction step, sign direction,
  parameter choice, exponent cancellation, and boundary condition from those
  interfaces to the final contradictions across all 5 skeletons:
    * Skeleton 1: Theorem A1 (k-factor character sum compression, (log u)^(8/3+ε))
    * Skeleton 2: Dual-Layer Upper-Bound Sieve (primorial left end 1 + e^(1/3))
    * Skeleton 3: Theorem A2 (Siegel zero immunity + Large Sieve + 4-shift P1/P2)
    * Skeleton 4: Theorem B1 (Gap B cliff [G:H] > u^η0 and q_H < u^ε)
    * Skeleton 5: Theorem 2.2 (Heath-Brown / GRH + Simplex + Wigert τ(|H|))

  Compilation target: Lean 4.36.0 (`lean AnalyticSkeletonAudit.lean`).
-/

namespace AnalyticSkeletonAudit

-- ============================================================================
-- PART 0: Pure Core Integer & Exact Rational (`RatQ`) Arithmetic Foundation
-- ============================================================================

private theorem int_mul_le_mul_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ (b - a) * c := Int.mul_nonneg h1 hc
  have h3 : (b - a) * c = b * c - a * c := Int.sub_mul b a c
  omega

private theorem int_mul_le_mul_left {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ c * (b - a) := Int.mul_nonneg hc h1
  have h3 : c * (b - a) = c * b - c * a := Int.mul_sub c b a
  omega

private theorem int_mul_lt_mul_right {a b c : Int} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h1 : 0 < b - a := by omega
  have h2 : 0 < (b - a) * c := Int.mul_pos h1 hc
  have h3 : (b - a) * c = b * c - a * c := Int.sub_mul b a c
  omega

private theorem int_mul_lt_mul_left {a b c : Int} (hab : a < b) (hc : 0 < c) :
    c * a < c * b := by
  have h1 : 0 < b - a := by omega
  have h2 : 0 < c * (b - a) := Int.mul_pos hc h1
  have h3 : c * (b - a) = c * b - c * a := Int.mul_sub c b a
  omega

private theorem int_le_of_mul_le_mul_right {a b c : Int} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  if hab : a ≤ b then
    exact hab
  else
    have hgt : b < a := by omega
    have hlt : b * c < a * c := int_mul_lt_mul_right hgt hc
    omega

private theorem int_lt_of_mul_lt_mul_right {a b c : Int} (hc : 0 < c)
    (h : a * c < b * c) : a < b := by
  if hab : a < b then
    exact hab
  else
    have hge : b ≤ a := by omega
    have hle : b * c ≤ a * c := int_mul_le_mul_right hge (by omega)
    omega

/-- Exact unnormalized rational numbers `num / den` with `den > 0`. -/
structure RatQ where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RatQ

def ofInt (n : Int) : RatQ := ⟨n, 1, by omega⟩

def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, by omega⟩

def mkQ (n d : Int) (hd : 0 < d) : RatQ := ⟨n, d, hd⟩

def zero : RatQ := ofInt 0

def one : RatQ := ofInt 1

def le (x y : RatQ) : Prop := x.num * y.den ≤ y.num * x.den

def lt (x y : RatQ) : Prop := x.num * y.den < y.num * x.den

def eqv (x y : RatQ) : Prop := x.num * y.den = y.num * x.den

def add (x y : RatQ) : RatQ :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def neg (x : RatQ) : RatQ := ⟨-x.num, x.den, x.den_pos⟩

def sub (x y : RatQ) : RatQ :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def mul (x y : RatQ) : RatQ :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def inv (x : RatQ) (hx : 0 < x.num) : RatQ := ⟨x.den, x.num, hx⟩

def div (x y : RatQ) (hy : 0 < y.num) : RatQ := mul x (inv y hy)

theorem le_refl (x : RatQ) : le x x := by
  unfold le; omega

theorem le_of_lt {x y : RatQ} (h : lt x y) : le x y := by
  unfold le lt at *; omega

theorem le_of_eqv {x y : RatQ} (h : eqv x y) : le x y := by
  unfold le eqv at *; omega

theorem eqv_symm {x y : RatQ} (h : eqv x y) : eqv y x := by
  unfold eqv at *; omega

theorem not_lt_of_le {x y : RatQ} (h : le x y) : ¬ lt y x := by
  unfold le lt at *; omega

theorem lt_irrefl (x : RatQ) : ¬ lt x x := by
  unfold lt; omega

theorem le_trans {x y z : RatQ} (hxy : le x y) (hyz : le y z) : le x z := by
  unfold le at *
  have h1 : x.num * y.den * z.den ≤ y.num * x.den * z.den :=
    int_mul_le_mul_right hxy (by have := z.den_pos; omega)
  have h2 : y.num * z.den * x.den ≤ z.num * y.den * x.den :=
    int_mul_le_mul_right hyz (by have := x.den_pos; omega)
  have hmid : y.num * x.den * z.den = y.num * z.den * x.den := by
    rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
  have hl : x.num * y.den * z.den = x.num * z.den * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den z.den, ← Int.mul_assoc]
  have hr : z.num * y.den * x.den = z.num * x.den * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]
  have h3 : x.num * z.den * y.den ≤ z.num * x.den * y.den := by omega
  exact int_le_of_mul_le_mul_right y.den_pos h3

theorem lt_of_le_of_lt {x y z : RatQ} (hxy : le x y) (hyz : lt y z) : lt x z := by
  unfold le lt at *
  have h1 : x.num * y.den * z.den ≤ y.num * x.den * z.den :=
    int_mul_le_mul_right hxy (by have := z.den_pos; omega)
  have h2 : y.num * z.den * x.den < z.num * y.den * x.den :=
    int_mul_lt_mul_right hyz x.den_pos
  have hmid : y.num * x.den * z.den = y.num * z.den * x.den := by
    rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
  have hl : x.num * y.den * z.den = x.num * z.den * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den z.den, ← Int.mul_assoc]
  have hr : z.num * y.den * x.den = z.num * x.den * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]
  have h3 : x.num * z.den * y.den < z.num * x.den * y.den := by omega
  exact int_lt_of_mul_lt_mul_right y.den_pos h3

theorem lt_of_lt_of_le {x y z : RatQ} (hxy : lt x y) (hyz : le y z) : lt x z := by
  unfold le lt at *
  have h1 : x.num * y.den * z.den < y.num * x.den * z.den :=
    int_mul_lt_mul_right hxy z.den_pos
  have h2 : y.num * z.den * x.den ≤ z.num * y.den * x.den :=
    int_mul_le_mul_right hyz (by have := x.den_pos; omega)
  have hmid : y.num * x.den * z.den = y.num * z.den * x.den := by
    rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
  have hl : x.num * y.den * z.den = x.num * z.den * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den z.den, ← Int.mul_assoc]
  have hr : z.num * y.den * x.den = z.num * x.den * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]
  have h3 : x.num * z.den * y.den < z.num * x.den * y.den := by omega
  exact int_lt_of_mul_lt_mul_right y.den_pos h3

theorem lt_trans {x y z : RatQ} (hxy : lt x y) (hyz : lt y z) : lt x z :=
  lt_of_lt_of_le hxy (le_of_lt hyz)

theorem pos_iff_num_pos (x : RatQ) : lt zero x ↔ 0 < x.num := by
  unfold lt zero ofInt
  simp [Int.zero_mul, Int.mul_one]

theorem nonneg_iff_num_nonneg (x : RatQ) : le zero x ↔ 0 ≤ x.num := by
  unfold le zero ofInt
  simp [Int.zero_mul, Int.mul_one]

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  unfold le add at *
  have h1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    int_mul_le_mul_right hab (by have := Int.mul_pos c.den_pos d.den_pos; omega)
  have h2 : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) :=
    int_mul_le_mul_right hcd (by have := Int.mul_pos a.den_pos b.den_pos; omega)
  have hl : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
    rw [Int.add_mul]
    have t1 : a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c.den b.den d.den, Int.mul_comm c.den b.den,
          Int.mul_assoc b.den c.den d.den, ← Int.mul_assoc]
    have t2 : c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by
      rw [Int.mul_assoc, Int.mul_comm b.den d.den, ← Int.mul_assoc a.den d.den b.den,
          Int.mul_comm a.den d.den, Int.mul_assoc d.den a.den b.den, ← Int.mul_assoc]
    rw [t1, t2]
  have hr : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by
    rw [Int.add_mul]
    have t1 : b.num * d.den * (a.den * c.den) = b.num * a.den * (c.den * d.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc d.den a.den c.den, Int.mul_comm d.den a.den,
          Int.mul_assoc a.den d.den c.den, Int.mul_comm d.den c.den, ← Int.mul_assoc]
    have t2 : d.num * b.den * (a.den * c.den) = d.num * c.den * (a.den * b.den) := by
      rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc b.den c.den a.den,
          Int.mul_comm b.den c.den, Int.mul_assoc c.den b.den a.den, Int.mul_comm b.den a.den,
          ← Int.mul_assoc]
    rw [t1, t2]
  rw [hl, hr]; omega

theorem sub_le_sub {a b c d : RatQ} (hab : le a b) (hdc : le d c) :
    le (sub a c) (sub b d) := by
  unfold le sub at *
  have h1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    int_mul_le_mul_right hab (by have := Int.mul_pos c.den_pos d.den_pos; omega)
  have h2 : d.num * c.den * (a.den * b.den) ≤ c.num * d.den * (a.den * b.den) :=
    int_mul_le_mul_right hdc (by have := Int.mul_pos a.den_pos b.den_pos; omega)
  have hl : (a.num * c.den - c.num * a.den) * (b.den * d.den) =
      a.num * b.den * (c.den * d.den) - c.num * d.den * (a.den * b.den) := by
    rw [Int.sub_mul]
    have t1 : a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c.den b.den d.den, Int.mul_comm c.den b.den,
          Int.mul_assoc b.den c.den d.den, ← Int.mul_assoc]
    have t2 : c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by
      rw [Int.mul_assoc, Int.mul_comm b.den d.den, ← Int.mul_assoc a.den d.den b.den,
          Int.mul_comm a.den d.den, Int.mul_assoc d.den a.den b.den, ← Int.mul_assoc]
    rw [t1, t2]
  have hr : (b.num * d.den - d.num * b.den) * (a.den * c.den) =
      b.num * a.den * (c.den * d.den) - d.num * c.den * (a.den * b.den) := by
    rw [Int.sub_mul]
    have t1 : b.num * d.den * (a.den * c.den) = b.num * a.den * (c.den * d.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc d.den a.den c.den, Int.mul_comm d.den a.den,
          Int.mul_assoc a.den d.den c.den, Int.mul_comm d.den c.den, ← Int.mul_assoc]
    have t2 : d.num * b.den * (a.den * c.den) = d.num * c.den * (a.den * b.den) := by
      rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc b.den c.den a.den,
          Int.mul_comm b.den c.den, Int.mul_assoc c.den b.den a.den, Int.mul_comm b.den a.den,
          ← Int.mul_assoc]
    rw [t1, t2]
  rw [hl, hr]; omega

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hab : le a b) (hc : 0 ≤ c.num) :
    le (mul c a) (mul c b) := by
  unfold le mul at *
  have h1 : c.num * (a.num * b.den) ≤ c.num * (b.num * a.den) :=
    int_mul_le_mul_left hab hc
  have h2 : c.num * (a.num * b.den) * c.den ≤ c.num * (b.num * a.den) * c.den :=
    int_mul_le_mul_right h1 (by have := c.den_pos; omega)
  have hl : c.num * a.num * (c.den * b.den) = c.num * (a.num * b.den) * c.den := by
    rw [Int.mul_assoc c.num a.num, Int.mul_comm c.den b.den,
        ← Int.mul_assoc a.num b.den c.den, ← Int.mul_assoc c.num (a.num * b.den) c.den]
  have hr : c.num * b.num * (c.den * a.den) = c.num * (b.num * a.den) * c.den := by
    rw [Int.mul_assoc c.num b.num, Int.mul_comm c.den a.den,
        ← Int.mul_assoc b.num a.den c.den, ← Int.mul_assoc c.num (b.num * a.den) c.den]
  rw [hl, hr]; exact h2

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hab : le a b) (hc : 0 ≤ c.num) :
    le (mul a c) (mul b c) := by
  unfold le mul at *
  have h1 : a.num * b.den * c.num ≤ b.num * a.den * c.num :=
    int_mul_le_mul_right hab hc
  have h2 : a.num * b.den * c.num * c.den ≤ b.num * a.den * c.num * c.den :=
    int_mul_le_mul_right h1 (by have := c.den_pos; omega)
  have hl : a.num * c.num * (b.den * c.den) = a.num * b.den * c.num * c.den := by
    rw [Int.mul_assoc a.num c.num, ← Int.mul_assoc c.num b.den c.den,
        Int.mul_comm c.num b.den, Int.mul_assoc b.den c.num c.den,
        ← Int.mul_assoc a.num b.den (c.num * c.den), ← Int.mul_assoc]
  have hr : b.num * c.num * (a.den * c.den) = b.num * a.den * c.num * c.den := by
    rw [Int.mul_assoc b.num c.num, ← Int.mul_assoc c.num a.den c.den,
        Int.mul_comm c.num a.den, Int.mul_assoc a.den c.num c.den,
        ← Int.mul_assoc b.num a.den (c.num * c.den), ← Int.mul_assoc]
  rw [hl, hr]; exact h2

theorem mul_lt_mul_of_pos_left {a b c : RatQ} (hab : lt a b) (hc : 0 < c.num) :
    lt (mul c a) (mul c b) := by
  unfold lt mul at *
  have h1 : c.num * (a.num * b.den) < c.num * (b.num * a.den) :=
    int_mul_lt_mul_left hab hc
  have h2 : c.num * (a.num * b.den) * c.den < c.num * (b.num * a.den) * c.den :=
    int_mul_lt_mul_right h1 c.den_pos
  have hl : c.num * a.num * (c.den * b.den) = c.num * (a.num * b.den) * c.den := by
    rw [Int.mul_assoc c.num a.num, Int.mul_comm c.den b.den,
        ← Int.mul_assoc a.num b.den c.den, ← Int.mul_assoc c.num (a.num * b.den) c.den]
  have hr : c.num * b.num * (c.den * a.den) = c.num * (b.num * a.den) * c.den := by
    rw [Int.mul_assoc c.num b.num, Int.mul_comm c.den a.den,
        ← Int.mul_assoc b.num a.den c.den, ← Int.mul_assoc c.num (b.num * a.den) c.den]
  rw [hl, hr]; exact h2

theorem mul_lt_mul_of_pos_right {a b c : RatQ} (hab : lt a b) (hc : 0 < c.num) :
    lt (mul a c) (mul b c) := by
  unfold lt mul at *
  have h1 : a.num * b.den * c.num < b.num * a.den * c.num :=
    int_mul_lt_mul_right hab hc
  have h2 : a.num * b.den * c.num * c.den < b.num * a.den * c.num * c.den :=
    int_mul_lt_mul_right h1 c.den_pos
  have hl : a.num * c.num * (b.den * c.den) = a.num * b.den * c.num * c.den := by
    rw [Int.mul_assoc a.num c.num, ← Int.mul_assoc c.num b.den c.den,
        Int.mul_comm c.num b.den, Int.mul_assoc b.den c.num c.den,
        ← Int.mul_assoc a.num b.den (c.num * c.den), ← Int.mul_assoc]
  have hr : b.num * c.num * (a.den * c.den) = b.num * a.den * c.num * c.den := by
    rw [Int.mul_assoc b.num c.num, ← Int.mul_assoc c.num a.den c.den,
        Int.mul_comm c.num a.den, Int.mul_assoc a.den c.num c.den,
        ← Int.mul_assoc b.num a.den (c.num * c.den), ← Int.mul_assoc]
  rw [hl, hr]; exact h2

theorem lt_of_mul_lt_mul_pos_left {a b c : RatQ} (hc : 0 < c.num)
    (h : lt (mul c a) (mul c b)) : lt a b := by
  unfold lt mul at *
  have hl : c.num * a.num * (c.den * b.den) = a.num * b.den * (c.num * c.den) := by
    rw [Int.mul_assoc c.num a.num, Int.mul_comm c.den b.den,
        ← Int.mul_assoc a.num b.den c.den, ← Int.mul_assoc c.num (a.num * b.den) c.den,
        Int.mul_comm c.num (a.num * b.den), Int.mul_assoc (a.num * b.den) c.num c.den]
  have hr : c.num * b.num * (c.den * a.den) = b.num * a.den * (c.num * c.den) := by
    rw [Int.mul_assoc c.num b.num, Int.mul_comm c.den a.den,
        ← Int.mul_assoc b.num a.den c.den, ← Int.mul_assoc c.num (b.num * a.den) c.den,
        Int.mul_comm c.num (b.num * a.den), Int.mul_assoc (b.num * a.den) c.num c.den]
  have hpos : 0 < c.num * c.den := Int.mul_pos hc c.den_pos
  have h2 : a.num * b.den * (c.num * c.den) < b.num * a.den * (c.num * c.den) := by rw [← hl, ← hr]; exact h
  exact int_lt_of_mul_lt_mul_right hpos h2

end RatQ

-- ============================================================================
-- PART 1: SKELETON 1 — Theorem A1 (k-Factor Character Sum Compression)
-- ============================================================================
namespace Skeleton1

/--
  AUDIT FINDING 1 (explicitly encoded):
  Bare `r ≥ 8` is insufficient when `ε ≤ 16/69 ≈ 0.2319` (since at `r = 8, η = δ = 0`,
  `8r/(3r-1) = 64/23 = 8/3 + 8/69`). Scaling `r` with `1/ε` via `38 < 6 * ε * r`
  (e.g. `r ≥ max(8, ⌈7/ε⌉)`), together with `η = ε/8` and `4 * r^2 * δ ≤ 1`,
  guarantees BOTH denominator positivity `3r - 1 - 4r^2 δ > 0` and the strict
  rational exponent bound `s * (4r) / (3r - 1 - 4r^2 δ) < 8/3 + ε/2`.
-/
theorem thm_A1_exponent_bound
    (eps delta : RatQ)
    (heps_pos : RatQ.lt RatQ.zero eps)
    (heps_lt1 : RatQ.lt eps RatQ.one)
    (r : Nat) (hr8 : 8 ≤ r)
    (hr_eps : RatQ.lt (RatQ.ofInt 38) (RatQ.mul (RatQ.ofInt (6 * (r : Int))) eps))
    (hdelta_pos : RatQ.lt RatQ.zero delta)
    (hdelta_ub : RatQ.le (RatQ.mul (RatQ.ofInt (4 * (r : Int) * (r : Int))) delta) RatQ.one) :
    let eta := RatQ.mul eps (RatQ.mkQ 1 8 (by omega))
    let s := RatQ.add (RatQ.ofInt 2) eta
    let denom := RatQ.sub (RatQ.ofInt (3 * (r : Int) - 1))
                   (RatQ.mul (RatQ.ofInt (4 * (r : Int) * (r : Int))) delta)
    0 < denom.num ∧
    RatQ.lt
      (RatQ.mul s (RatQ.div (RatQ.ofInt (4 * (r : Int))) denom (by
        simp only [RatQ.le, RatQ.mul, RatQ.one, RatQ.ofInt, Int.mul_one, Int.one_mul] at hdelta_ub
        simp only [denom, RatQ.sub, RatQ.mul, RatQ.ofInt, Int.mul_one, Int.one_mul]
        have hdpos := delta.den_pos
        have h3r : 23 ≤ 3 * (r : Int) - 1 := by omega
        have h23 : 23 * delta.den ≤ (3 * (r : Int) - 1) * delta.den :=
          int_mul_le_mul_right h3r (by omega)
        omega)))
      (RatQ.add (RatQ.mkQ 8 3 (by omega)) (RatQ.mul eps (RatQ.mkQ 1 2 (by omega)))) := by
  intro eta s denom
  have hdelta_ub' : 4 * (r : Int) * (r : Int) * delta.num ≤ delta.den := by
    simp only [RatQ.le, RatQ.mul, RatQ.one, RatQ.ofInt, Int.mul_one, Int.one_mul] at hdelta_ub
    exact hdelta_ub
  have hdenom_pos : 0 < denom.num := by
    unfold denom RatQ.sub RatQ.mul RatQ.ofInt
    simp [Int.mul_one, Int.one_mul]
    have hdpos := delta.den_pos
    have h3r : 23 ≤ 3 * (r : Int) - 1 := by omega
    have h23 : 23 * delta.den ≤ (3 * (r : Int) - 1) * delta.den :=
      int_mul_le_mul_right h3r (by omega)
    omega
  refine ⟨hdenom_pos, ?_⟩
  have heps_n_pos : 0 < eps.num := (RatQ.pos_iff_num_pos eps).mp heps_pos
  have heps_lt1' : eps.num < eps.den := by
    unfold RatQ.lt RatQ.one RatQ.ofInt at heps_lt1
    simp [Int.mul_one, Int.one_mul] at heps_lt1
    exact heps_lt1
  have hr_eps' : 38 * eps.den < 6 * (r : Int) * eps.num := by
    unfold RatQ.lt RatQ.mul RatQ.ofInt at hr_eps
    simp [Int.mul_one, Int.one_mul] at hr_eps
    exact hr_eps
  have _ : 0 < delta.num := (RatQ.pos_iff_num_pos delta).mp hdelta_pos
  have hdenom_ge : RatQ.le (RatQ.ofInt (3 * (r : Int) - 2)) denom := by
    unfold denom RatQ.le RatQ.sub RatQ.mul RatQ.ofInt
    simp [Int.mul_one, Int.one_mul]
    have h1 : (3 * (r : Int) - 2) * delta.den = (3 * (r : Int) - 1) * delta.den - delta.den := by
      have hsub : (3 * (r : Int) - 2) = (3 * (r : Int) - 1) - 1 := by omega
      rw [hsub, Int.sub_mul, Int.one_mul]
    omega
  have hrhs_pos : 0 < (RatQ.add (RatQ.mkQ 8 3 (by omega))
      (RatQ.mul eps (RatQ.mkQ 1 2 (by omega)))).num := by
    unfold RatQ.add RatQ.mul RatQ.mkQ
    simp [Int.mul_one]
    have := eps.den_pos
    omega
  have hkey : RatQ.lt
      (RatQ.mul s (RatQ.ofInt (4 * (r : Int))))
      (RatQ.mul (RatQ.add (RatQ.mkQ 8 3 (by omega)) (RatQ.mul eps (RatQ.mkQ 1 2 (by omega))))
        (RatQ.ofInt (3 * (r : Int) - 2))) := by
    unfold s eta RatQ.lt RatQ.mul RatQ.add RatQ.ofInt RatQ.mkQ
    simp [Int.mul_one, Int.one_mul]
    have hcore : (16 * eps.den + eps.num) * (3 * (r : Int)) <
        (16 * eps.den + 3 * eps.num) * (3 * (r : Int) - 2) := by
      have hl : (16 * eps.den + eps.num) * (3 * (r : Int)) =
          48 * (r : Int) * eps.den + 3 * (r : Int) * eps.num := by
        rw [Int.add_mul]
        have t1 : 16 * eps.den * (3 * (r : Int)) = 48 * (r : Int) * eps.den := by
          have : (48 : Int) = 16 * 3 := by decide
          rw [this]; ac_rfl
        have t2 : eps.num * (3 * (r : Int)) = 3 * (r : Int) * eps.num := Int.mul_comm _ _
        rw [t1, t2]
      have hr : (16 * eps.den + 3 * eps.num) * (3 * (r : Int) - 2) =
          48 * (r : Int) * eps.den - 32 * eps.den + 9 * (r : Int) * eps.num - 6 * eps.num := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
        have t1 : 16 * eps.den * (3 * (r : Int)) = 48 * (r : Int) * eps.den := by
          have : (48 : Int) = 16 * 3 := by decide
          rw [this]; ac_rfl
        have t2 : 3 * eps.num * (3 * (r : Int)) = 9 * (r : Int) * eps.num := by
          have : (9 : Int) = 3 * 3 := by decide
          rw [this]; ac_rfl
        rw [t1, t2]; omega
      rw [hl, hr]
      have h3r_sum : 3 * (r : Int) * eps.num + 6 * (r : Int) * eps.num = 9 * (r : Int) * eps.num := by
        rw [← Int.add_mul, ← Int.add_mul]; rfl
      omega
    have h8d : 0 < 8 * eps.den := by have := eps.den_pos; omega
    have hscaled : (16 * eps.den + eps.num) * (3 * (r : Int)) * (8 * eps.den) <
        (16 * eps.den + 3 * eps.num) * (3 * (r : Int) - 2) * (8 * eps.den) :=
      int_mul_lt_mul_right hcore h8d
    have hl_eq : (2 * (eps.den * 8) + eps.num) * (4 * (r : Int)) * (3 * (eps.den * 2)) =
        (16 * eps.den + eps.num) * (3 * (r : Int)) * (8 * eps.den) := by
      have hA : 2 * (eps.den * 8) + eps.num = 16 * eps.den + eps.num := by omega
      have h8 : (8 : Int) = 4 * 2 := by decide
      rw [hA, h8]; ac_rfl
    have hr_eq : (8 * (eps.den * 2) + eps.num * 3) * (3 * (r : Int) - 2) * (eps.den * 8) =
        (16 * eps.den + 3 * eps.num) * (3 * (r : Int) - 2) * (8 * eps.den) := by
      have hA : 8 * (eps.den * 2) + eps.num * 3 = 16 * eps.den + 3 * eps.num := by omega
      have hB : eps.den * 8 = 8 * eps.den := Int.mul_comm _ _
      rw [hA, hB]
    omega
  have hkey2 : RatQ.lt
      (RatQ.mul s (RatQ.ofInt (4 * (r : Int))))
      (RatQ.mul (RatQ.add (RatQ.mkQ 8 3 (by omega)) (RatQ.mul eps (RatQ.mkQ 1 2 (by omega)))) denom) :=
    RatQ.lt_of_lt_of_le hkey (RatQ.mul_le_mul_of_nonneg_left hdenom_ge (by omega))
  have hcancel : RatQ.eqv
      (RatQ.mul denom (RatQ.mul s (RatQ.div (RatQ.ofInt (4 * (r : Int))) denom hdenom_pos)))
      (RatQ.mul s (RatQ.ofInt (4 * (r : Int)))) := by
    simp only [RatQ.eqv, RatQ.mul, RatQ.div, RatQ.inv, RatQ.ofInt, Int.mul_one, Int.one_mul]
    ac_rfl
  have hcomm_rhs : RatQ.eqv
      (RatQ.mul (RatQ.add (RatQ.mkQ 8 3 (by omega)) (RatQ.mul eps (RatQ.mkQ 1 2 (by omega)))) denom)
      (RatQ.mul denom (RatQ.add (RatQ.mkQ 8 3 (by omega)) (RatQ.mul eps (RatQ.mkQ 1 2 (by omega))))) := by
    simp only [RatQ.eqv, RatQ.mul]
    ac_rfl
  have hmul_lt : RatQ.lt
      (RatQ.mul denom (RatQ.mul s (RatQ.div (RatQ.ofInt (4 * (r : Int))) denom hdenom_pos)))
      (RatQ.mul denom (RatQ.add (RatQ.mkQ 8 3 (by omega)) (RatQ.mul eps (RatQ.mkQ 1 2 (by omega))))) :=
    RatQ.lt_of_le_of_lt (RatQ.le_of_eqv hcancel)
      (RatQ.lt_of_lt_of_le hkey2 (RatQ.le_of_eqv hcomm_rhs))
  exact RatQ.lt_of_mul_lt_mul_pos_left hdenom_pos hmul_lt

/-- Constructive existence of valid parameters `(r, delta)` for any `eps ∈ (0, 1)`. -/
theorem thm_A1_exists_params (eps : RatQ)
    (heps_pos : RatQ.lt RatQ.zero eps) (_heps_lt1 : RatQ.lt eps RatQ.one) :
    ∃ (r : Nat) (delta : RatQ),
      8 ≤ r ∧
      RatQ.lt (RatQ.ofInt 38) (RatQ.mul (RatQ.ofInt (6 * (r : Int))) eps) ∧
      RatQ.lt RatQ.zero delta ∧
      RatQ.le (RatQ.mul (RatQ.ofInt (4 * (r : Int) * (r : Int))) delta) RatQ.one := by
  have heps_n_pos : 0 < eps.num := (RatQ.pos_iff_num_pos eps).mp heps_pos
  let r : Nat := 8 + 7 * eps.den.natAbs
  have hr8 : 8 ≤ r := by omega
  have hr_pos : 0 < (r : Int) := by omega
  have h4r2_pos : 0 < 4 * (r : Int) * (r : Int) :=
    Int.mul_pos (Int.mul_pos (by omega) hr_pos) hr_pos
  let delta : RatQ := RatQ.mkQ 1 (4 * (r : Int) * (r : Int)) h4r2_pos
  refine ⟨r, delta, hr8, ?_, ?_, ?_⟩
  · unfold RatQ.lt RatQ.mul RatQ.ofInt
    simp [Int.mul_one, Int.one_mul]
    have hden_eq : (eps.den.natAbs : Int) = eps.den := by
      have := eps.den_pos; omega
    have hr_ge : 7 * eps.den ≤ (r : Int) := by omega
    have h6r : 42 * eps.den ≤ 6 * (r : Int) := by omega
    have h1 : 42 * eps.den ≤ 6 * (r : Int) * eps.num := by
      have hB : 6 * (r : Int) * 1 ≤ 6 * (r : Int) * eps.num :=
        int_mul_le_mul_left (by omega) (by omega)
      omega
    have := eps.den_pos
    omega
  · simp only [RatQ.lt, RatQ.zero, RatQ.ofInt, delta, RatQ.mkQ, Int.zero_mul, Int.mul_one]
    omega
  · simp only [RatQ.le, RatQ.mul, RatQ.one, RatQ.ofInt, delta, RatQ.mkQ, Int.mul_one, Int.one_mul]
    omega

/-- Explicit interface for Iwaniec's lower-bound sieve on `A1 ⊆ A0`. -/
structure IwaniecLowerSieveHyp where
  card_A0 : RatQ
  card_A1 : RatQ
  M_main : RatQ
  E_sieve : RatQ
  E_trunc : RatQ
  card_A0_pos : RatQ.lt RatQ.zero card_A0
  A1_sub_A0 : RatQ.le card_A1 card_A0
  sieve_lower : RatQ.le (RatQ.sub (RatQ.sub M_main E_sieve) E_trunc) card_A1

/-- Explicit interface for Burgess's character sum bound on `A1`. -/
structure BurgessCharSumHyp where
  abs_S_A0 : RatQ
  abs_S_A1 : RatQ
  E_Burg : RatQ
  burgess_bound : RatQ.le abs_S_A1 E_Burg

/-- Explicit interface for Parseval orthogonality on `k`-factor counts `N_k`. -/
structure ParsevalOrthogonalityHyp where
  p : RatQ
  N_k : RatQ
  card_A0 : RatQ
  card_A0_pow_k : RatQ
  card_A0_pow_km2 : RatQ
  saving_pow_km2 : RatQ   -- (1 - c_eps)^(k - 2)
  E_parseval : RatQ       -- L^2 Parseval bound ∑_{χ ≠ χ0} |S(χ; A0)|^2
  err_k : RatQ            -- |∑_{χ ≠ χ0} χ̄(r0) S(χ; A0)^k|
  p_pos : RatQ.lt RatQ.zero p
  orthogonality : RatQ.le (RatQ.sub card_A0_pow_k err_k) (RatQ.mul p N_k)
  err_bound : RatQ.le err_k (RatQ.mul (RatQ.mul saving_pow_km2 card_A0_pow_km2) E_parseval)
  pow_split : RatQ.eqv card_A0_pow_k (RatQ.mul card_A0_pow_km2 (RatQ.mul card_A0 card_A0))
  pow_km2_pos : RatQ.lt RatQ.zero card_A0_pow_km2

/--
  Skeleton 1 (Part B): Triangle inequality stitching of truncation error,
  Iwaniec lower-bound sieve remainder, and Burgess error into
  `|S(χ; A0)| ≤ (1 - c_eps) * |A0|`.
-/
theorem thm_A1_char_sum_compression
    (hI : IwaniecLowerSieveHyp) (hB : BurgessCharSumHyp) (c_eps : RatQ)
    (htri : RatQ.le hB.abs_S_A0
      (RatQ.add (RatQ.sub hI.card_A0 hI.card_A1) hB.abs_S_A1))
    (hmargin : RatQ.le (RatQ.mul c_eps hI.card_A0)
      (RatQ.sub (RatQ.sub (RatQ.sub hI.M_main hI.E_sieve) hI.E_trunc) hB.E_Burg)) :
    RatQ.le hB.abs_S_A0 (RatQ.mul (RatQ.sub RatQ.one c_eps) hI.card_A0) := by
  have h1 : RatQ.le (RatQ.sub hI.card_A0 hI.card_A1)
      (RatQ.sub hI.card_A0 (RatQ.sub (RatQ.sub hI.M_main hI.E_sieve) hI.E_trunc)) :=
    RatQ.sub_le_sub (RatQ.le_refl hI.card_A0) hI.sieve_lower
  have h2 : RatQ.le hB.abs_S_A0
      (RatQ.add (RatQ.sub hI.card_A0 (RatQ.sub (RatQ.sub hI.M_main hI.E_sieve) hI.E_trunc)) hB.E_Burg) :=
    RatQ.le_trans htri (RatQ.add_le_add h1 hB.burgess_bound)
  have h3 : RatQ.le
      (RatQ.add (RatQ.sub hI.card_A0 (RatQ.sub (RatQ.sub hI.M_main hI.E_sieve) hI.E_trunc)) hB.E_Burg)
      (RatQ.sub hI.card_A0 (RatQ.sub (RatQ.sub (RatQ.sub hI.M_main hI.E_sieve) hI.E_trunc) hB.E_Burg)) := by
    let X := RatQ.sub (RatQ.sub hI.M_main hI.E_sieve) hI.E_trunc
    show RatQ.le (RatQ.add (RatQ.sub hI.card_A0 X) hB.E_Burg)
      (RatQ.sub hI.card_A0 (RatQ.sub X hB.E_Burg))
    unfold RatQ.le RatQ.add RatQ.sub
    have hl : ((hI.card_A0.num * X.den - X.num * hI.card_A0.den) * hB.E_Burg.den +
        hB.E_Burg.num * (hI.card_A0.den * X.den)) * (hI.card_A0.den * (X.den * hB.E_Burg.den)) =
        (hI.card_A0.num * (X.den * hB.E_Burg.den) -
        (X.num * hB.E_Burg.den - hB.E_Burg.num * X.den) * hI.card_A0.den) *
        (hI.card_A0.den * X.den * hB.E_Burg.den) := by
      have hden : hI.card_A0.den * (X.den * hB.E_Burg.den) = hI.card_A0.den * X.den * hB.E_Burg.den :=
        (Int.mul_assoc _ _ _).symm
      rw [hden]
      have hnum : (hI.card_A0.num * X.den - X.num * hI.card_A0.den) * hB.E_Burg.den +
          hB.E_Burg.num * (hI.card_A0.den * X.den) =
          hI.card_A0.num * (X.den * hB.E_Burg.den) -
          (X.num * hB.E_Burg.den - hB.E_Burg.num * X.den) * hI.card_A0.den := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc hI.card_A0.num X.den hB.E_Burg.den,
            Int.mul_assoc X.num hI.card_A0.den hB.E_Burg.den, Int.mul_comm hI.card_A0.den hB.E_Burg.den,
            ← Int.mul_assoc X.num hB.E_Burg.den hI.card_A0.den,
            Int.mul_comm hI.card_A0.den X.den, ← Int.mul_assoc hB.E_Burg.num X.den hI.card_A0.den]
        omega
      rw [hnum]
    rw [hl]; exact Int.le_refl _
  have h4 : RatQ.le
      (RatQ.sub hI.card_A0 (RatQ.sub (RatQ.sub (RatQ.sub hI.M_main hI.E_sieve) hI.E_trunc) hB.E_Burg))
      (RatQ.sub hI.card_A0 (RatQ.mul c_eps hI.card_A0)) :=
    RatQ.sub_le_sub (RatQ.le_refl hI.card_A0) hmargin
  have h5 : RatQ.le
      (RatQ.sub hI.card_A0 (RatQ.mul c_eps hI.card_A0))
      (RatQ.mul (RatQ.sub RatQ.one c_eps) hI.card_A0) := by
    unfold RatQ.le RatQ.sub RatQ.mul RatQ.one RatQ.ofInt
    simp [Int.mul_one, Int.one_mul]
    have h1 : (hI.card_A0.num * (c_eps.den * hI.card_A0.den) -
        c_eps.num * hI.card_A0.num * hI.card_A0.den) * (c_eps.den * hI.card_A0.den) =
        (c_eps.den - c_eps.num) * hI.card_A0.num * (hI.card_A0.den * (c_eps.den * hI.card_A0.den)) := by
      rw [Int.sub_mul c_eps.den c_eps.num hI.card_A0.num,
          Int.sub_mul (c_eps.den * hI.card_A0.num) (c_eps.num * hI.card_A0.num)]
      rw [Int.sub_mul]
      have t1 : hI.card_A0.num * (c_eps.den * hI.card_A0.den) * (c_eps.den * hI.card_A0.den) =
          c_eps.den * hI.card_A0.num * (hI.card_A0.den * (c_eps.den * hI.card_A0.den)) := by
        rw [← Int.mul_assoc hI.card_A0.num c_eps.den hI.card_A0.den,
            Int.mul_comm hI.card_A0.num c_eps.den, Int.mul_assoc (c_eps.den * hI.card_A0.num)]
      have t2 : c_eps.num * hI.card_A0.num * hI.card_A0.den * (c_eps.den * hI.card_A0.den) =
          c_eps.num * hI.card_A0.num * (hI.card_A0.den * (c_eps.den * hI.card_A0.den)) :=
        Int.mul_assoc _ _ _
      rw [t1, t2]
    rw [h1]; exact Int.le_refl _
  exact RatQ.le_trans h2 (RatQ.le_trans h3 (RatQ.le_trans h4 h5))

/--
  Skeleton 1 (Part C): Parseval orthogonality closure `N_k > 0` contradicting `N_k = 0`.
-/
theorem thm_A1_parseval_contradiction
    (hP : ParsevalOrthogonalityHyp)
    (hdom : RatQ.lt (RatQ.mul hP.saving_pow_km2 hP.E_parseval) (RatQ.mul hP.card_A0 hP.card_A0))
    (hzero : RatQ.eqv hP.N_k RatQ.zero) : False := by
  have hkm2_pos : 0 < hP.card_A0_pow_km2.num := (RatQ.pos_iff_num_pos _).mp hP.pow_km2_pos
  have h1 : RatQ.lt
      (RatQ.mul hP.card_A0_pow_km2 (RatQ.mul hP.saving_pow_km2 hP.E_parseval))
      (RatQ.mul hP.card_A0_pow_km2 (RatQ.mul hP.card_A0 hP.card_A0)) :=
    RatQ.mul_lt_mul_of_pos_left hdom hkm2_pos
  have hreassoc : RatQ.eqv
      (RatQ.mul (RatQ.mul hP.saving_pow_km2 hP.card_A0_pow_km2) hP.E_parseval)
      (RatQ.mul hP.card_A0_pow_km2 (RatQ.mul hP.saving_pow_km2 hP.E_parseval)) := by
    simp only [RatQ.eqv, RatQ.mul]
    ac_rfl
  have herr_lt_main : RatQ.lt hP.err_k hP.card_A0_pow_k :=
    RatQ.lt_of_le_of_lt (RatQ.le_trans hP.err_bound (RatQ.le_of_eqv hreassoc))
      (RatQ.lt_of_lt_of_le h1 (RatQ.le_of_eqv (RatQ.eqv_symm hP.pow_split)))
  have hpNk_pos : RatQ.lt RatQ.zero (RatQ.mul hP.p hP.N_k) := by
    have hsub_pos : RatQ.lt RatQ.zero (RatQ.sub hP.card_A0_pow_k hP.err_k) := by
      unfold RatQ.lt RatQ.zero RatQ.ofInt RatQ.sub at *
      simp [Int.zero_mul, Int.mul_one] at *
      omega
    exact RatQ.lt_of_lt_of_le hsub_pos hP.orthogonality
  have hpNk_zero : RatQ.eqv (RatQ.mul hP.p hP.N_k) RatQ.zero := by
    unfold RatQ.eqv RatQ.mul RatQ.zero RatQ.ofInt at *
    simp [Int.zero_mul, Int.mul_one] at *
    rw [hzero, Int.mul_zero]
  exact RatQ.not_lt_of_le (RatQ.le_of_eqv hpNk_zero) hpNk_pos

end Skeleton1

-- ============================================================================
-- PART 2: SKELETON 2 — Dual-Layer Upper-Bound Sieve (1 + e^(1/3) ≈ 2.3956)
-- ============================================================================
namespace Skeleton2

/-- Explicit interface for the upper-bound sieve sign reduction. -/
structure UpperBoundSieveHyp where
  abs_S_A0' : RatQ      -- |∑_{n ∈ A0'} χ(n)|
  abs_S_w : RatQ        -- |∑_n w^+(n) χ(n)|
  sum_E_plus : RatQ     -- ∑_n E^+(n) where E^+(n) = w^+(n) - 1_{A0'}(n) ≥ 0
  M_plus : RatQ         -- M^+(p) = ∑_n w^+(n)
  card_A0' : RatQ       -- |A0'| = ∑_n 1_{A0'}(n)
  E_Burg : RatQ
  triangle_nonneg : RatQ.le abs_S_A0' (RatQ.add abs_S_w sum_E_plus)
  sum_E_identity : RatQ.eqv sum_E_plus (RatQ.sub M_plus card_A0')
  burgess_bound : RatQ.le abs_S_w E_Burg

/--
  Skeleton 2 (Part A): Exact sign direction from `E^+(n) ≥ 0` to
  `|S_{A0'}(χ)| ≤ M^+(p) - |A0'| + E_Burg`.
-/
theorem thm_dual_sieve_sign_bound (h : UpperBoundSieveHyp) :
    RatQ.le h.abs_S_A0' (RatQ.add (RatQ.sub h.M_plus h.card_A0') h.E_Burg) := by
  have h1 : RatQ.le h.abs_S_A0' (RatQ.add h.E_Burg (RatQ.sub h.M_plus h.card_A0')) :=
    RatQ.le_trans h.triangle_nonneg (RatQ.add_le_add h.burgess_bound (RatQ.le_of_eqv h.sum_E_identity))
  have hcomm : RatQ.le (RatQ.add h.E_Burg (RatQ.sub h.M_plus h.card_A0'))
      (RatQ.add (RatQ.sub h.M_plus h.card_A0') h.E_Burg) := by
    simp only [RatQ.le, RatQ.add]
    have h1 : (h.E_Burg.num * (RatQ.sub h.M_plus h.card_A0').den +
        (RatQ.sub h.M_plus h.card_A0').num * h.E_Burg.den) *
        ((RatQ.sub h.M_plus h.card_A0').den * h.E_Burg.den) =
        ((RatQ.sub h.M_plus h.card_A0').num * h.E_Burg.den +
        h.E_Burg.num * (RatQ.sub h.M_plus h.card_A0').den) *
        (h.E_Burg.den * (RatQ.sub h.M_plus h.card_A0').den) := by
      rw [Int.add_comm (h.E_Burg.num * _), Int.mul_comm ((RatQ.sub h.M_plus h.card_A0').den) h.E_Burg.den]
    rw [h1]; exact Int.le_refl _
  exact RatQ.le_trans h1 hcomm

/--
  Non-trivial saving criterion:
  `M^+(p) - |A0'| + E_Burg < |A0'| ↔ M^+(p) + E_Burg < 2 * |A0'|`.
-/
theorem thm_dual_sieve_non_trivial_iff (M_plus card_A0' E_Burg : RatQ) :
    RatQ.lt (RatQ.add (RatQ.sub M_plus card_A0') E_Burg) card_A0' ↔
    RatQ.lt (RatQ.add M_plus E_Burg) (RatQ.mul (RatQ.ofInt 2) card_A0') := by
  simp only [RatQ.lt, RatQ.add, RatQ.sub, RatQ.mul, RatQ.ofInt, Int.one_mul]
  have h1 : ((M_plus.num * card_A0'.den - card_A0'.num * M_plus.den) * E_Burg.den +
      E_Burg.num * (M_plus.den * card_A0'.den)) * card_A0'.den =
      (M_plus.num * E_Burg.den + E_Burg.num * M_plus.den) * card_A0'.den * card_A0'.den -
      card_A0'.num * (M_plus.den * E_Burg.den) * card_A0'.den := by
    rw [Int.add_mul, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul]
    have t1 : M_plus.num * card_A0'.den * E_Burg.den * card_A0'.den =
        M_plus.num * E_Burg.den * card_A0'.den * card_A0'.den := by ac_rfl
    have t2 : E_Burg.num * (M_plus.den * card_A0'.den) * card_A0'.den =
        E_Burg.num * M_plus.den * card_A0'.den * card_A0'.den := by ac_rfl
    have t3 : card_A0'.num * M_plus.den * E_Burg.den * card_A0'.den =
        card_A0'.num * (M_plus.den * E_Burg.den) * card_A0'.den := by ac_rfl
    rw [t1, t2, t3]; omega
  have h2 : card_A0'.num * (M_plus.den * card_A0'.den * E_Burg.den) =
      card_A0'.num * (M_plus.den * E_Burg.den) * card_A0'.den := by
    rw [Int.mul_assoc M_plus.den card_A0'.den E_Burg.den, Int.mul_comm card_A0'.den E_Burg.den,
        ← Int.mul_assoc M_plus.den E_Burg.den card_A0'.den,
        ← Int.mul_assoc card_A0'.num (M_plus.den * E_Burg.den) card_A0'.den]
  have h3 : (M_plus.num * E_Burg.den + E_Burg.num * M_plus.den) * card_A0'.den * card_A0'.den <
      2 * card_A0'.num * (M_plus.den * E_Burg.den) * card_A0'.den ↔
      (M_plus.num * E_Burg.den + E_Burg.num * M_plus.den) * card_A0'.den <
      2 * card_A0'.num * (M_plus.den * E_Burg.den) := by
    constructor
    · intro hlt; exact int_lt_of_mul_lt_mul_right card_A0'.den_pos hlt
    · intro hlt; exact int_mul_lt_mul_right hlt card_A0'.den_pos
  have h4 : 2 * card_A0'.num * (M_plus.den * E_Burg.den) * card_A0'.den =
      card_A0'.num * (M_plus.den * E_Burg.den) * card_A0'.den +
      card_A0'.num * (M_plus.den * E_Burg.den) * card_A0'.den := by
    have : 2 * card_A0'.num = card_A0'.num + card_A0'.num := by omega
    rw [this, Int.add_mul, Int.add_mul]
  constructor
  · intro hlt
    have : (M_plus.num * E_Burg.den + E_Burg.num * M_plus.den) * card_A0'.den * card_A0'.den <
        2 * card_A0'.num * (M_plus.den * E_Burg.den) * card_A0'.den := by omega
    exact h3.mp this
  · intro hlt
    have := h3.mpr hlt
    omega

/--
  Explicit interface for the odd-primorial collision (`2 ∤ u`):
  * `V(P) = 2 * V(z)` (excluding `q = 2` from the Mertens product)
  * `∑_{j ≥ 0} 2^{-j} = 2` (2-adic decomposition of numbers coprime to odd `P`)
  * Linear sieve `F(3A/4) = 8 e^γ / (3A)` (valid for `0 < 3A/4 ≤ 3`, i.e. `A ≤ 4`)
  * Buchstab `ω(A) = (1 + L) / A` with `L = log(A - 1)` (valid for `2 ≤ A ≤ 3`)
-/
structure OddPrimorialCollisionHyp where
  X : RatQ
  Vz : RatQ
  VP : RatQ
  eGamma : RatQ
  A : RatQ
  L : RatQ         -- represents log(A - 1)
  S2 : RatQ        -- represents ∑_{j=0}^J 2^{-j} (= 2 in the asymptotic limit)
  X_pos : RatQ.lt RatQ.zero X
  Vz_pos : RatQ.lt RatQ.zero Vz
  eGamma_pos : RatQ.lt RatQ.zero eGamma
  A_gt2 : RatQ.lt (RatQ.ofInt 2) A
  A_le3 : RatQ.le A (RatQ.ofInt 3)
  VP_eq_2Vz : RatQ.eqv VP (RatQ.mul (RatQ.ofInt 2) Vz)

/--
  Skeleton 2 (Part B): Exact cancellation of `V(P) = 2 V(z)` and `∑_{j≥0} 2^{-j} = 2`.
  In the asymptotic limit `S2 = 2`, the collision
    `X * V(P) * (8 e^γ / (3A)) < 2 * (S2 * X * V(z) * (e^γ * (1 + L) / A))`
  simplifies with ZERO missing factors of 2 to the exact equivalence `L > 1/3`.
-/
theorem thm_dual_sieve_exact_collision (h : OddPrimorialCollisionHyp)
    (hS2 : RatQ.eqv h.S2 (RatQ.ofInt 2)) :
    let hA_pos : 0 < h.A.num := by
      have h02 : RatQ.lt RatQ.zero (RatQ.ofInt 2) := by
        unfold RatQ.lt RatQ.zero RatQ.ofInt; simp
      exact (RatQ.pos_iff_num_pos h.A).mp (RatQ.lt_trans h02 h.A_gt2)
    let M_plus := RatQ.mul (RatQ.mul h.X h.VP)
                    (RatQ.div (RatQ.mul (RatQ.mkQ 8 3 (by omega)) h.eGamma) h.A hA_pos)
    let card_A0' := RatQ.mul (RatQ.mul h.S2 (RatQ.mul h.X h.Vz))
                    (RatQ.div (RatQ.mul h.eGamma (RatQ.add RatQ.one h.L)) h.A hA_pos)
    RatQ.lt M_plus (RatQ.mul (RatQ.ofInt 2) card_A0') ↔
    RatQ.lt (RatQ.mkQ 1 3 (by omega)) h.L := by
  intro hA_pos M_plus card_A0'
  let K := RatQ.mul (RatQ.ofInt 2)
             (RatQ.mul h.X (RatQ.mul h.Vz (RatQ.div h.eGamma h.A hA_pos)))
  have hK_pos : 0 < K.num := by
    have hX := (RatQ.pos_iff_num_pos h.X).mp h.X_pos
    have hVz := (RatQ.pos_iff_num_pos h.Vz).mp h.Vz_pos
    have heG := (RatQ.pos_iff_num_pos h.eGamma).mp h.eGamma_pos
    simp only [K, RatQ.mul, RatQ.ofInt, RatQ.div, RatQ.inv]
    exact Int.mul_pos (by decide)
      (Int.mul_pos hX (Int.mul_pos hVz (Int.mul_pos heG h.A.den_pos)))
  have hM_eq : RatQ.eqv M_plus (RatQ.mul K (RatQ.mkQ 8 3 (by omega))) := by
    have hVP' : h.VP.num * h.Vz.den = 2 * h.Vz.num * h.VP.den := by
      have := h.VP_eq_2Vz
      unfold RatQ.eqv RatQ.mul RatQ.ofInt at this
      simp [Int.one_mul] at this
      exact this
    simp only [RatQ.eqv, M_plus, K, RatQ.mul, RatQ.div, RatQ.inv, RatQ.ofInt, RatQ.mkQ, Int.one_mul]
    have hL : h.X.num * h.VP.num * (8 * h.eGamma.num * h.A.den) *
        (h.X.den * (h.Vz.den * (h.eGamma.den * h.A.num)) * 3) =
        (h.VP.num * h.Vz.den) *
        (h.X.num * (8 * h.eGamma.num * h.A.den) * (h.X.den * (h.eGamma.den * h.A.num) * 3)) := by ac_rfl
    have hR : 2 * (h.X.num * (h.Vz.num * (h.eGamma.num * h.A.den))) * 8 *
        (h.X.den * h.VP.den * (3 * h.eGamma.den * h.A.num)) =
        (2 * h.Vz.num * h.VP.den) *
        (h.X.num * (8 * h.eGamma.num * h.A.den) * (h.X.den * (h.eGamma.den * h.A.num) * 3)) := by ac_rfl
    rw [hL, hR, hVP']
  have hR_eq : RatQ.eqv (RatQ.mul (RatQ.ofInt 2) card_A0')
      (RatQ.mul K (RatQ.mul (RatQ.ofInt 2) (RatQ.add RatQ.one h.L))) := by
    have hS2' : h.S2.num = 2 * h.S2.den := by
      have := hS2
      unfold RatQ.eqv RatQ.ofInt at this
      simp [Int.mul_one] at this
      exact this
    simp only [RatQ.eqv, card_A0', K, RatQ.mul, RatQ.div, RatQ.inv, RatQ.add, RatQ.one, RatQ.ofInt, Int.one_mul, Int.mul_one]
    rw [hS2']; ac_rfl
  constructor
  · intro hlt
    have hKlt : RatQ.lt (RatQ.mul K (RatQ.mkQ 8 3 (by omega)))
        (RatQ.mul K (RatQ.mul (RatQ.ofInt 2) (RatQ.add RatQ.one h.L))) :=
      RatQ.lt_of_le_of_lt (RatQ.le_of_eqv (RatQ.eqv_symm hM_eq))
        (RatQ.lt_of_lt_of_le hlt (RatQ.le_of_eqv hR_eq))
    have hcore : RatQ.lt (RatQ.mkQ 8 3 (by omega))
        (RatQ.mul (RatQ.ofInt 2) (RatQ.add RatQ.one h.L)) :=
      RatQ.lt_of_mul_lt_mul_pos_left hK_pos hKlt
    simp only [RatQ.lt, RatQ.mkQ, RatQ.mul, RatQ.add, RatQ.one, RatQ.ofInt, Int.one_mul, Int.mul_one] at hcore ⊢
    omega
  · intro hL
    have hcore : RatQ.lt (RatQ.mkQ 8 3 (by omega))
        (RatQ.mul (RatQ.ofInt 2) (RatQ.add RatQ.one h.L)) := by
      simp only [RatQ.lt, RatQ.mkQ, RatQ.mul, RatQ.add, RatQ.one, RatQ.ofInt, Int.one_mul, Int.mul_one] at hL ⊢
      omega
    have hKlt := RatQ.mul_lt_mul_of_pos_left hcore hK_pos
    exact RatQ.lt_of_le_of_lt (RatQ.le_of_eqv hM_eq)
      (RatQ.lt_of_lt_of_le hKlt (RatQ.le_of_eqv (RatQ.eqv_symm hR_eq)))

/--
  AUDIT FINDING 2 (finite 2-adic truncation):
  When `S2 = 2 - delta2`, the collision requires `(2 - delta2) * L > 2/3 + delta2`.
-/
theorem thm_dual_sieve_finite_truncation (L delta2 : RatQ)
    (hmargin : RatQ.lt (RatQ.add (RatQ.mkQ 2 3 (by omega)) delta2)
      (RatQ.mul (RatQ.sub (RatQ.ofInt 2) delta2) L)) :
    RatQ.lt (RatQ.mkQ 8 3 (by omega))
      (RatQ.mul (RatQ.sub (RatQ.ofInt 2) delta2) (RatQ.add RatQ.one L)) := by
  simp only [RatQ.lt, RatQ.mkQ, RatQ.mul, RatQ.sub, RatQ.add, RatQ.one, RatQ.ofInt, Int.one_mul, Int.mul_one] at hmargin ⊢
  have h1 : (2 * delta2.den - delta2.num) * (L.den + L.num) * 3 =
      6 * (delta2.den * L.den) - 3 * (delta2.num * L.den) + (2 * delta2.den - delta2.num) * L.num * 3 := by
    rw [Int.mul_add, Int.add_mul, Int.sub_mul, Int.sub_mul]
    have t1 : 2 * delta2.den * L.den * 3 = 6 * (delta2.den * L.den) := by
      have : (6 : Int) = 2 * 3 := by decide
      rw [this]; ac_rfl
    have t2 : delta2.num * L.den * 3 = 3 * (delta2.num * L.den) := by ac_rfl
    rw [t1, t2]
  have h2 : (2 * delta2.den + delta2.num * 3) * (delta2.den * L.den) =
      2 * delta2.den * (delta2.den * L.den) + 3 * delta2.num * (delta2.den * L.den) := by
    rw [Int.add_mul]; congr 1; ac_rfl
  have h3 : 8 * (delta2.den * L.den) = 2 * (delta2.den * L.den) + 6 * (delta2.den * L.den) := by omega
  have h4 : (2 * delta2.den + delta2.num * 3) * L.den =
      2 * (delta2.den * L.den) + 3 * (delta2.num * L.den) := by
    rw [Int.add_mul]
    have t1 : 2 * delta2.den * L.den = 2 * (delta2.den * L.den) := by ac_rfl
    have t2 : delta2.num * 3 * L.den = 3 * (delta2.num * L.den) := by ac_rfl
    rw [t1, t2]
  have h5 : (2 * delta2.den - delta2.num) * L.num * (3 * delta2.den) =
      (2 * delta2.den - delta2.num) * L.num * 3 * delta2.den := by ac_rfl
  have h6 : (2 * delta2.den + delta2.num * 3) * (delta2.den * L.den) =
      ((2 * delta2.den + delta2.num * 3) * L.den) * delta2.den := by ac_rfl
  rw [h6, h5] at hmargin
  have hmargin' : (2 * delta2.den + delta2.num * 3) * L.den < (2 * delta2.den - delta2.num) * L.num * 3 :=
    int_lt_of_mul_lt_mul_right delta2.den_pos hmargin
  rw [h1]; rw [h4] at hmargin'; omega

end Skeleton2

-- ============================================================================
-- PART 3: SKELETON 3 — Theorem A2 (Siegel Zero + Large Sieve + 4-Shift P1/P2)
-- ============================================================================
namespace Skeleton3

/-- Explicit interface for Landau–Page PNT in arithmetic progressions. -/
structure LandauPageHyp where
  p : Int
  pi_Q_p_a : RatQ
  li_Q : RatQ
  li_Q_beta1 : RatQ
  chi1_a : Int          -- Legendre symbol χ1(a) ∈ {-1, 0, 1}
  E_LP : RatQ
  p_ge2 : 2 ≤ p
  li_beta1_nonneg : RatQ.le RatQ.zero li_Q_beta1
  pnt_lower :
    let phi_p := RatQ.ofInt (p - 1)
    have hphi : 0 < phi_p.num := by simp only [phi_p, RatQ.ofInt]; omega
    RatQ.le
      (RatQ.sub
        (RatQ.sub (RatQ.div li_Q phi_p hphi)
          (RatQ.mul (RatQ.ofInt chi1_a) (RatQ.div li_Q_beta1 phi_p hphi)))
        E_LP)
      pi_Q_p_a

/--
  Skeleton 3 (Part A): Siegel zero immunity.
  When `χ1(a) = -1`, `-(χ1(a)/(p-1)) * li(Q^β1) ≥ 0`, hence
  `π(Q; p, a) ≥ li(Q)/(p-1) - E_LP`.
-/
theorem thm_A2_siegel_zero_immunity (h : LandauPageHyp) (hchi : h.chi1_a = -1) :
    let phi_p := RatQ.ofInt (h.p - 1)
    have hphi : 0 < phi_p.num := by simp only [phi_p, RatQ.ofInt]; have := h.p_ge2; omega
    RatQ.le RatQ.zero (RatQ.neg (RatQ.mul (RatQ.ofInt h.chi1_a) (RatQ.div h.li_Q_beta1 phi_p hphi))) ∧
    RatQ.le (RatQ.sub (RatQ.div h.li_Q phi_p hphi) h.E_LP) h.pi_Q_p_a := by
  intro phi_p hphi
  have hli_nonneg : 0 ≤ h.li_Q_beta1.num := (RatQ.nonneg_iff_num_nonneg _).mp h.li_beta1_nonneg
  have hp1_pos : 0 < h.p - 1 := by have := h.p_ge2; omega
  have hterm_nonneg : RatQ.le RatQ.zero
      (RatQ.neg (RatQ.mul (RatQ.ofInt h.chi1_a) (RatQ.div h.li_Q_beta1 phi_p hphi))) := by
    rw [hchi]
    simp only [RatQ.le, RatQ.zero, RatQ.neg, RatQ.mul, RatQ.div, RatQ.inv, RatQ.ofInt, phi_p, Int.zero_mul, Int.mul_one, Int.one_mul]
    omega
  refine ⟨hterm_nonneg, ?_⟩
  have hdrop : RatQ.le
      (RatQ.div h.li_Q phi_p hphi)
      (RatQ.sub (RatQ.div h.li_Q phi_p hphi)
        (RatQ.mul (RatQ.ofInt h.chi1_a) (RatQ.div h.li_Q_beta1 phi_p hphi))) := by
    rw [hchi]
    simp only [RatQ.le, RatQ.sub, RatQ.mul, RatQ.div, RatQ.inv, RatQ.ofInt, phi_p, Int.mul_one, Int.one_mul]
    have hnonneg : 0 ≤ h.li_Q_beta1.num * (h.li_Q.den * (h.p - 1)) :=
      Int.mul_nonneg hli_nonneg (Int.mul_nonneg (by have := h.li_Q.den_pos; omega) (by omega))
    have hmul : h.li_Q.num * (h.li_Q_beta1.den * (h.p - 1)) * (h.li_Q.den * (h.p - 1)) =
        h.li_Q.num * (h.li_Q.den * (h.p - 1) * (h.li_Q_beta1.den * (h.p - 1))) := by ac_rfl
    have hprod : 0 ≤ h.li_Q_beta1.num * (h.li_Q.den * (h.p - 1)) * (h.li_Q.den * (h.p - 1)) :=
      Int.mul_nonneg hnonneg (Int.mul_nonneg (by have := h.li_Q.den_pos; omega) (by omega))
    rw [Int.sub_mul]
    have hneg : (-1) * h.li_Q_beta1.num * (h.li_Q.den * (h.p - 1)) * (h.li_Q.den * (h.p - 1)) =
        -(h.li_Q_beta1.num * (h.li_Q.den * (h.p - 1)) * (h.li_Q.den * (h.p - 1))) := by
      rw [Int.neg_mul, Int.one_mul, Int.neg_mul, Int.neg_mul]
    rw [hmul, hneg]; omega
  exact RatQ.le_trans (RatQ.sub_le_sub hdrop (RatQ.le_refl h.E_LP)) h.pnt_lower

/-- Explicit interface for Montgomery's large sieve inequality. -/
structure MontgomeryLargeSieveHyp where
  card_S : RatQ
  N : RatQ
  S_N : RatQ       -- represents N^(1/2)
  Q : RatQ         -- represents ⌊N^(1/2)⌋
  L_N : RatQ       -- represents log N
  L_denom : RatQ   -- sifting denominator L
  N_pos : RatQ.lt RatQ.zero N
  SN_pos : RatQ.lt RatQ.zero S_N
  Q_pos : RatQ.lt RatQ.zero Q
  LN_pos : RatQ.lt RatQ.zero L_N
  SN_sq : RatQ.eqv (RatQ.mul S_N S_N) N
  Q_le_SN : RatQ.le Q S_N
  L_lower :
    let hLN : 0 < (RatQ.mul (RatQ.mkQ 1 2 (by omega)) L_N).num := by
      have := (RatQ.pos_iff_num_pos L_N).mp LN_pos
      unfold RatQ.mul RatQ.mkQ; simp [Int.one_mul]; exact this
    RatQ.le (RatQ.mul (RatQ.mkQ 1 4 (by omega))
              (RatQ.div Q (RatQ.mul (RatQ.mkQ 1 2 (by omega)) L_N) hLN)) L_denom
  large_sieve :
    have hLpos : 0 < L_denom.num := by
      have hQ := (RatQ.pos_iff_num_pos Q).mp Q_pos
      have hLN := (RatQ.pos_iff_num_pos L_N).mp LN_pos
      have h0 : RatQ.lt RatQ.zero (RatQ.mul (RatQ.mkQ 1 4 (by omega))
          (RatQ.div Q (RatQ.mul (RatQ.mkQ 1 2 (by omega)) L_N) (by
            unfold RatQ.mul RatQ.mkQ; simp [Int.one_mul]; exact hLN))) := by
        unfold RatQ.lt RatQ.zero RatQ.ofInt RatQ.mul RatQ.div RatQ.inv RatQ.mkQ
        simp [Int.zero_mul, Int.one_mul, Int.mul_one]
        exact Int.mul_pos hQ (Int.mul_pos (by omega) L_N.den_pos)
      exact (RatQ.pos_iff_num_pos _).mp (RatQ.lt_of_lt_of_le h0 L_lower)
    RatQ.le card_S (RatQ.div (RatQ.add N (RatQ.mul Q Q)) L_denom hLpos)

/--
  Skeleton 3 (Part B): Montgomery large sieve constant verification.
  AUDIT FINDING 3: Because `Q = ⌊N^(1/2)⌋`, the bound `|S| ≤ 5 N^(1/2) log N`
  requires `5 * Q ≥ 4 * N^(1/2)` (which holds for ALL `N ≥ 16`, failing at `N ∈ {2,3,7,8,15}`).
-/
theorem thm_A2_large_sieve_const (h : MontgomeryLargeSieveHyp)
    (hfloor : RatQ.le (RatQ.mul (RatQ.ofInt 4) h.S_N) (RatQ.mul (RatQ.ofInt 5) h.Q)) :
    RatQ.le h.card_S (RatQ.mul (RatQ.ofInt 5) (RatQ.mul h.S_N h.L_N)) := by
  have hQ_pos := (RatQ.pos_iff_num_pos h.Q).mp h.Q_pos
  have hSN_pos := (RatQ.pos_iff_num_pos h.S_N).mp h.SN_pos
  have hLN_pos := (RatQ.pos_iff_num_pos h.L_N).mp h.LN_pos
  have hQ2_le_N : RatQ.le (RatQ.mul h.Q h.Q) h.N :=
    RatQ.le_trans
      (RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left h.Q_le_SN (by omega))
        (RatQ.mul_le_mul_of_nonneg_right h.Q_le_SN (by omega)))
      (RatQ.le_of_eqv h.SN_sq)
  have hnum_le : RatQ.le (RatQ.add h.N (RatQ.mul h.Q h.Q)) (RatQ.mul (RatQ.ofInt 2) h.N) := by
    have h1 := RatQ.add_le_add (RatQ.le_refl h.N) hQ2_le_N
    have h2 : RatQ.eqv (RatQ.add h.N h.N) (RatQ.mul (RatQ.ofInt 2) h.N) := by
      unfold RatQ.eqv RatQ.add RatQ.mul RatQ.ofInt
      simp [Int.one_mul]
      have : h.N.num * h.N.den + h.N.num * h.N.den = 2 * h.N.num * h.N.den := by rw [← Int.add_mul]; congr 1; omega
      rw [this, Int.mul_assoc (2 * h.N.num) h.N.den h.N.den]
    exact RatQ.le_trans h1 (RatQ.le_of_eqv h2)
  have hL_pos : 0 < h.L_denom.num := by
    have h0 : RatQ.lt RatQ.zero (RatQ.mul (RatQ.mkQ 1 4 (by omega))
        (RatQ.div h.Q (RatQ.mul (RatQ.mkQ 1 2 (by omega)) h.L_N) (by
          unfold RatQ.mul RatQ.mkQ; simp [Int.one_mul]; exact hLN_pos))) := by
      unfold RatQ.lt RatQ.zero RatQ.ofInt RatQ.mul RatQ.div RatQ.inv RatQ.mkQ
      simp [Int.zero_mul, Int.one_mul, Int.mul_one]
      exact Int.mul_pos hQ_pos (Int.mul_pos (by omega) h.L_N.den_pos)
    exact (RatQ.pos_iff_num_pos _).mp (RatQ.lt_of_lt_of_le h0 h.L_lower)
  have h5_pos : 0 ≤ (RatQ.mul (RatQ.ofInt 5) (RatQ.mul h.S_N h.L_N)).num := by
    simp only [RatQ.mul, RatQ.ofInt]
    exact Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega))
  have hstep1 : RatQ.le
      (RatQ.mul (RatQ.mul (RatQ.ofInt 5) (RatQ.mul h.S_N h.L_N))
        (RatQ.mul (RatQ.mkQ 1 4 (by omega))
          (RatQ.div h.Q (RatQ.mul (RatQ.mkQ 1 2 (by omega)) h.L_N) (by
            unfold RatQ.mul RatQ.mkQ; simp [Int.one_mul]; exact hLN_pos))))
      (RatQ.mul (RatQ.mul (RatQ.ofInt 5) (RatQ.mul h.S_N h.L_N)) h.L_denom) :=
    RatQ.mul_le_mul_of_nonneg_left h.L_lower h5_pos
  have hstep0 : RatQ.le (RatQ.mul (RatQ.ofInt 2) h.N)
      (RatQ.mul (RatQ.mul (RatQ.ofInt 5) (RatQ.mul h.S_N h.L_N))
        (RatQ.mul (RatQ.mkQ 1 4 (by omega))
          (RatQ.div h.Q (RatQ.mul (RatQ.mkQ 1 2 (by omega)) h.L_N) (by
            unfold RatQ.mul RatQ.mkQ; simp [Int.one_mul]; exact hLN_pos)))) := by
    have hfl' : 4 * h.S_N.num * h.Q.den ≤ 5 * h.Q.num * h.S_N.den := by
      unfold RatQ.le RatQ.mul RatQ.ofInt at hfloor
      simp [Int.one_mul] at hfloor
      exact hfloor
    have hSN2 : h.S_N.num * h.S_N.num * h.N.den = h.N.num * (h.S_N.den * h.S_N.den) := by
      have := h.SN_sq
      unfold RatQ.eqv RatQ.mul at this
      exact this
    unfold RatQ.le RatQ.mul RatQ.div RatQ.inv RatQ.ofInt RatQ.mkQ
    simp [Int.one_mul]
    have hc : 0 < 2 * h.S_N.num * h.L_N.num * h.L_N.den * h.N.den :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hSN_pos) hLN_pos)
        h.L_N.den_pos) h.N.den_pos
    have hmul := int_mul_le_mul_right hfl' (by omega : 0 ≤ 2 * h.S_N.num * h.L_N.num * h.L_N.den * h.N.den)
    have hL : 4 * h.S_N.num * h.Q.den * (2 * h.S_N.num * h.L_N.num * h.L_N.den * h.N.den) =
        2 * h.N.num * (h.S_N.den * h.L_N.den * (4 * (h.Q.den * h.L_N.num))) * h.S_N.den := by
      have hA : 4 * h.S_N.num * h.Q.den * (2 * h.S_N.num * h.L_N.num * h.L_N.den * h.N.den) =
          (h.S_N.num * h.S_N.num * h.N.den) * (2 * 4 * h.Q.den * h.L_N.num * h.L_N.den) := by ac_rfl
      rw [hA, hSN2]; ac_rfl
    have hR : 5 * h.Q.num * h.S_N.den * (2 * h.S_N.num * h.L_N.num * h.L_N.den * h.N.den) =
        5 * (h.S_N.num * h.L_N.num) * (h.Q.num * (2 * h.L_N.den)) * h.N.den * h.S_N.den := by ac_rfl
    have hle_s : 2 * h.N.num * (h.S_N.den * h.L_N.den * (4 * (h.Q.den * h.L_N.num))) * h.S_N.den ≤
        5 * (h.S_N.num * h.L_N.num) * (h.Q.num * (2 * h.L_N.den)) * h.N.den * h.S_N.den := by
      rw [← hL, ← hR]; exact hmul
    exact int_le_of_mul_le_mul_right h.S_N.den_pos hle_s
  have hcombined : RatQ.le (RatQ.add h.N (RatQ.mul h.Q h.Q))
      (RatQ.mul (RatQ.mul (RatQ.ofInt 5) (RatQ.mul h.S_N h.L_N)) h.L_denom) :=
    RatQ.le_trans hnum_le (RatQ.le_trans hstep0 hstep1)
  have hdiv_le : RatQ.le (RatQ.div (RatQ.add h.N (RatQ.mul h.Q h.Q)) h.L_denom hL_pos)
      (RatQ.mul (RatQ.ofInt 5) (RatQ.mul h.S_N h.L_N)) := by
    have hinv_pos : 0 ≤ (RatQ.inv h.L_denom hL_pos).num := by
      simp only [RatQ.inv]; have := h.L_denom.den_pos; omega
    have hmul_inv := RatQ.mul_le_mul_of_nonneg_right hcombined hinv_pos
    have hcancel : RatQ.eqv
        (RatQ.mul (RatQ.mul (RatQ.mul (RatQ.ofInt 5) (RatQ.mul h.S_N h.L_N)) h.L_denom)
          (RatQ.inv h.L_denom hL_pos))
        (RatQ.mul (RatQ.ofInt 5) (RatQ.mul h.S_N h.L_N)) := by
      unfold RatQ.eqv RatQ.mul RatQ.inv
      let R := RatQ.mul (RatQ.ofInt 5) (RatQ.mul h.S_N h.L_N)
      show R.num * h.L_denom.num * h.L_denom.den * R.den =
        R.num * (R.den * h.L_denom.den * h.L_denom.num)
      rw [Int.mul_assoc R.num h.L_denom.num h.L_denom.den,
          Int.mul_assoc R.num (h.L_denom.num * h.L_denom.den) R.den,
          Int.mul_comm (h.L_denom.num * h.L_denom.den) R.den,
          Int.mul_comm h.L_denom.num h.L_denom.den,
          ← Int.mul_assoc R.den h.L_denom.den h.L_denom.num]
    exact RatQ.le_trans hmul_inv (RatQ.le_of_eqv hcancel)
  exact RatQ.le_trans h.large_sieve hdiv_le

/-- Pure-core primality definition (zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Every integer `n ≥ 2` has a prime divisor (pure core `Nat.strongRecOn`). -/
theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  refine Nat.strongRecOn (motive := fun n => 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n) n ?_
  intro k ih hk
  cases Classical.em (IsPrime k) with
  | inl hp => exact ⟨k, hp, Nat.dvd_refl k⟩
  | inr hnp =>
    have hex : ∃ d, d ∣ k ∧ d ≠ 1 ∧ d ≠ k := by
      apply Classical.byContradiction
      intro hno
      apply hnp
      refine ⟨hk, fun d hd => ?_⟩
      apply Classical.byContradiction
      intro hne
      apply hno
      exact ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
    match hex with
    | ⟨d, hdk, hd1, hdk_ne⟩ =>
      have hd_pos : 0 < d := by
        cases d with
        | zero =>
          match hdk with
          | ⟨c, hc⟩ => omega
        | succ m => omega
      have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hdk
      have hd_lt : d < k := by omega
      have hd_ge2 : 2 ≤ d := by omega
      match ih d hd_lt hd_ge2 with
      | ⟨p, hp, hpd⟩ => exact ⟨p, hp, Nat.dvd_trans hpd hdk⟩

/--
  Skeleton 3 (Part C): Step-4 smooth-part bound (pure `Nat`, ZERO hypotheses).
  AUDIT FINDING 4 (major catch):
  The condition `Q0^2 ≤ √(3u)` alone is NOT sufficient (counterexample: `Q0^2 = 10`,
  `√(3u) = 40`, `s = 7^2 = 49` has no divisor in `[10, 40]` yet `s ≥ Q0^2`).
  The sharp hypothesis is `(Q0^2 - 1)^2 ≤ ⌊√(3u)⌋`. Under this hypothesis, any
  `B`-smooth `s ≥ 1` with no divisor in `[Q0^2, B]` MUST satisfy `s < Q0^2`.
-/
theorem thm_A2_four_shift_smooth_bound (Q0sq B : Nat) (hQ : 2 ≤ Q0sq)
    (hgap : (Q0sq - 1) * (Q0sq - 1) ≤ B) :
    ∀ s : Nat, 1 ≤ s →
      (∀ p, IsPrime p → p ∣ s → p ≤ B) →
      (∀ d, d ∣ s → d < Q0sq ∨ B < d) →
      s < Q0sq := by
  intro s
  refine Nat.strongRecOn (motive := fun s =>
    1 ≤ s → (∀ p, IsPrime p → p ∣ s → p ≤ B) → (∀ d, d ∣ s → d < Q0sq ∨ B < d) → s < Q0sq) s ?_
  intro n ih hn hsmooth hband
  if hlt : n < Q0sq then
    exact hlt
  else
    have hn_ge : Q0sq ≤ n := by omega
    have hn_gtB : B < n := by
      cases hband n (Nat.dvd_refl n) with
      | inl h1 => omega
      | inr h2 => exact h2
    have hn_ge2 : 2 ≤ n := by omega
    match exists_prime_dvd n hn_ge2 with
    | ⟨p, hp, hpn⟩ =>
      have hp_leB : p ≤ B := hsmooth p hp hpn
      have hp_ltQ : p < Q0sq := by
        cases hband p hpn with
        | inl h1 => exact h1
        | inr h2 => omega
      match hpn with
      | ⟨s', hs'⟩ =>
        have hs'_ge1 : 1 ≤ s' := by
          cases s' with
          | zero => simp at hs'; omega
          | succ m => omega
        have hp_ge2 : 2 ≤ p := hp.1
        have hs'_lt : s' < n := by
          have : 2 * s' ≤ p * s' := Nat.mul_le_mul_right s' hp_ge2
          omega
        have hs'_dvd : s' ∣ n := ⟨p, by rw [Nat.mul_comm]; exact hs'⟩
        have hs'_smooth : ∀ q, IsPrime q → q ∣ s' → q ≤ B :=
          fun q hq hqs => hsmooth q hq (Nat.dvd_trans hqs hs'_dvd)
        have hs'_band : ∀ d, d ∣ s' → d < Q0sq ∨ B < d :=
          fun d hds => hband d (Nat.dvd_trans hds hs'_dvd)
        have hs'_ltQ : s' < Q0sq := ih s' hs'_lt hs'_ge1 hs'_smooth hs'_band
        have hmul_le : p * s' ≤ (Q0sq - 1) * (Q0sq - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega

/--
  Skeleton 3 (Part D): Unified `P1`/`P2` rough-part bound for `r + k*u` (`k ∈ {0,1,2,3}`).
  * For `k ∈ {0, 1, 2}`: `t` cannot have 2 factors `> √(3u)` (pure `P1`).
  * For `k = 3`: `t` cannot have 3 factors `> √(3u)` (`27 u^3 > 16 u^2` for all `u ≥ 1`),
    covering both `P1` and `P2` semiprimes.
  * Bonus sharpening: for `k = 3`, any `P2` rough part forces `s = 1`.
-/
theorem thm_A2_four_shift_P1_P2_bound (u r : Nat) (hu : 1 ≤ u) (hr : r < u) :
    (∀ k s a b : Nat, k ≤ 2 → r + k * u = s * (a * b) → 1 ≤ s →
      3 * u < a * a → 3 * u < b * b → False) ∧
    (∀ s a b c : Nat, r + 3 * u = s * (a * (b * c)) → 1 ≤ s →
      3 * u < a * a → 3 * u < b * b → 3 * u < c * c → False) ∧
    (∀ s a b : Nat, r + 3 * u = s * (a * b) → 1 ≤ s →
      3 * u < a * a → 3 * u < b * b → s = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k s a b hk hEq hs ha hb
    have hm_lt : r + k * u < 3 * u := by
      have : k * u ≤ 2 * u := Nat.mul_le_mul_right u hk
      omega
    have hab_sq : (3 * u) * (3 * u) < (a * b) * (a * b) := by
      have h1 : (3 * u) * (3 * u) < (a * a) * (b * b) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (by omega))
          (Nat.mul_le_mul_left (a * a) (Nat.le_of_lt hb))
      have h2 : (a * b) * (a * b) = (a * a) * (b * b) := by
        rw [Nat.mul_assoc a b (a * b), ← Nat.mul_assoc b a b,
            Nat.mul_comm b a, Nat.mul_assoc a b b, ← Nat.mul_assoc a a (b * b)]
      omega
    have hab_gt : 3 * u < a * b := by
      if hle : a * b ≤ 3 * u then
        have := Nat.mul_le_mul hle hle; omega
      else
        omega
    have hle_m : a * b ≤ s * (a * b) := by
      have := Nat.mul_le_mul_right (a * b) hs; simp at this; exact this
    omega
  · intro s a b c hEq hs ha hb hc
    have hm_lt : r + 3 * u < 4 * u := by omega
    have habc_sq : 27 * u * u * u < (a * (b * c)) * (a * (b * c)) := by
      have h1 : (3 * u) * (3 * u) < (a * a) * (b * b) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (by omega))
          (Nat.mul_le_mul_left (a * a) (Nat.le_of_lt hb))
      have h2 : ((3 * u) * (3 * u)) * (3 * u) < ((a * a) * (b * b)) * (c * c) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by omega))
          (Nat.mul_le_mul_left ((a * a) * (b * b)) (Nat.le_of_lt hc))
      have hL : ((3 * u) * (3 * u)) * (3 * u) = 27 * u * u * u := by
        rw [Nat.mul_assoc 3 u (3 * u), ← Nat.mul_assoc u 3 u, Nat.mul_comm u 3,
            Nat.mul_assoc 3 u u, ← Nat.mul_assoc 3 3 (u * u),
            Nat.mul_assoc (3 * 3) (u * u) (3 * u),
            ← Nat.mul_assoc (u * u) 3 u, Nat.mul_comm (u * u) 3,
            Nat.mul_assoc 3 (u * u) u, ← Nat.mul_assoc (3 * 3) 3 ((u * u) * u)]
        rw [Nat.mul_assoc 27 u u, Nat.mul_assoc 27 (u * u) u]
      have hR : (a * (b * c)) * (a * (b * c)) = ((a * a) * (b * b)) * (c * c) := by
        rw [Nat.mul_assoc a (b * c) (a * (b * c)),
            ← Nat.mul_assoc (b * c) a (b * c), Nat.mul_comm (b * c) a,
            Nat.mul_assoc a (b * c) (b * c), ← Nat.mul_assoc a a ((b * c) * (b * c))]
        have hbc : (b * c) * (b * c) = (b * b) * (c * c) := by
          rw [Nat.mul_assoc b c (b * c), ← Nat.mul_assoc c b c,
              Nat.mul_comm c b, Nat.mul_assoc b c c, ← Nat.mul_assoc b b (c * c)]
        rw [hbc, ← Nat.mul_assoc (a * a) (b * b) (c * c)]
      omega
    have h4u_sq : (4 * u) * (4 * u) < 27 * u * u * u := by
      have h16 : (4 * u) * (4 * u) = 16 * (u * u) := by
        rw [Nat.mul_assoc 4 u (4 * u), ← Nat.mul_assoc u 4 u, Nat.mul_comm u 4,
            Nat.mul_assoc 4 u u, ← Nat.mul_assoc 4 4 (u * u)]
      have h27 : 27 * u * u * u = (27 * u) * (u * u) := by
        rw [Nat.mul_assoc 27 u u, Nat.mul_assoc 27 (u * u) u,
            Nat.mul_comm (u * u) u, ← Nat.mul_assoc 27 u (u * u)]
      have hu2 : 0 < u * u := Nat.mul_pos (by omega) (by omega)
      have hlt : 16 < 27 * u := by omega
      have := Nat.mul_lt_mul_of_pos_right hlt hu2
      omega
    have hle_m : a * (b * c) ≤ s * (a * (b * c)) := by
      have := Nat.mul_le_mul_right (a * (b * c)) hs; simp at this; exact this
    have hm_sq : (a * (b * c)) * (a * (b * c)) < (4 * u) * (4 * u) := by
      have hlt : a * (b * c) < 4 * u := by omega
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (by
        cases h0 : a * (b * c) with
        | zero => rw [h0] at habc_sq; simp at habc_sq
        | succ m => omega)) (Nat.mul_le_mul_left (4 * u) (Nat.le_of_lt hlt))
    omega
  · intro s a b hEq hs ha hb
    have hab_sq : (3 * u) * (3 * u) < (a * b) * (a * b) := by
      have h1 : (3 * u) * (3 * u) < (a * a) * (b * b) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (by omega))
          (Nat.mul_le_mul_left (a * a) (Nat.le_of_lt hb))
      have h2 : (a * b) * (a * b) = (a * a) * (b * b) := by
        rw [Nat.mul_assoc a b (a * b), ← Nat.mul_assoc b a b,
            Nat.mul_comm b a, Nat.mul_assoc a b b, ← Nat.mul_assoc a a (b * b)]
      omega
    have hab_gt : 3 * u < a * b := by
      if hle : a * b ≤ 3 * u then
        have := Nat.mul_le_mul hle hle; omega
      else
        omega
    if hs2 : 2 ≤ s then
      have h1 : 2 * (a * b) ≤ s * (a * b) := Nat.mul_le_mul_right (a * b) hs2
      omega
    else
      omega

/--
  Skeleton 3 (Part E): Dyadic box aggregation bound for 4-tuple divisor classes.
  Total count across `≤ J^4` dyadic boxes is `≤ J^4 * C_box`.
-/
theorem thm_A2_dyadic_box_count (J : Nat) (C_box : RatQ) (boxes : List RatQ)
    (hlen : boxes.length ≤ J * J * J * J)
    (hC_nonneg : RatQ.le RatQ.zero C_box)
    (hbound : ∀ x ∈ boxes, RatQ.le x C_box) :
    RatQ.le (boxes.foldl RatQ.add RatQ.zero)
      (RatQ.mul (RatQ.ofNat (J * J * J * J)) C_box) := by
  have hfold : ∀ (xs : List RatQ) (acc : RatQ),
      (∀ x ∈ xs, RatQ.le x C_box) →
      RatQ.le (xs.foldl RatQ.add acc) (RatQ.add acc (RatQ.mul (RatQ.ofNat xs.length) C_box)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc _
      simp only [List.foldl, List.length_nil, RatQ.le, RatQ.add, RatQ.mul, RatQ.ofNat,
        Int.ofNat_zero, Int.zero_mul, Int.one_mul, Int.add_zero]
      have h : acc.num * (acc.den * C_box.den) = acc.num * C_box.den * acc.den := by ac_rfl
      rw [h]; exact Int.le_refl _
    | cons y ys ih =>
      intro acc hy
      have hy_le : RatQ.le y C_box := hy y (by simp)
      have hys_le : ∀ x ∈ ys, RatQ.le x C_box := fun x hx => hy x (by simp [hx])
      have h1 := ih (RatQ.add acc y) hys_le
      have h2 : RatQ.le (RatQ.add (RatQ.add acc y) (RatQ.mul (RatQ.ofNat ys.length) C_box))
          (RatQ.add (RatQ.add acc C_box) (RatQ.mul (RatQ.ofNat ys.length) C_box)) :=
        RatQ.add_le_add (RatQ.add_le_add (RatQ.le_refl acc) hy_le) (RatQ.le_refl _)
      have h3 : RatQ.eqv
          (RatQ.add (RatQ.add acc C_box) (RatQ.mul (RatQ.ofNat ys.length) C_box))
          (RatQ.add acc (RatQ.mul (RatQ.ofNat (ys.length + 1)) C_box)) := by
        unfold RatQ.eqv RatQ.add RatQ.mul RatQ.ofNat
        simp [Int.one_mul]
        have hL : (acc.num * C_box.den + C_box.num * acc.den) * C_box.den +
            (ys.length : Int) * C_box.num * (acc.den * C_box.den) =
            (acc.num * C_box.den + ((ys.length : Int) + 1) * C_box.num * acc.den) * C_box.den := by
          rw [Int.add_mul (acc.num * C_box.den) (C_box.num * acc.den) C_box.den,
              Int.add_mul (ys.length : Int) 1 C_box.num, Int.one_mul,
              Int.add_mul ((ys.length : Int) * C_box.num) C_box.num acc.den,
              Int.add_mul (acc.num * C_box.den) _ C_box.den,
              Int.add_mul ((ys.length : Int) * C_box.num * acc.den) (C_box.num * acc.den) C_box.den]
          have h1 : (ys.length : Int) * C_box.num * (acc.den * C_box.den) =
              (ys.length : Int) * C_box.num * acc.den * C_box.den := by ac_rfl
          rw [h1]; omega
        rw [hL]
        ac_rfl
      exact RatQ.le_trans h1 (RatQ.le_trans h2 (RatQ.le_of_eqv h3))
  have hbase := hfold boxes RatQ.zero hbound
  have hzero_add : RatQ.eqv
      (RatQ.add RatQ.zero (RatQ.mul (RatQ.ofNat boxes.length) C_box))
      (RatQ.mul (RatQ.ofNat boxes.length) C_box) := by
    unfold RatQ.eqv RatQ.add RatQ.zero RatQ.ofInt
    simp [Int.zero_mul, Int.one_mul]
  have hlen_le : RatQ.le (RatQ.ofNat boxes.length) (RatQ.ofNat (J * J * J * J)) := by
    simp only [RatQ.le, RatQ.ofNat, Int.mul_one]; exact Int.ofNat_le.mpr hlen
  have hC_n := (RatQ.nonneg_iff_num_nonneg C_box).mp hC_nonneg
  exact RatQ.le_trans hbase
    (RatQ.le_trans (RatQ.le_of_eqv hzero_add)
      (RatQ.mul_le_mul_of_nonneg_right hlen_le hC_n))

end Skeleton3

-- ============================================================================
-- PART 4: SKELETON 4 — Theorem B1 (Gap B Cliff [G:H] > u^η0 and q_H < u^ε)
-- ============================================================================
namespace Skeleton4

/-- Abstract monotone multiplicative power model `α ↦ u^α` (avoids Mathlib `Real.rpow`). -/
structure PowerScaleModel where
  u : RatQ
  pow_u : RatQ → RatQ
  u_gt1 : RatQ.lt RatQ.one u
  pow_zero : RatQ.eqv (pow_u RatQ.zero) RatQ.one
  pow_one : RatQ.eqv (pow_u RatQ.one) u
  pow_pos : ∀ a, RatQ.lt RatQ.zero (pow_u a)
  pow_add : ∀ a b, RatQ.eqv (pow_u (RatQ.add a b)) (RatQ.mul (pow_u a) (pow_u b))
  pow_mono_le : ∀ a b, RatQ.le a b → RatQ.le (pow_u a) (pow_u b)
  pow_mono : ∀ a b, RatQ.lt a b → RatQ.lt (pow_u a) (pow_u b)

/-- Explicit interface for Theorem 1 (Stabilizer Bootstrap) and composite-conductor Burgess. -/
structure GapBHyp (P : PowerScaleModel) where
  index_GH : RatQ   -- [G : H]
  M_H : RatQ        -- M(H)
  q_H : RatQ        -- q_H
  eta0 : RatQ
  delta : RatQ
  M_H_pos : RatQ.lt RatQ.zero M_H
  delta_pos : RatQ.lt RatQ.zero delta
  /-- AUDIT FINDING 5: Strict power separation `5/8 - δ > 3/8 + δ` requires `δ < 1/8`. -/
  delta_lt_eighth : RatQ.lt delta (RatQ.mkQ 1 8 (by omega))
  /-- Theorem 1 (Stabilizer bootstrap): `q_H * M(H) > 4 * u`. -/
  thm1_bootstrap : RatQ.lt (RatQ.mul (RatQ.ofInt 4) P.u) (RatQ.mul q_H M_H)
  /-- Composite-conductor Burgess: `[G:H] ≤ u^η0 → M(H) ≤ u^(3/8 + δ)`. -/
  burgess_M :
    RatQ.le index_GH (P.pow_u eta0) →
    RatQ.le M_H (P.pow_u (RatQ.add (RatQ.mkQ 3 8 (by omega)) delta))
  /-- Non-principal character sum upper bound: `[G:H] ≤ u^η0 → q_H ≤ u^(3/8 + δ)`. -/
  char_sum_qH :
    RatQ.le index_GH (P.pow_u eta0) →
    RatQ.le q_H (P.pow_u (RatQ.add (RatQ.mkQ 3 8 (by omega)) delta))

/-- Exact rational exponent separation for Theorem B1: `3/8 + δ < 5/8 - δ` and sum `= 1`. -/
theorem thm_B1_exponent_separation (delta : RatQ)
    (hd : RatQ.lt delta (RatQ.mkQ 1 8 (by omega))) :
    RatQ.lt (RatQ.add (RatQ.mkQ 3 8 (by omega)) delta)
            (RatQ.sub (RatQ.mkQ 5 8 (by omega)) delta) ∧
    RatQ.eqv (RatQ.add (RatQ.add (RatQ.mkQ 3 8 (by omega)) delta)
                       (RatQ.sub (RatQ.mkQ 5 8 (by omega)) delta)) RatQ.one := by
  simp only [RatQ.lt, RatQ.eqv, RatQ.add, RatQ.sub, RatQ.mkQ, RatQ.one, RatQ.ofInt, Int.mul_one, Int.one_mul] at hd ⊢
  constructor
  · have h1 : (3 * delta.den + delta.num * 8) * (8 * delta.den) =
        24 * (delta.den * delta.den) + 64 * (delta.num * delta.den) := by
      rw [Int.add_mul]
      have t1 : 3 * delta.den * (8 * delta.den) = 24 * (delta.den * delta.den) := by
        have : (24 : Int) = 3 * 8 := by decide
        rw [this]; ac_rfl
      have t2 : delta.num * 8 * (8 * delta.den) = 64 * (delta.num * delta.den) := by
        have : (64 : Int) = 8 * 8 := by decide
        rw [this]; ac_rfl
      rw [t1, t2]
    have h2 : (5 * delta.den - delta.num * 8) * (8 * delta.den) =
        40 * (delta.den * delta.den) - 64 * (delta.num * delta.den) := by
      rw [Int.sub_mul]
      have t1 : 5 * delta.den * (8 * delta.den) = 40 * (delta.den * delta.den) := by
        have : (40 : Int) = 5 * 8 := by decide
        rw [this]; ac_rfl
      have t2 : delta.num * 8 * (8 * delta.den) = 64 * (delta.num * delta.den) := by
        have : (64 : Int) = 8 * 8 := by decide
        rw [this]; ac_rfl
      rw [t1, t2]
    have h3 : 128 * (delta.num * delta.den) < 16 * (delta.den * delta.den) := by
      have hlt : 128 * delta.num < 16 * delta.den := by omega
      have := int_mul_lt_mul_right hlt delta.den_pos
      rwa [Int.mul_assoc 128, Int.mul_assoc 16] at this
    rw [h1, h2]; omega
  · rw [Int.add_mul, Int.sub_mul]
    have t1 : 3 * delta.den * (8 * delta.den) + 5 * delta.den * (8 * delta.den) =
        8 * delta.den * (8 * delta.den) := by
      rw [← Int.add_mul (3 * delta.den) (5 * delta.den), ← Int.add_mul 3 5 delta.den]; rfl
    omega

/--
  Skeleton 4 (Part A): Full Theorem B1 closure loop proving `[G:H] > u^η0`.
  If `[G:H] ≤ u^η0`, then `M(H) ≤ u^(3/8+δ)` and `q_H * M(H) > 4u` force
  `q_H > 4 u^(5/8-δ) > u^(3/8+δ)`, contradicting `q_H ≤ u^(3/8+δ)`.
-/
theorem thm_B1_index_cliff (P : PowerScaleModel) (h : GapBHyp P) :
    ¬ RatQ.le h.index_GH (P.pow_u h.eta0) := by
  intro hle
  let e1 := RatQ.add (RatQ.mkQ 3 8 (by omega)) h.delta
  let e2 := RatQ.sub (RatQ.mkQ 5 8 (by omega)) h.delta
  have hsep := thm_B1_exponent_separation h.delta h.delta_lt_eighth
  have hM : RatQ.le h.M_H (P.pow_u e1) := h.burgess_M hle
  have hq : RatQ.le h.q_H (P.pow_u e1) := h.char_sum_qH hle
  have hpow_lt : RatQ.lt (P.pow_u e1) (P.pow_u e2) := P.pow_mono e1 e2 hsep.1
  have hpow_e1_pos : 0 < (P.pow_u e1).num := (RatQ.pos_iff_num_pos _).mp (P.pow_pos e1)
  have hM_pos : 0 < h.M_H.num := (RatQ.pos_iff_num_pos _).mp h.M_H_pos
  have hqM_le : RatQ.le (RatQ.mul h.q_H h.M_H) (RatQ.mul (P.pow_u e1) (P.pow_u e1)) :=
    RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hq (by omega))
      (RatQ.mul_le_mul_of_nonneg_left hM (by omega))
  have hsq_lt : RatQ.lt (RatQ.mul (P.pow_u e1) (P.pow_u e1)) (RatQ.mul (P.pow_u e1) (P.pow_u e2)) :=
    RatQ.mul_lt_mul_of_pos_left hpow_lt hpow_e1_pos
  have hprod_le_u : RatQ.le (RatQ.mul (P.pow_u e1) (P.pow_u e2)) P.u :=
    RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm (P.pow_add e1 e2)))
      (RatQ.le_trans (P.pow_mono_le (RatQ.add e1 e2) RatQ.one (RatQ.le_of_eqv hsep.2))
        (RatQ.le_of_eqv P.pow_one))
  have hu_pos : RatQ.lt RatQ.zero P.u :=
    RatQ.lt_trans (by unfold RatQ.lt RatQ.zero RatQ.one RatQ.ofInt; simp) P.u_gt1
  have hu_le_4u : RatQ.le P.u (RatQ.mul (RatQ.ofInt 4) P.u) := by
    have hun := (RatQ.pos_iff_num_pos P.u).mp hu_pos
    unfold RatQ.le RatQ.mul RatQ.ofInt
    simp [Int.one_mul]
    have h1 : P.u.num ≤ 4 * P.u.num := by omega
    exact int_mul_le_mul_right h1 (by have := P.u.den_pos; omega)
  have hqM_lt_4u : RatQ.lt (RatQ.mul h.q_H h.M_H) (RatQ.mul (RatQ.ofInt 4) P.u) :=
    RatQ.lt_of_le_of_lt hqM_le
      (RatQ.lt_of_lt_of_le hsq_lt (RatQ.le_trans hprod_le_u hu_le_4u))
  exact RatQ.not_lt_of_le (RatQ.le_of_lt hqM_lt_4u) h.thm1_bootstrap

/--
  Skeleton 4 (Part B): Explicit `q_H > 4 * u^(5/8 - δ)` lower bound from
  `M(H) ≤ u^(3/8 + δ)` and `q_H * M(H) > 4u`.
-/
theorem thm_B1_qH_lower_from_M (P : PowerScaleModel) (h : GapBHyp P)
    (hM : RatQ.le h.M_H (P.pow_u (RatQ.add (RatQ.mkQ 3 8 (by omega)) h.delta))) :
    RatQ.lt (RatQ.mul (RatQ.ofInt 4) (P.pow_u (RatQ.sub (RatQ.mkQ 5 8 (by omega)) h.delta))) h.q_H := by
  let e1 := RatQ.add (RatQ.mkQ 3 8 (by omega)) h.delta
  let e2 := RatQ.sub (RatQ.mkQ 5 8 (by omega)) h.delta
  have hsep := thm_B1_exponent_separation h.delta h.delta_lt_eighth
  have hpow_e1_pos : 0 < (P.pow_u e1).num := (RatQ.pos_iff_num_pos _).mp (P.pow_pos e1)
  -- Show (4 * u^e2) * u^e1 ≤ 4 * u < q_H * M(H) ≤ q_H * u^e1, then cancel u^e1 > 0!
  have hu_le_prod : RatQ.le P.u (RatQ.mul (P.pow_u e2) (P.pow_u e1)) := by
    have hcomm : RatQ.eqv (RatQ.mul (P.pow_u e1) (P.pow_u e2))
        (RatQ.mul (P.pow_u e2) (P.pow_u e1)) := by
      simp only [RatQ.eqv, RatQ.mul]; ac_rfl
    exact RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm P.pow_one))
      (RatQ.le_trans (P.pow_mono_le RatQ.one (RatQ.add e1 e2) (RatQ.le_of_eqv (RatQ.eqv_symm hsep.2)))
        (RatQ.le_trans (RatQ.le_of_eqv (P.pow_add e1 e2)) (RatQ.le_of_eqv hcomm)))
  have h4_le : RatQ.le (RatQ.mul (RatQ.ofInt 4) P.u)
      (RatQ.mul (RatQ.mul (RatQ.ofInt 4) (P.pow_u e2)) (P.pow_u e1)) := by
    have h1 := RatQ.mul_le_mul_of_nonneg_left (c := RatQ.ofInt 4) hu_le_prod (by decide)
    have hassoc : RatQ.eqv (RatQ.mul (RatQ.ofInt 4) (RatQ.mul (P.pow_u e2) (P.pow_u e1)))
        (RatQ.mul (RatQ.mul (RatQ.ofInt 4) (P.pow_u e2)) (P.pow_u e1)) := by
      unfold RatQ.eqv RatQ.mul RatQ.ofInt
      simp [Int.one_mul]
      rw [Int.mul_assoc 4 (P.pow_u e2).num (P.pow_u e1).num]
    exact RatQ.le_trans h1 (RatQ.le_of_eqv hassoc)
  -- Need: (4 * u^e2) * u^e1 < q_H * u^e1
  have hq_nonneg : 0 ≤ h.q_H.num := by
    have hu_pos : RatQ.lt RatQ.zero (RatQ.mul (RatQ.ofInt 4) P.u) := by
      have hu1 := RatQ.lt_trans (by simp only [RatQ.lt, RatQ.zero, RatQ.one, RatQ.ofInt]; decide : RatQ.lt RatQ.zero RatQ.one) P.u_gt1
      have hun := (RatQ.pos_iff_num_pos P.u).mp hu1
      unfold RatQ.lt RatQ.zero RatQ.mul RatQ.ofInt; simp [Int.zero_mul, Int.one_mul]; omega
    have hqM_pos : RatQ.lt RatQ.zero (RatQ.mul h.q_H h.M_H) := RatQ.lt_trans hu_pos h.thm1_bootstrap
    have hqM_n : 0 < h.q_H.num * h.M_H.num := (RatQ.pos_iff_num_pos _).mp hqM_pos
    have hM_n : 0 < h.M_H.num := (RatQ.pos_iff_num_pos _).mp h.M_H_pos
    if hqn : 0 ≤ h.q_H.num then exact hqn
    else
      have hneg : h.q_H.num * h.M_H.num ≤ 0 := by
        have h1 : 0 ≤ (-h.q_H.num) * h.M_H.num := Int.mul_nonneg (by omega) (by omega)
        rw [Int.neg_mul] at h1; omega
      omega
  have h4_eq : RatQ.le (RatQ.mul (RatQ.mul (RatQ.ofInt 4) (P.pow_u e2)) (P.pow_u e1))
      (RatQ.mul (RatQ.ofInt 4) P.u) := by
    have hprod_le_u : RatQ.le (RatQ.mul (P.pow_u e2) (P.pow_u e1)) P.u := by
      have hcomm : RatQ.eqv (RatQ.mul (P.pow_u e2) (P.pow_u e1))
          (RatQ.mul (P.pow_u e1) (P.pow_u e2)) := by
        simp only [RatQ.eqv, RatQ.mul]; ac_rfl
      exact RatQ.le_trans (RatQ.le_of_eqv hcomm)
        (RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm (P.pow_add e1 e2)))
          (RatQ.le_trans (P.pow_mono_le (RatQ.add e1 e2) RatQ.one (RatQ.le_of_eqv hsep.2))
            (RatQ.le_of_eqv P.pow_one)))
    have h1 := RatQ.mul_le_mul_of_nonneg_left (c := RatQ.ofInt 4) hprod_le_u (by decide)
    have hassoc : RatQ.eqv (RatQ.mul (RatQ.mul (RatQ.ofInt 4) (P.pow_u e2)) (P.pow_u e1))
        (RatQ.mul (RatQ.ofInt 4) (RatQ.mul (P.pow_u e2) (P.pow_u e1))) := by
      unfold RatQ.eqv RatQ.mul RatQ.ofInt
      simp [Int.one_mul]
      rw [Int.mul_assoc 4 (P.pow_u e2).num (P.pow_u e1).num]
    exact RatQ.le_trans (RatQ.le_of_eqv hassoc) h1
  have hlt_mul : RatQ.lt
      (RatQ.mul (P.pow_u e1) (RatQ.mul (RatQ.ofInt 4) (P.pow_u e2)))
      (RatQ.mul (P.pow_u e1) h.q_H) := by
    have hcommL : RatQ.eqv
        (RatQ.mul (P.pow_u e1) (RatQ.mul (RatQ.ofInt 4) (P.pow_u e2)))
        (RatQ.mul (RatQ.mul (RatQ.ofInt 4) (P.pow_u e2)) (P.pow_u e1)) := by
      simp only [RatQ.eqv, RatQ.mul]; ac_rfl
    have hcommR : RatQ.eqv (RatQ.mul h.q_H (P.pow_u e1)) (RatQ.mul (P.pow_u e1) h.q_H) := by
      simp only [RatQ.eqv, RatQ.mul]; ac_rfl
    exact RatQ.lt_of_le_of_lt (RatQ.le_trans (RatQ.le_of_eqv hcommL) h4_eq)
      (RatQ.lt_of_lt_of_le h.thm1_bootstrap
        (RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hM hq_nonneg) (RatQ.le_of_eqv hcommR)))
  exact RatQ.lt_of_mul_lt_mul_pos_left hpow_e1_pos hlt_mul

end Skeleton4

-- ============================================================================
-- PART 5: SKELETON 5 — Theorem 2.2 (Heath-Brown 1986 + Simplex + Wigert τ(|H|))
-- ============================================================================
namespace Skeleton5

/-- Pure-core duplicate-free list predicate (zero Mathlib). -/
inductive NoDup : List Nat → Prop where
  | nil : NoDup []
  | cons : ∀ {x xs}, x ∉ xs → NoDup xs → NoDup (x :: xs)

/--
  Pure `Nat` proof: for any odd `u` with `gcd(u, 105) ∈ {1, 3, 5, 7}`,
  at least 3 of the 4 primes `{2, 3, 5, 7}` are coprime to `u`
  (supplying Heath-Brown's 3 multiplicatively independent bases unconditionally).
-/
theorem thm_2_2_gcd105_three_bases (u : Nat) (hodd : u % 2 = 1)
    (hg : Nat.gcd u 105 = 1 ∨ Nat.gcd u 105 = 3 ∨ Nat.gcd u 105 = 5 ∨ Nat.gcd u 105 = 7) :
    ([2, 3, 5, 7].filter (fun p => Nat.gcd u p == 1)).length ≥ 3 := by
  have h2 : Nat.gcd u 2 = 1 := by
    have : Nat.gcd u 2 = Nat.gcd (u % 2) 2 := by rw [Nat.gcd_comm, Nat.gcd_rec]
    rw [hodd] at this; exact this
  -- Reduce u mod 105 to check divisibility by 3, 5, 7
  have hmod3 : Nat.gcd u 3 = Nat.gcd (u % 105) 3 := by
    have h1 : u % 3 = (u % 105) % 3 := by omega
    rw [Nat.gcd_comm u 3, Nat.gcd_rec 3 u, h1, ← Nat.gcd_rec 3 (u % 105), Nat.gcd_comm]
  have hmod5 : Nat.gcd u 5 = Nat.gcd (u % 105) 5 := by
    have h1 : u % 5 = (u % 105) % 5 := by omega
    rw [Nat.gcd_comm u 5, Nat.gcd_rec 5 u, h1, ← Nat.gcd_rec 5 (u % 105), Nat.gcd_comm]
  have hmod7 : Nat.gcd u 7 = Nat.gcd (u % 105) 7 := by
    have h1 : u % 7 = (u % 105) % 7 := by omega
    rw [Nat.gcd_comm u 7, Nat.gcd_rec 7 u, h1, ← Nat.gcd_rec 7 (u % 105), Nat.gcd_comm]
  have hmod105 : Nat.gcd u 105 = Nat.gcd (u % 105) 105 := by
    rw [Nat.gcd_comm u 105, Nat.gcd_rec 105 u, Nat.gcd_comm]
  rw [hmod105] at hg
  -- Finite exhaustive check over r = u % 105 ∈ [0, 104] via kernel `decide`
  have hcheck : ∀ r : Nat, r < 105 →
      (Nat.gcd r 105 = 1 ∨ Nat.gcd r 105 = 3 ∨ Nat.gcd r 105 = 5 ∨ Nat.gcd r 105 = 7) →
      ([3, 5, 7].filter (fun p => Nat.gcd r p == 1)).length ≥ 2 := by
    decide
  have h357 := hcheck (u % 105) (Nat.mod_lt u (by omega)) hg
  simp [List.filter, h2, hmod3, hmod5, hmod7] at h357 ⊢
  omega

/--
  Skeleton 5 (Part A): Exact mutually exclusive & exhaustive partition of `S_HB`
  into Subset A (`p ∤ u`) and Subset B (`p ∣ u`).
-/
theorem thm_2_2_partition_exact (u : Nat) (S : List Nat) :
    let A := S.filter (fun p => !(u % p == 0))
    let B := S.filter (fun p => u % p == 0)
    (∀ p, ¬ (p ∈ A ∧ p ∈ B)) ∧
    (∀ p, p ∈ S → p ∈ A ∨ p ∈ B) ∧
    A.length + B.length = S.length := by
  intro A B
  refine ⟨?_, ?_, ?_⟩
  · intro p ⟨hA, hB⟩
    have hA' := (List.mem_filter.mp hA).2
    have hB' := (List.mem_filter.mp hB).2
    cases h : (u % p == 0) <;> simp [h] at hA' hB'
  · intro p hp
    cases h : (u % p == 0)
    · left; exact List.mem_filter.mpr ⟨hp, by simp [h]⟩
    · right; exact List.mem_filter.mpr ⟨hp, by simp [h]⟩
  · have hlen : ∀ (P : Nat → Bool) (xs : List Nat),
        (xs.filter (fun x => !P x)).length + (xs.filter P).length = xs.length := by
      intro P xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases h : P x <;> simp [List.filter, h] <;> omega
    exact hlen (fun p => u % p == 0) S

/--
  Skeleton 5 (Part B): Injectivity of `p ↦ p - 1` on Subset B (`p ≥ 2` and `(p - 1) ∣ H_ord`).
  Every prime `p ∈ B` where `π_p : H ↠ F_p^×` is surjective gives a distinct positive
  divisor `p - 1` of `|H|`, preserving duplicate-freeness and cardinality.
-/
theorem thm_2_2_subsetB_injective_divisors (H_ord : Nat) (B : List Nat)
    (hnd : NoDup B)
    (hge2 : ∀ p ∈ B, 2 ≤ p)
    (hdvd : ∀ p ∈ B, (p - 1) ∣ H_ord) :
    NoDup (B.map (fun p => p - 1)) ∧
    (B.map (fun p => p - 1)).length = B.length ∧
    ∀ d ∈ B.map (fun p => p - 1), 1 ≤ d ∧ d ∣ H_ord := by
  refine ⟨?_, List.length_map _, ?_⟩
  · induction B with
    | nil => exact NoDup.nil
    | cons x xs ih =>
      cases hnd with
      | cons hnot hnd_xs =>
        apply NoDup.cons
        · intro hmem
          match List.mem_map.mp hmem with
          | ⟨y, hy_in, hy_eq⟩ =>
            have hx2 : 2 ≤ x := hge2 x (by simp)
            have hy2 : 2 ≤ y := hge2 y (by simp [hy_in])
            have hxy : y = x := by simp only at hy_eq; omega
            rw [hxy] at hy_in
            exact hnot hy_in
        · exact ih hnd_xs (fun p hp => hge2 p (by simp [hp]))
            (fun p hp => hdvd p (by simp [hp]))
  · intro d hd
    match List.mem_map.mp hd with
    | ⟨p, hp_in, hp_eq⟩ =>
      have hp2 := hge2 p hp_in
      have hpd := hdvd p hp_in
      rw [← hp_eq]
      exact ⟨by omega, hpd⟩

/--
  Skeleton 5 (Part C): Exact algebraic cancellation of `ln 2` and `ln ln ln u`
  in Wigert's divisor bound on ultra-thin subgroups.

  AUDIT FINDING 6 (explicitly encoded):
  Because `ln y0 = ln ln ln u + ln ln ln ln u + ln(c / ln 2)` has a negative
  constant term when `c < ln 2 ≈ 0.6931`, the lower bound `ln y0 ≥ (1 - η1) ln ln ln u`
  must be stated explicitly as a large-`u` threshold condition, yielding effective
  exponent `c' = c * (ln 2 + ε_W) / ((1 - η1) * ln 2) < 1`.
-/
theorem thm_2_2_wigert_exponent_cancellation
    (c ln2 epsW eta1 L2 L3 ln_y0 : RatQ)
    (hc_pos : RatQ.lt RatQ.zero c)
    (hln2_pos : RatQ.lt RatQ.zero ln2)
    (hepsW_nonneg : RatQ.le RatQ.zero epsW)
    (heta1_lt1 : RatQ.lt eta1 RatQ.one)
    (hL2_pos : RatQ.lt RatQ.zero L2)
    (hL3_pos : RatQ.lt RatQ.zero L3)
    (hdenom_lb : RatQ.le (RatQ.mul (RatQ.sub RatQ.one eta1) L3) ln_y0)
    (hc_margin : RatQ.lt (RatQ.mul c (RatQ.add ln2 epsW))
                         (RatQ.mul (RatQ.sub RatQ.one eta1) ln2)) :
    let hln2_n : 0 < ln2.num := (RatQ.pos_iff_num_pos ln2).mp hln2_pos
    let h1m_pos : 0 < (RatQ.sub RatQ.one eta1).num := by
      unfold RatQ.lt RatQ.one RatQ.ofInt at heta1_lt1
      unfold RatQ.sub RatQ.one RatQ.ofInt
      simp [Int.mul_one, Int.one_mul] at heta1_lt1 ⊢
      omega
    let hL3_n : 0 < L3.num := (RatQ.pos_iff_num_pos L3).mp hL3_pos
    let hlny0_n : 0 < ln_y0.num := by
      have hprod_pos : RatQ.lt RatQ.zero (RatQ.mul (RatQ.sub RatQ.one eta1) L3) := by
        unfold RatQ.lt RatQ.zero RatQ.ofInt RatQ.mul
        simp [Int.zero_mul, Int.mul_one]
        exact Int.mul_pos h1m_pos hL3_n
      exact (RatQ.pos_iff_num_pos ln_y0).mp (RatQ.lt_of_lt_of_le hprod_pos hdenom_lb)
    let y0 := RatQ.mul c (RatQ.div (RatQ.mul L2 L3) ln2 hln2_n)
    let wigert_exp := RatQ.div (RatQ.mul (RatQ.add ln2 epsW) y0) ln_y0 hlny0_n
    let c_eff := RatQ.div (RatQ.mul c (RatQ.add ln2 epsW))
                   (RatQ.mul (RatQ.sub RatQ.one eta1) ln2)
                   (by unfold RatQ.mul; exact Int.mul_pos h1m_pos hln2_n)
    RatQ.lt c_eff RatQ.one ∧
    RatQ.le wigert_exp (RatQ.mul c_eff L2) := by
  intro hln2_n h1m_pos hL3_n hlny0_n y0 wigert_exp c_eff
  have hc_n := (RatQ.pos_iff_num_pos c).mp hc_pos
  have hL2_n := (RatQ.pos_iff_num_pos L2).mp hL2_pos
  have hepsW_n := (RatQ.nonneg_iff_num_nonneg epsW).mp hepsW_nonneg
  have hadd_pos : 0 < (RatQ.add ln2 epsW).num := by
    simp only [RatQ.add]
    have h1 : 0 < ln2.num * epsW.den := Int.mul_pos hln2_n epsW.den_pos
    have h2 : 0 ≤ epsW.num * ln2.den := Int.mul_nonneg hepsW_n (by have := ln2.den_pos; omega)
    omega
  constructor
  · -- Part 1: c_eff < 1 directly from hc_margin
    have hden_pos : 0 < (RatQ.mul (RatQ.sub RatQ.one eta1) ln2).num := by
      unfold RatQ.mul; exact Int.mul_pos h1m_pos hln2_n
    simp only [RatQ.lt, c_eff, RatQ.div, RatQ.inv, RatQ.mul, RatQ.one, RatQ.ofInt, Int.mul_one, Int.one_mul]
    simp only [RatQ.lt, RatQ.mul, RatQ.one, RatQ.ofInt] at hc_margin
    rw [Int.mul_comm (c.den * (ln2.add epsW).den)]
    exact hc_margin
  · -- Part 2: wigert_exp ≤ c_eff * L2
    -- Prove: ((ln2 + epsW) * y0) ≤ (c_eff * L2) * ln_y0, then divide by ln_y0 > 0.
    -- Exact algebraic identity: (ln2 + epsW) * y0 = c_eff * L2 * ((1 - eta1) * L3).
    have hnum_eq : RatQ.eqv
        (RatQ.mul (RatQ.add ln2 epsW) y0)
        (RatQ.mul (RatQ.mul c_eff L2) (RatQ.mul (RatQ.sub RatQ.one eta1) L3)) := by
      -- Multiply out both sides as exact integers
      let A := RatQ.add ln2 epsW
      let B := RatQ.sub RatQ.one eta1
      show RatQ.eqv
        (RatQ.mul A (RatQ.mul c (RatQ.div (RatQ.mul L2 L3) ln2 hln2_n)))
        (RatQ.mul (RatQ.mul (RatQ.div (RatQ.mul c A) (RatQ.mul B ln2)
          (by unfold RatQ.mul; exact Int.mul_pos h1m_pos hln2_n)) L2) (RatQ.mul B L3))
      simp only [RatQ.eqv, RatQ.mul, RatQ.div, RatQ.inv]
      ac_rfl
    have hceff_L2_nonneg : 0 ≤ (RatQ.mul c_eff L2).num := by
      unfold RatQ.mul c_eff RatQ.div RatQ.inv
      exact Int.mul_nonneg
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
          (Int.mul_nonneg (by have := (RatQ.sub RatQ.one eta1).den_pos; omega)
            (by have := ln2.den_pos; omega)))
        (by omega)
    have hle_mul : RatQ.le (RatQ.mul (RatQ.add ln2 epsW) y0)
        (RatQ.mul (RatQ.mul c_eff L2) ln_y0) :=
      RatQ.le_trans (RatQ.le_of_eqv hnum_eq)
        (RatQ.mul_le_mul_of_nonneg_left hdenom_lb hceff_L2_nonneg)
    have hinv_nonneg : 0 ≤ (RatQ.inv ln_y0 hlny0_n).num := by
      simp only [RatQ.inv]; have := ln_y0.den_pos; omega
    have hdiv := RatQ.mul_le_mul_of_nonneg_right hle_mul hinv_nonneg
    have hcancel : RatQ.eqv
        (RatQ.mul (RatQ.mul (RatQ.mul c_eff L2) ln_y0) (RatQ.inv ln_y0 hlny0_n))
        (RatQ.mul c_eff L2) := by
      unfold RatQ.eqv RatQ.mul RatQ.inv
      let R := RatQ.mul c_eff L2
      show R.num * ln_y0.num * ln_y0.den * R.den = R.num * (R.den * ln_y0.den * ln_y0.num)
      rw [Int.mul_assoc R.num ln_y0.num ln_y0.den,
          Int.mul_assoc R.num (ln_y0.num * ln_y0.den) R.den,
          Int.mul_comm (ln_y0.num * ln_y0.den) R.den,
          Int.mul_comm ln_y0.num ln_y0.den,
          ← Int.mul_assoc R.den ln_y0.den ln_y0.num]
    exact RatQ.le_trans hdiv (RatQ.le_of_eqv hcancel)

/-- Unconditional Heath-Brown (1986) interface: requires `gcd(u, 105) ∈ {1, 3, 5, 7}`. -/
structure HeathBrownUnconditionalHyp (u : Nat) where
  S_HB : List Nat
  card_A : RatQ
  card_B : RatQ
  hb_lower : RatQ        -- c_HB * (ln u) / (ln ln u)^2
  u_odd : u % 2 = 1
  gcd_105_ok : Nat.gcd u 105 = 1 ∨ Nat.gcd u 105 = 3 ∨ Nat.gcd u 105 = 5 ∨ Nat.gcd u 105 = 7
  partition_sum : RatQ.eqv (RatQ.ofNat S_HB.length) (RatQ.add card_A card_B)
  hb_count : RatQ.le hb_lower (RatQ.ofNat S_HB.length)

/-- GRH-conditional Hooley (1967) interface: covers ALL odd `u` via single base `{2}`. -/
structure HooleyGRHHyp (u : Nat) where
  S_HB : List Nat
  card_A : RatQ
  card_B : RatQ
  grh_lower : RatQ       -- c_GRH * (ln u) / (ln ln u)^2
  u_odd : u % 2 = 1
  partition_sum : RatQ.eqv (RatQ.ofNat S_HB.length) (RatQ.add card_A card_B)
  grh_count : RatQ.le grh_lower (RatQ.ofNat S_HB.length)

/-- Shared Simplex Volume + Wigert upper-bound interface for ultra-thin subgroups. -/
structure UltraThinUpperHyp (card_A card_B target_lower : RatQ) where
  simplex_ub : RatQ      -- C_A * ln ln ln u
  wigert_ub : RatQ       -- (ln u)^(c_eff)
  subsetA_bound : RatQ.le card_A simplex_ub
  subsetB_bound : RatQ.le card_B wigert_ub
  asymptotic_gap : RatQ.lt (RatQ.add simplex_ub wigert_ub) target_lower

/-- Skeleton 5 (Part D1): Unconditional Theorem 2.2 contradiction for `gcd(u, 105) ∈ {1,3,5,7}`. -/
theorem thm_2_2_unconditional_contradiction (u : Nat)
    (hHB : HeathBrownUnconditionalHyp u)
    (hUT : UltraThinUpperHyp hHB.card_A hHB.card_B hHB.hb_lower) : False := by
  have hsum_le : RatQ.le (RatQ.ofNat hHB.S_HB.length) (RatQ.add hUT.simplex_ub hUT.wigert_ub) :=
    RatQ.le_trans (RatQ.le_of_eqv hHB.partition_sum)
      (RatQ.add_le_add hUT.subsetA_bound hUT.subsetB_bound)
  have hcontra : RatQ.lt (RatQ.ofNat hHB.S_HB.length) (RatQ.ofNat hHB.S_HB.length) :=
    RatQ.lt_of_le_of_lt hsum_le (RatQ.lt_of_lt_of_le hUT.asymptotic_gap hHB.hb_count)
  exact RatQ.lt_irrefl _ hcontra

/-- Skeleton 5 (Part D2): GRH-conditional Theorem 2.2 contradiction for ALL odd `u`. -/
theorem thm_2_2_GRH_contradiction (u : Nat)
    (hGRH : HooleyGRHHyp u)
    (hUT : UltraThinUpperHyp hGRH.card_A hGRH.card_B hGRH.grh_lower) : False := by
  have hsum_le : RatQ.le (RatQ.ofNat hGRH.S_HB.length) (RatQ.add hUT.simplex_ub hUT.wigert_ub) :=
    RatQ.le_trans (RatQ.le_of_eqv hGRH.partition_sum)
      (RatQ.add_le_add hUT.subsetA_bound hUT.subsetB_bound)
  have hcontra : RatQ.lt (RatQ.ofNat hGRH.S_HB.length) (RatQ.ofNat hGRH.S_HB.length) :=
    RatQ.lt_of_le_of_lt hsum_le (RatQ.lt_of_lt_of_le hUT.asymptotic_gap hGRH.grh_count)
  exact RatQ.lt_irrefl _ hcontra

end Skeleton5

-- ============================================================================
-- PART 6: Mandatory Axiom Audit (verify only standard axioms when compiling)
-- ============================================================================

#print axioms Skeleton1.thm_A1_exponent_bound
#print axioms Skeleton1.thm_A1_exists_params
#print axioms Skeleton1.thm_A1_char_sum_compression
#print axioms Skeleton1.thm_A1_parseval_contradiction

#print axioms Skeleton2.thm_dual_sieve_sign_bound
#print axioms Skeleton2.thm_dual_sieve_non_trivial_iff
#print axioms Skeleton2.thm_dual_sieve_exact_collision
#print axioms Skeleton2.thm_dual_sieve_finite_truncation

#print axioms Skeleton3.thm_A2_siegel_zero_immunity
#print axioms Skeleton3.thm_A2_large_sieve_const
#print axioms Skeleton3.thm_A2_four_shift_smooth_bound
#print axioms Skeleton3.thm_A2_four_shift_P1_P2_bound
#print axioms Skeleton3.thm_A2_dyadic_box_count

#print axioms Skeleton4.thm_B1_exponent_separation
#print axioms Skeleton4.thm_B1_index_cliff
#print axioms Skeleton4.thm_B1_qH_lower_from_M

#print axioms Skeleton5.thm_2_2_gcd105_three_bases
#print axioms Skeleton5.thm_2_2_partition_exact
#print axioms Skeleton5.thm_2_2_subsetB_injective_divisors
#print axioms Skeleton5.thm_2_2_wigert_exponent_cancellation
#print axioms Skeleton5.thm_2_2_unconditional_contradiction
#print axioms Skeleton5.thm_2_2_GRH_contradiction

end AnalyticSkeletonAudit
