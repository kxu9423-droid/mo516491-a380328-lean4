import OeisA380328.ExactEquivalence
import OeisA380328.ArbitraryPrimePowers
import OeisA380328.OddSemiprimeComplete
import OeisA380328.ThreePrimeComplete
import OeisA380328.HundredFiveCascade
import OeisA380328.HundredFiveConditional
import OeisA380328.HundredFiveMaster

/-!
# Statements.lean — Human-Auditable Statement Verification Sheet

This file contains **zero proof engineering**. Its sole purpose is to let a human reviewer
inspect the exact mathematical statements of the headline theorems in one short page and verify
via Lean's typechecker that the proved theorems in `OeisA380328` match these statements verbatim.
-/

namespace OeisA380328.StatementCheck

/-- 1. Closed-form `T j n` satisfies the minimal-`k` definition `IsT j n (T j n)`. -/
example (j n : Nat) (hn : 1 ≤ n) : IsT j n (T j n) :=
  T_spec j n hn

/-- 2. The MO #516491 Divisibility Property implies `b(n)` is even, squarefree, divides `2(2n-1)`,
and its odd part is 2-dense. -/
example (n q : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ (2 * n - 1)) (hb : IsB n q)
    (hdiv : ∀ p, IsPrime p → p ∣ (2 * n - 1) → p ≤ 2 * q → p ∣ q) :
    q % 2 = 0 ∧
    (∀ p, IsPrime p → ¬ (p * p ∣ q)) ∧
    (∀ p, IsPrime p → p ∣ q → p = 2 ∨ p ∣ (2 * n - 1)) ∧
    (∀ d, d ∣ q / 2 → d < q / 2 → ∃ p, IsPrime p ∧ p ∣ q / 2 ∧ ¬ (p ∣ d) ∧ p ≤ 4 * d) :=
  isB_properties_of_divisibility n q hn h3 hb hdiv

/-- 3. Exact `↔` Equivalence: for any odd `u ≥ 3` with `3 ∣ u`, the MO #516491 Divisibility
Property at period `2 * u` holds for all `n` iff `InCleanClosure u = (ℤ/uℤ)ˣ`. -/
example {u : Nat} (hu : 3 ≤ u) (hu_odd : u % 2 = 1) (h3u : 3 ∣ u) :
    (∀ n, 1 ≤ n → 3 ∣ (2 * n - 1) → IsValidPeriod n (2 * u) →
      ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 4 * u → r ∣ 2 * u)
    ↔ (∀ a, 1 ≤ a → a < u → Nat.gcd a u = 1 → InCleanClosure u a) :=
  divisibility_iff_full_clean_closure hu hu_odd h3u

/-- 4. Prime Powers (`ω(u) = 1`): unconditional full closure for all odd primes `p` and `m ≥ 1`
satisfying the Kummer–Legendre bound `4 * p^(m-1) ≤ 9 * 2^(p-1)` (in particular all `m ≤ 6`). -/
example {p m : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) (hm1 : 1 ≤ m)
    (hexp : 4 * p ^ (m - 1) ≤ 9 * 2 ^ (p - 1)) :
    ∀ x, 1 ≤ x → x < p ^ m → Nat.gcd x (p ^ m) = 1 → InCleanClosure (p ^ m) x :=
  inCleanClosure_full_of_prime_pow_exp_bound hp hp_odd hm1 hexp

/-- 5. All Odd Semiprimes (`ω(u) = 2`, zero exceptions): unconditional MO #516491 Divisibility
Property for every valid period `q'` with `q' / 2 = q * p` (`q, p ≥ 3` prime). -/
example (n q' q p : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q')
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (hp3 : 3 ≤ p) (hq_half : q' / 2 = q * p) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q' → r ∣ q' :=
  divisibility_of_odd_semiprime n q' q p hn h3 hv hq hq3 hp hp3 hq_half

/-- 6. All Odd Three-Prime Squarefree Moduli (`ω(u) = 3`, zero exceptions): unconditional MO #516491
Divisibility Property for every valid period `q` with `q / 2 = q1 * q2 * p` (`3 ≤ q1 < q2 < p` prime). -/
example (n q q1 q2 p : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hq1 : IsPrime q1) (hq1_3 : 3 ≤ q1) (hq2 : IsPrime q2) (h12 : q1 < q2)
    (hp : IsPrime p) (h23 : q2 < p) (hq_half : q / 2 = q1 * q2 * p) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q :=
  divisibility_of_three_prime n q q1 q2 p hn h3 hv hq1 hq1_3 hq2 h12 hp h23 hq_half

/-- 7. Route 1 (`u = 105 * p`, `φ(u)/u < 1/2`): Sharp CRT joint-density window of length 15. -/
example (c b s : Nat) (hc : Nat.gcd c 105 = 1) :
    ∃ j, j < 15 ∧ Nat.gcd (s + j) 105 = 1 ∧ Nat.gcd (c * (s + j) + b) 105 = 1 :=
  exists_cop105_pair_window_15 c b s hc

/-- 8. Route 1 (`u = 105 * p`): Zero-failure 2-adic lifting (`3 * w ≤ B`, `v2 ≤ 3`). -/
example (w k0 : Nat) (hw_odd : w % 2 = 1) (hw_cop : Nat.gcd w 105 = 1) (hk0_lt : k0 < w) :
    ∃ j e, j < 24 ∧ e ≤ 3 ∧ 2 ^ e ∣ (k0 + j * w) ∧
      Nat.gcd ((k0 + j * w) / 2 ^ e) 105 = 1 ∧ (k0 + j * w) / 2 ^ e < 3 * w :=
  exists_cop105_dyadic_lift_24 w k0 hw_odd hw_cop hk0_lt

/-- 9. Route 1 (`u = 105 * p`): Multi-shift pigeonhole contradiction (`c ∈ {1, 2, 3}`, `8r^2 ≤ 27u`)
beating the `2 * φ(105)/105 = 32/35 < 1` barrier for all primes `r ≥ 67`. -/
example {p r : Nat} (hp : IsPrime p) (hr : IsPrime r) (hr67 : 67 ≤ r)
    (hrp : r < p) (hrcop : Nat.gcd r 105 = 1) (hr2 : 8 * (r * r) ≤ 27 * (105 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (105 * p) = 1 → InCleanClosure (105 * p) x) :
    InCleanClosure (105 * p) r :=
  inCleanClosure_contradict_of_multishift_105_27_8 hp hr hr67 hrp hrcop hr2 hmin

/-- 10. Route 1 (`u = 105 * p`): Unconditional sub-`p` coverage for all primes `11 ≤ p ≤ 353`. -/
example {p : Nat} (hp : IsPrime p) (hp11 : 11 ≤ p) (hp353 : p ≤ 353) :
    ∀ a, 1 ≤ a → a < p → Nat.gcd a (105 * p) = 1 → InCleanClosure (105 * p) a :=
  inCleanClosure_105p_all_lt_p_of_le_353 hp hp11 hp353

/-- 11. Route 1 (`u = 105 * p`): Unconditional `4 * u` cascade step for all `p ≥ 131`, `B ≥ 130`. -/
example {p : Nat} (hp : IsPrime p) (hp131 : 131 ≤ p) : HasFourUStep105 p 130 :=
  hasFourUStep105_unconditional hp hp131

/-- 12. Route 1 (`u = 105 * p`): Unconditional `(18 / 5) * u` cascade step for all `p ≥ 379`, `B ≥ 378`. -/
example {p : Nat} (hp : IsPrime p) (hp379 : 379 ≤ p) : Has18_5Step105 p 378 :=
  has18_5Step105_unconditional hp hp379

/-- 13. Route 1 (`u = 105 * p`): Unconditional `(18 / 5)` multi-shift contradiction (`5r^2 ≤ 18u`, `r ≥ 379`). -/
example {p r : Nat} (hp : IsPrime p) (hr : IsPrime r) (hr379 : 379 ≤ r)
    (hrp : r < p) (hrcop : Nat.gcd r 105 = 1) (hr2 : 5 * (r * r) ≤ 18 * (105 * p))
    (hmin : ∀ x, 1 ≤ x → x < r → Nat.gcd x (105 * p) = 1 → InCleanClosure (105 * p) x) :
    InCleanClosure (105 * p) r :=
  inCleanClosure_contradict_of_multishift_105_18_5 hp hr hr379 hrp hrcop hr2 hmin

/-- 14. Route 1 (`u = 105 * p`, `p > 420`): Single-Hypothesis Full Clean Closure Master Theorem
reducing full closure to ONLY the finite cold-start base `HasColdStart105 p 130`. -/
example {p : Nat} (hp : IsPrime p) (hp421 : 421 ≤ p) (hcold : HasColdStart105 p 130) :
    ∀ a, 1 ≤ a → a < 105 * p → Nat.gcd a (105 * p) = 1 → InCleanClosure (105 * p) a :=
  inCleanClosure_full_of_105p_of_cold_start hp hp421 hcold

/-- 15. Route 1 (`u = 105 * p`, `p > 420`): Single-Hypothesis MO #516491 Divisibility Master Theorem
reducing full divisibility at `q / 2 = 105 * p` to ONLY `HasColdStart105 p 130`. -/
example (n q p : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ (2 * n - 1)) (hv : IsValidPeriod n q)
    (hp : IsPrime p) (hp421 : 421 ≤ p) (hq_half : q / 2 = 105 * p)
    (hcold : HasColdStart105 p 130) :
    ∀ r, IsPrime r → r ∣ (2 * n - 1) → r ≤ 2 * q → r ∣ q :=
  divisibility_of_105p_of_cold_start n q p hn h3 hv hp hp421 hq_half hcold

end OeisA380328.StatementCheck
