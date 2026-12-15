import Mathlib.Data.Fintype.Card

/-!
# MathOverflow 513069, Conjecture 1 — proposed statement for independent review

Source: https://mathoverflow.net/questions/513069
Review: https://github.com/lefttosolve2/open-math-agents/issues/240710
Iliya Ravesh (@iliyaaa7), assisted by OpenAI Codex.

These are proposition definitions only. No theorem or proof is asserted here.
The domain of normalization consists of cycles with positive gcd. The all-zero
fixed point has gcd zero and cannot be normalized by division. Positive fixed
points normalize to (1). Conjecture 2 concerns arbitrary orbits and is separate.
-/

namespace PrimitivePeriodReview

def step (a b : ℕ) : ℕ := (a * b) % (a + b)

def Period (u : ℕ → ℕ) (p : ℕ) : Prop := ∀ n, u (n + p) = u n

/-- The sequence need not be injective on one period. -/
def ExactCycle (N : ℕ) (u : ℕ → ℕ) : Prop :=
  0 < N ∧ (∀ n, u (n + 2) = step (u n) (u (n + 1))) ∧
  Period u N ∧ ∀ p, 0 < p → Period u p → N ≤ p

/-- The gcd of exactly one period, characterized by divisibility. -/
def PeriodGcd (N : ℕ) (u : ℕ → ℕ) (g : ℕ) : Prop :=
  (∀ i : Fin N, g ∣ u i.val) ∧
  ∀ d : ℕ, (∀ i : Fin N, d ∣ u i.val) → d ∣ g

/-- Only the cycle before normalization must satisfy the recurrence. -/
def Basis (N : ℕ) (a : Fin N → ℕ) : Prop :=
  ∃ (u : ℕ → ℕ) (g : ℕ), ExactCycle N u ∧ 0 < g ∧ PeriodGcd N u g ∧
    ∀ i, a i = u i.val / g

/-- Infinitely many ordered normalized tuples, as in the source. -/
def InfinitelyManyBases (N : ℕ) : Prop :=
  ∃ f : ℕ → Fin N → ℕ, Function.Injective f ∧ ∀ t, Basis N (f t)

/-- Literal quantifier in Conjecture 1. It includes the exceptional N = 1. -/
def AsAsked : Prop :=
  ∀ N : ℕ, 0 < N → N ≠ 2 → InfinitelyManyBases N

/-- Proposed classification to review separately from the literal conjecture. -/
def Classification : Prop :=
  (∀ N : ℕ, 0 < N → (InfinitelyManyBases N ↔ 3 ≤ N)) ∧
  (∀ a : Fin 1 → ℕ, Basis 1 a ↔ a = fun _ => 1) ∧
  ¬ ∃ u : ℕ → ℕ, ExactCycle 2 u

end PrimitivePeriodReview
