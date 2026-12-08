import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution

/-- The normalization and formal generating equation of OEIS A232695. -/
def hannaA232695IsSolution (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    PowerSeries.derivative (R := ℚ) A =
      A.subst (PowerSeries.X * (PowerSeries.derivative (R := ℚ) A) ^ 5)

/-- Hanna's divisibility conjecture for all powers of two with exponent greater than one. -/
def wishpool_target_prop : Prop :=
  ∃ A : PowerSeries ℚ, hannaA232695IsSolution A ∧
    (∀ B : PowerSeries ℚ, hannaA232695IsSolution B → B = A) ∧
    ∃ a : ℕ → ℤ,
      (∀ n : ℕ, (n.factorial : ℚ) * PowerSeries.coeff n A = (a n : ℚ)) ∧
      (∀ k n : ℕ, 1 < k → 8 * k - 6 ≤ n → (2 : ℤ) ^ k ∣ a n)
