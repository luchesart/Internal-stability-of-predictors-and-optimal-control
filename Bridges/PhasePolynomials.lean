import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic
noncomputable section
namespace Joint.Phase
open Polynomial
/-- The normalized shifted Euler–Frobenius recurrence, including order zero. -/
def numerator : ℕ → ℝ → Polynomial ℝ
  | 0, _ => 1
  | n + 1, θ =>
    let p := numerator n θ
    C ((n : ℝ) + 1)⁻¹ *
      (X * p.derivative + C θ * p + X * (C ((n : ℝ) + 1 - θ) * p - X * p.derivative))

def zNumerator (n : ℕ) (θ : ℝ) : Polynomial ℝ := reflect n (numerator n θ)

def zDen (n : ℕ) (q : ℝ) : Polynomial ℝ := (X-1)^(n+1) + C (2*q)*X^(n+1)
end Joint.Phase
end
