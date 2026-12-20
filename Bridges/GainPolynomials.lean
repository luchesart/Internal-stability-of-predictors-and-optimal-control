import PhasePolynomials
import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace Gain
open Polynomial Joint.Phase
def D (n : ℕ) (q : ℝ) : ℂ[X] := (zDen n q).map (algebraMap ℝ ℂ)
def B (n : ℕ) (q θ : ℝ) : ℂ[X] := Polynomial.C (q:ℂ) * X *
  (zNumerator n θ).map (algebraMap ℝ ℂ)

def NoContact (n : ℕ) (q θ : ℝ) (S : ℕ → Prop) :=
  ∀ ν, S ν → ∀ z : ℂ, ‖z‖=1 → z^ν * (D n q).eval z ≠ (B n q θ).eval z
end Gain
end
