import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
noncomputable section
namespace PhaseMass
open Filter Topology Set
def Ages (a : ℕ → ℝ) := ∃ D, ∀ i, a i ∈ Set.Icc (0:ℝ) D
theorem zeroAges : Ages 0 := ⟨0,fun _ => ⟨le_rfl,le_rfl⟩⟩
def UnitError (e : ℕ → ℝ) := ∀ i, |e i| ≤ 1

structure Shared where
  out : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ
  tracks : ∀ a, Ages a → ∀ r : ℝ, Tendsto (out a (fun _ => r)) atTop (𝓝 r)
  bounded : ∀ a, Ages a → ∀ r : ℝ, ∀ e, UnitError e →
    IsBoundedUnder (· ≤ ·) atTop (fun t => |out a (fun i => r+e i) t-r|)

namespace Shared
variable (c : Shared)
def error (a : ℕ → ℝ) (r : ℝ) (e : ℕ → ℝ) :=
  limsup (fun t => |c.out a (fun i => r+e i) t-r|) atTop
def costs : Set ℝ := {x | ∃ a,Ages a ∧ ∃ r e,UnitError e ∧ x=c.error a r e}
def worst := sSup c.costs

/-- Zero initial state and zero measurement age. Time shifts are required
only for the unit pulses. No summability or convolution identity for input
sequences is assumed. The geometric bound is per phase. -/
structure LinearFrames (c : Shared) (H : ℝ) (p : ℝ → ℝ) : Prop where
  linear : ∃ L : (ℕ → ℝ) →ₗ[ℝ] (ℝ → ℝ), ∀ e, c.out 0 e = L e
  causal : ∀ t ∈ Ico 0 H, ∀ i : ℕ, ∀ e f, (∀ j ≤ i, e j = f j) →
    c.out 0 e (t+i*H) = c.out 0 f (t+i*H)
  shift : ∀ t ∈ Ico 0 H, ∀ i j : ℕ, j ≤ i →
    c.out 0 (Pi.single j 1) (t+i*H) = p (t+((i-j:ℕ):ℝ)*H)
  stable : ∀ t ∈ Ico 0 H, ∃ M q : ℝ, 0 ≤ q ∧ q < 1 ∧
    ∀ k : ℕ, |p (t+k*H)| ≤ M * q^k


end Shared
end PhaseMass
end
