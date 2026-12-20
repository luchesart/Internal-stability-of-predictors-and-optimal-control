import SevenInterval
/-! Cost definitions on Mathlib reals. GreedyReal keeps the interval-integral
formulation distinct from the Std prefix sums in TenGreedyBuild. -/
noncomputable section
namespace GreedyReal
open Finset MeasureTheory intervalIntegral
def pref (v : ℕ → ℝ) (N : ℕ) := ∑ i ∈ range N, v i
def position (v : ℕ → ℝ) (x H : ℝ) (i : ℕ) :=
  x - H * (pref v i + v i / 2)

/-- Acceleration K*u is negative as the speed towards the target increases. -/
def force (v : ℕ → ℝ) (H : ℝ) (i : ℕ) := (v i-v (i+1))/H

def path (v : ℕ → ℝ) (x H : ℝ) (i : ℕ) (t : ℝ) :=
  position v x H i - v i*t - (v (i+1)-v i)/(2*H)*t^2

def errorArea (v : ℕ → ℝ) (N : ℕ) (x H w : ℝ) :=
  (∫ _t in (0:ℝ)..w, |x|) + ∑ i ∈ range N, ∫ t in (0:ℝ)..H, |path v x H i t|

def commandArea (v : ℕ → ℝ) (N : ℕ) (H : ℝ) :=
  ∑ i ∈ range N, ∫ _t in (0:ℝ)..H, |force v H i|

def cost (v : ℕ → ℝ) (N : ℕ) (x H w α : ℝ) :=
  errorArea v N x H w ^ 2 + α * commandArea v N H ^ 2


end GreedyReal
namespace FullRangeFinal
open GreedyReal
structure Settled (v : ℕ → ℝ) (N : ℕ) (c x : ℝ) : Prop where
  start : v 0 = 0
  stop : ∀ i ≥ N, v i = 0
  mass : pref v N = x
  step : ∀ i, |v (i+1)-v i| ≤ c


end FullRangeFinal
namespace Direction
open GreedyReal FullRangeFinal
def Best (v : ℕ → ℝ) (N : ℕ) (c x w α : ℝ) : Prop :=
  ∀ (z : ℕ → ℝ) (M : ℕ), Settled z M c x →
    cost v N x 1 w α ≤ cost z M x 1 w α


end Direction
namespace Seven.Intervals
open RealModel RealModel.AbArea Finset MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem pref (v : ℕ → ℝ) (N : ℕ) : prefixSum v N = GreedyReal.pref v N := by
  induction N with
  | zero => change ((0:ℕ):ℝ) = _; simp [GreedyReal.pref]
  | succ n ih => rw [prefixSum,ih,GreedyReal.pref,GreedyReal.pref,sum_range_succ]

theorem settled (v : ℕ → ℝ) (N : ℕ) :
    Physical.Admissible v N ↔ FullRangeFinal.Settled v N 1 4 := by
  constructor
  · intro h
    refine ⟨h.start.trans (show ((0:ℕ):ℝ)=0 from Nat.cast_zero),fun i hi => (h.stop i hi).trans (show ((0:ℕ):ℝ)=0 from Nat.cast_zero),?_,?_⟩
    · rw [←pref]
      norm_num [h.mass]
    intro i
    have d := h.step i
    rw [abs_cast] at d
    exact d.trans_eq (show ((1:ℕ):ℝ)=1 from Nat.cast_one)
  intro h
  refine ⟨h.start.trans (show ((0:ℕ):ℝ)=0 from Nat.cast_zero).symm,fun i hi => (h.stop i hi).trans (show ((0:ℕ):ℝ)=0 from Nat.cast_zero).symm,?_,?_⟩
  · rw [pref]
    norm_num [h.mass]
  intro i
  rw [abs_cast]
  exact (h.step i).trans_eq (show ((1:ℕ):ℝ)=1 from Nat.cast_one).symm

theorem paths (v : ℕ → ℝ) (i : ℕ) :
    Physical.path v i = GreedyReal.path v 4 1 i := by
  funext t
  norm_num [Physical.path,Physical.position,GreedyReal.path,GreedyReal.position,pref,pow_two]

theorem price (v : ℕ → ℝ) (N : ℕ) (w l : ℝ) :
    Physical.cost v N w l = GreedyReal.cost v N 4 1 w l := by
  have E : AbArea.area v N w = GreedyReal.errorArea v N 4 1 w := by
    change ((4:ℕ):ℝ)*w + prefixSum (AbArea.piece v) N = _
    rw [pref,GreedyReal.pref,GreedyReal.errorArea,intervalIntegral.integral_const,smul_eq_mul]
    congr 1
    · norm_num [mul_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hi := Physical.path_integral v i
    rw [paths] at hi
    apply AbArea.unique hi
    apply integral
    unfold GreedyReal.path
    exact ((continuous_const.sub (continuous_const.mul continuous_id')).sub
      (continuous_const.mul (continuous_id'.pow 2)))
  have U : Physical.commandArea v N = GreedyReal.commandArea v N 1 := by
    rw [Physical.commandArea,pref,GreedyReal.pref,GreedyReal.commandArea]
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_cast,intervalIntegral.integral_const,smul_eq_mul]
    simp [GreedyReal.force,Physical.force]
  rw [Physical.cost,E,U,RealModel.score,GreedyReal.cost,pow_two,pow_two]

#print axioms price
end Seven.Intervals
end
