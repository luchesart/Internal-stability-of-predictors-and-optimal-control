import SevenObjective

/-! Exact optimality for all 21 cases, using the original cost on Mathlib reals. -/
noncomputable section
namespace Seven
open GreedyReal FullRangeFinal Direction
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def value (q : Q) : ℝ := q.n / (q.d : ℝ)

theorem exact_table {r : Row} (hr : r ∈ cases) :
    ∃ v, Settled v 7 1 4 ∧ Best v 7 1 4 r.wait (value r.weight) ∧
      value r.lower < cost v 7 4 1 r.wait (value r.weight) ∧
      cost v 7 4 1 r.wait (value r.weight) < value r.upper ∧
      cost v 7 4 1 r.wait (value r.weight) < value r.mono := by
  obtain ⟨v,a,_,⟨lo,hi,sv⟩,best⟩ := RealModel.Physical.attained (R:=ℝ) r hr
  rw [Intervals.price] at lo hi sv
  refine ⟨v,(Intervals.settled _ _).mp a,?_,lo,hi,sv⟩
  intro z m hz
  have b := best z m ((Intervals.settled _ _).mpr hz)
  rw [Intervals.price,Intervals.price] at b
  exact b

theorem wait_two :
    ∃ v, Settled v 7 1 4 ∧ Best v 7 1 4 2 3 ∧
      (607999999973537:ℝ)/2000000000000 < cost v 7 4 1 2 3 ∧
      cost v 7 4 1 2 3 < (607999999973539:ℝ)/2000000000000 ∧
      cost v 7 4 1 2 3 < 304 := by
  have a := exact_table (r := row10) (by simp [cases])
  norm_num [row10, Row.lower, Row.upper, value] at a ⊢
  exact a

#print axioms exact_table
#print axioms wait_two
end Seven
end
