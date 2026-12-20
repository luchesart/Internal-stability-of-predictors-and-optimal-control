import FrameSign
import FrameProjection

/-! A physical plant in integrated coordinates. Only its one projected
coordinate at the frame starts needs a bounded state observation. -/
noncomputable section
namespace PhaseMass.Shared.Frame
open Filter Set Topology
attribute [local instance] scalar
set_option maxHeartbeats 1500000
private theorem abs_eq (x : ℝ) : FrameComplete.abs x = |x| := by
  unfold FrameComplete.abs
  change (if ((0:ℕ):ℝ) ≤ x then x else ((0:ℕ):ℝ)-x) = |x|
  rw [Nat.cast_zero]
  split
  next h => exact (abs_of_nonneg h).symm
  next h => rw [zero_sub,abs_of_neg (not_le.mp h)]

namespace Realization
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {H : ℝ}
variable (f : Realization H X) (c : Shared) (hH : 0 < H) (fit : ∀ e, c.out 0 e = f.out e)
variable {n : ℕ} {A J : FrameComplete.Matrix ℝ} {B C : FrameComplete.Vector ℝ}
  {a : ℝ} (P : FrameComplete.Motion n A B) (p : FrameComplete.PositiveZero n A B C a J)
  (output : ∀ t, 0 ≤ t → f.out (FrameCore.pulse 0) t = P.output C t)
  (W : X → ℝ) {K : ℝ} (hK : 0 ≤ K) (bounded : ∀ x, |W x| ≤ K * ‖x‖)
  (observed : ∀ k : ℕ,
    P.output (FrameComplete.pull C J n) (0+k*H) = W (f.sys.state (FrameCore.pulse 0) k))

include hH fit p output hK bounded observed in
theorem obstruction :
    ∃ e : ℕ → ℝ, (∀ i, |e i| = 1) ∧ (∃ m : ℕ, 0 < m ∧ ∀ i, e (i+m) = e i) ∧
      1 < c.error 0 0 e := by
  let L := f.loop c hH fit
  have nz : ¬ ∀ t : ℝ, ((0:ℕ):ℝ) ≤ t → P.output C t = ((0:ℕ):ℝ) := by
    intro g
    rw [Nat.cast_zero] at g
    have ph : L.grid.phase 0 := ⟨le_rfl,hH⟩
    apply (L.row 0 ph).nonzero
    intro k
    change f.out (FrameCore.pulse 0) (0+k*H) = 0
    have ht : (0:ℝ) ≤ 0+k*H := L.grid.nonnegative 0 ph k
    exact (output _ ht).trans (g _ ht)
  let Y := fun (_ : ℝ) (x : X) (_ : ℝ) => W x
  obtain ⟨M,q,_,hq,h1,hb⟩ := f.sys.response_decay bounds (fun x => ‖x‖) abs
    f.free_stable Y (fun _ => True) K |W 0| hK (fun _ _ => le_rfl) (fun _ _ => bounded)
  have small : ∀ b ε : ℝ, ((0:ℕ):ℝ) < ε → ∃ t, b ≤ t ∧
      FrameComplete.abs (P.output (FrameComplete.pull C J n) t) < ε := by
    intro b ε he
    rw [Nat.cast_zero] at he
    obtain ⟨N,u⟩ := FrameZero.vanishes (fun i => W (f.sys.state (FrameCore.pulse 0) i))
      hq h1 (hb 0 trivial) ε he
    obtain ⟨D,v⟩ := eventually_atTop.1 ((stamp_limit hH 0).eventually (eventually_ge_atTop b))
    refine ⟨0+((D+N:ℕ):ℝ)*H, v (D+N) (by omega),?_⟩
    rw [abs_eq,observed]
    exact u _ (by omega)
  obtain ⟨t,ht,neg⟩ := P.negative_by_return p nz small
  change ((0:ℕ):ℝ) ≤ t at ht
  change P.output C t < ((0:ℕ):ℝ) at neg
  rw [Nat.cast_zero] at ht neg
  exact f.periodic_of_negative c hH fit ⟨t,ht,by rwa [output _ ht]⟩

include hH fit p output hK bounded observed in
theorem nonattainment (finiteGain : BddAbove c.costs) : 1 < c.worst := by
  obtain ⟨e,he,_,h⟩ := f.obstruction c hH fit P p output W hK bounded observed
  exact h.trans_le (le_csSup finiteGain ⟨0,zeroAges,0,e,fun i => (he i).le,rfl⟩)

#print axioms obstruction
#print axioms nonattainment
end Realization
end PhaseMass.Shared.Frame
end
