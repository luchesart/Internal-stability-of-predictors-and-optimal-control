import FrameObstruction
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Interpretation of the real resolvent on the physical plant coordinates.
The frame state contains the plant vector through a continuous linear map. -/
noncomputable section
namespace PhaseMass.Shared.Frame
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
attribute [local instance] scalar

variable {n : ℕ}
def extVec (x : Fin n → ℝ) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0
def extMat (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :=
  if h : i < n then extVec (A ⟨i,h⟩) else fun _ => 0
def trim (n : ℕ) (x : ℕ → ℝ) (i : Fin n) := x i.val

theorem dot_real (u v : ℕ → ℝ) (k : ℕ) :
    FrameComplete.dot u v k = trim k u ⬝ᵥ trim k v := by
  unfold dotProduct
  induction k with
  | zero =>
    change ((0:ℕ):ℝ) = _
    simp
  | succ k ih =>
    rw [FrameComplete.dot,Fin.sum_univ_castSucc,ih]
    dsimp [trim]
    rw [mul_comm (v k)]

theorem trim_vec (x : Fin n → ℝ) : trim n (extVec x)=x := by
  funext i
  simp [trim,extVec]

theorem mv (A : Matrix (Fin n) (Fin n) ℝ) (v : ℕ → ℝ) :
    trim n (FrameComplete.mat (extMat A) n v) = A *ᵥ trim n v := by
  funext i
  change FrameComplete.dot (extMat A i.val) v n = _
  rw [dot_real,extMat,dif_pos i.isLt,trim_vec]
  rfl

theorem positive_zero (A : Matrix (Fin n) (Fin n) ℝ) (B C : Fin n → ℝ)
    {s : ℝ} (pos : 0 < s) (inv : IsUnit (s • 1 - A).det)
    (hz : C ⬝ᵥ (s • 1 - A)⁻¹.mulVec B = 0) :
    FrameComplete.PositiveZero n (extMat A) (extVec B) (extVec C) s
      (extMat (s • 1 - A)⁻¹) := by
  refine ⟨?_,?_,?_⟩
  · change ((0:ℕ):ℝ) < s
    rwa [Nat.cast_zero]
  · intro v i hi
    let J := (s • 1 - A)⁻¹
    have e : J *ᵥ ((s • 1 - A) *ᵥ trim n v) = trim n v := by
      rw [mulVec_mulVec,nonsing_inv_mul _ inv,one_mulVec]
    rw [sub_mulVec,smul_mulVec_assoc,one_mulVec,mulVec_sub,mulVec_smul] at e
    have t := congrFun e (⟨i,hi⟩ : Fin n)
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at t
    change trim n (FrameComplete.mat (extMat J) n v) ⟨i,hi⟩ * s =
      trim n v ⟨i,hi⟩ + trim n (FrameComplete.mat (extMat J) n (FrameComplete.mat (extMat A) n v)) ⟨i,hi⟩
    rw [mv,mv,mv,mul_comm]
    exact sub_eq_iff_eq_add.mp t
  · rw [dot_real,trim_vec,mv,trim_vec,hz]
    exact (show ((0:ℕ):ℝ)=0 from Nat.cast_zero).symm

namespace Realization
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {H : ℝ}
theorem matrix_obstruction (f : Realization H X) (c : Shared) (hH : 0 < H)
    (fit : ∀ e, c.out 0 e = f.out e)
    (A : Matrix (Fin n) (Fin n) ℝ) (B C : Fin n → ℝ) {s : ℝ}
    (pos : 0 < s) (inv : IsUnit (s • 1 - A).det)
    (hz : C ⬝ᵥ (s • 1 - A)⁻¹.mulVec B = 0)
    (P : FrameComplete.Motion n (extMat A) (extVec B))
    (sensor : ∀ t, 0 ≤ t → f.out (FrameCore.pulse 0) t = C ⬝ᵥ trim n (P.x t))
    (pr : X →L[ℝ] (Fin n → ℝ))
    (state : ∀ k : ℕ, trim n (P.x (k*H)) = pr (f.sys.state (FrameCore.pulse 0) k)) :
    ∃ e : ℕ → ℝ, (∀ i, |e i| = 1) ∧ (∃ m : ℕ, 0 < m ∧ ∀ i, e (i+m) = e i) ∧
      1 < c.error 0 0 e := by
  let L := f.loop c hH fit
  have p := positive_zero A B C pos inv hz
  have nz : ¬ ∀ t : ℝ, ((0:ℕ):ℝ) ≤ t → P.output (extVec C) t = ((0:ℕ):ℝ) := by
    intro g
    rw [Nat.cast_zero] at g
    have ph : L.grid.phase 0 := ⟨le_rfl,hH⟩
    apply (L.row 0 ph).nonzero
    intro k
    change f.out (FrameCore.pulse 0) (0+k*H) = 0
    have ht : (0:ℝ) ≤ 0+k*H := L.grid.nonnegative 0 ph k
    have e := g _ ht
    rw [FrameComplete.Motion.output,dot_real,trim_vec] at e
    exact (sensor _ ht).trans e
  have co : ∀ i, i < n → FrameComplete.Tends (fun k : ℕ => P.x (k*H) i) ((0:ℕ):ℝ) := by
    intro i hi
    let W := fun x => pr x ⟨i,hi⟩
    let Y := fun (_ : ℝ) (x : X) (_ : ℝ) => W x
    have bound (x : X) : |W x| ≤ ‖pr‖ * ‖x‖ := by
      rw [←Real.norm_eq_abs]
      exact (norm_le_pi_norm (pr x) ⟨i,hi⟩).trans (pr.le_opNorm _)
    obtain ⟨M,q,_,hq,h1,hb⟩ := f.sys.response_decay bounds (fun x => ‖x‖) abs
      f.free_stable Y (fun _ => True) ‖pr‖ |W 0| (norm_nonneg _) (fun _ _ => le_rfl) (fun _ _ => bound)
    apply FrameComplete.tends_zero
    intro ε he
    change ((0:ℕ):ℝ) < ε at he
    rw [Nat.cast_zero] at he
    obtain ⟨N,u⟩ := FrameZero.vanishes (fun k => W (f.sys.state (FrameCore.pulse 0) k))
      hq h1 (hb 0 trivial) ε he
    refine ⟨N,fun k hk => ?_⟩
    change FrameComplete.abs (trim n (P.x (k*H)) ⟨i,hi⟩) < ε
    rw [state]
    have e : ∀ x : ℝ, FrameComplete.abs x = |x| := by
      intro x
      unfold FrameComplete.abs
      change (if ((0:ℕ):ℝ) ≤ x then x else ((0:ℕ):ℝ)-x) = |x|
      rw [Nat.cast_zero]
      split
      next h => exact (abs_of_nonneg h).symm
      next h => rw [zero_sub,abs_of_neg (not_le.mp h)]
    rw [e]
    exact u _ hk
  have small : ∀ b ε : ℝ, ((0:ℕ):ℝ) < ε → ∃ t, b ≤ t ∧
      FrameComplete.abs (P.output (FrameComplete.pull (extVec C) (extMat (s • 1 - A)⁻¹) n) t) < ε := by
    intro b ε he
    have h := FrameComplete.dot_tends (q:=fun k : ℕ => P.x (k*H)) (x:=fun _ => ((0:ℕ):ℝ))
      (FrameComplete.pull (extVec C) (extMat (s • 1 - A)⁻¹) n) co
    have dz : FrameComplete.dot (FrameComplete.pull (extVec C) (extMat (s • 1 - A)⁻¹) n) (fun _ => ((0:ℕ):ℝ)) n = ((0:ℕ):ℝ) := FrameComplete.dot_zero _ _
    rw [dz] at h
    obtain ⟨j,u⟩ := FrameComplete.small_abs h he
    obtain ⟨D,v⟩ := Filter.eventually_atTop.1 ((stamp_limit hH 0).eventually (Filter.eventually_ge_atTop b))
    refine ⟨((D+j:ℕ):ℝ)*H,?_,u (D+j) (by omega)⟩
    simpa using v (D+j) (by omega)
  obtain ⟨t,ht,neg⟩ := P.negative_by_return p nz small
  change ((0:ℕ):ℝ) ≤ t at ht
  change P.output (extVec C) t < ((0:ℕ):ℝ) at neg
  rw [Nat.cast_zero] at ht neg
  rw [FrameComplete.Motion.output,dot_real,trim_vec] at neg
  exact f.periodic_of_negative c hH fit ⟨t,ht,by rwa [sensor _ ht]⟩

#print axioms matrix_obstruction
end Realization
end PhaseMass.Shared.Frame
end
