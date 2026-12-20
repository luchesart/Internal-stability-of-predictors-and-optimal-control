import FrameBridge
import FrameZeroLoop
import MathlibReal
import FrameCompletePlant

/-! Interpretation of the periodic sign argument on the Mathlib real line.
The time at a phase is read by the floor clock of the physical controller. -/
noncomputable section
namespace PhaseMass.Shared.Frame
open Filter Set Topology
set_option maxHeartbeats 1500000

local instance scalar : FrameZero.Scalar ℝ where
  toBounds := bounds
  mag := abs
  absNN := abs_nonneg
  absGe := le_abs_self
  absOne := abs_one
  absMinus := by simp
  onePos := zero_lt_one
  le := le_of_lt
  lt_of_not_ge := lt_of_not_ge
  le_of_not_gt := le_of_not_gt
  clash := fun h k => (not_lt_of_ge k) h
  lt_le := lt_of_lt_of_le
  le_lt := lt_of_le_of_lt
  antisymm := le_antisymm
  az := add_zero
  za := zero_add
  ac := add_comm
  aa := add_assoc
  add := fun h => add_le_add_right h _
  cancel := fun h => lt_of_add_lt_add_right h
  opp := add_neg_cancel
  zm := zero_mul
  mz := mul_zero
  om := one_mul
  distrib := add_mul
  envelope := by
    intro M q h
    let C := max 0 (M/(1-q))
    refine ⟨C,le_max_left _ _,?_⟩
    have d : M ≤ C*(1-q) := (div_le_iff₀ (sub_pos.mpr h)).mp (le_max_right _ _)
    linarith
  slack := by
    intro x h
    exact ⟨-x/2, by linarith, by linarith⟩
  complete := by
    intro u h
    obtain ⟨v,hv⟩ := h
    have hb : BddAbove (range u) := ⟨v, by rintro _ ⟨i,rfl⟩; exact hv i⟩
    refine ⟨sSup (range u), fun i => le_csSup hb (mem_range_self i), ?_⟩
    intro ε he
    by_contra! h
    have : sSup (range u) ≤ sSup (range u) - ε := by
      apply csSup_le (range_nonempty u)
      rintro _ ⟨i,rfl⟩
      exact le_sub_iff_add_le.mpr (h i)
    linarith

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {H : ℝ}

theorem stamp_limit (hH : 0 < H) (t : ℝ) :
    Tendsto (fun k : ℕ => t+k*H) atTop atTop := by
  refine tendsto_atTop.2 fun u => ?_
  obtain ⟨N,g⟩ := exists_nat_gt ((u-t)/H)
  filter_upwards [eventually_ge_atTop N] with k hk
  have v := (div_lt_iff₀ hH).mp (g.trans_le (Nat.cast_le.mpr hk))
  linarith only [v]

def grid (hH : 0 < H) : FrameZero.Grid ℝ where
  toClock := timeGrid hH
  nonnegative := fun t ht k => add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg k) hH.le)
  cofinal := fun t _ B => eventually_atTop.1 ((stamp_limit hH t).eventually (eventually_ge_atTop B))
  coverTime := by
    intro t ht
    exact ⟨_,_,clock_phase hH ht, (sub_add_cancel t ((⌊t/H⌋₊:ℝ)*H)).symm⟩

namespace Realization
variable (f : Realization H X) (c : Shared) (hH : 0 < H) (fit : ∀ e, c.out 0 e = f.out e)

def loop (f : Realization H X) (c : Shared) (hH : 0 < H)
    (fit : ∀ e, c.out 0 e = f.out e) : FrameZero.Loop ℝ X where
  grid := grid hH
  f := f.sys
  obs := fun t x a => f.obs t (x,a)
  norm := fun x => ‖x‖
  act := fun r x => r • x
  zadd := zero_add _
  zscale := fun r => smul_zero r
  stepAdd := fun x y a b => f.next.map_add (x,a) (y,b)
  obsAdd := fun t x y a b => (f.obs t).map_add (x,a) (y,b)
  stepScale := fun r x a => map_smul f.next r (x,a)
  obsScale := fun r t x a => map_smul (f.obs t) r (x,a)
  stable := f.free_stable
  bounded := f.sensorBound
  tracks := by
    intro ε he
    have h : Tendsto (f.out FrameZero.ones) atTop (𝓝 (1:ℝ)) := by
      rw [←fit]; exact c.tracks 0 zeroAges 1
    have l := h.eventually (Ioi_mem_nhds (show (1:ℝ)-ε < 1 by linarith))
    have u := h.eventually (Iio_mem_nhds (show (1:ℝ) < 1+ε by linarith))
    obtain ⟨b,hb⟩ := eventually_atTop.1 (l.and u)
    exact ⟨b,fun t ht => ⟨sub_lt_iff_lt_add.mp (hb t ht).1,(hb t ht).2⟩⟩

include hH fit in
theorem periodic_of_negative (h : ∃ t, 0 ≤ t ∧ f.out (FrameCore.pulse 0) t < 0) :
    ∃ e : ℕ → ℝ, (∀ i, |e i| = 1) ∧ (∃ m : ℕ, 0 < m ∧ ∀ i, e (i+m) = e i) ∧
      1 < c.error 0 0 e := by
  let L := f.loop c hH fit
  have up : L.UpperError (c.error 0 0) := by
    intro e he b hb
    obtain ⟨s,hs⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hb (c.bounded _ zeroAges _ _ he))
    refine ⟨s,fun t ht => ?_⟩
    change |f.out e t| ≤ b
    simpa only [zero_add,sub_zero,fit] using (hs t ht).le
  exact L.strictly_above up (L.negative h)

#print axioms periodic_of_negative
end Realization
end PhaseMass.Shared.Frame
end
