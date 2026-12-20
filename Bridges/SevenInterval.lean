import MathlibReal
import SevenIntegralField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A direct comparison with Mathlib's interval integral at every continuous
real function. Each tagged subinterval has an arbitrary tag and length. -/
noncomputable section
namespace Seven.Intervals
open RealModel RealModel.AbArea MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem abs_cast (x : ℝ) : RealModel.Physical.abs x = |x| := by
  unfold RealModel.Physical.abs
  change (if ((0:ℕ):ℝ) ≤ x then x else ((0:ℕ):ℝ)-x) = |x|
  rw [Nat.cast_zero]
  split
  next h => exact (abs_of_nonneg h).symm
  next h => rw [zero_sub,abs_of_neg (not_le.mp h)]

theorem estimate {g : ℝ → ℝ} (hg : Continuous g) {m t z u : ℝ}
    (loc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      dist x y ≤ m → dist |g x| |g y| ≤ u) (h : Tagged g m t z) :
    |(∫ x in (0:ℝ)..t, |g x|) - z| ≤ u*t := by
  induction h with
  | start =>
    change |(∫ x in (0:ℝ)..((0:ℕ):ℝ), |g x|) - ((0:ℕ):ℝ)| ≤ u*((0:ℕ):ℝ)
    rw [Nat.cast_zero]
    simp
  | @next s t z q v _ hs hq hqt ht mesh hv ih =>
    have st := hq.trans hqt
    have hg' := hg.abs
    have val := (Physical.mag_iff _ _ _).mp hv
    rw [abs_cast] at val
    change ((0:ℕ):ℝ) ≤ s at hs
    change t ≤ ((1:ℕ):ℝ) at ht
    change v = |g q - ((0:ℕ):ℝ)| at val
    rw [Nat.cast_zero] at hs val
    rw [Nat.cast_one] at ht
    rw [_root_.sub_zero] at val
    have step : |(∫ x in s..t, |g x|) - v*(t-s)| ≤ u*(t-s) := by
      have bound : ∀ x ∈ Set.uIoc s t, ‖|g x| - v‖ ≤ u := by
        intro x hx
        rw [Set.uIoc_of_le st] at hx
        have nearby : dist x q ≤ m := by
          rw [Real.dist_eq,abs_le]
          exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
        rw [val,←dist_eq_norm]
        exact loc x ⟨hs.trans hx.1.le,hx.2.trans ht⟩ q ⟨hs.trans hq,hqt.trans ht⟩ nearby
      have e := intervalIntegral.norm_integral_le_of_norm_le_const bound
      rw [intervalIntegral.integral_sub (hg'.intervalIntegrable s t)
        (intervalIntegrable_const),intervalIntegral.integral_const,smul_eq_mul,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr st),mul_comm (t-s)] at e
      exact e
    rw [←intervalIntegral.integral_add_adjacent_intervals
        (hg'.intervalIntegrable 0 s) (hg'.intervalIntegrable s t),add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add ih step).trans (by linarith))

theorem integral {g : ℝ → ℝ} (hg : Continuous g) :
    AbsoluteIntegral g (∫ x in (0:ℝ)..1, |g x|) := by
  intro ε he
  change ((0:ℕ):ℝ) < ε at he
  rw [Nat.cast_zero] at he
  obtain ⟨δ,hd,d⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Set.Icc (0:ℝ) 1)
      hg.abs.continuousOn) (ε/2) (by linarith)
  refine ⟨δ,by change ((0:ℕ):ℝ) < δ; rw [Nat.cast_zero]; exact hd,?_⟩
  intro m z mm e
  have b := estimate hg (u:=ε/2) (fun x a y b c => d x a y b (c.trans mm)) e
  change |(∫ x in (0:ℝ)..((1:ℕ):ℝ), |g x|) - z| ≤ (ε/2)*((1:ℕ):ℝ) at b
  rw [Nat.cast_one,mul_one] at b
  obtain ⟨l,r⟩ := abs_le.mp b
  exact ⟨by linarith, by linarith⟩
#print axioms integral
end Seven.Intervals
end
