import Mathlib.Data.Real.Sqrt
import ClockSix
import ClockDeadline
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
The notation of Appendix K.1 on the reals. In the independent kernel
the half-speed is stored as w, and all integer multiples use addition.
-/
noncomputable section
namespace IntervalReal
set_option autoImplicit false

def laws : IntervalGeometry.Laws ℝ where
  assoc := add_assoc
  comm := add_comm
  zero := add_zero
  inverse := by intro a; exact add_neg_cancel a
  refl := le_refl
  trans := fun h k => le_trans h k
  antisymm := fun h k => le_antisymm h k
  total := le_total
  mono := fun h c => add_le_add h (le_refl c)
  left := mul_add
  right := add_mul
  unit := one_mul
  positive := fun h k => mul_le_mul_of_nonneg_left k h
  quotient := by
    intro a b ha hab hb
    have p : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
    exact ⟨div_nonneg ha p.le, (div_le_one p).mpr hab, div_mul_cancel₀ _ hb⟩

attribute [local instance] laws

theorem scalar (n : ℕ) (x : ℝ) : IntervalGeometry.scale n x = (n : ℝ) * x := by
  induction n with
  | zero => simp [IntervalGeometry.scale]
  | succ n ih =>
    rw [IntervalGeometry.scale, ih, Nat.cast_succ, add_mul, one_mul]

theorem sum_range (a : ℕ → ℝ) (m : ℕ) :
    IntervalGeometry.sum a m = ∑ j ∈ Finset.range m, a (j+1) := by
  induction m with
  | zero => simp [IntervalGeometry.sum]
  | succ m ih => rw [IntervalGeometry.sum, ih, Finset.sum_range_succ]

theorem triangular (m : ℕ) :
    (IntervalGeometry.tri m : ℝ) = (m : ℝ) * ((m : ℝ)+1) / 2 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (IntervalGeometry.twice_tri m)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h
  linarith

theorem strip_length (m i : ℕ) (hp : 1 ≤ i) (hi : i ≤ m) :
    IntervalGeometry.Bound (1 : ℝ) m i =
      ((i : ℝ)*((i : ℝ)-1) + ((m : ℝ)-(i : ℝ))*((m : ℝ)-(i : ℝ)+1))/2 := by
  rw [IntervalGeometry.bound_units, scalar, mul_one, IntervalGeometry.count_tri m i hi,
      Nat.cast_add, triangular, triangular, Nat.cast_sub hp, Nat.cast_sub hi, Nat.cast_one]
  ring

/-- The suffix constraints after recovering the velocity from the next
sample. The suffix is indexed by 1 through m. -/
theorem suffix (x v s : ℝ) (m : ℕ) :
    ExactClock.CanFinish 1 x (v/2) s m ↔
      ∃ a : ℕ → ℝ, (∀ j, 1 ≤ j → j ≤ m → |a j| ≤ 1) ∧
        s + (∑ j ∈ Finset.range m, a (j+1)) = -v ∧
        (∑ j ∈ Finset.range m, ((j : ℝ)+1)*a (j+1)) = x + v/2 := by
  rw [ExactClock.reachable]
  unfold IntervalGeometry.Reach ExactClock.pulse
  apply exists_congr
  intro a
  simp only [abs_le, sum_range, scalar, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨ha,hv,hx⟩
    exact ⟨ha, by linarith only [hv], hx⟩
  · rintro ⟨ha,hv,hx⟩
    exact ⟨ha, by linarith only [hv], hx⟩

/-- A single test in the notation of the article. -/
def test (r s : ℝ) (m i : ℕ) : Prop :=
  |r^2 + (i : ℝ)*s| + ((i : ℝ)+1/2)*r ≤
      ((i : ℝ)*((i : ℝ)-1) + ((m : ℝ)-(i : ℝ))*((m : ℝ)-(i : ℝ)+1))/2

theorem all_tests (r s : ℝ) (m : ℕ) :
    ExactClock.test 1 (r^2) (r/2) s m ↔ ∀ i, 1 ≤ i → i ≤ m → test r s m i := by
  unfold ExactClock.test
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro hi
  unfold test
  have aux (t p q : ℝ) : t + p ≤ q ∧ -t + p ≤ q ↔ |t| + p ≤ q := by
    conv => rhs; rw [← le_sub_iff_add_le, abs_le]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]
  have coeff : r/2 + (i:ℝ)*(r/2+r/2) = ((i:ℝ)+1/2)*r := by ring
  simp only [scalar, strip_length m i hp hi, coeff, aux]

/-- The minimum can be taken over the integers m ≥ 2 without dropping
any feasible controller. The first hold precedes these m holds. -/
theorem policy_iff (r : ℝ) (hr : 0 < r) (m : ℕ) :
    ExactClock.Policy 1 (r^2) (r/2) m ↔
      2 ≤ m ∧ ∃ s : ℝ, |s| ≤ 1 ∧ ∀ i, 1 ≤ i → i ≤ m → test r s m i := by
  have hrw : 0 < r/2 := by positivity
  have hra : 0 < r^2 := by positivity
  have iff_of (hm : 2 ≤ m) := ExactClock.policy_test (1:ℝ) (r^2) (r/2) m
    zero_le_one hra.le hra.ne' hrw.le hm
  constructor
  · intro p
    have hm := ExactClock.at_least_three (1:ℝ) (r^2) (r/2) m
      zero_le_one hra.le hrw.le hrw.ne' p
    obtain ⟨s,hs,hh⟩ := (iff_of hm).mp p
    exact ⟨hm,s,abs_le.mpr hs,(all_tests r s m).mp hh⟩
  · rintro ⟨hm,s,hs,hh⟩
    exact (iff_of hm).mpr ⟨s,abs_le.mp hs,(all_tests r s m).mpr hh⟩

/-- Exact optimum for the article’s delay-free example. -/
theorem six (m : ℕ) :
    ExactClock.Policy (1:ℝ) ((23/20)^2) ((23/20)/2) m ↔ 6 ≤ m+1 := by
  have B : IntervalGeometry.scale 400 (1/400 : ℝ) = 1 := by rw [scalar]; norm_num
  have X : IntervalGeometry.scale 529 (1/400 : ℝ) = (23/20)^2 := by rw [scalar]; norm_num
  have W : IntervalGeometry.scale 230 (1/400 : ℝ) = (23/20)/2 := by rw [scalar]; norm_num
  have h := ClockSix.six (1/400 : ℝ) (by norm_num) (by norm_num) m
  rwa [B,X,W] at h

/- Separate Mathlib specialization of the continuous deadline result.
The standalone proof and its axiom audit do not depend on this file. -/
local instance ordinary : IntervalScalar.Ordinary ℝ where
  one_nonneg := zero_le_one
  one_nonzero := one_ne_zero
  right_unit := mul_one
  product := fun ha hb => mul_ne_zero ha hb
  divide := fun x _ _ hy => div_mul_cancel₀ x hy

theorem clock_arch : IntervalBrake.Archimedean ℝ := by
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt x
  refine ⟨n,?_⟩
  rw [IntervalScalar.number,scalar,mul_one]
  exact hn.le

theorem deadline (r : ℝ) (hr : 0 < r) :
    ∃ k L : ℕ, IntervalBrake.brake_at r k ∧
      (∀ j, IntervalBrake.brake_at r j → k ≤ j) ∧ k ≤ L ∧ L ≤ k+2 ∧ 3 ≤ L ∧
      ∀ T : ℝ, ClockRest.meets r T ↔ (L:ℝ) ≤ T := by
  obtain ⟨k,L,b,m,d,u,e,h⟩ := ClockRest.deadline_arch clock_arch r hr.le hr.ne'
  refine ⟨k,L,b,m,d,u,e,fun T => ?_⟩
  rw [h T,IntervalScalar.number,scalar,mul_one]

theorem exact_deadline (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (T : ℝ) :
    ClockRest.meets ((p:ℝ)/(q:ℝ)) T ↔ (ClockTwo.minimum p q : ℝ) ≤ T := by
  simpa only [IntervalScalar.frac,IntervalScalar.number,scalar,mul_one] using
    ClockRest.two_tests clock_arch p q hp hq T

/-- The order characterization of the integer ceiling in Corollary 9.3. -/
theorem brake_ceil (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    IntervalBrake.brake_at r j ↔ ⌈(1 + Real.sqrt 6)*r⌉₊ ≤ j := by
  have rad : Real.sqrt (6*(r*r)) = Real.sqrt 6 * r := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6), Real.sqrt_mul_self hr]
  rw [Nat.ceil_le, add_mul, one_mul, add_comm r, ← le_sub_iff_add_le,
      ← rad, Real.sqrt_le_iff, sub_nonneg]
  simp only [IntervalBrake.brake_at, IntervalScalar.number, scalar, mul_one, sub_eq_add_neg, sq]
  norm_num

/-- At the last candidate deadline a silent first command passes every strip. -/
theorem silent {r : ℝ} (hr : 0 < r) (i : ℕ) :
    test r 0 (⌈(1 + Real.sqrt 6)*r⌉₊ + 1) i := by
  let k := ⌈(1 + Real.sqrt 6)*r⌉₊
  have br := ((brake_ceil r hr.le k).mpr le_rfl).2
  simp only [IntervalScalar.number, scalar, mul_one] at br
  norm_num at br
  have small : (2:ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
  have size : 3*r ≤ (k:ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : 3 ≤ 1 + Real.sqrt 6) hr.le)
      (Nat.le_ceil _)
  change test r 0 (k+1) i
  rw [test, mul_zero, add_zero, abs_of_nonneg (sq_nonneg r), Nat.cast_add, Nat.cast_one]
  linarith only [sq_nonneg (2*(i:ℝ) - (k:ℝ) - 2 - r), size, br]

/-- Continuous minimum and the exact joint strip test on Mathlib reals. -/
theorem corollary9_3 (r : ℝ) (hr : 0 < r) :
    let k := ⌈(1 + Real.sqrt 6)*r⌉₊
    ∃ L : ℕ, max 3 k ≤ L ∧ L ≤ k+2 ∧
      (∀ T : ℝ, ClockRest.meets r T ↔ (L:ℝ) ≤ T) ∧
      (∀ m : ℕ, L ≤ m+1 ↔ 2 ≤ m ∧ ∃ s : ℝ, |s| ≤ 1 ∧
        ∀ i, 1 ≤ i → i ≤ m → test r s m i) ∧
      (∀ i, 1 ≤ i → i ≤ k+1 → test r 0 (k+1) i) := by
  let k := ⌈(1 + Real.sqrt 6)*r⌉₊
  obtain ⟨j,L,b,m,d,u,e,h⟩ := ClockRest.all_times r hr.le hr.ne' clock_arch
  have eq : j = k := le_antisymm (m _ ((brake_ceil r hr.le k).mpr le_rfl))
    ((brake_ceil r hr.le j).mp b)
  subst j
  refine ⟨L, max_le e d, u, fun T => ?_, fun n => ?_, fun i _ _ => silent hr i⟩
  · simpa only [IntervalScalar.number, scalar, mul_one] using ClockRest.criteria clock_arch h T
  · have z : ClockRest.phase (0:ℝ) := ⟨le_rfl, zero_le_one, zero_ne_one⟩
    rw [← h (n+1) 0 z, ClockRest.iff_policy _ _ _ z, ← policy_iff r hr n, sq]
    norm_num [IntervalScalar.number, scalar]

theorem sharp :
    ⌈(1 + Real.sqrt 6)*(23/20)⌉₊ = 4 ∧
      ∀ T : ℝ, ClockRest.meets (23/20 : ℝ) T ↔ 6 ≤ T := by
  constructor
  · have c := brake_ceil (23/20 : ℝ) (by norm_num)
    have h : ⌈(1 + Real.sqrt 6)*(23/20)⌉₊ ≤ 4 := (c 4).mp (by
      norm_num [IntervalBrake.brake_at,IntervalScalar.number,scalar])
    have g : ¬ ⌈(1 + Real.sqrt 6)*(23/20)⌉₊ ≤ 3 := mt (c 3).mpr (by
      norm_num [IntervalBrake.brake_at,IntervalScalar.number,scalar])
    omega
  · intro T
    have e : ClockTwo.minimum 23 20 = 6 := congrArg Prod.snd ClockTwo.examples.2.2
    have t := exact_deadline 23 20 (by decide) (by decide) T
    rw [e] at t
    norm_num at t
    exact t

#print axioms corollary9_3
#print axioms sharp

#print axioms deadline
#print axioms exact_deadline
#print axioms six
#print axioms suffix
#print axioms policy_iff
end IntervalReal
