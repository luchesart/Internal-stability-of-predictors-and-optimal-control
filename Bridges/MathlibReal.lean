import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import SevenRealOrder

/-! Interpretation of the complete ordered field used in the standalone
proofs on Mathlib reals. Only the standard algebra and supremum API is used. -/
noncomputable section
namespace Predictors

instance realField : Seven.RealModel.Field ℝ where
  refl := le_refl
  le := le_of_lt
  le_trans := le_trans
  lt_le := lt_of_lt_of_le
  le_lt := lt_of_le_of_lt
  irr := lt_irrefl
  anti := le_antisymm
  splitLe := le_or_gt
  dense := exists_between
  above := exists_gt
  below := exists_lt
  cast_lt := fun _ _ => Nat.cast_lt
  cast_add := Nat.cast_add
  cast_mul := Nat.cast_mul
  cast_sub := fun _ _ h => Nat.cast_sub h
  add_comm := add_comm
  add_assoc := add_assoc
  add_zero := by
    intro x
    change x + ((0:ℕ):ℝ) = x
    simp
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  mul_zero := by
    intro x
    change x * ((0:ℕ):ℝ) = ((0:ℕ):ℝ)
    simp
  mul_one := by
    intro x
    change x * ((1:ℕ):ℝ) = x
    simp
  add_mul := add_mul
  sub_mul := sub_mul
  sub_eq := sub_eq_iff_eq_add
  add_lt := fun _ _ _ => lt_sub_iff_add_lt.symm
  lt_add := fun _ _ _ => sub_lt_iff_lt_add.symm
  sub_lt := fun _ _ _ => sub_lt_iff_lt_add
  lt_sub := fun _ _ _ => lt_sub_iff_add_lt
  div_lt := by
    intro x y z h
    change ((0:ℕ):ℝ) < _ at h
    rw [Nat.cast_zero] at h
    exact div_lt_iff₀ h
  lt_div := by
    intro x y z h
    change ((0:ℕ):ℝ) < _ at h
    rw [Nat.cast_zero] at h
    exact lt_div_iff₀ h
  div_eq := by
    intro x y z h
    change ((0:ℕ):ℝ) < _ at h
    rw [Nat.cast_zero] at h
    exact div_eq_iff (ne_of_gt h)
  mul_nonneg := by
    intro x y hx hy
    change ((0:ℕ):ℝ) ≤ x at hx
    change ((0:ℕ):ℝ) ≤ y at hy
    change ((0:ℕ):ℝ) ≤ x*y
    rw [Nat.cast_zero] at hx hy ⊢
    exact mul_nonneg hx hy
  mul_pos := by
    intro x y hx hy
    change ((0:ℕ):ℝ) < x at hx
    change ((0:ℕ):ℝ) < y at hy
    change ((0:ℕ):ℝ) < x*y
    rw [Nat.cast_zero] at hx hy ⊢
    exact mul_pos hx hy
  add_mono := add_le_add
  sub_mono := fun h k => sub_le_sub h k
  mul_mono := by
    intro x y t ht h
    change ((0:ℕ):ℝ) ≤ t at ht
    rw [Nat.cast_zero] at ht
    exact mul_le_mul_of_nonneg_right h ht

instance realComplete : Seven.RealModel.Complete ℝ where
  sup := by
    intro P h b
    obtain ⟨y,hy⟩ := b
    let S : Set ℝ := {x | P x}
    have hs : S.Nonempty := h
    have hb : BddAbove S := ⟨y,fun {x} hx => hy x hx⟩
    exact ⟨sSup S, fun _ hx => le_csSup hb hx, fun t ht => csSup_le hs fun x hx => ht x hx⟩

#print axioms realField
#print axioms realComplete
end Predictors
end
