import ContactTrace
import GainPolynomials

/-!
Connect the scalar orbit kernel to the exact Gain.NoContact predicate
of Theorem 5.2. Only the finite cover needs an exact encoding.
-/

namespace ContactOrbit.Bridge

variable {K W : Type} [Mul K] [OfNat K 1] [Add K] [Neg K] [DecidableEq K]
    [LE W] [Mul W] [OfNat W 1]

private theorem eq_pow (z : ℂ) (k : Nat) :
    ContactOrbit.pow z k = z ^ k := by
  induction k with
  | zero => rw [ContactOrbit.pow, pow_zero]
  | succ k ih => rw [ContactOrbit.pow, ih, pow_succ']

theorem noContact_iff (F : TraceField K W) (e : K → ℂ)
    (one : e 1 = 1) (mul : ∀ x y, e (x*y) = e x * e y)
    (inj : ∀ x y, e x = e y → x = y)
    (order : Nat) (q θ : ℝ) (S : Nat → Prop)
    (start : Nat) (hs : start ≤ 1) (allowed : ∀ k, S k ↔ start ≤ k)
    (rows : List (TraceField.Row K))
    (valid : ∀ r ∈ rows, ‖e r.z‖ = 1 ∧
        e r.d = (Gain.D order q).eval (e r.z) ∧
        e r.b = (Gain.B order q θ).eval (e r.z))
    (cover : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(Gain.D order q).eval z‖ = ‖(Gain.B order q θ).eval z‖ →
      ∃ r ∈ rows, e r.z = z) :
    F.accepts start rows = true ↔ Gain.NoContact order q θ S := by
  have rot (z : ℂ) (hz : ‖z‖ = 1) (x : ℂ) (n : Nat) :
      ‖atLag z x n‖ = ‖x‖ := by
    rw [atLag, eq_pow, norm_mul, norm_pow, hz, one_pow, one_mul]
  simpa only [Gain.NoContact, atLag, eq_pow] using
    F.accepts_iff e one mul inj
      (fun z => (Gain.D order q).eval z) (fun z => (Gain.B order q θ).eval z)
      (fun z => ‖z‖ = 1) (fun z => ‖z‖) rot S start hs allowed rows valid cover

#print axioms ContactOrbit.Bridge.noContact_iff

end ContactOrbit.Bridge
