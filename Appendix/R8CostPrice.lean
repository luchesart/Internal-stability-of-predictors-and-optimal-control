import PriceSupremum
import LPriceFinal

namespace Steer.Schedule.Price.Concrete
open Seven.RealModel Seven.RealModel.Field
open ClockReal (Real)
open FrameComplete (power)
open AbArea (Band)
open ReplayCost ReplayCost.Physical ReplayCost.Physical.CostLaw
open SmoothArea Motion
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
noncomputable section
variable {n : Nat} {H Q τ D r a b C : Real} {d z : Row} {f : Policy}

/-- No restriction on the history. Even for a noncausal policy,
the same full record is admissible for some bounded history. -/
theorem finiteHistoryRecord (hp : 0<H) {hist : Real → Real}
    (obs : Data n H τ d f hist z) :
    ∃ h, Bounded h ∧ Data n H τ d f h z := by
   classical
   obtain ⟨N,l⟩ := FrameComplete.Clock.unbounded hp τ
   obtain ⟨B,bn,hi⟩ := ReplayCost.finiteBound z N
   let h (t : Real) := if Band (hist t) B then hist t else 0
   refine ⟨h,⟨B,fun t => ?_⟩,fun i => ⟨fun t => ?_,(obs i).2⟩⟩
   · unfold h
     split
     · assumption
     exact Steer.bounded (refl _) bn
   have lt : i<N := by
     apply Nat.lt_of_not_ge
     intro v
     exact not_lt (le_trans (le l) (mul_mono (le hp)
       (LongContact.Analytic.nm v))) t
   have e := (obs i).1 t
   have g := hi i lt
   rw [e] at g
   unfold h
   rw [e,if_pos g]

def allCompetitors (n : Nat) (H D Q r : Real) (f : Policy) :=
   ∀ τ d hist z, 0≤τ → τ≤D → ReplayCost.Physical.Box n Q r d →
      Data n H τ d f hist z → (∀ i,Band (f i z) Q) ∧ Stable n H d f z

def allScores (n : Nat) (H Q : Real) (P : Family) (M : Denominator)
    (f : Policy) (y : Real) :=
   ∃ D r a b, P D r a ∧ 0≤b ∧ y=b/M D r a ∧
     ∃ τ d hist z, 0≤τ ∧ τ≤D ∧ ReplayCost.Physical.Box n Q r d ∧
       Data n H τ d f hist z ∧ ∃ E W, Integral (allPhysical n H d f z) E ∧
       Integral (actuator H f z) W ∧ b*b=E*E+a*a*(W*W)

def allWorst (n : Nat) (H Q : Real) (P : Family) (M : Denominator) (s : Real) :=
   ∃ f,Causal f ∧ (∀ D r a,P D r a→allCompetitors n H D Q r f) ∧
       Supremum (allScores n H Q P M f) s

theorem allWorst_eq (hp : 0<H) (n : Nat) (Q : Real) (P : Family) (M : Denominator) :
    allWorst n H Q P M = Worst n H Q P M := by
   have cp : allCompetitors n H = Competitor n H := by
     funext D Q r f
     apply propext
     constructor
     · exact fun g τ d h z t u box _ p => g τ d h z t u box p
     intro g τ d h z t u box p
     obtain ⟨w,b,q⟩ := finiteHistoryRecord hp p
     exact g τ d w z t u box b q
   have sc : allScores n H Q P M = Scores n H Q P M := by
     funext f y
     apply propext
     constructor
     · rintro ⟨D,r,a,b,m,bn,e,τ,d,h,z,t,u,box,p,w⟩
       obtain ⟨g,l,q⟩ := finiteHistoryRecord hp p
       exact ⟨D,r,a,b,m,⟨bn,τ,d,g,z,t,u,box,l,q,w⟩,e⟩
     rintro ⟨D,r,a,b,m,⟨bn,τ,d,g,z,t,u,box,_,q,w⟩,e⟩
     exact ⟨D,r,a,b,m,bn,e,τ,d,g,z,t,u,box,q,w⟩
   funext s
   unfold allWorst Worst
   rw [cp,sc]

theorem fixedAll (hp : 0<H) (qp : 0<Q) (dn : 0≤D) (rp : 0<r)
    (price : PhysicalPrice n H D Q r a C) :
    let R := ChainCost.rate (n+1) Q H D r a
    Between (allWorst n H Q (Fixed D r a) (fun _ _ _=>1))
      (ReplayCost.Physical.CostLaw.coefficient (n+1)*R) (C*R) := by
   obtain ⟨_,x,h,l,u,_⟩ := price
   dsimp only
   rw [allWorst_eq hp]
   exact ⟨x,fixedLiteral hp qp dn rp h,l,u⟩

/-- 11.13. Every literal supremum, including those in the two information
patterns, now ranges over arbitrary pointwise-defined histories. -/
theorem theorem11_13 (n : Nat) :
   let c := ReplayCost.Physical.CostLaw.coefficient (n+1)
   0<c ∧ ∃ A L C T K : Real, 0<A ∧ 0<L ∧ 0<C ∧ 0<T ∧ 0≤K ∧
   ∀ H Q : Real, 0<H → 0<Q → SharpUnit n H Q ∧
    (∀ D,0≤D → ∃ f,Causal f ∧ Known n H D Q A L f ∧
       Between (allWorst n H Q (AnnouncedFamily D) (normalizer n H Q)) c A ∧
       ∀ r a,0<r → 0<a →
         let R := ChainCost.rate (n+1) Q H D r a
         Between (allWorst n H Q (Fixed D r a) (fun _ _ _=>1)) (c*R) (A*R)) ∧
    (∀ r,0<r →
       (∃ g,Causal g ∧ Robust n H Q r 1 g ∧ Unknown n H Q r 0 C T K g) ∧
       ∀ α,0<α → ∃ x a,0<x ∧ 0<a ∧ power x ((n+1)+(n+1))=α ∧
         power x (n+1)=a ∧ a*a=α ∧ ∃ f,Causal f ∧ Robust n H Q r 1 f ∧
         Unknown n H Q r x C T K f ∧
         Between (allWorst n H Q (DelayFamily r a) (normalizer n H Q)) c (2*C) ∧
         ∀ D,0≤D → Scaled n H D Q r a (2*C) f ∧
           let R := ChainCost.rate (n+1) Q H D r a
           Between (allWorst n H Q (Fixed D r a) (fun _ _ _=>1)) (c*R) (2*C*R)) := by
   obtain ⟨cp,A,L,C,T,K,ap,lp,cn,tp,kn,g⟩ := priceOfCompleteTransient n
   refine ⟨cp,A,L,C,T,K,ap,lp,cn,tp,kn,?_⟩
   intro H Q hp qp
   obtain ⟨s,h,l⟩ := g H Q hp qp
   refine ⟨s,?_,?_⟩
   · intro D dn
     obtain ⟨f,ca,m,⟨x,t,v⟩,z⟩ := h D dn
     refine ⟨f,ca,m,?_,fun r a rp u=>fixedAll hp qp dn rp (z r a rp u).2⟩
     rw [allWorst_eq hp]
     exact ⟨x,announcedLiteral hp qp dn t,v⟩
   intro r rp
   obtain ⟨fast,w⟩ := l r rp
   refine ⟨fast,?_⟩
   intro α u
   obtain ⟨x,a,xp,p,e,j,k,f,ca,m,z,⟨b,t,v⟩,y⟩ := w α u
   refine ⟨x,a,xp,p,e,j,k,f,ca,m,z,?_,fun D dn =>
      ⟨(y D dn).1,fixedAll hp qp dn rp (y D dn).2⟩⟩
   rw [allWorst_eq hp]
   exact ⟨b,delayLiteral hp qp rp p t,v⟩

#print axioms theorem11_13
end
end Steer.Schedule.Price.Concrete
