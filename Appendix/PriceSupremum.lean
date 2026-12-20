import Cost4Price
import Exact4Unlimited

/-!
The infimum over uniform cost bounds in Theorem 11.13 equals the
infimum over the actual suprema of the scores. Each family uses the
same policy before the adversary chooses any withheld parameters.
Laws whose scores are unbounded have no finite upper bound and cannot
lower an infimum for which a finite bid has already been constructed.
-/

namespace Steer.Schedule.Price
open Seven.RealModel Seven.RealModel.Field
open ClockReal (Real)
open FrameComplete (mul_nn_left sub_pos minus_le le_minus mul_strict add_le less_add power abs abs_nn)
open LongContact.Analytic (nnsub mulcancel add_nn nm)
open AbArea (Band)
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
noncomputable section
open Classical
variable {n j i k l m J N : Nat} {s U Q H D r b δ a x y : Real} {d : Row}
namespace Concrete
open ReplayCost ReplayCost.Physical ReplayCost.Physical.CostLaw
open SmoothArea Motion
variable {f : Policy} {z : Row} {t v ε B W τ : Real}
/-- For an arbitrary competitor, finite settling already implies existence
    of both actual absolute integrals on each experiment. No uniform bound
    over experiments is needed here. -/
theorem highest (hp : 0<H) (n k : Nat) (f : Policy) (z d : Row) :
    state n H d f z k n 0 = d n+signed H f z k := by
   refine Eq.trans ?_ (ReplayCost.Physical.top n hp (d n) f z k)
   unfold state
   have e (u : Real) : total (n+1) (fun i=>if n≤i then d i*power u (i-n)/fact (i-n) else 0)=
       total (n+1) (fun i=>if n≤i then axis n (d n) i*power u (i-n)/fact (i-n) else 0) := by
      apply same
      intro i h
      by_cases q : n≤i
      · rw [show i=n by omega,axis,if_pos rfl]
      rw [if_neg q,if_neg q]
   dsimp only
   rw [e]

theorem cutOff (hp : 0<H) (settled : Stable n H d f z) :
    ∃ k,∀ t,point H k≤t → allPhysical n H d f z t=0 ∧ actuator H f z t=0 := by
   obtain ⟨B,h⟩ := settled
   obtain ⟨k,p⟩ := FrameComplete.Clock.unbounded hp B
   have top (i : Nat) (ki : k≤i) : d n+signed H f z i=0 := by
      rw [←highest hp]
      exact h i n 0 (Nat.le_refl _) (refl _) hp (by rw [add_zero];exact le_trans (le p) (ordered hp ki))
   have off (i : Nat) (ki : k≤i) : f i z=0 := by
      have u := top (i+1) (by omega)
      change d n+(signed H f z i+H*f i z)=0 at u
      rw [←add_assoc,top i ki,zero_add,mul_comm] at u
      apply cancel_right hp
      rw [u,zero_mul]
   refine ⟨k,fun t m=>?_⟩
   have tn := le_trans (tickNN hp k) m
   obtain ⟨i,l,r⟩ := inCell hp tn
   have g := indexLt hp (le_lt m r)
   rw [actuatorEq hp l r]
   refine ⟨?_,off i (by omega)⟩
   have x : t-point H i<H := by rw [tick] at r; exact (sub_lt _ _ _).mpr (by rw [add_comm]; exact r)
   have y : t=point H i+(t-point H i) := by rw [add_comm,FrameComplete.sub_add]
   rw [allPhysicalEq hp tn (le r),←allStateEq hp (le r) (nnsub l) x y]
   exact h i 0 _ (Nat.zero_le _) (nnsub l) x (by rw [←y];exact le_trans (le p) m)

theorem localBound (hp : 0<H) (k n : Nat) (d : Row) (f : Policy) (z : Row) :
   ∃ b, 0≤b ∧ ∀ t,0≤t → t<point H k → Band (allPhysical n H d f z t) b := by
   let T := point H k
   let P := power T (n+1)
   let b := total (n+1) (fun i=>abs (d i)*power T i)+total k (fun i=>abs (f i z)*(P+P))
   have nn := tickNN hp k
   refine ⟨b,add_nn (sumNN fun i _=>mul_nonneg (abs_nn _) (powerNN nn _))
     (sumNN fun i _=>mul_nonneg (abs_nn _) (add_nn (powerNN nn _) (powerNN nn _))),?_⟩
   intro t tn lim
   rw [allPhysicalEq hp tn (le lim),allPath]
   have p (i : Nat) : Band (power (posPart (t-point H i)) (n+1)) P := by
      apply powBand
      unfold posPart
      split
      · next e => exact Steer.bounded e (le_trans (minus_le.mpr (add_le (tickNN hp i))) (le lim))
      exact Steer.bounded (refl _) nn
   apply AbArea.Band.sum
   · apply sumBand
     intro i _
     exact bandDivide ((envelope _).product (abs_nn _) (powBand (Steer.bounded tn (le lim)) i))
        (factLE (i:=0) (Nat.zero_le i))
   apply sumBand
   intro i _
   exact (envelope _).product (abs_nn _) (bandDivide ((p i).diff (p (i+1)))
       (factLE (i:=0) (Nat.zero_le _)))

theorem integrable (hp : 0<H) (qp : 0<Q) (cap : ∀ i,Band (f i z) Q) (settled : Stable n H d f z) :
   ∃ E W, Integral (allPhysical n H d f z) E ∧ 0≤E ∧ Integral (actuator H f z) W ∧ 0≤W := by
   obtain ⟨k,off⟩ := cutOff hp settled
   obtain ⟨b,bn,l⟩ := localBound hp k n d f z
   obtain ⟨E,e,en,_⟩ := Price.rectangle (tickNN hp k) bn l (fun t m=>(off t m).1)
   have effort (t : Real) (tn : 0≤t) (_ : t<point H k) : Band (actuator H f z t) Q := by
      obtain ⟨i,l,r⟩ := inCell hp tn
      rw [actuatorEq hp l r]
      exact cap i
   obtain ⟨W,w,wn,_⟩ := Price.rectangle (tickNN hp k) (le qp) effort (fun t m=>(off t m).2)
   exact ⟨E,W,e,en,w,wn⟩

#print axioms highest
#print axioms cutOff
#print axioms localBound
#print axioms integrable
end Concrete
end
end Steer.Schedule.Price

namespace Steer.Schedule.Price
open Seven.RealModel Seven.RealModel.Field
open ClockReal (Real)
open FrameComplete (mul_nn_left sub_pos minus_le le_minus mul_strict add_le less_add power abs abs_nn)
open LongContact.Analytic (nnsub mulcancel add_nn nm)
open AbArea (Band)
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
noncomputable section
open Classical
variable {n j i k l m J N : Nat} {s U Q H D r b δ a x y : Real} {d : Row}
namespace Concrete
open ReplayCost ReplayCost.Physical ReplayCost.Physical.CostLaw
open SmoothArea Motion
variable {f : Policy} {z : Row} {t v ε B W τ : Real}
/-- A competitor is required to respect the cap and to settle on every
    admissible individual experiment. There is no common deadline here. -/
def Competitor (n : Nat) (H D Q r : Real) (f : Policy) :=
    ∀ τ d hist z, 0≤τ → τ≤D → ReplayCost.Physical.Box n Q r d → Bounded hist →
     Data n H τ d f hist z → (∀ i,Band (f i z) Q) ∧ Stable n H d f z

def PriceAt (n : Nat) (H D Q r a : Real) (f : Policy) (b : Real) :=
    0≤b ∧ ∃ τ d hist z, 0≤τ ∧ τ≤D ∧ ReplayCost.Physical.Box n Q r d ∧ Bounded hist ∧
     Data n H τ d f hist z ∧ ∃ E W, Integral (allPhysical n H d f z) E ∧
     Integral (actuator H f z) W ∧ b*b=E*E+a*a*(W*W)

theorem onePrice (hp : 0<H) (dn : 0≤D) (qp : 0<Q) (rp : 0<r)
    (ca : Causal f) (law : Competitor n H D Q r f) (a : Real) :
    ∃ b,PriceAt n H D Q r a f b := by
   let d : Row := fun _=>0
   let hist : Real→Real := fun _=>0
   obtain ⟨z,p,_⟩ := dataExistsUnique hp (refl 0) ca n d hist
   have box : ReplayCost.Physical.Box n Q r d :=
     fun i _=>Steer.bounded (refl _) (mul_nonneg (le qp) (powerNN (le rp) _))
   have bh : Bounded hist := ⟨0,fun _=>Steer.bounded (refl _) (refl _)⟩
   obtain ⟨cap,rest⟩ := law 0 d hist z (refl _) dn box bh p
   obtain ⟨E,W,e,_,w,_⟩ := integrable hp qp cap rest
   obtain ⟨b,bn,h⟩ := ReplayCost.Physical.CostLaw.root (add_nn (ChainCost.square_nonneg E)
      (mul_nonneg (ChainCost.square_nonneg a) (ChainCost.square_nonneg W)))
   exact ⟨b,bn,0,d,hist,z,refl _,dn,box,bh,p,E,W,e,w,h⟩

theorem upperPrice (hp : 0<H) (qp : 0<Q) (bn : 0≤b) :
    ActualBudget n H D Q r a (b*b) f ↔
       Competitor n H D Q r f ∧ (∀ y,PriceAt n H D Q r a f y → y≤b) := by
   constructor
   · intro law
     refine ⟨fun τ d hist z tn td box bh p=>?_,?_⟩
     · obtain ⟨cap,rest,_⟩ := law τ d hist z tn td box bh p
       exact ⟨cap,rest⟩
     rintro y ⟨_,τ,d,hist,z,tn,td,box,bh,p,E,W,e,w,h⟩
     obtain ⟨_,_,E',W',e',_,w',_,bound⟩ := law τ d hist z tn td box bh p
     apply squareBound bn
     rw [h,e.unique e',w.unique w']
     exact bound
   rintro ⟨law,v⟩ τ d hist z tn td box bh p
   obtain ⟨cap,rest⟩ := law τ d hist z tn td box bh p
   obtain ⟨E,W,e,en,w,wn⟩ := integrable hp qp cap rest
   obtain ⟨y,yn,h⟩ := ReplayCost.Physical.CostLaw.root (add_nn (ChainCost.square_nonneg E)
      (mul_nonneg (ChainCost.square_nonneg a) (ChainCost.square_nonneg W)))
   have bound := v y ⟨yn,τ,d,hist,z,tn,td,box,bh,p,E,W,e,w,h⟩
   refine ⟨cap,rest,E,W,e,en,w,wn,?_⟩
   rw [←h]
   exact mul_both yn bn bound bound

abbrev Family := Real→Real→Real→Prop
abbrev Denominator := Real→Real→Real→Real
def Valid (P : Family) (M : Denominator) :=
   (∃ D r a,P D r a) ∧ ∀ D r a,P D r a→0≤D ∧ 0<r ∧ 0<M D r a
def Scores (n : Nat) (H Q : Real) (P : Family) (M : Denominator) (f : Policy) (y : Real) :=
   ∃ D r a b,P D r a ∧ PriceAt n H D Q r a f b ∧ y=b/M D r a
def Supremum (A : Real→Prop) (s : Real) :=
   (∀ y,A y→y≤s) ∧ ∀ b,(∀ y,A y→y≤b)→s≤b
def Worst (n : Nat) (H Q : Real) (P : Family) (M : Denominator) (s : Real) :=
   ∃ f,Causal f ∧ (∀ D r a,P D r a→Competitor n H D Q r f) ∧ Supremum (Scores n H Q P M f) s
def Bids (n : Nat) (H Q : Real) (P : Family) (M : Denominator) (s : Real) :=
   0≤s ∧ ∃ f,Causal f ∧ ∀ D r a,P D r a →
       ActualBudget n H D Q r a (s*M D r a*(s*M D r a)) f

variable {P : Family} {M : Denominator}

theorem scoresPresent (hp : 0<H) (qp : 0<Q) (ok : Valid P M)
    (ca : Causal f) (good : ∀ D r a,P D r a→Competitor n H D Q r f) :
    ∃ b,Scores n H Q P M f b ∧ 0≤b := by
   obtain ⟨D,r,a,p⟩ := ok.1
   obtain ⟨dn,rp,pos⟩ := ok.2 D r a p
   obtain ⟨b,h⟩ := onePrice hp dn qp rp ca (good _ _ _ p) a
   exact ⟨_,⟨D,r,a,b,p,h,rfl⟩,div_nn h.1 pos⟩

theorem better (hp : 0<H) (qp : 0<Q) (ok : Valid P M)
    (v : Bids n H Q P M b) : ∃ t,Worst n H Q P M t ∧ t≤b := by
   obtain ⟨bn,f,ca,law⟩ := v
   have u (D r a : Real) (p : P D r a) :=
      (upperPrice hp qp (mul_nonneg bn (le (ok.2 D r a p).2.2))).mp (law _ _ _ p)
   have good := fun D r a p=>(u D r a p).1
   obtain ⟨y,h,_⟩ := scoresPresent hp qp ok ca good
   have bound : ∀ x,Scores n H Q P M f x→x≤b := by
      rintro x ⟨D,r,a,s,p,e,rfl⟩
      exact (FrameComplete.div_le (ok.2 _ _ _ p).2.2).mpr ((u _ _ _ p).2 s e)
   obtain ⟨t,up,lo⟩ := Complete.sup (Scores n H Q P M f) ⟨y,h⟩ ⟨b,bound⟩
   exact ⟨t,⟨f,ca,good,up,lo⟩,lo b bound⟩

theorem isBid (hp : 0<H) (qp : 0<Q) (ok : Valid P M)
    (v : Worst n H Q P M b) : Bids n H Q P M b := by
   obtain ⟨f,ca,good,sup⟩ := v
   obtain ⟨y,h,yn⟩ := scoresPresent hp qp ok ca good
   have bn := le_trans yn (sup.1 y h)
   refine ⟨bn,f,ca,?_⟩
   intro D r a p
   have pos := (ok.2 _ _ _ p).2.2
   refine (upperPrice hp qp (mul_nonneg bn (le pos))).mpr ⟨good _ _ _ p,fun x g=>?_⟩
   exact (FrameComplete.div_le pos).mp (sup.1 _ ⟨D,r,a,x,p,g,rfl⟩)

/-- The infimum over worst-case prices is unchanged by replacing each
    finite supremum with the upward closure of its attainable bounds. -/
theorem literal (hp : 0<H) (qp : 0<Q) (ok : Valid P M)
    (inf : Infimum (Bids n H Q P M) b) : Infimum (Worst n H Q P M) b := by
   refine ⟨fun _ h=>inf.1 _ (isBid hp qp ok h),fun y low=>inf.2 y ?_⟩
   intro x v
   obtain ⟨t,s,g⟩ := better hp qp ok v
   exact le_trans (low _ s) g

#print axioms onePrice
#print axioms upperPrice
#print axioms scoresPresent
#print axioms better
#print axioms isBid
#print axioms literal
end Concrete
end
end Steer.Schedule.Price

namespace Steer.Schedule.Price
open Seven.RealModel Seven.RealModel.Field
open ClockReal (Real)
open FrameComplete (mul_nn_left sub_pos minus_le le_minus mul_strict add_le less_add power abs abs_nn)
open LongContact.Analytic (nnsub mulcancel add_nn nm)
open AbArea (Band)
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
noncomputable section
open Classical
variable {n j i k l m J N : Nat} {s U Q H D r b δ a x y : Real} {d : Row}
namespace Concrete
open ReplayCost ReplayCost.Physical ReplayCost.Physical.CostLaw
open SmoothArea Motion
variable {f : Policy} {z : Row} {t v ε B W τ : Real}
/-- One fixed unnormalized problem. -/
def Fixed (D r a : Real) : Family := fun D' r' a'=>D'=D ∧ r'=r ∧ a'=a
def AnnouncedFamily (D : Real) : Family := fun D' r a=>D'=D ∧ 0<r ∧ 0<a
def DelayFamily (r a : Real) : Family := fun D r' a'=>0≤D ∧ r'=r ∧ a'=a
def normalizer (n : Nat) (H Q : Real) : Denominator :=
   fun D r a=>ChainCost.rate (n+1) Q H D r a

theorem fixedLiteral (hp : 0<H) (qp : 0<Q) (dn : 0≤D) (rp : 0<r)
    (inf : Infimum (ActualAttainable n H D Q r a) b) :
    Infimum (Worst n H Q (Fixed D r a) (fun _ _ _=>1)) b := by
   have ok : Valid (Fixed D r a) (fun _ _ _=>1) := by
      refine ⟨⟨D,r,a,rfl,rfl,rfl⟩,?_⟩
      rintro _ _ _ ⟨rfl,rfl,rfl⟩
      exact ⟨dn,rp,one_pos⟩
   apply literal hp qp ok
   have e : Bids n H Q (Fixed D r a) (fun _ _ _=>1)=ActualAttainable n H D Q r a := by
      funext t
      apply propext
      constructor
      · rintro ⟨tn,g,c,h⟩
        have v := h D r a ⟨rfl,rfl,rfl⟩
        rw [mul_one] at v
        exact ⟨tn,g,c,v⟩
      rintro ⟨tn,g,c,h⟩
      refine ⟨tn,g,c,?_⟩
      rintro _ _ _ ⟨rfl,rfl,rfl⟩
      rw [mul_one];exact h
   rw [e];exact inf

theorem announcedLiteral (hp : 0<H) (qp : 0<Q) (dn : 0≤D)
    (inf : Infimum (WithRadiusAndWeight n H D Q) b) :
    Infimum (Worst n H Q (AnnouncedFamily D) (normalizer n H Q)) b := by
   have ok : Valid (AnnouncedFamily D) (normalizer n H Q) := by
      refine ⟨⟨D,1,1,rfl,one_pos,one_pos⟩,?_⟩
      rintro _ r a ⟨rfl,rp,ap⟩
      exact ⟨dn,rp,ratePos _ hp qp rp dn (le ap)⟩
   apply literal hp qp ok
   have e : Bids n H Q (AnnouncedFamily D) (normalizer n H Q)=WithRadiusAndWeight n H D Q := by
      funext t
      apply propext
      constructor
      · rintro ⟨tn,g,c,h⟩
        exact ⟨tn,g,c,fun r a rp ap=>h D r a ⟨rfl,rp,ap⟩⟩
      rintro ⟨tn,g,c,h⟩
      refine ⟨tn,g,c,?_⟩
      rintro _ r a ⟨rfl,rp,ap⟩
      exact h r a rp ap
   rw [e];exact inf

theorem delayLiteral (hp : 0<H) (qp : 0<Q) (rp : 0<r) (ap : 0<a)
    (inf : Infimum (WithDelay n H Q r a) b) :
    Infimum (Worst n H Q (DelayFamily r a) (normalizer n H Q)) b := by
   have ok : Valid (DelayFamily r a) (normalizer n H Q) := by
      refine ⟨⟨0,r,a,refl _,rfl,rfl⟩,?_⟩
      rintro D _ _ ⟨dn,rfl,rfl⟩
      exact ⟨dn,rp,ratePos _ hp qp rp dn (le ap)⟩
   apply literal hp qp ok
   have e : Bids n H Q (DelayFamily r a) (normalizer n H Q)=WithDelay n H Q r a := by
      funext t
      apply propext
      constructor
      · rintro ⟨tn,g,c,h⟩
        exact ⟨tn,g,c,fun D dn=>h D r a ⟨dn,rfl,rfl⟩⟩
      rintro ⟨tn,g,c,h⟩
      refine ⟨tn,g,c,?_⟩
      rintro D _ _ ⟨dn,rfl,rfl⟩
      exact h D dn
   rw [e];exact inf

#print axioms fixedLiteral
#print axioms announcedLiteral
#print axioms delayLiteral
end Concrete
end
end Steer.Schedule.Price

