import Poincare4D.FinitePinchedPrefix
import Poincare4D.CircleGeneratorIndex

/-! Positive true-to-false interval circles and the actual final-circle side
homotopy equivalence of the (n+1)-pair quotient. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkFundamentalGroup
open Set Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology FiniteKinkCoreGraph

def parameterPoint (n:ℕ) (k:Fin n) (t:I) : AxisInterval n :=
  ⟨4*(k:ℝ)-1+2*(t:ℝ),by
    have hk:(k:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show k.val+1≤n from k.2)
    change -(4*((n:ℝ)+1))≤_ ∧ _≤4*((n:ℝ)+1)
    constructor <;> linarith [t.2.1,t.2.2,show (0:ℝ)≤(k:ℝ) by positivity]⟩

theorem parameterPoint_zero (n:ℕ) (k:Fin n) : parameterPoint n k 0=centerParameter (k,true) := by
  apply Subtype.ext
  change 4*(k:ℝ)-1+2*(0:ℝ)=4*(k:ℝ)+(-1)
  ring

theorem parameterPoint_one (n:ℕ) (k:Fin n) : parameterPoint n k 1=centerParameter (k,false) := by
  apply Subtype.ext
  change 4*(k:ℝ)-1+2*(1:ℝ)=4*(k:ℝ)+1
  ring

def circlePath (n:ℕ) (k:Fin n) : Path (quotientMap n (centerParameter (k,true)))
    (quotientMap n (centerParameter (k,true))) where
  toFun t:=quotientMap n (parameterPoint n k t)
  continuous_toFun:=by
    apply (quotientMap n).continuous.comp
    exact ((continuous_const.sub continuous_const).add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  source':=by rw [parameterPoint_zero]
  target':=by rw [parameterPoint_one];exact Quotient.sound (Or.inr ⟨k,false,rfl,rfl⟩)

def pinchedCircle (n:ℕ) (k:Fin n) : C(loopCircle,PinchedInterval n) := pathToCircle (circlePath n k)

theorem pinchedCircle_interval (n:ℕ) (k:Fin n) (t:I) :
    pinchedCircle n k ((t:ℝ):loopCircle)=quotientMap n (parameterPoint n k t) := pathToCircle_coe _ _

theorem pinchedCircle_zero (n:ℕ) (k:Fin n) :
    pinchedCircle n k 0=quotientMap n (centerParameter (k,true)) :=
  (pinchedCircle_interval n k 0).trans (congrArg (quotientMap n) (parameterPoint_zero n k))

def lastLeft (n:ℕ) : ℝ := 4*(n:ℝ)-1
def lastRight (n:ℕ) : ℝ := 4*(n:ℝ)+1

def lastClamp (n:ℕ) (s:ℝ) : ℝ := max (lastLeft n) (min (lastRight n) s)

theorem continuous_lastClamp (n:ℕ) : Continuous (lastClamp n) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem lastClamp_bounds (n:ℕ) (s:ℝ) : lastClamp n s∈Icc (lastLeft n) (lastRight n) :=
  ⟨le_max_left _ _,max_le (by dsimp [lastLeft,lastRight];linarith) (min_le_left _ _)⟩

theorem lastClamp_of_mem (n:ℕ) {s:ℝ} (hs:s∈Icc (lastLeft n) (lastRight n)) : lastClamp n s=s := by
  rw [lastClamp,min_eq_right hs.2,max_eq_right hs.1]

theorem lastClamp_center_last (n:ℕ) (b:Bool) :
    lastClamp n (centerParameter (Fin.last n,b):ℝ)=(centerParameter (Fin.last n,b):ℝ) := by
  apply lastClamp_of_mem
  rw [center_last]
  cases b <;> dsimp [lastLeft,lastRight] <;> constructor <;> linarith

theorem lastClamp_center_previous (n:ℕ) (k:Fin (n+1)) (hk:k.val<n) (b:Bool) :
    lastClamp n (centerParameter (k,b):ℝ)=lastLeft n := by
  have h:(k:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show k.val+1≤n by omega)
  rw [centerParameter_value]
  cases b <;> dsimp [lastClamp,lastLeft,lastRight,FiniteKinkPorts.centerReal] <;>
    rw [min_eq_right (by linarith),max_eq_left (by linarith)]

theorem circleCoordinate_centers (n:ℕ) (k:Fin (n+1)) (b:Bool) :
    (((lastClamp n (centerParameter (k,b):ℝ)-lastLeft n)/2:ℝ):loopCircle)=
      (((lastClamp n (centerParameter (k,!b):ℝ)-lastLeft n)/2:ℝ):loopCircle) := by
  by_cases hk:k=Fin.last n
  · subst k
    rw [lastClamp_center_last,lastClamp_center_last,center_last,center_last]
    cases b <;> norm_num [lastLeft,AddCircle.coe_period]
  · have hv:k.val<n := by
      have hkl:k.val≠n := by intro h;apply hk;exact Fin.ext h
      have :=k.2
      omega
    rw [lastClamp_center_previous n k hv,lastClamp_center_previous n k hv]

def circleCoordinate (n:ℕ) : C(PinchedInterval (n+1),loopCircle) :=
  ⟨Quotient.lift (fun s:AxisInterval (n+1)=>(((lastClamp n s-lastLeft n)/2:ℝ):loopCircle))
    (by intro s t h;rcases h with rfl|⟨k,b,rfl,rfl⟩;rfl;exact circleCoordinate_centers n k b),
   ((AddCircle.continuous_mk' (1:ℝ)).comp
      ((((continuous_lastClamp n).comp continuous_subtype_val).sub continuous_const).div_const 2)).quotient_lift _⟩

theorem circleCoordinate_mk (n:ℕ) (s:AxisInterval (n+1)) :
    circleCoordinate n (quotientMap (n+1) s)=(((lastClamp n s-lastLeft n)/2:ℝ):loopCircle) := rfl

theorem lastCircle_mem_right (n:ℕ) (z:loopCircle) : pinchedCircle (n+1) (Fin.last n) z∈rightOpen n := by
  obtain ⟨t,rfl⟩:=unitInterval_to_loopCircle_surjective z
  rw [pinchedCircle_interval,quotientMap_mem_right]
  change 4*(n:ℝ)-2-1/4<4*(n:ℝ)-1+2*(t:ℝ)
  linarith [t.2.1]

def lastCircle (n:ℕ) : C(loopCircle,rightOpen n) :=
  ⟨fun z=>⟨pinchedCircle (n+1) (Fin.last n) z,lastCircle_mem_right n z⟩,
    (pinchedCircle (n+1) (Fin.last n)).continuous.subtype_mk _⟩

def lastRetraction (n:ℕ) : C(rightOpen n,loopCircle) := (circleCoordinate n).comp ⟨Subtype.val,continuous_subtype_val⟩

theorem lastRetraction_circle (n:ℕ) (z:loopCircle) : lastRetraction n (lastCircle n z)=z := by
  obtain ⟨t,rfl⟩:=unitInterval_to_loopCircle_surjective z
  change circleCoordinate n (pinchedCircle (n+1) (Fin.last n) ((t:ℝ):loopCircle))=((t:ℝ):loopCircle)
  rw [pinchedCircle_interval,circleCoordinate_mk,lastClamp_of_mem]
  · congr 1
    change (4*(n:ℝ)-1+2*(t:ℝ)-(4*(n:ℝ)-1))/2=(t:ℝ)
    ring
  · change 4*(n:ℝ)-1≤4*(n:ℝ)-1+2*(t:ℝ) ∧ 4*(n:ℝ)-1+2*(t:ℝ)≤4*(n:ℝ)+1
    constructor <;> linarith [t.2.1,t.2.2]

def lastPoint (n:ℕ) (s:ℝ) : AxisInterval (n+1) :=
  ⟨lastClamp n s,by
    have h:=lastClamp_bounds n s
    change -(4*(((n+1:ℕ):ℝ)+1))≤_ ∧ _≤4*(((n+1:ℕ):ℝ)+1)
    dsimp [lastLeft,lastRight] at h
    push_cast
    constructor <;> linarith [h.1,h.2,show (0:ℝ)≤n by positivity]⟩

theorem pinchedCircle_coordinate (n:ℕ) (s:AxisInterval (n+1)) :
    pinchedCircle (n+1) (Fin.last n) (circleCoordinate n (quotientMap (n+1) s))=
      quotientMap (n+1) (lastPoint n s) := by
  let t:I:=⟨(lastClamp n s-lastLeft n)/2,by
    have h:=lastClamp_bounds n s
    constructor <;> dsimp [lastLeft,lastRight] at * <;> linarith [h.1,h.2]⟩
  change pinchedCircle (n+1) (Fin.last n) ((t:ℝ):loopCircle)=_
  rw [pinchedCircle_interval]
  congr 1
  apply Subtype.ext
  change 4*(n:ℝ)-1+2*((lastClamp n s-(4*(n:ℝ)-1))/2)=lastClamp n s
  ring

abbrev RightRaw (n:ℕ):=(quotientMap (n+1)) ⁻¹' rightOpen n

def rightQuotient (n:ℕ):C(RightRaw n,rightOpen n):=
  ⟨(rightOpen n).restrictPreimage (quotientMap (n+1)),(quotientMap (n+1)).continuous.restrictPreimage⟩

theorem isQuotientMap_rightQuotient (n:ℕ):IsQuotientMap (rightQuotient n):=
  (isQuotientMap_quotientMap (n+1)).restrictPreimage_isOpen (isOpen_rightOpen n)

theorem center_mem_right_iff (n:ℕ) (k:Fin (n+1)) (b:Bool):
    quotientMap (n+1) (centerParameter (k,b))∈rightOpen n ↔ k=Fin.last n := by
  rw [quotientMap_mem_right,centerParameter_value]
  constructor
  · intro h
    have hk:=k.2
    have hv:k.val=n := by
      by_contra hn
      have hv:(k:ℝ)+1≤(n:ℝ):=by exact_mod_cast (show k.val+1≤n by omega)
      cases b <;> dsimp [FiniteKinkPorts.centerReal,cut] at h <;> linarith
    exact Fin.ext hv
  · rintro rfl
    cases b <;> dsimp [FiniteKinkPorts.centerReal,cut] <;> linarith

def lastMotionPoint (n:ℕ) (t:I) (s:AxisInterval (n+1)):AxisInterval (n+1):=
  ⟨(1-(t:ℝ))*(s:ℝ)+(t:ℝ)*lastClamp n s,by
    have h:=(lastPoint n s).2
    change -FiniteKinkPorts.outerRadius (n+1)≤lastClamp n s ∧ lastClamp n s≤FiniteKinkPorts.outerRadius (n+1) at h
    constructor <;> nlinarith [h.1,h.2,s.2.1,s.2.2,t.2.1,t.2.2]⟩

theorem lastMotionPoint_center (n:ℕ) (t:I) (b:Bool):
    lastMotionPoint n t (centerParameter (Fin.last n,b))=centerParameter (Fin.last n,b):=by
  apply Subtype.ext
  change (1-(t:ℝ))*(centerParameter (Fin.last n,b):ℝ)+(t:ℝ)*lastClamp n (centerParameter (Fin.last n,b):ℝ)=_
  rw [lastClamp_center_last];ring

def lastMotionRaw (n:ℕ):C(I×RightRaw n,rightOpen n):=
  ⟨fun p=>⟨quotientMap (n+1) (lastMotionPoint n p.1 p.2.1),by
    apply (quotientMap_mem_right n _).mpr
    have hs:=(quotientMap_mem_right n p.2.1).mp p.2.2
    have hp:cut n-1/4<lastClamp n (p.2.1:ℝ):=by
      have h:=(lastClamp_bounds n (p.2.1:ℝ)).1
      dsimp [cut,lastLeft] at *;linarith
    simpa [lastMotionPoint,AffineMap.lineMap_apply_module,smul_eq_mul] using
      (convex_Ioi (𝕜:=ℝ) (cut n-1/4)).lineMap_mem hs hp p.1.2⟩,by
    apply Continuous.subtype_mk
    apply (quotientMap (n+1)).continuous.comp
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_lastClamp n).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))⟩

theorem lastMotionRaw_fibers (n:ℕ) (t:I) (s u:RightRaw n) (h:rightQuotient n s=rightQuotient n u):
    lastMotionRaw n (t,s)=lastMotionRaw n (t,u):=by
  apply Subtype.ext
  have he:Quotient.mk (intervalSetoid (n+1)) s.1=Quotient.mk (intervalSetoid (n+1)) u.1:=congrArg Subtype.val h
  rcases Quotient.exact he with he|⟨k,b,hs,hu⟩
  · have hsu:s=u:=Subtype.ext he;subst u;rfl
  · have hk:k=Fin.last n:=(center_mem_right_iff n k b).mp (hs ▸ s.2)
    subst k
    change quotientMap (n+1) (lastMotionPoint n t s.1)=quotientMap (n+1) (lastMotionPoint n t u.1)
    simp only [hs,hu,lastMotionPoint_center]
    exact Quotient.sound (Or.inr ⟨Fin.last n,b,rfl,rfl⟩)

def lastHomotopy (n:ℕ):
    (ContinuousMap.id (rightOpen n)).Homotopy ((lastCircle n).comp (lastRetraction n)) where
  toFun:=descendMotion (rightQuotient n) (isQuotientMap_rightQuotient n) (lastMotionRaw n)
  continuous_toFun:=continuous_descendMotion _ _ _ (lastMotionRaw_fibers n)
  map_zero_left:=by
    intro q
    obtain ⟨s,rfl⟩:=(isQuotientMap_rightQuotient n).surjective q
    rw [descendMotion_apply _ _ _ (lastMotionRaw_fibers n)]
    apply Subtype.ext
    change quotientMap (n+1) (lastMotionPoint n 0 s.1)=quotientMap (n+1) s.1
    congr 1;apply Subtype.ext;change (1-(0:ℝ))*_+(0:ℝ)*_=_;ring
  map_one_left:=by
    intro q
    obtain ⟨s,rfl⟩:=(isQuotientMap_rightQuotient n).surjective q
    rw [descendMotion_apply _ _ _ (lastMotionRaw_fibers n)]
    apply Subtype.ext
    change quotientMap (n+1) (lastMotionPoint n 1 s.1)=
      pinchedCircle (n+1) (Fin.last n) (circleCoordinate n (quotientMap (n+1) s.1))
    rw [pinchedCircle_coordinate]
    congr 1;apply Subtype.ext
    change (1-(1:ℝ))*(s.1:ℝ)+(1:ℝ)*lastClamp n s.1=lastClamp n s.1
    ring

def lastEquiv (n:ℕ):loopCircle≃ₕrightOpen n where
  toFun:=lastCircle n
  invFun:=lastRetraction n
  left_inv:=by
    have he:(lastRetraction n).comp (lastCircle n)=ContinuousMap.id _ :=by ext z;exact lastRetraction_circle n z
    rw [he]
  right_inv:=⟨(lastHomotopy n).symm⟩
end Poincare4D.FiniteKinkFundamentalGroup
