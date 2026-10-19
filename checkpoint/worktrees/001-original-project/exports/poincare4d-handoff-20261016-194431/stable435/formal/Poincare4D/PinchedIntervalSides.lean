import Poincare4D.PinchedIntervalCover
import Poincare4D.TwoKinkCoreCircles

/-! Explicit motions on the genuine restricted quotient maps of the two
open sides. No path-connectedness or deformation retraction is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkFundamentalGroup
open Set Topology ContinuousMap Function unitInterval
open TwoKinkCoreGraph

def sideOpen (k : Bool) : Set PinchedInterval := if k then rightOpen else leftOpen

theorem isOpen_sideOpen (k : Bool) : IsOpen (sideOpen k) := by
  cases k
  · exact isOpen_leftOpen
  · exact isOpen_rightOpen

theorem center_mem_side (k j b : Bool) :
    quotientMap (centerParameter (j,b))∈sideOpen k ↔ j=k := by
  cases k <;> cases j <;> cases b <;>
    simp only [sideOpen,Bool.false_eq_true,↓reduceIte] <;>
    simp only [quotientMap_mem_left,quotientMap_mem_right] <;>
    norm_num [centerParameter_value,TwoKinkPorts.center]

def sideEndpoint (k : Bool) (s : ℝ) : ℝ := if k then max (1/2) s else min (-(1/2)) s

theorem continuous_sideEndpoint (k : Bool) : Continuous (sideEndpoint k) := by
  cases k
  · exact continuous_const.min continuous_id
  · exact continuous_const.max continuous_id

def endpointPoint (k : Bool) (s : AxisInterval) : AxisInterval :=
  ⟨sideEndpoint k s,by
    cases k
    · exact ⟨le_min (by norm_num) s.2.1,(min_le_right _ _).trans s.2.2⟩
    · exact ⟨s.2.1.trans (le_max_right _ _),max_le (by norm_num) s.2.2⟩⟩

theorem continuous_endpointPoint (k : Bool) : Continuous (endpointPoint k) :=
  ((continuous_sideEndpoint k).comp continuous_subtype_val).subtype_mk _

theorem endpointPoint_center (k b : Bool) :
    endpointPoint k (centerParameter (k,b))=centerParameter (k,b) := by
  apply Subtype.ext
  change sideEndpoint k (centerParameter (k,b):ℝ)=(centerParameter (k,b):ℝ)
  rw [centerParameter_value]
  cases k <;> cases b <;> norm_num [sideEndpoint,TwoKinkPorts.center]

abbrev SideRaw (k : Bool) := quotientMap ⁻¹' sideOpen k

def sideQuotient (k : Bool) : C(SideRaw k,sideOpen k) :=
  ⟨(sideOpen k).restrictPreimage quotientMap,quotientMap.continuous.restrictPreimage⟩

theorem isQuotientMap_sideQuotient (k : Bool) : IsQuotientMap (sideQuotient k) :=
  isQuotientMap_quotient_mk'.restrictPreimage_isOpen (isOpen_sideOpen k)

def movingPoint (k : Bool) (t : I) (s : AxisInterval) : AxisInterval :=
  ⟨(1-(t:ℝ))*(s:ℝ)+(t:ℝ)*(endpointPoint k s:ℝ),by
    constructor
    · nlinarith [s.2.1,(endpointPoint k s).2.1,t.2.1,t.2.2]
    · nlinarith [s.2.2,(endpointPoint k s).2.2,t.2.1,t.2.2]⟩

theorem continuous_movingPoint (k : Bool) : Continuous (fun p : I×AxisInterval=>movingPoint k p.1 p.2) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp ((continuous_endpointPoint k).comp continuous_snd)))

theorem movingPoint_center (k b : Bool) (t : I) :
    movingPoint k t (centerParameter (k,b))=centerParameter (k,b) := by
  apply Subtype.ext
  change (1-(t:ℝ))*(centerParameter (k,b):ℝ)+(t:ℝ)*(endpointPoint k (centerParameter (k,b)):ℝ)=_
  rw [endpointPoint_center]
  ring

theorem movingPoint_mem_side (k : Bool) (t : I) (s : SideRaw k) :
    quotientMap (movingPoint k t s)∈sideOpen k := by
  have hs := s.2
  cases k
  · change quotientMap s.1∈leftOpen at hs
    change quotientMap (movingPoint false t s.1)∈leftOpen
    rw [quotientMap_mem_left] at hs ⊢
    change (1-(t:ℝ))*(s.1:ℝ)+(t:ℝ)*min (-(1/2)) (s.1:ℝ)<1/4
    nlinarith [min_le_right (-(1/2):ℝ) (s.1:ℝ),t.2.1,t.2.2]
  · change quotientMap s.1∈rightOpen at hs
    change quotientMap (movingPoint true t s.1)∈rightOpen
    rw [quotientMap_mem_right] at hs ⊢
    change -(1/4)<(1-(t:ℝ))*(s.1:ℝ)+(t:ℝ)*max (1/2) (s.1:ℝ)
    nlinarith [le_max_right (1/2:ℝ) (s.1:ℝ),t.2.1,t.2.2]

def rawMotion (k : Bool) : C(I×SideRaw k,sideOpen k) :=
  ⟨fun p=>⟨quotientMap (movingPoint k p.1 p.2),movingPoint_mem_side k p.1 p.2⟩,
   (quotientMap.continuous.comp ((continuous_movingPoint k).comp
     (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩

theorem rawMotion_eq_of_quotient_eq (k : Bool) (t : I) (s u : SideRaw k)
    (h : sideQuotient k s=sideQuotient k u) : rawMotion k (t,s)=rawMotion k (t,u) := by
  apply Subtype.ext
  have he : Quotient.mk intervalSetoid s.1=Quotient.mk intervalSetoid u.1 := congrArg Subtype.val h
  rcases Quotient.exact he with he|⟨j,b,hs,hu⟩
  · have hsu : s=u := Subtype.ext he
    subst u
    rfl
  · have hk : j=k := (center_mem_side k j b).mp (hs ▸ s.2)
    subst j
    change quotientMap (movingPoint k t s.1)=quotientMap (movingPoint k t u.1)
    rw [hs,hu,movingPoint_center,movingPoint_center]
    exact Quotient.sound (Or.inr ⟨k,b,rfl,rfl⟩)

def sideRepresentative (k : Bool) : sideOpen k→SideRaw k :=
  surjInv (isQuotientMap_sideQuotient k).surjective

theorem sideRepresentative_eq (k : Bool) (q : sideOpen k) :
    sideQuotient k (sideRepresentative k q)=q :=
  surjInv_eq (isQuotientMap_sideQuotient k).surjective q

def sideMotion (k : Bool) (p : I×sideOpen k) : sideOpen k :=
  rawMotion k (p.1,sideRepresentative k p.2)

theorem sideMotion_quotient (k : Bool) (t : I) (s : SideRaw k) :
    sideMotion k (t,sideQuotient k s)=rawMotion k (t,s) :=
  rawMotion_eq_of_quotient_eq k t _ _ (sideRepresentative_eq k _)

theorem continuous_sideMotion (k : Bool) : Continuous (sideMotion k) := by
  apply (isQuotientMap_sideQuotient k).continuous_lift_prod_right
  have he : (fun p : I×SideRaw k=>sideMotion k (p.1,sideQuotient k p.2))=rawMotion k := by
    funext p
    exact sideMotion_quotient k p.1 p.2
  rw [he]
  exact (rawMotion k).continuous

theorem sideMotion_zero (k : Bool) (q : sideOpen k) : sideMotion k (0,q)=q := by
  obtain ⟨s,rfl⟩ := (isQuotientMap_sideQuotient k).surjective q
  rw [sideMotion_quotient]
  apply Subtype.ext
  change quotientMap (movingPoint k 0 s.1)=quotientMap s.1
  congr 1
  apply Subtype.ext
  change (1-(0:ℝ))*(s.1:ℝ)+(0:ℝ)*(endpointPoint k s:ℝ)=(s.1:ℝ)
  ring
end Poincare4D.TwoKinkFundamentalGroup
