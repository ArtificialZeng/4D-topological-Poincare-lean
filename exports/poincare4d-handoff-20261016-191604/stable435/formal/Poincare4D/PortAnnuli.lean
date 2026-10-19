import Poincare4D.TwoKinkQuotient
import Mathlib.Topology.Algebra.Group.Basic

/-! Actual half-open radial port collars. Translations are open embeddings
into the perforated outside base, and all labels have disjoint images. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkAtlas
open Set Metric Topology Function GlobalSelfPlumbing

def width : ℝ := 1/32
def annulus : Set Plane := {z | portRadius ≤ ‖z‖ ∧ ‖z‖ < portRadius+width}
abbrev Annulus := annulus
abbrev NormalDisk := closedBall (0:Plane) normalRadius
abbrev Collar := Annulus × NormalDisk
abbrev Collars := Σ _ : TwoKinkPorts.Label,Collar

section Base
variable (S : Set Plane) (c : Plane)
variable (hallow : ∀ z : Annulus, c+(z:Plane)∈S)
variable (hlower : ∀ z∈S,portRadius≤dist z c)

def annulusBase : Annulus→S := fun z=>⟨c+z,hallow z⟩

theorem isEmbedding_annulusBase : IsEmbedding (annulusBase S c hallow) := by
  apply (IsEmbedding.of_comp_iff (g := (Subtype.val : S→Plane)) IsEmbedding.subtypeVal).mp
  exact (Homeomorph.addLeft c).isEmbedding.comp IsEmbedding.subtypeVal

include hlower in
theorem range_annulusBase : range (annulusBase S c hallow) =
    {z:S | dist (z:Plane) c < portRadius+width} := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    simpa [annulusBase,dist_eq_norm] using a.2.2
  · intro hz
    refine ⟨⟨(z:Plane)-c,?_,?_⟩,Subtype.ext ?_⟩
    · simpa [dist_eq_norm] using hlower z z.2
    · simpa [dist_eq_norm] using hz
    · dsimp [annulusBase]; abel

include hlower in
theorem isOpenEmbedding_annulusBase : IsOpenEmbedding (annulusBase S c hallow) := by
  refine ⟨isEmbedding_annulusBase S c hallow,?_⟩
  rw [range_annulusBase S c hallow hlower]
  exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const

def collarBase : Collar→S×NormalDisk := Prod.map (annulusBase S c hallow) id

include hlower in
theorem isOpenEmbedding_collarBase : IsOpenEmbedding (collarBase S c hallow) :=
  (isOpenEmbedding_annulusBase S c hallow hlower).prodMap IsOpenEmbedding.id
end Base

theorem two_lower (a:TwoKinkPorts.Label) (z:Plane) (hz:z∈TwoKinkPorts.outsideBase) :
    portRadius≤dist z (TwoKinkPorts.center a) := by
  by_contra h
  exact hz.2 (mem_iUnion.mpr ⟨a,mem_ball.mpr (lt_of_not_ge h)⟩)

theorem two_allow (a:TwoKinkPorts.Label) (z:Annulus) :
    TwoKinkPorts.center a+(z:Plane)∈TwoKinkPorts.outsideBase := by
  have hn := TwoKinkPorts.norm_center_le a
  have ht := norm_add_le (TwoKinkPorts.center a) (z:Plane)
  have hz := z.2.2
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · norm_num [portRadius,width] at hz
    linarith
  · intro h
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    have hd := mem_ball.mp hb
    by_cases hab:a=b
    · subst b
      have hr := z.2.1
      rw [dist_eq_norm,add_sub_cancel_left] at hd
      exact not_lt_of_ge hr hd
    · have hs := TwoKinkPorts.center_separation a b hab
      have htri := dist_triangle (TwoKinkPorts.center a)
        (TwoKinkPorts.center a+(z:Plane)) (TwoKinkPorts.center b)
      have hx : dist (TwoKinkPorts.center a) (TwoKinkPorts.center a+(z:Plane))=‖(z:Plane)‖ := by
        rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
      rw [hx] at htri
      norm_num [portRadius,width] at hz hd
      linarith

def twoCollar (a:TwoKinkPorts.Label) : Collar→TwoKinkPorts.Outside :=
  collarBase TwoKinkPorts.outsideBase (TwoKinkPorts.center a) (two_allow a)

theorem isOpenEmbedding_twoCollar (a:TwoKinkPorts.Label) : IsOpenEmbedding (twoCollar a) :=
  isOpenEmbedding_collarBase _ _ _ (two_lower a)

def twoCollars : Collars→TwoKinkPorts.Outside := fun p=>twoCollar p.1 p.2

theorem injective_twoCollars : Injective twoCollars := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have he : TwoKinkPorts.center a+(x.1:Plane)=TwoKinkPorts.center b+(y.1:Plane) :=
    congrArg (fun q:TwoKinkPorts.Outside=>(q.1:Plane)) h
  have hab:a=b := by
    by_contra hab
    have ht := dist_triangle (TwoKinkPorts.center a)
      (TwoKinkPorts.center a+(x.1:Plane)) (TwoKinkPorts.center b)
    have hx : dist (TwoKinkPorts.center a) (TwoKinkPorts.center a+(x.1:Plane))=‖(x.1:Plane)‖ := by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    have hy : dist (TwoKinkPorts.center a+(x.1:Plane)) (TwoKinkPorts.center b)=‖(y.1:Plane)‖ := by
      rw [he,dist_eq_norm,add_sub_cancel_left]
    rw [hx,hy] at ht
    have hs := TwoKinkPorts.center_separation a b hab
    have hxn := x.1.2.2
    have hyn := y.1.2.2
    norm_num [portRadius,width] at hxn hyn
    linarith
  subst b
  exact congrArg (Sigma.mk a) ((isOpenEmbedding_twoCollar a).injective h)

theorem isOpenEmbedding_twoCollars : IsOpenEmbedding twoCollars := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_sigma (fun a=>(isOpenEmbedding_twoCollar a).continuous)
  · exact injective_twoCollars
  · exact isOpenMap_sigma.mpr (fun a=>(isOpenEmbedding_twoCollar a).isOpenMap)

theorem old_lower (b:Bool) (z:Plane) (hz:z∈outsideBase) :
    portRadius≤dist z (center b) := by
  by_contra h
  apply hz.2
  cases b
  · exact Or.inl (by simpa [GlobalSelfPlumbing.center] using mem_ball.mpr (lt_of_not_ge h))
  · exact Or.inr (by simpa [GlobalSelfPlumbing.center] using mem_ball.mpr (lt_of_not_ge h))

theorem old_allow (b:Bool) (z:Annulus) : center b+(z:Plane)∈outsideBase := by
  have hz := z.2.2
  have ht := norm_add_le (center b) (z:Plane)
  rw [norm_center] at ht
  have hd (c:Bool) : portRadius≤dist (center b+(z:Plane)) (center c) := by
    by_cases hbc:b=c
    · subst c
      simpa [dist_eq_norm] using z.2.1
    · have hs := dist_center_of_ne hbc
      have htri := dist_triangle (center b) (center b+(z:Plane)) (center c)
      have hx : dist (center b) (center b+(z:Plane))=‖(z:Plane)‖ := by
        rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
      rw [hx,hs] at htri
      norm_num [portRadius,width] at hz ⊢
      linarith
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · norm_num [portRadius,width] at hz
    linarith
  · rintro (h|h)
    · exact not_lt_of_ge (hd false) (by simpa [GlobalSelfPlumbing.center] using mem_ball.mp h)
    · exact not_lt_of_ge (hd true) (by simpa [GlobalSelfPlumbing.center] using mem_ball.mp h)

def oldCollar (b:Bool) : Collar→Outside := collarBase outsideBase (center b) (old_allow b)

theorem isOpenEmbedding_oldCollar (b:Bool) : IsOpenEmbedding (oldCollar b) :=
  isOpenEmbedding_collarBase _ _ _ (old_lower b)

def oldPair : (Σ _ : Bool,Collar)→Outside := fun p=>oldCollar p.1 p.2

theorem injective_oldPair : Injective oldPair := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have he : center a+(x.1:Plane)=center b+(y.1:Plane) :=
    congrArg (fun q:Outside=>(q.1:Plane)) h
  have hab:a=b := by
    by_contra hab
    have ht := dist_triangle (center a) (center a+(x.1:Plane)) (center b)
    have hx : dist (center a) (center a+(x.1:Plane))=‖(x.1:Plane)‖ := by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    have hy : dist (center a+(x.1:Plane)) (center b)=‖(y.1:Plane)‖ := by
      rw [he,dist_eq_norm,add_sub_cancel_left]
    rw [hx,hy,dist_center_of_ne hab] at ht
    have hxn := x.1.2.2
    have hyn := y.1.2.2
    norm_num [portRadius,width] at hxn hyn
    linarith
  subst b
  exact congrArg (Sigma.mk a) ((isOpenEmbedding_oldCollar a).injective h)

theorem isOpenEmbedding_oldPair : IsOpenEmbedding oldPair := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_sigma (fun b=>(isOpenEmbedding_oldCollar b).continuous)
  · exact injective_oldPair
  · exact isOpenMap_sigma.mpr (fun b=>(isOpenEmbedding_oldCollar b).isOpenMap)

def oldCollars : Collars→(Σ _ : Bool,Outside) := fun p=>⟨p.1.1,oldCollar p.1.2 p.2⟩

theorem injective_oldCollars : Injective oldCollars := by
  rintro ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩ h
  have hac:a=c := congrArg Sigma.fst h
  subst c
  have he : (⟨b,x⟩:Σ _ :Bool,Collar)=⟨d,y⟩ := injective_oldPair (eq_of_heq (Sigma.mk.inj h).2)
  have hbd:b=d := congrArg Sigma.fst he
  subst d
  have hxy:x=y := eq_of_heq (Sigma.mk.inj he).2
  subst y
  rfl

theorem isOpenEmbedding_oldCollars : IsOpenEmbedding oldCollars := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · apply continuous_sigma
    rintro ⟨a,b⟩
    exact continuous_sigmaMk.comp (isOpenEmbedding_oldCollar b).continuous
  · exact injective_oldCollars
  · apply isOpenMap_sigma.mpr
    rintro ⟨a,b⟩
    exact isOpenMap_sigmaMk.comp (isOpenEmbedding_oldCollar b).isOpenMap

/-- The actual port face is present in the common annular collar. -/
def portCollar (a:TwoKinkPorts.Trace) : Collars :=
  ⟨a.1,(⟨a.2.1,by
    change portRadius≤‖(a.2.1:Plane)‖ ∧ ‖(a.2.1:Plane)‖<portRadius+width
    rw [mem_sphere_zero_iff_norm.mp a.2.1.2]
    constructor
    · rfl
    · norm_num [width]⟩,a.2.2)⟩

theorem twoCollars_port (a:TwoKinkPorts.Trace) :
    twoCollars (portCollar a)=TwoKinkPorts.outsidePort a := rfl

theorem oldCollars_port (a:TwoKinkPorts.Trace) :
    oldCollars (portCollar a)=⟨a.1.1,outsidePorts (a.1.2,a.2)⟩ := rfl
end Poincare4D.TwoKinkAtlas
