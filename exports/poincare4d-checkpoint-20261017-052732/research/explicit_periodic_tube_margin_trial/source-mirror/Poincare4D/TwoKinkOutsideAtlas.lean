import Poincare4D.TwoKinkLocalAtlas

/-! Off-trace outside points are covered by actual translated open windows.
The retained outer circle uses the same outside band as the one-kink model. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkAtlas
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing

section Generic
variable {Y Z:Type*} [TopologicalSpace Y] [TopologicalSpace Z]
variable (f:Y→Z) (hf:IsOpenEmbedding f) (S:Set Z) (hS:∀y,f y∈S)

def intoSubset :Y→S:=fun y=>⟨f y,hS y⟩

include hf in
theorem isOpenEmbedding_intoSubset :IsOpenEmbedding (intoSubset f S hS) := by
  refine ⟨hf.isEmbedding.codRestrict _ _,?_⟩
  have he:range (intoSubset f S hS)=(Subtype.val:S→Z)⁻¹' range f := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩
    · rintro ⟨y,hy⟩; exact ⟨y,Subtype.ext hy⟩
  rw [he]
  exact hf.isOpen_range.preimage continuous_subtype_val
end Generic

section Lower
variable {A B X Y:Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
variable (i:A→B) (f:A→X) (hi:Injective i) (hclosed:IsClosed (range f))
variable (w:Y→X) (hw:IsOpenEmbedding w) (hmiss:∀y,w y∉range f)

def lowerWindow :Y→AdjunctionSpace i f:=adjunctionLower (i:=i) f ∘ w

include hi hclosed hw hmiss in
theorem isOpenEmbedding_lowerWindow :IsOpenEmbedding (lowerWindow i f w) :=
  (AdjunctionOffTrace.isOpenEmbedding_parentAwayMap i f hi hclosed).comp
    (isOpenEmbedding_intoSubset w hw (range f)ᶜ hmiss)
end Lower

def freeBase :Set Plane:={z | ‖z‖<3 ∧ ∀a:TwoKinkPorts.Label,portRadius<dist z (TwoKinkPorts.center a)}

theorem isOpen_freeBase :IsOpen freeBase := by
  apply (isOpen_lt continuous_norm continuous_const).inter
  have h:=isOpen_iInter_of_finite (fun a:TwoKinkPorts.Label=>
    isOpen_lt (continuous_const (y:=portRadius))
      ((continuous_id:Continuous (fun z:Plane=>z)).dist (continuous_const (y:=TwoKinkPorts.center a))))
  have he: {z:Plane | ∀a:TwoKinkPorts.Label,portRadius<dist z (TwoKinkPorts.center a)}=
      ⋂a:TwoKinkPorts.Label,{z:Plane|portRadius<dist z (TwoKinkPorts.center a)}:=by
    ext z
    simp
  change IsOpen ({z:Plane | ∀a:TwoKinkPorts.Label,portRadius<dist z (TwoKinkPorts.center a)}:Set Plane)
  rw [he]
  exact h

theorem freeBase_subset :freeBase⊆TwoKinkPorts.outsideBase := by
  rintro z ⟨hz,ha⟩
  refine ⟨mem_closedBall_zero_iff.mpr hz.le,?_⟩
  intro h
  obtain ⟨a,ha'⟩:=mem_iUnion.mp h
  exact (not_lt_of_ge (ha a).le) (mem_ball.mp ha')

def innerWindow (q:Plane) :Set Plane:=freeBase ∩ ball q (1/2)
abbrev InnerWindow (q:Plane):=innerWindow q × NormalDisk

theorem isOpen_innerWindow (q:Plane):IsOpen (innerWindow q):=isOpen_freeBase.inter isOpen_ball

def innerNew (q:Plane):InnerWindow q→TwoKinkPorts.Outside:=
  Prod.map (fun z=>⟨z.1,freeBase_subset z.2.1⟩) id

theorem isOpenEmbedding_innerNew (q:Plane):IsOpenEmbedding (innerNew q):=by
  apply IsOpenEmbedding.prodMap _ IsOpenEmbedding.id
  exact isOpenEmbedding_intoSubset Subtype.val (isOpen_innerWindow q).isOpenEmbedding_subtypeVal
    TwoKinkPorts.outsideBase (fun z=>freeBase_subset z.2.1)

theorem smallBase_mem (z:Plane) (hz:‖z‖<1/2):z∈outsideBase := by
  refine ⟨mem_closedBall_zero_iff.mpr (by linarith),?_⟩
  have hd (b:Bool):portRadius≤dist z (center b):=by
    have ht:=dist_triangle (center b) z 0
    rw [dist_zero_right,dist_zero_right,norm_center,dist_comm] at ht
    norm_num [portRadius] at *
    linarith
  rintro (h|h)
  · exact not_lt_of_ge (hd false) (by simpa [GlobalSelfPlumbing.center] using mem_ball.mp h)
  · exact not_lt_of_ge (hd true) (by simpa [GlobalSelfPlumbing.center] using mem_ball.mp h)

def innerOld (q:Plane):InnerWindow q→Outside:=
  Prod.map (fun z=>⟨z.1-q,smallBase_mem _ (by simpa [mem_ball,dist_eq_norm] using z.2.2)⟩) id

theorem isOpenEmbedding_innerOld (q:Plane):IsOpenEmbedding (innerOld q):=by
  apply IsOpenEmbedding.prodMap _ IsOpenEmbedding.id
  have he:IsOpenEmbedding (fun z:innerWindow q=>(z:Plane)-q):=
    (Homeomorph.subRight q).isOpenEmbedding.comp (isOpen_innerWindow q).isOpenEmbedding_subtypeVal
  exact isOpenEmbedding_intoSubset _ he outsideBase _

theorem innerNew_misses (q:Plane) (z:InnerWindow q):innerNew q z∉range TwoKinkPorts.outsidePort:=by
  rintro ⟨a,ha⟩
  have he:TwoKinkPorts.center a.1+(a.2.1:Plane)=(z.1:Plane):=
    congrArg (fun p:TwoKinkPorts.Outside=>(p.1:Plane)) ha
  have hgt:=z.1.2.1.2 a.1
  rw [←he,dist_eq_norm,add_sub_cancel_left,mem_sphere_zero_iff_norm.mp a.2.1.2] at hgt
  exact lt_irrefl _ hgt

theorem innerOld_misses (q:Plane) (z:InnerWindow q):innerOld q z∉range outsidePorts:=by
  rintro ⟨a,ha⟩
  have he:center a.1+(a.2.1:Plane)=(z.1:Plane)-q:=
    congrArg (fun p:Outside=>(p.1:Plane)) ha
  have hs:‖(z.1:Plane)-q‖<1/2:=by simpa [mem_ball,dist_eq_norm] using z.1.2.2
  have ht:=norm_sub_le (center a.1+(a.2.1:Plane)) (a.2.1:Plane)
  rw [add_sub_cancel_right,norm_center,he,mem_sphere_zero_iff_norm.mp a.2.1.2] at ht
  norm_num [portRadius] at ht
  linarith

theorem freeBase_of_away (p:TwoKinkPorts.Outside) (hn:‖(p.1:Plane)‖<3)
    (hp:p∉range TwoKinkPorts.outsidePort):(p.1:Plane)∈freeBase:=by
  refine ⟨hn,fun a=>?_⟩
  have hle:=two_lower a p.1 p.1.2
  apply lt_of_le_of_ne hle
  intro he
  apply hp
  let z:sphere (0:Plane) portRadius:=⟨(p.1:Plane)-TwoKinkPorts.center a,
    mem_sphere_zero_iff_norm.mpr (by simpa [dist_eq_norm] using he.symm)⟩
  refine ⟨⟨a,(z,p.2)⟩,Prod.ext (Subtype.ext ?_) rfl⟩
  change TwoKinkPorts.center a+((p.1:Plane)-TwoKinkPorts.center a)=(p.1:Plane)
  abel

theorem exists_chart_outside_inner (sign:Bool→Bool) (p:TwoKinkPorts.Outside)
    (hn:‖(p.1:Plane)‖<3) (hp:p∉range TwoKinkPorts.outsidePort):
    ∃e:OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model,
      TwoKinkPlumbing.outsideInclusion sign p∈e.source:=by
  let q:Plane:=p.1
  let z:InnerWindow q:=(⟨p.1,freeBase_of_away p hn hp,by simp [q]⟩,p.2)
  let :Nonempty (InnerWindow q):=⟨z⟩
  have ho:=isOpenEmbedding_lowerWindow (localPorts false) outsidePorts (injective_localPorts false)
    isClosedEmbedding_outsidePorts.isClosed_range (innerOld q) (isOpenEmbedding_innerOld q) (innerOld_misses q)
  have ht:=isOpenEmbedding_lowerWindow (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort
    (TwoKinkPlumbing.injective_localPorts sign) TwoKinkPorts.isClosedEmbedding_outsidePort.isClosed_range
    (innerNew q) (isOpenEmbedding_innerNew q) (innerNew_misses q)
  obtain ⟨e,he⟩:=CompactPlumbingManifold.exists_chart false (lowerWindow _ _ (innerOld q) z)
  exact ⟨ActualAttachmentAtlas.transportChart _ ho _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ ho _ ht e z he⟩


def outerWindow:Set Plane:={z | ‖z‖≤3 ∧ 2<‖z‖}
abbrev OuterWindow:=outerWindow × NormalDisk

section OuterBase
variable (S:Set Plane) (hbound:∀z∈S,‖z‖≤3) (hallow:outerWindow⊆S)

def outerBase :outerWindow→S:=fun z=>⟨z,hallow z.2⟩

include hbound in
theorem isOpenEmbedding_outerBase:IsOpenEmbedding (outerBase S hallow):=by
  refine ⟨IsEmbedding.subtypeVal.codRestrict _ _,?_⟩
  have he:range (outerBase S hallow)={z:S | 2<‖(z:Plane)‖}:=by
    ext z
    constructor
    · rintro ⟨a,rfl⟩; exact a.2.2
    · intro hz
      exact ⟨⟨z,hbound z z.2,hz⟩,rfl⟩
  rw [he]
  exact isOpen_lt continuous_const continuous_subtype_val.norm
end OuterBase

theorem outerWindow_old:outerWindow⊆outsideBase:=by
  rintro z ⟨hz,hl⟩
  refine ⟨mem_closedBall_zero_iff.mpr hz,?_⟩
  have hd (b:Bool):portRadius≤dist z (center b):=by
    have ht:=dist_triangle z (center b) 0
    rw [dist_zero_right,dist_zero_right,norm_center] at ht
    norm_num [portRadius] at *
    linarith
  rintro (h|h)
  · exact not_lt_of_ge (hd false) (by simpa [GlobalSelfPlumbing.center] using mem_ball.mp h)
  · exact not_lt_of_ge (hd true) (by simpa [GlobalSelfPlumbing.center] using mem_ball.mp h)

theorem outerWindow_two:outerWindow⊆TwoKinkPorts.outsideBase:=fun _ hz=>
  TwoKinkPorts.outer_band_mem_base hz.1 hz.2.le

def outerOld:OuterWindow→Outside:=Prod.map (outerBase outsideBase outerWindow_old) id

def outerNew:OuterWindow→TwoKinkPorts.Outside:=
  Prod.map (outerBase TwoKinkPorts.outsideBase outerWindow_two) id

theorem isOpenEmbedding_outerOld:IsOpenEmbedding outerOld:=
  (isOpenEmbedding_outerBase outsideBase (fun _ hz=>mem_closedBall_zero_iff.mp hz.1) outerWindow_old).prodMap IsOpenEmbedding.id

theorem isOpenEmbedding_outerNew:IsOpenEmbedding outerNew:=
  (isOpenEmbedding_outerBase TwoKinkPorts.outsideBase (fun _ hz=>mem_closedBall_zero_iff.mp hz.1)
    outerWindow_two).prodMap IsOpenEmbedding.id

theorem outerOld_misses (z:OuterWindow):outerOld z∉range outsidePorts:=by
  rintro ⟨a,ha⟩
  have he:center a.1+(a.2.1:Plane)=(z.1:Plane):=
    congrArg (fun p:Outside=>(p.1:Plane)) ha
  have ht:=norm_add_le (center a.1) (a.2.1:Plane)
  rw [he,norm_center,mem_sphere_zero_iff_norm.mp a.2.1.2] at ht
  have hg:=z.1.2.2
  norm_num [portRadius] at ht
  linarith

theorem outerNew_misses (z:OuterWindow):outerNew z∉range TwoKinkPorts.outsidePort:=by
  rintro ⟨a,ha⟩
  have hn:=TwoKinkPorts.port_base_norm_le a.1 a.2.1
  have he:TwoKinkPorts.center a.1+(a.2.1:Plane)=(z.1:Plane):=
    congrArg (fun p:TwoKinkPorts.Outside=>(p.1:Plane)) ha
  rw [he] at hn
  have hg:=z.1.2.2
  linarith

theorem exists_chart_outside_outer (sign:Bool→Bool) (p:TwoKinkPorts.Outside)
    (hn:2<‖(p.1:Plane)‖):
    ∃e:OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model,
      TwoKinkPlumbing.outsideInclusion sign p∈e.source:=by
  let z:OuterWindow:=(⟨p.1,mem_closedBall_zero_iff.mp p.1.2.1,hn⟩,p.2)
  let :Nonempty OuterWindow:=⟨z⟩
  have ho:=isOpenEmbedding_lowerWindow (localPorts false) outsidePorts (injective_localPorts false)
    isClosedEmbedding_outsidePorts.isClosed_range outerOld isOpenEmbedding_outerOld outerOld_misses
  have ht:=isOpenEmbedding_lowerWindow (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort
    (TwoKinkPlumbing.injective_localPorts sign) TwoKinkPorts.isClosedEmbedding_outsidePort.isClosed_range
    outerNew isOpenEmbedding_outerNew outerNew_misses
  obtain ⟨e,he⟩:=CompactPlumbingManifold.exists_chart false (lowerWindow _ _ outerOld z)
  exact ⟨ActualAttachmentAtlas.transportChart _ ho _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ ho _ ht e z he⟩
end Poincare4D.TwoKinkAtlas
