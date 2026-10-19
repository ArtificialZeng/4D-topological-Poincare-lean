import Poincare4D.TwoKinkBoundaryDefs

/-! The already constructed common annular quotient preserves the literal
boundary sets on every representative. Compatible charts are transported
on their entire sources, not merely at their selected centres. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkBoundary
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open HalfSpaceBoundaryRestriction
open TwoKinkAtlas (Collars modelHomeomorph modelMap actualMap)

def sigmaBoundary (sign:Bool→Bool):Set (Σk,Space (sign k)):=
  {q | q.2∈GlobalPlumbingBoundaryDefs.boundarySet (sign q.1)}

def modelBoundary (sign:Bool→Bool):Set (TwoKinkAtlas.ModelSpace sign):=
  modelHomeomorph sign ⁻¹' sigmaBoundary sign

theorem exists_model_boundary_chart (sign:Bool→Bool) (x:TwoKinkAtlas.ModelSpace sign):
    ∃e:OpenPartialHomeomorph (TwoKinkAtlas.ModelSpace sign) Model,
      x∈e.source ∧ Compatible e (modelBoundary sign):=by
  let h:=modelHomeomorph sign
  obtain ⟨k,q,hq⟩ : ∃k q,h x=⟨k,q⟩:=⟨(h x).1,(h x).2,rfl⟩
  let :Nonempty (Space (sign k)):=⟨q⟩
  obtain ⟨e,he,hcomp⟩:=BoundaryCompatibleAtlas.exists_chart (sign k) q
  let es:=ActualAttachmentAtlas.transportChart id IsOpenEmbedding.id
    (@Sigma.mk Bool (fun k=>Space (sign k)) k) IsOpenEmbedding.sigmaMk e
  have hs:Compatible es (sigmaBoundary sign):=by
    apply ActualAttachmentBoundary.transportChart_compatible
    intro y hy
    exact hcomp y hy
  refine ⟨h.toOpenPartialHomeomorph.trans es,?_,?_⟩
  · change x∈h.toOpenPartialHomeomorph.source ∧ h x∈es.source
    constructor
    · trivial
    · rw [hq]
      exact ActualAttachmentAtlas.transportChart_mem id IsOpenEmbedding.id
        (@Sigma.mk Bool (fun k=>Space (sign k)) k) IsOpenEmbedding.sigmaMk e q he
  · intro y hy
    change (es (h y)).val 0=0 ↔ h y∈sigmaBoundary sign
    exact hs (h y) hy.2

theorem old_boundary_of_base_lt (p:Outside) (hp:‖(p.1:Plane)‖<3):
    p∈GlobalPlumbingBoundaryDefs.outsideBoundary ↔ ¬‖(p.2:Plane)‖<normalRadius:=by
  change ¬(‖(p.1:Plane)‖<3 ∧ ‖(p.2:Plane)‖<normalRadius) ↔ _
  simp only [hp,true_and]

theorem outside_boundary_of_base_lt (p:TwoKinkPorts.Outside) (hp:‖(p.1:Plane)‖<3):
    p∈outsideBoundary ↔ ¬‖(p.2:Plane)‖<normalRadius:=by
  change ¬(‖(p.1:Plane)‖<3 ∧ ‖(p.2:Plane)‖<normalRadius) ↔ _
  simp only [hp,true_and]

theorem oldCollars_base_lt (a:Collars):‖((TwoKinkAtlas.oldCollars a).2.1:Plane)‖<3:=by
  have ht:=norm_add_le (center a.1.2) (a.2.1:Plane)
  rw [norm_center] at ht
  have hz:=a.2.1.2.2
  norm_num [portRadius,TwoKinkAtlas.width] at hz
  change ‖center a.1.2+(a.2.1:Plane)‖<3
  linarith

theorem twoCollars_base_lt (a:Collars):‖((TwoKinkAtlas.twoCollars a).1:Plane)‖<3:=by
  have ht:=norm_add_le (TwoKinkPorts.center a.1) (a.2.1:Plane)
  have hc:=TwoKinkPorts.norm_center_le a.1
  have hz:=a.2.1.2.2
  norm_num [portRadius,TwoKinkAtlas.width] at hz
  change ‖TwoKinkPorts.center a.1+(a.2.1:Plane)‖<3
  linarith

theorem common_boundary_iff (sign:Bool→Bool) (z:TwoKinkAtlas.CommonSpace sign):
    modelMap sign z∈modelBoundary sign ↔ actualMap sign z∈boundarySet sign:=by
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inl q =>
      rcases q with ⟨k,q⟩
      change GlobalSelfPlumbing.localInclusion (sign k) q∈GlobalPlumbingBoundaryDefs.boundarySet (sign k) ↔
        TwoKinkPlumbing.localInclusion sign k q∈boundarySet sign
      rw [GlobalPlumbingBoundaryDefs.localInclusion_mem_iff,localInclusion_mem_iff]
    | inr a =>
      change GlobalSelfPlumbing.outsideInclusion (sign a.1.1) (TwoKinkAtlas.oldCollars a).2∈
        GlobalPlumbingBoundaryDefs.boundarySet (sign a.1.1) ↔
        TwoKinkPlumbing.outsideInclusion sign (TwoKinkAtlas.twoCollars a)∈boundarySet sign
      rw [GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff,outsideInclusion_mem_iff,
        old_boundary_of_base_lt _ (oldCollars_base_lt a),
        outside_boundary_of_base_lt _ (twoCollars_base_lt a)]
      rfl

theorem exists_compatible_chart_local (sign:Bool→Bool) (q:TwoKinkPlumbing.LocalPatches sign):
    ∃e:OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model,
      TwoKinkPlumbing.localsInclusion sign q∈e.source ∧ Compatible e (boundarySet sign):=by
  let z:TwoKinkAtlas.CommonSpace sign:=adjunctionCell _ TwoKinkAtlas.portCollar q
  let :Nonempty (TwoKinkAtlas.CommonSpace sign):=⟨z⟩
  obtain ⟨e,he,hcomp⟩:=exists_model_boundary_chart sign (modelMap sign z)
  refine ⟨ActualAttachmentAtlas.transportChart _ (TwoKinkAtlas.isOpenEmbedding_modelMap sign)
    _ (TwoKinkAtlas.isOpenEmbedding_actualMap sign) e,
    ActualAttachmentAtlas.transportChart_mem _ (TwoKinkAtlas.isOpenEmbedding_modelMap sign)
      _ (TwoKinkAtlas.isOpenEmbedding_actualMap sign) e z he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  intro y hy
  exact (hcomp _ hy).trans (common_boundary_iff sign y)
end Poincare4D.TwoKinkBoundary
