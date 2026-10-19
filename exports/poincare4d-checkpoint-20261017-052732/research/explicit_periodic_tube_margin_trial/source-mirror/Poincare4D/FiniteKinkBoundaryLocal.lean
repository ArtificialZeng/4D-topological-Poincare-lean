import Poincare4D.FiniteKinkBoundaryDefs

/-! The already constructed common annular quotient preserves the literal
boundary sets on every representative. Compatible charts are transported
on their entire sources, not merely at their selected centres. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkBoundary
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open HalfSpaceBoundaryRestriction
open FiniteKinkAtlas (Collars modelHomeomorph modelMap actualMap)
variable {n:ℕ}

def sigmaBoundary (sign:Fin n→Bool):Set (Σk,Space (sign k)):=
  {q | q.2∈GlobalPlumbingBoundaryDefs.boundarySet (sign q.1)}

def modelBoundary (sign:Fin n→Bool):Set (FiniteKinkAtlas.ModelSpace sign):=
  modelHomeomorph sign ⁻¹' sigmaBoundary sign

theorem exists_model_boundary_chart (sign:Fin n→Bool) (x:FiniteKinkAtlas.ModelSpace sign):
    ∃e:OpenPartialHomeomorph (FiniteKinkAtlas.ModelSpace sign) Model,
      x∈e.source ∧ Compatible e (modelBoundary sign):=by
  let h:=modelHomeomorph sign
  obtain ⟨k,q,hq⟩ : ∃k q,h x=⟨k,q⟩:=⟨(h x).1,(h x).2,rfl⟩
  let :Nonempty (Space (sign k)):=⟨q⟩
  obtain ⟨e,he,hcomp⟩:=BoundaryCompatibleAtlas.exists_chart (sign k) q
  let es:=ActualAttachmentAtlas.transportChart id IsOpenEmbedding.id
    (@Sigma.mk (Fin n) (fun k=>Space (sign k)) k) IsOpenEmbedding.sigmaMk e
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
        (@Sigma.mk (Fin n) (fun k=>Space (sign k)) k) IsOpenEmbedding.sigmaMk e q he
  · intro y hy
    change (es (h y)).val 0=0 ↔ h y∈sigmaBoundary sign
    exact hs (h y) hy.2

theorem old_boundary_of_base_lt (p:Outside) (hp:‖(p.1:Plane)‖<3):
    p∈GlobalPlumbingBoundaryDefs.outsideBoundary ↔ ¬‖(p.2:Plane)‖<normalRadius:=by
  change ¬(‖(p.1:Plane)‖<3 ∧ ‖(p.2:Plane)‖<normalRadius) ↔ _
  simp only [hp,true_and]

theorem outside_boundary_of_base_lt (p:FiniteKinkPorts.Outside n) (hp:‖(p.1:Plane)‖<FiniteKinkPorts.outerRadius n):
    p∈outsideBoundary ↔ ¬‖(p.2:Plane)‖<normalRadius:=by
  change ¬(‖(p.1:Plane)‖<FiniteKinkPorts.outerRadius n ∧ ‖(p.2:Plane)‖<normalRadius) ↔ _
  simp only [hp,true_and]

theorem oldCollars_base_lt (a:Collars n):‖((FiniteKinkAtlas.oldCollars a).2.1:Plane)‖<3:=by
  have ht:=norm_add_le (center a.1.2) (a.2.1:Plane)
  rw [norm_center] at ht
  have hz:=a.2.1.2.2
  norm_num [portRadius,TwoKinkAtlas.width] at hz
  change ‖center a.1.2+(a.2.1:Plane)‖<3
  linarith

theorem newCollars_base_lt (a:Collars n):‖((FiniteKinkAtlas.newCollars a).1:Plane)‖<FiniteKinkPorts.outerRadius n:=by
  have ht:=norm_add_le (FiniteKinkPorts.center a.1) (a.2.1:Plane)
  have hc:=FiniteKinkPorts.norm_center_le a.1
  have hz:=a.2.1.2.2
  norm_num [portRadius,TwoKinkAtlas.width] at hz
  change ‖FiniteKinkPorts.center a.1+(a.2.1:Plane)‖<FiniteKinkPorts.outerRadius n
  dsimp [FiniteKinkPorts.outerRadius]
  linarith

theorem common_boundary_iff (sign:Fin n→Bool) (z:FiniteKinkAtlas.CommonSpace sign):
    modelMap sign z∈modelBoundary sign ↔ actualMap sign z∈boundarySet sign:=by
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inl q =>
      rcases q with ⟨k,q⟩
      change GlobalSelfPlumbing.localInclusion (sign k) q∈GlobalPlumbingBoundaryDefs.boundarySet (sign k) ↔
        FiniteKinkPlumbing.localInclusion sign k q∈boundarySet sign
      rw [GlobalPlumbingBoundaryDefs.localInclusion_mem_iff,localInclusion_mem_iff]
    | inr a =>
      change GlobalSelfPlumbing.outsideInclusion (sign a.1.1) (FiniteKinkAtlas.oldCollars a).2∈
        GlobalPlumbingBoundaryDefs.boundarySet (sign a.1.1) ↔
        FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkAtlas.newCollars a)∈boundarySet sign
      rw [GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff,outsideInclusion_mem_iff,
        old_boundary_of_base_lt _ (oldCollars_base_lt a),
        outside_boundary_of_base_lt _ (newCollars_base_lt a)]
      rfl

theorem exists_compatible_chart_local (sign:Fin n→Bool) (q:FiniteKinkPlumbing.LocalPatches sign):
    ∃e:OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model,
      FiniteKinkPlumbing.localsInclusion sign q∈e.source ∧ Compatible e (boundarySet sign):=by
  let z:FiniteKinkAtlas.CommonSpace sign:=adjunctionCell _ FiniteKinkAtlas.portCollar q
  let :Nonempty (FiniteKinkAtlas.CommonSpace sign):=⟨z⟩
  obtain ⟨e,he,hcomp⟩:=exists_model_boundary_chart sign (modelMap sign z)
  refine ⟨ActualAttachmentAtlas.transportChart _ (FiniteKinkAtlas.isOpenEmbedding_modelMap sign)
    _ (FiniteKinkAtlas.isOpenEmbedding_actualMap sign) e,
    ActualAttachmentAtlas.transportChart_mem _ (FiniteKinkAtlas.isOpenEmbedding_modelMap sign)
      _ (FiniteKinkAtlas.isOpenEmbedding_actualMap sign) e z he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  intro y hy
  exact (hcomp _ hy).trans (common_boundary_iff sign y)
end Poincare4D.FiniteKinkBoundary
