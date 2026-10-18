import NativeEndFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.NativeFlow
open ProperCobordism BoundaryCompatibleSeed DifferentialGeometry.Manifold
variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- Actual native tangency, as supplied by the frozen regular-slab field. -/
def TangentToEnds (V : (z:CappedCylinder (U:Set P))→
    TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z) : Prop :=
  ∀z∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
    NormedSpace.fromTangentSpace (height U z)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) (height U) z (V z))=0

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
private theorem smooth_height :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ (height U) :=
  contMDiff_subtypeVal_Icc.comp
    (contMDiff_snd.comp (contMDiff_subtype_val (U:=CappedBoundary.cappedOpen U)))

/-- Genuine local integral curves through the original bottom; the chosen
curves remain on that same bottom for all times where they are considered. -/
theorem exists_bottom_integralCurveAt
    (V : (z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) (p:P) :
    ∃γ:ℝ→CappedCylinder (U:Set P),γ 0=bottom (U:Set P) p ∧ IsMIntegralCurveAt γ V 0 ∧
      ∀t:ℝ,γ t∈range (bottom (U:Set P)) := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let e := (openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
    ⟨bottom (U:Set P) p⟩).symm
  have hval (q:P×unitInterval) (hq:q∈e.source) : (e q).val=q := e.left_inv hq
  have hsrc (x:P) : (x,0)∈e.source := by
    change (x,0)∈(openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
      ⟨bottom (U:Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact Or.inl zero_lt_one
  have hend (x:P) : e (x,0)=bottom (U:Set P) x := Subtype.ext (hval _ (hsrc x))
  obtain ⟨γ,hγ0,hγ,hγend⟩ := exists_integralCurveAt_product_end e V hV (height U)
    (smooth_height U)
    (fun q hq=>congrArg (fun q:P×unitInterval=>(q.2:ℝ)) (hval q hq)) 0 hsrc
    (by intro x; rw [hend]; exact htan _ (Or.inl (mem_range_self x))) p
  refine ⟨γ,hγ0.trans (hend p),hγ,?_⟩
  intro t
  obtain ⟨⟨x,s⟩,⟨_,hs⟩,he⟩ := hγend t
  have hs0 : s=0 := hs
  subst s
  exact ⟨x,(hend x).symm.trans he⟩

/-- Genuine local integral curves through the original top, using its
original open base U and native interval chart. -/
theorem exists_top_integralCurveAt
    (V : (z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) (p:U) :
    ∃γ:ℝ→CappedCylinder (U:Set P),γ 0=top (U:Set P) p ∧ IsMIntegralCurveAt γ V 0 ∧
      ∀t:ℝ,γ t∈range (top (U:Set P)) := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let eA := DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (openSubtypePartialDiffeomorph (𝓘(ℝ,Euclidean4)) U ⟨p⟩)
    (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).toPartialDiffeomorph
  let eB := (openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
    ⟨top (U:Set P) p⟩).symm
  let e := eA.trans eB
  have hsrc (q:U×unitInterval) : q∈e.source := by
    change q∈eA.source ∧ eA q∈eB.source
    refine ⟨⟨mem_univ _,mem_univ _⟩,?_⟩
    change (q.1.val,q.2)∈(openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
      ⟨top (U:Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact Or.inr q.1.property
  have hval (q:U×unitInterval) : (e q).val=(q.1.val,q.2) := eB.left_inv (hsrc q).2
  have hend (x:U) : e (x,1)=top (U:Set P) x := Subtype.ext (hval _)
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ U :=
    { U.instHasGroupoid (contDiffGroupoid ∞ (𝓘(ℝ,Euclidean4))) with }
  obtain ⟨γ,hγ0,hγ,hγend⟩ := exists_integralCurveAt_product_end e V hV (height U)
    (smooth_height U)
    (fun q _=>congrArg (fun q:P×unitInterval=>(q.2:ℝ)) (hval q)) 1 (fun x=>hsrc (x,1))
    (by intro x; rw [hend]; exact htan _ (Or.inr (mem_range_self x))) p
  refine ⟨γ,hγ0.trans (hend p),hγ,?_⟩
  intro t
  obtain ⟨⟨x,s⟩,⟨_,hs⟩,he⟩ := hγend t
  have hs1 : s=1 := hs
  subst s
  exact ⟨x,(hend x).symm.trans he⟩

/-- Local existence at EVERY original point of W, including both actual
ends. This consumes the genuine native tangency supplied in resume 003. -/
theorem exists_capped_integralCurveAt
    (V : (z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) (z:CappedCylinder (U:Set P)) :
    ∃γ:ℝ→CappedCylinder (U:Set P),γ 0=z ∧ IsMIntegralCurveAt γ V 0 := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  by_cases hb : z∈range (bottom (U:Set P))
  · obtain ⟨p,rfl⟩ := hb
    obtain ⟨γ,hγ0,hγ,_⟩ := exists_bottom_integralCurveAt U V hV htan p
    exact ⟨γ,hγ0,hγ⟩
  by_cases ht : z∈range (top (U:Set P))
  · obtain ⟨p,rfl⟩ := ht
    obtain ⟨γ,hγ0,hγ,_⟩ := exists_top_integralCurveAt U V hV htan p
    exact ⟨γ,hγ0,hγ⟩
  have hz : J.IsInteriorPoint z := (J.isInteriorPoint_iff_not_isBoundaryPoint z).mpr (by
    intro h
    have he : z∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) :=
      (CappedBoundary.boundary_eq_ends (E:=Euclidean4) U) ▸ h
    exact he.elim hb ht)
  exact exists_isMIntegralCurveAt_of_contMDiffAt 0
    ((hV.of_le (by simp : (1:WithTop ℕ∞)≤∞)).contMDiffAt) hz
end Poincare4D.NativeFlow
