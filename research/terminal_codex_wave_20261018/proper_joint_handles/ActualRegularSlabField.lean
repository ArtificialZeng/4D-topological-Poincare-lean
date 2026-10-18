import RegularSlabFields
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.RegularSlabFields
open ProperCobordism BoundaryCompatibleSeed
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Manifold
variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- A normalized field on a genuine open neighborhood in the original W,
with zero derivative of the original cylinder height. -/
def LocalHorizontalField (g : CappedCylinder (U:Set P)→ℝ)
    (N : Set (CappedCylinder (U:Set P))) (z : CappedCylinder (U:Set P)) : Prop :=
  ∃ O : Set (CappedCylinder (U:Set P)),z∈O ∧ IsOpen O ∧ O⊆N ∧
    ∃ V : (y:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) y,
      ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
        (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
        (fun y=>(⟨y,V y⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
          (CappedCylinder (U:Set P)))) O ∧
      (∀y∈O,NormedSpace.fromTangentSpace (g y)
        (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g y (V y))=-1) ∧
      (∀y∈O,NormedSpace.fromTangentSpace (height U y)
        (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) (height U) y (V y))=0)

/-- The bottom product germ supplies an actual native normalized horizontal
field; neither a transverse field nor a collar flow is assumed. -/
theorem exists_bottom_local_field
    (g : CappedCylinder (U:Set P)→ℝ) (f : P→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hform : EqOn g (bottomForm U f) N)
    (z : CappedCylinder (U:Set P)) (hz:z∈N)
    (hreg : ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f z.val.1) :
    LocalHorizontalField U g N z := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let e := (openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U) ⟨z⟩).symm
  have hval (q:P×unitInterval) (hq:q∈e.source) : (e q).val=q := e.left_inv hq
  obtain ⟨O,hzO,hO,hON,V,hV,hVr,hVh⟩ := exists_local_horizontal_transport e g (height U) f hf
    (fun t:unitInterval=>(t:ℝ)) contMDiff_subtypeVal_Icc N hN
    (by
      intro q hq hqN
      have hh := hform hqN
      change g (e q)=f (e q).val.1+((e q).val.2:ℝ) at hh
      simpa only [hval q hq] using hh)
    (by intro q hq; exact congrArg (fun p:P×unitInterval=>(p.2:ℝ)) (hval q hq))
    z (mem_univ _) hz hreg
  exact ⟨O,hzO,hO,fun y hy=>(hON hy).1,V,hV,hVr,hVh⟩

/-- The actual top product germ gives the same normalization while keeping
the original height fixed. The top base remains the original open U. -/
theorem exists_top_local_field
    (g : CappedCylinder (U:Set P)→ℝ) (f : U→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hform : EqOn g (topForm U f) N)
    (z : CappedCylinder (U:Set P)) (hz:z∈N) (hzU:z.val.1∈U)
    (hreg : ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f ⟨z.val.1,hzU⟩) :
    LocalHorizontalField U g N z := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let p : U := ⟨z.val.1,hzU⟩
  let eA := DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (openSubtypePartialDiffeomorph (𝓘(ℝ,Euclidean4)) U ⟨p⟩)
    (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).toPartialDiffeomorph
  let eB := (openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U) ⟨z⟩).symm
  let e := eA.trans eB
  have hsrc (q:U×unitInterval) : q∈e.source := by
    change q∈eA.source ∧ eA q∈eB.source
    refine ⟨⟨mem_univ _,mem_univ _⟩,?_⟩
    change (q.1.val,q.2)∈(openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U) ⟨z⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact Or.inr q.1.property
  have hval (q:U×unitInterval) : (e q).val=(q.1.val,q.2) := eB.left_inv (hsrc q).2
  have hc : e (p,z.val.2)=z := Subtype.ext (hval _)
  have htarget : z∈e.target := hc ▸ e.map_source (hsrc _)
  have hinv : e.symm z=(p,z.val.2) := by
    exact (congrArg (fun y=>e.symm y) hc.symm).trans (e.left_inv (hsrc _))
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ U :=
    { U.instHasGroupoid (contDiffGroupoid ∞ (𝓘(ℝ,Euclidean4))) with }
  obtain ⟨O,hzO,hO,hON,V,hV,hVr,hVh⟩ := exists_local_horizontal_transport e g (height U) f hf
    (fun t:unitInterval=>1-(t:ℝ)) (contMDiff_const.sub contMDiff_subtypeVal_Icc) N hN
    (by
      intro q _ hqN
      have hh := hform hqN
      change g (e q)=(if hp:(e q).val.1∈U then f ⟨(e q).val.1,hp⟩+
        (1-((e q).val.2:ℝ)) else 0) at hh
      simpa only [hval q,dite_eq_left q.1.property] using hh)
    (by intro q _; exact congrArg (fun p:P×unitInterval=>(p.2:ℝ)) (hval q))
    z htarget hz (by simpa only [hinv] using hreg)
  exact ⟨O,hzO,hO,fun y hy=>(hON hy).1,V,hV,hVr,hVh⟩

end Poincare4D.RegularSlabFields
