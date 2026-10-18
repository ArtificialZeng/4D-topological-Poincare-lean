import CappedNativeLocalFlow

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

/-- Joint native smooth dependence on time and the ORIGINAL bottom initial point.
The parameter neighborhood is open in its actual end base P. -/
theorem exists_bottom_joint_integralCurves
    (V : (z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) (p:P) :
    ∃O:Set P,IsOpen O ∧ p∈O ∧ ∃T:ℝ,0<T ∧ ∃Φ:P→ℝ→CappedCylinder (U:Set P),
      (∀x∈O,Φ x 0=bottom (U:Set P) x) ∧
      ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euclidean4)))
        ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
        (fun q:ℝ×P=>Φ q.2 q.1) (Ioo (-T) T ×ˢ O) ∧
      (∀x∈O,∀t∈Ioo (-T) T,
        HasMFDerivAt 𝓘(ℝ,ℝ) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (Φ x) t
          ((1:ℝ→L[ℝ]ℝ).smulRight (V (Φ x t)))) ∧
      ∀x t,Φ x t∈range (bottom (U:Set P)) := by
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
  obtain ⟨O,hO,hp,T,hT,Φ,hinit,hsm,hderiv,hendall⟩ := exists_joint_integralCurves_product_end e V hV (height U)
    (contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (U:=CappedBoundary.cappedOpen U))))
    (fun q hq=>congrArg (fun q:P×unitInterval=>(q.2:ℝ)) (hval q hq)) 0 hsrc
    (by intro x; rw [hend]; exact htan _ (Or.inl (mem_range_self x))) p
  refine ⟨O,hO,hp,T,hT,Φ,?_,hsm,hderiv,?_⟩
  · intro x hx
    exact (hinit x hx).trans (hend x)
  · intro x t
    obtain ⟨⟨y,s⟩,⟨_,hs⟩,he⟩ := hendall x t
    have hsτ:s=0 := hs
    subst s
    exact ⟨y,(hend y).symm.trans he⟩

/-- Joint native smooth dependence on time and the ORIGINAL top initial point.
The parameter neighborhood is open in its actual end base U. -/
theorem exists_top_joint_integralCurves
    (V : (z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V) (p:U) :
    ∃O:Set U,IsOpen O ∧ p∈O ∧ ∃T:ℝ,0<T ∧ ∃Φ:U→ℝ→CappedCylinder (U:Set P),
      (∀x∈O,Φ x 0=top (U:Set P) x) ∧
      ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euclidean4)))
        ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
        (fun q:ℝ×U=>Φ q.2 q.1) (Ioo (-T) T ×ˢ O) ∧
      (∀x∈O,∀t∈Ioo (-T) T,
        HasMFDerivAt 𝓘(ℝ,ℝ) ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (Φ x) t
          ((1:ℝ→L[ℝ]ℝ).smulRight (V (Φ x t)))) ∧
      ∀x t,Φ x t∈range (top (U:Set P)) := by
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
  obtain ⟨O,hO,hp,T,hT,Φ,hinit,hsm,hderiv,hendall⟩ := exists_joint_integralCurves_product_end e V hV (height U)
    (contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (U:=CappedBoundary.cappedOpen U))))
    (fun q _=>congrArg (fun q:P×unitInterval=>(q.2:ℝ)) (hval q)) 1 (fun x=>hsrc (x,1))
    (by intro x; rw [hend]; exact htan _ (Or.inr (mem_range_self x))) p
  refine ⟨O,hO,hp,T,hT,Φ,?_,hsm,hderiv,?_⟩
  · intro x hx
    exact (hinit x hx).trans (hend x)
  · intro x t
    obtain ⟨⟨y,s⟩,⟨_,hs⟩,he⟩ := hendall x t
    have hsτ:s=1 := hs
    subst s
    exact ⟨y,(hend y).symm.trans he⟩

end Poincare4D.NativeFlow
