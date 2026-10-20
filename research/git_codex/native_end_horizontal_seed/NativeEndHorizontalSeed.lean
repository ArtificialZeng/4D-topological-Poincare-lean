import ProductEndHorizontalSeed
import ActualRegularSlabField

/-! Genuine full-neighborhood joint spatial seeds for arbitrary smooth H on
the ORIGINAL capped W. No fixed baseline/collar formula for H is assumed. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeEndHorizontalSeed

open ProperCobordism BoundaryCompatibleSeed DifferentialGeometry.Manifold

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- Noncriticality of the ORIGINAL bottom restriction gives an actual joint
smooth spatial seed on a full W×R neighborhood, with pointwise rate -1 and
zero original-height rate on the whole neighborhood. -/
theorem exists_bottom_joint_horizontal_seed
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hH : ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H)
    (s₀ : ℝ) (p : P)
    (hreg : ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : P => H (bottom (U : Set P) x,s₀)) p) :
    ∃ O : Set (CappedCylinder (U : Set P) × ℝ), (bottom (U : Set P) p,s₀)∈O ∧
      IsOpen O ∧
      ∃ V : (z : CappedCylinder (U : Set P) × ℝ) →
          TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z.1,
        ContMDiffOn (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ))
          (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
          (fun z => (⟨z.1,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)) O ∧
        (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
          (fun x => H (x,s₀)) (bottom (U : Set P) p) (V (bottom (U : Set P) p,s₀)) : ℝ) = -1 ∧
        ∀ z∈O, (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
          (height U) z.1 (V z) : ℝ) = 0 := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let e := (openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
    ⟨bottom (U : Set P) p⟩).symm
  have hval (q:P×unitInterval) (hq:q∈e.source) : (e q).val = q := e.left_inv hq
  have hsrc (x:P) : (x,0)∈e.source := by
    change (x,0)∈(openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
      ⟨bottom (U : Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact Or.inl zero_lt_one
  have hend (x:P) : e (x,0) = bottom (U : Set P) x := Subtype.ext (hval _ (hsrc x))
  have hg : ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun x => H (x,s₀)) :=
    hH.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨O,hp,hO,-,V,hV,hr,hh⟩ := exists_product_end_horizontal_seed e
    (fun x => H (x,s₀)) (height U) hg 0 hsrc
    (fun q hq => congrArg (fun z:P×unitInterval => (z.2 : ℝ)) (hval q hq)) p
    (by simpa only [hend] using hreg)
  refine ⟨O ×ˢ (univ : Set ℝ),⟨?_,mem_univ _⟩,hO.prod isOpen_univ,
    fun z => V z.1,?_,?_,?_⟩
  · simpa only [hend] using hp
  · exact hV.comp contMDiff_fst.contMDiffOn (fun _ hz => hz.1)
  · erw [hend p] at hr
    exact hr
  · intro z hz
    exact hh z.1 hz.1

/-- The original top U has the same actual joint horizontal seed, using its
own genuine product chart at height 1. -/
theorem exists_top_joint_horizontal_seed
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hH : ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H)
    (s₀ : ℝ) (p : U)
    (hreg : ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : U => H (top (U : Set P) x,s₀)) p) :
    ∃ O : Set (CappedCylinder (U : Set P) × ℝ), (top (U : Set P) p,s₀)∈O ∧
      IsOpen O ∧
      ∃ V : (z : CappedCylinder (U : Set P) × ℝ) →
          TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z.1,
        ContMDiffOn (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ))
          (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
          (fun z => (⟨z.1,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)) O ∧
        (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
          (fun x => H (x,s₀)) (top (U : Set P) p) (V (top (U : Set P) p,s₀)) : ℝ) = -1 ∧
        ∀ z∈O, (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
          (height U) z.1 (V z) : ℝ) = 0 := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let eA := DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (openSubtypePartialDiffeomorph (𝓘(ℝ,Euclidean4)) U ⟨p⟩)
    (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).toPartialDiffeomorph
  let eB := (openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
    ⟨top (U : Set P) p⟩).symm
  let e := eA.trans eB
  have hsrc (q:U×unitInterval) : q∈e.source := by
    change q∈eA.source ∧ eA q∈eB.source
    refine ⟨⟨mem_univ _,mem_univ _⟩,?_⟩
    change (q.1.val,q.2)∈(openSubtypePartialDiffeomorph J (CappedBoundary.cappedOpen U)
      ⟨top (U : Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact Or.inr q.1.property
  have hval (q:U×unitInterval) : (e q).val = (q.1.val,q.2) := eB.left_inv (hsrc q).2
  have hend (x:U) : e (x,1) = top (U : Set P) x := Subtype.ext (hval _)
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ U :=
    { U.instHasGroupoid (contDiffGroupoid ∞ (𝓘(ℝ,Euclidean4))) with }
  have hg : ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun x => H (x,s₀)) :=
    hH.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨O,hp,hO,-,V,hV,hr,hh⟩ := exists_product_end_horizontal_seed e
    (fun x => H (x,s₀)) (height U) hg 1 (fun x => hsrc (x,1))
    (fun q _ => congrArg (fun z:P×unitInterval => (z.2 : ℝ)) (hval q)) p
    (by simpa only [hend] using hreg)
  refine ⟨O ×ˢ (univ : Set ℝ),⟨?_,mem_univ _⟩,hO.prod isOpen_univ,
    fun z => V z.1,?_,?_,?_⟩
  · simpa only [hend] using hp
  · exact hV.comp contMDiff_fst.contMDiffOn (fun _ hz => hz.1)
  · erw [hend p] at hr
    exact hr
  · intro z hz
    exact hh z.1 hz.1

end Poincare4D.NativeEndHorizontalSeed

#print axioms Poincare4D.NativeEndHorizontalSeed.exists_bottom_joint_horizontal_seed
#print axioms Poincare4D.NativeEndHorizontalSeed.exists_top_joint_horizontal_seed
