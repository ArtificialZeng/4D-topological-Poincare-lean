import H3OriginalMixedRaw

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualFixedSheetTransverseStep
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.ActualImmersionSelfPairs (tangentTransport)

namespace Poincare4D.H3.OriginalImmersedLens

private theorem smooth_set_congr {S T : Set E3} (e : S = T) [ChartedSpace E2 T] :
    letI := equalSetChartedSpace (H := E2) e
    ContMDiff SphereModel SphereModel ∞ (Homeomorph.setCongr e : S → T) := by
  subst S
  exact contMDiff_id

/-- The native sphere source of the fixed-sheet solver is the same original
norm sphere, with its canonical transported charted structure. -/
theorem original_cellBoundary3Sphere_smooth :
    ContMDiff SphereModel SphereModel ∞ (cellBoundary3Sphere : CellBoundary 3 → Sphere2) :=
  smooth_set_congr cellBoundary3_set_eq_sphere

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The mixed derivative from the fixed-sphere solver gives complementary
ranges of the two actual original derivatives, in the N7 tangent fibre. -/
theorem original_sphere_mixed_complementary {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Ω : Opens X) (β : ℂ → Ω) (f : Sphere2 → Ω)
    (hβ : ContMDiff IPlane JFour ∞ β) (hf : ContMDiff SphereModel JFour ∞ f) {C : Set ℂ}
    (hMixed : NativeMixedSurjectiveOn β (f ∘ cellBoundary3Sphere) (C ×ˢ univ))
    {x : ℂ} (hx : x ∈ C) (y : Sphere2) (he : (f y).val = (β x).val) :
    IsCompl (mfderiv IPlane JFour ((Subtype.val : Ω → X) ∘ β) x).range
      (((tangentTransport he).toContinuousLinearMap.comp
        (mfderiv SphereModel JFour ((Subtype.val : Ω → X) ∘ f) y)).range) := by
  let inc : Ω → X := Subtype.val
  have hi : ContMDiff JFour JFour ∞ inc := contMDiff_subtype_val (U := Ω)
  have hiInv : IsLocalDiffeomorph JFour JFour ∞ inc :=
    DifferentialGeometry.isLocalDiffeomorph_subtype_val Ω
  let p := cellBoundary3Sphere.symm y
  have hp : cellBoundary3Sphere p = y := cellBoundary3Sphere.apply_symm_apply y
  have hEq : f y = β x := Subtype.ext he
  have hpEq : (f ∘ cellBoundary3Sphere) p = β x := (congrArg f hp).trans hEq
  have hfC := hf.comp original_cellBoundary3Sphere_smooth
  have hr := hMixed (x,p) ⟨hx,mem_univ p⟩ hpEq.symm
  have hfst := mfderiv_comp (x,p) (hβ.mdifferentiableAt (x:=x) (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt MixedModel IPlane Prod.fst (x,p))
  have hsnd := mfderiv_comp (x,p) (hfC.mdifferentiableAt (x:=p) (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt MixedModel SphereModel Prod.snd (x,p))
  have hC := mfderiv_comp p (hf.mdifferentiableAt (x:=cellBoundary3Sphere p) (by simp))
    (original_cellBoundary3Sphere_smooth.mdifferentiableAt (x:=p) (by simp))
  rw [hfst,hsnd,mfderiv_fst,mfderiv_snd,hC,hp] at hr
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv JFour JFour inc (β x)
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour β x
  let B : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv SphereModel JFour f y
  let D : E2 →L[ℝ] E2 := mfderiv SphereModel SphereModel cellBoundary3Sphere p
  let A' : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour (inc ∘ β) x
  let B' : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv SphereModel JFour (inc ∘ f) y
  have hA' : A' = L.comp A :=
    mfderiv_comp x (hi.mdifferentiableAt (by simp)) (hβ.mdifferentiableAt (by simp))
  have hB' : B' = L.comp B := by
    change mfderiv SphereModel JFour (inc ∘ f) y = _
    rw [mfderiv_comp y (hi.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
    rw [hEq]
    rfl
  have hSurj : Surjective (A'.comp (ContinuousLinearMap.fst ℝ ℂ E2) -
      B'.comp (ContinuousLinearMap.snd ℝ ℂ E2)) := by
    intro w
    obtain ⟨v,hv⟩ := (hiInv.isInvertible_mfderiv (by simp) (β x)).surjective w
    obtain ⟨⟨a,b⟩,hab⟩ := hr v
    change A a - B (D b) = v at hab
    refine ⟨(a,D b),?_⟩
    change A' a - B' (D b) = w
    rw [hA',hB',ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,←map_sub,hab]
    exact hv
  have hTransport : (tangentTransport he).toContinuousLinearMap.comp B' = B' := by
    ext v
    exact Poincare4D.ActualLocalPairTransversality.tangentTransport_apply_native he (B' v)
  change IsCompl A'.range (((tangentTransport he).toContinuousLinearMap.comp B').range)
  rw [hTransport]
  exact mixed_ranges_complementary A' B' hSurj

end Poincare4D.H3.OriginalImmersedLens
