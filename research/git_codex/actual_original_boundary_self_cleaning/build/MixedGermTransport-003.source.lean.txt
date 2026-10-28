import OriginalBoundaryCleanTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalBoundarySelfCleaning
open Set Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalMixedTransversality ActualFixedSheetTransverseStep ActualImmersionSelfPairs

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {d β g : ℂ → X}

/-- Equality germs preserve actual native matrices. This explicitly accounts
for Mathlib's tangent-space cast by evaluating its literal native identity. -/
theorem native_derivative_of_germ
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {f₀ f₁ : M → X} {x : M}
    (h : f₁ =ᶠ[𝓝 x] f₀) :
    (show E →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv I JFour f₁ x)=
      mfderiv I JFour f₀ x := by
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun A => A v) (h.mfderiv_eq (I:=I) (I':=JFour))

/-- Both derivatives are at the ORIGINAL plane point; pull back the real
function germ by fst, rather than replacing the original source by a model. -/
theorem plane_mixed_of_germs
    (V : Set (ℂ × ℂ)) (hOld : PlaneMixedSurjectiveOn d g V)
    (hGerm : ∀ p∈V, β p.1=g p.2 → β =ᶠ[𝓝 p.1] d) :
    PlaneMixedSurjectiveOn β g V := by
  intro p hp heq
  have h := hGerm p hp heq
  have hs := hOld p hp (h.eq_of_nhds.symm.trans heq)
  have hprod : (β ∘ Prod.fst) =ᶠ[𝓝 p] (d ∘ Prod.fst) :=
    h.comp_tendsto continuous_fst.continuousAt.tendsto
  have hder := native_derivative_of_germ (IPlane.prod IPlane) hprod
  rw [hder]
  exact hs

theorem sphere_mixed_of_germs
    (gs : DifferentialGeometry.Topology.CellBoundary 3 → X)
    (V : Set MixedSpace) (hOld : NativeMixedSurjectiveOn d gs V)
    (hGerm : ∀ p∈V, β p.1=gs p.2 → β =ᶠ[𝓝 p.1] d) :
    NativeMixedSurjectiveOn β gs V := by
  intro p hp heq
  have h := hGerm p hp heq
  have hs := hOld p hp (h.eq_of_nhds.symm.trans heq)
  have hprod : (β ∘ Prod.fst) =ᶠ[𝓝 p] (d ∘ Prod.fst) :=
    h.comp_tendsto continuous_fst.continuousAt.tendsto
  have hder := native_derivative_of_germ MixedModel hprod
  rw [hder]
  exact hs

end Poincare4D.ActualOriginalBoundarySelfCleaning
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.plane_mixed_of_germs
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.sphere_mixed_of_germs
