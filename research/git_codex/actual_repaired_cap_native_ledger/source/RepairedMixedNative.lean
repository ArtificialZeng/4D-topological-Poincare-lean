import RepairedNativeTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapNativeLedger
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ActualOriginalSameCapBoundaryFrame
open ActualImmersionNormalFrame
open ManifoldRelativeImmersion ActualOriginalMixedTransversality
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Compose a real cap germ with the literal original product-source fst,
then compare actual mfderiv matrices in the true mixed difference. -/
theorem actual_mixed_difference_from_germ (f f' g : ℂ → X) (p : ℂ × ℂ)
    (hg : f'=ᶠ[𝓝 p.1] f) : nativeMixedDifference f' g p=nativeMixedDifference f g p := by
  have hpull : (f' ∘ Prod.fst)=ᶠ[𝓝 p] (f ∘ Prod.fst) :=
    hg.comp_tendsto continuous_fst.continuousAt
  have hd : (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (f' ∘ Prod.fst) p)=
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (f ∘ Prod.fst) p) :=
    hpull.mfderiv_eq.trans (by rfl)
  exact congrArg (fun A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
    A-(show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (g ∘ Prod.snd) p)) hd

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Original complex/complex source and true native mixed surjectivity remain. -/
theorem actual_mixed_transverse_transfer (f f' g : ℂ → X) (C : Set ℂ)
    (hrel : ∀ x∈disk,∀ y∈C,(f' x=g y ↔ f x=g y))
    (hg : ∀ x∈disk,∀ y∈C,f' x=g y → f'=ᶠ[𝓝 x] f)
    (ht : PlaneMixedSurjectiveOn f g (disk ×ˢ C)) :
    PlaneMixedSurjectiveOn f' g (disk ×ˢ C) := by
  intro p hp heq
  have hold := (hrel p.1 hp.1 p.2 hp.2).mp heq
  have hd := actual_mixed_difference_from_germ f f' g p (hg p.1 hp.1 p.2 hp.2 heq)
  have ho : Surjective (nativeMixedDifference f g p) := ht p hp hold
  change Surjective (nativeMixedDifference f' g p)
  rw [hd]
  exact ho
end Poincare4D.ActualRepairedCapNativeLedger
