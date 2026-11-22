import DGPBasic

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The identical thin shell has identical within-disk jets, including its
two edge circles. The shell has unique derivatives along both circles. -/
theorem shell_jets_from_admission {X : Set (W U)} {N : NeatFrontier U X} {B V : Set (W U)}
    (Q : AdmittedDisk N B V ℂ) {s : ℝ} (hs : Q.r ≤ s) (hs₁ : s < 1)
    {f : ℂ → W U} (hf : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f (closedBall 0 1))
    (he : EqOn f Q.seed (shell ℂ s)) {z : ℂ} (hz : z ∈ shell ℂ s) :
    Injective (mfderivWithin 𝓘(ℝ,ℂ) nativeModel f (closedBall 0 1) z) ∧
    (N.ρ (f z) = N.c → fderivWithin ℝ (N.ρ ∘ f) (closedBall 0 1) z ≠ 0) := by
  have hSub : shell ℂ s ⊆ shell ℂ Q.r := fun _ h => ⟨h.1,hs.trans h.2⟩
  have hU := (shell_uniqueDiffOn (E := ℂ) (Q.r_pos.trans_le hs) hs₁ z hz)
  have hUa : UniqueMDiffWithinAt 𝓘(ℝ,ℂ) (shell ℂ s) z := hU.uniqueMDiffWithinAt
  have hLeft := ((hf z hz.1).mdifferentiableWithinAt (by simp)).mfderivWithin_mono
    hUa (fun _ a => a.1)
  have hRight := ((Q.collar_smooth z (hSub hz)).mdifferentiableWithinAt (by simp)).mfderivWithin_mono
    hUa hSub
  have heD := mfderivWithin_congr (I := 𝓘(ℝ,ℂ)) (I' := nativeModel) he (he hz)
  refine ⟨?_,?_⟩
  · rw [← hLeft,heD,hRight]
    exact Q.collar_rank z (hSub hz)
  · intro hl
    have hEl : EqOn (N.ρ ∘ f) (N.ρ ∘ Q.seed) (shell ℂ s) := fun x hx => congrArg N.ρ (he hx)
    have hD := fderivWithin_congr (𝕜 := ℝ) hEl (hEl hz)
    have hDiffL := (contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((N.smooth.comp_contMDiffOn hf) z hz.1)).differentiableWithinAt (by simp)
    have hDiffR := (contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((N.smooth.comp_contMDiffOn Q.collar_smooth) z (hSub hz))).differentiableWithinAt (by simp)
    have hρL := (hDiffL.hasFDerivWithinAt.mono (show shell ℂ s ⊆ closedBall 0 1 from fun _ a => a.1)).fderivWithin hU
    have hρR := (hDiffR.hasFDerivWithinAt.mono hSub).fderivWithin hU
    rw [← hρL,hD,hρR]
    exact Q.collar_regular z (hSub hz) ((hEl hz).symm.trans hl)

end Poincare4D.H1.Handle.DGP
