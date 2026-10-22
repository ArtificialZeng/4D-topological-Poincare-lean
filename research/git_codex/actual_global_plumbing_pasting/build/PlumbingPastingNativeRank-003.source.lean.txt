import PlumbingPastingLocal
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- Source translation retains the ORIGINAL product model and full native jet. -/
theorem source_translation_jet (x : ℂ) (p : Ambient) :
    HasMFDerivAt (IPlane.prod IPlane) (IPlane.prod IPlane)
      (fun q : Ambient=>(x+q.1,q.2)) p (ContinuousLinearMap.id ℝ Ambient) := by
  have hf : HasMFDerivAt (IPlane.prod IPlane) IPlane Prod.fst p
      (ContinuousLinearMap.fst ℝ ℂ ℂ) := hasMFDerivAt_fst p
  have hs : HasMFDerivAt (IPlane.prod IPlane) IPlane Prod.snd p
      (ContinuousLinearMap.snd ℝ ℂ ℂ) := hasMFDerivAt_snd p
  have hc : HasMFDerivAt (IPlane.prod IPlane) IPlane (fun _ : Ambient=>x) p
      (0 : Ambient →L[ℝ] ℂ) := hasMFDerivAt_const x p
  convert! (hc.add hf).prodMk hs using 1
  apply ContinuousLinearMap.ext
  rintro ⟨a,b⟩
  simp only [zero_add]
  rfl

/-- Actual pasted branch has full native rank on the ENTIRE original zero
section, including its support annulus. The normal-coordinate rank bound is
internally produced by the compact convex-jet supplier. -/
theorem supported_piece_native_rank (F : FreeImmersion d S) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (B : BranchJet F.H d x (c.symm : Ambient → X))
    {r : ℝ} (Q : SupportedBranchPiece F x c B r) (u : ℂ) (hu : x+u∈F.Omega) :
    Injective (mfderiv (IPlane.prod IPlane) JFour Q.H (u,0)) := by
  by_cases hU : u∈ball (0:ℂ) Q.radius
  · have hp : (u,0)∈openPolydisk Q.radius := ⟨hU,mem_ball_self Q.radius_pos⟩
    have hgnorm := ((Q.coordinate_smooth.contDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hg : HasMFDerivAt (IPlane.prod IPlane) ICoord Q.g (u,0) (fderiv ℝ Q.g (u,0)) := by
      unfold IPlane
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact hgnorm.hasMFDerivAt
    have hi := inverse_chart_fullrank c (Q.coordinate_target hp)
    have hc := (c.symm.mdifferentiableAt (by simp) (Q.coordinate_target hp)).hasMFDerivAt.comp (u,0) hg
    have hcomp : Injective (mfderiv (IPlane.prod IPlane) JFour (c.symm ∘ Q.g) (u,0)) := by
      intro a b hab
      apply (Q.coordinate_rank u hU).injective
      apply hi.1
      have hd := hc.mfderiv
      exact (congrArg (fun L : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) => L a) hd).symm.trans
        (hab.trans (congrArg (fun L : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) => L b) hd))
    apply native_rank_of_germ _ hcomp
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hp] with p hp
    exact Q.inside hp
  · have hpK : (u,0)∉closedPolydisk (Q.radius/2) := by
      intro hp
      exact hU (lt_of_le_of_lt hp.1 (half_lt_self Q.radius_pos))
    have hpoint : (x+u,0)∈F.Omega ×ˢ ball (0:ℂ) F.rho := ⟨hu,mem_ball_self F.rho_pos⟩
    have hfree := F.rank (x+u,0) hpoint
    have hfsm := F.smooth.contMDiffAt
      ((F.open_Omega.prod isOpen_ball).mem_nhds hpoint)
    have hchain := (hfsm.mdifferentiableAt (by simp)).hasMFDerivAt.comp (u,0) (source_translation_jet x (u,0))
    have hcomp : Injective (mfderiv (IPlane.prod IPlane) JFour
        (fun p : Ambient=>F.H (x+p.1,p.2)) (u,0)) := by
      intro a b hab
      apply hfree
      have hd := hchain.mfderiv
      exact (congrArg (fun L : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) => L a) hd).symm.trans
        (hab.trans (congrArg (fun L : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) => L b) hd))
    apply native_rank_of_germ _ hcomp
    have hclosed : IsClosed (closedPolydisk (Q.radius/2)) := isClosed_closedBall.prod isClosed_closedBall
    filter_upwards [hclosed.isOpen_compl.mem_nhds hpK] with p hp
    exact Q.outside hp

end Poincare4D.ActualGlobalPlumbingPasting
