import PlumbingPastingTarget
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
/-- At EVERY point where two maps agree, the cutoff derivative multiplies
zero. Their full derivative is the actual convex combination, even on a
support annulus where the cutoff is not constant. -/
theorem interpolate_common_value_jet {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : E → V) (a : E → ℝ) (p : E) (L R : E →L[ℝ] V)
    (hf : HasFDerivAt f L p) (hg : HasFDerivAt g R p)
    (ha : DifferentiableAt ℝ a p) (hval : f p=g p) :
    HasFDerivAt (fun z=>f z+a z • (g z-f z))
      ((1-a p) • L+a p • R) p := by
  have hdiff : HasFDerivAt (fun z=>g z-f z) (R-L) p := hg.sub hf
  have hsmul : HasFDerivAt (fun z=>a z • (g z-f z)) (a p • (R-L)) p := by
    simpa [hval] using! ha.hasFDerivAt.smul hdiff
  have hj := hf.add hsmul
  have halg : L+a p • (R-L)=(1-a p) • L+a p • R := by module
  simpa only [halg] using! hj

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- Actual old-H chart coordinates are smooth at every point of the original
source-axis room. This uses the genuine native smoothness and chart source. -/
theorem actual_coordinate_smooth_at_axis (F : FreeImmersion d S) (x u : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (hu : x+u∈F.Omega) (hs : d (x+u)∈c.source) :
    ContDiffAt ℝ ∞ (fun p : Ambient=>c (F.H (x+p.1,p.2))) (u,0) := by
  have hroom : (x+u,0)∈F.Omega ×ˢ ball (0:ℂ) F.rho := ⟨hu,mem_ball_self F.rho_pos⟩
  have hH := F.smooth.contMDiffAt ((F.open_Omega.prod isOpen_ball).mem_nhds hroom)
  have hsource : F.H (x+u,0)∈c.source := (F.zero (x+u) hu).symm ▸ hs
  have hc := c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hsource)
  have hcm : ContMDiffAt 𝓘(ℝ,Ambient) ICoord ∞ (c ∘ F.H) (x+u,0) := by
    have hh := hc.comp (x+u,0) hH
    unfold IPlane at hh
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hh
    exact hh
  have hbase : ContDiffAt ℝ ∞ (c ∘ F.H) (x+u,0) := hcm.contDiffAt
  have hshift : ContDiffAt ℝ ∞ (fun p : Ambient=>(x+p.1,p.2)) (u,0) :=
    (contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd
  have hresult := hbase.comp (u,0) hshift
  simpa only [Function.comp_apply] using! hresult

/-- The genuine off-center source-axis derivative of branchCoordinateMix.
Only actual membership/axis geometry and an ordinary cutoff derivative are
inputs; no desired interpolation-rank certificate is assumed. -/
theorem actual_axis_convex_jet (F : FreeImmersion d S) (x u : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞) (T : TriangularChange)
    (hu : x+u∈F.Omega) (hs : d (x+u)∈c.source)
    (haxis : c (d (x+u))=(u,0))
    (alpha : ℂ → ℝ) (ha : DifferentiableAt ℝ alpha u) :
    HasFDerivAt (branchCoordinateMix F x c T alpha)
      ((1-alpha u) • fderiv ℝ (fun p : Ambient=>c (F.H (x+p.1,p.2))) (u,0)+
        alpha u • T.Lambda.toContinuousLinearMap) (u,0) := by
  have hf := ((actual_coordinate_smooth_at_axis F x u c hu hs).differentiableAt (by simp)).hasFDerivAt
  apply interpolate_common_value_jet
    (fun p : Ambient=>c (F.H (x+p.1,p.2))) T.Lambda (fun p : Ambient=>alpha p.1)
    (u,0) _ T.Lambda.toContinuousLinearMap hf T.Lambda.hasFDerivAt
  · exact ha.comp (u,0) differentiableAt_fst
  · change c (F.H (x+u,0))=T.Lambda (u,0)
    rw [F.zero (x+u) hu,haxis,triangular_axis]

end Poincare4D.ActualGlobalPlumbingPasting
