import FiniteNormalVelocity
import PointwiseNormalJetConsumers
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A genuinely smooth native tangent section has globally smooth weighted
chart coordinates when the scalar support lies inside the chart and the
section's open smooth room. Outside that support the product is locally zero;
no global smoothness of the chart's unweighted derivative is asserted. -/
theorem supported_native_coordinate_smooth
    (d : ℂ → X) (v : ∀ z : ℂ, TangentSpace JFour (d z))
    (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hv : ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z => (⟨d z, v z⟩ : TangentBundle JFour X)) Ω)
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : ℂ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hsupp : tsupport ρ ⊆ Ω ∩ d ⁻¹' e.source) :
    ContDiff ℝ ∞ (fun z => ρ z • (mfderiv JFour ICoord e (d z) (v z))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport ρ
  · have hσ := hv.contMDiffAt (hΩ.mem_nhds (hsupp hz).1)
    have he := e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (hsupp hz).2)
    have ht : ContMDiffAt (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)))
        (ICoord.prod ICoord) ∞ (tangentMap JFour ICoord e)
        (⟨d z, v z⟩ : TangentBundle JFour X) :=
      he.contMDiffAt_tangentMap (by simp)
    have hcol : ContMDiffAt IPlane ICoord ∞
        (fun x => mfderiv JFour ICoord e (d x) (v x)) z := by
      exact (contMDiff_snd_tangentBundle_modelSpace Ambient ICoord).contMDiffAt.comp z
        (ht.comp z hσ)
    exact (hρ.contDiffAt).smul hcol.contDiffAt
  · have heq : (fun x => ρ x • (mfderiv JFour ICoord e (d x) (v x))) =ᶠ[𝓝 z]
        (fun _ => (0 : Ambient)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with x hx
      have hx' : ρ x = (0 : ℝ) := hx
      change ρ x • (show Ambient from mfderiv JFour ICoord e (d x) (v x)) = 0
      rw [hx', zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq heq

end Poincare4D.ActualImmersedNormalThickening
