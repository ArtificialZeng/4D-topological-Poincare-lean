import WholeFootAmbientSource
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeHalfhandleAmbientFeet
open NativeArcNormalLift ManifoldArcRealization

def realTimeSlice (z : ArcEndParameters) (t : ℝ) : ArcEndParameters := ((t, z.1.2), z.2)

def timeDerivative (f : ArcEndParameters → ℝ) (z : ArcEndParameters) : ℝ :=
  deriv (fun t => f (realTimeSlice z t)) z.1.1

/-- Ordinary real-time smoothness is valid even at the native normal boundary. -/
theorem realTimeSlice_contDiffAt
    {O : Set ArcEndParameters} (hO : IsOpen O) {f : ArcEndParameters → ℝ}
    (hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ f O) {z : ArcEndParameters} (hz : z ∈ O) :
    ContDiffAt ℝ ∞ (fun t => f (realTimeSlice z t)) z.1.1 := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) arcEndModel ∞ (realTimeSlice z) :=
    (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
  exact ((hf.contMDiffAt (hO.mem_nhds hz)).comp z.1.1 hs.contMDiffAt).contDiffAt

/-- The true ordinary time derivative varies continuously in all native
parameters, including the interval boundary. The differentiated variable itself
is real, so tangent coordinate changes in the derivative are trivial. -/
theorem timeDerivative_continuousOn
    {O : Set ArcEndParameters} (hO : IsOpen O) {f : ArcEndParameters → ℝ}
    (hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞ f O) :
    ContinuousOn (timeDerivative f) O := by
  intro x hx
  let F : ArcEndParameters → ℝ → ℝ := fun z t => f (realTimeSlice z t)
  have hreplace : ContMDiff (arcEndModel.prod 𝓘(ℝ,ℝ)) arcEndModel ∞
      (fun z : ArcEndParameters × ℝ => realTimeSlice z.1 z.2) :=
    (contMDiff_snd.prodMk contMDiff_fst.fst.snd).prodMk contMDiff_fst.snd
  have hF : ContMDiffAt (arcEndModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (Function.uncurry F) (x, x.1.1) :=
    (hf.contMDiffAt (hO.mem_nhds hx)).comp (x, x.1.1) hreplace.contMDiffAt
  have hd := hF.mfderiv F (fun z => z.1.1) (m := 0)
    contMDiffAt_fst.fst (by simp)
  rw [inTangentCoordinates_model_space] at hd
  have hc := hd.continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))
  have heq : (fun z : ArcEndParameters =>
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (F z) z.1.1) (1 : ℝ)) = timeDerivative f := by
    funext z
    rw [mfderiv_eq_fderiv]
    rfl
  have hactual : ContinuousAt (timeDerivative f) x := by
    rw [← heq]
    exact hc
  exact hactual.continuousWithinAt

end Poincare4D.ActualWholeHalfhandleAmbientFeet
