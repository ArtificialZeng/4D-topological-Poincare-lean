import NativeScalarExtension
import NormedTriangularInverse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualOpenHalfhandleFootPairChart
open ManifoldArcRealization NativeArcNormalLift ActualWholeHalfhandleAmbientFeet

/-- Change only real time, retaining the exact old transverse and native clock labels. -/
def timeChange (f : ArcEndParameters → ℝ) (z : ArcEndParameters) : ArcEndParameters :=
  ((f z, z.1.2), z.2)

@[simp] theorem timeChange_transverse (f : ArcEndParameters → ℝ) (z : ArcEndParameters) :
    (timeChange f z).1.2 = z.1.2 := rfl

@[simp] theorem timeChange_clock (f : ArcEndParameters → ℝ) (z : ArcEndParameters) :
    (timeChange f z).2 = z.2 := rfl

theorem timeChange_contMDiffOn {O : Set ArcEndParameters} {f : ArcEndParameters → ℝ}
    (hf : ContMDiffOn arcEndModel 𝓘(ℝ, ℝ) ∞ f O) :
    ContMDiffOn arcEndModel arcEndModel ∞ (timeChange f) O :=
  (hf.prodMk contMDiff_fst.snd.contMDiffOn).prodMk contMDiff_snd.contMDiffOn

/-- A nonzero ordinary time derivative gives a genuine native local inverse,
including clock zero. Only the scalar coordinate is extended to real ambient
clock values; the lifted inverse always retains the actual native interval. -/
theorem isLocalDiffeomorphAt_time_change
    {O : Set ArcEndParameters} (hO : IsOpen O)
    {f : ArcEndParameters → ℝ}
    (hf : ContMDiffOn arcEndModel 𝓘(ℝ, ℝ) ∞ f O)
    {z : ArcEndParameters} (hz : z ∈ O) (hz1 : (z.2 : ℝ) < 1)
    (hdt : timeDerivative f z ≠ 0) :
    IsLocalDiffeomorphAt arcEndModel arcEndModel ∞ (timeChange f) z := by
  obtain ⟨V, hV, hzV, F, hF, hEq⟩ := exists_scalar_extension hO hf z hz hz1
  have hdF : DifferentiableAt ℝ F (nativeEmbed z) :=
    (hF.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp)
  have hchain : HasDerivAt (fun t : ℝ => F ((t, z.1.2), (z.2 : ℝ)))
      (fderiv ℝ F (nativeEmbed z) (((1 : ℝ), 0), 0)) z.1.1 := by
    convert hdF.hasFDerivAt.comp_hasDerivAt z.1.1
      (((hasDerivAt_id z.1.1).prodMk (hasDerivAt_const z.1.1 z.1.2)).prodMk
        (hasDerivAt_const z.1.1 (z.2 : ℝ))) using 1
    rfl
  have hvertical : fderiv ℝ F (nativeEmbed z) (((1 : ℝ), 0), 0) ≠ 0 := by
    rw [← hchain.deriv, scalar_extension_time_derivative hV hzV hEq]
    exact hdt
  obtain ⟨P, hzP, hPV, hformula⟩ :=
    NativeParameterLift.exists_normed_time_inverse hF hV hzV hvertical
  have hclock : ∀ w ∈ P.source, (P w).2 = w.2 := by
    intro w _hw
    rw [hformula]
  let Q := NativeParameterLift.nativeParameterLift P hclock
  have hzQ : z ∈ Q.source := hzP
  refine ⟨Q, hzQ, ?_⟩
  intro w hw
  have hwV : nativeEmbed w ∈ V := hPV (show nativeEmbed w ∈ P.source from hw)
  have hFw : F (nativeEmbed w) = f w := by
    rw [hEq (nativeEmbed w) hwV w.2.property.1, nativeClamp_embed]
  change timeChange f w = NativeParameterLift.nativeParameterLift P hclock w
  rw [NativeParameterLift.nativeParameterLift_apply, hformula]
  change ((f w, w.1.2), w.2) = ((F (nativeEmbed w), w.1.2), w.2)
  rw [hFw]

end Poincare4D.ActualOpenHalfhandleFootPairChart
