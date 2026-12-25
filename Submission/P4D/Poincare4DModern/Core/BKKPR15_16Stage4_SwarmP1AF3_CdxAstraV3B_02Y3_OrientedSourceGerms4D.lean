import Submission.P4D.Port436
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y_LocalIdentityJet4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y1_LinearGerm4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PartnerOrientation5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Realize a regular change of source coordinates in a prescribed support.
A single reflection of the last normal coordinate suffices for either
orientation of the original germ. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped ContDiff
open private flipCoord4 flipCoord4_det from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PartnerOrientation5D

/-- Reverse the indicated coordinate when the orientation flag is set. -/
def cdxAstraV3B_coordinateFlip (i : Fin 4) (σ : Bool) : Euc4 ≃L[ℝ] Euc4 :=
  if σ then flipCoord4 i else ContinuousLinearEquiv.refl ℝ Euc4

/-- The last normal coordinate is negated when the flag is true. -/
def cdxAstraV3B_normalFlip (σ : Bool) : Euc4 ≃L[ℝ] Euc4 :=
  cdxAstraV3B_coordinateFlip 3 σ

private theorem supportedPositiveGerm {f : Euc4 → Euc4} {U : Set Euc4}
    (hU : U ∈ 𝓝 0) (hf : ContDiffOn ℝ ∞ f U) (h0 : f 0 = 0)
    (hdet : 0 < (fderiv ℝ f 0).det) {R : ℝ} (hR : 0 < R) :
    ∃ ψ : SmoothEucDiffeo 4, (∀ x, R ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (ψ.toEquiv : Euc4 → Euc4) =ᶠ[𝓝 0] f := by
  let L := (fderiv ℝ f 0).toContinuousLinearEquivOfDetNeZero hdet.ne'
  let g := L.symm ∘ f
  have hg : ContDiffOn ℝ ∞ g U := L.symm.contDiff.comp_contDiffOn hf
  have hg0 : g 0 = 0 := by simp [g,h0]
  have hDer : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ Euc4 := by
    rw [show fderiv ℝ g 0 = _ from (L.symm.hasFDerivAt.comp 0
      ((hf.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt).fderiv]
    ext x : 1
    exact L.symm_apply_apply x
  obtain ⟨ψ,hψ,he⟩ := cdxAstraV3B_local_identity_jet hU hg hg0 hDer hR
  obtain ⟨φ,hφ,hlin⟩ := cdxAstraV3B_local_gl4_diffeo L hdet hR
  have htend : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg0] using (hg.continuousOn.continuousAt hU).tendsto
  refine ⟨ψ.trans φ,fun x hx => ?_,?_⟩
  · change φ.toEquiv (ψ.toEquiv x) = x
    rw [hψ x hx,hφ x hx]
  · filter_upwards [he,htend.eventually hlin] with x hx hl
    change φ.toEquiv (ψ.toEquiv x) = f x
    rw [hx,hl]
    exact L.apply_symm_apply _

/-- A regular source germ extends to a supported diffeomorphism after an
orientation correction in the specified coordinate. -/
theorem cdxAstraV3B_supported_source_germ_at (i : Fin 4) {f : Euc4 → Euc4} {U : Set Euc4}
    (hU : U ∈ 𝓝 0) (hf : ContDiffOn ℝ ∞ f U) (h0 : f 0 = 0)
    (hbij : Bijective (fderiv ℝ f 0)) {R : ℝ} (hR : 0 < R) :
    ∃ (σ : Bool) (ψ : SmoothEucDiffeo 4), (∀ x, R ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (ψ.toEquiv : Euc4 → Euc4) =ᶠ[𝓝 0] f ∘ cdxAstraV3B_coordinateFlip i σ := by
  have hne := (det_ne_zero_iff_bijective (fderiv ℝ f 0)).mpr hbij
  by_cases h : 0 < (fderiv ℝ f 0).det
  · exact ⟨false,supportedPositiveGerm hU hf h0 h hR⟩
  · let S := cdxAstraV3B_coordinateFlip i true
    let V := S ⁻¹' U
    have hs : Tendsto S (𝓝 0) (𝓝 0) := by simpa using S.continuous.tendsto (0 : Euc4)
    have hV : V ∈ 𝓝 0 := hs hU
    have hg := hf.comp S.contDiff.contDiffOn (show MapsTo S V U from fun _ hz => hz)
    have hg0 : (f ∘ S) 0 = 0 := by simp [h0]
    have d : fderiv ℝ (f ∘ S) 0 = (fderiv ℝ f 0).comp S.toContinuousLinearMap := by
      have hf' := ((hf.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
      simpa using ((show HasFDerivAt f (fderiv ℝ f 0) (S 0) from by simpa using hf').comp 0
        S.hasFDerivAt).fderiv
    have hgDet : 0 < (fderiv ℝ (f ∘ S) 0).det := by
      rw [d]
      change 0 < LinearMap.det ((fderiv ℝ f 0).toLinearMap.comp S.toLinearMap)
      rw [LinearMap.det_comp,show LinearMap.det S.toLinearMap = -1 from flipCoord4_det i]
      have hneg := lt_of_le_of_ne (not_lt.mp h) hne
      linarith
    exact ⟨true,supportedPositiveGerm hV hg hg0 hgDet hR⟩

theorem cdxAstraV3B_supported_source_germ {f : Euc4 → Euc4} {U : Set Euc4}
    (hU : U ∈ 𝓝 0) (hf : ContDiffOn ℝ ∞ f U) (h0 : f 0 = 0)
    (hbij : Bijective (fderiv ℝ f 0)) {R : ℝ} (hR : 0 < R) :
    ∃ (σ : Bool) (ψ : SmoothEucDiffeo 4), (∀ x, R ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (ψ.toEquiv : Euc4 → Euc4) =ᶠ[𝓝 0] f ∘ cdxAstraV3B_normalFlip σ :=
  cdxAstraV3B_supported_source_germ_at 3 hU hf h0 hbij hR

#print axioms cdxAstraV3B_supported_source_germ_at
#print axioms cdxAstraV3B_supported_source_germ
end Poincare4DModern.Core
