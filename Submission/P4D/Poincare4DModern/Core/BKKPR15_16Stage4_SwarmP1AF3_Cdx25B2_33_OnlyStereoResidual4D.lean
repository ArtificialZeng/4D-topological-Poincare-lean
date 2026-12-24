import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_30_RawToV2Sphere4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_31_ActualRawSphere4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_32_StereoProfileCharts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The localized ambient sphere now exists from the actual frozen
inputs. The only remaining input for the independent V2 construction
is a purely two-dimensional stereographic profile on the unit sphere. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def Cdx25B2StereoProfilePiece : Prop :=
  ∀ {ε r₀ : ℝ}, 0 < ε → ε < 1/4 → 0 < r₀ → r₀ < 1/4 →
    ∀ γ : Euc 2 → Euc 3,
      ContDiffOn ℝ ∞ γ (Metric.ball (0 : Euc 2) (1+(5/2)*ε)) →
      (∀ v, ‖v‖ < 1+(5/2)*ε → ‖γ v‖ = 1) →
      γ 0 = swarmContractionHitPole.1 →
      (∀ v, ‖v‖ < 1+(5/2)*ε → |(γ v) 2| < 1/2) →
      InjOn γ (Metric.closedBall (0 : Euc 2) (1+2*ε)) →
      (∀ v, ‖v‖ < 1+(5/2)*ε → Injective (fderiv ℝ γ v)) →
      Nonempty (Cdx25B2StereoProfileData ε r₀ γ)

theorem cdx25B2_dualSpherePieceV2_of_profile
    (hProfile : Cdx25B2StereoProfilePiece) : S31CSub25DualSpherePieceV2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps own S1 hOwn hRet sep Z hZ hExact _hRetZ k
  obtain ⟨L⟩ := cdx25B2_rawSphere_exists η_fill Qv hLift hFull outCaps own S1 hOwn hRet sep Z hZ hExact k
  obtain ⟨S⟩ := hProfile L.hε_pos L.hε_lt L.hr₀_pos L.hr₀_lt L.γ_punc
    L.hγ_cd L.hγ_sphere L.hγ_0 L.hγ_neck L.hγ_inj L.hγ_imm
  obtain ⟨T⟩ := cdx25B2_stereo_charts_of_profile L.hε_pos L.hγ_cd S
  exact cdx25B2_v2_from_raw_and_stereo hZ L T

#print axioms cdx25B2_dualSpherePieceV2_of_profile
end Poincare4DModern.Core
