import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_33_OnlyStereoResidual4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00E3_MasterStereoPuncture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The master stereo construction supplies the exact profile for the
independently verified relative-frame puncturing construction. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdx25B2_stereo_profile_piece : Cdx25B2StereoProfilePiece := by
  intro ε r₀ hε hεlt hr₀ hr₀lt γ hcd hsphere hzero hneck hinj himm
  obtain ⟨S⟩ := s31s_exists_sphere_stereo_puncture hε hεlt hr₀ hr₀lt
    hcd hsphere hzero hneck hinj himm
  exact ⟨{
    σ := S.σ,
    δ_σ := S.δ_σ,
    δ_col := S.δ_col,
    γ_rad := S.γ_rad,
    hδσ_pos := S.hδσ_pos,
    hδσ_le := S.hδσ_le,
    hδcol_pos := S.hδcol_pos,
    hδcol_lt := S.hδcol_lt,
    hγrad_cd := S.hγrad_cd,
    hγrad_1 := S.hγrad_1,
    hγrad_deriv_neg := S.hγrad_deriv_neg,
    hγrad_strictAnti := S.hγrad_strictAnti,
    hγrad_bounds := S.hγrad_bounds,
    hγrad_ext_bounds := S.hγrad_ext_bounds,
    hσ_cd := S.hσ_cd,
    hσ_sphere := S.hσ_sphere,
    hσ_imm := S.hσ_imm,
    hσ_inj := S.hσ_inj,
    hσ_collar := S.hσ_collar,
    hσ_range := S.hσ_range,
    c_s := S.c_s,
    R_s := S.R_s,
    δ_s := S.δ_s,
    φ_s := S.φ_s,
    hR_pos := S.hR_pos,
    hδ_pos := S.hδ_pos,
    hBall_half := S.hBall_half,
    hBalls_disj := S.hBalls_disj,
    hφ_cd := S.hφ_cd,
    hφ_bij := S.hφ_bij,
    hφ_inj := S.hφ_inj,
    hφ_image := S.hφ_image,
    hφ_image_open := S.hφ_image_open,
    hφ_le1 := S.hφ_le1,
    hCap_eq := S.hCap_eq,
    hCap_mem_iff := S.hCap_mem_iff
  }⟩

/-- The frozen V2 dual-sphere factory, without a geometric input factory. -/
theorem cdx25B2_dualSpherePieceV2 : S31CSub25DualSpherePieceV2 :=
  cdx25B2_dualSpherePieceV2_of_profile cdx25B2_stereo_profile_piece

#print axioms cdx25B2_stereo_profile_piece
#print axioms cdx25B2_dualSpherePieceV2
end Poincare4DModern.Core
