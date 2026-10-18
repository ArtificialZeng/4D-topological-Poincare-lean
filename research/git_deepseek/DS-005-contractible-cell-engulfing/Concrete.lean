import DS005
import Calibration

/-! # DS-005: the concrete fixture instance, end to end

Instantiates the public DS-005 theorem at the concrete data of the calibration
(`M = E4`, `u = Subtype.val ∘ Homeomorph.unitBall`, `j = id`, `B = {0}`, `K = edgeComplex`)
and combines the three conclusions with the non-identity test: the produced homeomorphism is
genuinely non-identity.  Development-only (depends on the pending-audit Newman object).
-/

open Set
open scoped Topology

namespace DSCellEngulfing

theorem concrete_fixture_nonidentity :
    ∃ H : DSCalibration.E4 ≃ₜ DSCalibration.E4,
      (∀ x ∈ DSCalibration.B, H x = x) ∧
      id '' DSCalibration.edgeComplex.space ⊆ H '' Set.range DSCalibration.u ∧
      IsCompact (closure {x : DSCalibration.E4 | H x ≠ x}) ∧
      H ≠ Homeomorph.refl DSCalibration.E4 := by
  obtain ⟨H, hfix, hincl, hcomp⟩ :=
    exists_contractible_cell_engulfing_retaining_compact
      (M := DSCalibration.E4) (u := DSCalibration.u) (j := id)
      DSCalibration.u_openEmbedding Topology.IsOpenEmbedding.id
      DSCalibration.B_compact DSCalibration.B_subset_range
      DSCalibration.edgeComplex DSCalibration.edgeComplex_faces_finite
      DSCalibration.edgeComplex_card_le_two
  exact ⟨H, hfix, hincl, hcomp, DSCalibration.calibration_nonidentity H hincl⟩

end DSCellEngulfing
