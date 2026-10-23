import ConcaveGeometry
import ConcaveExtensionRank

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteConcaveCollarPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates

/-- Both closed pieces cover the actual concave collar, including their common crease. -/
theorem pieces_cover (p : E) : onPiece false p ∨ onPiece true p := le_total p.1.1 0

/-- The SAME original inward collar is a genuine finite-quotient chart with physical
boundary and original-homotopy laws, and two full-rank smooth physical extensions. -/
theorem finiteConcaveCollarTarget_holds : finiteConcaveCollarTarget := by
  refine ⟨isOpen_domain,?_,?_,?_⟩
  · intro n sign k c d
    exact ⟨chart sign k c d,isOpenEmbedding_chart sign k c d,
      fun _ => rfl,realization_physical (sign k) c d,chart_boundary_iff sign k c d,
      chart_original_homotopy sign k c d⟩
  · intro n sign k q h1 h2
    obtain ⟨c,d,h⟩ := every_original_concave_corner (sign k) q h1 h2
    exact ⟨c,d,center,center_raw,h⟩
  · intro c d b
    exact ⟨extension_contDiff c d b,fun p hp =>
      ⟨extension_agrees c d b (raw p.val) hp,extension_derivative_injective c d b p hp⟩⟩

end Poincare4D.ActualFiniteConcaveCollarPS
