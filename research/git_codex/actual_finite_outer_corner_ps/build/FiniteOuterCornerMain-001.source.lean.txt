import FiniteOuterCornerGeometry
import CornerExtensionRank

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteOuterCornerPS
open Set Metric GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates

/-- Two closed affine pieces cover the whole physical coordinate source. -/
theorem pieces_cover (p : E) : onPiece false p ∨ onPiece true p :=
  le_total p.1.1 0

/-- The original finite signed quotient has genuine regular piecewise-smooth outer
corner coordinates, with the original physical marks and boundary preserved. -/
theorem finiteOuterCornerTarget_holds : finiteOuterCornerTarget := by
  refine ⟨isOpen_domain, ?_, ?_⟩
  · intro n sign c d
    refine ⟨chart sign c d, isOpenEmbedding_chart sign c d, ?_, ?_, ?_⟩
    · intro p
      exact ⟨representative n c d p, chart_representative sign c d p,
        representative_physical n c d p⟩
    · exact chart_boundary_iff sign c d
    · intro z w hz hw
      exact ⟨center, center_raw, chart_center sign c d z w hz hw⟩
  · intro n c d b
    exact ⟨extension_contDiff n c d b, fun p hp =>
      ⟨extension_agrees n c d b (raw p.val) hp,
        extension_derivative_injective n c d b p hp⟩⟩

/-- Every point of the actual outer rim is the center of one of these charts;
the phase-center hypotheses of the frozen target are internally supplied. -/
theorem every_original_outer_rim_point {n : ℕ} (sign : Fin n → Bool)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n))
    (w : sphere (0 : ℂ) normalRadius) :
    ∃ c d : ℝ, chart sign c d center = FiniteKinkPlumbing.outsideInclusion sign
      (FiniteKinkPorts.outerMark (z,⟨w.val,mem_closedBall_zero_iff.mpr
        (mem_sphere_zero_iff_norm.mp w.property).le⟩)) := by
  have hR : 0 < FiniteKinkPorts.outerRadius n := lt_of_lt_of_le zero_lt_one (one_le_outerRadius n)
  obtain ⟨c, hc⟩ := exists_radiusWindow_center _ hR z
  obtain ⟨d, hd⟩ := exists_radiusWindow_center normalRadius (by norm_num) w
  refine ⟨c,d,chart_center sign c d z w ?_ ?_⟩
  · have h := congrArg (fun a : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n) => (a : ℂ)) hc
    simpa only [radiusWindow_zero] using h.symm
  · have h := congrArg (fun a : sphere (0 : ℂ) normalRadius => (a : ℂ)) hd
    simpa only [radiusWindow_zero] using h.symm

end Poincare4D.ActualFiniteOuterCornerPS
