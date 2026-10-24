import JunctionTrackTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (fSrc)

theorem endpoint_mem (T : LevelTree) (w : Vertex T 2) (j : Bool) (t : ℝ)
    (ht : 0 ≤ t) (hsmall : t < 8 * jEta T w j) :
    endpointCoord j t ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j) := by
  change endpointCoord j t ∈ jSW T w j
  change |jTau j - jTau j| < jEta T w j ∧ |-t/8| < jEta T w j ∧ ‖(0 : ℂ)‖ < seamDelta T w
  refine ⟨by simpa using jEta_pos T w j, ?_, by simpa using seamDelta_pos T w⟩
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by norm_num))]
  linarith

theorem endpoint_polar (negative j : Bool) (t : ℝ) :
    jPolarC negative j (endpointCoord j t) =
      (⟨portRadius, normalRadius-t/8⟩, ⟨Real.pi/2,0⟩) := by
  have hw : jWC j (endpointCoord j t) = 1 := jWC_out j (by simp [endpointCoord])
  unfold jPolarC
  rw [hw, one_smul, add_sub_cancel]
  have hs := jOut_slice negative j 0 (by norm_num)
  apply Prod.ext
  · apply Complex.ext
    · simpa [jOut, jOutT, jSlice, endpointCoord] using congrArg (fun p : ℂ × ℂ => p.1.re) hs
    · change normalRadius + (-t/8) = normalRadius-t/8
      ring
  · apply Complex.ext
    · simpa [jOut, jOutT, jSlice, endpointCoord] using congrArg (fun p : ℂ × ℂ => p.2.re) hs
    · simpa [jOut, jOutT, jSlice, endpointCoord] using congrArg (fun p : ℂ × ℂ => p.2.im) hs

theorem endpoint_out (negative j : Bool) (t : ℝ) :
    jPolarC negative j (endpointCoord j t) = jOut negative j (endpointCoord j t) := by
  unfold jPolarC
  rw [jWC_out j (by simp [endpointCoord]), one_smul, add_sub_cancel]

theorem endpoint_port_radius (T : LevelTree) (w : Vertex T 2) (j : Bool) (t : ℝ)
    (hm : endpointCoord j t ∈ jSW T w j) :
    dist (jDisk (jNeg T w) (FiniteKinkPorts.center (jLab T w j))
      (jPolarC (jNeg T w) j (endpointCoord j t))).1 (FiniteKinkPorts.center (jLab T w j)) = portRadius := by
  rw [jDist_PP T w j hm, endpoint_polar]

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.endpoint_polar
