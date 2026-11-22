import I3CInteriorCutRequest
import I3CExchangeSelection

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private theorem interior_core_minus_attaching :
    coreDom .interior 2 \ attachArc .interior 2 = cutBall := by
  ext x
  simp only [coreDom, attachArc, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_sphere,
    Metric.mem_ball, dist_zero_right]
  exact lt_iff_le_and_ne.symm

/-- The literal globally smooth cut gives the signed site in any specified
open window containing its image. The ambient support is selected separately. -/
theorem interior_exchange_of_actual_circle_cut {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {A : DGP.AdmittedDisk N B V (Disk 2)}
    (G : DGP.RelativeDiskResult A) (hB : IsOpen B) (hV : V ⊆ interiorStratum U)
    (C : InteriorCutCircle N G.read) {O : Set (W U)} (hO : IsOpen O)
    (hCut : G.read '' C.closedCut ⊆ O) (hOB : O ⊆ B) :
    ∃ (mode : Mode) (Q : InteriorDiskRequest B X N mode) (M : InteriorExchange B N),
      M.mode = mode ∧ M.window = O ∧ M.site.disk = Q.seed '' cutDisk ∧
      Q.seed '' cutDisk = G.read '' C.closedCut := by
  obtain ⟨mode,Q,hD,_,hf,hInj,hRank⟩ :=
    smooth_interior_request_of_actual_circle_cut G hB hV C
  let S : HandleSiteR2 X N mode :=
    { k := 2
      one_le := by decide
      le_two := le_rfl
      placement := .interior
      core := Q.seed
      smooth := hf
      injOn := hInj
      immersion := hRank
      in_stratum := Q.stratum.image_subset
      attaching := Q.attaching.image_subset
      side := by
        change Q.seed '' (coreDom .interior 2 \ attachArc .interior 2) ⊆ coreSide X mode
        rw [interior_core_minus_attaching]
        exact Q.side.image_subset
      transverse := Q.collar_sign
      face_transverse := trivial }
  have hEq : S.disk = Q.seed '' cutDisk := rfl
  exact ⟨mode,Q,⟨mode,S,rfl,rfl,O,hO,hEq.symm ▸ hD.symm ▸ hCut,hOB⟩,rfl,rfl,hEq,hD⟩

end Poincare4D.H1.Handle.I3C
