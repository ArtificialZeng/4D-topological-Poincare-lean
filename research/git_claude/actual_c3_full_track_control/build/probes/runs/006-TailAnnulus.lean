import FullTrackTarget
import TwoLiftOpposingAvoidance

/-! # Stage 1 proof: the original tail avoids an actual annulus

- **Compact tail.** The source `{t : I | 1/4 ≤ t} × ThirdCircle T w` is compact: it is closed in the compact
  `I × sphere`.
- **Closed image.** Its image under the LITERAL `thirdCoreTrack` (my `continuous_thirdCoreTrack`) is compact in the
  ORIGINAL `BlockUnion T`, hence closed by the EXISTING instance `T2Space (BlockUnion T)`. This is found by instance
  search; no new instance or axiom is added.
- **The torus avoids it.** Every original unit-torus point of the marked chart `c` lies in `c.source`
  (`incoming_marked_chart_annulus`). Its quotient value is `innerTorPoint` (`incoming_marked_chart_unit`). Root's
  track incidence (`thirdCoreTrackTarget_holds`, `724f370fc`) forces any meeting with the track to have `t = 1/8`, so
  the torus avoids the tail.
- **Annulus.** `c.source ∩ c⁻¹ (fVal⁻¹ (image)ᶜ)` is open, and `exists_annulus_subset` gives the radius. It is then
  shrunk below `collarWidth/2`.

The endpoint `t = 1` stays in `BlockUnion T` and is never lifted into `ieSet`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3FullTrackControl
open Set Metric Function Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualTruncatedThirdCoreIncidence (ThirdCircle unitPt)

/-- The compact original tail of the track, endpoint `t = 1` included. -/
def trackTail (T : LevelTree) (w : Vertex T 2) : Set (I × ThirdCircle T w) := {p | (1/4 : ℝ) ≤ (p.1 : ℝ)}

/-- Its image in the ORIGINAL `BlockUnion T` is closed (actual existing `T2Space (BlockUnion T)`). -/
theorem trackTail_image_closed (T : LevelTree) (w : Vertex T 2) :
    IsClosed ((fun p : I × ThirdCircle T w => ActualThirdCoreTrack.thirdCoreTrack T w p.1 p.2) '' trackTail T w) := by
  have hc : IsCompact (trackTail T w) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).isCompact
  exact (hc.image (ActualTruncatedThirdCoreIncidence.continuous_thirdCoreTrack T w)).isClosed

/-- **Stage 1 holds.** -/
theorem tailAvoidingAnnulusTarget_holds : tailAvoidingAnnulusTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  dsimp only
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  obtain ⟨z₀, hiff⟩ := ActualThirdCoreTrack.thirdCoreTrackTarget_holds T w
  let K := (fun p : I × ThirdCircle T w => ActualThirdCoreTrack.thirdCoreTrack T w p.1 p.2) '' trackTail T w
  have hfv : Continuous (fVal T (T.children 1 w).1) := continuous_subtype_val.comp continuous_subtype_val
  let U : Set (ℂ × ℂ) := c.source ∩ c.toPartialEquiv ⁻¹' (fVal T (T.children 1 w).1 ⁻¹' Kᶜ)
  have hU : IsOpen U :=
    c.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage c.open_source
      ((trackTail_image_closed T w).isOpen_compl.preimage hfv)
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hunit : ∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 → z∈U := by
    intro z h1 h2
    refine ⟨?_, ?_⟩
    · apply ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT _ _
      constructor <;> simpa only [h1,h2,sub_self,abs_zero] using hR
    · rintro ⟨p, hp, hpe⟩
      let Z1 := unitPt z.1 h1
      let Z2 := unitPt z.2 h2
      have hz : z = ((Z1 : ℂ), (Z2 : ℂ)) := rfl
      have hval : fVal T (T.children 1 w).1 (c.toPartialEquiv z) =
          TorusNeighborhood.innerTorPoint T (T.children 1 w).1 (T.children 1 w).2 (Z1, Z2) := by
        rw [hz]
        exact ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit T hT _ _ Z1 Z2
      obtain ⟨ht, -, -⟩ := (hiff p.1 p.2 (Z1, Z2)).mp (hpe.trans hval)
      have h4 : (1/4 : ℝ) ≤ (p.1 : ℝ) := hp
      linarith
  obtain ⟨r, hr, hsub⟩ := ActualCompressionWholeImage.exists_annulus_subset hU hunit
  refine ⟨min r (TorusNeighborhood.collarWidth/4), lt_min hr (by norm_num [TorusNeighborhood.collarWidth]),
    (min_le_right _ _).trans_lt (by norm_num [TorusNeighborhood.collarWidth]), ?_⟩
  intro z hz
  have hz' : z ∈ NativeImmersedCap.annulus r :=
    ⟨hz.1.trans_le (min_le_left _ _), hz.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hs, hn⟩ := hsub hz'
  exact ⟨hs, fun t ζ ht he => hn ⟨(t, ζ), ht, he.symm⟩⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem tailAvoidingAnnulus_exact : tailAvoidingAnnulusTarget :=
  tailAvoidingAnnulusExactRaw tailAvoidingAnnulusTarget_holds

end Poincare4D.ActualC3FullTrackControl

#print axioms Poincare4D.ActualC3FullTrackControl.tailAvoidingAnnulusTarget_holds
-- the EXISTING ambient Hausdorff instance used for closedness (recorded, not added)
variable (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree) in
#synth T2Space (Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion T)
#print axioms Poincare4D.TorusNeighborhood.instT2SpaceBlockUnion_torusCollar
