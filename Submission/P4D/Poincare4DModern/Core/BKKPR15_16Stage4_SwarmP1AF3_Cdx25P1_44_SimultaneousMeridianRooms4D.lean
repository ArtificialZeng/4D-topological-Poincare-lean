import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_41_PathSpecConverseAndPositiveGenus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_49_WideRegularExit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Choose pairwise disjoint locally finite meridian departure rooms
on a fixed selected wide body. The input punctures are the original
selection, and the full normal disk is retained at the departure seam. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

def cdx25p1_meridianSeam (D : CdxUltra25SelectedWideBodyData Sel) (p : S2BPuncIdx Sel) : Set M :=
  Set.range (cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1 ∘ torusBasisBMap)

/-- The complete meridian seam lies in the compact outer shell, not
merely in its open extension. This permits locally finite rooms to be
chosen even when the family of punctures is infinite. -/
theorem cdx25p1_meridianSeam_subset_outer
    (D : CdxUltra25SelectedWideBodyData Sel) (p : S2BPuncIdx Sel) :
    cdx25p1_meridianSeam D p ⊆ D.GN.outerShell p := by
  rintro _ ⟨q,rfl⟩
  rw [D.GN.hOuter_eq p]
  apply Or.inl
  refine ⟨torusBasisBMap q, ⟨?_,?_⟩, rfl⟩
  · exact modelPuncturedTorus4D_subset_swarmFullThickTorus4D (cdxUltra25_basisB_model_far q).1
  · have h := (cdxUltra25_basisB_model_far q).2
    change (3/8 : ℝ)^2 ≤ ‖torusThickInvTheta (torusBasisBMap q) - torusBaseE0‖^2 +
      ‖torusThickInvPhi (torusBasisBMap q) - torusBaseE0‖^2
    linarith

theorem cdx25p1_meridianSeam_compact
    (D : CdxUltra25SelectedWideBodyData Sel) (p : S2BPuncIdx Sel) :
    IsCompact (cdx25p1_meridianSeam D p) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have hc : Continuous torusBasisBMap := by
    have h := (cdxUltra25_wideExitRawFramed_continuous 0).comp
      ((show Continuous (fun _ : attachingRegion => (0 : unitInterval)) from continuous_const).prodMk
        (continuous_id : Continuous (id : attachingRegion → attachingRegion)))
    convert h using 1
    funext q
    exact (cdxUltra25_wideExitRawFramed_source 0 q).symm
  exact isCompact_range ((D.W.regular p (D.GN.glued p).sgnV1).1.continuousOn.comp_continuous hc
    (fun q => swarmFullThickTorus4D_subset_openDom
      (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (cdxUltra25_basisB_model_far q).1)))

/-- The entire original family of meridian seams admits locally finite
pairwise disjoint open rooms. It uses the actual selected body and
does not require a new choice of G, Sel, or D. -/
theorem cdx25p1_exists_simultaneous_meridian_rooms
    (D : CdxUltra25SelectedWideBodyData Sel) :
    ∃ U : S2BPuncIdx Sel → Set M,
      (∀ p, IsOpen (U p)) ∧ (∀ p, cdx25p1_meridianSeam D p ⊆ U p) ∧
      LocallyFinite U ∧ Pairwise (fun p q => Disjoint (U p) (U q)) := by
  have hlf := D.GN.hOuter_lf.subset (cdx25p1_meridianSeam_subset_outer D)
  have hpw : Pairwise (Disjoint on cdx25p1_meridianSeam D) := fun _ _ h =>
    (D.GN.hOuter_pw h).mono (cdx25p1_meridianSeam_subset_outer D _)
      (cdx25p1_meridianSeam_subset_outer D _)
  have hne (p : S2BPuncIdx Sel) : (cdx25p1_meridianSeam D p).Nonempty := by
    let q : attachingRegion :=
      ⟨(⟨torusBaseE0,mem_closedBall_zero_iff.mpr (le_of_eq norm_torusBaseE0)⟩,
        ⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
    exact ⟨_,q,rfl⟩
  obtain ⟨U,hU,hSub,hPw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost
      (cdx25p1_meridianSeam D) hlf (fun p => (cdx25p1_meridianSeam_compact D p).isClosed) hne hpw
  obtain ⟨W,hW,hWsub,hWlf⟩ := exists_locallyFinite_open_expansion (cdx25p1_meridianSeam D) hlf
  exact ⟨fun p => U p ∩ W p,fun p => (hU p).inter (hW p),
    fun p => subset_inter (hSub p) (hWsub p),
    hWlf.subset (fun _ => inter_subset_right),
    fun _ _ h => (hPw h).mono inter_subset_left inter_subset_left⟩

/-- A smaller radial collar has image contained in the given collar,
including the full boundary frame and preserving strict positive time. -/
theorem cdx25p1_wideExit_restrict {d e : ℝ} (hd : 0 < d) (he : 0 < e) (hle : e ≤ d)
    (q : unitInterval × attachingRegion) :
    ∃ q' : unitInterval × attachingRegion,
      (0 < (q.1 : ℝ) → 0 < (q'.1 : ℝ)) ∧
      cdxUltra25_wideExitRawFramed e q = cdxUltra25_wideExitRawFramed d q' := by
  let a := e/d
  have ha : 0 < a := div_pos he hd
  have ha1 : a ≤ 1 := (div_le_one hd).mpr hle
  let q' : unitInterval × attachingRegion :=
    (⟨q.1.1*a, mul_nonneg q.1.2.1 ha.le,
      (mul_le_of_le_one_left ha.le q.1.2.2).trans ha1⟩,q.2)
  refine ⟨q',fun h => mul_pos h ha,?_⟩
  unfold cdxUltra25_wideExitRawFramed
  change torusThickMap _ _ ((1+q.1.1*e) • _) = torusThickMap _ _ ((1+q.1.1*a*d) • _)
  rw [show 1+q.1.1*a*d = 1+q.1.1*e by dsimp [a]; field_simp]

#print axioms cdx25p1_meridianSeam_subset_outer
#print axioms cdx25p1_meridianSeam_compact
#print axioms cdx25p1_exists_simultaneous_meridian_rooms
#print axioms cdx25p1_wideExit_restrict
end Poincare4DModern.Core
