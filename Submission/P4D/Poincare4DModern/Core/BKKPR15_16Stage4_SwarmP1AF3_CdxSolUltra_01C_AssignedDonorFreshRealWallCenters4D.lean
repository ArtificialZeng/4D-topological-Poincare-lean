import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01B_Stage1AttachingCenterExclusion4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Fresh wall centers on the actual assigned donor offsets

The signed-wall chart centered on the original B-partner attaching
core cannot be used as an interior point of any Stage-2 branch.
There is a different genuine destination: take the corresponding
unthinned B rim on the already assigned donor (before constructing
the thinned donor handle). Its center belongs to the full prepared
B wall, is outside every Stage-1 thickening and every half-thinned
donor body, and stays in the controlled full donor envelope. This is
only a destination theorem; a source-local transport with a regular
full-width transition and the two flank rim seams still has to be
constructed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  (hLift : SwarmCliffordModelLiftEq_v5 Qv)

include hLift in
/-- The exact unthinned B attaching center of a parallel donor:
every angular center is attained, and the image is on the literal
full B wall. -/
theorem cdxSolUltra_donorB_center_is_realWall
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    (θ₀ e : ℝ) :
    let θ := Real.arcsin (-(8 * α))
    let m := swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1,0,0,0])
    (∃ q : attachingRegion, q.1.2 = ⟨0,mem_closedBall_self zero_le_one⟩ ∧
       T.torusMap (torusBasisBMap q) = m) ∧
    m ∈ v6StepDKbB Qv := by
  intro θ m
  let a : Euc 2 := rotAngle2D θ₀ torusBaseE0
  let u : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm a,
    mem_sphere_zero_iff_norm.mpr (by
      rw [← norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm a),
        Equiv.apply_symm_apply, show ‖a‖ = 1 from by
          dsimp [a]; rw [norm_rotAngle2D,norm_torusBaseE0]])⟩
  let u' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_sphere_zero_iff_norm.mp u.2)⟩
  let q : attachingRegion :=
    ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩),u.2⟩
  have hrot : u'.1 = a := swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply _
  have hx : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hα
  have hsin : Real.sin θ = -(8 * α) :=
    Real.sin_arcsin (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  let q' : attachingRegion := sub25BInjParBBridgeAttPt hα u' ⟨zero_le_one, le_rfl⟩
  have hbridge : T.torusMap (torusBasisBMap q) =
      (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map q' := by
    rw [T.basisB_eq q]
    change ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn hx hρ0 hρ).disc.framing q.1 = _
    rw [((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn hx hρ0 hρ).disc.agrees_boundary q]
    change (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map
      (swarmParAttachingCoord sgn hx hρ0 hρ q) = _
    congr 1; apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Subtype.ext; ext i; fin_cases i
      · simp [swarmParAttachingCoord, sub25BInjParBBridgeAttPt, q', q]
      · simp [swarmParAttachingCoord, sub25BInjParBBridgeAttPt, q', q]
  have hchart : (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map q' = m := by
    dsimp only [m]
    unfold swCaseAAltRealWallChart swCaseAAltRealWallModel
    rw [hLift.basisB_map_eq l q', ← swarmModelMeridianB.agrees_boundary q']
    congr 1
    change swarmMeridianBExt (handleToEuc4 (sub25BInjParBBridgeAttPt hα u' ⟨zero_le_one, le_rfl⟩).1) = _
    congr 1
    unfold handleToEuc4 sub25BInjParBBridgeAttPt boundaryS1ToD2
    congr 1
    apply Prod.ext
    · change u'.1 = (1 : ℝ) • rotAngle2D (θ₀ + e * 0) torusBaseE0
      rw [mul_zero, add_zero, one_smul]
      exact hrot
    · ext i; fin_cases i
      · change (0 : ℝ) = (0 : ℝ) * (Real.cos (θ + e * 0) / Real.cos θ)
        rw [zero_mul]
      · change -(8 * (1 : ℝ) * α) = Real.sin (θ + e * 0)
        rw [mul_one, mul_zero, add_zero, hsin]
  refine ⟨⟨q,rfl,hbridge.trans hchart⟩,mem_iUnion.mpr ⟨l,q',hchart⟩⟩

variable {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- On the original fixed selections, a real-wall center at each
assigned donor offset is outside Stage 1 (both own and foreign)
and ALL THINNED donors. It is also outside the Whitney obstacle,
outer collars, and the exact second-round B core, and remains
inside the controlled full donor envelope. -/
theorem cdxSolUltra_assignedDonor_realWallCenter_clear
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    (θ₀ e : ℝ) :
    let l := cdxAstra25_partnerBase Sel p
    let θ := Real.arcsin (-(8 * D.num.offset p))
    let m := swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1,0,0,0])
    m ∈ v6StepDKbB Qv ∧
    m ∈ (D.torus p).torusMap '' modelPuncturedTorus4D ∧
    (∀ k, m ∉ (S1.T k).stage.toThickened.thickening) ∧
    (∀ q, m ∉ ((D.torus q).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D) ∧
    m ∉ stage3WhitneyObstacle P Qv.Q.S.F' ∧
    (∀ k, m ∉ range (Qv.Q.S.outerCollar k).collarMap) ∧
    (∀ k, m ∉ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) ∧
    (∀ q, q ≠ p → m ∉ (D.torus q).torusMap '' swarmFullThickTorus4D) := by
  intro l θ m
  obtain ⟨⟨a,_,ha⟩,hWall⟩ := cdxSolUltra_donorB_center_is_realWall hLift l false
    (D.num.offset_bd p) (D.num.width_pos p) (D.num.width_bd p) (D.torus p) θ₀ e
  have hm : m ∈ (D.torus p).torusMap '' modelPuncturedTorus4D :=
    ⟨torusBasisBMap a,(torusBasis_mem_and_not_bdry.2 a).1,ha⟩
  have hmFull : m ∈ (D.torus p).torusMap '' swarmFullThickTorus4D :=
    image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hm
  refine ⟨hWall,hm,
    fun k => fun h => disjoint_left.mp (D.properties.2.2.1 p k) hm h,
    fun q => fun h => disjoint_left.mp (D.properties.2.2.2.2.1 q) h
      (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy hWall),
    fun h => disjoint_left.mp (D.torus p).disjoint_obstacle hmFull h,
    fun k h => disjoint_left.mp ((D.torus p).disjoint_collars k) hmFull h,
    fun k h => disjoint_left.mp (D.properties.2.2.2.1 p k) hmFull h,
    fun q hne h => disjoint_left.mp (D.properties.1 hne.symm) hmFull h⟩

/-- Two actual banks give individually fresh distinct destinations,
even when the two selected preimages are on the same original cap. -/
theorem cdxSolUltra_twoBank_realWallCenters_distinct
    (D E : CdxAstraV3BDonorFamily Sel)
    (hDE : ∀ p q, Disjoint ((D.torus p).torusMap '' swarmFullThickTorus4D)
      ((E.torus q).torusMap '' swarmFullThickTorus4D))
    (p q : S2BPuncIdx Sel) (θ₀ e θ₀' e' : ℝ) :
    swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
      (Real.arcsin (-(8 * D.num.offset p))) θ₀ e (WithLp.toLp 2 ![1,0,0,0]) ≠
    swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel q)
      (Real.arcsin (-(8 * E.num.offset q))) θ₀' e' (WithLp.toLp 2 ![1,0,0,0]) := by
  have hm := (cdxSolUltra_assignedDonor_realWallCenter_clear hLift D p θ₀ e).2.1
  have hm' := (cdxSolUltra_assignedDonor_realWallCenter_clear hLift E q θ₀' e').2.1
  intro he
  exact disjoint_left.mp (hDE p q)
    (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hm)
    (by rw [he]; exact image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D hm')

/-- The two donor banks may be globally only locally finite. Their
half-thinned body union is nevertheless closed, so actual wall
centers have genuine open rooms avoiding the whole union and every
Stage-1 thickening. This is a static room, before the new tube and
cap carriers are built. -/
theorem cdxSolUltra_assignedDonor_realWallCenter_clearRoom
    (D E : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    (θ₀ e : ℝ) :
    let m := swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
      (Real.arcsin (-(8 * D.num.offset p))) θ₀ e (WithLp.toLp 2 ![1,0,0,0])
    let Z := ((⋃ k, (S1.T k).stage.toThickened.thickening) ∪
      (⋃ q, ((D.torus q).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D) ∪
      (⋃ q, ((E.torus q).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)) ∪
      stage3WhitneyObstacle P Qv.Q.S.F'
    ∃ d : ℝ, 0 < d ∧ Disjoint (closedBall m d) Z := by
  intro m Z
  have bodyClosed (R : CdxAstraV3BDonorFamily Sel) :
      IsClosed (⋃ q, ((R.torus q).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D) := by
    let body (q : S2BPuncIdx Sel) := ((R.torus q).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D
    have hl : LocallyFinite body := R.properties.2.1.subset fun q => by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨_,modelPuncturedTorus4D_subset_swarmFullThickTorus4D
        (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz),rfl⟩
    exact hl.isClosed_iUnion fun q =>
      (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((R.torus q).htor_cd.continuousOn.comp
          ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
          (fun _ hz => (R.torus q).htor_dom_full
            (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
              (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))).isClosed
  have hZ : IsClosed Z :=
    ((((s2b_stage1_thickening_lf S1).isClosed_iUnion
      fun k => (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union
      (bodyClosed D)).union (bodyClosed E)).union Qv.Q.S.isClosed_obstacleW
  obtain ⟨hWall,_,hStage,hDonor,hK,_,_,_⟩ :=
    cdxSolUltra_assignedDonor_realWallCenter_clear hLift D p θ₀ e
  have hm : m ∉ Z := by
    rintro (((hs | hd) | he) | hk)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hs
      exact hStage k hk
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hd
      exact hDonor q hq
    · obtain ⟨q,hq⟩ := mem_iUnion.mp he
      exact disjoint_left.mp (E.properties.2.2.2.2.1 q) hq
        (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy hWall)
    · exact hK hk
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hZ.isOpen_compl m hm
  exact ⟨δ/2,half_pos hδ,disjoint_left.mpr fun z hz => hsub
    ((closedBall_subset_ball (half_lt_self hδ)) hz)⟩

#print axioms cdxSolUltra_donorB_center_is_realWall
#print axioms cdxSolUltra_assignedDonor_realWallCenter_clear
#print axioms cdxSolUltra_twoBank_realWallCenters_distinct
#print axioms cdxSolUltra_assignedDonor_realWallCenter_clearRoom

end Poincare4DModern.Core
