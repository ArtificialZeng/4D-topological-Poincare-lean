import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_12_ParallelSeamClosedClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_06B2_SingleStageCorridorPushout4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06C2_UncondStage1AllPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Uniform clearance of the exterior part of the actual Stage-1 torus,
including normal expansions and arbitrarily varying angular coordinates.
This is independent of a particular shell parametrization. The full B
wall is intentionally treated separately by the bumped-shell lemma. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra25_exposedTorus : Set Euc4 :=
  modelPuncturedTorus4D ∩
    {z | (7/16 : ℝ)^2 ≤ ‖torusThickInvTheta z - torusBaseE0‖^2 +
      ‖torusThickInvPhi z - torusBaseE0‖^2}

theorem cdxUltra25_exposedTorus_isCompact : IsCompact cdxUltra25_exposedTorus := by
  have hθ : ContinuousOn torusThickInvTheta modelPuncturedTorus4D :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono modelPuncturedTorus4D_subset_openDom
  have hφ : ContinuousOn torusThickInvPhi modelPuncturedTorus4D :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono modelPuncturedTorus4D_subset_openDom
  have hQ : ContinuousOn (fun z : Euc4 => ‖torusThickInvTheta z - torusBaseE0‖^2 +
      ‖torusThickInvPhi z - torusBaseE0‖^2) modelPuncturedTorus4D :=
    ((hθ.sub continuousOn_const).norm.pow 2).add ((hφ.sub continuousOn_const).norm.pow 2)
  refine s2b_isCompact_modelPuncturedTorus4D.of_isClosed_subset ?_ inter_subset_left
  exact hQ.preimage_isClosed_of_isClosed s2b_isCompact_modelPuncturedTorus4D.isClosed isClosed_Ici

theorem cdxUltra25_thickMap_mem_exposedTorus (θ φ : BoundaryS1) (v : ClosedD2)
    (hQ : (7/16 : ℝ)^2 ≤ ‖θ.1 - torusBaseE0‖^2 + ‖φ.1 - torusBaseE0‖^2) :
    torusThickMap θ.1 φ.1 v.1 ∈ cdxUltra25_exposedTorus := by
  have hv := mem_closedBall_zero_iff.mp v.2
  have hinv := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hv
  refine ⟨⟨((θ,φ),v),⟨by change (1/16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖^2 + ‖φ.1 - torusBaseE0‖^2; linarith only [hQ],trivial⟩,rfl⟩, ?_⟩
  change _ ≤ ‖torusThickInvTheta _ - torusBaseE0‖^2 + ‖torusThickInvPhi _ - torusBaseE0‖^2
  rwa [hinv.1,hinv.2.1]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

theorem cdxUltra25_uniform_exterior_clear
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) {Z : Set M} (hZ : IsClosed Z)
    (hdisj : Disjoint ((S1.t k).torusMap j '' cdxUltra25_exposedTorus) Z) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2) (e : ℝ), 0 ≤ e → e < a →
        (7/16 : ℝ)^2 ≤ ‖θ.1 - torusBaseE0‖^2 + ‖φ.1 - torusBaseE0‖^2 →
        ‖v‖ ≤ 1 + 2*e →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ Z := by
  let U := (S1.t k).torusOpenDom j ∩ (S1.t k).torusMap j ⁻¹' Zᶜ
  have hU : IsOpen U :=
    ((S1.t k).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t k).htor_open j) hZ.isOpen_compl
  have hsub : cdxUltra25_exposedTorus ⊆ U := by
    intro z hz
    exact ⟨(S1.t k).htor_dom j hz.1, fun h => Set.disjoint_left.mp hdisj ⟨z,hz,rfl⟩ h⟩
  obtain ⟨a,ha,hthick⟩ := cdxUltra25_exposedTorus_isCompact.exists_thickening_subset_open hU hsub
  refine ⟨a,ha,fun θ φ v e he hea hQ hv => ?_⟩
  obtain ⟨v₀,hv₀,hd⟩ := r2b_torusThickMap_dist_v_proj (θ:=θ) (φ:=φ) he hv
  exact hthick (Metric.mem_thickening_iff.mpr
    ⟨_, cdxUltra25_thickMap_mem_exposedTorus θ φ ⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩ hQ,
      hd.trans_lt hea⟩)

theorem cdxUltra25_exposedTorus_clear_retainedBase
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    Disjoint ((S1.t k).torusMap j '' cdxUltra25_exposedTorus) (S1.B.swarmRetainedBase S1.ρ k) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,⟨hz,hQ⟩,rfl⟩ hzret
  rcases hz with ⟨⟨⟨θ,φ⟩,v⟩,_,rfl⟩
  have hv := mem_closedBall_zero_iff.mp v.2
  have hi := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hv
  change _ ≤ ‖torusThickInvTheta _ - torusBaseE0‖^2 + ‖torusThickInvPhi _ - torusBaseE0‖^2 at hQ
  rw [hi.1,hi.2.1] at hQ
  exact s32c_stage1_torus_gt_sixteenth_not_mem_base Qv hLift S1 k j (by linarith only [hQ]) v hzret

/-- Fixed closed obstacles cleared uniformly by the exposed normal collar.
The full closed local-fill balls can be included as an additional closed
obstacle when their exposed-torus separation is available; this statement
uses only the literal old Stage-1 kind/clearance data, so includes the
actual local-fill grope carriers instead. -/
def cdxUltra25_fixedShellObs
    {η_cap η_pre2 η_sep : ControlRadius}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : Set M :=
  v0Stage4Obs_noCapBdy Qv ∪
  (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) ∪
  (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
  (⋃ i : {i : Fin (S1.C k).g // i ≠ j}, (S1.t k).torusMap i.1 '' modelPuncturedTorus4D) ∪
  S1.B.swarmRetainedBase S1.ρ k ∪ s2bLocalFillGropeUnion S1 ∪
  (⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
  extra05E_crescentUnion Qv

set_option maxHeartbeats 1000000 in
theorem cdxUltra25_exists_exterior_fixed_clear
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    {η_cap η_pre2 η_sep : ControlRadius}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2) (e : ℝ), 0 ≤ e → e < a →
        (7/16 : ℝ)^2 ≤ ‖θ.1 - torusBaseE0‖^2 + ‖φ.1 - torusBaseE0‖^2 →
        ‖v‖ ≤ 1 + 2*e →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ cdxUltra25_fixedShellObs sep k j := by
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hA_sub : (S1.t k).torusMap j '' cdxUltra25_exposedTorus ⊆ (S1.t k).torusMap j '' modelPuncturedTorus4D :=
    Set.image_mono inter_subset_left
  have hT_sub : (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T k).stage.toThickened.thickening :=
    fun _ h => S1.stage1_thickening_eq k ▸ Or.inr (mem_iUnion.mpr ⟨j,h⟩)
  apply cdxUltra25_uniform_exterior_clear k j
  · have h1 := v0Stage4Obs_noCapBdy_isClosed Qv hLift
    have h2 := ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l : {l : Qv.Q.S.κ // l ≠ k} => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed)
    have h3 := (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l : {l : Qv.Q.S.κ // l ≠ k} => (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
    have h4 : IsClosed (⋃ i : {i : Fin (S1.C k).g // i ≠ j}, (S1.t k).torusMap i.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun i =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t k).htor_cd i.1).continuousOn.mono ((S1.t k).htor_dom i.1))).isClosed
    exact ((((((h1.union h2).union h3).union h4).union (s2b_isCompact_swarmRetainedBase S1 k).isClosed).union
      (s2bLocalFillGropeUnion_isClosed S1)).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  · rw [Set.disjoint_left]
    intro x hx hZ
    have hxT := hA_sub hx
    rcases hZ with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8)
    · rcases h1 with (hW | hCol) | hNS
      · exact Set.disjoint_left.mp ((S1.t k).htor_K j) hxT hW
      · obtain ⟨l,hl⟩ := mem_iUnion.mp hCol
        by_cases he : l = k
        · subst l; exact Set.disjoint_left.mp (S1.torus_own_collar k j) hxT hl
        · exact Set.disjoint_left.mp (S1.torus_foreign_collar k l (Ne.symm he) j) hxT (Set.image_subset_range _ _ hl)
      · obtain ⟨l,hl⟩ := mem_iUnion.mp hNS
        exact Set.disjoint_left.mp (hClear.2.1 l k j) hxT hl
    · obtain ⟨⟨l,hl⟩,hL⟩ := mem_iUnion.mp h2
      exact Set.disjoint_left.mp (S1.stage1_pw hl.symm) (hT_sub hxT) hL
    · obtain ⟨⟨l,hl⟩,hL⟩ := mem_iUnion.mp h3
      exact Set.disjoint_left.mp (S1.torus_foreign_collar k l hl.symm j) hxT hL
    · obtain ⟨⟨i,hi⟩,hI⟩ := mem_iUnion.mp h4
      exact Set.disjoint_left.mp ((S1.t k).htor_pw hi.symm) hxT hI
    · exact Set.disjoint_left.mp (cdxUltra25_exposedTorus_clear_retainedBase k j) hx h5
    · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 hpar) hxT h6
    · obtain ⟨m,hm⟩ := mem_iUnion.mp h7
      exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m k j) hxT hm
    · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hCr hClear hpar) hxT h8

#print axioms cdxUltra25_exposedTorus_isCompact
#print axioms cdxUltra25_thickMap_mem_exposedTorus
#print axioms cdxUltra25_uniform_exterior_clear
#print axioms cdxUltra25_exposedTorus_clear_retainedBase
#print axioms cdxUltra25_exists_exterior_fixed_clear

end Poincare4DModern.Core
