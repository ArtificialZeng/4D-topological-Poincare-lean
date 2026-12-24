import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A2_CaseAPreCorridorGeom4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_24_ReserveChildACorridor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16G_CaseAGluedEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGN4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 02B: Reserved Wide Plan & Glued Necks
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02B_ReservedWidePlanAndGN4D`)

Assembles the complete two-stage corridor reservation on top of `Sub25ChildAGlue_01B` and `02A`:
1. Proves compactness, `sep.M_B1` containment, generic-core disjointness, and Stage-1 disjointness
   of both `T.KC_res` (widened `C`-curve corridor) and `T.KSlab r_hi` (vertical `τ`-slab for any
   `r_hi < 1`).
2. Builds the pre-`W` closed reserved set `Z_res := ⋃ y, T.KC_res ∪ T.KSlab (1 - c_Lam / 64)`,
   selects the slab-separated wide global plan `W` avoiding `Z_res` (plus any external ceiling
   `b_ext`, e.g. limit-clear guard or `1`), then computes post-`W` compact outer-entry slabs
   `Z_slab_W` (with `r_hi_W y < 1`) containing EVERY straightened entry image `Q_{p, sgn} '' K_ent`.
3. Enlarges `W.Z` via `cdx25p1_widePlan_reserve W (Z_res ∪ Z_slab_W)` and invokes the compiled
   `cdxUltra25_exists_wideGluedNeckAndOuterData` to obtain `GN` whose every glued neck clears
   `Z_res ∪ Z_slab_W` and whose every raw shell clears `Z_res`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Compactness & Clearance of `KC_res`, `KSlab r_hi`, and Locally-Finite Unions -/

section ReservedSetProperties

lemma sub25ChildAGlue_KC_res_props
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} {hyA : y.2.1.isRight = false}
    (T : Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA) :
    IsCompact T.KC_res ∧
    T.KC_res ⊆ Set.range (sep.M_B1 (r2bChildATargetLabel sep y)).disc.framing ∧
    (∀ z, Disjoint T.KC_res (Set.range (G.C z).disc.core)) ∧
    (∀ k, Disjoint T.KC_res (S1.T k).stage.toThickened.thickening) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let t_y := s2bParBranchTorusIdx y
  let l_y := r2bChildATargetLabel sep y
  let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  have hS1_ty := hS1_clear.1 t_y
  have hαy0 : 0 < α_y := hS1_ty.1
  have hαy200 : α_y ≤ 1 / 200 := hS1_ty.2.1
  have hρy8 : ρ_y ≤ α_y / 8 := hS1_ty.2.2.1
  have hρy0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
  have hv0_pos : 0 < ρ_y * (4 * sub25ChildAGlue_tauMin Sel y) :=
    mul_pos hρy0 (by have := (sub25ChildAGlue_tauMin_bounds Sel y).1; positivity)
  let R := sub25ChildAGlue_wideCCurveRegion (ρ_y * (4 * sub25ChildAGlue_tauMin Sel y))
    (-(8 * α_y) - ρ_y / 8) (-(8 * α_y) + ρ_y / 8) (3 / 8) T.δ_t_max
  have hR_cpt : IsCompact R := sub25ChildAGlue_wideCCurveRegion_isCompact _ _ _ _ _
  have hR_norm : ∀ v ∈ R, ‖v‖ ≤ 3 / 4 :=
    sub25ChildAGlue_wideCCurveRegion_norm_le hv0_pos (by linarith) (by linarith) T.hδtmax0 T.hδtmax4
  have hdom_cpt : IsCompact {p : StandardHandle | T.r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ T.r_cor_hi ∧
      (p.2 : Euc 2) ∈ R} := by
    have hEq : {p : StandardHandle | T.r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ T.r_cor_hi ∧
        (p.2 : Euc 2) ∈ R} =
        {u : ClosedD2 | T.r_near ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ T.r_cor_hi} ×ˢ
        {w : ClosedD2 | (w : Euc 2) ∈ R} := by ext ⟨u, w⟩; simp [and_assoc]
    rw [hEq]
    exact ((isClosed_le continuous_const continuous_subtype_val.norm).inter
      (isClosed_le continuous_subtype_val.norm continuous_const)).isCompact.prod
      (hR_cpt.isClosed.preimage continuous_subtype_val).isCompact
  refine ⟨hdom_cpt.image (sep.M_B1 l_y).disc.framing.continuous, Set.image_subset_range _ _, fun z => ?_, fun k => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp1, _, hpR⟩, rfl⟩ hz
    have hcond : 0 < (p.2 : Euc 2) 0 ∨ -T.δ_t_max ≤ (p.2 : Euc 2) 1 ∧ (p.2 : Euc 2) 1 ≤ 0 := by
      rcases hpR with (⟨h0, _⟩ | ⟨h0, _⟩) | ⟨_, h1⟩
      · exact Or.inl (lt_of_lt_of_le hv0_pos h0.1)
      · exact Or.inl (by linarith [h0])
      · exact Or.inr h1
    exact T.hCores_clear_posV0 p hp1 (hR_norm _ hpR) hcond z hz
  · rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp1, hp_hi, _⟩, rfl⟩ hk
    have hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by linarith [(le_max_right _ _).trans T.hrn_ge]
    have hp_open : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (lt_of_le_of_lt hp_hi T.hrcor_lt1)
    exact (r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hS1_clear sep l_y false p hp_half hp_open).1 k hk

lemma sub25ChildAGlue_KSlab_props
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} {hyA : y.2.1.isRight = false}
    (T : Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA)
    {r_hi : ℝ} (hrhi_lt1 : r_hi < 1) :
    IsCompact (T.KSlab r_hi) ∧
    T.KSlab r_hi ⊆ Set.range (sep.M_B1 (r2bChildATargetLabel sep y)).disc.framing ∧
    (∀ z, Disjoint (T.KSlab r_hi) (Set.range (G.C z).disc.core)) ∧
    (∀ k, Disjoint (T.KSlab r_hi) (S1.T k).stage.toThickened.thickening) := by
  let y_opp := s2bOppBranch y
  let t_y := s2bParBranchTorusIdx y
  let l_y := r2bChildATargetLabel sep y
  let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
  have hS1_ty := hS1_clear.1 t_y
  have hαy0 : 0 < α_y := hS1_ty.1
  have hαy200 : α_y ≤ 1 / 200 := hS1_ty.2.1
  have hρy8 : ρ_y ≤ α_y / 8 := hS1_ty.2.2.1
  have hρy0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
  have hyopp_r : y_opp.2.1.isRight = true := by
    rcases y with ⟨k, ⟨j | j, h⟩⟩
    · rfl
    · exact absurd hyA (by simp [Sum.isRight])
  have hdom_cpt : IsCompact {q : Euc4 |
      T.r_near ≤ ‖euc4FstCLM q‖ ∧ ‖euc4FstCLM q‖ ≤ r_hi ∧
      ‖euc4SndCLM q‖ ≤ 15 / 16 ∧ 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM q) 0} := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset ?_ (fun q hq => ?_)
    · exact (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        ((isClosed_le euc4SndCLM.continuous.norm continuous_const).inter
        (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous))))
    · rw [mem_closedBall_zero_iff]
      have hsq : ‖q‖ ^ 2 = ‖euc4FstCLM q‖ ^ 2 + ‖euc4SndCLM q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        ring
      have h1 : ‖euc4FstCLM q‖ ≤ 1 := hq.2.1.trans hrhi_lt1.le
      have h2 : ‖euc4SndCLM q‖ ≤ 1 := hq.2.2.1.trans (by norm_num)
      nlinarith [hsq, norm_nonneg q, norm_nonneg (euc4FstCLM q), norm_nonneg (euc4SndCLM q)]
  have hPoint (q : Euc4) (hq : T.r_near ≤ ‖euc4FstCLM q‖ ∧ ‖euc4FstCLM q‖ ≤ r_hi ∧
      ‖euc4SndCLM q‖ ≤ 15 / 16 ∧ 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM q) 0) :
      ∃ p : StandardHandle,
        (G.C y_opp).disc.extMap q = (sep.M_B1 l_y).disc.framing p ∧
        T.r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_hi ∧
        ‖(p.2 : Euc 2)‖ ≤ 3 / 4 ∧ 0 < (p.2 : Euc 2) 0 := by
    have hq_col : max (G.r_col (s2bOppBranch y)) (3 / 4) ≤ ‖euc4FstCLM q‖ := T.hrn_ge.trans hq.1
    have hq_u1 : ‖euc4FstCLM q‖ ≤ 1 := hq.2.1.trans hrhi_lt1.le
    have hq_v1 : ‖euc4SndCLM q‖ ≤ 1 := hq.2.2.1.trans (by norm_num)
    have hEq := r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y hq_col hq_u1 hq_v1
    have hEq_cast : (sep.M_B1 l_y).disc.extMap (childA_A_par sgn_y (-(8 * α_y)) ρ_y q) =
        (G.C y_opp).disc.extMap q := by
      dsimp only at hEq
      have hsub : ∀ (b : Bool), b = false →
          (r2bChildAMOppCap sep l_y b).disc.extMap
            (childA_A_par sgn_y (if b then 8 * α_y else -(8 * α_y)) ρ_y q) =
            (sep.M_B1 l_y).disc.extMap (childA_A_par sgn_y (-(8 * α_y)) ρ_y q) := by
        rintro _ rfl; rfl
      exact (hsub _ hyA).symm.trans hEq
    set q' := childA_A_par sgn_y (-(8 * α_y)) ρ_y q
    have hq'1 : ‖euc4FstCLM q'‖ = ‖euc4FstCLM q‖ := childA_A_par_fst_norm sgn_y (-(8 * α_y)) ρ_y q
    have hq'2 : ‖euc4SndCLM q'‖ < 1 / 8 :=
      (cdx25p1_caseA_Apar_normal_bounds sgn_y hαy0 hαy200 hρy0 hρy8 q hq_v1).1
    let p : StandardHandle :=
      (⟨euc4FstCLM q', mem_closedBall_zero_iff.mpr (hq'1 ▸ hq_u1)⟩,
       ⟨euc4SndCLM q', mem_closedBall_zero_iff.mpr (hq'2.le.trans (by norm_num))⟩)
    have hEq2 : (G.C y_opp).disc.extMap q = (sep.M_B1 l_y).disc.framing p := by
      rw [← hEq_cast, ← (sep.M_B1 l_y).disc.extMap_eq p]
      exact congrArg (sep.M_B1 l_y).disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod q').symm
    have hp20 : (p.2 : Euc 2) 0 = ρ_y * (euc4SndCLM q) 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 0 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    refine ⟨p, hEq2, hq'1 ▸ hq.1, hq'1 ▸ hq.2.1, hq'2.le.trans (by norm_num), ?_⟩
    rw [hp20]
    exact mul_pos hρy0 (lt_of_lt_of_le (by have := (sub25ChildAGlue_tauMin_bounds Sel y).1; positivity) hq.2.2.2)
  refine ⟨hdom_cpt.image (G.C y_opp).disc.contMDiff_extMap.continuous, ?_, fun z => ?_, fun k => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hEq, _⟩ := hPoint q hq
    exact ⟨p, hEq.symm⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hz
    obtain ⟨p, hEq, hp1, _, hp2, hp20⟩ := hPoint q hq
    rw [hEq] at hz
    exact T.hCores_clear_posV0 p hp1 hp2 (Or.inl hp20) z hz
  · rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hk
    obtain ⟨p, hEq, hp1, hp_hi, _, _⟩ := hPoint q hq
    rw [hEq] at hk
    have hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by linarith [(le_max_right _ _).trans T.hrn_ge]
    have hp_open : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (lt_of_le_of_lt hp_hi hrhi_lt1)
    exact (r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hS1_clear sep l_y false p hp_half hp_open).1 k hk

/-- Locally-finite union over all Case-A branches `y` (`y.2.1.isRight = false`) of compact sets
contained in `sep.M_B1 (r2bChildATargetLabel sep y)` is closed, Stage-1-clear, and core/seam-clear! -/
theorem sub25ChildAGlue_caseA_union_closed_and_clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (S : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false} → Set M)
    (hCpt : ∀ y, IsCompact (S y))
    (hSub : ∀ y, S y ⊆ Set.range (sep.M_B1 (r2bChildATargetLabel sep y.1)).disc.framing)
    (hCore : ∀ y z, Disjoint (S y) (Set.range (G.C z).disc.core))
    (hStage : ∀ y k, Disjoint (S y) (S1.T k).stage.toThickened.thickening) :
    let Z : Set M := ⋃ y, S y
    IsClosed Z ∧
    (∀ k, Disjoint Z (S1.T k).stage.toThickened.thickening) ∧
    Disjoint Z (cdxUltra25_genericCoreSeamUnion G) := by
  have hLf : LocallyFinite S := fun pt => by
    obtain ⟨U, hUpt, hUfin⟩ := extra05E_sep_MB1_lf sep pt
    refine ⟨U, hUpt, ?_⟩
    have hFib : ∀ l : Qv.Q.S.κ,
        {y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false} |
          r2bChildATargetLabel sep y.1 = l}.Finite := fun l => by
      have hfin := sub25ChildAGlue_sameParent_branches_finite S1 sep l true
      refine (hfin.preimage (Subtype.val_injective.injOn)).subset ?_
      intro y hy; exact ⟨hy, y.2⟩
    refine (hUfin.biUnion fun l _ => hFib l).subset ?_
    rintro y ⟨w, hwS, hwU⟩
    exact mem_biUnion ⟨w, hSub y hwS, hwU⟩ rfl
  refine ⟨hLf.isClosed_iUnion fun y => (hCpt y).isClosed,
    fun k => disjoint_iUnion_left.mpr fun y => hStage y k, ?_⟩
  refine disjoint_iUnion_left.mpr fun y => disjoint_iUnion_right.mpr fun z => Disjoint.union_right (hCore y z) ?_
  refine (hStage y z.1).mono_right ?_
  rintro _ ⟨q, rfl⟩
  rw [S1.stage1_thickening_eq z.1]
  refine Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx z).2.1, ?_⟩)
  rcases z with ⟨kz, ⟨jz | jz, hz⟩⟩
  · exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, rfl⟩
  · exact ⟨torusBasisBMap q, s2bCollarOutPt_mem_model true q, rfl⟩

end ReservedSetProperties

/-! ## Section 2: Master Reserved Wide Plan, Entry Bundles & Glued-Neck Assembly -/

section MasterReservedPlanAndGN

/-- Complete reserved wide-plan + glued-neck + pre/post-`W` corridor & entry-bundle package
for a Case-A puncture selection `Sel` (works with ANY external margin `b_ext`, so no
`selectedLimitClear` guard is required unless the caller supplies one via `b_ext`!). -/
structure Sub25ChildAGlueReservedPlanGNDataGen
    {η η_cap η_pre2 η_sep : ControlRadius} (η_tor η_branch η_arm : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) where
  V : S2BParTorusVoronoiData η_tor Qv hLift S1
  ρ_B : Qv.Q.S.κ → ℝ
  hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B)
  hρB_disj : ∀ k j, S1.isParTorus k j →
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B)
  TG : ∀ y (hyA : y.2.1.isRight = false), Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA
  W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B
  hSlab : Sub25ChildAGlueSlabSepProps W.old
  hSmall_ext : ∀ p, W.old.ε_s p < b_ext (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
  hEps_tau : ∀ p, W.old.ε_s p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2
  hWideV : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
    cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
      (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
      V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
  GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W
  Z_res : Set M
  Z_obs : Set M
  hZobs_cl : IsClosed Z_obs
  hZobs_core : Disjoint Z_obs (cdxUltra25_genericCoreSeamUnion G)
  hZres_sub_Zobs : Z_res ⊆ Z_obs
  hZobs_sub_WZ : Z_obs ⊆ W.Z
  hKC_sub_Zres : ∀ y hyA, (TG y hyA).KC_res ⊆ Z_res
  hKSlabIn_sub_Zres : ∀ y hyA, (TG y hyA).KSlab (1 - (TG y hyA).c_Lam / 64) ⊆ Z_res
  hRaw_disj_Zres : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom) Z_res
  entryB : ∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let T := TG y (hCaseA p)
    R2BChildAEntryBundle (isB := false) T.tr_opp
      (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
      (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1
      T.r_near T.r_cor_hi (sub25ChildAGlue_tauMin Sel y / 4)
  hEntry_cLam : ∀ p : S2BPuncIdx Sel, (entryB p).c_Lam = (TG (Sel.partner p.1 p.2).1 (hCaseA p)).c_Lam
  hEntry_sub_Zobs : ∀ (p : S2BPuncIdx Sel) (z : Euc4),
    29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
    let y := (Sel.partner p.1 p.2).1
    let T := TG y (hCaseA p)
    (G.C (s2bOppBranch y)).disc.extMap
      (r2b_09b_straightEntryMap (isB := false) T.tr_opp
        (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
        (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1 (entryB p).c_Lam z) ∈ Z_obs

abbrev Sub25ChildAGlueReservedPlanGNData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) :=
  Sub25ChildAGlueReservedPlanGNDataGen (stage4TwoRoundEta_v4 η_fill)
    (SwarmV5.swarmGuidePieceRadius η_fill) (extra05_r1WhitRadius η_fill)
    Qv hLift S1 sep G Sel hCaseA b_ext

theorem sub25ChildAGlue_exists_reserved_widePlan_and_GN
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb_ext : ∀ t, 0 < b_ext t) :
    Nonempty (Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext) := by
  classical
  have hCr : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    subset_union_right
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B, _, hρB_cl, hρB_disj⟩ := s2b_exists_bB_thin_rho Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hS1_clear
  -- Step 1: Pre-`W` geometry `TG` for every Case-A branch `y`.
  have hTG_ex (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false) :=
    sub25ChildAGlue_exists_caseATargetGeom Qv hLift hFull outCaps probe S1 hS1_clear sep G Sel V y hyA
  let TG (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hyA : y.2.1.isRight = false) :=
    Classical.choice (hTG_ex y hyA)
  -- Step 2: Build pre-`W` closed reserved set `Z_res` (widened C-curve + inner vertical slab).
  let S_res (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : Set M :=
    (TG y.1 y.2).KC_res ∪ (TG y.1 y.2).KSlab (1 - (TG y.1 y.2).c_Lam / 64)
  have hSres_props (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :
      IsCompact (S_res y) ∧
      S_res y ⊆ Set.range (sep.M_B1 (r2bChildATargetLabel sep y.1)).disc.framing ∧
      (∀ z, Disjoint (S_res y) (Set.range (G.C z).disc.core)) ∧
      (∀ k, Disjoint (S_res y) (S1.T k).stage.toThickened.thickening) := by
    have h1 := sub25ChildAGlue_KC_res_props hS1_clear (TG y.1 y.2)
    have h2 := sub25ChildAGlue_KSlab_props hS1_clear (TG y.1 y.2)
      (by linarith [(TG y.1 y.2).hcLam0] : 1 - (TG y.1 y.2).c_Lam / 64 < 1)
    exact ⟨h1.1.union h2.1, union_subset h1.2.1 h2.2.1,
      fun z => Disjoint.union_left (h1.2.2.1 z) (h2.2.2.1 z),
      fun k => Disjoint.union_left (h1.2.2.2 k) (h2.2.2.2 k)⟩
  let Z_res : Set M := ⋃ y, S_res y
  have hZres_all := sub25ChildAGlue_caseA_union_closed_and_clear S_res
    (fun y => (hSres_props y).1) (fun y => (hSres_props y).2.1)
    (fun y z => (hSres_props y).2.2.1 z) (fun y k => (hSres_props y).2.2.2 k)
  -- Step 3: Per-torus ceilings `a_res`, `a_V`, `a_ent`, `a_tau`, `b_ext` BEFORE choosing `W`!
  let TIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  choose a_res ha_res hAvoid_res using
    fun t : TIdx => cdx25p1_wide_shell_reserve_closed_off_stage1 Z_res hZres_all.1 hZres_all.2.1 t
  choose a_V ha_V hWide_V using
    fun t : TIdx => cdx25p1_wide_shell_ceiling_in_open (V.V_inj t) (V.hVinj_open t) (V.hMod_Vinj t)
  let yOfTor (t : TIdx) := s2bBranchOfTor sep.hG_eq t false
  have hyOfTor_A (t : TIdx) : (yOfTor t).2.1.isRight = false := s2bBranchOfTor_isRight sep.hG_eq t false
  let b_all (t : TIdx) : ℝ :=
    min (min (a_res t) (a_V t))
      (min (min ((16 / 19 : ℝ) * (TG (yOfTor t) (hyOfTor_A t)).δ_entry)
        (sub25ChildAGlue_tauMin Sel (yOfTor t) / 2)) (b_ext t))
  have hb_all_pos (t : TIdx) : 0 < b_all t :=
    lt_min (lt_min (ha_res t) (ha_V t))
      (lt_min (lt_min (mul_pos (by norm_num) (TG (yOfTor t) (hyOfTor_A t)).hδent0)
        (half_pos (sub25ChildAGlue_tauMin_bounds Sel (yOfTor t)).1)) (hb_ext t))
  obtain ⟨W0, hW0_small, hSlab⟩ := sub25ChildAGlue_exists_wideGlobalPlan_slabSep Qv hLift hFull hCr
    outCaps S1 hS1_clear hExt sep G Sel V hρB_cl hρB_disj hCaseA b_all hb_all_pos
  have hy_eq_tor (p : S2BPuncIdx Sel) :
      (Sel.partner p.1 p.2).1 = yOfTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
    have h1 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p.1 p.2).1) rfl
    rw [hCaseA p] at h1; exact h1
  have hEps_entry (p : S2BPuncIdx Sel) :
      W0.old.ε_s p + 3 * W0.old.ε_t0 p < (TG (Sel.partner p.1 p.2).1 (hCaseA p)).δ_entry := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have h1 : W0.old.ε_s p < (16 / 19 : ℝ) * (TG (yOfTor t) (hyOfTor_A t)).δ_entry :=
      (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : W0.old.ε_t0 p ≤ W0.old.ε_s p / 16 := (W0.old.hp_params p).hεt0_le.trans (W0.old.hp_params p).hεt1_le
    have hEq_δ : (TG (yOfTor t) (hyOfTor_A t)).δ_entry = (TG (Sel.partner p.1 p.2).1 (hCaseA p)).δ_entry := by
      have hcongr : ∀ {a b : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
          (ha : a.2.1.isRight = false) (hb : b.2.1.isRight = false), a = b →
          (TG a ha).δ_entry = (TG b hb).δ_entry := by rintro a _ ha hb rfl; rfl
      exact hcongr _ _ (hy_eq_tor p).symm
    rw [hEq_δ] at h1; linarith
  have hEps_tau (p : S2BPuncIdx Sel) : W0.old.ε_s p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2 := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have h1 : W0.old.ε_s p < sub25ChildAGlue_tauMin Sel (yOfTor t) / 2 :=
      (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    rwa [← hy_eq_tor p] at h1
  -- Step 4: Instantiate `R2BChildAEntryBundle` for EVERY `(p, sgn)` BEFORE choosing `GN`,
  -- compute compact outer-entry radial ceiling `r_hi_W y < 1`, and form `Z_slab_W`!
  have hEnt_both (p : S2BPuncIdx Sel) (sgn : Bool) :=
    (TG (Sel.partner p.1 p.2).1 (hCaseA p)).hEntry_inst
      (W0.old.hp_params p) (hSlab.hτ_tight p) (hSlab.hφ_tight p) (hSlab.hs_tight p) (hEps_entry p) sgn
  choose B_both hBboth_cLam using hEnt_both
  let K_ent_dom : Set Euc4 := {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKent_cpt : IsCompact K_ent_dom := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset ?_ (fun z hz => ?_)
    · exact (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    · rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [hsq, hz.2.1, hz.2.2, norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  have hKent_ne : K_ent_dom.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
    refine ⟨?_, ?_, ?_⟩
    · change (29 / 32 : ℝ) ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]; norm_num
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩
  have hrMax_ex (p : S2BPuncIdx Sel) (sgn : Bool) :
      ∃ r_m : ℝ, r_m < 1 ∧ ∀ z ∈ K_ent_dom,
        ‖euc4FstCLM (r2b_09b_straightEntryMap (isB := false) (TG (Sel.partner p.1 p.2).1 (hCaseA p)).tr_opp
          (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
          (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn (B_both p sgn).c_Lam z)‖ ≤ r_m := by
    let Q := r2b_09b_straightEntryMap (isB := false) (TG (Sel.partner p.1 p.2).1 (hCaseA p)).tr_opp
      (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
      (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn (B_both p sgn).c_Lam
    have hcont : ContinuousOn (fun z => ‖euc4FstCLM (Q z)‖) K_ent_dom :=
      (euc4FstCLM.continuous.norm.comp_continuousOn ((B_both p sgn).hQ_cd.continuousOn.mono (B_both p sgn).hKent_UQ))
    obtain ⟨z₀, hz₀, hmax⟩ := hKent_cpt.exists_isMaxOn hKent_ne hcont
    exact ⟨‖euc4FstCLM (Q z₀)‖, ((B_both p sgn).hQ_bounds z₀ hz₀.1 hz₀.2.1 hz₀.2.2).2.1, fun z hz => hmax hz⟩
  choose r_max hrMax_lt1 hrMax_le using hrMax_ex
  let r_hi_W (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : ℝ :=
    let F := (s2b_inPunc_finite Sel y.1).toFinset
    if hne : F.Nonempty then max ((TG y.1 y.2).r_cor_hi) (F.sup' hne fun p => max (r_max p false) (r_max p true))
    else (TG y.1 y.2).r_cor_hi
  have hrhiW_lt1 (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :
      r_hi_W y < 1 := by
    dsimp only [r_hi_W]; split_ifs with hne
    · exact max_lt (TG y.1 y.2).hrcor_lt1 ((Finset.sup'_lt_iff hne).mpr fun p _ => max_lt (hrMax_lt1 p false) (hrMax_lt1 p true))
    · exact (TG y.1 y.2).hrcor_lt1
  let S_slabW (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : Set M :=
    (TG y.1 y.2).KSlab (r_hi_W y)
  have hSslabW_props (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :=
    sub25ChildAGlue_KSlab_props hS1_clear (TG y.1 y.2) (hrhiW_lt1 y)
  let Z_slabW : Set M := ⋃ y, S_slabW y
  have hZslabW_all := sub25ChildAGlue_caseA_union_closed_and_clear S_slabW
    (fun y => (hSslabW_props y).1) (fun y => (hSslabW_props y).2.1)
    (fun y z => (hSslabW_props y).2.2.1 z) (fun y k => (hSslabW_props y).2.2.2 k)
  let Z_obs : Set M := Z_res ∪ Z_slabW
  have hZobs_cl : IsClosed Z_obs := hZres_all.1.union hZslabW_all.1
  have hZobs_core : Disjoint Z_obs (cdxUltra25_genericCoreSeamUnion G) :=
    Disjoint.union_left hZres_all.2.2 hZslabW_all.2.2
  -- Step 5: Reserve `Z_obs` in `W := cdx25p1_widePlan_reserve W0 Z_obs`, then build `GN`!
  let W : CdxUltra25WideGlobalPlan Sel V ρ_B := cdx25p1_widePlan_reserve W0 Z_obs hZobs_cl hZobs_core
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  refine ⟨{
    V := V, ρ_B := ρ_B, hρB_cl := hρB_cl, hρB_disj := hρB_disj, TG := TG, W := W
    hSlab := hSlab
    hSmall_ext := fun p => (hW0_small p).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    hEps_tau := hEps_tau
    hWideV := fun p sgn =>
      hWide_V (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W0.old.hp_params p) (W0.tilt p)
        ((hW0_small p).trans_le ((min_le_left _ _).trans (min_le_right _ _))) sgn
    GN := GN, Z_res := Z_res, Z_obs := Z_obs
    hZobs_cl := hZobs_cl, hZobs_core := hZobs_core
    hZres_sub_Zobs := subset_union_left, hZobs_sub_WZ := subset_union_right
    hKC_sub_Zres := fun y hyA => subset_union_left.trans (Set.subset_iUnion S_res ⟨y, hyA⟩)
    hKSlabIn_sub_Zres := fun y hyA => subset_union_right.trans (Set.subset_iUnion S_res ⟨y, hyA⟩)
    hRaw_disj_Zres := fun p s =>
      hAvoid_res (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W0.old.hp_params p) s (W0.tilt p)
        ((hW0_small p).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    entryB := fun p => B_both p (GN.glued p).sgnV1
    hEntry_cLam := fun p => hBboth_cLam p (GN.glued p).sgnV1
    hEntry_sub_Zobs := fun p z hz1 hz2 hz3 => by
      set y := (Sel.partner p.1 p.2).1
      set sgn := (GN.glued p).sgnV1
      set B := B_both p sgn
      set Q := r2b_09b_straightEntryMap (isB := false) (TG y (hCaseA p)).tr_opp
        (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
        (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn B.c_Lam
      have hQb := B.hQ_bounds z hz1 hz2 hz3
      have hr_le : ‖euc4FstCLM (Q z)‖ ≤ r_hi_W ⟨y, hCaseA p⟩ := by
        have h1 : ‖euc4FstCLM (Q z)‖ ≤ r_max p sgn := hrMax_le p sgn z ⟨hz1, hz2, hz3⟩
        have hp_in : p ∈ (s2b_inPunc_finite Sel y).toFinset := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
        have h2 : r_max p sgn ≤ r_hi_W ⟨y, hCaseA p⟩ := by
          dsimp only [r_hi_W]; rw [dite_eq_left ⟨p, hp_in⟩]
          refine le_trans ?_ (le_max_right _ _)
          refine le_trans ?_ (Finset.le_sup' (fun q => max (r_max q false) (r_max q true)) hp_in)
          cases sgn <;> [exact le_max_left _ _; exact le_max_right _ _]
        exact h1.trans h2
      have hsnd0_ge : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM (Q z)) 0 := by
        have hdiff1 : |(euc4SndCLM (Q z)) 0 - (childA_wIn (W0.old.τ_star p) (W0.old.s_star p)
            (W0.old.ε_t1 p) sgn (euc4SndCLM z)) 0| < sub25ChildAGlue_tauMin Sel y / 4 := by
          have hnorm : ‖euc4SndCLM (Q z) - childA_wIn (W0.old.τ_star p) (W0.old.s_star p)
              (W0.old.ε_t1 p) sgn (euc4SndCLM z)‖ < sub25ChildAGlue_tauMin Sel y / 4 := by
            have h3 : ‖euc4SndCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z)‖ ≤
                ‖Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z‖ := by
              have hsq : ‖Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z‖ ^ 2 =
                  ‖euc4FstCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                    (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z)‖ ^ 2 +
                  ‖euc4SndCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                    (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z)‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                  Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
                simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
                  euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
                ring
              nlinarith [hsq, norm_nonneg (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z),
                norm_nonneg (euc4SndCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z)),
                sq_nonneg ‖euc4FstCLM (Q z - r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                  (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z)‖]
            rw [map_sub] at h3
            have hPs : euc4SndCLM (r2b_09b_prodEntryMap (W0.old.τ_star p) (W0.old.φ_star p)
                (W0.old.s_star p) (W0.old.ε_t1 p) sgn B.c_Lam z) =
                childA_wIn (W0.old.τ_star p) (W0.old.s_star p) (W0.old.ε_t1 p) sgn (euc4SndCLM z) := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hPs] at h3; exact h3.trans_lt hQb.2.2.2.1
          exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
            (euc4SndCLM (Q z) - childA_wIn (W0.old.τ_star p) (W0.old.s_star p)
              (W0.old.ε_t1 p) sgn (euc4SndCLM z)) 0).trans_lt hnorm
        have hdiff2 : |(childA_wIn (W0.old.τ_star p) (W0.old.s_star p) (W0.old.ε_t1 p) sgn (euc4SndCLM z)) 0 -
            8 * W0.old.τ_star p| ≤ 8 * W0.old.ε_t1 p := by
          rw [childA_wIn_apply0]
          have heq : 8 * (W0.old.τ_star p + W0.old.ε_t1 p * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
              else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1))) - 8 * W0.old.τ_star p =
              8 * W0.old.ε_t1 p * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
                else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)) := by ring
          rw [heq, abs_mul, abs_of_pos (by have := (W0.old.hp_params p).hεt1_pos; positivity)]
          have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
              else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)| ≤ 1 := by
            split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one _
          nlinarith [h1, (W0.old.hp_params p).hεt1_pos]
        have hεt1_lt : 8 * W0.old.ε_t1 p < sub25ChildAGlue_tauMin Sel y / 4 := by
          linarith [(W0.old.hp_params p).hεt1_le, hEps_tau p]
        have hτ_lo : 6 * sub25ChildAGlue_tauMin Sel y < 8 * W0.old.τ_star p := by
          have := hSlab.hτ_lower p; linarith
        linarith [(abs_lt.mp hdiff1).1, (abs_le.mp hdiff2).1, hεt1_lt, hτ_lo,
          (sub25ChildAGlue_tauMin_bounds Sel y).1]
      exact Or.inr (mem_iUnion.mpr ⟨⟨y, hCaseA p⟩, Q z, ⟨hQb.1.le, hr_le, hQb.2.2.1.le, hsnd0_ge⟩, rfl⟩) }⟩

end MasterReservedPlanAndGN

#print axioms Poincare4DModern.Core.sub25ChildAGlue_KC_res_props
#print axioms Poincare4DModern.Core.sub25ChildAGlue_KSlab_props
#print axioms Poincare4DModern.Core.sub25ChildAGlue_caseA_union_closed_and_clear
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_reserved_widePlan_and_GN

end Poincare4DModern.Core
