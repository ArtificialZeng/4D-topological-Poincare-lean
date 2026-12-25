import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 02A0: Case-A Near-Collar & Wide-Region Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A0_CaseANearClear4D`)

Self-contained, fast-compiling Case-A near-collar and compact corridor thickening helpers
depending strictly on already-compiled `R2B_09C` / `R2B_08B`:
1. `sub25ChildAGlue_outerCollar_disj_closed_of_bdy_disj`: compact boundary-collar clearance.
2. `sub25ChildAGlue_exists_rNear_clear_inner_caseA`: Case-A (`M_B1`) inner-disc clearance `(r_near, δ_in)`.
3. `sub25ChildAGlue_sameParent_branches_finite`: finiteness of Stage-1 `.parallelTorus` branches
   targeting a fixed `(l, parity)`.
4. `sub25ChildAGlue_G_core_outer_eq_Mcap_framing`: exact outer collar identification of `(G.C z).disc.core`.
5. `sub25ChildAGlue_wideCCurveRegion` + compactness + norm bound + direct `r2bChildACCurve2D false`
   inclusion + compact thickening upgrade `sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Compactness helper: if `Z` is closed and disjoint from `C.disc.framing '' {‖p.1‖ = 1, ‖p.2‖ ≤ c}`,
then there exists `r_cl ∈ [max r_lo (3/4), 1)` such that `C.disc.framing '' {r_cl ≤ ‖p.1‖, ‖p.2‖ ≤ c}`
is disjoint from `Z`. -/
lemma sub25ChildAGlue_outerCollar_disj_closed_of_bdy_disj
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {Z : Set M} (hZ_cl : IsClosed Z)
    {r_lo c_bound : ℝ} (hrlo_lt1 : r_lo < 1)
    (hBdy : Disjoint (C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound}) Z) :
    ∃ r_cl : ℝ, max r_lo (3 / 4 : ℝ) ≤ r_cl ∧ r_cl < 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | r_cl ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound}) Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_att : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound}
  have hKatt_cpt : IsCompact K_att :=
    ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact).prod
      ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact)
  have hU_open : IsOpen (C.disc.framing ⁻¹' Zᶜ) := hZ_cl.isOpen_compl.preimage C.disc.framing.continuous
  have hKatt_U : K_att ⊆ C.disc.framing ⁻¹' Zᶜ := fun p hp hZ => Set.disjoint_left.mp hBdy ⟨p, hp, rfl⟩ hZ
  obtain ⟨δ, hδ0, hδ_sub⟩ := hKatt_cpt.exists_thickening_subset_open hU_open hKatt_U
  let r_cl : ℝ := max (max r_lo (3 / 4 : ℝ)) (1 - δ / 2)
  have hrcl_ge : max r_lo (3 / 4 : ℝ) ≤ r_cl := le_max_left _ _
  have hrcl_lt1 : r_cl < 1 := max_lt (max_lt hrlo_lt1 (by norm_num)) (by linarith)
  refine ⟨r_cl, hrcl_ge, hrcl_lt1, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hZ
  have hp_pos : 0 < ‖(p.1 : Euc 2)‖ := by
    have : (3 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := ((le_max_right r_lo (3 / 4)).trans hrcl_ge).trans hp1
    linarith
  let u1 : ClosedD2 := ⟨‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
      inv_mul_cancel₀ hp_pos.ne']⟩
  have hu1_n : ‖(u1 : Euc 2)‖ = 1 := by
    change ‖‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
  have hp_mem : p ∈ C.disc.framing ⁻¹' Zᶜ := by
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨(u1, p.2), ⟨hu1_n, hp2⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    change dist (p.1 : Euc 2) (‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2)) < δ
    rw [dist_eq_norm, show (p.1 : Euc 2) - ‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2) =
      (1 - ‖(p.1 : Euc 2)‖⁻¹) • (p.1 : Euc 2) by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    have hle1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hinv_ge : 1 ≤ ‖(p.1 : Euc 2)‖⁻¹ := (one_le_inv₀ hp_pos).mpr hle1
    rw [abs_of_nonpos (by linarith)]
    have hmul : (‖(p.1 : Euc 2)‖⁻¹ - 1) * ‖(p.1 : Euc 2)‖ = 1 - ‖(p.1 : Euc 2)‖ := by
      rw [sub_mul, inv_mul_cancel₀ hp_pos.ne', one_mul]
    rw [show -(1 - ‖(p.1 : Euc 2)‖⁻¹) * ‖(p.1 : Euc 2)‖ = 1 - ‖(p.1 : Euc 2)‖ by linarith [hmul]]
    linarith [(le_max_right (max r_lo (3 / 4 : ℝ)) (1 - δ / 2)).trans hp1]
  exact hp_mem hZ

/-- Unconditional Case-A (`sep.M_B1 l_y`) inner-disc clearance `(r_near, δ_in)`. -/
theorem sub25ChildAGlue_exists_rNear_clear_inner_caseA
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l_y : Qv.Q.S.κ) {r_lo : ℝ} (hrlo_lt1 : r_lo < 1) (c_bound : ℝ) :
    ∃ (r_near δ_in : ℝ), max r_lo (3 / 4 : ℝ) ≤ r_near ∧ r_near < 1 ∧ 0 < δ_in ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint
          ((sep.M_B1 l_y).disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound})
          ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2})) ∧
      Disjoint
        ((sep.M_B1 l_y).disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound})
        ((sep.M_B1 l_y).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in}) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let K58 : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 5 / 8}
  have hK58_cpt : IsCompact K58 := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  obtain ⟨δ_in, hδin0, _, hMB_in_bdy⟩ :=
    r2b_smoothCap_tube_disj_closed (sep.M_B1 l_y) hK58_cpt (v0AllCapBdy_isClosed Qv)
      (r2b_MB1_inner58_clear_capBdy sep l_y)
  let Z_MB_in : Set M := ⋃ m : Qv.Q.S.κ, (sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}
  have hZMBin_cl : IsClosed Z_MB_in :=
    ((extra05E_sep_MB1_lf sep).subset fun m =>
      (Set.image_subset_range _ _).trans (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      fun m => ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
        (sep.M_B1 m).disc.core.continuous).isClosed
  let Z_self_in : Set M :=
    (sep.M_B1 l_y).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in}
  have hZself_cl : IsClosed Z_self_in :=
    (((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).isCompact.image
      (sep.M_B1 l_y).disc.framing.continuous).isClosed
  have hBdy_sub_all : (sep.M_B1 l_y).disc.framing ''
      {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound} ⊆ v0AllCapBdy Qv := by
    rintro _ ⟨p, ⟨hp1, _⟩, rfl⟩
    let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
    rw [(sep.M_B1 l_y).disc.agrees_boundary pa]
    exact mem_iUnion.mpr ⟨l_y, Or.inr ⟨pa, rfl⟩⟩
  have hBdy_disj : Disjoint
      ((sep.M_B1 l_y).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound})
      (Z_MB_in ∪ Z_self_in) := by
    refine Disjoint.union_right (disjoint_iUnion_right.mpr fun m => ?_) ?_
    · exact ((r2b_MB1_inner58_clear_capBdy sep m).mono
        (Set.image_mono (by exact fun (w : ClosedD2) (hw : ‖(w : Euc 2)‖ ≤ 1 / 2) => show ‖(w : Euc 2)‖ ≤ 5 / 8 by linarith))
        hBdy_sub_all).symm
    · exact (hMB_in_bdy.mono
        (Set.image_mono (by
        exact fun (q : StandardHandle) (hq : ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in) =>
          show ‖(q.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in from ⟨by linarith [hq.1], hq.2⟩))
        hBdy_sub_all).symm
  obtain ⟨r_near, hrn_ge, hrn_lt1, hrn_disj⟩ :=
    sub25ChildAGlue_outerCollar_disj_closed_of_bdy_disj (sep.M_B1 l_y) (hZMBin_cl.union hZself_cl) hrlo_lt1 hBdy_disj
  refine ⟨r_near, δ_in, hrn_ge, hrn_lt1, hδin0, fun m => ?_, hrn_disj.mono_right subset_union_right⟩
  exact hrn_disj.mono_right ((Set.subset_iUnion
    (fun m' : Qv.Q.S.κ => (sep.M_B1 m').disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}) m).trans
    subset_union_left)

/-- Only finitely many Stage-1 `.parallelTorus` branches `z` share a target label `l` and parity `!isB`. -/
theorem sub25ChildAGlue_sameParent_branches_finite
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (isB : Bool) :
    {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
      r2bChildATargetLabel sep z = l ∧ z.2.1.isRight = !isB}.Finite := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let M_opp := r2bChildAMOppCap sep l isB
  have hM_cpt : IsCompact (Set.range M_opp.disc.framing) := isCompact_range M_opp.disc.framing.continuous
  have hF_k : {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ Set.range M_opp.disc.framing).Nonempty}.Finite := by
    choose t ht hfin using extra05E_stage1_thickening_lf S1
    obtain ⟨s, _, hs⟩ := hM_cpt.elim_nhds_subcover t (fun x _ => ht x)
    refine ((s.finite_toSet).biUnion (fun x _ => hfin x)).subset ?_
    rintro k ⟨p, hp1, hp2⟩
    rcases Set.mem_iUnion₂.mp (hs hp2) with ⟨x, hx, hpx⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, ⟨p, hp1, hpx⟩⟩
  have hSub_k : ∀ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      r2bChildATargetLabel sep z = l → z.2.1.isRight = !isB →
      z.1 ∈ {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ Set.range M_opp.disc.framing).Nonempty} := by
    intro z hl his
    refine ⟨(extra05E_sub25_parBdry z).map extra05E_baseAttPt, ?_, ?_⟩
    · rcases z with ⟨k, ⟨j | j, h⟩⟩
      · exact (S1.T k).stage.toThickened.basisA_subset j ⟨extra05E_baseAttPt, rfl⟩
      · exact (S1.T k).stage.toThickened.basisB_subset j ⟨extra05E_baseAttPt, rfl⟩
    · have hp_half : (1 / 2 : ℝ) ≤ ‖(extra05E_baseAttPt.1.1 : Euc 2)‖ := by
        rw [mem_sphere_zero_iff_norm.mp extra05E_baseAttPt.2]; norm_num
      have hCol := (extra05E_sub25_initCap sep z).disc.agrees_boundary extra05E_baseAttPt
      rw [← hCol]
      have hMkQ (o : ℝ) (ho : |o| ≤ 1 / 2) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (sgn : Bool) :
          let sgnρ : ℝ := if sgn then -ρ else ρ
          ‖(WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
            o + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1] : Euc 2)‖ ≤ 1 := by
        intro sgnρ
        have hw := mem_closedBall_zero_iff.mp extra05E_baseAttPt.1.2.2
        have hw0 : |(extra05E_baseAttPt.1.2 : Euc 2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (extra05E_baseAttPt.1.2 : Euc 2) 0).trans hw
        have hw1 : |(extra05E_baseAttPt.1.2 : Euc 2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (extra05E_baseAttPt.1.2 : Euc 2) 1).trans hw
        have h0 : |ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0| ≤ 1 / 32 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith
        have hsgn : |sgnρ| = ρ := by dsimp only [sgnρ]; cases sgn <;> simp [abs_of_pos hρ0]
        have h1 : |o + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1| ≤ 1 / 2 + 1 / 32 := by
          have h2 : |sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1| ≤ 1 / 32 := by rw [abs_mul, hsgn]; nlinarith
          linarith [abs_add_le o (sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1)]
        have hsq : ‖(WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
            o + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1] : Euc 2)‖ ^ 2 ≤ 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [abs_nonneg (ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0),
            abs_nonneg (o + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1)]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
          o + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1] : Euc 2)]
      rcases z with ⟨k, ⟨j | j, h⟩⟩
      · have hB : isB = true := by simpa [Sum.isRight] using his
        have hC := (sep.hCpar_collar k j h extra05E_baseAttPt.1 hp_half).1
        have hl' : S1.parTorusLabel k (j.cast (sep.hG_eq k)) h = l := hl
        let α := S1.parTorusAlpha k (j.cast (sep.hG_eq k)) h
        let ρ := S1.parTorusRho k (j.cast (sep.hG_eq k)) h
        let hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) h
        let sgn := S1.parTorusSgn k (j.cast (sep.hG_eq k)) h
        let q0 : StandardHandle :=
          (⟨swarmPuncDiskDiffeo2D.toEquiv extra05E_baseAttPt.1.1.1, by
              rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp extra05E_baseAttPt.1.1.2⟩,
           ⟨WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
              8 * α + (if sgn then -ρ else ρ) * (extra05E_baseAttPt.1.2 : Euc 2) 1],
            mem_closedBall_zero_iff.mpr (hMkQ (8 * α) (extra05E_abs_eight_le_half hb.1) ρ hb.2.1 hb.2.2 sgn)⟩)
        have hq0_ge : (1 / 2 : ℝ) ≤ ‖(q0.1 : Euc 2)‖ := by
          change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv extra05E_baseAttPt.1.1.1‖
          rwa [norm_swarmPuncDiskDiffeo2D]
        refine ⟨q0, ?_⟩
        change (r2bChildAMOppCap sep l isB).disc.framing q0 = (sep.C_parA k j h).disc.framing extra05E_baseAttPt.1
        rw [hC, hl']; subst hB; exact sep.hMA1_collar l q0 hq0_ge
      · have hB : isB = false := by simpa [Sum.isRight] using his
        have hC := (sep.hCpar_collar k j h extra05E_baseAttPt.1 hp_half).2
        have hl' : S1.parTorusLabel k (j.cast (sep.hG_eq k)) h = l := hl
        let α := S1.parTorusAlpha k (j.cast (sep.hG_eq k)) h
        let ρ := S1.parTorusRho k (j.cast (sep.hG_eq k)) h
        let hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) h
        let sgn := S1.parTorusSgn k (j.cast (sep.hG_eq k)) h
        let q0 : StandardHandle :=
          (⟨swarmPuncDiskDiffeo2D.toEquiv extra05E_baseAttPt.1.1.1, by
              rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp extra05E_baseAttPt.1.1.2⟩,
           ⟨WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
              -(8 * α) + (if sgn then -ρ else ρ) * (extra05E_baseAttPt.1.2 : Euc 2) 1],
            mem_closedBall_zero_iff.mpr (hMkQ (-(8 * α)) (extra05E_abs_neg_eight_le_half hb.1) ρ hb.2.1 hb.2.2 sgn)⟩)
        have hq0_ge : (1 / 2 : ℝ) ≤ ‖(q0.1 : Euc 2)‖ := by
          change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv extra05E_baseAttPt.1.1.1‖
          rwa [norm_swarmPuncDiskDiffeo2D]
        refine ⟨q0, ?_⟩
        change (r2bChildAMOppCap sep l isB).disc.framing q0 = (sep.C_parB k j h).disc.framing extra05E_baseAttPt.1
        rw [hC, hl']; subst hB
        exact (sep.validMB1.hCollar l q0 hq0_ge).trans (outCaps.toF3S2.clean.capB_outer_eq l q0 hq0_ge).symm
  have hFiber : ∀ k : Qv.Q.S.κ, {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq | z.1 = k}.Finite := fun k => by
    let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
        S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} →
        SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun p => ⟨k, p⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
  exact (hF_k.biUnion fun k _ => hFiber k).subset fun z hz => mem_biUnion (hSub_k z hz.1 hz.2) rfl

omit [SecondCountableTopology M] in
private lemma sub25ChildAGlue_parSubCap_core_eq_framing
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (sgn : Bool) {o ρ : ℝ}
    (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (pw q : StandardHandle) (hpw2 : (pw.2 : Euc 2) = 0)
    (hq1 : (q.1 : Euc 2) = swarmPuncDiskDiffeo2D.toEquiv pw.1.1)
    (hq2 : (q.2 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), o]) :
    (C.swarmParSubCap sgn ho hρ0 hρ).disc.framing pw = C.disc.framing q := by
  change C.disc.framing _ = C.disc.framing q
  congr 1; apply Prod.ext
  · exact Subtype.ext hq1.symm
  · apply Subtype.ext; rw [hq2]; ext i; fin_cases i <;> simp [hpw2]

/-- Outer-collar identification of `(G.C z).disc.core w` inside `sep.M_A1` / `sep.M_B1`. -/
lemma sub25ChildAGlue_G_core_outer_eq_Mcap_framing
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (w : ClosedD2) (hw_rcol : G.r_col z ≤ ‖(w : Euc 2)‖) (hw_half : (1 / 2 : ℝ) ≤ ‖(w : Euc 2)‖) :
    let l_z := r2bChildATargetLabel sep z
    let j' := (Sum.elim id id z.2.1).cast (sep.hG_eq z.1)
    let α_z := S1.parTorusAlpha z.1 j' z.2.2
    let o_z : ℝ := if z.2.1.isRight then -(8 * α_z) else 8 * α_z
    ∃ q : StandardHandle,
      (q.1 : Euc 2) = swarmPuncDiskDiffeo2D.toEquiv w.1 ∧
      (q.2 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), o_z] ∧
      (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ ∧
      (G.C z).disc.core w =
        if z.2.1.isRight then (sep.M_B1 l_z).disc.framing q
        else (sep.M_A1 l_z).disc.framing q := by
  intro l_z j' α_z o_z
  let hb_z := S1.parTorus_bounds z.1 j' z.2.2
  let q : StandardHandle :=
    (⟨swarmPuncDiskDiffeo2D.toEquiv w.1, by
        rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp w.2⟩,
     ⟨WithLp.toLp 2 ![(0 : ℝ), o_z], by
        rw [mem_closedBall_zero_iff]
        have hoz : |o_z| ≤ 1 / 2 := by
          dsimp only [o_z]; cases z.2.1.isRight
          · exact extra05E_abs_eight_le_half hb_z.1
          · exact extra05E_abs_neg_eight_le_half hb_z.1
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), o_z] : Euc 2)‖ ^ 2 = |o_z| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), o_z] : Euc 2), abs_nonneg o_z]⟩)
  have hqge : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
    change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv w.1‖; rwa [norm_swarmPuncDiskDiffeo2D]
  refine ⟨q, rfl, rfl, hqge, ?_⟩
  let pw : StandardHandle := (w, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hGcol := r2b_C_opp_collar_eq_Mcap_parSubCap sep G z pw hw_rcol hw_half
  change (G.C z).disc.framing pw = _
  rw [hGcol]
  rcases Bool.eq_false_or_eq_true z.2.1.isRight with hzr | hzr
  · simp only [hzr, ↓reduceIte]
    exact sub25ChildAGlue_parSubCap_core_eq_framing
      (sep.M_B1 (S1.parTorusLabel z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2))
      (S1.parTorusSgn z.1 j' z.2.2) (extra05E_abs_neg_eight_le_half hb_z.1) hb_z.2.1 hb_z.2.2
      pw q rfl rfl (by simp [q, o_z, hzr, α_z, j'])
  · simp only [hzr, Bool.false_eq_true, ↓reduceIte]
    exact sub25ChildAGlue_parSubCap_core_eq_framing
      (sep.M_A1 (S1.parTorusLabel z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2))
      (S1.parTorusSgn z.1 j' z.2.2) (extra05E_abs_eight_le_half hb_z.1) hb_z.2.1 hb_z.2.2
      pw q rfl rfl (by simp [q, o_z, hzr, α_z, j'])

/-- Widened pre-`W` 2D Case-A `C`-curve region in `sep.M_B1 l_y` normal coordinates covering ALL
admissible `(τ_star, s_star, δ_t)` with `v0_lo ≤ v0_s ≤ c₀`, `y1_lo ≤ v1_s ≤ y1_hi ≤ 0`, `0 < δ_t < δ_t_max`. -/
def sub25ChildAGlue_wideCCurveRegion (v0_lo y1_lo y1_hi c₀ δ_t_max : ℝ) : Set (Euc 2) :=
  {v : Euc 2 | v 0 ∈ Set.Icc v0_lo c₀ ∧ v 1 ∈ Set.Icc y1_lo y1_hi} ∪
  {v : Euc 2 | v 0 = c₀ ∧ v 1 ∈ Set.Icc (min y1_lo (-δ_t_max)) 0} ∪
  {v : Euc 2 | v 0 ∈ Set.Icc 0 c₀ ∧ v 1 ∈ Set.Icc (-δ_t_max) 0}

lemma sub25ChildAGlue_wideCCurveRegion_isCompact (v0_lo y1_lo y1_hi c₀ δ_t_max : ℝ) :
    IsCompact (sub25ChildAGlue_wideCCurveRegion v0_lo y1_lo y1_hi c₀ δ_t_max) := by
  have h1 : IsCompact {v : Euc 2 | v 0 ∈ Set.Icc v0_lo c₀ ∧ v 1 ∈ Set.Icc y1_lo y1_hi} := by
    have hEq : {v : Euc 2 | v 0 ∈ Set.Icc v0_lo c₀ ∧ v 1 ∈ Set.Icc y1_lo y1_hi} =
        (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc 2)) '' (Set.Icc v0_lo c₀ ×ˢ Set.Icc y1_lo y1_hi) := by
      ext v; constructor
      · rintro ⟨h0, h1⟩; refine ⟨(v 0, v 1), ⟨h0, h1⟩, ?_⟩; ext i; fin_cases i <;> rfl
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨ha, hb⟩
    rw [hEq]
    exact (isCompact_Icc.prod isCompact_Icc).image
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]))
  have h2 : IsCompact {v : Euc 2 | v 0 = c₀ ∧ v 1 ∈ Set.Icc (min y1_lo (-δ_t_max)) 0} := by
    have hEq : {v : Euc 2 | v 0 = c₀ ∧ v 1 ∈ Set.Icc (min y1_lo (-δ_t_max)) 0} =
        (fun t : ℝ => (WithLp.toLp 2 ![c₀, t] : Euc 2)) '' Set.Icc (min y1_lo (-δ_t_max)) 0 := by
      ext v; constructor
      · rintro ⟨h0, h1⟩; refine ⟨v 1, h1, ?_⟩; ext i; fin_cases i <;> [exact h0.symm; rfl]
      · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
    rw [hEq]
    exact isCompact_Icc.image
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]))
  have h3 : IsCompact {v : Euc 2 | v 0 ∈ Set.Icc 0 c₀ ∧ v 1 ∈ Set.Icc (-δ_t_max) 0} := by
    have hEq : {v : Euc 2 | v 0 ∈ Set.Icc 0 c₀ ∧ v 1 ∈ Set.Icc (-δ_t_max) 0} =
        (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc 2)) '' (Set.Icc 0 c₀ ×ˢ Set.Icc (-δ_t_max) 0) := by
      ext v; constructor
      · rintro ⟨h0, h1⟩; refine ⟨(v 0, v 1), ⟨h0, h1⟩, ?_⟩; ext i; fin_cases i <;> rfl
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨ha, hb⟩
    rw [hEq]
    exact (isCompact_Icc.prod isCompact_Icc).image
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]))
  exact (h1.union h2).union h3

lemma sub25ChildAGlue_wideCCurveRegion_norm_le
    {v0_lo y1_lo y1_hi δ_t_max : ℝ}
    (hv0 : 0 < v0_lo) (hy1_lo : -1 / 8 ≤ y1_lo) (hy1_hi : y1_hi ≤ 0)
    (hδ0 : 0 < δ_t_max) (hδ4 : δ_t_max ≤ 1 / 4) :
    ∀ v ∈ sub25ChildAGlue_wideCCurveRegion v0_lo y1_lo y1_hi (3 / 8) δ_t_max, ‖v‖ ≤ 3 / 4 := by
  intro v hv
  have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hle : (v 0) ^ 2 + (v 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    rcases hv with (⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩
    · nlinarith [h0.1, h0.2, h1.1, h1.2]
    · have hmin : -1 / 4 ≤ min y1_lo (-δ_t_max) := le_min (by linarith) (by linarith)
      rw [h0]; nlinarith [h1.1, h1.2, hmin]
    · nlinarith [h0.1, h0.2, h1.1, h1.2]
  nlinarith [hsq, hle, norm_nonneg v]

lemma sub25ChildAGlue_cCurve2D_subset_wide
    {v0_lo v0_s y1_lo v1_s y1_hi c₀ δ_t δ_t_max : ℝ}
    (hv0 : v0_lo ≤ v0_s) (hy1_lo : y1_lo ≤ v1_s) (hy1_hi : v1_s ≤ y1_hi) (hy1_neg : y1_hi ≤ 0)
    (hδ0 : 0 < δ_t) (hδle : δ_t ≤ δ_t_max) :
    r2bChildACCurve2D false v0_s v1_s c₀ δ_t ⊆
      sub25ChildAGlue_wideCCurveRegion v0_lo y1_lo y1_hi c₀ δ_t_max := by
  rintro v (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨hf, _⟩)
  · exact Or.inl (Or.inl ⟨⟨hv0.trans h0.1, h0.2⟩, ⟨h1.symm ▸ hy1_lo, h1.symm ▸ hy1_hi⟩⟩)
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1
    exact Or.inl (Or.inr ⟨h0,
      ⟨(min_le_min hy1_lo (by linarith : -δ_t_max ≤ -δ_t)).trans h1.1,
       h1.2.trans (max_le (hy1_hi.trans hy1_neg) (by linarith))⟩⟩)
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1
    exact Or.inr ⟨h0, ⟨by linarith, by linarith⟩⟩
  · exact absurd hf (by decide)

omit [SecondCountableTopology M] in
/-- Compact thickening upgrade directly from `sub25ChildAGlue_wideCCurveRegion` disjointness! -/
theorem sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (M_opp : SmoothCap4D b) {Z_body : Set M} (hZ_cl : IsClosed Z_body)
    {v0_lo v0_s y1_lo v1_s y1_hi δ_t δ_t_max r_near r_cor_hi : ℝ}
    (hv0_pos : 0 < v0_lo) (hv0_le : v0_lo ≤ v0_s)
    (hy1_lo_bd : -1 / 8 ≤ y1_lo) (hy1_lo : y1_lo ≤ v1_s) (hy1_hi : v1_s ≤ y1_hi) (hy1_neg : y1_hi ≤ 0)
    (hδ0 : 0 < δ_t) (hδlt : δ_t < δ_t_max) (hδ4 : δ_t_max ≤ 1 / 4)
    (hDisj : Disjoint
      (M_opp.disc.framing '' {p : StandardHandle |
        r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
        (p.2 : Euc 2) ∈ sub25ChildAGlue_wideCCurveRegion v0_lo y1_lo y1_hi (3 / 8) δ_t_max})
      Z_body) :
    ∃ δ_cor : ℝ, 0 < δ_cor ∧
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle |
          r_near < ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
          (p.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D false v0_s v1_s (3 / 8) δ_t)})
        Z_body := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let R := sub25ChildAGlue_wideCCurveRegion v0_lo y1_lo y1_hi (3 / 8) δ_t_max
  let K_dom : Set StandardHandle := {p : StandardHandle |
    r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧ (p.2 : Euc 2) ∈ R}
  have hKdom_cpt : IsCompact K_dom := by
    have hEq_K : K_dom = {u : ClosedD2 | r_near ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r_cor_hi} ×ˢ
        {w : ClosedD2 | (w : Euc 2) ∈ R} := by ext ⟨u, w⟩; simp [K_dom, and_assoc]
    rw [hEq_K]
    exact ((isClosed_le continuous_const continuous_subtype_val.norm).inter
      (isClosed_le continuous_subtype_val.norm continuous_const)).isCompact.prod
      (((sub25ChildAGlue_wideCCurveRegion_isCompact _ _ _ _ _).isClosed.preimage continuous_subtype_val).isCompact)
  have hU_open : IsOpen (M_opp.disc.framing ⁻¹' Z_bodyᶜ) :=
    hZ_cl.isOpen_compl.preimage M_opp.disc.framing.continuous
  have hK_U : K_dom ⊆ M_opp.disc.framing ⁻¹' Z_bodyᶜ := fun p hp hZ =>
    Set.disjoint_left.mp hDisj ⟨p, hp, rfl⟩ hZ
  obtain ⟨δ_cor, hδcor0, hδ_sub⟩ := hKdom_cpt.exists_thickening_subset_open hU_open hK_U
  refine ⟨δ_cor, hδcor0, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, ⟨hp_lo, hp_hi, hp_th⟩, rfl⟩ hZ
  rcases Metric.mem_thickening_iff.mp hp_th with ⟨v, hv_c, hdist⟩
  have hv_reg : v ∈ R :=
    sub25ChildAGlue_cCurve2D_subset_wide hv0_le hy1_lo hy1_hi hy1_neg hδ0 hδlt.le hv_c
  have hv1 : ‖v‖ ≤ 1 :=
    (sub25ChildAGlue_wideCCurveRegion_norm_le hv0_pos hy1_lo_bd hy1_neg (hδ0.trans hδlt) hδ4 v hv_reg).trans (by norm_num)
  have hmem : p ∈ M_opp.disc.framing ⁻¹' Z_bodyᶜ := by
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨(p.1, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩),
      ⟨hp_lo.le, hp_hi, hv_reg⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdist
  exact hmem hZ

#print axioms Poincare4DModern.Core.sub25ChildAGlue_outerCollar_disj_closed_of_bdy_disj
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_rNear_clear_inner_caseA
#print axioms Poincare4DModern.Core.sub25ChildAGlue_sameParent_branches_finite
#print axioms Poincare4DModern.Core.sub25ChildAGlue_G_core_outer_eq_Mcap_framing
#print axioms Poincare4DModern.Core.sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj

end Poincare4DModern.Core
