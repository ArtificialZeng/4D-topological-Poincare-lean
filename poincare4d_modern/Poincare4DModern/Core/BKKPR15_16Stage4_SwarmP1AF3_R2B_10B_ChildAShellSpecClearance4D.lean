import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_10A_CloseChildAPiece2_4D

/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_10B: Unconditional `R2BSub25ChildAShellSpec` Inner & 3-Leg `C`-Curve Corridor Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_10B_ChildAShellSpecClearance4D`)

Unconditionally discharges the global inner-collar (`hNear_clear_inner`) and `δ_t`-independent
3-leg `C`-curve corridor clearance obligations of `R2B_09A.R2BSub25ChildAShellSpec`:

1. **Section 1 — Unconditional `hNear_clear_inner` (`r2b_10b_exists_rNear_clear_inner`)**:
   Uses `R2B_08B` (`r2b_smoothCap_tube_disj_closed`, `r2b_MA1_inner58_clear_capBdy_and_neckSlab`,
   `r2b_MB1_inner58_clear_capBdy`) and compactness of `{‖p.1‖ = 1, ‖p.2‖ ≤ c_bound}` to produce
   `r_near ∈ [max r_lo (3/4), 1)` and `δ_in > 0` satisfying BOTH halves of `hNear_clear_inner`
   monotonely for all `r' ∈ [r_near, 1)`.
2. **Section 2 — Same-Parent Branch Finiteness & `δ_t`-Independent Compact `C`-Curve Region**:
   - `r2b_10b_sameParent_branches_finite`: only finitely many Stage-1 `.parallelTorus` branches `z`
     share the same `(l, !isB)` parent cap.
   - `r2b_10b_cCurveRegion`: compact 2D region containing `r2bChildACCurve2D isB v0_s v1_s c₀ δ_t`
     simultaneously for ALL `0 < δ_t ≤ δ_t_max`, bounded inside `closedBall 0 c_bound`.
3. **Section 3 — Global `C`-Curve Corridor Clearance Against ALL `G.C z` Cores, ALL `S1.T k`, and `Z_body`**:
   - `r2b_10b_exists_cCurve_corridor_clear_all_G_cores_and_stage1`: produces explicit
     `(r_near, c_bound, c₀, δ_t_max, δ_in)` satisfying ALL bounds of `R2BSub25ChildAShellSpec`
     (`hr_near_bounds`, `hc_bounds`, `hNear_clear_inner`, `v0_s < c₀`) such that for EVERY
     `r_cor_hi ∈ (r_near, 1)`, the compact 4D corridor `K_C` is 100% disjoint from EVERY
     `Set.range (G.C z).disc.core` (INCLUDING `z = y_opp`!), EVERY `(S1.T k).stage.toThickened.thickening`
     (hence EVERY `Set.range (extra05E_sub25_parBdry z).map`!), and EVERY `v5cStage1ExtObstacle S1 k₀`.
   - `r2b_10b_corridor_thickening_clear_body_of_region_disj`: upgrades `Disjoint K_C Z_body`
     (for closed `Z_body`) into `∃ δ_cor > 0` discharging `R2BSub25ChildAShellSpec.hEntry_and_corridor_clear_body`
     Part 3 uniformly for ALL `0 < δ_t < δ_t_max`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Unconditional `hNear_clear_inner` -/

section NearClearInner10B

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Compactness helper: if `Z : Set M` is closed and disjoint from `C.disc.framing '' {‖p.1‖ = 1, ‖p.2‖ ≤ c}`,
then there exists `r_cl ∈ [max r_lo (3/4), 1)` such that `C.disc.framing '' {r_cl ≤ ‖p.1‖, ‖p.2‖ ≤ c}`
is disjoint from `Z`. -/
lemma r2b_10b_outerCollar_disj_closed_of_bdy_disj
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
  have hKatt_U : K_att ⊆ C.disc.framing ⁻¹' Zᶜ := fun p hp hZ =>
    Set.disjoint_left.mp hBdy ⟨p, hp, rfl⟩ hZ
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
    rw [dist_eq_norm]
    have hsub : (p.1 : Euc 2) - ‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2) =
        (1 - ‖(p.1 : Euc 2)‖⁻¹) • (p.1 : Euc 2) := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hle1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hinv_ge : 1 ≤ ‖(p.1 : Euc 2)‖⁻¹ := (one_le_inv₀ hp_pos).mpr hle1
    rw [abs_of_nonpos (by linarith)]
    have hmul : (‖(p.1 : Euc 2)‖⁻¹ - 1) * ‖(p.1 : Euc 2)‖ = 1 - ‖(p.1 : Euc 2)‖ := by
      rw [sub_mul, inv_mul_cancel₀ hp_pos.ne', one_mul]
    rw [show -(1 - ‖(p.1 : Euc 2)‖⁻¹) * ‖(p.1 : Euc 2)‖ = 1 - ‖(p.1 : Euc 2)‖ by linarith [hmul]]
    have hge_del : 1 - δ / 2 ≤ ‖(p.1 : Euc 2)‖ := (le_max_right _ _).trans hp1
    linarith
  exact hp_mem hZ

/-- **Unconditional `hNear_clear_inner` (`r2b_10b_exists_rNear_clear_inner`)**:
For ANY `sep`, `(l_y, isB)`, `r_lo < 1`, and `c_bound : ℝ`, unconditionally constructs
`r_near ∈ [max r_lo (3/4), 1)` and `δ_in > 0` satisfying BOTH halves of
`R2BSub25ChildAShellSpec.hNear_clear_inner` (and hence for every `r' ∈ [r_near, 1)`). -/
theorem r2b_10b_exists_rNear_clear_inner
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l_y : Qv.Q.S.κ) (isB : Bool) {r_lo : ℝ} (hrlo_lt1 : r_lo < 1) (c_bound : ℝ) :
    let M_opp := r2bChildAMOppCap sep l_y isB
    ∃ (r_near δ_in : ℝ), max r_lo (3 / 4 : ℝ) ≤ r_near ∧ r_near < 1 ∧ 0 < δ_in ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint
          (M_opp.disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound})
          ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2})) ∧
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound})
        (M_opp.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in}) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let M_opp := r2bChildAMOppCap sep l_y isB
  let K58 : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 5 / 8}
  have hK58_cpt : IsCompact K58 := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have hBdy_cl : IsClosed (v0AllCapBdy Qv) := v0AllCapBdy_isClosed Qv
  have hMopp_core_bdy : Disjoint (M_opp.disc.core '' K58) (v0AllCapBdy Qv) := by
    cases isB
    · exact r2b_MB1_inner58_clear_capBdy sep l_y
    · exact (r2b_MA1_inner58_clear_capBdy_and_neckSlab sep l_y).mono_right subset_union_left
  obtain ⟨δ_in, hδin0, _, hMopp_in_bdy⟩ :=
    r2b_smoothCap_tube_disj_closed M_opp hK58_cpt hBdy_cl hMopp_core_bdy
  let Z_MB_in : Set M := ⋃ m : Qv.Q.S.κ, (sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}
  have hZMBin_cl : IsClosed Z_MB_in :=
    ((extra05E_sep_MB1_lf sep).subset fun m =>
      (Set.image_subset_range _ _).trans (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      fun m => ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
        (sep.M_B1 m).disc.core.continuous).isClosed
  let Z_self_in : Set M :=
    M_opp.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in}
  have hZself_cl : IsClosed Z_self_in :=
    (((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).isCompact.image
      M_opp.disc.framing.continuous).isClosed
  have hBdy_sub_all : M_opp.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound} ⊆
      v0AllCapBdy Qv := by
    rintro _ ⟨p, ⟨hp1, _⟩, rfl⟩
    let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
    rw [M_opp.disc.agrees_boundary pa]
    refine mem_iUnion.mpr ⟨l_y, ?_⟩
    cases isB
    · exact Or.inr ⟨pa, rfl⟩
    · exact Or.inl ⟨pa, rfl⟩
  have hBdy_disj : Disjoint
      (M_opp.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound})
      (Z_MB_in ∪ Z_self_in) := by
    refine Disjoint.union_right ?_ ?_
    · refine disjoint_iUnion_right.mpr fun m => ?_
      exact ((r2b_MB1_inner58_clear_capBdy sep m).mono
        (Set.image_mono (fun (w : ClosedD2) (hw : ‖(w : Euc 2)‖ ≤ 1 / 2) =>
          show ‖(w : Euc 2)‖ ≤ 5 / 8 by linarith))
        hBdy_sub_all).symm
    · exact (hMopp_in_bdy.mono
        (Set.image_mono (fun (q : StandardHandle) (hq : ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in) =>
          show ‖(q.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in from ⟨by linarith [hq.1], hq.2⟩))
        hBdy_sub_all).symm
  obtain ⟨r_near, hrn_ge, hrn_lt1, hrn_disj⟩ :=
    r2b_10b_outerCollar_disj_closed_of_bdy_disj M_opp (hZMBin_cl.union hZself_cl) hrlo_lt1 hBdy_disj
  refine ⟨r_near, δ_in, hrn_ge, hrn_lt1, hδin0, fun m => ?_, hrn_disj.mono_right subset_union_right⟩
  exact hrn_disj.mono_right ((Set.subset_iUnion
    (fun m' : Qv.Q.S.κ => (sep.M_B1 m').disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}) m).trans
    subset_union_left)

end NearClearInner10B

/-! ## Section 2: Same-Parent Branch Finiteness & `δ_t`-Independent Compact 3-Leg `C`-Curve Envelope -/

section CCurveEnvelope10B

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Only finitely many Stage-1 `.parallelTorus` branches `z` share a given target Clifford torus
label `l` and basis parity `!isB`. -/
theorem r2b_10b_sameParent_branches_finite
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
  -- Every `z` in this set has its base attaching point inside BOTH `S1.T z.1` AND `Set.range M_opp.disc.framing`!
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
      rcases z with ⟨k, ⟨j | j, h⟩⟩
      · have hB : isB = true := by simpa [Sum.isRight] using his
        have hC := (sep.hCpar_collar k j h extra05E_baseAttPt.1 hp_half).1
        have hl' : S1.parTorusLabel k (j.cast (sep.hG_eq k)) h = l := hl
        -- Directly evaluate `C_parA` at `extra05E_baseAttPt` in `sep.M_A1 l` via `sep.hMA1_collar`!
        let α := S1.parTorusAlpha k (j.cast (sep.hG_eq k)) h
        let ρ := S1.parTorusRho k (j.cast (sep.hG_eq k)) h
        let hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) h
        let sgn := S1.parTorusSgn k (j.cast (sep.hG_eq k)) h
        let sgnρ : ℝ := if sgn then -ρ else ρ
        let q0 : StandardHandle :=
          (⟨swarmPuncDiskDiffeo2D.toEquiv extra05E_baseAttPt.1.1.1, by
              rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
              exact mem_closedBall_zero_iff.mp extra05E_baseAttPt.1.1.2⟩,
           ⟨WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
              8 * α + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1], by
              rw [mem_closedBall_zero_iff]
              have hα : |8 * α| ≤ 1 / 2 := extra05E_abs_eight_le_half hb.1
              have hρ0 : 0 < ρ := hb.2.1
              have hρ : ρ ≤ 1 / 32 := hb.2.2
              have hw := mem_closedBall_zero_iff.mp extra05E_baseAttPt.1.2.2
              have hw0 : |(extra05E_baseAttPt.1.2 : Euc 2) 0| ≤ 1 :=
                (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (extra05E_baseAttPt.1.2 : Euc 2) (0 : Fin 2)).trans hw
              have hw1 : |(extra05E_baseAttPt.1.2 : Euc 2) 1| ≤ 1 :=
                (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (extra05E_baseAttPt.1.2 : Euc 2) (1 : Fin 2)).trans hw
              have h0 : |ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0| ≤ 1 / 32 := by
                rw [abs_mul, abs_of_pos hρ0]; nlinarith
              have hsgn : |sgnρ| = ρ := by
                dsimp only [sgnρ]; cases sgn <;> simp [abs_of_pos hρ0]
              have h1 : |8 * α + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1| ≤ 1 / 2 + 1 / 32 := by
                have h2 : |sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1| ≤ 1 / 32 := by
                  rw [abs_mul, hsgn]; nlinarith
                linarith [abs_add_le (8 * α) (sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1)]
              have hsq : ‖(WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
                  8 * α + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1] : Euc 2)‖ ^ 2 ≤ 1 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
                simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
                nlinarith [abs_nonneg (ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0),
                  abs_nonneg (8 * α + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1)]
              nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
                  8 * α + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1] : Euc 2)]⟩)
        have hq0_ge : (1 / 2 : ℝ) ≤ ‖(q0.1 : Euc 2)‖ := by
          change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv extra05E_baseAttPt.1.1.1‖
          rwa [norm_swarmPuncDiskDiffeo2D]
        refine ⟨q0, ?_⟩
        change (r2bChildAMOppCap sep l isB).disc.framing q0 = (sep.C_parA k j h).disc.framing extra05E_baseAttPt.1
        rw [hC, hl']
        subst hB
        exact sep.hMA1_collar l q0 hq0_ge
      · have hB : isB = false := by simpa [Sum.isRight] using his
        have hC := (sep.hCpar_collar k j h extra05E_baseAttPt.1 hp_half).2
        have hl' : S1.parTorusLabel k (j.cast (sep.hG_eq k)) h = l := hl
        let α := S1.parTorusAlpha k (j.cast (sep.hG_eq k)) h
        let ρ := S1.parTorusRho k (j.cast (sep.hG_eq k)) h
        let hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) h
        let sgn := S1.parTorusSgn k (j.cast (sep.hG_eq k)) h
        let sgnρ : ℝ := if sgn then -ρ else ρ
        let q0 : StandardHandle :=
          (⟨swarmPuncDiskDiffeo2D.toEquiv extra05E_baseAttPt.1.1.1, by
              rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
              exact mem_closedBall_zero_iff.mp extra05E_baseAttPt.1.1.2⟩,
           ⟨WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
              -(8 * α) + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1], by
              rw [mem_closedBall_zero_iff]
              have hα : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hb.1
              have hρ0 : 0 < ρ := hb.2.1
              have hρ : ρ ≤ 1 / 32 := hb.2.2
              have hw := mem_closedBall_zero_iff.mp extra05E_baseAttPt.1.2.2
              have hw0 : |(extra05E_baseAttPt.1.2 : Euc 2) 0| ≤ 1 :=
                (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (extra05E_baseAttPt.1.2 : Euc 2) (0 : Fin 2)).trans hw
              have hw1 : |(extra05E_baseAttPt.1.2 : Euc 2) 1| ≤ 1 :=
                (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (extra05E_baseAttPt.1.2 : Euc 2) (1 : Fin 2)).trans hw
              have h0 : |ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0| ≤ 1 / 32 := by
                rw [abs_mul, abs_of_pos hρ0]; nlinarith
              have hsgn : |sgnρ| = ρ := by
                dsimp only [sgnρ]; cases sgn <;> simp [abs_of_pos hρ0]
              have h1 : |-(8 * α) + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1| ≤ 1 / 2 + 1 / 32 := by
                have h2 : |sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1| ≤ 1 / 32 := by
                  rw [abs_mul, hsgn]; nlinarith
                linarith [abs_add_le (-(8 * α)) (sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1)]
              have hsq : ‖(WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
                  -(8 * α) + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1] : Euc 2)‖ ^ 2 ≤ 1 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
                simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
                nlinarith [abs_nonneg (ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0),
                  abs_nonneg (-(8 * α) + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1)]
              nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * (extra05E_baseAttPt.1.2 : Euc 2) 0,
                  -(8 * α) + sgnρ * (extra05E_baseAttPt.1.2 : Euc 2) 1] : Euc 2)]⟩)
        have hq0_ge : (1 / 2 : ℝ) ≤ ‖(q0.1 : Euc 2)‖ := by
          change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv extra05E_baseAttPt.1.1.1‖
          rwa [norm_swarmPuncDiskDiffeo2D]
        refine ⟨q0, ?_⟩
        change (r2bChildAMOppCap sep l isB).disc.framing q0 = (sep.C_parB k j h).disc.framing extra05E_baseAttPt.1
        rw [hC, hl']
        subst hB
        exact (sep.validMB1.hCollar l q0 hq0_ge).trans (outCaps.toF3S2.clean.capB_outer_eq l q0 hq0_ge).symm
  -- Each fiber over `k` is finite (subtype of `Fin g ⊕ Fin g`), so finite union over `hF_k` is finite!
  have hFiber : ∀ k : Qv.Q.S.κ,
      {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq | z.1 = k}.Finite := fun k => by
    let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
        S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} →
        SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun p => ⟨k, p⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
  refine (hF_k.biUnion fun k _ => hFiber k).subset ?_
  intro z hz
  exact mem_biUnion (hSub_k z hz.1 hz.2) rfl

/-- Single `δ_t`-independent compact 2D corridor region containing `r2bChildACCurve2D isB v0_s v1_s c₀ δ_t`
for EVERY `0 < δ_t ≤ δ_t_max`! -/
def r2b_10b_cCurveRegion (isB : Bool) (v0_s v1_s c₀ δ_t_max : ℝ) : Set (Euc 2) :=
  {v : Euc 2 |
    (v 0 ∈ Set.Icc v0_s c₀ ∧ v 1 = v1_s) ∨
    (v 0 = c₀ ∧ v 1 ∈ Set.Icc (min v1_s (-δ_t_max)) (max v1_s δ_t_max)) ∨
    (v 0 ∈ Set.Icc 0 c₀ ∧
      if isB then v 1 ∈ Set.Icc 0 δ_t_max else v 1 ∈ Set.Icc (-δ_t_max) 0)}

lemma r2b_10b_cCurve2D_subset_cCurveRegion (isB : Bool) (v0_s v1_s c₀ : ℝ)
    {δ_t δ_t_max : ℝ} (hδ0 : 0 < δ_t) (hδle : δ_t ≤ δ_t_max) (hc0 : 0 ≤ c₀) :
    r2bChildACCurve2D isB v0_s v1_s c₀ δ_t ⊆ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max := by
  intro v hv
  rcases hv with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨h2.1, ?_, ?_⟩)
    · cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at h2
        exact (min_le_min_left v1_s (by linarith)).trans h2.2.1
      · simp only [↓reduceIte] at h2
        exact (min_le_min_left v1_s (by linarith)).trans h2.2.1
    · cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at h2
        exact h2.2.2.trans (max_le_max_left v1_s (by linarith))
      · simp only [↓reduceIte] at h2
        exact h2.2.2.trans (max_le_max_left v1_s hδle)
  · refine Or.inr (Or.inr ⟨h3.1, ?_⟩)
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
      rw [h3.2]; exact ⟨by linarith, by linarith⟩
    · simp only [↓reduceIte] at h3 ⊢
      rw [h3.2]; exact ⟨hδ0.le, hδle⟩
  · refine Or.inr (Or.inr ⟨⟨by linarith [h4.2.1], by linarith [h4.2.1]⟩, ?_⟩)
    rw [h4.1]; simp only [↓reduceIte]
    exact ⟨h4.2.2.1, h4.2.2.2.trans hδle⟩

lemma r2b_10b_cCurveRegion_isCompact (isB : Bool) (v0_s v1_s c₀ δ_t_max : ℝ) :
    IsCompact (r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max) := by
  have hcl : IsClosed (r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max) := by
    have hp0 : Continuous (fun v : Euc 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hp1 : Continuous (fun v : Euc 2 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have h1 : IsClosed {v : Euc 2 | v 0 ∈ Set.Icc v0_s c₀ ∧ v 1 = v1_s} :=
      (isClosed_Icc.preimage hp0).inter (isClosed_eq hp1 continuous_const)
    have h2 : IsClosed {v : Euc 2 | v 0 = c₀ ∧ v 1 ∈ Set.Icc (min v1_s (-δ_t_max)) (max v1_s δ_t_max)} :=
      (isClosed_eq hp0 continuous_const).inter (isClosed_Icc.preimage hp1)
    have h3 : IsClosed {v : Euc 2 | v 0 ∈ Set.Icc 0 c₀ ∧
        if isB then v 1 ∈ Set.Icc 0 δ_t_max else v 1 ∈ Set.Icc (-δ_t_max) 0} := by
      cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (isClosed_Icc.preimage hp0).inter (isClosed_Icc.preimage hp1)
      · exact (isClosed_Icc.preimage hp0).inter (isClosed_Icc.preimage hp1)
    exact h1.union (h2.union h3)
  let R : ℝ := max (max |v0_s| |c₀|) (max |v1_s| |δ_t_max|) + 1
  have hSub : r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max ⊆ Metric.closedBall (0 : Euc 2) (2 * R) := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    have hR0 : 0 ≤ R := by
      have : 0 ≤ max (max |v0_s| |c₀|) (max |v1_s| |δ_t_max|) := le_trans (abs_nonneg v0_s) ((le_max_left _ _).trans (le_max_left _ _))
      linarith
    have h01 : |v 0| ≤ R ∧ |v 1| ≤ R := by
      have hv0_le : |v0_s| ≤ R := by
        dsimp only [R]
        linarith [(le_max_left |v0_s| |c₀|).trans (le_max_left (max |v0_s| |c₀|) (max |v1_s| |δ_t_max|))]
      have hc0_le : |c₀| ≤ R := by
        dsimp only [R]
        linarith [(le_max_right |v0_s| |c₀|).trans (le_max_left (max |v0_s| |c₀|) (max |v1_s| |δ_t_max|))]
      have hv1_le : |v1_s| ≤ R := by
        dsimp only [R]
        linarith [(le_max_left |v1_s| |δ_t_max|).trans (le_max_right (max |v0_s| |c₀|) (max |v1_s| |δ_t_max|))]
      have hdt_le : |δ_t_max| ≤ R := by
        dsimp only [R]
        linarith [(le_max_right |v1_s| |δ_t_max|).trans (le_max_right (max |v0_s| |c₀|) (max |v1_s| |δ_t_max|))]
      rcases hv with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨abs_le.mpr ⟨by linarith [(abs_le.mp hv0_le).1, h0.1], by linarith [(abs_le.mp hc0_le).2, h0.2]⟩,
          by rw [h1]; exact hv1_le⟩
      · refine ⟨by rw [h0]; exact hc0_le, abs_le.mpr ⟨?_, ?_⟩⟩
        · have : -R ≤ min v1_s (-δ_t_max) := le_min (abs_le.mp hv1_le).1 (by linarith [(abs_le.mp hdt_le).2])
          linarith [h1.1]
        · have : max v1_s δ_t_max ≤ R := max_le (abs_le.mp hv1_le).2 (abs_le.mp hdt_le).2
          linarith [h1.2]
      · refine ⟨abs_le.mpr ⟨by linarith [h0.1], by linarith [(abs_le.mp hc0_le).2, h0.2]⟩, ?_⟩
        cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hdt_le).2, h1.1], by linarith [h1.2]⟩
        · simp only [↓reduceIte] at h1
          exact abs_le.mpr ⟨by linarith [h1.1], by linarith [(abs_le.mp hdt_le).2, h1.2]⟩
    have hsq : ‖v‖ ^ 2 ≤ (2 * R) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), h01.1, h01.2]
    nlinarith [norm_nonneg v]
  exact (isCompact_closedBall (0 : Euc 2) (2 * R)).of_isClosed_subset hcl hSub

lemma r2b_10b_cCurveRegion_norm_le (isB : Bool) {v0_s v1_s c₀ δ_t_max c_bound : ℝ}
    (hv0_pos : 0 < v0_s) (hv0_le : v0_s ≤ c₀) (hδ_pos : 0 < δ_t_max) (hcb0 : 0 ≤ c_bound)
    (hSq : c₀ ^ 2 + (max |v1_s| δ_t_max) ^ 2 ≤ c_bound ^ 2)
    {v : Euc 2} (hv : v ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max) :
    ‖v‖ ≤ c_bound := by
  have h0 : |v 0| ≤ c₀ := by
    rcases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
    · rw [h, abs_of_nonneg (by linarith)]
    · exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have h1 : |v 1| ≤ max |v1_s| δ_t_max := by
    rcases hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]; exact le_max_left _ _
    · refine abs_le.mpr ⟨?_, ?_⟩
      · have hL : -(max |v1_s| δ_t_max) ≤ min v1_s (-δ_t_max) :=
          le_min (by linarith [(abs_le.mp (le_max_left |v1_s| δ_t_max)).1]) (by linarith [le_max_right |v1_s| δ_t_max])
        linarith [h.1]
      · have hR : max v1_s δ_t_max ≤ max |v1_s| δ_t_max :=
          max_le (le_trans (le_abs_self v1_s) (le_max_left _ _)) (le_max_right _ _)
        linarith [h.2]
    · cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact (abs_le.mpr ⟨h.1, by linarith [h.2]⟩).trans (le_max_right _ _)
      · simp only [↓reduceIte] at h
        exact (abs_le.mpr ⟨by linarith [h.1], h.2⟩).trans (le_max_right _ _)
  have hsq : ‖v‖ ^ 2 ≤ c_bound ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), h0, h1, hSq]
  nlinarith [norm_nonneg v]

end CCurveEnvelope10B

/-! ## Section 3: Global `C`-Curve Corridor Clearance Against ALL `G.C z` Cores, Stage-1, and `Z_body` -/

section GlobalCorridorClearance10B

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma r2b_10b_parSubCap_core_eq_framing
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (sgn : Bool) {o ρ : ℝ}
    (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (pw q : StandardHandle)
    (hpw2 : (pw.2 : Euc 2) = 0)
    (hq1 : (q.1 : Euc 2) = swarmPuncDiskDiffeo2D.toEquiv pw.1.1)
    (hq2 : (q.2 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), o]) :
    (C.swarmParSubCap sgn ho hρ0 hρ).disc.framing pw = C.disc.framing q := by
  change C.disc.framing _ = C.disc.framing q
  congr 1; apply Prod.ext
  · exact Subtype.ext hq1.symm
  · apply Subtype.ext; rw [hq2]; ext i; fin_cases i <;> simp [hpw2]

private lemma r2b_10b_G_core_outer_eq_Mcap_framing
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
    change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv w.1‖
    rwa [norm_swarmPuncDiskDiffeo2D]
  refine ⟨q, rfl, rfl, hqge, ?_⟩
  let pw : StandardHandle := (w, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hGcol := r2b_C_opp_collar_eq_Mcap_parSubCap sep G z pw hw_rcol hw_half
  change (G.C z).disc.framing pw = _
  rw [hGcol]
  rcases Bool.eq_false_or_eq_true z.2.1.isRight with hzr | hzr
  · simp only [hzr, ↓reduceIte]
    exact r2b_10b_parSubCap_core_eq_framing
      (sep.M_B1 (S1.parTorusLabel z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2))
      (S1.parTorusSgn z.1 j' z.2.2) (extra05E_abs_neg_eight_le_half hb_z.1) hb_z.2.1 hb_z.2.2
      pw q rfl rfl (by simp [q, o_z, hzr, α_z, j'])
  · simp only [hzr, Bool.false_eq_true, ↓reduceIte]
    exact r2b_10b_parSubCap_core_eq_framing
      (sep.M_A1 (S1.parTorusLabel z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2))
      (S1.parTorusSgn z.1 j' z.2.2) (extra05E_abs_eight_le_half hb_z.1) hb_z.2.1 hb_z.2.2
      pw q rfl rfl (by simp [q, o_z, hzr, α_z, j'])

set_option maxHeartbeats 600000 in
/-- **Master `R2BSub25ChildAShellSpec` Corridor Clearance Theorem
(`r2b_10b_exists_cCurve_corridor_clear_all_G_cores_and_stage1`)**:
Unconditionally chooses `(r_near, c_bound, c₀, δ_t_max, δ_in)` satisfying ALL bounds of
`R2BSub25ChildAShellSpec` (`hr_near_bounds`, `hc_bounds`, `hNear_clear_inner`, `v0_s < c₀`) such that
for EVERY `r_cor_hi ∈ (r_near, 1)`, the compact 4D `δ_t`-independent corridor
`K_C := M_opp '' {r_near ≤ ‖p.1‖ ≤ r_cor_hi ∧ p.2 ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max}`
is **100% disjoint** from:
1. EVERY `(G.C z).disc.core` (for ALL `z`, INCLUDING `z = y_opp`!),
2. EVERY `(S1.T k).stage.toThickened.thickening` (hence EVERY `Set.range (extra05E_sub25_parBdry z).map`!),
3. EVERY `SwarmV5Close.v5cStage1ExtObstacle S1 k₀`! -/
theorem r2b_10b_exists_cCurve_corridor_clear_all_G_cores_and_stage1
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {τ_star s_star : ℝ} (hτ0 : 0 < τ_star) (hτ_le : τ_star ≤ 1 / 32) (hs_le : |s_star| ≤ 1 / 64) :
    let y_opp := s2bOppBranch y
    let t_y := s2bParBranchTorusIdx y
    let l_y := r2bChildATargetLabel sep y
    let isB := y.2.1.isRight
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
    let v0_s : ℝ := ρ_y * (8 * τ_star)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s_star)
    let M_opp := r2bChildAMOppCap sep l_y isB
    ∃ (r_near c_bound c₀ δ_t_max δ_in : ℝ),
      (max (G.r_col y_opp) (3 / 4 : ℝ) ≤ r_near ∧ r_near < 1) ∧
      (0 < c₀ ∧ c₀ < c_bound ∧
        c_bound ≤ (if isB then outCaps.toF3S2.deltaInjA l_y else 3 / 4) ∧
        0 < δ_t_max ∧ δ_t_max ≤ 1 / 4 ∧ v0_s < c₀) ∧
      (0 < δ_in ∧
        (∀ m : Qv.Q.S.κ,
          Disjoint
            (M_opp.disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound})
            ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2})) ∧
        Disjoint
          (M_opp.disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound})
          (M_opp.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in})) ∧
      (∀ v ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max, ‖v‖ ≤ c_bound) ∧
      (∀ r_cor_hi : ℝ, r_near < r_cor_hi → r_cor_hi < 1 →
        let K_C : Set M := M_opp.disc.framing '' {p : StandardHandle |
          r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
          (p.2 : Euc 2) ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max}
        IsCompact K_C ∧
        (∀ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Disjoint K_C (Set.range (G.C z).disc.core)) ∧
        (∀ k : Qv.Q.S.κ, Disjoint K_C (S1.T k).stage.toThickened.thickening) ∧
        (∀ k₀ : Qv.Q.S.κ, Disjoint K_C (SwarmV5Close.v5cStage1ExtObstacle S1 k₀))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let y_opp := s2bOppBranch y
  let t_y := s2bParBranchTorusIdx y
  let l_y := r2bChildATargetLabel sep y
  let isB := y.2.1.isRight
  let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
  let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
  let v0_s : ℝ := ρ_y * (8 * τ_star)
  let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s_star)
  let M_opp := r2bChildAMOppCap sep l_y isB
  have hS1_ty := hS1_clear.1 t_y
  have hαy0 : 0 < α_y := hS1_ty.1
  have hαy200 : α_y ≤ 1 / 200 := hS1_ty.2.1
  have hρy8 : ρ_y ≤ α_y / 8 := hS1_ty.2.2.1
  have hρy0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
  have h8αy_eps : |8 * α_y| < ε ⟨l_y, extra05_capAIdx Qv l_y⟩ := hS1_ty.2.2.2.1
  have hv0_pos : 0 < v0_s := mul_pos hρy0 (by linarith)
  have hv0_le_ρ4 : v0_s ≤ ρ_y / 4 := by dsimp only [v0_s]; nlinarith
  have hv1_abs : |v1_s| ≤ 8 * α_y + ρ_y / 8 := by
    have h1 := abs_add_le o_y ((if sgn_y then -ρ_y else ρ_y) * (8 * s_star))
    have hoy : |o_y| = 8 * α_y := by
      dsimp only [o_y]; cases isB <;> simp [abs_of_pos hαy0]
    have hsgn : |if sgn_y then -ρ_y else ρ_y| = ρ_y := by cases sgn_y <;> simp [abs_of_pos hρy0]
    rw [hoy, abs_mul, hsgn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
    nlinarith
  -- Step 1: Finite set `F_same` of branches sharing `(l_y, !isB)` → uniform positive lower bound on `7 * α_z`!
  let F_same : Set (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    {z | r2bChildATargetLabel sep z = l_y ∧ z.2.1.isRight = !isB}
  have hFsame_fin : F_same.Finite := r2b_10b_sameParent_branches_finite S1 sep l_y isB
  have hα_lb : ∃ δ_α : ℝ, 0 < δ_α ∧ δ_α ≤ 1 / 4 ∧
      ∀ z ∈ F_same, δ_α < 8 * S1.parTorusAlpha z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2 := by
    let S_vals : Finset ℝ := hFsame_fin.toFinset.image
      (fun z => 4 * S1.parTorusAlpha z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2)
    by_cases hne : S_vals.Nonempty
    · refine ⟨min (1 / 4) (S_vals.min' hne), lt_min (by norm_num) ?_, min_le_left _ _, fun z hz => ?_⟩
      · rcases Finset.mem_image.mp (Finset.min'_mem S_vals hne) with ⟨z₀, _, hz₀⟩
        rw [← hz₀]
        have hpos := (hS1_clear.1 ⟨z₀.1, (Sum.elim id id z₀.2.1).cast (sep.hG_eq z₀.1), z₀.2.2⟩).1
        linarith
      · have hmem : 4 * S1.parTorusAlpha z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2 ∈ S_vals :=
          Finset.mem_image.mpr ⟨z, hFsame_fin.mem_toFinset.mpr hz, rfl⟩
        have hle : S_vals.min' hne ≤ 4 * S1.parTorusAlpha z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2 :=
          Finset.min'_le _ _ hmem
        have hpos := (hS1_clear.1 ⟨z.1, (Sum.elim id id z.2.1).cast (sep.hG_eq z.1), z.2.2⟩).1
        linarith [min_le_right (1 / 4) (S_vals.min' hne)]
    · exact ⟨1 / 4, by norm_num, le_rfl, fun z hz =>
        (hne ⟨_, Finset.mem_image.mpr ⟨z, hFsame_fin.mem_toFinset.mpr hz, rfl⟩⟩).elim⟩
  obtain ⟨δ_α, hδα0, hδα4, hδα_lt⟩ := hα_lb
  -- Step 2: Choose `(c_bound, c₀, δ_t_max)` with explicit `c₀² + (max |v1_s| δ_t_max)² ≤ c_bound²`!
  let c_bound : ℝ := if isB then outCaps.toF3S2.deltaInjA l_y else 3 / 4
  let c₀ : ℝ := (1 / 2 : ℝ) * c_bound
  let δ_t_max : ℝ := min δ_α ((1 / 2 : ℝ) * c_bound)
  have hcb_pos : 0 < c_bound := by
    dsimp only [c_bound]; cases isB <;> simp [outCaps.toF3S2.deltaInjA_pos l_y]
  have hcb_le1 : c_bound ≤ 1 := by
    dsimp only [c_bound]; cases isB
    · norm_num
    · exact (outCaps.toF3S2.deltaInjA_le l_y).trans (by norm_num)
  have hc0_pos : 0 < c₀ := by dsimp only [c₀]; linarith
  have hc0_lt : c₀ < c_bound := by dsimp only [c₀]; linarith
  have hδtmax0 : 0 < δ_t_max := lt_min hδα0 (by linarith)
  have hδtmax4 : δ_t_max ≤ 1 / 4 := (min_le_left _ _).trans hδα4
  have hv0_lt_c0 : v0_s < c₀ := by
    dsimp only [c₀, c_bound]
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]
      have h8α : 8 * α_y < outCaps.toF3S2.deltaInjA l_y / 2 :=
        (abs_of_pos (by linarith : 0 < 8 * α_y) ▸ h8αy_eps).trans_le (hεA l_y)
      linarith
  have hNormSq : c₀ ^ 2 + (max |v1_s| δ_t_max) ^ 2 ≤ c_bound ^ 2 := by
    have hv1_lt : |v1_s| ≤ (3 / 4 : ℝ) * c_bound := by
      dsimp only [c_bound]
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [↓reduceIte]
        have h8α : 8 * α_y < outCaps.toF3S2.deltaInjA l_y / 2 :=
          (abs_of_pos (by linarith : 0 < 8 * α_y) ▸ h8αy_eps).trans_le (hεA l_y)
        linarith
    have hdt_le : δ_t_max ≤ (3 / 4 : ℝ) * c_bound :=
      (min_le_right _ _).trans (by linarith)
    have hmax : max |v1_s| δ_t_max ≤ (3 / 4 : ℝ) * c_bound := max_le hv1_lt hdt_le
    have hmax0 : 0 ≤ max |v1_s| δ_t_max := le_trans (abs_nonneg v1_s) (le_max_left _ _)
    dsimp only [c₀]
    nlinarith
  -- Step 3: Build closed obstacle `Z_cores_away` covering ALL foreign/opposite cores AND inner parts of `F_same`!
  let Z_part (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Set M :=
    if z ∈ F_same then
      (G.C z).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ G.r_col z}
    else
      Set.range (G.C z).disc.core
  have hZpart_cpt (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : IsCompact (Z_part z) := by
    dsimp only [Z_part]; split_ifs
    · exact (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image (G.C z).disc.core.continuous
    · exact isCompact_range (G.C z).disc.core.continuous
  have hZpart_sub (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Z_part z ⊆ Set.range (G.C z).disc.framing := by
    dsimp only [Z_part]; split_ifs
    · exact (Set.image_subset_range _ _).trans (G.C z).disc.range_core_subset
    · exact (G.C z).disc.range_core_subset
  let Z_cores_away : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Z_part z
  have hZca_cl : IsClosed Z_cores_away :=
    (G.lf.subset hZpart_sub).isClosed_iUnion fun z => (hZpart_cpt z).isClosed
  -- `Z_cores_away` is 100% disjoint from `M_opp '' {‖p.1‖ = 1, ‖p.2‖ ≤ c_bound}`!
  have hZca_disj_bdy : Disjoint
      (M_opp.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound})
      Z_cores_away := by
    have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp1, _⟩, rfl⟩ hmem
    rcases mem_iUnion.mp hmem with ⟨z, hz⟩
    have hMopp_bdy : M_opp.disc.framing p ∈ v0AllCapBdy Qv := by
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      rw [M_opp.disc.agrees_boundary pa]
      refine mem_iUnion.mpr ⟨l_y, ?_⟩
      cases isB
      · exact Or.inr ⟨pa, rfl⟩
      · exact Or.inl ⟨pa, rfl⟩
    have hMopp_Zopen : M_opp.disc.framing p ∈ extra05E_sub25_Zopen Qv S1 :=
      Or.inl (Or.inr (Or.inl (Or.inr hMopp_bdy)))
    dsimp only [Z_part] at hz
    split_ifs at hz with hzs
    · rcases hz with ⟨w, hw, hEq⟩
      have hw_open : (w : Euc 2) ∈ OpenD2 :=
        mem_ball_zero_iff.mpr (lt_of_le_of_lt hw (G.hr_col z).2)
      exact G.open_disj z w hw_open (hEq ▸ hMopp_Zopen)
    · rcases hz with ⟨w, hEq⟩
      by_cases hw_open : (w : Euc 2) ∈ OpenD2
      · exact G.open_disj z w hw_open (hEq ▸ hMopp_Zopen)
      · have hw1 : ‖(w : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt fun h => hw_open (mem_ball_zero_iff.mpr h))
        -- Identify `(G.C z).disc.core w` inside `sep.M_A1/M_B1 l_z` via `r2b_10b_G_core_outer_eq_Mcap_framing`!
        let l_z := r2bChildATargetLabel sep z
        obtain ⟨q, _, _, hqge, hGq⟩ :=
          r2b_10b_G_core_outer_eq_Mcap_framing sep G z w ((G.hr_col z).2.le.trans hw1.ge) (by linarith)
        have hMopp_clean : M_opp.disc.framing p =
            if isB then (outCaps.toF3S2.clean.capA l_y).disc.framing p
            else (outCaps.toF3S2.clean.capB l_y).disc.framing p := by
          have hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by linarith
          have h_eq : ∀ b : Bool, (r2bChildAMOppCap sep l_y b).disc.framing p =
              if b then (outCaps.toF3S2.clean.capA l_y).disc.framing p
              else (outCaps.toF3S2.clean.capB l_y).disc.framing p := by
            intro b; cases b
            · exact (sep.validMB1.hCollar l_y p hp_half).trans (outCaps.toF3S2.clean.capB_outer_eq l_y p hp_half).symm
            · exact sep.hMA1_collar l_y p hp_half
          exact h_eq isB
        -- Split by `l_z = l_y` vs `l_z ≠ l_y`!
        by_cases hll : l_z = l_y
        · -- Since `z ∉ F_same` and `l_z = l_y`, `z` has the OPPOSITE basis (`z.2.1.isRight = isB`)!
          have hpar_eq : z.2.1.isRight = isB := by
            by_contra hne
            apply hzs
            refine ⟨hll, ?_⟩
            cases his1 : z.2.1.isRight <;> cases his2 : isB <;> simp_all
          rcases Bool.eq_false_or_eq_true isB with hisB | hisB
          · have hzr : z.2.1.isRight = true := hpar_eq.trans hisB
            have hInB : (G.C z).disc.core w ∈ Set.range (outCaps.toF3S2.clean.capB l_y).disc.framing := by
              rw [hGq]; simp only [hzr, ↓reduceIte]
              change (sep.M_B1 l_z).disc.framing q ∈ _
              rw [hll, sep.validMB1.hCollar l_y q hqge, ← outCaps.toF3S2.clean.capB_outer_eq l_y q hqge]
              exact ⟨q, rfl⟩
            have hMopp_A : M_opp.disc.framing p = (outCaps.toF3S2.clean.capA l_y).disc.framing p := by
              simpa [hisB] using hMopp_clean
            rw [hEq, hMopp_A] at hInB
            exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l_y)
              ⟨p, show (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ by linarith, rfl⟩ hInB
          · have hzr : z.2.1.isRight = false := hpar_eq.trans hisB
            have hInA : (G.C z).disc.core w ∈
                (outCaps.toF3S2.clean.capA l_y).disc.framing '' {q' : StandardHandle | 1 / 2 ≤ ‖(q'.1 : Euc 2)‖} := by
              rw [hGq]; simp only [hzr, Bool.false_eq_true, ↓reduceIte]
              change (sep.M_A1 l_z).disc.framing q ∈ _
              rw [hll, sep.hMA1_collar l_y q hqge]
              exact ⟨q, hqge, rfl⟩
            have hMopp_B : M_opp.disc.framing p = (outCaps.toF3S2.clean.capB l_y).disc.framing p := by
              simpa [hisB] using hMopp_clean
            rw [hEq, hMopp_B] at hInA
            exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l_y)
              hInA ⟨p, rfl⟩
        · -- Foreign Clifford torus `l_z ≠ l_y`: `imgBall l_z` vs `imgBall l_y`!
          have hInY : M_opp.disc.framing p ∈ (Qv.Q.cornerChart l_y).chart.imgBall := by
            rw [hMopp_clean]
            rcases Bool.eq_false_or_eq_true isB with hisB | hisB
            · simp only [hisB, ↓reduceIte]
              exact outCaps.toF3S2.capA_outer_mem_imgBall l_y p (by linarith)
            · simp only [hisB, Bool.false_eq_true, ↓reduceIte]
              rw [outCaps.toF3S2.clean.capB_outer_eq l_y p (by linarith)]
              exact (Qv.Q.cornerChart l_y).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l_y).scale_four.le
                ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩), rfl⟩
          have hInZ : (G.C z).disc.core w ∈ (Qv.Q.cornerChart l_z).chart.imgBall := by
            rw [hGq]
            rcases Bool.eq_false_or_eq_true z.2.1.isRight with hzr | hzr
            · simp only [hzr, ↓reduceIte]
              rw [sep.validMB1.hCollar l_z q hqge]
              exact (Qv.Q.cornerChart l_z).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l_z).scale_four.le
                ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩), rfl⟩
            · simp only [hzr, Bool.false_eq_true, ↓reduceIte]
              rw [sep.hMA1_collar l_z q hqge]
              exact outCaps.toF3S2.capA_outer_mem_imgBall l_z q hqge
          exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hll)
            (hEq ▸ hInZ) hInY
  -- Step 4: Combine `r_near` from `r2b_10b_exists_rNear_clear_inner` and `r2b_10b_outerCollar_disj_closed_of_bdy_disj`!
  obtain ⟨r_in, δ_in, hrin_ge, hrin_lt1, hδin0, hrin_MB1, hrin_self⟩ :=
    r2b_10b_exists_rNear_clear_inner Qv hLift sep l_y isB (G.hr_col y_opp).2 c_bound
  obtain ⟨r_ca, hrca_ge, hrca_lt1, hrca_disj⟩ :=
    r2b_10b_outerCollar_disj_closed_of_bdy_disj M_opp hZca_cl (G.hr_col y_opp).2 hZca_disj_bdy
  let r_near : ℝ := max r_in r_ca
  have hrn_ge : max (G.r_col y_opp) (3 / 4 : ℝ) ≤ r_near := hrin_ge.trans (le_max_left _ _)
  have hrn_lt1 : r_near < 1 := max_lt hrin_lt1 hrca_lt1
  have hrn_34 : (3 / 4 : ℝ) ≤ r_near := (le_max_right _ _).trans hrn_ge
  refine ⟨r_near, c_bound, c₀, δ_t_max, δ_in, ⟨hrn_ge, hrn_lt1⟩,
    ⟨hc0_pos, hc0_lt, le_rfl, hδtmax0, hδtmax4, hv0_lt_c0⟩,
    ⟨hδin0,
      fun m => (hrin_MB1 m).mono_left (Set.image_mono (fun (p : StandardHandle)
        (hp : r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound) =>
        show r_in ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound from ⟨(le_max_left _ _).trans hp.1, hp.2⟩)),
      hrin_self.mono_left (Set.image_mono (fun (p : StandardHandle)
        (hp : r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound) =>
        show r_in ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound from ⟨(le_max_left _ _).trans hp.1, hp.2⟩))⟩,
    fun v hv => r2b_10b_cCurveRegion_norm_le isB hv0_pos hv0_lt_c0.le hδtmax0 hcb_pos.le hNormSq hv,
    fun r_cor_hi hrc_lo hrc_lt1 => ?_⟩
  let dom : Set StandardHandle := {p : StandardHandle |
    r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
    (p.2 : Euc 2) ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max}
  have hdom_cpt : IsCompact dom := by
    have h1 : IsCompact {u : ClosedD2 | r_near ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r_cor_hi} :=
      ((isClosed_le continuous_const continuous_subtype_val.norm).inter
        (isClosed_le continuous_subtype_val.norm continuous_const)).isCompact
    have h2 : IsCompact {w : ClosedD2 | (w : Euc 2) ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max} :=
      ((r2b_10b_cCurveRegion_isCompact isB v0_s v1_s c₀ δ_t_max).isClosed.preimage
        continuous_subtype_val).isCompact
    have hEq_dom : dom = {u : ClosedD2 | r_near ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r_cor_hi} ×ˢ
        {w : ClosedD2 | (w : Euc 2) ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max} := by
      ext ⟨u, w⟩; simp [dom, and_assoc]
    rw [hEq_dom]
    exact h1.prod h2
  have hKC_cpt : IsCompact (M_opp.disc.framing '' dom) := hdom_cpt.image M_opp.disc.framing.continuous
  refine ⟨hKC_cpt, fun z => ?_, fun k => ?_, fun k₀ => ?_⟩
  · -- Disjointness from EVERY `Set.range (G.C z).disc.core` (INCLUDING `z = y_opp`)!
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp_lo, _, hp_reg⟩, rfl⟩ ⟨w, hwEq⟩
    have hp_cb : ‖(p.2 : Euc 2)‖ ≤ c_bound :=
      r2b_10b_cCurveRegion_norm_le isB hv0_pos hv0_lt_c0.le hδtmax0 hcb_pos.le hNormSq hp_reg
    have hp_not_ca : M_opp.disc.framing p ∉ Z_cores_away :=
      Set.disjoint_left.mp hrca_disj ⟨p, ⟨(le_max_right _ _).trans hp_lo, hp_cb⟩, rfl⟩
    by_cases hzs : z ∈ F_same
    · by_cases hw_le : ‖(w : Euc 2)‖ ≤ G.r_col z
      · refine hp_not_ca (mem_iUnion.mpr ⟨z, ?_⟩)
        dsimp only [Z_part]; simp only [hzs, ↓reduceIte]; exact ⟨w, hw_le, hwEq⟩
      · push Not at hw_le
        have hlz : r2bChildATargetLabel sep z = l_y := hzs.1
        have hisz : z.2.1.isRight = !isB := hzs.2
        let j' := (Sum.elim id id z.2.1).cast (sep.hG_eq z.1)
        let α_z := S1.parTorusAlpha z.1 j' z.2.2
        let o_z : ℝ := if isB then 8 * α_z else -(8 * α_z)
        have hoz_eq : (if z.2.1.isRight then -(8 * α_z) else 8 * α_z) = o_z := by
          dsimp only [o_z]; rw [hisz]; cases isB <;> rfl
        have hS1_z := hS1_clear.1 ⟨z.1, j', z.2.2⟩
        have hoz_le : |o_z| ≤ c_bound := by
          dsimp only [o_z, c_bound]
          cases isB
          · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
            rw [abs_of_pos (by linarith [hS1_z.1])]; linarith [hS1_z.2.1]
          · simp only [↓reduceIte]
            have h8z : |8 * α_z| < ε ⟨l_y, extra05_capAIdx Qv l_y⟩ := hlz ▸ hS1_z.2.2.2.1
            exact h8z.le.trans ((hεA l_y).trans (by linarith [outCaps.toF3S2.deltaInjA_pos l_y]))
        obtain ⟨qz, _, hqz2, hqz_ge, hGq⟩ :=
          r2b_10b_G_core_outer_eq_Mcap_framing sep G z w hw_le.le ((G.hr_col z).1.trans hw_le.le)
        have hqz2' : (qz.2 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), o_z] := hqz2.trans (by rw [hoz_eq])
        have hG_eq_Mopp : (G.C z).disc.core w = M_opp.disc.framing qz := by
          rw [hGq]
          have hMopp_true : ∀ {b : Bool}, b = true →
              (r2bChildAMOppCap sep l_y b).disc.framing qz = (sep.M_A1 l_y).disc.framing qz := by
            intro b hb; subst hb; rfl
          have hMopp_false : ∀ {b : Bool}, b = false →
              (r2bChildAMOppCap sep l_y b).disc.framing qz = (sep.M_B1 l_y).disc.framing qz := by
            intro b hb; subst hb; rfl
          rcases Bool.eq_false_or_eq_true isB with hisB | hisB
          · have hz_f : z.2.1.isRight = false := by simpa [hisB] using hisz
            simp only [hz_f, Bool.false_eq_true, ↓reduceIte]
            rw [hMopp_true hisB, hlz]
          · have hz_t : z.2.1.isRight = true := by simpa [hisB] using hisz
            simp only [hz_t, ↓reduceIte]
            rw [hMopp_false hisB, hlz]
        have hqz_w : ‖(qz.2 : Euc 2)‖ ≤ c_bound := by
          have hsq : ‖(qz.2 : Euc 2)‖ ^ 2 = |o_z| ^ 2 := by
            rw [hqz2', EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
          nlinarith [norm_nonneg (qz.2 : Euc 2), abs_nonneg o_z]
        have hpq : qz = p := r2b_10a_Mopp_outer_inj sep l_y isB hqz_ge (by linarith)
          (fun his => by simpa [c_bound, his] using hqz_w)
          (fun his => by simpa [c_bound, his] using hp_cb)
          (hG_eq_Mopp.symm.trans hwEq)
        have hv0_eq : (p.2 : Euc 2) 0 = 0 := by
          have := congrArg (fun q : StandardHandle => (q.2 : Euc 2) 0) hpq.symm
          rw [this, hqz2']; simp
        have hv1_eq : (p.2 : Euc 2) 1 = o_z := by
          have := congrArg (fun q : StandardHandle => (q.2 : Euc 2) 1) hpq.symm
          rw [this, hqz2']; simp
        have h8z_gt : δ_t_max < 8 * α_z := (min_le_left _ _).trans_lt (hδα_lt z hzs)
        rcases hp_reg with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩
        · linarith [h0.1]
        · linarith
        · rcases Bool.eq_false_or_eq_true isB with hisB | hisB
          · have hisB' : y.2.1.isRight = true := hisB
            have h1' : (p.2 : Euc 2) 1 ∈ Set.Icc 0 δ_t_max := by
              simpa [hisB'] using h1
            have : o_z = 8 * α_z := by simp [o_z, hisB]
            linarith [h1'.2, hv1_eq]
          · have hisB' : y.2.1.isRight = false := hisB
            have h1' : (p.2 : Euc 2) 1 ∈ Set.Icc (-δ_t_max) 0 := by
              simpa [hisB'] using h1
            have : o_z = -(8 * α_z) := by simp [o_z, hisB]
            linarith [h1'.1, hv1_eq]
    · refine hp_not_ca (mem_iUnion.mpr ⟨z, ?_⟩)
      dsimp only [Z_part]; simp only [hzs, ↓reduceIte]; exact ⟨w, hwEq⟩
  · -- Disjointness from EVERY `(S1.T k).stage.toThickened.thickening`!
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp_lo, hp_hi, _⟩, rfl⟩ hm
    exact (r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hS1_clear sep l_y isB p
      (by linarith) (mem_ball_zero_iff.mpr (lt_of_le_of_lt hp_hi hrc_lt1))).1 k hm
  · -- Disjointness from EVERY `v5cStage1ExtObstacle S1 k₀`!
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp_lo, hp_hi, _⟩, rfl⟩ hm
    exact (r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hS1_clear sep l_y isB p
      (by linarith) (mem_ball_zero_iff.mpr (lt_of_le_of_lt hp_hi hrc_lt1))).2 k₀ hm

omit [SecondCountableTopology M] in
/-- **Compact Thickening Upgrade (`r2b_10b_corridor_thickening_clear_body_of_region_disj`)**:
Whenever a closed set `Z_body : Set M` is disjoint from the single `δ_t`-independent compact 4D
corridor `M_opp '' {r_near ≤ ‖p.1‖ ≤ r_cor_hi ∧ p.2 ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max}`,
there exists a SINGLE `δ_cor > 0` such that the `δ_cor`-thickening of `r2bChildACCurve2D isB v0_s v1_s c₀ δ_t`
clears `Z_body` on `{r_near < ‖p.1‖ ≤ r_cor_hi}` for EVERY `0 < δ_t < δ_t_max`! -/
theorem r2b_10b_corridor_thickening_clear_body_of_region_disj
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (M_opp : SmoothCap4D b) {Z_body : Set M} (hZ_cl : IsClosed Z_body)
    (isB : Bool) {v0_s v1_s c₀ δ_t_max r_near r_cor_hi : ℝ} (hc0 : 0 ≤ c₀)
    (hReg_le1 : ∀ v ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max, ‖v‖ ≤ 1)
    (hDisj : Disjoint
      (M_opp.disc.framing '' {p : StandardHandle |
        r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
        (p.2 : Euc 2) ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max})
      Z_body) :
    ∃ δ_cor : ℝ, 0 < δ_cor ∧
      ∀ δ_t : ℝ, 0 < δ_t → δ_t < δ_t_max →
        Disjoint
          (M_opp.disc.framing '' {p : StandardHandle |
            r_near < ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
            (p.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s c₀ δ_t)})
          Z_body := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_dom : Set StandardHandle := {p : StandardHandle |
    r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
    (p.2 : Euc 2) ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max}
  have hKdom_cpt : IsCompact K_dom := by
    have hEq_K : K_dom = {u : ClosedD2 | r_near ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ r_cor_hi} ×ˢ
        {w : ClosedD2 | (w : Euc 2) ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max} := by
      ext ⟨u, w⟩; simp [K_dom, and_assoc]
    rw [hEq_K]
    exact ((isClosed_le continuous_const continuous_subtype_val.norm).inter
      (isClosed_le continuous_subtype_val.norm continuous_const)).isCompact.prod
      (((r2b_10b_cCurveRegion_isCompact isB v0_s v1_s c₀ δ_t_max).isClosed.preimage
        continuous_subtype_val).isCompact)
  have hU_open : IsOpen (M_opp.disc.framing ⁻¹' Z_bodyᶜ) :=
    hZ_cl.isOpen_compl.preimage M_opp.disc.framing.continuous
  have hK_U : K_dom ⊆ M_opp.disc.framing ⁻¹' Z_bodyᶜ := fun p hp hZ =>
    Set.disjoint_left.mp hDisj ⟨p, hp, rfl⟩ hZ
  obtain ⟨δ_cor, hδ0, hδ_sub⟩ := hKdom_cpt.exists_thickening_subset_open hU_open hK_U
  refine ⟨δ_cor, hδ0, fun δ_t hδt0 hδt_lt => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, ⟨hp_lo, hp_hi, hp_th⟩, rfl⟩ hZ
  rcases Metric.mem_thickening_iff.mp hp_th with ⟨v, hv_c, hdist⟩
  have hv_reg : v ∈ r2b_10b_cCurveRegion isB v0_s v1_s c₀ δ_t_max :=
    r2b_10b_cCurve2D_subset_cCurveRegion isB v0_s v1_s c₀ hδt0 hδt_lt.le hc0 hv_c
  have hv1 : ‖v‖ ≤ 1 := hReg_le1 v hv_reg
  have hmem : p ∈ M_opp.disc.framing ⁻¹' Z_bodyᶜ := by
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨(p.1, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩),
      ⟨hp_lo.le, hp_hi, hv_reg⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hdist
  exact hmem hZ

end GlobalCorridorClearance10B

#print axioms Poincare4DModern.Core.r2b_10b_outerCollar_disj_closed_of_bdy_disj
#print axioms Poincare4DModern.Core.r2b_10b_exists_rNear_clear_inner
#print axioms Poincare4DModern.Core.r2b_10b_sameParent_branches_finite
#print axioms Poincare4DModern.Core.r2b_10b_cCurve2D_subset_cCurveRegion
#print axioms Poincare4DModern.Core.r2b_10b_cCurveRegion_isCompact
#print axioms Poincare4DModern.Core.r2b_10b_cCurveRegion_norm_le
#print axioms Poincare4DModern.Core.r2b_10b_exists_cCurve_corridor_clear_all_G_cores_and_stage1
#print axioms Poincare4DModern.Core.r2b_10b_corridor_thickening_clear_body_of_region_disj

end Poincare4DModern.Core
