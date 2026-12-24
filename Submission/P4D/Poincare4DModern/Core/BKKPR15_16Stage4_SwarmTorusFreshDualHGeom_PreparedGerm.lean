import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusFreshDualAssemble4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 3 — Pre-Stage-1/2 Prepared Dual Germ Geometry
(`SwarmTorusFreshDualHGeom_PreparedGerm`)

Constructs, unconditionally from `Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P`
and `hLift : SwarmCliffordModelLiftEq Qv` (BEFORE choosing any Stage-1 puncture radii `δ`,
separated base families `B`, thinning widths `ρ`, Stage-1 torus charts `t`, or Stage-2
attachments `A`), a complete prepared dual germ packet `SwarmV4PreparedDualGerm Qv k` for every
`k : Qv.Q.S.κ` bundling:

1. The regular contraction sphere `D : SwarmV4ContractionSphere Qv k`, unique private Whitney hit
   preimage `x : ClosedD2`, local injectivity radius `r_inj > 0`, and localization radius
   `r_loc := r_inj / 4`;
2. An open ball `U := ball (Qv.Q.q k) ε_q` whose closed ball `closedBall (Qv.Q.q k) ε_q` avoids
   `stage3WhitneyObstacle P Qv.Q.S.F'`, ALL outer collars, ALL foreign Whitney cores, the own
   outer Whitney band `K_band k`, and the far own Whitney core `K_core_far k`, while satisfying
   piece-scale control diameter;
3. The local straightening germ `L : SwarmGermStraighteningData ...` inside `U`, together with
   the automatic chart bound `L.R_chart ≤ r_loc` (derived purely from `Disjoint U (K_core_far k)`),
   strict patch bound `L.r_patch < L.R_chart`, positive annulus width `a_ann := (L.R_chart - L.r_patch) / 2`,
   and positive far-core normal margin `ρ_far > 0`;
4. A controlled open neighborhood `O` of the straightened contraction core `coreFull` with tight
   control diameter `swarmHGeomGropeTightRadius η_fill` (leaving a full 3-link star-union step
   below `stage4GropeTargetRadius_A3 η_fill` for the joint carrier `G.carrier ∪ O`).

Proves unconditionally that:
- `coreFull k` is compact, contains `Qv.Q.q k`, avoids `stage3WhitneyObstacle`, ALL outer collars,
  and ALL foreign Whitney cores, and forms a locally finite family across `k`;
- `coreOffPatch k` is compact and avoids the own Whitney core `Set.range (Qv.Q.S.whitney k).core`;
- For EVERY `C, δ, B, ρ` with `(ρ k).1 ≤ min L.r_patch ρ_far`, the straightened annulus
  `(Qv.Q.S.whitney k).extMap (x.1 + v, u)` (`(ρ k).1 < ‖u‖ ≤ L.r_patch`, `‖v‖ < a_ann`) avoids the
  own retained base `B.swarmRetainedBase ρ k`;
- Both `swarmV4DualObstacleAll` (`⋃ k, (G k).coreFull`) and `swarmV4DualObstacleExcept G k`
  (`(G k).coreOffPatch ∪ ⋃ m ≠ k, (G m).coreFull`) are **closed**, providing open complements for
  positive-margin thinning of Stage-1 bases/necks and Stage-2 bodies/caps.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Control Radius Ladder & Controlled Open Neighborhoods -/

section ControlBudgets

/-- Tight height-2 grope target radius leaving a full 3-link star-union step below
`stage4GropeTargetRadius_A3 η_fill` (`= chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3`)
for the joint carrier `(G k).carrier ∪ O` in `hGeom` field (v). -/
def swarmHGeomGropeTightRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 3 (by omega)

/-- Intermediate radius leaving a 3-link step below `swarmHGeomGropeTightRadius η_fill`
for expanding the compact straightened contraction core to its open neighborhood `O`. -/
def swarmHGeomCoreRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (swarmHGeomGropeTightRadius η_fill) 3 (by omega)

/-- Piece radius leaving a 3-link star-union step below `swarmHGeomCoreRadius η_fill`
for uniting `Set.range D.sphere.core` with the local germ ball `U`. -/
def swarmHGeomPieceRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (swarmHGeomCoreRadius η_fill) 3 (by omega)

/-- The two-round contraction framing radius `stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill)`
lies well inside `swarmHGeomPieceRadius η_fill`. -/
lemma swarmHGeom_twoRound_loopFill_le_pieceRadius (η_fill : ControlRadius) (t : HalfLine) :
    stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ swarmHGeomPieceRadius η_fill t := by
  have h1 : stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4TwoRoundEta_v4 η_fill t :=
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (stage4TargetRadius_lt_etaFill_A3 (stage4TwoRoundEta_v4 η_fill) t).le)
  have h2 := swarmTorusTwoRoundChainBudget η_fill t
  have h3 :
      chainControlRadius
        (chainControlRadius
          (chainControlRadius
            (chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 3 (by omega))
            3 (by omega)) 3 (by omega)) 3 (by omega) t ≤
      swarmHGeomPieceRadius η_fill t :=
    chainControlRadius_le_self _ (by omega) t
  exact (h1.trans h2).trans h3

/-- Any compact set at `chainControlRadius ε 3 _` admits an open neighborhood with
`HasControlDiameter r ε`. -/
theorem swarmHGeom_exists_controlled_open_nbhd
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {ε : ControlRadius} {C : Set M} (hC_cpt : IsCompact C)
    (hC_small : HasControlDiameter r (chainControlRadius ε 3 (by omega)) C) :
    ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ HasControlDiameter r ε O := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  obtain ⟨N, _, hCN, _, _, _, hN_small⟩ :=
    exists_disjoint_controlled_compact_nbhds hr_cont hr_prop isClosed_empty
      (A := fun _ : Unit => C) (fun _ => hC_cpt) (fun _ => disjoint_empty _)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
      (locallyFinite_of_finite _) (fun _ => hC_small)
  exact ⟨interior (N ()), isOpen_interior, hCN (), (hN_small ()).mono interior_subset⟩

/-- Every point `p : M` admits an open neighborhood with `HasControlDiameter r ε`. -/
theorem swarmHGeom_exists_point_small_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    (ε : ControlRadius) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ HasControlDiameter r ε U := by
  have hS : HasControlDiameter r (chainControlRadius ε 3 (by omega)) ({p} : Set M) := by
    rintro x rfl y rfl
    rw [dist_self]
    exact (chainControlRadius ε 3 (by omega)).pos _
  obtain ⟨U, hU_open, hSub, hU_small⟩ :=
    swarmHGeom_exists_controlled_open_nbhd hr_cont hr_prop isCompact_singleton hS
  exact ⟨U, hU_open, hSub (mem_singleton p), hU_small⟩

end ControlBudgets

/-! ## Section 2: Local Injectivity, Chart Radius Localization & Patch Openness -/

section GermHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma euc2_unit_e0_norm : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]

lemma norm_euc2ProdToEuc4_pair_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

lemma norm_euc2ProdToEuc4_left_zero (v : Euc 2) :
    ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ = ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), v)), norm_nonneg v]

lemma norm_euc2ProdToEuc4_right_zero (u : Euc 2) :
    ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ = ‖u‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, (0 : Euc 2))), norm_nonneg u]

/-- Every `SwarmGermStraighteningData` satisfies `L.r_patch < L.R_chart` strictly. -/
lemma SwarmGermStraighteningData.r_patch_lt_R_chart
    {F_W : Euc4 → M} {x_q : Euc 2} {U_loc : Set M}
    {x₀ : SphereS2} {ρ_germ r_germ : ℝ} {γ_framed : Euc 3 × Euc 2 → M}
    (L : SwarmGermStraighteningData F_W x_q U_loc x₀ ρ_germ r_germ γ_framed) :
    L.r_patch < L.R_chart := by
  let u : Euc 2 := L.r_patch • WithLp.toLp 2 ![(1 : ℝ), 0]
  have hu_norm : ‖u‖ = L.r_patch := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg L.hr_patch.le, euc2_unit_e0_norm, mul_one]
  have hu_cb : u ∈ closedBall (0 : Euc 2) L.r_patch := by
    rw [mem_closedBall_zero_iff, hu_norm]
  have hz : euc2ProdToEuc4 (0, u) ∈ ball (0 : Euc4) L.R_chart := L.hW_sub (L.hu_in_W u hu_cb)
  rw [mem_ball_zero_iff, norm_euc2ProdToEuc4_left_zero, hu_norm] at hz
  exact hz

/-- If the local germ neighborhood `U` avoids the far disc core
`D_W.core '' {y : ClosedD2 | r_loc ≤ ‖y.1 - x.1‖}` for some `0 < r_loc ≤ 1 - ‖x.1‖`,
then ANY `SwarmGermStraighteningData D_W.extMap x.1 U ...` automatically satisfies
`L.R_chart ≤ r_loc`! -/
theorem swarmHGeom_germ_R_chart_le
    {K : Set M} {b : FramedDiskBoundary M K} (D_W : CInfFramedDisc b)
    {x : ClosedD2} {U : Set M} {x₀ : SphereS2} {ρ_germ r_germ : ℝ}
    {γ_framed : Euc 3 × Euc 2 → M}
    (L : SwarmGermStraighteningData D_W.extMap x.1 U x₀ ρ_germ r_germ γ_framed)
    {r_loc : ℝ} (hr_pos : 0 < r_loc) (hr_in : ‖(x : Euc 2)‖ + r_loc ≤ 1)
    (hDisj : Disjoint U (D_W.core '' {y : ClosedD2 | r_loc ≤ ‖(y : Euc 2) - x.1‖})) :
    L.R_chart ≤ r_loc := by
  by_contra hgt
  push Not at hgt
  let v₀ : Euc 2 := r_loc • WithLp.toLp 2 ![(1 : ℝ), 0]
  have hv₀_norm : ‖v₀‖ = r_loc := by
    dsimp only [v₀]
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, euc2_unit_e0_norm, mul_one]
  have hy_norm : ‖x.1 + v₀‖ ≤ 1 := by
    calc ‖x.1 + v₀‖ ≤ ‖x.1‖ + ‖v₀‖ := norm_add_le _ _
      _ = ‖x.1‖ + r_loc := by rw [hv₀_norm]
      _ ≤ 1 := hr_in
  let y₀ : ClosedD2 := ⟨x.1 + v₀, mem_closedBall_zero_iff.mpr hy_norm⟩
  have hz_ball : euc2ProdToEuc4 (v₀, 0) ∈ ball (0 : Euc4) L.R_chart := by
    rw [mem_ball_zero_iff, norm_euc2ProdToEuc4_right_zero, hv₀_norm]
    exact hgt
  have hmemU : L.Φ (euc2ProdToEuc4 (v₀, 0)) ∈ U := L.hΦ_U _ hz_ball
  have hEq : L.Φ (euc2ProdToEuc4 (v₀, 0)) = D_W.core y₀ := by
    rw [L.hΦ_eq]
    have hadd : euc2ProdToEuc4 (x.1, 0) + euc2ProdToEuc4 (v₀, 0) =
        handleToEuc4 (y₀, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, handleToEuc4, y₀]
    rw [hadd, D_W.extMap_eq]
    rfl
  have hmemFar : D_W.core y₀ ∈ D_W.core '' {y : ClosedD2 | r_loc ≤ ‖(y : Euc 2) - x.1‖} := by
    refine ⟨y₀, ?_, rfl⟩
    change r_loc ≤ ‖x.1 + v₀ - x.1‖
    rw [add_sub_cancel_left, hv₀_norm]
  exact Set.disjoint_left.mp hDisj hmemU (hEq.symm ▸ hmemFar)

/-- Openness of the straightened patch interior `{q : SphereS2 | q.1 ∈ L.patch₀ '' ball 0 L.r_patch}`
in `SphereS2`, yielding compactness of its complement `A_out`. -/
theorem swarmHGeom_germ_patch_open_S2
    {F_W : Euc4 → M} {x_q : Euc 2} {U_loc : Set M} {x₀ : SphereS2}
    {K_ext : Set M} (D₀ : CInfFramedSphere M K_ext)
    (hD₀_reg : ∀ (q : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D₀.framing (q, v)) ∘ sphereLocalFramedMap4D D₀ q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1))))
    (L : SwarmGermStraighteningData F_W x_q U_loc x₀ 1 1 D₀.extMap)
    (hK_disj : Disjoint (L.Φ '' L.W_Φ) K_ext) :
    IsOpen {q : SphereS2 | q.1 ∈ L.patch₀ '' ball (0 : Euc 2) L.r_patch} := by
  obtain ⟨D₁, r_v, hr_v, _, _, _, hD₁_patch⟩ :=
    exists_straightened_sphere_from_germ L D₀ hD₀_reg (c_η := 1) (δ_w := 1)
      (by norm_num) (by norm_num) (fun q _ v _ => by simp) hK_disj
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨u, hu_b, hu_eq⟩
  have hu_cb : u ∈ closedBall (0 : Euc 2) L.r_patch := ball_subset_closedBall hu_b
  let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨V_inj, hV_nhds, hV_inj⟩ := D₁.locally_injective (q, v0)
  have hp_cont : ContinuousAt L.patch₀ u :=
    L.hpatch₀_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds
      (by rw [mem_ball_zero_iff] at hu_b ⊢; linarith [L.hr_patch]))
  have hmem_W : euc2ProdToEuc4 (0, u) ∈ L.W_Φ := L.hu_in_W u hu_cb
  rw [nhds_prod_eq] at hV_nhds
  obtain ⟨V₁, hV₁, V₂, hV₂, hV12⟩ := Filter.mem_prod_iff.mp hV_nhds
  have h1 : L.patch₀ ⁻¹' {x : Euc 3 | ∃ hx : x ∈ SphereS2, (⟨x, hx⟩ : SphereS2) ∈ V₁} ∈ 𝓝 u := by
    obtain ⟨U₁, hU₁_open, hU₁_eq⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior V₁))
    have hq_U1 : q.1 ∈ U₁ := by
      have : q ∈ interior V₁ := mem_interior_iff_mem_nhds.mpr hV₁
      rwa [← hU₁_eq] at this
    have hpre := hp_cont.preimage_mem_nhds (hU₁_open.mem_nhds (hu_eq.symm ▸ hq_U1))
    refine Filter.mem_of_superset (Filter.inter_mem hpre (isOpen_ball.mem_nhds hu_b)) fun u' ⟨hu'1, hu'2⟩ => ?_
    refine ⟨L.hpatch₀_S2 u' (ball_subset_closedBall hu'2), interior_subset ?_⟩
    rw [← hU₁_eq]; exact hu'1
  obtain ⟨δ_u, hδ_u, hB_u⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1 (isOpen_ball.mem_nhds hu_b))
  obtain ⟨δ_v0, hδ_v0, hB_v0⟩ := Metric.mem_nhds_iff.mp hV₂
  have hW_pre : (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (r_v • p.2, p.1)) ⁻¹' L.W_Φ ∈ 𝓝 (u, (0 : Euc 2)) := by
    have hc : Continuous (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (r_v • p.2, p.1)) :=
      euc2ProdToEuc4CLM.continuous.comp ((continuous_snd.const_smul r_v).prodMk continuous_fst)
    exact hc.continuousAt.preimage_mem_nhds (L.hW_open.mem_nhds (by simpa using hmem_W))
  obtain ⟨δ_w1, hδ_w1, hB_w1⟩ := Metric.mem_nhds_iff.mp hW_pre
  let δ : ℝ := min (min δ_u (δ_w1 / 2)) (min (min (1 / 2) δ_v0) (δ_w1 / 2))
  have hδ : 0 < δ :=
    lt_min (lt_min hδ_u (half_pos hδ_w1)) (lt_min (lt_min (by norm_num) hδ_v0) (half_pos hδ_w1))
  let Z_open : Set Euc4 := {z : Euc4 | euc4FstCLM z ∈ ball (0 : Euc 2) (r_v * δ) ∧ euc4SndCLM z ∈ ball u δ}
  have hZ_open : IsOpen Z_open :=
    (isOpen_ball.preimage euc4FstCLM.continuous).inter (isOpen_ball.preimage euc4SndCLM.continuous)
  have hZ_W : Z_open ⊆ L.W_Φ := fun z hz => by
    have hz_eq : z = euc2ProdToEuc4 (r_v • (r_v⁻¹ • euc4FstCLM z), euc4SndCLM z) := by
      rw [smul_smul, mul_inv_cancel₀ hr_v.ne', one_smul]
      exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    rw [hz_eq]
    have h1' : dist (euc4SndCLM z) u < δ_w1 := (mem_ball.mp hz.2).trans_le
      (((min_le_left _ _).trans (min_le_right _ _)).trans (half_lt_self hδ_w1).le)
    have h2' : dist (r_v⁻¹ • euc4FstCLM z) 0 < δ_w1 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_v.le),
        inv_mul_eq_div, div_lt_iff₀ hr_v]
      have hf : ‖euc4FstCLM z‖ < r_v * δ := mem_ball_zero_iff.mp hz.1
      have hδ_le : δ ≤ δ_w1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      nlinarith
    have hmem_b : (euc4SndCLM z, r_v⁻¹ • euc4FstCLM z) ∈ ball (u, (0 : Euc 2)) δ_w1 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨h1', h2'⟩
    exact hB_w1 hmem_b
  have hΩ_open : IsOpen (L.Φ '' Z_open) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_ball L.hΦ_cd L.hΦ_bij hZ_open (hZ_W.trans L.hW_sub)
  have hq_Ω : D₁.core q ∈ L.Φ '' Z_open := by
    have hEq : D₁.core q = L.Φ (euc2ProdToEuc4 (0, u)) := by
      have h1' := hD₁_patch u hu_cb v0
      have hq' : (⟨L.patch₀ u, L.hpatch₀_S2 u hu_cb⟩ : SphereS2) = q := Subtype.ext hu_eq
      rw [hq'] at h1'
      change D₁.framing (q, v0) = _ at h1' ⊢
      rw [h1', L.hΦ_eq]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, v0]
    rw [hEq]
    refine ⟨euc2ProdToEuc4 (0, u), ⟨?_, ?_⟩, rfl⟩
    · change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, u))).1 ∈ ball 0 (r_v * δ)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_self (mul_pos hr_v hδ)
    · change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, u))).2 ∈ ball u δ
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_self hδ
  have hcore_cont : Continuous D₁.core :=
    D₁.framing.continuous.comp (continuous_id.prodMk continuous_const)
  have hnhds_q : V₁ ∩ D₁.core ⁻¹' (L.Φ '' Z_open) ∈ 𝓝 q :=
    Filter.inter_mem hV₁ (hcore_cont.continuousAt.preimage_mem_nhds (hΩ_open.mem_nhds hq_Ω))
  refine Filter.mem_of_superset hnhds_q fun q' ⟨hq'V1, hq'Ω⟩ => ?_
  rcases hq'Ω with ⟨z, hzZ, hzEq⟩
  let u' : Euc 2 := euc4SndCLM z
  let v' : Euc 2 := r_v⁻¹ • euc4FstCLM z
  have hu'_b : u' ∈ ball (0 : Euc 2) L.r_patch :=
    (hB_u (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hzZ.2)).2
  have hu'_V1 : (⟨L.patch₀ u', L.hpatch₀_S2 u' (ball_subset_closedBall hu'_b)⟩ : SphereS2) ∈ V₁ := by
    rcases (hB_u (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hzZ.2)).1 with ⟨_, hmem⟩
    exact hmem
  have hv'_norm : ‖v'‖ < δ := by
    dsimp only [v']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_v.le), inv_mul_eq_div, div_lt_iff₀ hr_v]
    have := mem_ball_zero_iff.mp hzZ.1; linarith
  have hv'_cb : v' ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
    (hv'_norm.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (by norm_num))))
  have hv'_V2 : (⟨v', hv'_cb⟩ : ClosedD2) ∈ V₂ := by
    apply hB_v0
    rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
    exact hv'_norm.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hfr_eq : D₁.framing (⟨L.patch₀ u', L.hpatch₀_S2 u' (ball_subset_closedBall hu'_b)⟩, ⟨v', hv'_cb⟩) =
      D₁.framing (q', v0) := by
    rw [hD₁_patch u' (ball_subset_closedBall hu'_b) ⟨v', hv'_cb⟩]
    change F_W (euc2ProdToEuc4 (x_q + r_v • v', u')) = D₁.core q'
    rw [← hzEq, L.hΦ_eq]
    congr 1
    have hrv : r_v • v' = euc4FstCLM z := by
      dsimp only [v']; rw [smul_smul, mul_inv_cancel₀ hr_v.ne', one_smul]
    rw [hrv]
    have hz_spl : euc2ProdToEuc4 (x_q, 0) + z = euc2ProdToEuc4 (x_q + euc4FstCLM z, euc4SndCLM z) := by
      conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
    exact hz_spl.symm
  have hp_eq := hV_inj (hV12 ⟨hu'_V1, hv'_V2⟩) (hV12 ⟨hq'V1, mem_of_mem_nhds hV₂⟩) hfr_eq
  have hq'_eq : (⟨L.patch₀ u', L.hpatch₀_S2 u' (ball_subset_closedBall hu'_b)⟩ : SphereS2) = q' :=
    congrArg Prod.fst hp_eq
  exact ⟨u', hu'_b, congrArg Subtype.val hq'_eq⟩

end GermHelpers

/-! ## Section 3: Unconditional Prepared Dual Germ Packet (`SwarmV4PreparedDualGerm`) -/

section PreparedGerm

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Local injectivity radius for `(Qv.Q.S.whitney k).extMap` around the unique private hit
`euc2ProdToEuc4 (x.1, 0)`. -/
theorem swarmHGeom_whitney_local_inj
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P) (k : Qv.Q.S.κ)
    {x : ClosedD2} (hx_band : ‖(x : Euc 2)‖ < Qv.Q.bandStart k) :
    ∃ r_inj : ℝ, 0 < r_inj ∧
      r_inj ≤ Qv.Q.bandStart k - ‖(x : Euc 2)‖ ∧
      r_inj ≤ 1 - ‖(x : Euc 2)‖ ∧
      Set.InjOn (Qv.Q.S.whitney k).extMap (ball (euc2ProdToEuc4 (x.1, 0)) r_inj) := by
  let F := (Qv.Q.S.whitney k).extMap
  let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  let z₀ : Euc4 := euc2ProdToEuc4 (x.1, 0)
  let e := chartAt Euc4 (F z₀)
  have hcd : ContDiffAt ℝ ∞ (e ∘ F) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (mem_chart_source Euc4 _)).comp z₀ (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffAt)
  have hbij : Function.Bijective (fderiv ℝ (e ∘ F) z₀) := Qv.Q.S.whitney_bij_fderiv k p
  obtain ⟨V, hV_nhds, hV_inj⟩ := locally_injective_of_bijective_fderiv_euc4 hcd hbij
  obtain ⟨r₀, hr₀, hB⟩ := Metric.mem_nhds_iff.mp hV_nhds
  have h1 : ‖(x : Euc 2)‖ < 1 := hx_band.trans ((Qv.Q.bandStart_lt_half k).trans (by norm_num))
  let r_inj : ℝ := min r₀ (min (Qv.Q.bandStart k - ‖(x : Euc 2)‖) (1 - ‖(x : Euc 2)‖))
  refine ⟨r_inj, lt_min hr₀ (lt_min (sub_pos.mpr hx_band) (sub_pos.mpr h1)),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro a ha b hb hab
  exact hV_inj (hB (ball_subset_ball (min_le_left _ _) ha))
    (hB (ball_subset_ball (min_le_left _ _) hb)) (congrArg e hab)

/-- Existence of a straightening germ for an ALREADY-FIXED `D : SwarmV4ContractionSphere Qv k`
inside ANY open neighborhood `U` of `Qv.Q.q k`. -/
theorem swarmHGeom_exists_germ_for_fixed_sphere
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P) (k : Qv.Q.S.κ)
    (D : SwarmV4ContractionSphere Qv k)
    {x : ClosedD2} (hx : (Qv.Q.S.whitney k).core x = Qv.Q.q k)
    (hprivate : ∀ l y, (Qv.Q.S.whitney l).core y = Qv.Q.q k → (l, y) = (k, x))
    {U : Set M} (hU : IsOpen U) (hqU : Qv.Q.q k ∈ U) :
    Nonempty (SwarmGermStraighteningData (Qv.Q.S.whitney k).extMap x.1 U
      swarmContractionHitPole 1 1 D.sphere.extMap) := by
  obtain ⟨y, hy, htr⟩ := D.hit_transverse
  have hyx : y = x := congrArg Prod.snd (hprivate k y hy)
  subst y
  have htr' := swarm_reflected_hit_transverse_local D.sphere swarmContractionHitPole htr
  let F := (Qv.Q.S.whitney k).extMap
  let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hF : F (euc2ProdToEuc4 (x.1, 0)) = Qv.Q.q k :=
    ((Qv.Q.S.whitney k).extMap_eq p).trans hx
  have hγ : D.sphere.extMap (swarmContractionHitPole.1, 0) = Qv.Q.q k :=
    (D.sphere.extMap_eq swarmContractionHitPole p.2).trans D.hit_eq
  let e := chartAt Euc4 (F (euc2ProdToEuc4 (x.1, 0)))
  have hshift : IsManifoldTransverseAt 4
      (fun u : Euc 2 => F (euc2ProdToEuc4 (x.1 + u, 0)))
      (sphereLocalCoreMap4D D.sphere swarmContractionHitPole) 0
      (sphereLocalCoord4D swarmContractionHitPole) := by
    intro heq
    have heq' : discCoreMap4D (Qv.Q.S.whitney k) x.1 =
        sphereLocalCoreMap4D D.sphere swarmContractionHitPole
          (sphereLocalCoord4D swarmContractionHitPole) := by
      simpa [discCoreMap4D, F] using heq
    have hh := htr' heq'
    change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney k)) x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D D.sphere swarmContractionHitPole)
        (sphereLocalCoord4D swarmContractionHitPole)).toLinearMap = ⊤ at hh
    simp only [add_zero] at heq
    change LinearMap.range (fderiv ℝ ((chartAt Euc4
      (F (euc2ProdToEuc4 (x.1 + 0, 0)))) ∘
      fun u : Euc 2 => F (euc2ProdToEuc4 (x.1 + u, 0))) 0).toLinearMap ⊔ _ = ⊤
    simp only [add_zero]
    change LinearMap.range (fderiv ℝ (fun u : Euc 2 =>
      (e ∘ discCoreMap4D (Qv.Q.S.whitney k)) (x.1 + u)) 0).toLinearMap ⊔ _ = ⊤
    rw [fderiv_comp_add_left, add_zero]
    exact hh
  let V : Set Euc4 := F ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage (Qv.Q.S.whitney k).contMDiff_extMap.continuous
  have hzV : euc2ProdToEuc4 (x.1, 0) ∈ V := mem_chart_source Euc4 _
  have hcd : ContDiffOn ℝ ∞ (e ∘ F) V :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _)).comp
      (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffOn (fun _ hz => hz))
  let V' := V ∩ {z | Function.Bijective (fderiv ℝ (e ∘ F) z)}
  have hV' : IsOpen V' :=
    (hcd.continuousOn_fderiv_of_isOpen hV (by simp)).isOpen_inter_preimage hV
      isOpen_bijective_clm_euc4
  have hzV' : euc2ProdToEuc4 (x.1, 0) ∈ V' := ⟨hzV, Qv.Q.S.whitney_bij_fderiv k p⟩
  have hreg : ∀ z ∈ V', Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := fun z hz =>
    (bijective_fderiv_chart_change
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
      (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffAt hz.1 (mem_chart_source Euc4 _)).mp hz.2
  have hmem : F (euc2ProdToEuc4 (x.1, 0)) ∈ U := by rw [hF]; exact hqU
  have hr := D.regular swarmContractionHitPole p.2
  rw [← D.sphere.extMap_eq] at hr
  exact exists_core_and_blend_germ_in_chart (UF_W := V')
    hV' hzV' (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffOn hreg hU hmem swarmContractionHitPole
    (by norm_num) (by norm_num) D.sphere.contMDiff_extMap.contMDiffOn (hγ.trans hF.symm) hr hshift

/-- Complete pre-Stage-1/2 prepared dual germ packet for index `k : Qv.Q.S.κ` at an
arbitrary open-neighborhood target radius `ε_O`.
Depends ONLY on `(Qv, hLift, k)` (plus an optional prescribed open neighborhood `U_req`),
before any choice of `δ, B, ρ, t, A`. -/
structure SwarmV4PreparedDualGerm
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ) (ε_O : ControlRadius) where
  D : SwarmV4ContractionSphere Qv k
  x : ClosedD2
  hx_eq : (Qv.Q.S.whitney k).core x = Qv.Q.q k
  hx_pos : 0 < ‖(x : Euc 2)‖
  hx_band : ‖(x : Euc 2)‖ < Qv.Q.bandStart k
  hx_unique : ∀ l y, (Qv.Q.S.whitney l).core y = Qv.Q.q k → (l, y) = (k, x)
  r_inj : ℝ
  hr_inj_pos : 0 < r_inj
  hr_inj_band : r_inj ≤ Qv.Q.bandStart k - ‖(x : Euc 2)‖
  hr_inj_one : r_inj ≤ 1 - ‖(x : Euc 2)‖
  hW_inj : Set.InjOn (Qv.Q.S.whitney k).extMap (ball (euc2ProdToEuc4 (x.1, 0)) r_inj)
  ε_q : ℝ
  hε_q_pos : 0 < ε_q
  hClosedBall_obstacle : Disjoint (closedBall (Qv.Q.q k) ε_q) (stage3WhitneyObstacle P Qv.Q.S.F')
  hClosedBall_collars : ∀ l, Disjoint (closedBall (Qv.Q.q k) ε_q)
    (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hClosedBall_foreign_core : ∀ l, k ≠ l → Disjoint (closedBall (Qv.Q.q k) ε_q)
    (Set.range (Qv.Q.S.whitney l).core)
  hClosedBall_band : Disjoint (closedBall (Qv.Q.q k) ε_q)
    ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖})
  hClosedBall_far_core : Disjoint (closedBall (Qv.Q.q k) ε_q)
    ((Qv.Q.S.whitney k).core '' {y : ClosedD2 | r_inj / 4 ≤ ‖(y : Euc 2) - x.1‖})
  L : SwarmGermStraighteningData (Qv.Q.S.whitney k).extMap x.1 (ball (Qv.Q.q k) ε_q)
    swarmContractionHitPole 1 1 D.sphere.extMap
  ρ_far : ℝ
  hρ_far_pos : 0 < ρ_far
  hFar_clear : ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ_far →
    ∀ (y : ClosedD2) (w : ClosedD2), r_inj / 4 ≤ ‖(y : Euc 2) - x.1‖ →
      (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (y.1, ρ' • w.1)) ∉ closedBall (Qv.Q.q k) ε_q
  O : Set M
  hO_open : IsOpen O
  hO_contains : ∀ q : SphereS2, L.Ψ (D.sphere.core q) ∈ O
  hO_small : HasControlDiameter r ε_O O

/-- Specialization of `SwarmV4PreparedDualGerm` to the two-round canonical receiver with
tight neighborhood radius `swarmHGeomGropeTightRadius η_fill`. -/
abbrev SwarmV4TwoRoundDualGerm
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P) (k : Qv.Q.S.κ) :=
  SwarmV4PreparedDualGerm Qv k (swarmHGeomGropeTightRadius η_fill)

namespace SwarmV4PreparedDualGerm

variable {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v4 η P} {k : Qv.Q.S.κ} {ε_O : ControlRadius}
  (G : SwarmV4PreparedDualGerm Qv k ε_O)

/-- The open ball germ neighborhood `U := ball (Qv.Q.q k) G.ε_q`. -/
abbrev U : Set M := ball (Qv.Q.q k) G.ε_q

/-- The localization radius `r_loc := G.r_inj / 4`. -/
abbrev r_loc : ℝ := G.r_inj / 4

/-- Positive annulus base-perturbation radius `a_ann := (G.L.R_chart - G.L.r_patch) / 2`. -/
def a_ann : ℝ := (G.L.R_chart - G.L.r_patch) / 2

/-- Combined thinning width upper bound discharging BOTH `hGeom` field (i) and far-base clearance. -/
def ρ_bound : ℝ := min G.L.r_patch G.ρ_far

/-- The straightened full contraction core `L.Ψ '' Set.range D.sphere.core`. -/
def coreFull : Set M := G.L.Ψ '' Set.range G.D.sphere.core

/-- The off-patch straightened contraction core (complement of `L.patch₀ '' ball 0 L.r_patch`). -/
def coreOffPatch : Set M :=
  G.L.Ψ '' (G.D.sphere.core '' {q : SphereS2 | q.1 ∉ G.L.patch₀ '' ball (0 : Euc 2) G.L.r_patch})

lemma hr_loc_pos : 0 < G.r_loc := div_pos G.hr_inj_pos (by norm_num)

lemma ha_ann_pos : 0 < G.a_ann := half_pos (sub_pos.mpr G.L.r_patch_lt_R_chart)

lemma hρ_bound_pos : 0 < G.ρ_bound := lt_min G.L.hr_patch G.hρ_far_pos

lemma ρ_bound_le_r_patch : G.ρ_bound ≤ G.L.r_patch := min_le_left _ _

lemma ρ_bound_le_ρ_far : G.ρ_bound ≤ G.ρ_far := min_le_right _ _

lemma ΦW_subset_U : G.L.Φ '' G.L.W_Φ ⊆ G.U := by
  rintro _ ⟨z, hz, rfl⟩
  exact G.L.hΦ_U z (G.L.hW_sub hz)

lemma ΦW_disjoint_obstacle : Disjoint (G.L.Φ '' G.L.W_Φ) (stage3WhitneyObstacle P Qv.Q.S.F') :=
  G.hClosedBall_obstacle.mono_left (G.ΦW_subset_U.trans ball_subset_closedBall)

lemma R_chart_le_r_loc : G.L.R_chart ≤ G.r_loc :=
  swarmHGeom_germ_R_chart_le (Qv.Q.S.whitney k) G.L G.hr_loc_pos
    (by dsimp only [r_loc]; linarith [G.hr_inj_one, G.hr_inj_pos])
    (G.hClosedBall_far_core.mono_left ball_subset_closedBall)

lemma r_patch_lt_r_loc : G.L.r_patch < G.r_loc :=
  G.L.r_patch_lt_R_chart.trans_le G.R_chart_le_r_loc

lemma hit_straightened_eq : G.L.Ψ (G.D.sphere.core swarmContractionHitPole) = Qv.Q.q k := by
  have h1 := G.L.hpatch₀_core 0 (mem_closedBall_self G.L.hr_patch.le)
  rw [G.L.hpatch₀_0] at h1
  have hD : G.D.sphere.extMap (swarmContractionHitPole.1, 0) =
      G.D.sphere.core swarmContractionHitPole :=
    G.D.sphere.extMap_eq swarmContractionHitPole ⟨0, mem_closedBall_self zero_le_one⟩
  rw [hD, G.L.hΦ_eq] at h1
  have h0 : euc2ProdToEuc4 (G.x.1, 0) + euc2ProdToEuc4 ((0 : Euc 2), 0) =
      handleToEuc4 (G.x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, handleToEuc4]
  rw [h0, (Qv.Q.S.whitney k).extMap_eq] at h1
  exact h1.trans G.hx_eq

lemma hit_mem_coreFull : Qv.Q.q k ∈ G.coreFull :=
  ⟨G.D.sphere.core swarmContractionHitPole, ⟨swarmContractionHitPole, rfl⟩, G.hit_straightened_eq⟩

lemma hit_mem_O : Qv.Q.q k ∈ G.O := by
  rw [← G.hit_straightened_eq]
  exact G.hO_contains swarmContractionHitPole

lemma coreOffPatch_subset_coreFull : G.coreOffPatch ⊆ G.coreFull :=
  Set.image_mono (Set.image_subset_range _ _)

lemma coreFull_subset_core_union_U : G.coreFull ⊆ Set.range G.D.sphere.core ∪ G.U := by
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyW : y ∈ G.L.Φ '' G.L.W_Φ
  · exact Or.inr (G.ΦW_subset_U (G.L.hΨ_maps hyW))
  · rw [G.L.hΨ_supp y hyW]
    exact Or.inl hy

lemma isCompact_coreFull : IsCompact G.coreFull := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  exact (isCompact_range G.D.sphere.core.continuous).image G.L.Ψ.contMDiff_fwd.continuous

lemma isCompact_coreOffPatch : IsCompact G.coreOffPatch := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hOpen : IsOpen {q : SphereS2 | q.1 ∈ G.L.patch₀ '' ball (0 : Euc 2) G.L.r_patch} :=
    swarmHGeom_germ_patch_open_S2 G.D.sphere G.D.regular G.L G.ΦW_disjoint_obstacle
  exact (hOpen.isClosed_compl.isCompact.image G.D.sphere.core.continuous).image
    G.L.Ψ.contMDiff_fwd.continuous

lemma coreFull_disjoint_obstacle : Disjoint G.coreFull (stage3WhitneyObstacle P Qv.Q.S.F') :=
  (Disjoint.union_left
    (G.D.sphere.disjoint_K.mono_left G.D.sphere.range_core_subset)
    (G.hClosedBall_obstacle.mono_left ball_subset_closedBall)).mono_left G.coreFull_subset_core_union_U

lemma coreFull_disjoint_collars (l : Qv.Q.S.κ) :
    Disjoint G.coreFull (Set.range (Qv.Q.S.outerCollar l).collarMap) :=
  (Disjoint.union_left
    ((G.D.avoids_collars l).mono_left G.D.sphere.range_core_subset)
    ((G.hClosedBall_collars l).mono_left ball_subset_closedBall)).mono_left G.coreFull_subset_core_union_U

lemma coreFull_disjoint_foreign_whitney_core (l : Qv.Q.S.κ) (hkl : k ≠ l) :
    Disjoint G.coreFull (Set.range (Qv.Q.S.whitney l).core) := by
  refine (Disjoint.union_left ?_ ((G.hClosedBall_foreign_core l hkl).mono_left ball_subset_closedBall)).mono_left
    G.coreFull_subset_core_union_U
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨y, hy⟩
  exact hkl (G.D.unique_whitney_hit l y q hy).1.symm

/-- **Unconditional off-patch own-core clearance**: `coreOffPatch` is 100% disjoint from
`Set.range (Qv.Q.S.whitney k).core`, proved via `L.hΨ_snd` and local injectivity of `whitney k`! -/
lemma coreOffPatch_disjoint_own_whitney_core :
    Disjoint G.coreOffPatch (Set.range (Qv.Q.S.whitney k).core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨q, hq_out, rfl⟩, rfl⟩ ⟨y, hy⟩
  by_cases hqW : G.D.sphere.core q ∈ G.L.Φ '' G.L.W_Φ
  · have hΨW : G.L.Ψ (G.D.sphere.core q) ∈ G.L.Φ '' G.L.W_Φ := G.L.hΨ_maps hqW
    have hΨU : G.L.Ψ (G.D.sphere.core q) ∈ G.U := G.ΦW_subset_U hΨW
    have hy_near : ‖(y : Euc 2) - G.x.1‖ < G.r_loc := by
      by_contra hfar
      push Not at hfar
      exact Set.disjoint_left.mp (G.hClosedBall_far_core.mono_left ball_subset_closedBall)
        hΨU (hy ▸ ⟨y, hfar, rfl⟩)
    rcases hqW with ⟨z, hzW, hzEq⟩
    rcases hΨW with ⟨w, hwW, hwEq⟩
    have hinv_eq : G.L.inv_Φ (G.L.Ψ (G.L.Φ z)) = w := by
      rw [hzEq, ← hwEq, G.L.hleft w hwW]
    have hw_ball : G.L.Φ w = (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (y.1, 0)) := by
      rw [hwEq, ← hy]
      exact ((Qv.Q.S.whitney k).extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rw [G.L.hΦ_eq] at hw_ball
    have hw_inj_mem : euc2ProdToEuc4 (G.x.1, 0) + w ∈ ball (euc2ProdToEuc4 (G.x.1, 0)) G.r_inj := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hwR : ‖w‖ < G.L.R_chart := mem_ball_zero_iff.mp (G.L.hW_sub hwW)
      have hRL : G.L.R_chart ≤ G.r_inj / 4 := G.R_chart_le_r_loc
      linarith [G.hr_inj_pos]
    have hy_inj_mem : euc2ProdToEuc4 (y.1, 0) ∈ ball (euc2ProdToEuc4 (G.x.1, 0)) G.r_inj := by
      rw [mem_ball, dist_eq_norm]
      have hsub : euc2ProdToEuc4 (y.1, (0 : Euc 2)) - euc2ProdToEuc4 (G.x.1, 0) =
          euc2ProdToEuc4 (y.1 - G.x.1, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub, norm_euc2ProdToEuc4_right_zero]
      have hy_near' : ‖(y : Euc 2) - G.x.1‖ < G.r_inj / 4 := hy_near
      linarith [G.hr_inj_pos]
    have hpt_eq := G.hW_inj hw_inj_mem hy_inj_mem hw_ball
    have hw_snd : euc4SndCLM w = 0 := by
      have hs := congrArg euc4SndCLM hpt_eq
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (G.x.1, 0) + w)).2 =
        (euc4ToEuc2Prod (euc2ProdToEuc4 (y.1, 0))).2 at hs
      have hadd_snd : (euc4ToEuc2Prod (euc2ProdToEuc4 (G.x.1, 0) + w)).2 = euc4SndCLM w := by
        ext i; fin_cases i <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4, euc4SndCLM]
      rw [hadd_snd, euc4ToEuc2Prod_euc2ProdToEuc4] at hs
      exact hs
    have hz_snd : euc4SndCLM z = 0 := by
      rw [← G.L.hΨ_snd z hzW, hinv_eq, hw_snd]
    have hz_norm : ‖euc4FstCLM z‖ < G.r_loc := by
      have hzR : ‖z‖ < G.L.R_chart := mem_ball_zero_iff.mp (G.L.hW_sub hzW)
      have hz_eq : z = euc2ProdToEuc4 (euc4FstCLM z, 0) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        change euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = _
        rw [hz_snd]
      rw [hz_eq, norm_euc2ProdToEuc4_right_zero] at hzR
      exact hzR.trans_le G.R_chart_le_r_loc
    have hxz_norm : ‖G.x.1 + euc4FstCLM z‖ ≤ 1 := by
      calc ‖G.x.1 + euc4FstCLM z‖ ≤ ‖G.x.1‖ + ‖euc4FstCLM z‖ := norm_add_le _ _
        _ ≤ ‖G.x.1‖ + G.r_loc := by linarith
        _ ≤ 1 := by dsimp only [r_loc]; linarith [G.hr_inj_one, G.hr_inj_pos]
    let yz : ClosedD2 := ⟨G.x.1 + euc4FstCLM z, mem_closedBall_zero_iff.mpr hxz_norm⟩
    have hcore_eq : (Qv.Q.S.whitney k).core yz = G.D.sphere.core q := by
      rw [← hzEq, G.L.hΦ_eq]
      have hz_add : euc2ProdToEuc4 (G.x.1, 0) + z =
          handleToEuc4 (yz, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        have hz_spl : z = euc2ProdToEuc4 (euc4FstCLM z, 0) := by
          conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
          change euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = _
          rw [hz_snd]
        rw [hz_spl]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, handleToEuc4, yz]
      rw [hz_add, (Qv.Q.S.whitney k).extMap_eq]
      rfl
    have hq_pole : q = swarmContractionHitPole := (G.D.unique_whitney_hit k yz q hcore_eq).2.2
    apply hq_out
    refine ⟨0, mem_ball_self G.L.hr_patch, ?_⟩
    rw [G.L.hpatch₀_0, hq_pole]
  · rw [G.L.hΨ_supp _ hqW] at hy
    have hq_pole : q = swarmContractionHitPole := (G.D.unique_whitney_hit k y q hy).2.2
    apply hq_out
    refine ⟨0, mem_ball_self G.L.hr_patch, ?_⟩
    rw [G.L.hpatch₀_0, hq_pole]

/-- **Unconditional own-base annulus clearance**: whenever `(ρ k).1 ≤ G.ρ_bound`, the
straightened annulus `(Qv.Q.S.whitney k).extMap (G.x.1 + v, u)` (`(ρ k).1 < ‖u‖ ≤ G.L.r_patch`,
`‖v‖ < G.a_ann`) is 100% disjoint from the own retained base `B.swarmRetainedBase ρ k`! -/
theorem annulus_disjoint_own_retainedBase
    {C : ∀ l : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q l}
    {δ : ∀ l : Qv.Q.S.κ, (C l).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ)
    (ρ : ∀ l : Qv.Q.S.κ, (B.base l).Thinning)
    (hρ_le : (ρ k).1 ≤ G.ρ_bound)
    {u v : Euc 2} (hu_lo : (ρ k).1 < ‖u‖) (hu_hi : ‖u‖ ≤ G.L.r_patch) (hv : ‖v‖ < G.a_ann) :
    (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G.x.1 + v, u)) ∉ B.swarmRetainedBase ρ k := by
  rintro ⟨_, ⟨p, _, rfl⟩, hEq⟩
  have hvu_R : ‖euc2ProdToEuc4 (v, u)‖ < G.L.R_chart := by
    have hle := norm_euc2ProdToEuc4_pair_le v u
    have ha : G.a_ann + G.L.r_patch < G.L.R_chart := by
      unfold a_ann; linarith [G.L.r_patch_lt_R_chart]
    linarith
  have hmemU : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G.x.1 + v, u)) ∈ G.U := by
    have hΦ : G.L.Φ (euc2ProdToEuc4 (v, u)) =
        (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (G.x.1 + v, u)) := by
      rw [G.L.hΦ_eq]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [← hΦ]
    exact G.L.hΦ_U _ (mem_ball_zero_iff.mpr hvu_R)
  by_cases hp_near : ‖(p.1 : Euc 2) - G.x.1‖ < G.r_loc
  · have hp_band : ‖(p.1 : Euc 2)‖ < B.a k := by
      have htri := norm_add_le ((p.1 : Euc 2) - G.x.1) G.x.1
      rw [sub_add_cancel] at htri
      have hp_near' : ‖(p.1 : Euc 2) - G.x.1‖ < G.r_inj / 4 := hp_near
      linarith [G.hr_inj_band, G.hr_inj_pos, (B.a_room k).1]
    have hF_eq : (B.base k).F (ρ k) (handleToEuc4 p) =
        (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (p.1.1, (ρ k).1 • p.2.1)) := by
      unfold P1ABaseFamily_piece.F handleToEuc4
      rw [Function.comp_apply, preparedThinMap_product_eq_v3,
        thinNormalScale_eq_rho (by linarith [(B.a_room k).2]) (by linarith)]
    rw [hF_eq] at hEq
    have h1_ball : euc2ProdToEuc4 (p.1.1, (ρ k).1 • p.2.1) ∈ ball (euc2ProdToEuc4 (G.x.1, 0)) G.r_inj := by
      rw [mem_ball, dist_eq_norm]
      have hsub : euc2ProdToEuc4 (p.1.1, (ρ k).1 • p.2.1) - euc2ProdToEuc4 (G.x.1, 0) =
          euc2ProdToEuc4 (p.1.1 - G.x.1, (ρ k).1 • p.2.1) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hle := norm_euc2ProdToEuc4_pair_le (p.1.1 - G.x.1) ((ρ k).1 • p.2.1)
      have hρ_norm : ‖(ρ k).1 • p.2.1‖ ≤ G.L.r_patch := by
        rw [norm_smul, Real.norm_of_nonneg (ρ k).2.1.le]
        exact (mul_le_of_le_one_right (ρ k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)).trans
          (hρ_le.trans G.ρ_bound_le_r_patch)
      have hp_near' : ‖(p.1 : Euc 2) - G.x.1‖ < G.r_inj / 4 := hp_near
      have hrp' : G.L.r_patch < G.r_inj / 4 := G.r_patch_lt_r_loc
      linarith [G.hr_inj_pos]
    have h2_ball : euc2ProdToEuc4 (G.x.1 + v, u) ∈ ball (euc2ProdToEuc4 (G.x.1, 0)) G.r_inj := by
      rw [mem_ball, dist_eq_norm]
      have hsub : euc2ProdToEuc4 (G.x.1 + v, u) - euc2ProdToEuc4 (G.x.1, 0) =
          euc2ProdToEuc4 (v, u) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hRL' : G.L.R_chart ≤ G.r_inj / 4 := G.R_chart_le_r_loc
      linarith [G.hr_inj_pos]
    have hpt := G.hW_inj h1_ball h2_ball hEq
    have hu_eq : (ρ k).1 • p.2.1 = u := by
      have hs := congrArg euc4SndCLM hpt
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hs
    have hu_le : ‖u‖ ≤ (ρ k).1 := by
      rw [← hu_eq, norm_smul, Real.norm_of_nonneg (ρ k).2.1.le]
      exact mul_le_of_le_one_right (ρ k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
    linarith
  · push Not at hp_near
    by_cases hp_band : B.a k ≤ ‖(p.1 : Euc 2)‖
    · have hρ1 : (ρ k).1 ≤ 1 := (ρ k).2.2.trans (B.base k).ρmax_le
      let c : ℝ := thinNormalScale (ρ k).1 (2 * B.a k) (2 * ‖(p.1 : Euc 2)‖)
      have hc0 : 0 ≤ c := (ρ k).2.1.le.trans (thinNormalScale_bounds hρ1 _).1
      have hc1 : c ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      let q' : StandardHandle := (p.1, ⟨c • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0]
        exact (mul_le_of_le_one_right hc0 (mem_closedBall_zero_iff.mp p.2.2)).trans hc1⟩)
      have hF_eq : (B.base k).F (ρ k) (handleToEuc4 p) = (Qv.Q.S.whitney k).framing q' := by
        unfold P1ABaseFamily_piece.F handleToEuc4
        rw [Function.comp_apply, preparedThinMap_product_eq_v3]
        exact (Qv.Q.S.whitney k).extMap_eq q'
      rw [hF_eq] at hEq
      have hmemBand : (Qv.Q.S.whitney k).framing q' ∈
          (Qv.Q.S.whitney k).framing '' {q : StandardHandle | Qv.Q.bandStart k ≤ ‖(q.1 : Euc 2)‖} :=
        ⟨q', (B.a_room k).1.le.trans hp_band, rfl⟩
      exact Set.disjoint_left.mp G.hClosedBall_band
        (ball_subset_closedBall (hEq ▸ hmemU)) hmemBand
    · push Not at hp_band
      have hF_eq : (B.base k).F (ρ k) (handleToEuc4 p) =
          (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (p.1.1, (ρ k).1 • p.2.1)) := by
        unfold P1ABaseFamily_piece.F handleToEuc4
        rw [Function.comp_apply, preparedThinMap_product_eq_v3,
          thinNormalScale_eq_rho (by linarith [(B.a_room k).2]) (by linarith)]
      rw [hF_eq] at hEq
      exact G.hFar_clear (ρ k).1 (ρ k).2.1 (hρ_le.trans G.ρ_bound_le_ρ_far) p.1 p.2 hp_near
        (ball_subset_closedBall (hEq ▸ hmemU))

end SwarmV4PreparedDualGerm

/-- **Unconditional Prepared Dual Germ Constructor**:
From `Qv` and `hLift` alone (and an optional open neighborhood constraint `U_req` around `Qv.Q.q k`),
constructs `SwarmV4PreparedDualGerm Qv k` with `ball (Qv.Q.q k) ε_q ⊆ U_req`. -/
theorem exists_swarmV4PreparedDualGerm_in
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq Qv) (k : Qv.Q.S.κ)
    {U_req : Set M} (hU_req_open : IsOpen U_req) (hq_req : Qv.Q.q k ∈ U_req) :
    ∃ G : SwarmV4TwoRoundDualGerm Qv k, G.U ⊆ U_req := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  obtain ⟨D⟩ := exists_swarm_contraction_on_v4 Qv hLift k
  obtain ⟨x, hx_eq, hx_pos, hx_band, hx_unique⟩ := Qv.Q.private_hit_room k
  obtain ⟨r_inj, hr_inj_pos, hr_inj_band, hr_inj_one, hW_inj⟩ :=
    swarmHGeom_whitney_local_inj Qv k hx_band
  -- Five closed obstacles automatically avoided by `Qv.Q.q k`:
  let C_col : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  have hC_col_cl : IsClosed C_col :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  let C_for : Set M := ⋃ l : {l : Qv.Q.S.κ // k ≠ l}, Set.range (Qv.Q.S.whitney l.1).core
  have hC_for_cl : IsClosed C_for :=
    ((Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
  let C_band : Set M :=
    (Qv.Q.S.whitney k).framing '' {p : StandardHandle | Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖}
  have hC_band_cl : IsClosed C_band :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      (Qv.Q.S.whitney k).framing.continuous).isClosed
  let C_far : Set M :=
    (Qv.Q.S.whitney k).core '' {y : ClosedD2 | r_inj / 4 ≤ ‖(y : Euc 2) - x.1‖}
  have hC_far_cl : IsClosed C_far :=
    ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
      (Qv.Q.S.whitney k).core.continuous).isClosed
  let C_bad : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪ C_col ∪ C_for ∪ C_band ∪ C_far
  have hC_bad_cl : IsClosed C_bad :=
    (((Qv.Q.S.isClosed_obstacleW.union hC_col_cl).union hC_for_cl).union hC_band_cl).union hC_far_cl
  have hq_not_bad : Qv.Q.q k ∉ C_bad := by
    rintro ((((hObs | hCol) | hFor) | hBand) | hFar)
    · exact Set.disjoint_left.mp D.sphere.disjoint_K
        (D.sphere.range_core_subset ⟨swarmContractionHitPole, D.hit_eq⟩) hObs
    · rcases mem_iUnion.mp hCol with ⟨l, hl⟩
      exact Set.disjoint_left.mp (D.avoids_collars l)
        (D.sphere.range_core_subset ⟨swarmContractionHitPole, D.hit_eq⟩) hl
    · rcases mem_iUnion.mp hFor with ⟨⟨l, hkl⟩, ⟨y, hy⟩⟩
      exact hkl (congrArg Prod.fst (hx_unique l y hy)).symm
    · rcases hBand with ⟨p, hp_band, hp_eq⟩
      change Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖ at hp_band
      by_cases hp2 : (p.2 : Euc 2) = 0
      · have hp_core : (Qv.Q.S.whitney k).core p.1 = Qv.Q.q k := by
          have hp0 : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp2)
          rw [← hp_eq, hp0]; rfl
        have hpx : p.1 = x := congrArg Prod.snd (hx_unique k p.1 hp_core)
        rw [hpx] at hp_band
        linarith
      · have hfr : (Qv.Q.S.whitney k).framing p =
            (Qv.Q.S.whitney k).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          hp_eq.trans hx_eq.symm
        have heq := Qv.Q.band_regular_injective k p (x, ⟨0, mem_closedBall_self zero_le_one⟩)
          (Or.inr hp_band) (Or.inl rfl) (Or.inl hp2) hfr
        exact hp2 (congrArg (fun q : StandardHandle => (q.2 : Euc 2)) heq)
    · rcases hFar with ⟨y, hy_far, hy_eq⟩
      change r_inj / 4 ≤ ‖(y : Euc 2) - x.1‖ at hy_far
      have hyx : y = x := congrArg Prod.snd (hx_unique k y hy_eq)
      rw [hyx, sub_self, norm_zero] at hy_far
      linarith
  obtain ⟨U_small, hU_small_open, hq_small, hU_small_diam⟩ :=
    swarmHGeom_exists_point_small_open P.continuous_r P.proper_r (swarmHGeomPieceRadius η_fill) (Qv.Q.q k)
  let W_open : Set M := C_badᶜ ∩ U_small ∩ U_req
  have hW_open : IsOpen W_open := (hC_bad_cl.isOpen_compl.inter hU_small_open).inter hU_req_open
  obtain ⟨ε₀, hε₀_pos, hBε₀⟩ := Metric.isOpen_iff.mp hW_open (Qv.Q.q k) ⟨⟨hq_not_bad, hq_small⟩, hq_req⟩
  let ε_q : ℝ := ε₀ / 2
  have hε_q_pos : 0 < ε_q := half_pos hε₀_pos
  have hCB_W : closedBall (Qv.Q.q k) ε_q ⊆ W_open :=
    (closedBall_subset_ball (half_lt_self hε₀_pos)).trans hBε₀
  have hCB_not_bad : Disjoint (closedBall (Qv.Q.q k) ε_q) C_bad :=
    Set.disjoint_left.mpr fun z hz => (hCB_W hz).1.1
  -- Build straightening germ `L` inside `ball (Qv.Q.q k) ε_q`:
  obtain ⟨L⟩ := swarmHGeom_exists_germ_for_fixed_sphere Qv k D hx_eq hx_unique
    isOpen_ball (mem_ball_self hε_q_pos)
  -- Positive far-core normal margin `ρ_far > 0` keeping far Whitney points outside `closedBall (q k) ε_q`:
  let Y_far : Set ClosedD2 := {y : ClosedD2 | r_inj / 4 ≤ ‖(y : Euc 2) - x.1‖}
  have hY_far_cpt : IsCompact Y_far :=
    (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact
  have hpre_open : IsOpen ((fun p : ClosedD2 × ClosedD2 => (Qv.Q.S.whitney k).framing p) ⁻¹'
      (closedBall (Qv.Q.q k) ε_q)ᶜ) :=
    isClosed_closedBall.isOpen_compl.preimage (Qv.Q.S.whitney k).framing.continuous
  let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have htube : Y_far ×ˢ ({v0} : Set ClosedD2) ⊆
      (fun p : ClosedD2 × ClosedD2 => (Qv.Q.S.whitney k).framing p) ⁻¹'
        (closedBall (Qv.Q.q k) ε_q)ᶜ := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    rw [mem_singleton_iff] at hv; subst hv
    intro hmem
    exact Set.disjoint_left.mp hCB_not_bad hmem (Or.inr ⟨y, hy, rfl⟩)
  obtain ⟨U_t, V_t, _, hVt_open, hY_Ut, hv0_Vt, hUV_t⟩ :=
    generalized_tube_lemma hY_far_cpt isCompact_singleton hpre_open htube
  obtain ⟨r_t, hr_t_pos, hB_rt⟩ := Metric.isOpen_iff.mp hVt_open v0 (hv0_Vt (mem_singleton v0))
  let ρ_far : ℝ := min 1 (r_t / 2)
  have hρ_far_pos : 0 < ρ_far := lt_min zero_lt_one (half_pos hr_t_pos)
  have hFar_clear : ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ_far →
      ∀ (y : ClosedD2) (w : ClosedD2), r_inj / 4 ≤ ‖(y : Euc 2) - x.1‖ →
        (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (y.1, ρ' • w.1)) ∉ closedBall (Qv.Q.q k) ε_q := by
    intro ρ' hρ'0 hρ'le y w hy
    have hρ'1 : ρ' ≤ 1 := hρ'le.trans (min_le_left _ _)
    let w' : ClosedD2 := ⟨ρ' • w.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ'0.le]
      exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp w.2)).trans hρ'1⟩
    have hEq : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (y.1, ρ' • w.1)) =
        (Qv.Q.S.whitney k).framing (y, w') := (Qv.Q.S.whitney k).extMap_eq (y, w')
    rw [hEq]
    refine hUV_t ⟨hY_Ut hy, hB_rt ?_⟩
    rw [mem_ball, Subtype.dist_eq, dist_zero_right]
    change ‖ρ' • w.1‖ < r_t
    rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
    have hlt : ρ' < r_t := hρ'le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_t_pos))
    exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp w.2)).trans_lt hlt
  -- Controlled open neighborhood `O` of the straightened contraction core `L.Ψ '' range D.sphere.core`:
  have hU_small : HasControlDiameter r (swarmHGeomPieceRadius η_fill) (ball (Qv.Q.q k) ε_q) :=
    hU_small_diam.mono (ball_subset_closedBall.trans (hCB_W.trans fun _ h => h.1.2))
  have hCore_piece : HasControlDiameter r (swarmHGeomPieceRadius η_fill) (Set.range D.sphere.core) :=
    hasControlDiameter_mono_radius (swarmHGeom_twoRound_loopFill_le_pieceRadius η_fill)
      (D.framing_small.mono D.sphere.range_core_subset)
  have hUnion_core : HasControlDiameter r (swarmHGeomCoreRadius η_fill)
      (Set.range D.sphere.core ∪ ball (Qv.Q.q k) ε_q) := by
    have hStar := hasControlDiameter_star_union (ι := Unit) (ε := swarmHGeomCoreRadius η_fill)
      hCore_piece (fun _ => hU_small)
      (fun _ => ⟨Qv.Q.q k, ⟨swarmContractionHitPole, D.hit_eq⟩, mem_ball_self hε_q_pos⟩)
    exact hStar.mono (union_subset subset_union_left (fun z hz => Or.inr (mem_iUnion.mpr ⟨(), hz⟩)))
  have hC_sub : L.Ψ '' Set.range D.sphere.core ⊆ Set.range D.sphere.core ∪ ball (Qv.Q.q k) ε_q := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyW : y ∈ L.Φ '' L.W_Φ
    · rcases L.hΨ_maps hyW with ⟨z, hz, hEq⟩
      exact Or.inr (hEq ▸ L.hΦ_U z (L.hW_sub hz))
    · rw [L.hΨ_supp y hyW]; exact Or.inl hy
  have hC_cpt : IsCompact (L.Ψ '' Set.range D.sphere.core) :=
    (isCompact_range D.sphere.core.continuous).image L.Ψ.contMDiff_fwd.continuous
  obtain ⟨O, hO_open, hO_sub, hO_small⟩ :=
    swarmHGeom_exists_controlled_open_nbhd P.continuous_r P.proper_r hC_cpt (hUnion_core.mono hC_sub)
  refine ⟨{
    D := D
    x := x
    hx_eq := hx_eq
    hx_pos := hx_pos
    hx_band := hx_band
    hx_unique := hx_unique
    r_inj := r_inj
    hr_inj_pos := hr_inj_pos
    hr_inj_band := hr_inj_band
    hr_inj_one := hr_inj_one
    hW_inj := hW_inj
    ε_q := ε_q
    hε_q_pos := hε_q_pos
    hClosedBall_obstacle := hCB_not_bad.mono_right
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    hClosedBall_collars := fun l => hCB_not_bad.mono_right
      ((subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) l).trans
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
    hClosedBall_foreign_core := fun l hkl => hCB_not_bad.mono_right
      ((subset_iUnion (fun m : {m : Qv.Q.S.κ // k ≠ m} => Set.range (Qv.Q.S.whitney m.1).core)
        ⟨l, hkl⟩).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left)))
    hClosedBall_band := hCB_not_bad.mono_right (subset_union_right.trans subset_union_left)
    hClosedBall_far_core := hCB_not_bad.mono_right subset_union_right
    L := L
    ρ_far := ρ_far
    hρ_far_pos := hρ_far_pos
    hFar_clear := hFar_clear
    O := O
    hO_open := hO_open
    hO_contains := fun q => hO_sub ⟨D.sphere.core q, ⟨q, rfl⟩, rfl⟩
    hO_small := hO_small },
    ball_subset_closedBall.trans (hCB_W.trans fun _ h => h.2)⟩

/-- Unconditional global prepared dual germ family across all `k : Qv.Q.S.κ`. -/
theorem exists_swarmV4PreparedDualGerm
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq Qv) :
    Nonempty (∀ k : Qv.Q.S.κ, SwarmV4TwoRoundDualGerm Qv k) := by
  classical
  have h : ∀ k : Qv.Q.S.κ, Nonempty (SwarmV4TwoRoundDualGerm Qv k) := fun k => by
    obtain ⟨G, _⟩ := exists_swarmV4PreparedDualGerm_in Qv hLift k isOpen_univ (mem_univ _)
    exact ⟨G⟩
  exact ⟨fun k => Classical.choice (h k)⟩

end PreparedGerm

/-! ## Section 4: Global Locally-Finite Closed Dual Obstacles -/

section GlobalDualObstacles

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius} {ε_O : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- The family of straightened contraction cores `k ↦ (G_germ k).coreFull` is locally finite. -/
theorem swarmV4PreparedDualGerm_coreFull_lf
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O) :
    LocallyFinite (fun k => (G_germ k).coreFull) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hSmall (k : Qv.Q.S.κ) : HasControlDiameter r ε_O (G_germ k).coreFull :=
    (G_germ k).hO_small.mono (by rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩; exact (G_germ k).hO_contains q)
  refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.S.whitney_lf ?_
  intro R
  obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic ε_O R
  refine ⟨R + L, ?_⟩
  intro k z hz hrz
  have hqW : Qv.Q.q k ∈ Set.range (Qv.Q.S.whitney k).framing :=
    (Qv.Q.S.whitney k).range_core_subset ⟨(G_germ k).x, (G_germ k).hx_eq⟩
  have hdist_lt := (hSmall k z hz (Qv.Q.q k) (G_germ k).hit_mem_coreFull).le.trans (hL _ hrz)
  have hdist : |(r z).1 - (r (Qv.Q.q k)).1| ≤ L := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hdist_lt
  exact ⟨Qv.Q.q k, hqW, by linarith [(abs_le.mp hdist).1]⟩

/-- The global union of ALL straightened contraction cores across every `k : Qv.Q.S.κ`. -/
def swarmV4DualObstacleAll
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O) : Set M :=
  ⋃ k : Qv.Q.S.κ, (G_germ k).coreFull

/-- For a fixed index `k`, the combined obstacle of the own off-patch straightened contraction core
and ALL foreign full straightened contraction cores. -/
def swarmV4DualObstacleExcept
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O) (k : Qv.Q.S.κ) : Set M :=
  (G_germ k).coreOffPatch ∪ ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, (G_germ m.1).coreFull

theorem isClosed_swarmV4DualObstacleAll
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O) :
    IsClosed (swarmV4DualObstacleAll G_germ) :=
  (swarmV4PreparedDualGerm_coreFull_lf G_germ).isClosed_iUnion fun k =>
    (G_germ k).isCompact_coreFull.isClosed

theorem isClosed_swarmV4DualObstacleExcept
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O) (k : Qv.Q.S.κ) :
    IsClosed (swarmV4DualObstacleExcept G_germ k) :=
  (G_germ k).isCompact_coreOffPatch.isClosed.union
    (((swarmV4PreparedDualGerm_coreFull_lf G_germ).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => (G_germ m.1).isCompact_coreFull.isClosed)

theorem swarmV4DualObstacleExcept_disjoint_whitney_core
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O) (k : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.whitney k).core) (swarmV4DualObstacleExcept G_germ k) :=
  Disjoint.union_right
    (G_germ k).coreOffPatch_disjoint_own_whitney_core.symm
    (disjoint_iUnion_right.mpr fun m =>
      ((G_germ m.1).coreFull_disjoint_foreign_whitney_core k m.2).symm)

theorem swarmV4DualObstacleExcept_disjoint_protected_band
    {Qv : P1APreparedStage3Output_v4 η P}
    (G_germ : ∀ k : Qv.Q.S.κ, SwarmV4PreparedDualGerm Qv k ε_O) (k : Qv.Q.S.κ) :
    Disjoint
      ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
      (swarmV4DualObstacleExcept G_germ k) := by
  have hSub := Qv.Q.protected_band_subset_collar k
  refine Disjoint.union_right
    (((G_germ k).coreFull_disjoint_collars k).mono (G_germ k).coreOffPatch_subset_coreFull hSub).symm ?_
  exact disjoint_iUnion_right.mpr fun m =>
    (((G_germ m.1).coreFull_disjoint_collars k).mono_right hSub).symm

end GlobalDualObstacles

#print axioms swarmHGeom_twoRound_loopFill_le_pieceRadius
#print axioms swarmHGeom_exists_controlled_open_nbhd
#print axioms swarmHGeom_germ_R_chart_le
#print axioms swarmHGeom_germ_patch_open_S2
#print axioms SwarmV4PreparedDualGerm.coreOffPatch_disjoint_own_whitney_core
#print axioms SwarmV4PreparedDualGerm.annulus_disjoint_own_retainedBase
#print axioms exists_swarmV4PreparedDualGerm_in
#print axioms exists_swarmV4PreparedDualGerm
#print axioms swarmV4PreparedDualGerm_coreFull_lf
#print axioms isClosed_swarmV4DualObstacleAll
#print axioms isClosed_swarmV4DualObstacleExcept
#print axioms swarmV4DualObstacleExcept_disjoint_whitney_core
#print axioms swarmV4DualObstacleExcept_disjoint_protected_band

end Poincare4DModern.Core
