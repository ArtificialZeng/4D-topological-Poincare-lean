import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7A_Pass2BCInAndSlabDisc4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02C2_MonotoneStage1Handoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_74_CompactGuardPreservingPass1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C2_NarrowShellPass2A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06C7B: Monotone-Entry Compact-Guard Stage-1 Handoff & Exact Round-1 Separation
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7B_MonotoneCompactGuardSep4D`)

Combines already-compiled `.olean` engines strictly under the exclusive `S24C_06C*` prefix:
- `Sub24Prot_02C2.sub24Prot_exists_monotone_stage1_handoff_V3` (monotone two-shell halfway Stage-1 handoff),
- `Cdx24P2_69/72/74` (compact annular radial guards, Pass 0, and guard-preserving Pass 1),
- `Sub24_06C2.sub24_pass2A_rawFamily_narrowShell` (opaque-puncture-proof Pass 2A at `c_out = 1 / 256`),
- `S24C_06C7A.s24c_06c7a_pass2B_rawFamily_to_exact_sep_cIn` (`c_in = 1 / 512`-guarded Pass 2B),
- A 15-line convexity + IVT lemma discharging `hPar_disj` at `c_in = 1 / 512` directly from
  `Sub24ProtStage1HalfwayNeck.firstHalf_avoid_512`!

Exports **`s24c_06c7b_exists_monotone_S1_and_exact_sep`**: given `(Qv, hLift, hEx : Sub24ProtStage3Extra)`
and pre-Stage-1 `(outCaps, probe, sph₀, ε, Z_extra)`, produces `(S1, hClearV3_CL)` together with an
unconditional builder producing literal `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)`
for every `(Z_slab, C0, B)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Inner `1 / 512` Convex Quarter Guard & Halfway-Neck Seam Exclusion -/

section Guard512AndHalfway

/-- Exact compact convex quarter-chart preimage of `sub24NarrowClosedShellUnionC Qv (1 / 512)`. -/
def s24cConvexQuarterGuard512 : Set (Euc 2) :=
  {u : Euc 2 | ‖u‖ ^ 2 ≤ (25 / 128 : ℝ) ∧ 0 ≤ u 0 - u 1 ∧ u 0 - u 1 ≤ (5 / 128 : ℝ)}

lemma s24c_convexQuarterGuard512_sub_256 :
    s24cConvexQuarterGuard512 ⊆ cdx24P2ConvexQuarterGuard :=
  fun _ hu => ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩

lemma s24c_convexQuarterGuard512_compact : IsCompact s24cConvexQuarterGuard512 := by
  have hcl : IsClosed s24cConvexQuarterGuard512 := by
    unfold s24cConvexQuarterGuard512
    exact (isClosed_le (continuous_norm.pow 2) continuous_const).inter
      ((isClosed_le continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).inter
       (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous) continuous_const))
  exact cdx24P2_convexQuarterGuard_compact.of_isClosed_subset hcl s24c_convexQuarterGuard512_sub_256

lemma s24c_convexQuarterGuard512_convex : Convex ℝ s24cConvexQuarterGuard512 := by
  intro x hx y hy a b ha hb hab
  have h256 := cdx24P2_convexQuarterGuard_convex
    (s24c_convexQuarterGuard512_sub_256 hx) (s24c_convexQuarterGuard512_sub_256 hy) ha hb hab
  refine ⟨h256.1, h256.2.1, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]

lemma s24c_zero_mem_convexQuarterGuard512 : (0 : Euc 2) ∈ s24cConvexQuarterGuard512 :=
  ⟨by simp; norm_num, by simp, by simp; norm_num⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact Whitney-core contact characterization for `sub24NarrowClosedShellUnionC Qv (1 / 512)`. -/
lemma s24c_narrowShell512_core_contact_iff
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (D_q : EmbeddedDisc2D)
    (hCover : ∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l → x.1 ∈ D_q.openImg)
    (hChart : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      discCoreMap4D (Qv.Q.S.whitney l) (D_q.φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (cdx24P2QuarterModel u))
    (x : ClosedD2) :
    (Qv.Q.S.whitney l).core x ∈ sub24NarrowClosedShellUnionC Qv (1 / 512) ↔
      x.1 ∈ D_q.φ '' s24cConvexQuarterGuard512 := by
  constructor
  · intro h512
    have h256 : (Qv.Q.S.whitney l).core x ∈ sub24NarrowClosedShellUnion Qv :=
      sub24_narrowClosedShellUnionC_mono Qv (by norm_num : (1 / 512 : ℝ) ≤ 1 / 256) h512
    obtain ⟨u, hu256, hux⟩ :=
      (cdx24P2_narrowShell_core_contact_iff_convexGuard hLift l D_q hCover hChart x).mp h256
    have hu2 : ‖u‖ < 2 := by nlinarith [hu256.1, norm_nonneg u]
    rcases Set.mem_iUnion.mp h512 with ⟨m, z, hz, hEq⟩
    by_cases hml : m = l
    · subst hml
      have hcore_u : (Qv.Q.S.whitney m).core x = (Qv.Q.cornerChart m).chart.scaledEmbed (cdx24P2QuarterModel u) := by
        rw [← discCoreMap4D_eq_core, ← hux, hChart u (mem_ball_zero_iff.mpr hu2)]
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2 hz.1))
      have hzu : cdx24P2QuarterModel u = z :=
        (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
          (cdx24P2_quarterModel_mem_closedBall4 hu2) hz4 (hcore_u.symm.trans hEq.symm)
      obtain ⟨hF, hS⟩ := cdx24P2_quarterModel_norms hu2
      have hdiff := hz.2
      rw [← hzu, hF, hS] at hdiff
      exact ⟨u, ⟨hu256.1, hu256.2.1, by linarith⟩, hux⟩
    · exfalso
      have hcar : (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier m := by
        rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
        exact ⟨z, hz.1.1, hEq⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hml)
        hcar ⟨x, rfl⟩
  · rintro ⟨u, hu, hux⟩
    have hu2 : ‖u‖ < 2 := by nlinarith [hu.1, norm_nonneg u]
    have hns := cdx24P2_quarterGuard_mem_narrowShell (s24c_convexQuarterGuard512_sub_256 hu)
    obtain ⟨hF, hS⟩ := cdx24P2_quarterModel_norms hu2
    have hEq := hChart u (mem_ball_zero_iff.mpr hu2)
    rw [hux, discCoreMap4D_eq_core] at hEq
    exact Set.mem_iUnion.mpr ⟨l, cdx24P2QuarterModel u, ⟨hns.1, by rw [hF, hS]; linarith [hu.2.2]⟩, hEq.symm⟩

/-- Every point `u_j : Euc 2` has a distinct witness `w_int ∈ s24cConvexQuarterGuard512` with
`D_q.φ w_int ≠ u_j`. -/
lemma s24c_exists_distinct_pt_guard512 (D_q : EmbeddedDisc2D) (u_j : Euc 2) :
    ∃ w_int ∈ s24cConvexQuarterGuard512, D_q.φ w_int ≠ u_j := by
  let wa : Euc 2 := WithLp.toLp 2 ![(1 / 100 : ℝ), -(1 / 100 : ℝ)]
  let wb : Euc 2 := WithLp.toLp 2 ![(1 / 200 : ℝ), -(1 / 200 : ℝ)]
  have hwa : wa ∈ s24cConvexQuarterGuard512 := by
    refine ⟨?_, by simp [wa], by simp [wa]; norm_num⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [wa]; norm_num
  have hwb : wb ∈ s24cConvexQuarterGuard512 := by
    refine ⟨?_, by simp [wb], by simp [wb]; norm_num⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [wb]; norm_num
  have hwa2 : wa ∈ Metric.ball (0 : Euc 2) 2 := by
    rw [mem_ball_zero_iff]; nlinarith [hwa.1, norm_nonneg wa]
  have hwb2 : wb ∈ Metric.ball (0 : Euc 2) 2 := by
    rw [mem_ball_zero_iff]; nlinarith [hwb.1, norm_nonneg wb]
  by_cases ha : D_q.φ wa = u_j
  · refine ⟨wb, hwb, fun hb => ?_⟩
    have hEq : wa = wb := by
      have := congrArg D_q.φ_inv (ha.trans hb.symm)
      rwa [D_q.left_inv wa hwa2, D_q.left_inv wb hwb2] at this
    have h0 := congrArg (fun v : Euc 2 => v 0) hEq
    simp [wa, wb] at h0
  · exact ⟨wa, hwa, ha⟩

/-- **Convexity + IVT Seam Exclusion**: under `Sub24ProtStage1HalfwayNeck`, every `.parallelTorus`
puncture `(l, j)` with `(S1.δ l).1 j < dist (D_q.φ w_int) ((S1.C l).u j)` avoids
`D_q.φ '' s24cConvexQuarterGuard512`! -/
lemma s24c_06c7b_parTorus_not_mem_guard512
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (l : Qv.Q.S.κ) (D_q : EmbeddedDisc2D)
    (hDsmall : D_q.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    (hCover : ∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l → x.1 ∈ D_q.openImg)
    (hChart : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      discCoreMap4D (Qv.Q.S.whitney l) (D_q.φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (cdx24P2QuarterModel u))
    (j : Fin (S1.C l).g) (hPar : S1.isParTorus l j)
    {w_int : Euc 2} (hw_int : w_int ∈ s24cConvexQuarterGuard512)
    (hδ_lt : (S1.δ l).1 j < dist (D_q.φ w_int) ((S1.C l).u j)) :
    (S1.C l).u j ∉ D_q.φ '' s24cConvexQuarterGuard512 := by
  rintro ⟨w_j, hw_j, hEq_j⟩
  let seg : ℝ → Euc 2 := fun t => (1 - t) • w_j + t • w_int
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ s24cConvexQuarterGuard512 := fun t ht =>
    s24c_convexQuarterGuard512_convex hw_j hw_int (by linarith [ht.2]) ht.1 (by ring)
  have hseg_b2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ Metric.ball (0 : Euc 2) 2 := fun t ht => by
    rw [mem_ball_zero_iff]; nlinarith [(hseg_mem t ht).1, norm_nonneg (seg t)]
  let g : ℝ → ℝ := fun t => dist (D_q.φ (seg t)) ((S1.C l).u j)
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_id.dist continuous_const).comp_continuousOn
      (D_q.cd_φ.continuousOn.comp hseg_cont.continuousOn hseg_b2)
  have hg0 : g 0 = 0 := by simp [g, seg, hEq_j]
  have hg1 : g 1 = dist (D_q.φ w_int) ((S1.C l).u j) := by simp [g, seg]
  have hδ_mem : (S1.δ l).1 j ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]; exact ⟨((S1.C l).size_pos (S1.δ l) j).le, hδ_lt.le⟩
  obtain ⟨t₀, ht₀, hgt₀⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont hδ_mem
  let u_s : Euc 2 := D_q.φ (seg t₀)
  have hu_dist : ‖u_s - (S1.C l).u j‖ = (S1.δ l).1 j := by simpa [g, dist_eq_norm, u_s] using hgt₀
  have hu_lt716 : ‖u_s‖ < 7 / 16 :=
    mem_ball_zero_iff.mp (hDsmall (D_q.maps_to ▸ ⟨seg t₀, hseg_b2 t₀ ht₀, rfl⟩))
  let x_s : ClosedD2 := ⟨u_s, mem_closedBall_zero_iff.mpr (by linarith)⟩
  have hcore_512 : (Qv.Q.S.whitney l).core x_s ∈ sub24NarrowClosedShellUnionC Qv (1 / 512) :=
    (s24c_narrowShell512_core_contact_iff hLift l D_q hCover hChart x_s).mpr ⟨seg t₀, hseg_mem t₀ ht₀, rfl⟩
  have hδpos : 0 < (S1.δ l).1 j := (S1.C l).size_pos (S1.δ l) j
  let z_s : BoundaryS1 := ⟨((S1.δ l).1 j)⁻¹ • (u_s - (S1.C l).u j), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδpos.le),
      hu_dist, inv_mul_cancel₀ hδpos.ne']⟩
  have hu_eq : (S1.C l).u j + (S1.δ l).1 j • z_s.1 = u_s := by
    change (S1.C l).u j + (S1.δ l).1 j • (((S1.δ l).1 j)⁻¹ • (u_s - (S1.C l).u j)) = u_s
    rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
  let sp := (S1.t l).seamParam j z_s
  let θ_s : BoundaryS1 := sp.1.1
  let φ_s : BoundaryS1 := sp.1.2
  have hbd : (θ_s, φ_s) ∈ torusPuncturedBdry := sp.2
  let p_att : attachingRegion :=
    ⟨(⟨z_s.1, Metric.sphere_subset_closedBall z_s.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), z_s.2⟩
  have hglue := (S1.t l).hseam_glue j p_att
  change (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z_s.1, 0)) =
      (S1.t l).torusMap j (torusThickMap θ_s.1 φ_s.1 0) at hglue
  rw [hu_eq] at hglue
  have hbase_core : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s, 0)) = (Qv.Q.S.whitney l).core x_s := by
    change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u_s, 0))) = _
    rw [preparedThinMap_product_eq_v3, smul_zero]
    exact (Qv.Q.S.whitney l).extMap_eq (x_s, ⟨0, mem_closedBall_self zero_le_one⟩)
  let z_tor : Euc4 := torusThickMap θ_s.1 φ_s.1 0
  have hbd_eq : ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hbd
  have hneck := (cdx24P2_neck516_iff_angular θ_s φ_s ⟨0, mem_closedBall_self zero_le_one⟩).mpr
    ⟨by change (1 / 16 : ℝ) ≤ _; linarith, by rw [hbd_eq]; norm_num⟩
  have hq_sq : ‖(euc4ToEuc2Prod (torusChordInv z_tor)).1‖ ^ 2 = 1 / 16 := by
    have h1 := torusChordInv_fst_norm_sq hneck.2.1
    obtain ⟨hθ, hφ, _, _⟩ := torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp θ_s.2) (mem_sphere_zero_iff_norm.mp φ_s.2)
      (by simp : |(0 : Euc 2) 0| < 2) (by simp : |(0 : Euc 2) 1| < 2)
    rw [hθ, hφ] at h1
    exact h1.trans hbd_eq
  have hq_le : ‖(euc4ToEuc2Prod (torusChordInv z_tor)).1‖ ≤ 9 / 32 := by
    nlinarith [hq_sq, norm_nonneg (euc4ToEuc2Prod (torusChordInv z_tor)).1]
  have hnot := hHalfway.firstHalf_avoid_512 l j hPar z_tor hneck.1 hneck.2.1 hq_le
  exact hnot (hglue ▸ hbase_core ▸ hcore_512)

/-- Extracts `hLo_clear` (`c_in = 1 / 512`) and `hHi_in_out` (`c_out = 1 / 256`) directly from
`Sub24ProtStage1HalfwayNeck` and `V0Stage1ClearV3_ClosedLoc`. -/
lemma s24c_06c7b_halfway_hLo_hHi
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1) :
    (∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
    (∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv (1 / 256)) := by
  constructor
  · intro l j hPar θ φ v hq hQle
    have hneck := (cdx24P2_neck516_iff_angular θ φ v).mpr ⟨hq, by linarith⟩
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    obtain ⟨hθ, hφ, _, _⟩ := torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv1).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv1).trans_lt (by norm_num))
    have hsq := torusChordInv_fst_norm_sq hneck.2.1
    rw [hθ, hφ] at hsq
    have hq_le : ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ ≤ 9 / 32 := by
      nlinarith [hsq, hQle, norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1]
    exact hHalfway.firstHalf_avoid_512 l j hPar _ hneck.1 hneck.2.1 hq_le
  · rintro l j hPar _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQge, hv⟩, rfl⟩, rfl⟩
    let vD : ClosedD2 := ⟨v, hv⟩
    have hq_mem : (θ, φ) ∈ torusPunctured2D := by
      show (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      have h' : (9 / 32 : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hQge
      linarith
    have hz_mod : torusThickMap θ.1 φ.1 vD.1 ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), vD), ⟨hq_mem, Set.mem_univ _⟩, rfl⟩
    by_cases hlt : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < (5 / 16 : ℝ) ^ 2
    · have hneck := (cdx24P2_neck516_iff_angular θ φ vD).mpr ⟨hq_mem, hlt⟩
      have hv1 : ‖vD.1‖ ≤ 1 := mem_closedBall_zero_iff.mp vD.2
      obtain ⟨hθ, hφ, _, _⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vD.1 0).trans hv1).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vD.1 1).trans hv1).trans_lt (by norm_num))
      have hsq := torusChordInv_fst_norm_sq hneck.2.1
      rw [hθ, hφ] at hsq
      have hq_ge : 9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 vD.1))).1‖ := by
        nlinarith [hsq, show (9 / 32 : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 from hQge,
          norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 vD.1))).1]
      exact interior_subset (hHalfway.secondHalf_in_256 l j hPar _ hz_mod hneck.2.1 hq_ge hneck.2.2)
    · have hnot_neck : ¬ (torusThickMap θ.1 φ.1 vD.1 ∈ torusChordOpenDom ∧
          ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 vD.1))).1‖ < 5 / 16) := fun hc =>
        hlt ((cdx24P2_neck516_iff_angular θ φ vD).mp ⟨hz_mod, hc.1, hc.2⟩).2
      have hSp := hClear.1.2.2.1 l j
      have hKd := hClear.1.1.2.2.1 l j
      cases hk : S1.kind l j with
      | localFill =>
        exact False.elim (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hPar)
      | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
        rw [hk] at hSp hKd
        obtain ⟨_, _, _, hsplit⟩ := hSp
        exact sub24_lifted_parTorus_subset_narrowClosedShellUnionC Qv hLift
          (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 256) m sgn hKd.1 hKd.2.1 hρ0 hKd.2.2.1
          ((hsplit _ hz_mod).2 hnot_neck)

end Guard512AndHalfway

/-! ## Section 2: Compactness, ExactNeck & Base-Thinning Helpers -/

section Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s24c_06c7b_exists_rho_compact_avoid_closed
    {g : Euc 2 × Euc 2 → M} (hg : Continuous g)
    {A : Set (Euc 2)} (hA : IsCompact A) {Z : Set M} (hZ : IsClosed Z)
    (hAvoid : ∀ u ∈ A, g (u, 0) ∉ Z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u ∈ A, ∀ w : Euc 2, ‖w‖ ≤ ρ → g (u, w) ∉ Z := by
  let K0 : Set (Euc 2 × Euc 2) := A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))
  obtain ⟨δ, hδ0, hδ_sub⟩ := (hA.prod isCompact_singleton).exists_thickening_subset_open
    (hZ.isOpen_compl.preimage hg) (by rintro ⟨u, w⟩ ⟨hu, rfl⟩; exact hAvoid u hu)
  refine ⟨δ / 2, half_pos hδ0, fun u hu w hw => ?_⟩
  exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨(u, 0), ⟨hu, rfl⟩, by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]; linarith⟩)

private lemma s24c_06c7b_exactNeckAndSlab_props
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) :
    IsClosed (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∧
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
    (∀ k : Qv.Q.S.κ, m ≠ k → Disjoint (Set.range (Qv.Q.S.whitney k).core)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hSlab_cpt : IsCompact ((Qv.Q.cornerChart m).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) := by
    have hP_cpt : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact
    refine (hP_cpt.image swarmModelMeridianB.framing.continuous).image_of_continuousOn
      (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono ?_)
    rintro _ ⟨p, _, rfl⟩
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
  have hNeck_cpt : IsCompact ((fun u : SphereS2 => (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) := by
    have hCN_cpt : IsCompact swarmContractionNeck :=
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val).abs continuous_const).isCompact
    refine hCN_cpt.image_of_continuousOn ?_
    refine ((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).comp
      ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)).continuousOn fun u hu => ?_
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (v0ModelExactNeck_fst_snd hu).2.2.2.2.2)
  have hCar_sub_img : Qv.swarmClosedTorusCarrier m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
    rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz).2.2.2.2), rfl⟩
  let M_B := Qv.capSmooth m (extra05_capBIdx Qv m)
  have hcol : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    fun p hp => by dsimp only [M_B]; rw [Qv.capSmooth_eq]; exact Qv.capB_matches_model_collar m p hp
  have hMB_disj := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m M_B hcol
  refine ⟨hNeck_cpt.isClosed.union hSlab_cpt.isClosed, ?_, fun k => ?_, fun k hmk => ?_⟩
  · rintro y (hNeck | ⟨_, ⟨p, _, rfl⟩, rfl⟩)
    · exact hCar_sub_img (sub24_exactNeck_subset_carrier Qv hLift m hNeck)
    · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩
  · rw [Set.disjoint_left]; rintro y hy (hNeck | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m k)
        (sub24_exactNeck_subset_carrier Qv hLift m hNeck) hy
    · exact Set.disjoint_left.mp hMB_disj ⟨p, hp.1, hcol p hp.1⟩
        (Or.inl (Set.mem_iUnion.mpr ⟨k, hy⟩))
  · rw [Set.disjoint_left]; rintro y hy (hNeck | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m k hmk)
        (sub24_exactNeck_subset_carrier Qv hLift m hNeck) hy
    · exact Set.disjoint_left.mp hMB_disj ⟨p, hp.1, hcol p hp.1⟩
        (Or.inr (Set.mem_iUnion.mpr ⟨k, hy⟩))

private lemma s24c_06c7b_baseF_eq_extMap_le716
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) {u v : Euc 2} (hu : ‖u‖ ≤ 7 / 16) :
    (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) =
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, (S1.ρ l).1 • v)) := by
  have ha_ge : (7 / 16 : ℝ) ≤ S1.B.a l := by
    rw [← hEx.bandStart_eq l]; exact (S1.B.a_room l).1.le
  have ha_lt : 2 * S1.B.a l < 1 := by linarith [(S1.B.a_room l).2]
  change (Qv.Q.S.whitney l).extMap
    (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u, v))) = _
  rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho ha_lt (by linarith)]

private lemma s24c_06c7b_baseF_handle_eq_framing
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (p : StandardHandle) :
    ∃ q : StandardHandle, q.1 = p.1 ∧
      (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = (Qv.Q.S.whitney l).framing q := by
  let s : ℝ := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
  have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
  have hs0 : 0 ≤ s := le_trans (S1.ρ l).2.1.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  refine ⟨q, rfl, ?_⟩
  change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p)) =
    (Qv.Q.S.whitney l).framing q
  have hprep : preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) = handleToEuc4 q := by
    unfold handleToEuc4 q s; exact preparedThinMap_product_eq_v3 _ _ _ _
  rw [hprep, (Qv.Q.S.whitney l).extMap_eq q]

private lemma s24c_06c7b_exactNeck_zero_eq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    (l : Qv.Q.S.κ) (D_q : EmbeddedDisc2D)
    (hDsmall : D_q.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    (hDq_eq : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      discCoreMap4D (Qv.Q.S.whitney l) (D_q.φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (cdx24P2QuarterModel u))
    {x₀ : ClosedD2} (hx₀_eq : (Qv.Q.S.whitney l).core x₀ = Qv.Q.q l) :
    x₀.1 = D_q.φ 0 := by
  obtain ⟨_, _, hqk_eq, _⟩ := Qv.Q.body_transverse l
  have h0 : cdx24P2QuarterModel 0 = DiffTop.cliffordParam 1 (0, 0) := by
    ext i; fin_cases i <;> simp [cdx24P2QuarterModel, DiffTop.cliffordParam]
  have hCar_x0 : (Qv.Q.S.whitney l).core x₀ ∈ Qv.swarmClosedTorusCarrier l := by
    rw [hx₀_eq, hqk_eq, sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
    refine ⟨DiffTop.cliffordParam 1 (0, 0), ?_, rfl⟩
    rw [← h0]
    change (‖euc4FstCLM (cdx24P2QuarterModel 0)‖ - 1) ^ 2 +
      (‖euc4SndCLM (cdx24P2QuarterModel 0)‖ - 1) ^ 2 ≤ cliffR0 ^ 2
    rw [(cdx24P2_quarterModel_norms (by simp : ‖(0 : Euc 2)‖ < 2)).1,
      (cdx24P2_quarterModel_norms (by simp : ‖(0 : Euc 2)‖ < 2)).2, cliffR0_sq]
    norm_num
  have hD0_lt : ‖D_q.φ 0‖ < 7 / 16 :=
    mem_ball_zero_iff.mp (hDsmall (D_q.maps_to ▸ ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩))
  let y0 : ClosedD2 := ⟨D_q.φ 0, mem_closedBall_zero_iff.mpr (by linarith)⟩
  have hcy : (Qv.Q.S.whitney l).core y0 = (Qv.Q.S.whitney l).core x₀ := by
    rw [← discCoreMap4D_eq_core, hDq_eq 0 (Metric.mem_ball_self (by norm_num)), h0, ← hqk_eq, ← hx₀_eq]
  exact congrArg Subtype.val (hEx.body_own_core_inj l x₀ y0 hCar_x0 hcy.symm)

private lemma s24c_06c7b_exists_convex_guard_caps
    (D_q : EmbeddedDisc2D) (hDsmall : D_q.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    {S₀ : Set (Euc 2)} (hS₀_cpt : IsCompact S₀) (hS₀_conv : Convex ℝ S₀)
    (hS₀_sub : S₀ ⊆ Metric.closedBall (0 : Euc 2) (15 / 32))
    (x_hit : Euc 2) (hHit : x_hit ∉ D_q.φ '' S₀)
    (A : Set (Euc 2)) (hA : IsOpen A) (hSA : D_q.φ '' S₀ ⊆ A)
    {g : ℕ} (c : Fin g → Euc 2) :
    ∃ (d : ℝ) (δ : Fin g → ℝ),
      0 < d ∧ d ≤ 1 / 32 ∧
      let S := Metric.cthickening d S₀
      let U := D_q.φ '' Metric.thickening d S₀
      let G := D_q.φ '' S
      IsCompact S ∧ Convex ℝ S ∧ S ⊆ Metric.closedBall (0 : Euc 2) (1 / 2) ∧
      IsOpen U ∧ IsCompact G ∧ D_q.φ '' S₀ ⊆ U ∧
      U ⊆ G ∧ G ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧ x_hit ∉ G ∧ G ⊆ A ∧
      (∀ j, c j ∉ D_q.φ '' S₀ → Disjoint (Metric.closedBall (c j) (δ j)) G) ∧
      (∀ j, 0 < δ j ∧ (Metric.closedBall (c j) (δ j) ⊆ U ∨ Disjoint (Metric.closedBall (c j) (δ j)) G)) := by
  classical
  let G₀ := D_q.φ '' S₀
  let Z : Set (Euc 2) := {x_hit} ∪ (Set.range c \ G₀)
  have hZfin : Z.Finite := (Set.finite_singleton _).union ((Set.finite_range c).subset Set.sdiff_subset)
  let V := Metric.ball (0 : Euc 2) 1 ∩ D_q.φ ⁻¹' (Zᶜ ∩ A)
  have hV : IsOpen V :=
    (D_q.cd_φ.continuousOn.mono (Metric.ball_subset_ball (by norm_num))).isOpen_inter_preimage
      Metric.isOpen_ball (hZfin.isClosed.isOpen_compl.inter hA)
  have hVsub : S₀ ⊆ V := fun u hu => by
    have hu1 : ‖u‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp (hS₀_sub hu)) (by norm_num)
    refine ⟨mem_ball_zero_iff.mpr hu1, ?_, hSA ⟨u, hu, rfl⟩⟩
    rintro (hh | he)
    · exact hHit ⟨u, hu, Set.mem_singleton_iff.mp hh⟩
    · exact he.2 ⟨u, hu, rfl⟩
  obtain ⟨d₀, hd₀, hVTh⟩ := hS₀_cpt.exists_thickening_subset_open hV hVsub
  let d := min (d₀ / 2) (1 / 32)
  have hd : 0 < d := lt_min (half_pos hd₀) (by norm_num)
  have hd32 : d ≤ 1 / 32 := min_le_right _ _
  have hd₀' : d < d₀ := (min_le_left _ _).trans_lt (half_lt_self hd₀)
  let S := Metric.cthickening d S₀
  let T := Metric.thickening d S₀
  let U := D_q.φ '' T
  let G := D_q.φ '' S
  have hSV : S ⊆ V := (Metric.cthickening_subset_thickening' hd₀ hd₀' _).trans hVTh
  have hSc : IsCompact S := hS₀_cpt.cthickening
  have hScv : Convex ℝ S := hS₀_conv.cthickening d
  have hSb : S ⊆ Metric.closedBall (0 : Euc 2) (1 / 2) := fun x hx => by
    dsimp only [S] at hx
    rw [hS₀_cpt.cthickening_eq_biUnion_closedBall hd.le] at hx
    rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, hxu⟩
    have hu' : ‖u‖ ≤ 15 / 32 := mem_closedBall_zero_iff.mp (hS₀_sub hu)
    have hd' : ‖x - u‖ ≤ d := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hxu
    have htri := norm_add_le (x - u) u
    rw [sub_add_cancel] at htri
    rw [mem_closedBall_zero_iff]; linarith
  have hSb2 : S ⊆ Metric.ball (0 : Euc 2) 2 :=
    fun _ hz => Metric.closedBall_subset_ball (by norm_num) (hSb hz)
  have hTS : T ⊆ S := Metric.thickening_subset_cthickening _ _
  have hTc2 : T ⊆ Metric.ball (0 : Euc 2) 2 := hTS.trans hSb2
  have hGc : IsCompact G := hSc.image_of_continuousOn (D_q.cd_φ.continuousOn.mono hSb2)
  have hUo : IsOpen U := by
    have he : U = D_q.openImg ∩ D_q.φ_inv ⁻¹' T := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨D_q.maps_to ▸ ⟨u, hTc2 hu, rfl⟩, by rw [Set.mem_preimage, D_q.left_inv u (hTc2 hu)]; exact hu⟩
      · rintro ⟨hy, hy'⟩; exact ⟨D_q.φ_inv y, hy', D_q.right_inv y hy⟩
    rw [he]
    exact D_q.cd_inv.continuousOn.isOpen_inter_preimage D_q.isOpen_img Metric.isOpen_thickening
  have hG0U : G₀ ⊆ U := Set.image_mono (Metric.self_subset_thickening hd _)
  have hUG : U ⊆ G := Set.image_mono hTS
  have hGsmall : G ⊆ Metric.ball (0 : Euc 2) (7 / 16) :=
    (Set.image_mono hSb2).trans (D_q.maps_to ▸ hDsmall)
  have hGZ : Disjoint G Z := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hz; exact (hSV hu).2.1 hz
  have hGHit : x_hit ∉ G := fun hx => Set.disjoint_left.mp hGZ hx (Or.inl rfl)
  have hδ (j : Fin g) : ∃ δ : ℝ, 0 < δ ∧
      (c j ∉ G₀ → Disjoint (Metric.closedBall (c j) δ) G) ∧
      (Metric.closedBall (c j) δ ⊆ U ∨ Disjoint (Metric.closedBall (c j) δ) G) := by
    by_cases hj : c j ∈ G₀
    · obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.mp hUo _ (hG0U hj)
      exact ⟨e / 2, half_pos he, fun hn => False.elim (hn hj),
        Or.inl ((Metric.closedBall_subset_ball (half_lt_self he)).trans hs)⟩
    · have hjG : c j ∉ G := fun h => Set.disjoint_left.mp hGZ h (Or.inr ⟨⟨j, rfl⟩, hj⟩)
      obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.mp hGc.isClosed.isOpen_compl _ hjG
      have hdisj : Disjoint (Metric.closedBall (c j) (e / 2)) G :=
        Set.disjoint_left.mpr fun y hy hg => hs (Metric.closedBall_subset_ball (half_lt_self he) hy) hg
      exact ⟨e / 2, half_pos he, fun _ => hdisj, Or.inr hdisj⟩
  choose δ hδpos hδout hδclass using hδ
  exact ⟨d, δ, hd, hd32, hSc, hScv, hSb, hUo, hGc, hG0U, hUG, hGsmall, hGHit,
    (by rintro _ ⟨u, hu, rfl⟩; exact (hSV hu).2.2), hδout, fun j => ⟨hδpos j, hδclass j⟩⟩

end Helpers

/-! ## Section 3: Main Monotone Stage-1 Handoff & Exact Round-1 Separation Builder -/

section MonotoneCompactGuardSep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 3200000 in
/-- **Monotone-Entry Stage-1 Handoff & Complete Pass 0+1+2A+2B Exact Separation Builder
(`s24c_06c7b_exists_monotone_S1_and_exact_sep`)**:
Produces `(S1, hClearV3_CL)` together with an unconditional builder discharging
`Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)` for every `(Z_slab, C0, B)`! -/
theorem s24c_06c7b_exists_monotone_S1_and_exact_sep
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift outCaps m)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z_extra : Set M) (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra)
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧
      ∀ {Z_slab : Set M}, IsClosed Z_slab →
        Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) →
        ∀ (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab),
        S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let Z_bdry : Set M := outCaps.toF3S2.clean.carrierUnion
  have hZbdry_cl : IsClosed Z_bdry := outCaps.toF3S2.carrierUnion_closed
  have hZbdry_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_bdry :=
    fun k => (hZ_whit k).mono_right hCar_sub
  let S_sph : Set M := ⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core
  have hSsph_cl : IsClosed S_sph := sub24Prot_preSphereCoreUnion_isClosed Qv hLift hEx.toFull outCaps sph₀
  choose D_q hDq_small _hDq_zero hDq_cov hDq_eq using hEx.body_quarter_chart
  have hCar_sub_img (m : Qv.Q.S.κ) : Qv.swarmClosedTorusCarrier m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
    rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz).2.2.2.2), rfl⟩
  let W_band (k : Qv.Q.S.κ) : Set M :=
    (Qv.Q.S.whitney k).core '' {x : ClosedD2 | (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖}
  have hWband_cl (k : Qv.Q.S.κ) : IsClosed (W_band k) :=
    (((isClosed_le continuous_const continuous_subtype_val.norm).isCompact).image
      (Qv.Q.S.whitney k).core.continuous).isClosed
  have hWband_disj_car (k : Qv.Q.S.κ) : Disjoint (W_band k) (Qv.swarmClosedTorusCarrier k) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hcar
    have hlt : ‖(x : Euc 2)‖ < 7 / 16 := mem_ball_zero_iff.mp (hDq_small k (hDq_cov k x hcar).1)
    have hge : (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖ := hx
    linarith
  -- Step 1: Compact annular guards `G_cg k` also avoiding `W_band k`!
  have hGcg_ex (k : Qv.Q.S.κ) :
      ∃ G : Cdx24P2CompactGuardSpec Qv Z_bdry k,
        (∀ j, cdx24P2PuncCenter (⟨k, j⟩ : SwarmV5.SwarmS1PIdx Qv) ∉ sub24NarrowClosedShellUnion Qv →
          cdx24P2PuncCenter (⟨k, j⟩ : SwarmV5.SwarmS1PIdx Qv) ∉ G.B_out) ∧
        (∀ m, Disjoint G.B_out (Set.range (sph₀ m).sphere.core)) ∧
        (∀ m, m ≠ k → Disjoint G.B_out (Set.range (Qv.Q.S.whitney m).core)) ∧
        (∀ m, Disjoint G.B_out (Set.range (Qv.Q.S.outerCollar m).collarMap)) ∧
        Disjoint G.B_out (W_band k) := by
    let ctr (j : Fin (SwarmV5.swarmS1Choice Qv k).g) : M := cdx24P2PuncCenter ⟨k, j⟩
    let E : Set M := Set.range ctr \ sub24NarrowClosedShellUnion Qv
    have hE_cl : IsClosed E := ((Set.finite_range ctr).subset Set.sdiff_subset).isClosed
    have hClear : Disjoint (Set.range (Qv.Q.S.whitney k).core ∩ sub24NarrowClosedShellUnion Qv)
        (Z_bdry ∪ E ∪ W_band k) := by
      rw [Set.disjoint_left]; rintro y hy ((hz | he) | hwb)
      · exact Set.disjoint_left.mp (hZbdry_whit k) hy.1 hz
      · exact he.2 hy.2
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (cdx24P2_narrowShell_sub_carrierUnion Qv hLift hy.2)
        by_cases hmk : m = k
        · exact Set.disjoint_left.mp (hWband_disj_car k) hwb (hmk ▸ hm)
        · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m k hmk) hm hy.1
    obtain ⟨e, T, V, he, he16, heR, hT, hV, hContact, hCover, hOut, hImg⟩ :=
      cdx24P2_exists_actual_narrowContact_room hEx outCaps sph₀ k (Z_bdry ∪ E ∪ W_band k)
        ((hZbdry_cl.union hE_cl).union (hWband_cl k)) hClear
    refine ⟨{
      e := e, T := T, V := V, he := he, he16 := he16, heR := heR, hT := hT, hV := hV,
      hContact := hContact, hCover := hCover,
      hOutStatic := hOut.mono_right fun y hy => by
        rcases hy with hy | hy
        · exact Or.inl (Or.inl (Or.inl (Or.inl hy)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hy)))))
      hOutImg := hImg
    }, fun j hj hx => Set.disjoint_left.mp hOut hx
        (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨j, rfl⟩, hj⟩)))))),
      fun m => hOut.mono_right fun _ hx => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hx⟩))),
      fun m hm => hOut.mono_right fun _ hx => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hx⟩)),
      fun m => hOut.mono_right fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨m, hx⟩),
      hOut.mono_right fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hx))))⟩
  choose G_cg hBoxCtr hBoxSph hBoxForWhit hBoxCol hBoxBand using hGcg_ex
  let B_all : Set M := ⋃ m : Qv.Q.S.κ, (G_cg m).B_box
  have hBall_cl : IsClosed B_all := cdx24P2_guardUnion_isClosed hEx.toFull G_cg
  -- Step 2: Per-puncture open rooms & Case-3 frontier radial patches (avoiding `W_band`, foreign `W`, all collars)!
  obtain ⟨U_pc, hUpc_open, hUpc_mem, hUpc_sep⟩ := cdx24P2_exists_puncCenter_rooms (Qv := Qv)
  let ForWhit (k : Qv.Q.S.κ) : Set M :=
    ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (Qv.Q.S.whitney m.1).core
  have hForWhit_cl (k : Qv.Q.S.κ) : IsClosed (ForWhit k) :=
    ((Qv.Q.S.whitney_lf.subset fun m => (Qv.Q.S.whitney m).range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun m => (isCompact_range (Qv.Q.S.whitney m.1).core.continuous).isClosed
  let AllCol : Set M := ⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap
  have hAllCol_cl : IsClosed AllCol :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m => (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  have hRoom_ex (i : SwarmV5.SwarmS1PIdx Qv) :
      ∃ V : Set M, IsOpen V ∧ cdx24P2PuncCenter i ∈ V ∧ V ⊆ U_pc i ∧
        (Disjoint V (extra05_bodyAndNeckSlabObs Qv ∪ B_all) ∨
          V ⊆ Qv.swarmClosedTorusCarrier i.1 ∪ (G_cg i.1).B_box ∨
          ∃ (z : Euc4) (e d : ℝ),
            0 < e ∧ 0 < d ∧ cliffR0 + 2 * e ≤ 1 / 16 ∧ e ≤ cliffR0 / 2 ∧
            cdx24P2PuncCenter i ∈ Qv.swarmClosedTorusCarrier i.1 ∧
            V ⊆ Qv.swarmClosedTorusCarrier i.1 ∪
              (Qv.Q.cornerChart i.1).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0 + e) d ∧
            (Qv.Q.cornerChart i.1).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0 + 4 * e) d ⊆ U_pc i ∧
            Disjoint ((Qv.Q.cornerChart i.1).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0 + 4 * e) d)
              (sub24BodyNeckObsWithoutCarrier Qv i.1 ∪ Z_bdry ∪ B_all ∪
                W_band i.1 ∪ ForWhit i.1 ∪ AllCol)) := by
    have hcClear : cdx24P2PuncCenter i ∉ sub24BodyNeckObsWithoutCarrier Qv i.1 ∪ Z_bdry := by
      have hi : ‖(SwarmV5.swarmS1PuncPt Qv i : Euc 2)‖ < 1 :=
        (SwarmV5.swarmS1PuncPt_norm_lt_half Qv i).trans (by norm_num)
      rintro (h | h)
      · exact Set.disjoint_left.mp (sub24_bodyNeckObsWithoutCarrier_disj_whitney_open Qv hLift i.1)
          ⟨SwarmV5.swarmS1PuncPt Qv i, hi, rfl⟩ h
      · exact Set.disjoint_left.mp (hZbdry_whit i.1) ⟨SwarmV5.swarmS1PuncPt Qv i, rfl⟩ h
    by_cases hH : cdx24P2PuncCenter i ∈ sub24NarrowClosedShellUnion Qv
    · refine ⟨U_pc i ∩ (G_cg i.1).V, (hUpc_open i).inter (G_cg i.1).hV,
        ⟨hUpc_mem i, (G_cg i.1).hContact ⟨⟨SwarmV5.swarmS1PuncPt Qv i, rfl⟩, hH⟩⟩,
        inter_subset_left, Or.inr (Or.inl (inter_subset_right.trans (G_cg i.1).hCover))⟩
    have hcBox : cdx24P2PuncCenter i ∉ B_all := by
      intro hh; rcases Set.mem_iUnion.mp hh with ⟨m, hm⟩
      by_cases hmi : m = i.1
      · subst hmi; exact hBoxCtr i.1 i.2 hH ((G_cg i.1).B_box_sub_B_out hm)
      · exact Set.disjoint_left.mp (hBoxForWhit m i.1 (Ne.symm hmi))
          ((G_cg m).B_box_sub_B_out hm) ⟨SwarmV5.swarmS1PuncPt Qv i, rfl⟩
    by_cases hcar : cdx24P2PuncCenter i ∈ Qv.swarmClosedTorusCarrier i.1
    · by_cases hin : cdx24P2PuncCenter i ∈ interior (Qv.swarmClosedTorusCarrier i.1)
      · exact ⟨U_pc i ∩ interior (Qv.swarmClosedTorusCarrier i.1),
          (hUpc_open i).inter isOpen_interior, ⟨hUpc_mem i, hin⟩, inter_subset_left,
          Or.inr (Or.inl (inter_subset_right.trans (interior_subset.trans Set.subset_union_left)))⟩
      · have hf : cdx24P2PuncCenter i ∈ frontier (Qv.swarmClosedTorusCarrier i.1) := by
          rw [frontier, (Qv.swarm_closed_torus_carrier_compact i.1).isClosed.closure_eq]; exact ⟨hcar, hin⟩
        let Bad : Set M := sub24BodyNeckObsWithoutCarrier Qv i.1 ∪ Z_bdry ∪ B_all ∪
          W_band i.1 ∪ ForWhit i.1 ∪ AllCol
        have hBad_cl : IsClosed Bad :=
          (((((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hEx.toFull.cornerChart_lf i.1).union
            hZbdry_cl).union hBall_cl).union (hWband_cl i.1)).union (hForWhit_cl i.1)).union hAllCol_cl
        have hcNotBad : cdx24P2PuncCenter i ∉ Bad := by
          rintro (((((h1 | h2) | h3) | h4) | h5) | h6)
          · exact hcClear (Or.inl h1)
          · exact hcClear (Or.inr h2)
          · exact hcBox h3
          · exact Set.disjoint_left.mp (hWband_disj_car i.1) h4 hcar
          · rcases Set.mem_iUnion.mp h5 with ⟨⟨m, hmi⟩, hm⟩
            exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear i.1 m hmi.symm) hcar hm
          · rcases Set.mem_iUnion.mp h6 with ⟨m, hm⟩
            exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear i.1 m) hcar hm
        obtain ⟨z, e, d, V, he, hd, he16, heR, hV, hcV, hVW, hVpatch, hOut⟩ :=
          cdx24P2_exists_frontier_radialRoom (hLift := hLift) i.1 hf (U_pc i ∩ Badᶜ)
            ((hUpc_open i).inter hBad_cl.isOpen_compl) ⟨hUpc_mem i, hcNotBad⟩
        exact ⟨V, hV, hcV, hVW.trans inter_subset_left, Or.inr (Or.inr ⟨z, e, d, he, hd, he16, heR,
          hcar, hVpatch, hOut.trans inter_subset_left,
          Set.disjoint_left.mpr fun _ hx hh => (hOut hx).2 hh⟩)⟩
    · have hn : cdx24P2PuncCenter i ∉ extra05_bodyAndNeckSlabObs Qv := fun h => by
        rcases sub24_extra05_bodyAndNeckSlabObs_subset_split Qv hLift i.1 h with h | h
        · exact hcClear (Or.inl h)
        · exact hcar h
      refine ⟨U_pc i ∩ (extra05_bodyAndNeckSlabObs Qv ∪ B_all)ᶜ,
        (hUpc_open i).inter ((extra05_isClosed_bodyAndNeckSlabObs Qv hLift).union hBall_cl).isOpen_compl,
        ⟨hUpc_mem i, fun h => h.elim hn hcBox⟩, inter_subset_left, Or.inl ?_⟩
      exact Set.disjoint_left.mpr fun _ hx h => hx.2 h
  choose O_pc hOpc_open hOpc_mem hOpc_subU hOpc_case using hRoom_ex
  -- Collect Case-3 frontier radial patches per corner `k`:
  let isPatch (k : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv k).g) : Prop :=
    ∃ (z : Euc4) (e d : ℝ),
      0 < e ∧ 0 < d ∧ cliffR0 + 2 * e ≤ 1 / 16 ∧ e ≤ cliffR0 / 2 ∧
      cdx24P2PuncCenter ⟨k, j⟩ ∈ Qv.swarmClosedTorusCarrier k ∧
      O_pc ⟨k, j⟩ ⊆ Qv.swarmClosedTorusCarrier k ∪
        (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0 + e) d ∧
      (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0 + 4 * e) d ⊆ U_pc ⟨k, j⟩ ∧
      Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0 + 4 * e) d)
        (sub24BodyNeckObsWithoutCarrier Qv k ∪ Z_bdry ∪ B_all ∪
          W_band k ∪ ForWhit k ∪ AllCol)
  let patchOf (k : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv k).g) : Set M :=
    if h : isPatch k j then
      let z := Classical.choose h
      let e := Classical.choose (Classical.choose_spec h)
      let d := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0 + 4 * e) d
    else ∅
  have hPatch_props (k : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv k).g) :
      IsClosed (patchOf k j) ∧ patchOf k j ⊆ (Qv.Q.cornerChart k).chart.imgBall ∧
      Disjoint (patchOf k j) (W_band k) ∧
      (∀ m, m ≠ k → Disjoint (patchOf k j) (Set.range (Qv.Q.S.whitney m).core)) ∧
      (∀ m, Disjoint (patchOf k j) (Set.range (Qv.Q.S.outerCollar m).collarMap)) := by
    dsimp only [patchOf]; split_ifs with h
    · set z := Classical.choose h
      set e := Classical.choose (Classical.choose_spec h)
      set d := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      obtain ⟨he, _, he16, heR, _, _, _, hDisj⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
      have h0 : 0 ≤ cliffR0 + 4 * e := by linarith [cliffR0_pos, he]
      have h3R : 3 * cliffR0 ≤ 1 / 12 := by
        have hsq : (3 * cliffR0) ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
        nlinarith [cliffR0_pos]
      have h12 : cliffR0 + 4 * e ≤ 1 / 12 := by linarith [heR]
      have hsub4 : cdx24P2RadialPatch z (cliffR0 + 4 * e) d ⊆ Metric.closedBall (0 : Euc4) 4 :=
        fun w hw => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (cliffRhoSq_lt_bounds h0 (by linarith) hw.2.1).2.2.2.2)
      refine ⟨((cdx24P2_radialPatch_compact z h0 h12).image_of_continuousOn
          (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).mono hsub4)).isClosed,
        fun _ ⟨w, hw, hEq⟩ => hEq ▸ (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall
          (Qv.Q.cornerChart k).scale_four.le ⟨w, hsub4 hw, rfl⟩,
        hDisj.mono_right fun _ hy => Or.inl (Or.inl (Or.inr hy)),
        fun m hmk => hDisj.mono_right fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, hy⟩)),
        fun m => hDisj.mono_right fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩)⟩
    · exact ⟨isClosed_empty, Set.empty_subset _, Set.empty_disjoint _,
        fun _ _ => Set.empty_disjoint _, fun _ => Set.empty_disjoint _⟩
  let P_all (k : Qv.Q.S.κ) : Set M := ⋃ j : Fin (SwarmV5.swarmS1Choice Qv k).g, patchOf k j
  have hPall_cl (k : Qv.Q.S.κ) : IsClosed (P_all k) :=
    isClosed_iUnion_of_finite fun j => (hPatch_props k j).1
  have hPall_img (k : Qv.Q.S.κ) : P_all k ⊆ (Qv.Q.cornerChart k).chart.imgBall :=
    Set.iUnion_subset fun j => (hPatch_props k j).2.1
  -- Step 3: Per-corner Pass-2A disc `D_nar l`, `B_box_nar l`, and Pass-2B `1/512` convex guard `S_w_512 l`!
  have hCorner_ex (l : Qv.Q.S.κ) :
      ∃ (D_nar : EmbeddedDisc2D) (r_nar : ℝ) (ρ_box : ℝ) (d_512 : ℝ) (ρ_cap : ℝ)
        (δ_cap : Fin (SwarmV5.swarmS1Choice Qv l).g → ℝ)
        (w_int : Fin (SwarmV5.swarmS1Choice Qv l).g → Euc 2),
        0 < r_nar ∧ 0 < ρ_box ∧ 0 < d_512 ∧ d_512 ≤ 1 / 32 ∧ 0 < ρ_cap ∧ ρ_cap ≤ ρ_box ∧
        D_nar.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
        (sph₀ l).x_hit.1 ∉ D_nar.disc ∧
        Metric.cthickening (2 * r_nar) D_nar.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
        ((Qv.Q.S.whitney l).extMap '' (euc2ProdToEuc4 ''
          (Metric.cthickening (2 * r_nar) D_nar.disc ×ˢ Metric.closedBall (0 : Euc 2) (2 * ρ_box)))) ⊆
          (G_cg l).V ∩ S_sphᶜ ∧
        (∀ u : Euc 2, ‖u‖ ≤ 7 / 16 → u ∉ D_nar.disc →
          ∀ w : Euc 2, ‖w‖ ≤ ρ_cap →
            (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∉
              ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) ∪
                SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ∧
        (∀ j, 0 < δ_cap j) ∧
        (∀ j, Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j) ⊆ D_nar.disc ∨
          Disjoint D_nar.disc (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j))) ∧
        (let S5 := Metric.cthickening d_512 s24cConvexQuarterGuard512
         S5 ⊆ Metric.closedBall (0 : Euc 2) (1 / 2) ∧
         (D_q l).φ '' S5 ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
         (sph₀ l).x_hit.1 ∉ (D_q l).φ '' S5 ∧
         (∀ u ∈ (D_q l).φ '' S5, ∀ w : Euc 2, ‖w‖ ≤ ρ_cap →
           (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∉ S_sph) ∧
         (∀ u : Euc 2, ‖u‖ ≤ 7 / 16 → u ∉ (D_q l).φ '' S5 →
           ∀ w : Euc 2, ‖w‖ ≤ ρ_cap →
             (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∉
               ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 512)) ∪
                 SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ∧
         (∀ j, Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j) ⊆ (D_q l).φ '' S5 ∨
           Disjoint (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j)) ((D_q l).φ '' S5)) ∧
         (∀ j, (SwarmV5.swarmS1Choice Qv l).u j ∉ (D_q l).φ '' s24cConvexQuarterGuard512 →
           Disjoint (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_cap j)) ((D_q l).φ '' S5))) ∧
        (∀ j, w_int j ∈ s24cConvexQuarterGuard512 ∧
          δ_cap j < dist ((D_q l).φ (w_int j)) ((SwarmV5.swarmS1Choice Qv l).u j)) ∧
        (∀ j, ‖(SwarmV5.swarmS1Choice Qv l).u j‖ < 7 / 16 →
          ∀ u : Euc 2, ‖u - (SwarmV5.swarmS1Choice Qv l).u j‖ ≤ δ_cap j → ‖u‖ < 7 / 16) ∧
        (∀ j u, ‖u - (SwarmV5.swarmS1Choice Qv l).u j‖ ≤ δ_cap j →
          ∀ w : Euc 2, ‖w‖ ≤ ρ_cap →
            (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, w)) ∈ O_pc ⟨l, j⟩) := by
    let W := Qv.Q.S.whitney l
    let C := (Qv.Q.cornerChart l).chart
    let Cp := SwarmV5.swarmS1Choice Qv l
    let gW : Euc 2 × Euc 2 → M := fun p => W.extMap (euc2ProdToEuc4 p)
    have hgW_cont : Continuous gW := W.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
    have hContact256 (x : ClosedD2) :
        W.core x ∈ sub24NarrowClosedShellUnion Qv ↔ x.1 ∈ (D_q l).φ '' cdx24P2ConvexQuarterGuard :=
      cdx24P2_narrowShell_core_contact_iff_convexGuard hLift l (D_q l)
        (fun y hy => (hDq_cov l y hy).1) (hDq_eq l) x
    have hContact512 (x : ClosedD2) :
        W.core x ∈ sub24NarrowClosedShellUnionC Qv (1 / 512) ↔ x.1 ∈ (D_q l).φ '' s24cConvexQuarterGuard512 :=
      s24c_narrowShell512_core_contact_iff hLift l (D_q l)
        (fun y hy => (hDq_cov l y hy).1) (hDq_eq l) x
    have hHit256 : (sph₀ l).x_hit.1 ∉ (D_q l).φ '' cdx24P2ConvexQuarterGuard :=
      fun h => (sph₀ l).x_hit_not_mem_narrowShell ((hContact256 (sph₀ l).x_hit).mpr h)
    have hHit512 : (sph₀ l).x_hit.1 ∉ (D_q l).φ '' s24cConvexQuarterGuard512 :=
      fun h => hHit256 (Set.image_mono s24c_convexQuarterGuard512_sub_256 h)
    have hGS : Disjoint (sub24NarrowClosedShellUnion Qv) S_sph := by
      rw [Set.disjoint_left]; rintro y hy hs
      rcases Set.mem_iUnion.mp hs with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hy with ⟨k, z, hz, rfl⟩
      exact Set.disjoint_left.mp ((sph₀ m).clear_parTorusShell k) hm ⟨z, hz.1, rfl⟩
    let A_open : Set (Euc 2) := discCoreMap4D W ⁻¹' ((G_cg l).V ∩ S_sphᶜ)
    have hA_open : IsOpen A_open :=
      ((G_cg l).hV.inter hSsph_cl.isOpen_compl).preimage (swarmW03_contMDiff_discCoreMap4D W).continuous
    have hG256_A : (D_q l).φ '' cdx24P2ConvexQuarterGuard ⊆ A_open := by
      rintro u ⟨w, hw, rfl⟩
      have hw2 : w ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [mem_ball_zero_iff]; nlinarith [hw.1, norm_nonneg w]
      have hu716 : (D_q l).φ w ∈ Metric.ball (0 : Euc 2) (7 / 16) :=
        hDq_small l ((D_q l).maps_to ▸ ⟨w, hw2, rfl⟩)
      let x : ClosedD2 := ⟨(D_q l).φ w, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (7 / 16 : ℝ) ≤ 1) hu716)⟩
      have hGx := (hContact256 x).mpr ⟨w, hw, rfl⟩
      change discCoreMap4D W x.1 ∈ (G_cg l).V ∩ S_sphᶜ
      rw [discCoreMap4D_eq_core]
      exact ⟨(G_cg l).hContact ⟨⟨x, rfl⟩, hGx⟩, fun hs => Set.disjoint_left.mp hGS hGx hs⟩
    have h256_sub15 : cdx24P2ConvexQuarterGuard ⊆ Metric.closedBall (0 : Euc 2) (15 / 32) :=
      fun w hw => mem_closedBall_zero_iff.mpr (by nlinarith [hw.1, norm_nonneg w])
    obtain ⟨d_256, _, hd256_pos, hd256_32, _, _, _, _, _, _, hU256_G, hG256_sm, hHit_G256, hG256_A', _, _⟩ :=
      s24c_06c7b_exists_convex_guard_caps (D_q l) (hDq_small l)
        cdx24P2_convexQuarterGuard_compact cdx24P2_convexQuarterGuard_convex h256_sub15
        (sph₀ l).x_hit.1 hHit256 A_open hA_open hG256_A Cp.u
    let R_1 : ℝ := min (1 / 2) (5 / 16 + d_256 / 4)
    have hR1_gt : (5 / 16 : ℝ) < R_1 := lt_min (by norm_num) (by linarith)
    have hR1_le : R_1 ≤ 1 / 2 := min_le_left _ _
    let δ_sl : ℝ := min (d_256 / 4) ((5 / 16 + R_1) / 4 - 5 / 128)
    have hδsl_pos : 0 < δ_sl := lt_min (by positivity) (by linarith)
    have hδsl_hd : (5 / 128 : ℝ) + δ_sl ≤ (5 / 16 + R_1) / 4 := by
      have : δ_sl ≤ (5 / 16 + R_1) / 4 - 5 / 128 := min_le_right _ _; linarith
    obtain ⟨D_nar, hDnar_subDq, hDnar_slab, hDnar_cov, hDnar_pts⟩ :=
      s24c_06c7a_exists_narrowSlab_disc (D_q l) (by norm_num : (0 : ℝ) < 5 / 16)
        hR1_gt hR1_le (by norm_num : (0 : ℝ) < 5 / 128) hδsl_pos hδsl_hd Cp.u
    have hDnar_in_U256 : D_nar.openImg ⊆ (D_q l).φ '' Metric.thickening d_256 cdx24P2ConvexQuarterGuard := by
      intro u hu
      obtain ⟨hr, hlo, hhi⟩ := hDnar_slab u hu
      have hA_le : (5 / 16 + R_1) / 2 ≤ 5 / 16 + d_256 / 4 := by
        have : R_1 ≤ 5 / 16 + d_256 / 4 := min_le_right _ _; linarith
      have hδ_le : δ_sl ≤ d_256 / 4 := min_le_left _ _
      have hw_th := s24c_06c7a_rotated_slab_subset_thickening hd256_pos
        (lt_of_lt_of_le hr (by nlinarith [hR1_gt, hd256_pos])) (by linarith) (by linarith)
      exact ⟨(D_q l).φ_inv u, hw_th, (D_q l).right_inv u (hDnar_subDq hu)⟩
    have hDnar_disc_cpt : IsCompact D_nar.disc :=
      (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
        (D_nar.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))
    have hDnar_disc_in_open : D_nar.disc ⊆ D_nar.openImg := fun u ⟨v, hv, hve⟩ =>
      D_nar.maps_to ▸ ⟨v, Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hv, hve⟩
    have hDnar_disc_sub716 : D_nar.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) :=
      hDnar_disc_in_open.trans (hDnar_subDq.trans (hDq_small l))
    have hDnar_disc_A : D_nar.disc ⊆ A_open ∩ Metric.ball (0 : Euc 2) (7 / 16) := fun u hu =>
      ⟨hG256_A' (hU256_G (hDnar_in_U256 (hDnar_disc_in_open hu))), hDnar_disc_sub716 hu⟩
    have hHit_not_Dnar : (sph₀ l).x_hit.1 ∉ D_nar.disc := fun h =>
      hHit_G256 (hU256_G (hDnar_in_U256 (hDnar_disc_in_open h)))
    obtain ⟨r_th, hrth_pos, hrth_sub⟩ := hDnar_disc_cpt.exists_thickening_subset_open
      (hA_open.inter Metric.isOpen_ball) hDnar_disc_A
    let r_nar : ℝ := r_th / 4
    have hrnar_pos : 0 < r_nar := by positivity
    have hCth_sub : Metric.cthickening (2 * r_nar) D_nar.disc ⊆ A_open ∩ Metric.ball (0 : Euc 2) (7 / 16) :=
      (Metric.cthickening_subset_thickening' hrth_pos (by dsimp only [r_nar]; linarith) D_nar.disc).trans hrth_sub
    have hCth_cpt : IsCompact (Metric.cthickening (2 * r_nar) D_nar.disc) := hDnar_disc_cpt.cthickening
    obtain ⟨ρ_b0, hρb0_pos, hρb0_ok⟩ := s24c_06c7b_exists_rho_compact_avoid_closed hgW_cont hCth_cpt
      ((G_cg l).hV.inter hSsph_cl.isOpen_compl).isClosed_compl (fun u hu hnot => by
        rw [Set.mem_compl_iff] at hnot; apply hnot
        have huA : u ∈ A_open := (hCth_sub hu).1
        have hu1 : ‖u‖ ≤ 1 := (mem_ball_zero_iff.mp (hCth_sub hu).2).le.trans (by norm_num)
        have hg_eq : gW (u, 0) = discCoreMap4D W u := rfl
        rw [hg_eq]; exact huA)
    let ρ_box : ℝ := ρ_b0 / 2
    have hρbox_pos : 0 < ρ_box := half_pos hρb0_pos
    have hBbox_sub : W.extMap '' (euc2ProdToEuc4 ''
        (Metric.cthickening (2 * r_nar) D_nar.disc ×ˢ Metric.closedBall (0 : Euc 2) (2 * ρ_box))) ⊆
        (G_cg l).V ∩ S_sphᶜ := by
      rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
      have hnot := hρb0_ok u hu w (by
        have := mem_closedBall_zero_iff.mp hw; dsimp only [ρ_box] at this; linarith)
      exact not_not.mp hnot
    -- Openness of `D_nar.φ '' ball 0 1` and `256` outside clearance:
    have hDnar_b1_open : IsOpen (D_nar.φ '' Metric.ball (0 : Euc 2) 1) := by
      have hEq : D_nar.φ '' Metric.ball (0 : Euc 2) 1 = D_nar.openImg ∩ D_nar.φ_inv ⁻¹' Metric.ball (0 : Euc 2) 1 := by
        ext u; constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨D_nar.maps_to ▸ ⟨v, Metric.ball_subset_ball (by norm_num) hv, rfl⟩,
            by rw [Set.mem_preimage, D_nar.left_inv v (Metric.ball_subset_ball (by norm_num) hv)]; exact hv⟩
        · rintro ⟨hu, hinv⟩; exact ⟨D_nar.φ_inv u, hinv, D_nar.right_inv u hu⟩
      rw [hEq]; exact D_nar.cd_inv.continuousOn.isOpen_inter_preimage D_nar.isOpen_img Metric.isOpen_ball
    have hG256_in_b1 : (D_q l).φ '' cdx24P2ConvexQuarterGuard ⊆ D_nar.φ '' Metric.ball (0 : Euc 2) 1 := by
      rintro _ ⟨w, hw, rfl⟩
      have hsq : ((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by
        have h1 : ‖w‖ ^ 2 = 2 * (((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2) := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; ring
        linarith [hw.1]
      exact hDnar_cov w hsq (by linarith [hw.2.1]) (by linarith [hw.2.2])
    let K_sh256 : Set M := C.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)
    have hKsh256_cl : IsClosed K_sh256 :=
      ((isCompact_sub24ModelNarrowClosedShellC (1 / 256)).image_of_continuousOn
        ((C.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono fun _ hz =>
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz.1)))).isClosed
    let A_out256 : Set (Euc 2) := Metric.closedBall (0 : Euc 2) (7 / 16) ∩ (D_nar.φ '' Metric.ball (0 : Euc 2) 1)ᶜ
    have hAout256_cpt : IsCompact A_out256 :=
      (isCompact_closedBall (0 : Euc 2) (7 / 16)).inter_right hDnar_b1_open.isClosed_compl
    obtain ⟨ρ_256, hρ256_pos, hρ256_ok⟩ := s24c_06c7b_exists_rho_compact_avoid_closed hgW_cont hAout256_cpt
      hKsh256_cl (fun u ⟨hu716, huNot⟩ hmem => by
        let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu716).trans (by norm_num))⟩
        have hcore : W.core x = gW (u, 0) := (W.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        have hsh : W.core x ∈ sub24NarrowClosedShellUnion Qv := hcore ▸ Set.mem_iUnion.mpr ⟨l, hmem⟩
        exact huNot (hG256_in_b1 ((hContact256 x).mp hsh)))
    -- Pass 2B `1 / 512` convex guard:
    obtain ⟨d_512, δ_512, hd512_pos, hd512_32, _, _, hS5_sub, hU5_open, hG5_cpt, hG50_U5, hU5_G5,
        hG5_sm, hHit_G5, hG5_A, hδ5_out, hδ5_class⟩ :=
      s24c_06c7b_exists_convex_guard_caps (D_q l) (hDq_small l)
        s24c_convexQuarterGuard512_compact s24c_convexQuarterGuard512_convex
        (s24c_convexQuarterGuard512_sub_256.trans h256_sub15)
        (sph₀ l).x_hit.1 hHit512 A_open hA_open
        ((Set.image_mono s24c_convexQuarterGuard512_sub_256).trans hG256_A) Cp.u
    let S5 := Metric.cthickening d_512 s24cConvexQuarterGuard512
    let U5 := (D_q l).φ '' Metric.thickening d_512 s24cConvexQuarterGuard512
    let G5 := (D_q l).φ '' S5
    obtain ⟨ρ_sph5, hρsph5_pos, hρsph5_ok⟩ := s24c_06c7b_exists_rho_compact_avoid_closed hgW_cont hG5_cpt
      hSsph_cl (fun u hu => (hG5_A hu).2)
    let K_sh512 : Set M := C.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 512)
    have hKsh512_cl : IsClosed K_sh512 :=
      ((isCompact_sub24ModelNarrowClosedShellC (1 / 512)).image_of_continuousOn
        ((C.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono fun _ hz =>
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz.1)))).isClosed
    let A_out512 : Set (Euc 2) := Metric.closedBall (0 : Euc 2) (7 / 16) ∩ U5ᶜ
    have hAout512_cpt : IsCompact A_out512 :=
      (isCompact_closedBall (0 : Euc 2) (7 / 16)).inter_right hU5_open.isClosed_compl
    obtain ⟨ρ_512, hρ512_pos, hρ512_ok⟩ := s24c_06c7b_exists_rho_compact_avoid_closed hgW_cont hAout512_cpt
      hKsh512_cl (fun u ⟨hu716, huNot⟩ hmem => by
        let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu716).trans (by norm_num))⟩
        have hcore : W.core x = gW (u, 0) := (W.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        have hsh : W.core x ∈ sub24NarrowClosedShellUnionC Qv (1 / 512) := hcore ▸ Set.mem_iUnion.mpr ⟨l, hmem⟩
        exact huNot (hG50_U5 ((hContact512 x).mp hsh)))
    -- ExactNeckAndSlab clearance outside BOTH `D_nar.disc` and `G5`:
    obtain ⟨x₀, _, ρ_graph, a_k, hx₀_eq, _, _, _, hρg_pos, _, _, _, hak_cd, hak_0, _, hGraph⟩ :=
      s2b_exactNeck_local_graph_in_whitney Qv hLift l
    have hx₀_eq0 : x₀.1 = (D_q l).φ 0 := s24c_06c7b_exactNeck_zero_eq hEx l (D_q l) (hDq_small l) (hDq_eq l) hx₀_eq
    have hx₀_b1 : x₀.1 ∈ D_nar.φ '' Metric.ball (0 : Euc 2) 1 :=
      hx₀_eq0 ▸ hG256_in_b1 ⟨0, s24c_convexQuarterGuard512_sub_256 s24c_zero_mem_convexQuarterGuard512, rfl⟩
    have hx₀_U5 : x₀.1 ∈ U5 := hx₀_eq0 ▸ hG50_U5 ⟨0, s24c_zero_mem_convexQuarterGuard512, rfl⟩
    obtain ⟨ρ_ak, hρak_pos, hρak_sub⟩ := Metric.isOpen_iff.mp
      ((hDnar_b1_open.inter hU5_open).preimage hak_cd.continuous) 0
      (by rw [Set.mem_preimage, hak_0]; exact ⟨hx₀_b1, hx₀_U5⟩)
    let ρ_neck : ℝ := min ρ_graph (ρ_ak / 2)
    have hρneck_pos : 0 < ρ_neck := lt_min hρg_pos (half_pos hρak_pos)
    -- Per-puncture room radii `(δ_room j, ρ_room)`, `D_nar` dichotomy radii, and `w_int` radii:
    have hRoom_pt (j : Fin Cp.g) : ∃ r_j : ℝ, 0 < r_j ∧
        ∀ u w : Euc 2, ‖u - Cp.u j‖ ≤ r_j → ‖w‖ ≤ r_j → gW (u, w) ∈ O_pc ⟨l, j⟩ := by
      have hg0 : gW (Cp.u j, 0) ∈ O_pc ⟨l, j⟩ := by
        have he : gW (Cp.u j, 0) = cdx24P2PuncCenter ⟨l, j⟩ :=
          W.extMap_eq (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [he]; exact hOpc_mem ⟨l, j⟩
      obtain ⟨e, he0, heSub⟩ := Metric.isOpen_iff.mp ((hOpc_open ⟨l, j⟩).preimage hgW_cont) (Cp.u j, 0) hg0
      refine ⟨e / 2, half_pos he0, fun u w hu hw => heSub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      exact ⟨by linarith, by linarith⟩
    choose r_rm hr_rm_pos hr_rm_ok using hRoom_pt
    have hne_g : (Finset.univ : Finset (Fin Cp.g)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Cp.hg⟩, Finset.mem_univ _⟩
    let ρ_rm : ℝ := Finset.univ.inf' hne_g r_rm
    have hρrm_pos : 0 < ρ_rm := (Finset.lt_inf'_iff hne_g).mpr fun j _ => hr_rm_pos j
    have hDnar_dich (j : Fin Cp.g) : ∃ δ_n : ℝ, 0 < δ_n ∧
        (Metric.closedBall (Cp.u j) δ_n ⊆ D_nar.disc ∨ Disjoint D_nar.disc (Metric.closedBall (Cp.u j) δ_n)) := by
      rcases hDnar_pts j with hIn | hOut
      · obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.mp hDnar_b1_open (Cp.u j) hIn
        refine ⟨e / 2, half_pos he, Or.inl (((Metric.closedBall_subset_ball (half_lt_self he)).trans hs).trans ?_)⟩
        rintro _ ⟨v, hv, rfl⟩; exact ⟨v, Metric.ball_subset_closedBall hv, rfl⟩
      · obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.mp hDnar_disc_cpt.isClosed.isOpen_compl (Cp.u j) hOut
        refine ⟨e / 2, half_pos he, Or.inr (Set.disjoint_right.mpr fun y hy hD =>
          hs (Metric.closedBall_subset_ball (half_lt_self he) hy) hD)⟩
    choose δ_n hδn_pos hδn_ok using hDnar_dich
    have hWint_ex (j : Fin Cp.g) := s24c_exists_distinct_pt_guard512 (D_q l) (Cp.u j)
    choose w_int hw_int_mem hw_int_ne using hWint_ex
    let δ_cap (j : Fin Cp.g) : ℝ :=
      min (min (r_rm j) (min (δ_n j) (δ_512 j)))
        (min (dist ((D_q l).φ (w_int j)) (Cp.u j) / 2)
          (if ‖Cp.u j‖ < 7 / 16 then (7 / 16 - ‖Cp.u j‖) / 2 else 1))
    have hδcap_pos (j : Fin Cp.g) : 0 < δ_cap j := by
      refine lt_min (lt_min (hr_rm_pos j) (lt_min (hδn_pos j) (hδ5_class j).1))
        (lt_min (half_pos (dist_pos.mpr (hw_int_ne j))) ?_)
      split_ifs with h
      · linarith
      · exact zero_lt_one
    let ρ_cap : ℝ := min ρ_box (min ρ_256 (min ρ_sph5 (min ρ_512 (min ρ_neck ρ_rm))))
    have hρcap_pos : 0 < ρ_cap :=
      lt_min hρbox_pos (lt_min hρ256_pos (lt_min hρsph5_pos (lt_min hρ512_pos (lt_min hρneck_pos hρrm_pos))))
    refine ⟨D_nar, r_nar, ρ_box, d_512, ρ_cap, δ_cap, w_int,
      hrnar_pos, hρbox_pos, hd512_pos, hd512_32, hρcap_pos, min_le_left _ _,
      hDnar_disc_sub716, hHit_not_Dnar, hCth_sub.trans Set.inter_subset_right, hBbox_sub,
      ?_, hδcap_pos, ?_, ⟨hS5_sub, hG5_sm, hHit_G5, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro u hu716 huNot w hw hmem
      have huNotB1 : u ∉ D_nar.φ '' Metric.ball (0 : Euc 2) 1 := fun ⟨v, hv, hve⟩ =>
        huNot ⟨v, Metric.ball_subset_closedBall hv, hve⟩
      rcases hmem with hSh | hNk
      · exact hρ256_ok u ⟨mem_closedBall_zero_iff.mpr hu716, huNotB1⟩ w
          (hw.trans ((min_le_right _ _).trans (min_le_left _ _))) hSh
      · have hwn : ‖w‖ ≤ ρ_neck := hw.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        have hu_eq : u = a_k w := (hGraph u w (by linarith) (hwn.trans (min_le_left _ _))).mp hNk
        exact huNotB1 (hu_eq ▸ (hρak_sub (mem_ball_zero_iff.mpr
          (lt_of_le_of_lt (hwn.trans (min_le_right _ _)) (by linarith)))).1)
    · intro j
      have hle : δ_cap j ≤ δ_n j := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      exact (hδn_ok j).imp (fun h => (Metric.closedBall_subset_closedBall hle).trans h)
        (fun h => h.mono_right (Metric.closedBall_subset_closedBall hle))
    · intro u hu w hw
      exact hρsph5_ok u hu w (hw.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · intro u hu716 huNot w hw hmem
      have huNotU5 : u ∉ U5 := fun h => huNot (hU5_G5 h)
      rcases hmem with hSh | hNk
      · exact hρ512_ok u ⟨mem_closedBall_zero_iff.mpr hu716, huNotU5⟩ w
          (hw.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) hSh
      · have hwn : ‖w‖ ≤ ρ_neck := hw.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        have hu_eq : u = a_k w := (hGraph u w (by linarith) (hwn.trans (min_le_left _ _))).mp hNk
        exact huNotU5 (hu_eq ▸ (hρak_sub (mem_ball_zero_iff.mpr
          (lt_of_le_of_lt (hwn.trans (min_le_right _ _)) (by linarith)))).2)
    · intro j
      have hle : δ_cap j ≤ δ_512 j := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      exact (hδ5_class j).2.imp (fun h => ((Metric.closedBall_subset_closedBall hle).trans h).trans hU5_G5)
        (fun h => h.mono_left (Metric.closedBall_subset_closedBall hle))
    · intro j hjNot
      have hle : δ_cap j ≤ δ_512 j := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      exact (hδ5_out j hjNot).mono_left (Metric.closedBall_subset_closedBall hle)
    · intro j
      refine ⟨hw_int_mem j, ?_⟩
      have hle : δ_cap j ≤ dist ((D_q l).φ (w_int j)) (Cp.u j) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hpos : 0 < dist ((D_q l).φ (w_int j)) (Cp.u j) := dist_pos.mpr (hw_int_ne j)
      linarith
    · intro j huj u hu
      have hle : δ_cap j ≤ (if ‖Cp.u j‖ < 7 / 16 then (7 / 16 - ‖Cp.u j‖) / 2 else 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      split_ifs at hle with hlt716
      · have htri := norm_add_le (u - Cp.u j) (Cp.u j)
        rw [sub_add_cancel] at htri; linarith
      · exact absurd huj hlt716
    · intro j u hu w hw
      have hdu : ‖u - Cp.u j‖ ≤ r_rm j := hu.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hdw : ‖w‖ ≤ r_rm j := hw.trans (((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).trans
        (Finset.inf'_le r_rm (Finset.mem_univ j)))
      exact hr_rm_ok j u w hdu hdw
  choose D_nar r_nar ρ_box d_512 ρ_cap δ_cap w_int
    hrnar_pos hρbox_pos hd512_pos hd512_32 hρcap_pos hρcap_le_box
    hDnar_sub716 hHit_not_Dnar hCth_sub716 hBbox_sub hOutside256
    hδcap_pos hDnar_dich h512_all hWint_all hδ_lt716 hRoom_ok using hCorner_ex
  -- Step 4: Define `Z_for k` (band + foreign pieces) and invoke `Sub24Prot_02C2`!
  let Z_piece (m : Qv.Q.S.κ) : Set M :=
    Qv.swarmClosedTorusCarrier m ∪ (G_cg m).B_out ∪
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ P_all m
  have hZpiece_cl (m : Qv.Q.S.κ) : IsClosed (Z_piece m) :=
    (((Qv.swarm_closed_torus_carrier_compact m).isClosed.union (G_cg m).B_out_isClosed).union
      (s24c_06c7b_exactNeckAndSlab_props Qv hLift m).1).union (hPall_cl m)
  have hZpiece_img (m : Qv.Q.S.κ) : Z_piece m ⊆ (Qv.Q.cornerChart m).chart.imgBall :=
    Set.union_subset (Set.union_subset (Set.union_subset (hCar_sub_img m) (G_cg m).hOutImg)
      (s24c_06c7b_exactNeckAndSlab_props Qv hLift m).2.1) (hPall_img m)
  let Z_band (k : Qv.Q.S.κ) : Set M :=
    ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∩ Z_piece k
  let Z_for (k : Qv.Q.S.κ) : Set M :=
    Z_band k ∪ ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Z_piece m.1
  have hZfor_cl (k : Qv.Q.S.κ) : IsClosed (Z_for k) := by
    have hFr_cpt : IsCompact ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
        (Qv.Q.S.whitney k).framing.continuous
    have hLF : LocallyFinite fun m : {m : Qv.Q.S.κ // m ≠ k} => Z_piece m.1 :=
      (hEx.toFull.cornerChart_lf.comp_injective Subtype.val_injective).subset fun m => hZpiece_img m.1
    exact (hFr_cpt.isClosed.inter (hZpiece_cl k)).union (hLF.isClosed_iUnion fun m => hZpiece_cl m.1)
  have hZfor_whit (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.whitney k).core) (Z_for k) := by
    rw [Set.disjoint_left]; rintro y ⟨x, rfl⟩ (⟨⟨p, hp716, hpEq⟩, hOwn⟩ | hFor)
    · by_cases hp2 : (p.2 : Euc 2) = 0
      · have hp_core : (Qv.Q.S.whitney k).core p.1 = (Qv.Q.S.whitney k).core x := by
          have : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp2)
          rw [← hpEq]; change (Qv.Q.S.whitney k).framing (p.1, ⟨0, _⟩) = _; rw [← this]
        rw [← hp_core] at hOwn
        have hmem_wb : (Qv.Q.S.whitney k).core p.1 ∈ W_band k := ⟨p.1, hp716, rfl⟩
        rcases hOwn with ((hCar | hBox) | hNS) | hPat
        · exact Set.disjoint_left.mp (hWband_disj_car k) hmem_wb hCar
        · exact Set.disjoint_left.mp (hBoxBand k) hBox hmem_wb
        · obtain ⟨x₀, _, ρ_g, a_k, _, _, hx0_band, _, hρg_pos, _, _, _, _, hak_0, _, hGraph⟩ :=
            s2b_exactNeck_local_graph_in_whitney Qv hLift k
          have hp_eq : (p.1 : Euc 2) = a_k 0 :=
            (hGraph p.1.1 0 (mem_closedBall_zero_iff.mp p.1.2) (by simpa using hρg_pos.le)).mp
              (by
                have hEq : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (p.1.1, 0)) =
                    (Qv.Q.S.whitney k).core p.1 :=
                  (Qv.Q.S.whitney k).extMap_eq (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
                rw [hEq]; exact hNS)
          have hlt716 : ‖(p.1 : Euc 2)‖ < 7 / 16 := by rw [hp_eq, hak_0, ← hEx.bandStart_eq k]; exact hx0_band
          linarith [show (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ from hp716]
        · rcases Set.mem_iUnion.mp hPat with ⟨j, hj⟩
          exact Set.disjoint_left.mp (hPatch_props k j).2.2.1 hj hmem_wb
      · have hband : Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖ := by rw [hEx.bandStart_eq k]; exact hp716
        have hpeq := Qv.Q.band_regular_injective k (x, ⟨0, mem_closedBall_self zero_le_one⟩) p
          (Or.inl rfl) (Or.inr hband) (Or.inr hp2) hpEq.symm
        exact hp2 (congrArg (fun q : StandardHandle => (q.2 : Euc 2)) hpeq).symm
    · rcases Set.mem_iUnion.mp hFor with ⟨⟨m, hmk⟩, ((hCar | hBox) | hNS) | hPat⟩
      · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m k hmk) hCar ⟨x, rfl⟩
      · exact Set.disjoint_left.mp (hBoxForWhit m k hmk.symm) hBox ⟨x, rfl⟩
      · exact Set.disjoint_left.mp ((s24c_06c7b_exactNeckAndSlab_props Qv hLift m).2.2.2 k hmk) ⟨x, rfl⟩ hNS
      · rcases Set.mem_iUnion.mp hPat with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hPatch_props m j).2.2.2.1 k hmk.symm) hj ⟨x, rfl⟩
  have hZfor_col (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (Z_for k) := by
    rw [Set.disjoint_left]; rintro y hy (⟨_, ((hCar | hBox) | hNS) | hPat⟩ | hFor)
    · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear k k) hCar hy
    · exact Set.disjoint_left.mp (hBoxCol k k) hBox hy
    · exact Set.disjoint_left.mp ((s24c_06c7b_exactNeckAndSlab_props Qv hLift k).2.2.1 k) hy hNS
    · rcases Set.mem_iUnion.mp hPat with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((hPatch_props k j).2.2.2.2 k) hj hy
    · rcases Set.mem_iUnion.mp hFor with ⟨⟨m, _⟩, ((hCar | hBox) | hNS) | hPat⟩
      · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m k) hCar hy
      · exact Set.disjoint_left.mp (hBoxCol m k) hBox hy
      · exact Set.disjoint_left.mp ((s24c_06c7b_exactNeckAndSlab_props Qv hLift m).2.2.1 k) hy hNS
      · rcases Set.mem_iUnion.mp hPat with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hPatch_props m j).2.2.2.2 k) hj hy
  obtain ⟨S1, hClearV3_CL, hHalfway, hSphTor, hSphForRet, hSphLoc, hρ_le, hδ_le, hZfor_disj⟩ :=
    sub24Prot_exists_monotone_stage1_handoff_V3 η_fill Qv hLift hEx outCaps sph₀ ε hε
      Z_extra hZ_cl hZ_whit hZ_col Z_for hZfor_cl hZfor_whit hZfor_col ρ_cap hρcap_pos δ_cap hδcap_pos
  refine ⟨S1, hClearV3_CL, ?_⟩
  intro Z_slab hZsl_cl hZsl_disj C0 B
  let sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅ :=
    fun m => (sph₀ m).toRound1SphereOne S1 (hSphTor m) (hSphForRet m) (hSphLoc m)
  have hThin_miss_Zfor (k : Qv.Q.S.κ) (p : StandardHandle) :
      (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∉ Z_for k := fun hz =>
    Set.disjoint_left.mp (hZfor_disj k) ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩ hz
  have hBand_miss_piece (k : Qv.Q.S.κ) (p : StandardHandle) (hp716 : (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
      (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∉ Z_piece k := fun hmem => by
    obtain ⟨q, hq1, hqEq⟩ := s24c_06c7b_baseF_handle_eq_framing S1 k p
    exact hThin_miss_Zfor k p (Or.inl ⟨⟨q, by change (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖; rw [hq1]; exact hp716, hqEq.symm⟩, hmem⟩)
  have hFor_miss_piece (k m : Qv.Q.S.κ) (hmk : m ≠ k) (p : StandardHandle) :
      (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∉ Z_piece m := fun hmem =>
    hThin_miss_Zfor k p (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, hmem⟩))
  -- Step 5: Discharge `Cdx24P2LocalGuardRadialClass S1 G_cg l j`!
  have hBall_in_Opc (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (p : StandardHandle)
      (hpj : ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j) (hp716 : ‖(p.1 : Euc 2)‖ ≤ 7 / 16) :
      (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∈ O_pc ⟨k, j⟩ := by
    rw [show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl,
      s24c_06c7b_baseF_eq_extMap_le716 hEx S1 k hp716]
    refine hRoom_ok k j p.1.1 (hpj.trans (hδ_le k j)) ((S1.ρ k).1 • p.2.1) ?_
    rw [norm_smul, Real.norm_of_nonneg (S1.ρ k).2.1.le]
    exact (mul_le_of_le_one_right (S1.ρ k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ_le k)
  have hClass : ∀ k (j : Fin (S1.C k).g), ¬ S1.isParTorus k j →
      Cdx24P2LocalGuardRadialClass S1 G_cg k j := fun k j _ => by
    rcases hOpc_case ⟨k, j⟩ with hExt | hInt | ⟨z, e, d, he, hd, he16, heR, hcar, hVpatch, hOutU, hDisj⟩
    · left
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hpj, rfl⟩, rfl⟩ hBad
      by_cases hp716 : ‖(p.1 : Euc 2)‖ ≤ 7 / 16
      · exact Set.disjoint_left.mp hExt (hBall_in_Opc k j p hpj hp716) hBad
      · push Not at hp716
        have hp1_lt1 : ‖(p.1 : Euc 2)‖ < 1 := by
          have htri := norm_add_le ((p.1 : Euc 2) - (S1.C k).u j) ((S1.C k).u j)
          rw [sub_add_cancel] at htri
          linarith [show ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j from hpj, (S1.C k).size_in (S1.δ k) j]
        rcases hBad with (((hW | hCol) | hCar) | hNS) | hBox
        · obtain ⟨q, _, hqEq⟩ := s24c_06c7b_baseF_handle_eq_framing S1 k p
          exact Set.disjoint_left.mp (Qv.Q.S.whitney k).disjoint_K ⟨q, hqEq.symm⟩ hW
        · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
          by_cases hmk : m = k
          · subst hmk; exact ((S1.B.base m).collarOK (S1.ρ m).1 (S1.ρ m).2.1 (S1.ρ m).2.2).1 p hp1_lt1 hm
          · exact ((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).2 m (Ne.symm hmk) p
              (Set.image_subset_range _ _ hm)
        · rcases Set.mem_iUnion.mp hCar with ⟨m, hm⟩
          by_cases hmk : m = k
          · exact hBand_miss_piece k p hp716.le (Or.inl (Or.inl (Or.inl (hmk ▸ hm))))
          · exact hFor_miss_piece k m hmk p (Or.inl (Or.inl (Or.inl hm)))
        · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
          by_cases hmk : m = k
          · exact hBand_miss_piece k p hp716.le (Or.inl (Or.inr (hmk ▸ hm)))
          · exact hFor_miss_piece k m hmk p (Or.inl (Or.inr hm))
        · rcases Set.mem_iUnion.mp hBox with ⟨m, hm⟩
          by_cases hmk : m = k
          · exact hBand_miss_piece k p hp716.le (Or.inl (Or.inl (Or.inr ((G_cg k).B_box_sub_B_out (hmk ▸ hm)))))
          · exact hFor_miss_piece k m hmk p (Or.inl (Or.inl (Or.inr ((G_cg m).B_box_sub_B_out hm))))
    · right; left
      rintro _ ⟨_, ⟨p, hpj, rfl⟩, rfl⟩
      have huj_car : cdx24P2PuncCenter ⟨k, j⟩ ∈ Qv.swarmClosedTorusCarrier k ∪ (G_cg k).B_box :=
        hInt (hOpc_mem ⟨k, j⟩)
      have huj_lt716 : ‖(S1.C k).u j‖ < 7 / 16 := by
        rcases huj_car with hC | hB
        · exact mem_ball_zero_iff.mp (hDq_small k (hDq_cov k (SwarmV5.swarmS1PuncPt Qv ⟨k, j⟩) hC).1)
        · by_contra hge; push Not at hge
          exact Set.disjoint_left.mp (hBoxBand k) ((G_cg k).B_box_sub_B_out hB)
            ⟨SwarmV5.swarmS1PuncPt Qv ⟨k, j⟩, hge, rfl⟩
      have hp716 : ‖(p.1 : Euc 2)‖ < 7 / 16 :=
        hδ_lt716 k j huj_lt716 p.1.1 (hpj.trans (hδ_le k j))
      exact hInt (hBall_in_Opc k j p hpj hp716.le)
    · right; right
      have hPat_h : isPatch k j := ⟨z, e, d, he, hd, he16, heR, hcar, hVpatch, hOutU, hDisj⟩
      let z' := Classical.choose hPat_h
      let e' := Classical.choose (Classical.choose_spec hPat_h)
      let d' := Classical.choose (Classical.choose_spec (Classical.choose_spec hPat_h))
      obtain ⟨he', hd', he16', heR', hcar', hVpatch', hOutU', hDisj'⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hPat_h))
      have hPatch_eq : patchOf k j =
          (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z' (cliffR0 + 4 * e') d' := by
        dsimp only [patchOf, z', e', d']; split_ifs; rfl
      have huj_lt716 : ‖(S1.C k).u j‖ < 7 / 16 :=
        mem_ball_zero_iff.mp (hDq_small k (hDq_cov k (SwarmV5.swarmS1PuncPt Qv ⟨k, j⟩) hcar').1)
      refine ⟨z', e', d', he', hd', he16', heR', ?_, ?_, ?_⟩
      · rintro _ ⟨_, ⟨p, hpj, rfl⟩, rfl⟩
        have hp716 : ‖(p.1 : Euc 2)‖ < 7 / 16 :=
          hδ_lt716 k j huj_lt716 p.1.1 (hpj.trans (hδ_le k j))
        exact hVpatch' (hBall_in_Opc k j p hpj hp716.le)
      · exact hDisj'.mono_right fun _ hy => Or.inl (Or.inl (Or.inl hy))
      · intro m j' _ hne
        rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨p, hpj', rfl⟩, hEq⟩
        rw [← hEq] at hy
        have hy_P : (S1.B.base m).F (S1.ρ m) (handleToEuc4 p) ∈ P_all k :=
          Set.mem_iUnion.mpr ⟨j, hPatch_eq ▸ hy⟩
        by_cases hmk : m = k
        · subst hmk
          by_cases hp716 : ‖(p.1 : Euc 2)‖ ≤ 7 / 16
          · have hctr_ne : cdx24P2PuncCenter ⟨m, j⟩ ≠ cdx24P2PuncCenter ⟨m, j'⟩ :=
              fun heq => hne (cdx24P2_puncCenter_unique_in_carrier hEx hcar' heq).symm
            exact Set.disjoint_left.mp (hUpc_sep ⟨m, j⟩ ⟨m, j'⟩ hctr_ne)
              (hOutU' hy) (hOpc_subU ⟨m, j'⟩ (hBall_in_Opc m j' p hpj' hp716))
          · push Not at hp716
            exact hBand_miss_piece m p hp716.le (Or.inr hy_P)
        · exact hFor_miss_piece m k (Ne.symm hmk) p (Or.inr hy_P)
  -- Step 6: Run Pass 0 (`Cdx24P2_72`) + Pass 1 (`Cdx24P2_74`) on `B`!
  have hPass01 : ∀ i : B.Idx, ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1 ∪ B_all) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    obtain ⟨f₀, hf₀_c, hf₀_b, hf₀_d, hf₀_s⟩ :=
      cdx24P2_pass0_clear_all_compactGuards Qv hLift hEx.toFull G_cg
        (B.hf_raw_cont i) (sub24_stepB_bdry_subset_carrierUnion B i)
        (B.hf_raw_disj_bodyNeckSlab i) (B.hf_raw_shell i)
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    have hf₀_bdry_Z : f₀ '' parabLensBdry2D ⊆ Z_bdry := by
      rintro _ ⟨p, hp, rfl⟩; rw [hf₀_b p hp]
      exact sub24_stepB_bdry_subset_carrierUnion B i ⟨p, hp, rfl⟩
    exact cdx24P2_pass1_preserve_compactGuards Qv hLift hEx.toFull S1 hClearV3_CL.2 G_cg hClass
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by
        have hpos := (extra05_r1SlabClearRadius η_fill).pos
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
        linarith))
      hf₀_c (fun p hp => (hf₀_b p hp).trans (B.hf_raw_bdry i p hp)) hf₀_bdry_Z hf₀_d hf₀_s
  choose f₁ hf₁_c hf₁_b hf₁_d hf₁_s using hPass01
  -- Step 7: Build `G_all : ∀ l, Sub24Pass2ANarrowGuardData ... (1 / 256)` and run Pass 2A (`Sub24_06C2`)!
  let B_box_nar (l : Qv.Q.S.κ) : Set M :=
    (Qv.Q.S.whitney l).extMap '' (euc2ProdToEuc4 ''
      (Metric.cthickening (2 * r_nar l) (D_nar l).disc ×ˢ Metric.closedBall (0 : Euc 2) (2 * ρ_box l)))
  have hBboxNar_cl (l : Qv.Q.S.κ) : IsClosed (B_box_nar l) := by
    have hD_cpt : IsCompact (D_nar l).disc :=
      (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
        ((D_nar l).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))
    exact (((hD_cpt.cthickening.prod (isCompact_closedBall (0 : Euc 2) (2 * ρ_box l))).image
      euc2ProdToEuc4CLM.continuous).image (Qv.Q.S.whitney l).contMDiff_extMap.continuous).isClosed
  have hBboxNar_sub_piece (l : Qv.Q.S.κ) : B_box_nar l ⊆ Qv.swarmClosedTorusCarrier l ∪ (G_cg l).B_box :=
    (hBbox_sub l).trans (Set.inter_subset_left.trans (G_cg l).hCover)
  let G_all : ∀ l : Qv.Q.S.κ, Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l
      (sph l).x_hit.1 (Set.range (sph l).sphere.core) := fun l => {
    D_nar := D_nar l
    hNar_sub := (hDnar_sub716 l).trans (Metric.ball_subset_ball (by norm_num : (7 / 16 : ℝ) ≤ 1))
    hNar_punc_dichot := fun j => (hDnar_dich l j).imp
      (fun h => (Metric.closedBall_subset_closedBall (hδ_le l j)).trans h)
      (fun h => h.mono_right (Metric.closedBall_subset_closedBall (hδ_le l j)))
    B_box := B_box_nar l
    hBbox_cl := hBboxNar_cl l
    r_nar := r_nar l
    ε_box := 1 / 2
    hrnar0 := hrnar_pos l
    hεbox0 := by norm_num
    hNar_in_box := fun u hu v hv => by
      have hu_cth : u ∈ Metric.cthickening (2 * r_nar l) (D_nar l).disc := by
        have hD_cpt : IsCompact (D_nar l).disc :=
          (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
            ((D_nar l).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))
        have hne : (D_nar l).disc.Nonempty := ⟨(D_nar l).φ 0, 0, mem_closedBall_self zero_le_one, rfl⟩
        obtain ⟨a, ha, hda⟩ := hD_cpt.exists_infDist_eq_dist hne u
        rw [hD_cpt.cthickening_eq_biUnion_closedBall (by linarith [hrnar_pos l])]
        exact Set.mem_iUnion₂.mpr ⟨a, ha, Metric.mem_closedBall.mpr (hda ▸ hu)⟩
      have hu716 : ‖u‖ < 7 / 16 := mem_ball_zero_iff.mp (hCth_sub716 l hu_cth)
      rw [s24c_06c7b_baseF_eq_extMap_le716 hEx S1 l hu716.le]
      refine ⟨euc2ProdToEuc4 (u, (S1.ρ l).1 • v), ⟨(u, (S1.ρ l).1 • v), ⟨hu_cth, ?_⟩, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]
      have hρ_b : (S1.ρ l).1 ≤ ρ_box l := (hρ_le l).trans (hρcap_le_box l)
      nlinarith [norm_nonneg v, (S1.ρ l).2.1, hρbox_pos l]
    hBbox_disj_sph := Set.disjoint_left.mpr fun y hy hS =>
      (hBbox_sub l hy).2 (Set.mem_iUnion.mpr ⟨l, hS⟩)
    hOutside_Bnar_clear := fun u hu1 _ huNot v hmem => by
      by_cases hu716 : ‖u‖ ≤ 7 / 16
      · rw [s24c_06c7b_baseF_eq_extMap_le716 hEx S1 l hu716] at hmem
        have hw_le : ‖(S1.ρ l).1 • (v : Euc 2)‖ ≤ ρ_cap l := by
          rw [norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]
          exact (mul_le_of_le_one_right (S1.ρ l).2.1.le (mem_closedBall_zero_iff.mp v.2)).trans (hρ_le l)
        exact hOutside256 l u hu716 huNot ((S1.ρ l).1 • v.1) hw_le hmem
      · push Not at hu716
        let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, v)
        refine hBand_miss_piece l p hu716.le ?_
        rcases hmem with ⟨z, hz, hEq⟩ | hNk
        · left; left; left
          rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
          exact ⟨z, hz.1.1, hEq⟩
        · exact Or.inl (Or.inr hNk)
    hx_not_Bnar := hHit_not_Dnar l
  }
  have hForBbox_ret : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (G_all m).B_box (S1.B.swarmRetainedBase S1.ρ l) := fun l m hml => by
    rw [Set.disjoint_left]; rintro y hyB ⟨_, ⟨p, _, rfl⟩, rfl⟩
    rcases hBboxNar_sub_piece m hyB with hCar | hBox
    · exact hFor_miss_piece l m hml p (Or.inl (Or.inl (Or.inl hCar)))
    · exact hFor_miss_piece l m hml p (Or.inl (Or.inl (Or.inr ((G_cg m).B_box_sub_B_out hBox))))
  have hForBbox_sph : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (G_all m).B_box (Set.range (sph l).sphere.core) := fun l m _ =>
    Set.disjoint_left.mpr fun y hyB hS => (hBbox_sub m hyB).2 (Set.mem_iUnion.mpr ⟨l, hS⟩)
  have hf₁_d2 : ∀ i, Disjoint (f₁ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪
        s24cLocalFillUnion S1 ∪ ⋃ m : Qv.Q.S.κ, (G_all m).B_box) := fun i => by
    refine (hf₁_d i).mono_right ?_
    rintro y ((hB | hLoc) | hBox)
    · exact Or.inl (Or.inl (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift
        (sub24_narrowClosedShellUnionC_sub_shell Qv (1 / 256)) hB))
    · exact Or.inl (Or.inr hLoc)
    · rcases Set.mem_iUnion.mp hBox with ⟨m, hm⟩
      rcases hBboxNar_sub_piece m hm with hCar | hG
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hCar⟩))))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨m, hG⟩)
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
    sub24_pass2A_rawFamily_narrowShell Qv hLift hEx.toFull outCaps probe
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.2 (1 / 256) sph G_all
      hForBbox_ret hForBbox_sph C0 B f₁ hf₁_c hf₁_b hf₁_d2 hf₁_s
  -- Step 8: Build `G_base_512 : ∀ l, Sub24TrimConvexBaseGuard ... (1 / 512)` & run Pass 2B (`S24C_06C7A`)!
  obtain ⟨hLo_clear, hHi_in_out⟩ := s24c_06c7b_halfway_hLo_hHi S1 hClearV3_CL hHalfway
  let G_base_512 : ∀ l : Qv.Q.S.κ, Sub24TrimConvexBaseGuard Qv hLift S1 l
      (Set.range (sph l).sphere.core) (sph l).x_hit.1
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 512))) := fun l => {
    D_body := D_q l
    hDsmall := hDq_small l
    S_w := Metric.cthickening (d_512 l) s24cConvexQuarterGuard512
    hSw_cpt := s24c_convexQuarterGuard512_compact.cthickening
    hSw_conv := s24c_convexQuarterGuard512_convex.cthickening (d_512 l)
    hSw_sub := (h512_all l).1
    hPunc_part := fun j => ((h512_all l).2.2.2.2.2.1 j).imp
      (fun h => (Metric.closedBall_subset_closedBall (hδ_le l j)).trans h)
      (fun h => h.mono_left (Metric.closedBall_subset_closedBall (hδ_le l j)))
    hPar_disj := fun j hPar => by
      have hnot := s24c_06c7b_parTorus_not_mem_guard512 S1 hHalfway l (D_q l) (hDq_small l)
        (fun x hx => (hDq_cov l x hx).1) (hDq_eq l) j hPar (hWint_all l j).1
        (lt_of_le_of_lt (hδ_le l j) (hWint_all l j).2)
      exact ((h512_all l).2.2.2.2.2.2 j hnot).mono_left (Metric.closedBall_subset_closedBall (hδ_le l j))
    hBex_miss_sph := by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨_, huS5⟩, hv⟩, rfl⟩, rfl⟩ hS
      have hu716 : ‖u‖ < 7 / 16 := mem_ball_zero_iff.mp ((h512_all l).2.1 huS5)
      rw [s24c_06c7b_baseF_eq_extMap_le716 hEx S1 l hu716.le] at hS
      have hw_le : ‖(S1.ρ l).1 • v‖ ≤ ρ_cap l := by
        rw [norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]
        exact (mul_le_of_le_one_right (S1.ρ l).2.1.le (mem_closedBall_zero_iff.mp hv)).trans (hρ_le l)
      exact (h512_all l).2.2.2.1 u huS5 ((S1.ρ l).1 • v) hw_le (Set.mem_iUnion.mpr ⟨l, hS⟩)
    hBase_avoid := fun u hu1 huret huNot v hK => by
      let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
      have hy_ret : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
        ⟨handleToEuc4 p_u, ⟨p_u, fun j => (huret j).le, rfl⟩, rfl⟩
      rcases hK with (((((hW | hCol) | hCap) | hNS) | hCr) | hNar)
      · exact Set.disjoint_left.mp ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.2.1 hy_ret hW
      · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
        by_cases hml : m = l
        · subst hml; exact ((S1.B.base m).collarOK (S1.ρ m).1 (S1.ρ m).2.1 (S1.ρ m).2.2).1 p_u hu1 hm
        · exact ((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).2 m (Ne.symm hml) p_u
            (Set.image_subset_range _ _ hm)
      · rcases Set.mem_iUnion.mp hCap with ⟨m, ⟨pa, hpa⟩ | ⟨pa, hpa⟩⟩
        · exact Set.disjoint_left.mp (hClearV3_CL.1.1.2.2.2.2.1 l) hy_ret (hCar_sub
            (Set.mem_iUnion.mpr ⟨m, Or.inl ⟨pa.1, ((outCaps.toF3S2.clean.capA m).disc.agrees_boundary pa).trans hpa⟩⟩))
        · exact Set.disjoint_left.mp (hClearV3_CL.1.1.2.2.2.2.1 l) hy_ret (hCar_sub
            (Set.mem_iUnion.mpr ⟨m, Or.inr ⟨pa.1, ((outCaps.toF3S2.clean.capB m).disc.agrees_boundary pa).trans hpa⟩⟩))
      · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
        by_cases hml : m = l
        · subst hml
          by_cases hu716 : ‖u‖ ≤ 7 / 16
          · rw [s24c_06c7b_baseF_eq_extMap_le716 hEx S1 m hu716] at hm
            have hw_le : ‖(S1.ρ m).1 • v.1‖ ≤ ρ_cap m := by
              rw [norm_smul, Real.norm_of_nonneg (S1.ρ m).2.1.le]
              exact (mul_le_of_le_one_right (S1.ρ m).2.1.le (mem_closedBall_zero_iff.mp v.2)).trans (hρ_le m)
            exact (h512_all m).2.2.2.2.1 u hu716 huNot ((S1.ρ m).1 • v.1) hw_le (Or.inr hm)
          · exact hBand_miss_piece m p_u (le_of_not_ge hu716) (Or.inl (Or.inr hm))
        · exact hFor_miss_piece l m hml p_u (Or.inl (Or.inr hm))
      · exact Set.disjoint_left.mp (hClearV3_CL.1.1.2.2.2.2.1 l) hy_ret (hCresc_sub hCr)
      · rcases Set.mem_iUnion.mp hNar with ⟨m, hm⟩
        by_cases hml : m = l
        · subst hml
          by_cases hu716 : ‖u‖ ≤ 7 / 16
          · rw [s24c_06c7b_baseF_eq_extMap_le716 hEx S1 m hu716] at hm
            have hw_le : ‖(S1.ρ m).1 • v.1‖ ≤ ρ_cap m := by
              rw [norm_smul, Real.norm_of_nonneg (S1.ρ m).2.1.le]
              exact (mul_le_of_le_one_right (S1.ρ m).2.1.le (mem_closedBall_zero_iff.mp v.2)).trans (hρ_le m)
            exact (h512_all m).2.2.2.2.1 u hu716 huNot ((S1.ρ m).1 • v.1) hw_le (Or.inl hm)
          · rcases hm with ⟨z, hz, hEq⟩
            refine hBand_miss_piece m p_u (le_of_not_ge hu716) (Or.inl (Or.inl (Or.inl ?_)))
            rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
            exact ⟨z, hz.1.1, hEq⟩
        · rcases hm with ⟨z, hz, hEq⟩
          refine hFor_miss_piece l m hml p_u (Or.inl (Or.inl (Or.inl ?_)))
          rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
          exact ⟨z, hz.1.1, hEq⟩
    hx_notS := (h512_all l).2.2.1
  }
  exact s24c_06c7a_pass2B_rawFamily_to_exact_sep_cIn Qv hLift hEx.toFull outCaps S1
    hCar_sub hCresc_sub hClearV3_CL sph (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 512)
    (by norm_num : (1 / 512 : ℝ) ≤ 1 / 256) hLo_clear hHi_in_out G_base_512
    hZsl_cl hZsl_disj C0 B f₂ hf₂_c hf₂_b hf₂_d hf₂_s

end MonotoneCompactGuardSep

#print axioms s24c_narrowShell512_core_contact_iff
#print axioms s24c_06c7b_parTorus_not_mem_guard512
#print axioms s24c_06c7b_halfway_hLo_hHi
#print axioms s24c_06c7b_exists_monotone_S1_and_exact_sep

end Poincare4DModern.Core
