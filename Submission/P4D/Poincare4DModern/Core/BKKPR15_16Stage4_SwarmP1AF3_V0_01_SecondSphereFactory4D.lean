import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01A_ChartPushAndNeckSep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub3.1` — Unconditional Second Transverse Sphere Factory (V2)
(`BKKPR15_16Stage4_SwarmP1AF3_V0_01_SecondSphereFactory4D`)

Unconditionally proves **`P1AExtraSub3_1_SecondSphereFactoryV2`** (for BOTH
`SwarmP1AStage3ExtraCorePred` and `SwarmP1AStage3ExtraFullPred`, directly against frozen `05A`'s
`SwarmP1AExtraCanonicalInv2` — ZERO `hFreePar` used!), constructing the BKKPR Prop. 16.2
Fig. 16.13 second geometrically transverse sphere family `S'_m` at radius
`chainControlRadius (extra05_r2WhitRadius η_fill) 2` (`= extra05_r2WhitRadius / 8`):

1. **Two-step slab-preserving outer-collar thinning** (`exists_capB_twoStep_slabThin` from `V0_01A`)
   clears all closed external obstacles on the `w 1 = 0` slab and clears `exactNeckAndSlab Qv m` on
   `{‖u‖ ≤ 1/2 - r₀}` while keeping `‖z₂‖ < 63/128` on `{1/2 - r₀ ≤ ‖u‖ < 1/2}`.
2. **`SwarmV5.exists_swarmRound2_exact_contraction_of_capB`** at `η_sph := extra05_r2WhitRadius η_fill`
   builds the exact contraction sphere `D_m` with `Set.range D_m.sphere.core = swarmRound2ExactSphereCore Qv m M_B_thin`.
3. **First-factor radial push-off `v0ChartPush C δ`** (`V0_01A`, lifted via `v0ChartPush_diffeo`
   and `exists_regular_sphere_mapDiffeo_M`) separates `S'_m` algebraically from all
   `exactNeckAndSlab Qv k` while preserving all closed external clearances by compactness.
4. **Normal-fiber shrinking** (`exists_regular_sphere_normal_reparam_M` with `swarmNormalScale2D s_v`)
   shrinks the 4D framing into an `ε`-neighborhood of the compact core inside `C.imgBall ∪ range M_B`,
   discharging `HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2)`.
5. **Unique transverse hit at `(u_hit := swarmContractionHitPole, x_hit m)`**:
   via `SwarmV5Geom.v5geom_whitney_covers_modelQuarter_in_thickening`, `Qv.body_own_whitney_model`,
   `swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16)`,
   `swarmBlendNeckShifted_tangent_range_eq_cliffordParam (1 / 16)`,
   `swarm_reflected_hit_transverse_local`, and `manifoldTransverseSign4D_ne_zero_iff_transverse`.

Also exports the reusable single-sphere builder `v0_exists_secondSphere_one` (with optional
post-push chart diffeomorphism hook for `V0_01C`'s `b_B` arc-slide into `V0SecondSphereFamilyForeignBase`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: Star-Union Control Diameter & Normal-Fiber Shrinking -/

section V0StarRadiusAndNormalShrink

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact `1/10`-tight diameter estimate on `C.imgBall ∪ Set.range (M_B m).disc.framing`:
since `C.imgBall` has diameter `≤ R_W / 12^5` and `M_B` has diameter `R_W / 12` (and they meet
on the outer collar `‖u‖ = 1`), any two points `x, y` satisfy `dist (r x) (r y) < (1 / 10) * R_W (r x)`. -/
lemma v0_star_union_tight_diameter
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (m : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)))
    (hMB_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB_small : HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range M_B.disc.framing)) :
    ∀ x ∈ (Qv.Q.cornerChart m).chart.imgBall ∪ Set.range M_B.disc.framing,
    ∀ y ∈ (Qv.Q.cornerChart m).chart.imgBall ∪ Set.range M_B.disc.framing,
      dist (r x) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r x) := by
  let R_W := extra05_r2WhitRadius η_fill
  let C := (Qv.Q.cornerChart m).chart
  have hRW_1lip : ∀ a b : HalfLine, |R_W a - R_W b| ≤ dist a b := by
    unfold R_W extra05_r2WhitRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  have hr1_eq : ∀ t : HalfLine, extra05_r1CapRadius η_fill t = R_W t / 12 := fun t => by
    unfold extra05_r1CapRadius
    rw [chainControlRadius_eq_div_of_one_lipschitz R_W hRW_1lip]
    norm_num
  have hC_rad_le : ∀ t : HalfLine,
      stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ R_W t / 1000 := fun t => by
    have h1 := stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t
    have h2 := extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t
    have h3 : chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t =
        R_W t / (12 ^ 5 : ℝ) := by
      unfold extra05_r1PreSlabRadius extra05_r1SlabClearRadius extra05_r1WhitRadius
        extra05_r1CapRadius
      repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
        (chainControlRadius_one_lipschitz _ (by omega))]
      rw [chainControlRadius_eq_div_of_one_lipschitz R_W hRW_1lip]
      norm_num; ring
    have hpos : 0 < R_W t := R_W.pos t
    linarith
  have hC_small : HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) C.imgBall :=
    (Qv.Q.cornerChart m).imgBall_small
  -- Shared anchor point `p₀ ∈ C.imgBall ∩ Set.range M_B.disc.framing` on the outer collar `‖u‖ = 1`:
  let u1 : ClosedD2 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
  have hu1_norm : ‖(u1 : Euc 2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [u1]
  let p0h : StandardHandle := (u1, ⟨0, mem_closedBall_self zero_le_one⟩)
  let a0 : M := M_B.disc.framing p0h
  have ha0_MB : a0 ∈ Set.range M_B.disc.framing := ⟨p0h, rfl⟩
  have ha0_C : a0 ∈ C.imgBall := by
    have hEq := hMB_collar p0h (by rw [hu1_norm]; norm_num)
    rw [show a0 = C.scaledEmbed (swarmModelMeridianB.framing p0h) from hEq]
    exact C.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨swarmModelMeridianB.framing p0h,
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p0h, rfl⟩)), rfl⟩
  have hC_dist : ∀ u ∈ C.imgBall, ∀ v ∈ C.imgBall, dist (r u) (r v) < R_W (r u) / 1000 :=
    fun u hu v hv => (hC_small u hu v hv).trans_le (hC_rad_le (r u))
  have hMB_dist : ∀ u ∈ Set.range M_B.disc.framing, ∀ v ∈ Set.range M_B.disc.framing,
      dist (r u) (r v) < R_W (r u) / 12 := fun u hu v hv => by
    simpa only [hr1_eq] using hMB_small u hu v hv
  intro x hx y hy
  rcases hx with hxC | hxM <;> rcases hy with hyC | hyM
  · have h := hC_dist x hxC y hyC
    have hpos := R_W.pos (r x)
    linarith
  · have h1 := hC_dist x hxC a0 ha0_C
    have h2 := hMB_dist a0 ha0_MB y hyM
    have hlip := (abs_le.mp (hRW_1lip (r a0) (r x))).2
    rw [dist_comm] at hlip
    have htri := dist_triangle (r x) (r a0) (r y)
    have hpos := R_W.pos (r x)
    linarith
  · have h1 := hMB_dist x hxM a0 ha0_MB
    have h2 := hC_dist a0 ha0_C y hyC
    have hlip := (abs_le.mp (hRW_1lip (r a0) (r x))).2
    rw [dist_comm] at hlip
    have htri := dist_triangle (r x) (r a0) (r y)
    have hpos := R_W.pos (r x)
    linarith
  · have h := hMB_dist x hxM y hyM
    have hpos := R_W.pos (r x)
    linarith

omit [SecondCountableTopology M] in
/-- Normal-fiber shrinking lemma: if a regular `CInfFramedSphere` has compact core with
`dist (r x) (r y) < (1 / 10) * R_W (r x)` for a 1-Lipschitz `R_W`, shrinking its normal fiber
by a sufficiently small `s_v ∈ (0, 1]` yields `HasControlDiameter r (chainControlRadius R_W 2)`
on the full 4D framing while leaving the 2D core pointwise unchanged. -/
lemma v0_exists_normalShrink_hasControlDiameter
    (hr : Continuous r) {K_obs : Set M}
    (R_W : ControlRadius) (hRW_1lip : ∀ a b : HalfLine, |R_W a - R_W b| ≤ dist a b)
    (S : CInfFramedSphere M K_obs)
    (hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S.framing (y, v)) ∘ sphereLocalFramedMap4D S y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (hCore_tight : ∀ x ∈ Set.range S.core, ∀ y ∈ Set.range S.core,
      dist (r x) (r y) < (1 / 10 : ℝ) * R_W (r x)) :
    ∃ (S' : CInfFramedSphere M K_obs),
      (∀ q : SphereS2, S'.core q = S.core q) ∧
      (∀ q : SphereS2, S'.extMap (q.1, 0) = S.extMap (q.1, 0)) ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (S'.framing (y, v)) ∘ sphereLocalFramedMap4D S' y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      HasControlDiameter r (chainControlRadius R_W 2 (by omega)) (Set.range S'.framing) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hK_cpt : IsCompact (Set.range S.core) := isCompact_range S.core.continuous
  have hK_ne : (Set.range S.core).Nonempty := ⟨S.core swarmContractionHitPole, swarmContractionHitPole, rfl⟩
  -- Minimum of `R_W (r x)` on compact `Set.range S.core`:
  have hRW_cont : Continuous (fun x : M => R_W (r x)) :=
    ((LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      simpa [Real.dist_eq] using hRW_1lip a b).continuous).comp hr
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := hK_cpt.exists_isMinOn hK_ne hRW_cont.continuousOn
  let m0 : ℝ := R_W (r x_min)
  have hm0_pos : 0 < m0 := R_W.pos (r x_min)
  -- Since `S.framing (q, s • v) → S.core q` uniformly on compact `SphereS2 × ClosedD2` as `s → 0`,
  -- pick `s_v ∈ (0, 1]` with `dist (r (S.framing (q, s_v • v))) (r (S.core q)) < m0 / 200`!
  let G : ℝ × (SphereS2 × ClosedD2) → ℝ := fun p =>
    dist (r (S.extMap (p.2.1.1, p.1 • p.2.2.1))) (r (S.core p.2.1))
  have hG_cont : Continuous G := by
    have hmap : Continuous (fun p : ℝ × (SphereS2 × ClosedD2) =>
        S.extMap (p.2.1.1, p.1 • p.2.2.1)) :=
      S.contMDiff_extMap.continuous.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_fst.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
    exact (hr.comp hmap).dist (hr.comp (S.core.continuous.comp (continuous_fst.comp continuous_snd)))
  have hG_zero : ∀ qv : SphereS2 × ClosedD2, G (0, qv) = 0 := fun ⟨q, v⟩ => by
    dsimp only [G]
    rw [zero_smul]
    have h0 : S.extMap (q.1, (0 : Euc 2)) = S.core q :=
      S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩
    rw [h0, dist_self]
  let U_open : Set (ℝ × (SphereS2 × ClosedD2)) := {p | G p < m0 / 200}
  have hU_open : IsOpen U_open := isOpen_lt hG_cont continuous_const
  have hSlice : ({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set (SphereS2 × ClosedD2)) ⊆ U_open := by
    rintro ⟨s, qv⟩ ⟨hs, _⟩
    rcases Set.mem_singleton_iff.mp hs with rfl
    change G (0, qv) < m0 / 200
    rw [hG_zero qv]; positivity
  obtain ⟨U_s, V_qv, hUs_open, _, h0_Us, hUniv_V, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU_open hSlice
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hUs_open 0 (h0_Us rfl)
  let s_v : ℝ := min 1 (ε / 2)
  have hsv_pos : 0 < s_v := lt_min zero_lt_one (half_pos hε)
  have hsv_le1 : s_v ≤ 1 := min_le_left _ _
  have hsv_Us : s_v ∈ U_s := hε_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsv_pos]
    have : s_v ≤ ε / 2 := min_le_right _ _
    linarith)
  obtain ⟨S', hS'_fr, hS'_reg⟩ := exists_regular_sphere_normal_reparam_M S
    (swarmNormalScale2D s_v hsv_pos) (swarmNormalScale2D_mapsTo_closedD2 hsv_pos hsv_le1) hReg
  have hS'_core : ∀ q : SphereS2, S'.core q = S.core q := fun q => by
    change S'.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = S.core q
    rw [hS'_fr]
    change S.framing (q, ⟨(swarmNormalScale2D s_v hsv_pos).toEquiv 0, _⟩) = S.core q
    simp [swarmNormalScale2D, smul_zero]; rfl
  have hS'_ext0 : ∀ q : SphereS2, S'.extMap (q.1, 0) = S.extMap (q.1, 0) := fun q => by
    have h1 := S'.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩
    have h2 := S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩
    exact h1.trans ((hS'_core q).trans h2.symm)
  have hClose : ∀ (q : SphereS2) (v : ClosedD2),
      dist (r (S'.framing (q, v))) (r (S.core q)) < m0 / 200 := fun q v => by
    have hmem : (s_v, (q, v)) ∈ U_open := hProd (Set.mk_mem_prod hsv_Us (hUniv_V trivial))
    have hfr_eq : S'.framing (q, v) = S.extMap (q.1, s_v • v.1) := by
      rw [hS'_fr, ← S.extMap_eq]
      rfl
    rw [hfr_eq]; exact hmem
  refine ⟨S', hS'_core, hS'_ext0, hS'_reg, ?_⟩
  intro x hx y hy
  rcases hx with ⟨⟨q1, v1⟩, rfl⟩
  rcases hy with ⟨⟨q2, v2⟩, rfl⟩
  have h1 := hClose q1 v1
  have h2 := hClose q2 v2
  have hmid := hCore_tight (S.core q1) ⟨q1, rfl⟩ (S.core q2) ⟨q2, rfl⟩
  have hm0_le : m0 ≤ R_W (r (S.core q1)) := hx_min ⟨q1, rfl⟩
  have hlip := (abs_le.mp (hRW_1lip (r (S.core q1)) (r (S'.framing (q1, v1))))).2
  rw [dist_comm] at hlip
  have htri1 := dist_triangle (r (S'.framing (q1, v1))) (r (S.core q1)) (r (S.core q2))
  have htri2 := dist_triangle (r (S'.framing (q1, v1))) (r (S.core q2)) (r (S'.framing (q2, v2)))
  rw [dist_comm (r (S.core q2)) (r (S'.framing (q2, v2)))] at htri2
  have hch2 : chainControlRadius R_W 2 (by omega) (r (S'.framing (q1, v1))) =
      R_W (r (S'.framing (q1, v1))) / 8 := by
    rw [chainControlRadius_eq_div_of_one_lipschitz R_W hRW_1lip]; norm_num
  rw [hch2]
  linarith

end V0StarRadiusAndNormalShrink

/-! ## Section 2: Unique Transverse Hit at Shifted Pole `![1 - δ, 0, 1, 0]` -/

section V0TransverseHitAtShiftedPole

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- `v0Scale1 δ` preserves `DiffTop.ModelWhitneyQuarter` inside `closedBall 0 2` for `0 < δ < 1`. -/
lemma v0Scale1_mem_modelWhitneyQuarter_iff {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : Euc4} (hz2 : ‖z‖ ≤ 2) :
    v0Scale1 δ z ∈ DiffTop.ModelWhitneyQuarter ↔ z ∈ DiffTop.ModelWhitneyQuarter := by
  have h1d : 0 < 1 - δ := by linarith
  have h0 : (v0Scale1 δ z) 0 = (1 - δ) * z 0 := by
    have hf := congrArg (fun v : Euc 2 => v 0) (v0Scale1_fst_of_le2 δ hz2)
    simpa [euc4FstCLM, euc4ToEuc2Prod] using hf
  have h1 : (v0Scale1 δ z) 1 = (1 - δ) * z 1 := by
    have hf := congrArg (fun v : Euc 2 => v 1) (v0Scale1_fst_of_le2 δ hz2)
    simpa [euc4FstCLM, euc4ToEuc2Prod] using hf
  have h2 : (v0Scale1 δ z) 2 = z 2 := by
    have hs := congrArg (fun v : Euc 2 => v 0) (v0Scale1_snd δ z)
    simpa [euc4SndCLM, euc4ToEuc2Prod] using hs
  have h3 : (v0Scale1 δ z) 3 = z 3 := by
    have hs := congrArg (fun v : Euc 2 => v 1) (v0Scale1_snd δ z)
    simpa [euc4SndCLM, euc4ToEuc2Prod] using hs
  unfold DiffTop.ModelWhitneyQuarter
  simp only [Set.mem_ofPred_eq, h0, h1, h2, h3]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    refine ⟨?_, ?_, hc, hd⟩
    · nlinarith
    · exact (mul_eq_zero.mp hb).resolve_left h1d.ne'
  · rintro ⟨ha, hb, hc, hd⟩
    exact ⟨mul_nonneg h1d.le ha, by rw [hb, mul_zero], hc, hd⟩

/-- Exact formula for `v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))` and its `cliffRhoSq` / `ModelWhitneyQuarter`. -/
lemma v0Scale1_cliffordParam_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let z_δ := v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))
    z_δ = WithLp.toLp 2 ![1 - δ, 0, 1, 0] ∧
    cliffRhoSq z_δ = δ ^ 2 ∧
    z_δ ∈ DiffTop.ModelWhitneyQuarter ∧
    z_δ ∈ Metric.ball (0 : Euc4) 2 := by
  have hcl_norm : ‖DiffTop.cliffordParam 1 (0, 0)‖ ≤ 2 := by
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hz_eq : v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0)) = WithLp.toLp 2 ![1 - δ, 0, 1, 0] := by
    have hf := v0Scale1_fst_of_le2 δ hcl_norm
    have hs := v0Scale1_snd δ (DiffTop.cliffordParam 1 (0, 0))
    ext i; fin_cases i
    · have := congrArg (fun v : Euc 2 => v 0) hf
      simpa [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam] using this
    · have := congrArg (fun v : Euc 2 => v 1) hf
      simpa [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam] using this
    · have := congrArg (fun v : Euc 2 => v 0) hs
      simpa [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam] using this
    · have := congrArg (fun v : Euc 2 => v 1) hs
      simpa [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam] using this
  have h1d : 0 < 1 - δ := by linarith
  have hrho : cliffRhoSq (WithLp.toLp 2 ![1 - δ, 0, 1, 0]) = δ ^ 2 := by
    have hn1 : ‖euc4FstCLM (WithLp.toLp 2 ![1 - δ, 0, 1, 0])‖ = 1 - δ := by
      have hsq : ‖euc4FstCLM (WithLp.toLp 2 ![1 - δ, 0, 1, 0])‖ ^ 2 = (1 - δ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc4FstCLM (WithLp.toLp 2 ![1 - δ, 0, 1, 0]))]
    have hn2 : ‖euc4SndCLM (WithLp.toLp 2 ![1 - δ, 0, 1, 0])‖ = 1 := by
      have hsq : ‖euc4SndCLM (WithLp.toLp 2 ![1 - δ, 0, 1, 0])‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4SndCLM, euc4ToEuc2Prod]
      nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![1 - δ, 0, 1, 0]))]
    unfold cliffRhoSq; rw [hn1, hn2]; ring
  have hW : (WithLp.toLp 2 ![1 - δ, 0, 1, 0] : Euc4) ∈ DiffTop.ModelWhitneyQuarter := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [h1d.le]
    · simp
    · simp
    · simp
  have hb2 : (WithLp.toLp 2 ![1 - δ, 0, 1, 0] : Euc4) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![1 - δ, 0, 1, 0] : Euc4)‖ ^ 2 = (1 - δ) ^ 2 + 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1 - δ, 0, 1, 0] : Euc4)]
  exact ⟨hz_eq, hz_eq ▸ hrho, hz_eq ▸ hW, hz_eq ▸ hb2⟩

private lemma v0_scaledEmbed_image_isOpen
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (C : SmoothChart4D M K) (hR4 : 4 * C.scale < C.radius)
    {U : Set Euc4} (hU : IsOpen U) (hU4 : U ⊆ Metric.ball (0 : Euc4) 4) :
    IsOpen (C.scaledEmbed '' U) := by
  have hU_eq : C.scaledEmbed '' U = C.e.source ∩ C.e ⁻¹' (C.scaledAffine '' U) := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall (hU4 hw)
      have hyt : C.scaledAffine w ∈ C.e.target := by
        refine C.closedBall_subset_target ?_
        rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [mem_closedBall_zero_iff.mp hw4, C.scale_pos]
      exact ⟨C.e.map_target hyt, by simpa [SmoothChart4D.scaledEmbed, C.e.right_inv hyt] using ⟨w, hw, rfl⟩⟩
    · rintro ⟨hy_s, ⟨w, hw, hwEq⟩⟩
      refine ⟨w, hw, ?_⟩
      change C.e.symm (C.scaledAffine w) = y
      rw [hwEq, C.e.left_inv hy_s]
  have haff_open : IsOpen (C.scaledAffine '' U) := by
    have haff_eq : C.scaledAffine '' U =
        (fun w : Euc4 => C.scale⁻¹ • (w - C.center)) ⁻¹' U := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        change C.scale⁻¹ • (C.center + C.scale • z - C.center) ∈ U
        rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul]
      · intro hw
        refine ⟨C.scale⁻¹ • (w - C.center), hw, ?_⟩
        change C.center + C.scale • (C.scale⁻¹ • (w - C.center)) = w
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]
    rw [haff_eq]
    have hcont : Continuous (fun w : Euc4 => C.scale⁻¹ • (w - C.center)) :=
      Continuous.const_smul (continuous_id.sub continuous_const) C.scale⁻¹
    exact hU.preimage hcont
  rw [hU_eq]
  exact C.e.continuousOn_toFun.isOpen_inter_preimage C.e.open_source haff_open

private lemma v0_cliffRhoSq_le_mem_carrier
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) {w : Euc4} (hw : cliffRhoSq w ≤ cliffR0 ^ 2) :
    (Qv.Q.cornerChart m).chart.scaledEmbed w ∈ Qv.swarmClosedTorusCarrier m := by
  rcases cliffRhoSq_le_mem_stage_union_puncture hw with hD | ⟨p, hp⟩
  · left; rw [hLift.body_thickening_eq m]; exact ⟨w, hD, rfl⟩
  · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq m p, hp]

private lemma v0_sphereReflectTo_hitPole_zero :
    sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0) = swarmContractionHitPole.1 := by
  rw [sphereReflectTo_hitPole]
  ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, swarmContractionHitPole]

/-- **Transversality at the shifted hit `(x_hit, swarmContractionHitPole)`**:
whenever `S_fin` agrees near `(swarmContractionHitPole, 0)` with
`C.scaledEmbed ∘ v0Scale1 δ ∘ swarmBlendNeckShifted (1 / 16)` (`0 < δ < cliffR0 / 4`) and
`(Qv.Q.S.whitney m).core x_hit = C.scaledEmbed (v0Scale1 δ (cliffordParam 1 (0, 0)))` with
`x_hit.1 ∈ OpenD2`, the Whitney disc `Qv.Q.S.whitney m` and `S_fin` intersect transversely at
`(x_hit, swarmContractionHitPole)` with nonzero `manifoldTransverseSign4D`. -/
lemma v0_shifted_hit_transverse
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) {K_obs : Set M}
    (S_fin : CInfFramedSphere M K_obs)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_small : δ < cliffR0 / 4)
    {x_hit : ClosedD2} (hx_open : (x_hit : Euc 2) ∈ OpenD2)
    (hHit_W : (Qv.Q.S.whitney m).core x_hit =
      (Qv.Q.cornerChart m).chart.scaledEmbed (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))))
    (hHit_S : S_fin.core swarmContractionHitPole =
      (Qv.Q.cornerChart m).chart.scaledEmbed (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))))
    (hExt_near : (fun v : Euc 2 => S_fin.extMap
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) =ᶠ[𝓝 (0 : Euc 2)]
      fun v : Euc 2 => (Qv.Q.cornerChart m).chart.scaledEmbed
        (v0Scale1 δ (swarmBlendNeckShifted (1 / 16)
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)))) :
    manifoldTransverseSign4D P.orient (discCoreMap4D (Qv.Q.S.whitney m))
      (sphereLocalCoreMap4D S_fin swarmContractionHitPole)
      x_hit.1 (sphereLocalCoord4D swarmContractionHitPole) ≠ 0 := by
  let C := (Qv.Q.cornerChart m).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart m).scale_four
  have hδ1 : δ < 1 := by linarith [cliffR0_lt_16]
  have h1d : 0 < 1 - δ := by linarith
  obtain ⟨hz_eq, hz_rho, -, hz_b2⟩ := v0Scale1_cliffordParam_zero hδ0 hδ1
  let z_δ : Euc4 := v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))
  let y₀ : M := C.scaledEmbed z_δ
  have hyW : discCoreMap4D (Qv.Q.S.whitney m) x_hit.1 = y₀ := by
    rw [discCoreMap4D_eq_core]; exact hHit_W
  have hyS_loc : sphereLocalCoreMap4D S_fin swarmContractionHitPole
      (sphereLocalCoord4D swarmContractionHitPole) = y₀ := by
    unfold sphereLocalCoreMap4D
    rw [sphereLocalParam4D_sphereLocalCoord4D]
    exact (S_fin.extMap_eq swarmContractionHitPole ⟨0, mem_closedBall_self zero_le_one⟩).trans hHit_S
  rw [manifoldTransverseSign4D_ne_zero_iff_transverse P.orient (hyW.trans hyS_loc.symm)]
  -- Suffices to prove transversality with the reflected parametrization, then convert via
  -- `swarm_reflected_hit_transverse_local`.
  suffices htr_ref : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney m))
      (fun v : Euc 2 => S_fin.extMap
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) x_hit.1 0 by
    exact swarm_reflected_hit_transverse_local S_fin swarmContractionHitPole htr_ref
  intro _
  let e := chartAt Euc4 y₀
  have hch_eq : chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney m) x_hit.1) = e := by rw [hyW]
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney m) x_hit.1) ∘
      discCoreMap4D (Qv.Q.S.whitney m)) x_hit.1).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney m) x_hit.1) ∘
      fun v : Euc 2 => S_fin.extMap
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) 0).toLinearMap = ⊤
  rw [hch_eq]
  -- Local chart map `e ∘ C.scaledEmbed` is regular (`Bijective fderiv`) at `z_δ ∈ ball 0 4`:
  have hz_b4 : z_δ ∈ Metric.ball (0 : Euc4) 4 :=
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz_b2
  have hC_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed z_δ :=
    (OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hz_b4)
  have heC_cd : ContDiffAt ℝ ∞ (e ∘ C.scaledEmbed) z_δ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y₀)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source _ _))).comp z_δ hC_sm)
  have heC_bij : Function.Bijective (fderiv ℝ (e ∘ C.scaledEmbed) z_δ) :=
    (OpenChart4D_A4.ofSmoothChart4D C hR4).regular z_δ hz_b4
  -- Open neighborhood `V_open` around `z_δ` inside `ball 0 2 ∩ {cliffRhoSq < cliffR0²}`:
  let V_open : Set Euc4 := Metric.ball (0 : Euc4) 2 ∩ {z : Euc4 | cliffRhoSq z < cliffR0 ^ 2}
  have hV_open : IsOpen V_open :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_cliffRhoSq continuous_const)
  have hz_V : z_δ ∈ V_open := ⟨hz_b2, by
    change cliffRhoSq z_δ < cliffR0 ^ 2
    rw [hz_rho]; nlinarith [cliffR0_pos]⟩
  have hV_sub4 : V_open ⊆ Metric.ball (0 : Euc4) 4 :=
    Set.inter_subset_left.trans (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4))
  have hV_img_open : IsOpen (C.scaledEmbed '' V_open) :=
    v0_scaledEmbed_image_isOpen C hR4 hV_open hV_sub4
  -- Part A: Tangent range of `v0ChartUnscale C ∘ discCoreMap4D (Qv.Q.S.whitney m)` at `x_hit.1`
  -- equals `W_sub := {v : Euc4 | v 1 = 0 ∧ v 3 = 0}`!
  let W_sub : Submodule ℝ Euc4 :=
    { carrier := {v : Euc4 | v 1 = 0 ∧ v 3 = 0}
      add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c _ ha => ⟨by simp [ha.1], by simp [ha.2]⟩ }
  let S_sub : Submodule ℝ Euc4 :=
    { carrier := {v : Euc4 | v 0 = 0 ∧ v 2 = 0}
      add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c _ ha => ⟨by simp [ha.1], by simp [ha.2]⟩ }
  let gW : Euc 2 → Euc4 := v0ChartUnscale C ∘ discCoreMap4D (Qv.Q.S.whitney m)
  have hUn_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (v0ChartUnscale C) y₀ := by
    have hy₀_src : y₀ ∈ C.e.source := by
      have hyt : C.scaledAffine z_δ ∈ C.e.target := by
        refine C.closedBall_subset_target ?_
        rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [mem_ball_zero_iff.mp hz_b4, C.scale_pos]
      exact C.e.map_target hyt
    have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e y₀ :=
      (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hy₀_src)
    have haff : ContDiff ℝ ∞ (fun w : Euc4 => C.scale⁻¹ • (w - C.center)) :=
      (contDiff_id.sub contDiff_const).const_smul C.scale⁻¹
    exact haff.contMDiff.contMDiffAt.comp y₀ he_sm
  have hcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (Qv.Q.S.whitney m)) :=
    (Qv.Q.S.whitney m).contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hgW_cd : ContDiffAt ℝ ∞ gW x_hit.1 :=
    contMDiffAt_iff_contDiffAt.mp ((hyW ▸ hUn_sm).comp x_hit.1 (hcore_sm x_hit.1))
  have hgW_near : ∀ᶠ x in 𝓝 x_hit.1,
      discCoreMap4D (Qv.Q.S.whitney m) x = C.scaledEmbed (gW x) ∧
      (gW x) 1 = 0 ∧ (gW x) 3 = 0 := by
    have hcont : ContinuousAt (discCoreMap4D (Qv.Q.S.whitney m)) x_hit.1 :=
      (hcore_sm x_hit.1).continuousAt
    have hmem_V : discCoreMap4D (Qv.Q.S.whitney m) x_hit.1 ∈ C.scaledEmbed '' V_open :=
      ⟨z_δ, hz_V, hyW.symm⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_open,
        hcont.preimage_mem_nhds (hV_img_open.mem_nhds hmem_V)] with x hx_o ⟨w, hwV, hwEq⟩
    have hgw_eq : gW x = w := by
      change v0ChartUnscale C (discCoreMap4D (Qv.Q.S.whitney m) x) = w
      rw [← hwEq, v0ChartUnscale_scaledEmbed C hR4.le (Metric.ball_subset_closedBall (hV_sub4 hwV))]
    have hmem_BP : C.scaledEmbed w ∈ Qv.swarmClosedTorusCarrier m :=
      v0_cliffRhoSq_le_mem_carrier Qv hLift m hwV.2.le
    let x' : ClosedD2 := ⟨x, Metric.ball_subset_closedBall hx_o⟩
    have hx'_core : (Qv.Q.S.whitney m).core x' = C.scaledEmbed w := by
      rw [← discCoreMap4D_eq_core]; exact hwEq.symm
    obtain ⟨w', ⟨hw'Q, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model m ⟨⟨x', hx'_core⟩, hmem_BP⟩
    have hww' : w = w' := C.scaledEmbed_injOn hR4.le
      (Metric.ball_subset_closedBall (hV_sub4 hwV)) hw'4 hw'Eq.symm
    rw [hgw_eq, hww']
    exact ⟨by rw [← hww', hwEq], hw'Q.2.1, hw'Q.2.2.2⟩
  have hgW_range_le : LinearMap.range (fderiv ℝ gW x_hit.1).toLinearMap ≤ W_sub := by
    rintro _ ⟨v, rfl⟩
    have hcoord (i : Fin 4) (hi : ∀ᶠ x in 𝓝 x_hit.1, (gW x) i = 0) :
        (fderiv ℝ gW x_hit.1 v) i = 0 := by
      let πi : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj i
      have hev0 : (πi ∘ gW) =ᶠ[𝓝 x_hit.1] fun _ => (0 : ℝ) := hi
      have h0 : fderiv ℝ (πi ∘ gW) x_hit.1 = 0 := by
        rw [hev0.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) x_hit.1).fderiv
      have hcomp := fderiv_comp x_hit.1 πi.differentiableAt (hgW_cd.differentiableAt (by simp))
      rw [πi.fderiv] at hcomp
      have hv := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) (hcomp.symm.trans h0)
      simpa [πi] using hv
    exact ⟨hcoord 1 (hgW_near.mono fun _ h => h.2.1), hcoord 3 (hgW_near.mono fun _ h => h.2.2)⟩
  have hgW_inj : Function.Injective (fderiv ℝ gW x_hit.1) := by
    have hbij4 := Qv.Q.S.whitney_bij_fderiv m (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩)
    let emb : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod 0)
    have hemb_inj : Function.Injective emb := fun a b hab => by
      have h1 := congrArg euc4FstCLM hab
      simpa [emb, euc4FstCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    have hev_e : e ∘ discCoreMap4D (Qv.Q.S.whitney m) =ᶠ[𝓝 x_hit.1] (e ∘ C.scaledEmbed) ∘ gW :=
      hgW_near.mono fun x hx => by simp only [Function.comp_apply, hx.1]
    have hfd_lhs : fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney m)) x_hit.1 =
        (fderiv ℝ (e ∘ (Qv.Q.S.whitney m).extMap) (emb x_hit.1)).comp emb := by
      have hW_cd : ContDiffAt ℝ ∞ (e ∘ (Qv.Q.S.whitney m).extMap) (emb x_hit.1) := by
        have hmem : (Qv.Q.S.whitney m).extMap (emb x_hit.1) ∈ e.source := by
          change discCoreMap4D (Qv.Q.S.whitney m) x_hit.1 ∈ e.source; rw [hyW]; exact mem_chart_source _ _
        exact contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y₀)).contMDiffAt
            (e.open_source.mem_nhds hmem)).comp _ ((Qv.Q.S.whitney m).contMDiff_extMap _))
      have hce : e ∘ discCoreMap4D (Qv.Q.S.whitney m) = (e ∘ (Qv.Q.S.whitney m).extMap) ∘ emb := rfl
      rw [hce, fderiv_comp x_hit.1 (hW_cd.differentiableAt (by simp)) emb.differentiableAt, emb.fderiv]
    have hfd_rhs : fderiv ℝ ((e ∘ C.scaledEmbed) ∘ gW) x_hit.1 =
        (fderiv ℝ (e ∘ C.scaledEmbed) z_δ).comp (fderiv ℝ gW x_hit.1) := by
      have hgz : gW x_hit.1 = z_δ := by
        change v0ChartUnscale C (discCoreMap4D (Qv.Q.S.whitney m) x_hit.1) = z_δ
        rw [hyW, v0ChartUnscale_scaledEmbed C hR4.le (Metric.ball_subset_closedBall hz_b4)]
      rw [fderiv_comp x_hit.1 (hgz.symm ▸ heC_cd.differentiableAt (by simp)) (hgW_cd.differentiableAt (by simp)), hgz]
    have hbij_e : Function.Bijective (fderiv ℝ (e ∘ (Qv.Q.S.whitney m).extMap) (emb x_hit.1)) := by
      have hemb_eq : handleToEuc4 (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) = emb x_hit.1 := rfl
      have heq : (Qv.Q.S.whitney m).extMap (emb x_hit.1) = y₀ := hyW
      rw [hemb_eq, heq] at hbij4
      exact hbij4
    intro a b hab
    apply hemb_inj; apply hbij_e.1
    change ((fderiv ℝ (e ∘ (Qv.Q.S.whitney m).extMap) (emb x_hit.1)).comp emb) a =
      ((fderiv ℝ (e ∘ (Qv.Q.S.whitney m).extMap) (emb x_hit.1)).comp emb) b
    rw [← hfd_lhs, hev_e.fderiv_eq, hfd_rhs]
    simp [hab]
  have hgW_range_eq : LinearMap.range (fderiv ℝ gW x_hit.1).toLinearMap = W_sub := by
    let eW : Euc 2 ≃ₗ[ℝ] W_sub :=
      { toFun := fun u => ⟨WithLp.toLp 2 ![u 0, 0, u 1, 0], ⟨by simp, by simp⟩⟩
        map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
        map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
        invFun := fun w => WithLp.toLp 2 ![w.1 0, w.1 2]
        left_inv := fun u => by ext i; fin_cases i <;> simp
        right_inv := fun w => Subtype.ext (by ext i; fin_cases i <;> simp [w.2.1, w.2.2]) }
    have hfr_W : Module.finrank ℝ W_sub = Module.finrank ℝ (Euc 2) := eW.symm.finrank_eq
    have hfr_rng : Module.finrank ℝ (LinearMap.range (fderiv ℝ gW x_hit.1).toLinearMap) =
        Module.finrank ℝ (Euc 2) :=
      LinearMap.finrank_range_of_inj hgW_inj
    exact Submodule.eq_of_le_of_finrank_eq hgW_range_le (hfr_rng.trans hfr_W.symm)
  -- Express `e ∘ discCoreMap4D` range as image of `W_sub` under `fderiv (e ∘ C.scaledEmbed) z_δ`:
  have heW_rng : LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney m)) x_hit.1).toLinearMap =
      W_sub.map (fderiv ℝ (e ∘ C.scaledEmbed) z_δ).toLinearMap := by
    have hev_e : e ∘ discCoreMap4D (Qv.Q.S.whitney m) =ᶠ[𝓝 x_hit.1] (e ∘ C.scaledEmbed) ∘ gW :=
      hgW_near.mono fun x hx => by simp only [Function.comp_apply, hx.1]
    have hgz : gW x_hit.1 = z_δ := by
      change v0ChartUnscale C (discCoreMap4D (Qv.Q.S.whitney m) x_hit.1) = z_δ
      rw [hyW, v0ChartUnscale_scaledEmbed C hR4.le (Metric.ball_subset_closedBall hz_b4)]
    rw [hev_e.fderiv_eq, fderiv_comp x_hit.1 (hgz.symm ▸ heC_cd.differentiableAt (by simp))
      (hgW_cd.differentiableAt (by simp)), hgz]
    change LinearMap.range ((fderiv ℝ (e ∘ C.scaledEmbed) z_δ).toLinearMap.comp
      (fderiv ℝ gW x_hit.1).toLinearMap) = _
    rw [LinearMap.range_comp, hgW_range_eq]
  -- Part B: Tangent range of `e ∘ S_fin_reflected` at `0` is image of `S_sub` under `fderiv (e ∘ C.scaledEmbed) z_δ`!
  let L_δ : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((1 - δ) • euc4FstCLM).prod euc4SndCLM)
  have hv0_near_L : v0Scale1 δ =ᶠ[𝓝 (DiffTop.cliffordParam 1 (0, 0))] L_δ := by
    have hcl_b2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 2 := by
      rw [mem_ball_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    filter_upwards [Metric.isOpen_ball.mem_nhds hcl_b2] with z hz
    have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp hz).le
    have hf := v0Scale1_fst_of_le2 δ hz2
    have hs := v0Scale1_snd δ z
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (v0Scale1 δ z)]
    change euc2ProdToEuc4 (euc4FstCLM (v0Scale1 δ z), euc4SndCLM (v0Scale1 δ z)) =
      euc2ProdToEuc4 ((1 - δ) • euc4FstCLM z, euc4SndCLM z)
    rw [hf, hs]
  have hLδ_fd : fderiv ℝ (v0Scale1 δ) (DiffTop.cliffordParam 1 (0, 0)) = L_δ := by
    rw [hv0_near_L.fderiv_eq, L_δ.fderiv]
  let bn : Euc 2 → Euc4 := fun v =>
    swarmBlendNeckShifted (1 / 16) (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)
  have hbn0 : bn 0 = DiffTop.cliffordParam 1 (0, 0) := by
    change swarmBlendNeckShifted (1 / 16) (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0), 0) = _
    rw [v0_sphereReflectTo_hitPole_zero, swarmBlendNeckShifted_hitPole (1 / 16)]
  have hbn_diff : DifferentiableAt ℝ bn 0 :=
    ((contDiff_swarmBlendNeckShifted (1 / 16)).comp
      (((contDiff_sphereReflectTo _).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const)).differentiable (by simp) 0
  have hv0_diff : DifferentiableAt ℝ (v0Scale1 δ) (bn 0) := by
    rw [hbn0]; exact (hv0_near_L.differentiableAt_iff.mpr L_δ.differentiableAt)
  have heS_rng : LinearMap.range (fderiv ℝ (e ∘ fun v : Euc 2 => S_fin.extMap
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) 0).toLinearMap =
      S_sub.map (fderiv ℝ (e ∘ C.scaledEmbed) z_δ).toLinearMap := by
    rw [(hExt_near.fun_comp e).fderiv_eq]
    have hcomp1 : fderiv ℝ ((e ∘ C.scaledEmbed) ∘ (v0Scale1 δ ∘ bn)) 0 =
        (fderiv ℝ (e ∘ C.scaledEmbed) z_δ).comp (fderiv ℝ (v0Scale1 δ ∘ bn) 0) := by
      have hz0 : (v0Scale1 δ ∘ bn) 0 = z_δ := by simp [Function.comp_apply, hbn0, z_δ]
      rw [fderiv_comp 0 (hz0.symm ▸ heC_cd.differentiableAt (by simp)) (hv0_diff.comp 0 hbn_diff), hz0]
    have hcomp2 : fderiv ℝ (v0Scale1 δ ∘ bn) 0 =
        L_δ.comp (fderiv ℝ bn 0) := by
      rw [fderiv_comp 0 hv0_diff hbn_diff, hbn0, hLδ_fd]
    change LinearMap.range (fderiv ℝ ((e ∘ C.scaledEmbed) ∘ (v0Scale1 δ ∘ bn)) 0).toLinearMap = _
    rw [hcomp1, hcomp2]
    change LinearMap.range ((fderiv ℝ (e ∘ C.scaledEmbed) z_δ).toLinearMap.comp
      (L_δ.toLinearMap.comp (fderiv ℝ bn 0).toLinearMap)) = _
    rw [LinearMap.range_comp, LinearMap.range_comp,
      swarmBlendNeckShifted_tangent_range_eq_cliffordParam (1 / 16)]
    -- Compute `LinearMap.range (fderiv (fun u => cliffordParam 1 (u 0, u 1)) 0) = S_sub`, preserved by `L_δ`:
    have hcl_fd : ∀ u : Euc 2,
        fderiv ℝ (fun w : Euc 2 => DiffTop.cliffordParam 1 (w 0, w 1)) 0 u =
          WithLp.toLp 2 ![0, u 0, 0, u 1] := by
      let cl : Euc 2 → Euc4 := fun w => DiffTop.cliffordParam 1 (w 0, w 1)
      let Lcl : Euc 2 →L[ℝ] Euc4 :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 4 => match i with
            | ⟨0, _⟩ => 0
            | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
            | ⟨2, _⟩ => 0
            | ⟨3, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      have hhas : HasFDerivAt cl Lcl 0 := by
        have hpi : HasFDerivAt (fun w : Euc 2 => (fun i : Fin 4 => cl w i))
            (ContinuousLinearMap.pi fun i : Fin 4 => match i with
              | ⟨0, _⟩ => 0
              | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
              | ⟨2, _⟩ => 0
              | ⟨3, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
          refine hasFDerivAt_pi.mpr fun i => ?_
          fin_cases i
          · have h1 := ((Real.hasDerivAt_cos 0).comp_hasFDerivAt 0
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt)
            convert h1 using 1
            · funext w; simp [cl, DiffTop.cliffordParam]
            · ext v; simp [Real.sin_zero]
          · have h1 := ((Real.hasDerivAt_sin 0).comp_hasFDerivAt 0
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt)
            convert h1 using 1
            · funext w; simp [cl, DiffTop.cliffordParam]
            · ext v; simp [Real.cos_zero]
          · have h1 := ((Real.hasDerivAt_cos 0).comp_hasFDerivAt 0
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)
            convert h1 using 1
            · funext w; simp [cl, DiffTop.cliffordParam]
            · ext v; simp [Real.sin_zero]
          · have h1 := ((Real.hasDerivAt_sin 0).comp_hasFDerivAt 0
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)
            convert h1 using 1
            · funext w; simp [cl, DiffTop.cliffordParam]
            · ext v; simp [Real.cos_zero]
        exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hpi
      intro u
      rw [hhas.fderiv]
      ext i; fin_cases i <;> simp [Lcl]
    have hLS : (LinearMap.range (fderiv ℝ (fun w : Euc 2 => DiffTop.cliffordParam 1 (w 0, w 1)) 0).toLinearMap).map
        L_δ.toLinearMap = S_sub := by
      ext v; constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        change L_δ (fderiv ℝ (fun w : Euc 2 => DiffTop.cliffordParam 1 (w 0, w 1)) 0 u) ∈ S_sub
        rw [hcl_fd u]
        exact ⟨by simp [L_δ, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod],
          by simp [L_δ, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]⟩
      · intro hv
        let u : Euc 2 := WithLp.toLp 2 ![(1 - δ)⁻¹ * v 1, v 3]
        refine ⟨fderiv ℝ (fun w : Euc 2 => DiffTop.cliffordParam 1 (w 0, w 1)) 0 u, ⟨u, rfl⟩, ?_⟩
        change L_δ (fderiv ℝ (fun w : Euc 2 => DiffTop.cliffordParam 1 (w 0, w 1)) 0 u) = v
        rw [hcl_fd u]
        ext i; fin_cases i
        · simp [L_δ, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, hv.1]
        · simp [L_δ, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, u,
            mul_inv_cancel_left₀ h1d.ne']
        · simp [L_δ, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, hv.2]
        · simp [L_δ, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, u]
    rw [hLS]
  rw [heW_rng, heS_rng, ← Submodule.map_sup]
  have hWS_top : W_sub ⊔ S_sub = ⊤ := by
    rw [eq_top_iff]; intro w _
    let w1 : Euc4 := WithLp.toLp 2 ![w 0, 0, w 2, 0]
    let w2 : Euc4 := WithLp.toLp 2 ![0, w 1, 0, w 3]
    have hw1 : w1 ∈ W_sub := ⟨by simp [w1], by simp [w1]⟩
    have hw2 : w2 ∈ S_sub := ⟨by simp [w2], by simp [w2]⟩
    have hsum : w1 + w2 = w := by ext i; fin_cases i <;> simp [w1, w2]
    rw [← hsum]
    exact Submodule.add_mem_sup hw1 hw2
  rw [hWS_top, Submodule.map_top, LinearMap.range_eq_top.mpr heC_bij.2]

end V0TransverseHitAtShiftedPole

/-! ## Section 3: Single-Sphere Builder & Closed-Obstacle Assembly -/

section V0SingleSphereBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma v0_cliffRhoSq_scale1_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδc : δ < cliffR0 / 4) {w0 : Euc4} (hw2 : ‖w0‖ ≤ 2)
    (hw0_rho : cliffRhoSq w0 < (cliffR0 / 2) ^ 2) (hw0_n1 : ‖euc4FstCLM w0‖ ≤ 1) :
    cliffRhoSq (v0Scale1 δ w0) ≤ cliffR0 ^ 2 := by
  have h1d : 0 ≤ 1 - δ := by linarith
  have hf_n : ‖euc4FstCLM (v0Scale1 δ w0)‖ = (1 - δ) * ‖euc4FstCLM w0‖ := by
    rw [v0Scale1_fst_of_le2 δ hw2, norm_smul, Real.norm_of_nonneg h1d]
  have hs_n : ‖euc4SndCLM (v0Scale1 δ w0)‖ = ‖euc4SndCLM w0‖ := by rw [v0Scale1_snd]
  have h1_diff : |1 - ‖euc4FstCLM w0‖| ≤ cliffR0 / 2 := by
    have hsq : (1 - ‖euc4FstCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
      unfold cliffRhoSq at hw0_rho; nlinarith [sq_nonneg (1 - ‖euc4SndCLM w0‖)]
    rw [← sq_abs] at hsq; nlinarith [abs_nonneg (1 - ‖euc4FstCLM w0‖), cliffR0_pos]
  have h2_diff : (1 - ‖euc4SndCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
    unfold cliffRhoSq at hw0_rho; nlinarith [sq_nonneg (1 - ‖euc4FstCLM w0‖)]
  have h1_sc : |1 - ‖euc4FstCLM (v0Scale1 δ w0)‖| ≤ 3 * cliffR0 / 4 := by
    rw [hf_n]
    have h1 : 1 - (1 - δ) * ‖euc4FstCLM w0‖ = (1 - ‖euc4FstCLM w0‖) + δ * ‖euc4FstCLM w0‖ := by ring
    rw [h1]
    have hpos_d : 0 ≤ δ * ‖euc4FstCLM w0‖ := mul_nonneg hδ0.le (norm_nonneg _)
    have hle_d : δ * ‖euc4FstCLM w0‖ ≤ cliffR0 / 4 := by nlinarith [norm_nonneg (euc4FstCLM w0)]
    rw [abs_le] at h1_diff ⊢
    constructor <;> linarith
  unfold cliffRhoSq
  rw [hs_n]
  have h1sq : (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖) ^ 2 ≤ (3 * cliffR0 / 4) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖), cliffR0_pos]
  nlinarith [cliffR0_pos]

/-- Reusable single-index second-sphere builder (`v0_exists_secondSphere_one`):
given any `M_B m` satisfying `V0ValidCapBV2` and any closed extra obstacle `Z_extra_m` disjoint
from `Set.range (M_B m).disc.core ∪ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`, constructs a
regular sphere `S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')` at radius
`chainControlRadius (extra05_r2WhitRadius η_fill) 2` avoiding all Stage-1 tori, all foreign
Whitney cores, all Stage-2 `bodyCarrier`s, all `exactNeckAndSlab`, all outer collars, AND
`Z_extra_m`, meeting `(Qv.Q.S.whitney m).core` uniquely and transversely at
`(swarmContractionHitPole, x_hit)` inside `S1.B.swarmRetainedBase S1.ρ m`. -/
theorem v0_exists_secondSphere_one
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (validMB : V0ValidCapBV2 Qv hLift (extra05_r1CapRadius η_fill) M_B)
    (hTor_clear_exact : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (hS2Body_clear_exact : ∀ k l j,
      Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (m : Qv.Q.S.κ)
    (Z_extra_m : Set M) (hZex_cl : IsClosed Z_extra_m)
    (hZex_MB : Disjoint (Set.range (M_B m).disc.core) Z_extra_m)
    (hZex_NS : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) Z_extra_m) :
    ∃ (S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F'))
      (x_hit : ClosedD2),
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
        (Set.range S_fin.framing) ∧
      (∀ l j, Disjoint (Set.range S_fin.core) ((S1.t l).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ l, m ≠ l → Disjoint (Set.range S_fin.core) (Set.range (Qv.Q.S.whitney l).core)) ∧
      (∀ l j, Disjoint (Set.range S_fin.core)
        ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)) ∧
      (∀ k, Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
      (∀ l, Disjoint (Set.range S_fin.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
      Disjoint (Set.range S_fin.core) Z_extra_m ∧
      (x_hit : Euc 2) ∈ OpenD2 ∧
      ‖(x_hit : Euc 2)‖ < 1 / 2 ∧
      (∀ j : Fin (S1.C m).g, (S1.δ m).1 j < ‖(x_hit : Euc 2) - (S1.C m).u j‖) ∧
      S_fin.core swarmContractionHitPole = (Qv.Q.S.whitney m).core x_hit ∧
      S_fin.core swarmContractionHitPole ∈ S1.B.swarmRetainedBase S1.ρ m ∧
      (∀ y : SphereS2, S_fin.core y ∈ Set.range (Qv.Q.S.whitney m).core →
        y = swarmContractionHitPole) ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (Qv.Q.S.whitney m))
        (sphereLocalCoreMap4D S_fin swarmContractionHitPole)
        x_hit.1 (sphereLocalCoord4D swarmContractionHitPole) ≠ 0 := by
  let C := (Qv.Q.cornerChart m).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart m).scale_four
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Assemble closed external obstacles `Z_ext` (disjoint from `D_m.core` at `δ = 0`).
  have hObs := SwarmV5.swarm_twoRound_candidate_grope_lf_and_closed S1 S2_r1
    (fun k j => (S2_r1.GA k j).childA) (fun k j => (S2_r1.GA k j).childB)
    (fun k j => (S2_r1.GB k j).childA) (fun k j => (S2_r1.GB k j).childB)
    (fun k j => S2_r1.branchSmall k (.inl j)) (fun k j => S2_r1.branchSmall k (.inr j))
  let Z_col : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  let Z_w_for : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ m}, Set.range (Qv.Q.S.whitney l.1).core
  let Z_tor : Set M := ⋃ l, ⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D
  let Z_s2b : Set M := ⋃ l, (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB l j).bodyCarrier)
  let Z_ns_for : Set M := ⋃ k : {k : Qv.Q.S.κ // k ≠ m}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k.1
  let Z_ext : Set M := (Z_col ∪ Z_w_for) ∪ (Z_tor ∪ Z_s2b) ∪ (Z_ns_for ∪ Z_extra_m)
  have hZwfor_cl : IsClosed Z_w_for := by
    have hlf : LocallyFinite (fun l : {l : Qv.Q.S.κ // l ≠ m} => Set.range (Qv.Q.S.whitney l.1).core) :=
      (Qv.Q.S.whitney_lf.comp_injective Subtype.val_injective).subset fun l =>
        (Qv.Q.S.whitney l.1).range_core_subset
    exact hlf.isClosed_iUnion fun l => (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
  have hNS_eq_img (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k =
        (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨z, (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hModelNS_cpt : IsCompact v0ModelNeckAndSlab := by
    have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
      isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
    have hNeck_cpt : IsCompact v0ModelExactNeck :=
      hne_cl.isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const))
    have hsl_cl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)
    have hSlab_cpt : IsCompact v0ModelOuterSlab :=
      hsl_cl.isCompact.image swarmModelMeridianB.framing.continuous
    exact hNeck_cpt.union hSlab_cpt
  have hNS_cpt (k : Qv.Q.S.κ) : IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
    rw [hNS_eq_img k]
    exact hModelNS_cpt.image_of_continuousOn
      (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).mono
        fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelNeckAndSlab_subset_ball2 hz)))
  have hNS_sub_img (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
    rw [hNS_eq_img k]
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 hz)), rfl⟩
  have hZnsfor_cl : IsClosed Z_ns_for := by
    have hlf : LocallyFinite (fun k : {k : Qv.Q.S.κ // k ≠ m} =>
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k.1) :=
      (Qv.swarm_corner_balls_lf.comp_injective (Subtype.val_injective (p := fun k => k ≠ m))).subset
        fun k => hNS_sub_img k.1
    exact hlf.isClosed_iUnion fun k => (hNS_cpt k.1).isClosed
  have hZext_cl : IsClosed Z_ext :=
    (((SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv).union hZwfor_cl).union
      (hObs.2.2.1.union hObs.2.2.2.1)).union (hZnsfor_cl.union hZex_cl)
  have hZns_m_cl : IsClosed (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    (hNS_cpt m).isClosed
  -- `Z_ext` is disjoint from `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m` AND from `M_B m .core`:
  have hHalfSlab_eq : (M_B m).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} =
      C.scaledEmbed '' v0ModelOuterSlab := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, (validMB.hCollar m p hp.1).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, validMB.hCollar m p hp.1⟩
  have hNS_disj_Zext : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) Z_ext := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_))
      (Disjoint.union_right ?_ hZex_NS)
    · -- `exactNeckAndSlab Qv m` avoids all outer collars:
      refine disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun x hx hCol => ?_
      rcases hx with ⟨u, hu, rfl⟩ | hSlab
      · have hmem_car : C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ∈
            Qv.swarmClosedTorusCarrier m := by
          have h1 := v0ModelExactNeck_fst_snd hu
          have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
            have hr1b := swarmR1_bounds (u.1 2)
            unfold cliffRhoSq cliffR0
            rw [h1.2.1, h1.2.2.1]
            have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
            have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
              nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith
          exact v0_cliffRhoSq_le_mem_carrier Qv hLift m hrho
        exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m l) hmem_car hCol
      · have hSlab' : x ∈ (M_B m).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
          rw [hHalfSlab_eq]; exact hSlab
        have h1 := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m (M_B m) (validMB.hCollar m)
        exact Set.disjoint_left.mp h1 (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
            (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (fun _ hp => hp.1) hSlab') (Or.inl (Set.mem_iUnion.mpr ⟨l, hCol⟩))
    · -- `exactNeckAndSlab Qv m` avoids all foreign Whitney cores `l ≠ m`:
      refine disjoint_iUnion_right.mpr fun ⟨l, hlm⟩ => Set.disjoint_left.mpr fun x hx hW => ?_
      rcases hx with ⟨u, hu, rfl⟩ | hSlab
      · have hmem_car : C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ∈
            Qv.swarmClosedTorusCarrier m := by
          have h1 := v0ModelExactNeck_fst_snd hu
          have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
            have hr1b := swarmR1_bounds (u.1 2)
            unfold cliffRhoSq cliffR0
            rw [h1.2.1, h1.2.2.1]
            have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
            have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
              nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith
          exact v0_cliffRhoSq_le_mem_carrier Qv hLift m hrho
        exact Set.disjoint_left.mp
          (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hlm.symm) hmem_car hW
      · have hSlab' : x ∈ (M_B m).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
          rw [hHalfSlab_eq]; exact hSlab
        have h1 := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m (M_B m) (validMB.hCollar m)
        exact Set.disjoint_left.mp h1 (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
            (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (fun _ hp => hp.1) hSlab') (Or.inr (Set.mem_iUnion.mpr ⟨l, hW⟩))
    · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j => (hTorNS m l j).symm
    · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
        (disjoint_iUnion_right.mpr fun j =>
          ((hS2Body_clear_exact m l j).1.mono_right (extra05_neckSlab_sub_exactDualCore Qv m (M_B m) (validMB.hCollar m))).symm)
        (disjoint_iUnion_right.mpr fun j =>
          ((hS2Body_clear_exact m l j).2.mono_right (extra05_neckSlab_sub_exactDualCore Qv m (M_B m) (validMB.hCollar m))).symm)
    · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
        (hCorner_pw hkm.symm).mono (hNS_sub_img m) (hNS_sub_img k)
  -- `Z_ext` also avoids `Set.range (M_B m).disc.core`, and `Z_w_own := Set.range (Qv.Q.S.whitney m).core`:
  have hMB_core_disj_Zext : Disjoint (Set.range (M_B m).disc.core) Z_ext := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_))
      (Disjoint.union_right ?_ hZex_MB)
    · exact disjoint_iUnion_right.mpr (validMB.hOuterCollarCore m)
    · exact disjoint_iUnion_right.mpr fun l => validMB.hWhitneyCore m l.1
    · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
        ((hTor_clear_exact m l j).mono_right Set.subset_union_right).symm
    · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
        (disjoint_iUnion_right.mpr fun j =>
          ((hS2Body_clear_exact m l j).1.mono_right Set.subset_union_right).symm)
        (disjoint_iUnion_right.mpr fun j =>
          ((hS2Body_clear_exact m l j).2.mono_right Set.subset_union_right).symm)
    · refine disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ => Set.disjoint_left.mpr fun x ⟨u, hu⟩ hk => ?_
      by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (validMB.hInner_clear_neckSlab m k) ⟨u, hu_half, hu⟩ hk
      · have hslab : x ∈ C.scaledEmbed '' v0ModelOuterSlab := by
          rw [← hHalfSlab_eq]
          exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨not_lt.mp hu_half, rfl⟩, hu⟩
        exact Set.disjoint_left.mp (hCorner_pw hkm.symm)
          (hNS_sub_img m (by rw [hNS_eq_img m]; exact Set.image_mono Set.subset_union_right hslab))
          (hNS_sub_img k hk)
  -- Also include `Set.range (Qv.Q.S.whitney m).core` in `Z_ext_sheets` for `exists_capB_twoStep_slabThin`,
  -- so both contraction sheets of `M_B_thin` avoid `Qv.Q.S.whitney m .core` (needed by `exists_swarmRound2_exact_contraction_of_capB`)!
  let Z_ext_sheets : Set M := Z_ext ∪ Set.range (Qv.Q.S.whitney m).core
  have hZextS_cl : IsClosed Z_ext_sheets :=
    hZext_cl.union (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed
  have hSlab_disj_ZextS : Disjoint ((M_B m).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_ext_sheets := by
    refine Disjoint.union_right (by
      rw [hHalfSlab_eq]
      exact hNS_disj_Zext.mono_left (by rw [hNS_eq_img m]; exact Set.image_mono Set.subset_union_right)) ?_
    have h1 := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m (M_B m) (validMB.hCollar m)
    exact (h1.mono_left (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
        (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) fun _ hp => hp.1)).mono_right fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩)
  have hCore_disj_ZextS : Disjoint (Set.range (M_B m).disc.core) Z_ext_sheets :=
    Disjoint.union_right hMB_core_disj_Zext (validMB.hWhitneyCore m m)
  -- Step 2: Two-step slab-preserving thinning of `M_B m`!
  obtain ⟨M_B_thin, r₀, hr₀_pos, hr₀_lt, hThin_collar, hThin_sub, hThin_ext, hThin_ns_in, hThin_snd_collar⟩ :=
    exists_capB_twoStep_slabThin C hR4 (M_B m) (validMB.hCollar m)
      hZextS_cl hZns_m_cl hSlab_disj_ZextS hCore_disj_ZextS (validMB.hInner_clear_neckSlab m m)
  -- Step 3: Build exact-neck contraction sphere `D_m` at `η_sph := extra05_r2WhitRadius η_fill`!
  have hChart_small : ∀ t : HalfLine,
      stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
        chainControlRadius (extra05_r2WhitRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
      ((extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t).trans
        ((chainControlRadius_le_self _ (by omega) t).trans
          ((extra05_r1PreSlab_le_r1SlabClear η_fill t).trans
            ((extra05_r1SlabClear_le_r1Whit η_fill t).trans
              (extra05_r1Whit_le_r1Cap η_fill t)))))
  obtain ⟨D_m, hDm_neck, hDm_cap, hDm_core_eq⟩ :=
    SwarmV5.exists_swarmRound2_exact_contraction_of_capB Qv hLift m M_B_thin hThin_collar
      (fun s l => (hThin_ext s).mono_right fun _ hy =>
        Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩)))))
      (fun s l => (hThin_ext s).mono_right fun _ hy => by
        by_cases hlm : l = m
        · subst hlm; exact Or.inr hy
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlm⟩, hy⟩)))))
      ((validMB.hSmall m).mono hThin_sub) hChart_small
  -- Verify `Set.range D_m.sphere.core` is compact and disjoint from `Z_ext`:
  have hDm_core_mem : ∀ x ∈ Set.range D_m.sphere.core,
      (∃ u ∈ swarmContractionNeck,
        C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) = x) ∨
      (∃ (s : Bool) (u : ClosedD2), M_B_thin.disc.framing (u, swarmContractionOffset s) = x) := by
    intro x hx
    rw [hDm_core_eq] at hx
    rcases hx with (⟨u, hu, hEq⟩ | ⟨u, hEq⟩) | ⟨u, hEq⟩
    · exact Or.inl ⟨u, hu, hEq⟩
    · exact Or.inr ⟨true, u, hEq⟩
    · exact Or.inr ⟨false, u, hEq⟩
  have hDm_core_sub_star : Set.range D_m.sphere.core ⊆ C.imgBall ∪ Set.range (M_B m).disc.framing := by
    intro x hx
    rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
    · exact Or.inl (hNS_sub_img m (by rw [hNS_eq_img m]; exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩))
    · exact Or.inr (hThin_sub ⟨(u, swarmContractionOffset s), rfl⟩)
  have hDm_disj_Zext : Disjoint (Set.range D_m.sphere.core) Z_ext := by
    rw [Set.disjoint_left]; intro x hx hz
    rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
    · exact Set.disjoint_left.mp hNS_disj_Zext
        (by rw [hNS_eq_img m]; exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩) hz
    · exact Set.disjoint_left.mp (hThin_ext s) ⟨u, rfl⟩ (Or.inl hz)
  -- Step 4: Compact subsets for choosing small `δ > 0`:
  -- (a) `D_m.sphere.core '' Set.univ` avoids `Z_ext`, and `D_m.sphere.framing` avoids `stage3WhitneyObstacle`:
  obtain ⟨δ_diffeo, hδd_pos, hδd_le1, hδd_mk⟩ := exists_v0Scale1_diffeo_thresh
  obtain ⟨δ_ext, hδext_pos, _, hδext_clear⟩ := v0ChartPush_compact_avoids_closed C hR4
    (isCompact_range D_m.sphere.core.continuous) hZext_cl hDm_disj_Zext
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨δ_obs, hδobs_pos, _, hδobs_clear⟩ := v0ChartPush_compact_avoids_closed C hR4
    (isCompact_range D_m.sphere.framing.continuous) Qv.Q.S.isClosed_obstacleW D_m.sphere.disjoint_K
  -- (b) Inner-sheet compactum `{‖u‖ ≤ 1/2 - r₀}` avoids `exactNeckAndSlab Qv m`:
  let A_in : Set M := (⋃ s : Bool, (fun u : ClosedD2 => M_B_thin.disc.framing (u, swarmContractionOffset s)) ''
    {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀})
  have hAin_cpt : IsCompact A_in := by
    refine isCompact_iUnion fun s => ?_
    have hcl : IsClosed {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀} :=
      isClosed_le (continuous_subtype_val.norm) continuous_const
    exact hcl.isCompact.image
      (M_B_thin.disc.framing.continuous.comp (continuous_id.prodMk continuous_const))
  have hAin_disj_ns : Disjoint A_in (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    refine disjoint_iUnion_left.mpr fun s => Set.disjoint_left.mpr fun x ⟨u, hu, hEq⟩ hns => ?_
    dsimp only at hEq; rw [← hEq] at hns
    exact hThin_ns_in s u hu hns
  obtain ⟨δ_in, hδin_pos, _, hδin_clear⟩ := v0ChartPush_compact_avoids_closed C hR4 hAin_cpt hZns_m_cl hAin_disj_ns
  -- (c) Exterior of pole neighborhood `U_poleᶜ` avoids `Set.range (Qv.Q.S.whitney m).core`:
  let U_pole : Set SphereS2 := {y : SphereS2 | |y.1 2| < 1 / 2 ∧
    cliffRhoSq (swarmBlendNeckShifted (1 / 16) (y.1, 0)) < (cliffR0 / 2) ^ 2}
  have hUpole_open : IsOpen U_pole :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const).inter
      (isOpen_lt (continuous_cliffRhoSq.comp
        ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const)))
        continuous_const)
  have hpole_mem_U : swarmContractionHitPole ∈ U_pole := by
    refine ⟨by simp [swarmContractionHitPole], ?_⟩
    rw [swarmBlendNeckShifted_hitPole (1 / 16)]
    have h0 : cliffRhoSq (DiffTop.cliffordParam 1 (0, 0)) = 0 := by
      have hn1 : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
        have hsq : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
        nlinarith [norm_nonneg (euc4FstCLM (DiffTop.cliffordParam 1 (0, 0)))]
      have hn2 : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
        have hsq : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
        nlinarith [norm_nonneg (euc4SndCLM (DiffTop.cliffordParam 1 (0, 0)))]
      unfold cliffRhoSq; rw [hn1, hn2]; norm_num
    rw [h0]; nlinarith [cliffR0_pos]
  have hAout_cpt : IsCompact (D_m.sphere.core '' U_poleᶜ) :=
    hUpole_open.isClosed_compl.isCompact.image D_m.sphere.core.continuous
  have hAout_disj_W : Disjoint (D_m.sphere.core '' U_poleᶜ) (Set.range (Qv.Q.S.whitney m).core) := by
    rw [Set.disjoint_left]; rintro _ ⟨y, hyU, rfl⟩ ⟨x, hx⟩
    have hEq := (D_m.unique_whitney_hit m x y hx).2.2
    exact hyU (hEq ▸ hpole_mem_U)
  obtain ⟨δ_uniq, hδuniq_pos, _, hδuniq_clear⟩ := v0ChartPush_compact_avoids_closed C hR4 hAout_cpt
    (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed hAout_disj_W
  -- (d) Shifted pole avoids bad region `B_bad` of `Qv.Q.S.whitney m`:
  let B_bad : Set ClosedD2 := {x : ClosedD2 | 1 / 2 ≤ ‖(x : Euc 2)‖} ∪
    ⋃ j : Fin (S1.C m).g, {x : ClosedD2 | ‖(x : Euc 2) - (S1.C m).u j‖ ≤ (S1.δ m).1 j}
  have hBbad_cl : IsClosed B_bad :=
    (isClosed_le continuous_const continuous_subtype_val.norm).union
      (isClosed_iUnion_of_finite fun j =>
        isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)
  let Z_bad : Set M := (Qv.Q.S.whitney m).core '' B_bad
  have hZbad_cl : IsClosed Z_bad := (hBbad_cl.isCompact.image (Qv.Q.S.whitney m).core.continuous).isClosed
  have hq_not_Zbad : Disjoint ({Qv.Q.q m} : Set M) Z_bad := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨x, hx_bad, hx_eq⟩
    obtain ⟨x₀, hx₀_eq, _, hx₀_band, hx₀_uniq⟩ := Qv.Q.private_hit_room m
    have hxx0 : x = x₀ := congrArg Prod.snd (hx₀_uniq m x hx_eq)
    subst hxx0
    rcases hx_bad with hge | hj_mem
    · change (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ at hge
      linarith [Qv.Q.bandStart_lt_half m, hx₀_band]
    · rcases Set.mem_iUnion.mp hj_mem with ⟨j, hj⟩
      change ‖(x : Euc 2) - (S1.C m).u j‖ ≤ (S1.δ m).1 j at hj
      have hcl := (S1.C m).private_hit_clear x hx₀_eq j
      have hle := ((S1.δ m).2 j).2
      linarith
  obtain ⟨δ_bad, hδbad_pos, _, hδbad_clear⟩ :=
    v0ChartPush_compact_avoids_closed C hR4 isCompact_singleton hZbad_cl hq_not_Zbad
  -- Pick `δ > 0` strictly below all 6 thresholds and `cliffR0 / 4`:
  let δ_min : ℝ := min (min (min δ_diffeo (cliffR0 / 8)) (min δ_ext δ_obs)) (min δ_in (min δ_uniq δ_bad))
  let δ : ℝ := δ_min / 2
  have hδmin_pos : 0 < δ_min :=
    lt_min (lt_min (lt_min hδd_pos (by linarith [cliffR0_pos])) (lt_min hδext_pos hδobs_pos))
      (lt_min hδin_pos (lt_min hδuniq_pos hδbad_pos))
  have hδ_pos : 0 < δ := half_pos hδmin_pos
  have hδ_lt_min : δ < δ_min := half_lt_self hδmin_pos
  have hδ_lt_d : δ < δ_diffeo :=
    hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_lt_cliff : δ < cliffR0 / 4 := by
    have h1 : δ < cliffR0 / 8 :=
      hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    linarith [cliffR0_pos]
  have hδ_lt_ext : δ < δ_ext :=
    hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_lt_obs : δ < δ_obs :=
    hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_lt_in : δ < δ_in :=
    hδ_lt_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt_uniq : δ < δ_uniq :=
    hδ_lt_min.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_lt_bad : δ < δ_bad :=
    hδ_lt_min.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ1 : δ < 1 := by linarith [cliffR0_lt_16]
  -- Step 5: Lift `v0Scale1 δ` to `Ψ_δ : SmoothDiffeo4D M`, transport `D_m.sphere`, and shrink normal fiber!
  obtain ⟨ψ_δ, hψ_δ⟩ := hδd_mk δ hδ_pos.le hδ_lt_d.le
  obtain ⟨Ψ_δ, hΨ_δ⟩ := v0ChartPush_diffeo C hR4 ψ_δ hψ_δ
  -- `Ψ_δ '' Set.range D_m.sphere.framing` avoids `stage3WhitneyObstacle P Qv.Q.S.F'`:
  have hΨ_obs : Disjoint (Ψ_δ '' Set.range D_m.sphere.framing) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    have hEq : Ψ_δ '' Set.range D_m.sphere.framing = v0ChartPush C δ '' Set.range D_m.sphere.framing := by
      ext y; simp [hΨ_δ]
    rw [hEq]
    exact hδobs_clear δ hδ_pos.le hδ_lt_obs.le
  obtain ⟨S_raw, hSraw_fr, hSraw_ext, hSraw_reg⟩ :=
    exists_regular_sphere_mapDiffeo_M D_m.sphere Ψ_δ hΨ_obs D_m.regular
  have hSraw_core : ∀ q : SphereS2, S_raw.core q = v0ChartPush C δ (D_m.sphere.core q) := fun q => by
    change S_raw.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hSraw_fr, hΨ_δ]; rfl
  have hSraw_core_sub_star : Set.range S_raw.core ⊆ C.imgBall ∪ Set.range (M_B m).disc.framing := by
    rintro _ ⟨q, rfl⟩
    rw [hSraw_core q]
    by_cases h3 : D_m.sphere.core q ∈ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3
    · exact Or.inl (v0ChartPush_maps_imgBall C hR4 hδ_pos.le hδ1.le
        (C.scaledEmbed_subset_imgBall hR4.le
          ((Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4))) h3)))
    · rw [v0ChartPush_eq_self_outside C hR4 δ h3]
      exact hDm_core_sub_star ⟨q, rfl⟩
  have hRW_1lip : ∀ a b : HalfLine,
      |extra05_r2WhitRadius η_fill a - extra05_r2WhitRadius η_fill b| ≤ dist a b := by
    unfold extra05_r2WhitRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  obtain ⟨S_fin, hSfin_core_eq, hSfin_ext0, hSfin_reg, hSfin_small⟩ :=
    v0_exists_normalShrink_hasControlDiameter P.continuous_r (extra05_r2WhitRadius η_fill) hRW_1lip
      S_raw hSraw_reg fun x hx y hy =>
        v0_star_union_tight_diameter Qv m (M_B m) (validMB.hCollar m) (validMB.hSmall m)
          x (hSraw_core_sub_star hx) y (hSraw_core_sub_star hy)
  have hSfin_core : ∀ q : SphereS2, S_fin.core q = v0ChartPush C δ (D_m.sphere.core q) := fun q =>
    (hSfin_core_eq q).trans (hSraw_core q)
  -- Step 6: Verify external clearances (`Z_ext`) and exact neck/slab clearance (`m` and `k ≠ m`)!
  have hSfin_disj_Zext : Disjoint (Set.range S_fin.core) Z_ext := by
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hx
    rw [hSfin_core q] at hx
    exact Set.disjoint_left.mp (hδext_clear δ hδ_pos.le hδ_lt_ext.le) ⟨D_m.sphere.core q, ⟨q, rfl⟩, rfl⟩ hx
  have hSfin_disj_NS_m : Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hns
    rw [hSfin_core q] at hns
    rcases hDm_core_mem (D_m.sphere.core q) ⟨q, rfl⟩ with ⟨u, hu, huEq⟩ | ⟨s, u, huEq⟩
    · -- Neck point: `v0Scale1_neckAndSlab_disjoint_self`!
      rw [← huEq] at hns
      have hz4 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelExactNeck_fst_snd hu).2.2.2.2.2)
      rw [v0ChartPush_scaledEmbed C hR4 δ hz4] at hns
      obtain ⟨w, hw, hwEq⟩ := (hNS_eq_img m) ▸ hns
      have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelNeckAndSlab_subset_ball2 hw))
      have hv_eq : v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0)) = w :=
        C.scaledEmbed_injOn hR4.le
          (by rw [mem_closedBall_zero_iff]; exact (v0Scale1_norm_le hδ_pos.le hδ1.le _).trans (mem_closedBall_zero_iff.mp hz4))
          hw4 hwEq.symm
      exact Set.disjoint_left.mp (v0Scale1_neckAndSlab_disjoint_self hδ_pos hδ1)
        ⟨_, Or.inl ⟨u, hu, rfl⟩, hv_eq⟩ hw
    · -- Cap sheet point `M_B_thin.disc.framing (u, swarmContractionOffset s)`: 3 radial cases!
      rw [← huEq] at hns
      by_cases hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      · -- Outer half-collar: on `v0ModelOuterSlab`, separated by `v0Scale1_neckAndSlab_disjoint_self`!
        let p_h : StandardHandle := (u, swarmContractionOffset s)
        have hp_w1 : (p_h.2 : Euc 2) 1 = 0 := by cases s <;> simp [p_h, swarmContractionOffset]
        rw [hThin_collar p_h hge] at hns
        have hz4 : swarmModelMeridianB.framing p_h ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p_h, rfl⟩))
        rw [v0ChartPush_scaledEmbed C hR4 δ hz4] at hns
        obtain ⟨w, hw, hwEq⟩ := (hNS_eq_img m) ▸ hns
        have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelNeckAndSlab_subset_ball2 hw))
        have hv_eq : v0Scale1 δ (swarmModelMeridianB.framing p_h) = w :=
          C.scaledEmbed_injOn hR4.le
            (by rw [mem_closedBall_zero_iff]; exact (v0Scale1_norm_le hδ_pos.le hδ1.le _).trans (mem_closedBall_zero_iff.mp hz4))
            hw4 hwEq.symm
        exact Set.disjoint_left.mp (v0Scale1_neckAndSlab_disjoint_self hδ_pos hδ1)
          ⟨_, Or.inr ⟨p_h, ⟨hge, hp_w1⟩, rfl⟩, hv_eq⟩ hw
      · push Not at hge
        by_cases hmid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
        · -- Inner collar band `{1/2 - r₀ ≤ ‖u‖ < 1/2}`: `‖z₂‖ < 63/128` preserved by `v0Scale1 δ`!
          obtain ⟨hz_in_b2, hz_snd_lt⟩ := hThin_snd_collar s u hmid hge
          rcases hz_in_b2 with ⟨z0, hz0_b2, hz0_eq⟩
          have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz0_b2)
          rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz_snd_lt
          rw [← hz0_eq, v0ChartPush_scaledEmbed C hR4 δ hz0_4] at hns
          obtain ⟨w, hw, hwEq⟩ := (hNS_eq_img m) ▸ hns
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (v0ModelNeckAndSlab_subset_ball2 hw))
          have hv_eq : v0Scale1 δ z0 = w :=
            C.scaledEmbed_injOn hR4.le
              (by rw [mem_closedBall_zero_iff]; exact (v0Scale1_norm_le hδ_pos.le hδ1.le _).trans (mem_closedBall_zero_iff.mp hz0_4))
              hw4 hwEq.symm
          have h63 := (v0ModelNeckAndSlab_norm_bounds hw).2
          rw [← hv_eq, v0Scale1_snd] at h63
          linarith
        · -- Core disk `{‖u‖ ≤ 1/2 - r₀}`: cleared by compactness `hδin_clear`!
          push Not at hmid
          exact Set.disjoint_left.mp (hδin_clear δ hδ_pos.le hδ_lt_in.le)
            ⟨M_B_thin.disc.framing (u, swarmContractionOffset s),
              Set.mem_iUnion.mpr ⟨s, u, hmid.le, rfl⟩, rfl⟩ hns
  -- Step 7: Unique transverse hit at `(u_hit := swarmContractionHitPole, x_hit)`!
  obtain ⟨hz_eq, hz_rho, hz_W, hz_b2⟩ := v0Scale1_cliffordParam_zero hδ_pos hδ1
  have hHit_S : S_fin.core swarmContractionHitPole =
      C.scaledEmbed (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))) := by
    rw [hSfin_core swarmContractionHitPole, hDm_neck swarmContractionHitPole
      (by simp [swarmContractionNeck, swarmContractionHitPole]),
      swarmBlendNeckShifted_hitPole (1 / 16)]
    have hcl4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    exact v0ChartPush_scaledEmbed C hR4 δ hcl4
  obtain ⟨x_hit, hx_hit_eq⟩ :=
    SwarmV5Geom.v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift m
      (by rw [hz_rho]; nlinarith [cliffR0_pos]) hz_W
  have hHit_not_bad : x_hit ∉ B_bad := by
    intro hbad
    obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse m
    have hpush_q : v0ChartPush C δ (Qv.Q.q m) = (Qv.Q.S.whitney m).core x_hit := by
      rw [hx_hit_eq, hq_eq]
      have hcl4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
        nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
      exact v0ChartPush_scaledEmbed C hR4 δ hcl4
    exact Set.disjoint_left.mp (hδbad_clear δ hδ_pos.le hδ_lt_bad.le)
      ⟨Qv.Q.q m, rfl, hpush_q⟩ ⟨x_hit, hbad, rfl⟩
  have hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2 := by
    by_contra hle; push Not at hle; exact hHit_not_bad (Or.inl hle)
  have hx_open : (x_hit : Euc 2) ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; linarith
  have hx_ret : ∀ j : Fin (S1.C m).g, (S1.δ m).1 j < ‖(x_hit : Euc 2) - (S1.C m).u j‖ := by
    intro j; by_contra hle; push Not at hle; exact hHit_not_bad (Or.inr (Set.mem_iUnion.mpr ⟨j, hle⟩))
  have hHit_mem_base : S_fin.core swarmContractionHitPole ∈ S1.B.swarmRetainedBase S1.ρ m := by
    rw [hHit_S, ← hx_hit_eq]
    refine ⟨handleToEuc4 (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩),
      ⟨(x_hit, ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (hx_ret j).le, rfl⟩, ?_⟩
    change (Qv.Q.S.whitney m).extMap (preparedThinMap (S1.ρ m).1 (S1.B.a m)
      (euc2ProdToEuc4 (x_hit.1, (0 : Euc 2)))) = (Qv.Q.S.whitney m).core x_hit
    rw [preparedThinMap_product_eq_v3, smul_zero]
    exact (Qv.Q.S.whitney m).extMap_eq (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hHit_uniq : ∀ y : SphereS2, S_fin.core y ∈ Set.range (Qv.Q.S.whitney m).core →
      y = swarmContractionHitPole := by
    intro y hyW
    by_cases hyU : y ∈ U_pole
    · have hy_neck : y ∈ swarmContractionNeck := hyU.1.le
      have hyn_eq := hDm_neck y hy_neck
      have hz2 : ‖swarmBlendNeckShifted (1 / 16) (y.1, 0)‖ ≤ 2 :=
        (mem_ball_zero_iff.mp (v0ModelExactNeck_fst_snd hy_neck).2.2.2.2.2).le
      have hz4 : swarmBlendNeckShifted (1 / 16) (y.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) (mem_closedBall_zero_iff.mpr hz2)
      have hSy : S_fin.core y = C.scaledEmbed (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (y.1, 0))) := by
        rw [hSfin_core y, hyn_eq, v0ChartPush_scaledEmbed C hR4 δ hz4]
      -- Show `cliffRhoSq (v0Scale1 δ (neck y)) ≤ cliffR0 ^ 2`:
      let w0 : Euc4 := swarmBlendNeckShifted (1 / 16) (y.1, 0)
      have hw0_rho : cliffRhoSq w0 < (cliffR0 / 2) ^ 2 := hyU.2
      have hw0_n1_le : ‖euc4FstCLM w0‖ ≤ 1 := by
        rw [(v0ModelExactNeck_fst_snd hy_neck).2.1]; exact (swarmR1_bounds (y.1 2)).2
      have hrho_sc : cliffRhoSq (v0Scale1 δ w0) ≤ cliffR0 ^ 2 :=
        v0_cliffRhoSq_scale1_le hδ_pos hδ1 hδ_lt_cliff hz2 hw0_rho hw0_n1_le
      have hmem_car : S_fin.core y ∈ Qv.swarmClosedTorusCarrier m := by
        rw [hSy]; exact v0_cliffRhoSq_le_mem_carrier Qv hLift m hrho_sc
      obtain ⟨w', ⟨hw'Q, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model m ⟨hyW, hmem_car⟩
      have hsc_w' : v0Scale1 δ w0 = w' := C.scaledEmbed_injOn hR4.le
        (by rw [mem_closedBall_zero_iff]; exact (v0Scale1_norm_le hδ_pos.le hδ1.le _).trans hz2 |>.trans (by norm_num))
        hw'4 (hSy.symm.trans hw'Eq.symm)
      have hw0_Q : w0 ∈ DiffTop.ModelWhitneyQuarter :=
        (v0Scale1_mem_modelWhitneyQuarter_iff hδ_pos hδ1 hz2).mp (hsc_w'.symm ▸ hw'Q)
      exact (swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hy_neck).mp hw0_Q
    · exfalso
      rw [hSfin_core y] at hyW
      exact Set.disjoint_left.mp (hδuniq_clear δ hδ_pos.le hδ_lt_uniq.le)
        ⟨D_m.sphere.core y, ⟨y, hyU, rfl⟩, rfl⟩ hyW
  -- Local agreement of `S_fin.extMap` near `(swarmContractionHitPole, 0)` for transversality:
  have hExt_near : (fun v : Euc 2 => S_fin.extMap
      (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) =ᶠ[𝓝 (0 : Euc 2)]
      fun v : Euc 2 => C.scaledEmbed
        (v0Scale1 δ (swarmBlendNeckShifted (1 / 16)
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))) := by
    have hcont_z2 : Continuous (fun v : Euc 2 =>
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v)) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((contDiff_sphereReflectTo _).continuous.comp contDiff_sphereS2HemispherePlus.continuous)
    have h0_lt : |(sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0)) 2| < 1 / 2 := by
      rw [v0_sphereReflectTo_hitPole_zero]
      simp [swarmContractionHitPole]
    filter_upwards [(isOpen_lt hcont_z2.abs continuous_const).mem_nhds h0_lt] with v hv
    let q : SphereS2 := ⟨sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere swarmContractionHitPole (sphereS2HemispherePlus_mem_sphere v)⟩
    have hq_neck : q ∈ swarmContractionNeck := hv.le
    have hz4 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelExactNeck_fst_snd hq_neck).2.2.2.2.2)
    change S_fin.extMap (q.1, 0) = C.scaledEmbed (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
    rw [hSfin_ext0 q, hSraw_ext (q.1, 0), hΨ_δ,
      D_m.sphere.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
    change v0ChartPush C δ (D_m.sphere.core q) = _
    rw [hDm_neck q hq_neck, v0ChartPush_scaledEmbed C hR4 δ hz4]
  have hTransv := v0_shifted_hit_transverse Qv hLift m S_fin hδ_pos hδ_lt_cliff
    hx_open hx_hit_eq hHit_S hExt_near
  refine ⟨S_fin, x_hit, hSfin_reg, hSfin_small,
    fun l j => hSfin_disj_Zext.mono_right fun _ hy => Or.inl (Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨l, j, hy⟩))),
    fun l hml => hSfin_disj_Zext.mono_right fun _ hy =>
      Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hml.symm⟩, hy⟩))),
    fun l j => hSfin_disj_Zext.mono_right fun _ hy => Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l,
      by rcases hy with hA | hB; exact Or.inl (Set.mem_iUnion.mpr ⟨j, hA⟩); exact Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩)⟩))),
    fun k => by
      by_cases hkm : k = m
      · subst hkm; exact hSfin_disj_NS_m
      · exact hSfin_disj_Zext.mono_right fun _ hy => Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hkm⟩, hy⟩)),
    fun l => hSfin_disj_Zext.mono_right fun _ hy => Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩))),
    hSfin_disj_Zext.mono_right fun _ hy => Or.inr (Or.inr hy),
    hx_open, hx_inner, hx_ret, hHit_S.trans hx_hit_eq.symm, hHit_mem_base, hHit_uniq, hTransv⟩

end V0SingleSphereBuilder

/-! ## Section 4: Unconditional Closures of `P1AExtraSub3_1_SecondSphereFactoryV2` -/

section V0Sub31UnconditionalClosures

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **UNCONDITIONAL CLOSURE OF V2 `Sub3.1` (`ExtraCore`)**:
constructs `V0SecondSphereFamily` directly from frozen `SwarmP1AExtraCanonicalRound1Witness`
under bare `SwarmP1AStage3ExtraCorePred` (without using `W.hFreePar` or `ExtraFull`!). -/
theorem swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_extraCore_uncond :
    P1AExtraSub3_1_SecondSphereFactoryV2 SwarmP1AStage3ExtraCorePred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx S1 hTorNS _ S2_r1 W
  have hEach (m : Qv.Q.S.κ) :=
    v0_exists_secondSphere_one Qv hLift hEx.cornerChart_imgBall_pairwise_disjoint S1 hTorNS S2_r1
      W.M_B (V0ValidCapBV2.ofValidCapB W.validMB) W.hTor_clear_exact W.hS2Body_clear_exact
      m ∅ isClosed_empty (Set.disjoint_empty _) (Set.disjoint_empty _)
  choose sph x_hit hBij hSmall hTor hForW hS2 hNS hCol _ hxO hxI hxR hHitE hHitB hHitU hTr using hEach
  exact ⟨{
    sphere := sph
    hBij := hBij
    hSmall := hSmall
    hDisj_tor := hTor
    hDisj_foreignWhitney := hForW
    hDisj_s2Body := hS2
    hDisj_neckSlab := hNS
    hDisj_collar := hCol
    u_hit := fun _ => swarmContractionHitPole
    x_hit := x_hit
    hx_open := hxO
    hx_inner := hxI
    hx_retained := hxR
    hHit_eq := hHitE
    hHit_mem_base := hHitB
    hHit_unique := hHitU
    hHit_transv := hTr
  }⟩

/-- **UNCONDITIONAL CLOSURE OF V2 `Sub3.1` (`ExtraFull`)**. -/
theorem swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_extraFull_uncond :
    P1AExtraSub3_1_SecondSphereFactoryV2 SwarmP1AStage3ExtraFullPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull S1 hTorNS hKind S2_r1 W
  exact swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_extraCore_uncond η_fill Qv hLift
    hFull.toExtraCore S1 hTorNS hKind S2_r1 W

/-- **2-Sublemma V2 Reduction for `Sub3` (`ExtraCore`, `V0CanonicalInv2TightBody`)**:
substitutes unconditionally closed `Sub3.1` V2 + unconditionally closed `Sub3.4` (`05C`),
flipping Frontier #3 `Sub3` V2 progress to **`2/4` CLOSED**! -/
theorem swarmP1AF3_V0_sub3_extraCore_of_v2_23_tightBody
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2 SwarmP1AStage3ExtraCorePred)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraCorePred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraCorePred V0CanonicalInv2TightBody :=
  swarmP1AF3_V0_sub3_of_v2_123_tightBody
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_extraCore_uncond h2 h3

/-- **2-Sublemma V2 Reduction for `Sub3` (`ExtraFull`, `V0CanonicalInv2TightBody`)**. -/
theorem swarmP1AF3_V0_sub3_extraFull_of_v2_23_tightBody
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2 SwarmP1AStage3ExtraFullPred)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 SwarmP1AStage3ExtraFullPred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraFullPred V0CanonicalInv2TightBody :=
  swarmP1AF3_V0_sub3_of_v2_123_tightBody
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_extraFull_uncond h2 h3

end V0Sub31UnconditionalClosures

#print axioms v0_exists_secondSphere_one
#print axioms swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_extraCore_uncond
#print axioms swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_extraFull_uncond
#print axioms swarmP1AF3_V0_sub3_extraCore_of_v2_23_tightBody
#print axioms swarmP1AF3_V0_sub3_extraFull_of_v2_23_tightBody

end Poincare4DModern.Core
