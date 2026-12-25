import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_SelfHitDomainTransfer4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuideDiameter4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `Sub25BInj_07A`: Controlled-Diameter, Stage-1-Avoiding Distinct-Branch B–B Transfer

Provides shared controlled-room & push-down ray helpers plus the unconditional distinct-branch
(`x ≠ y`, including B–B) transfer all the way to any prescribed retained donor pole:

1. **`sub25BInj_bodyRadius_pair_and_stage1_nhd`**:
   Unconditionally (no extra slab-scale hypothesis on `sep`), for any touching generic caps
   `(G.C x, G.C y)` (including `x = y`), produces an open room `N` containing
   `Set.range (G.C x).disc.framing ∪ Set.range (G.C y).disc.core ∪ (S1.T y.1)` with exact
   frozen V3 Stage-2 body radius `HasControlDiameter r (extra05E_r1BodyRadius η_fill) N`.
2. **`sub25BInj_cinfFramedDisc_mapDiffeoRel`**:
   Functorial smooth push-forward of a globally regular `CInfFramedDisc b` along a global
   `SmoothDiffeo4D M` fixing `b.map`.
3. **`sub25BInj_controlled_distinct_hit_to_retained_pole`** (`x ≠ y`, including B–B):
   Moves one selected crossing all the way into any prescribed retained donor pole
   `e = (Qv.Q.S.whitney y.1).core z` as a literal `SmoothCap4D (s2bParBdry x)` with:
   - exact frozen V3 `HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range C''.disc.framing)`,
   - avoidance of EVERY non-receiving Stage-1 shell `(S1.T k)` (`k ≠ y.1`, including OWN Stage-1
     shell `(S1.T x.1)` whenever `x.1 ≠ y.1`!) on `OpenD2`,
   - exact hit deletion, exact third-sheet preservation, exact boundary preservation, and full
     Class-I (`M_A1 ∪ exactDualCore M_B1`) clearance.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private core_meets_stage from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuideDiameter4D

open private safeStage safeStage_sub safeStage_bdy safeStage_core interior_to_retained from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D

lemma sub25BInj_cont_zeroLoc : Continuous zeroLocPush :=
  euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)

/-- Functorial smooth push-forward of a globally regular `CInfFramedDisc b` along a global
`SmoothDiffeo4D M` fixing `b.map` pointwise. -/
def sub25BInj_cinfFramedDisc_mapDiffeoRel
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (W : CInfFramedDisc b)
    (hW_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) (handleToEuc4 p)))
    (φ : SmoothDiffeo4D M)
    (hK : Disjoint (φ '' Set.range W.framing) K)
    (hb : ∀ p : attachingRegion, φ (b.map p) = b.map p) :
    { W' : CInfFramedDisc b //
      (∀ p : StandardHandle, W'.framing p = φ (W.framing p)) ∧
      (∀ u : ClosedD2, W'.core u = φ (W.core u)) ∧
      Set.range W'.framing = φ '' Set.range W.framing ∧
      Set.range W'.core = φ '' Set.range W.core ∧
      ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p)) } := by
  let φC : C(M, M) := ⟨φ.toHomeomorph, φ.toHomeomorph.continuous⟩
  let W' : CInfFramedDisc b :=
    { framing := φC.comp W.framing
      agrees_boundary := fun p => by
        change φ (W.framing p.1) = b.map p
        rw [W.agrees_boundary p, hb p]
      disjoint_K := hK.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨W.framing p, ⟨p, rfl⟩, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hinj⟩ := W.locally_injective p
        exact ⟨U, hU, fun a ha b hb hEq => hinj ha hb (φ.injective hEq)⟩
      extMap := φ ∘ W.extMap
      contMDiff_extMap := φ.contMDiff_fwd.comp W.contMDiff_extMap
      extMap_eq := fun p => congrArg φ (W.extMap_eq p) }
  have hbij' : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p)) := by
    intro p
    let z := handleToEuc4 p
    let x := W.extMap z
    let y := φ x
    let e₁ := chartAt Euc4 x
    let e₂ := chartAt Euc4 y
    have h1_cd : ContDiffAt ℝ ∞ (e₁ ∘ W.extMap) z :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e₁.open_source.mem_nhds (mem_chart_source Euc4 x))).comp z W.contMDiff_extMap.contMDiffAt)
    have hφ_chart_cd : ContDiffAt ℝ ∞ (e₂ ∘ φ ∘ e₁.symm) (e₁ x) := by
      have h_symm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ x) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := x)).contMDiffAt
          (e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source Euc4 x)))
      have h_e2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (φ (e₁.symm (e₁ x))) := by
        rw [e₁.left_inv (mem_chart_source Euc4 x)]
        exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e₂.open_source.mem_nhds (mem_chart_source Euc4 y))
      exact contMDiffAt_iff_contDiffAt.mp ((h_e2.comp (e₁.symm (e₁ x)) φ.contMDiff_fwd.contMDiffAt).comp (e₁ x) h_symm)
    have hφ_inv_cd : ContDiffAt ℝ ∞ (e₁ ∘ φ.toHomeomorph.symm ∘ e₂.symm) (e₂ y) := by
      have h_symm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ y) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := y)).contMDiffAt
          (e₂.open_target.mem_nhds (e₂.map_source (mem_chart_source Euc4 y)))
      have h_e1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (φ.toHomeomorph.symm (e₂.symm (e₂ y))) := by
        rw [e₂.left_inv (mem_chart_source Euc4 y), φ.toHomeomorph.symm_apply_apply]
        exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e₁.open_source.mem_nhds (mem_chart_source Euc4 x))
      exact contMDiffAt_iff_contDiffAt.mp ((h_e1.comp (e₂.symm (e₂ y)) φ.contMDiff_bwd.contMDiffAt).comp (e₂ y) h_symm)
    have hφ_bij : Function.Bijective (fderiv ℝ (e₂ ∘ φ ∘ e₁.symm) (e₁ x)) := by
      have hopen1 : IsOpen (e₁.target ∩ (φ ∘ e₁.symm) ⁻¹' e₂.source) :=
        (φ.toHomeomorph.continuous.comp_continuousOn e₁.continuousOn_symm).isOpen_inter_preimage
          e₁.open_target e₂.open_source
      have hopen2 : IsOpen (e₂.target ∩ (φ.toHomeomorph.symm ∘ e₂.symm) ⁻¹' e₁.source) :=
        (φ.toHomeomorph.symm.continuous.comp_continuousOn e₂.continuousOn_symm).isOpen_inter_preimage
          e₂.open_target e₁.open_source
      have hid1 : ((e₁ ∘ φ.toHomeomorph.symm ∘ e₂.symm) ∘ (e₂ ∘ φ ∘ e₁.symm)) =ᶠ[𝓝 (e₁ x)] id := by
        filter_upwards [hopen1.mem_nhds ⟨e₁.map_source (mem_chart_source Euc4 x), by
          change φ (e₁.symm (e₁ x)) ∈ e₂.source
          rw [e₁.left_inv (mem_chart_source Euc4 x)]; exact mem_chart_source Euc4 y⟩] with w hw
        have hw2 : φ (e₁.symm w) ∈ e₂.source := hw.2
        simp only [Function.comp_apply, id_eq]
        rw [e₂.left_inv hw2, φ.toHomeomorph.symm_apply_apply, e₁.right_inv hw.1]
      have hid2 : ((e₂ ∘ φ ∘ e₁.symm) ∘ (e₁ ∘ φ.toHomeomorph.symm ∘ e₂.symm)) =ᶠ[𝓝 (e₂ y)] id := by
        filter_upwards [hopen2.mem_nhds ⟨e₂.map_source (mem_chart_source Euc4 y), by
          change φ.toHomeomorph.symm (e₂.symm (e₂ y)) ∈ e₁.source
          rw [e₂.left_inv (mem_chart_source Euc4 y), φ.toHomeomorph.symm_apply_apply]
          exact mem_chart_source Euc4 x⟩] with w hw
        have hw2 : φ.toHomeomorph.symm (e₂.symm w) ∈ e₁.source := hw.2
        simp only [Function.comp_apply, id_eq]
        rw [e₁.left_inv hw2, φ.toHomeomorph.apply_symm_apply, e₂.right_inv hw.1]
      have hpt1 : (e₂ ∘ φ ∘ e₁.symm) (e₁ x) = e₂ y := by
        simp only [Function.comp_apply]; rw [e₁.left_inv (mem_chart_source Euc4 x)]
      have hpt2 : (e₁ ∘ φ.toHomeomorph.symm ∘ e₂.symm) (e₂ y) = e₁ x := by
        simp only [Function.comp_apply]
        rw [e₂.left_inv (mem_chart_source Euc4 y), φ.toHomeomorph.symm_apply_apply]
      have hc1 := fderiv_comp (e₁ x)
        (hpt1.symm ▸ hφ_inv_cd.differentiableAt (by simp)) (hφ_chart_cd.differentiableAt (by simp))
      rw [hid1.fderiv_eq, fderiv_id] at hc1
      have hc2 := fderiv_comp (e₂ y)
        (hpt2.symm ▸ hφ_chart_cd.differentiableAt (by simp)) (hφ_inv_cd.differentiableAt (by simp))
      rw [hid2.fderiv_eq, fderiv_id] at hc2
      exact ⟨fun a b h => by
          have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hc1
          have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hc1
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
          rw [ha, hb, h],
        fun w => ⟨fderiv ℝ (e₁ ∘ φ.toHomeomorph.symm ∘ e₂.symm) (e₂ y) w, by
          have hw := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hc2
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hpt2] at hw
          exact hw.symm⟩⟩
    have hev : (e₂ ∘ W'.extMap) =ᶠ[𝓝 z] (e₂ ∘ φ ∘ e₁.symm) ∘ (e₁ ∘ W.extMap) := by
      filter_upwards [(e₁.open_source.preimage W.contMDiff_extMap.continuous).mem_nhds
        (mem_chart_source Euc4 x)] with w hw
      simp only [Function.comp_apply, W', e₁.left_inv hw]
    change Function.Bijective (fderiv ℝ (e₂ ∘ W'.extMap) z)
    rw [hev.fderiv_eq, fderiv_comp z (hφ_chart_cd.differentiableAt (by simp))
      (h1_cd.differentiableAt (by simp))]
    exact hφ_bij.comp (hW_bij p)
  exact ⟨W', fun _ => rfl, fun _ => rfl,
    by ext m; simp [W', φC],
    by ext m; exact ⟨fun ⟨u, hu⟩ => ⟨W.core u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ => ⟨u, hu⟩⟩,
    hbij'⟩

section ControlledDistinctBB

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'

/-- Unconditional frozen-V3 Stage-2 body-radius room covering `G.C x`, `G.C y`'s core, and the
receiving Stage-1 thickening `(S1.T y.1)` whenever `G.C x` meets `G.C y` (including `x = y`). -/
theorem sub25BInj_bodyRadius_pair_and_stage1_nhd
    (x y : I) (hmeet : (Set.range (G.C x).disc.framing ∩ Set.range (G.C y).disc.core).Nonempty) :
    ∃ N : Set M, IsOpen N ∧
      Set.range (G.C x).disc.framing ∪ Set.range (G.C y).disc.core ∪
        (S1.T y.1).stage.toThickened.thickening ⊆ N ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) N := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hInit (w : I) : HasControlDiameter r (extra05_r1WhitRadius η_fill)
      (Set.range (s2bInitCap sep w).disc.framing) := by
    rcases w with ⟨k, ⟨j | j, h⟩⟩
    · exact (sep.hCpar_small k j h).1
    · exact (sep.hCpar_small k j h).2
  have hCx : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C x).disc.framing) :=
    (hInit x).mono (G.sub x)
  have hDy : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C y).disc.core) :=
    (hInit y).mono ((G.C y).disc.range_core_subset.trans (G.sub y))
  let R := ControlRadius.scale (1 / 2) (by norm_num) (extra05E_r1BodyRadius η_fill)
  have hRLip (s t : HalfLine) : |R s - R t| ≤ dist s t := by
    change |(1 / 2 : ℝ) * _ - (1 / 2 : ℝ) * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [extra05E_r1BodyRadius_one_lipschitz η_fill s t, dist_nonneg (x := s) (y := t)]
  have hW_le_R (t : HalfLine) : extra05_r1WhitRadius η_fill t ≤ (1 / 4 : ℝ) * R t := by
    change extra05_r1WhitRadius η_fill t ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * extra05E_r1BodyRadius η_fill t)
    rw [extra05E_r1Whit_eq_twoThirds_chain3_body, extra05E_chain3_r1BodyRadius_eq_div,
      extra05E_r1BodyRadius_eq_div]
    linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]
  have hpair : HasControlDiameter r R (Set.range (G.C x).disc.framing ∪ Set.range (G.C y).disc.core) :=
    extra05E_hasControlDiameter_union_weighted hRLip (by norm_num) (by norm_num)
      hW_le_R hW_le_R (by norm_num) hCx hDy hmeet
  have hStage : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill)
      (S1.T y.1).stage.toThickened.thickening :=
    hasControlDiameter_mono_radius (extra05E_capSep_twoRoundEta_le η_fill) (S1.stage1_small_capSep y.1)
  have hEta_le (t : HalfLine) : stage4TwoRoundEta_v4 η_fill t ≤
      (1 / 1000 : ℝ) * extra05E_r1BodyRadius η_fill t := by
    have h1 := extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t
    have h2 : chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t ≤
        extra05E_r1BodyRadius η_fill t := by
      rw [extra05E_chain3_r1BodyRadius_eq_div, extra05E_r1BodyRadius_eq_div]
      linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]
    linarith
  obtain ⟨c, hc, hs⟩ := core_meets_stage (G := G) y
  have hTot := extra05E_hasControlDiameter_union_weighted
    (extra05E_r1BodyRadius_one_lipschitz η_fill) (by norm_num) (by norm_num)
    (fun _ => le_rfl) hEta_le (by norm_num) hpair hStage ⟨c, Or.inr hc, hs⟩
  have hCpt : IsCompact ((Set.range (G.C x).disc.framing ∪ Set.range (G.C y).disc.core) ∪
      (S1.T y.1).stage.toThickened.thickening) :=
    ((isCompact_range (G.C x).disc.framing.continuous).union
      (isCompact_range (G.C y).disc.core.continuous)).union
      (S1.T y.1).stage.toThickened.isCompact_thickening
  exact s2b_exists_open_nhd_controlDiam P.continuous_r hCpt hTot

/-- Helper: Stage-1 thickening `(S1.T k)` is disjoint from every `M_A1 m ∪ M_B1 m` core. -/
lemma sub25BInj_stage1_disj_M1_core (k m : Qv.Q.S.κ) :
    Disjoint (S1.T k).stage.toThickened.thickening
      (Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) := by
  rw [S1.stage1_thickening_eq]
  exact (sep.hM1_clear_retBase m k).union_left
    (disjoint_iUnion_left.mpr fun j => (sep.hM1_clear_stage1Tor m k j).mono_right
      (fun _ h => h.imp_right Or.inr))

/-- Shared push-down ray construction for ANY incoming puncture `pRay` on target branch `y`,
delivering the smooth regular guide arc `γ : ℝ → Euc2` exiting directly into
`(S1.t y.1).torusMap j_y '' modelPuncturedTorus4DInt`. -/
lemma sub25BInj_pushDownRay_arc
    (Sel : Extra05EPunctureSelection G) (y : I)
    (pRay : cdxUltra25B_incomingTargetSet Sel y) :
    ∃ (γ : ℝ → Euc2) (δ_ex : ℝ),
      ContDiff ℝ ∞ γ ∧ Injective γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
      γ 0 = pRay.1.1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ClosedD2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : Sel.P y), u.1.1 ≠ γ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < t → ∀ (w : I) (q : ClosedD2),
        (G.C y).zeroSheetPush (γ t) = (G.C w).disc.core q → w = y ∧ q.1 = γ t) ∧
      0 < δ_ex ∧ ∀ t ∈ Ioc (1 : ℝ) (1 + δ_ex),
        1 < ‖γ t‖ ∧ (G.C y).zeroSheetPush (γ t) ∈
          (S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 '' modelPuncturedTorus4DInt := by
  obtain ⟨R⟩ := cdxUltra25B_exists_pushDownRays Sel y
  let a0 := G.r_col y / 2
  let θ := R.θ pRay
  have ha0 : 0 < a0 := by dsimp [a0]; linarith [(G.hr_col y).1]
  have ha01 : a0 < 1 := by dsimp [a0]; linarith [(G.hr_col y).2]
  have hθ : ‖θ‖ = 1 := R.hθ pRay
  have hnθ : θ ≠ 0 := fun h => by rw [h, norm_zero] at hθ; norm_num at hθ
  let f : ℝ → Euc2 := fun t => (a0 + (1 - a0) * t) • θ
  let γ : ℝ → Euc2 := R.H ∘ f
  have hγcd : ContDiff ℝ ∞ γ := R.hH.comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).smul contDiff_const)
  have hγinj : Injective γ := fun s t he =>
    mul_left_cancel₀ (sub_ne_zero.mpr ha01.ne') (add_left_cancel
      (smul_left_injective ℝ hnθ (R.H.injective he)))
  have hγimm (t : ℝ) : deriv γ t ≠ 0 := fun hz => by
    have hd : HasDerivAt f ((1 - a0) • θ) t := by
      simpa [f] using (((hasDerivAt_id t).const_mul (1 - a0)).const_add a0).smul_const θ
    have h := ((R.hHinv.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t
      ((hγcd.differentiable (by simp) t).hasDerivAt)
    have he : ((R.H.symm : Euc2 → Euc2) ∘ γ) = f := funext fun s => R.H.symm_apply_apply (f s)
    rw [he] at h
    have heq := h.unique hd
    rw [hz, map_zero] at heq
    exact smul_ne_zero (sub_ne_zero.mpr ha01.ne') hnθ heq.symm
  have hγ0 : γ 0 = pRay.1.1 := by
    change R.H ((a0 + (1 - a0) * 0) • θ) = pRay.1.1; rw [mul_zero, add_zero]; exact R.hStart pRay
  let sParam (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Icc a0 1 :=
    ⟨a0 + (1 - a0) * t, ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr ha01.le) ht.1],
      by nlinarith [mul_nonneg (sub_nonneg.mpr ha01.le) (sub_nonneg.mpr ht.2)]⟩⟩
  obtain ⟨δ, hδ, hRad⟩ := cdxUltra25B_actual_target_radial_entry_interior (G := G) y θ hθ
  refine ⟨γ, δ / 2, hγcd, hγinj, hγimm, hγ0, fun t ht => (R.param pRay (sParam t ht)).2,
    fun t ht u heq => R.hAwayP pRay (sParam t ht) (sParam t ht).2.1 ⟨u.1, u.2, heq⟩,
    fun t ht ht0 w q he => ?_, by positivity, fun t ht => ?_⟩
  · have hU := R.core_unique_after_start pRay (sParam t ht)
      (by change a0 < a0 + (1 - a0) * t; nlinarith [mul_pos (sub_pos.mpr ha01) ht0]) w q
      (((G.C y).zeroSheetPush_eq_core (R.param pRay (sParam t ht))).symm.trans he)
    exact ⟨congrArg Prod.fst hU, congrArg (fun p : I × ClosedD2 => p.2.1) hU⟩
  · let e' := (1 - a0) * (t - 1)
    have he0 : 0 < e' := mul_pos (sub_pos.mpr ha01) (sub_pos.mpr ht.1)
    have heδ : e' < δ := by dsimp [e']; nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr ht.1.le), ht.2]
    have hef : f t = (1 + e') • θ := by dsimp [f, e']; congr 1; ring
    have hn : ‖f t‖ = 1 + e' := by rw [hef, norm_smul, Real.norm_of_nonneg (by linarith), hθ, mul_one]
    have hγf : γ t = f t := R.hExterior (f t) (by rw [hn]; linarith)
    rw [hγf, hn, hef]
    exact ⟨by linarith, hRad e' he0 heδ⟩

/-- **Theorem 1 (Distinct Branches `x ≠ y`, including B–B)**:
Unconditionally transfers one selected distinct-branch crossing `(x, u) ↔ (y, v)` all the way
to any prescribed retained donor pole `e = (Qv.Q.S.whitney y.1).core z` as a literal
`SmoothCap4D (s2bParBdry x)`, with exact frozen V3 body diameter `extra05E_r1BodyRadius η_fill`,
avoidance of ALL non-receiving Stage-1 shells `(S1.T k)` (`k ≠ y.1`, including own `(S1.T x.1)`
whenever `x.1 ≠ y.1`), exact hit deletion, exact third-sheet preservation, and Class-I clearance. -/
theorem sub25BInj_controlled_distinct_hit_to_retained_pole
    (Sel : Extra05EPunctureSelection G)
    (x : I) (u : Sel.P x) (hxy : x ≠ (Sel.partner x u).1)
    (z : ClosedD2)
    (hr : ∀ i, (S1.δ (Sel.partner x u).1.1).1 i ≤ ‖z.1 - (S1.C (Sel.partner x u).1.1).u i‖)
    (hoff : (Qv.Q.S.whitney (Sel.partner x u).1.1).core z ≠ Qv.Q.q (Sel.partner x u).1.1) :
    let y := (Sel.partner x u).1
    let e := (Qv.Q.S.whitney y.1).core z
    ∃ C'' : SmoothCap4D (s2bParBdry x),
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range C''.disc.framing) ∧
      (∀ k : Qv.Q.S.κ, k ≠ y.1 →
        Disjoint (C''.disc.core '' {t : ClosedD2 | (t : Euc2) ∈ OpenD2})
          (S1.T k).stage.toThickened.thickening) ∧
      e ∈ Set.range C''.disc.core ∧
      (∀ p : attachingRegion, C''.disc.framing p.1 = (G.C x).disc.framing p.1) ∧
      Set.range C''.disc.core ∩ Set.range (G.C y).disc.core =
        (Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) \
          {(G.C x).disc.core u.1} ∧
      (∀ w : I, w ≠ x → w ≠ y →
        Set.range C''.disc.core ∩ Set.range (G.C w).disc.core =
          Set.range (G.C x).disc.core ∩ Set.range (G.C w).disc.core) ∧
      ∀ m, Disjoint (Set.range C''.disc.core)
        (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  intro y e
  let v := (Sel.partner x u).2
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let C := G.C x
  let D := G.C y
  have hmeet : (Set.range C.disc.framing ∩ Set.range D.disc.core).Nonempty :=
    ⟨_, C.disc.range_core_subset ⟨u.1, rfl⟩, v, (Sel.partner_hit x u).symm⟩
  obtain ⟨N, hNo, hNsub, hNsmall⟩ := sub25BInj_bodyRadius_pair_and_stage1_nhd (G := G) x y hmeet
  let Other := ⋃ w : {w : I // w ≠ x ∧ w ≠ y}, Set.range (G.C w.1).disc.core
  let Z := ((Kobs ∪ s2bZcore sep y) ∪ Set.range (s2bParBdry x).map) ∪ Other
  let U := Zᶜ ∩ N
  have hOtherCl : IsClosed Other :=
    ((G.lf.subset fun i => (G.C i).disc.range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun w =>
      (isCompact_range (G.C w.1).disc.core.continuous).isClosed
  have hZcl : IsClosed Z :=
    (((Qv.Q.S.isClosed_obstacleW.union
      ((SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 y.1).union
        (s2b_isClosed_iUnion_MA1_exactDualCore sep))).union
      (isCompact_range (s2bParBdry x).isEmbedding.continuous).isClosed).union hOtherCl)
  have hDbase : Disjoint (Set.range D.disc.core)
      ((Kobs ∪ s2bZcore sep y) ∪ Set.range (s2bParBdry x).map) :=
    ((D.disc.disjoint_K.mono_left D.disc.range_core_subset).union_right
      (G.core_disj y)).union_right (cdxUltra25B_genericCore_clear_other_attaching (G := G) x y hxy)
  have hCrossFin : {w : Euc2 | w ∈ ClosedD2 ∧ D.zeroSheetPush w ∈ Set.range C.disc.core}.Finite :=
    ((G.pair_fin y x (Ne.symm hxy)).image fun p : ClosedD2 × ClosedD2 => p.1.1).subset fun w hw => by
      rcases hw.2 with ⟨q, hq⟩
      exact ⟨(⟨w, hw.1⟩, q), (D.zeroSheetPush_eq_core ⟨w, hw.1⟩).symm.trans hq.symm, rfl⟩
  obtain ⟨γ, δ_ex, hγcd, hγinj, hγimm, hγ0, hγClosed, _, hUnique, hδ_ex, hExit⟩ :=
    sub25BInj_pushDownRay_arc Sel y ⟨v, ⟨x, u, rfl⟩⟩
  have hArcUnique (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (w : Euc2) (hw : w ∈ ClosedD2)
      (he : D.zeroSheetPush (γ t) = D.zeroSheetPush w) : w = γ t := by
    by_cases ht0 : t = 0
    · rw [ht0, hγ0, D.zeroSheetPush_eq_core v, D.zeroSheetPush_eq_core (⟨w, hw⟩ : ClosedD2)] at he
      rcases Sel.partner_unique x u y ⟨w, hw⟩ he with h | h
      · exact (hxy (congrArg Prod.fst h).symm).elim
      · rw [ht0, hγ0]; exact congrArg (fun q : I × ClosedD2 => q.2.1) h
    · rw [D.zeroSheetPush_eq_core (⟨w, hw⟩ : ClosedD2)] at he
      exact (hUnique t ht (lt_of_le_of_ne ht.1 (Ne.symm ht0)) y ⟨w, hw⟩ he).2
  have hArcRoom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : D.zeroSheetPush (γ t) ∈ U := by
    have hc : D.zeroSheetPush (γ t) ∈ Set.range D.disc.core :=
      ⟨⟨γ t, hγClosed t ht⟩, (D.zeroSheetPush_eq_core ⟨γ t, hγClosed t ht⟩).symm⟩
    refine ⟨?_, hNsub (Or.inl (Or.inr hc))⟩
    rintro (h | h)
    · exact disjoint_left.mp hDbase hc h
    · obtain ⟨w, q, he⟩ := mem_iUnion.mp h
      by_cases ht0 : t = 0
      · rw [ht0, hγ0, D.zeroSheetPush_eq_core v] at he
        rcases Sel.partner_unique x u w.1 q he.symm with h | h
        · exact w.2.1 (congrArg Prod.fst h)
        · exact w.2.2 (congrArg Prod.fst h)
      · exact w.2.2 (hUnique t ht (lt_of_le_of_ne ht.1 (Ne.symm ht0)) w.1 q he.symm).1
  have hArcNoCross (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : D.zeroSheetPush (γ t) ∉ Set.range C.disc.core := by
    rintro ⟨q, he⟩
    exact hxy (hUnique t ⟨ht.1.le, ht.2⟩ ht.1 x q he.symm).1
  obtain ⟨Φ, u_exit, _, hStageInt, _, _, _, hΦZ, hΦN, hMove, hInt⟩ :=
    cdxUltra25B_pushDown_core_along_given_arc D (Set.range C.disc.core) U Z N
      ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 '' modelPuncturedTorus4DInt)
      (isCompact_range C.disc.core.continuous).isClosed (hZcl.isOpen_compl.inter hNo)
      inter_subset_right (disjoint_compl_left.mono_left inter_subset_left) v.1
      ((Sel.partner_lt_rcol x u).trans (G.hr_col y).2)
      (by rw [D.zeroSheetPush_eq_core]; exact ⟨u.1, Sel.partner_hit x u⟩)
      hCrossFin γ hγcd hγinj hγimm hγ0 hγClosed hArcUnique hArcRoom hArcNoCross δ_ex hδ_ex hExit
  have hImgK : Disjoint (Φ '' Set.range C.disc.framing) Kobs := by
    rw [Set.disjoint_left]; rintro q ⟨m, hm, he⟩ hq
    have hfix := hΦZ q (Or.inl (Or.inl (Or.inl hq)))
    exact disjoint_left.mp C.disc.disjoint_K (Φ.injective (he.trans hfix.symm) ▸ hm) hq
  have hfixBdy : ∀ p : attachingRegion, Φ ((s2bParBdry x).map p) = (s2bParBdry x).map p :=
    fun p => hΦZ _ (Or.inl (Or.inr ⟨p, rfl⟩))
  let C' := C.mapDiffeoRel Φ hImgK hfixBdy
  have hC'Fram : Set.range C'.disc.framing ⊆ N := by
    rw [(C.mapDiffeoRel_image_eq Φ hImgK hfixBdy).1]
    exact image_subset_iff.mpr fun m hm => hΦN (hNsub (Or.inl (Or.inl hm)))
  have hC'Core : Set.range C'.disc.core = Φ '' Set.range C.disc.core :=
    (C.mapDiffeoRel_image_eq Φ hImgK hfixBdy).2
  have hC'Stage (k : Qv.Q.S.κ) (hk : k ≠ y.1) :
      Disjoint (C'.disc.core '' {t : ClosedD2 | (t : Euc2) ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro m ⟨t, ht, hmt⟩ hm
    have hfix : Φ m = m := hΦZ m (Or.inl (Or.inl (Or.inr (Or.inl
      (SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 hk.symm hm)))))
    have hCoreEq : C'.disc.core t = Φ (C.disc.core t) := rfl
    have he : C.disc.core t = m := Φ.injective (hCoreEq.symm.trans (hmt.trans hfix.symm))
    exact G.open_disj x t ht (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, he ▸ hm⟩)))
  have hC'Target : Set.range C'.disc.core ∩ Set.range D.disc.core =
      (Set.range C.disc.core ∩ Set.range D.disc.core) \ {C.disc.core u.1} := by
    rw [hC'Core, hInt, D.zeroSheetPush_eq_core, Sel.partner_hit x u]
  have hC'Other (w : I) (hwx : w ≠ x) (hwy : w ≠ y) :
      Set.range C'.disc.core ∩ Set.range (G.C w).disc.core =
        Set.range C.disc.core ∩ Set.range (G.C w).disc.core := by
    have hfix (m : M) (hm : m ∈ Set.range (G.C w).disc.core) : Φ m = m :=
      hΦZ m (Or.inr (mem_iUnion.mpr ⟨⟨w, hwx, hwy⟩, hm⟩))
    rw [hC'Core]; ext m; constructor
    · rintro ⟨⟨q, hq, he⟩, hm⟩; exact ⟨Φ.injective (he.trans (hfix m hm).symm) ▸ hq, hm⟩
    · rintro ⟨hm, hw⟩; exact ⟨⟨m, hm, hfix m hw⟩, hw⟩
  have hC'Main (m : Qv.Q.S.κ) : Disjoint (Set.range C'.disc.core)
      (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    rw [hC'Core, Set.disjoint_left]; rintro q ⟨m', hm', he⟩ hq
    have hfix : Φ q = q := hΦZ q (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m, hq⟩)))))
    exact disjoint_left.mp (cdxUltra25B_prop162_mustSeparate_empty (G := G) x m)
      (Φ.injective (he.trans hfix.symm) ▸ hm') hq
  have hMarked : D.zeroSheetPush u_exit ∈ Set.range C'.disc.core := by
    rw [hC'Core]; exact ⟨C.disc.core u.1, ⟨u.1, rfl⟩, by
      rw [Sel.partner_hit x u, ← D.zeroSheetPush_eq_core v]; exact hMove⟩
  let a := D.zeroSheetPush u_exit
  by_cases hae : a = e
  · exact ⟨C', hNsmall.mono hC'Fram, hC'Stage, hae ▸ hMarked,
      fun p => (C'.disc.agrees_boundary p).trans (C.disc.agrees_boundary p).symm,
      hC'Target, hC'Other, hC'Main⟩
  let Main := ⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Other2 := ⋃ w : {w : I // w ≠ x}, Set.range (G.C w.1).disc.core
  let ForS1 := ⋃ k : {k : Qv.Q.S.κ // k ≠ y.1}, (S1.T k.1).stage.toThickened.thickening
  let Ffix := (Kobs ∪ Set.range (s2bParBdry x).map) ∪ (Main ∪ Other2 ∪ ForS1)
  have hOther2Cl : IsClosed Other2 :=
    ((G.lf.subset fun w => (G.C w).disc.range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun w =>
      (isCompact_range (G.C w.1).disc.core.continuous).isClosed
  have hForS1Cl : IsClosed ForS1 :=
    ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun k =>
      (S1.T k.1).stage.toThickened.isCompact_thickening.isClosed
  have hFcl : IsClosed Ffix :=
    (Qv.Q.S.isClosed_obstacleW.union
      (isCompact_range (s2bParBdry x).isEmbedding.continuous).isClosed).union
      (((s2b_isClosed_iUnion_MA1_exactDualCore sep).union hOther2Cl).union hForS1Cl)
  have hPath := interior_to_retained (sep := sep) y hStageInt z hr hoff
  have hPathU : JoinedIn (Ffixᶜ ∩ N) a e := hPath.mono fun m hm => by
    have hSt := safeStage_sub (S1 := S1) y.1 hm.1
    refine ⟨?_, hNsub (Or.inr hSt)⟩
    rintro ((hK | hB) | ((hM | hO) | hF))
    · exact disjoint_left.mp (S1.T y.1).stage.toThickened.disjoint_K hSt hK
    · exact disjoint_left.mp (safeStage_bdy (sep := sep) y.1 x) hm.1 hB
    · obtain ⟨k, hA | hExact⟩ := mem_iUnion.mp hM
      · exact disjoint_left.mp (sub25BInj_stage1_disj_M1_core (sep := sep) y.1 k) hSt (Or.inl hA)
      · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (sep.M_B1 k)
          (sep.validMB1.hCollar k)] at hExact
        rcases hExact with hN' | ⟨q, _, hq⟩
        · exact hm.2 (mem_iUnion.mpr ⟨k, hN'⟩)
        · exact disjoint_left.mp (sub25BInj_stage1_disj_M1_core (sep := sep) y.1 k) hSt (Or.inr ⟨q, hq⟩)
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hO
      exact disjoint_left.mp (safeStage_core (G := G) y.1 w.1) hm.1 hw
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hF
      exact disjoint_left.mp (S1.stage1_pw k.2.symm) hSt hk
  obtain ⟨γ2, hγ2⟩ := hPathU
  obtain ⟨φ, W2, _, hW2sub, hφout, hMove2⟩ :=
    exists_guidingArcPushDiffeo (hFcl.isOpen_compl.inter hNo) isClosed_empty isSmooth2DTrace_empty
      (disjoint_compl_left.mono_left (sdiff_subset.trans inter_subset_left))
      hae (notMem_empty _) (notMem_empty _) γ2 hγ2
  have hφfix (m : M) (hm : m ∈ Ffix) : φ m = m := hφout m fun h => (hW2sub h).1.1 hm
  have hφK2 : Disjoint (φ '' Set.range C'.disc.framing) Kobs := by
    rw [Set.disjoint_left]; rintro q ⟨m, hm, he⟩ hq
    have hfix : φ q = q := hφfix q (Or.inl (Or.inl hq))
    exact disjoint_left.mp C'.disc.disjoint_K (φ.injective (he.trans hfix.symm) ▸ hm) hq
  let C'' := C'.mapDiffeoRel φ hφK2 (fun p => hφfix _ (Or.inl (Or.inr ⟨p, rfl⟩)))
  have hFram2 : Set.range C''.disc.framing = φ '' Set.range C'.disc.framing :=
    (C'.mapDiffeoRel_image_eq φ hφK2 (fun p => hφfix _ (Or.inl (Or.inr ⟨p, rfl⟩)))).1
  have hCore2 : Set.range C''.disc.core = φ '' Set.range C'.disc.core :=
    (C'.mapDiffeoRel_image_eq φ hφK2 (fun p => hφfix _ (Or.inl (Or.inr ⟨p, rfl⟩)))).2
  have hφN : MapsTo φ N N := fun m hm => by
    by_cases hW : m ∈ W2
    · by_contra hnot
      have hfix : φ (φ m) = φ m := hφout (φ m) fun h => hnot (hW2sub h).1.2
      exact hnot ((φ.injective hfix).symm ▸ hm)
    · rw [hφout m hW]; exact hm
  have hC''Fram : Set.range C''.disc.framing ⊆ N := by
    rw [hFram2]; exact image_subset_iff.mpr fun m hm => hφN (hC'Fram hm)
  have hC''Stage (k : Qv.Q.S.κ) (hk : k ≠ y.1) :
      Disjoint (C''.disc.core '' {t : ClosedD2 | (t : Euc2) ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro m ⟨t, ht, hmt⟩ hm
    have hfix : φ m = m := hφfix m (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨k, hk⟩, hm⟩)))
    have hCoreEq : C''.disc.core t = φ (C'.disc.core t) := rfl
    have he : C'.disc.core t = m := φ.injective (hCoreEq.symm.trans (hmt.trans hfix.symm))
    exact disjoint_left.mp (hC'Stage k hk) ⟨t, ht, he⟩ hm
  have hInt2 (w : I) (hw : w ≠ x) :
      Set.range C''.disc.core ∩ Set.range (G.C w).disc.core =
        Set.range C'.disc.core ∩ Set.range (G.C w).disc.core := by
    have hfix (m : M) (hm : m ∈ Set.range (G.C w).disc.core) : φ m = m :=
      hφfix m (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨w, hw⟩, hm⟩))))
    rw [hCore2]; ext m; constructor
    · rintro ⟨⟨q, hq, he⟩, hm⟩; exact ⟨φ.injective (he.trans (hfix m hm).symm) ▸ hq, hm⟩
    · rintro ⟨hm, hw'⟩; exact ⟨⟨m, hm, hfix m hw'⟩, hw'⟩
  refine ⟨C'', hNsmall.mono hC''Fram, hC''Stage,
    by rw [hCore2]; exact ⟨a, hMarked, hMove2⟩,
    fun p => (C''.disc.agrees_boundary p).trans (C.disc.agrees_boundary p).symm,
    (hInt2 y (Ne.symm hxy)).trans hC'Target,
    fun w hwx hwy => (hInt2 w hwx).trans (hC'Other w hwx hwy), fun m => ?_⟩
  rw [hCore2, Set.disjoint_left]; rintro q ⟨m', hm', he⟩ hq
  have hfix : φ q = q := hφfix q (Or.inr (Or.inl (Or.inl (mem_iUnion.mpr ⟨m, hq⟩))))
  exact disjoint_left.mp (hC'Main m) (φ.injective (he.trans hfix.symm) ▸ hm') hq

end ControlledDistinctBB

#print axioms sub25BInj_cinfFramedDisc_mapDiffeoRel
#print axioms sub25BInj_bodyRadius_pair_and_stage1_nhd
#print axioms sub25BInj_controlled_distinct_hit_to_retained_pole

end Poincare4DModern.Core
