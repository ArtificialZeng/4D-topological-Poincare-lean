import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_Final4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar A Canonical `v5` Interface, Frozen `hP1A_v3` Reduction & Frontier #2 Turnkey Assembly
(`BKKPR15_16Stage4_SwarmTorusV5Canon4D`)

Implements Claude Lead's Work Order **W2** (`coord_lead/W2/CLAUDE_LEAD_MSG_02.md` §1c W2)
strictly obeying the selection rule: remove **ONLY** obstructed fields of
`P1APreparedStage3Output_piece` projected **0 times** by the Stage 4 bridge and **0 times**
by all active Frontier #3 `SwarmTorus*` files.

## Exhaustive List of Removed Fields from `P1APreparedStage3Output_piece` (16 of 81 Fields)

1.  `contraction`
2.  `contraction_cap_index`
3.  `contraction_offset`
4.  `contraction_offset_distinct`
5.  `contraction_cap_param`
6.  `contraction_param_embedding`
7.  `contraction_param_disjoint`
8.  `contraction_cap_agrees`
9.  `contraction_neck`
10. `contraction_neck_annulus`
11. `contraction_param_cover`
12. `contraction_neck_in_body`
13. `contraction_clear`
14. `contraction_small`
15. `contraction_unique_hit`
16. `final_tubing`

## Critical Audit Finding on `final_cap_whitney_clear` (RETAINED in `_piece_v5`)

- `final_cap_whitney_clear` has **0 projections** in the Stage 4 bridge (`Stage4Piece*`,
  `SwarmTorusV4Interface4D`, `SwarmTorusV4Canon4D`), **BUT 11 projections across 8 active
  Frontier #3 `SwarmTorus*` files** (including Claude-gated `SwarmTorusStage1Necks4D`,
  `SwarmTorusStage2Integration4D`, and `SwarmTorusOblig2B_02_Stage1ExactClearance`).
- Mathematically, `final_cap_whitney_clear` ("caps of `{Σ^c_k}` miss `{W_k}`") is the genuine
  output of BKKPR Prop. 16.1 (pp. 228–232) and the required hypothesis of BKKPR Prop. 16.2
  (p. 233). Retaining it keeps W4 mechanically portable and Frontier #3 mathematically sound.
- Section 3 proves **by compilation** (`swarmV5_canon_of_w12_and_finalCapWhitneyClear`) that
  `final_cap_whitney_clear` is the **single, literal, only** remaining field separating
  `#41 v3`'s unconditional `SwarmW12PreparedStage3Output_v5` (`Final4D.lean`) from
  `P1AWhitneyCompletionHyp_v5_canon`, and provides the turnkey 1-cap-contraction-free seal
  `swarmV5_assemble_v5_canon` / `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps` ready for
  BKKPR Prop. 16.1 pp. 231–232 symmetric contraction + ribbon push-off (`SwarmWhitney13`).

## Main Exports

1. `P1AWhitneyCompletionHyp_v5_canon`, `P1AStage4TorusAttachments_v5_canon`
2. `stage4_v3_of_v5_torus_canon`
3. `p1a_reduction_v3_of_v5_canon : P1AWhitneyCompletionHyp_v5_canon → P1AStage4TorusAttachments_v5_canon → hP1A_v3`
   (targeting the **verbatim untouched frozen** `Poincare4DModern.Core.hP1A_v3`)
4. `p1aWhitneyCompletionHyp_v5_canon_of_v4_canon`
5. W4-ready `_piece_v5` base-family stack (`exists_thinned_base`,
   `exists_collar_safe_thinning_at_v3`, `exists_disjoint_free_thinned_bases`,
   `baseFamilyBoundedAt_v3`, `exists_disjoint_base_families_v3`,
   `nonempty_separatedBaseFamilies`, `swarmV5_badCentral`)
6. `SwarmV5TubedCapsPackage`, `swarmV5_assemble_v5_canon`,
   `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`,
   `swarmV5_canon_of_w12_and_finalCapWhitneyClear`
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Canonical `v5` Split Predicates & Frozen `hP1A_v3` Reduction -/

section V5CanonBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- `v5` Whitney completion with producer-selected canonical Clifford model witness
(omitting the 16 obstructed asymmetric 1-cap/2-copy contraction fields). -/
def P1AWhitneyCompletionHyp_v5_canon : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ Qv : P1APreparedStage3Output_v5 η_fill P,
      (∀ i, (Qv.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Qv.Q.S.G' i).core = (A.G i).core) ∧
      Nonempty (SwarmCliffordModelLiftEq_v5 Qv)

/-- `v5` Stage 4 torus-attachment & fresh-dual receiver restricted to the canonical model witness. -/
def P1AStage4TorusAttachments_v5_canon : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (_hLift : SwarmCliffordModelLiftEq_v5 Qv),
    let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
    ∃ (δ : ∀ k : Qv.Q.S.κ, (C k).Sizes)
      (B : P1ASeparatedBaseFamilies_piece_v5 Qv.Q C δ)
      (ρ : ∀ k : Qv.Q.S.κ, (B.base k).Thinning)
      (t : ∀ k : Qv.Q.S.κ, P1ATorusChartPieces_piece_v5 (C k) (δ k) ((B.base k).F (ρ k))),
      let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.tubing (B.base k) (ρ k) (t k)
      ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
        Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
          (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))

/-- Stage 4 handoff assembly on a selected `v5` canonical packet into untouched frozen
`P1BGeometricHandoffV3`. -/
theorem stage4_v3_of_v5_torus_canon
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (htorus : P1AStage4TorusAttachments_v5_canon) :
    ∃ (N₀ : Qv.Q.toOG_twoRound.κ → Set M)
      (G_W : ∀ k : Qv.Q.toOG_twoRound.κ, SmoothModelHeight2Grope4D (Qv.Q.toOG_twoRound.b_W k)),
      (∀ k, Disjoint (N₀ k) Qv.Q.toOG_twoRound.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (Qv.Q.toOG_twoRound.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k l, Disjoint (N₀ k) ((Qv.Q.toOG_twoRound.outerCollar l).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k l, k ≠ l → Disjoint (N₀ k) (Set.range (Qv.Q.toOG_twoRound.outerCollar l).collarMap)) ∧
      Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (Qv.Q.toOG_twoRound.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet) ∧
      Nonempty (P1BGeometricHandoffV3 Qv.Q.toOG_twoRound N₀ G_W) := by
  classical
  obtain ⟨δ, B, ρ, t, A, ⟨hPieces⟩, ⟨D⟩⟩ := htorus η_fill Qv hLift
  let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.tubing (B.base k) (ρ k) (t k)
  let G (k : Qv.Q.S.κ) := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hex (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece_v5.exists_final_inwardMatch
    (B.base k) (ρ k) (B.a_room k).2 (t k) (A k)
  choose e hecd heinv heclosed hebdry heMatch heClear using hex
  let H : P1BGeometricHandoffV3 Qv.Q.toOG_twoRound (fun _ => Set.univ) G := {
    dual := D.dual
    dual_regular := D.dual_regular
    hitBase := D.hitBase
    hitSphere := D.hitSphere
    patchRadius := D.patchRadius
    patchRadius_pos := D.patchRadius_pos
    hit_room := D.hit_room
    hit_avoids_punctures := D.hit_avoids_punctures
    patch := D.patch
    patch_embedding := D.patch_embedding
    patch_center := D.patch_center
    product_patch := D.product_patch
    hit_eq := D.hit_eq
    hit_unique := D.hit_unique
    hit_preimage_unique := D.hit_preimage_unique
    hit_transverse := D.hit_transverse
    hit_sign := D.hit_sign
    dual_outside_patch_clear := D.dual_outside_patch_clear
    dual_higherA_clear := D.dual_higherA_clear
    dual_higherB_clear := D.dual_higherB_clear
    dual_foreign_body_clear := D.dual_foreign_body_clear
    dual_caps_clear := D.dual_caps_clear
    dual_protected_collar_clear := D.dual_protected_collar_clear
    dual_sub := fun _ => by simp
    collarDomain := Qv.Q.collarDomain
    collarExt := Qv.Q.collarExt
    collarDomain_open := Qv.Q.collarDomain_open
    collarDomain_contains := Qv.Q.collarDomain_contains
    collarExt_smooth := Qv.Q.collarExt_smooth
    collarExt_regular := Qv.Q.collarExt_regular
    collarExt_eq := Qv.Q.collarExt_eq
    diskReparam := e
    diskReparam_cd := hecd
    diskReparam_inv_cd := heinv
    diskReparam_closed := heclosed
    diskReparam_boundary := hebdry
    collar_inward_match := heMatch
    collar_inward_clear_punctures := heClear }
  exact assemble_twoScale_prop16_2_gropes_v3 Qv.Q.toOG_twoRound T A hPieces H D.carrier_small
    D.foreign_collar_clear

/-- **Unconditional `v5` Canonical Split Reduction to Verbatim Frozen `hP1A_v3`**:
Composes already-gated Frontier #1 (`swarm_p1a_casson_sequential_pending`) with the `v5_canon`
pair `(P1AWhitneyCompletionHyp_v5_canon, P1AStage4TorusAttachments_v5_canon)` into the exact
unchanged frozen `Poincare4DModern.Core.hP1A_v3`. -/
theorem p1a_reduction_v3_of_v5_canon
    (hWhitney : P1AWhitneyCompletionHyp_v5_canon)
    (hTorus : P1AStage4TorusAttachments_v5_canon) : hP1A_v3 := by
  intro η_fill
  refine ⟨p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill), ?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨A⟩ := p1a_casson_geometric_fine_of_sequential_pending
    swarm_p1a_casson_sequential_pending (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) P
  obtain ⟨Qv, _, _, ⟨hLift⟩⟩ := hWhitney (stage4TwoRoundEta_v4 η_fill) P A
  exact ⟨Qv.Q.toOG_twoRound, stage4_v3_of_v5_torus_canon Qv hLift hTorus⟩

/-- Forgetful implication: any literal `v4_canon` witness immediately inhabits `v5_canon`. -/
theorem p1aWhitneyCompletionHyp_v5_canon_of_v4_canon
    (hW : P1AWhitneyCompletionHyp_v4_canon) : P1AWhitneyCompletionHyp_v5_canon := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨Qv, hF, hG, ⟨hLift⟩⟩ := hW η_fill P A
  exact ⟨Qv.toV5, hF, hG, ⟨hLift.toV5⟩⟩

end V5CanonBridge

/-! ## Section 2: W4-Ready Separated Base-Family Existence & Unconditional `BadCentral` on `_piece_v5` -/

section PieceV5BaseFamilies

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

omit [SecondCountableTopology M] in
private lemma v5_disc_exists_open_bij_fderiv
    {K' : Set M} {b : FramedDiskBoundary M K'} (D : CInfFramedDisc b)
    (hD : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    ∃ U : Set Euc4, IsOpen U ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U ∧
      ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap z) ∘ D.extMap) z) := by
  have hpt : ∀ p : StandardHandle, ∃ V : Set Euc4, IsOpen V ∧ handleToEuc4 p ∈ V ∧
      ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap z) ∘ D.extMap) z) := fun p => by
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (D.extMap z₀)
    let V₀ : Set Euc4 := D.extMap ⁻¹' e.source
    have hV₀_open : IsOpen V₀ := e.open_source.preimage D.contMDiff_extMap.continuous
    have hcd : ContDiffOn ℝ ∞ (e ∘ D.extMap) V₀ :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
          D.contMDiff_extMap.contMDiffOn (fun _ hx => hx))
    have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) V₀ := by
      have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ D.extMap)) V₀ :=
        hcd.continuousOn_fderiv_of_isOpen hV₀_open (by simp)
      have hmat : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
          Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) := by
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have heval : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
            (T ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
        simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
      have hEq : (fun z => LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) =
          (fun T : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) ∘ (fderiv ℝ (e ∘ D.extMap)) := by
        funext z; exact (LinearMap.det_toMatrix _ _).symm
      rw [hEq]; exact hmat.comp_continuousOn hfd_cont
    refine ⟨V₀ ∩ {z | LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap ≠ 0},
      hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne, ⟨mem_chart_source Euc4 _, ?_⟩, fun z hz => ?_⟩
    · let eqv := LinearEquiv.ofBijective (fderiv ℝ (e ∘ D.extMap) z₀).toLinearMap (hD p)
      exact ((LinearMap.isUnit_iff_isUnit_det _).mp
        ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap, LinearMap.ext eqv.apply_symm_apply,
          LinearMap.ext eqv.symm_apply_apply⟩, rfl⟩).ne_zero
    · obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
      have hinj_e : Function.Injective (fderiv ℝ (e ∘ D.extMap) z) := fun a b hab => by
        have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ D.extMap) z).toLinearMap = 1 := by
          rw [← hu]; exact Units.inv_mul u
        have hL (v : Euc4) : (↑u⁻¹ : Module.End ℝ Euc4) ((fderiv ℝ (e ∘ D.extMap) z) v) = v :=
          congrArg (fun f : Module.End ℝ Euc4 => f v) hinv
        exact (hL a).symm.trans ((congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab).trans (hL b))
      exact (bijective_fderiv_iff_chart_4d D.contMDiff_extMap.contMDiffAt
        (IsManifold.chart_mem_maximalAtlas _) hz.1).mpr
        ⟨hinj_e, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_e⟩
  choose V hV_open hV_mem hV_bij using hpt
  refine ⟨⋃ p : StandardHandle, V p, isOpen_iUnion hV_open, fun z hz => ?_, fun z hz => ?_⟩
  · let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩)
    exact mem_iUnion.mpr ⟨p, (euc2ProdToEuc4_euc4ToEuc2Prod z) ▸ hV_mem p⟩
  · rcases mem_iUnion.mp hz with ⟨p, hzp⟩; exact hV_bij p z hzp

private theorem v5_preparedThinMap_smooth {ρ a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ContDiff ℝ ∞ (preparedThinMap ρ a) :=
  (contDiff_affDisc4DInv 0 2).comp
    ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))

private theorem v5_preparedThinMap_injective {ρ a : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    Function.Injective (preparedThinMap ρ a) :=
  (show Function.LeftInverse (affDisc4D 0 2) (affDisc4DInv 0 2) from
    affDisc4D_rightInv _ (by norm_num)).injective.comp
    ((show Function.LeftInverse (thinNormalInv4D ρ (2 * a)) (thinNormalMap4D ρ (2 * a)) from
      thinNormalMap4D_leftInv hρ hρ').injective.comp
      (show Function.LeftInverse (affDisc4DInv 0 2) (affDisc4D 0 2) from
        affDisc4D_leftInv _ (by norm_num)).injective)

private theorem v5_preparedThinMap_bijective_fderiv {ρ a : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (ha : 0 < a) (ha' : a < 1 / 2) (z : Euc4) :
    Function.Bijective (fderiv ℝ (preparedThinMap ρ a) z) := by
  have hA := (contDiff_affDisc4D 0 2).differentiable (by simp)
  have hB := (contDiff_thinNormalMap4D (ρ := ρ) (r₀ := 2 * a) (by linarith) (by linarith)).differentiable (by simp)
  have hC := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
  unfold preparedThinMap
  rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
  exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _).comp
    ((thinNormalMap4D_bijective_fderiv hρ hρ' (by linarith) (by linarith) _).comp
      (affDisc4D_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _))

private theorem v5_preparedThinMap_eq_of_ge {ρ a : ℝ}
    (ha' : a < 1 / 2) {p : StandardHandle} (hp : 1 / 2 ≤ ‖(p.1 : Euc 2)‖) :
    preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 p := by
  unfold handleToEuc4
  rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_one (by linarith : 2 * a < 1) (by linarith), one_smul]

theorem P1APreparedStage3Output_piece_v5.exists_thinned_base
    (Q : P1APreparedStage3Output_piece_v5 η_fill P) (k : Q.S.κ)
    {g : ℕ} (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hhalf : ∀ j, ‖u j‖ + δ j < 1 / 2)
    (hret : ∀ (x : ClosedD2) (l : Q.S.κ) (y : ClosedD2),
      (∀ j, δ j ≤ ‖(x : Euc 2) - u j‖) →
      (Q.S.whitney k).core x = (Q.S.whitney l).core y → (k, x) = (l, y))
    {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (hBand : ∀ p q : StandardHandle,
      ((p.2 : Euc 2) = 0 ∨ a ≤ ‖(p.1 : Euc 2)‖) →
      ((q.2 : Euc 2) = 0 ∨ a ≤ ‖(q.1 : Euc 2)‖) →
      ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
      (Q.S.whitney k).framing p = (Q.S.whitney k).framing q → p = q) :
    ∃ ρmax : ℝ, 0 < ρmax ∧ ρmax ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax →
      ∃ (F : Euc4 → M) (UF : Set Euc4),
      F = (Q.S.whitney k).extMap ∘ preparedThinMap ρ a ∧
      IsOpen UF ∧ ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF ∧
      (∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      (handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) ⊆ UF ∧
      Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) ∧
      Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
        (stage3WhitneyObstacle P Q.S.F') ∧
      (∀ p : attachingRegion, F (handleToEuc4 p.1) = (Q.S.b_W k).map p) ∧
      (Q.S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        F '' (handleToEuc4 '' (handleInterior ∩
          {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc 2) - u j‖})) := by
  classical
  let W := Q.S.whitney k
  obtain ⟨U, hUopen, hUcontains, hUbij⟩ := v5_disc_exists_open_bij_fderiv W (Q.S.whitney_bij_fderiv k)
  let R : Set StandardHandle := {p | ∀ j, δ j ≤ ‖(p.1 : Euc 2) - u j‖}
  let C : Set StandardHandle := R ∩ {p | (p.2 : Euc 2) = 0 ∨ a ≤ ‖(p.1 : Euc 2)‖}
  have hRcl : IsClosed R := by
    rw [show R = ⋂ j : Fin g, {p : StandardHandle | δ j ≤ ‖(p.1 : Euc 2) - u j‖} by ext p; simp [R]]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hCcl : IsClosed C := hRcl.inter
    ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm))
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace StandardHandle := inferInstance
  have hCcpt : IsCompact (handleToEuc4 '' C) := hCcl.isCompact.image isEmbedding_handleToEuc4.continuous
  have hCsub : handleToEuc4 '' C ⊆ U := by
    rintro _ ⟨p, _, rfl⟩; apply hUcontains
    change ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1
    rw [euc4ToEuc2Prod_handleToEuc4]
    exact ⟨mem_closedBall_zero_iff.mp p.1.2, mem_closedBall_zero_iff.mp p.2.2⟩
  have hCinj : InjOn W.extMap (handleToEuc4 '' C) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
    have hfr : W.framing p = W.framing q := (W.extMap_eq p).symm.trans (heq.trans (W.extMap_eq q))
    apply congrArg handleToEuc4
    by_cases hp0 : (p.2 : Euc 2) = 0
    · by_cases hq0 : (q.2 : Euc 2) = 0
      · have hpe : (p.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = p := Prod.ext rfl (Subtype.ext hp0.symm)
        have hqe : (q.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = q := Prod.ext rfl (Subtype.ext hq0.symm)
        have heqcore : W.core p.1 = W.core q.1 := by
          change W.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = W.framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          rwa [hpe, hqe]
        exact Prod.ext (congrArg Prod.snd (hret p.1 k q.1 hp.1 heqcore)) (Subtype.ext (hp0.trans hq0.symm))
      · exact hBand p q hp.2 hq.2 (Or.inr hq0) hfr
    · exact hBand p q hp.2 hq.2 (Or.inl hp0) hfr
  obtain ⟨ε, hε, hεsub, hεinj⟩ := exists_thickening_injOn_of_compact_injOn_immersion
    hUopen hCcpt hCsub W.contMDiff_extMap.contMDiffOn hUbij hCinj
  refine ⟨min 1 (ε / 2), lt_min zero_lt_one (by positivity), min_le_left _ _, fun ρ hρ hρb => ?_⟩
  have hρ' : ρ ≤ 1 := hρb.trans (min_le_left _ _)
  have hρε : ρ < ε := hρb.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  let T := preparedThinMap ρ a
  have hTcd : ContDiff ℝ ∞ T := v5_preparedThinMap_smooth ha ha'
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) • (p.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hρ.le.trans (thinNormalScale_bounds hρ' _).1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (thinNormalScale_bounds hρ' _).2).trans
        (mem_closedBall_zero_iff.mp p.2.2)⟩)
  have hMap (p : StandardHandle) : T (handleToEuc4 p) = handleToEuc4 (mapH p) :=
    preparedThinMap_product_eq_v3 ρ a p.1 p.2
  have hTnear : ∀ p ∈ R, T (handleToEuc4 p) ∈ Metric.thickening ε (handleToEuc4 '' C) := by
    intro p hp
    by_cases hge : a ≤ ‖(p.1 : Euc 2)‖
    · exact Metric.self_subset_thickening hε _ ⟨mapH p, ⟨hp, Or.inr hge⟩, (hMap p).symm⟩
    · refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 (p.1, ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, Or.inl rfl⟩, rfl⟩, ?_⟩
      rw [hMap, dist_eq_norm]
      change ‖euc2ProdToEuc4 ((p.1 : Euc 2), thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) • (p.2 : Euc 2)) -
        euc2ProdToEuc4 ((p.1 : Euc 2), 0)‖ < ε
      rw [thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith [lt_of_not_ge hge])]
      have hs := norm_euc2ProdToEuc4_sub_le (p.1 : Euc 2) (ρ • (p.2 : Euc 2)) (p.1 : Euc 2) 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at hs
      exact (hs.trans (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2))).trans_lt hρε
  refine ⟨W.extMap ∘ T, T ⁻¹' U, rfl, hUopen.preimage hTcd.continuous,
    (W.contMDiff_extMap.comp hTcd.contMDiff).contMDiffOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    let e := chartAt Euc4 (W.extMap (T z))
    have hE : DifferentiableAt ℝ (e ∘ W.extMap) (T z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (T z) W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((e ∘ W.extMap) ∘ T) z)
    rw [fderiv_comp z hE (hTcd.differentiable (by simp) _)]
    exact (hUbij (T z) hz).comp (v5_preparedThinMap_bijective_fderiv hρ hρ' ha ha' z)
  · rintro _ ⟨p, hp, rfl⟩; exact hεsub (hTnear p hp)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
    exact v5_preparedThinMap_injective hρ hρ' (hεinj (hTnear p hp) (hTnear q hq) heq)
  · refine W.disjoint_K.mono_left ?_
    rintro _ ⟨z, ⟨p, _, rfl⟩, rfl⟩; exact ⟨mapH p, by change W.framing (mapH p) = W.extMap (T (handleToEuc4 p)); rw [hMap, W.extMap_eq]⟩
  · intro p; change W.extMap (preparedThinMap ρ a (handleToEuc4 p.1)) = (Q.S.b_W k).map p
    rw [v5_preparedThinMap_eq_of_ge ha' (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)]
    exact (W.extMap_eq p.1).trans (W.agrees_boundary p)
  · rintro z ⟨p, hp, rfl⟩
    have hle : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2 := hp.2.1.le
    let q := preparedInnerHandle p hle
    have hnorm : ‖(q.1 : Euc 2)‖ = 2 * ‖(p.1.1 : Euc 2)‖ := by
      change ‖(2 : ℝ) • (p.1.1 : Euc 2)‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine ⟨handleToEuc4 q, ⟨q, ⟨⟨by rw [mem_ball_zero_iff, hnorm]; linarith [hp.2.1],
      mem_ball_zero_iff.mpr hp.2.2⟩, fun j => ?_⟩, rfl⟩, ?_⟩
    · have htri : ‖(q.1 : Euc 2)‖ ≤ ‖(q.1 : Euc 2) - u j‖ + ‖u j‖ := by simpa using norm_add_le ((q.1 : Euc 2) - u j) (u j)
      rw [hnorm] at htri; linarith [hp.1, hhalf j]
    · change W.extMap (preparedThinMap ρ a (handleToEuc4 q)) = (Q.S.outerCollar k).collarMap p
      rw [v5_preparedThinMap_eq_of_ge ha' (by rw [hnorm]; linarith [hp.1])]
      exact (W.extMap_eq q).trans (Q.inner_match k p hle).symm

theorem P1APreparedStage3Output_piece_v5.exists_collar_safe_thinning_at_v3
    (Q : P1APreparedStage3Output_piece_v5 η_fill P) (k : Q.S.κ)
    (a : ℝ) (hStart : Q.bandStart k ≤ a) (ha : a < 1 / 2) :
    ∃ ρmax : ℝ, 0 < ρmax ∧ ρmax ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax →
      let F := (Q.S.whitney k).extMap ∘ preparedThinMap ρ a
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ < 1 →
        F (handleToEuc4 p) ∉ (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      ∀ l, k ≠ l → ∀ p : StandardHandle,
        F (handleToEuc4 p) ∉ Set.range (Q.S.outerCollar l).collarMap := by
  classical
  let W := Q.S.whitney k
  let O₀ := (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
  let O₁ := ⋃ l : {l : Q.S.κ // k ≠ l}, Set.range (Q.S.outerCollar l.1).collarMap
  let O := O₀ ∪ O₁
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hO : IsClosed O :=
    (isCompact_outerCollarClosedHalf.image (Q.S.outerCollar k).isEmbedding.continuous).isClosed.union
      ((Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun l => (isCompact_range (Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
  let C : Set StandardHandle := {p | ‖(p.1 : Euc 2)‖ ≤ a ∧ (p.2 : Euc 2) = 0}
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace StandardHandle := inferInstance
  have hCcpt : IsCompact (handleToEuc4 '' C) :=
    ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact.image
      isEmbedding_handleToEuc4.continuous
  have hsub : handleToEuc4 '' C ⊆ W.extMap ⁻¹' Oᶜ := by
    rintro z ⟨p, hp, rfl⟩; change W.extMap (handleToEuc4 p) ∉ O; rw [W.extMap_eq]
    have heq : W.framing p = W.core p.1 := congrArg W.framing (Prod.ext rfl (Subtype.ext hp.2))
    rw [heq]; rintro (h | h)
    · exact Q.central_core_clear k p.1 (hp.1.trans_lt (ha.trans (by norm_num))) h
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h; exact Set.disjoint_left.mp (Q.foreign_core_clear k l.1 l.2) ⟨p.1, rfl⟩ hl
  obtain ⟨ε, hε, hεV⟩ := hCcpt.exists_thickening_subset_open (hO.isOpen_compl.preimage W.contMDiff_extMap.continuous) hsub
  refine ⟨min 1 (ε / 2), lt_min zero_lt_one (by positivity), min_le_left _ _, fun ρ hρ hρR => ?_⟩
  have hρ1 : ρ ≤ 1 := hρR.trans (min_le_left _ _)
  have hρε : ρ < ε := hρR.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hSmall (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ < a) :
      (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) ∉ O := by
    apply hεV; refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 (p.1, ⟨0, mem_closedBall_self zero_le_one⟩),
      ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp.le, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    change ‖preparedThinMap ρ a (euc2ProdToEuc4 ((p.1 : Euc 2), (p.2 : Euc 2))) - euc2ProdToEuc4 ((p.1 : Euc 2), 0)‖ < ε
    rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)]
    have hs := norm_euc2ProdToEuc4_sub_le (p.1 : Euc 2) (ρ • (p.2 : Euc 2)) (p.1 : Euc 2) 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at hs
    exact (hs.trans (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2))).trans_lt hρε
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) • (p.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hρ.le.trans (thinNormalScale_bounds hρ1 _).1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (thinNormalScale_bounds hρ1 _).2).trans
        (mem_closedBall_zero_iff.mp p.2.2)⟩)
  have hMap (p : StandardHandle) : (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) = W.framing (mapH p) :=
    (congrArg W.extMap (preparedThinMap_product_eq_v3 ρ a p.1 p.2)).trans (W.extMap_eq (mapH p))
  constructor
  · intro p hp
    by_cases hge : a ≤ ‖(p.1 : Euc 2)‖
    · change (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) ∉ O₀; rw [hMap]
      exact Q.band_own_clear k (mapH p) (hStart.trans hge) hp
    · exact fun h => hSmall p (lt_of_not_ge hge) (Or.inl h)
  · intro l hkl p
    by_cases hge : a ≤ ‖(p.1 : Euc 2)‖
    · change (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) ∉ _; rw [hMap]
      exact Q.band_foreign_clear k l hkl (mapH p) (hStart.trans hge)
    · exact fun h => hSmall p (lt_of_not_ge hge) (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hkl⟩, h⟩))

private theorem v5_exists_parameter_band_inside_open
    {U : Set StandardHandle} (hU : IsOpen U)
    (hband : {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖} ⊆ U)
    {a : ℝ} (ha : a < 1 / 2) :
    ∃ a' : ℝ, a < a' ∧ a' < 1 / 2 ∧ {p : StandardHandle | a' ≤ ‖(p.1 : Euc2)‖} ⊆ U := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := inferInstance
  by_cases hne : (Uᶜ).Nonempty
  · obtain ⟨p, hp, hMax⟩ := hU.isClosed_compl.isCompact.exists_isMaxOn hne
      (continuous_subtype_val.comp continuous_fst).norm.continuousOn
    have hpLt : ‖(p.1 : Euc2)‖ < 1 / 2 := lt_of_not_ge fun h => hp (hband h)
    let a' := max ((a + 1 / 2) / 2) ((‖(p.1 : Euc2)‖ + 1 / 2) / 2)
    refine ⟨a', (by linarith : a < (a + 1 / 2) / 2).trans_le (le_max_left _ _),
      max_lt (by linarith) (by linarith), fun q hq => by_contra fun hq' => ?_⟩
    have hbound : ‖(q.1 : Euc2)‖ ≤ ‖(p.1 : Euc2)‖ := hMax hq'
    have hsmall : ‖(p.1 : Euc2)‖ < a' := (by linarith : ‖(p.1 : Euc2)‖ < (‖(p.1 : Euc2)‖ + 1 / 2) / 2).trans_le (le_max_right _ _)
    exact not_le_of_gt hsmall (hq.trans hbound)
  · exact ⟨(a + 1 / 2) / 2, by linarith, by linarith, fun p _ => by_contra fun h => hne ⟨p, h⟩⟩

theorem P1APreparedStage3Output_piece_v5.exists_disjoint_free_thinned_bases
    (Q : P1APreparedStage3Output_piece_v5 η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (δ : ∀ k : Q.S.κ, (Q.choosePunctures hCross hAway k).Sizes) :
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (a' ρmax : Q.S.κ → ℝ) (N : Q.S.κ → Set M),
      (∀ k, Q.bandStart k < a' k ∧ a' k < 1 / 2) ∧
      (∀ k, 0 < ρmax k ∧ ρmax k ≤ 1) ∧
      (∀ k, IsCompact (N k)) ∧ Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
      (∀ k, Disjoint (N k) (stage3WhitneyObstacle P Q.S.F')) ∧
      (∀ k, HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (N k)) ∧
      (∀ k ρ, 0 < ρ → ρ ≤ ρmax k →
        ((Q.S.whitney k).extMap ∘ preparedThinMap ρ (a' k)) ''
          (handleToEuc4 '' {p : StandardHandle |
            ∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(p.1 : Euc2) - (C k).u j‖}) ⊆ interior (N k)) := by
  classical
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := inferInstance
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let R (k : Q.S.κ) : Set StandardHandle := {p | ∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(p.1 : Euc2) - (C k).u j‖}
  let A₀ (k : Q.S.κ) : Set StandardHandle := R k ∩ {p | (p.2 : Euc2) = 0}
  let A₁ : Set StandardHandle := {p | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖}
  let A (k : Q.S.κ) : Set M := (Q.S.whitney k).framing '' (A₀ k ∪ A₁)
  have hRcl (k : Q.S.κ) : IsClosed (R k) := by
    rw [show R k = ⋂ j : Fin (C k).g, {p : StandardHandle | (δ k).1 j ≤ ‖(p.1 : Euc2) - (C k).u j‖} by ext p; simp [R]]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hA₀cl (k : Q.S.κ) : IsClosed (A₀ k) :=
    (hRcl k).inter (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hA₁cl : IsClosed A₁ := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
  have hZero (k : Q.S.κ) (p : StandardHandle) (hp : p ∈ A₀ k) :
      (Q.S.whitney k).framing p = (Q.S.whitney k).core p.1 :=
    congrArg (Q.S.whitney k).framing (Prod.ext rfl (Subtype.ext hp.2))
  have hBand (k : Q.S.κ) (p : StandardHandle) (hp : p ∈ A₁) :
      (Q.S.whitney k).framing p ∈ range (Q.S.outerCollar k).collarMap :=
    Q.protected_band_subset_collar k ⟨p, hp, rfl⟩
  have hAPW : Pairwise (Disjoint on A) := fun k l hkl => disjoint_left.mpr fun z ⟨p, hp, hpe⟩ ⟨q, hq, hqe⟩ => by
    subst hpe
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · have hEq : (Q.S.whitney k).core p.1 = (Q.S.whitney l).core q.1 := by
        rw [← hZero k p hp, ← hZero l q hq]; exact hqe.symm
      exact hkl (congrArg Prod.fst ((C k).retained_core (δ k) p.1 l q.1 hp.1 hEq))
    · exact disjoint_left.mp (Q.foreign_core_clear k l hkl) ⟨p.1, (hZero k p hp).symm⟩ (hqe ▸ hBand l q hq)
    · exact disjoint_left.mp (Q.foreign_core_clear l k hkl.symm) ⟨q.1, (hZero l q hq).symm⟩ (hqe.symm ▸ hBand k p hp)
    · exact disjoint_left.mp (Q.S.outerCollar_pw hkl) (hBand k p hp) (hqe ▸ hBand l q hq)
  obtain ⟨N, hNcpt, hAN, hNK, hNPW, hNLF, hNsmall⟩ := exists_disjoint_controlled_compact_nbhds
    P.continuous_r P.proper_r Q.S.isClosed_obstacleW
    (fun k => ((hA₀cl k).union hA₁cl).isCompact.image (Q.S.whitney k).framing.continuous)
    (fun k => (Q.S.whitney k).disjoint_K.mono_left (image_subset_range _ _))
    hAPW (Q.S.whitney_lf.subset fun k => image_subset_range _ _)
    (fun k => hasControlDiameter_mono_radius
      (fun t => chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η_fill) (N₁ := 3) (N₂ := 5) (by omega) (by omega) (by omega) t)
      ((Q.S.whitney_small k).mono (image_subset_range _ _)))
  have hChoose (k : Q.S.κ) : ∃ a' : ℝ, Q.bandStart k < a' ∧ a' < 1 / 2 ∧
      (Q.S.whitney k).framing '' {p : StandardHandle | a' ≤ ‖(p.1 : Euc2)‖} ⊆ interior (N k) := by
    obtain ⟨a', ha, ha', hsub⟩ := v5_exists_parameter_band_inside_open
      (isOpen_interior.preimage (Q.S.whitney k).framing.continuous)
      (fun p hp => hAN k ⟨p, Or.inr hp, rfl⟩) (Q.bandStart_lt_half k)
    exact ⟨a', ha, ha', fun _ ⟨p, hp, hpe⟩ => hpe ▸ hsub hp⟩
  choose a' ha ha' hBandN using hChoose
  have hWidth (k : Q.S.κ) : ∃ ρmax : ℝ, 0 < ρmax ∧ ρmax ≤ 1 ∧
      ∀ ρ, 0 < ρ → ρ ≤ ρmax →
        ((Q.S.whitney k).extMap ∘ preparedThinMap ρ (a' k)) '' (handleToEuc4 '' R k) ⊆ interior (N k) := by
    let W := Q.S.whitney k
    have hKcpt : IsCompact (handleToEuc4 '' (A₀ k)) :=
      (hA₀cl k).isCompact.image isEmbedding_handleToEuc4.continuous
    have hKsub : handleToEuc4 '' (A₀ k) ⊆ W.extMap ⁻¹' interior (N k) := by
      rintro _ ⟨p, hp, rfl⟩; change W.extMap (handleToEuc4 p) ∈ interior (N k)
      rw [W.extMap_eq]; exact hAN k ⟨p, Or.inl hp, rfl⟩
    obtain ⟨ε, hε, hεsub⟩ := hKcpt.exists_thickening_subset_open
      (isOpen_interior.preimage W.contMDiff_extMap.continuous) hKsub
    refine ⟨min 1 (ε / 2), lt_min zero_lt_one (by positivity), min_le_left _ _, fun ρ hρ hρb => ?_⟩
    have hρ1 : ρ ≤ 1 := hρb.trans (min_le_left _ _)
    have hρε : ρ < ε := hρb.trans_lt ((min_le_right _ _).trans_lt (by linarith))
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    let mapH : StandardHandle :=
      (p.1, ⟨thinNormalScale ρ (2 * a' k) (2 * ‖(p.1 : Euc2)‖) • (p.2 : Euc2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hρ.le.trans (thinNormalScale_bounds hρ1 _).1)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (thinNormalScale_bounds hρ1 _).2).trans
          (mem_closedBall_zero_iff.mp p.2.2)⟩)
    by_cases hge : a' k ≤ ‖(p.1 : Euc2)‖
    · change W.extMap (preparedThinMap ρ (a' k) (handleToEuc4 p)) ∈ interior (N k)
      rw [show preparedThinMap ρ (a' k) (handleToEuc4 p) = handleToEuc4 mapH from
        preparedThinMap_product_eq_v3 ρ (a' k) p.1 p.2, W.extMap_eq]
      exact hBandN k ⟨mapH, hge, rfl⟩
    · apply hεsub
      refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 (p.1, ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      change ‖preparedThinMap ρ (a' k) (euc2ProdToEuc4 ((p.1 : Euc2), (p.2 : Euc2))) - euc2ProdToEuc4 ((p.1 : Euc2), 0)‖ < ε
      rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho (by linarith [ha' k] : 2 * a' k < 1)
        (by linarith [lt_of_not_ge hge])]
      have hs := norm_euc2ProdToEuc4_sub_le (p.1 : Euc2) (ρ • (p.2 : Euc2)) (p.1 : Euc2) 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at hs
      exact (hs.trans (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2))).trans_lt hρε
  choose ρmax hρpos hρle hρsub using hWidth
  exact ⟨a', ρmax, N, fun k => ⟨ha k, ha' k⟩, fun k => ⟨hρpos k, hρle k⟩,
    hNcpt, hNPW, hNLF, hNK, hNsmall, hρsub⟩

def P1APunctureChoice_piece_v5.baseFamilyBoundedAt_v3
    {Q : P1APreparedStage3Output_piece_v5 η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice_piece_v5 Q k) (δ : C.Sizes)
    (a : ℝ) (hStart : Q.bandStart k ≤ a) (ha : a < 1 / 2)
    (R : ℝ) (hR : 0 < R) :
    {B : P1ABaseFamily_piece_v5 C δ a // B.ρmax ≤ R} :=
  Classical.choice (show Nonempty {B : P1ABaseFamily_piece_v5 C δ a // B.ρmax ≤ R} from by
    have hBand : ∀ p q : StandardHandle,
        ((p.2 : Euc2) = 0 ∨ a ≤ ‖(p.1 : Euc2)‖) → ((q.2 : Euc2) = 0 ∨ a ≤ ‖(q.1 : Euc2)‖) →
        ((p.2 : Euc2) ≠ 0 ∨ (q.2 : Euc2) ≠ 0) →
        (Q.S.whitney k).framing p = (Q.S.whitney k).framing q → p = q :=
      fun p q hp hq hn heq => Q.band_regular_injective k p q
        (hp.imp id (hStart.trans)) (hq.imp id (hStart.trans)) hn heq
    obtain ⟨r₁, hr₁, hr₁le, hOK⟩ := Q.exists_thinned_base k C.u δ.1 (C.size_half δ)
      (C.retained_core δ) ((Q.bandStart_pos k).trans_le hStart) ha hBand
    obtain ⟨r₂, hr₂, _, hSafe⟩ := Q.exists_collar_safe_thinning_at_v3 k a hStart ha
    let s := min (min r₁ r₂) R
    have hs₁ : s ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hs₂ : s ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨⟨⟨s, lt_min (lt_min hr₁ hr₂) hR, hs₁.trans hr₁le, ?_, ?_⟩, min_le_right _ _⟩⟩
    · intro ρ hρ hρs; obtain ⟨F, UF, rfl, hChart⟩ := hOK ρ hρ (hρs.trans hs₁); exact ⟨UF, hChart⟩
    · intro ρ hρ hρs; exact hSafe ρ hρ (hρs.trans hs₂))

theorem P1APreparedStage3Output_piece_v5.exists_disjoint_base_families_v3
    (Q : P1APreparedStage3Output_piece_v5 η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (δ : ∀ k : Q.S.κ, (Q.choosePunctures hCross hAway k).Sizes) :
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (a : Q.S.κ → ℝ) (B : ∀ k : Q.S.κ, P1ABaseFamily_piece_v5 (C k) (δ k) (a k))
      (N : Q.S.κ → Set M),
      (∀ k, Q.bandStart k < a k ∧ a k < 1 / 2) ∧
      (∀ k, IsCompact (N k)) ∧ Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
      (∀ k, Disjoint (N k) (stage3WhitneyObstacle P Q.S.F')) ∧
      (∀ k, HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (N k)) ∧
      (∀ k (ρ : (B k).Thinning),
        (B k).F ρ '' (handleToEuc4 '' {p : StandardHandle |
          ∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(p.1 : Euc2) - (C k).u j‖}) ⊆ interior (N k)) := by
  obtain ⟨a, R, N, ha, hR, hNcpt, hNPW, hNLF, hNK, hNsmall, hSub⟩ :=
    Q.exists_disjoint_free_thinned_bases hCross hAway δ
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let B (k : Q.S.κ) := (C k).baseFamilyBoundedAt_v3 (δ k) (a k) (ha k).1.le (ha k).2 (R k) (hR k).1
  exact ⟨a, fun k => (B k).1, N, ha, hNcpt, hNPW, hNLF, hNK, hNsmall,
    fun k ρ => hSub k ρ.1 ρ.2.1 (ρ.2.2.trans (B k).2)⟩

theorem P1APreparedStage3Output_piece_v5.nonempty_separatedBaseFamilies
    (Q : P1APreparedStage3Output_piece_v5 η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (δ : ∀ k : Q.S.κ, (Q.choosePunctures hCross hAway k).Sizes) :
    Nonempty (P1ASeparatedBaseFamilies_piece_v5 Q (Q.choosePunctures hCross hAway) δ) := by
  obtain ⟨a, B, N, ha, hNcompact, hNsep, hNlf, hNclear, hNsmall, hsub⟩ :=
    Q.exists_disjoint_base_families_v3 hCross hAway δ
  exact ⟨⟨a, ha, B, N, hNcompact, hNsep, hNlf, hNclear, hNsmall, hsub⟩⟩

/-- Unconditional `BadCentral` for every `P1APreparedStage3Output_piece_v5` (exact `_v5` twin of
`P1APreparedStage3Output_piece.swarmW08_badCentral`). -/
theorem P1APreparedStage3Output_piece_v5.swarmV5_badCentral
    (Q : P1APreparedStage3Output_piece_v5 η_fill P) : Q.BadCentral := by
  intro k x hx
  rcases hx with ⟨l, y, hne, hEq⟩
  by_contra hge
  push Not at hge
  by_cases hkl : k = l
  · subst l
    have hxy : x ≠ y := fun h => hne (by subst h; rfl)
    have hopen := Q.S.whitney_dp_open k x y hxy hEq
    have hx_lt1 : ‖(x : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hopen.1
    have hy_lt1 : ‖(y : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hopen.2
    have hband_lt : Q.bandStart k < ‖(x : Euc 2)‖ := lt_of_lt_of_le (Q.bandStart_lt_half k) hge
    let f : Euc4 → M := (Q.S.whitney k).extMap
    let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    let z0 : Euc4 := handleToEuc4 p0
    have hf_z0 : f z0 = (Q.S.whitney k).core x := (Q.S.whitney k).extMap_eq p0
    let e := chartAt Euc4 (f z0)
    have hz0_src : f z0 ∈ e.source := mem_chart_source Euc4 (f z0)
    let g : Euc4 → Euc4 := e ∘ f
    have hg_cd : ContDiffAt ℝ ∞ g z0 :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hz0_src)).comp z0 ((Q.S.whitney k).contMDiff_extMap z0))
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ g z0).toLinearMap (Q.S.whitney_bij_fderiv k p0)).toContinuousLinearEquiv
    have hg_strict : HasStrictFDerivAt g (L : Euc4 →L[ℝ] Euc4) z0 := by
      have hL_coe : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ g z0 := by ext v; rfl
      rw [hL_coe]; exact hg_cd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hg_strict.toOpenPartialHomeomorph g
    have hz0_ph : z0 ∈ ph.source := hg_strict.mem_toOpenPartialHomeomorph_source
    have hxy_pos : 0 < ‖(x : Euc 2) - (y : Euc 2)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hxy (Subtype.ext h))
    let U : Set Euc4 :=
      {z : Euc4 | Q.bandStart k < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1 ∧
        ‖(x : Euc 2) - (y : Euc 2)‖ / 2 < ‖euc4FstCLM z - (y : Euc 2)‖} ∩
      ph.source ∩ (f ⁻¹' e.source)
    have hU_open : IsOpen U :=
      (((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
            (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)))).inter
        ph.open_source).inter (e.open_source.preimage (Q.S.whitney k).contMDiff_extMap.continuous)
    have hz0_U : z0 ∈ U := by
      have hf1 : euc4FstCLM z0 = (x : Euc 2) := by
        change (euc4ToEuc2Prod (handleToEuc4 p0)).1 = (x : Euc 2); rw [euc4ToEuc2Prod_handleToEuc4]
      have hf2 : euc4SndCLM z0 = 0 := by
        change (euc4ToEuc2Prod (handleToEuc4 p0)).2 = 0; rw [euc4ToEuc2Prod_handleToEuc4]
      refine ⟨⟨⟨by rwa [hf1], by rwa [hf1], by rw [hf2, norm_zero]; norm_num, by rw [hf1]; linarith⟩, hz0_ph⟩, hz0_src⟩
    let V : Set M := e.source ∩ e ⁻¹' (ph.target ∩ (ph.symm ⁻¹' U) ∩ e.target)
    have hV_open : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source
      ((ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hU_open).inter e.open_target)
    have hfy_V : (Q.S.whitney k).core y ∈ V := by
      rw [hEq.symm.trans hf_z0.symm]
      exact ⟨hz0_src, ⟨ph.map_source hz0_ph, by change ph.symm (ph z0) ∈ U; rw [ph.left_inv hz0_ph]; exact hz0_U⟩,
        e.map_source hz0_src⟩
    obtain ⟨δ_V, hδV_pos, hδV_sub⟩ := Metric.mem_nhds_iff.mp
      ((Q.S.whitney k).core.continuous.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hfy_V))
    let δ : ℝ := min δ_V (min (1 - ‖(y : Euc 2)‖) (‖(x : Euc 2) - (y : Euc 2)‖ / 2))
    have hδ_pos : 0 < δ := lt_min hδV_pos (lt_min (by linarith) (half_pos hxy_pos))
    let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    let yOf : Set.Ioo (0 : ℝ) δ → ClosedD2 := fun t =>
      ⟨(y : Euc 2) + t.1 • e0, by
        rw [mem_closedBall_zero_iff]
        have h1 : ‖t.1 • e0‖ = t.1 := by rw [norm_smul, Real.norm_of_nonneg t.2.1.le, he0_norm, mul_one]
        have h2 : t.1 < 1 - ‖(y : Euc 2)‖ := lt_of_lt_of_le t.2.2 ((min_le_right _ _).trans (min_le_left _ _))
        linarith [norm_add_le (y : Euc 2) (t.1 • e0)]⟩
    have hyOf_inj : Function.Injective yOf := fun t₁ t₂ h => by
      have h3 := congrArg (fun v : Euc 2 => v 0) (add_left_cancel (congrArg Subtype.val h))
      have he00 : e0 0 = 1 := by simp [e0]
      simp only [PiLp.smul_apply, smul_eq_mul, he00, mul_one] at h3; exact Subtype.ext h3
    have hmem_dp : ∀ t : Set.Ioo (0 : ℝ) δ,
        yOf t ∈ Prod.snd '' {p : ClosedD2 × ClosedD2 |
          p.1 ≠ p.2 ∧ (Q.S.whitney k).core p.1 = (Q.S.whitney k).core p.2} := fun t => by
      have hcore_V : (Q.S.whitney k).core (yOf t) ∈ V := hδV_sub (Metric.mem_ball.mpr (by
        rw [Subtype.dist_eq, dist_eq_norm]
        change ‖(y : Euc 2) + t.1 • e0 - (y : Euc 2)‖ < δ_V
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1.le, he0_norm, mul_one]
        exact lt_of_lt_of_le t.2.2 (min_le_left _ _)))
      let z : Euc4 := ph.symm (e ((Q.S.whitney k).core (yOf t)))
      have hz_U : z ∈ U := hcore_V.2.1.2
      have hfz_eq : f z = (Q.S.whitney k).core (yOf t) :=
        e.injOn hz_U.2 hcore_V.1 (ph.right_inv hcore_V.2.1.1)
      let x' : ClosedD2 := ⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz_U.1.1.2.1.le⟩
      let v' : ClosedD2 := ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz_U.1.1.2.2.1.le⟩
      have hz_handle : handleToEuc4 (x', v') = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hfram_eq : (Q.S.whitney k).framing (x', v') =
          (Q.S.whitney k).framing (yOf t, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [← (Q.S.whitney k).extMap_eq (x', v'), hz_handle]; exact hfz_eq
      have hv0 : (v' : Euc 2) = 0 := by_contra fun hvne => hvne (congrArg (fun p : StandardHandle => (p.2 : Euc 2))
        (Q.band_regular_injective k (x', v') (yOf t, ⟨0, mem_closedBall_self zero_le_one⟩)
          (Or.inr hz_U.1.1.1.le) (Or.inl rfl) (Or.inl hvne) hfram_eq))
      have hv'_eq : v' = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hv0
      have hcore_eq : (Q.S.whitney k).core x' = (Q.S.whitney k).core (yOf t) := by
        change (Q.S.whitney k).framing (x', ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [← hv'_eq]; exact hfram_eq
      have hx'_ne : x' ≠ yOf t := fun hEq' => by
        have hdist1 : ‖(x : Euc 2) - (y : Euc 2)‖ / 2 < ‖(x' : Euc 2) - (y : Euc 2)‖ := hz_U.1.1.2.2.2
        have hdist2 : ‖(yOf t : Euc 2) - (y : Euc 2)‖ < ‖(x : Euc 2) - (y : Euc 2)‖ / 2 := by
          change ‖(y : Euc 2) + t.1 • e0 - (y : Euc 2)‖ < _
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1.le, he0_norm, mul_one]
          exact lt_of_lt_of_le t.2.2 ((min_le_right _ _).trans (min_le_right _ _))
        rw [hEq'] at hdist1; linarith
      exact ⟨(x', yOf t), ⟨hx'_ne, hcore_eq⟩, rfl⟩
    have hfin : (Set.range yOf).Finite :=
      ((Q.S.whitney_finite_dp k).image Prod.snd).subset (by rintro _ ⟨t, rfl⟩; exact hmem_dp t)
    have hinf_sub : (Set.univ : Set (Set.Ioo (0 : ℝ) δ)).Infinite := fun hfinU =>
      (Set.Ioo_infinite hδ_pos) (by
        have h := hfinU.image (Subtype.val : Set.Ioo (0 : ℝ) δ → ℝ)
        rwa [Set.image_univ, Subtype.range_coe_subtype] at h)
    exact (hinf_sub.image hyOf_inj.injOn) (by simpa [Set.image_univ] using hfin)
  · have hcol : (Q.S.whitney l).core y ∈ Set.range (Q.S.outerCollar k).collarMap := by
      have hp : (Q.S.whitney k).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
          Set.range (Q.S.outerCollar k).collarMap :=
        Q.protected_band_subset_collar k ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
      rwa [show (Q.S.whitney k).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = (Q.S.whitney l).core y from hEq] at hp
    exact Set.disjoint_left.mp (Q.foreign_core_clear l k (Ne.symm hkl)) ⟨y, rfl⟩ hcol

end PieceV5BaseFamilies

/-! ## Section 3: Turnkey Frontier #2 `v5_canon` Assembly & Exact 1-Field Diagnostic Bridge -/

section V5Frontier2Assembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **1-Cap-Contraction-Free `v5` Tubed-Caps Package (`SwarmV5TubedCapsPackage`)**:
Identical to `SwarmW09CTubedCapsPackage S3` minus all 16 obstructed asymmetric 1-cap/2-copy
contraction fields (`contraction*` and `finalA_tubing`/`finalB_tubing`), retaining
`capA_whitney_clear` and `capB_whitney_clear` (discharged by BKKPR Prop. 16.1 pp. 231–232
symmetric contraction + ribbon push-off). -/
structure SwarmV5TubedCapsPackage
    (S3 : SwarmW09Stage3Package η_fill P) where
  capA : ∀ k : S3.S.κ,
    SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisA
      ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
  capB : ∀ k : S3.S.κ,
    SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisB
      ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
  capA_int_disj_core : ∀ k,
    Disjoint ((capA k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (S3.pkg.lift k).model.toThickened.coreSurface
  capB_int_disj_core : ∀ k,
    Disjoint ((capB k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (S3.pkg.lift k).model.toThickened.coreSurface
  transverse_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    ((S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing)
  transverse_lf : LocallyFinite fun k =>
    (S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing
  meridianA_raw : ∀ k,
    CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S))
  meridianB_raw : ∀ k,
    CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S))
  meridianA_raw_core_eq : ∀ k, (meridianA_raw k).core = (S3.pkg.lift k).meridianA.core
  meridianB_raw_core_eq : ∀ k, (meridianB_raw k).core = (S3.pkg.lift k).meridianB.core
  meridianA_tubed : ∀ k,
    CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S))
  meridianB_tubed : ∀ k,
    CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S))
  meridianA_dual_tube : ∀ k,
    ∃ (off : ClosedD2) (g : CInfFramedSphere M K), off.1 ≠ 0 ∧
      Set.range g.core =
        Set.range ((S3.S.G' (S3.S.whitneyPair k).secondDisc).parallelPushoff off) ∧
      PreparedFramedPipeReplacement (meridianA_raw k) (meridianA_tubed k) g
  meridianB_dual_tube : ∀ k,
    ∃ (off : ClosedD2) (g : CInfFramedSphere M K), off.1 ≠ 0 ∧
      Set.range g.core =
        Set.range ((S3.S.G' (S3.S.whitneyPair k).firstDisc).parallelPushoff off) ∧
      PreparedFramedPipeReplacement (meridianB_raw k) (meridianB_tubed k) g
  meridianA_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianA_tubed k).framing) (stage3WhitneyObstacle P S3.S.F')
  meridianB_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianB_tubed k).framing) (stage3WhitneyObstacle P S3.S.F')
  capA_outer_eq : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (capA k).disc.framing p = (S3.pkg.lift k).meridianA.framing p
  capB_outer_eq : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (capB k).disc.framing p = (S3.pkg.lift k).meridianB.framing p
  added : S3.S.κ → Bool → Set M
  cap_cases : ∀ k (b : Bool) (p : StandardHandle),
    (if b then (capB k).disc.framing else (capA k).disc.framing) p =
      S3.pkg.rawMeridianFraming k b p ∨
    (if b then (capB k).disc.framing else (capA k).disc.framing) p ∈ added k b
  added_foreign_body : ∀ k l, k ≠ l → ∀ b,
    Disjoint (added k b) (S3.pkg.lift l).model.toThickened.thickening
  added_puncture : ∀ k l b,
    Disjoint (added k b) (Set.range (S3.pkg.lift l).punctureCap.disc.framing)
  added_outer_meridian : ∀ k l b b',
    Disjoint (added k b)
      (S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  capA_whitney_clear : ∀ k,
    Disjoint (Set.range (capA k).disc.framing) (⋃ l, Set.range (S3.S.whitney l).core)
  capB_whitney_clear : ∀ k,
    Disjoint (Set.range (capB k).disc.framing) (⋃ l, Set.range (S3.S.whitney l).core)
  capA_collar_clear : ∀ k l,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (S3.S.outerCollar l).collarMap)
  capB_collar_clear : ∀ k l,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (S3.S.outerCollar l).collarMap)
  cap_transverse : ∀ k l (b b' : Bool) (x y : ClosedD2),
    (k, b, x) ≠ (l, b', y) →
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc)
      (if b' then discCoreMap4D (capB l).disc else discCoreMap4D (capA l).disc) x.1 y.1
  distinct_pair_fill : ∀ k l (b b' : Bool), (k, b) ≠ (l, b') →
    let f : C(ClosedD2, M) := if b then (capB k).disc.core else (capA k).disc.core
    let g : C(ClosedD2, M) := if b' then (capB l).disc.core else (capA l).disc.core
    let fMap : Euc 2 → M := if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc
    let gMap : Euc 2 → M := if b' then discCoreMap4D (capB l).disc else discCoreMap4D (capA l).disc
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  self_pair_fill : ∀ k (b : Bool),
    let f : C(ClosedD2, M) := if b then (capB k).disc.core else (capA k).disc.core
    let fMap : Euc 2 → M := if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))

omit [SecondCountableTopology M] in
private lemma v5_fin_eq_zero_cast {g : ℕ} (hg : g = 1) (i : Fin g) :
    i = (0 : Fin 1).cast hg.symm := by
  ext; simp only [Fin.val_cast, Fin.val_zero]; omega

private def v5CastCapA {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisA i)) : SmoothCap4D (body.basisA i') := h ▸ C

private def v5CastCapB {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisB i)) : SmoothCap4D (body.basisB i') := h ▸ C

private def v5CastDiscA {Obs K' : Set M} {hK : K' ⊆ Obs} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (D : CInfFramedDisc (preparedWeakenBoundary (body.basisA i) hK)) :
    CInfFramedDisc (preparedWeakenBoundary (body.basisA i') hK) := h ▸ D

private def v5CastDiscB {Obs K' : Set M} {hK : K' ⊆ Obs} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (D : CInfFramedDisc (preparedWeakenBoundary (body.basisB i) hK)) :
    CInfFramedDisc (preparedWeakenBoundary (body.basisB i') hK) := h ▸ D

private lemma v5_meridian_hit_eq_zero
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)} {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide) (k : S.κ) (b : Bool)
    {i : ι} {x y : ClosedD2}
    (hHit : (if b then (pkg.lift k).meridianB.core else (pkg.lift k).meridianA.core) x =
      (S.F' i).core y) : x.1 = 0 := by
  by_contra hne
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  cases b
  · have hobs : (pkg.lift k).meridianA.framing p0 ∈ stage3WhitneyObstacle P S.F' :=
      hHit ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, y, rfl⟩)
    rw [show (pkg.lift k).meridianA.framing p0 = (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.framing p0) from by
      rw [pkg.lift_eq_canonical k]; rfl] at hobs
    exact hne ((swarmModelMeridianA_framing_mem_planes_iff p0).mp
      (pkg.CC.clean k _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianA_framing_subset_ball2 ⟨p0, rfl⟩))) hobs))
  · have hobs : (pkg.lift k).meridianB.framing p0 ∈ stage3WhitneyObstacle P S.F' :=
      hHit ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, y, rfl⟩)
    rw [show (pkg.lift k).meridianB.framing p0 = (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.framing p0) from by
      rw [pkg.lift_eq_canonical k]; rfl] at hobs
    exact hne ((swarmModelMeridianB_framing_mem_planes_iff p0).mp
      (pkg.CC.clean k _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p0, rfl⟩))) hobs))

omit [SecondCountableTopology M] in
private lemma v5_finite_self_transverse_cap
    {Obs : Set M} {b : FramedDiskBoundary M Obs} (C : SmoothCap4D b)
    (hTr : ∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite := by
  classical
  have hloc : ∀ x ∈ ClosedD2, ∃ U ∈ 𝓝 x, Set.InjOn (discCoreMap4D C.disc) U := fun x hx => by
    let p0 : StandardHandle := (⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let z0 := handleToEuc4 p0
    let e := chartAt Euc4 (C.disc.extMap z0)
    have hg_cd : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) z0 :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z0 (C.disc.contMDiff_extMap z0))
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ C.disc.extMap) z0).toLinearMap (C.bij_fderiv p0)).toContinuousLinearEquiv
    have hg_strict : HasStrictFDerivAt (e ∘ C.disc.extMap) (L : Euc4 →L[ℝ] Euc4) z0 := by
      have hEqL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ C.disc.extMap) z0 := by ext v; rfl
      rw [hEqL]; exact hg_cd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hg_strict.toOpenPartialHomeomorph (e ∘ C.disc.extMap)
    refine ⟨(fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' ph.source,
      (contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
        (ph.open_source.mem_nhds hg_strict.mem_toOpenPartialHomeomorph_source), fun u₁ hu₁ u₂ hu₂ hEq => ?_⟩
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using
      congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) (ph.injOn hu₁ hu₂ (congrArg e hEq))
  let S_off : Set (Euc 2 × Euc 2) :=
    {p | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧ discCoreMap4D C.disc p.1 = discCoreMap4D C.disc p.2}
  have hS_cpt : IsCompact S_off := by
    have hcl : IsClosed S_off := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro p hp
      by_cases hmem : p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2
      · by_cases hEq : discCoreMap4D C.disc p.1 = discCoreMap4D C.disc p.2
        · have hp12 : p.1 = p.2 := by_contra fun hne => hp ⟨hmem.1, hmem.2, hne, hEq⟩
          obtain ⟨U, hU, hUinj⟩ := hloc p.1 hmem.1
          exact Filter.mem_of_superset (prod_mem_nhds hU (hp12 ▸ hU)) fun q hq hqS =>
            hqS.2.2.1 (hUinj hq.1 hq.2 hqS.2.2.2)
        · exact Filter.mem_of_superset
            ((isClosed_eq ((swarmW03_contMDiff_discCoreMap4D _).continuous.comp continuous_fst)
              ((swarmW03_contMDiff_discCoreMap4D _).continuous.comp continuous_snd)).isOpen_compl.mem_nhds hEq)
            fun q hq hqS => hq hqS.2.2.2
      · exact Filter.mem_of_superset
          (((isClosed_closedBall (x := (0 : Euc 2)) (ε := 1)).prod
            (isClosed_closedBall (x := (0 : Euc 2)) (ε := 1))).isOpen_compl.mem_nhds hmem)
          fun q hq hqS => hq ⟨hqS.1, hqS.2.1⟩
    exact ((isCompact_closedBall (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).of_isClosed_subset
      hcl (fun p hp => ⟨hp.1, hp.2.1⟩)
  have hiso : ∀ p ∈ S_off, ∃ V : Set (Euc 2 × Euc 2), IsOpen V ∧ p ∈ V ∧ (V ∩ S_off).Finite := fun p hp => by
    let e := chartAt Euc4 (discCoreMap4D C.disc p.1)
    have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (discCoreMap4D C.disc p.1)
    have hsrc : discCoreMap4D C.disc p.1 ∈ e.source := mem_chart_source Euc4 _
    have hsm := swarmW03_contMDiff_discCoreMap4D C.disc
    let U1 : Set (Euc 2) := (discCoreMap4D C.disc) ⁻¹' e.source
    have hU1_open : IsOpen U1 := e.open_source.preimage hsm.continuous
    have hp2_U1 : p.2 ∈ U1 := by change discCoreMap4D _ p.2 ∈ e.source; rw [← hp.2.2.2]; exact hsrc
    have hcd : ContDiffOn ℝ 1 (e ∘ discCoreMap4D C.disc) U1 :=
      (contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he_max).comp hsm.contMDiffOn (fun _ hx => hx))).of_le (by simp)
    have htr_p : IsTransverseAt (e ∘ discCoreMap4D C.disc) (e ∘ discCoreMap4D C.disc) p.1 p.2 :=
      (isManifoldTransverseAt_iff_chart (hsm p.1) (hsm p.2) he_max hsrc (hp.2.2.2 ▸ hsrc)).mp
        (hTr ⟨p.1, hp.1⟩ ⟨p.2, hp.2.1⟩ fun h => hp.2.2.1 (congrArg Subtype.val h))
    let F : Euc4 → Euc4 := diffMap (show 2 + 2 = 4 by norm_num) (e ∘ discCoreMap4D C.disc) (e ∘ discCoreMap4D C.disc)
    let zP : Euc4 := prodEucEquiv (show 2 + 2 = 4 by norm_num) (p.1, p.2)
    have hd1 : DifferentiableAt ℝ (e ∘ discCoreMap4D C.disc) (projLeft (show 2 + 2 = 4 by norm_num) zP) := by
      simpa [zP] using (hcd.contDiffAt (hU1_open.mem_nhds hsrc)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (e ∘ discCoreMap4D C.disc) (projRight (show 2 + 2 = 4 by norm_num) zP) := by
      simpa [zP] using (hcd.contDiffAt (hU1_open.mem_nhds hp2_U1)).differentiableAt one_ne_zero
    have hp1_U1 : p.1 ∈ U1 := hsrc
    have hF_cd : ContDiffAt ℝ 1 F zP := by
      have h1 : ContDiffAt ℝ 1 (fun z => (e ∘ discCoreMap4D C.disc)
          (projLeft (show 2 + 2 = 4 by norm_num) z)) zP :=
        (hcd.contDiffAt (hU1_open.mem_nhds (by simpa [zP] using hp1_U1))).comp zP
          (projLeft (show 2 + 2 = 4 by norm_num)).contDiff.contDiffAt
      have h2 : ContDiffAt ℝ 1 (fun z => (e ∘ discCoreMap4D C.disc)
          (projRight (show 2 + 2 = 4 by norm_num) z)) zP :=
        (hcd.contDiffAt (hU1_open.mem_nhds (by simpa [zP] using hp2_U1))).comp zP
          (projRight (show 2 + 2 = 4 by norm_num)).contDiff.contDiffAt
      exact h1.sub h2
    have hdet_ne : LinearMap.det (fderiv ℝ F zP).toLinearMap ≠ 0 := by
      rw [fderiv_diffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) hd1 hd2]
      simpa [zP] using htr_p (congrArg e hp.2.2.2)
    have hsurj : Function.Surjective (fderiv ℝ F zP).toLinearMap :=
      LinearMap.range_eq_top.mp ((det_ne_zero_iff_range_eq_top (fderiv ℝ F zP)).mp hdet_ne)
    let LF : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ F zP).toLinearMap
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩).toContinuousLinearEquiv
    have hF_strict : HasStrictFDerivAt F (LF : Euc4 →L[ℝ] Euc4) zP := by
      have hEqL : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ F zP := by ext v; rfl
      rw [hEqL]; exact hF_cd.hasStrictFDerivAt_fderiv one_ne_zero
    let phF := hF_strict.toOpenPartialHomeomorph F
    refine ⟨(prodEucEquiv (show 2 + 2 = 4 by norm_num)) ⁻¹' phF.source,
      phF.open_source.preimage (prodEucEquiv (show 2 + 2 = 4 by norm_num)).continuous,
      hF_strict.mem_toOpenPartialHomeomorph_source, (Set.finite_singleton p).subset fun q hq => ?_⟩
    have hFq : F (prodEucEquiv (show 2 + 2 = 4 by norm_num) q) = F (prodEucEquiv (show 2 + 2 = 4 by norm_num) p) := by
      change e (discCoreMap4D C.disc q.1) - e (discCoreMap4D C.disc q.2) = e (discCoreMap4D C.disc p.1) - e (discCoreMap4D C.disc p.2)
      rw [hq.2.2.2.2, hp.2.2.2, sub_self, sub_self]
    exact Set.mem_singleton_iff.mpr ((prodEucEquiv (show 2 + 2 = 4 by norm_num)).injective
      (phF.injOn hq.1 hF_strict.mem_toOpenPartialHomeomorph_source hFq))
  choose V hV_open hpV hV_fin using fun (p : S_off) => hiso p.1 p.2
  let Ucov : (Euc 2 × Euc 2) → Set (Euc 2 × Euc 2) := fun p => if hp : p ∈ S_off then V ⟨p, hp⟩ else ∅
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hS_cpt.elim_finite_subcover_image (c := Ucov)
    (fun p hp => by dsimp only [Ucov]; rw [dite_eq_left hp]; exact hV_open ⟨p, hp⟩)
    (fun p hp => mem_iUnion₂.mpr ⟨p, hp, by dsimp only [Ucov]; rw [dite_eq_left hp]; exact hpV ⟨p, hp⟩⟩)
  have hS_fin : S_off.Finite := (ht_fin.biUnion (t := fun p => Ucov p ∩ S_off) fun p hp => by
    dsimp only [Ucov]; rw [dite_eq_left (ht_sub hp)]; exact hV_fin ⟨p, ht_sub hp⟩).subset fun q hq => by
    obtain ⟨p, hpt, hqU⟩ := mem_iUnion₂.mp (ht_cov hq); exact mem_iUnion₂.mpr ⟨p, hpt, hqU, hq⟩
  let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
  have hf : Function.Injective f := fun p q hpq =>
    Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
  refine (hS_fin.preimage hf.injOn).subset fun ⟨x, y⟩ ⟨hne, hEq⟩ =>
    ⟨x.2, y.2, fun hxy => hne (Subtype.ext hxy), by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core]⟩

set_option maxHeartbeats 1600000 in
/-- **Turnkey `v5_canon` Assembly (ZERO 1-cap contraction required)**:
Converts ANY `(S3 : SwarmW09Stage3Package η_fill P)` and `(Caps : SwarmV5TubedCapsPackage S3)`
directly into `{Qv : P1APreparedStage3Output_v5 η_fill P // Qv.Q.S = S3.S ∧ SwarmCliffordModelLiftEq_v5 Qv}`! -/
def swarmV5_assemble_v5_canon
    (S3 : SwarmW09Stage3Package η_fill P)
    (Caps : SwarmV5TubedCapsPackage S3) :
    {Qv : P1APreparedStage3Output_v5 η_fill P // Qv.Q.S = S3.S ∧ SwarmCliffordModelLiftEq_v5 Qv} := by
  classical
  let surf (k : S3.S.κ) : EmbeddedCappedSurface4D (S3.pkg.lift k).b_Sigma := {
    body := (S3.pkg.lift k).model.toThickened
    capA := fun i => (v5CastCapA (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capA k)).disc
    capB := fun i => (v5CastCapB (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capB k)).disc
    capA_int_disjoint_core := fun i => by
      have h : (v5CastCapA (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capA k)).disc.core =
          (Caps.capA k).disc.core := by
        generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = heq; cases heq; rfl
      rw [h]; exact Caps.capA_int_disj_core k
    capB_int_disjoint_core := fun i => by
      have h : (v5CastCapB (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capB k)).disc.core =
          (Caps.capB k).disc.core := by
        generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = heq; cases heq; rfl
      rw [h]; exact Caps.capB_int_disj_core k }
  have hSurf_carrier (k : S3.S.κ) :
      (surf k).carrier =
        (S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (Caps.capA k).disc.framing ∪ Set.range (Caps.capB k).disc.framing := by
    unfold EmbeddedCappedSurface4D.carrier
    have hA : (⋃ i : Fin (S3.pkg.lift k).model.toThickened.genus, Set.range ((surf k).capA i).framing) =
        Set.range (Caps.capA k).disc.framing := by
      ext y; simp only [mem_iUnion]; constructor
      · rintro ⟨i, hy⟩; change y ∈ Set.range (v5CastCapA _ (Caps.capA k)).disc.framing at hy
        generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = heq at hy; cases heq; exact hy
      · intro hy; exact ⟨(0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm, by
          change y ∈ Set.range (v5CastCapA rfl (Caps.capA k)).disc.framing; exact hy⟩
    have hB : (⋃ i : Fin (S3.pkg.lift k).model.toThickened.genus, Set.range ((surf k).capB i).framing) =
        Set.range (Caps.capB k).disc.framing := by
      ext y; simp only [mem_iUnion]; constructor
      · rintro ⟨i, hy⟩; change y ∈ Set.range (v5CastCapB _ (Caps.capB k)).disc.framing at hy
        generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = heq at hy; cases heq; exact hy
      · intro hy; exact ⟨(0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm, by
          change y ∈ Set.range (v5CastCapB rfl (Caps.capB k)).disc.framing; exact hy⟩
    change (S3.pkg.lift k).model.toThickened.thickening ∪
      (⋃ i, Set.range ((surf k).capA i).framing) ∪ (⋃ i, Set.range ((surf k).capB i).framing) = _
    rw [hA, hB]
  let idxBool {k : S3.S.κ} : PreparedCapIndex (surf k) → Bool
    | Sum.inl _ => false
    | Sum.inr _ => true
  have hIdxBool_inj : ∀ {k : S3.S.κ} {j₁ j₂ : PreparedCapIndex (surf k)}, idxBool j₁ = idxBool j₂ → j₁ = j₂ := by
    intro k j₁ j₂ h; rcases j₁ with i₁ | i₁ <;> rcases j₂ with i₂ | i₂
    · exact congrArg Sum.inl ((v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₁).trans
        (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₂).symm)
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · exact congrArg Sum.inr ((v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₁).trans
        (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₂).symm)
  let capFramingBool (k : S3.S.κ) : Bool → C(StandardHandle, M)
    | false => (Caps.capA k).disc.framing
    | true => (Caps.capB k).disc.framing
  have hCapFraming_eq_bool (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      preparedCapFraming (surf k) j = capFramingBool k (idxBool j) := by
    rcases j with i | i <;> dsimp only [preparedCapFraming, surf, idxBool, capFramingBool]
    · generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = heq; cases heq; rfl
    · generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = heq; cases heq; rfl
  have hCapCore_eq_if (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      preparedCapCore (surf k) j = (if idxBool j then (Caps.capB k).disc.core else (Caps.capA k).disc.core) := by
    ext x
    have hF := congrArg (fun f : C(StandardHandle, M) => f (x, ⟨0, mem_closedBall_self zero_le_one⟩))
      (hCapFraming_eq_bool k j)
    rcases j with i | i <;> exact hF
  obtain ⟨hPuncCollar, hPuncForeign, hCapForeignBody, hCapPunc, hBodyForW, hBodyOwnW, hCapBCollar, hCapCentral⟩ :=
    swarmW09_clearances_and_central_of_cliffordPackage S3.pkg capFramingBool Caps.added
      (fun k b p hp => by cases b; exact Caps.capA_outer_eq k p hp; exact Caps.capB_outer_eq k p hp)
      (fun k b p => by cases b; exact Caps.cap_cases k false p; exact Caps.cap_cases k true p)
      Caps.added_foreign_body Caps.added_puncture Caps.added_outer_meridian
  let capSmooth (k : S3.S.κ) (j : PreparedCapIndex (surf k)) : SmoothCap4D (preparedCapBoundary (surf k) j) :=
    match j with
    | Sum.inl i => v5CastCapA (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capA k)
    | Sum.inr i => v5CastCapB (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capB k)
  have hCapSmooth_eq (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      (capSmooth k j).disc.framing = preparedCapFraming (surf k) j := by cases j <;> rfl
  have hCapSmooth_discCoreMap (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      discCoreMap4D (capSmooth k j).disc =
        (if idxBool j then discCoreMap4D (Caps.capB k).disc else discCoreMap4D (Caps.capA k).disc) := by
    ext u; rcases j with i | i <;> dsimp only [capSmooth, idxBool]
    · generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = heq; cases heq; rfl
    · generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = heq; cases heq; rfl
  have hCapTrans : ∀ k l (j : PreparedCapIndex (surf k)) (j' : PreparedCapIndex (surf l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : S3.S.κ, PreparedCapIndex (surf k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc) (discCoreMap4D (capSmooth l j').disc) x.1 y.1 := by
    intro k l j j' x y hne
    rw [hCapSmooth_discCoreMap k j, hCapSmooth_discCoreMap l j']
    refine Caps.cap_transverse k l (idxBool j) (idxBool j') x y fun h => hne ?_
    have hkl : k = l := congrArg Prod.fst h; subst hkl
    have hbb : idxBool j = idxBool j' := congrArg (fun t => t.2.1) h
    have hxy : x = y := congrArg (fun t => t.2.2) h
    rw [hIdxBool_inj hbb, hxy]
  have hCapCore_sub_carr (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      Set.range (preparedCapCore (surf k) j) ⊆ (surf k).carrier := by
    rcases j with i | i
    · exact ((surf k).capA i).range_core_subset.trans
        ((subset_iUnion (fun a => Set.range ((surf k).capA a).framing) i).trans (subset_union_right.trans subset_union_left))
    · exact ((surf k).capB i).range_core_subset.trans
        ((subset_iUnion (fun a => Set.range ((surf k).capB a).framing) i).trans subset_union_right)
  have hSurf_small (k : S3.S.κ) : HasControlDiameter r (stage4PieceRadius_A3 η_fill) (surf k).carrier := by
    rw [hSurf_carrier k]; exact Caps.transverse_small k
  have hSurf_lf : LocallyFinite (fun k => (surf k).carrier) := by
    rw [show (fun k => (surf k).carrier) = fun k =>
      (S3.pkg.lift k).model.toThickened.thickening ∪ Set.range (Caps.capA k).disc.framing ∪ Set.range (Caps.capB k).disc.framing
      from funext hSurf_carrier]
    exact Caps.transverse_lf
  have hSurf_full_collar (k l : S3.S.κ) :
      Disjoint (surf k).carrier (Set.range (S3.S.outerCollar l).collarMap) := by
    rw [hSurf_carrier k]
    exact ((S3.pkg.body_collar_clear k l).union_left (Caps.capA_collar_clear k l)).union_left (Caps.capB_collar_clear k l)
  have hFin_distinct : ∀ k l (j : PreparedCapIndex (surf k)) (j' : PreparedCapIndex (surf l)),
      (⟨k, j⟩ : Σ k : S3.S.κ, PreparedCapIndex (surf k)) ≠ ⟨l, j'⟩ →
      {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2}.Finite := fun k l j j' hne => by
    have hfin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
        discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth l j').disc p.2}.Finite :=
      finite_manifold_transverse_intersections (by norm_num)
        (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
        (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
        (fun x hx y hy => hCapTrans k l j j' ⟨x, hx⟩ ⟨y, hy⟩ fun h => hne (congrArg
          (fun z : Σ m : S3.S.κ, PreparedCapIndex (surf m) × ClosedD2 =>
            (⟨z.1, z.2.1⟩ : Σ m : S3.S.κ, PreparedCapIndex (surf m))) h))
    let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
    have hf : Function.Injective f := fun p q hpq =>
      Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
    refine (hfin.preimage hf.injOn).subset fun ⟨x, y⟩ hEq => ⟨x.2, y.2, ?_⟩
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    have h1 : (capSmooth k j).disc.core x = preparedCapCore (surf k) j x := by cases j <;> rfl
    have h2 : (capSmooth l j').disc.core y = preparedCapCore (surf l) j' y := by cases j' <;> rfl
    rw [h1, h2]; exact hEq
  have hFin_self : ∀ k (j : PreparedCapIndex (surf k)),
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2}.Finite := fun k j => by
    have h1 : (capSmooth k j).disc.core = preparedCapCore (surf k) j := by ext x; cases j <;> rfl
    rw [← h1]
    exact v5_finite_self_transverse_cap (capSmooth k j) fun x y hxy =>
      hCapTrans k k j j x y fun h => hxy (congrArg (fun z : Σ m : S3.S.κ, PreparedCapIndex (surf m) × ClosedD2 => z.2.2) h)
  have hDistinctPair_raw : ∀ k l (j : PreparedCapIndex (surf k)) (j' : PreparedCapIndex (surf l)),
      (⟨k, j⟩ : Σ k : S3.S.κ, PreparedCapIndex (surf k)) ≠ ⟨l, j'⟩ →
      ∃ inv : {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2} →
          {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2},
          ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (surf k) j) (preparedCapCore (surf l) j')
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D)) := by
    intro k l j j' hne
    have hneB : (k, idxBool j) ≠ (l, idxBool j') := fun h => hne (by
      have hkl : k = l := congrArg Prod.fst h; subst hkl
      exact congrArg (Sigma.mk k) (hIdxBool_inj (congrArg Prod.snd h)))
    have hRes := Caps.distinct_pair_fill k l (idxBool j) (idxBool j') hneB
    rw [hCapSmooth_discCoreMap k j, hCapSmooth_discCoreMap l j']
    have hC1 := hCapCore_eq_if k j; have hC2 := hCapCore_eq_if l j'
    revert hC2 hC1; generalize preparedCapCore (surf k) j = f'; generalize preparedCapCore (surf l) j' = g'
    rintro rfl rfl; exact hRes
  have hSelfPair_raw : ∀ k (j : PreparedCapIndex (surf k)),
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2} →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1))) ∧
        (∀ p, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (surf k) j) (preparedCapCore (surf k) j)
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D)) := by
    intro k j
    have hRes := Caps.self_pair_fill k (idxBool j)
    rw [hCapSmooth_discCoreMap k j]
    have hC1 := hCapCore_eq_if k j; revert hC1; generalize preparedCapCore (surf k) j = f'
    rintro rfl; exact hRes
  let Q : P1APreparedStage3Output_piece_v5 η_fill P := {
    S := S3.S
    pushTubes := S3.pushTubes
    charts := S3.charts
    excision := S3.excision
    q := S3.pkg.q
    q_core := S3.pkg.q_core
    q_clean := S3.pkg.q_clean
    collarDomain := S3.collarDomain
    collarExt := S3.collarExt
    collarDomain_open := S3.collarDomain_open
    collarDomain_contains := S3.collarDomain_contains
    collarExt_smooth := S3.collarExt_smooth
    collarExt_regular := S3.collarExt_regular
    collarExt_eq := S3.collarExt_eq
    inner_match := S3.inner_match
    cornerSide := S3.cornerSide
    cornerChart := S3.pkg.CC.chart
    clifford := S3.pkg.clifford
    clifford_torus := S3.pkg.clifford_torus
    clifford_capA := S3.pkg.clifford_capA
    clifford_capB := S3.pkg.clifford_capB
    b_Sigma := fun k => (S3.pkg.lift k).b_Sigma
    transverseSurface := surf
    genus_one := fun k => (S3.pkg.lift k).genus_one
    torusPuncture := fun k => (S3.pkg.lift k).punctureCap.disc
    puncture_core_embedding := fun k => (S3.pkg.lift k).puncture_core_embedding
    puncture_core_in_torus := fun k => by rw [S3.pkg.clifford_torus k]; exact (S3.pkg.lift k).puncture_core_in_torus
    body_eq := fun k => by rw [S3.pkg.clifford_torus k]; exact (S3.pkg.lift k).body_eq
    puncture_avoids_whitney := S3.pkg.puncture_avoids_whitney
    puncture_avoids_basis := fun k j => by
      rcases j with i | i
      · change Disjoint _ (Set.range ((S3.pkg.lift k).model.toThickened.basisA i).map)
        rw [v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i]; exact (S3.pkg.lift k).puncture_avoids_basisA
      · change Disjoint _ (Set.range ((S3.pkg.lift k).model.toThickened.basisB i).map)
        rw [v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i]; exact (S3.pkg.lift k).puncture_avoids_basisB
    body_chart := fun k => by rw [S3.pkg.clifford_tubNhd k]; exact (S3.pkg.lift k).body_in_tubNhd
    puncture_chart := fun k => by rw [S3.pkg.clifford_tubNhd k]; exact (S3.pkg.lift k).puncture_in_tubNhd
    transverse_small := hSurf_small
    transverse_lf := hSurf_lf
    body_pw := S3.pkg.body_pw
    body_hit := S3.pkg.body_hit
    body_off_diag := S3.pkg.body_off_diag
    body_transverse := S3.pkg.body_transverse
    meridian := fun k j =>
      match j with
      | Sum.inl i => v5CastDiscA (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.meridianA_raw k)
      | Sum.inr i => v5CastDiscB (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.meridianB_raw k)
    meridian_radius := fun _ j => Sum.elim (fun _ => swarmMeridianRadiusA) (fun _ => swarmMeridianRadiusB) j
    meridian_normal := fun _ j => Sum.elim (fun _ => swarmMeridianNormalA) (fun _ => swarmMeridianNormalB) j
    meridian_radius_near := fun _ j => by cases j; exact swarmMeridianRadiusA_near; exact swarmMeridianRadiusB_near
    meridian_normal_near := fun _ j => by cases j; exact swarmMeridianNormalA_near; exact swarmMeridianNormalB_near
    meridian_core_eq := fun k j => by
      rcases j with i | i <;> dsimp only [preparedCapBoundary, Sum.elim]
      · generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0; cases h0
        change Set.range (Caps.meridianA_raw k).core = _; rw [Caps.meridianA_raw_core_eq k]; exact (S3.pkg.lift k).meridianA_core_eq
      · generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0; cases h0
        change Set.range (Caps.meridianB_raw k).core = _; rw [Caps.meridianB_raw_core_eq k]; exact (S3.pkg.lift k).meridianB_core_eq
    meridian_unique_sheet_hit := fun k j => by
      rcases j with i | i <;> dsimp only
      · generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0; cases h0
        obtain ⟨x, y, hhit, htr, huniq⟩ := S3.pkg.meridianA_unique_hit k
        have hx_open : x.1 ∈ OpenD2 := by rw [v5_meridian_hit_eq_zero S3.pkg k false hhit, OpenD2, mem_ball_zero_iff, norm_zero]; norm_num
        exact ⟨x, y, by change (Caps.meridianA_raw k).core x = _; rw [Caps.meridianA_raw_core_eq k]; exact hhit,
          swarmW09C_disc_transverse_of_core_eq (Caps.meridianA_raw k) _ (Caps.meridianA_raw_core_eq k) hx_open htr,
          fun l u v huv => huniq l u v (by change (Caps.meridianA_raw k).core u = _ at huv; rwa [Caps.meridianA_raw_core_eq k] at huv)⟩
      · generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0; cases h0
        obtain ⟨x, y, hhit, htr, huniq⟩ := S3.pkg.meridianB_unique_hit k
        have hx_open : x.1 ∈ OpenD2 := by rw [v5_meridian_hit_eq_zero S3.pkg k true hhit, OpenD2, mem_ball_zero_iff, norm_zero]; norm_num
        exact ⟨x, y, by change (Caps.meridianB_raw k).core x = _; rw [Caps.meridianB_raw_core_eq k]; exact hhit,
          swarmW09C_disc_transverse_of_core_eq (Caps.meridianB_raw k) _ (Caps.meridianB_raw_core_eq k) hx_open htr,
          fun l u v huv => huniq l u v (by change (Caps.meridianB_raw k).core u = _ at huv; rwa [Caps.meridianB_raw_core_eq k] at huv)⟩
    meridian_tubed := fun k j =>
      match j with
      | Sum.inl i => v5CastDiscA (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.meridianA_tubed k)
      | Sum.inr i => v5CastDiscB (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.meridianB_tubed k)
    meridian_dual_tube := fun k j => by
      rcases j with i | i
      · obtain ⟨off, g, hoff, hrng, hprep⟩ := Caps.meridianA_dual_tube k
        exact ⟨off, g, hoff, hrng, by generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0; cases h0; exact hprep⟩
      · obtain ⟨off, g, hoff, hrng, hprep⟩ := Caps.meridianB_dual_tube k
        exact ⟨off, g, hoff, hrng, by generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0; cases h0; exact hprep⟩
    meridian_tubed_clear := fun k j => by
      rcases j with i | i <;> dsimp only
      · generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0; cases h0; exact Caps.meridianA_tubed_clear k
      · generalize (v5_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0; cases h0; exact Caps.meridianB_tubed_clear k
    final_cap_whitney_clear := fun k j => by
      rcases j with i | i
      · rw [hCapFraming_eq_bool]; exact Caps.capA_whitney_clear k
      · rw [hCapFraming_eq_bool]; exact Caps.capB_whitney_clear k
    transverse_outer_clear := fun k => Set.disjoint_iUnion_right.mpr fun l =>
      (hSurf_full_collar k l).mono_right (Set.image_subset_range _ _)
    caps_alg_trivial_distinct := fun k l j j' hne => by
      obtain ⟨inv, hinv, hnofix, hopp, _⟩ := hDistinctPair_raw k l j j' hne
      exact ⟨{
        points := {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2}
        finite := hFin_distinct k l j j' hne
        eq_coincidence := rfl
        sign := fun p => decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc) (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1)
        pairInvolution := inv
        involutive := hinv
        no_fixed := hnofix
        opposite_sign := hopp
        controlled_whitney := fun p => ⟨swarmW08_controlledWhitneyPairing_of_cap (preparedCapCore (surf k) j)
          ((surf k).disjoint_K.mono_left (hCapCore_sub_carr k j)) ((hSurf_small k).mono (hCapCore_sub_carr k j))
          p.1.1 (inv p).1.1⟩ }⟩
    caps_self_trivial := fun k j => by
      obtain ⟨inv, hinv, hnofix, hopp, _⟩ := hSelfPair_raw k j
      exact ⟨{
        points := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2}
        eq_offdiag_coincidence := rfl
        finite := hFin_self k j
        sign := fun p => decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc) (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1)
        pairInvolution := inv
        involutive := hinv
        no_fixed := hnofix
        opposite_sign := hopp
        controlled_whitney := fun p => ⟨swarmW08_controlledWhitneyPairing_of_cap (preparedCapCore (surf k) j)
          ((surf k).disjoint_K.mono_left (hCapCore_sub_carr k j)) ((hSurf_small k).mono (hCapCore_sub_carr k j))
          p.1.1 (inv p).1.1⟩ }⟩
    central_core_clear := S3.central_core_clear
    foreign_core_clear := S3.foreign_core_clear
    bandStart := S3.bandStart
    bandStart_pos := S3.bandStart_pos
    bandStart_lt_half := S3.bandStart_lt_half
    band_regular_injective := S3.band_regular_injective
    band_own_clear := S3.band_own_clear
    band_foreign_clear := S3.band_foreign_clear
    private_hit_room := S3.private_hit_room
    transverse_model := fun k => (S3.pkg.lift k).model
    transverse_model_eq := fun _ => rfl
    transverse_cap_smooth := fun k j => ⟨capSmooth k j, hCapSmooth_eq k j⟩
    transverse_full_collar_clear := hSurf_full_collar }
  have hQ_bodyObs : Q.bodyObstacle_v4 = S3.pkg.bodyObstacle_v4 := rfl
  let W (k : S3.S.κ) :=
    swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
      (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
      (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (S3.pkg.CC.clean k))
      (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (S3.pkg.CC.clean k))
  have hW_eq (k : S3.S.κ) : W k = S3.pkg.lift k := by rw [S3.pkg.lift_eq_canonical k]; rfl
  let Qv : P1APreparedStage3Output_v5 η_fill P := {
    Q := Q
    torusPuncture_cap := fun k => (S3.pkg.lift k).punctureCap
    torusPuncture_cap_eq := fun _ => rfl
    torusPuncture_inj := fun k => (S3.pkg.lift k).puncture_inj
    torusPuncture_open_disj_body := fun k => (S3.pkg.lift k).puncture_open_disj_body
    torusPuncture_seam_smooth := fun k => ⟨1 / 2, by norm_num, by norm_num, (S3.pkg.lift k).puncture_seam_smooth⟩
    torusPuncture_collar_clear := hPuncCollar
    torusPuncture_foreign_clear := hPuncForeign
    cap_foreign_body_clear := fun k l hkl j => by rw [hCapFraming_eq_bool]; exact hCapForeignBody k l hkl (idxBool j)
    cap_puncture_clear := fun k l j => by rw [hCapFraming_eq_bool]; exact hCapPunc k l (idxBool j)
    crossGeneric_v4 := ⟨S3.whitney_transverse, S3.whitney_no_triple⟩
    badCentral := Q.swarmV5_badCentral
    body_foreign_whitney_clear := hBodyForW
    body_own_whitney_model := hBodyOwnW
    clifford_model := W
    clifford_model_bSigma_map := fun k p => by rw [hW_eq k]
    clifford_model_thickening_eq := fun k => by rw [hW_eq k]
    clifford_model_puncture_eq := fun k => by rw [hW_eq k]
    clifford_model_basisA_map := fun k p => by rw [hW_eq k]; rfl
    clifford_model_basisB_map := fun k p => by rw [hW_eq k]; rfl
    capB_matches_model_collar := fun k p hp => by
      have h1 : preparedCapFraming (Q.transverseSurface k)
          (Sum.inr ((0 : Fin 1).cast (Q.genus_one k).symm)) p = capFramingBool k true p :=
        congrArg (fun f : C(StandardHandle, M) => f p) (hCapFraming_eq_bool k _)
      rw [h1]; exact hCapBCollar k p hp
    capSmooth := capSmooth
    capSmooth_eq := hCapSmooth_eq
    cap_transverse := hCapTrans
    cap_inter_central := fun k l j j' x y hne hHit => by
      have hneB : (k, idxBool j, x) ≠ (l, idxBool j', y) := fun h => hne (by
        have hkl : k = l := congrArg Prod.fst h; subst hkl
        have hbb : idxBool j = idxBool j' := congrArg (fun t => t.2.1) h
        have hxy : x = y := congrArg (fun t => t.2.2) h
        rw [hIdxBool_inj hbb, hxy])
      have hHit' : capFramingBool k (idxBool j) (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
          capFramingBool l (idxBool j') (y, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        have h1 : (capSmooth k j).disc.core x = capFramingBool k (idxBool j) (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          change (capSmooth k j).disc.framing _ = _; rw [hCapSmooth_eq k j, hCapFraming_eq_bool k j]
        have h2 : (capSmooth l j').disc.core y = capFramingBool l (idxBool j') (y, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          change (capSmooth l j').disc.framing _ = _; rw [hCapSmooth_eq l j', hCapFraming_eq_bool l j']
        rw [← h1, ← h2]; exact hHit
      exact hCapCentral k l (idxBool j) (idxBool j') x y hneB hHit'
    caps_alg_trivial_distinct_signed := fun k l j j' hne => by
      obtain ⟨inv, hinv, hnofix, hopp, hfill⟩ := hDistinctPair_raw k l j j' hne
      let T : SignedDeltaAlgebraicallyTrivial r (stage4PieceRadius_A3 η_fill) (stage3WhitneyObstacle P Q.S.F')
          (preparedCapCore (surf k) j) (preparedCapCore (surf l) j') := {
        points := {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2}
        finite := hFin_distinct k l j j' hne
        eq_coincidence := rfl
        sign := fun p => decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc) (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1)
        pairInvolution := inv
        involutive := hinv
        no_fixed := hnofix
        opposite_sign := hopp
        controlled_whitney := fun p => ⟨swarmW08_controlledWhitneyPairing_of_cap (preparedCapCore (surf k) j)
          ((surf k).disjoint_K.mono_left (hCapCore_sub_carr k j)) ((hSurf_small k).mono (hCapCore_sub_carr k j))
          p.1.1 (inv p).1.1⟩ }
      refine ⟨T, fun p => ?_, fun p => by rw [hQ_bodyObs]; exact hfill p⟩
      have hEq : discCoreMap4D (capSmooth k j).disc p.1.1.1 = discCoreMap4D (capSmooth l j').disc p.1.2.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
        have h1 : (capSmooth k j).disc.core p.1.1 = preparedCapCore (surf k) j p.1.1 := by cases j <;> rfl
        have h2 : (capSmooth l j').disc.core p.1.2 = preparedCapCore (surf l) j' p.1.2 := by cases j' <;> rfl
        rw [h1, h2]; exact p.2
      exact swarmW08_boolSign_eq_manifoldTransverseSign4D P.orient hEq
        (hCapTrans k l j j' p.1.1 p.1.2 fun h => hne (congrArg
          (fun z : Σ m : S3.S.κ, PreparedCapIndex (surf m) × ClosedD2 =>
            (⟨z.1, z.2.1⟩ : Σ m : S3.S.κ, PreparedCapIndex (surf m))) h))
    caps_self_trivial_signed := fun k j => by
      obtain ⟨inv, hinv, hnofix, hopp, hfill⟩ := hSelfPair_raw k j
      let T : SignedDiscSelfIntersectionTrivial4D r (stage4PieceRadius_A3 η_fill) (stage3WhitneyObstacle P Q.S.F')
          (preparedCapCore (surf k) j) := {
        points := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2}
        eq_offdiag_coincidence := rfl
        finite := hFin_self k j
        sign := fun p => decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc) (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1)
        pairInvolution := inv
        involutive := hinv
        no_fixed := hnofix
        opposite_sign := hopp
        controlled_whitney := fun p => ⟨swarmW08_controlledWhitneyPairing_of_cap (preparedCapCore (surf k) j)
          ((surf k).disjoint_K.mono_left (hCapCore_sub_carr k j)) ((hSurf_small k).mono (hCapCore_sub_carr k j))
          p.1.1 (inv p).1.1⟩ }
      refine ⟨T, fun p => ?_, fun p => by rw [hQ_bodyObs]; exact hfill p⟩
      have hEq : discCoreMap4D (capSmooth k j).disc p.1.1.1 = discCoreMap4D (capSmooth k j).disc p.1.2.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
        have h1 : (capSmooth k j).disc.core = preparedCapCore (surf k) j := by ext x; cases j <;> rfl
        rw [h1]; exact p.2.2
      exact swarmW08_boolSign_eq_manifoldTransverseSign4D P.orient hEq
        (hCapTrans k k j j p.1.1 p.1.2 fun h => p.2.1
          (congrArg (fun z : Σ m : S3.S.κ, PreparedCapIndex (surf m) × ClosedD2 => z.2.2) h)) }
  exact ⟨Qv, rfl, swarmLiftCliffordModel_satisfies_liftEq_v5 Qv
    (fun k => swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (S3.pkg.CC.clean k))
    (fun k => swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (S3.pkg.CC.clean k))
    (fun _ => rfl)⟩

/-- **Turnkey `P1AWhitneyCompletionHyp_v5_canon` Reduction via `SwarmV5TubedCapsPackage`**
(ready for BKKPR Prop. 16.1 pp. 231–232 symmetric contraction + ribbon push-off). -/
theorem swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
    (hProduce :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
        (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
        ∃ (S3 : SwarmW09Stage3Package η_fill P),
          (∀ i, (S3.S.F' i).core = (A.F i).core) ∧
          (∀ i, (S3.S.G' i).core = (A.G i).core) ∧
          Nonempty (SwarmV5TubedCapsPackage S3)) :
    P1AWhitneyCompletionHyp_v5_canon := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨S3, hF, hG, ⟨Caps⟩⟩ := hProduce η_fill P A
  let res := swarmV5_assemble_v5_canon S3 Caps
  refine ⟨res.1, ?_, ?_, ⟨res.2.2⟩⟩
  · intro i; have hS := res.2.1; cases hS; exact hF i
  · intro i; have hS := res.2.1; cases hS; exact hG i

private def v5LiftTubedCap
    {Obs : Set M} {hKObs : K ⊆ Obs} {b : FramedDiskBoundary M Obs}
    (D : CInfFramedDisc (preparedWeakenBoundary b hKObs))
    (hclear : Disjoint (Set.range D.framing) Obs)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hopen : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range b.map)) :
    SmoothCap4D b where
  disc := swarmW04CReobstacle D b (fun _ => rfl) hclear
  bij_fderiv := hbij
  open_disj_bdy := hopen

/-- **Exact 1-Field Diagnostic Seal from `#41 v3`'s Unconditional `SwarmW12PreparedStage3Output_v5`**:
Proves **by Lean compilation** that `final_cap_whitney_clear` (`hCapA_W`, `hCapB_W`) is the
**single, literal, only** field separating `#41 v3`'s `SwarmW12PreparedStage3Output_v5`
(`Final4D.lean`) from a complete `P1APreparedStage3Output_v5` + `SwarmCliffordModelLiftEq_v5`
(with ZERO 1-cap contraction fields needed!). -/
theorem swarmV5_canon_of_w12_and_finalCapWhitneyClear
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (Q5 : SwarmW12PreparedStage3Output_v5 η_fill P A)
    (hCapA_W : ∀ k : Q5.B.S3.S.κ,
      Disjoint (Set.range (Q5.U.meridianA_tubed k).framing)
        (⋃ l, Set.range (Q5.B.S3.S.whitney l).core))
    (hCapB_W : ∀ k : Q5.B.S3.S.κ,
      Disjoint (Set.range (Q5.U.meridianB_tubed k).framing)
        (⋃ l, Set.range (Q5.B.S3.S.whitney l).core)) :
    ∃ Qv : P1APreparedStage3Output_v5 η_fill P,
      (∀ i, (Qv.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Qv.Q.S.G' i).core = (A.G i).core) ∧
      Nonempty (SwarmCliffordModelLiftEq_v5 Qv) := by
  let B := Q5.B
  let U := Q5.U
  let pkg := B.S3.pkg
  have hopenA : ∀ k : B.S3.S.κ,
      Disjoint ((U.meridianA_tubed k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Set.range ((pkg.lift k).model.toThickened.basisA
          ((0 : Fin 1).cast (pkg.lift k).genus_one.symm)).map) := fun k => by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ ⟨q, hq⟩
    have hq_norm : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_open
    have hq_mer : (pkg.lift k).meridianA.framing q.1 = (U.meridianA_tubed k).framing p :=
      ((pkg.lift k).meridianA.agrees_boundary q).trans hq
    rcases U.cap_cases k false p with hraw | hadd
    · have hpq : p = q.1 := pkg.meridianA_framing_injective k (hraw.symm.trans hq_mer.symm)
      rw [hpq] at hp_lt; linarith
    · exact Set.disjoint_left.mp (U.added_outer_meridian k k false false) hadd
        ⟨q.1, show (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ by linarith, hq_mer⟩
  have hopenB : ∀ k : B.S3.S.κ,
      Disjoint ((U.meridianB_tubed k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Set.range ((pkg.lift k).model.toThickened.basisB
          ((0 : Fin 1).cast (pkg.lift k).genus_one.symm)).map) := fun k => by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ ⟨q, hq⟩
    have hq_norm : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_open
    have hq_mer : (pkg.lift k).meridianB.framing q.1 = (U.meridianB_tubed k).framing p :=
      ((pkg.lift k).meridianB.agrees_boundary q).trans hq
    rcases U.cap_cases k true p with hraw | hadd
    · have hpq : p = q.1 := pkg.meridianB_framing_injective k (hraw.symm.trans hq_mer.symm)
      rw [hpq] at hp_lt; linarith
    · exact Set.disjoint_left.mp (U.added_outer_meridian k k true true) hadd
        ⟨q.1, show (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ by linarith, hq_mer⟩
  let Caps : SwarmV5TubedCapsPackage B.S3 := {
    capA := fun k => v5LiftTubedCap (U.meridianA_tubed k) (U.meridianA_tubed_clear k) (U.meridianA_tubed_bij k) (hopenA k)
    capB := fun k => v5LiftTubedCap (U.meridianB_tubed k) (U.meridianB_tubed_clear k) (U.meridianB_tubed_bij k) (hopenB k)
    capA_int_disj_core := U.meridianA_tubed_int_disj_core
    capB_int_disj_core := U.meridianB_tubed_int_disj_core
    transverse_small := U.transverse_small
    transverse_lf := U.transverse_lf
    meridianA_raw := U.meridianA_raw
    meridianB_raw := U.meridianB_raw
    meridianA_raw_core_eq := U.meridianA_raw_core_eq
    meridianB_raw_core_eq := U.meridianB_raw_core_eq
    meridianA_tubed := U.meridianA_tubed
    meridianB_tubed := U.meridianB_tubed
    meridianA_dual_tube := fun k => ⟨U.offA k, U.gA k, U.offA_ne k, U.gA_core_rng k, U.meridianA_dual_prep k⟩
    meridianB_dual_tube := fun k => ⟨U.offB k, U.gB k, U.offB_ne k, U.gB_core_rng k, U.meridianB_dual_prep k⟩
    meridianA_tubed_clear := U.meridianA_tubed_clear
    meridianB_tubed_clear := U.meridianB_tubed_clear
    capA_outer_eq := U.meridianA_tubed_outer_eq
    capB_outer_eq := U.meridianB_tubed_outer_eq
    added := U.added
    cap_cases := U.cap_cases
    added_foreign_body := U.added_foreign_body
    added_puncture := U.added_puncture
    added_outer_meridian := U.added_outer_meridian
    capA_whitney_clear := hCapA_W
    capB_whitney_clear := hCapB_W
    capA_collar_clear := U.meridianA_tubed_collar_clear
    capB_collar_clear := U.meridianB_tubed_collar_clear
    cap_transverse := U.cap_transverse
    distinct_pair_fill := U.distinct_pair_fill
    self_pair_fill := U.self_pair_fill }
  let res := swarmV5_assemble_v5_canon B.S3 Caps
  exact ⟨res.1, fun i => by rw [res.2.1]; exact B.hcoreF i, fun i => by rw [res.2.1, B.hG_eq], ⟨res.2.2⟩⟩

end V5Frontier2Assembly

#print axioms P1AWhitneyCompletionHyp_v5_canon
#print axioms P1AStage4TorusAttachments_v5_canon
#print axioms stage4_v3_of_v5_torus_canon
#print axioms p1a_reduction_v3_of_v5_canon
#print axioms p1aWhitneyCompletionHyp_v5_canon_of_v4_canon
#print axioms swarmV5_assemble_v5_canon
#print axioms swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
#print axioms swarmV5_canon_of_w12_and_finalCapWhitneyClear

end Poincare4DModern.Core
