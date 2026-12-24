import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1Reduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_DualPre_03B_CloseSub1A4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_01_Pi1AndSmoothCap4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_01B_CoreAvoidStep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Merged `Sub1(B+C)` 2nd-Level Reduction & Collar-Shrunk Prep
(`OAI_SwarmP1BDirect_Step3_FPlus_02_Sub1BCReduction4D`)

## Mathematical Seam Finding on Standalone `P1BStep3Sub1C_BuildMinusStage6Charts`
Standalone `P1BStep3Sub1C_BuildMinusStage6Charts` in `Step3_Sub1Reduction4D.lean` quantifies
universally over **arbitrary** `HP : P1BStep3Half1PlusCaps S0`, which only requires `HP.F7_pos`
to avoid `S0.K_keep` (excluding `(-)`-side Stage 6). That universal split is **topologically
obstructed**:
1. **Homological Linking Obstruction**: An adversarial `HP.F7_pos l s` (`l ≠ k`, or `l = k`
   exiting and re-entering a 4-ball `H5.U k`) can avoid `K_keep k ∪ collar k` and connect-sum
   with the embedded 2-sphere `S²_dual ⊂ H5.U k \ (K_keep k ∪ collar k)` built by surgering the
   linking torus `γ₂ × S¹` of a `(-)`-side Stage-5 handle along sibling Stage-6 disk `D₂`, yielding
   a closed properly embedded component `F₂ ⊂ H5.U k` (`∂F₂ ∩ H5.U k = ∅`) meeting `D₁` transversely
   once (`D₁ · F₂ = 1 mod 2`). Then no compact orientable surface
   `Σ_new := MC.Φ_new k j₁ '' (MC.stage_new k j₁).surface.image ⊆ H5.U k` with `∂Σ_new = γ₁ = ∂D₁`
   can avoid `F₂`, since `Z := Σ_new ∪ (-D₁) ⊂ H5.U k` forces
   `0 = [Z] · [F₂] = (Σ_new · F₂) + (D₁ · F₂) = 0 + 1 = 1 (mod 2)`.
2. **Inner-Collar `[1/4, t₀']` Defect**: `C1.T6 k` only asserts `base_clear` on
   `outerCollarClosedHalf` (`‖u‖ ≥ 1/2`), whereas `MC.V_priv_disj_keep` demands disjointness from
   all of `range (C1.T6 k).collar.collarMap` (`‖u‖ ≥ 1/4`).

## Sound BKKPR Prop. 18.1 Seam Repair (Analogous to `Step1_Sub1Reduction25B4D`)
Following BKKPR Prop. 18.1 (p. 260), Half-1 separation (`HP`) and replacement `(-)`-side Stage-6
charts (`MC`) are constructed **jointly** after radially shrinking `C1.T6 k`'s collar via compiled
`p1bStep3_shrink_collar_to_t0'`:
1. **`FPlusCollarShrunk C1`** & **`fplus_shrink_C1_collar`**: unconditionally shrinks every
   `(C1.T6 k).collar` so `range (C1'.T6 k).collar.collarMap` is 100% disjoint from every
   `(C1'.T6 k).Φ '' (dec.h₁ i₁).support`, preserving `tower, W, Φ, D_o, U_mod, cap7` definitionally.
2. **`P1BStep3Sub1BC_Half1PlusAndMinusStage6`**: merged `(Sub1B + Sub1C)` sublemma constructing
   `(HP, MC)` jointly on collar-shrunk `C1`, keeping `Sub1D` and `Sub1E` 100% verbatim unchanged!
3. **`fplus_step3Sub1_of_sub1BC_D_E`** & **`fplus_step3_of_sub1BC_D_E`**: actively wire compiled
   `p1bStep3_sub1A_precontractAndDuals_uncond` (`Sub1A`), `fplus_shrink_C1_collar`,
   `p1bStep3_build_stage0`, `p1bStep3_graft_twisted_minus_stage6`, and
   `p1bStep3_separatedCores_of_hop26` to reduce ALL of `P1B-3A` (`P1BDirectV2Step3Sub1`) and
   `P1BDirectV2Step3` to ONLY `(Sub1BC, Sub1D, Sub1E)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section CollarShrinkAndMergedBC

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Collar-shrunk invariant: for every `k` and every Stage-1 child `dec.h₁ i₁`, the entire
`range (C1.T6 k).collar.collarMap` is disjoint from `(C1.T6 k).Φ '' (dec.h₁ i₁).support`. -/
def FPlusCollarShrunk (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) : Prop :=
  ∀ (k : OG.κ) (dec : SixLevelTowerDecomp (C1.T6 k).tower) (i₁ : dec.r₁.Outlet),
    Disjoint (range (C1.T6 k).collar.collarMap) ((C1.T6 k).Φ '' (dec.h₁ i₁).support)

/-- **Unconditional Collar-Shrink on `C1`** (`fplus_shrink_C1_collar`):
Shrinks every `(C1.T6 k).collar` via compiled `p1bStep3_exists_minimal_collar_L` and
`p1bStep3_shrink_collar_to_t0'`, preserving `tower, W, Φ, D_o, U_mod, cap7` definitionally
and guaranteeing `FPlusCollarShrunk C1'`. -/
theorem fplus_shrink_C1_collar (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    ∃ C1' : P1BDirectOneStoreyCappedTowerV2 D H5, FPlusCollarShrunk C1' := by
  classical
  have hEach (k : OG.κ) :
      ∃ (L_min : Set complexTwoSpace) (innerB : FramedDiskBoundary M OG.obstacleW)
        (collar' : OuterWhitneyCollar4D innerB (OG.b_W k)) (t₁ : ℝ),
        IsCompact L_min ∧ L_min ⊆ (C1.T6 k).L ∧
        range collar'.collarMap ⊆ (D.G_W k).stage1.toThickened.thickening ∧
        t₁ < 1 / 2 ∧
        (∀ p : outerCollarAnnulus, t₁ ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
          let z := (C1.T6 k).tower.attachingBoundary.chart
            ((2 : ℝ) • oaiEuc2Iso p.1.1.1, (C1.T6 k).R • oaiEuc2Iso p.1.2.1)
          z ∈ L_min ∧ (C1.T6 k).Φ z = collar'.collarMap p) ∧
        ((OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
          collar'.collarMap '' {p : outerCollarAnnulus |
            (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}) ∧
        Disjoint ((C1.T6 k).Φ '' (C1.T6 k).tower.interiorSupport)
          (collar'.collarMap '' outerCollarClosedHalf) ∧
        range collar'.collarMap ⊆ range (C1.T6 k).collar.collarMap ∧
        (∀ (dec : SixLevelTowerDecomp (C1.T6 k).tower) (i₁ : dec.r₁.Outlet),
          Disjoint (range collar'.collarMap) ((C1.T6 k).Φ '' (dec.h₁ i₁).support)) := by
    let T6 := C1.T6 k
    let dec₀ := p1bStep3_unpack_sixLevel T6.levels T6.uncapped_nonempty
    obtain ⟨t₀', L_min, ht0_ge, ht0_lt, hL_cpt, hL_sub, hL_disj, hprod⟩ :=
      p1bStep3_exists_minimal_collar_L T6 dec₀
    let t₀'' : ℝ := max t₀' (1 / 4)
    have ht0''_lo : 1 / 4 ≤ t₀'' := le_max_right _ _
    have ht0''_ge : T6.t₀ ≤ t₀'' := ht0_ge.trans (le_max_left _ _)
    have ht0''_lt : t₀'' < 1 / 2 := max_lt ht0_lt (by norm_num)
    have hprod'' : ∀ p : outerCollarAnnulus, t₀'' ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
        let z := T6.tower.attachingBoundary.chart
          ((2 : ℝ) • oaiEuc2Iso p.1.1.1, T6.R • oaiEuc2Iso p.1.2.1)
        z ∈ L_min ∧ T6.Φ z = T6.collar.collarMap p :=
      fun p hlo hhi => hprod p ((le_max_left _ _).trans hlo) hhi
    obtain ⟨T6s, _, _, _, _, _, hts_col_eq, hts_col_sub, hts_col_L, _⟩ :=
      p1bStep3_shrink_collar_to_t0' T6 ht0''_lo ht0''_ge ht0''_lt hL_cpt hL_sub hprod''
    let t₁ : ℝ := (t₀'' + 1 / 2) / 2
    have ht1_lt : t₁ < 1 / 2 := by dsimp [t₁]; linarith
    have ht0''_le_t1 : t₀'' ≤ t₁ := by dsimp [t₁]; linarith
    refine ⟨L_min, T6s.innerBoundary, T6s.collar, t₁, hL_cpt, hL_sub,
      T6s.collar_sub_stage1, ht1_lt, ?_, ?_, ?_, hts_col_sub, ?_⟩
    · intro p hlo hhi
      have hp := hprod'' p (ht0''_le_t1.trans hlo) hhi
      exact ⟨hp.1, hp.2.trans (hts_col_eq p hlo).symm⟩
    · intro x hx
      rcases T6.old_inner_far hx with ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨p, ⟨h1, h2, h3⟩, hts_col_eq p (by linarith)⟩
    · have hEq : T6s.collar.collarMap '' outerCollarClosedHalf =
          T6.collar.collarMap '' outerCollarClosedHalf := by
        ext y; constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨p, hp, (hts_col_eq p (ht1_lt.le.trans hp)).symm⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨p, hp, hts_col_eq p (ht1_lt.le.trans hp)⟩
      rw [hEq]; exact T6.base_clear
    · intro dec i₁
      have hh1_sub_int : (dec.h₁ i₁).support ⊆ T6.tower.interiorSupport := by
        intro x hxi
        have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
        refine ⟨dec.eq₁.symm ▸ Tower.child_subset dec.h₁ i₁ hxi, fun hb => ?_⟩
        rw [dec.eq₁] at hb
        have hr1 : x ∈ dec.r₁.support := subset_union_left (dec.r₁.surface.attachingBoundary_subset_image hb)
        have hcont : x ∈ (dec.h₁ i₁).attachingBoundary.support := (ha₁.contact i₁) ▸ ⟨hr1, hxi⟩
        rw [(ha₁.entry i₁).framedCircle_image_eq] at hcont
        exact (dec.r₁.surface.outgoingBoundary_subset_interior i₁.1 hcont).2 hb
      have hh1_sub_dec0 : (dec.h₁ i₁).support ⊆ ⋃ j₁ : dec₀.r₁.Outlet, (dec₀.h₁ j₁).support := by
        suffices ∀ (r' : TowerStage .uncapped) (h' : r'.Outlet → Tower),
            Tower.attach r' h' = Tower.attach dec₀.r₁ dec₀.h₁ →
            ∀ j, (h' j).support ⊆ ⋃ j₁ : dec₀.r₁.Outlet, (dec₀.h₁ j₁).support from
          this dec.r₁ dec.h₁ (dec.eq₁.symm.trans dec₀.eq₁) i₁
        intro r' h' hEq j
        cases hEq
        exact subset_iUnion (fun j₁ => (dec₀.h₁ j₁).support) j
      have hdisj_L : Disjoint (T6.Φ '' L_min) (T6.Φ '' (dec.h₁ i₁).support) := by
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
        have hzEq := T6.injective (T6.base_sub (Or.inr (hL_sub hz₁)))
          (T6.base_sub (Or.inl (T6.tower.nostrict (hh1_sub_int hz₂)))) hEq.symm
        exact Set.disjoint_left.mp hL_disj hz₁ (hzEq ▸ hh1_sub_dec0 hz₂)
      have hdisj_half : Disjoint (T6.collar.collarMap '' outerCollarClosedHalf)
          (T6.Φ '' (dec.h₁ i₁).support) :=
        (T6.base_clear.mono_left (image_mono hh1_sub_int)).symm
      exact (Disjoint.union_left hdisj_L hdisj_half).mono_left hts_col_L
  choose L_min innerB collar' t₁ hL_cpt hL_sub hCol_st1 ht1_lt hProd hOldFar hBaseCl hCol_sub hDisj using hEach
  let T6' (k : OG.κ) : P1BDirectRerootedSixLevel D H5.U k :=
    { C1.T6 k with
      L := L_min k
      compactL := hL_cpt k
      base_sub := (union_subset_union Subset.rfl (hL_sub k)).trans (C1.T6 k).base_sub
      innerBoundary := innerB k
      collar := collar' k
      collar_sub_stage1 := hCol_st1 k
      t₀ := t₁ k
      t₀_lt := ht1_lt k
      product_eq := hProd k
      old_inner_far := hOldFar k
      base_clear := hBaseCl k
      model_avoid := fun t => ((C1.T6 k).model_avoid t).mono_right (union_subset_union Subset.rfl (hL_sub k)) }
  have hbase_sub (k : OG.κ) : (T6' k).baseCarrier ⊆ (C1.T6 k).baseCarrier :=
    union_subset_union (image_mono (union_subset_union Subset.rfl (hL_sub k))) (hCol_sub k)
  let C1' : P1BDirectOneStoreyCappedTowerV2 D H5 :=
    { T6 := T6'
      T6_dual_foreign_clear := fun k l hne => (C1.T6_dual_foreign_clear k l hne).mono_right (hbase_sub l)
      T6_dual_collar_clear := fun k => (C1.T6_dual_collar_clear k).mono_right (hCol_sub k)
      T6_dual_outside_patch_clear := fun k =>
        (C1.T6_dual_outside_patch_clear k).mono_right
          (image_mono (union_subset_union Subset.rfl (hL_sub k)))
      T6_dual_higher_clear := C1.T6_dual_higher_clear
      cap7 := C1.cap7
      cap7_open_disj_base := fun k t l => (C1.cap7_open_disj_base k t l).mono_right (hbase_sub l)
      cap7_foreign_base := fun k t l hne => (C1.cap7_foreign_base k t l hne).mono_right (hbase_sub l)
      cap7_disj_obs := C1.cap7_disj_obs
      cap7_small := C1.cap7_small }
  exact ⟨C1', fun k dec i₁ => hDisj k dec i₁⟩

end CollarShrinkAndMergedBC

/-! ## Section 2 — Merged `Sub1(B+C)` Sublemma & Active 2nd-Level Reduction (`Sub1BC + Sub1D + Sub1E → 3A & Step 3`) -/

section MergedBCReduction

/-- **Merged `3A-(B+C)` Sublemma (`P1BStep3Sub1BC_Half1PlusAndMinusStage6`)**:
On any collar-shrunk `C1` (`FPlusCollarShrunk C1`) with `S0 : P1BStep3Stage0Data C1` and
`PC : P1BStep3PrecontractedCaps S0`, jointly constructs:
- `HP : P1BStep3Half1PlusCaps S0` (globally pairwise core-disjoint balanced `(+)`-side caps `F7_pos`, `≤ 6` hops), AND
- `MC : P1BStep3MinusStage6Charts S0 HP` (replacement `(-)`-side Stage-6 charts inside `S0.U_priv`
  mapping into pairwise-disjoint `V_priv ⊆ S0.U_in` avoiding `K_keep`, `collar`, and ALL `HP.F7_pos`). -/
def P1BStep3Sub1BC_Half1PlusAndMinusStage6 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : FPlusCollarShrunk C1)
    (S0 : P1BStep3Stage0Data C1),
    P1BStep3PrecontractedCaps S0 →
    ∃ HP : P1BStep3Half1PlusCaps S0, Nonempty (P1BStep3MinusStage6Charts S0 HP)

private theorem fplus_run_sub1_pipeline_BC
    (hBC : P1BStep3Sub1BC_Half1PlusAndMinusStage6)
    (hD : P1BStep3Sub1D_MinusOutletFillsAndTwist)
    (hE : P1BStep3Sub1E_Half2SeparateMinusCaps)
    (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5) ∧
    Nonempty (P1BDirectStep3SeparatedCores D H5) := by
  obtain ⟨C1', hCol'⟩ := fplus_shrink_C1_collar C1
  obtain ⟨S0⟩ := p1bStep3_build_stage0 C1'
  obtain ⟨PC⟩ := p1bStep3_sub1A_precontractAndDuals_uncond ε P OG D H5 C1' S0
  obtain ⟨HP, ⟨MC⟩⟩ := hBC ε P OG D H5 C1' hCol' S0 PC
  obtain ⟨GF⟩ := p1bStep3_graft_twisted_minus_stage6 S0 HP MC
  obtain ⟨BM⟩ := hD ε P OG D H5 C1' S0 HP MC GF
  obtain ⟨HD⟩ := hE ε P OG D H5 BM
  exact p1bStep3_separatedCores_of_hop26 HD

/-- **Merged-BC 2nd-Level Reduction for `P1B-3A` (Parametric Witness-Chain Form)**
(actively wiring unconditional `Sub1A` closure `p1bStep3_sub1A_precontractAndDuals_uncond`!). -/
theorem fplus_step3Sub1Extra_of_sub1BC_D_E
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (hBC : P1BStep3Sub1BC_Half1PlusAndMinusStage6)
    (hD : P1BStep3Sub1D_MinusOutletFillsAndTwist)
    (hE : P1BStep3Sub1E_Half2SeparateMinusCaps) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate Extra1 Extra2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 _ _
  exact (fplus_run_sub1_pipeline_BC hBC hD hE ε P OG D H5 C1).2

/-- **Merged-BC 2nd-Level Reduction for `P1B-3A` (`P1BDirectV2Step3Sub1_PrecontractAndSeparate`)**. -/
theorem fplus_step3Sub1_of_sub1BC_D_E
    (hBC : P1BStep3Sub1BC_Half1PlusAndMinusStage6)
    (hD : P1BStep3Sub1D_MinusOutletFillsAndTwist)
    (hE : P1BStep3Sub1E_Half2SeparateMinusCaps) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  fplus_step3Sub1Extra_of_sub1BC_D_E hBC hD hE

/-- **Direct Merged-BC Reduction for ALL of `P1BDirectV2Step3`**. -/
theorem fplus_step3_of_sub1BC_D_E
    (hBC : P1BStep3Sub1BC_Half1PlusAndMinusStage6)
    (hD : P1BStep3Sub1D_MinusOutletFillsAndTwist)
    (hE : P1BStep3Sub1E_Half2SeparateMinusCaps) :
    P1BDirectV2Step3 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1
  exact (fplus_run_sub1_pipeline_BC hBC hD hE ε P OG D H5 C1).1

end MergedBCReduction

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_shrink_C1_collar
#print axioms Poincare4DModern.Core.fplus_step3Sub1_of_sub1BC_D_E
#print axioms Poincare4DModern.Core.fplus_step3_of_sub1BC_D_E
