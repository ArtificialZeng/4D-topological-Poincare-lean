import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_M2_02B_ExtCollarStep4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D

/-!
# Pillar 1B Direct V2 Step 3A — Mode-II Core-Avoiding Tower Lifts Part 2C: Concrete Stage-2 & Stage-1 Child Lifts
(`OAI_SwarmP1BDirect_Step3_UniEng_M2_02C_ChildLifts4D`)

Assembles the concrete Mode-II core-avoiding `extCollar` lifts of `SixLevelTowerDecomp` children
(valid for arbitrary Stage-6 `.first`-cap twists `k_p ∈ ℤ` and arbitrary immersed `.second` caps
`C_out`):
1. **`uniEng_m2_lift_stage2_child_extCollar`** (height 3, `extCollar` on `(dec.r₃ i₁ i₂d).surface`):
   for BKKPR Prop. 18.1 **Step 3** (`F_-^2` on `dec₂.h₂ i₁ i₂⁺` with `C_out = C_aux`).
2. **`uniEng_m2_lift_stage1_child_extCollar`** (height 4, `extCollar` on `(dec.r₂ i₁d).surface`):
   for BKKPR Prop. 18.1 **Step 0** (`S_raw` on `dec.h₁ i₁d` with `C_out = S0.cap7_gp`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section M2ChildLifts

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Union of all Stage-6 `.second` outlet circles inside `dec.h₂ i₁ i₂`. -/
def uniEng_m2_stage2_outlets {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : Set complexTwoSpace :=
  ⋃ (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
    (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet),
    ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support

/-- Union of all Stage-6 `.second` outlet circles inside `dec.h₁ i₁`. -/
def uniEng_m2_stage1_outlets {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) : Set complexTwoSpace :=
  ⋃ (i₂ : (dec.r₂ i₁).Outlet), uniEng_m2_stage2_outlets dec i₁ i₂

/-- Compact union of all ancestor stages (`r₂..r₅`) and sibling subtowers (`h₂'..h₅'`) relative to
`(i₁, i₂, i₃, i₄, i₅)` inside `dec.h₁ i₁`. -/
private def uniEng_m2_ancSib {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) (i₃ : (dec.r₃ i₁ i₂).Outlet)
    (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) : Set complexTwoSpace :=
  (dec.r₂ i₁).support ∪
    (⋃ i₂' : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}, (dec.h₂ i₁ i₂'.1).support) ∪
    (dec.r₃ i₁ i₂).support ∪
    (⋃ i₃' : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}, (dec.h₃ i₁ i₂ i₃'.1).support) ∪
    (dec.r₄ i₁ i₂ i₃).support ∪
    (⋃ i₄' : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}, (dec.h₄ i₁ i₂ i₃ i₄'.1).support) ∪
    (dec.r₅ i₁ i₂ i₃ i₄).support ∪
    (⋃ i₅' : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}, (dec.h₅ i₁ i₂ i₃ i₄ i₅'.1).support)

private lemma uniEng_m2_ancSib_props {T : Tower} (hadm : T.Admissible) (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) (i₃ : (dec.r₃ i₁ i₂).Outlet)
    (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) :
    IsCompact (uniEng_m2_ancSib dec i₁ i₂ i₃ i₄ i₅) ∧
    uniEng_m2_ancSib dec i₁ i₂ i₃ i₄ i₅ ⊆ (dec.h₁ i₁).support ∧
    ∀ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
      Disjoint ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support (uniEng_m2_ancSib dec i₁ i₂ i₃ i₄ i₅) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hadm
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have h5_sub_h4 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅
  have h4_sub_h3 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support :=
    dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄
  have h3_sub_h2 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support :=
    dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃
  have h2_sub_h1 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
    dec.eq₂ i₁ ▸ Tower.child_subset _ i₂
  have hdisj_child : ∀ {r' : TowerStage .uncapped} {h' : r'.Outlet → Tower}
      (_ : (Tower.attach r' h').Admissible) (j j' : r'.Outlet), j' ≠ j →
      Disjoint (h' j).interiorSupport (h' j').support := by
    intro r' h' ha j j' hne
    rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h' j').attachingBoundary.support
    · exact Set.disjoint_left.mp (ha.interior_disjoint j) hx1
        (((ha.entry j').framedCircle_image_eq ▸ ((r'.tips j').trans r'.nostrict)) hb)
    · exact Set.disjoint_left.mp (ha.sibling_interior_disjoint hne.symm) hx1 ⟨hx2, hb⟩
  refine ⟨?_, ?_, fun o => ?_⟩
  · exact (((((((dec.r₂ i₁).compact_support.union (isCompact_iUnion fun x => (dec.h₂ i₁ x.1).compact_support)).union
      (dec.r₃ i₁ i₂).compact_support).union (isCompact_iUnion fun x => (dec.h₃ i₁ i₂ x.1).compact_support)).union
      (dec.r₄ i₁ i₂ i₃).compact_support).union (isCompact_iUnion fun x => (dec.h₄ i₁ i₂ i₃ x.1).compact_support)).union
      (dec.r₅ i₁ i₂ i₃ i₄).compact_support).union (isCompact_iUnion fun x => (dec.h₅ i₁ i₂ i₃ i₄ x.1).compact_support)
  · refine union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      (dec.eq₂ i₁ ▸ Tower.stage _)
      (iUnion_subset fun x => dec.eq₂ i₁ ▸ Tower.child_subset _ x.1))
      ((dec.eq₃ i₁ i₂ ▸ Tower.stage _).trans h2_sub_h1))
      (iUnion_subset fun x => (dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ x.1).trans h2_sub_h1))
      ((dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage _).trans (h3_sub_h2.trans h2_sub_h1)))
      (iUnion_subset fun x => (dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ x.1).trans (h3_sub_h2.trans h2_sub_h1)))
      ((dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage _).trans (h4_sub_h3.trans (h3_sub_h2.trans h2_sub_h1))))
      (iUnion_subset fun x => (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ x.1).trans (h4_sub_h3.trans (h3_sub_h2.trans h2_sub_h1)))
  · have hB_in_h5 : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
      intro y hy; rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]
      exact Tower.stageInterior_subset _ (Or.inl ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1 hy))
    have hB_in_h4 : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
      rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact hB_in_h5.trans ((dec.h₅ i₁ i₂ i₃ i₄ i₅).nostrict.trans (ha₅.inside i₅))
    have hB_in_h3 : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
      rw [dec.eq₄ i₁ i₂ i₃]; exact hB_in_h4.trans ((dec.h₄ i₁ i₂ i₃ i₄).nostrict.trans (ha₄.inside i₄))
    have hB_in_h2 : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₂ i₁ i₂).interiorSupport := by
      rw [dec.eq₃ i₁ i₂]; exact hB_in_h3.trans ((dec.h₃ i₁ i₂ i₃).nostrict.trans (ha₃.inside i₃))
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        ((ha₂.interior_disjoint i₂).mono_left hB_in_h2)
        (disjoint_iUnion_right.mpr fun x => (hdisj_child ha₂ i₂ x.1 x.2).mono_left hB_in_h2))
        ((ha₃.interior_disjoint i₃).mono_left hB_in_h3))
        (disjoint_iUnion_right.mpr fun x => (hdisj_child ha₃ i₃ x.1 x.2).mono_left hB_in_h3))
        ((ha₄.interior_disjoint i₄).mono_left hB_in_h4))
        (disjoint_iUnion_right.mpr fun x => (hdisj_child ha₄ i₄ x.1 x.2).mono_left hB_in_h4))
        ((ha₅.interior_disjoint i₅).mono_left hB_in_h5))
        (disjoint_iUnion_right.mpr fun x => (hdisj_child ha₅ i₅ x.1 x.2).mono_left hB_in_h5)

/-- Builds per-terminal thin closed envelopes `V_o` for all Stage-6 terminals inside `dec.h₂ i₁ i₂`,
automatically disjoint from `T6.Φ '' uniEng_m2_ancSib dec i₁ i₂ i₃ i₄ i₅`! -/
private lemma uniEng_m2_build_stage2_envelopes
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {b_out : ∀ (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
      (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet),
      FramedDiskBoundary M OG.obstacleWExt}
    (C_out : ∀ i₃ i₄ i₅ o, SmoothCap4D (b_out i₃ i₄ i₅ o))
    (hOut_collar : ∀ i₃ i₄ i₅ o,
      ((C_out i₃ i₄ i₅ o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).chart))
    (hOut_open_disj_base : ∀ i₃ i₄ i₅ o,
      Disjoint ((C_out i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        T6.baseCarrier) :
    ∃ (ρ_v : ∀ i₃ i₄ i₅ o, ℝ) (V_o : ∀ i₃ i₄ i₅ o, Set M),
      (∀ i₃ i₄ i₅ o, 0 < ρ_v i₃ i₄ i₅ o) ∧
      (∀ i₃ i₄ i₅ o, IsClosed (V_o i₃ i₄ i₅ o)) ∧
      (∀ i₃ i₄ i₅ o, V_o i₃ i₄ i₅ o ⊆ Set.range (C_out i₃ i₄ i₅ o).disc.framing) ∧
      (∀ i₃ i₄ i₅ o,
        (C_out i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ ‖(p.2 : Euc2)‖ ≤ ρ_v i₃ i₄ i₅ o} ⊆
          V_o i₃ i₄ i₅ o) ∧
      (∀ i₃ i₄ i₅ o, Disjoint (V_o i₃ i₄ i₅ o) (T6.Φ '' uniEng_m2_ancSib dec i₁ i₂ i₃ i₄ i₅)) := by
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hh₁_W : (dec.h₁ i₁).support ⊆ T6.W := (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hBase_sub_tower : T6.Φ '' T6.tower.support ⊆ T6.baseCarrier :=
    (image_mono subset_union_left).trans subset_union_left
  have hex : ∀ i₃ i₄ i₅ o, ∃ (ρ_v : ℝ) (V_ext : Set M),
      0 < ρ_v ∧ IsClosed V_ext ∧ V_ext ⊆ Set.range (C_out i₃ i₄ i₅ o).disc.framing ∧
      (C_out i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ ‖(p.2 : Euc2)‖ ≤ ρ_v} ⊆ V_ext ∧
      Disjoint V_ext (T6.Φ '' uniEng_m2_ancSib dec i₁ i₂ i₃ i₄ i₅) := by
    intro i₃ i₄ i₅ o
    obtain ⟨hAnc_cpt, hAnc_h1, hAnc_disj⟩ := uniEng_m2_ancSib_props T6.admissible dec i₁ i₂ i₃ i₄ i₅
    let U_int : Set complexTwoSpace := T6.W \ uniEng_m2_ancSib dec i₁ i₂ i₃ i₄ i₅
    have hUint_o : IsOpen U_int := T6.openW.sdiff hAnc_cpt.isClosed
    have hOut_sub_h1 : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₁ i₁).support := by
      have h6_in_r6 : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.r₆ i₁ i₂ i₃ i₄ i₅).support :=
        ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1).trans (sdiff_subset.trans subset_union_left)
      exact h6_in_r6.trans
        ((dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _).trans
          ((dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅).trans
            ((dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄).trans
              ((dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃).trans
                (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂)))))
    have hg_sub : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ U_int := fun x hx =>
      ⟨hh₁_W (hOut_sub_h1 hx), Set.disjoint_left.mp (hAnc_disj o) hx⟩
    obtain ⟨ρ_v, V_ext, hρv0, hV_cpt, hV_rng, hV_open, hV_split⟩ :=
      uniEng_m2_cap_thinClosedEnvelope (C_out i₃ i₄ i₅ o) ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o)
        hUint_o hg_sub (hOut_collar i₃ i₄ i₅ o)
    have hAnc_in_base : T6.Φ '' uniEng_m2_ancSib dec i₁ i₂ i₃ i₄ i₅ ⊆ T6.baseCarrier :=
      (image_mono (hAnc_h1.trans (dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁))).trans hBase_sub_tower
    have hV_disj_anc : Disjoint V_ext (T6.Φ '' uniEng_m2_ancSib dec i₁ i₂ i₃ i₄ i₅) := by
      rw [Set.disjoint_left]; intro y hyV hAnc
      rcases hV_split hyV with hOp | ⟨x, hxU, rfl⟩
      · exact Set.disjoint_left.mp (hOut_open_disj_base i₃ i₄ i₅ o) hOp (hAnc_in_base hAnc)
      · rcases hAnc with ⟨z, hzA, hEq⟩
        have hxEq : z = x := T6.injective (hh₁_W (hAnc_h1 hzA)) hxU.1 hEq
        exact hxU.2 (hxEq ▸ hzA)
    exact ⟨ρ_v, V_ext, hρv0, hV_cpt.isClosed, hV_rng, hV_open, hV_disj_anc⟩
  refine ⟨fun i₃ i₄ i₅ o => (hex i₃ i₄ i₅ o).choose,
    fun i₃ i₄ i₅ o => (hex i₃ i₄ i₅ o).choose_spec.choose,
    fun i₃ i₄ i₅ o => (hex i₃ i₄ i₅ o).choose_spec.choose_spec.1,
    fun i₃ i₄ i₅ o => (hex i₃ i₄ i₅ o).choose_spec.choose_spec.2.1,
    fun i₃ i₄ i₅ o => (hex i₃ i₄ i₅ o).choose_spec.choose_spec.2.2.1,
    fun i₃ i₄ i₅ o => (hex i₃ i₄ i₅ o).choose_spec.choose_spec.2.2.2.1,
    fun i₃ i₄ i₅ o => (hex i₃ i₄ i₅ o).choose_spec.choose_spec.2.2.2.2⟩

/-- Core inner Mode-II lift of `dec.h₃ i₁ i₂ i₃` (`Stages 6 → 5 → 4`, height 2) inside any open
`U₃ ⊆ T6.W`, given pre-built per-terminal thin closed envelopes `V_o`. -/
private lemma uniEng_m2_lift_stage3_child_inner
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) (i₃ : (dec.r₃ i₁ i₂).Outlet)
    {U₃ : Set complexTwoSpace}
    (hU₃_o : IsOpen U₃) (hU₃_W : U₃ ⊆ T6.W)
    (hU₃_int : (dec.h₃ i₁ i₂ i₃).interiorSupport ⊆ U₃)
    {K_caps : Set M} (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (T6.Φ '' ((dec.h₂ i₁ i₂).support \ uniEng_m2_stage2_outlets dec i₁ i₂)) K_caps)
    (hK_real : P1BStep3RealNormalNearStage6 T6 dec i₁ i₂ K_caps)
    {b_out : ∀ (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet)
      (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet), FramedDiskBoundary M OG.obstacleWExt}
    (C_out : ∀ i₄ i₅ o, SmoothCap4D (b_out i₄ i₅ o))
    (hOut_collar : ∀ i₄ i₅ o,
      ((C_out i₄ i₅ o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).chart))
    (hOut_open_disj_base : ∀ i₄ i₅ o,
      Disjoint ((C_out i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        T6.baseCarrier)
    (hOut_v1ne_disj_Kcaps : ∀ i₄ i₅ o,
      Disjoint ((C_out i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) 1 ≠ 0})
        K_caps)
    (ρ_v : ∀ i₄ i₅ o, ℝ) (V_o : ∀ i₄ i₅ o, Set M)
    (hρv0 : ∀ i₄ i₅ o, 0 < ρ_v i₄ i₅ o)
    (hVo_cl : ∀ i₄ i₅ o, IsClosed (V_o i₄ i₅ o))
    (hVo_open : ∀ i₄ i₅ o,
      (C_out i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ ‖(p.2 : Euc2)‖ ≤ ρ_v i₄ i₅ o} ⊆
        V_o i₄ i₅ o)
    (hVo_anc : ∀ i₄ i₅ o, Disjoint (V_o i₄ i₅ o) (T6.Φ '' uniEng_m2_ancSib dec i₁ i₂ i₃ i₄ i₅)) :
    UniEngModeIIFullCoreSpec (K := OG.obstacleWExt) 2 (dec.h₃ i₁ i₂ i₃) T6.W U₃ T6.Φ K_caps
      (⋃ (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet)
        (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet), V_o i₄ i₅ o) T6.baseCarrier := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have hW_K : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    disjoint_compl_left.mono_left (T6.image_sub.trans (H5.U_sub_ext k))
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hh₂_W : (dec.h₂ i₁ i₂).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  have hh₃_W : (dec.h₃ i₁ i₂ i₃).support ⊆ T6.W := (dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃).trans hh₂_W
  have hBase_sub_tower : T6.Φ '' T6.tower.support ⊆ T6.baseCarrier :=
    (image_mono subset_union_left).trans subset_union_left
  have hB6_in_h5_int : ∀ i₃' i₄' i₅' o',
      ((dec.r₆ i₁ i₂ i₃' i₄' i₅').outletCircle o').support ⊆ (dec.h₅ i₁ i₂ i₃' i₄' i₅').interiorSupport := by
    intro i₃' i₄' i₅' o' y hy; rw [dec.eq₆ i₁ i₂ i₃' i₄' i₅']
    exact Tower.stageInterior_subset _ (Or.inl ((dec.r₆ i₁ i₂ i₃' i₄' i₅').surface.outgoingBoundary_subset_interior o'.1 hy))
  have hB6_in_h4_int : ∀ i₃' i₄' i₅' o',
      ((dec.r₆ i₁ i₂ i₃' i₄' i₅').outletCircle o').support ⊆ (dec.h₄ i₁ i₂ i₃' i₄').interiorSupport := by
    intro i₃' i₄' i₅' o'
    have ha₄' : (Tower.attach (dec.r₄ i₁ i₂ i₃') (dec.h₄ i₁ i₂ i₃')).Admissible := dec.eq₄ i₁ i₂ i₃' ▸ ha₃.sub i₃'
    have ha₅' : (Tower.attach (dec.r₅ i₁ i₂ i₃' i₄') (dec.h₅ i₁ i₂ i₃' i₄')).Admissible := dec.eq₅ i₁ i₂ i₃' i₄' ▸ ha₄'.sub i₄'
    rw [dec.eq₅ i₁ i₂ i₃' i₄']
    exact (hB6_in_h5_int i₃' i₄' i₅' o').trans ((dec.h₅ i₁ i₂ i₃' i₄' i₅').nostrict.trans (ha₅'.inside i₅'))
  have hB6_in_h3_int : ∀ i₃' i₄' i₅' o',
      ((dec.r₆ i₁ i₂ i₃' i₄' i₅').outletCircle o').support ⊆ (dec.h₃ i₁ i₂ i₃').interiorSupport := by
    intro i₃' i₄' i₅' o'
    have ha₄' : (Tower.attach (dec.r₄ i₁ i₂ i₃') (dec.h₄ i₁ i₂ i₃')).Admissible := dec.eq₄ i₁ i₂ i₃' ▸ ha₃.sub i₃'
    rw [dec.eq₄ i₁ i₂ i₃']
    exact (hB6_in_h4_int i₃' i₄' i₅' o').trans ((dec.h₄ i₁ i₂ i₃' i₄').nostrict.trans (ha₄'.inside i₄'))
  have hB6_disj_r4 : Disjoint (dec.r₄ i₁ i₂ i₃).support (uniEng_m2_stage2_outlets dec i₁ i₂) := by
    refine disjoint_iUnion_right.mpr fun i₃' => disjoint_iUnion_right.mpr fun i₄' =>
      disjoint_iUnion_right.mpr fun i₅' => disjoint_iUnion_right.mpr fun o' => ?_
    by_cases h3 : i₃' = i₃
    · subst h3; exact (ha₄.interior_disjoint i₄').symm.mono_right (hB6_in_h4_int i₃' i₄' i₅' o')
    · have hr4_in_h3 : (dec.r₄ i₁ i₂ i₃).support ⊆ (dec.h₃ i₁ i₂ i₃).support := dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage _
      refine Set.disjoint_left.mpr fun x hxr hxb => ?_
      have hx_int3' := hB6_in_h3_int i₃' i₄' i₅' o' hxb
      by_cases hb : x ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support
      · exact Set.disjoint_left.mp (ha₃.interior_disjoint i₃') hx_int3'
          (((ha₃.entry i₃).framedCircle_image_eq ▸ ((dec.r₃ i₁ i₂).tips i₃).trans (dec.r₃ i₁ i₂).nostrict) hb)
      · exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint h3) hx_int3' ⟨hr4_in_h3 hxr, hb⟩
  have hK_disj_r4 : Disjoint (T6.Φ '' (dec.r₄ i₁ i₂ i₃).support) K_caps :=
    hK_rest.mono_left (image_mono fun x hx =>
      ⟨dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃ (dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage _ hx),
       Set.disjoint_left.mp hB6_disj_r4 hx⟩)
  let V_4 (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) : Set M :=
    ⋃ (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet), V_o i₄ i₅ o
  have hV4_cl (i₄) : IsClosed (V_4 i₄) :=
    isClosed_iUnion_of_finite fun i₅ => isClosed_iUnion_of_finite fun o => hVo_cl i₄ i₅ o
  have hV4_disj_r4 (i₄) : Disjoint (V_4 i₄) (T6.Φ '' (dec.r₄ i₁ i₂ i₃).support) :=
    disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
      (hVo_anc i₄ i₅ o).mono_right (image_mono (subset_union_right.trans (subset_union_left.trans
        (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
  have hV4_disj_sib (i₄ i₄') (hne : i₄ ≠ i₄') : Disjoint (V_4 i₄) (T6.Φ '' (dec.h₄ i₁ i₂ i₃ i₄').support) :=
    disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
      (hVo_anc i₄ i₅ o).mono_right (image_mono ((subset_iUnion (fun x : {x // x ≠ i₄} =>
        (dec.h₄ i₁ i₂ i₃ x.1).support) ⟨i₄', hne.symm⟩).trans (subset_union_right.trans
          (subset_union_left.trans subset_union_left))))
  have hZext_h3 : T6.Φ '' (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).support ⊆ T6.baseCarrier :=
    (image_mono (dec.eq₄ i₁ i₂ i₃ ▸ ((dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃).trans
      ((dec.eq₂ i₁ ▸ Tower.child_subset _ i₂).trans (dec.eq₁ ▸ Tower.child_subset _ i₁))))).trans hBase_sub_tower
  rw [dec.eq₄ i₁ i₂ i₃] at hU₃_int hh₃_W ⊢
  refine uniEng_m2_lift_oaiTower_step (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)
    (by obtain ⟨x⟩ := dec.ne₄ i₁ i₂ i₃; exact ⟨x.1, x.2⟩) ha₄ T6.openW T6.smooth T6.regular T6.injective
    hh₃_W hW_K hU₃_o hU₃_W hU₃_int hK_cl hK_disj_r4 hZext_h3 V_4 hV4_cl hV4_disj_r4 hV4_disj_sib ?_
  intro i₄ U₄ hU₄_o hU₄_sub hU₄_int _
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have hh₄_W : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ T6.W := (Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans hh₃_W
  have hB6_disj_r5 : Disjoint (dec.r₅ i₁ i₂ i₃ i₄).support (uniEng_m2_stage2_outlets dec i₁ i₂) := by
    refine disjoint_iUnion_right.mpr fun i₃' => disjoint_iUnion_right.mpr fun i₄' =>
      disjoint_iUnion_right.mpr fun i₅' => disjoint_iUnion_right.mpr fun o' => ?_
    have hr5_in_h4 : (dec.r₅ i₁ i₂ i₃ i₄).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage _
    by_cases h3 : i₃' = i₃
    · subst h3
      by_cases h4 : i₄' = i₄
      · subst h4; exact (ha₅.interior_disjoint i₅').symm.mono_right (hB6_in_h5_int i₃' i₄' i₅' o')
      · refine Set.disjoint_left.mpr fun x hxr hxb => ?_
        have hx_int4' := hB6_in_h4_int i₃' i₄' i₅' o' hxb
        by_cases hb : x ∈ (dec.h₄ i₁ i₂ i₃' i₄).attachingBoundary.support
        · exact Set.disjoint_left.mp (ha₄.interior_disjoint i₄') hx_int4'
            (((ha₄.entry i₄).framedCircle_image_eq ▸ ((dec.r₄ i₁ i₂ i₃').tips i₄).trans (dec.r₄ i₁ i₂ i₃').nostrict) hb)
        · exact Set.disjoint_left.mp (ha₄.sibling_interior_disjoint h4) hx_int4' ⟨hr5_in_h4 hxr, hb⟩
    · refine Set.disjoint_left.mpr fun x hxr hxb => ?_
      have hx_int3' := hB6_in_h3_int i₃' i₄' i₅' o' hxb
      have hx_h3 : x ∈ (dec.h₃ i₁ i₂ i₃).support := dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄ (hr5_in_h4 hxr)
      by_cases hb : x ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support
      · exact Set.disjoint_left.mp (ha₃.interior_disjoint i₃') hx_int3'
          (((ha₃.entry i₃).framedCircle_image_eq ▸ ((dec.r₃ i₁ i₂).tips i₃).trans (dec.r₃ i₁ i₂).nostrict) hb)
      · exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint h3) hx_int3' ⟨hx_h3, hb⟩
  have hK_disj_r5 : Disjoint (T6.Φ '' (dec.r₅ i₁ i₂ i₃ i₄).support) K_caps :=
    hK_rest.mono_left (image_mono fun x hx =>
      ⟨dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃
        (dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄ (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage _ hx)),
       Set.disjoint_left.mp hB6_disj_r5 hx⟩)
  let V_5 (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) : Set M :=
    ⋃ (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet), V_o i₄ i₅ o
  have hV5_cl (i₅) : IsClosed (V_5 i₅) := isClosed_iUnion_of_finite fun o => hVo_cl i₄ i₅ o
  have hV5_disj_r5 (i₅) : Disjoint (V_5 i₅) (T6.Φ '' (dec.r₅ i₁ i₂ i₃ i₄).support) :=
    disjoint_iUnion_left.mpr fun o =>
      (hVo_anc i₄ i₅ o).mono_right (image_mono (subset_union_right.trans subset_union_left))
  have hV5_disj_sib (i₅ i₅') (hne : i₅ ≠ i₅') : Disjoint (V_5 i₅) (T6.Φ '' (dec.h₅ i₁ i₂ i₃ i₄ i₅').support) :=
    disjoint_iUnion_left.mpr fun o =>
      (hVo_anc i₄ i₅ o).mono_right (image_mono ((subset_iUnion (fun x : {x // x ≠ i₅} =>
        (dec.h₅ i₁ i₂ i₃ i₄ x.1).support) ⟨i₅', hne.symm⟩).trans subset_union_right))
  have hZext_h4 : T6.Φ '' (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).support ⊆ T6.baseCarrier :=
    (image_mono (dec.eq₅ i₁ i₂ i₃ i₄ ▸ (Tower.child_subset _ i₄))).trans hZext_h3
  rw [dec.eq₅ i₁ i₂ i₃ i₄] at hU₄_int hh₄_W ⊢
  refine uniEng_m2_lift_oaiTower_step (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)
    (by obtain ⟨x⟩ := dec.ne₅ i₁ i₂ i₃ i₄; exact ⟨x.1, x.2⟩) ha₅ T6.openW T6.smooth T6.regular T6.injective
    hh₄_W hW_K hU₄_o (hU₄_sub.trans hU₃_W) hU₄_int hK_cl hK_disj_r5 hZext_h4 V_5 hV5_cl hV5_disj_r5 hV5_disj_sib ?_
  intro i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj
  have ha₆ : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hh₅_W : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.W := (Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans hh₄_W
  have hh₆_sub : ∀ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
      (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).support ⊆ (dec.r₆ i₁ i₂ i₃ i₄ i₅).support := fun o => by
    rw [dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o, Tower.support, (ha₆.entry o).framedCircle_image_eq]
    exact ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1).trans
      (sdiff_subset.trans subset_union_left)
  have hK_rest6 : Disjoint (T6.Φ '' ((dec.r₆ i₁ i₂ i₃ i₄ i₅).support \
      ⋃ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet, ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support)) K_caps := by
    refine hK_rest.mono_left (image_mono fun x hx => ?_)
    have hx_h5 : x ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _ hx.1
    refine ⟨dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃
      (dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄ (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅ hx_h5)), ?_⟩
    intro hB
    rcases mem_iUnion.mp hB with ⟨i₃', hB⟩
    rcases mem_iUnion.mp hB with ⟨i₄', hB⟩
    rcases mem_iUnion.mp hB with ⟨i₅', hB⟩
    rcases mem_iUnion.mp hB with ⟨o', ho'⟩
    by_cases h3 : i₃' = i₃
    · subst h3
      by_cases h4 : i₄' = i₄
      · subst h4
        by_cases h5 : i₅' = i₅
        · subst h5; exact hx.2 (mem_iUnion.mpr ⟨o', ho'⟩)
        · have hx_int5' := hB6_in_h5_int i₃' i₄' i₅' o' ho'
          by_cases hb : x ∈ (dec.h₅ i₁ i₂ i₃' i₄' i₅).attachingBoundary.support
          · exact Set.disjoint_left.mp (ha₅.interior_disjoint i₅') hx_int5'
              (((ha₅.entry i₅).framedCircle_image_eq ▸ ((dec.r₅ i₁ i₂ i₃' i₄').tips i₅).trans (dec.r₅ i₁ i₂ i₃' i₄').nostrict) hb)
          · exact Set.disjoint_left.mp (ha₅.sibling_interior_disjoint h5) hx_int5' ⟨hx_h5, hb⟩
      · have hx_int4' := hB6_in_h4_int i₃' i₄' i₅' o' ho'
        have hx_h4 : x ∈ (dec.h₄ i₁ i₂ i₃' i₄).support := dec.eq₅ i₁ i₂ i₃' i₄ ▸ Tower.child_subset _ i₅ hx_h5
        by_cases hb : x ∈ (dec.h₄ i₁ i₂ i₃' i₄).attachingBoundary.support
        · exact Set.disjoint_left.mp (ha₄.interior_disjoint i₄') hx_int4'
            (((ha₄.entry i₄).framedCircle_image_eq ▸ ((dec.r₄ i₁ i₂ i₃').tips i₄).trans (dec.r₄ i₁ i₂ i₃').nostrict) hb)
        · exact Set.disjoint_left.mp (ha₄.sibling_interior_disjoint h4) hx_int4' ⟨hx_h4, hb⟩
    · have hx_int3' := hB6_in_h3_int i₃' i₄' i₅' o' ho'
      have hx_h3 : x ∈ (dec.h₃ i₁ i₂ i₃).support :=
        dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄ (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅ hx_h5)
      by_cases hb : x ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support
      · exact Set.disjoint_left.mp (ha₃.interior_disjoint i₃') hx_int3'
          (((ha₃.entry i₃).framedCircle_image_eq ▸ ((dec.r₃ i₁ i₂).tips i₃).trans (dec.r₃ i₁ i₂).nostrict) hb)
      · exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint h3) hx_int3' ⟨hx_h3, hb⟩
  have hr6_in_base : T6.Φ '' (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.baseCarrier :=
    (image_mono (dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _)).trans
      ((image_mono (Tower.child_subset _ i₅)).trans hZext_h4)
  rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅] at hU₅_int hU₅_disj hh₅_W ⊢
  exact uniEng_m2_stage6_coreAvoid (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅) hh₆_sub
    T6.openW T6.smooth T6.regular T6.injective ((Tower.stage _).trans hh₅_W) hW_K
    hU₅_o (hU₅_sub.trans (hU₄_sub.trans hU₃_W))
    ((Tower.stageInterior_subset _).trans hU₅_int) hU₅_disj
    hK_cl hK_rest6 (hK_real i₃ i₄ i₅) T6.isCompact_baseCarrier.isClosed
    (C_out i₄ i₅) (hOut_collar i₄ i₅)
    (fun o => ⟨ρ_v i₄ i₅ o, hρv0 i₄ i₅ o, (hVo_open i₄ i₅ o).trans (subset_iUnion _ o)⟩)
    (hOut_open_disj_base i₄ i₅)
    (fun o => (hOut_open_disj_base i₄ i₅ o).mono_right hr6_in_base)
    (hOut_v1ne_disj_Kcaps i₄ i₅)

set_option maxHeartbeats 2000000 in
/-- **Height-3 Mode-II Core-Avoiding `extCollar` Lift of Stage-2 Child `dec.h₂ i₁ i₂d`**
(for BKKPR Prop. 18.1 **Step 3** `F_-^2` on `dec₂.h₂ i₁ i₂⁺` with `C_out = C_aux`). -/
theorem uniEng_m2_lift_stage2_child_extCollar
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂d : (dec.r₂ i₁).Outlet)
    {U_box : Set complexTwoSpace}
    (hUo : IsOpen U_box) (hUW : U_box ⊆ T6.W)
    (hSub : (dec.h₂ i₁ i₂d).interiorSupport ⊆ U_box)
    {K_caps : Set M} (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (T6.Φ '' ((dec.h₂ i₁ i₂d).support \ uniEng_m2_stage2_outlets dec i₁ i₂d)) K_caps)
    (hK_real : P1BStep3RealNormalNearStage6 T6 dec i₁ i₂d K_caps)
    {b_out : ∀ (i₃ : (dec.r₃ i₁ i₂d).Outlet) (i₄ : (dec.r₄ i₁ i₂d i₃).Outlet)
      (i₅ : (dec.r₅ i₁ i₂d i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet),
      FramedDiskBoundary M OG.obstacleWExt}
    (C_out : ∀ i₃ i₄ i₅ o, SmoothCap4D (b_out i₃ i₄ i₅ o))
    (hOut_collar : ∀ i₃ i₄ i₅ o,
      ((C_out i₃ i₄ i₅ o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).chart))
    (hOut_open_disj_base : ∀ i₃ i₄ i₅ o,
      Disjoint ((C_out i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        T6.baseCarrier)
    (hOut_v1ne_disj_Kcaps : ∀ i₃ i₄ i₅ o,
      Disjoint ((C_out i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) 1 ≠ 0})
        K_caps)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ (dec.r₃ i₁ i₂d).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧
      IsCompact K_ext ∧
      K_ext ⊆ (⋃ i₃ i₄ i₅ o, Set.range (C_out i₃ i₄ i₅ o).disc.framing) ∧
      Disjoint K_ext T6.baseCarrier ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M OG.obstacleWExt} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = T6.Φ ((dec.r₃ i₁ i₂d).surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b 3) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                T6.Φ ((dec.r₃ i₁ i₂d).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ T6.Φ '' T6.W ∧
            Disjoint (SmoothModelGrope4D.carrier G) K_caps ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ T6.Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = T6.Φ ((dec.r₃ i₁ i₂d).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ T6.Φ '' K_body ∪ K_ext ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ T6.Φ '' K_body ∪ K_ext ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (T6.Φ '' (dec.h₂ i₁ i₂d).support)) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hW_K : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    disjoint_compl_left.mono_left (T6.image_sub.trans (H5.U_sub_ext k))
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hh₂_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  have hBase_sub_tower : T6.Φ '' T6.tower.support ⊆ T6.baseCarrier :=
    (image_mono subset_union_left).trans subset_union_left
  obtain ⟨ρ_v, V_o, hρv0, hVo_cl, hVo_rng, hVo_open, hVo_anc⟩ :=
    uniEng_m2_build_stage2_envelopes T6 dec i₁ i₂d C_out hOut_collar hOut_open_disj_base
  have hB6_disj_r3 : Disjoint (dec.r₃ i₁ i₂d).support (uniEng_m2_stage2_outlets dec i₁ i₂d) := by
    refine disjoint_iUnion_right.mpr fun i₃ => disjoint_iUnion_right.mpr fun i₄ =>
      disjoint_iUnion_right.mpr fun i₅ => disjoint_iUnion_right.mpr fun o => ?_
    have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d i₃) (dec.h₄ i₁ i₂d i₃)).Admissible := dec.eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
    have ha₅ : (Tower.attach (dec.r₅ i₁ i₂d i₃ i₄) (dec.h₅ i₁ i₂d i₃ i₄)).Admissible := dec.eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
    have hB_in_h5 : ((dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₅ i₁ i₂d i₃ i₄ i₅).interiorSupport := by
      intro y hy; rw [dec.eq₆ i₁ i₂d i₃ i₄ i₅]
      exact Tower.stageInterior_subset _ (Or.inl ((dec.r₆ i₁ i₂d i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1 hy))
    have hB_in_h4 : ((dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₄ i₁ i₂d i₃ i₄).interiorSupport := by
      rw [dec.eq₅ i₁ i₂d i₃ i₄]; exact hB_in_h5.trans ((dec.h₅ i₁ i₂d i₃ i₄ i₅).nostrict.trans (ha₅.inside i₅))
    have hB_in_h3 : ((dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₃ i₁ i₂d i₃).interiorSupport := by
      rw [dec.eq₄ i₁ i₂d i₃]; exact hB_in_h4.trans ((dec.h₄ i₁ i₂d i₃ i₄).nostrict.trans (ha₄.inside i₄))
    exact (ha₃.interior_disjoint i₃).symm.mono_right hB_in_h3
  have hK_disj_r3 : Disjoint (T6.Φ '' (dec.r₃ i₁ i₂d).support) K_caps :=
    hK_rest.mono_left (image_mono fun x hx => ⟨dec.eq₃ i₁ i₂d ▸ Tower.stage _ hx, Set.disjoint_left.mp hB6_disj_r3 hx⟩)
  let V_3 (i₃ : (dec.r₃ i₁ i₂d).Outlet) : Set M :=
    ⋃ (i₄ : (dec.r₄ i₁ i₂d i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂d i₃ i₄).Outlet)
      (o : (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet), V_o i₃ i₄ i₅ o
  have hV3_cl (i₃) : IsClosed (V_3 i₃) :=
    isClosed_iUnion_of_finite fun i₄ => isClosed_iUnion_of_finite fun i₅ => isClosed_iUnion_of_finite fun o => hVo_cl i₃ i₄ i₅ o
  have hV3_disj_r3 (i₃) : Disjoint (V_3 i₃) (T6.Φ '' (dec.r₃ i₁ i₂d).support) :=
    disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
      (hVo_anc i₃ i₄ i₅ o).mono_right (image_mono (subset_union_right.trans (subset_union_left.trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
  have hV3_disj_sib (i₃ i₃') (hne : i₃ ≠ i₃') : Disjoint (V_3 i₃) (T6.Φ '' (dec.h₃ i₁ i₂d i₃').support) :=
    disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
      (hVo_anc i₃ i₄ i₅ o).mono_right (image_mono ((subset_iUnion (fun x : {x // x ≠ i₃} =>
        (dec.h₃ i₁ i₂d x.1).support) ⟨i₃', hne.symm⟩).trans (subset_union_right.trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
  have hZext_h2 : T6.Φ '' (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).support ⊆ T6.baseCarrier :=
    (image_mono (dec.eq₃ i₁ i₂d ▸ ((dec.eq₂ i₁ ▸ Tower.child_subset _ i₂d).trans
      (dec.eq₁ ▸ Tower.child_subset _ i₁)))).trans hBase_sub_tower
  rw [dec.eq₃ i₁ i₂d] at hSub hh₂_W ⊢
  obtain ⟨ρ_max, K_body, K_ext, hρ0, hKb_cpt, hKb_sub, hKe_cpt, hKe_V, hKe_Z, hGen⟩ :=
    uniEng_m2_lift_oaiTower_step_extCollar (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)
      (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂d; exact ⟨x.1, x.2⟩) ha₃ T6.openW T6.smooth T6.regular T6.injective
      hh₂_W hW_K hUo hUW hSub hK_cl hK_disj_r3 hZext_h2 V_3 hV3_cl hV3_disj_r3 hV3_disj_sib
      (fun i₃ U₃ hU₃_o hU₃_sub hU₃_int _ =>
        uniEng_m2_lift_stage3_child_inner T6 dec i₁ i₂d i₃ hU₃_o (hU₃_sub.trans hUW) hU₃_int
          hK_cl hK_rest hK_real (C_out i₃) (hOut_collar i₃) (hOut_open_disj_base i₃)
          (hOut_v1ne_disj_Kcaps i₃) (ρ_v i₃) (V_o i₃) (hρv0 i₃) (hVo_cl i₃) (hVo_open i₃) (hVo_anc i₃))
      hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  refine ⟨ρ_max, K_body, K_ext, hρ0, hKb_cpt, hKb_sub, hKe_cpt,
    hKe_V.trans (iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o => hVo_rng i₃ i₄ i₅ o),
    hKe_Z, hGen⟩

set_option maxHeartbeats 2400000 in
/-- **Height-4 Mode-II Core-Avoiding `extCollar` Lift of Stage-1 Child `dec.h₁ i₁d`**
(for BKKPR Prop. 18.1 **Step 0** `S_raw` on `dec.h₁ i₁d` with `C_out = S0.cap7_gp`). -/
theorem uniEng_m2_lift_stage1_child_extCollar
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁d : dec.r₁.Outlet)
    {U_box : Set complexTwoSpace}
    (hUo : IsOpen U_box) (hUW : U_box ⊆ T6.W)
    (hSub : (dec.h₁ i₁d).interiorSupport ⊆ U_box)
    {K_caps : Set M} (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (T6.Φ '' ((dec.h₁ i₁d).support \ uniEng_m2_stage1_outlets dec i₁d)) K_caps)
    (hK_real : ∀ i₂ : (dec.r₂ i₁d).Outlet, P1BStep3RealNormalNearStage6 T6 dec i₁d i₂ K_caps)
    {b_out : ∀ (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet)
      (o : (dec.r₆ i₁d i₂ i₃ i₄ i₅).Outlet), FramedDiskBoundary M OG.obstacleWExt}
    (C_out : ∀ i₂ i₃ i₄ i₅ o, SmoothCap4D (b_out i₂ i₃ i₄ i₅ o))
    (hOut_collar : ∀ i₂ i₃ i₄ i₅ o,
      ((C_out i₂ i₃ i₄ i₅ o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).chart))
    (hOut_open_disj_base : ∀ i₂ i₃ i₄ i₅ o,
      Disjoint ((C_out i₂ i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        T6.baseCarrier)
    (hOut_v1ne_disj_Kcaps : ∀ i₂ i₃ i₄ i₅ o,
      Disjoint ((C_out i₂ i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) 1 ≠ 0})
        K_caps)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ (dec.r₂ i₁d).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧
      IsCompact K_ext ∧
      K_ext ⊆ (⋃ i₂ i₃ i₄ i₅ o, Set.range (C_out i₂ i₃ i₄ i₅ o).disc.framing) ∧
      Disjoint K_ext T6.baseCarrier ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M OG.obstacleWExt} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = T6.Φ ((dec.r₂ i₁d).surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b 4) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                T6.Φ ((dec.r₂ i₁d).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ T6.Φ '' T6.W ∧
            Disjoint (SmoothModelGrope4D.carrier G) K_caps ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ T6.Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = T6.Φ ((dec.r₂ i₁d).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ T6.Φ '' K_body ∪ K_ext ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ T6.Φ '' K_body ∪ K_ext ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 4)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 4))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (T6.Φ '' (dec.h₁ i₁d).support)) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁d) (dec.h₂ i₁d)).Admissible := dec.eq₂ i₁d ▸ ha₁.sub i₁d
  have hW_K : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    disjoint_compl_left.mono_left (T6.image_sub.trans (H5.U_sub_ext k))
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hh₁_W : (dec.h₁ i₁d).support ⊆ T6.W := (Tower.child_subset dec.h₁ i₁d).trans hs₁
  have hBase_sub_tower : T6.Φ '' T6.tower.support ⊆ T6.baseCarrier :=
    (image_mono subset_union_left).trans subset_union_left
  choose ρ_v V_o hρv0 hVo_cl hVo_rng hVo_open hVo_anc using fun i₂ : (dec.r₂ i₁d).Outlet =>
    uniEng_m2_build_stage2_envelopes T6 dec i₁d i₂ (C_out i₂) (hOut_collar i₂) (hOut_open_disj_base i₂)
  have hB6_in_h2_int : ∀ i₂ i₃ i₄ i₅ o,
      ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₂ i₁d i₂).interiorSupport := by
    intro i₂ i₃ i₄ i₅ o
    have ha₃ : (Tower.attach (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)).Admissible := dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂
    have ha₄ : (Tower.attach (dec.r₄ i₁d i₂ i₃) (dec.h₄ i₁d i₂ i₃)).Admissible := dec.eq₄ i₁d i₂ i₃ ▸ ha₃.sub i₃
    have ha₅ : (Tower.attach (dec.r₅ i₁d i₂ i₃ i₄) (dec.h₅ i₁d i₂ i₃ i₄)).Admissible := dec.eq₅ i₁d i₂ i₃ i₄ ▸ ha₄.sub i₄
    have hB5 : ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₅ i₁d i₂ i₃ i₄ i₅).interiorSupport := by
      intro y hy; rw [dec.eq₆ i₁d i₂ i₃ i₄ i₅]
      exact Tower.stageInterior_subset _ (Or.inl ((dec.r₆ i₁d i₂ i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1 hy))
    have hB4 : ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₄ i₁d i₂ i₃ i₄).interiorSupport := by
      rw [dec.eq₅ i₁d i₂ i₃ i₄]; exact hB5.trans ((dec.h₅ i₁d i₂ i₃ i₄ i₅).nostrict.trans (ha₅.inside i₅))
    have hB3 : ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₃ i₁d i₂ i₃).interiorSupport := by
      rw [dec.eq₄ i₁d i₂ i₃]; exact hB4.trans ((dec.h₄ i₁d i₂ i₃ i₄).nostrict.trans (ha₄.inside i₄))
    rw [dec.eq₃ i₁d i₂]; exact hB3.trans ((dec.h₃ i₁d i₂ i₃).nostrict.trans (ha₃.inside i₃))
  have hB6_disj_r2 : Disjoint (dec.r₂ i₁d).support (uniEng_m2_stage1_outlets dec i₁d) :=
    disjoint_iUnion_right.mpr fun i₂ => disjoint_iUnion_right.mpr fun i₃ => disjoint_iUnion_right.mpr fun i₄ =>
      disjoint_iUnion_right.mpr fun i₅ => disjoint_iUnion_right.mpr fun o =>
        (ha₂.interior_disjoint i₂).symm.mono_right (hB6_in_h2_int i₂ i₃ i₄ i₅ o)
  have hK_disj_r2 : Disjoint (T6.Φ '' (dec.r₂ i₁d).support) K_caps :=
    hK_rest.mono_left (image_mono fun x hx => ⟨dec.eq₂ i₁d ▸ Tower.stage _ hx, Set.disjoint_left.mp hB6_disj_r2 hx⟩)
  let V_2 (i₂ : (dec.r₂ i₁d).Outlet) : Set M :=
    ⋃ (i₃ : (dec.r₃ i₁d i₂).Outlet) (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet)
      (i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet) (o : (dec.r₆ i₁d i₂ i₃ i₄ i₅).Outlet), V_o i₂ i₃ i₄ i₅ o
  have hV2_cl (i₂) : IsClosed (V_2 i₂) :=
    isClosed_iUnion_of_finite fun i₃ => isClosed_iUnion_of_finite fun i₄ =>
      isClosed_iUnion_of_finite fun i₅ => isClosed_iUnion_of_finite fun o => hVo_cl i₂ i₃ i₄ i₅ o
  have hV2_disj_r2 (i₂) : Disjoint (V_2 i₂) (T6.Φ '' (dec.r₂ i₁d).support) :=
    disjoint_iUnion_left.mpr fun i₃ => disjoint_iUnion_left.mpr fun i₄ =>
      disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
        (hVo_anc i₂ i₃ i₄ i₅ o).mono_right (image_mono (subset_union_left.trans (subset_union_left.trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left)))))))
  have hV2_disj_sib (i₂ i₂') (hne : i₂ ≠ i₂') : Disjoint (V_2 i₂) (T6.Φ '' (dec.h₂ i₁d i₂').support) :=
    disjoint_iUnion_left.mpr fun i₃ => disjoint_iUnion_left.mpr fun i₄ =>
      disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
        (hVo_anc i₂ i₃ i₄ i₅ o).mono_right (image_mono ((subset_iUnion (fun x : {x // x ≠ i₂} =>
          (dec.h₂ i₁d x.1).support) ⟨i₂', hne.symm⟩).trans (subset_union_right.trans
            (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
              (subset_union_left.trans (subset_union_left.trans subset_union_left))))))))
  have hZext_h1 : T6.Φ '' (Tower.attach (dec.r₂ i₁d) (dec.h₂ i₁d)).support ⊆ T6.baseCarrier :=
    (image_mono (dec.eq₂ i₁d ▸ (dec.eq₁ ▸ Tower.child_subset _ i₁d))).trans hBase_sub_tower
  rw [dec.eq₂ i₁d] at hSub hh₁_W ⊢
  obtain ⟨ρ_max, K_body, K_ext, hρ0, hKb_cpt, hKb_sub, hKe_cpt, hKe_V, hKe_Z, hGen⟩ :=
    uniEng_m2_lift_oaiTower_step_extCollar (dec.r₂ i₁d) (dec.h₂ i₁d)
      (by obtain ⟨x⟩ := dec.ne₂ i₁d; exact ⟨x.1, x.2⟩) ha₂ T6.openW T6.smooth T6.regular T6.injective
      hh₁_W hW_K hUo hUW hSub hK_cl hK_disj_r2 hZext_h1 V_2 hV2_cl hV2_disj_r2 hV2_disj_sib
      (fun i₂ U₂ hU₂_o hU₂_sub hU₂_int _ => by
        have ha₃ : (Tower.attach (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)).Admissible := dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂
        have hh₂_W : (dec.h₂ i₁d i₂).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁d) i₂).trans hh₁_W
        have hK_rest2 : Disjoint (T6.Φ '' ((dec.h₂ i₁d i₂).support \ uniEng_m2_stage2_outlets dec i₁d i₂)) K_caps := by
          refine hK_rest.mono_left (image_mono fun x hx => ⟨dec.eq₂ i₁d ▸ Tower.child_subset _ i₂ hx.1, fun hB => ?_⟩)
          rcases mem_iUnion.mp hB with ⟨i₂', hB⟩
          by_cases h2 : i₂' = i₂
          · subst h2; exact hx.2 hB
          · rcases mem_iUnion.mp hB with ⟨i₃', hB⟩
            rcases mem_iUnion.mp hB with ⟨i₄', hB⟩
            rcases mem_iUnion.mp hB with ⟨i₅', hB⟩
            rcases mem_iUnion.mp hB with ⟨o', ho'⟩
            have hx_int2' := hB6_in_h2_int i₂' i₃' i₄' i₅' o' ho'
            by_cases hb : x ∈ (dec.h₂ i₁d i₂).attachingBoundary.support
            · exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂') hx_int2'
                (((ha₂.entry i₂).framedCircle_image_eq ▸ ((dec.r₂ i₁d).tips i₂).trans (dec.r₂ i₁d).nostrict) hb)
            · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint h2) hx_int2' ⟨hx.1, hb⟩
        have hB6_disj_r3 : Disjoint (dec.r₃ i₁d i₂).support (uniEng_m2_stage2_outlets dec i₁d i₂) := by
          refine disjoint_iUnion_right.mpr fun i₃ => disjoint_iUnion_right.mpr fun i₄ =>
            disjoint_iUnion_right.mpr fun i₅ => disjoint_iUnion_right.mpr fun o => ?_
          have ha₄ : (Tower.attach (dec.r₄ i₁d i₂ i₃) (dec.h₄ i₁d i₂ i₃)).Admissible := dec.eq₄ i₁d i₂ i₃ ▸ ha₃.sub i₃
          have ha₅ : (Tower.attach (dec.r₅ i₁d i₂ i₃ i₄) (dec.h₅ i₁d i₂ i₃ i₄)).Admissible := dec.eq₅ i₁d i₂ i₃ i₄ ▸ ha₄.sub i₄
          have hB5 : ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₅ i₁d i₂ i₃ i₄ i₅).interiorSupport := by
            intro y hy; rw [dec.eq₆ i₁d i₂ i₃ i₄ i₅]
            exact Tower.stageInterior_subset _ (Or.inl ((dec.r₆ i₁d i₂ i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1 hy))
          have hB4 : ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₄ i₁d i₂ i₃ i₄).interiorSupport := by
            rw [dec.eq₅ i₁d i₂ i₃ i₄]; exact hB5.trans ((dec.h₅ i₁d i₂ i₃ i₄ i₅).nostrict.trans (ha₅.inside i₅))
          have hB3 : ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₃ i₁d i₂ i₃).interiorSupport := by
            rw [dec.eq₄ i₁d i₂ i₃]; exact hB4.trans ((dec.h₄ i₁d i₂ i₃ i₄).nostrict.trans (ha₄.inside i₄))
          exact (ha₃.interior_disjoint i₃).symm.mono_right hB3
        have hK_disj_r3 : Disjoint (T6.Φ '' (dec.r₃ i₁d i₂).support) K_caps :=
          hK_rest2.mono_left (image_mono fun x hx => ⟨dec.eq₃ i₁d i₂ ▸ Tower.stage _ hx, Set.disjoint_left.mp hB6_disj_r3 hx⟩)
        let V_3 (i₃ : (dec.r₃ i₁d i₂).Outlet) : Set M :=
          ⋃ (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet)
            (o : (dec.r₆ i₁d i₂ i₃ i₄ i₅).Outlet), V_o i₂ i₃ i₄ i₅ o
        have hV3_cl (i₃) : IsClosed (V_3 i₃) :=
          isClosed_iUnion_of_finite fun i₄ => isClosed_iUnion_of_finite fun i₅ =>
            isClosed_iUnion_of_finite fun o => hVo_cl i₂ i₃ i₄ i₅ o
        have hV3_disj_r3 (i₃) : Disjoint (V_3 i₃) (T6.Φ '' (dec.r₃ i₁d i₂).support) :=
          disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
            (hVo_anc i₂ i₃ i₄ i₅ o).mono_right (image_mono (subset_union_right.trans (subset_union_left.trans
              (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
        have hV3_disj_sib (i₃ i₃') (hne : i₃ ≠ i₃') : Disjoint (V_3 i₃) (T6.Φ '' (dec.h₃ i₁d i₂ i₃').support) :=
          disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
            (hVo_anc i₂ i₃ i₄ i₅ o).mono_right (image_mono ((subset_iUnion (fun x : {x // x ≠ i₃} =>
              (dec.h₃ i₁d i₂ x.1).support) ⟨i₃', hne.symm⟩).trans (subset_union_right.trans
                (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
        have hZext_h2 : T6.Φ '' (Tower.attach (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)).support ⊆ T6.baseCarrier :=
          (image_mono (dec.eq₃ i₁d i₂ ▸ Tower.child_subset _ i₂)).trans hZext_h1
        rw [dec.eq₃ i₁d i₂] at hU₂_int hh₂_W ⊢
        exact uniEng_m2_lift_oaiTower_step (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)
          (by obtain ⟨x⟩ := dec.ne₃ i₁d i₂; exact ⟨x.1, x.2⟩) ha₃ T6.openW T6.smooth T6.regular T6.injective
          hh₂_W hW_K hU₂_o (hU₂_sub.trans hUW) hU₂_int hK_cl hK_disj_r3 hZext_h2 V_3 hV3_cl hV3_disj_r3 hV3_disj_sib
          (fun i₃ U₃ hU₃_o hU₃_sub hU₃_int _ =>
            uniEng_m2_lift_stage3_child_inner T6 dec i₁d i₂ i₃ hU₃_o (hU₃_sub.trans (hU₂_sub.trans hUW)) hU₃_int
              hK_cl hK_rest2 (hK_real i₂) (C_out i₂ i₃) (hOut_collar i₂ i₃) (hOut_open_disj_base i₂ i₃)
              (hOut_v1ne_disj_Kcaps i₂ i₃) (ρ_v i₂ i₃) (V_o i₂ i₃) (hρv0 i₂ i₃) (hVo_cl i₂ i₃)
              (hVo_open i₂ i₃) (hVo_anc i₂ i₃)))
      hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  refine ⟨ρ_max, K_body, K_ext, hρ0, hKb_cpt, hKb_sub, hKe_cpt,
    hKe_V.trans (iUnion_mono fun i₂ => iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ =>
      iUnion_mono fun o => hVo_rng i₂ i₃ i₄ i₅ o),
    hKe_Z, hGen⟩

end M2ChildLifts

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.uniEng_m2_lift_stage2_child_extCollar
#print axioms Poincare4DModern.Core.uniEng_m2_lift_stage1_child_extCollar
