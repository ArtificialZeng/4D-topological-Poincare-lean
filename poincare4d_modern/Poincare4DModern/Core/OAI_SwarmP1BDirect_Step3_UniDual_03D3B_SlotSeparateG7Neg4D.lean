import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D1_PushDownToStage34D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D3A_NegGenPos4D

/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 3D3B:
# Global Slot-Budgeted Separation of `G₇⁻` at Exact `(36, 120)` Mixed-Chain Radius
(`OAI_SwarmP1BDirect_Step3_UniDual_03D3B_SlotSeparateG7Neg4D`)

Executes the complete Half-2 negative-side separation for any `P2 : P1BStep3Prop181Step2Data D H5`:
1. Computes the purely geometric finite slot budget `M_slots s` per `(-)`-side Stage-3 handle
   from `(12, 40)` mixed-room overlaps `CandPairs s` (zero circularity!).
2. Calls `p1bStep3_uniDual_03C2B_build_half2_slots_and_Fplus P2 M_slots` to obtain final globally
   pairwise-disjoint `(+)`-side caps `H.F7_pos` at `(3, 10)` and `M_slots s` live height-2 dual
   slots `H.slots s q` on every `(-)`-side Stage-3 handle `s`.
3. Perturbs `P2.G7_neg → G0` into global mutual general position inside `(12, 40)` avoiding the
   closed set `Z_pos := ⋃ H.F7_pos ∪ ⋃ H.slots` via `p1bStep3_uniDual_03D3A_neg_global_genPos`.
4. Runs countable `Nat.rec` over `n : ℕ` (enumerating `NegIdx`), separating every earlier
   colliding `a` (`enum a < n`) from untouched `G0 b` (`enum b = n`) via dual-relaxed push-down
   (`03D1`) + live-slot Stage-3 clearing (`03D2`), creating ZERO new cross-edges and keeping every
   disk strictly within `(12, 40) + 2·(12, 40) = (36, 120)`.
5. Stabilizes every `a` after finitely many steps to produce globally pairwise-disjoint `F7_neg`
   disjoint from all `H.F7_pos`, all `baseCarrier`, and `OG.obstacleWExt` within `(36, 120)`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section UniDual03D3BHelpers

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Map each `(-)`-side Stage-6 terminal index `a = ⟨k, t⁻⟩` to its owning `(-)`-side Stage-3 handle. -/
def p1bStep3_uniDual_03D3B_handleOf (P2 : P1BStep3Prop181Step2Data D H5)
    (a : P1BStep3UniDual03D3ANegIdx P2) : P1BStep3UniDualMinusStage3Idx P2 :=
  let σ := (P2.dec₂ a.1).terminalToSigma a.2.1
  ⟨a.1, σ.1.1, ⟨σ.1.2.1, a.2.2⟩⟩

/-- Every Stage-6 terminal boundary circle of `T6` is disjoint from every Stage-3 surface `r₃.image`. -/
lemma p1bStep3_uniDual_03D3B_termBdy_disj_r3
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (u : T6.tower.Terminal) :
    Disjoint (T6.tower.terminalBoundary u).support (dec.r₃ i₁ i₂).surface.image := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have hsub_h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
    congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
  have hR3_sub_h2 : (dec.r₃ i₁ i₂).surface.image ⊆ (dec.h₂ i₁ i₂).support :=
    congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ ((dec.r₃ i₁ i₂).body.trans (Tower.stage _))
  have hu_eq : u = dec.terminalToSigma.symm (dec.terminalToSigma u) := (dec.terminalToSigma.symm_apply_apply u).symm
  have hsupp : (T6.tower.terminalBoundary u).support =
      ((dec.stage6 (dec.terminalToSigma u).1).outletCircle (dec.terminalToSigma u).2).support := by
    conv_lhs => rw [hu_eq, dec.terminalBoundary_symm]
    rcases dec.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    have ha2' : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
    have ha3' : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have ha6' : (Tower.attach (dec.r₆ a₁ a₂ a₃ a₄ a₅) (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha5'.sub a₅
    exact (ha6'.entry ao).framedCircle_image_eq
  rw [hsupp]
  rcases dec.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
  dsimp only [SixLevelTowerDecomp.stage6]
  have ha2' : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
  have ha3' : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha2'.sub a₂
  have ha4' : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
  have ha5' : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
  have h_int5 : ((dec.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
    ((dec.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
      (subset_union_left.trans (congrArg Tower.interiorSupport (dec.eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
  have h_int4 : (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₅ a₁ a₂ a₃ a₄) ▸ ((dec.h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha5'.inside a₅))
  have h_int3 : (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (dec.h₃ a₁ a₂ a₃).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₄ a₁ a₂ a₃) ▸ ((dec.h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha4'.inside a₄))
  have h_int2 : (dec.h₃ a₁ a₂ a₃).interiorSupport ⊆ (dec.h₂ a₁ a₂).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₃ a₁ a₂) ▸ ((dec.h₃ a₁ a₂ a₃).nostrict.trans (ha3'.inside a₃))
  have h_int1 : (dec.h₂ a₁ a₂).interiorSupport ⊆ (dec.h₁ a₁).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₂ a₁) ▸ ((dec.h₂ a₁ a₂).nostrict.trans (ha2'.inside a₂))
  by_cases h1 : a₁ = i₁
  · subst h1
    by_cases h2 : a₂ = i₂
    · subst h2
      exact (ha₃.interior_disjoint a₃).mono ((h_int5.trans h_int4).trans h_int3) (dec.r₃ a₁ a₂).body
    · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) hR3_sub_h2
  · exact (ha₁.sibling_interior_disjoint h1).mono
      ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1) (hR3_sub_h2.trans hsub_h2)

/-- `T6.baseCarrier \ T6.Φ '' r₃.regularInterior` is compact (hence closed) in `M`. -/
lemma p1bStep3_uniDual_03D3B_base_sdiff_r3Reg_isCompact
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (hCol : ∀ i₁ : dec.r₁.Outlet,
      Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).support))
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    let r₃ := dec.r₃ i₁ i₂
    IsCompact (T6.baseCarrier \ T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
  classical
  intro r₃
  have : Finite dec.r₁.Outlet := inferInstance
  have : Finite (dec.r₂ i₁).Outlet := inferInstance
  have : Finite r₃.Outlet := inferInstance
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  let S_out3 : Set complexTwoSpace :=
    dec.r₁.surface.image ∪ (⋃ j₁ : {j : dec.r₁.Outlet // j ≠ i₁}, (dec.h₁ j₁.1).support) ∪
    (dec.r₂ i₁).surface.image ∪ (⋃ j₂ : {j : (dec.r₂ i₁).Outlet // j ≠ i₂}, (dec.h₂ i₁ j₂.1).support)
  let S_h3 : Set complexTwoSpace := ⋃ i₃ : r₃.Outlet, (dec.h₃ i₁ i₂ i₃).support
  let S_r3_nonReg : Set complexTwoSpace :=
    r₃.surface.attachingBoundary.support ∪ (r₃.surface.parametrization '' r₃.surface.sites.axisCircles)
  let K_c : Set complexTwoSpace := S_out3 ∪ S_h3 ∪ S_r3_nonReg ∪ T6.L
  have hT_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
  have h1_sub : (dec.h₁ i₁).support ⊆ T6.tower.support :=
    congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
  have h2_sub : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
    congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
  have hR3_sub_h2 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support :=
    congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ (r₃.body.trans (Tower.stage _))
  have hR3_W : r₃.surface.image ⊆ T6.W := ((hR3_sub_h2.trans h2_sub).trans h1_sub).trans hT_W
  have hKc_sub : K_c ⊆ T6.tower.support ∪ T6.L := by
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) subset_union_right
    · refine (union_subset (union_subset (union_subset
        ((dec.r₁.body.trans (congrArg Tower.support dec.eq₁ ▸ Tower.stage _)))
        (iUnion_subset fun j => congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ j.1))
        (((dec.r₂ i₁).body.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.stage _)).trans h1_sub))
        (iUnion_subset fun j => (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ j.1).trans h1_sub)).trans subset_union_left
    · exact (iUnion_subset fun i₃ => ((congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ i₃).trans h2_sub).trans h1_sub).trans subset_union_left
    · refine (union_subset r₃.surface.attachingBoundary_subset_image
        (image_mono fun _ hx => (r₃.surface.sites.axisCircles_subset_interior hx).1)).trans
        (((hR3_sub_h2.trans h2_sub).trans h1_sub).trans subset_union_left)
  have hKc_W : K_c ⊆ T6.W := hKc_sub.trans T6.base_sub
  have hReg_sub_h2int : r₃.surface.parametrization '' r₃.surface.sites.regularInterior ⊆ (dec.h₂ i₁ i₂).interiorSupport := by
    refine (image_mono (fun _ hx => hx.1)).trans ?_
    rw [← r₃.surface.interiorImage_eq_image]
    exact congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hReg_sub_h1int : r₃.surface.parametrization '' r₃.surface.sites.regularInterior ⊆ (dec.h₁ i₁).interiorSupport :=
    hReg_sub_h2int.trans (congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ ((dec.h₂ i₁ i₂).nostrict.trans (ha₂.inside i₂)))
  have hReg_sub_r3 : r₃.surface.parametrization '' r₃.surface.sites.regularInterior ⊆ r₃.surface.image :=
    image_mono fun _ hx => hx.1.1
  have hReg_disj_Kc : Disjoint (T6.Φ '' K_c ∪ range T6.collar.collarMap)
      (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
    have hR3_h1 : r₃.surface.parametrization '' r₃.surface.sites.regularInterior ⊆ (dec.h₁ i₁).support :=
      (hReg_sub_r3.trans hR3_sub_h2).trans h2_sub
    refine Disjoint.union_left ?_ ((hCol i₁).mono subset_union_left (image_mono hR3_h1))
    rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ ⟨y, hyReg, hEq⟩
    by_cases hxL : x ∈ T6.L
    · exact Set.disjoint_left.mp (hCol i₁) (Or.inr ⟨x, hxL, rfl⟩) (hEq ▸ mem_image_of_mem _ (hR3_h1 hyReg))
    · have hxy : x = y := T6.injective (hKc_W hxK) (hR3_W (hReg_sub_r3 hyReg)) hEq.symm
      subst hxy
      rcases hyReg with ⟨a, ha_reg, rfl⟩
      rcases hxK with ((hOut | hH3) | hNR) | hL
      · rcases hOut with ((h1 | h1s) | h2) | h2s
        · exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) (hReg_sub_h1int ⟨a, ha_reg, rfl⟩) (dec.r₁.body h1)
        · rcases mem_iUnion.mp h1s with ⟨j₁, hj₁⟩
          exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint j₁.2.symm) (hReg_sub_h1int ⟨a, ha_reg, rfl⟩) hj₁
        · exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) (hReg_sub_h2int ⟨a, ha_reg, rfl⟩) ((dec.r₂ i₁).body h2)
        · rcases mem_iUnion.mp h2s with ⟨j₂, hj₂⟩
          exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint j₂.2.symm) (hReg_sub_h2int ⟨a, ha_reg, rfl⟩) hj₂
      · rcases mem_iUnion.mp hH3 with ⟨i₃, hi₃⟩
        by_cases hbd : r₃.surface.parametrization a ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support
        · have hout : r₃.surface.parametrization a ∈ (r₃.outletCircle i₃).support :=
            (ha₃.entry i₃).framedCircle_image_eq ▸ hbd
          rw [TowerStage.outletCircle, (r₃.surface.outgoingBoundary i₃.1).image_eq_range_circle] at hout
          rcases hout with ⟨v, hv⟩; rw [r₃.surface.circle_outgoingBoundary i₃.1] at hv
          have ha_ax := r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v
          have ha_eq := r₃.surface.embeddingOn_parametrization.injOn
            (r₃.surface.sites.axisCircles_subset_interior ha_ax).1 ha_reg.1.1 hv
          exact ha_reg.2 (ha_eq ▸ ha_ax)
        · exact Set.disjoint_left.mp (ha₃.interior_disjoint i₃) ⟨hi₃, hbd⟩ (r₃.body (mem_image_of_mem _ ha_reg.1.1))
      · rcases hNR with hbdy | ⟨b, hb_ax, hbEq⟩
        · have hint : r₃.surface.parametrization a ∈ r₃.surface.interiorImage :=
            r₃.surface.interiorImage_eq_image ▸ ⟨a, ha_reg.1, rfl⟩
          exact hint.2 hbdy
        · have hab := r₃.surface.embeddingOn_parametrization.injOn
            (r₃.surface.sites.axisCircles_subset_interior hb_ax).1 ha_reg.1.1 hbEq
          exact ha_reg.2 (hab ▸ hb_ax)
      · exact hxL hL
  have hEq_set : T6.baseCarrier \ T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) =
      T6.Φ '' K_c ∪ range T6.collar.collarMap := by
    ext y; constructor
    · rintro ⟨hyB, hyNR⟩
      rcases hyB with ⟨x, hxTL, rfl⟩ | hcol
      · left; refine ⟨x, ?_, rfl⟩
        rcases hxTL with hxT | hxL
        · have h1 : T6.tower.support = dec.r₁.surface.image ∪
              (⋃ j : dec.r₁.Outlet, if j ≠ i₁ then (dec.h₁ j).support else ∅) ∪ (dec.h₁ i₁).support :=
            congrArg Tower.support dec.eq₁ ▸ p1bStep3_uncapped_support_split i₁
          have h2 : (dec.h₁ i₁).support = (dec.r₂ i₁).surface.image ∪
              (⋃ j : (dec.r₂ i₁).Outlet, if j ≠ i₂ then (dec.h₂ i₁ j).support else ∅) ∪ (dec.h₂ i₁ i₂).support :=
            congrArg Tower.support (dec.eq₂ i₁) ▸ p1bStep3_uncapped_support_split i₂
          have h3 : (dec.h₂ i₁ i₂).support = r₃.surface.image ∪ S_h3 := by
            rw [dec.eq₃ i₁ i₂, Tower.support]; ext z; simp [TowerStage.support, TowerStage.capInteriors, r₃, S_h3]
          rw [h1] at hxT
          rcases hxT with (hr1 | hs1) | hh1
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr1)))))
          · rcases mem_iUnion.mp hs1 with ⟨j₁, hj₁⟩
            split_ifs at hj₁ with hne
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₁, hne⟩, hj₁⟩))))))
            · exact hj₁.elim
          · rw [h2] at hh1
            rcases hh1 with (hr2 | hs2) | hh2
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr2))))
            · rcases mem_iUnion.mp hs2 with ⟨j₂, hj₂⟩
              split_ifs at hj₂ with hne
              · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₂, hne⟩, hj₂⟩))))
              · exact hj₂.elim
            · rw [h3] at hh2
              rcases hh2 with ⟨a, ha_s, rfl⟩ | hh3
              · by_cases ha_ax : a ∈ r₃.surface.sites.axisCircles
                · exact Or.inl (Or.inr (Or.inr ⟨a, ha_ax, rfl⟩))
                · by_cases ha_int : a ∈ r₃.surface.sites.interior
                  · exact (hyNR ⟨_, ⟨a, ⟨ha_int, ha_ax⟩, rfl⟩, rfl⟩).elim
                  · refine Or.inl (Or.inr (Or.inl ?_))
                    by_contra hnb
                    have hint : r₃.surface.parametrization a ∈ r₃.surface.interiorImage := ⟨⟨a, ha_s, rfl⟩, hnb⟩
                    rw [r₃.surface.interiorImage_eq_image] at hint
                    rcases hint with ⟨a', ha'_i, haEq⟩
                    exact ha_int (r₃.surface.embeddingOn_parametrization.injOn ha_s ha'_i.1 haEq.symm ▸ ha'_i)
              · exact Or.inl (Or.inl (Or.inr hh3))
        · exact Or.inr hxL
      · exact Or.inr hcol
    · intro hy
      refine ⟨?_, Set.disjoint_left.mp hReg_disj_Kc hy⟩
      rcases hy with ⟨x, hxK, rfl⟩ | hcol
      · exact Or.inl ⟨x, hKc_sub hxK, rfl⟩
      · exact Or.inr hcol
  rw [hEq_set]
  have hax_sub : r₃.surface.sites.axisCircles ⊆ r₃.surface.sites.surface :=
    fun _ hx => (r₃.surface.sites.axisCircles_subset_interior hx).1
  have hKc_cpt : IsCompact K_c :=
    (((((dec.r₁.surface.isCompact_image.union
        (isCompact_iUnion fun (j : {j : dec.r₁.Outlet // j ≠ i₁}) => (dec.h₁ j.1).compact_support)).union
        (dec.r₂ i₁).surface.isCompact_image).union
        (isCompact_iUnion fun (j : {j : (dec.r₂ i₁).Outlet // j ≠ i₂}) => (dec.h₂ i₁ j.1).compact_support)).union
        (isCompact_iUnion fun (i₃ : r₃.Outlet) => (dec.h₃ i₁ i₂ i₃).compact_support)).union
      (r₃.surface.attachingBoundary.isCompact_image.union
        (r₃.surface.sites.isCompact_axisCircles.image_of_continuousOn
          (r₃.surface.continuousOn_parametrization.mono hax_sub)))).union T6.compactL
  exact (hKc_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono hKc_W)).union
    (isCompact_range T6.collar.isEmbedding.continuous)

/-- Any live slot on another Stage-3 handle `s' ≠ s` avoids `r₃(s).surface.image ∪ ⋃ i₃, h₃(s, i₃).support`. -/
lemma p1bStep3_uniDual_03D3B_otherHandleSlot_disj
    {P2 : P1BStep3Prop181Step2Data D H5} {M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ}
    (H : P1BStep3UniDualHalf2SlotsPkg P2 M_slots)
    {s' s : P1BStep3UniDualMinusStage3Idx P2} (hne : s' ≠ s)
    (S' : P1BStep3UniDualHandleSlot (H.env s')) :
    let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
    Disjoint S'.closedCarrier
      (T6.Φ '' (dec.r₃ i₁ i₂).surface.image ∪
        ⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) := by
  intro T6 dec i₁ i₂
  have hSub_h2 : (dec.r₃ i₁ i₂).surface.image ∪ (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, (dec.h₃ i₁ i₂ i₃).support) ⊆
      (dec.h₂ i₁ i₂).support := by
    rw [dec.eq₃ i₁ i₂, Tower.support]
    exact union_subset ((dec.r₃ i₁ i₂).body.trans subset_union_left) subset_union_right
  have hSub_h1 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
    congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
  have hSub_T : (dec.h₂ i₁ i₂).support ⊆ T6.tower.support :=
    hSub_h1.trans (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁)
  have hSub_base : T6.Φ '' (dec.r₃ i₁ i₂).surface.image ∪
      (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ⊆ T6.baseCarrier := by
    refine union_subset ((image_mono ((subset_union_left.trans hSub_h2).trans hSub_T)).trans
        ((image_mono subset_union_left).trans subset_union_left))
      (iUnion_subset fun i₃ => (image_mono (((subset_iUnion _ i₃).trans subset_union_right).trans
        (hSub_h2.trans hSub_T))).trans ((image_mono subset_union_left).trans subset_union_left))
  by_cases hl : s'.1 = s.1
  · rcases s' with ⟨l', j₁, ⟨j₂, hj₂⟩⟩; rcases s with ⟨l, i₁', ⟨i₂', hi₂'⟩⟩
    dsimp only at hl; subst hl
    have hT6_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
    have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
    have ha₂ : (Tower.attach (dec.r₂ j₁) (dec.h₂ j₁)).Admissible := dec.eq₂ j₁ ▸ ha₁.sub j₁
    have hdisj_nr := p1bStep3_uniDual_03D2_slot_disj_base_nonReg S'
    rw [Set.disjoint_left]; intro y hyS hyT
    have hy_in_reg : y ∈ T6.Φ '' ((dec.r₃ j₁ j₂).surface.parametrization '' (dec.r₃ j₁ j₂).surface.sites.regularInterior) := by
      by_contra hnr
      exact Set.disjoint_left.mp hdisj_nr hyS ⟨hSub_base hyT, hnr⟩
    rcases hy_in_reg with ⟨x, hxReg, rfl⟩
    have hx_h2int : x ∈ (dec.h₂ j₁ j₂).interiorSupport := by
      rcases hxReg with ⟨a, ha, rfl⟩
      have hi : (dec.r₃ j₁ j₂).surface.parametrization a ∈ (dec.r₃ j₁ j₂).surface.interiorImage :=
        (dec.r₃ j₁ j₂).surface.interiorImage_eq_image ▸ ⟨a, ha.1, rfl⟩
      exact (congrArg Tower.interiorSupport (dec.eq₃ j₁ j₂) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))) hi
    have hx_h1int : x ∈ (dec.h₁ j₁).interiorSupport :=
      (congrArg Tower.interiorSupport (dec.eq₂ j₁) ▸ ((dec.h₂ j₁ j₂).nostrict.trans (ha₂.inside j₂))) hx_h2int
    have hx_W : x ∈ T6.W :=
      hT6_W ((congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ j₁) hx_h1int.1)
    have hy_in_h2 : ∃ z ∈ (dec.h₂ i₁' i₂').support, T6.Φ z = T6.Φ x := by
      rcases hyT with ⟨z, hz, hzEq⟩ | hu
      · exact ⟨z, hSub_h2 (Or.inl hz), hzEq⟩
      · rcases mem_iUnion.mp hu with ⟨i₃, z, hz, hzEq⟩
        exact ⟨z, hSub_h2 (Or.inr (mem_iUnion.mpr ⟨i₃, hz⟩)), hzEq⟩
    rcases hy_in_h2 with ⟨z, hz, hzEq⟩
    have hzx : z = x := T6.injective (hT6_W (hSub_T hz)) hx_W hzEq
    subst hzx
    by_cases h1 : j₁ = i₁'
    · subst h1
      have h2 : j₂ ≠ i₂' := fun h => hne (by subst h; rfl)
      exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint h2) hx_h2int hz
    · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint h1) hx_h1int (hSub_h1 hz)
  · exact (H.U_dual_foreign_base s' s.1 hl).mono S'.closedCarrier_sub_U hSub_base

/-- Any outlet disk `F` on `(P2.T6₂ m, u)` with `open_own` + `foreign_base` is disjoint from
`T6_l.Φ '' r₃.surface.image` AND (if `⟨m, u⟩ ≠ ⟨l, s⟩`) from the dual-relaxed `hK_base` set of `03D1`! -/
lemma p1bStep3_uniDual_03D3B_disk_disj_r3_and_hKbase
    (P2 : P1BStep3Prop181Step2Data D H5)
    {m : OG.κ} {u : (P2.T6₂ m).tower.Terminal}
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ m).tower.terminalBoundary u) (P2.T6₂ m).Φ ((P2.T6₂ m).D_o u) ((P2.T6₂ m).U_mod u))
    (hopen : ∀ v : Euc2, ‖v‖ < 1 →
      F.disc.disc.extMap (euc2ProdToEuc4 (v, 0)) ∉ (P2.T6₂ m).baseCarrier)
    (hfor : ∀ l', m ≠ l' → Disjoint (range F.disc.disc.core) (P2.T6₂ l').baseCarrier)
    {l : OG.κ} (s : (P2.T6₂ l).tower.Terminal) :
    let dec := P2.dec₂ l; let σ := dec.terminalToSigma s
    let i₁ := σ.1.1; let i₂ := σ.1.2.1; let i₃ := σ.1.2.2.1
    let r₃ := dec.r₃ i₁ i₂
    Disjoint (range F.disc.disc.core) ((P2.T6₂ l).Φ '' r₃.surface.image) ∧
    ((⟨m, u⟩ : Σ k, (P2.T6₂ k).tower.Terminal) ≠ ⟨l, s⟩ →
      Disjoint (range F.disc.disc.core)
        (((P2.T6₂ l).Φ '' (dec.h₃ i₁ i₂ i₃).support \
          (P2.T6₂ l).Φ '' (⋃ (w : (P2.T6₂ l).tower.Terminal) (_ : w ≠ s),
            ((P2.T6₂ l).tower.terminalBoundary w).support)) ∪
          (P2.T6₂ l).Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles))) := by
  intro dec σ i₁ i₂ i₃ r₃
  have hT_W : (P2.T6₂ l).tower.support ⊆ (P2.T6₂ l).W := subset_union_left.trans (P2.T6₂ l).base_sub
  have h1_sub : (dec.h₁ i₁).support ⊆ (P2.T6₂ l).tower.support :=
    congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
  have h2_sub : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
    congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
  have hR3_T : r₃.surface.image ⊆ (P2.T6₂ l).tower.support :=
    ((congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ (r₃.body.trans (Tower.stage _))).trans h2_sub).trans h1_sub
  have hH3_T : (dec.h₃ i₁ i₂ i₃).support ⊆ (P2.T6₂ l).tower.support :=
    ((congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ i₃).trans h2_sub).trans h1_sub
  have hR3_base : (P2.T6₂ l).Φ '' r₃.surface.image ⊆ (P2.T6₂ l).baseCarrier :=
    (image_mono (hR3_T.trans subset_union_left)).trans subset_union_left
  have hH3_base : (P2.T6₂ l).Φ '' (dec.h₃ i₁ i₂ i₃).support ⊆ (P2.T6₂ l).baseCarrier :=
    (image_mono (hH3_T.trans subset_union_left)).trans subset_union_left
  have hAx_sub : r₃.surface.parametrization '' r₃.surface.sites.axisCircles ⊆ r₃.surface.image :=
    image_mono fun _ hx => (r₃.surface.sites.axisCircles_subset_interior hx).1
  have hDisj_r3 : Disjoint (range F.disc.disc.core) ((P2.T6₂ l).Φ '' r₃.surface.image) := by
    by_cases hml : m = l
    · subst hml; rw [Set.disjoint_left]; rintro _ ⟨v, rfl⟩ hr3
      by_cases hv : ‖(v : Euc2)‖ < 1
      · have hcore : F.disc.disc.core v = F.disc.disc.extMap (euc2ProdToEuc4 (v.1, 0)) :=
          (F.disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hopen v.1 hv (hcore ▸ hR3_base hr3)
      · have hv1 : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv)
        have hbdy : F.disc.disc.core v ∈ (P2.T6₂ m).Φ '' ((P2.T6₂ m).tower.terminalBoundary u).support := by
          rw [← p1bStep3_outletDisk_core_bdy_eq F]; exact ⟨v, hv1, rfl⟩
        rcases hbdy with ⟨x, hx, hxEq⟩; rcases hr3 with ⟨y, hy, hyEq⟩
        have hxy := (P2.T6₂ m).injective (hT_W ((P2.T6₂ m).tower.outlet_subset u hx)) (hT_W (hR3_T hy)) (hxEq.trans hyEq.symm)
        exact Set.disjoint_left.mp (p1bStep3_uniDual_03D3B_termBdy_disj_r3 (P2.T6₂ m) dec i₁ i₂ u) hx (hxy ▸ hy)
    · exact (hfor l hml).mono_right hR3_base
  refine ⟨hDisj_r3, fun hne => Disjoint.union_right ?_ (hDisj_r3.mono_right (image_mono hAx_sub))⟩
  by_cases hml : m = l
  · subst hml
    have hus : u ≠ s := fun h => hne (by subst h; rfl)
    rw [Set.disjoint_left]; rintro _ ⟨v, rfl⟩ ⟨hh3, hnB⟩
    by_cases hv : ‖(v : Euc2)‖ < 1
    · have hcore : F.disc.disc.core v = F.disc.disc.extMap (euc2ProdToEuc4 (v.1, 0)) :=
        (F.disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hopen v.1 hv (hcore ▸ hH3_base hh3)
    · have hv1 : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv)
      have hbdy : F.disc.disc.core v ∈ (P2.T6₂ m).Φ '' ((P2.T6₂ m).tower.terminalBoundary u).support := by
        rw [← p1bStep3_outletDisk_core_bdy_eq F]; exact ⟨v, hv1, rfl⟩
      rcases hbdy with ⟨x, hx, hxEq⟩
      exact hnB ⟨x, mem_iUnion₂.mpr ⟨u, hus, hx⟩, hxEq⟩
  · exact (hfor l hml).mono_right (sdiff_subset.trans hH3_base)

end UniDual03D3BHelpers

section UniDual03D3BSeparation

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Outer induction state at step `n : ℕ` for countable slot-budgeted negative-disk separation. -/
private structure UniDual03D3BState
    (P2 : P1BStep3Prop181Step2Data D H5)
    {M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ}
    (H : P1BStep3UniDualHalf2SlotsPkg P2 M_slots)
    (G0 : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
    (enum : P1BStep3UniDual03D3ANegIdx P2 → ℕ)
    (pairOfSlot : ∀ s : P1BStep3UniDualMinusStage3Idx P2, Fin (M_slots s) →
      P1BStep3UniDual03D3ANegIdx P2 × P1BStep3UniDual03D3ANegIdx P2)
    (n : ℕ) where
  G_cur : ∀ a : P1BStep3UniDual03D3ANegIdx P2,
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1)
  curSlot : ∀ s : P1BStep3UniDualMinusStage3Idx P2, Fin (M_slots s) → P1BStep3UniDualHandleSlot (H.env s)
  slot_α : ∀ s q, (curSlot s q).α_slot = (H.slots s q).α_slot
  slot_sub : ∀ s q, (curSlot s q).closedCarrier ⊆ (H.slots s q).closedCarrier
  fin_dp : ∀ a, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G_cur a).disc.disc.core p.1 = (G_cur a).disc.disc.core p.2}.Finite
  open_own : ∀ a (u : Euc2), ‖u‖ < 1 →
    (G_cur a).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier
  foreign_base : ∀ a l, a.1 ≠ l → Disjoint (range (G_cur a).disc.disc.core) (P2.T6₂ l).baseCarrier
  obs_clear : ∀ a, Disjoint (range (G_cur a).disc.disc.core) OG.obstacleWExt
  disj_pos : ∀ a (p : P1BStep3UniDual03D3APosIdx P2),
    Disjoint (range (G_cur a).disc.disc.core) (range (H.F7_pos p.1 p.2).disc.disc.core)
  disj_live : ∀ a s q, n ≤ enum (pairOfSlot s q).2 →
    Disjoint (range (G_cur a).disc.disc.core) (curSlot s q).closedCarrier
  mixed : ∀ a x, x ∈ range (G_cur a).disc.disc.core →
    P1BStep3MixedChain r ε 36 120 x ((P2.T6₂ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)
  untouched : ∀ c, n ≤ enum c → G_cur c = G0 c.1 c.2
  sep_lt : ∀ a₁ a₂, enum a₁ < n → enum a₂ < n → a₁ ≠ a₂ →
    Disjoint (range (G_cur a₁).disc.disc.core) (range (G_cur a₂).disc.disc.core)
  hits_eq : ∀ a c, a ≠ c → n ≤ enum c →
    range (G_cur a).disc.disc.core ∩ range (G0 c.1 c.2).disc.disc.core =
      range (G0 a.1 a.2).disc.disc.core ∩ range (G0 c.1 c.2).disc.disc.core
  hits_pt : ∀ a c (u : ClosedD2), a ≠ c → n ≤ enum c →
    ((G_cur a).disc.disc.core u ∈ range (G0 c.1 c.2).disc.disc.core ∨
     (G0 a.1 a.2).disc.disc.core u ∈ range (G0 c.1 c.2).disc.disc.core) →
    (G_cur a).disc.disc.core u = (G0 a.1 a.2).disc.disc.core u
  hits_germ : ∀ a c (u : ClosedD2), a ≠ c → n ≤ enum c →
    (G0 a.1 a.2).disc.disc.core u ∈ range (G0 c.1 c.2).disc.disc.core →
    discCoreMap4D (G_cur a).disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (G0 a.1 a.2).disc.disc

/-- Inner-loop state at step `j ≤ k_n` while separating all `a ∈ A_n` from untouched `G0 b` (`enum b = n`). -/
private structure UniDual03D3BInnerState
    (P2 : P1BStep3Prop181Step2Data D H5)
    {M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ}
    (H : P1BStep3UniDualHalf2SlotsPkg P2 M_slots)
    (G0 : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
    (enum : P1BStep3UniDual03D3ANegIdx P2 → ℕ)
    (pairOfSlot : ∀ s : P1BStep3UniDualMinusStage3Idx P2, Fin (M_slots s) →
      P1BStep3UniDual03D3ANegIdx P2 × P1BStep3UniDual03D3ANegIdx P2)
    (n : ℕ) (b : P1BStep3UniDual03D3ANegIdx P2) {k_n : ℕ}
    (a_list : Fin k_n → P1BStep3UniDual03D3ANegIdx P2)
    (G_start : ∀ a : P1BStep3UniDual03D3ANegIdx P2,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1))
    (j : ℕ) where
  G_cur : ∀ a : P1BStep3UniDual03D3ANegIdx P2,
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1)
  curSlot : ∀ s : P1BStep3UniDualMinusStage3Idx P2, Fin (M_slots s) → P1BStep3UniDualHandleSlot (H.env s)
  slot_α : ∀ s q, (curSlot s q).α_slot = (H.slots s q).α_slot
  slot_sub : ∀ s q, (curSlot s q).closedCarrier ⊆ (H.slots s q).closedCarrier
  fin_dp : ∀ a, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G_cur a).disc.disc.core p.1 = (G_cur a).disc.disc.core p.2}.Finite
  open_own : ∀ a (u : Euc2), ‖u‖ < 1 →
    (G_cur a).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier
  foreign_base : ∀ a l, a.1 ≠ l → Disjoint (range (G_cur a).disc.disc.core) (P2.T6₂ l).baseCarrier
  obs_clear : ∀ a, Disjoint (range (G_cur a).disc.disc.core) OG.obstacleWExt
  disj_pos : ∀ a (p : P1BStep3UniDual03D3APosIdx P2),
    Disjoint (range (G_cur a).disc.disc.core) (range (H.F7_pos p.1 p.2).disc.disc.core)
  disj_live : ∀ a s q,
    ((s ≠ p1bStep3_uniDual_03D3B_handleOf P2 b ∧ n ≤ enum (pairOfSlot s q).2) ∨
     (s = p1bStep3_uniDual_03D3B_handleOf P2 b ∧
       (n < enum (pairOfSlot s q).2 ∨
        (enum (pairOfSlot s q).2 = n ∧ ∀ i : Fin k_n, i.1 < j → (pairOfSlot s q).1 ≠ a_list i)))) →
    Disjoint (range (G_cur a).disc.disc.core) (curSlot s q).closedCarrier
  mixed : ∀ a x, x ∈ range (G_cur a).disc.disc.core →
    P1BStep3MixedChain r ε 36 120 x ((P2.T6₂ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)
  untouched : ∀ c, n ≤ enum c → G_cur c = G0 c.1 c.2
  same_off_done : ∀ c, (∀ i : Fin k_n, i.1 < j → c ≠ a_list i) → G_cur c = G_start c
  sep_lt : ∀ a₁ a₂, enum a₁ < n → enum a₂ < n → a₁ ≠ a₂ →
    Disjoint (range (G_cur a₁).disc.disc.core) (range (G_cur a₂).disc.disc.core)
  sep_done_b : ∀ i : Fin k_n, i.1 < j →
    Disjoint (range (G_cur (a_list i)).disc.disc.core) (range (G0 b.1 b.2).disc.disc.core)
  hits_eq : ∀ a c, a ≠ c → n ≤ enum c →
    (c = b → ∀ i : Fin k_n, i.1 < j → a ≠ a_list i) →
    range (G_cur a).disc.disc.core ∩ range (G0 c.1 c.2).disc.disc.core =
      range (G0 a.1 a.2).disc.disc.core ∩ range (G0 c.1 c.2).disc.disc.core
  hits_pt : ∀ a c (u : ClosedD2), a ≠ c → n ≤ enum c →
    (c = b → ∀ i : Fin k_n, i.1 < j → a ≠ a_list i) →
    ((G_cur a).disc.disc.core u ∈ range (G0 c.1 c.2).disc.disc.core ∨
     (G0 a.1 a.2).disc.disc.core u ∈ range (G0 c.1 c.2).disc.disc.core) →
    (G_cur a).disc.disc.core u = (G0 a.1 a.2).disc.disc.core u
  hits_germ : ∀ a c (u : ClosedD2), a ≠ c → n ≤ enum c →
    (c = b → ∀ i : Fin k_n, i.1 < j → a ≠ a_list i) →
    (G0 a.1 a.2).disc.disc.core u ∈ range (G0 c.1 c.2).disc.disc.core →
    discCoreMap4D (G_cur a).disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (G0 a.1 a.2).disc.disc

set_option maxHeartbeats 1200000 in
/-- Single inner separation step `j → j + 1`: separates `a := a_list ⟨j, hj_lt⟩` from `G0 b`
via `03D1` (push off `G0 b` and down to `r₃_b`) + `03D2` (clear `r₃_b` using live slot `q_use`,
shrinking all remaining live slots `S_oth` on `s_b`). -/
private theorem uniDual_03D3B_innerStep
    (P2 : P1BStep3Prop181Step2Data D H5)
    {M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ}
    (H : P1BStep3UniDualHalf2SlotsPkg P2 M_slots)
    (G0 : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
    (hG0_open : ∀ k t (u : Euc2), ‖u‖ < 1 →
      (G0 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier)
    (hG0_for : ∀ k t l, k ≠ l → Disjoint (range (G0 k t).disc.disc.framing) (P2.T6₂ l).baseCarrier)
    (hG0_obs : ∀ k t, Disjoint (range (G0 k t).disc.disc.framing) OG.obstacleWExt)
    (hG0_Zpos : ∀ k t, Disjoint (range (G0 k t).disc.disc.framing)
      ((⋃ p : P1BStep3UniDual03D3APosIdx P2, range (H.F7_pos p.1 p.2).disc.disc.core) ∪
        ⋃ s : P1BStep3UniDualMinusStage3Idx P2, ⋃ q : Fin (M_slots s), (H.slots s q).closedCarrier))
    (hG0_mix12 : ∀ k t, range (G0 k t).disc.disc.framing ⊆ p1bStep3_uniDual_03D3A_mixedRoom P2.T6₂ k 12 40)
    (hG0_tr : ∀ a b : P1BStep3UniDual03D3ANegIdx P2, ∀ x y : ClosedD2, (a, x) ≠ (b, y) →
      (G0 a.1 a.2).disc.disc.core x = (G0 b.1 b.2).disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D (G0 a.1 a.2).disc.disc)
          (discCoreMap4D (G0 b.1 b.2).disc.disc) x.1 y.1 ≠ 0)
    (hG0_fin : ∀ a b : P1BStep3UniDual03D3ANegIdx P2,
      {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧
        (G0 a.1 a.2).disc.disc.core p.1 = (G0 b.1 b.2).disc.disc.core p.2}.Finite)
    (hG0_no3 : ∀ a b c : P1BStep3UniDual03D3ANegIdx P2, ∀ x y z : ClosedD2,
      (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
      (G0 a.1 a.2).disc.disc.core x = (G0 b.1 b.2).disc.disc.core y →
      (G0 a.1 a.2).disc.disc.core x ≠ (G0 c.1 c.2).disc.disc.core z)
    (hFpos_cl : IsClosed (⋃ p : P1BStep3UniDual03D3APosIdx P2, range (H.F7_pos p.1 p.2).disc.disc.core))
    (hSlots_lf : LocallyFinite (fun s : P1BStep3UniDualMinusStage3Idx P2 =>
      ⋃ q : Fin (M_slots s), (H.slots s q).closedCarrier))
    (hG0_lf : LocallyFinite (fun a : P1BStep3UniDual03D3ANegIdx P2 => range (G0 a.1 a.2).disc.disc.core))
    (enum : P1BStep3UniDual03D3ANegIdx P2 → ℕ)
    (pairOfSlot : ∀ s : P1BStep3UniDualMinusStage3Idx P2, Fin (M_slots s) →
      P1BStep3UniDual03D3ANegIdx P2 × P1BStep3UniDual03D3ANegIdx P2)
    (n : ℕ) (b : P1BStep3UniDual03D3ANegIdx P2) (hb_enum : enum b = n)
    {k_n : ℕ} (a_list : Fin k_n → P1BStep3UniDual03D3ANegIdx P2)
    (haList_inj : Injective a_list)
    (haList_mem : ∀ i : Fin k_n, enum (a_list i) < n ∧
      (range (G0 (a_list i).1 (a_list i).2).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core).Nonempty)
    (G_start : ∀ a : P1BStep3UniDual03D3ANegIdx P2,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1))
    (j : ℕ) (hj_lt : j < k_n)
    (q_use : Fin (M_slots (p1bStep3_uniDual_03D3B_handleOf P2 b)))
    (hquse_pair : pairOfSlot (p1bStep3_uniDual_03D3B_handleOf P2 b) q_use = (a_list ⟨j, hj_lt⟩, b))
    (cur : UniDual03D3BInnerState P2 H G0 enum pairOfSlot n b a_list G_start j) :
    Nonempty (UniDual03D3BInnerState P2 H G0 enum pairOfSlot n b a_list G_start (j + 1)) := by
  classical
  let NegI := P1BStep3UniDual03D3ANegIdx P2
  let PosI := P1BStep3UniDual03D3APosIdx P2
  let HdlI := P1BStep3UniDualMinusStage3Idx P2
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let Z_pos : Set M :=
    (⋃ p : PosI, range (H.F7_pos p.1 p.2).disc.disc.core) ∪
      ⋃ s : HdlI, ⋃ q : Fin (M_slots s), (H.slots s q).closedCarrier
  let s_b : HdlI := p1bStep3_uniDual_03D3B_handleOf P2 b
  let T6_b := P2.T6₂ b.1; let dec_b := P2.dec₂ b.1
  let σ_b := dec_b.terminalToSigma b.2.1
  let i₁_b := σ_b.1.1; let i₂_b := σ_b.1.2.1; let i₃_b := σ_b.1.2.2.1
  let r₃_b := dec_b.r₃ i₁_b i₂_b
  let idx : Fin k_n := ⟨j, hj_lt⟩
  let a : NegI := a_list idx
  have ha_mem := haList_mem idx
  have ha_lt : enum a < n := ha_mem.1
  have hab_ne : a ≠ b := fun h => ne_of_lt ha_lt (by rw [h, hb_enum])
  have hquse_live : (s_b ≠ s_b ∧ n ≤ enum (pairOfSlot s_b q_use).2) ∨
      (s_b = s_b ∧ (n < enum (pairOfSlot s_b q_use).2 ∨
        (enum (pairOfSlot s_b q_use).2 = n ∧ ∀ i : Fin k_n, i.1 < j → (pairOfSlot s_b q_use).1 ≠ a_list i))) := by
    right; refine ⟨rfl, Or.inr ⟨by rw [hquse_pair]; exact hb_enum, fun i hi hEq => ?_⟩⟩
    rw [hquse_pair] at hEq
    have := congrArg Fin.val (haList_inj hEq); dsimp [idx] at this; omega
  let OthFin : Finset (Fin (M_slots s_b)) :=
    Finset.univ.filter fun q =>
      n < enum (pairOfSlot s_b q).2 ∨
        (enum (pairOfSlot s_b q).2 = n ∧ ∀ i : Fin k_n, i.1 < j + 1 → (pairOfSlot s_b q).1 ≠ a_list i)
  have hOth_ne_use : ∀ q ∈ OthFin, q ≠ q_use := fun q hq hEq => by
    subst hEq
    rcases (Finset.mem_filter.mp hq).2 with hgt | ⟨_, hne⟩
    · rw [hquse_pair, hb_enum] at hgt; omega
    · exact hne idx (Nat.lt_succ_self j) (by rw [hquse_pair])
  have hOth_live : ∀ q ∈ OthFin,
      (s_b ≠ s_b ∧ n ≤ enum (pairOfSlot s_b q).2) ∨
      (s_b = s_b ∧ (n < enum (pairOfSlot s_b q).2 ∨
        (enum (pairOfSlot s_b q).2 = n ∧ ∀ i : Fin k_n, i.1 < j → (pairOfSlot s_b q).1 ≠ a_list i))) := fun q hq => by
    right; refine ⟨rfl, ?_⟩
    rcases (Finset.mem_filter.mp hq).2 with hgt | ⟨heq, hne⟩
    · exact Or.inl hgt
    · exact Or.inr ⟨heq, fun i hi => hne i (Nat.lt_succ_of_lt hi)⟩
  obtain ⟨M_oth, ⟨eOth⟩⟩ : ∃ M_oth : ℕ, Nonempty (Fin M_oth ≃ OthFin) :=
    ⟨OthFin.card, ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩⟩
  let S_use : P1BStep3UniDualHandleSlot (H.env s_b) := cur.curSlot s_b q_use
  let S_oth : Fin M_oth → P1BStep3UniDualHandleSlot (H.env s_b) := fun r => cur.curSlot s_b (eOth r).1
  -- Build closed protected set `K_other_core` (all `F7_pos`, all other-handle live slots, all other `G_cur c`!)
  have hGcur_lf : LocallyFinite (fun c : NegI => range (cur.G_cur c).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 36) (m_del := 120) (by omega) (by omega)
      (fun k t => range (cur.G_cur ⟨k, t⟩).disc.disc.core) (fun k t x hx => cur.mixed ⟨k, t⟩ x hx)
  let K_other_neg : Set M := ⋃ c : {c : NegI // c ≠ a ∧ c ≠ b}, range (cur.G_cur c.1).disc.disc.core
  have hKothNeg_cl : IsClosed K_other_neg :=
    (hGcur_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun c =>
      (isCompact_range (cur.G_cur c.1).disc.disc.core.continuous).isClosed
  let K_othHdl_slots : Set M :=
    ⋃ s' : {s' : HdlI // s' ≠ s_b}, ⋃ q : {q : Fin (M_slots s'.1) // n ≤ enum (pairOfSlot s'.1 q).2},
      (cur.curSlot s'.1 q.1).closedCarrier
  have hKothHdl_cl : IsClosed K_othHdl_slots := by
    have hlf_s : LocallyFinite (fun s' : {s' : HdlI // s' ≠ s_b} =>
        ⋃ q : {q : Fin (M_slots s'.1) // n ≤ enum (pairOfSlot s'.1 q).2},
          (cur.curSlot s'.1 q.1).closedCarrier) :=
      (hSlots_lf.comp_injective Subtype.val_injective).subset fun s' => by
        rintro y hy; rcases mem_iUnion.mp hy with ⟨q, hq⟩
        exact mem_iUnion.mpr ⟨q.1, cur.slot_sub s'.1 q.1 hq⟩
    exact hlf_s.isClosed_iUnion fun s' =>
      isClosed_iUnion_of_finite fun q => (cur.curSlot s'.1 q.1).isCompact_closedCarrier.isClosed
  let K_all_other : Set M :=
    (⋃ p : PosI, range (H.F7_pos p.1 p.2).disc.disc.core) ∪ K_othHdl_slots ∪ K_other_neg
  have hKall_cl : IsClosed K_all_other := (hFpos_cl.union hKothHdl_cl).union hKothNeg_cl
  let K_same_slots : Set M := S_use.closedCarrier ∪ ⋃ r : Fin M_oth, (S_oth r).closedCarrier
  have hKsame_cpt : IsCompact K_same_slots :=
    S_use.isCompact_closedCarrier.union (isCompact_iUnion fun r => (S_oth r).isCompact_closedCarrier)
  let K_prot : Set M := K_all_other ∪ K_same_slots
  have hKprot_cl : IsClosed K_prot := hKall_cl.union hKsame_cpt.isClosed
  -- Finite `X_keep`: all remaining intersections of `G0 a` with untouched `G0 c` (`n ≤ enum c`, `c ≠ b`)!
  let C_fut : Set NegI := {c : NegI | c ≠ a ∧ c ≠ b ∧ n ≤ enum c ∧
    (range (G0 a.1 a.2).disc.disc.core ∩ range (G0 c.1 c.2).disc.disc.core).Nonempty}
  have hCfut_fin : C_fut.Finite :=
    (p1bStep3_uniDual_03D3A_lf_inter_compact hG0_lf (isCompact_range (G0 a.1 a.2).disc.disc.core.continuous)).subset
      fun _ hc => hc.2.2.2.mono (by rw [inter_comm])
  let X_keep : Set M := ⋃ c ∈ C_fut, range (G0 a.1 a.2).disc.disc.core ∩ range (G0 c.1 c.2).disc.disc.core
  have hX_fin : X_keep.Finite := hCfut_fin.biUnion fun c hc => by
    refine ((hG0_fin a c).image (fun p : ClosedD2 × ClosedD2 => (G0 a.1 a.2).disc.disc.core p.1)).subset ?_
    rintro y ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    exact ⟨(u, v), ⟨fun h => hc.1 (congrArg Prod.fst h).symm, hv.symm⟩, rfl⟩
  have hX_sub_Kall : X_keep ⊆ K_all_other := by
    rintro y hy; rcases mem_iUnion₂.mp hy with ⟨c, hc, _, hyc⟩
    refine Or.inr (mem_iUnion.mpr ⟨⟨c, hc.1, hc.2.1⟩, ?_⟩)
    rw [cur.untouched c hc.2.2.1]; exact hyc
  have hX_disj_Gb : Disjoint X_keep (range (G0 b.1 b.2).disc.disc.core) := by
    rw [Set.disjoint_left]; rintro y hy ⟨w, hwEq⟩
    rcases mem_iUnion₂.mp hy with ⟨c, hc, ⟨u, huEq⟩, ⟨v, hvEq⟩⟩
    exact hG0_no3 a c b u v w (fun h => hc.1 (congrArg Prod.fst h).symm)
      (fun h => hab_ne (congrArg Prod.fst h)) (fun h => hc.2.1 (congrArg Prod.fst h))
      (huEq.trans hvEq.symm) (huEq.trans hwEq.symm)
  have hX_disj_baseB : Disjoint X_keep T6_b.baseCarrier := by
    rw [Set.disjoint_left]; rintro y hy hyB
    rcases mem_iUnion₂.mp hy with ⟨c, hc, ⟨u, huEq⟩, ⟨v, hvEq⟩⟩
    have hlt := (hG0_tr a c u v (fun h => hc.1 (congrArg Prod.fst h).symm) (huEq.trans hvEq.symm)).1
    by_cases hab1 : a.1 = b.1
    · have hcore : (G0 a.1 a.2).disc.disc.core u = (G0 a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        ((G0 a.1 a.2).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG0_open a.1 a.2 u.1 hlt (hcore ▸ huEq ▸ hab1 ▸ hyB)
    · exact Set.disjoint_left.mp (hG0_for a.1 a.2 b.1 hab1)
        ((G0 a.1 a.2).disc.disc.range_core_subset ⟨u, huEq⟩) hyB
  -- Check `hK_base` for `03D1`!
  let B_other_b : Set complexTwoSpace :=
    ⋃ (u : T6_b.tower.Terminal) (_ : u ≠ b.2.1), (T6_b.tower.terminalBoundary u).support
  have hKprot_base : Disjoint K_prot
      ((T6_b.Φ '' (dec_b.h₃ i₁_b i₂_b i₃_b).support \ T6_b.Φ '' B_other_b) ∪
       T6_b.Φ '' (r₃_b.surface.parametrization '' r₃_b.surface.sites.axisCircles)) := by
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) (Disjoint.union_left ?_ ?_)
    · refine disjoint_iUnion_left.mpr fun p =>
        (p1bStep3_uniDual_03D3B_disk_disj_r3_and_hKbase P2 (H.F7_pos p.1 p.2)
          (H.F7_pos_open_own p.1 p.2) (H.F7_pos_foreign_base p.1 p.2) b.2.1).2 fun hEq => by
            have h1 := congrArg Sigma.fst hEq; dsimp only at h1
            rcases p with ⟨kp, ⟨tp, htp⟩⟩; rcases b with ⟨kb, ⟨tb, htb⟩⟩
            dsimp only at h1; subst h1
            have h2 : tp = tb := by simpa using hEq
            subst h2; simp [htp] at htb
    · refine disjoint_iUnion_left.mpr fun s' => disjoint_iUnion_left.mpr fun q => ?_
      have hd := p1bStep3_uniDual_03D3B_otherHandleSlot_disj H s'.2 (cur.curSlot s'.1 q.1)
      refine hd.mono_right ?_
      rintro y (hy | hy)
      · exact Or.inr (mem_iUnion.mpr ⟨i₃_b, hy.1⟩)
      · rcases hy with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact Or.inl ⟨_, ⟨x, (r₃_b.surface.sites.axisCircles_subset_interior hx).1, rfl⟩, rfl⟩
    · refine disjoint_iUnion_left.mpr fun c =>
        (p1bStep3_uniDual_03D3B_disk_disj_r3_and_hKbase P2 (cur.G_cur c.1)
          (cur.open_own c.1) (cur.foreign_base c.1) b.2.1).2 fun hEq => c.2.2 (by
            rcases c with ⟨⟨kc, ⟨tc, htc⟩⟩, _, _⟩; rcases b with ⟨kb, ⟨tb, htb⟩⟩
            dsimp only at hEq; have h1 := congrArg Sigma.fst hEq; dsimp only at h1; subst h1
            have h2 : tc = tb := by simpa using hEq
            subst h2; rfl)
    · refine S_use.closedCarrier_disj_h3_and_r3ax.mono_right ?_
      rintro y (hy | hy)
      · exact Or.inl (mem_iUnion.mpr ⟨i₃_b, hy.1⟩)
      · exact Or.inr hy
    · refine disjoint_iUnion_left.mpr fun r =>
        (S_oth r).closedCarrier_disj_h3_and_r3ax.mono_right ?_
      rintro y (hy | hy)
      · exact Or.inl (mem_iUnion.mpr ⟨i₃_b, hy.1⟩)
      · exact Or.inr hy
  -- Check `hK_G_fin` and `hK_disj_CG` for `03D1`!
  have hCb_not_done : ∀ i : Fin k_n, i.1 < j → a ≠ a_list i := fun i hi hEq => by
    have := congrArg Fin.val (haList_inj hEq); dsimp [idx] at this; omega
  have hC_G_eq : range (cur.G_cur a).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core =
      range (G0 a.1 a.2).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core :=
    cur.hits_eq a b hab_ne (le_of_eq hb_enum.symm) (fun _ => hCb_not_done)
  have hGb_disj_Zpos : Disjoint (range (G0 b.1 b.2).disc.disc.core) Z_pos :=
    (hG0_Zpos b.1 b.2).mono_left (G0 b.1 b.2).disc.disc.range_core_subset
  have hGb_disj_pos_slots : Disjoint (range (G0 b.1 b.2).disc.disc.core)
      ((⋃ p : PosI, range (H.F7_pos p.1 p.2).disc.disc.core) ∪ K_othHdl_slots ∪ K_same_slots) := by
    refine hGb_disj_Zpos.mono_right ?_
    rintro y ((hyP | hyO) | hyS)
    · exact Or.inl hyP
    · rcases mem_iUnion.mp hyO with ⟨s', hy⟩
      rcases mem_iUnion.mp hy with ⟨q, hq⟩
      exact Or.inr (mem_iUnion.mpr ⟨s'.1, mem_iUnion.mpr ⟨q.1, cur.slot_sub s'.1 q.1 hq⟩⟩)
    · rcases hyS with hyU | hyR
      · exact Or.inr (mem_iUnion.mpr ⟨s_b, mem_iUnion.mpr ⟨q_use, cur.slot_sub s_b q_use hyU⟩⟩)
      · rcases mem_iUnion.mp hyR with ⟨r, hr⟩
        exact Or.inr (mem_iUnion.mpr ⟨s_b, mem_iUnion.mpr ⟨(eOth r).1, cur.slot_sub s_b (eOth r).1 hr⟩⟩)
  have hK_G_fin : {u : ClosedD2 | (G0 b.1 b.2).disc.disc.core u ∈ K_prot}.Finite := by
    let N_b : Set NegI := {c : NegI | c ≠ a ∧ c ≠ b ∧
      (range (G0 c.1 c.2).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core).Nonempty}
    have hNb_fin : N_b.Finite :=
      (p1bStep3_uniDual_03D3A_lf_inter_compact hG0_lf (isCompact_range (G0 b.1 b.2).disc.disc.core.continuous)).subset
        fun _ hc => hc.2.2
    refine (hNb_fin.biUnion fun c _ => (hG0_fin c b).image Prod.snd).subset fun u hu => ?_
    have huN : (G0 b.1 b.2).disc.disc.core u ∈ K_other_neg := by
      rcases hu with ((hP | hS) | hN) | hSS
      · exact (Set.disjoint_left.mp hGb_disj_pos_slots ⟨u, rfl⟩ (Or.inl (Or.inl hP))).elim
      · exact (Set.disjoint_left.mp hGb_disj_pos_slots ⟨u, rfl⟩ (Or.inl (Or.inr hS))).elim
      · exact hN
      · exact (Set.disjoint_left.mp hGb_disj_pos_slots ⟨u, rfl⟩ (Or.inr hSS)).elim
    rcases mem_iUnion.mp huN with ⟨⟨c, hca, hcb⟩, v, hvEq⟩
    by_cases hdone : ∃ i : Fin k_n, i.1 < j ∧ c = a_list i
    · rcases hdone with ⟨i, hi, rfl⟩
      exact (Set.disjoint_left.mp (cur.sep_done_b i hi) ⟨v, hvEq⟩ ⟨u, rfl⟩).elim
    · have hnd : ∀ i : Fin k_n, i.1 < j → c ≠ a_list i := fun i hi hEq => hdone ⟨i, hi, hEq⟩
      have hmem : (G0 b.1 b.2).disc.disc.core u ∈
          range (G0 c.1 c.2).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core := by
        rw [← cur.hits_eq c b hcb (le_of_eq hb_enum.symm) (fun _ => hnd)]
        exact ⟨⟨v, hvEq⟩, ⟨u, rfl⟩⟩
      rcases hmem.1 with ⟨v0, hv0⟩
      exact mem_biUnion ⟨hca, hcb, ⟨_, ⟨v0, hv0⟩, ⟨u, rfl⟩⟩⟩
        ⟨(v0, u), ⟨fun h => hcb (congrArg Prod.fst h), hv0⟩, rfl⟩
  have hK_disj_CG : Disjoint (range (cur.G_cur a).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core) K_prot := by
    rw [hC_G_eq, Set.disjoint_left]; rintro y ⟨⟨u, huEq⟩, ⟨v, hvEq⟩⟩ hK
    rcases hK with ((hP | hS) | hN) | hSS
    · exact Set.disjoint_left.mp hGb_disj_pos_slots ⟨v, hvEq⟩ (Or.inl (Or.inl hP))
    · exact Set.disjoint_left.mp hGb_disj_pos_slots ⟨v, hvEq⟩ (Or.inl (Or.inr hS))
    · rcases mem_iUnion.mp hN with ⟨⟨c, hca, hcb⟩, w, hwEq⟩
      by_cases hdone : ∃ i : Fin k_n, i.1 < j ∧ c = a_list i
      · rcases hdone with ⟨i, hi, rfl⟩
        exact Set.disjoint_left.mp (cur.sep_done_b i hi) ⟨w, hwEq⟩ ⟨v, hvEq⟩
      · have hnd : ∀ i : Fin k_n, i.1 < j → c ≠ a_list i := fun i hi hEq => hdone ⟨i, hi, hEq⟩
        have hmem : y ∈ range (G0 c.1 c.2).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core := by
          rw [← cur.hits_eq c b hcb (le_of_eq hb_enum.symm) (fun _ => hnd)]
          exact ⟨⟨w, hwEq⟩, ⟨v, hvEq⟩⟩
        rcases hmem.1 with ⟨w0, hw0⟩
        exact hG0_no3 a b c u v w0 (fun h => hab_ne (congrArg Prod.fst h))
          (fun h => hca (congrArg Prod.fst h).symm) (fun h => hcb (congrArg Prod.fst h).symm)
          (huEq.trans hvEq.symm) (huEq.trans hw0.symm)
    · exact Set.disjoint_left.mp hGb_disj_pos_slots ⟨v, hvEq⟩ (Or.inr hSS)
  -- Check `hCG_fin`, `hCG_transv`, `hCG_simple_C`, `hCG_simple_G`!
  have hCG_pt (x y : ClosedD2) (hEq : (cur.G_cur a).disc.disc.core x = (G0 b.1 b.2).disc.disc.core y) :
      (G0 a.1 a.2).disc.disc.core x = (G0 b.1 b.2).disc.disc.core y := by
    have hpt := cur.hits_pt a b x hab_ne (le_of_eq hb_enum.symm) (fun _ => hCb_not_done) (Or.inl ⟨y, hEq.symm⟩)
    exact hpt.symm.trans hEq
  have hCG_fin : {p : ClosedD2 × ClosedD2 | (cur.G_cur a).disc.disc.core p.1 = (G0 b.1 b.2).disc.disc.core p.2}.Finite :=
    (hG0_fin a b).subset fun p hp => ⟨fun h => hab_ne (congrArg Prod.fst h), hCG_pt p.1 p.2 hp⟩
  have hCG_transv : ∀ x y : ClosedD2, (cur.G_cur a).disc.disc.core x = (G0 b.1 b.2).disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (cur.G_cur a).disc.disc)
        (discCoreMap4D (G0 b.1 b.2).disc.disc) x.1 y.1 ≠ 0 := fun x y hEq => by
    have h0 := hCG_pt x y hEq
    obtain ⟨hx, hy, hsgn⟩ := hG0_tr a b x y (fun h => hab_ne (congrArg Prod.fst h)) h0
    have hgm := cur.hits_germ a b x hab_ne (le_of_eq hb_enum.symm) (fun _ => hCb_not_done) ⟨y, h0.symm⟩
    rw [manifoldTransverseSign4D_congr_nhds P.orient hgm EventuallyEq.rfl]
    exact ⟨hx, hy, hsgn⟩
  have hCG_simple_C : ∀ x y : ClosedD2, (cur.G_cur a).disc.disc.core x = (G0 b.1 b.2).disc.disc.core y →
      ∀ v : ClosedD2, (cur.G_cur a).disc.disc.core v = (cur.G_cur a).disc.disc.core x → v = x := fun x y hEq v hv => by
    by_contra hne
    exact hG0_no3 a a b v x y (fun h => hne (congrArg Prod.snd h))
      (fun h => hab_ne (congrArg Prod.fst h)) (fun h => hab_ne (congrArg Prod.fst h))
      ((hCG_pt v y (hv.trans hEq)).trans (hCG_pt x y hEq).symm) (hCG_pt v y (hv.trans hEq))
  have hCG_simple_G : ∀ x y : ClosedD2, (cur.G_cur a).disc.disc.core x = (G0 b.1 b.2).disc.disc.core y →
      ∀ w : ClosedD2, (G0 b.1 b.2).disc.disc.core w = (G0 b.1 b.2).disc.disc.core y → w = y := fun x y hEq w hw => by
    by_contra hne
    exact hG0_no3 a b b x y w (fun h => hab_ne (congrArg Prod.fst h))
      (fun h => hab_ne (congrArg Prod.fst h)) (fun h => hne (congrArg Prod.snd h).symm)
      (hCG_pt x y hEq) ((hCG_pt x y hEq).trans hw.symm)
  -- **STEP A (`03D1`)**: Push `cur.G_cur a` off `G0 b` and down to `r₃_b` fixing `K_prot` and `O_X1 ⊇ X_keep`!
  have hne_sig : (⟨a.1, a.2.1⟩ : Σ m, (P2.T6₂ m).tower.Terminal) ≠ ⟨b.1, b.2.1⟩ := fun h =>
    hab_ne (by rcases a with ⟨ka, ⟨ta, hta⟩⟩; rcases b with ⟨kb, ⟨tb, htb⟩⟩
               dsimp only at h; have h1 := congrArg Sigma.fst h; dsimp only at h1; subst h1
               have h2 : ta = tb := by simpa using h
               subst h2; rfl)
  obtain ⟨C₂, O_X1, hC₂_disj_Gb, hC₂_fin, hC₂_hits, hC₂_open_own, hC₂_foreign, hC₂_obs,
      hC₂_rng, hC₂_Kinter, hC₂_Kpt, hOX1_o, hX_OX1, hOX1_pt, hOX1_germ⟩ :=
    p1bStep3_uniDual_03D1_pushOff_and_pushDown_to_stage3 P2.T6₂ P2.collar_L_shrunk₂ P2.dec₂
      (cur.G_cur a) (cur.fin_dp a) (cur.open_own a) (fun m hm => cur.foreign_base a m hm.symm) (cur.obs_clear a)
      (G0 b.1 b.2) hne_sig
      ((hG0_fin b b).subset fun p ⟨hne, hEq⟩ => ⟨fun h => hne (congrArg Prod.snd h), hEq⟩)
      (hG0_open b.1 b.2) (fun m hm => (hG0_for b.1 b.2 m hm.symm).mono_left (G0 b.1 b.2).disc.disc.range_core_subset)
      ((hG0_obs b.1 b.2).mono_left (G0 b.1 b.2).disc.disc.range_core_subset)
      hCG_fin hCG_transv hCG_simple_C hCG_simple_G
      (p1bStep3_uniDual_03D3A_mixedRoom_isOpen P2.T6₂ b.1 (Or.inl (by omega)))
      (fun _ hx => hG0_mix12 b.1 b.2 ((G0 b.1 b.2).disc.disc.range_core_subset hx))
      (p1bStep3_uniDual_03D3A_H5U_sub_mixedRoom P2.T6₂ b.1 (by omega))
      hKprot_cl hKprot_base hK_G_fin hK_disj_CG hX_fin hX_disj_Gb hX_disj_baseB
  -- **STEP B (`03D2`)**: Clear Stage-3 hits of `C₂` on `r₃_b` using `S_use`, shrinking `S_oth`, fixing `K_other`!
  let B_nonReg : Set M :=
    (⋃ m : {m : OG.κ // m ≠ b.1}, (P2.T6₂ m.1).baseCarrier) ∪
      (T6_b.baseCarrier \ T6_b.Φ '' (r₃_b.surface.parametrization '' r₃_b.surface.sites.regularInterior))
  have hBnonReg_cl : IsClosed B_nonReg :=
    (p1bStep3_uniDual_03D3A_foreignBase_isClosed P2.T6₂ b.1).union
      (p1bStep3_uniDual_03D3B_base_sdiff_r3Reg_isCompact T6_b dec_b (P2.collar_L_shrunk₂ b.1 dec_b) i₁_b i₂_b).isClosed
  let K_other : Set M := K_all_other ∪ range (G0 b.1 b.2).disc.disc.core ∪ B_nonReg
  have hKother_cl : IsClosed K_other :=
    (hKall_cl.union (isCompact_range (G0 b.1 b.2).disc.disc.core.continuous).isClosed).union hBnonReg_cl
  have hKother_disj_reg : Disjoint K_other
      (T6_b.Φ '' (r₃_b.surface.parametrization '' r₃_b.surface.sites.regularInterior)) := by
    have hReg_sub_r3 : T6_b.Φ '' (r₃_b.surface.parametrization '' r₃_b.surface.sites.regularInterior) ⊆
        T6_b.Φ '' r₃_b.surface.image := image_mono (image_mono fun _ hx => hx.1.1)
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) ?_
    · exact disjoint_iUnion_left.mpr fun p =>
        (p1bStep3_uniDual_03D3B_disk_disj_r3_and_hKbase P2 (H.F7_pos p.1 p.2)
          (H.F7_pos_open_own p.1 p.2) (H.F7_pos_foreign_base p.1 p.2) b.2.1).1.mono_right hReg_sub_r3
    · exact disjoint_iUnion_left.mpr fun s' => disjoint_iUnion_left.mpr fun q =>
        (p1bStep3_uniDual_03D3B_otherHandleSlot_disj H s'.2 (cur.curSlot s'.1 q.1)).mono_right
          (hReg_sub_r3.trans subset_union_left)
    · exact disjoint_iUnion_left.mpr fun c =>
        (p1bStep3_uniDual_03D3B_disk_disj_r3_and_hKbase P2 (cur.G_cur c.1)
          (cur.open_own c.1) (cur.foreign_base c.1) b.2.1).1.mono_right hReg_sub_r3
    · exact (p1bStep3_uniDual_03D3B_disk_disj_r3_and_hKbase P2 (G0 b.1 b.2)
        (hG0_open b.1 b.2) (fun m hm => (hG0_for b.1 b.2 m hm).mono_left (G0 b.1 b.2).disc.disc.range_core_subset)
        b.2.1).1.mono_right hReg_sub_r3
    · refine Disjoint.union_left ?_ disjoint_sdiff_self_left
      refine disjoint_iUnion_left.mpr fun m =>
        (p1bStep3_t6_baseCarrier_pairwise_disjoint P2.T6₂ m.2).mono_right ?_
      have hsub : r₃_b.surface.image ⊆ T6_b.tower.support :=
        ((congrArg Tower.support (dec_b.eq₃ i₁_b i₂_b) ▸ (r₃_b.body.trans (Tower.stage _))).trans
          (congrArg Tower.support (dec_b.eq₂ i₁_b) ▸ Tower.child_subset _ i₂_b)).trans
          (congrArg Tower.support dec_b.eq₁ ▸ Tower.child_subset dec_b.h₁ i₁_b)
      exact hReg_sub_r3.trans ((image_mono (hsub.trans subset_union_left)).trans subset_union_left)
  have hSuse_disj_Kother : Disjoint S_use.closedCarrier K_other := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_)
      (Disjoint.union_right ?_ ?_)
    · exact disjoint_iUnion_right.mpr fun p =>
        (H.F7_pos_disj_slots p.1 p.2 s_b q_use).symm.mono_left (cur.slot_sub s_b q_use)
    · exact disjoint_iUnion_right.mpr fun s' => disjoint_iUnion_right.mpr fun q =>
        (H.U_dual_pw s'.2.symm).mono S_use.closedCarrier_sub_U (cur.curSlot s'.1 q.1).closedCarrier_sub_U
    · exact disjoint_iUnion_right.mpr fun c => (cur.disj_live c.1 s_b q_use hquse_live).symm
    · exact (cur.disj_live b s_b q_use hquse_live).symm.mono_right (by rw [cur.untouched b (le_of_eq hb_enum.symm)])
    · exact disjoint_iUnion_right.mpr fun m =>
        (H.U_dual_foreign_base s_b m.1 m.2.symm).mono_left S_use.closedCarrier_sub_U
    · exact p1bStep3_uniDual_03D2_slot_disj_base_nonReg S_use
  have hSuse_disj_C₂ : Disjoint S_use.closedCarrier (range C₂.disc.disc.core) := by
    rw [Set.disjoint_left]; intro y hyS hyC₂
    have hyK : y ∈ range C₂.disc.disc.core ∩ K_prot := ⟨hyC₂, Or.inr (Or.inl hyS)⟩
    rw [hC₂_Kinter] at hyK
    exact Set.disjoint_left.mp (cur.disj_live a s_b q_use hquse_live) hyK.1 hyS
  have hSoth_disj_C₂ : ∀ r : Fin M_oth, Disjoint (S_oth r).closedCarrier (range C₂.disc.disc.core) := fun r => by
    rw [Set.disjoint_left]; intro y hyS hyC₂
    have hyK : y ∈ range C₂.disc.disc.core ∩ K_prot := ⟨hyC₂, Or.inr (Or.inr (mem_iUnion.mpr ⟨r, hyS⟩))⟩
    rw [hC₂_Kinter] at hyK
    exact Set.disjoint_left.mp (cur.disj_live a s_b (eOth r).1 (hOth_live _ (eOth r).2)) hyK.1 hyS
  have hSoth_disj_Suse : ∀ r : Fin M_oth, Disjoint (S_oth r).closedCarrier S_use.closedCarrier := fun r =>
    (H.slots_pw_same s_b (hOth_ne_use _ (eOth r).2)).mono (cur.slot_sub s_b (eOth r).1) (cur.slot_sub s_b q_use)
  have hSoth_pw : Pairwise fun r₁ r₂ => Disjoint (S_oth r₁).closedCarrier (S_oth r₂).closedCarrier := fun r₁ r₂ hne =>
    (H.slots_pw_same s_b fun h => hne (eOth.injective (Subtype.ext h))).mono
      (cur.slot_sub s_b (eOth r₁).1) (cur.slot_sub s_b (eOth r₂).1)
  have hSoth_z_inj : Injective fun r : Fin M_oth => (S_oth r).zCenter := fun r₁ r₂ hEq => by
    have hz (q : Fin (M_slots s_b)) : (cur.curSlot s_b q).zCenter = (H.slots s_b q).zCenter := by
      unfold P1BStep3UniDualHandleSlot.zCenter; simp only [cur.slot_α s_b q]
    have h1 : (H.slots s_b (eOth r₁).1).zCenter = (H.slots s_b (eOth r₂).1).zCenter := by
      simpa [S_oth, hz] using hEq
    exact eOth.injective (Subtype.ext (H.slots_z_inj s_b h1))
  obtain ⟨C', S_oth', O_X2, hSoth'_α, hSoth'_sub, hC'_disj_r3, hC'_disj_Soth', hC'_fin, hC'_obs,
      hC'_rng, hC'_Kinter, hC'_Kpt, hOX2_o, hX_OX2, hOX2_pt, hOX2_germ⟩ :=
    p1bStep3_uniDual_03D2_stage3_clear_hits_with_slots C₂ hC₂_fin hC₂_hits hKother_cl hKother_disj_reg
      hX_fin (hX_sub_Kall.trans (subset_union_left.trans subset_union_left))
      S_use S_oth hSuse_disj_Kother hSuse_disj_C₂ hSoth_disj_Suse hSoth_pw hSoth_disj_C₂ hSoth_z_inj
  -- Verify ALL invariants for updated `(G_next, slot_next)`!
  let G_next : ∀ c : NegI, SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ c.1).tower.terminalBoundary c.2.1) (P2.T6₂ c.1).Φ ((P2.T6₂ c.1).D_o c.2.1) ((P2.T6₂ c.1).U_mod c.2.1) :=
    fun c => if h : c = a then h.symm ▸ C' else cur.G_cur c
  have hGnext_a : G_next a = C' := by simp [G_next]
  have hGnext_ne (c : NegI) (hne : c ≠ a) : G_next c = cur.G_cur c := by simp [G_next, hne]
  let S_oth'_cast : Fin M_oth → P1BStep3UniDualHandleSlot (H.env s_b) := S_oth'
  let slot_next : ∀ s : HdlI, Fin (M_slots s) → P1BStep3UniDualHandleSlot (H.env s) := fun s q =>
    if hs : s = s_b then
      let q' : Fin (M_slots s_b) := hs ▸ q
      hs.symm ▸ (if hq : q' ∈ OthFin then S_oth'_cast (eOth.symm ⟨q', hq⟩) else cur.curSlot s_b q')
    else cur.curSlot s q
  have hslot_next_pos (q : Fin (M_slots s_b)) (hq : q ∈ OthFin) :
      slot_next s_b q = S_oth'_cast (eOth.symm ⟨q, hq⟩) := by
    dsimp only [slot_next]; rw [dite_eq_left rfl, dite_eq_left hq]
  have hslot_next_neg (q : Fin (M_slots s_b)) (hq : q ∉ OthFin) :
      slot_next s_b q = cur.curSlot s_b q := by
    dsimp only [slot_next]; rw [dite_eq_left rfl, dite_eq_right hq]
  have hslot_next_ne {s : HdlI} (hs : s ≠ s_b) (q : Fin (M_slots s)) :
      slot_next s q = cur.curSlot s q := dite_eq_right hs
  have hC'_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier := fun u hu hmem => by
    let uc : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have hcore : C'.disc.disc.core uc = C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
      (C'.disc.disc.extMap_eq (uc, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hnr3 : C'.disc.disc.core uc ∉ T6_b.Φ '' r₃_b.surface.image :=
      Set.disjoint_left.mp hC'_disj_r3 ⟨uc, rfl⟩
    have hB : C'.disc.disc.core uc ∈ B_nonReg := by
      by_cases hab1 : a.1 = b.1
      · have hmemB : C'.disc.disc.core uc ∈ T6_b.baseCarrier := by
          dsimp only [T6_b]; rw [← hab1, hcore]; exact hmem
        exact Or.inr ⟨hmemB, fun hreg => hnr3 (image_mono (image_mono fun _ h => h.1.1) hreg)⟩
      · exact Or.inl (mem_iUnion.mpr ⟨⟨a.1, hab1⟩, hcore.symm ▸ hmem⟩)
    have hEq := hC'_Kpt uc (Or.inr (Or.inr hB))
    have hcore2 : C₂.disc.disc.core uc = C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
      (C₂.disc.disc.extMap_eq (uc, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hEq_ext : C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) = C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
      hcore2.symm.trans (hEq.symm.trans hcore)
    exact hC₂_open_own u hu ⟨hEq_ext.symm ▸ hmem, by rw [hEq_ext, ← hcore]; exact hnr3⟩
  have hC'_foreign : ∀ l, a.1 ≠ l → Disjoint (range C'.disc.disc.core) (P2.T6₂ l).baseCarrier := fun l hne => by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
    have hnr3 : C'.disc.disc.core u ∉ T6_b.Φ '' r₃_b.surface.image :=
      Set.disjoint_left.mp hC'_disj_r3 ⟨u, rfl⟩
    have hB : C'.disc.disc.core u ∈ B_nonReg := by
      by_cases hlb : l = b.1
      · have hmemB : C'.disc.disc.core u ∈ T6_b.baseCarrier := by
          dsimp only [T6_b]; rw [← hlb]; exact hmem
        exact Or.inr ⟨hmemB, fun hreg => hnr3 (image_mono (image_mono fun _ h => h.1.1) hreg)⟩
      · exact Or.inl (mem_iUnion.mpr ⟨⟨l, hlb⟩, hmem⟩)
    have hEq := hC'_Kpt u (Or.inr (Or.inr hB))
    exact Set.disjoint_left.mp (hC₂_foreign l hne.symm) ⟨u, rfl⟩ ⟨hEq ▸ hmem, hEq ▸ hnr3⟩
  have hC'_Kall_inter : range C'.disc.disc.core ∩ K_all_other =
      range (cur.G_cur a).disc.disc.core ∩ K_all_other := by
    ext y; constructor
    · rintro ⟨hyC', hyK⟩
      have h1 : y ∈ range C₂.disc.disc.core ∩ K_other := hC'_Kinter ▸ ⟨hyC', Or.inl (Or.inl hyK)⟩
      have h2 : y ∈ range (cur.G_cur a).disc.disc.core ∩ K_prot := hC₂_Kinter ▸ ⟨h1.1, Or.inl hyK⟩
      exact ⟨h2.1, hyK⟩
    · rintro ⟨hyC, hyK⟩
      have h1 : y ∈ range C₂.disc.disc.core ∩ K_prot := hC₂_Kinter.symm ▸ ⟨hyC, Or.inl hyK⟩
      have h2 : y ∈ range C'.disc.disc.core ∩ K_other := hC'_Kinter.symm ▸ ⟨h1.1, Or.inl (Or.inl hyK)⟩
      exact ⟨h2.1, hyK⟩
  have hC'_disj_Gb : Disjoint (range C'.disc.disc.core) (range (G0 b.1 b.2).disc.disc.core) := by
    rw [Set.disjoint_left]; intro y hyC' hyGb
    have h1 : y ∈ range C₂.disc.disc.core ∩ K_other := hC'_Kinter ▸ ⟨hyC', Or.inl (Or.inr hyGb)⟩
    exact Set.disjoint_left.mp hC₂_disj_Gb h1.1 hyGb
  have hC'_mixed : ∀ x ∈ range C'.disc.disc.core,
      P1BStep3MixedChain r ε 36 120 x ((P2.T6₂ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := fun x hx => by
    refine p1bStep3_uniDual_03D3A_half2_jump_36_120 P2.T6₂
      (fun _ hy => hG0_mix12 a.1 a.2 ((G0 a.1 a.2).disc.disc.range_core_subset hy))
      (fun _ hy => hG0_mix12 b.1 b.2 ((G0 b.1 b.2).disc.disc.range_core_subset hy))
      (fun _ hy => cur.mixed a _ hy) ha_mem.2 ?_ hx
    rintro y hy
    rcases hC'_rng hy with hy2 | ⟨hyWU, _⟩
    · rcases hC₂_rng hy2 with hyC | ⟨hyΩ, _⟩
      · exact Or.inl hyC
      · exact Or.inr hyΩ
    · right
      rcases hyWU with hyW | hyU
      · exact p1bStep3_uniDual_03D3A_H5U_sub_mixedRoom P2.T6₂ b.1 (by omega) (T6_b.image_sub hyW)
      · exact p1bStep3_mixedChain_mono (by omega) (by omega) (H.U_dual_mixed s_b y hyU)
  have hC'_Kall_pt : ∀ u : ClosedD2, (C'.disc.disc.core u ∈ K_all_other) →
      C'.disc.disc.core u = (cur.G_cur a).disc.disc.core u := fun u hu => by
    have h1 := hC'_Kpt u (Or.inr (Or.inl (Or.inl hu)))
    exact h1.trans (hC₂_Kpt u (Or.inl (h1 ▸ hu)))
  have hC'_OX_pt : ∀ u : ClosedD2, ((cur.G_cur a).disc.disc.core u ∈ O_X1 ∩ O_X2 ∨
      C'.disc.disc.core u ∈ O_X1 ∩ O_X2) →
      C'.disc.disc.core u = (cur.G_cur a).disc.disc.core u := fun u hu => by
    rcases hu with h1 | h2
    · have h21 := hOX1_pt u (Or.inl h1.1)
      exact (hOX2_pt u (Or.inl (h21.symm ▸ h1.2))).trans h21
    · have h21 := hOX2_pt u (Or.inr h2.2)
      exact h21.trans (hOX1_pt u (Or.inr (h21 ▸ h2.1)))
  refine ⟨{
    G_cur := G_next, curSlot := slot_next,
    slot_α := fun s q => by
      by_cases hs : s = s_b
      · subst hs
        by_cases hq : q ∈ OthFin
        · rw [hslot_next_pos q hq]
          exact (hSoth'_α (eOth.symm ⟨q, hq⟩)).trans
            ((cur.slot_α s_b (eOth (eOth.symm ⟨q, hq⟩)).1).trans (by rw [Equiv.apply_symm_apply]))
        · rw [hslot_next_neg q hq]; exact cur.slot_α s_b q
      · rw [hslot_next_ne hs q]; exact cur.slot_α s q,
    slot_sub := fun s q => by
      by_cases hs : s = s_b
      · subst hs
        by_cases hq : q ∈ OthFin
        · rw [hslot_next_pos q hq]
          have h2 : (eOth (eOth.symm ⟨q, hq⟩)).1 = q := by rw [Equiv.apply_symm_apply]
          exact (hSoth'_sub (eOth.symm ⟨q, hq⟩)).trans (by
            change (cur.curSlot s_b (eOth (eOth.symm ⟨q, hq⟩)).1).closedCarrier ⊆ _
            rw [h2]; exact cur.slot_sub s_b q)
        · rw [hslot_next_neg q hq]; exact cur.slot_sub s_b q
      · rw [hslot_next_ne hs q]; exact cur.slot_sub s q,
    fin_dp := fun c => if h : c = a then by subst h; rw [hGnext_a]; exact hC'_fin else by rw [hGnext_ne c h]; exact cur.fin_dp c,
    open_own := fun c => if h : c = a then by subst h; rw [hGnext_a]; exact hC'_open_own else by rw [hGnext_ne c h]; exact cur.open_own c,
    foreign_base := fun c => if h : c = a then by subst h; rw [hGnext_a]; exact hC'_foreign else by rw [hGnext_ne c h]; exact cur.foreign_base c,
    obs_clear := fun c => if h : c = a then by subst h; rw [hGnext_a]; exact hC'_obs else by rw [hGnext_ne c h]; exact cur.obs_clear c,
    disj_pos := fun c p => by
      by_cases hc : c = a
      · subst hc; rw [hGnext_a, Set.disjoint_left]; intro y hyC' hyP
        have h1 : y ∈ range (cur.G_cur a).disc.disc.core ∩ K_all_other :=
          hC'_Kall_inter ▸ ⟨hyC', Or.inl (Or.inl (mem_iUnion.mpr ⟨p, hyP⟩))⟩
        exact Set.disjoint_left.mp (cur.disj_pos a p) h1.1 hyP
      · rw [hGnext_ne c hc]; exact cur.disj_pos c p,
    disj_live := fun c s q hlive => by
      have hslot_sub_cur : (slot_next s q).closedCarrier ⊆ (cur.curSlot s q).closedCarrier := by
        by_cases hs : s = s_b
        · subst hs
          by_cases hq : q ∈ OthFin
          · rw [hslot_next_pos q hq]
            have h2 : (eOth (eOth.symm ⟨q, hq⟩)).1 = q := by rw [Equiv.apply_symm_apply]
            exact (hSoth'_sub (eOth.symm ⟨q, hq⟩)).trans (by
              change (cur.curSlot s_b (eOth (eOth.symm ⟨q, hq⟩)).1).closedCarrier ⊆ _
              rw [h2])
          · rw [hslot_next_neg q hq]
        · rw [hslot_next_ne hs q]
      have hlive_prev : (s ≠ s_b ∧ n ≤ enum (pairOfSlot s q).2) ∨
          (s = s_b ∧ (n < enum (pairOfSlot s q).2 ∨
            (enum (pairOfSlot s q).2 = n ∧ ∀ i : Fin k_n, i.1 < j → (pairOfSlot s q).1 ≠ a_list i))) := by
        rcases hlive with h1 | ⟨hs, h2 | ⟨he, hall⟩⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hs, Or.inl h2⟩
        · exact Or.inr ⟨hs, Or.inr ⟨he, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩⟩
      by_cases hc : c = a
      · subst hc; rw [hGnext_a]
        rcases hlive with ⟨hsne, hge⟩ | ⟨hs, hoth⟩
        · rw [hslot_next_ne hsne q, Set.disjoint_left]; intro y hyC' hyS
          have h1 : y ∈ range (cur.G_cur a).disc.disc.core ∩ K_all_other :=
            hC'_Kall_inter ▸ ⟨hyC', Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨s, hsne⟩, mem_iUnion.mpr ⟨⟨q, hge⟩, hyS⟩⟩))⟩
          exact Set.disjoint_left.mp (cur.disj_live a s q hlive_prev) h1.1 hyS
        · subst hs
          have hqO : q ∈ OthFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoth⟩
          rw [hslot_next_pos q hqO]; exact hC'_disj_Soth' (eOth.symm ⟨q, hqO⟩)
      · rw [hGnext_ne c hc]
        exact (cur.disj_live c s q hlive_prev).mono_right hslot_sub_cur,
    mixed := fun c => if h : c = a then by subst h; rw [hGnext_a]; exact hC'_mixed else by rw [hGnext_ne c h]; exact cur.mixed c,
    untouched := fun c hc => by
      have hne : c ≠ a := fun h => by subst h; omega
      rw [hGnext_ne c hne]; exact cur.untouched c hc,
    same_off_done := fun c hne => by
      have hca : c ≠ a := hne idx (Nat.lt_succ_self j)
      rw [hGnext_ne c hca]; exact cur.same_off_done c fun i hi => hne i (Nat.lt_succ_of_lt hi),
    sep_lt := fun c₁ c₂ hc₁ hc₂ hne => by
      by_cases h1 : c₁ = a
      · subst h1; rw [hGnext_a, hGnext_ne c₂ hne.symm, Set.disjoint_left]; intro y hyC' hy2
        have hc2b : c₂ ≠ b := fun h => by subst h; omega
        have h1 : y ∈ range (cur.G_cur a).disc.disc.core ∩ K_all_other :=
          hC'_Kall_inter ▸ ⟨hyC', Or.inr (mem_iUnion.mpr ⟨⟨c₂, hne.symm, hc2b⟩, hy2⟩)⟩
        exact Set.disjoint_left.mp (cur.sep_lt a c₂ hc₁ hc₂ hne) h1.1 hy2
      · by_cases h2 : c₂ = a
        · subst h2; rw [hGnext_ne c₁ h1, hGnext_a, Set.disjoint_left]; intro y hy1 hyC'
          have hc1b : c₁ ≠ b := fun h => by subst h; omega
          have h1 : y ∈ range (cur.G_cur a).disc.disc.core ∩ K_all_other :=
            hC'_Kall_inter ▸ ⟨hyC', Or.inr (mem_iUnion.mpr ⟨⟨c₁, h1, hc1b⟩, hy1⟩)⟩
          exact Set.disjoint_left.mp (cur.sep_lt c₁ a hc₁ hc₂ hne) hy1 h1.1
        · rw [hGnext_ne c₁ h1, hGnext_ne c₂ h2]; exact cur.sep_lt c₁ c₂ hc₁ hc₂ hne,
    sep_done_b := fun i hi => by
      by_cases hi_eq : i = idx
      · subst hi_eq; rw [show a_list idx = a from rfl, hGnext_a]; exact hC'_disj_Gb
      · have hlt : i.1 < j := by have : i.1 ≠ j := fun h => hi_eq (Fin.ext h); omega
        have hne : a_list i ≠ a := fun h => hi_eq (haList_inj h)
        rw [hGnext_ne _ hne]; exact cur.sep_done_b i hlt,
    hits_eq := fun c₁ c₂ hne hc₂ hcb => by
      by_cases h1 : c₁ = a
      · subst h1; rw [hGnext_a]
        have hc2b : c₂ ≠ b := fun h => hcb h idx (Nat.lt_succ_self j) rfl
        have hsub : range (G0 c₂.1 c₂.2).disc.disc.core ⊆ K_all_other := fun y hy =>
          Or.inr (mem_iUnion.mpr ⟨⟨c₂, hne.symm, hc2b⟩, by rw [cur.untouched c₂ hc₂]; exact hy⟩)
        rw [← cur.hits_eq a c₂ hne hc₂ (fun h => (hc2b h).elim)]
        ext y; constructor
        · rintro ⟨hyC', hy2⟩
          have hmem : y ∈ range C'.disc.disc.core ∩ K_all_other := ⟨hyC', hsub hy2⟩
          rw [hC'_Kall_inter] at hmem
          exact ⟨hmem.1, hy2⟩
        · rintro ⟨hyC, hy2⟩
          have hmem : y ∈ range (cur.G_cur a).disc.disc.core ∩ K_all_other := ⟨hyC, hsub hy2⟩
          rw [← hC'_Kall_inter] at hmem
          exact ⟨hmem.1, hy2⟩
      · rw [hGnext_ne c₁ h1]
        exact cur.hits_eq c₁ c₂ hne hc₂ fun h i hi => hcb h i (Nat.lt_succ_of_lt hi),
    hits_pt := fun c₁ c₂ u hne hc₂ hcb hor => by
      by_cases h1 : c₁ = a
      · subst h1; rw [hGnext_a] at hor ⊢
        have hc2b : c₂ ≠ b := fun h => hcb h idx (Nat.lt_succ_self j) rfl
        have hsub : range (G0 c₂.1 c₂.2).disc.disc.core ⊆ K_all_other := fun y hy =>
          Or.inr (mem_iUnion.mpr ⟨⟨c₂, hne.symm, hc2b⟩, by rw [cur.untouched c₂ hc₂]; exact hy⟩)
        rcases hor with hC'2 | h02
        · have hEq1 := hC'_Kall_pt u (hsub hC'2)
          exact hEq1.trans (cur.hits_pt a c₂ u hne hc₂ (fun h => (hc2b h).elim) (Or.inl (hEq1 ▸ hC'2)))
        · have hXmem : (G0 a.1 a.2).disc.disc.core u ∈ X_keep :=
            mem_iUnion₂.mpr ⟨c₂, ⟨hne.symm, hc2b, hc₂, ⟨_, ⟨u, rfl⟩, h02⟩⟩, ⟨⟨u, rfl⟩, h02⟩⟩
          have hcur_eq := cur.hits_pt a c₂ u hne hc₂ (fun h => (hc2b h).elim) (Or.inr h02)
          have hOX : (cur.G_cur a).disc.disc.core u ∈ O_X1 ∩ O_X2 := by
            rw [hcur_eq]; exact ⟨hX_OX1 hXmem, hX_OX2 hXmem⟩
          exact (hC'_OX_pt u (Or.inl hOX)).trans hcur_eq
      · rw [hGnext_ne c₁ h1] at hor ⊢
        exact cur.hits_pt c₁ c₂ u hne hc₂ (fun h i hi => hcb h i (Nat.lt_succ_of_lt hi)) hor,
    hits_germ := fun c₁ c₂ u hne hc₂ hcb h02 => by
      by_cases h1 : c₁ = a
      · subst h1; rw [hGnext_a]
        have hc2b : c₂ ≠ b := fun h => hcb h idx (Nat.lt_succ_self j) rfl
        have hXmem : (G0 a.1 a.2).disc.disc.core u ∈ X_keep :=
          mem_iUnion₂.mpr ⟨c₂, ⟨hne.symm, hc2b, hc₂, ⟨_, ⟨u, rfl⟩, h02⟩⟩, ⟨⟨u, rfl⟩, h02⟩⟩
        have hcur_eq := cur.hits_pt a c₂ u hne hc₂ (fun h => (hc2b h).elim) (Or.inr h02)
        have hC₂_eq : C₂.disc.disc.core u = (G0 a.1 a.2).disc.disc.core u :=
          (hOX1_pt u (Or.inl (hcur_eq.symm ▸ hX_OX1 hXmem))).trans hcur_eq
        have hg1 : discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C₂.disc.disc :=
          hOX2_germ u (hC₂_eq.symm ▸ hX_OX2 hXmem)
        have hg2 : discCoreMap4D C₂.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (cur.G_cur a).disc.disc :=
          hOX1_germ u (hcur_eq.symm ▸ hX_OX1 hXmem)
        have hg3 : discCoreMap4D (cur.G_cur a).disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (G0 a.1 a.2).disc.disc :=
          cur.hits_germ a c₂ u hne hc₂ (fun h => (hc2b h).elim) h02
        exact (hg1.trans hg2).trans hg3
      · rw [hGnext_ne c₁ h1]
        exact cur.hits_germ c₁ c₂ u hne hc₂ (fun h i hi => hcb h i (Nat.lt_succ_of_lt hi)) h02
  }⟩

set_option maxHeartbeats 800000 in
/-- **Master Half-2 Separation Theorem (`p1bStep3_uniDual_03D3B_build_F7_pos_and_neg`)**:
For any `P2 : P1BStep3Prop181Step2Data D H5`, simultaneously constructs final globally pairwise
core-disjoint balanced `(+)`-side caps `F7_pos` at `(3, 10)` and final globally pairwise
core-disjoint balanced `(-)`-side caps `F7_neg` at `(36, 120)` disjoint from each other, from
all `P2.T6₂` base carriers, and from `OG.obstacleWExt`! -/
theorem p1bStep3_uniDual_03D3B_build_F7_pos_and_neg
    (P2 : P1BStep3Prop181Step2Data D H5) :
    ∃ (F7_pos : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
      (F7_neg : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1)),
      (∀ k t (u : Euc2), ‖u‖ < 1 → (F7_pos k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (range (F7_pos k t).disc.disc.core) (P2.T6₂ l).baseCarrier) ∧
      (∀ k t, Disjoint (range (F7_pos k t).disc.disc.core) OG.obstacleWExt) ∧
      (∀ k, Pairwise fun t₁ t₂ => Disjoint (range (F7_pos k t₁).disc.disc.core) (range (F7_pos k t₂).disc.disc.core)) ∧
      (∀ k l, k ≠ l → ∀ t₁ t₂, Disjoint (range (F7_pos k t₁).disc.disc.core) (range (F7_pos l t₂).disc.disc.core)) ∧
      (∀ k t x, x ∈ range (F7_pos k t).disc.disc.core →
        P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      (∀ k t (u : Euc2), ‖u‖ < 1 → (F7_neg k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (range (F7_neg k t).disc.disc.core) (P2.T6₂ l).baseCarrier) ∧
      (∀ k t, Disjoint (range (F7_neg k t).disc.disc.core) OG.obstacleWExt) ∧
      (∀ k, Pairwise fun t₁ t₂ => Disjoint (range (F7_neg k t₁).disc.disc.core) (range (F7_neg k t₂).disc.disc.core)) ∧
      (∀ k l, k ≠ l → ∀ t₁ t₂, Disjoint (range (F7_neg k t₁).disc.disc.core) (range (F7_neg l t₂).disc.disc.core)) ∧
      (∀ k t l s, Disjoint (range (F7_pos k t).disc.disc.core) (range (F7_neg l s).disc.disc.core)) ∧
      (∀ k t x, x ∈ range (F7_neg k t).disc.disc.core →
        P1BStep3MixedChain r ε 36 120 x ((P2.T6₂ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  let NegI := P1BStep3UniDual03D3ANegIdx P2
  let PosI := P1BStep3UniDual03D3APosIdx P2
  let HdlI := P1BStep3UniDualMinusStage3Idx P2
  let handleOf : NegI → HdlI := p1bStep3_uniDual_03D3B_handleOf P2
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : Countable NegI := p1bStep3_uniDual_03D3A_negIdx_countable P2
  obtain ⟨enum, henum_inj⟩ := exists_injective_nat NegI
  -- Step 1: Purely geometric finite slot budget `M_slots s` from `(12, 40)` mixed-room overlaps!
  let CandPairs (s : HdlI) : Set (NegI × NegI) :=
    {p | handleOf p.2 = s ∧ p.1 ≠ p.2 ∧
      (p1bStep3_uniDual_03D3A_mixedRoom P2.T6₂ p.1.1 12 40 ∩
        p1bStep3_uniDual_03D3A_mixedRoom P2.T6₂ s.1 12 40).Nonempty}
  have hCand_fin : ∀ s : HdlI, (CandPairs s).Finite := fun s => by
    let anchorS : M := (P2.T6₂ s.1).collar.collarMap p1bStep3_t6_anchorCollarPt
    have hlf24 : LocallyFinite (fun a : NegI => p1bStep3_uniDual_03D3A_mixedRoom P2.T6₂ a.1 24 80) :=
      p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 24) (m_del := 80) (by omega) (by omega)
        (fun k _ => p1bStep3_uniDual_03D3A_mixedRoom P2.T6₂ k 24 80) (fun _ _ _ hx => hx)
    have hS1_fin : {a : NegI | (p1bStep3_uniDual_03D3A_mixedRoom P2.T6₂ a.1 24 80 ∩ {anchorS}).Nonempty}.Finite :=
      p1bStep3_uniDual_03D3A_lf_inter_compact hlf24 isCompact_singleton
    have hS2_fin : {b : NegI | b.1 = s.1}.Finite := by
      have : Finite {t : (P2.T6₂ s.1).tower.Terminal // (P2.dec₂ s.1).isPlusTerminal t = false} := inferInstance
      exact (Set.finite_univ.image (fun t : {t : (P2.T6₂ s.1).tower.Terminal // (P2.dec₂ s.1).isPlusTerminal t = false} =>
        (⟨s.1, t⟩ : NegI))).subset fun b hb => by
          rcases b with ⟨k, t⟩; change k = s.1 at hb; subst hb; exact ⟨t, trivial, rfl⟩
    refine (hS1_fin.prod hS2_fin).subset fun p ⟨hhs, _, x, hx1, hx2⟩ => ⟨?_, congrArg Sigma.fst hhs⟩
    refine ⟨anchorS, ?_, rfl⟩
    exact p1bStep3_mixedChain_trans (p1bStep3_mixedChain_symm hx2) hx1
  obtain ⟨M_slots, pairOfSlot, hPair_surj⟩ :
      ∃ (M_slots : HdlI → ℕ)
        (pairOfSlot : ∀ s : HdlI, Fin (M_slots s) → NegI × NegI),
        ∀ s p, p ∈ CandPairs s → ∃ q : Fin (M_slots s), pairOfSlot s q = p := by
    let e (s : HdlI) : (hCand_fin s).toFinset ≃ Fin (hCand_fin s).toFinset.card :=
      Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun s => (hCand_fin s).toFinset.card, fun s q => ((e s).symm q).1, fun s p hp => ?_⟩
    exact ⟨e s ⟨p, (hCand_fin s).mem_toFinset.mpr hp⟩, by dsimp only; rw [(e s).symm_apply_apply]⟩
  -- Step 2: Build Half-2 live slots & final `F7_pos` (`03C2B`)!
  obtain ⟨H⟩ := p1bStep3_uniDual_03C2B_build_half2_slots_and_Fplus P2 M_slots
  have hFpos_lf : LocallyFinite (fun p : PosI => range (H.F7_pos p.1 p.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 3) (m_del := 10) (by omega) (by omega)
      (fun k t => range (H.F7_pos k t).disc.disc.core) H.F7_pos_mixed
  have hFpos_cl : IsClosed (⋃ p : PosI, range (H.F7_pos p.1 p.2).disc.disc.core) :=
    hFpos_lf.isClosed_iUnion fun p => (isCompact_range (H.F7_pos p.1 p.2).disc.disc.core.continuous).isClosed
  have hSlots_lf : LocallyFinite (fun s : HdlI => ⋃ q : Fin (M_slots s), (H.slots s q).closedCarrier) := by
    have : ∀ k : OG.κ, Finite (Σ i₁ : (P2.dec₂ k).r₁.Outlet,
        {i₂ : ((P2.dec₂ k).r₂ i₁).Outlet // (P2.dec₂ k).isPlus2 i₂ = false}) := fun _ => inferInstance
    exact p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 3) (m_del := 10) (by omega) (by omega)
      (fun k t => ⋃ q : Fin (M_slots ⟨k, t⟩), (H.slots ⟨k, t⟩ q).closedCarrier)
      (fun k t x hx => by
        rcases mem_iUnion.mp hx with ⟨q, hq⟩
        exact H.U_dual_mixed ⟨k, t⟩ x ((H.slots ⟨k, t⟩ q).closedCarrier_sub_U hq))
  let Z_pos : Set M :=
    (⋃ p : PosI, range (H.F7_pos p.1 p.2).disc.disc.core) ∪
      ⋃ s : HdlI, ⋃ q : Fin (M_slots s), (H.slots s q).closedCarrier
  have hZpos_cl : IsClosed Z_pos :=
    hFpos_cl.union (hSlots_lf.isClosed_iUnion fun s =>
      (isCompact_iUnion fun q => (H.slots s q).isCompact_closedCarrier).isClosed)
  have hZpos_disj : ∀ b : NegI, Disjoint (range (P2.G7_neg b.1 b.2).disc.disc.core) Z_pos := fun b =>
    Disjoint.union_right
      (disjoint_iUnion_right.mpr fun p => (H.F7_pos_disj_neg p.1 p.2 b.1 b.2).symm)
      (disjoint_iUnion_right.mpr fun s => disjoint_iUnion_right.mpr fun q =>
        (H.U_dual_neg s b.1 b.2).symm.mono_right (H.slots s q).closedCarrier_sub_U)
  -- Step 3: Perturb `P2.G7_neg → G0` into global mutual general position avoiding `Z_pos` (`03D3A`)!
  obtain ⟨G0, hG0_open, hG0_for, hG0_obs, hG0_Zpos, hG0_mix12, hG0_tr, hG0_fin, hG0_no3⟩ :=
    p1bStep3_uniDual_03D3A_neg_global_genPos P2 hZpos_cl hZpos_disj
  have hG0_lf : LocallyFinite (fun a : NegI => range (G0 a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by omega) (by omega)
      (fun k t => range (G0 k t).disc.disc.core)
      (fun k t x hx => hG0_mix12 k t ((G0 k t).disc.disc.range_core_subset hx))
  -- Step 4: Initial outer state `st₀` at `n = 0`!
  let st₀ : UniDual03D3BState P2 H G0 enum pairOfSlot 0 :=
    { G_cur := fun a => G0 a.1 a.2
      curSlot := H.slots
      slot_α := fun _ _ => rfl
      slot_sub := fun _ _ => Subset.rfl
      fin_dp := fun a => (hG0_fin a a).subset fun p ⟨hne, hEq⟩ => ⟨fun h => hne (congrArg Prod.snd h), hEq⟩
      open_own := fun a => hG0_open a.1 a.2
      foreign_base := fun a l hne => (hG0_for a.1 a.2 l hne).mono_left (G0 a.1 a.2).disc.disc.range_core_subset
      obs_clear := fun a => (hG0_obs a.1 a.2).mono_left (G0 a.1 a.2).disc.disc.range_core_subset
      disj_pos := fun a p =>
        (hG0_Zpos a.1 a.2).mono (G0 a.1 a.2).disc.disc.range_core_subset
          ((subset_iUnion (fun p' : PosI => range (H.F7_pos p'.1 p'.2).disc.disc.core) p).trans subset_union_left)
      disj_live := fun a s q _ =>
        (hG0_Zpos a.1 a.2).mono (G0 a.1 a.2).disc.disc.range_core_subset
          (((subset_iUnion (fun q' : Fin (M_slots s) => (H.slots s q').closedCarrier) q).trans
            (subset_iUnion (fun s' : HdlI => ⋃ q' : Fin (M_slots s'), (H.slots s' q').closedCarrier) s)).trans
            subset_union_right)
      mixed := fun a x hx =>
        p1bStep3_mixedChain_mono (by omega) (by omega) (hG0_mix12 a.1 a.2 ((G0 a.1 a.2).disc.disc.range_core_subset hx))
      untouched := fun _ _ => rfl
      sep_lt := fun _ _ ha => absurd ha (Nat.not_lt_zero _)
      hits_eq := fun _ _ _ _ => rfl
      hits_pt := fun _ _ _ _ _ _ => rfl
      hits_germ := fun _ _ _ _ _ _ => EventuallyEq.rfl }
  -- Step 5: Outer step `n → n + 1` via finite inner induction over `A_n`!
  have hOuterStep : ∀ (n : ℕ) (st : UniDual03D3BState P2 H G0 enum pairOfSlot n),
      ∃ st' : UniDual03D3BState P2 H G0 enum pairOfSlot (n + 1),
        (∀ a, (∀ b, enum b = n → ¬(enum a < n ∧ (range (G0 a.1 a.2).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core).Nonempty)) →
          st'.G_cur a = st.G_cur a) := by
    intro n st
    by_cases hex : ∃ b : NegI, enum b = n
    · obtain ⟨b, hb_enum⟩ := hex
      let s_b : HdlI := handleOf b
      let A_n : Set NegI := {a : NegI | enum a < n ∧ (range (G0 a.1 a.2).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core).Nonempty}
      have hAn_fin : A_n.Finite :=
        (p1bStep3_uniDual_03D3A_lf_inter_compact hG0_lf (isCompact_range (G0 b.1 b.2).disc.disc.core.continuous)).subset
          fun _ ha => ha.2
      obtain ⟨k_n, a_list, haList_inj, haList_mem, haList_surj⟩ :
          ∃ (k_n : ℕ) (a_list : Fin k_n → NegI),
            Injective a_list ∧ (∀ i, a_list i ∈ A_n) ∧ (∀ a ∈ A_n, ∃ i, a_list i = a) := by
        let eA : Fin hAn_fin.toFinset.card ≃ hAn_fin.toFinset :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        refine ⟨hAn_fin.toFinset.card, fun i => (eA i).1,
          fun _ _ h => eA.injective (Subtype.ext h),
          fun i => hAn_fin.mem_toFinset.mp (eA i).2,
          fun a ha => ⟨eA.symm ⟨a, hAn_fin.mem_toFinset.mpr ha⟩, by simp⟩⟩
      -- Initial inner state at `j = 0`:
      let in₀ : UniDual03D3BInnerState P2 H G0 enum pairOfSlot n b a_list st.G_cur 0 :=
        { G_cur := st.G_cur, curSlot := st.curSlot, slot_α := st.slot_α, slot_sub := st.slot_sub,
          fin_dp := st.fin_dp, open_own := st.open_own, foreign_base := st.foreign_base,
          obs_clear := st.obs_clear, disj_pos := st.disj_pos,
          disj_live := fun a s q hlive => st.disj_live a s q (by
            rcases hlive with ⟨_, hge⟩ | ⟨_, hgt | ⟨heq, _⟩⟩
            · exact hge
            · exact le_of_lt hgt
            · exact le_of_eq heq.symm),
          mixed := st.mixed, untouched := st.untouched, same_off_done := fun _ _ => rfl,
          sep_lt := st.sep_lt, sep_done_b := fun i hi => absurd hi (Nat.not_lt_zero _),
          hits_eq := fun a c hac hc _ => st.hits_eq a c hac hc,
          hits_pt := fun a c u hac hc _ => st.hits_pt a c u hac hc,
          hits_germ := fun a c u hac hc _ => st.hits_germ a c u hac hc }
      -- Inner step `j → j + 1` (`j < k_n`): separate `a := a_list ⟨j, hj⟩` from `G0 b` using `03D1` + `03D2`!
      have hInnerStep : ∀ (j : ℕ), j ≤ k_n →
          Nonempty (UniDual03D3BInnerState P2 H G0 enum pairOfSlot n b a_list st.G_cur j) := by
        intro j; induction j with
        | zero => intro _; exact ⟨in₀⟩
        | succ j ih =>
          intro hj_le
          have hj_lt : j < k_n := Nat.lt_of_succ_le hj_le
          obtain ⟨cur⟩ := ih (Nat.le_of_lt hj_lt)
          let idx : Fin k_n := ⟨j, hj_lt⟩
          let a : NegI := a_list idx
          have ha_mem : a ∈ A_n := haList_mem idx
          have hab_ne : a ≠ b := fun h => ne_of_lt ha_mem.1 (by rw [h, hb_enum])
          have hab_cand : (a, b) ∈ CandPairs s_b := by
            refine ⟨rfl, hab_ne, ?_⟩
            rcases ha_mem.2 with ⟨x, hxa, hxb⟩
            exact ⟨x, hG0_mix12 a.1 a.2 ((G0 a.1 a.2).disc.disc.range_core_subset hxa),
              hG0_mix12 b.1 b.2 ((G0 b.1 b.2).disc.disc.range_core_subset hxb)⟩
          obtain ⟨q_use, hquse_pair⟩ := hPair_surj s_b (a, b) hab_cand
          exact uniDual_03D3B_innerStep P2 H G0 hG0_open hG0_for hG0_obs hG0_Zpos hG0_mix12 hG0_tr hG0_fin hG0_no3
            hFpos_cl hSlots_lf hG0_lf enum pairOfSlot n b hb_enum a_list haList_inj haList_mem st.G_cur j hj_lt
            q_use hquse_pair cur
      obtain ⟨fin_in⟩ := hInnerStep k_n le_rfl
      refine ⟨{
        G_cur := fin_in.G_cur, curSlot := fin_in.curSlot, slot_α := fin_in.slot_α, slot_sub := fin_in.slot_sub,
        fin_dp := fin_in.fin_dp, open_own := fin_in.open_own, foreign_base := fin_in.foreign_base,
        obs_clear := fin_in.obs_clear, disj_pos := fin_in.disj_pos,
        disj_live := fun a s q hge => fin_in.disj_live a s q (by
          by_cases hs : s = s_b
          · exact Or.inr ⟨hs, Or.inl (Nat.lt_of_succ_le hge)⟩
          · exact Or.inl ⟨hs, Nat.le_of_succ_le hge⟩),
        mixed := fin_in.mixed,
        untouched := fun c hc => fin_in.untouched c (Nat.le_of_succ_le hc),
        sep_lt := fun a₁ a₂ h1 h2 hne => by
          have hsep_b : ∀ a : NegI, enum a < n →
              Disjoint (range (fin_in.G_cur a).disc.disc.core) (range (G0 b.1 b.2).disc.disc.core) := fun a ha => by
            by_cases hhit : (range (G0 a.1 a.2).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core).Nonempty
            · obtain ⟨i, hi⟩ := haList_surj a ⟨ha, hhit⟩
              exact hi ▸ fin_in.sep_done_b i i.2
            · have hnd : ∀ i : Fin k_n, i.1 < k_n → a ≠ a_list i := fun i _ hEq =>
                hhit (hEq ▸ (haList_mem i).2)
              rw [Set.disjoint_iff_inter_eq_empty, fin_in.hits_eq a b (fun h => by subst h; omega) (le_of_eq hb_enum.symm) (fun _ => hnd)]
              exact Set.not_nonempty_iff_eq_empty.mp hhit
          by_cases h1b : a₁ = b
          · subst h1b
            have h2lt : enum a₂ < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) (fun h => hne.symm (henum_inj (h.trans hb_enum.symm)))
            rw [fin_in.untouched a₁ (le_of_eq hb_enum.symm)]
            exact (hsep_b a₂ h2lt).symm
          · by_cases h2b : a₂ = b
            · subst h2b
              have h1lt : enum a₁ < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) (fun h => h1b (henum_inj (h.trans hb_enum.symm)))
              rw [fin_in.untouched a₂ (le_of_eq hb_enum.symm)]
              exact hsep_b a₁ h1lt
            · exact fin_in.sep_lt a₁ a₂
                (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun h => h1b (henum_inj (h.trans hb_enum.symm)))
                (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun h => h2b (henum_inj (h.trans hb_enum.symm))) hne,
        hits_eq := fun a c hne hc => fin_in.hits_eq a c hne (Nat.le_of_succ_le hc) (fun h => by subst h; omega),
        hits_pt := fun a c u hne hc => fin_in.hits_pt a c u hne (Nat.le_of_succ_le hc) (fun h => by subst h; omega),
        hits_germ := fun a c u hne hc => fin_in.hits_germ a c u hne (Nat.le_of_succ_le hc) (fun h => by subst h; omega)
      }, fun a hno => fin_in.same_off_done a fun i _ hEq => hno b hb_enum (hEq ▸ haList_mem i)⟩
    · refine ⟨{
        G_cur := st.G_cur, curSlot := st.curSlot, slot_α := st.slot_α, slot_sub := st.slot_sub,
        fin_dp := st.fin_dp, open_own := st.open_own, foreign_base := st.foreign_base,
        obs_clear := st.obs_clear, disj_pos := st.disj_pos,
        disj_live := fun a s q hge => st.disj_live a s q (Nat.le_of_succ_le hge),
        mixed := st.mixed,
        untouched := fun c hc => st.untouched c (Nat.le_of_succ_le hc),
        sep_lt := fun a₁ a₂ h1 h2 => st.sep_lt a₁ a₂
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun h => hex ⟨a₁, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun h => hex ⟨a₂, h⟩),
        hits_eq := fun a c hne hc => st.hits_eq a c hne (Nat.le_of_succ_le hc),
        hits_pt := fun a c u hne hc => st.hits_pt a c u hne (Nat.le_of_succ_le hc),
        hits_germ := fun a c u hne hc => st.hits_germ a c u hne (Nat.le_of_succ_le hc)
      }, fun _ _ => rfl⟩
  -- Step 6: Run `Nat.rec` and stabilize each `a : NegI` after its finite colliding future `B_a`!
  obtain ⟨S, hS_step⟩ :
      ∃ S : ∀ n : ℕ, UniDual03D3BState P2 H G0 enum pairOfSlot n,
        ∀ n a,
          (∀ b, enum b = n → ¬(enum a < n ∧ (range (G0 a.1 a.2).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core).Nonempty)) →
          (S (n + 1)).G_cur a = (S n).G_cur a := by
    let S_rec : ∀ n : ℕ, UniDual03D3BState P2 H G0 enum pairOfSlot n :=
      Nat.rec st₀ fun n st => (hOuterStep n st).choose
    refine ⟨S_rec, ?_⟩
    intro n
    exact (hOuterStep n (S_rec n)).choose_spec
  let B_fut (a : NegI) : Set NegI :=
    {b : NegI | enum a < enum b ∧ (range (G0 a.1 a.2).disc.disc.core ∩ range (G0 b.1 b.2).disc.disc.core).Nonempty}
  have hBfut_fin (a : NegI) : (B_fut a).Finite :=
    (p1bStep3_uniDual_03D3A_lf_inter_compact hG0_lf (isCompact_range (G0 a.1 a.2).disc.disc.core.continuous)).subset
      fun _ hb => hb.2.mono (by rw [inter_comm])
  obtain ⟨N_stab, hNstab_gt, hNstab_fut⟩ :
      ∃ N_stab : NegI → ℕ,
        (∀ a, enum a < N_stab a) ∧
        (∀ a b, b ∈ B_fut a → enum b < N_stab a) := by
    refine ⟨fun a => (hBfut_fin a).toFinset.sup enum + enum a + 1, fun a => by dsimp only; omega, fun a b hb => ?_⟩
    have hb_mem : b ∈ (hBfut_fin a).toFinset := (hBfut_fin a).mem_toFinset.mpr hb
    have hsup : enum b ≤ (hBfut_fin a).toFinset.sup enum := Finset.le_sup (f := enum) hb_mem
    dsimp only; omega
  have hS_stab : ∀ a n, N_stab a ≤ n → (S n).G_cur a = (S (N_stab a)).G_cur a := by
    intro a n hn
    induction n with
    | zero => have := hNstab_gt a; omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hn with hEq | hlt
      · rw [hEq]
      · have hle : N_stab a ≤ m := Nat.le_of_lt_succ hlt
        have hstep : (S (m + 1)).G_cur a = (S m).G_cur a := hS_step m a fun b hb ⟨hlt_b, hhit⟩ => by
          have := hNstab_fut a b ⟨hb ▸ hlt_b, hhit⟩; omega
        exact hstep.trans (ih hle)
  let F7_neg : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1) :=
    fun k t => (S (N_stab ⟨k, t⟩)).G_cur ⟨k, t⟩
  have hF7_neg_pw : Pairwise fun a₁ a₂ : NegI =>
      Disjoint (range (F7_neg a₁.1 a₁.2).disc.disc.core) (range (F7_neg a₂.1 a₂.2).disc.disc.core) := by
    intro a₁ a₂ hne
    let N := max (N_stab a₁) (N_stab a₂)
    have h1 : F7_neg a₁.1 a₁.2 = (S N).G_cur a₁ := (hS_stab a₁ N (le_max_left _ _)).symm
    have h2 : F7_neg a₂.1 a₂.2 = (S N).G_cur a₂ := (hS_stab a₂ N (le_max_right _ _)).symm
    rw [h1, h2]
    exact (S N).sep_lt a₁ a₂
      (lt_of_lt_of_le (hNstab_gt a₁) (le_max_left _ _))
      (lt_of_lt_of_le (hNstab_gt a₂) (le_max_right _ _)) hne
  refine ⟨H.F7_pos, F7_neg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H.F7_pos_open_own
  · exact H.F7_pos_foreign_base
  · exact H.F7_pos_obs
  · exact H.F7_pos_pw_same
  · exact H.F7_pos_pw_cross
  · exact H.F7_pos_mixed
  · exact fun k t => (S (N_stab ⟨k, t⟩)).open_own ⟨k, t⟩
  · exact fun k t => (S (N_stab ⟨k, t⟩)).foreign_base ⟨k, t⟩
  · exact fun k t => (S (N_stab ⟨k, t⟩)).obs_clear ⟨k, t⟩
  · exact fun k t₁ t₂ hne => @hF7_neg_pw ⟨k, t₁⟩ ⟨k, t₂⟩ (fun h => hne (by cases h; rfl))
  · exact fun k l hne t₁ t₂ => @hF7_neg_pw ⟨k, t₁⟩ ⟨l, t₂⟩ (fun h => hne (congrArg Sigma.fst h))
  · exact fun k t l s => ((S (N_stab ⟨l, s⟩)).disj_pos ⟨l, s⟩ ⟨k, t⟩).symm
  · exact fun k t => (S (N_stab ⟨k, t⟩)).mixed ⟨k, t⟩

end UniDual03D3BSeparation

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_03D3B_build_F7_pos_and_neg
