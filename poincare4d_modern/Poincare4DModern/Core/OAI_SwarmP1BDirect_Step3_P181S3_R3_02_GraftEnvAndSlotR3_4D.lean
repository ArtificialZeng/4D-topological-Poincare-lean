import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_R3_01_BuildSlotR3_4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_03_SrawThinRoomsAndSlotSplit4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_14_GraftWithExtra4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_16_RebuiltHandleImage4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_17_HandlewiseGraftInput4D

/-!
# Pillar 1B Direct V2 Step 3 — `P1_rich` Lane R3 Part 02:
# Post-Graft Transport to `env_r3` & `slot_r3` (Field E) and `PreparedGraftEnvs` Closure
(`OAI_SwarmP1BDirect_Step3_P181S3_R3_02_GraftEnvAndSlotR3_4D`)

Bridges pre-grafting single-handle resolution data on `(C1.T6 k, S0.dec k)` directly across
simultaneous `(-)`-side Stage-6 grafting (`CdxS1_14.cdxS1_graft_base_with_extra` + `CdxS1_15` +
`CdxS1_16` + `CdxS1_17` + `CdxUltra3A_08`) to construct live post-grafting Field (E) environments
and dual slots `(env_r3, slot_r3)`:

1. **Pre-Graft Exterior Dual Packet (`P181S3R3PreGraftDualHandlePkg`) & Graft-Transport Engine
   (`p181s3_r3_transport_preGraft_to_roomTMinus`, `p181s3_r3_transport_preGraft_to_handleEnv`)**:
   Transports any pre-grafting height-3 exterior `(+)`-dual `(T_ext, D_ext, S₂', j', S_B)` across
   `cdxS1_graft_base_with_extra` into exact `P1BStep3UniDualRoomTMinusPkg` and
   `P1BStep3UniDualHandleEnv` on the grafted tower `(B.T6, B.dec)` inside the clean handle room
   `W_h = U_room \ Z_Sraw_core`, automatically discharging `hBase_sub` and `hH3Ax_sub` via
   `uniDual_baseRest` + `axisCircles ⊆ ⋃ h₃`!
2. **Minus-Room `hV_keep` Derivation (`p181s3_r3_Vpriv_disj_keep_of_minusRoom`)**:
   Derives `CdxS1GraftAt.hV_keep` automatically from `V_priv ⊆ cdxUltra3A_minusRoom` plus
   disjointness from `cdxS1_h2Body5`, `r₂`, and `r₃⁺`.
3. **Global Handlewise Graft + `PreparedGraftEnvs` + Field (E) + `P1_rich` Assembly
   (`p181s3_r3_graft_and_build_preparedGraftEnvs`,
    `p181s3_r3_build_global_fieldE_of_resolvedHandles`,
    `p181s3_r3_piece1Rich_of_resolvedHandles`)**:
   Given `R : P181S3S1_03CleanRoomsPkg P0` and a pre-grafting resolved handle family
   `P181S3R3ResolvedHandlePkg R h` (matching `UniDualS1ResolvedHandlePkg` field-for-field with
   `K_priv`-clean `D_ext`), executes handlewise grafting with `K_more := W ∩ Φ⁻¹'(⋃ D_ext)`,
   discharges `P1BStep3P181S3_S1_PreparedGraftEnvs`, produces live `(env_r3, slot_r3)` with
   `hSlot_disj_UA1` & `hSlot_disj_Dpos3` inside `W_h`, and assembles full
   `P1BStep3P181S3_Step1Piece1RichData C1 S0 P0`!

Clean Lean 4 proof (standard axioms only).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section GraftEnvAndSlotR3

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-! ## Section 1 — Pure Tower-Level Transport Across `p1bStep3_rebuiltDecomp` -/

/-- Exact set-level equivalence between `cdxS1_h2Body5` and the nested union form used by
`UniDual_P181_S1_01_ResolveHandle4D`. -/
lemma p181s3_r3_h2Body5_eq_nested {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    cdxS1_h2Body5 dec i₁ i₂ =
      (dec.r₃ i₁ i₂).support ∪
        ⋃ i₃ : (dec.r₃ i₁ i₂).Outlet,
          ((dec.r₄ i₁ i₂ i₃).support ∪
            ⋃ i₄ : (dec.r₄ i₁ i₂ i₃).Outlet, (dec.r₅ i₁ i₂ i₃ i₄).support) := by
  ext x
  simp only [cdxS1_h2Body5, mem_union, mem_iUnion]
  constructor
  · rintro ((h3 | ⟨a, h4⟩) | ⟨a, b, h5⟩)
    · exact Or.inl h3
    · exact Or.inr ⟨a, Or.inl h4⟩
    · exact Or.inr ⟨a, Or.inr ⟨b, h5⟩⟩
  · rintro (h3 | ⟨a, h4 | ⟨b, h5⟩⟩)
    · exact Or.inl (Or.inl h3)
    · exact Or.inl (Or.inr ⟨a, h4⟩)
    · exact Or.inr ⟨a, b, h5⟩

/-- Every `r₃.axisCircles` point on an uncapped Stage-3 surface lies in some child `h₃` support. -/
lemma p181s3_r3_axisCircles_sub_iUnion_h3 {T : Tower} (dec : SixLevelTowerDecomp T)
    (ha : T.Admissible) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    (dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles ⊆
      ⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, (dec.h₃ i₁ i₂ i₃).support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨p, hp, f, u, rfl⟩ := (dec.r₃ i₁ i₂).surface.sites.axisCircles_iff.mp hs
  let i₃ : (dec.r₃ i₁ i₂).Outlet := ⟨(⟨p, hp⟩, f), Or.inl rfl⟩
  refine mem_iUnion.mpr ⟨i₃, (dec.h₃ i₁ i₂ i₃).inlet_subset ?_⟩
  rw [(ha₃.entry i₃).framedCircle_image_eq, TowerStage.outletCircle,
    FramedCircle.image_eq_range_circle, (dec.r₃ i₁ i₂).surface.circle_outgoingBoundary]
  exact ⟨u, rfl⟩

private lemma r3_02_h2Body5_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    cdxS1_h2Body5 dec i₁ i₂ ⊆ (dec.h₂ i₁ i₂).support := by
  refine union_subset (union_subset
    (dec.eq₃ i₁ i₂ ▸ Tower.stage _)
    (iUnion_subset fun i₃ =>
      (dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage _).trans (dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃)))
    (iUnion₂_subset fun i₃ i₄ =>
      ((dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage _).trans
        (dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄)).trans
        (dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃))

private lemma r3_02_stage6_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) :
    (dec.stage6 j).support ⊆ (dec.h₂ j.1 j.2.1).support := by
  rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
  have h5 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _
  have h4 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅
  have h3 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support :=
    dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄
  have h2 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support :=
    dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃
  exact h5.trans (h4.trans (h3.trans h2))

private lemma r3_02_stage6_sub_h3 {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) (i₃ : (dec.r₃ i₁ i₂).Outlet)
    (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) :
    (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by
  have h5 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _
  have h4 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅
  have h3 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support :=
    dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄
  exact h5.trans (h4.trans h3)

private lemma r3_02_stage5Outlet_sub_h2Body5 {T : Tower} (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) :
    (dec.stage5OutletCircle j).support ⊆ cdxS1_h2Body5 dec j.1 j.2.1 := by
  rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
  intro x hx
  exact Or.inr (mem_iUnion₂.mpr ⟨i₃, i₄, (dec.r₅ i₁ i₂ i₃ i₄).nostrict ((dec.r₅ i₁ i₂ i₃ i₄).tips i₅ hx)⟩)

private lemma r3_02_rebuilt_r3_eq {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hTow : T' = dec.rebuildTower r₆')
    (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec r₆')
    (hr1 : dec'.r₁ = dec.r₁) (hr2 : ∀ i₁, dec'.r₂ i₁ = dec.r₂ (hr1 ▸ i₁))
    (i₁ : dec'.r₁.Outlet) (i₂ : (dec'.r₂ i₁).Outlet) :
    dec'.r₃ i₁ i₂ = dec.r₃ (hr1 ▸ i₁) (hr2 i₁ ▸ i₂) := by
  subst hTow; subst hDec; rfl

private lemma r3_02_rebuilt_r2_eq {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hTow : T' = dec.rebuildTower r₆')
    (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec r₆')
    (hr1 : dec'.r₁ = dec.r₁)
    (i₁ : dec'.r₁.Outlet) :
    dec'.r₂ i₁ = dec.r₂ (hr1 ▸ i₁) := by
  subst hTow; subst hDec; rfl

private lemma r3_02_rebuilt_isPlus2_eq {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hTow : T' = dec.rebuildTower r₆')
    (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec r₆')
    (hr1 : dec'.r₁ = dec.r₁) (hr2 : ∀ i₁, dec'.r₂ i₁ = dec.r₂ (hr1 ▸ i₁))
    (i₁ : dec'.r₁.Outlet) (i₂ : (dec'.r₂ i₁).Outlet) :
    dec'.isPlus2 i₂ = dec.isPlus2 (hr2 i₁ ▸ i₂) := by
  subst hTow; subst hDec; rfl

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma r3_02_rebuilt_dual_h2_image_eq {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (stage_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (Φold Φgraft : complexTwoSpace → M)
    (Φnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → complexTwoSpace → M)
    (hTow : T' = dec.rebuildTower (dec.replaceMinusStage6 stage_new))
    (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 stage_new))
    (hr1 : dec'.r₁ = dec.r₁) (hr2 : ∀ i₁, dec'.r₂ i₁ = dec.r₂ (hr1 ▸ i₁))
    (hBody : EqOn Φgraft Φold dec.body5Support)
    (hNew : ∀ j, EqOn Φgraft (Φnew j) (stage_new j).support)
    (i₁ : dec'.r₁.Outlet) (i₂ : (dec'.r₂ i₁).Outlet) (hp : dec'.isPlus2 i₂ = true) :
    let i₁₀ := hr1 ▸ i₁
    let i₂₀ := hr2 i₁ ▸ i₂
    let i₂d₀ := p1bStep3_dualStage2Outlet dec i₂₀
    let a₀ : CdxS1PosHandle dec :=
      ⟨i₁₀, ⟨i₂₀, r3_02_rebuilt_isPlus2_eq dec _ hTow dec' hDec hr1 hr2 i₁ i₂ ▸ hp⟩⟩
    Φgraft '' (dec'.h₂ i₁ (p1bStep3_dualStage2Outlet dec' i₂)).support =
      Φold '' cdxS1_h2Body5 dec i₁₀ i₂d₀ ∪
      ⋃ q : CdxS1Stage5Tail dec i₁₀ i₂d₀,
        Φnew (cdxS1_posHandleStage5Equiv dec ⟨a₀, q⟩) ''
          (stage_new (cdxS1_posHandleStage5Equiv dec ⟨a₀, q⟩)).support := by
  subst hTow; subst hDec
  intro i₁₀ i₂₀ i₂d₀ a₀
  have hm : dec.isPlus2 i₂d₀ = false := cdxUltra3A_dual_isMinus dec i₂₀ hp
  exact cdxS1_rebuilt_minus_h2_image_eq dec Φold Φgraft stage_new Φnew hBody hNew i₁ i₂d₀ hm

/-- Pure tower-level decomposition of the rebuilt `baseRest` source support: every point either
lies in the original `baseRest` source support intersected with `body5Support ∪ (+)-Stage 6`,
OR lies in `(stage_new jm).interiorSupport` for a negative Stage-5 index `jm` belonging to a
DIFFERENT handle from `(i₁₀, i₂₀)`! -/
private lemma r3_02_rebuilt_baseRest_source_split
    {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (stage_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (hStage_germ : ∀ j, SameBoundaryGerm (stage_new j).surface.attachingBoundary.chart
      (dec.stage5OutletCircle j.1).chart)
    (hTow : T' = dec.rebuildTower (dec.replaceMinusStage6 stage_new))
    (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 stage_new))
    (hr1 : dec'.r₁ = dec.r₁) (hr2 : ∀ i₁, dec'.r₂ i₁ = dec.r₂ (hr1 ▸ i₁))
    (i₁ : dec'.r₁.Outlet) (i₂ : (dec'.r₂ i₁).Outlet) (hp : dec'.isPlus2 i₂ = true) :
    let i₁₀ := hr1 ▸ i₁
    let i₂₀ := hr2 i₁ ▸ i₂
    let i₂d₀ := p1bStep3_dualStage2Outlet dec i₂₀
    let S_rest' : Set complexTwoSpace :=
      dec'.r₁.support ∪
      (⋃ (i₁' : dec'.r₁.Outlet) (_ : i₁' ≠ i₁), (dec'.h₁ i₁').support) ∪
      (⋃ (i₂' : (dec'.r₂ i₁).Outlet) (_ : i₂' ≠ i₂ ∧ i₂' ≠ p1bStep3_dualStage2Outlet dec' i₂),
        (dec'.h₂ i₁ i₂').support) ∪
      (⋃ i₃ : (dec'.r₃ i₁ i₂).Outlet, (dec'.h₃ i₁ i₂ i₃).support)
    let S_rest : Set complexTwoSpace :=
      dec.r₁.support ∪
      (⋃ (i₁' : dec.r₁.Outlet) (_ : i₁' ≠ i₁₀), (dec.h₁ i₁').support) ∪
      (⋃ (i₂' : (dec.r₂ i₁₀).Outlet) (_ : i₂' ≠ i₂₀ ∧ i₂' ≠ i₂d₀), (dec.h₂ i₁₀ i₂').support) ∪
      (⋃ i₃ : (dec.r₃ i₁₀ i₂₀).Outlet, (dec.h₃ i₁₀ i₂₀ i₃).support)
    let K_keep_body : Set complexTwoSpace :=
      dec.body5Support ∪
        ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support
    ∀ x ∈ S_rest',
      (x ∈ S_rest ∧ x ∈ K_keep_body) ∨
      ∃ jm : {j : dec.Stage5Idx // dec.isPlus5 j = false},
        (⟨jm.1.1, jm.1.2.1⟩ : Σ u : dec.r₁.Outlet, (dec.r₂ u).Outlet) ≠ ⟨i₁₀, i₂d₀⟩ ∧
        x ∈ (stage_new jm).interiorSupport := by
  subst hTow; subst hDec
  intro i₁₀ i₂₀ i₂d₀ S_rest' S_rest K_keep_body x hx
  let rnew := dec.replaceMinusStage6 stage_new
  -- Helper: classify any `x ∈ (rebuilt.h₂ a o).support` when `⟨a, o⟩ ≠ ⟨i₁, i₂d₀⟩`.
  have hClassH2 : ∀ (a : dec.r₁.Outlet) (o : (dec.r₂ a).Outlet)
      (hne : (⟨a, o⟩ : Σ u : dec.r₁.Outlet, (dec.r₂ u).Outlet) ≠ ⟨i₁, i₂d₀⟩) (y : complexTwoSpace),
      y ∈ ((p1bStep3_rebuiltDecomp dec rnew).h₂ a o).support →
      (y ∈ (dec.h₂ a o).support ∧ y ∈ K_keep_body) ∨
      ∃ jm : {j : dec.Stage5Idx // dec.isPlus5 j = false},
        (⟨jm.1.1, jm.1.2.1⟩ : Σ u : dec.r₁.Outlet, (dec.r₂ u).Outlet) ≠ ⟨i₁, i₂d₀⟩ ∧
        y ∈ (stage_new jm).interiorSupport := by
    intro a o hne y hy
    rw [cdxS1_rebuilt_h2_support dec rnew a o] at hy
    rcases hy with hb5 | hq
    · exact Or.inl ⟨r3_02_h2Body5_sub_h2 dec a o hb5, Or.inl (cdxS1_h2Body5_sub_body5 dec a o hb5)⟩
    · rcases mem_iUnion.mp hq with ⟨q, hqy⟩
      let j : dec.Stage5Idx := ⟨a, o, q.1, q.2.1, q.2.2⟩
      by_cases hpl : dec.isPlus5 j = false
      · let jm : {j : dec.Stage5Idx // dec.isPlus5 j = false} := ⟨j, hpl⟩
        have hr_eq : rnew j = stage_new jm := by
          simp only [rnew, SixLevelTowerDecomp.replaceMinusStage6, hpl, ↓reduceDIte]
        rw [hr_eq] at hqy
        rcases hqy with hSurf | hCap
        · by_cases hbd : y ∈ (stage_new jm).surface.attachingBoundary.support
          · rw [(hStage_germ jm).framedCircle_image_eq] at hbd
            have hb5 : y ∈ cdxS1_h2Body5 dec a o := r3_02_stage5Outlet_sub_h2Body5 dec j hbd
            exact Or.inl ⟨r3_02_h2Body5_sub_h2 dec a o hb5, Or.inl (cdxS1_h2Body5_sub_body5 dec a o hb5)⟩
          · exact Or.inr ⟨jm, hne, Or.inl ⟨hSurf, hbd⟩⟩
        · exact Or.inr ⟨jm, hne, Or.inr hCap⟩
      · have hpt : dec.isPlus5 j = true := Bool.eq_true_of_not_eq_false hpl
        have hr_eq : rnew j = dec.stage6 j := by
          simp only [rnew, SixLevelTowerDecomp.replaceMinusStage6, hpl, ↓reduceDIte]
        rw [hr_eq] at hqy
        exact Or.inl ⟨r3_02_stage6_sub_h2 dec j hqy, Or.inr (mem_iUnion.mpr ⟨⟨j, hpt⟩, hqy⟩)⟩
  rcases hx with ((hr1x | hh1x) | hh2x) | hh3x
  · exact Or.inl ⟨Or.inl (Or.inl (Or.inl hr1x)),
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr1x))))⟩
  · rcases mem_iUnion₂.mp hh1x with ⟨i₁', hi₁', hx1⟩
    change x ∈ (Tower.attach (dec.r₂ i₁') (fun o => (p1bStep3_rebuiltDecomp dec rnew).h₂ i₁' o)).support at hx1
    rcases hx1 with hr2x | ho
    · exact Or.inl ⟨Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁', hi₁', dec.eq₂ i₁' ▸ Tower.stage _ hr2x⟩))),
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁', hr2x⟩)))))⟩
    · rcases mem_iUnion.mp ho with ⟨o, hox⟩
      have hne : (⟨i₁', o⟩ : Σ u : dec.r₁.Outlet, (dec.r₂ u).Outlet) ≠ ⟨i₁, i₂d₀⟩ :=
        fun h => hi₁' (congrArg Sigma.fst h)
      rcases hClassH2 i₁' o hne x hox with ⟨h2, hk⟩ | hnew
      · exact Or.inl ⟨Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁', hi₁', dec.eq₂ i₁' ▸ Tower.child_subset _ o h2⟩))), hk⟩
      · exact Or.inr hnew
  · rcases mem_iUnion₂.mp hh2x with ⟨i₂', ⟨hi₂'2, hi₂'d⟩, hx2⟩
    have hne : (⟨i₁, i₂'⟩ : Σ u : dec.r₁.Outlet, (dec.r₂ u).Outlet) ≠ ⟨i₁, i₂d₀⟩ :=
      fun h => hi₂'d (eq_of_heq (Sigma.mk.inj h).2)
    rcases hClassH2 i₁ i₂' hne x hx2 with ⟨h2, hk⟩ | hnew
    · exact Or.inl ⟨Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₂', ⟨hi₂'2, hi₂'d⟩, h2⟩)), hk⟩
    · exact Or.inr hnew
  · rcases mem_iUnion.mp hh3x with ⟨i₃, hx3⟩
    change x ∈ (Tower.attach (dec.r₄ i₁ i₂ i₃) fun i₄ =>
      Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) fun i₅ =>
        Tower.singleStage (rnew ⟨i₁, i₂, i₃, i₄, i₅⟩)).support at hx3
    rcases hx3 with hr4 | hx4
    · exact Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨i₃, dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage _ hr4⟩),
        Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁, i₂, mem_iUnion.mpr ⟨i₃, hr4⟩⟩)))⟩
    · rcases mem_iUnion.mp hx4 with ⟨i₄, hr5 | hx5⟩
      · exact Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨i₃,
            (dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄) (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage _ hr5)⟩),
          Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁, i₂, mem_iUnion₂.mpr ⟨i₃, i₄, hr5⟩⟩))⟩
      · rcases mem_iUnion.mp hx5 with ⟨i₅, hx6⟩
        let j : dec.Stage5Idx := ⟨i₁, i₂, i₃, i₄, i₅⟩
        have hj_plus : dec.isPlus5 j = true := hp
        have hnf : ¬ dec.isPlus5 j = false := by rw [hj_plus]; decide
        have hr_eq : rnew j = dec.stage6 j := by
          simp only [rnew, SixLevelTowerDecomp.replaceMinusStage6, hnf, ↓reduceDIte]
        dsimp only at hx6
        rw [Tower.singleStage_W] at hx6
        rw [hr_eq] at hx6
        exact Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨i₃, r3_02_stage6_sub_h3 dec i₁ i₂ i₃ i₄ i₅ hx6⟩),
          Or.inr (mem_iUnion.mpr ⟨⟨j, hj_plus⟩, hx6⟩)⟩

/-! ## Section 2 — Minus-Room `hV_keep` Derivation Helper -/

private lemma r3_02_h2_sub_h1 {T : Tower} (dec : SixLevelTowerDecomp T)
    (a₁ : dec.r₁.Outlet) (a₂ : (dec.r₂ a₁).Outlet) :
    (dec.h₂ a₁ a₂).support ⊆ (dec.h₁ a₁).support := by
  rw [dec.eq₂ a₁]; exact Tower.child_subset _ a₂

private lemma r3_02_r2_sub_h1 {T : Tower} (dec : SixLevelTowerDecomp T) (a₁ : dec.r₁.Outlet) :
    (dec.r₂ a₁).support ⊆ (dec.h₁ a₁).support := by
  rw [dec.eq₂ a₁]; exact Tower.stage _

private lemma r3_02_r3_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (a₁ : dec.r₁.Outlet) (a₂ : (dec.r₂ a₁).Outlet) :
    (dec.r₃ a₁ a₂).support ⊆ (dec.h₂ a₁ a₂).support := by
  rw [dec.eq₃ a₁ a₂]; exact Tower.stage _

private lemma r3_02_r4_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (a₁ : dec.r₁.Outlet) (a₂ : (dec.r₂ a₁).Outlet) (a₃ : (dec.r₃ a₁ a₂).Outlet) :
    (dec.r₄ a₁ a₂ a₃).support ⊆ (dec.h₂ a₁ a₂).support := by
  rw [dec.eq₃ a₁ a₂]
  refine Subset.trans ?_ (Tower.child_subset _ a₃)
  rw [dec.eq₄ a₁ a₂ a₃]; exact Tower.stage _

private lemma r3_02_r5_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (a₁ : dec.r₁.Outlet) (a₂ : (dec.r₂ a₁).Outlet) (a₃ : (dec.r₃ a₁ a₂).Outlet)
    (a₄ : (dec.r₄ a₁ a₂ a₃).Outlet) :
    (dec.r₅ a₁ a₂ a₃ a₄).support ⊆ (dec.h₂ a₁ a₂).support := by
  rw [dec.eq₃ a₁ a₂]
  refine Subset.trans ?_ (Tower.child_subset _ a₃)
  rw [dec.eq₄ a₁ a₂ a₃]
  refine Subset.trans ?_ (Tower.child_subset _ a₄)
  rw [dec.eq₅ a₁ a₂ a₃ a₄]; exact Tower.stage _

set_option maxHeartbeats 800000 in
/-- Automatically derives `CdxS1GraftAt.hV_keep` for any `V_priv ⊆ cdxUltra3A_minusRoom` that
avoids the handle's own Stage-3/4/5 negative body `cdxS1_h2Body5`, `r₂`, and `r₃⁺`. -/
theorem p181s3_r3_Vpriv_disj_keep_of_minusRoom
    (hCol : P1BStep3CollarAndLShrunk C1)
    {P0' : P1BStep3Prop181Step0Data C1 S0}
    (R : CdxUltra3AInitialRooms P0')
    (h : CdxUltra3AHandleIdx S0)
    {V_priv : Set M}
    (hV_sub : V_priv ⊆ cdxUltra3A_minusRoom R h)
    (hV_disj_b5 : Disjoint V_priv
      ((C1.T6 h.1).Φ '' cdxS1_h2Body5 (S0.dec h.1) h.2.1
        (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1)))
    (hV_disj_r2 : Disjoint V_priv ((C1.T6 h.1).Φ '' ((S0.dec h.1).r₂ h.2.1).surface.image))
    (hV_disj_r3 : Disjoint V_priv ((C1.T6 h.1).Φ '' ((S0.dec h.1).r₃ h.2.1 h.2.2.1).surface.image)) :
    Disjoint V_priv ((C1.T6 h.1).Φ '' (S0.K_keep h.1) ∪ range (C1.T6 h.1).collar.collarMap) := by
  let T6 := C1.T6 h.1
  let dec := S0.dec h.1
  let i₁ := h.2.1; let i₂ := h.2.2.1; let i₂d := p1bStep3_dualStage2Outlet dec i₂
  have hm_i2d : dec.isPlus2 i₂d = false := cdxUltra3A_dual_isMinus dec i₂ h.2.2.2
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hBase_part := (uniDual_baseRest_props T6 dec i₁ i₂ (hCol h.1 dec i₁)).2.2.2
  have hKkeep_sub_W : S0.K_keep h.1 ⊆ T6.W :=
    (union_subset
      (union_subset (dec.body5Support_subset.trans subset_union_left)
        ((S0.L_min_sub h.1).trans subset_union_right))
      (iUnion_subset fun jP => (dec.stage6_subset jP.1).trans subset_union_left)).trans T6.base_sub
  have hh2d_sub_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W :=
    (cdxUltra3A_h2_sub_tower dec i₁ i₂d).trans (subset_union_left.trans T6.base_sub)
  rw [Set.disjoint_left]
  intro y hyV hyK
  have hyBase : y ∈ T6.baseCarrier := by
    rcases hyK with ⟨x, hxK, rfl⟩ | hcol
    · rcases hxK with (hb5 | hL) | hP
      · exact Or.inl ⟨x, Or.inl (dec.body5Support_subset hb5), rfl⟩
      · exact Or.inl ⟨x, Or.inr (S0.L_min_sub h.1 hL), rfl⟩
      · rcases mem_iUnion.mp hP with ⟨jP, hjP⟩
        exact Or.inl ⟨x, Or.inl (dec.stage6_subset jP.1 hjP), rfl⟩
    · exact Or.inr hcol
  rcases hBase_part hyBase with ((hRest | hh2d) | hr2) | hr3
  · exact (hV_sub hyV).2 hRest
  · rcases hyK with ⟨xK, hxK, hxKeq⟩ | hcol
    · rcases hh2d with ⟨x₂, hx₂, hx₂eq⟩
      have hxEq : xK = x₂ := T6.injective (hKkeep_sub_W hxK) (hh2d_sub_W hx₂) (hxKeq.trans hx₂eq.symm)
      subst hxEq
      by_cases hbd : xK ∈ (dec.h₂ i₁ i₂d).attachingBoundary.support
      · have hr2_mem : xK ∈ (dec.r₂ i₁).surface.image := by
          have hc : xK ∈ (dec.r₂ i₁).support := by
            have hct := ha₂.contact i₂d; rw [← hct] at hbd; exact hbd.1
          rcases hc with hS | ⟨hC, _⟩
          · exact hS
          · cases hC
        exact Set.disjoint_left.mp hV_disj_r2 hyV ⟨xK, hr2_mem, hxKeq⟩
      · have hx_int2 : xK ∈ (dec.h₂ i₁ i₂d).interiorSupport := ⟨hx₂, hbd⟩
        have hx_int1 : xK ∈ (dec.h₁ i₁).interiorSupport := by
          rw [dec.eq₂ i₁]; exact ha₂.inside i₂d ((dec.h₂ i₁ i₂d).nostrict hx_int2)
        rcases hxK with (hb5 | hL) | hP
        · rcases hb5 with ((hr12 | hr3) | hr4) | hr5
          · rcases hr12 with hr1 | hr2u
            · exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) hx_int1 hr1
            · rcases mem_iUnion.mp hr2u with ⟨a₁, ha₁_r2⟩
              by_cases ha_eq : a₁ = i₁
              · subst ha_eq; exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂d) hx_int2 ha₁_r2
              · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm ha_eq)) hx_int1
                  (r3_02_r2_sub_h1 dec a₁ ha₁_r2)
          · rcases mem_iUnion₂.mp hr3 with ⟨a₁, a₂, ha3⟩
            by_cases ha1 : a₁ = i₁
            · subst ha1
              by_cases ha2 : a₂ = i₂d
              · subst ha2
                exact Set.disjoint_left.mp hV_disj_b5 hyV ⟨xK, Or.inl (Or.inl ha3), hxKeq⟩
              · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm ha2)) hx_int2
                  (r3_02_r3_sub_h2 dec a₁ a₂ ha3)
            · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm ha1)) hx_int1
                (r3_02_h2_sub_h1 dec a₁ a₂ (r3_02_r3_sub_h2 dec a₁ a₂ ha3))
          · rcases mem_iUnion₂.mp hr4 with ⟨a₁, a₂, hu4⟩
            rcases mem_iUnion.mp hu4 with ⟨a₃, ha4⟩
            by_cases ha1 : a₁ = i₁
            · subst ha1
              by_cases ha2 : a₂ = i₂d
              · subst ha2
                exact Set.disjoint_left.mp hV_disj_b5 hyV ⟨xK, Or.inl (Or.inr (mem_iUnion.mpr ⟨a₃, ha4⟩)), hxKeq⟩
              · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm ha2)) hx_int2
                  (r3_02_r4_sub_h2 dec a₁ a₂ a₃ ha4)
            · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm ha1)) hx_int1
                (r3_02_h2_sub_h1 dec a₁ a₂ (r3_02_r4_sub_h2 dec a₁ a₂ a₃ ha4))
          · rcases mem_iUnion₂.mp hr5 with ⟨a₁, a₂, hu5⟩
            rcases mem_iUnion₂.mp hu5 with ⟨a₃, a₄, ha5⟩
            by_cases ha1 : a₁ = i₁
            · subst ha1
              by_cases ha2 : a₂ = i₂d
              · subst ha2
                exact Set.disjoint_left.mp hV_disj_b5 hyV ⟨xK, Or.inr (mem_iUnion₂.mpr ⟨a₃, a₄, ha5⟩), hxKeq⟩
              · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm ha2)) hx_int2
                  (r3_02_r5_sub_h2 dec a₁ a₂ a₃ a₄ ha5)
            · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm ha1)) hx_int1
                (r3_02_h2_sub_h1 dec a₁ a₂ (r3_02_r5_sub_h2 dec a₁ a₂ a₃ a₄ ha5))
        · exact Set.disjoint_left.mp (hCol h.1 dec i₁) (Or.inr ⟨xK, S0.L_min_sub h.1 hL, hxKeq⟩)
            ⟨xK, r3_02_h2_sub_h1 dec i₁ i₂d hx₂, hxKeq⟩
        · rcases mem_iUnion.mp hP with ⟨⟨jP, hjP_plus⟩, hjP⟩
          by_cases ha1 : jP.1 = i₁
          · have hjP_h2 : xK ∈ (dec.h₂ jP.1 jP.2.1).support := r3_02_stage6_sub_h2 dec jP hjP
            rcases jP with ⟨a₁, a₂, a₃, a₄, a₅⟩; dsimp only at ha1 hjP_plus hjP_h2; subst ha1
            have ha2 : a₂ ≠ i₂d := fun he => by
              rw [he] at hjP_plus
              change dec.isPlus2 i₂d = true at hjP_plus
              rw [hm_i2d] at hjP_plus; exact Bool.false_ne_true hjP_plus
            exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm ha2)) hx_int2 hjP_h2
          · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm ha1)) hx_int1
              (r3_02_h2_sub_h1 dec jP.1 jP.2.1 (r3_02_stage6_sub_h2 dec jP hjP))
    · exact Set.disjoint_left.mp (hCol h.1 dec i₁) (Or.inl hcol)
        (image_mono (r3_02_h2_sub_h1 dec i₁ i₂d) hh2d)
  · exact Set.disjoint_left.mp hV_disj_r2 hyV hr2
  · exact Set.disjoint_left.mp hV_disj_r3 hyV hr3

/-! ## Section 3 — Pre-Graft Exterior Dual Packet & Post-Graft `HandleEnv` Transport -/

/-- **Pre-Graft Single-Handle Exterior Dual Packet (`P181S3R3PreGraftDualHandlePkg`)**:
Exact exterior dual `(T_ext, D_ext, S₂', j', S_B)` fields produced BEFORE grafting on
`(C1.T6 k, S0.dec k, i₁, i₂)` (matching `UniDualS1ResolvedHandlePkg` lines 932–1014 verbatim,
with `cdxS1_h2Body5` = `s1_01_h2dBody5Support`). -/
structure P181S3R3PreGraftDualHandlePkg
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁).Outlet)
    (hi₂ : (S0.dec k).isPlus2 i₂ = true)
    (U_room K_avoid_tor Z_Sraw_core : Set M)
    (stage_new : CdxS1Stage5Tail (S0.dec k) i₁ (p1bStep3_dualStage2Outlet (S0.dec k) i₂) →
      TowerStage .partiallyCapped)
    (Φ_new : CdxS1Stage5Tail (S0.dec k) i₁ (p1bStep3_dualStage2Outlet (S0.dec k) i₂) →
      complexTwoSpace → M) where
  b₂' : FramedDiskBoundary M OG.obstacleWExt
  S₂' : SmoothModelSurfaceStage4D b₂'
  j' : Fin S₂'.toThickened.genus
  S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j')
  Λ_c : ℝ
  ρ_tor : ℝ
  lam_tor : ℝ
  α_ext : ℝ
  ρ_ext : ℝ
  δ_B : ℝ
  ε_ext : ℝ
  δ_B' : ℝ
  b_ext : FramedDiskBoundary M OG.obstacleWExt
  T_ext : SmoothModelGrope4D b_ext 3
  D_ext : SmoothCap4D b_ext
  hΛc0 : 0 < Λ_c
  hΛc2 : Λ_c ≤ 1 / 2
  hρtor0 : 0 < ρ_tor
  hρtor4 : ρ_tor < 1 / 4
  hlam0 : 0 < lam_tor
  hlam1 : lam_tor < 1
  hρext0 : 0 < ρ_ext
  hρext32 : ρ_ext ≤ 1 / 32
  hδB0 : 0 < δ_B
  hδB8 : δ_B ≤ 1 / 8
  hε0 : 0 < ε_ext
  hδB'0 : 0 < δ_B'
  hδB'4 : δ_B' ≤ δ_B / 4
  hεΛ : ε_ext / Λ_c ≤ δ_B'
  hText_car_clean : T_ext.carrier ⊆ U_room \
    (((K_avoid_tor ∪ Z_Sraw_core) ∪
      (((C1.T6 k).Φ '' cdxS1_h2Body5 (S0.dec k) i₁ (p1bStep3_dualStage2Outlet (S0.dec k) i₂) ∪
        ⋃ q, Φ_new q '' (stage_new q).support) ∪ (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening ∪ (C1.T6 k).Φ '' ((S0.dec k).r₃ i₁ i₂).surface.image)
  hText_inter_D : T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing = Set.range b_ext.map
  hText_caps_disj_D : Disjoint T_ext.capsCarrier (Set.range D_ext.disc.framing)
  hDext_injOn : InjOn D_ext.disc.framing univ
  hDext_clean : Set.range D_ext.disc.framing ⊆ ((C1.T6 k).Φ '' (C1.T6 k).W ∩ U_room) \
    (((K_avoid_tor ∪ Z_Sraw_core) ∪
      (((C1.T6 k).Φ '' cdxS1_h2Body5 (S0.dec k) i₁ (p1bStep3_dualStage2Outlet (S0.dec k) i₂) ∪
        ⋃ q, Φ_new q '' (stage_new q).support) ∪ (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening)
  hDext_r3_to_SB : ∀ y ∈ Set.range D_ext.disc.framing,
    y ∈ (C1.T6 k).Φ '' ((S0.dec k).r₃ i₁ i₂).surface.image → y ∈ S_B.toThickened.coreSurface
  hDext_formula : ∀ p : StandardHandle,
    D_ext.disc.framing p = S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (handleToEuc4 p)))
  hDext_hits : ∀ (s : ℝ) (hs : |s| ≤ 1 / 8),
    let sC : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs)⟩
    let u_h : Euc2 := extMeridHitPt ε_ext Λ_c ρ_ext s
    1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
    D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, sC) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
    (∀ (w : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
      D_ext.disc.framing (w, sC) = y → w = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
    IsManifoldTransverseAt 4
      (fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
        (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h
  hSB_collar_r3 : ∀ (u : Euc2) (hu_lo : 1 - δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
    have hu_pos : 0 < ‖u‖ := by linarith [hδB8, hu_lo]
    have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
    z_u ∈ ((S0.dec k).r₃ i₁ i₂).surface.sites.puncturedDisk ∧
    (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ ((S0.dec k).r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      (C1.T6 k).Φ (((S0.dec k).r₃ i₁ i₂).surface.parametrization (((S0.dec k).r₃ i₁ i₂).surface.sites.planeInclusion z_u))
  hSB_core_clean : ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 →
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ ((C1.T6 k).Φ '' (C1.T6 k).W ∩ U_room) \
      ((K_avoid_tor ∪ Z_Sraw_core) ∪
        (((C1.T6 k).Φ '' cdxS1_h2Body5 (S0.dec k) i₁ (p1bStep3_dualStage2Outlet (S0.dec k) i₂) ∪
          ⋃ q, Φ_new q '' (stage_new q).support) ∪ (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image))
  huInv_open : ∀ O : Set Euc2, IsOpen O → (∀ u ∈ O, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
    IsOpen ((fun u : Euc2 =>
      if hu : ‖u‖ = 0 then (0 : ℂ) else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
      (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' O)
  hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
    S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ (C1.T6 k).Φ '' ((S0.dec k).r₃ i₁ i₂).surface.image

/-- Reindex `stage_new` and `Φ_new` of `P181S3R3PreGraftDualHandlePkg` along equalities while
keeping `T_ext`, `D_ext`, `S₂'`, and `S_B` definitionally unchanged. -/
def P181S3R3PreGraftDualHandlePkg.congr
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet} {i₂ : ((S0.dec k).r₂ i₁).Outlet}
    {hi₂ : (S0.dec k).isPlus2 i₂ = true}
    {U_room K_avoid_tor Z_Sraw_core : Set M}
    {stage₁ stage₂ : CdxS1Stage5Tail (S0.dec k) i₁ (p1bStep3_dualStage2Outlet (S0.dec k) i₂) →
      TowerStage .partiallyCapped}
    {Φ₁ Φ₂ : CdxS1Stage5Tail (S0.dec k) i₁ (p1bStep3_dualStage2Outlet (S0.dec k) i₂) →
      complexTwoSpace → M}
    (E : P181S3R3PreGraftDualHandlePkg (S0 := S0) k i₁ i₂ hi₂ U_room K_avoid_tor Z_Sraw_core stage₁ Φ₁)
    (hSt : stage₁ = stage₂) (hΦ : Φ₁ = Φ₂) :
    P181S3R3PreGraftDualHandlePkg (S0 := S0) k i₁ i₂ hi₂ U_room K_avoid_tor Z_Sraw_core stage₂ Φ₂ :=
  { E with
    hText_car_clean := by subst hSt; subst hΦ; exact E.hText_car_clean
    hDext_clean := by subst hSt; subst hΦ; exact E.hDext_clean
    hSB_core_clean := by subst hSt; subst hΦ; exact E.hSB_core_clean }

set_option maxHeartbeats 2400000 in
/-- **Single-Handle Post-Graft `RoomTMinus` Transport (`p181s3_r3_transport_preGraft_to_roomTMinus`)**:
Transports `E : P181S3R3PreGraftDualHandlePkg` across `cdxS1_graft_base_with_extra` into a live
`P1BStep3UniDualRoomTMinusPkg B.T6 B.dec i₁ i₂ (U_room \ Z_Sraw_core) (uniDual_baseRest B.T6 B.dec i₁ i₂) ∅`! -/
def p181s3_r3_transport_preGraft_to_roomTMinus
    {P0' : P1BStep3Prop181Step0Data C1 S0} {k : OG.κ}
    (G_in : CdxS1GraftInput P0' k)
    (B : CdxS1GraftedBase P0' k)
    (K_more : Set complexTwoSpace)
    (hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 G_in.stage_new))
    (hDec : B.dec = hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 G_in.stage_new))
    (hKmore_W : K_more ⊆ B.T6.W)
    (hΦ_eq : EqOn B.T6.Φ (C1.T6 k).Φ (S0.K_keep k ∪ K_more))
    (hΦ_new : ∀ j, EqOn B.T6.Φ (G_in.Φ_new j) (G_in.stage_new j).support)
    (i₁ : B.dec.r₁.Outlet) (i₂ : (B.dec.r₂ i₁).Outlet) (hp : B.dec.isPlus2 i₂ = true)
    {U_room Z_Sraw_core : Set M}
    (E : P181S3R3PreGraftDualHandlePkg (S0 := S0) k (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂)
      (r3_02_rebuilt_isPlus2_eq (S0.dec k) _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp)
      U_room
      (uniDual_baseRest (C1.T6 k) (S0.dec k) (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂))
      Z_Sraw_core
      (fun q => G_in.stage_new (cdxS1_posHandleStage5Equiv (S0.dec k)
        ⟨⟨B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂,
          r3_02_rebuilt_isPlus2_eq (S0.dec k) _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp⟩⟩, q⟩))
      (fun q => G_in.Φ_new (cdxS1_posHandleStage5Equiv (S0.dec k)
        ⟨⟨B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂,
          r3_02_rebuilt_isPlus2_eq (S0.dec k) _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp⟩⟩, q⟩)))
    (hDext_in_Kmore : Set.range E.D_ext.disc.framing ⊆ (C1.T6 k).Φ '' K_more)
    (hUroom_disj_otherV : ∀ jm : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false},
      (⟨jm.1.1, jm.1.2.1⟩ : Σ u : (S0.dec k).r₁.Outlet, ((S0.dec k).r₂ u).Outlet) ≠
        ⟨B.hr1_eq ▸ i₁, p1bStep3_dualStage2Outlet (S0.dec k) (B.hr2_eq i₁ ▸ i₂)⟩ →
      Disjoint U_room (G_in.V_priv jm)) :
    P1BStep3UniDualRoomTMinusPkg B.T6 B.dec i₁ i₂
      (U_room \ Z_Sraw_core) (uniDual_baseRest B.T6 B.dec i₁ i₂) ∅ := by
  let dec := S0.dec k
  let i₁₀ := B.hr1_eq ▸ i₁
  let i₂₀ := B.hr2_eq i₁ ▸ i₂
  let i₂d₀ := p1bStep3_dualStage2Outlet dec i₂₀
  have hp₀ : dec.isPlus2 i₂₀ = true :=
    r3_02_rebuilt_isPlus2_eq dec _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp
  let a₀ : CdxS1PosHandle dec := ⟨i₁₀, ⟨i₂₀, hp₀⟩⟩
  have hBody_eq : EqOn B.T6.Φ (C1.T6 k).Φ dec.body5Support :=
    hΦ_eq.mono ((subset_union_left.trans subset_union_left).trans subset_union_left)
  have hKeepBody_sub : dec.body5Support ∪
      (⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support) ⊆ S0.K_keep k :=
    union_subset (subset_union_left.trans subset_union_left) subset_union_right
  have hr₃_eq : B.dec.r₃ i₁ i₂ = dec.r₃ i₁₀ i₂₀ :=
    r3_02_rebuilt_r3_eq dec _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂
  have hr₂_eq : B.dec.r₂ i₁ = dec.r₂ i₁₀ :=
    r3_02_rebuilt_r2_eq dec _ hTow B.dec hDec B.hr1_eq i₁
  have hr₃_sub_b5 : (dec.r₃ i₁₀ i₂₀).surface.image ⊆ dec.body5Support :=
    (dec.r₃ i₁₀ i₂₀).body.trans fun _ hx =>
      Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁₀, i₂₀, hx⟩)))
  have hr₂_sub_b5 : (dec.r₂ i₁₀).surface.image ⊆ dec.body5Support :=
    (dec.r₂ i₁₀).body.trans fun _ hx =>
      Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁₀, hx⟩))))
  have hr₃_img_eq : B.T6.Φ '' (B.dec.r₃ i₁ i₂).surface.image = (C1.T6 k).Φ '' (dec.r₃ i₁₀ i₂₀).surface.image := by
    rw [hr₃_eq]; exact (hBody_eq.mono hr₃_sub_b5).image_eq
  have hr₂_img_eq : B.T6.Φ '' (B.dec.r₂ i₁).surface.image = (C1.T6 k).Φ '' (dec.r₂ i₁₀).surface.image := by
    rw [hr₂_eq]; exact (hBody_eq.mono hr₂_sub_b5).image_eq
  have hh2d_img_eq :
      B.T6.Φ '' (B.dec.h₂ i₁ (p1bStep3_dualStage2Outlet B.dec i₂)).support =
        (C1.T6 k).Φ '' cdxS1_h2Body5 dec i₁₀ i₂d₀ ∪
        ⋃ q : CdxS1Stage5Tail dec i₁₀ i₂d₀,
          G_in.Φ_new (cdxS1_posHandleStage5Equiv dec ⟨a₀, q⟩) ''
            (G_in.stage_new (cdxS1_posHandleStage5Equiv dec ⟨a₀, q⟩)).support :=
    r3_02_rebuilt_dual_h2_image_eq dec G_in.stage_new (C1.T6 k).Φ B.T6.Φ G_in.Φ_new
      hTow B.dec hDec B.hr1_eq B.hr2_eq hBody_eq hΦ_new i₁ i₂ hp
  -- Key lemma: inside `U_room`, the new `uniDual_baseRest` is contained in the old `uniDual_baseRest`!
  have hBaseRest_in_U : ∀ y ∈ U_room,
      y ∈ uniDual_baseRest B.T6 B.dec i₁ i₂ → y ∈ uniDual_baseRest (C1.T6 k) dec i₁₀ i₂₀ := by
    intro y hyU hyR
    rcases hyR with (hyL | hyC) | ⟨x, hxR, rfl⟩
    · exact Or.inl (Or.inl (B.hL_img_sub hyL))
    · exact Or.inl (Or.inr (B.hCol_eq ▸ hyC))
    · rcases r3_02_rebuilt_baseRest_source_split dec G_in.stage_new G_in.hStage_germ
          hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ hp x hxR with ⟨hxOld, hxKeep⟩ | ⟨jm, hne, hxInt⟩
      · rw [hΦ_eq (Or.inl (hKeepBody_sub hxKeep))]
        exact Or.inr ⟨x, hxOld, rfl⟩
      · have hyV : B.T6.Φ x ∈ G_in.V_priv jm := by
          rw [hΦ_new jm ((G_in.stage_new jm).nostrict hxInt)]
          exact G_in.hΦ_int jm ⟨x, hxInt, rfl⟩
        exact (Set.disjoint_left.mp (hUroom_disj_otherV jm hne) hyU hyV).elim
  have hKmore_img_W : (C1.T6 k).Φ '' K_more ⊆ B.T6.Φ '' B.T6.W := by
    rw [← (hΦ_eq.mono subset_union_right).image_eq]
    exact image_mono hKmore_W
  have hr₃_sub_BW : (dec.r₃ i₁₀ i₂₀).surface.image ⊆ B.T6.W := by
    have h1 : (B.dec.r₃ i₁ i₂).surface.image ⊆ B.T6.W := by
      have h_h2 : (B.dec.r₃ i₁ i₂).surface.image ⊆ (B.dec.h₂ i₁ i₂).support :=
        (B.dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (B.dec.eq₃ i₁ i₂) ▸ Tower.stage _)
      have h_h1 : (B.dec.h₂ i₁ i₂).support ⊆ (B.dec.h₁ i₁).support :=
        congrArg Tower.support (B.dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
      have h_T : (B.dec.h₁ i₁).support ⊆ B.T6.tower.support :=
        congrArg Tower.support B.dec.eq₁ ▸ Tower.child_subset _ i₁
      exact ((h_h2.trans h_h1).trans h_T).trans (subset_union_left.trans B.T6.base_sub)
    rwa [hr₃_eq] at h1
  refine
    { b₂' := E.b₂', S₂' := E.S₂', j' := E.j', S_B := E.S_B
      Λ_c := E.Λ_c, ρ_tor := E.ρ_tor, lam_tor := E.lam_tor, α_ext := E.α_ext, ρ_ext := E.ρ_ext
      δ_B := E.δ_B, ε_ext := E.ε_ext, δ_B' := E.δ_B'
      b_ext := E.b_ext, T_ext := E.T_ext, D_ext := E.D_ext
      hΛc0 := E.hΛc0, hΛc2 := E.hΛc2, hρtor0 := E.hρtor0, hρtor4 := E.hρtor4
      hlam0 := E.hlam0, hlam1 := E.hlam1, hρext0 := E.hρext0, hρext32 := E.hρext32
      hδB0 := E.hδB0, hδB8 := E.hδB8, hε0 := E.hε0, hδB'0 := E.hδB'0, hδB'4 := E.hδB'4
      hεΛ := E.hεΛ
      hText_car_clean := fun y hy => by
        obtain ⟨hyU, hyNot⟩ := E.hText_car_clean hy
        refine ⟨⟨hyU, fun hyZ => hyNot (Or.inl (Or.inl (Or.inl (Or.inr hyZ))))⟩, ?_⟩
        rintro (((hR | (h2d | hr2)) | hS2) | hr3)
        · exact hyNot (Or.inl (Or.inl (Or.inl (Or.inl (hBaseRest_in_U y hyU hR)))))
        · rw [hh2d_img_eq] at h2d
          exact hyNot (Or.inl (Or.inl (Or.inr (Or.inl h2d))))
        · rw [hr₂_img_eq] at hr2
          exact hyNot (Or.inl (Or.inl (Or.inr (Or.inr hr2))))
        · exact hyNot (Or.inl (Or.inr hS2))
        · rw [hr₃_img_eq] at hr3
          exact hyNot (Or.inr hr3)
      hText_inter_D := E.hText_inter_D
      hText_caps_disj_D := E.hText_caps_disj_D
      hDext_injOn := E.hDext_injOn
      hDext_clean := fun y hyD => by
        obtain ⟨⟨_, hyU⟩, hyNot⟩ := E.hDext_clean hyD
        refine ⟨⟨hKmore_img_W (hDext_in_Kmore hyD),
            ⟨hyU, fun hyZ => hyNot (Or.inl (Or.inl (Or.inr hyZ)))⟩⟩, ?_⟩
        rintro ((hR | (h2d | hr2)) | hS2)
        · exact hyNot (Or.inl (Or.inl (Or.inl (hBaseRest_in_U y hyU hR))))
        · rw [hh2d_img_eq] at h2d
          exact hyNot (Or.inl (Or.inr (Or.inl h2d)))
        · rw [hr₂_img_eq] at hr2
          exact hyNot (Or.inl (Or.inr (Or.inr hr2)))
        · exact hyNot (Or.inr hS2)
      hDext_r3_to_SB := fun y hyD hyR3 =>
        E.hDext_r3_to_SB y hyD (hr₃_img_eq ▸ hyR3)
      hDext_formula := E.hDext_formula
      hDext_hits := E.hDext_hits
      hSB_collar_r3 := fun u hu_lo hu_hi => by
        rw [hr₃_eq]
        obtain ⟨hpd, hrem, hEq⟩ := E.hSB_collar_r3 u hu_lo hu_hi
        refine ⟨hpd, hrem, hEq.trans ?_⟩
        exact (hBody_eq (hr₃_sub_b5 ⟨_, (dec.r₃ i₁₀ i₂₀).surface.sites.plane_mem_surface hpd, rfl⟩)).symm
      hSB_core_clean := fun u hlo hhi => by
        obtain ⟨⟨_, hyU⟩, hyNot⟩ := E.hSB_core_clean u hlo hhi
        obtain ⟨hpd, _, hEq⟩ := E.hSB_collar_r3 u (by linarith [E.hδB'4]) hhi.le
        have hyBW : E.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ B.T6.Φ '' B.T6.W := by
          have hmem : (dec.r₃ i₁₀ i₂₀).surface.parametrization ((dec.r₃ i₁₀ i₂₀).surface.sites.planeInclusion _) ∈
              (dec.r₃ i₁₀ i₂₀).surface.image :=
            ⟨_, (dec.r₃ i₁₀ i₂₀).surface.sites.plane_mem_surface hpd, rfl⟩
          rw [hEq, ← hBody_eq (hr₃_sub_b5 hmem)]
          exact ⟨_, hr₃_sub_BW hmem, rfl⟩
        refine ⟨⟨hyBW, ⟨hyU, fun hyZ => hyNot (Or.inl (Or.inr hyZ))⟩⟩, ?_⟩
        rintro (hR | (h2d | hr2))
        · exact hyNot (Or.inl (Or.inl (hBaseRest_in_U _ hyU hR)))
        · rw [hh2d_img_eq] at h2d
          exact hyNot (Or.inr (Or.inl h2d))
        · rw [hr₂_img_eq] at hr2
          exact hyNot (Or.inr (Or.inr hr2))
      huInv_open := E.huInv_open
      hOff_core := fun u_p v_p hlo hhi hv hne => by
        rw [hr₃_img_eq]; exact E.hOff_core u_p v_p hlo hhi hv hne
      hText_body_disj_Kbody := disjoint_empty _
      hDext_disj_Kbody := disjoint_empty _ }

/-- **Single-Handle Post-Graft `P1BStep3UniDualHandleEnv` Builder (`p181s3_r3_transport_preGraft_to_handleEnv`)**:
Upgrades `p181s3_r3_transport_preGraft_to_roomTMinus` directly into a complete
`P1BStep3UniDualHandleEnv B.T6 B.dec i₁ i₂ (U_room \ Z_Sraw_core)`! -/
def p181s3_r3_transport_preGraft_to_handleEnv
    (hCol : P1BStep3CollarAndLShrunk C1)
    {P0' : P1BStep3Prop181Step0Data C1 S0} {k : OG.κ}
    (G_in : CdxS1GraftInput P0' k)
    (B : CdxS1GraftedBase P0' k)
    (K_more : Set complexTwoSpace)
    (hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 G_in.stage_new))
    (hDec : B.dec = hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 G_in.stage_new))
    (hKmore_W : K_more ⊆ B.T6.W)
    (hΦ_eq : EqOn B.T6.Φ (C1.T6 k).Φ (S0.K_keep k ∪ K_more))
    (hΦ_new : ∀ j, EqOn B.T6.Φ (G_in.Φ_new j) (G_in.stage_new j).support)
    (i₁ : B.dec.r₁.Outlet) (i₂ : (B.dec.r₂ i₁).Outlet) (hp : B.dec.isPlus2 i₂ = true)
    {U_room Z_Sraw_core : Set M}
    (hW_open : IsOpen (U_room \ Z_Sraw_core))
    (hW_obs : Disjoint (U_room \ Z_Sraw_core) OG.obstacleWExt)
    (E : P181S3R3PreGraftDualHandlePkg (S0 := S0) k (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂)
      (r3_02_rebuilt_isPlus2_eq (S0.dec k) _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp)
      U_room
      (uniDual_baseRest (C1.T6 k) (S0.dec k) (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂))
      Z_Sraw_core
      (fun q => G_in.stage_new (cdxS1_posHandleStage5Equiv (S0.dec k)
        ⟨⟨B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂,
          r3_02_rebuilt_isPlus2_eq (S0.dec k) _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp⟩⟩, q⟩))
      (fun q => G_in.Φ_new (cdxS1_posHandleStage5Equiv (S0.dec k)
        ⟨⟨B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂,
          r3_02_rebuilt_isPlus2_eq (S0.dec k) _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp⟩⟩, q⟩)))
    (hDext_in_Kmore : Set.range E.D_ext.disc.framing ⊆ (C1.T6 k).Φ '' K_more)
    (hUroom_disj_otherV : ∀ jm : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false},
      (⟨jm.1.1, jm.1.2.1⟩ : Σ u : (S0.dec k).r₁.Outlet, ((S0.dec k).r₂ u).Outlet) ≠
        ⟨B.hr1_eq ▸ i₁, p1bStep3_dualStage2Outlet (S0.dec k) (B.hr2_eq i₁ ▸ i₂)⟩ →
      Disjoint U_room (G_in.V_priv jm)) :
    P1BStep3UniDualHandleEnv B.T6 B.dec i₁ i₂ (U_room \ Z_Sraw_core) :=
  let TM := p181s3_r3_transport_preGraft_to_roomTMinus G_in B K_more hTow hDec hKmore_W hΦ_eq hΦ_new
    i₁ i₂ hp E hDext_in_Kmore hUroom_disj_otherV
  { K_avoid_tot := uniDual_baseRest B.T6 B.dec i₁ i₂
    K_body_avoid := ∅
    TM := TM
    hU_open := hW_open
    hU_obs := hW_obs
    hr₃_W := by
      have h1 : (B.dec.r₃ i₁ i₂).surface.image ⊆ (B.dec.h₂ i₁ i₂).support :=
        (B.dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (B.dec.eq₃ i₁ i₂) ▸ Tower.stage _)
      have h2 : (B.dec.h₂ i₁ i₂).support ⊆ (B.dec.h₁ i₁).support :=
        congrArg Tower.support (B.dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
      have h3 : (B.dec.h₁ i₁).support ⊆ B.T6.tower.support :=
        congrArg Tower.support B.dec.eq₁ ▸ Tower.child_subset _ i₁
      exact ((h1.trans h2).trans h3).trans (subset_union_left.trans B.T6.base_sub)
    hBase_sub := fun _ ⟨hyB, hnr3⟩ => by
      have hpart := (uniDual_baseRest_props B.T6 B.dec i₁ i₂
        (p181s3_s1_03_grafted_collar_L_shrunk hCol B i₁)).2.2.2 hyB
      rcases hpart with ((hR | hh) | hr2) | hr3
      · exact Or.inl hR
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hr2)
      · exact (hnr3 hr3).elim
    hH3Ax_sub := by
      have hH3_sub : (⋃ i₃ : (B.dec.r₃ i₁ i₂).Outlet, B.T6.Φ '' (B.dec.h₃ i₁ i₂ i₃).support) ⊆
          uniDual_baseRest B.T6 B.dec i₁ i₂ := by
        refine iUnion_subset fun i₃ => ?_
        rintro _ ⟨x, hx, rfl⟩
        exact Or.inr ⟨x, Or.inr (mem_iUnion.mpr ⟨i₃, hx⟩), rfl⟩
      refine union_subset hH3_sub ?_
      have hAx := p181s3_r3_axisCircles_sub_iUnion_h3 B.dec B.T6.admissible i₁ i₂
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inr ⟨x, Or.inr (hAx hx), rfl⟩ }

/-! ## Section 4 — Global Handlewise Graft, `PreparedGraftEnvs`, Field (E) & `P1_rich` Assembly -/

/-- **Complete Pre-Graft Single-Handle Resolution Bundle (`P181S3R3ResolvedHandlePkg`)**:
Per-handle replacement Stage-6 charts + height-3 exterior dual over `R : P181S3S1_03CleanRoomsPkg P0`
whose `U_priv` stays inside `(R.G_lift h.1).U`, whose `V_priv` stays inside `cdxUltra3A_minusRoom`
disjoint from `D_ext`, and whose `D_ext` avoids `(C1.T6 h.1).Φ '' (R.G_lift h.1).K_priv` so that
`K_more := W ∩ Φ⁻¹'(⋃ D_ext)` is automatically guarded against all `U_priv`! -/
structure P181S3R3ResolvedHandlePkg
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    (R : P181S3S1_03CleanRoomsPkg P0)
    (h : CdxUltra3AHandleIdx S0) where
  graftAt : ∀ q : CdxS1Stage5Tail (S0.dec h.1) h.2.1 (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1),
    CdxS1GraftAt R.Q.P0_thin h.1
      (cdxS1_posHandleStage5Equiv (S0.dec h.1) ⟨⟨h.2.1, h.2.2⟩, q⟩)
  hU_sub_guarded : ∀ q,
    (graftAt q).U_priv ⊆
      (R.G_lift h.1).U (cdxS1_posHandleStage5Equiv (S0.dec h.1) ⟨⟨h.2.1, h.2.2⟩, q⟩)
  hV_sub_Uroom : ∀ q, (graftAt q).V_priv ⊆ R.Q.R.U_room h
  hV_pw_local : Pairwise fun q₁ q₂ : CdxS1Stage5Tail (S0.dec h.1) h.2.1
      (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1) =>
    Disjoint (graftAt q₁).V_priv (graftAt q₂).V_priv
  dual : P181S3R3PreGraftDualHandlePkg (S0 := S0) h.1 h.2.1 h.2.2.1 h.2.2.2
    (R.Q.R.U_room h) (cdxUltra3A_Krest h) (cdxUltra3A_Zraw R.Q.P0_thin)
    (fun q => (graftAt q).stage_new) (fun q => (graftAt q).Φ_new)
  hV_disj_Dext : ∀ q, Disjoint (graftAt q).V_priv (Set.range dual.D_ext.disc.framing)
  hDext_disj_Kpriv : Disjoint (Set.range dual.D_ext.disc.framing)
    ((C1.T6 h.1).Φ '' (R.G_lift h.1).K_priv)

set_option maxHeartbeats 2800000 in
/-- **Master Simultaneous Graft + Post-Graft `HandleEnv` Theorem
(`p181s3_r3_graft_and_build_preparedGraftEnvs`)**:
Given `R : P181S3S1_03CleanRoomsPkg P0` and a family `res : ∀ h, P181S3R3ResolvedHandlePkg R h`,
executes simultaneous handlewise grafting via `CdxS1_17.cdxS1_graftInput_of_handlewise` +
`CdxS1_14.cdxS1_graft_base_with_extra` (with compact `K_more` covering all `D_ext` framings via
`cdxUltra3A_chart_pullback_compact` + `cdxUltra3A_guarded_pullback_disj`) and produces:
- `base : ∀ k, CdxS1GraftedBase R.Q.P0_thin k`, AND
- `env : ∀ h, P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1 (R.W_orig (p181s3_s1_03_toOrigHdl base h))`
matching `P1BStep3P181S3_S1_PreparedGraftEnvs` verbatim! -/
theorem p181s3_r3_graft_and_build_preparedGraftEnvs
    (hCol : P1BStep3CollarAndLShrunk C1)
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    (R : P181S3S1_03CleanRoomsPkg P0)
    (res : ∀ h : CdxUltra3AHandleIdx S0, P181S3R3ResolvedHandlePkg R h) :
    ∃ (base : ∀ k, CdxS1GraftedBase R.Q.P0_thin k),
      Nonempty (∀ h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec),
        P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1
          (R.W_orig (p181s3_s1_03_toOrigHdl base h))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  -- Per-tower simultaneous graft with `K_more k := W_k ∩ Φ_k⁻¹'(⋃ a, range D_ext(k,a))`:
  have hTower : ∀ k : OG.κ,
      ∃ B : CdxS1GraftedBase R.Q.P0_thin k,
        Nonempty (∀ (i₁ : B.dec.r₁.Outlet) (i₂ : {i₂ : (B.dec.r₂ i₁).Outlet // B.dec.isPlus2 i₂ = true}),
          P1BStep3UniDualHandleEnv B.T6 B.dec i₁ i₂.1
            (R.W_orig ⟨k, B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂.1, by
              have hcast : ∀ {r₂ r₂' : TowerStage .uncapped} (e : r₂ = r₂') (o : r₂.Outlet),
                  (e ▸ o : r₂'.Outlet).1.2 = o.1.2 := fun e _ => by subst e; rfl
              simpa only [SixLevelTowerDecomp.isPlus2, hcast (B.hr2_eq i₁) i₂.1] using i₂.2⟩⟩)) := by
    intro k
    let dec := S0.dec k
    let E5 := cdxS1_posHandleStage5Equiv dec
    have : Finite (CdxS1PosHandle dec) := by
      have : Finite dec.r₁.Outlet := inferInstance
      have : ∀ i₁, Finite (dec.r₂ i₁).Outlet := fun _ => inferInstance
      infer_instance
    -- Define `A j : CdxS1GraftAt R.Q.P0_thin k j` via the canonical bijection `E5.symm`:
    let A (j : {j : dec.Stage5Idx // dec.isPlus5 j = false}) : CdxS1GraftAt R.Q.P0_thin k j :=
      let pq := E5.symm j
      have heq : E5 pq = j := E5.apply_symm_apply j
      heq ▸ (res ⟨k, pq.1.1, pq.1.2⟩).graftAt pq.2
    have hA_eq (a : CdxS1PosHandle dec)
        (q : CdxS1Stage5Tail dec a.1 (p1bStep3_dualStage2Outlet dec a.2.1)) :
        A (E5 ⟨a, q⟩) = (res ⟨k, a.1, a.2⟩).graftAt q := by
      dsimp only [A]
      refine eq_of_heq ((eqRec_heq _ _).trans ?_)
      let f : ∀ pq : (Σ h : CdxS1PosHandle dec,
            CdxS1Stage5Tail dec h.1 (p1bStep3_dualStage2Outlet dec h.2.1)),
          CdxS1GraftAt R.Q.P0_thin k (E5 pq) :=
        fun pq => (res ⟨k, pq.1.1, pq.1.2⟩).graftAt pq.2
      have hf : ∀ x y, x = y → HEq (f x) (f y) := fun _ _ h => by subst h; rfl
      exact hf (E5.symm (E5 ⟨a, q⟩)) ⟨a, q⟩ (E5.symm_apply_apply ⟨a, q⟩)
    have hW_pw : Pairwise fun a₁ a₂ : CdxS1PosHandle dec =>
        Disjoint (R.Q.R.U_room ⟨k, a₁.1, a₁.2⟩) (R.Q.R.U_room ⟨k, a₂.1, a₂.2⟩) := fun a₁ a₂ hne =>
      (R.Q.R.hRoom_pw (show (⟨k, a₁.1, a₁.2⟩ : CdxUltra3AHandleIdx S0) ≠ ⟨k, a₂.1, a₂.2⟩ from by
        intro hEq; apply hne
        rcases a₁ with ⟨i₁, o₁⟩; rcases a₂ with ⟨i₂, o₂⟩
        have h12 : (⟨i₁, o₁⟩ : CdxS1PosHandle dec) = ⟨i₂, o₂⟩ := eq_of_heq (Sigma.mk.inj hEq).2
        exact h12)).mono subset_closure subset_closure
    let G_in : CdxS1GraftInput R.Q.P0_thin k :=
      cdxS1_graftInput_of_handlewise R.Q.P0_thin k
        (fun a => R.Q.R.U_room ⟨k, a.1, a.2⟩) A hW_pw
        (fun a q => by change (A (E5 ⟨a, q⟩)).V_priv ⊆ _; rw [hA_eq a q]; exact (res ⟨k, a.1, a.2⟩).hV_sub_Uroom q)
        (fun a q₁ q₂ hne => by
          change Disjoint (A (E5 ⟨a, q₁⟩)).V_priv (A (E5 ⟨a, q₂⟩)).V_priv
          rw [hA_eq a q₁, hA_eq a q₂]; exact (res ⟨k, a.1, a.2⟩).hV_pw_local hne)
    -- Compact ambient union of all `D_ext` framings on tower `k`, pulled back to `K_more ⊆ (C1.T6 k).W`:
    let A_ext : Set M := ⋃ a : CdxS1PosHandle dec, Set.range (res ⟨k, a.1, a.2⟩).dual.D_ext.disc.framing
    have hAext_cpt : IsCompact A_ext :=
      isCompact_iUnion fun a => isCompact_range (res ⟨k, a.1, a.2⟩).dual.D_ext.disc.framing.continuous
    have hAext_W : A_ext ⊆ (C1.T6 k).Φ '' (C1.T6 k).W :=
      iUnion_subset fun a => (res ⟨k, a.1, a.2⟩).dual.hDext_clean.trans (sdiff_subset.trans inter_subset_left)
    let K_more : Set complexTwoSpace := (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' A_ext
    have hKmore_cpt : IsCompact K_more := cdxUltra3A_chart_pullback_compact (C1.T6 k) hAext_cpt hAext_W
    have hKmore_W : K_more ⊆ (C1.T6 k).W := inter_subset_left
    have hKmore_img : (C1.T6 k).Φ '' K_more = A_ext := by
      refine subset_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun y hy => ?_
      obtain ⟨x, hxW, rfl⟩ := hAext_W hy
      exact ⟨x, ⟨hxW, hy⟩, rfl⟩
    have hU_more : ∀ j, Disjoint (G_in.U_priv j) K_more := by
      intro j
      have hU_sub_G : G_in.U_priv j ⊆ (R.G_lift k).U j := by
        obtain ⟨⟨a, q⟩, rfl⟩ := E5.surjective j
        change (A (E5 ⟨a, q⟩)).U_priv ⊆ _
        rw [hA_eq a q]
        exact (res ⟨k, a.1, a.2⟩).hU_sub_guarded q
      refine Disjoint.mono_left hU_sub_G ?_
      rw [Set.disjoint_right]
      rintro x ⟨hxW, hxA⟩ hxU
      rcases mem_iUnion.mp hxA with ⟨a, haD⟩
      exact Set.disjoint_left.mp
        (cdxUltra3A_guarded_pullback_disj R.Q k (R.G_lift k) ⟨k, a.1, a.2⟩ rfl
          ((res ⟨k, a.1, a.2⟩).dual.hDext_clean.trans
            (sdiff_subset.trans (inter_subset_right.trans subset_closure)))
          (res ⟨k, a.1, a.2⟩).hDext_disj_Kpriv j)
        ⟨hxW, haD⟩ hxU
    have hV_more : ∀ j, Disjoint (G_in.V_priv j) ((C1.T6 k).Φ '' K_more) := by
      intro j
      rw [hKmore_img]
      obtain ⟨⟨a, q⟩, rfl⟩ := E5.surjective j
      refine disjoint_iUnion_right.mpr fun a' => ?_
      change Disjoint (A (E5 ⟨a, q⟩)).V_priv _
      rw [hA_eq a q]
      by_cases ha : a = a'
      · subst ha; exact (res ⟨k, a.1, a.2⟩).hV_disj_Dext q
      · exact (hW_pw ha).mono ((res ⟨k, a.1, a.2⟩).hV_sub_Uroom q)
          ((res ⟨k, a'.1, a'.2⟩).dual.hDext_clean.trans (sdiff_subset.trans inter_subset_right))
    obtain ⟨B, hTow, hDec, hKmW, hΦeq, _, hΦnew⟩ :=
      cdxS1_graft_base_with_extra R.Q.P0_thin k G_in K_more hKmore_cpt hKmore_W hU_more hV_more
    refine ⟨B, ⟨fun i₁ i₂ => ?_⟩⟩
    let i₁₀ := B.hr1_eq ▸ i₁
    let i₂₀ := B.hr2_eq i₁ ▸ i₂.1
    have hp₀ : dec.isPlus2 i₂₀ = true :=
      r3_02_rebuilt_isPlus2_eq dec _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂.1 ▸ i₂.2
    let h₀ : CdxUltra3AHandleIdx S0 := ⟨k, i₁₀, ⟨i₂₀, hp₀⟩⟩
    let a₀ : CdxS1PosHandle dec := ⟨i₁₀, ⟨i₂₀, hp₀⟩⟩
    have hStage_eq : (fun q : CdxS1Stage5Tail dec i₁₀ (p1bStep3_dualStage2Outlet dec i₂₀) =>
        G_in.stage_new (E5 ⟨a₀, q⟩)) = (fun q => ((res h₀).graftAt q).stage_new) := by
      funext q; change (A (E5 ⟨a₀, q⟩)).stage_new = _; rw [hA_eq a₀ q]
    have hΦn_eq : (fun q : CdxS1Stage5Tail dec i₁₀ (p1bStep3_dualStage2Outlet dec i₂₀) =>
        G_in.Φ_new (E5 ⟨a₀, q⟩)) = (fun q => ((res h₀).graftAt q).Φ_new) := by
      funext q; change (A (E5 ⟨a₀, q⟩)).Φ_new = _; rw [hA_eq a₀ q]
    have hW_eq : R.W_orig h₀ = R.Q.R.U_room h₀ \ cdxUltra3A_Zraw R.Q.P0_thin := R.hWorig_eq h₀
    have hEnv_raw : P1BStep3UniDualHandleEnv B.T6 B.dec i₁ i₂.1
        (R.Q.R.U_room h₀ \ cdxUltra3A_Zraw R.Q.P0_thin) :=
      p181s3_r3_transport_preGraft_to_handleEnv hCol G_in B K_more hTow hDec hKmW hΦeq hΦnew
        i₁ i₂.1 i₂.2
        (hW_eq ▸ R.hWorig_open h₀)
        ((R.Q.R.hRoom_obs h₀).mono_left sdiff_subset)
        ((res h₀).dual.congr hStage_eq.symm hΦn_eq.symm)
        (by
          rw [hKmore_img]
          exact subset_iUnion (fun a : CdxS1PosHandle dec =>
            Set.range (res ⟨k, a.1, a.2⟩).dual.D_ext.disc.framing) a₀)
        (fun jm hne => by
          obtain ⟨⟨a', q'⟩, rfl⟩ := E5.surjective jm
          change Disjoint (R.Q.R.U_room h₀) (A (E5 ⟨a', q'⟩)).V_priv
          rw [hA_eq a' q']
          have ha_ne : a₀ ≠ a' := by
            intro haEq; subst haEq
            exact hne rfl
          exact (hW_pw ha_ne).mono_right ((res ⟨k, a'.1, a'.2⟩).hV_sub_Uroom q'))
    exact hW_eq.symm ▸ hEnv_raw
  choose base hEnv_k using hTower
  exact ⟨base, ⟨fun h => (Classical.choice (hEnv_k h.1)) h.2.1 h.2.2⟩⟩

/-- **Global Field (E) Family (`env_r3`, `slot_r3`, `hSlot_disj_UA1`, `hSlot_disj_Dpos3`) +
Complete `P1BStep3P181S3_Step1Piece1RichData` from Pre-Graft Resolved Handles
(`p181s3_r3_piece1Rich_of_resolvedHandles`)**:
Unconditionally constructs BOTH `P1BStep3P181S3_Step1Piece1RichData C1 S0 P0` (including live
`env_r3`, `slot_r3`, `hSlot_disj_UA1`, `hSlot_disj_Dpos3` inside `W_h`) AND discharges
`P1BStep3P181S3_S1_PreparedGraftEnvs`! -/
theorem p181s3_r3_piece1Rich_of_resolvedHandles
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (hRes : ∀ R : P181S3S1_03CleanRoomsPkg P0,
      Nonempty (∀ h : CdxUltra3AHandleIdx S0, P181S3R3ResolvedHandlePkg R h)) :
    Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) := by
  obtain ⟨R⟩ := p1bStep3_p181s3_s1_03_build_srawThin_and_rooms hCol P0
  obtain ⟨res⟩ := hRes R
  obtain ⟨base, ⟨env⟩⟩ := p181s3_r3_graft_and_build_preparedGraftEnvs hCol R res
  let eH := p181s3_s1_03_toOrigHdl base
  have heH_inj : Function.Injective eH := p181s3_s1_03_toOrigHdl_injective base
  exact p181s3_r3_piece1Rich_of_graftedBase_and_envs hCol P0 R.Q.P0_thin
    R.Q.hC R.Q.hM R.Q.hU base (fun h => R.W_orig (eH h)) env
    (fun h => R.hWorig_open (eH h))
    (fun h => R.hWorig_sub_H5U (eH h))
    (fun _ _ hne => R.hWorig_pw (heH_inj.ne hne))
    (fun h l j₁ => R.hWorig_disj_Sraw (eH h) l j₁)
    (fun h l t => by
      have hEq : range ((base l).cap7_pos t).disc.disc.core =
          cdxUltra3A_capCore S0 ⟨l, (base l).ePlusTerm t⟩ := by
        ext y; simp [cdxUltra3A_capCore, (base l).hcap7_pos_core]
      rw [hEq]
      exact R.hWorig_disj_cap7 (eH h) ⟨l, (base l).ePlusTerm t⟩)
    (fun h₁ h₂ hne => by
      rw [(base h₂.1).hPlus_h2_img_eq h₂.2.1 h₂.2.2.1 h₂.2.2.2]
      exact R.hWorig_disj_other_h2 (eH h₁) (eH h₂) (heH_inj.ne hne))

/-- **Universal `PreparedGraftEnvs` Closure from Uniform Pre-Graft Handle Resolution**:
Converts uniform pre-graft handle resolution directly into `P1BStep3P181S3_S1_PreparedGraftEnvs`
and hence into `P1BStep3P181S3_S1_Piece1Rich`! -/
theorem p181s3_r3_preparedGraftEnvs_of_resolvedHandles
    (hRes : ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
      (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
      (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
      (_hCol : P1BStep3CollarAndLShrunk C1)
      (S0 : P1BStep3Stage0Data C1)
      (P0 : P1BStep3Prop181Step0Data C1 S0)
      (R : P181S3S1_03CleanRoomsPkg P0),
      Nonempty (∀ h : CdxUltra3AHandleIdx S0, P181S3R3ResolvedHandlePkg R h)) :
    P1BStep3P181S3_S1_PreparedGraftEnvs := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 R
  obtain ⟨res⟩ := hRes ε P OG D H5 C1 hCol S0 P0 R
  exact p181s3_r3_graft_and_build_preparedGraftEnvs hCol R res

end GraftEnvAndSlotR3

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p181s3_r3_h2Body5_eq_nested
#print axioms Poincare4DModern.Core.p181s3_r3_axisCircles_sub_iUnion_h3
#print axioms Poincare4DModern.Core.p181s3_r3_Vpriv_disj_keep_of_minusRoom
#print axioms Poincare4DModern.Core.p181s3_r3_transport_preGraft_to_roomTMinus
#print axioms Poincare4DModern.Core.p181s3_r3_transport_preGraft_to_handleEnv
#print axioms Poincare4DModern.Core.p181s3_r3_graft_and_build_preparedGraftEnvs
#print axioms Poincare4DModern.Core.p181s3_r3_piece1Rich_of_resolvedHandles
#print axioms Poincare4DModern.Core.p181s3_r3_preparedGraftEnvs_of_resolvedHandles
