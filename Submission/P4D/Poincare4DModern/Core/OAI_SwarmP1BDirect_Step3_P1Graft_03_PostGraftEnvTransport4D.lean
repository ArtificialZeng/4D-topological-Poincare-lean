import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P1Graft_02_ResolveSingleHandle4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_16_RebuiltHandleImage4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_20_KeptBodyClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_03_SrawThinRoomsAndSlotSplit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — `P1Graft` 03:
# Post-Graft Exterior Dual Transport to `P1BStep3UniDualHandleEnv`
(`OAI_SwarmP1BDirect_Step3_P1Graft_03_PostGraftEnvTransport4D`)

Transports a pre-graft single-handle resolution `P1GraftResolvedHandlePkg` across simultaneous
`(-)`-side Stage-6 grafting (`cdxS1_graft_base_with_extra` / `cdxUltra3A_graft_of_resolvedLocal`)
into live post-grafting `P1BStep3UniDualRoomTMinusPkg` and `P1BStep3UniDualHandleEnv` inside
`U_room \ Z_Sraw_core`.

Standard Lean dependencies only.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section P1GraftPostGraftTransport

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

lemma p1Graft_axisCircles_sub_iUnion_h3 {T : Tower} (dec : SixLevelTowerDecomp T)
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

private lemma p1Graft_h2Body5_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T)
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

private lemma p1Graft_stage6_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T)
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

private lemma p1Graft_stage6_sub_h3 {T : Tower} (dec : SixLevelTowerDecomp T)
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

private lemma p1Graft_stage5Outlet_sub_h2Body5 {T : Tower} (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) :
    (dec.stage5OutletCircle j).support ⊆ cdxS1_h2Body5 dec j.1 j.2.1 := by
  rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
  intro x hx
  exact Or.inr (mem_iUnion₂.mpr ⟨i₃, i₄, (dec.r₅ i₁ i₂ i₃ i₄).nostrict ((dec.r₅ i₁ i₂ i₃ i₄).tips i₅ hx)⟩)

lemma p1Graft_rebuilt_r3_eq {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hTow : T' = dec.rebuildTower r₆')
    (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec r₆')
    (hr1 : dec'.r₁ = dec.r₁) (hr2 : ∀ i₁, dec'.r₂ i₁ = dec.r₂ (hr1 ▸ i₁))
    (i₁ : dec'.r₁.Outlet) (i₂ : (dec'.r₂ i₁).Outlet) :
    dec'.r₃ i₁ i₂ = dec.r₃ (hr1 ▸ i₁) (hr2 i₁ ▸ i₂) := by
  subst hTow; subst hDec; rfl

lemma p1Graft_rebuilt_r2_eq {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hTow : T' = dec.rebuildTower r₆')
    (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec r₆')
    (hr1 : dec'.r₁ = dec.r₁) (i₁ : dec'.r₁.Outlet) :
    dec'.r₂ i₁ = dec.r₂ (hr1 ▸ i₁) := by
  subst hTow; subst hDec; rfl

lemma p1Graft_rebuilt_isPlus2_eq {T T' : Tower} (dec : SixLevelTowerDecomp T)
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
private lemma p1Graft_rebuilt_dual_h2_image_eq {T T' : Tower} (dec : SixLevelTowerDecomp T)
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
      ⟨i₁₀, ⟨i₂₀, p1Graft_rebuilt_isPlus2_eq dec _ hTow dec' hDec hr1 hr2 i₁ i₂ ▸ hp⟩⟩
    Φgraft '' (dec'.h₂ i₁ (p1bStep3_dualStage2Outlet dec' i₂)).support =
      Φold '' routeB07C1_h2Body5 dec i₁₀ i₂d₀ ∪
      ⋃ q : RouteB07C1MinusIdx dec i₁₀ i₂₀,
        Φnew (cdxS1_posHandleStage5Equiv dec ⟨a₀, q⟩) ''
          (stage_new (cdxS1_posHandleStage5Equiv dec ⟨a₀, q⟩)).support := by
  subst hTow; subst hDec
  intro i₁₀ i₂₀ i₂d₀ a₀
  have hm : dec.isPlus2 i₂d₀ = false := cdxUltra3A_dual_isMinus dec i₂₀ hp
  rw [cdxS1_routeBody5_eq]
  exact cdxS1_rebuilt_minus_h2_image_eq dec Φold Φgraft stage_new Φnew hBody hNew i₁ i₂d₀ hm

/-- Every point of the rebuilt `baseRest` source support lies either in the original
`baseRest ∩ (body5Support ∪ (+)-Stage 6)`, or in `(stage_new jm).interiorSupport` for a
negative Stage-5 index belonging to a different handle. -/
private lemma p1Graft_rebuilt_baseRest_source_split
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
    · exact Or.inl ⟨p1Graft_h2Body5_sub_h2 dec a o hb5, Or.inl (cdxS1_h2Body5_sub_body5 dec a o hb5)⟩
    · rcases mem_iUnion.mp hq with ⟨q, hqy⟩
      let j : dec.Stage5Idx := ⟨a, o, q.1, q.2.1, q.2.2⟩
      by_cases hpl : dec.isPlus5 j = false
      · let jm : {j : dec.Stage5Idx // dec.isPlus5 j = false} := ⟨j, hpl⟩
        have hr_eq : rnew j = stage_new jm := dite_eq_left hpl
        rw [hr_eq] at hqy
        rcases hqy with hSurf | hCap
        · by_cases hbd : y ∈ (stage_new jm).surface.attachingBoundary.support
          · rw [(hStage_germ jm).framedCircle_image_eq] at hbd
            have hb5 : y ∈ cdxS1_h2Body5 dec a o := p1Graft_stage5Outlet_sub_h2Body5 dec j hbd
            exact Or.inl ⟨p1Graft_h2Body5_sub_h2 dec a o hb5, Or.inl (cdxS1_h2Body5_sub_body5 dec a o hb5)⟩
          · exact Or.inr ⟨jm, hne, Or.inl ⟨hSurf, hbd⟩⟩
        · exact Or.inr ⟨jm, hne, Or.inr hCap⟩
      · have hpt : dec.isPlus5 j = true := Bool.eq_true_of_not_eq_false hpl
        have hr_eq : rnew j = dec.stage6 j := dite_eq_right hpl
        rw [hr_eq] at hqy
        exact Or.inl ⟨p1Graft_stage6_sub_h2 dec j hqy, Or.inr (mem_iUnion.mpr ⟨⟨j, hpt⟩, hqy⟩)⟩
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
        have hr_eq : rnew j = dec.stage6 j := dite_eq_right hnf
        dsimp only at hx6
        rw [Tower.singleStage_W] at hx6
        rw [hr_eq] at hx6
        exact Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨i₃, p1Graft_stage6_sub_h3 dec i₁ i₂ i₃ i₄ i₅ hx6⟩),
          Or.inr (mem_iUnion.mpr ⟨⟨j, hj_plus⟩, hx6⟩)⟩

/-! ## Section 2 — Post-Graft `RoomTMinus` and `HandleEnv` Transport -/

set_option maxHeartbeats 2400000 in
/-- Transports `P1GraftResolvedHandlePkg` across simultaneous Stage-6 grafting into a live
`P1BStep3UniDualRoomTMinusPkg B.T6 B.dec i₁ i₂ (U_room \ Z_Sraw_core) (uniDual_baseRest B.T6 B.dec i₁ i₂) ∅`. -/
def p1Graft_transport_resolvedHandle_to_roomTMinus
    {P0' : P1BStep3Prop181Step0Data C1 S0} {k : OG.κ}
    (G_in : CdxS1GraftInput P0' k)
    (B : CdxS1GraftedBase P0' k)
    (hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 G_in.stage_new))
    (hDec : B.dec = hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 G_in.stage_new))
    (hBody_eq : EqOn B.T6.Φ (C1.T6 k).Φ (S0.K_keep k))
    (hΦ_new : ∀ j, EqOn B.T6.Φ (G_in.Φ_new j) (G_in.stage_new j).support)
    (i₁ : B.dec.r₁.Outlet) (i₂ : (B.dec.r₂ i₁).Outlet) (hp : B.dec.isPlus2 i₂ = true)
    {U_room U_minus Z_Sraw_core : Set M}
    {U_priv : ∀ (i₃ : ((S0.dec k).r₃ (B.hr1_eq ▸ i₁)
        (p1bStep3_dualStage2Outlet (S0.dec k) (B.hr2_eq i₁ ▸ i₂))).Outlet)
      (i₄ : ((S0.dec k).r₄ (B.hr1_eq ▸ i₁)
        (p1bStep3_dualStage2Outlet (S0.dec k) (B.hr2_eq i₁ ▸ i₂)) i₃).Outlet),
      ((S0.dec k).r₅ (B.hr1_eq ▸ i₁)
        (p1bStep3_dualStage2Outlet (S0.dec k) (B.hr2_eq i₁ ▸ i₂)) i₃ i₄).Outlet → Set complexTwoSpace}
    {K_priv : Set complexTwoSpace}
    (R : P1GraftResolvedHandlePkg (C1.T6 k) (S0.dec k) (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂)
      U_room U_minus (uniDual_baseRest (C1.T6 k) (S0.dec k) (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂))
      Z_Sraw_core U_priv K_priv)
    (hSt : ∀ q : RouteB07C1MinusIdx (S0.dec k) (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂),
      G_in.stage_new (cdxS1_posHandleStage5Equiv (S0.dec k)
        ⟨⟨B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂,
          p1Graft_rebuilt_isPlus2_eq (S0.dec k) _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp⟩⟩, q⟩) =
        R.stage_new q)
    (hΦn : ∀ q : RouteB07C1MinusIdx (S0.dec k) (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂),
      G_in.Φ_new (cdxS1_posHandleStage5Equiv (S0.dec k)
        ⟨⟨B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂,
          p1Graft_rebuilt_isPlus2_eq (S0.dec k) _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp⟩⟩, q⟩) =
        R.Φ_new q)
    (hDext_in_BW : Set.range R.D_ext.disc.framing ⊆ B.T6.Φ '' B.T6.W)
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
    p1Graft_rebuilt_isPlus2_eq dec _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp
  let a₀ : CdxS1PosHandle dec := ⟨i₁₀, ⟨i₂₀, hp₀⟩⟩
  have hBody5_eq : EqOn B.T6.Φ (C1.T6 k).Φ dec.body5Support :=
    hBody_eq.mono (subset_union_left.trans subset_union_left)
  have hKeepBody_sub : dec.body5Support ∪
      (⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support) ⊆ S0.K_keep k :=
    union_subset (subset_union_left.trans subset_union_left) subset_union_right
  have hr₃_eq : B.dec.r₃ i₁ i₂ = dec.r₃ i₁₀ i₂₀ :=
    p1Graft_rebuilt_r3_eq dec _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂
  have hr₂_eq : B.dec.r₂ i₁ = dec.r₂ i₁₀ :=
    p1Graft_rebuilt_r2_eq dec _ hTow B.dec hDec B.hr1_eq i₁
  have hr₃_sub_b5 : (dec.r₃ i₁₀ i₂₀).surface.image ⊆ dec.body5Support :=
    (dec.r₃ i₁₀ i₂₀).body.trans fun _ hx =>
      Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁₀, i₂₀, hx⟩)))
  have hr₂_sub_b5 : (dec.r₂ i₁₀).surface.image ⊆ dec.body5Support :=
    (dec.r₂ i₁₀).body.trans fun _ hx =>
      Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁₀, hx⟩))))
  have hr₃_img_eq : B.T6.Φ '' (B.dec.r₃ i₁ i₂).surface.image = (C1.T6 k).Φ '' (dec.r₃ i₁₀ i₂₀).surface.image := by
    rw [hr₃_eq]; exact (hBody5_eq.mono hr₃_sub_b5).image_eq
  have hr₂_img_eq : B.T6.Φ '' (B.dec.r₂ i₁).surface.image = (C1.T6 k).Φ '' (dec.r₂ i₁₀).surface.image := by
    rw [hr₂_eq]; exact (hBody5_eq.mono hr₂_sub_b5).image_eq
  have hh2d_img_eq :
      B.T6.Φ '' (B.dec.h₂ i₁ (p1bStep3_dualStage2Outlet B.dec i₂)).support =
        (C1.T6 k).Φ '' routeB07C1_h2Body5 dec i₁₀ i₂d₀ ∪
        ⋃ q : RouteB07C1MinusIdx dec i₁₀ i₂₀, R.Φ_new q '' (R.stage_new q).support := by
    rw [p1Graft_rebuilt_dual_h2_image_eq dec G_in.stage_new (C1.T6 k).Φ B.T6.Φ G_in.Φ_new
      hTow B.dec hDec B.hr1_eq B.hr2_eq hBody5_eq hΦ_new i₁ i₂ hp]
    congr 1
    exact iUnion_congr fun q => by rw [hSt q, hΦn q]
  have hBaseRest_in_U : ∀ y ∈ U_room,
      y ∈ uniDual_baseRest B.T6 B.dec i₁ i₂ → y ∈ uniDual_baseRest (C1.T6 k) dec i₁₀ i₂₀ := by
    intro y hyU hyR
    rcases hyR with (hyL | hyC) | ⟨x, hxR, rfl⟩
    · exact Or.inl (Or.inl (B.hL_img_sub hyL))
    · exact Or.inl (Or.inr (B.hCol_eq ▸ hyC))
    · rcases p1Graft_rebuilt_baseRest_source_split dec G_in.stage_new G_in.hStage_germ
          hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ hp x hxR with ⟨hxOld, hxKeep⟩ | ⟨jm, hne, hxInt⟩
      · rw [hBody_eq (hKeepBody_sub hxKeep)]
        exact Or.inr ⟨x, hxOld, rfl⟩
      · have hyV : B.T6.Φ x ∈ G_in.V_priv jm := by
          rw [hΦ_new jm ((G_in.stage_new jm).nostrict hxInt)]
          exact G_in.hΦ_int jm ⟨x, hxInt, rfl⟩
        exact (Set.disjoint_left.mp (hUroom_disj_otherV jm hne) hyU hyV).elim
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
  exact {
    b₂' := R.b₂', S₂' := R.S₂', j' := R.j', S_B := R.S_B
    Λ_c := R.Λ_c, ρ_tor := R.ρ_tor, lam_tor := R.lam_tor, α_ext := R.α_ext, ρ_ext := R.ρ_ext
    δ_B := R.δ_B, ε_ext := R.ε_ext, δ_B' := R.δ_B'
    b_ext := R.b_ext, T_ext := R.T_ext, D_ext := R.D_ext
    hΛc0 := R.hΛc0, hΛc2 := R.hΛc2, hρtor0 := R.hρtor0, hρtor4 := R.hρtor4
    hlam0 := R.hlam0, hlam1 := R.hlam1, hρext0 := R.hρext0, hρext32 := R.hρext32
    hδB0 := R.hδB0, hδB8 := R.hδB8, hε0 := R.hε0, hδB'0 := R.hδB'0, hδB'4 := R.hδB'4
    hεΛ := R.hεΛ
    hText_car_clean := fun y hy => by
      obtain ⟨hyU, hyNot⟩ := R.hText_car_clean hy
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
    hText_inter_D := R.hText_inter_D
    hText_caps_disj_D := R.hText_caps_disj_D
    hDext_injOn := R.hDext_injOn
    hDext_clean := fun y hyD => by
      obtain ⟨⟨_, hyU⟩, hyNot⟩ := R.hDext_clean hyD
      refine ⟨⟨hDext_in_BW hyD, ⟨hyU, fun hyZ => hyNot (Or.inl (Or.inl (Or.inr hyZ)))⟩⟩, ?_⟩
      rintro ((hR | (h2d | hr2)) | hS2)
      · exact hyNot (Or.inl (Or.inl (Or.inl (hBaseRest_in_U y hyU hR))))
      · rw [hh2d_img_eq] at h2d
        exact hyNot (Or.inl (Or.inr (Or.inl h2d)))
      · rw [hr₂_img_eq] at hr2
        exact hyNot (Or.inl (Or.inr (Or.inr hr2)))
      · exact hyNot (Or.inr hS2)
    hDext_r3_to_SB := fun y hyD hyR3 => R.hDext_r3_to_SB y hyD (hr₃_img_eq ▸ hyR3)
    hDext_formula := R.hDext_formula
    hDext_hits := R.hDext_hits
    hSB_collar_r3 := fun u hu_lo hu_hi => by
      rw [hr₃_eq]
      obtain ⟨hpd, hrem, hEq⟩ := R.hSB_collar_r3 u hu_lo hu_hi
      refine ⟨hpd, hrem, hEq.trans ?_⟩
      exact (hBody5_eq (hr₃_sub_b5 ⟨_, (dec.r₃ i₁₀ i₂₀).surface.sites.plane_mem_surface hpd, rfl⟩)).symm
    hSB_core_clean := fun u hlo hhi => by
      obtain ⟨⟨_, hyU⟩, hyNot⟩ := R.hSB_core_clean u hlo hhi
      obtain ⟨hpd, _, hEq⟩ := R.hSB_collar_r3 u (by linarith [R.hδB'4]) hhi.le
      have hyBW : R.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ B.T6.Φ '' B.T6.W := by
        have hmem : (dec.r₃ i₁₀ i₂₀).surface.parametrization ((dec.r₃ i₁₀ i₂₀).surface.sites.planeInclusion _) ∈
            (dec.r₃ i₁₀ i₂₀).surface.image :=
          ⟨_, (dec.r₃ i₁₀ i₂₀).surface.sites.plane_mem_surface hpd, rfl⟩
        rw [hEq, ← hBody5_eq (hr₃_sub_b5 hmem)]
        exact ⟨_, hr₃_sub_BW hmem, rfl⟩
      refine ⟨⟨hyBW, ⟨hyU, fun hyZ => hyNot (Or.inl (Or.inr hyZ))⟩⟩, ?_⟩
      rintro (hR | (h2d | hr2))
      · exact hyNot (Or.inl (Or.inl (hBaseRest_in_U _ hyU hR)))
      · rw [hh2d_img_eq] at h2d
        exact hyNot (Or.inr (Or.inl h2d))
      · rw [hr₂_img_eq] at hr2
        exact hyNot (Or.inr (Or.inr hr2))
    huInv_open := R.huInv_open
    hOff_core := fun u_p v_p hlo hhi hv hne => by
      rw [hr₃_img_eq]; exact R.hOff_core u_p v_p hlo hhi hv hne
    hText_body_disj_Kbody := disjoint_empty _
    hDext_disj_Kbody := disjoint_empty _ }

/-- Upgrades `p1Graft_transport_resolvedHandle_to_roomTMinus` directly into a complete
`P1BStep3UniDualHandleEnv B.T6 B.dec i₁ i₂ (U_room \ Z_Sraw_core)`. -/
def p1Graft_transport_resolvedHandle_to_env
    (hCol : P1BStep3CollarAndLShrunk C1)
    {P0' : P1BStep3Prop181Step0Data C1 S0} {k : OG.κ}
    (G_in : CdxS1GraftInput P0' k)
    (B : CdxS1GraftedBase P0' k)
    (hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 G_in.stage_new))
    (hDec : B.dec = hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 G_in.stage_new))
    (hBody_eq : EqOn B.T6.Φ (C1.T6 k).Φ (S0.K_keep k))
    (hΦ_new : ∀ j, EqOn B.T6.Φ (G_in.Φ_new j) (G_in.stage_new j).support)
    (i₁ : B.dec.r₁.Outlet) (i₂ : (B.dec.r₂ i₁).Outlet) (hp : B.dec.isPlus2 i₂ = true)
    {U_room U_minus Z_Sraw_core : Set M}
    (hW_open : IsOpen (U_room \ Z_Sraw_core))
    (hW_obs : Disjoint (U_room \ Z_Sraw_core) OG.obstacleWExt)
    {U_priv : ∀ (i₃ : ((S0.dec k).r₃ (B.hr1_eq ▸ i₁)
        (p1bStep3_dualStage2Outlet (S0.dec k) (B.hr2_eq i₁ ▸ i₂))).Outlet)
      (i₄ : ((S0.dec k).r₄ (B.hr1_eq ▸ i₁)
        (p1bStep3_dualStage2Outlet (S0.dec k) (B.hr2_eq i₁ ▸ i₂)) i₃).Outlet),
      ((S0.dec k).r₅ (B.hr1_eq ▸ i₁)
        (p1bStep3_dualStage2Outlet (S0.dec k) (B.hr2_eq i₁ ▸ i₂)) i₃ i₄).Outlet → Set complexTwoSpace}
    {K_priv : Set complexTwoSpace}
    (R : P1GraftResolvedHandlePkg (C1.T6 k) (S0.dec k) (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂)
      U_room U_minus (uniDual_baseRest (C1.T6 k) (S0.dec k) (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂))
      Z_Sraw_core U_priv K_priv)
    (hSt : ∀ q : RouteB07C1MinusIdx (S0.dec k) (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂),
      G_in.stage_new (cdxS1_posHandleStage5Equiv (S0.dec k)
        ⟨⟨B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂,
          p1Graft_rebuilt_isPlus2_eq (S0.dec k) _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp⟩⟩, q⟩) =
        R.stage_new q)
    (hΦn : ∀ q : RouteB07C1MinusIdx (S0.dec k) (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂),
      G_in.Φ_new (cdxS1_posHandleStage5Equiv (S0.dec k)
        ⟨⟨B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂,
          p1Graft_rebuilt_isPlus2_eq (S0.dec k) _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂ ▸ hp⟩⟩, q⟩) =
        R.Φ_new q)
    (hDext_in_BW : Set.range R.D_ext.disc.framing ⊆ B.T6.Φ '' B.T6.W)
    (hUroom_disj_otherV : ∀ jm : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false},
      (⟨jm.1.1, jm.1.2.1⟩ : Σ u : (S0.dec k).r₁.Outlet, ((S0.dec k).r₂ u).Outlet) ≠
        ⟨B.hr1_eq ▸ i₁, p1bStep3_dualStage2Outlet (S0.dec k) (B.hr2_eq i₁ ▸ i₂)⟩ →
      Disjoint U_room (G_in.V_priv jm)) :
    P1BStep3UniDualHandleEnv B.T6 B.dec i₁ i₂ (U_room \ Z_Sraw_core) :=
  { K_avoid_tot := uniDual_baseRest B.T6 B.dec i₁ i₂
    K_body_avoid := ∅
    TM := p1Graft_transport_resolvedHandle_to_roomTMinus G_in B hTow hDec hBody_eq hΦ_new
      i₁ i₂ hp R hSt hΦn hDext_in_BW hUroom_disj_otherV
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
      have hAx := p1Graft_axisCircles_sub_iUnion_h3 B.dec B.T6.admissible i₁ i₂
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inr ⟨x, Or.inr (hAx hx), rfl⟩ }

end P1GraftPostGraftTransport

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1Graft_axisCircles_sub_iUnion_h3
#print axioms Poincare4DModern.Core.p1Graft_transport_resolvedHandle_to_roomTMinus
#print axioms Poincare4DModern.Core.p1Graft_transport_resolvedHandle_to_env
