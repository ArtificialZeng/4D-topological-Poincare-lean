import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_02_TopDownAssembly4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_04_HandleRoomsAndNegGenPos4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_03_PushDownToStage34D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D

/-!
# Pillar 1B Direct V2 Step 3 — Handle Dual Factory for `P181S3_P2` (`OAI_SwarmP1BDirect_Step3_Sub1DClose_05B_FactoryForP181S34D`)

Adapts the compiled per-handle Half-2 slot + `F7_pos` engine of `UniDual_03C2B_Half2SlotsAndFPlus4D`
to execute directly inside arbitrary prescribed pairwise-disjoint handle rooms `R.Ω_pkg s`
(from `P181S3_04_HandleRoomsAndNegGenPos4D`) avoiding closed `Z_bad`, and reduces BOTH:
- `P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear` and
- `P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`
to the single Stage-3 hit-clearing lemma `P1BStep3Sub1D_Stage3ClearWithUniDualSlots` for compiled
`P1BStep3UniDualHandleSlot env`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Exact Stage-3 Clearing Interface for Compiled `P1BStep3UniDualHandleSlot` -/

/-- Single remaining geometric lemma to close Prop. 18.1 Step 3 unconditionally (`k = 1 -> 0`):
Stage-3 hit clearing of a balanced `SwarmLevel4OutletDisk` using one compiled
`P1BStep3UniDualHandleSlot env` while shrinking remaining live slots on the same handle. -/
def P1BStep3Sub1D_Stage3ClearWithUniDualSlots : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (Ω_pkg : Set M) (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ Ω_pkg)
    {g_C : FramedCircle} {ψ_C : complexTwoSpace → M}
    {D_oC : ambientSelfMap} {U_modC : Set complexTwoSpace}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC),
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite →
    P1BStep2GoodSurfaceHits P.orient C.disc (dec.r₃ i₁ i₂).surface T6.Φ →
    ∀ {K_other X_forbid : Set M},
      IsClosed K_other →
      Disjoint K_other (T6.Φ ''
        ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)) →
      X_forbid.Finite → X_forbid ⊆ K_other →
    ∀ (S_use : P1BStep3UniDualHandleSlot env) {M_oth : ℕ}
      (S_oth : Fin M_oth → P1BStep3UniDualHandleSlot env),
      Disjoint S_use.closedCarrier K_other →
      Disjoint S_use.closedCarrier (range C.disc.disc.core) →
      (∀ r, Disjoint (S_oth r).closedCarrier S_use.closedCarrier) →
      Pairwise (fun r₁ r₂ => Disjoint (S_oth r₁).closedCarrier (S_oth r₂).closedCarrier) →
      (∀ r, Disjoint (S_oth r).closedCarrier (range C.disc.disc.core)) →
      Function.Injective (fun r => (S_oth r).zCenter) →
      ∃ (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
        (S_oth' : Fin M_oth → P1BStep3UniDualHandleSlot env) (O_X : Set M),
        (∀ r, (S_oth' r).zCenter = (S_oth r).zCenter) ∧
        (∀ r, (S_oth' r).closedCarrier ⊆ (S_oth r).closedCarrier) ∧
        Disjoint (range C'.disc.disc.core) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image) ∧
        (∀ r, Disjoint (range C'.disc.disc.core) (S_oth' r).closedCarrier) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite ∧
        Disjoint (range C'.disc.disc.core) OG.obstacleWExt ∧
        range C'.disc.disc.core ⊆
          range C.disc.disc.core ∪
            ((T6.Φ '' T6.W ∪ Ω_pkg) \
              (K_other ∪ (⋃ r, (S_oth' r).closedCarrier) ∪
                T6.Φ '' (dec.r₃ i₁ i₂).surface.image ∪ OG.obstacleWExt)) ∧
        range C'.disc.disc.core ∩ K_other = range C.disc.disc.core ∩ K_other ∧
        (∀ u : ClosedD2, (C.disc.disc.core u ∈ K_other ∨ C'.disc.disc.core u ∈ K_other) →
          C'.disc.disc.core u = C.disc.disc.core u) ∧
        IsOpen O_X ∧ X_forbid ⊆ O_X ∧
        (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C'.disc.disc.core u ∈ O_X) →
          C'.disc.disc.core u = C.disc.disc.core u) ∧
        (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
          discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc)

/-! ## Section 2 — Per-Handle Factory Inside Prescribed Rooms `R.Ω_pkg s` -/

section FactoryHelpers

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma f05B_r3_sub_baseCarrier
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆ T6.baseCarrier := by
  have h1 : (dec.r₃ i₁ i₂).surface.image ⊆ T6.tower.support := by
    have h2 := (dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage (dec.h₃ i₁ i₂))
    have h3 := h2.trans (Tower.child_subset (dec.h₂ i₁) i₂)
    have h4 := h3.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset dec.h₁ i₁)
    exact congrArg Tower.support dec.eq₁ ▸ h4
  exact (image_mono (h1.trans subset_union_left)).trans subset_union_left

private lemma f05B_r3_sub_W
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    (dec.r₃ i₁ i₂).surface.image ⊆ T6.W := by
  have h1 : (dec.r₃ i₁ i₂).surface.image ⊆ T6.tower.support := by
    have h2 := (dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage (dec.h₃ i₁ i₂))
    have h3 := h2.trans (Tower.child_subset (dec.h₂ i₁) i₂)
    have h4 := h3.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset dec.h₁ i₁)
    exact congrArg Tower.support dec.eq₁ ▸ h4
  exact h1.trans (subset_union_left.trans T6.base_sub)

private lemma f05B_r3_axisCircles_props
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    let r₃ := dec.r₃ i₁ i₂
    let K_ax : Set M := T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles)
    IsCompact K_ax ∧
    K_ax ⊆ T6.Φ '' r₃.surface.image ∧
    Disjoint K_ax (T6.Φ '' (dec.r₂ i₁).surface.image) ∧
    Disjoint K_ax (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support) := by
  intro r₃ K_ax
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hi₂_ne : p1bStep3_dualStage2Outlet dec i₂ ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  have hr₃_W := f05B_r3_sub_W T6 dec i₁ i₂
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : (dec.r₂ i₁).surface.image ⊆ T6.W := ((dec.r₂ i₁).body.trans (Tower.stage _)).trans hs₂
  have hh2d_W : (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ⊆ T6.W :=
    (Tower.child_subset (dec.h₂ i₁) _).trans hs₂
  have hax_sub_s : r₃.surface.sites.axisCircles ⊆ r₃.surface.sites.surface :=
    fun _ hx => (r₃.surface.sites.axisCircles_subset_interior hx).1
  have hax_sub_int : r₃.surface.parametrization '' r₃.surface.sites.axisCircles ⊆ (dec.h₂ i₁ i₂).interiorSupport := by
    rintro _ ⟨s, hs, rfl⟩
    have hsi : r₃.surface.parametrization s ∈ r₃.surface.interiorImage := by
      rw [r₃.surface.interiorImage_eq_image]; exact ⟨s, r₃.surface.sites.axisCircles_subset_interior hs, rfl⟩
    refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hsi.1), fun hb => ?_⟩
    rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb; exact hsi.2 hb
  have hKax_cpt : IsCompact K_ax :=
    (r₃.surface.sites.isCompact_axisCircles.image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono hax_sub_s)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono hax_sub_s).trans hr₃_W))
  refine ⟨hKax_cpt, image_mono (image_mono hax_sub_s), ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hxy := T6.injective (hr₂_W hy) (hr₃_W (image_mono hax_sub_s hx)) hEq
    exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) (hax_sub_int hx) ((dec.r₂ i₁).body (hxy ▸ hy))
  · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hxy := T6.injective (hh2d_W hy) (hr₃_W (image_mono hax_sub_s hx)) hEq
    exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne.symm) (hax_sub_int hx) (hxy ▸ hy)

/-- Any compiled `P1BStep3UniDualHandleSlot env` inside `R.Ω_pkg s` automatically avoids
`p1bStep3_p181s3_baseNonReg P2 s`. -/
private lemma f05B_slot_disj_baseNonReg
    (P2 : P1BStep3Prop181Step2Data D H5)
    (R : P1BStep3P181S3HandleRoomsAndNegGP P2)
    (s : P1BStep3UniDualMinusStage3Idx P2)
    (env : P1BStep3UniDualHandleEnv (P2.T6₂ s.1) (P2.dec₂ s.1) s.2.1 s.2.2.1 (R.Ω_pkg s))
    (S : P1BStep3UniDualHandleSlot env) :
    Disjoint S.closedCarrier (p1bStep3_p181s3_baseNonReg P2 s) := by
  let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
  let r₃ := dec.r₃ i₁ i₂
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  rw [Set.disjoint_left]
  intro y hyS ⟨hyUnion, hyNotReg⟩
  rcases mem_iUnion.mp hyUnion with ⟨m, hym⟩
  by_cases hms : m = s.1
  · subst hms
    by_cases hyr3 : y ∈ T6.Φ '' r₃.surface.image
    · rcases hyr3 with ⟨z, ⟨p, hp_surf, rfl⟩, rfl⟩
      by_cases hp_int : p ∈ r₃.surface.sites.interior
      · have hp_ax : p ∈ r₃.surface.sites.axisCircles := by
          by_contra hna
          exact hyNotReg ⟨r₃.surface.parametrization p, ⟨p, ⟨hp_int, hna⟩, rfl⟩, rfl⟩
        exact Set.disjoint_left.mp S.closedCarrier_disj_h3_and_r3ax hyS
          (Or.inr ⟨r₃.surface.parametrization p, ⟨p, hp_ax, rfl⟩, rfl⟩)
      · have hz_bdy : r₃.surface.parametrization p ∈ r₃.surface.attachingBoundary.support := by
          by_contra hnb
          have hint : r₃.surface.parametrization p ∈ r₃.surface.interiorImage :=
            ⟨⟨p, hp_surf, rfl⟩, hnb⟩
          rw [r₃.surface.interiorImage_eq_image] at hint
          rcases hint with ⟨p', hp', hEq⟩
          exact hp_int ((r₃.surface.embeddingOn_parametrization.injOn hp_surf hp'.1 hEq.symm).symm ▸ hp')
        have hz_r2 : r₃.surface.parametrization p ∈ (dec.r₂ i₁).surface.image := by
          have hb_eq : r₃.surface.attachingBoundary.support = (dec.h₂ i₁ i₂).attachingBoundary.support := by
            rw [dec.eq₃ i₁ i₂]; rfl
          rw [hb_eq, (ha₂.entry i₂).framedCircle_image_eq] at hz_bdy
          exact ((dec.r₂ i₁).surface.outgoingBoundary_subset_interior i₂.1 hz_bdy).1
        rcases hyS with hyT | hyD
        · exact (S.hT_UZ hyT).2 hym
        · exact (env.TM.hDext_clean (S.hD_rng hyD)).2
            (Or.inl (Or.inr (Or.inr ⟨r₃.surface.parametrization p, hz_r2, rfl⟩)))
    · exact Set.disjoint_left.mp S.closedCarrier_disj_own_nonR3 hyS ⟨hym, hyr3⟩
  · exact Set.disjoint_left.mp (R.Ω_foreign_base s m hms) (S.closedCarrier_sub_U hyS) hym

set_option maxHeartbeats 3200000 in
/-- Per-handle Half-2 slot + `F7_pos` builder executing directly inside prescribed open room
`U_room` (such as `R.Ω_pkg s`) starting from boundary-shrunk height-2 gropes `G_sh`. -/
private theorem f05B_build_per_handle
    (P2 : P1BStep3Prop181Step2Data D H5)
    (s : P1BStep3UniDualMinusStage3Idx P2)
    (U_room : Set M) (hU_open : IsOpen U_room) (hU_obs : Disjoint U_room OG.obstacleWExt)
    (hU_core : p1bStep3_uniDual_dualCoreCompact P2 s ⊆ U_room)
    (G_sh : ∀ t : P1BStep3P181H2TermIdx (P2.dec₂ s.1) s.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s.1) s.2.2.1),
      P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        ((P2.T6₂ s.1).tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1) (P2.T6₂ s.1).Φ)
    (hGsh_sub_U : ∀ t, (G_sh t).grope.carrier ⊆ U_room)
    (hGsh_open_own : ∀ t, Disjoint ((G_sh t).grope.carrier \ Set.range (G_sh t).b.map) (P2.T6₂ s.1).baseCarrier)
    (hGsh_pw : Pairwise fun t₁ t₂ => Disjoint (G_sh t₁).grope.carrier (G_sh t₂).grope.carrier)
    (hGsh_bdy_other : ∀ t,
      let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1; let i₂d := p1bStep3_dualStage2Outlet dec i₂
      Disjoint (Set.range (G_sh t).b.map)
        ((P2.T6₂ s.1).Φ '' ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
          ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
           (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
           (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
           (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
           (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
             (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support)))))
    (M_s : ℕ) :
    let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    ∃ (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_room)
      (slots : Fin M_s → P1BStep3UniDualHandleSlot env)
      (F_pos : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂d,
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1) T6.Φ
          (T6.D_o (uniDual_03C2B_termOf P2 s t).1) (T6.U_mod (uniDual_03C2B_termOf P2 s t).1)),
      Pairwise (fun q₁ q₂ => Disjoint (slots q₁).closedCarrier (slots q₂).closedCarrier) ∧
      Function.Injective (fun q => (slots q).zCenter) ∧
      (∀ t (u : Euc2), ‖u‖ < 1 → (F_pos t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier) ∧
      (∀ t, Set.range (F_pos t).disc.disc.core ⊆ U_room) ∧
      (∀ t q, Disjoint (Set.range (F_pos t).disc.disc.core) (slots q).closedCarrier) ∧
      Pairwise (fun t₁ t₂ => Disjoint (Set.range (F_pos t₁).disc.disc.core) (Set.range (F_pos t₂).disc.disc.core)) := by
  classical
  let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let Idx := P1BStep3P181H2TermIdx dec i₁ i₂d
  have : Finite (dec.r₃ i₁ i₂d).Outlet := inferInstance
  have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
  have : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂d i₃ i₄).Outlet := fun _ _ => inferInstance
  have : ∀ i₃ i₄ i₅, Finite (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet := fun _ _ _ => inferInstance
  have : Finite Idx := inferInstance
  let _instF : Fintype Idx := Fintype.ofFinite Idx
  have hT6base_cl : IsClosed T6.baseCarrier := T6.isCompact_baseCarrier.isClosed
  have hr₃_W : (dec.r₃ i₁ i₂).surface.image ⊆ T6.W := f05B_r3_sub_W T6 dec i₁ i₂
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : (dec.r₂ i₁).surface.image ⊆ T6.W := ((dec.r₂ i₁).body.trans (Tower.stage _)).trans hs₂
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  obtain ⟨hKrest_cl, hKrest_tor, hKrest_h2d, hBase_part⟩ :=
    uniDual_baseRest_props T6 dec i₁ i₂ (P2.collar_L_shrunk₂ s.1 dec i₁)
  obtain ⟨hKax_cpt, hKax_r3, hKax_r2, hKax_h2d⟩ := f05B_r3_axisCircles_props T6 dec i₁ i₂
  let K_ax : Set M := T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles)
  let K_ext : Set M := uniDual_baseRest T6 dec i₁ i₂ ∪ K_ax
  have hKext_cl : IsClosed K_ext := hKrest_cl.union hKax_cpt.isClosed
  have hKext_tor : Disjoint (K_ext ∪ ∅)
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
    rw [union_empty]
    refine Disjoint.union_left hKrest_tor (hKax_r2.mono_right (image_mono ?_))
    rintro _ ⟨⟨p, w⟩, ⟨⟨t_p, ht, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨_, (dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 t_p ht, rfl⟩
  have hKext_h2d : Disjoint (K_ext ∪ ∅) (T6.Φ '' (dec.h₂ i₁ i₂d).support) := by
    rw [union_empty]; exact Disjoint.union_left hKrest_h2d hKax_h2d
  let S_other (t : Idx) : Set M :=
    T6.Φ '' ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
      ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
       (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
       (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
       (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
       (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
         (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support)))
  have hSother_sub_base : ∀ t, S_other t ⊆ T6.baseCarrier := fun t => by
    have h1sub : (dec.h₁ i₁).support ⊆ T6.tower.support :=
      congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
    have h2sub : (dec.h₂ i₁ i₂d).support ⊆ T6.tower.support :=
      (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂d).trans h1sub
    have h3sub : (dec.r₃ i₁ i₂d).surface.image ⊆ (dec.h₂ i₁ i₂d).support :=
      (dec.r₃ i₁ i₂d).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.stage _)
    have hh3_sub (j₃) : (dec.h₃ i₁ i₂d j₃).support ⊆ (dec.h₂ i₁ i₂d).support :=
      congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset _ j₃
    have h4sub : (dec.r₄ i₁ i₂d t.1).surface.image ⊆ (dec.h₂ i₁ i₂d).support :=
      ((dec.r₄ i₁ i₂d t.1).body.trans (congrArg Tower.support (dec.eq₄ i₁ i₂d t.1) ▸ Tower.stage _)).trans (hh3_sub t.1)
    have hh4_sub (j₄) : (dec.h₄ i₁ i₂d t.1 j₄).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (congrArg Tower.support (dec.eq₄ i₁ i₂d t.1) ▸ Tower.child_subset _ j₄).trans (hh3_sub t.1)
    have h5sub : (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ⊆ (dec.h₂ i₁ i₂d).support :=
      ((dec.r₅ i₁ i₂d t.1 t.2.1).body.trans (congrArg Tower.support (dec.eq₅ i₁ i₂d t.1 t.2.1) ▸ Tower.stage _)).trans (hh4_sub t.2.1)
    have hh5_sub (j₅) : (dec.h₅ i₁ i₂d t.1 t.2.1 j₅).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (congrArg Tower.support (dec.eq₅ i₁ i₂d t.1 t.2.1) ▸ Tower.child_subset _ j₅).trans (hh4_sub t.2.1)
    have hr2_sub : (dec.r₂ i₁).surface.image ⊆ T6.tower.support :=
      ((dec.r₂ i₁).body.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.stage _)).trans h1sub
    have hr3_sub : (dec.r₃ i₁ i₂).surface.image ⊆ T6.tower.support :=
      (((dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)).trans
        (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂)).trans h1sub
    refine (image_mono (union_subset (union_subset hr2_sub hr3_sub) ?_)).trans
      ((image_mono subset_union_left).trans subset_union_left)
    refine (union_subset (union_subset (union_subset (union_subset (union_subset h3sub h4sub) h5sub)
      (iUnion_subset fun (j₃ : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}) => hh3_sub j₃.1))
      (iUnion_subset fun (j₄ : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}) => hh4_sub j₄.1))
      (iUnion_subset fun (j₅ : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}) => hh5_sub j₅.1)).trans h2sub
  have hSother_cl : ∀ t, IsClosed (S_other t) := fun t => by
    have h2W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := hh2d_W
    have hh3_sub (j₃) : (dec.h₃ i₁ i₂d j₃).support ⊆ (dec.h₂ i₁ i₂d).support := dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ j₃
    have hh4_sub (j₄) : (dec.h₄ i₁ i₂d t.1 j₄).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (dec.eq₄ i₁ i₂d t.1 ▸ Tower.child_subset _ j₄).trans (hh3_sub t.1)
    have hh5_sub (j₅) : (dec.h₅ i₁ i₂d t.1 t.2.1 j₅).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (dec.eq₅ i₁ i₂d t.1 t.2.1 ▸ Tower.child_subset _ j₅).trans (hh4_sub t.2.1)
    have hK_cpt : IsCompact ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
        ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
         (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
         (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
         (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
         (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
           (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support))) :=
      ((dec.r₂ i₁).surface.isCompact_image.union (dec.r₃ i₁ i₂).surface.isCompact_image).union
        ((((((dec.r₃ i₁ i₂d).surface.isCompact_image.union (dec.r₄ i₁ i₂d t.1).surface.isCompact_image).union
          (dec.r₅ i₁ i₂d t.1 t.2.1).surface.isCompact_image).union
          (isCompact_iUnion fun (j₃ : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}) => (dec.h₃ i₁ i₂d j₃.1).compact_support)).union
          (isCompact_iUnion fun (j₄ : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}) => (dec.h₄ i₁ i₂d t.1 j₄.1).compact_support)).union
          (isCompact_iUnion fun (j₅ : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}) => (dec.h₅ i₁ i₂d t.1 t.2.1 j₅.1).compact_support))
    have hK_W : ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
        ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
         (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
         (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
         (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
         (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
           (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support))) ⊆ T6.W :=
      union_subset (union_subset hr₂_W hr₃_W)
        ((union_subset (union_subset (union_subset (union_subset (union_subset
          ((dec.r₃ i₁ i₂d).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.stage _))
          (((dec.r₄ i₁ i₂d t.1).body.trans (congrArg Tower.support (dec.eq₄ i₁ i₂d t.1) ▸ Tower.stage _)).trans (hh3_sub t.1)))
          (((dec.r₅ i₁ i₂d t.1 t.2.1).body.trans (congrArg Tower.support (dec.eq₅ i₁ i₂d t.1 t.2.1) ▸ Tower.stage _)).trans (hh4_sub t.2.1)))
          (iUnion_subset fun (j₃ : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}) => hh3_sub j₃.1))
          (iUnion_subset fun (j₄ : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}) => hh4_sub j₄.1))
          (iUnion_subset fun (j₅ : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}) => hh5_sub j₅.1)).trans h2W)
    exact (hK_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono hK_W)).isClosed
  have hGsh_cpt : ∀ t : Idx, IsCompact (G_sh t).grope.carrier := fun t =>
    (SmoothModelGrope4D.isCompact_bodyCarrier (G_sh t).grope).union
      (SmoothModelGrope4D.isCompact_capsCarrier (G_sh t).grope)
  have hGsh_disj_Sother : ∀ t : Idx, Disjoint (G_sh t).grope.carrier (S_other t) := fun t => by
    rw [Set.disjoint_left]; intro y hy hSo
    by_cases hyb : y ∈ Set.range (G_sh t).b.map
    · exact Set.disjoint_left.mp (hGsh_bdy_other t) hyb hSo
    · exact Set.disjoint_left.mp (hGsh_open_own t) ⟨hy, hyb⟩ (hSother_sub_base t hSo)
  obtain ⟨W₀, hW₀_o, hGsh_W₀, hW₀_pw⟩ :=
    p1bStep3_lf_compact_disjoint_open_nbhds (fun t : Idx => (G_sh t).grope.carrier)
      hGsh_cpt hGsh_pw (locallyFinite_of_finite _)
  have hWt_ex : ∀ t : Idx, ∃ W_t : Set M, IsOpen W_t ∧ (G_sh t).grope.carrier ⊆ W_t ∧
      closure W_t ⊆ W₀ t ∩ U_room ∩ (S_other t)ᶜ := fun t => by
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    obtain ⟨W_t, hWt_o, hsub, hcl, _⟩ := exists_open_between_and_isCompact_closure (hGsh_cpt t)
      (((hW₀_o t).inter hU_open).inter (hSother_cl t).isOpen_compl)
      (fun y hy => ⟨⟨hGsh_W₀ t hy, hGsh_sub_U t hy⟩, Set.disjoint_left.mp (hGsh_disj_Sother t) hy⟩)
    exact ⟨W_t, hWt_o, hsub, hcl⟩
  choose W_t hWt_o hGsh_Wt hWt_cl using hWt_ex
  let V_out (t : Idx) : Set M := W_t t ∩ (U_room \ (K_ext ∪ T6.baseCarrier))
  have hVout_o : ∀ t, IsOpen (V_out t) := fun t =>
    (hWt_o t).inter (hU_open.sdiff (hKext_cl.union hT6base_cl))
  have hCaps_disj_base : ∀ t : Idx, Disjoint (G_sh t).grope.capsCarrier T6.baseCarrier := fun t =>
    Set.disjoint_left.mpr fun _ hyC hB => Set.disjoint_left.mp (hGsh_open_own t)
      ⟨Or.inr hyC, Set.disjoint_left.mp (p1bStep3_p181_height2_capsCarrier_disj_bdy (G_sh t).grope) hyC⟩ hB
  have hOpen_sub_caps : ∀ t : Idx, (G_sh t).grope.openCapsCarrier ⊆ (G_sh t).grope.capsCarrier := fun t =>
    union_subset_union
      (iUnion_mono fun j => union_subset_union (iUnion_mono fun l => image_subset_range _ _) (iUnion_mono fun l => image_subset_range _ _))
      (iUnion_mono fun j => union_subset_union (iUnion_mono fun l => image_subset_range _ _) (iUnion_mono fun l => image_subset_range _ _))
  have hh1_T : (dec.h₁ i₁).support ⊆ T6.tower.support :=
    congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
  have hKext_sub_base : K_ext ⊆ T6.baseCarrier := by
    refine union_subset (union_subset (union_subset
      (fun _ ⟨x, hx, h⟩ => Or.inl ⟨x, Or.inr hx, h⟩)
      subset_union_right) ?_) (hKax_r3.trans (f05B_r3_sub_baseCarrier T6 dec i₁ i₂))
    rintro _ ⟨x, hx, rfl⟩
    refine Or.inl ⟨x, Or.inl ?_, rfl⟩
    rcases hx with ((h1 | h2) | h3) | h4
    · exact (congrArg Tower.support dec.eq₁ ▸ Tower.stage dec.h₁) h1
    · rcases mem_iUnion₂.mp h2 with ⟨i₁', _, hi⟩
      exact (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁') hi
    · rcases mem_iUnion₂.mp h3 with ⟨i₂', _, hi⟩
      exact hh1_T ((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂') hi)
    · rcases mem_iUnion.mp h4 with ⟨i₃, hi⟩
      exact hh1_T ((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂)
        ((congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset (dec.h₃ i₁ i₂) i₃) hi))
  have hh2d_sub_base : T6.Φ '' (dec.h₂ i₁ i₂d).support ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨x, Or.inl (hh1_T ((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂d) hx)), rfl⟩
  have hr2_sub_base : T6.Φ '' (dec.r₂ i₁).surface.image ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨x, Or.inl (hh1_T ((dec.r₂ i₁).body.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.stage _) hx)), rfl⟩
  obtain ⟨P5⟩ := p1bStep3_uniDual_03C1A_build_roomStep5 T6 dec i₁ i₂
    hU_open (fun y hy => hU_core (by rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl (Or.inl hx), rfl⟩))
    (fun y hy => hU_core (by rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl (Or.inr hx), rfl⟩))
    (fun y hy => hU_core (by rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩))
    hKext_cl isClosed_empty hKext_tor hKext_h2d
    (fun t => (G_sh t).grope)
    (fun t => ((G_sh t).collar.symm).trans ((uniDual_03C2B_termOf_bdy_germ P2 s t).fun_comp T6.Φ))
    V_out hVout_o
    (fun t => union_subset (inter_subset_right.trans sdiff_subset)
      (((hOpen_sub_caps t).trans subset_union_right).trans (hGsh_sub_U t)))
    (fun t => hU_obs.mono_left (inter_subset_right.trans sdiff_subset))
    (fun t => by rw [union_empty]; exact Set.disjoint_left.mpr fun _ hV hK => hV.2.2 (Or.inl hK))
    (fun t => Set.disjoint_left.mpr fun _ hV hh => hV.2.2 (Or.inr (hh2d_sub_base hh)))
    (fun t y hy => ⟨hGsh_Wt t (Or.inl hy.1), hGsh_sub_U t (Or.inl hy.1), fun hbad =>
      hbad.elim (fun hKe => Set.disjoint_left.mp (hGsh_open_own t) ⟨Or.inl hy.1, hy.2⟩ (hKext_sub_base hKe))
        (Set.disjoint_left.mp (hGsh_open_own t) ⟨Or.inl hy.1, hy.2⟩)⟩)
    (fun t => by
      rw [union_empty]
      exact Disjoint.union_right
        ((hCaps_disj_base t).mono (hOpen_sub_caps t) hKext_sub_base)
        ((hCaps_disj_base t).mono (hOpen_sub_caps t) hh2d_sub_base))
    (fun t₁ t₂ hne => (hW₀_pw hne).mono
      (union_subset (inter_subset_left.trans ((subset_closure.trans (hWt_cl t₁)).trans (inter_subset_left.trans inter_subset_left)))
        (hGsh_W₀ t₁))
      (union_subset (inter_subset_left.trans ((subset_closure.trans (hWt_cl t₂)).trans (inter_subset_left.trans inter_subset_left)))
        (hGsh_W₀ t₂)))
    (fun t => Set.disjoint_left.mpr fun y hy hsub =>
      (hWt_cl t (closure_mono (union_subset inter_subset_left
        (((hOpen_sub_caps t).trans subset_union_right).trans (hGsh_Wt t))) hy)).2
        (by rcases hsub with ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩))
    (fun t => (hGsh_disj_Sother t).mono
      ((p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_sh t).grope).trans subset_union_left)
      (image_mono subset_union_right))
    (fun t => Set.disjoint_left.mpr fun y hy hr2 =>
      (hWt_cl t (subset_closure ((union_subset inter_subset_left
        (((hOpen_sub_caps t).trans subset_union_right).trans (hGsh_Wt t))) hy))).2
        (by rcases hr2 with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl (Or.inl hx), rfl⟩))
    (fun t => Set.disjoint_left.mpr fun y hy hr3 =>
      (hWt_cl t (subset_closure ((union_subset inter_subset_left
        (((hOpen_sub_caps t).trans subset_union_right).trans (hGsh_Wt t))) hy))).2
        (by rcases hr3 with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl (Or.inr hx), rfl⟩))
    (fun t => (hGsh_disj_Sother t).mono
      ((p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_sh t).grope).trans subset_union_left)
      (image_mono (subset_union_left.trans subset_union_left)))
    (fun t => (hCaps_disj_base t).mono_right hr2_sub_base)
    (fun t => (hCaps_disj_base t).mono_right hh2d_sub_base)
  let K_avoid_tot : Set M := (K_ext ∪ ∅) ∪ ⋃ t : Idx, p1bStep3_p181_grope2_horizSlice (G_sh t).grope
  let K_caps_out : Set M := ⋃ t : Idx, (G_sh t).grope.capsCarrier
  have hKtot_cl : IsClosed K_avoid_tot :=
    (hKext_cl.union isClosed_empty).union
      (isCompact_iUnion fun t : Idx => p1bStep3_p181_isCompact_grope2_horizSlice (G_sh t).grope).isClosed
  have hKcapsout_cl : IsClosed K_caps_out :=
    (isCompact_iUnion fun t : Idx => SmoothModelGrope4D.isCompact_capsCarrier (G_sh t).grope).isClosed
  obtain ⟨TM⟩ := p1bStep3_uniDual_03C1B_build_roomTMinus T6 dec i₁ i₂ hU_open hKtot_cl hKcapsout_cl P5
  let env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_room :=
    { K_avoid_tot := K_avoid_tot, K_body_avoid := K_caps_out, TM := TM
      hU_open := hU_open, hU_obs := hU_obs, hr₃_W := hr₃_W
      hBase_sub := fun y ⟨hyB, hnr3⟩ => by
        rcases hBase_part hyB with ((hR | hh) | hr2) | hr3
        · exact Or.inl (Or.inl (Or.inl (Or.inl hR)))
        · exact Or.inr (Or.inl hh)
        · exact Or.inr (Or.inr hr2)
        · exact (hnr3 hr3).elim
      hH3Ax_sub := fun y hy => by
        refine Or.inl (Or.inl ?_)
        rcases hy with h3 | hax
        · left; refine Or.inr ?_; rcases mem_iUnion.mp h3 with ⟨i₃, ⟨x, hx, rfl⟩⟩
          exact ⟨x, Or.inr (mem_iUnion.mpr ⟨i₃, hx⟩), rfl⟩
        · right; exact hax }
  have hDext_inj : Function.Injective TM.D_ext.disc.framing := injOn_univ.mp TM.hDext_injOn
  have hText_UZ : TM.T_ext.carrier ⊆ U_room \ T6.baseCarrier := fun y hy => by
    have hc := TM.hText_car_clean hy
    refine ⟨hc.1, fun hB => ?_⟩
    by_cases hr3 : y ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image
    · exact hc.2 (Or.inr hr3)
    · exact hc.2 (Or.inl (Or.inl (env.hBase_sub ⟨hB, hr3⟩)))
  have hDext_open_disj_Text : Disjoint (TM.D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      TM.T_ext.carrier := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hb | hc)
    · exact Set.disjoint_left.mp TM.D_ext.open_disj_bdy ⟨p, hp, rfl⟩ (TM.hText_inter_D ▸ ⟨hb, mem_range_self p⟩)
    · exact Set.disjoint_left.mp TM.hText_caps_disj_D hc (mem_range_self p)
  have hText_open_disj_Dext : Disjoint TM.T_ext.openCapsCarrier (Set.range TM.D_ext.disc.framing) := by
    refine TM.hText_caps_disj_D.mono_left ?_
    let rec hsub : ∀ {d : ℕ} {b' : FramedDiskBoundary M OG.obstacleWExt} (G' : SmoothModelGrope4D b' d),
        SmoothModelGrope4D.openCapsCarrier G' ⊆ SmoothModelGrope4D.capsCarrier G'
      | 0, _, _ => image_subset_range _ _
      | _ + 1, _, G' => union_subset_union (iUnion_mono fun j => hsub (G'.childA j)) (iUnion_mono fun j => hsub (G'.childB j))
    exact hsub TM.T_ext
  have hGsh_horiz_disj : ∀ t : Idx, Disjoint (p1bStep3_p181_grope2_horizSlice (G_sh t).grope)
      (TM.T_ext.carrier ∪ Set.range TM.D_ext.disc.framing) := fun t =>
    Disjoint.union_right
      (Set.disjoint_left.mpr fun _ hh hT => (TM.hText_car_clean hT).2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t, hh⟩))))))
      (Set.disjoint_left.mpr fun _ hh hD => (TM.hDext_clean hD).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t, hh⟩)))))
  have hGsh_caps_disj_bodyD : ∀ t : Idx, Disjoint (G_sh t).grope.capsCarrier
      (TM.T_ext.bodyCarrier ∪ Set.range TM.D_ext.disc.framing) := fun t =>
    Disjoint.union_right
      (TM.hText_body_disj_Kbody.symm.mono_left (subset_iUnion (fun t : Idx => (G_sh t).grope.capsCarrier) t))
      (TM.hDext_disj_Kbody.symm.mono_left (subset_iUnion (fun t : Idx => (G_sh t).grope.capsCarrier) t))
  obtain ⟨α_h, ρ_h, hα_h, hρ_h0, hρ_h32, T_ext2, D_ext2, b_F, F_cap,
      hT2_UZ, _, hD2_rng, hD2_inj, hD2_fr, _, hD2_open_T2, hT2_open_D2, hT2_pw,
      hF_open_UZ, hF_rng, hF_disj_T2, hF_germ, hF_pw, hF_dp_open, hF_tr, _, hF_nt, hF_bal⟩ :=
    p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus P.orient hU_open hU_obs hT6base_cl
      TM.T_ext TM.D_ext hDext_inj hText_UZ hDext_open_disj_Text hText_open_disj_Dext
      (TM.hDext_clean.trans (sdiff_subset.trans inter_subset_right))
      (fun t => (G_sh t).grope) hGsh_pw (fun t => (G_sh t).leaf_transverse)
      (fun t y hy => ⟨hGsh_sub_U t hy.1, Set.disjoint_left.mp (hGsh_open_own t) hy⟩)
      hGsh_horiz_disj hGsh_caps_disj_bodyD M_s
  let slots : Fin M_s → P1BStep3UniDualHandleSlot env := fun q =>
    { α_slot := α_h q, ρ_slot := ρ_h, hα_slot := hα_h q, hρ_slot0 := hρ_h0, hρ_slot32 := hρ_h32
      b_slot := TM.b_ext.subDisc (hα_h q) hρ_h0 hρ_h32
      T_slot := T_ext2 q, D_slot := D_ext2 q
      hT_UZ := hT2_UZ q, hD_inj := hD2_inj q, hD_rng := hD2_rng q, hD_fr := hD2_fr q
      hD_open_disj_T := hD2_open_T2 q, hT_open_disj_D := hT2_open_D2 q }
  have hslots_z_inj : Function.Injective (fun q : Fin M_s => (slots q).zCenter) := by
    intro q₁ q₂ hEq
    dsimp only at hEq
    by_contra hne
    have hpt : (slots q₁).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (slots q₂).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [(slots q₁).zCenter_props.2.1, (slots q₂).zCenter_props.2.1, hEq]
    exact Set.disjoint_left.mp (hT2_pw hne) (Or.inr ((slots q₁).D_slot.disc.range_core_subset (mem_range_self _)))
      (Or.inr (hpt ▸ (slots q₂).D_slot.disc.range_core_subset (mem_range_self _)))
  let F_pos : ∀ t : Idx, SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1) T6.Φ
      (T6.D_o (uniDual_03C2B_termOf P2 s t).1) (T6.U_mod (uniDual_03C2B_termOf P2 s t).1) := fun t =>
    { b := b_F t, disc := F_cap t
      dp_open := fun u hu v hv hne hEq => hF_dp_open t u v hu hv hne hEq
      transverse := fun u hu v hv hne hEq => hF_tr t u v hu hv hne hEq
      no_triple := fun u hu v hv w hw h1 h2 => hF_nt t u v w hu hv hw h1 h2
      balanced := hF_bal t
      collar := (G_sh t).collar.trans (hF_germ t).symm
      D_diffeo := T6.D_diffeo _, D_germ := T6.D_germ _
      model_open := T6.model_open _, model_disk := T6.model_disk _ }
  refine ⟨env, slots, F_pos, hT2_pw, hslots_z_inj, ?_, ?_, hF_disj_T2, hF_pw⟩
  · intro t u hu hB
    let uC : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have hEq : (F_pos t).disc.disc.core uC = (F_pos t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
      ((F_pos t).disc.disc.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    exact (hF_open_UZ t ⟨uC, mem_ball_zero_iff.mpr hu, rfl⟩).2 (hEq ▸ hB)
  · intro t
    exact (hF_rng t).trans (union_subset sdiff_subset
      ((SmoothModelGrope4D.bdry_subset_bodyCarrier (G_sh t).grope).trans (subset_union_left.trans (hGsh_sub_U t))))

end FactoryHelpers

/-! ## Section 3 — Reduction of `P181S3_P2` and Full Prop. 18.1 Step 3 to `Stage3ClearWithUniDualSlots` -/

section FactoryMain

set_option maxHeartbeats 2400000 in
/-- **Reduces `P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear` to Stage-3 hit clearing
(`P1BStep3Sub1D_Stage3ClearWithUniDualSlots`)**. -/
theorem p1bStep3_sub1D_p181s3_P2_of_stage3Clear
    (hClear : P1BStep3Sub1D_Stage3ClearWithUniDualSlots) :
    P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P2 R Z_bad _hZ_cl hZ_disj_Ω M_slots
  let SIdx := P1BStep3UniDualMinusStage3Idx P2
  -- Step 1: Clamp each `R.G_pos_sh` boundary normal into `R.Ω_pkg s \ S_oth s t`.
  have hGsh_ex : ∀ (s : SIdx)
      (t : P1BStep3P181H2TermIdx (P2.dec₂ s.1) s.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s.1) s.2.2.1)),
      let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
      let i₂d := p1bStep3_dualStage2Outlet dec i₂
      let S_oth : Set M := T6.Φ '' ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
        ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
         (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
         (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
         (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
         (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
           (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support)))
      ∃ G' : P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1) T6.Φ,
        Set.range G'.b.map ⊆ R.Ω_pkg s \ S_oth ∧
        G'.grope.carrier ⊆ (R.G_pos_sh s.1 (uniDual_03C2B_termOf P2 s t)).grope.carrier ∧
        G'.grope.carrier \ Set.range G'.b.map ⊆
          (R.G_pos_sh s.1 (uniDual_03C2B_termOf P2 s t)).grope.carrier \
            Set.range (R.G_pos_sh s.1 (uniDual_03C2B_termOf P2 s t)).b.map := fun s t => by
    let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
    have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
      dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
    have hr₂_W : (dec.r₂ i₁).surface.image ⊆ T6.W := ((dec.r₂ i₁).body.trans (Tower.stage _)).trans hs₂
    have hr₃_W : (dec.r₃ i₁ i₂).surface.image ⊆ T6.W := f05B_r3_sub_W T6 dec i₁ i₂
    have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
    have hh3_sub (j₃) : (dec.h₃ i₁ i₂d j₃).support ⊆ (dec.h₂ i₁ i₂d).support := dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ j₃
    have hh4_sub (j₄) : (dec.h₄ i₁ i₂d t.1 j₄).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (dec.eq₄ i₁ i₂d t.1 ▸ Tower.child_subset _ j₄).trans (hh3_sub t.1)
    have hh5_sub (j₅) : (dec.h₅ i₁ i₂d t.1 t.2.1 j₅).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (dec.eq₅ i₁ i₂d t.1 t.2.1 ▸ Tower.child_subset _ j₅).trans (hh4_sub t.2.1)
    have : Finite (dec.r₃ i₁ i₂d).Outlet := inferInstance
    have : Finite (dec.r₄ i₁ i₂d t.1).Outlet := inferInstance
    have : Finite (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet := inferInstance
    let S_oth_c : Set complexTwoSpace :=
      (dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
      ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
       (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
       (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
       (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
       (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
         (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support))
    have hSoth_W : S_oth_c ⊆ T6.W :=
      union_subset (union_subset hr₂_W hr₃_W)
        ((union_subset (union_subset (union_subset (union_subset (union_subset
          ((dec.r₃ i₁ i₂d).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.stage _))
          (((dec.r₄ i₁ i₂d t.1).body.trans (congrArg Tower.support (dec.eq₄ i₁ i₂d t.1) ▸ Tower.stage _)).trans (hh3_sub t.1)))
          (((dec.r₅ i₁ i₂d t.1 t.2.1).body.trans (congrArg Tower.support (dec.eq₅ i₁ i₂d t.1 t.2.1) ▸ Tower.stage _)).trans (hh4_sub t.2.1)))
          (iUnion_subset fun (j₃ : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}) => hh3_sub j₃.1))
          (iUnion_subset fun (j₄ : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}) => hh4_sub j₄.1))
          (iUnion_subset fun (j₅ : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}) => hh5_sub j₅.1)).trans hh2d_W)
    have hSoth_cl : IsClosed (T6.Φ '' S_oth_c) :=
      ((((dec.r₂ i₁).surface.isCompact_image.union (dec.r₃ i₁ i₂).surface.isCompact_image).union
        ((((((dec.r₃ i₁ i₂d).surface.isCompact_image.union (dec.r₄ i₁ i₂d t.1).surface.isCompact_image).union
          (dec.r₅ i₁ i₂d t.1 t.2.1).surface.isCompact_image).union
          (isCompact_iUnion fun (j₃ : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}) => (dec.h₃ i₁ i₂d j₃.1).compact_support)).union
          (isCompact_iUnion fun (j₄ : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}) => (dec.h₄ i₁ i₂d t.1 j₄.1).compact_support)).union
          (isCompact_iUnion fun (j₅ : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}) => (dec.h₅ i₁ i₂d t.1 t.2.1 j₅.1).compact_support))).image_of_continuousOn
        (T6.smooth.continuousOn.mono hSoth_W)).isClosed
    obtain ⟨hg_h2d, hg_disj⟩ := p1bStep3_uniDual_03C2A_stage6_outletCircle_disj_other T6.admissible dec i₁ i₂ t
    have hsupp_eq : (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1).support =
        ((dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2).support :=
      (uniDual_03C2B_termOf_bdy_germ P2 s t).framedCircle_image_eq
    have hUatt_g : T6.Φ '' (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1).support ⊆
        R.Ω_pkg s \ (T6.Φ '' S_oth_c) := by
      rw [hsupp_eq]; rintro _ ⟨x, hx, rfl⟩
      refine ⟨R.Ω_core s ⟨x, Or.inl (Or.inr (hg_h2d hx)), rfl⟩, fun ⟨z, hz, hEq⟩ => ?_⟩
      exact Set.disjoint_left.mp hg_disj hx ((T6.injective (hSoth_W hz) (hh2d_W (hg_h2d hx)) hEq) ▸ hz)
    obtain ⟨G', hG'_bdy, _, _, _, hG'_car, hG'_open, _⟩ :=
      p1bStep3_uniDual_03C2A_grope2_shrinkBdyNormal P.orient (R.G_pos_sh s.1 (uniDual_03C2B_termOf P2 s t))
        ((R.Ω_open s).sdiff hSoth_cl) hUatt_g
    exact ⟨G', hG'_bdy, hG'_car, hG'_open⟩
  choose G_sh hGsh_bdy hGsh_sub_orig hGsh_open_sub using hGsh_ex
  -- Step 2: Execute per-handle Half-2 slot + `F7_pos` construction inside `R.Ω_pkg s`.
  have hPer : ∀ s : SIdx,
      let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
      let i₂d := p1bStep3_dualStage2Outlet dec i₂
      ∃ (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ (R.Ω_pkg s))
        (slots : Fin (M_slots s) → P1BStep3UniDualHandleSlot env)
        (F_pos : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂d,
          SwarmLevel4OutletDisk P.orient OG.obstacleWExt
            (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1) T6.Φ
            (T6.D_o (uniDual_03C2B_termOf P2 s t).1) (T6.U_mod (uniDual_03C2B_termOf P2 s t).1)),
        Pairwise (fun q₁ q₂ => Disjoint (slots q₁).closedCarrier (slots q₂).closedCarrier) ∧
        Function.Injective (fun q => (slots q).zCenter) ∧
        (∀ t (u : Euc2), ‖u‖ < 1 → (F_pos t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier) ∧
        (∀ t, Set.range (F_pos t).disc.disc.core ⊆ R.Ω_pkg s) ∧
        (∀ t q, Disjoint (Set.range (F_pos t).disc.disc.core) (slots q).closedCarrier) ∧
        Pairwise (fun t₁ t₂ => Disjoint (Set.range (F_pos t₁).disc.disc.core) (Set.range (F_pos t₂).disc.disc.core)) :=
    fun s =>
      f05B_build_per_handle P2 s (R.Ω_pkg s) (R.Ω_open s) (R.Ω_obs s) (R.Ω_core s) (G_sh s)
        (fun t => (hGsh_sub_orig s t).trans (by
          have hsub := R.G_pos_sh_sub_Ω s.1 (uniDual_03C2B_termOf P2 s t)
          rwa [uniDual_03C2B_plusTerm_of_termOf P2 s t] at hsub))
        (fun t => (R.G_pos_sh_open_base s.1 (uniDual_03C2B_termOf P2 s t)).mono_left (hGsh_open_sub s t))
        (fun t₁ t₂ hne => by
          have hpw := R.G_pos_sh_pw
            (i := (⟨s.1, uniDual_03C2B_termOf P2 s t₁⟩ : P1BStep3P181S3PosIdx' P2))
            (j := (⟨s.1, uniDual_03C2B_termOf P2 s t₂⟩ : P1BStep3P181S3PosIdx' P2))
            (fun hEq => hne (uniDual_03C2B_termOf_inj P2 s (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)))
          exact hpw.mono (hGsh_sub_orig s t₁) (hGsh_sub_orig s t₂))
        (fun t => Set.disjoint_left.mpr fun _ hb hS => (hGsh_bdy s t hb).2 hS)
        (M_slots s)
  choose env slots F_pos_raw hSlots_pw hSlots_z hFraw_own hFraw_U hFraw_slot hFraw_pw using hPer
  -- Step 3: Re-index `F_pos_raw` onto `(k, t⁺)` via compiled `uniDual_03C2B_termOf_idxOf`.
  let F7_pos (k : OG.κ) (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}) :
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1) :=
    let s := p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t
    let idx := uniDual_03C2B_idxOf P2 k t
    have hEq : (uniDual_03C2B_termOf P2 s idx).1 = t.1 := congrArg Subtype.val (uniDual_03C2B_termOf_idxOf P2 k t)
    hEq ▸ F_pos_raw s idx
  have hrec_core : ∀ (k : OG.κ) {t₁ t₂ : (P2.T6₂ k).tower.Terminal} (h : t₁ = t₂)
      (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt ((P2.T6₂ k).tower.terminalBoundary t₁)
        (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t₁) ((P2.T6₂ k).U_mod t₁)) (u : ClosedD2),
      (h ▸ F).disc.disc.core u = F.disc.disc.core u := by
    intro k _ _ h; subst h; intros; rfl
  have hrec_ext : ∀ (k : OG.κ) {t₁ t₂ : (P2.T6₂ k).tower.Terminal} (h : t₁ = t₂)
      (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt ((P2.T6₂ k).tower.terminalBoundary t₁)
        (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t₁) ((P2.T6₂ k).U_mod t₁)) (z : Euc4),
      (h ▸ F).disc.disc.extMap z = F.disc.disc.extMap z := by
    intro k _ _ h; subst h; intros; rfl
  have hF7_core_eq : ∀ k t (u : ClosedD2),
      (F7_pos k t).disc.disc.core u =
        (F_pos_raw (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) (uniDual_03C2B_idxOf P2 k t)).disc.disc.core u :=
    fun k t u => hrec_core k (congrArg Subtype.val (uniDual_03C2B_termOf_idxOf P2 k t)) _ u
  have hF7_ext_eq : ∀ k t (z : Euc4),
      (F7_pos k t).disc.disc.extMap z =
        (F_pos_raw (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) (uniDual_03C2B_idxOf P2 k t)).disc.disc.extMap z :=
    fun k t z => hrec_ext k (congrArg Subtype.val (uniDual_03C2B_termOf_idxOf P2 k t)) _ z
  have hF7_rng_eq : ∀ k t,
      Set.range (F7_pos k t).disc.disc.core =
        Set.range (F_pos_raw (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) (uniDual_03C2B_idxOf P2 k t)).disc.disc.core := by
    intro k t; ext y; simp [hF7_core_eq]
  have hF7_sub_Ω : ∀ k t,
      Set.range (F7_pos k t).disc.disc.core ⊆ R.Ω_pkg (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) := fun k t => by
    rw [hF7_rng_eq]; exact hFraw_U _ _
  -- Step 4: Package `P1BStep3P181S3FactoryPkg` using `hClear`!
  let H : ∀ s : SIdx, P1BStep3P181S3HandleSlots P2 R.Ω_pkg Z_bad s (M_slots s) := fun s =>
    { Slot := P1BStep3UniDualHandleSlot (env s)
      carrier := P1BStep3UniDualHandleSlot.closedCarrier
      tag := P1BStep3UniDualHandleSlot.zCenter
      init := slots s
      carrier_cpt := fun S => S.isCompact_closedCarrier
      carrier_sub_Ω := fun S => S.closedCarrier_sub_U
      carrier_disj_Z := fun S => (hZ_disj_Ω s).symm.mono_left S.closedCarrier_sub_U
      carrier_disj_baseNonReg := fun S => f05B_slot_disj_baseNonReg P2 R s (env s) S
      init_pw := hSlots_pw s
      init_tag_inj := hSlots_z s
      clearStage3 := fun {_ _ _ _} C hC_fin hC_hits {_ _} hK_cl hK_reg hX_fin hX_K S_use {_} S_oth
          hSu_K hSu_C hSo_Su hSo_pw hSo_C hSo_tag =>
        hClear ε P OG D H5 (P2.T6₂ s.1) (P2.dec₂ s.1) s.2.1 s.2.2.1 (R.Ω_pkg s) (env s)
          C hC_fin hC_hits hK_cl hK_reg hX_fin hX_K S_use S_oth hSu_K hSu_C hSo_Su hSo_pw hSo_C hSo_tag }
  exact ⟨{
    F7_pos := F7_pos
    F7_pos_open_own := fun k t u hu => by
      rw [hF7_ext_eq]; exact hFraw_own (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) (uniDual_03C2B_idxOf P2 k t) u hu
    F7_pos_foreign_base := fun k t m hm => (R.Ω_foreign_base _ m hm).mono_left (hF7_sub_Ω k t)
    F7_pos_obs := fun k t => (R.Ω_obs _).mono_left (hF7_sub_Ω k t)
    F7_pos_sub_Ω := hF7_sub_Ω
    F7_pos_disj_Z := fun k t => (hZ_disj_Ω _).symm.mono_left (hF7_sub_Ω k t)
    F7_pos_pw := fun a b hne => by
      dsimp only
      rcases a with ⟨k₁, t₁⟩; rcases b with ⟨k₂, t₂⟩
      by_cases hs : p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k₁ t₁ = p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k₂ t₂
      · have hk : k₁ = k₂ := congrArg Sigma.fst hs
        subst hk
        rw [hF7_rng_eq k₁ t₁, hF7_rng_eq k₁ t₂]
        have haux : ∀ (s₁ s₂ : SIdx) (h : s₁ = s₂)
            (i₁ : P1BStep3P181H2TermIdx (P2.dec₂ s₁.1) s₁.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s₁.1) s₁.2.2.1))
            (i₂ : P1BStep3P181H2TermIdx (P2.dec₂ s₂.1) s₂.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s₂.1) s₂.2.2.1)),
            (h ▸ i₁) ≠ i₂ →
            Disjoint (Set.range (F_pos_raw s₁ i₁).disc.disc.core) (Set.range (F_pos_raw s₂ i₂).disc.disc.core) := by
          intro s₁ s₂ h i₁ i₂ hne'; subst h; exact hFraw_pw s₁ hne'
        refine haux _ _ hs (uniDual_03C2B_idxOf P2 k₁ t₁) (uniDual_03C2B_idxOf P2 k₁ t₂) fun hEq => hne ?_
        have hterm : ∀ (s₁ s₂ : SIdx) (h : s₁ = s₂)
            (i₁ : P1BStep3P181H2TermIdx (P2.dec₂ s₁.1) s₁.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s₁.1) s₁.2.2.1))
            (i₂ : P1BStep3P181H2TermIdx (P2.dec₂ s₂.1) s₂.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s₂.1) s₂.2.2.1)),
            (h ▸ i₁) = i₂ →
            HEq (uniDual_03C2B_termOf P2 s₁ i₁) (uniDual_03C2B_termOf P2 s₂ i₂) := by
          intro s₁ s₂ h i₁ i₂ heq'; subst h; subst heq'; rfl
        have hheq := hterm _ _ hs (uniDual_03C2B_idxOf P2 k₁ t₁) (uniDual_03C2B_idxOf P2 k₁ t₂) hEq
        rw [uniDual_03C2B_termOf_idxOf P2 k₁ t₁, uniDual_03C2B_termOf_idxOf P2 k₁ t₂] at hheq
        exact Sigma.ext rfl hheq
      · exact (R.Ω_pw hs).mono (hF7_sub_Ω k₁ t₁) (hF7_sub_Ω k₂ t₂)
    H := H
    slot_disj_F7_pos := fun s q p => by
      rcases p with ⟨k, t⟩
      by_cases hs : p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t = s
      · rw [hF7_rng_eq k t]
        have haux : ∀ (s₁ s₂ : SIdx) (h : s₁ = s₂)
            (i₁ : P1BStep3P181H2TermIdx (P2.dec₂ s₁.1) s₁.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s₁.1) s₁.2.2.1))
            (q' : Fin (M_slots s₂)),
            Disjoint (slots s₂ q').closedCarrier (Set.range (F_pos_raw s₁ i₁).disc.disc.core) := by
          intro s₁ s₂ h i₁ q'; subst h; exact (hFraw_slot s₁ i₁ q').symm
        exact haux _ s hs (uniDual_03C2B_idxOf P2 k t) q
      · exact (R.Ω_pw (Ne.symm hs)).mono (slots s q).closedCarrier_sub_U (hF7_sub_Ω k t)
  }⟩

/-- **Final `k = 1` Reduction of Prop. 18.1 Step 3**: plugs compiled `P181S3_04` (`P1`),
compiled `P181S3_03` (`P3`), and `p1bStep3_sub1D_p181s3_P2_of_stage3Clear` directly into
`p1bStep3_p181s3_step3_of_pieces`! -/
theorem p1bStep3_sub1D_prop181_step3_of_stage3Clear
    (hClear : P1BStep3Sub1D_Stage3ClearWithUniDualSlots) :
    P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate :=
  p1bStep3_p181s3_step3_of_pieces
    p1bStep3_p181s3_P1_handleRoomsAndNegGenPos_uncond
    (p1bStep3_sub1D_p181s3_P2_of_stage3Clear hClear)
    p1bStep3_p181s3_P3_pushDown_uncond

end FactoryMain

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_sub1D_p181s3_P2_of_stage3Clear
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_prop181_step3_of_stage3Clear
