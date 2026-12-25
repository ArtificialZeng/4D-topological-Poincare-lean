import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_01_ProtectedStage2_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Cap7GenPosHelpers4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global assembly of one localized Stage-6 graft

The unresolved surgery is represented by the actual Stage-6 replacement
charts and outlet models, not by the final Piece 1 proposition.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section GraftAndRetag


variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}


open private sub1BC05_h1_support_rebuild_eq from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05_Step2Assembly4D

/-- Local Stage-6 surgery inputs, in the pre-existing Stage-0 private domains. -/
structure CdxS1GraftInput (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) where
  U_priv : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → Set complexTwoSpace
  hU_open : ∀ j, IsOpen (U_priv j)
  hU_sub : ∀ j, U_priv j ⊆ S0.U_priv k j
  hU_extra : ∀ j, Disjoint (U_priv j) (cdxS1_protectedDomain P0 k)
  V_priv : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → Set M
  hV_open : ∀ j, IsOpen (V_priv j)
  hV_sub : ∀ j, V_priv j ⊆ P0.U_clean k j.1.1
  hV_keep : ∀ j, Disjoint (V_priv j)
    ((C1.T6 k).Φ '' ((S0.dec k).body5Support ∪ S0.L_min k ∪
      ⋃ jP : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = true},
        ((S0.dec k).stage6 jP.1).support) ∪ range (C1.T6 k).collar.collarMap)
  hV_pw : Pairwise fun j₁ j₂ => Disjoint (V_priv j₁) (V_priv j₂)
  stage_new : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → TowerStage .partiallyCapped
  W_new : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → Set complexTwoSpace
  Φ_new : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → complexTwoSpace → M
  D_st : ∀ j, (stage_new j).Outlet → ambientSelfMap
  hW_open : ∀ j, IsOpen (W_new j)
  hStage_W : ∀ j, (stage_new j).support ⊆ W_new j
  hStage_U : ∀ j, (stage_new j).interiorSupport ⊆ U_priv j
  hΦ_cd : ∀ j, ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new j) (W_new j)
  hΦ_inj : ∀ j, InjOn (Φ_new j) (W_new j)
  hΦ_bij : ∀ j, ∀ y ∈ W_new j, Bijective (fderiv ℝ (chartAt Euc4 (Φ_new j y) ∘ Φ_new j) y)
  hΦ_clean : ∀ j, Φ_new j '' W_new j ⊆ P0.U_clean k j.1.1
  hΦ_int : ∀ j, Φ_new j '' (stage_new j).interiorSupport ⊆ V_priv j
  hΦ_germ : ∀ j, Φ_new j =ᶠ[𝓝ˢ ((S0.dec k).stage5OutletCircle j.1).support] (C1.T6 k).Φ
  hStage_germ : ∀ j, SameBoundaryGerm (stage_new j).surface.attachingBoundary.chart
    ((S0.dec k).stage5OutletCircle j.1).chart
  hD_dif : ∀ j o, DiffeoOn (D_st j o) (zeroSlice closedUnitDisk)
  hD_germ : ∀ j o, SameBoundaryGerm (D_st j o) ((stage_new j).outletCircle o).chart
  hD_U : ∀ j o, D_st j o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv j
  hD_avoid : ∀ j o, Disjoint (D_st j o '' zeroSlice (ball (0 : ℂ) 1)) (stage_new j).support
  hD_pw : ∀ j, Pairwise fun o₁ o₂ =>
    Disjoint (D_st j o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st j o₂ '' zeroSlice (ball (0 : ℂ) 1))

/-- All tower and positive-cap fields of Piece 1, for a single tower index. -/
structure CdxS1GraftedBase (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) where
  T6 : P1BDirectRerootedSixLevel D H5.U k
  dec : SixLevelTowerDecomp T6.tower
  hL_img_sub : T6.Φ '' T6.L ⊆ (C1.T6 k).Φ '' (C1.T6 k).L
  hΦ_eqOn_r1r2 : EqOn T6.Φ (C1.T6 k).Φ
    ((S0.dec k).r₁.surface.image ∪ ⋃ i₁, ((S0.dec k).r₂ i₁).surface.image)
  hSR_in_W : ∀ i₁ : (S0.dec k).r₁.Outlet,
    range (P0.S_raw k i₁).F_patch.framing ∪ range (P0.S_raw k i₁).M0.disc.framing ∪
      closure (P0.S_raw k i₁).V_seam ⊆ T6.Φ '' T6.W
  hCol_eq : T6.collar.collarMap = (C1.T6 k).collar.collarMap
  hr1_eq : dec.r₁ = (S0.dec k).r₁
  hr2_eq : ∀ i₁ : dec.r₁.Outlet, dec.r₂ i₁ = (S0.dec k).r₂ (hr1_eq ▸ i₁)
  h1_sub : ∀ i₁ : dec.r₁.Outlet,
    T6.Φ '' (dec.h₁ i₁).support ⊆
      (C1.T6 k).Φ '' ((S0.dec k).h₁ (hr1_eq ▸ i₁)).support ∪ P0.U_clean k (hr1_eq ▸ i₁)
  hbase_sub : T6.baseCarrier ⊆ (C1.T6 k).baseCarrier ∪ ⋃ i₁, P0.U_clean k i₁
  hminus_term_sub : ∀ t : {t : T6.tower.Terminal // dec.isPlusTerminal t = false},
    T6.Φ '' (T6.tower.terminalBoundary t.1).support ⊆ ⋃ i₁, P0.U_clean k i₁
  hPlus_h2_img_eq : ∀ (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet),
    dec.isPlus2 i₂ = true →
      T6.Φ '' (dec.h₂ i₁ i₂).support =
        (C1.T6 k).Φ '' ((S0.dec k).h₂ (hr1_eq ▸ i₁) (hr2_eq i₁ ▸ i₂)).support
  ePlusTerm : {t : T6.tower.Terminal // dec.isPlusTerminal t = true} ≃
    {t : (C1.T6 k).tower.Terminal // (S0.dec k).isPlusTerminal t = true}
  cap7_pos : ∀ t : {t : T6.tower.Terminal // dec.isPlusTerminal t = true},
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt (T6.tower.terminalBoundary t.1)
      T6.Φ (T6.D_o t.1) (T6.U_mod t.1)
  hcap7_pos_core : ∀ t u, (cap7_pos t).disc.disc.core u =
    (S0.cap7_gp k (ePlusTerm t).1).disc.disc.core u
  hcap7_pos_fr : ∀ t, range (cap7_pos t).disc.disc.framing =
    range (S0.cap7_gp k (ePlusTerm t).1).disc.disc.framing

/-- The canonical positive-index terminal correspondence, before transport along
the equality of the reconstructed tower. -/
def cdxS1_positiveSigmaEquiv {T : Tower} (dec : SixLevelTowerDecomp T)
    (rnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped) :
    {s : Σ j : dec.Stage5Idx, (dec.replaceMinusStage6 rnew j).Outlet // dec.isPlus5 s.1 = true} ≃
    {s : Σ j : dec.Stage5Idx, (dec.stage6 j).Outlet // dec.isPlus5 s.1 = true} := by
  classical
  let E (j : {j : dec.Stage5Idx // dec.isPlus5 j = true}) :
      (dec.replaceMinusStage6 rnew j.1).Outlet ≃ (dec.stage6 j.1).Outlet :=
    Equiv.cast (congrArg TowerStage.Outlet (by
      unfold SixLevelTowerDecomp.replaceMinusStage6
      rw [dite_eq_right (by rw [j.2]; decide)]))
  exact
    { toFun := fun s => ⟨⟨s.1.1, E ⟨s.1.1, s.2⟩ s.1.2⟩, s.2⟩
      invFun := fun s => ⟨⟨s.1.1, (E ⟨s.1.1, s.2⟩).symm s.1.2⟩, s.2⟩
      left_inv := fun ⟨⟨j, o⟩, hj⟩ => by
        apply Subtype.ext; simp
      right_inv := fun ⟨⟨j, o⟩, hj⟩ => by
        apply Subtype.ext; simp }

private lemma cdxS1_positiveSigma_circle {T : Tower} (dec : SixLevelTowerDecomp T)
    (rnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (s : {s : Σ j : dec.Stage5Idx, (dec.replaceMinusStage6 rnew j).Outlet // dec.isPlus5 s.1 = true}) :
    (dec.replaceMinusStage6 rnew s.1.1).outletCircle s.1.2 =
      (dec.stage6 (cdxS1_positiveSigmaEquiv dec rnew s).1.1).outletCircle
        (cdxS1_positiveSigmaEquiv dec rnew s).1.2 := by
  rcases s with ⟨⟨j, o⟩, hj⟩
  have heq : dec.replaceMinusStage6 rnew j = dec.stage6 j := by
    unfold SixLevelTowerDecomp.replaceMinusStage6
    rw [dite_eq_right (by rw [hj]; decide)]
  change (dec.replaceMinusStage6 rnew j).outletCircle o =
    (dec.stage6 j).outletCircle (Equiv.cast (congrArg TowerStage.Outlet heq) o)
  exact (show ∀ {A B : TowerStage .partiallyCapped} (e : A = B) (x : A.Outlet),
    A.outletCircle x = B.outletCircle (Equiv.cast (congrArg TowerStage.Outlet e) x) from
      fun e x => by cases e; rfl) heq o

/-- A positive child has exactly its previous support after the replacement. -/
theorem cdxS1_plus_h2_support {T : Tower} (dec : SixLevelTowerDecomp T) (ha : T.Admissible)
    (rnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) (hp : dec.isPlus2 i₂ = true) :
    ((p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 rnew)).h₂ i₁ i₂).support =
      (dec.h₂ i₁ i₂).support := by
  have hstage (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
      (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) :
      dec.replaceMinusStage6 rnew ⟨i₁, i₂, i₃, i₄, i₅⟩ = dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩ := by
    unfold SixLevelTowerDecomp.replaceMinusStage6
    rw [dite_eq_right (by change ¬ dec.isPlus2 i₂ = false; rw [hp]; decide)]
  have h₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have h₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ h₁.sub i₁
  have h₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ h₂.sub i₂
  have h₄ (i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ h₃.sub i₃
  have h₅ (i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (h₄ i₃).sub i₄
  have h₆ (i₃ i₄ i₅) : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ (h₅ i₃ i₄).sub i₅
  have hs₅ (i₃ i₄ i₅) :
      (Tower.singleStage (dec.replaceMinusStage6 rnew ⟨i₁, i₂, i₃, i₄, i₅⟩)).support =
        (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := by
    rw [hstage, Tower.singleStage_W, congrArg Tower.support (dec.eq₆ i₁ i₂ i₃ i₄ i₅)]
    refine subset_antisymm subset_union_left (union_subset Subset.rfl (iUnion_subset fun o => ?_))
    rw [congrArg Tower.support (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o)]
    change (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).attachingBoundary.support ⊆ _
    rw [((h₆ i₃ i₄ i₅).entry o).framedCircle_image_eq]
    exact ((dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).tips o).trans (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).nostrict
  have hs₄ (i₃ i₄) :
      (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (fun i₅ =>
        Tower.singleStage (dec.replaceMinusStage6 rnew ⟨i₁, i₂, i₃, i₄, i₅⟩))).support =
        (dec.h₄ i₁ i₂ i₃ i₄).support := by
    rw [congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄), Tower.support, Tower.support]
    congr 1; ext x; simp only [mem_iUnion, hs₅]
  have hs₃ (i₃) :
      (Tower.attach (dec.r₄ i₁ i₂ i₃) (fun i₄ => Tower.attach (dec.r₅ i₁ i₂ i₃ i₄)
        (fun i₅ => Tower.singleStage (dec.replaceMinusStage6 rnew ⟨i₁, i₂, i₃, i₄, i₅⟩)))).support =
        (dec.h₃ i₁ i₂ i₃).support := by
    rw [congrArg Tower.support (dec.eq₄ i₁ i₂ i₃), Tower.support, Tower.support]
    congr 1; ext x; simp only [mem_iUnion, hs₄]
  change (Tower.attach (dec.r₃ i₁ i₂) _).support = _
  rw [congrArg Tower.support (dec.eq₃ i₁ i₂), Tower.support, Tower.support]
  congr 1; ext x; simp only [mem_iUnion, hs₃]

/-- The positive terminal equivalence of the genuinely grafted tower. -/
def cdxS1_posTermEquiv {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (rnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (e : T' = dec.rebuildTower (dec.replaceMinusStage6 rnew)) :
    {t : T'.Terminal //
      (e.symm ▸ p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 rnew)).isPlusTerminal t = true} ≃
      {t : T.Terminal // dec.isPlusTerminal t = true} := by
  subst T'
  exact ((dec.rebuildTermEquiv (dec.replaceMinusStage6 rnew)).subtypeEquiv
    (fun _ => Iff.rfl)).trans
      ((cdxS1_positiveSigmaEquiv dec rnew).trans
        (dec.terminalToSigma.subtypeEquiv (fun _ => Iff.rfl)).symm)

/-- The correspondence preserves the actual old circular attaching support. -/
theorem cdxS1_posTerm_support {T T' : Tower} (dec : SixLevelTowerDecomp T) (ha : T.Admissible)
    (rnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (e : T' = dec.rebuildTower (dec.replaceMinusStage6 rnew))
    (t : {t : T'.Terminal //
      (e.symm ▸ p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 rnew)).isPlusTerminal t = true}) :
    (T'.terminalBoundary t.1).support =
      (T.terminalBoundary (cdxS1_posTermEquiv dec rnew e t).1).support := by
  subst T'
  let s : {s : Σ j : dec.Stage5Idx, (dec.replaceMinusStage6 rnew j).Outlet // dec.isPlus5 s.1 = true} :=
    ⟨dec.rebuildTermEquiv (dec.replaceMinusStage6 rnew) t.1, t.2⟩
  let s' := cdxS1_positiveSigmaEquiv dec rnew s
  have hterm : (cdxS1_posTermEquiv dec rnew rfl t).1 = dec.terminalToSigma.symm s'.1 := rfl
  rw [hterm, dec.terminalBoundary_symm, dec.rebuildTerm_boundary]
  change ((dec.replaceMinusStage6 rnew s.1.1).outletCircle s.1.2).support =
    (dec.h₆ s'.1.1.1 s'.1.1.2.1 s'.1.1.2.2.1 s'.1.1.2.2.2.1 s'.1.1.2.2.2.2 s'.1.2).attachingBoundary.support
  rw [cdxS1_positiveSigma_circle dec rnew s]
  rcases s'.1 with ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩
  have h₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have h₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ h₁.sub i₁
  have h₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ h₂.sub i₂
  have h₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ h₃.sub i₃
  have h₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ h₄.sub i₄
  have h₆ : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ h₅.sub i₅
  exact (h₆.entry o).framedCircle_image_eq.symm

private lemma cdxS1_plus_h2_keep {T : Tower} (dec : SixLevelTowerDecomp T) (ha : T.Admissible)
    (rnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) (hp : dec.isPlus2 i₂ = true) :
    (dec.h₂ i₁ i₂).support ⊆ dec.body5Support ∪
      ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support := by
  rw [← cdxS1_plus_h2_support dec ha rnew i₁ i₂ hp]
  intro x hx
  simp only [p1bStep3_rebuiltDecomp, Tower.support, Tower.singleStage_W, mem_union, mem_iUnion] at hx
  rcases hx with hx₃ | ⟨i₃, hx₄ | ⟨i₄, hx₅ | ⟨i₅, hx₆⟩⟩⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, hx₃⟩⟩))))
  · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, hx₄⟩⟩⟩)))
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, hx₅⟩⟩⟩⟩))
  · let j : dec.Stage5Idx := ⟨i₁, i₂, i₃, i₄, i₅⟩
    have hj : dec.isPlus5 j = true := hp
    have hstage : dec.replaceMinusStage6 rnew j = dec.stage6 j := by
      unfold SixLevelTowerDecomp.replaceMinusStage6
      rw [dite_eq_right (by rw [hj]; decide)]
    exact Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, hstage ▸ hx₆⟩)

private lemma cdxS1_rebuild_transport {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped) (e : T' = dec.rebuildTower r₆') :
    let dec' : SixLevelTowerDecomp T' := e.symm ▸ p1bStep3_rebuiltDecomp dec r₆'
    ∃ h₁ : dec'.r₁ = dec.r₁,
      ∃ h₂ : ∀ i₁ : dec'.r₁.Outlet, dec'.r₂ i₁ = dec.r₂ (h₁ ▸ i₁),
        (∀ i₁ : dec'.r₁.Outlet, (dec'.h₁ i₁).support =
          ((p1bStep3_rebuiltDecomp dec r₆').h₁ (h₁ ▸ i₁)).support) ∧
        (∀ (i₁ : dec'.r₁.Outlet) (i₂ : (dec'.r₂ i₁).Outlet),
          dec'.isPlus2 i₂ = dec.isPlus2 (h₂ i₁ ▸ i₂) ∧
          (dec'.h₂ i₁ i₂).support =
            ((p1bStep3_rebuiltDecomp dec r₆').h₂ (h₁ ▸ i₁) (h₂ i₁ ▸ i₂)).support) ∧
        (∀ t : T'.Terminal, dec'.isPlusTerminal t =
          dec.isPlus5 (dec.rebuildTermEquiv r₆' (Equiv.cast (congrArg Tower.Terminal e) t)).1) := by
  subst T'
  exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

omit [SecondCountableTopology M] in
private lemma cdxS1_cast_disk_props {orient : SmoothOrientation4D M}
    {K_obs : Set M} {g : FramedCircle} {Φ : complexTwoSpace → M}
    {D₁ D₂ : ambientSelfMap} {U : Set complexTwoSpace} (e : D₁ = D₂)
    (C : SwarmLevel4OutletDisk orient K_obs g Φ D₁ U) :
    (∀ u, ((e ▸ C : SwarmLevel4OutletDisk orient K_obs g Φ D₂ U)).disc.disc.core u = C.disc.disc.core u) ∧
      range ((e ▸ C : SwarmLevel4OutletDisk orient K_obs g Φ D₂ U)).disc.disc.framing =
        range C.disc.disc.framing := by
  subst D₂
  exact ⟨fun _ => rfl, rfl⟩

set_option maxHeartbeats 1800000 in
/-- Executes the global graft and retags the positive caps. The only supplied
geometric inputs are the localized surgery charts. -/
theorem cdxS1_graft_base
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    (G : CdxS1GraftInput P0 k) :
    Nonempty (CdxS1GraftedBase P0 k) := by
  classical
  let T := C1.T6 k
  let dec := S0.dec k
  let A := cdxS1_protectedDomain P0 k
  let Pstage := ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support
  have hUkeep : ∀ j, Disjoint (G.U_priv j) (dec.body5Support ∪ S0.L_min k ∪ Pstage ∪ A) :=
    fun j => Disjoint.union_right ((S0.U_priv_disj_keep k j).mono_left (G.hU_sub j)) (G.hU_extra j)
  have hVkeep : ∀ j, Disjoint (G.V_priv j)
      (T.Φ '' (dec.body5Support ∪ S0.L_min k ∪ Pstage ∪ A) ∪ range T.collar.collarMap) := by
    intro j
    rw [image_union, union_assoc, union_comm (T.Φ '' A), ← union_assoc]
    exact Disjoint.union_right (G.hV_keep j) (by
      rw [cdxS1_protectedDomain_image P0 k]
      exact (cdxS1_protected_disj_clean P0 k k j.1.1).mono_left ((G.hV_sub j).trans subset_closure))
  obtain ⟨T', hTow, hL, _, _, _, _, hCol, hAW, hΦ, _, _, hbase, h1, hterm⟩ :=
    p1bStep3_uniEng_replace_minus_stage6_with_Kextra T dec (S0.t₀'_ge k) (S0.t₀'_lt k)
      (S0.L_min_cpt k) (S0.L_min_sub k) (S0.prod_min k)
      (cdxS1_protectedDomain_compact P0 k) (show A ⊆ T.W from inter_subset_left)
      G.U_priv (S0.U_mod' k) G.hU_open hUkeep
      (fun _ _ hne => (S0.U_priv_pw k hne).mono (G.hU_sub _) (G.hU_sub _))
      (S0.U_mod'_open k) (S0.U_mod'_sub k) (S0.U_mod'_disk k)
      (fun j t => (S0.U_priv_disj_Umod' k j t).mono_left (G.hU_sub j))
      G.V_priv G.hV_open hVkeep G.hV_pw G.stage_new G.W_new G.Φ_new G.D_st
      G.hW_open G.hStage_W G.hStage_U G.hΦ_cd G.hΦ_inj G.hΦ_bij
      (fun j => (G.hΦ_clean j).trans (subset_closure.trans (P0.U_clean_cl_sub_H5U k j.1.1)))
      G.hΦ_int G.hΦ_germ G.hStage_germ G.hD_dif G.hD_germ G.hD_U G.hD_avoid G.hD_pw
  let rnew := dec.replaceMinusStage6 G.stage_new
  let dec' : SixLevelTowerDecomp T'.tower := hTow.symm ▸ p1bStep3_rebuiltDecomp dec rnew
  obtain ⟨hr1, hr2, hh1, hh2, hpterm⟩ := cdxS1_rebuild_transport dec rnew hTow
  let E := cdxS1_posTermEquiv dec G.stage_new hTow
  have hTermMatch (t : {t : T'.tower.Terminal // dec'.isPlusTerminal t = true}) :
      SameBoundaryGerm (T'.tower.terminalBoundary t.1).chart (T.tower.terminalBoundary (E t).1).chart ∧
      T'.Φ =ᶠ[𝓝ˢ (T.tower.terminalBoundary (E t).1).support] T.Φ ∧
      T'.D_o t.1 = T.D_o (E t).1 ∧
      T'.U_mod t.1 = S0.U_mod' k (E t) := by
    have hp := (hpterm t.1).symm.trans t.2
    obtain ⟨u, hGerm, hSup, hEv, hD, hU⟩ := (hterm t.1).1 hp
    have hu : u = E t := by
      apply Subtype.ext
      by_contra hne
      have hdis := p1bStep3_terminalBoundary_pw T.admissible T.levels T.uncapped_nonempty hne
      have he := cdxS1_posTerm_support dec T.admissible G.stage_new hTow t
      change Disjoint (T.tower.terminalBoundary u.1).support (T.tower.terminalBoundary (E t).1).support at hdis
      change (T'.tower.terminalBoundary t.1).support = (T.tower.terminalBoundary (E t).1).support at he
      rw [← hSup, ← he] at hdis
      let x := (T'.tower.terminalBoundary t.1).circle 1
      exact Set.disjoint_left.mp hdis ((T'.tower.terminalBoundary t.1).circle_mem_image 1)
        (show x ∈ (T'.tower.terminalBoundary t.1).support from (T'.tower.terminalBoundary t.1).circle_mem_image 1)
    subst u
    exact ⟨hGerm, hEv, hD, hU⟩
  let caps (t : {t : T'.tower.Terminal // dec'.isPlusTerminal t = true}) :
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt (T'.tower.terminalBoundary t.1)
        T'.Φ (T'.D_o t.1) (T'.U_mod t.1) :=
    (hTermMatch t).2.2.1.symm ▸ p1bStep3_uniEng_retag_plus_cap7
      (S0.cap7_gp k (E t).1) (hTermMatch t).1 (hTermMatch t).2.1
      (T'.model_open t.1)
      ((hTermMatch t).2.2.1 ▸ T'.model_disk t.1)
  have hcapCore (t : {t : T'.tower.Terminal // dec'.isPlusTerminal t = true}) (u : ClosedD2) :
      (caps t).disc.disc.core u = (S0.cap7_gp k (E t).1).disc.disc.core u := by
    unfold caps
    exact (cdxS1_cast_disk_props (hTermMatch t).2.2.1.symm _).1 u
  have hcapFr (t : {t : T'.tower.Terminal // dec'.isPlusTerminal t = true}) :
      range (caps t).disc.disc.framing = range (S0.cap7_gp k (E t).1).disc.disc.framing := by
    unfold caps
    exact (cdxS1_cast_disk_props (hTermMatch t).2.2.1.symm _).2
  have hkeep_sub_old : dec.body5Support ∪ S0.L_min k ∪ Pstage ⊆ T.tower.support ∪ T.L := by
    refine union_subset (union_subset (dec.body5Support_subset.trans subset_union_left)
      ((S0.L_min_sub k).trans subset_union_right)) ?_
    exact iUnion_subset fun j => (dec.stage6_subset j.1).trans subset_union_left
  refine ⟨{
    T6 := T'
    dec := dec'
    hr1_eq := hr1
    hr2_eq := hr2
    hCol_eq := hCol
    ePlusTerm := E
    cap7_pos := caps
    hcap7_pos_core := hcapCore
    hcap7_pos_fr := hcapFr
    hL_img_sub := ?_
    hΦ_eqOn_r1r2 := ?_
    hSR_in_W := ?_
    h1_sub := ?_
    hbase_sub := ?_
    hminus_term_sub := ?_
    hPlus_h2_img_eq := ?_ }⟩
  · rw [hL, (hΦ.mono (subset_union_right.trans (subset_union_left.trans subset_union_left))).image_eq]
    exact image_mono (S0.L_min_sub k)
  · apply hΦ.mono
    intro x hx
    apply Or.inl
    apply Or.inl
    apply Or.inl
    rcases hx with hR | hR
    · exact Or.inl (Or.inl (Or.inl (Or.inl (dec.r₁.body hR))))
    · rcases mem_iUnion.mp hR with ⟨i₁, hi₁⟩
      exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, (dec.r₂ i₁).body hi₁⟩))))
  · exact cdxS1_preserved_mvf P0 k T' hAW (hΦ.mono subset_union_right)
  · intro i₁
    rw [hh1 i₁]
    refine (h1 (hr1 ▸ i₁)).trans (union_subset_union_right _ ?_)
    intro y hy
    rcases mem_iUnion.mp hy with ⟨j, hj⟩
    rcases mem_iUnion.mp hj with ⟨hj', hyj⟩
    exact hj' ▸ G.hV_sub j hyj
  · refine hbase.trans ?_
    rintro y ((hy | hy) | hy)
    · exact Or.inl (Or.inl (image_mono hkeep_sub_old hy))
    · rcases mem_iUnion.mp hy with ⟨j, hyj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j.1.1, G.hV_sub j hyj⟩)
    · exact Or.inl (Or.inr hy)
  · intro t
    exact ((hterm t.1).2 ((hpterm t.1).symm.trans t.2)).trans
      ((G.hV_sub _).trans (subset_iUnion _ _))
  · intro i₁ i₂ hp
    have hpp := (hh2 i₁ i₂).1.symm.trans hp
    rw [(hh2 i₁ i₂).2, cdxS1_plus_h2_support dec T.admissible G.stage_new _ _ hpp]
    refine (hΦ.mono ?_).image_eq
    intro x hx
    rcases cdxS1_plus_h2_keep dec T.admissible G.stage_new _ _ hpp hx with hB | hP
    · exact Or.inl (Or.inl (Or.inl hB))
    · exact Or.inl (Or.inr hP)

end GraftAndRetag
end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_positiveSigmaEquiv
#print axioms Poincare4DModern.Core.cdxS1_plus_h2_support

#print axioms Poincare4DModern.Core.cdxS1_posTerm_support
#print axioms Poincare4DModern.Core.cdxS1_graft_base
