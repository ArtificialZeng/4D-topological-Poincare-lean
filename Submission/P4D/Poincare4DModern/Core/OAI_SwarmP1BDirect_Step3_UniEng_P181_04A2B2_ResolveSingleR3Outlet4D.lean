import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2B2B_LiftH2OldAndPairContract4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06A2b_MinusStage4ExactCaps4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_RerootedOutlets4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A2B2:
# Single-`r₃`-Outlet Resolution (`(chNeg, chPos)` `2 → 1` + Balanced `(-)`-Side Stage-6 Replacement)
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2B2_ResolveSingleR3Outlet4D`)

Combines:
1. `04A2B2B.p1bStep3_uniEng_lift_H2_old_with_stage5_extCollar` (lifts Stage 4/5/6 of one `r₃`-outlet
   into `H₂_old` with Stage-5 `extCollar`, self-transverse Stage-6 caps, and full `04A2B2A` coverage),
2. `04A2B2B.p1bStep3_uniEng_contract_pair_disjoint_pushOff` (contracts the pair `(chNeg, chPos)`
   from height `2 → 1` into mutually carrier-disjoint `(chNeg_h1, chPos_h1)` while pushing ALL
   Stage-6 caps `C₅⁻` of `H₂_old` off `chNeg_h1.carrier ∪ chPos_h1.carrier`),
3. `FPlus_06A2b.fplus_stage4_build_exactCaps` (re-balances Stage-5 outlets of `H₂_new` inside
   `U_bal := V_room \ (Z_avoid ∪ chNeg_h1.carrier ∪ chPos_h1.carrier ∪ K_r4_col)` and restores exact
   OAI Stage-5 outlet collar germs),
4. `l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets` (builds new balanced `(-)`-side Stage-6
   stages `(stage_new, W_new, Φ_new, D_st)` inside pairwise-disjoint private open rooms `V_priv`
   strictly avoiding `Z_avoid ∪ chNeg_h1.carrier ∪ chPos_h1.carrier ∪ Φ '' (r₄ ∪ ⋃ r₅)`!).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section ResolveSingleR3Outlet

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma u04A2B2_uncapped_support_eq (r : TowerStage .uncapped) :
    r.support = r.surface.image := by
  ext x; constructor
  · rintro (h | ⟨hEq, _⟩); exact h; cases hEq
  · exact Or.inl

/-- Bundled output of resolving a single `(-)`-side `r₃`-outlet inside `V_room`. -/
structure UniEngSingleR3OutletOut
    {K_obs : Set M}
    (r₄ : TowerStage .uncapped)
    (r₅ : r₄.Outlet → TowerStage .uncapped)
    (Φ : complexTwoSpace → M)
    (V_room Z_avoid : Set M)
    (U_priv : ∀ i₄, (r₅ i₄).Outlet → Set complexTwoSpace)
    {bNeg bPos : FramedDiskBoundary M K_obs}
    (chNeg : SmoothModelGrope4D bNeg 2) (chPos : SmoothModelGrope4D bPos 2) where
  chNeg_h1 : SmoothModelGrope4D bNeg 1
  chPos_h1 : SmoothModelGrope4D bPos 1
  hNeg_body : chNeg_h1.bodyCarrier = chNeg.stage.toThickened.thickening
  hPos_body : chPos_h1.bodyCarrier = chPos.stage.toThickened.thickening
  hNeg_open : chNeg_h1.openCapsCarrier ⊆
    (V_room \ (Z_avoid ∪ Φ '' (r₄.support ∪ ⋃ i₄, (r₅ i₄).support))) \ chPos.bodyCarrier
  hPos_open : chPos_h1.openCapsCarrier ⊆
    (V_room \ (Z_avoid ∪ Φ '' (r₄.support ∪ ⋃ i₄, (r₅ i₄).support))) \ chNeg_h1.carrier
  hNeg_car : chNeg_h1.carrier \ Set.range bNeg.map ⊆
    (V_room \ (Z_avoid ∪ Φ '' (r₄.support ∪ ⋃ i₄, (r₅ i₄).support))) \ chPos.bodyCarrier
  hPos_car : chPos_h1.carrier \ Set.range bPos.map ⊆
    (V_room \ (Z_avoid ∪ Φ '' (r₄.support ∪ ⋃ i₄, (r₅ i₄).support))) \ chNeg_h1.carrier
  hPair_disj : Disjoint chNeg_h1.carrier chPos_h1.carrier
  hNeg_cpt : IsCompact chNeg_h1.carrier
  hPos_cpt : IsCompact chPos_h1.carrier
  V_priv : (Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet) → Set M
  stage_new : (Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet) → TowerStage .partiallyCapped
  W_new : (Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet) → Set complexTwoSpace
  Φ_new : (Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet) → complexTwoSpace → M
  D_st : ∀ q : (Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet), (stage_new q).Outlet → ambientSelfMap
  hVpriv_open : ∀ q, IsOpen (V_priv q)
  hVpriv_sub : ∀ q, V_priv q ⊆
    V_room \ (Z_avoid ∪ chNeg_h1.carrier ∪ chPos_h1.carrier ∪ Φ '' (r₄.support ∪ ⋃ i₄, (r₅ i₄).support))
  hVpriv_pw : Pairwise (fun q₁ q₂ => Disjoint (V_priv q₁) (V_priv q₂))
  hWn_open : ∀ q, IsOpen (W_new q)
  hSn_sub_W : ∀ q, (stage_new q).support ⊆ W_new q
  hSn_int_U : ∀ q, (stage_new q).interiorSupport ⊆ U_priv q.1 q.2
  hΦn_cd : ∀ q, ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new q) (W_new q)
  hΦn_inj : ∀ q, InjOn (Φ_new q) (W_new q)
  hΦn_bij : ∀ q, ∀ y ∈ W_new q, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new q y) ∘ Φ_new q) y)
  hΦn_Vroom : ∀ q, Φ_new q '' W_new q ⊆ V_room
  hΦn_int_V : ∀ q, Φ_new q '' (stage_new q).interiorSupport ⊆ V_priv q
  hΦn_germ : ∀ q, Φ_new q =ᶠ[𝓝ˢ ((r₅ q.1).outletCircle q.2).support] Φ
  hSn_germ : ∀ q, SameBoundaryGerm (stage_new q).surface.attachingBoundary.chart ((r₅ q.1).outletCircle q.2).chart
  hDst_dif : ∀ q o, DiffeoOn (D_st q o) (zeroSlice closedUnitDisk)
  hDst_germ : ∀ q o, SameBoundaryGerm (D_st q o) ((stage_new q).outletCircle o).chart
  hDst_in_U : ∀ q o, D_st q o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv q.1 q.2
  hDst_avoid : ∀ q o, Disjoint (D_st q o '' zeroSlice (ball (0 : ℂ) 1)) (stage_new q).support
  hDst_pw : ∀ q, Pairwise fun o₁ o₂ =>
    Disjoint (D_st q o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st q o₂ '' zeroSlice (ball (0 : ℂ) 1))

set_option maxHeartbeats 2400000 in
/-- **Single-`r₃`-Outlet Resolution Engine (`p1bStep3_uniEng_resolve_single_r3_outlet`)**:
Simultaneously contracts `(chNeg, chPos)` (`2 → 1`) into mutually carrier-disjoint height-1
children `(chNeg_h1, chPos_h1)` AND constructs replacement balanced `(-)`-side Stage-6 stages
`(stage_new, W_new, Φ_new, D_st)` inside pairwise-disjoint private rooms `V_priv ⊆ V_room`
100% disjoint from `Z_avoid ∪ chNeg_h1.carrier ∪ chPos_h1.carrier ∪ Φ '' (r₄ ∪ ⋃ r₅)`! -/
theorem p1bStep3_uniEng_resolve_single_r3_outlet
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    (r₄ : TowerStage .uncapped) (h₄ : r₄.Outlet → Tower)
    (hne₄ : r₄.surface.sites.sites.Nonempty)
    (ha₄ : (Tower.attach r₄ h₄).Admissible)
    (r₅ : ∀ _ : r₄.Outlet, TowerStage .uncapped)
    (h₅ : ∀ i₄, (r₅ i₄).Outlet → Tower)
    (hne₅ : ∀ i₄, (r₅ i₄).surface.sites.sites.Nonempty)
    (heq₅ : ∀ i₄, h₄ i₄ = Tower.attach (r₅ i₄) (h₅ i₄))
    (r₆ : ∀ i₄, (r₅ i₄).Outlet → TowerStage .partiallyCapped)
    (h₆ : ∀ i₄ i₅, (r₆ i₄ i₅).Outlet → Tower)
    (heq₆ : ∀ i₄ i₅, h₅ i₄ i₅ = Tower.attach (r₆ i₄ i₅) (h₆ i₄ i₅))
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hW_obs : Disjoint (Φ '' W) K_obs)
    (hh₃_W : (Tower.attach r₄ h₄).support ⊆ W)
    (V_room : Set M) (hVroom_o : IsOpen V_room)
    (hVroom_obs : Disjoint V_room K_obs)
    (hVroom_h₃ : Φ '' (Tower.attach r₄ h₄).interiorSupport ⊆ V_room)
    (hVroom_cone : ∃ ε_c : ℝ, 0 < ε_c ∧ ∀ q : complexTwoSpace,
      1 - ε_c ≤ ‖q.1‖ → ‖q.1‖ < 1 → ‖q.2‖ ≤ 4 * (1 - ‖q.1‖) →
      Φ (r₄.surface.attachingBoundary.chart q) ∈ V_room)
    (Z_avoid : Set M) (hZavoid_cl : IsClosed Z_avoid)
    (hZavoid_disj_h₃ : Disjoint Z_avoid (Φ '' (Tower.attach r₄ h₄).support))
    {bNeg bPos : FramedDiskBoundary M K_obs}
    (chNeg : SmoothModelGrope4D bNeg 2) (chPos : SmoothModelGrope4D bPos 2)
    (hbNeg_Z : Set.range bNeg.map ⊆ Z_avoid)
    (hbPos_Z : Set.range bPos.map ⊆ Z_avoid)
    (hNeg_U : chNeg.carrier \ Set.range bNeg.map ⊆ V_room \ Z_avoid)
    (hPos_U : chPos.carrier \ Set.range bPos.map ⊆ V_room \ Z_avoid)
    (hBody_disj : Disjoint chNeg.bodyCarrier chPos.bodyCarrier)
    (hNegCaps_PosBody : Disjoint chNeg.openCapsCarrier chPos.bodyCarrier)
    (hPosCaps_NegBody : Disjoint chPos.openCapsCarrier chNeg.bodyCarrier)
    (hNeg_disj_r45 : Disjoint chNeg.carrier (Φ '' (r₄.support ∪ ⋃ i₄, (r₅ i₄).support)))
    (hPos_disj_r45 : Disjoint chPos.carrier (Φ '' (r₄.support ∪ ⋃ i₄, (r₅ i₄).support)))
    (hNegB_disj_h₃ : Disjoint chNeg.bodyCarrier (Φ '' (Tower.attach r₄ h₄).support))
    (hPosB_disj_h₃ : Disjoint chPos.bodyCarrier (Φ '' (Tower.attach r₄ h₄).support))
    (U_priv : ∀ i₄ (i₅ : (r₅ i₄).Outlet), Set complexTwoSpace)
    (hUpriv_o : ∀ i₄ i₅, IsOpen (U_priv i₄ i₅))
    (hUpriv_disj_r45 : ∀ i₄ i₅, Disjoint (U_priv i₄ i₅) (r₄.support ∪ ⋃ i₄', (r₅ i₄').support))
    (hUpriv_pw : Pairwise fun q₁ q₂ : (Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet) =>
      Disjoint (U_priv q₁.1 q₁.2) (U_priv q₂.1 q₂.2))
    (D_parent : ∀ i₄ (i₅ : (r₅ i₄).Outlet), ambientSelfMap)
    (hDpar_dif : ∀ i₄ i₅, DiffeoOn (D_parent i₄ i₅) (zeroSlice closedUnitDisk))
    (hDpar_germ : ∀ i₄ i₅, SameBoundaryGerm (D_parent i₄ i₅) ((r₅ i₄).outletCircle i₅).chart)
    (hDpar_in_Upriv : ∀ i₄ i₅, D_parent i₄ i₅ '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv i₄ i₅) :
    Nonempty (UniEngSingleR3OutletOut r₄ r₅ Φ V_room Z_avoid U_priv chNeg chPos) := by
  classical
  have hr₄_supp : r₄.support = r₄.surface.image := u04A2B2_uncapped_support_eq r₄
  have hr₅_supp : ∀ i₄, (r₅ i₄).support = (r₅ i₄).surface.image := fun i₄ => u04A2B2_uncapped_support_eq (r₅ i₄)
  have hr₄_sub_h₃ : r₄.support ⊆ (Tower.attach r₄ h₄).support := Tower.stage h₄
  have hr₅_sub_h₃ : ∀ i₄, (r₅ i₄).support ⊆ (Tower.attach r₄ h₄).support := fun i₄ =>
    (heq₅ i₄ ▸ Tower.stage (h₅ i₄)).trans (Tower.child_subset h₄ i₄)
  have hr45_sub_h₃ : r₄.support ∪ ⋃ i₄, (r₅ i₄).support ⊆ (Tower.attach r₄ h₄).support :=
    union_subset hr₄_sub_h₃ (iUnion_subset hr₅_sub_h₃)
  have hr₄_W : r₄.surface.image ⊆ W := (hr₄_supp ▸ hr₄_sub_h₃).trans hh₃_W
  have hr₅_W : ∀ i₄, (r₅ i₄).surface.image ⊆ W := fun i₄ => (hr₅_supp i₄ ▸ hr₅_sub_h₃ i₄).trans hh₃_W
  have hbdy5_sub : ∀ i₄, (r₅ i₄).surface.attachingBoundary.support ⊆ r₄.surface.image := fun i₄ => by
    have he := ha₄.entry i₄
    rw [heq₅ i₄] at he
    dsimp only [Tower.attachingBoundary] at he
    rw [he.framedCircle_image_eq]
    exact (r₄.surface.outgoingBoundary_subset_interior i₄.1).trans sdiff_subset
  have hNeg_cl : IsClosed chNeg.carrier :=
    ((SmoothModelGrope4D.isCompact_bodyCarrier chNeg).union (SmoothModelGrope4D.isCompact_capsCarrier chNeg)).isClosed
  have hPos_cl : IsClosed chPos.carrier :=
    ((SmoothModelGrope4D.isCompact_bodyCarrier chPos).union (SmoothModelGrope4D.isCompact_capsCarrier chPos)).isClosed
  have hNegB_cl : IsClosed chNeg.bodyCarrier := (SmoothModelGrope4D.isCompact_bodyCarrier chNeg).isClosed
  have hPosB_cl : IsClosed chPos.bodyCarrier := (SmoothModelGrope4D.isCompact_bodyCarrier chPos).isClosed
  -- Step 1: Lift `H₂_old` with Stage-5 `extCollar` avoiding `Z_car_avoid` / `Z_body_avoid`!
  let Z_car_avoid : Set M := Z_avoid ∪ chNeg.carrier ∪ chPos.carrier
  let Z_body_avoid : Set M := Z_avoid ∪ chNeg.bodyCarrier ∪ chPos.bodyCarrier
  have hZcar_cl : IsClosed Z_car_avoid := (hZavoid_cl.union hNeg_cl).union hPos_cl
  have hZbody_cl : IsClosed Z_body_avoid := (hZavoid_cl.union hNegB_cl).union hPosB_cl
  have hZbody_sub : Z_body_avoid ⊆ Z_car_avoid :=
    union_subset_union (union_subset_union Subset.rfl subset_union_left) subset_union_left
  have hZcar_disj_r45 : Disjoint Z_car_avoid (Φ '' (r₄.support ∪ ⋃ i₄, (r₅ i₄).support)) :=
    ((hZavoid_disj_h₃.mono_right (image_mono hr45_sub_h₃)).union_left hNeg_disj_r45).union_left hPos_disj_r45
  have hZbody_disj_h₃ : Disjoint Z_body_avoid (Φ '' (Tower.attach r₄ h₄).support) :=
    (hZavoid_disj_h₃.union_left hNegB_disj_h₃).union_left hPosB_disj_h₃
  obtain ⟨L⟩ := p1bStep3_uniEng_lift_H2_old_with_stage5_extCollar r₄ h₄ hne₄ ha₄ r₅ h₅ hne₅ heq₅
    r₆ h₆ heq₆ hWo hΦ_cd hΦ_bij hΦ_inj hW_obs hh₃_W V_room hVroom_o hVroom_obs hVroom_h₃ hVroom_cone
    Z_car_avoid hZcar_cl hZcar_disj_r45 Z_body_avoid hZbody_cl hZbody_sub hZbody_disj_h₃
    U_priv D_parent hDpar_dif hDpar_germ hDpar_in_Upriv
  -- Step 2: Contract `(chNeg, chPos)` (`2 → 1`) pushing ALL Stage-6 caps of `L.H₂` off `chNeg_h1 ∪ chPos_h1`!
  let SA := fun j : Fin L.H₂.stage.toThickened.genus => (L.H₂.childA j).stage
  let SB := fun j : Fin L.H₂.stage.toThickened.genus => (L.H₂.childB j).stage
  let LeafIdx := UniEngStage2OutletIdx SA SB
  let eL : Fin (Fintype.card LeafIdx) ≃ LeafIdx := (Fintype.equivFin LeafIdx).symm
  let Z_r45 : Set M := Φ '' (r₄.support ∪ ⋃ i₄, (r₅ i₄).support)
  have hZr45_cpt : IsCompact Z_r45 := by
    have : Finite r₄.Outlet := inferInstance
    have hK : IsCompact (r₄.support ∪ ⋃ i₄, (r₅ i₄).support) :=
      r₄.compact_support.union (isCompact_iUnion fun i₄ => (r₅ i₄).compact_support)
    exact hK.image_of_continuousOn (hΦ_cd.continuousOn.mono (hr45_sub_h₃.trans hh₃_W))
  let Z_pair : Set M := Z_avoid ∪ Z_r45 ∪ L.H₂.bodyCarrier
  have hZpair_cl : IsClosed Z_pair :=
    (hZavoid_cl.union hZr45_cpt.isClosed).union (SmoothModelGrope4D.isCompact_bodyCarrier L.H₂).isClosed
  have hNeg_Zpair : chNeg.carrier \ Set.range bNeg.map ⊆ V_room \ Z_pair := fun y ⟨hyC, hynb⟩ => by
    refine ⟨(hNeg_U ⟨hyC, hynb⟩).1, ?_⟩
    rintro ((hZ | h45) | hB)
    · exact (hNeg_U ⟨hyC, hynb⟩).2 hZ
    · exact Set.disjoint_left.mp hNeg_disj_r45 hyC h45
    · exact Set.disjoint_left.mp L.hBody_disj_Zcar hB (Or.inl (Or.inr hyC))
  have hPos_Zpair : chPos.carrier \ Set.range bPos.map ⊆ V_room \ Z_pair := fun y ⟨hyC, hynb⟩ => by
    refine ⟨(hPos_U ⟨hyC, hynb⟩).1, ?_⟩
    rintro ((hZ | h45) | hB)
    · exact (hPos_U ⟨hyC, hynb⟩).2 hZ
    · exact Set.disjoint_left.mp hPos_disj_r45 hyC h45
    · exact Set.disjoint_left.mp L.hBody_disj_Zcar hB (Or.inr hyC)
  let b_D : Fin (Fintype.card LeafIdx) → FramedDiskBoundary M K_obs :=
    fun t => uniEngStage2OutletBdy SA SB (eL t)
  let D_old : ∀ t : Fin (Fintype.card LeafIdx), SmoothCap4D (b_D t) :=
    fun t => uniEngH2LeafCap L.H₂ (eL t)
  obtain ⟨chNeg_h1, chPos_h1, D_pushed, _, hNeg_body, _, hPos_body,
      hNeg_open_raw, hPos_open_raw, hNeg_car_raw, hPos_car_raw, hPair_disj, hNeg_cpt, hPos_cpt,
      _, hDp_open, hDp_disj⟩ :=
    p1bStep3_uniEng_contract_pair_disjoint_pushOff orient chNeg chPos V_room hVroom_o hVroom_obs
      Z_pair hZpair_cl hNeg_Zpair hPos_Zpair hBody_disj hNegCaps_PosBody hPosCaps_NegBody
      (K_D := fun _ => K_obs) D_old (fun _ => hVroom_obs)
      (fun t => (uniEngH2LeafBdy_sub_bodyCarrier L.H₂ (eL t)).trans subset_union_right)
      (fun t => L.hCaps_self_tr (eL t))
      (fun t => (L.hCaps_disj_Zbody (eL t)).mono_right (subset_union_right.trans subset_union_left))
      (fun t => (L.hCaps_disj_Zbody (eL t)).mono_right subset_union_right)
  -- Reassemble `H₂_new` with pushed Stage-6 leaf caps avoiding `chNeg_h1.carrier ∪ chPos_h1.carrier`!
  let castLeaf : ∀ {q₁ q₂ : LeafIdx}, q₁ = q₂ →
      SmoothCap4D (uniEngStage2OutletBdy SA SB q₁) → SmoothCap4D (uniEngStage2OutletBdy SA SB q₂) :=
    fun hq C => hq ▸ C
  have hCast_open : ∀ {q₁ q₂ : LeafIdx} (hq : q₁ = q₂) (C : SmoothCap4D (uniEngStage2OutletBdy SA SB q₁)),
      (castLeaf hq C).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    intro q₁ q₂ hq C; subst hq; rfl
  have hCast_rng : ∀ {q₁ q₂ : LeafIdx} (hq : q₁ = q₂) (C : SmoothCap4D (uniEngStage2OutletBdy SA SB q₁)),
      Set.range (castLeaf hq C).disc.framing = Set.range C.disc.framing := by
    intro q₁ q₂ hq C; subst hq; rfl
  let D_new : ∀ q : LeafIdx, SmoothCap4D (uniEngStage2OutletBdy SA SB q) :=
    fun q => castLeaf (eL.apply_symm_apply q) (D_pushed (eL.symm q))
  have hDnew_open_sub : ∀ q : LeafIdx,
      (D_new q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((uniEngH2LeafCap L.H₂ q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          ((V_room \ Z_pair) \ (chNeg_h1.carrier ∪ chPos_h1.carrier)) := fun q => by
    rw [hCast_open]
    refine (hDp_open (eL.symm q)).trans (union_subset_union ?_ Subset.rfl)
    have hEq : eL (eL.symm q) = q := eL.apply_symm_apply q
    dsimp only [D_old]
    have hC : (uniEngH2LeafCap L.H₂ (eL (eL.symm q))).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        (uniEngH2LeafCap L.H₂ q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      generalize eL (eL.symm q) = q' at hEq ⊢; subst hEq; rfl
    rw [hC]
  have hDnew_disj_pair : ∀ q : LeafIdx,
      Disjoint (Set.range (D_new q).disc.framing) (chNeg_h1.carrier ∪ chPos_h1.carrier) := fun q => by
    rw [hCast_rng]; exact hDp_disj (eL.symm q)
  have hDnew_disj_H2body : ∀ q : LeafIdx,
      Disjoint ((D_new q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) L.H₂.bodyCarrier := fun q =>
    Disjoint.mono_left (hDnew_open_sub q) (Disjoint.union_left
      ((step1_grope_openCaps_disj_body L.H₂).mono_left (uniEngH2LeafCap_open_sub_openCaps L.H₂ q))
      (Set.disjoint_left.mpr fun _ hy hyB => hy.1.2 (Or.inr hyB)))
  let H₂_new : SmoothModelGrope4D L.b_H2 2 := uniEngH2ReplaceLeafCaps L.H₂ D_new hDnew_disj_H2body
  -- Step 3: Build open balancing room `U_bal := V_room \ (Z_avoid ∪ chNeg_h1.carrier ∪ chPos_h1.carrier ∪ K_r4_col)`!
  let K_r4_col : Set M :=
    Φ '' (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - L.ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))
  let U_bal : Set M := V_room \ (Z_avoid ∪ chNeg_h1.carrier ∪ chPos_h1.carrier ∪ K_r4_col)
  have hUbal_open : IsOpen U_bal :=
    hVroom_o.sdiff (((hZavoid_cl.union hNeg_cpt.isClosed).union hPos_cpt.isClosed).union L.hKr4_cpt.isClosed)
  have hUbal_obs : Disjoint U_bal K_obs := hVroom_obs.mono_left sdiff_subset
  have hUbal_disj_Kr4 : Disjoint U_bal K_r4_col :=
    Set.disjoint_left.mpr fun _ hy hK => hy.2 (Or.inr hK)
  have hH2body_disj_pair : Disjoint L.H₂.bodyCarrier (chNeg_h1.carrier ∪ chPos_h1.carrier) := by
    rw [Set.disjoint_left]; intro y hyB hyP
    rcases hyP with hN | hP
    · by_cases hb : y ∈ Set.range bNeg.map
      · exact Set.disjoint_left.mp L.hBody_disj_Zcar hyB (Or.inl (Or.inl (hbNeg_Z hb)))
      · exact (hNeg_car_raw ⟨hN, hb⟩).1.2 (Or.inr hyB)
    · by_cases hb : y ∈ Set.range bPos.map
      · exact Set.disjoint_left.mp L.hBody_disj_Zcar hyB (Or.inl (Or.inl (hbPos_Z hb)))
      · exact (hPos_car_raw ⟨hP, hb⟩).1.2 (Or.inr hyB)
  have hH2new_Ubal : H₂_new.carrier \ Set.range L.b_H2.map ⊆ U_bal := by
    rintro y ⟨hyB | hyC, hynb⟩
    · have hyB' : y ∈ L.H₂.bodyCarrier := hyB
      refine ⟨L.hBody_Vroom hyB', ?_⟩
      rintro (((hZ | hN) | hP) | hK)
      · exact Set.disjoint_left.mp L.hBody_disj_Zcar hyB' (Or.inl (Or.inl hZ))
      · exact Set.disjoint_left.mp hH2body_disj_pair hyB' (Or.inl hN)
      · exact Set.disjoint_left.mp hH2body_disj_pair hyB' (Or.inr hP)
      · exact Set.disjoint_left.mp L.hBody_disj_Kr4 ⟨hyB', hynb⟩ hK
    · have hsub : H₂_new.capsCarrier ⊆ H₂_new.openCapsCarrier ∪ H₂_new.bodyCarrier := by
        rintro z (hA | hB)
        · rcases mem_iUnion.mp hA with ⟨j, hL | hR⟩
          · rcases mem_iUnion.mp hL with ⟨l, p, rfl⟩
            by_cases hp : ‖(p.1 : Euc2)‖ < 1
            · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
            · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
              let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
              exact Or.inr (uniEngH2LeafBdy_sub_bodyCarrier L.H₂ (Sum.inl ⟨j, Sum.inl l⟩)
                ⟨pa, ((D_new (Sum.inl ⟨j, Sum.inl l⟩)).disc.agrees_boundary pa).symm⟩)
          · rcases mem_iUnion.mp hR with ⟨l, p, rfl⟩
            by_cases hp : ‖(p.1 : Euc2)‖ < 1
            · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
            · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
              let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
              exact Or.inr (uniEngH2LeafBdy_sub_bodyCarrier L.H₂ (Sum.inl ⟨j, Sum.inr l⟩)
                ⟨pa, ((D_new (Sum.inl ⟨j, Sum.inr l⟩)).disc.agrees_boundary pa).symm⟩)
        · rcases mem_iUnion.mp hB with ⟨j, hL | hR⟩
          · rcases mem_iUnion.mp hL with ⟨l, p, rfl⟩
            by_cases hp : ‖(p.1 : Euc2)‖ < 1
            · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
            · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
              let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
              exact Or.inr (uniEngH2LeafBdy_sub_bodyCarrier L.H₂ (Sum.inr ⟨j, Sum.inl l⟩)
                ⟨pa, ((D_new (Sum.inr ⟨j, Sum.inl l⟩)).disc.agrees_boundary pa).symm⟩)
          · rcases mem_iUnion.mp hR with ⟨l, p, rfl⟩
            by_cases hp : ‖(p.1 : Euc2)‖ < 1
            · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, p, mem_ball_zero_iff.mpr hp, rfl⟩)⟩))
            · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
              let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
              exact Or.inr (uniEngH2LeafBdy_sub_bodyCarrier L.H₂ (Sum.inr ⟨j, Sum.inr l⟩)
                ⟨pa, ((D_new (Sum.inr ⟨j, Sum.inr l⟩)).disc.agrees_boundary pa).symm⟩)
      rcases hsub hyC with hyO | hyB
      · rw [uniEngH2ReplaceLeafCaps_openCapsCarrier] at hyO
        rcases mem_iUnion.mp hyO with ⟨q, hq⟩
        have hnotP : y ∉ chNeg_h1.carrier ∪ chPos_h1.carrier :=
          Set.disjoint_left.mp (hDnew_disj_pair q) (image_subset_range _ _ hq)
        rcases hDnew_open_sub q hq with hOld | hNew
        · refine ⟨L.hCaps_Vroom (uniEngH2LeafCap_open_sub_openCaps L.H₂ q hOld), ?_⟩
          rintro (((hZ | hN) | hP) | hK)
          · exact Set.disjoint_left.mp (L.hCaps_disj_Zbody q) (image_subset_range _ _ hOld) (Or.inl (Or.inl hZ))
          · exact hnotP (Or.inl hN)
          · exact hnotP (Or.inr hP)
          · exact Set.disjoint_left.mp L.hCaps_disj_r4 (uniEngH2LeafCap_open_sub_openCaps L.H₂ q hOld)
              (image_mono L.hKr4_sub hK)
        · refine ⟨hNew.1.1, ?_⟩
          rintro (((hZ | hN) | hP) | hK)
          · exact hNew.1.2 (Or.inl (Or.inl hZ))
          · exact hNew.2 (Or.inl hN)
          · exact hNew.2 (Or.inr hP)
          · exact hNew.1.2 (Or.inl (Or.inr (image_mono (L.hKr4_sub.trans subset_union_left) hK)))
      · have hyB' : y ∈ L.H₂.bodyCarrier := hyB
        refine ⟨L.hBody_Vroom hyB', ?_⟩
        rintro (((hZ | hN) | hP) | hK)
        · exact Set.disjoint_left.mp L.hBody_disj_Zcar hyB' (Or.inl (Or.inl hZ))
        · exact Set.disjoint_left.mp hH2body_disj_pair hyB' (Or.inl hN)
        · exact Set.disjoint_left.mp hH2body_disj_pair hyB' (Or.inr hP)
        · exact Set.disjoint_left.mp L.hBody_disj_Kr4 ⟨hyB', hynb⟩ hK
  -- Step 4: Build pairwise-disjoint Stage-4 child boxes `U_c4 i₄ ⊆ W \ r₄.surface.image`!
  let Ann5 (i₄ : r₄.Outlet) (i₅ : (r₅ i₄).Outlet) : Set complexTwoSpace :=
    ((r₅ i₄).outletCircle i₅).chart '' (closedUnitAnnulus (1 - 2 * (L.ρ_base4 / 64)) ×ˢ ({(0 : ℂ)} : Set ℂ))
  let Ann5Open (i₄ : r₄.Outlet) (i₅ : (r₅ i₄).Outlet) : Set complexTwoSpace :=
    ((r₅ i₄).outletCircle i₅).chart '' ({z : ℂ | 1 - 2 * (L.ρ_base4 / 64) ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hAnn5_split : ∀ i₄ i₅, Ann5 i₄ i₅ ⊆ Ann5Open i₄ i₅ ∪ ((r₅ i₄).outletCircle i₅).support := by
    rintro i₄ i₅ _ ⟨⟨z, w0⟩, ⟨⟨hlo, hhi⟩, hw0⟩, rfl⟩
    rw [mem_singleton_iff] at hw0; subst hw0
    rcases lt_or_eq_of_le hhi with hlt | heq
    · exact Or.inl ⟨(z, 0), ⟨⟨hlo, hlt⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨(z, 0), attachingCircle_iff.mpr ⟨heq, rfl⟩, rfl⟩
  have hAnn5_cpt : ∀ i₄ i₅, IsCompact (Ann5 i₄ i₅) := fun i₄ i₅ => by
    have hK : IsCompact (closedUnitAnnulus (1 - 2 * (L.ρ_base4 / 64)) ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
      ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        (fun _ h => mem_closedBall_zero_iff.mpr h.2)).prod isCompact_singleton
    exact hK.image_of_continuousOn (L.hAnn_dif i₄ i₅).cont
  have hOut5_sub_int : ∀ i₄ i₅, ((r₅ i₄).outletCircle i₅).support ⊆
      (r₅ i₄).surface.image \ (r₅ i₄).surface.attachingBoundary.support := fun i₄ i₅ =>
    (r₅ i₄).surface.outgoingBoundary_subset_interior i₅.1
  let S_box (i₄ : r₄.Outlet) : Set complexTwoSpace :=
    ((r₅ i₄).surface.image \ (r₅ i₄).surface.attachingBoundary.support) ∪ ⋃ i₅, Ann5 i₄ i₅
  have hSbox_cl_sub : ∀ i₄, closure (S_box i₄) ⊆ (r₅ i₄).surface.image ∪ ⋃ i₅, Ann5 i₄ i₅ := fun i₄ => by
    have : Finite (r₅ i₄).Outlet := inferInstance
    refine closure_minimal (union_subset (sdiff_subset.trans subset_union_left) subset_union_right) ?_
    exact (hr₅_supp i₄ ▸ (r₅ i₄).compact_support).isClosed.union (isClosed_iUnion_of_finite fun i₅ => (hAnn5_cpt i₄ i₅).isClosed)
  have hSbox_disj_B : ∀ i₄, Disjoint (S_box i₄) (r₄.surface.image ∪ Wᶜ) := fun i₄ => by
    refine Disjoint.union_left ?_ (disjoint_iUnion_left.mpr fun i₅ => ?_)
    · refine Disjoint.union_right ?_ (disjoint_compl_right_iff_subset.mpr (sdiff_subset.trans (hr₅_W i₄)))
      rw [Set.disjoint_left]; intro x ⟨hx5, hxnb⟩ hx4
      have hct : x ∈ (h₄ i₄).attachingBoundary.support := ha₄.contact i₄ ▸ ⟨hr₄_supp.symm ▸ hx4, hr₅_sub_h₃ i₄ |> fun _ => by
        rw [heq₅ i₄]; exact Tower.stage _ (hr₅_supp i₄ ▸ hx5)⟩
      rw [heq₅ i₄] at hct
      exact hxnb hct
    · refine Disjoint.union_right ?_ (disjoint_compl_right_iff_subset.mpr (L.hAnn_W i₄ i₅))
      refine Disjoint.mono_left (hAnn5_split i₄ i₅) (Disjoint.union_left ?_ ?_)
      · exact (hUpriv_disj_r45 i₄ i₅).mono (L.hAnn_Upriv i₄ i₅) ((hr₄_supp ▸ subset_union_left))
      · rw [Set.disjoint_left]; intro x hxO hx4
        have hmem := hOut5_sub_int i₄ i₅ hxO
        have hct : x ∈ (h₄ i₄).attachingBoundary.support := ha₄.contact i₄ ▸ ⟨hr₄_supp.symm ▸ hx4, by
          rw [heq₅ i₄]; exact Tower.stage _ (hr₅_supp i₄ ▸ hmem.1)⟩
        rw [heq₅ i₄] at hct; exact hmem.2 hct
  have hSbox_cl_pw : ∀ i₄ i₄' : r₄.Outlet, i₄ ≠ i₄' → Disjoint (closure (S_box i₄)) (S_box i₄') := by
    intro i₄ i₄' hne
    refine Disjoint.mono_left (hSbox_cl_sub i₄) ?_
    have hr5_disj_int : Disjoint (r₅ i₄).surface.image ((r₅ i₄').surface.image \ (r₅ i₄').surface.attachingBoundary.support) := by
      rw [Set.disjoint_left]; intro x hx1 ⟨hx2, hxnb⟩
      have hx2_int : x ∈ (h₄ i₄').interiorSupport :=
        ⟨by rw [heq₅ i₄']; exact Tower.stage _ (hr₅_supp i₄' ▸ hx2), by rw [heq₅ i₄']; exact hxnb⟩
      have hx1_supp : x ∈ (h₄ i₄).support := by
        rw [heq₅ i₄]; exact Tower.stage _ (hr₅_supp i₄ ▸ hx1)
      exact Set.disjoint_left.mp (ha₄.sibling_interior_disjoint hne.symm) hx2_int hx1_supp
    have hr5_disj_ann : ∀ i₅', Disjoint (r₅ i₄).surface.image (Ann5 i₄' i₅') := fun i₅' =>
      Disjoint.mono_right (hAnn5_split i₄' i₅') (Disjoint.union_right
        ((hUpriv_disj_r45 i₄' i₅').symm.mono ((hr₅_supp i₄ ▸ subset_iUnion (fun k => (r₅ k).support) i₄).trans subset_union_right)
          (L.hAnn_Upriv i₄' i₅'))
        (hr5_disj_int.mono_right (hOut5_sub_int i₄' i₅')))
    have hann_disj_int : ∀ i₅, Disjoint (Ann5 i₄ i₅) ((r₅ i₄').surface.image \ (r₅ i₄').surface.attachingBoundary.support) := fun i₅ =>
      Disjoint.mono_left (hAnn5_split i₄ i₅) (Disjoint.union_left
        ((hUpriv_disj_r45 i₄ i₅).mono (L.hAnn_Upriv i₄ i₅)
          ((sdiff_subset.trans (hr₅_supp i₄' ▸ subset_iUnion (fun k => (r₅ k).support) i₄')).trans subset_union_right))
        (hr5_disj_int.mono_left ((hOut5_sub_int i₄ i₅).trans sdiff_subset)))
    have hann_disj_ann : ∀ i₅ i₅', Disjoint (Ann5 i₄ i₅) (Ann5 i₄' i₅') := fun i₅ i₅' =>
      Disjoint.mono (hAnn5_split i₄ i₅) (hAnn5_split i₄' i₅') (Disjoint.union_left
        (Disjoint.union_right
          ((hUpriv_pw (show (⟨i₄, i₅⟩ : Σ k, (r₅ k).Outlet) ≠ ⟨i₄', i₅'⟩ from fun h => hne (congrArg Sigma.fst h))).mono
            (L.hAnn_Upriv i₄ i₅) (L.hAnn_Upriv i₄' i₅'))
          ((hUpriv_disj_r45 i₄ i₅).mono (L.hAnn_Upriv i₄ i₅)
            ((((hOut5_sub_int i₄' i₅').trans sdiff_subset).trans (hr₅_supp i₄' ▸ subset_iUnion (fun k => (r₅ k).support) i₄')).trans subset_union_right)))
        (Disjoint.union_right
          ((hUpriv_disj_r45 i₄' i₅').symm.mono
            ((((hOut5_sub_int i₄ i₅).trans sdiff_subset).trans (hr₅_supp i₄ ▸ subset_iUnion (fun k => (r₅ k).support) i₄)).trans subset_union_right)
            (L.hAnn_Upriv i₄' i₅'))
          (hr5_disj_int.mono ((hOut5_sub_int i₄ i₅).trans sdiff_subset) (hOut5_sub_int i₄' i₅'))))
    exact Disjoint.union_left
      (Disjoint.union_right hr5_disj_int (disjoint_iUnion_right.mpr hr5_disj_ann))
      (disjoint_iUnion_left.mpr fun i₅ => Disjoint.union_right (hann_disj_int i₅) (disjoint_iUnion_right.mpr (hann_disj_ann i₅)))
  obtain ⟨U_c4, hUc4_o, hSbox_Uc4, hUc4_B, hUc4_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 ((hr₄_supp ▸ r₄.compact_support).isClosed.union hWo.isClosed_compl)
      S_box hSbox_disj_B hSbox_cl_pw
  -- Step 5: Invoke compiled `FPlus_06A2b.fplus_stage4_build_exactCaps` on `H₂_new` inside `U_bal`!
  let e₅A' : ∀ j : Fin H₂_new.stage.toThickened.genus,
      Fin (H₂_new.childA j).stage.toThickened.genus ≃ (r₅ ⟨(L.e₄ j, .first), Or.inl rfl⟩).surface.sites.sites :=
    fun j => (L.e₅A j).trans (Equiv.cast (by rw [L.hout4_inl j]))
  let e₅B' : ∀ j : Fin H₂_new.stage.toThickened.genus,
      Fin (H₂_new.childB j).stage.toThickened.genus ≃ (r₅ ⟨(L.e₄ j, .second), Or.inl rfl⟩).surface.sites.sites :=
    fun j => (L.e₅B j).trans (Equiv.cast (by rw [L.hout4_inr j]))
  have hcast_tor : ∀ {n : ℕ} {o₁ o₂ : r₄.Outlet} (ho : o₁ = o₂) (e : Fin n ≃ (r₅ o₁).surface.sites.sites)
      (l : Fin n) (w : twoTorus × ℂ),
      (r₅ o₁).surface.chart (Prod.map ((r₅ o₁).surface.sites.torusInclusion (e l).1) id w) =
      (r₅ o₂).surface.chart (Prod.map ((r₅ o₂).surface.sites.torusInclusion
        ((e.trans (Equiv.cast (α := (r₅ o₁).surface.sites.sites) (β := (r₅ o₂).surface.sites.sites) (by rw [ho]))) l).1) id w) := by
    rintro n o₁ _ rfl e l w; rfl
  have hTorA' : ∀ j (l : Fin (H₂_new.childA j).stage.toThickened.genus) (z : Euc4),
      (H₂_new.childA j).stage.torusMap l z =
        Φ ((r₅ ⟨(L.e₄ j, .first), Or.inl rfl⟩).surface.chart
          (Prod.map ((r₅ ⟨(L.e₄ j, .first), Or.inl rfl⟩).surface.sites.torusInclusion (e₅A' j l).1) id
            (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (L.ρ_base4 / 64)) (L.ρ_base4 / 64) 1 z))) := fun j l z => by
    change (L.H₂.childA j).stage.torusMap l z = _
    rw [L.hS5A_torEq j l z]
    exact congrArg Φ (hcast_tor (L.hout4_inl j) (L.e₅A j) l _)
  have hTorB' : ∀ j (l : Fin (H₂_new.childB j).stage.toThickened.genus) (z : Euc4),
      (H₂_new.childB j).stage.torusMap l z =
        Φ ((r₅ ⟨(L.e₄ j, .second), Or.inl rfl⟩).surface.chart
          (Prod.map ((r₅ ⟨(L.e₄ j, .second), Or.inl rfl⟩).surface.sites.torusInclusion (e₅B' j l).1) id
            (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (L.ρ_base4 / 64)) (L.ρ_base4 / 64) (-1) z))) := fun j l z => by
    change (L.H₂.childB j).stage.torusMap l z = _
    rw [L.hS5B_torEq j l z]
    exact congrArg Φ (hcast_tor (L.hout4_inr j) (L.e₅B j) l _)
  have hCov5A' : ∀ j, Φ '' (r₅ ⟨(L.e₄ j, .first), Or.inl rfl⟩).surface.image ⊆
      (H₂_new.childA j).stage.toThickened.coreSurface ∪ H₂_new.stage.toThickened.thickening := fun j => by
    have h := L.hR5A_cov j; rw [L.hout4_inl j, hr₅_supp] at h; exact h
  have hCov5B' : ∀ j, Φ '' (r₅ ⟨(L.e₄ j, .second), Or.inl rfl⟩).surface.image ⊆
      (H₂_new.childB j).stage.toThickened.coreSurface ∪ H₂_new.stage.toThickened.thickening := fun j => by
    have h := L.hR5B_cov j; rw [L.hout4_inr j, hr₅_supp] at h; exact h
  obtain ⟨V_priv, b_ex, C_ex, hVpriv_open, hVpriv_sub_raw, hVpriv_pw,
      hCex_col, hCex_bij, hCex_dp, hCex_tr, hCex_nt, hCex_bal, hCex_int, hCex_rng⟩ :=
    fplus_stage4_build_exactCaps orient r₄ r₅ hWo hΦ_cd hΦ_bij hΦ_inj hW_obs hr₄_W hr₅_W hbdy5_sub
      L.hρ4_pos L.hρ4_pi H₂_new L.e₄ e₅A' e₅B' U_c4
      (fun i₄ => ⟨hUc4_o i₄, disjoint_compl_right_iff_subset.mp ((hUc4_B i₄).mono_right subset_union_right),
        (hUc4_B i₄).mono_right subset_union_left, subset_union_left.trans (hSbox_Uc4 i₄)⟩)
      hUc4_pw L.hA_bds L.hB_bds L.hGA_col L.hSB_col hTorA' hTorB'
      (hr₄_supp ▸ L.hR4_cov) hCov5A' hCov5B'
      (fun i₄ i₅ => ⟨L.hAnn_dif i₄ i₅, ((subset_iUnion (Ann5 i₄) i₅).trans subset_union_right).trans (hSbox_Uc4 i₄)⟩)
      (fun i₄ i₅ z hlo hlt hmem =>
        Set.disjoint_left.mp (hUpriv_disj_r45 i₄ i₅) (L.hAnn_Upriv i₄ i₅ ⟨(z, 0), ⟨⟨hlo, hlt⟩, rfl⟩, rfl⟩)
          (Or.inr (mem_iUnion.mpr ⟨i₄, hmem⟩)))
      (fun i₄ i₅ i₅' hne =>
        (hUpriv_pw (show (⟨i₄, i₅⟩ : Σ k, (r₅ k).Outlet) ≠ ⟨i₄, i₅'⟩ from fun h => hne (eq_of_heq (Sigma.mk.inj h).2))).mono
          (L.hAnn_Upriv i₄ i₅) (L.hAnn_Upriv i₄ i₅'))
      U_bal hUbal_open hUbal_obs hUbal_disj_Kr4 hH2new_Ubal
  -- Step 6: Invoke `l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets` for every Stage-5 outlet `q`!
  have hStage_ex : ∀ q : (Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet),
      ∃ (stage : TowerStage .partiallyCapped) (W_n : Set complexTwoSpace) (Φ_n : complexTwoSpace → M)
        (D_s : stage.Outlet → ambientSelfMap),
        IsOpen W_n ∧ stage.support ⊆ W_n ∧ stage.interiorSupport ⊆ U_priv q.1 q.2 ∧
        ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_n W_n ∧
        InjOn Φ_n W_n ∧
        (∀ y ∈ W_n, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_n y) ∘ Φ_n) y)) ∧
        Φ_n '' W_n ⊆ V_room ∧
        Φ_n '' stage.interiorSupport ⊆ V_priv q ∧
        Φ_n =ᶠ[𝓝ˢ ((r₅ q.1).outletCircle q.2).support] Φ ∧
        SameBoundaryGerm stage.surface.attachingBoundary.chart ((r₅ q.1).outletCircle q.2).chart ∧
        (∀ o, DiffeoOn (D_s o) (zeroSlice closedUnitDisk)) ∧
        (∀ o, SameBoundaryGerm (D_s o) (stage.outletCircle o).chart) ∧
        (∀ o, D_s o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv q.1 q.2) ∧
        (∀ o, Disjoint (D_s o '' zeroSlice (ball (0 : ℂ) 1)) stage.support) ∧
        Pairwise fun o₁ o₂ => Disjoint (D_s o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_s o₂ '' zeroSlice (ball (0 : ℂ) 1)) := fun q => by
    obtain ⟨stage, W_n, Φ_n, D_s, hWn_o, hSn_W, _, hSn_U, _, hΦ_cd', hΦ_inj', hΦ_bij', _, hΦ_Ubal, hΦ_V,
        hΦ_germ, hSn_germ, _, _, hD_dif, hD_germ, hD_U, hD_av, hD_pw⟩ :=
      l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets orient (C_ex q)
        (hCex_bij q) (hCex_dp q) (hCex_tr q) (hCex_nt q) (hCex_bal q)
        hUbal_open (hCex_rng q) (hVpriv_open q) (hCex_int q)
        ((r₅ q.1).outletCircle q.2) Φ (hCex_col q)
        (D_parent q.1 q.2) (hDpar_dif q.1 q.2) (hDpar_germ q.1 q.2)
        zero_lt_one zero_lt_one (hUpriv_o q.1 q.2) (hDpar_in_Upriv q.1 q.2)
    exact ⟨stage, W_n, Φ_n, D_s, hWn_o, hSn_W, hSn_U, hΦ_cd', hΦ_inj', hΦ_bij',
      hΦ_Ubal.trans sdiff_subset, hΦ_V, hΦ_germ, hSn_germ, hD_dif, hD_germ, hD_U, hD_av, hD_pw⟩
  choose stage_new W_new Φ_new D_st hWn_open hSn_sub_W hSn_int_U hΦn_cd hΦn_inj hΦn_bij
    hΦn_Vroom hΦn_int_V hΦn_germ hSn_germ hDst_dif hDst_germ hDst_in_U hDst_avoid hDst_pw using hStage_ex
  have hPair_sub : V_room \ Z_pair ⊆ V_room \ (Z_avoid ∪ Z_r45) :=
    sdiff_subset_sdiff_right subset_union_left
  refine ⟨{
    chNeg_h1 := chNeg_h1
    chPos_h1 := chPos_h1
    hNeg_body := hNeg_body
    hPos_body := hPos_body
    hNeg_open := hNeg_open_raw.trans (sdiff_subset_sdiff hPair_sub subset_union_right)
    hPos_open := hPos_open_raw.trans (sdiff_subset_sdiff hPair_sub subset_union_right)
    hNeg_car := hNeg_car_raw.trans (sdiff_subset_sdiff_left hPair_sub)
    hPos_car := hPos_car_raw.trans (sdiff_subset_sdiff_left hPair_sub)
    hPair_disj := hPair_disj
    hNeg_cpt := hNeg_cpt
    hPos_cpt := hPos_cpt
    V_priv := V_priv
    stage_new := stage_new
    W_new := W_new
    Φ_new := Φ_new
    D_st := D_st
    hVpriv_open := hVpriv_open
    hVpriv_sub := fun q y hy => by
      have h1 := hVpriv_sub_raw q hy
      refine ⟨h1.1.1, ?_⟩
      rintro (((hZ | hN) | hP) | h45)
      · exact h1.1.2 (Or.inl (Or.inl (Or.inl hZ)))
      · exact h1.1.2 (Or.inl (Or.inl (Or.inr hN)))
      · exact h1.1.2 (Or.inl (Or.inr hP))
      · exact h1.2 (by simpa [hr₄_supp, hr₅_supp] using h45)
    hVpriv_pw := hVpriv_pw
    hWn_open := hWn_open
    hSn_sub_W := hSn_sub_W
    hSn_int_U := hSn_int_U
    hΦn_cd := hΦn_cd
    hΦn_inj := hΦn_inj
    hΦn_bij := hΦn_bij
    hΦn_Vroom := hΦn_Vroom
    hΦn_int_V := hΦn_int_V
    hΦn_germ := hΦn_germ
    hSn_germ := hSn_germ
    hDst_dif := hDst_dif
    hDst_germ := hDst_germ
    hDst_in_U := hDst_in_U
    hDst_avoid := hDst_avoid
    hDst_pw := hDst_pw }⟩

end ResolveSingleR3Outlet

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_resolve_single_r3_outlet
