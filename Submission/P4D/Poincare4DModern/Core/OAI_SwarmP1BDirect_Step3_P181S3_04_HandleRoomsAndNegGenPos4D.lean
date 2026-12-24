import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_01_BudgetAndSetup4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_02_TopDownAssembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2A_ShrinkBdyNormal4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Step 3 Piece 1 (`P1_HandleRoomsAndNegGenPos`)
(`OAI_SwarmP1BDirect_Step3_P181S3_04_HandleRoomsAndNegGenPos4D`)

Closes `P1BStep3P181S3_P1_HandleRoomsAndNegGenPos` unconditionally (`k = 2 → 1`):
1. Calls compiled `p1bStep3_uniDual_half2_dualRooms P2` to obtain globally pairwise-disjoint
   open dual-core rooms `DR.U_dual s ⊇ K_core s`.
2. Shrinks the outer boundary normal fiber of every `(+)`-side height-2 grope `P2.G7_pos₂ k t`
   into `DR.U_dual (plusTerm_to_minusStage3 P2 k t)` via compiled
   `p1bStep3_uniDual_03C2A_grope2_shrinkBdyNormal`, yielding `G_pos_sh`.
3. Forms compact, globally pairwise-disjoint, locally finite grouped cores
   `K_grp s := K_core s ∪ ⋃_{s(k,t)=s} (G_pos_sh k t).grope.carrier`, thickens them to
   compact-closure pairwise-disjoint open rooms `Ω_pkg s ⊆ mixedRoom s.1 3 10` avoiding
   `OG.obstacleWExt`, foreign `baseCarrier`, and ALL `P2.G7_neg` cores.
4. Sets closed `Z_pos := ⋃ s, closure (Ω_pkg s)` and invokes compiled
   `p1bStep3_p181s3_neg_global_genPos P2` to obtain globally mutually transverse, finite-DP,
   triple-free balanced `(-)`-side caps `G0` inside `mixedRoom k 12 40` disjoint from ALL `Ω_pkg s`.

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

section P181S3Piece1

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma p1bStep3_p181s3_dualCore_cpt_and_base
    (P2 : P1BStep3Prop181Step2Data D H5)
    (s : P1BStep3UniDualMinusStage3Idx P2) :
    IsCompact (p1bStep3_uniDual_dualCoreCompact P2 s) ∧
    p1bStep3_uniDual_dualCoreCompact P2 s ⊆ (P2.T6₂ s.1).baseCarrier := by
  let T6 := P2.T6₂ s.1
  let dec := P2.dec₂ s.1
  let i₁ := s.2.1
  let i₂ := s.2.2.1
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let P_tor : Set complexTwoSpace :=
    r₂.surface.chart '' ((r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hh1_sub : (dec.h₁ i₁).support ⊆ T6.tower.support :=
    congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
  have hh2_sub : ∀ o : r₂.Outlet, (dec.h₂ i₁ o).support ⊆ T6.tower.support := fun o =>
    (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ o).trans hh1_sub
  have hr2_sub : r₂.surface.image ⊆ T6.tower.support :=
    (r₂.body.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.stage _)).trans hh1_sub
  have hr3_sub : r₃.surface.image ⊆ T6.tower.support :=
    (r₃.body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)).trans (hh2_sub i₂)
  have hPtor_sub_r2 : P_tor ⊆ r₂.surface.image := by
    rintro _ ⟨⟨u, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨r₂.surface.sites.torusInclusion i₂.1.1.1 t,
      r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht, rfl⟩
  have hpre_sub_T : r₃.surface.image ∪ (dec.h₂ i₁ i₂d).support ∪ P_tor ⊆ T6.tower.support :=
    union_subset (union_subset hr3_sub (hh2_sub i₂d)) (hPtor_sub_r2.trans hr2_sub)
  have hPtor_cpt : IsCompact P_tor := by
    have hPtor_eq : P_tor = r₂.surface.parametrization '' (r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) := by
      ext y; constructor
      · rintro ⟨⟨u, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨(_, 0), ⟨⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    rw [hPtor_eq]
    have ht1 : IsCompact (r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) :=
      isCompact_puncturedTorus.image_of_continuousOn
        ((r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).cont.mono puncturedTorus_subset_chart)
    exact ht1.image_of_continuousOn (r₂.surface.embeddingOn_parametrization.cont.mono
      (by rintro _ ⟨t, ht, rfl⟩; exact r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht))
  have hpre_cpt : IsCompact (r₃.surface.image ∪ (dec.h₂ i₁ i₂d).support ∪ P_tor) :=
    (r₃.surface.isCompact_image.union (dec.h₂ i₁ i₂d).compact_support).union hPtor_cpt
  refine ⟨hpre_cpt.image_of_continuousOn
      (T6.smooth.continuousOn.mono (hpre_sub_T.trans (subset_union_left.trans T6.base_sub))),
    (image_mono (hpre_sub_T.trans subset_union_left)).trans subset_union_left⟩

private lemma p1bStep3_p181s3_plusTerm_bdy_sub_dualCore
    (P2 : P1BStep3Prop181Step2Data D H5)
    (k : OG.κ) (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}) :
    (P2.T6₂ k).Φ '' ((P2.T6₂ k).tower.terminalBoundary t.1).support ⊆
      p1bStep3_uniDual_dualCoreCompact P2 (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) := by
  let T6 := P2.T6₂ k
  let dec := P2.dec₂ k
  let σ := dec.terminalToSigma t.1
  let i₁ := σ.1.1; let i₂d := σ.1.2.1; let i₃ := σ.1.2.2.1
  let i₄ := σ.1.2.2.2.1; let i₅ := σ.1.2.2.2.2; let o := σ.2
  let r₆ := dec.r₆ i₁ i₂d i₃ i₄ i₅
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d i₃) (dec.h₄ i₁ i₂d i₃)).Admissible := dec.eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂d i₃ i₄) (dec.h₅ i₁ i₂d i₃ i₄)).Admissible := dec.eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (dec.h₆ i₁ i₂d i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hgerm : SameBoundaryGerm (T6.tower.terminalBoundary t.1).chart (r₆.outletCircle o).chart := by
    have ht_eq : t.1 = dec.terminalToSigma.symm σ := (dec.terminalToSigma.symm_apply_apply t.1).symm
    rw [ht_eq, dec.terminalBoundary_symm σ.1 o]; exact ha₆.entry o
  have hg_sub_h2 : (T6.tower.terminalBoundary t.1).support ⊆ (dec.h₂ i₁ i₂d).support := by
    rw [hgerm.framedCircle_image_eq]
    have h1 : (r₆.outletCircle o).support ⊆ r₆.support := (r₆.tips o).trans r₆.nostrict
    have h2 : r₆.support ⊆ (dec.h₅ i₁ i₂d i₃ i₄ i₅).support := congrArg Tower.support (dec.eq₆ i₁ i₂d i₃ i₄ i₅) ▸ Tower.stage _
    have h3 : (dec.h₅ i₁ i₂d i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂d i₃ i₄).support :=
      congrArg Tower.support (dec.eq₅ i₁ i₂d i₃ i₄) ▸ Tower.child_subset _ i₅
    have h4 : (dec.h₄ i₁ i₂d i₃ i₄).support ⊆ (dec.h₃ i₁ i₂d i₃).support :=
      congrArg Tower.support (dec.eq₄ i₁ i₂d i₃) ▸ Tower.child_subset _ i₄
    have h5 : (dec.h₃ i₁ i₂d i₃).support ⊆ (dec.h₂ i₁ i₂d).support :=
      congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset _ i₃
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  refine image_mono ?_
  have hinv : p1bStep3_dualStage2Outlet dec (p1bStep3_dualStage2Outlet dec i₂d) = i₂d :=
    p1bStep3_uniDual_dualStage2Outlet_invol dec i₂d
  change (T6.tower.terminalBoundary t.1).support ⊆
    _ ∪ (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec (p1bStep3_dualStage2Outlet dec i₂d))).support ∪ _
  rw [hinv]
  exact hg_sub_h2.trans (subset_union_right.trans subset_union_left)

set_option maxHeartbeats 1600000 in
/-- **Unconditional Closure of Piece 1 (`P1BStep3P181S3_P1_HandleRoomsAndNegGenPos`)**: -/
theorem p1bStep3_p181s3_P1_handleRoomsAndNegGenPos_uncond :
    P1BStep3P181S3_P1_HandleRoomsAndNegGenPos := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P2
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let SIdx := P1BStep3UniDualMinusStage3Idx P2
  let PosI := P1BStep3P181S3PosIdx' P2
  let NegI := P1BStep3P181S3NegIdx' P2
  -- Step 1: Obtain globally pairwise-disjoint dual-core rooms `DR.U_dual s ⊇ K_core s`.
  obtain ⟨DR⟩ := p1bStep3_uniDual_half2_dualRooms P2
  let K_core := p1bStep3_uniDual_dualCoreCompact P2
  have hKc_cpt : ∀ s, IsCompact (K_core s) := fun s => (p1bStep3_p181s3_dualCore_cpt_and_base P2 s).1
  have hKc_base : ∀ s, K_core s ⊆ (P2.T6₂ s.1).baseCarrier := fun s => (p1bStep3_p181s3_dualCore_cpt_and_base P2 s).2
  -- Step 2: Shrink outer normal fibers of every `P2.G7_pos₂ k t` into `DR.U_dual (s(k, t))`.
  have hSh_ex : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
      ∃ G' : P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
          ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ,
        range G'.b.map ⊆ DR.U_dual (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) ∧
        G'.grope.carrier ⊆ (P2.G7_pos₂ k t).grope.carrier ∧
        G'.grope.carrier \ range G'.b.map ⊆ (P2.G7_pos₂ k t).grope.carrier \ range (P2.G7_pos₂ k t).b.map := by
    intro k t
    obtain ⟨G', hB, _, _, _, hCar, hDiff, _⟩ := p1bStep3_uniDual_03C2A_grope2_shrinkBdyNormal P.orient
      (P2.G7_pos₂ k t) (DR.U_dual_open _)
      ((p1bStep3_p181s3_plusTerm_bdy_sub_dualCore P2 k t).trans (DR.U_dual_core _))
    exact ⟨G', hB, hCar, hDiff⟩
  choose G_pos_sh hGsh_b hGsh_car hGsh_diff using hSh_ex
  have hGsh_cpt : ∀ k t, IsCompact (G_pos_sh k t).grope.carrier := fun k t =>
    (SmoothModelGrope4D.isCompact_bodyCarrier (G_pos_sh k t).grope).union
      (SmoothModelGrope4D.isCompact_capsCarrier (G_pos_sh k t).grope)
  have hGsh_pw : Pairwise fun a b : PosI =>
      Disjoint (G_pos_sh a.1 a.2).grope.carrier (G_pos_sh b.1 b.2).grope.carrier := by
    rintro ⟨k, t⟩ ⟨l, s⟩ hne
    refine Disjoint.mono (hGsh_car k t) (hGsh_car l s) ?_
    by_cases hkl : k = l
    · subst hkl; exact P2.G7_pos_pw_same k fun h => hne (by subst h; rfl)
    · exact P2.G7_pos_pw_cross k l hkl t s
  have hGsh_open_base : ∀ k t,
      Disjoint ((G_pos_sh k t).grope.carrier \ range (G_pos_sh k t).b.map) (P2.T6₂ k).baseCarrier :=
    fun k t => (P2.G7_pos_open_own k t).mono_left (hGsh_diff k t)
  -- Step 3: Form compact, globally pairwise-disjoint, locally finite grouped cores `K_grp s`.
  let K_grp (s : SIdx) : Set M :=
    K_core s ∪ ⋃ (t : {t : (P2.T6₂ s.1).tower.Terminal // (P2.dec₂ s.1).isPlusTerminal t = true})
      (_ : p1bStep3_uniDual_plusTerm_to_minusStage3 P2 s.1 t = s), (G_pos_sh s.1 t).grope.carrier
  have hKgrp_cpt : ∀ s, IsCompact (K_grp s) := fun s => by
    have : Finite {t : (P2.T6₂ s.1).tower.Terminal // (P2.dec₂ s.1).isPlusTerminal t = true} := inferInstance
    refine (hKc_cpt s).union (isCompact_iUnion fun t => ?_)
    by_cases h : p1bStep3_uniDual_plusTerm_to_minusStage3 P2 s.1 t = s
    · simpa [h] using hGsh_cpt s.1 t
    · simp [h]
  have hGsh_disj_otherCore : ∀ (k : OG.κ)
      (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true})
      (s' : SIdx), s' ≠ p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t →
      Disjoint (G_pos_sh k t).grope.carrier (K_core s') := by
    intro k t s' hne
    rw [Set.disjoint_left]; intro y hyG hyC
    by_cases hyB : y ∈ range (G_pos_sh k t).b.map
    · exact Set.disjoint_left.mp (DR.U_dual_pw hne) (DR.U_dual_core s' hyC) (hGsh_b k t hyB)
    · by_cases hkl : k = s'.1
      · exact Set.disjoint_left.mp (hGsh_open_base k t) ⟨hyG, hyB⟩ (hkl ▸ hKc_base s' hyC)
      · exact Set.disjoint_left.mp (P2.G7_pos_foreign_base k t s'.1 hkl) (hGsh_car k t hyG) (hKc_base s' hyC)
  have hKgrp_pw : Pairwise fun s₁ s₂ : SIdx => Disjoint (K_grp s₁) (K_grp s₂) := by
    intro s₁ s₂ hne
    refine Disjoint.union_left (Disjoint.union_right
      ((DR.U_dual_pw hne).mono (DR.U_dual_core s₁) (DR.U_dual_core s₂)) ?_) (Disjoint.union_right ?_ ?_)
    · exact disjoint_iUnion₂_right.mpr fun t₂ ht₂ =>
        (hGsh_disj_otherCore s₂.1 t₂ s₁ (ht₂.symm ▸ hne)).symm
    · exact disjoint_iUnion₂_left.mpr fun t₁ ht₁ =>
        hGsh_disj_otherCore s₁.1 t₁ s₂ (ht₁.symm ▸ hne.symm)
    · refine disjoint_iUnion₂_left.mpr fun t₁ ht₁ => disjoint_iUnion₂_right.mpr fun t₂ ht₂ => ?_
      have hneP : (⟨s₁.1, t₁⟩ : PosI) ≠ ⟨s₂.1, t₂⟩ := fun h => by
        have h1 : s₁.1 = s₂.1 := (Sigma.mk.inj_iff.mp h).1
        rcases s₁ with ⟨l₁, a₁, a₂⟩; rcases s₂ with ⟨l₂, b₁, b₂⟩
        dsimp only at h1 ht₁ ht₂ h ⊢; subst h1
        have ht : t₁ = t₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        subst ht; exact hne (ht₁.symm.trans ht₂)
      exact hGsh_pw hneP
  have hKgrp_mix : ∀ s x, x ∈ K_grp s →
      P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ s.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    intro s x hx
    rcases hx with hC | hG
    · exact DR.U_dual_mixed s x (DR.U_dual_core s hC)
    · rcases mem_iUnion₂.mp hG with ⟨t, _, ht⟩
      exact P2.G7_pos_mixed s.1 t x (hGsh_car s.1 t ht)
  have hKgrp_lf : LocallyFinite K_grp := by
    let I (l : OG.κ) := Σ i₁ : (P2.dec₂ l).r₁.Outlet,
      {i₂ : ((P2.dec₂ l).r₂ i₁).Outlet // (P2.dec₂ l).isPlus2 i₂ = false}
    have : ∀ l, Finite (I l) := fun l => by
      have : Finite (P2.dec₂ l).r₁.Outlet := inferInstance
      have : ∀ i₁, Finite ((P2.dec₂ l).r₂ i₁).Outlet := fun _ => inferInstance
      infer_instance
    exact p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (I := I) (m_eps := 3) (m_del := 10)
      (by omega) (by omega) (fun l j => K_grp ⟨l, j.1, j.2⟩) (fun l j x hx => hKgrp_mix ⟨l, j.1, j.2⟩ x hx)
  -- Step 4: Separate `K_grp s` into pairwise-disjoint compact-closure open rooms `Ω_pkg s`.
  obtain ⟨U₀, hU₀_o, hKgrp_U₀, hU₀_pw⟩ := p1bStep3_lf_compact_disjoint_open_nbhds K_grp hKgrp_cpt hKgrp_pw hKgrp_lf
  have hNegU_cl : IsClosed (⋃ b : NegI, range (P2.G7_neg b.1 b.2).disc.disc.core) :=
    p1bStep3_p181s3_negCores_isClosed_iUnion P2
  let W_room (s : SIdx) : Set M :=
    U₀ s ∩ OG.obstacleWExtᶜ ∩
      (⋃ m : {m : OG.κ // m ≠ s.1}, (P2.T6₂ m.1).baseCarrier)ᶜ ∩
      (⋃ b : NegI, range (P2.G7_neg b.1 b.2).disc.disc.core)ᶜ ∩
      p1bStep3_p181s3_mixedRoom P2.T6₂ s.1 3 10
  have hW_o (s : SIdx) : IsOpen (W_room s) :=
    ((((hU₀_o s).inter OG.isClosed_obstacleWExt.isOpen_compl).inter
      (p1bStep3_p181s3_foreignBase_isClosed P2.T6₂ s.1).isOpen_compl).inter
      hNegU_cl.isOpen_compl).inter
      (p1bStep3_p181s3_mixedRoom_isOpen P2.T6₂ s.1 (Or.inl (by omega)))
  have hKgrp_W (s : SIdx) : K_grp s ⊆ W_room s := fun x hx => by
    refine ⟨⟨⟨⟨hKgrp_U₀ s hx, ?_⟩, ?_⟩, ?_⟩, hKgrp_mix s x hx⟩
    · rcases hx with hC | hG
      · exact Set.disjoint_left.mp (DR.U_dual_obs s) (DR.U_dual_core s hC)
      · rcases mem_iUnion₂.mp hG with ⟨t, _, ht⟩
        exact Set.disjoint_left.mp (P2.G7_pos₂ s.1 t).obs_clear (hGsh_car s.1 t ht)
    · intro hfb
      rcases mem_iUnion.mp hfb with ⟨⟨m, hms⟩, hxm⟩
      rcases hx with hC | hG
      · exact Set.disjoint_left.mp (DR.U_dual_foreign_base s m hms.symm) (DR.U_dual_core s hC) hxm
      · rcases mem_iUnion₂.mp hG with ⟨t, _, ht⟩
        exact Set.disjoint_left.mp (P2.G7_pos_foreign_base s.1 t m hms.symm) (hGsh_car s.1 t ht) hxm
    · intro hng
      rcases mem_iUnion.mp hng with ⟨b, hxb⟩
      rcases hx with hC | hG
      · exact Set.disjoint_left.mp (DR.U_dual_neg s b.1 b.2) (DR.U_dual_core s hC) hxb
      · rcases mem_iUnion₂.mp hG with ⟨t, _, ht⟩
        exact Set.disjoint_left.mp (P2.G7_neg_disj_G7_pos b.1 b.2 s.1 t) hxb (hGsh_car s.1 t ht)
  choose Ω_pkg hΩ_o hKgrp_Ω hΩ_cl_sub _ using fun s : SIdx =>
    exists_open_between_and_isCompact_closure (hKgrp_cpt s) (hW_o s) (hKgrp_W s)
  have hΩ_cl_lf : LocallyFinite (fun s : SIdx => closure (Ω_pkg s)) := by
    let I (l : OG.κ) := Σ i₁ : (P2.dec₂ l).r₁.Outlet,
      {i₂ : ((P2.dec₂ l).r₂ i₁).Outlet // (P2.dec₂ l).isPlus2 i₂ = false}
    have : ∀ l, Finite (I l) := fun l => by
      have : Finite (P2.dec₂ l).r₁.Outlet := inferInstance
      have : ∀ i₁, Finite ((P2.dec₂ l).r₂ i₁).Outlet := fun _ => inferInstance
      infer_instance
    exact p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (I := I) (m_eps := 3) (m_del := 10)
      (by omega) (by omega) (fun l j => closure (Ω_pkg ⟨l, j.1, j.2⟩))
      (fun l j _ hx => (hΩ_cl_sub ⟨l, j.1, j.2⟩ hx).2)
  let Z_pos : Set M := ⋃ s : SIdx, closure (Ω_pkg s)
  have hZpos_cl : IsClosed Z_pos := hΩ_cl_lf.isClosed_iUnion fun _ => isClosed_closure
  have hZpos_disj : ∀ b : NegI, Disjoint (range (P2.G7_neg b.1 b.2).disc.disc.core) Z_pos := fun b =>
    disjoint_iUnion_right.mpr fun s => Set.disjoint_right.mpr fun _ hx hxb =>
      (hΩ_cl_sub s hx).1.2 (mem_iUnion.mpr ⟨b, hxb⟩)
  -- Step 5: Put `P2.G7_neg` into global mutual general position off `Z_pos`!
  obtain ⟨G0, hG0_open, hG0_for, hG0_obs, hG0_Z, hG0_mix, hG0_tr, hG0_fin, hG0_no3⟩ :=
    p1bStep3_p181s3_neg_global_genPos P2 hZpos_cl hZpos_disj
  refine ⟨{
    Ω_pkg := Ω_pkg,
    Ω_open := hΩ_o,
    Ω_obs := fun s => Set.disjoint_left.mpr fun _ hx hO => (hΩ_cl_sub s (subset_closure hx)).1.1.1.2 hO,
    Ω_foreign_base := fun s m hms => Set.disjoint_left.mpr fun _ hx hB =>
      (hΩ_cl_sub s (subset_closure hx)).1.1.2 (mem_iUnion.mpr ⟨⟨m, hms⟩, hB⟩),
    Ω_pw := fun s₁ s₂ hne => (hU₀_pw hne).mono
      (fun _ hx => (hΩ_cl_sub s₁ (subset_closure hx)).1.1.1.1)
      (fun _ hx => (hΩ_cl_sub s₂ (subset_closure hx)).1.1.1.1),
    Ω_mixed := fun s _ hx => (hΩ_cl_sub s (subset_closure hx)).2,
    Ω_core := fun s => subset_union_left.trans (hKgrp_Ω s),
    G_pos_sh := G_pos_sh,
    G_pos_sh_pw := hGsh_pw,
    G_pos_sh_open_base := hGsh_open_base,
    G_pos_sh_sub_Ω := fun k t _ hx =>
      hKgrp_Ω (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t)
        (Or.inr (mem_iUnion₂.mpr ⟨t, rfl, hx⟩)),
    G0 := G0,
    G0_open_own := hG0_open,
    G0_foreign_base := fun k t m hmk => (hG0_for k t m hmk.symm).mono_left (G0 k t).disc.disc.range_core_subset,
    G0_obs := fun k t => (hG0_obs k t).mono_left (G0 k t).disc.disc.range_core_subset,
    G0_disj_Ω := fun k t s => (hG0_Z k t).mono (G0 k t).disc.disc.range_core_subset
      (subset_closure.trans (subset_iUnion (fun s' : SIdx => closure (Ω_pkg s')) s)),
    G0_mixed := fun k t => (G0 k t).disc.disc.range_core_subset.trans (hG0_mix k t),
    G0_global_tr := hG0_tr,
    G0_fin_dp := hG0_fin,
    G0_no_triple := hG0_no3
  }⟩

end P181S3Piece1

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_P1_handleRoomsAndNegGenPos_uncond
