import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_03B_PushOffAndDownToStage34D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Push-Off + Push-Down Driver (`C → C₂`)
(`OAI_SwarmP1BDirect_Step3_UniDual_P181_03A1_PushDownToStage34D`)

Direct Prop. 18.1 adaptation of `Sub1BCClose_03B.p1bStep3_pushOff_and_pushDown_to_stage3`:
1. Takes `T6_all : ∀ m, P1BDirectRerootedSixLevel D H5.U m` + `hCol` directly (from
   `P1BStep3Prop181Step2Data`), rather than a `P1BDirectOneStoreyCappedTowerV2`.
2. Relaxes `hK_base` to
   `Disjoint K_prot ((T6_all l).Φ '' ((dec l).h₃ i₁ i₂ i₃).support ∪ (T6_all l).Φ '' ((dec l).r₃ i₁ i₂).surface.parametrization '' ((dec l).r₃ i₁ i₂).surface.sites.axisCircles)`,
   so that ALL live height-2 dual slots (which pierce `r₃.regularInterior` away from `h₃ ∪ axisCircles`)
   can be placed inside `K_prot` and fixed pointwise throughout the entire `G → r₆ → r₅ → r₄ → r₃`
   push-down!
3. Drops the unused `P1BStep3RealNormalNearStage6` output.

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

section P181PushDownDriver

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 6000000 in
/-- **Prop. 18.1 Push-Off + Push-Down Driver (`C → C₂`)**:
Pushes all finite simple transverse crossings of `C` off `G` (`Sub1E_02`), clears Stage 6
`r₆ \ B_excl → r₅` (`Sub1BCClose_03A/03B`), and pushes `r₅ → r₄ → r₃` (`Step2_PushDownChild4D`),
fixing ANY closed `K_prot` disjoint from `h₃(i₁, i₂, i₃) ∪ r₃.axisCircles` pointwise (including
all live height-2 dual slots!) and preserving an open neighborhood `O_X ⊇ X_keep` pointwise + germ-wise. -/
theorem p1bStep3_p181_pushOff_and_pushDown_to_stage3
    (T6_all : ∀ m, P1BDirectRerootedSixLevel D H5.U m)
    (hCol : ∀ m (dec : SixLevelTowerDecomp (T6_all m).tower) (i₁ : dec.r₁.Outlet),
      Disjoint (range (T6_all m).collar.collarMap ∪ (T6_all m).Φ '' (T6_all m).L)
        ((T6_all m).Φ '' (dec.h₁ i₁).support))
    (dec : ∀ m, SixLevelTowerDecomp (T6_all m).tower)
    {k : OG.κ} {t : (T6_all k).tower.Terminal}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6_all k).tower.terminalBoundary t) (T6_all k).Φ ((T6_all k).D_o t) ((T6_all k).U_mod t))
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (hC_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6_all k).baseCarrier)
    (hC_foreign : ∀ m, m ≠ k → Disjoint (range C.disc.disc.core) (T6_all m).baseCarrier)
    (hC_obs : Disjoint (range C.disc.disc.core) OG.obstacleWExt)
    {l : OG.κ} {s : (T6_all l).tower.Terminal}
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6_all l).tower.terminalBoundary s) (T6_all l).Φ ((T6_all l).D_o s) ((T6_all l).U_mod s))
    (hne : (⟨k, t⟩ : Σ m, (T6_all m).tower.Terminal) ≠ ⟨l, s⟩)
    (hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hG_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6_all l).baseCarrier)
    (hG_foreign : ∀ m, m ≠ l → Disjoint (range G.disc.disc.core) (T6_all m).baseCarrier)
    (hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt)
    (hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hCG_transv : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient
        (discCoreMap4D C.disc.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (hCG_simple_C : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.disc.core v = C.disc.disc.core x → v = x)
    (hCG_simple_G : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    {Ω_room K_prot X_keep : Set M}
    (hΩ_open : IsOpen Ω_room)
    (hG_Ω : range G.disc.disc.core ⊆ Ω_room)
    (hU_Ω : H5.U l ⊆ Ω_room)
    (hK_cl : IsClosed K_prot)
    (hK_base : Disjoint K_prot
      (((T6_all l).Φ '' ((dec l).h₃ ((dec l).terminalToSigma s).1.1 ((dec l).terminalToSigma s).1.2.1
          ((dec l).terminalToSigma s).1.2.2.1).support ∪
        (T6_all l).Φ '' (((dec l).r₃ ((dec l).terminalToSigma s).1.1 ((dec l).terminalToSigma s).1.2.1).surface.parametrization ''
          ((dec l).r₃ ((dec l).terminalToSigma s).1.1 ((dec l).terminalToSigma s).1.2.1).surface.sites.axisCircles)) \
        (T6_all l).Φ '' (⋃ (u : (T6_all l).tower.Terminal) (_ : u ≠ s),
          ((T6_all l).tower.terminalBoundary u).support)))
    (hK_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (hK_disj_CG : Disjoint (range C.disc.disc.core ∩ range G.disc.disc.core) K_prot)
    (hX_fin : X_keep.Finite)
    (hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (hX_disj_base : Disjoint X_keep (T6_all l).baseCarrier) :
    let i₁ := ((dec l).terminalToSigma s).1.1
    let i₂ := ((dec l).terminalToSigma s).1.2.1
    let r₃ := (dec l).r₃ i₁ i₂
    ∃ (C₂ : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((T6_all k).tower.terminalBoundary t) (T6_all k).Φ ((T6_all k).D_o t) ((T6_all k).U_mod t))
      (O_X : Set M),
      Disjoint (range C₂.disc.disc.core) (range G.disc.disc.core) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₂.disc.disc.core p.1 = C₂.disc.disc.core p.2}.Finite ∧
      P1BStep2GoodSurfaceHits P.orient C₂.disc r₃.surface (T6_all l).Φ ∧
      (∀ u : Euc2, ‖u‖ < 1 →
        C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
          (T6_all k).baseCarrier \ (T6_all l).Φ '' r₃.surface.image) ∧
      (∀ m, m ≠ k →
        Disjoint (range C₂.disc.disc.core)
          ((T6_all m).baseCarrier \ (T6_all l).Φ '' r₃.surface.image)) ∧
      Disjoint (range C₂.disc.disc.core) OG.obstacleWExt ∧
      range C₂.disc.disc.core ⊆
        range C.disc.disc.core ∪
          (Ω_room \ (K_prot ∪ ((⋃ m : OG.κ, (T6_all m).baseCarrier) \ (T6_all l).Φ '' r₃.surface.image) ∪ OG.obstacleWExt)) ∧
      range C₂.disc.disc.core ∩ K_prot = range C.disc.disc.core ∩ K_prot ∧
      (∀ u : ClosedD2, C₂.disc.disc.core u ∈ K_prot → C₂.disc.disc.core u = C.disc.disc.core u) ∧
      IsOpen O_X ∧ X_keep ⊆ O_X ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C₂.disc.disc.core u ∈ O_X) →
        C₂.disc.disc.core u = C.disc.disc.core u) ∧
      (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
        discCoreMap4D C₂.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T6 := T6_all l
  let decL := dec l
  let σ_s := decL.terminalToSigma s
  let i₁ := σ_s.1.1
  let i₂ := σ_s.1.2.1
  let i₃ := σ_s.1.2.2.1
  let i₄ := σ_s.1.2.2.2.1
  let i₅ := σ_s.1.2.2.2.2
  let o_s := σ_s.2
  let r₁ := decL.r₁
  let r₂ := decL.r₂ i₁
  let r₃ := decL.r₃ i₁ i₂
  let r₄ := decL.r₄ i₁ i₂ i₃
  let r₅ := decL.r₅ i₁ i₂ i₃ i₄
  let r₆ := decL.r₆ i₁ i₂ i₃ i₄ i₅
  -- Admissibility along the 6-level chain
  have ha₁ : (Tower.attach r₁ decL.h₁).Admissible := decL.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (decL.h₂ i₁)).Admissible := decL.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (decL.h₃ i₁ i₂)).Admissible := decL.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach r₄ (decL.h₄ i₁ i₂ i₃)).Admissible := decL.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach r₅ (decL.h₅ i₁ i₂ i₃ i₄)).Admissible := decL.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (decL.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := decL.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  -- Inclusion chain into `T6.tower.support` and `T6.W`
  have hsub_h1 : (decL.h₁ i₁).support ⊆ T6.tower.support :=
    congrArg Tower.support decL.eq₁ ▸ Tower.child_subset _ i₁
  have hsub_h2 : (decL.h₂ i₁ i₂).support ⊆ (decL.h₁ i₁).support :=
    congrArg Tower.support (decL.eq₂ i₁) ▸ Tower.child_subset _ i₂
  have hsub_h3 : (decL.h₃ i₁ i₂ i₃).support ⊆ (decL.h₂ i₁ i₂).support :=
    congrArg Tower.support (decL.eq₃ i₁ i₂) ▸ Tower.child_subset _ i₃
  have hsub_h4 : (decL.h₄ i₁ i₂ i₃ i₄).support ⊆ (decL.h₃ i₁ i₂ i₃).support :=
    congrArg Tower.support (decL.eq₄ i₁ i₂ i₃) ▸ Tower.child_subset _ i₄
  have hsub_h5 : (decL.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (decL.h₄ i₁ i₂ i₃ i₄).support :=
    congrArg Tower.support (decL.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ i₅
  have hR3_sub_h2 : r₃.surface.image ⊆ (decL.h₂ i₁ i₂).support :=
    congrArg Tower.support (decL.eq₃ i₁ i₂) ▸ (r₃.body.trans (Tower.stage _))
  have hR4_sub_h3 : r₄.surface.image ⊆ (decL.h₃ i₁ i₂ i₃).support :=
    congrArg Tower.support (decL.eq₄ i₁ i₂ i₃) ▸ (r₄.body.trans (Tower.stage _))
  have hR5_sub_h4 : r₅.surface.image ⊆ (decL.h₄ i₁ i₂ i₃ i₄).support :=
    congrArg Tower.support (decL.eq₅ i₁ i₂ i₃ i₄) ▸ (r₅.body.trans (Tower.stage _))
  have hR6_sub_h5 : r₆.surface.image ⊆ (decL.h₅ i₁ i₂ i₃ i₄ i₅).support :=
    congrArg Tower.support (decL.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ (r₆.body.trans (Tower.stage _))
  have hT_sub_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
  have hR3_W : r₃.surface.image ⊆ T6.W := ((hR3_sub_h2.trans hsub_h2).trans hsub_h1).trans hT_sub_W
  have hR4_W : r₄.surface.image ⊆ T6.W := (((hR4_sub_h3.trans hsub_h3).trans hsub_h2).trans hsub_h1).trans hT_sub_W
  have hR5_W : r₅.surface.image ⊆ T6.W := ((((hR5_sub_h4.trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1).trans hT_sub_W
  have hR6_W : r₆.surface.image ⊆ T6.W := (((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1).trans hT_sub_W
  have hT_cont : ContinuousOn T6.Φ T6.tower.support := T6.smooth.continuousOn.mono hT_sub_W
  have hW_Ω : T6.Φ '' T6.W ⊆ Ω_room := T6.image_sub.trans hU_Ω
  have hW_disj_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx hO => H5.U_sub_ext l (T6.image_sub hx) hO
  -- Seam contacts & germs for `r₃↔r₄`, `r₄↔r₅`, `r₅↔r₆`, and `r₆↔s`
  obtain ⟨hR34_inter, hR34_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₃ i₃ (decL.eq₄ i₁ i₂ i₃)
  obtain ⟨hR45_inter, hR45_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₄ i₄ (decL.eq₅ i₁ i₂ i₃ i₄)
  obtain ⟨hR56_inter, hR56_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₅ i₅ (decL.eq₆ i₁ i₂ i₃ i₄ i₅)
  have htb_germ_s : SameBoundaryGerm (T6.tower.terminalBoundary s).chart (r₆.surface.outgoingBoundary o_s.1).chart := by
    have hs_eq : s = decL.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o_s⟩ := (decL.terminalToSigma.symm_apply_apply s).symm
    rw [hs_eq, decL.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o_s]
    exact ha₆.entry o_s
  have htb_supp_s : (T6.tower.terminalBoundary s).support = (r₆.surface.outgoingBoundary o_s.1).support :=
    htb_germ_s.framedCircle_image_eq
  let G_r6 := p1bStep3_outletDisk_retag_germ htb_germ_s G
  have hrot_s : r₆.surface.outletRotation o_s.1 = 1 := r₆.freeFactorUntwisted o_s.1 o_s.2
  -- Explicit 9-piece compact decomposition of `T6.tower.support`
  let S_sib1 : Set complexTwoSpace := ⋃ j : r₁.Outlet, if j ≠ i₁ then (decL.h₁ j).support else ∅
  let S_sib2 : Set complexTwoSpace := ⋃ j : r₂.Outlet, if j ≠ i₂ then (decL.h₂ i₁ j).support else ∅
  let S_out3 : Set complexTwoSpace := r₁.surface.image ∪ S_sib1 ∪ r₂.surface.image ∪ S_sib2
  let S_sib3 : Set complexTwoSpace := ⋃ j : r₃.Outlet, if j ≠ i₃ then (decL.h₃ i₁ i₂ j).support else ∅
  let S_sib4 : Set complexTwoSpace := ⋃ j : r₄.Outlet, if j ≠ i₄ then (decL.h₄ i₁ i₂ i₃ j).support else ∅
  let S_sib5 : Set complexTwoSpace := ⋃ j : r₅.Outlet, if j ≠ i₅ then (decL.h₅ i₁ i₂ i₃ i₄ j).support else ∅
  let S_caps6 : Set complexTwoSpace := ⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image
  have hS_h5_eq : (decL.h₅ i₁ i₂ i₃ i₄ i₅).support = r₆.surface.image ∪ S_caps6 := by
    rw [decL.eq₆ i₁ i₂ i₃ i₄ i₅]
    exact p1bStep3_stage6_support_eq ha₆ (decL.leaf₆ i₁ i₂ i₃ i₄ i₅)
  have hT_split : T6.tower.support =
      S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪
        r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6 := by
    have h1 : T6.tower.support = r₁.surface.image ∪ S_sib1 ∪ (decL.h₁ i₁).support :=
      congrArg Tower.support decL.eq₁ ▸ p1bStep3_uncapped_support_split i₁
    have h2 : (decL.h₁ i₁).support = r₂.surface.image ∪ S_sib2 ∪ (decL.h₂ i₁ i₂).support :=
      congrArg Tower.support (decL.eq₂ i₁) ▸ p1bStep3_uncapped_support_split i₂
    have h3 : (decL.h₂ i₁ i₂).support = r₃.surface.image ∪ S_sib3 ∪ (decL.h₃ i₁ i₂ i₃).support :=
      congrArg Tower.support (decL.eq₃ i₁ i₂) ▸ p1bStep3_uncapped_support_split i₃
    have h4 : (decL.h₃ i₁ i₂ i₃).support = r₄.surface.image ∪ S_sib4 ∪ (decL.h₄ i₁ i₂ i₃ i₄).support :=
      congrArg Tower.support (decL.eq₄ i₁ i₂ i₃) ▸ p1bStep3_uncapped_support_split i₄
    have h5 : (decL.h₄ i₁ i₂ i₃ i₄).support = r₅.surface.image ∪ S_sib5 ∪ (decL.h₅ i₁ i₂ i₃ i₄ i₅).support :=
      congrArg Tower.support (decL.eq₅ i₁ i₂ i₃ i₄) ▸ p1bStep3_uncapped_support_split i₅
    rw [h1, h2, h3, h4, h5, hS_h5_eq]
    simp only [S_out3, union_assoc]
  -- Compactness + `⊆ T6.tower.support` of every piece
  have hS_out3_sub : S_out3 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))))
  have hS_sib3_sub : S_sib3 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
  have hS_sib4_sub : S_sib4 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hS_sib5_sub : S_sib5 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inr hx))
  have hS_caps6_sub : S_caps6 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inr hx
  have hR3_T : r₃.surface.image ⊆ T6.tower.support := (hR3_sub_h2.trans hsub_h2).trans hsub_h1
  have hR4_T : r₄.surface.image ⊆ T6.tower.support := ((hR4_sub_h3.trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hR5_T : r₅.surface.image ⊆ T6.tower.support := (((hR5_sub_h4.trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hR6_T : r₆.surface.image ⊆ T6.tower.support := ((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hS_out3_cpt : IsCompact S_out3 :=
    ((r₁.surface.isCompact_image.union
      (isCompact_iUnion fun j => by split_ifs; exact (decL.h₁ j).compact_support; exact isCompact_empty)).union
      r₂.surface.isCompact_image).union
      (isCompact_iUnion fun j => by split_ifs; exact (decL.h₂ i₁ j).compact_support; exact isCompact_empty)
  have hS_sib3_cpt : IsCompact S_sib3 :=
    isCompact_iUnion fun j => by split_ifs; exact (decL.h₃ i₁ i₂ j).compact_support; exact isCompact_empty
  have hS_sib4_cpt : IsCompact S_sib4 :=
    isCompact_iUnion fun j => by split_ifs; exact (decL.h₄ i₁ i₂ i₃ j).compact_support; exact isCompact_empty
  have hS_sib5_cpt : IsCompact S_sib5 :=
    isCompact_iUnion fun j => by split_ifs; exact (decL.h₅ i₁ i₂ i₃ i₄ j).compact_support; exact isCompact_empty
  have hS_caps6_cpt : IsCompact S_caps6 :=
    r₆.surface.sites.finite.isCompact_biUnion fun p _ => (r₆.cap p).isCompact_image
  -- Interior containment helpers for disjointness
  have hR6_int_sub_h5 : r₆.surface.interiorImage ⊆ (decL.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR5_int_sub_h4 : r₅.surface.interiorImage ⊆ (decL.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₅ i₁ i₂ i₃ i₄) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR4_int_sub_h3 : r₄.surface.interiorImage ⊆ (decL.h₃ i₁ i₂ i₃).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR3_int_sub_h2 : r₃.surface.interiorImage ⊆ (decL.h₂ i₁ i₂).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₃ i₁ i₂) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hh5_int_h4 : (decL.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ (decL.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₅ i₁ i₂ i₃ i₄) ▸ ((decL.h₅ i₁ i₂ i₃ i₄ i₅).nostrict.trans (ha₅.inside i₅))
  have hh4_int_h3 : (decL.h₄ i₁ i₂ i₃ i₄).interiorSupport ⊆ (decL.h₃ i₁ i₂ i₃).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ((decL.h₄ i₁ i₂ i₃ i₄).nostrict.trans (ha₄.inside i₄))
  have hh3_int_h2 : (decL.h₃ i₁ i₂ i₃).interiorSupport ⊆ (decL.h₂ i₁ i₂).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₃ i₁ i₂) ▸ ((decL.h₃ i₁ i₂ i₃).nostrict.trans (ha₃.inside i₃))
  have hh2_int_h1 : (decL.h₂ i₁ i₂).interiorSupport ⊆ (decL.h₁ i₁).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₂ i₁) ▸ ((decL.h₂ i₁ i₂).nostrict.trans (ha₂.inside i₂))
  -- Disjointness of `S_out3` from `(decL.h₂ i₁ i₂).interiorSupport`, and of each ancestor/sibling layer
  have hSout3_disj_h2 : Disjoint S_out3 (decL.h₂ i₁ i₂).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left, disjoint_union_left]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact (ha₁.interior_disjoint i₁).symm.mono r₁.body hh2_int_h1
    · rw [disjoint_left]; intro x hx hx2
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      split_ifs at hj with hji
      · exact disjoint_left.mp (ha₁.sibling_interior_disjoint hji.symm) (hh2_int_h1 hx2) hj
      · exact hj
    · exact (ha₂.interior_disjoint i₂).symm.mono_left r₂.body
    · rw [disjoint_left]; intro x hx hx2
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      split_ifs at hj with hji
      · exact disjoint_left.mp (ha₂.sibling_interior_disjoint hji.symm) hx2 hj
      · exact hj
  have hS3_disj_h3 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3) (decL.h₃ i₁ i₂ i₃).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hSout3_disj_h2.mono_right hh3_int_h2, (ha₃.interior_disjoint i₃).symm.mono_left r₃.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx3
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₃.sibling_interior_disjoint hji.symm) hx3 hj
    · exact hj
  have hS4_disj_h4 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4)
      (decL.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hS3_disj_h3.mono_right hh4_int_h3, (ha₄.interior_disjoint i₄).symm.mono_left r₄.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx4
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₄.sibling_interior_disjoint hji.symm) hx4 hj
    · exact hj
  have hS5_disj_h5 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪
        r₅.surface.image ∪ S_sib5) (decL.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hS4_disj_h4.mono_right hh5_int_h4, (ha₅.interior_disjoint i₅).symm.mono_left r₅.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx5
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₅.sibling_interior_disjoint hji.symm) hx5 hj
    · exact hj
  -- Helper: any point of `r_m.parametrization '' r_m.sites.regularInterior` avoids its child/cap attachments!
  have hScaps6_disj_r6Reg : Disjoint S_caps6 (r₆.surface.parametrization '' r₆.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hcap ⟨x, hx_reg, rfl⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap
    have hct : r₆.surface.parametrization x ∈ (r₆.cap p).attachingBoundary.support :=
      r₆.contact rfl hp ▸ ⟨mem_image_of_mem _ hx_reg.1.1, hzp⟩
    rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
      (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₆.surface.parametrization x =
        r₆.surface.parametrization (r₆.surface.sites.generatingCircle p .first v) := by
      rw [← hv, r₆.surface.circle_outgoingBoundary (⟨p, hp⟩, .first)]; rfl
    have hxx := r₆.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles hp .first v)).1 hax
    exact hx_reg.2 (hxx ▸ r₆.surface.sites.generatingCircle_axisCircles hp .first v)
  have hHigher5_disj_r5Reg : Disjoint (S_sib5 ∪ r₆.surface.image ∪ S_caps6)
      (r₅.surface.parametrization '' r₅.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hh ⟨x, hx_reg, rfl⟩
    have hmem_kid : ∃ j : r₅.Outlet, r₅.surface.parametrization x ∈ (decL.h₅ i₁ i₂ i₃ i₄ j).support := by
      rcases hh with (hs5 | hr6) | hc6
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs5
        split_ifs at hj with hji
        · exact ⟨j, hj⟩
        · exact hj.elim
      · exact ⟨i₅, hR6_sub_h5 hr6⟩
      · exact ⟨i₅, hS_h5_eq.symm ▸ Or.inr hc6⟩
    obtain ⟨j, hj⟩ := hmem_kid
    have hct : r₅.surface.parametrization x ∈ (decL.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support :=
      ha₅.contact j ▸ ⟨r₅.body (mem_image_of_mem _ hx_reg.1.1), hj⟩
    rw [(ha₅.entry j).framedCircle_image_eq, (r₅.outletCircle j).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₅.surface.parametrization x =
        r₅.surface.parametrization (r₅.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
      rw [← hv, TowerStage.outletCircle, r₅.surface.circle_outgoingBoundary j.1]; rfl
    have hxx := r₅.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₅.surface.sites.axisCircles_subset_interior (r₅.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₅.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)
  have hHigher4_disj_r4Reg : Disjoint (S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6)
      (r₄.surface.parametrization '' r₄.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hh ⟨x, hx_reg, rfl⟩
    have hmem_kid : ∃ j : r₄.Outlet, r₄.surface.parametrization x ∈ (decL.h₄ i₁ i₂ i₃ j).support := by
      rcases hh with (((hs4 | hr5) | hs5) | hr6) | hc6
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs4
        split_ifs at hj with hji
        · exact ⟨j, hj⟩
        · exact hj.elim
      · exact ⟨i₄, hR5_sub_h4 hr5⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs5
        split_ifs at hj with hji
        · exact ⟨i₄, congrArg Tower.support (decL.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ j hj⟩
        · exact hj.elim
      · exact ⟨i₄, hsub_h5 (hR6_sub_h5 hr6)⟩
      · exact ⟨i₄, hsub_h5 (hS_h5_eq.symm ▸ Or.inr hc6)⟩
    obtain ⟨j, hj⟩ := hmem_kid
    have hct : r₄.surface.parametrization x ∈ (decL.h₄ i₁ i₂ i₃ j).attachingBoundary.support :=
      ha₄.contact j ▸ ⟨r₄.body (mem_image_of_mem _ hx_reg.1.1), hj⟩
    rw [(ha₄.entry j).framedCircle_image_eq, (r₄.outletCircle j).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₄.surface.parametrization x =
        r₄.surface.parametrization (r₄.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
      rw [← hv, TowerStage.outletCircle, r₄.surface.circle_outgoingBoundary j.1]; rfl
    have hxx := r₄.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₄.surface.sites.axisCircles_subset_interior (r₄.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₄.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)
  -- Closed global obstacles: `K_foreign_l` and `K_colL`
  let K_foreign_l : Set M := ⋃ m : {m : OG.κ // m ≠ l}, (T6_all m.1).baseCarrier
  have hKfor_cl : IsClosed K_foreign_l := by
    have hlf_all := p1bStep3_t6_baseCarrier_locallyFinite T6_all
    have hlf : LocallyFinite (fun m : {m : OG.κ // m ≠ l} => (T6_all m.1).baseCarrier) := fun x => by
      obtain ⟨U, hUx, hfin⟩ := hlf_all x
      exact ⟨U, hUx, (hfin.preimage (Subtype.val_injective.injOn)).subset fun _ h => h⟩
    exact hlf.isClosed_iUnion fun m => (p1bStep3_t6_baseCarrier_isCompact (T6_all m.1)).isClosed
  have hKfor_disj_G : Disjoint K_foreign_l (range G.disc.disc.core) := by
    rw [disjoint_left]; rintro x hx hG
    obtain ⟨⟨m, hm⟩, hxm⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hG_foreign m hm) hG hxm
  have hKfor_disj_T6 : Disjoint K_foreign_l T6.baseCarrier := by
    rw [disjoint_left]; rintro x hx hB
    obtain ⟨⟨m, hm⟩, hxm⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint T6_all hm) hxm hB
  let K_colL : Set M := range T6.collar.collarMap ∪ T6.Φ '' T6.L
  have hKcolL_cl : IsClosed K_colL := by
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact ((isCompact_range T6.collar.isEmbedding.continuous).union
      (T6.compactL.image_of_continuousOn (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub)))).isClosed
  have hKcolL_disj_h1 : Disjoint K_colL (T6.Φ '' (decL.h₁ i₁).support) := hCol l decL i₁
  have hKcolL_disj_G : Disjoint K_colL (range G.disc.disc.core) := by
    rw [disjoint_left]; rintro _ hK ⟨u, rfl⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hB : G.disc.disc.core u ∈ T6.baseCarrier := by
        rcases hK with hcol | ⟨y, hyL, hyEq⟩
        · exact Or.inr hcol
        · exact Or.inl ⟨y, Or.inr hyL, hyEq⟩
      exact hG_open_own u.1 hu (hcore ▸ hB)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
        (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
      rw [htb_supp_s] at hmem
      have hsub_h1' : (r₆.surface.outgoingBoundary o_s.1).support ⊆ (decL.h₁ i₁).support :=
        (((r₆.surface.outgoingBoundary_subset_interior o_s.1).trans
          sdiff_subset).trans hR6_sub_h5).trans
            (((hsub_h5.trans hsub_h4).trans hsub_h3).trans hsub_h2)
      exact disjoint_left.mp hKcolL_disj_h1 hK (image_mono hsub_h1' hmem)
  -- Terminal boundary avoidance of `r₆.regularInterior`, `r₅`, `r₄`, `r₃`
  have hTerm_in_stage6 : ∀ u : T6.tower.Terminal,
      let σ := decL.terminalToSigma u
      (T6.tower.terminalBoundary u).support = ((decL.stage6 σ.1).outletCircle σ.2).support := by
    intro u; dsimp only
    have hu_eq : u = decL.terminalToSigma.symm (decL.terminalToSigma u) := (decL.terminalToSigma.symm_apply_apply u).symm
    conv_lhs => rw [hu_eq, decL.terminalBoundary_symm]
    rcases decL.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    have ha1' : (Tower.attach decL.r₁ decL.h₁).Admissible := ha₁
    have ha2' : (Tower.attach (decL.r₂ a₁) (decL.h₂ a₁)).Admissible := decL.eq₂ a₁ ▸ ha1'.sub a₁
    have ha3' : (Tower.attach (decL.r₃ a₁ a₂) (decL.h₃ a₁ a₂)).Admissible := decL.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (decL.r₄ a₁ a₂ a₃) (decL.h₄ a₁ a₂ a₃)).Admissible := decL.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (decL.r₅ a₁ a₂ a₃ a₄) (decL.h₅ a₁ a₂ a₃ a₄)).Admissible := decL.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have ha6' : (Tower.attach (decL.r₆ a₁ a₂ a₃ a₄ a₅) (decL.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := decL.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha5'.sub a₅
    exact (ha6'.entry ao).framedCircle_image_eq
  have hTerm_disj_r345 : ∀ u : T6.tower.Terminal,
      Disjoint (T6.tower.terminalBoundary u).support (r₅.surface.image ∪ r₄.surface.image ∪ r₃.surface.image) := by
    intro u
    rw [hTerm_in_stage6 u]
    rcases decL.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    dsimp only [SixLevelTowerDecomp.stage6]
    have ha2' : (Tower.attach (decL.r₂ a₁) (decL.h₂ a₁)).Admissible := decL.eq₂ a₁ ▸ ha₁.sub a₁
    have ha3' : (Tower.attach (decL.r₃ a₁ a₂) (decL.h₃ a₁ a₂)).Admissible := decL.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (decL.r₄ a₁ a₂ a₃) (decL.h₄ a₁ a₂ a₃)).Admissible := decL.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (decL.r₅ a₁ a₂ a₃ a₄) (decL.h₅ a₁ a₂ a₃ a₄)).Admissible := decL.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have h_int5 : ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
      ((decL.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
        (subset_union_left.trans (congrArg Tower.interiorSupport (decL.eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
    have h_int4 : (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₅ a₁ a₂ a₃ a₄) ▸ ((decL.h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha5'.inside a₅))
    have h_int3 : (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (decL.h₃ a₁ a₂ a₃).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₄ a₁ a₂ a₃) ▸ ((decL.h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha4'.inside a₄))
    have h_int2 : (decL.h₃ a₁ a₂ a₃).interiorSupport ⊆ (decL.h₂ a₁ a₂).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₃ a₁ a₂) ▸ ((decL.h₃ a₁ a₂ a₃).nostrict.trans (ha3'.inside a₃))
    have h_int1 : (decL.h₂ a₁ a₂).interiorSupport ⊆ (decL.h₁ a₁).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₂ a₁) ▸ ((decL.h₂ a₁ a₂).nostrict.trans (ha2'.inside a₂))
    have hd_r3 : Disjoint ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support r₃.surface.image := by
      by_cases h1 : a₁ = i₁
      · subst h1
        by_cases h2 : a₂ = i₂
        · subst h2
          exact (ha₃.interior_disjoint a₃).mono ((h_int5.trans h_int4).trans h_int3) r₃.body
        · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) hR3_sub_h2
      · exact (ha₁.sibling_interior_disjoint h1).mono
          ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1) (hR3_sub_h2.trans hsub_h2)
    have hd_r4 : Disjoint ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support r₄.surface.image := by
      by_cases h1 : a₁ = i₁
      · subst h1
        by_cases h2 : a₂ = i₂
        · subst h2
          by_cases h3 : a₃ = i₃
          · subst h3; exact (ha₄.interior_disjoint a₄).mono (h_int5.trans h_int4) r₄.body
          · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) hR4_sub_h3
        · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) (hR4_sub_h3.trans hsub_h3)
      · exact (ha₁.sibling_interior_disjoint h1).mono
          ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1) ((hR4_sub_h3.trans hsub_h3).trans hsub_h2)
    have hd_r5 : Disjoint ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support r₅.surface.image := by
      by_cases h1 : a₁ = i₁
      · subst h1
        by_cases h2 : a₂ = i₂
        · subst h2
          by_cases h3 : a₃ = i₃
          · subst h3
            by_cases h4 : a₄ = i₄
            · subst h4; exact (ha₅.interior_disjoint a₅).mono h_int5 r₅.body
            · exact (ha₄.sibling_interior_disjoint h4).mono (h_int5.trans h_int4) hR5_sub_h4
          · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) (hR5_sub_h4.trans hsub_h4)
        · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) ((hR5_sub_h4.trans hsub_h4).trans hsub_h3)
      · exact (ha₁.sibling_interior_disjoint h1).mono
          ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1) (((hR5_sub_h4.trans hsub_h4).trans hsub_h3).trans hsub_h2)
    exact (hd_r5.union_right hd_r4).union_right hd_r3
  have hTerm_disj_r6Reg : ∀ u : T6.tower.Terminal,
      Disjoint (T6.tower.terminalBoundary u).support (r₆.surface.parametrization '' r₆.surface.sites.regularInterior) := by
    intro u
    rw [hTerm_in_stage6 u]
    rcases decL.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    dsimp only [SixLevelTowerDecomp.stage6]
    have ha2' : (Tower.attach (decL.r₂ a₁) (decL.h₂ a₁)).Admissible := decL.eq₂ a₁ ▸ ha₁.sub a₁
    have ha3' : (Tower.attach (decL.r₃ a₁ a₂) (decL.h₃ a₁ a₂)).Admissible := decL.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (decL.r₄ a₁ a₂ a₃) (decL.h₄ a₁ a₂ a₃)).Admissible := decL.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (decL.r₅ a₁ a₂ a₃ a₄) (decL.h₅ a₁ a₂ a₃ a₄)).Admissible := decL.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have h_int5 : ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
      ((decL.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
        (subset_union_left.trans (congrArg Tower.interiorSupport (decL.eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
    have h_int4 : (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₅ a₁ a₂ a₃ a₄) ▸ ((decL.h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha5'.inside a₅))
    have h_int3 : (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (decL.h₃ a₁ a₂ a₃).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₄ a₁ a₂ a₃) ▸ ((decL.h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha4'.inside a₄))
    have h_int2 : (decL.h₃ a₁ a₂ a₃).interiorSupport ⊆ (decL.h₂ a₁ a₂).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₃ a₁ a₂) ▸ ((decL.h₃ a₁ a₂ a₃).nostrict.trans (ha3'.inside a₃))
    have h_int1 : (decL.h₂ a₁ a₂).interiorSupport ⊆ (decL.h₁ a₁).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₂ a₁) ▸ ((decL.h₂ a₁ a₂).nostrict.trans (ha2'.inside a₂))
    have hReg_sub_img : r₆.surface.parametrization '' r₆.surface.sites.regularInterior ⊆ r₆.surface.image :=
      image_mono (by exact fun _ hx => hx.1.1)
    by_cases h1 : a₁ = i₁
    · subst h1
      by_cases h2 : a₂ = i₂
      · subst h2
        by_cases h3 : a₃ = i₃
        · subst h3
          by_cases h4 : a₄ = i₄
          · subst h4
            by_cases h5 : a₅ = i₅
            · subst h5
              rw [disjoint_left]; rintro _ hmem ⟨x, hx_reg, rfl⟩
              rw [TowerStage.outletCircle, (r₆.surface.outgoingBoundary ao.1).image_eq_range_circle] at hmem
              obtain ⟨v, hv⟩ := hmem
              rw [r₆.surface.circle_outgoingBoundary ao.1] at hv
              have hxx := r₆.surface.embeddingOn_parametrization.injOn hx_reg.1.1
                (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles ao.1.1.2 ao.1.2 v)).1 hv.symm
              exact hx_reg.2 (hxx ▸ r₆.surface.sites.generatingCircle_axisCircles ao.1.1.2 ao.1.2 v)
            · exact (ha₅.sibling_interior_disjoint h5).mono h_int5 (hReg_sub_img.trans hR6_sub_h5)
          · exact (ha₄.sibling_interior_disjoint h4).mono (h_int5.trans h_int4) (hReg_sub_img.trans (hR6_sub_h5.trans hsub_h5))
        · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) (hReg_sub_img.trans ((hR6_sub_h5.trans hsub_h5).trans hsub_h4))
      · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) (hReg_sub_img.trans (((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3))
    · exact (ha₁.sibling_interior_disjoint h1).mono
        ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1)
        (hReg_sub_img.trans ((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2))
  have hTerm_diff5_disj_r6 : ∀ u : T6.tower.Terminal,
      (decL.terminalToSigma u).1 ≠ σ_s.1 →
      Disjoint (T6.tower.terminalBoundary u).support r₆.surface.image := by
    intro u hne5
    rw [hTerm_in_stage6 u]
    rcases hσ : decL.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    dsimp only [SixLevelTowerDecomp.stage6]
    have ha2' : (Tower.attach (decL.r₂ a₁) (decL.h₂ a₁)).Admissible := decL.eq₂ a₁ ▸ ha₁.sub a₁
    have ha3' : (Tower.attach (decL.r₃ a₁ a₂) (decL.h₃ a₁ a₂)).Admissible := decL.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (decL.r₄ a₁ a₂ a₃) (decL.h₄ a₁ a₂ a₃)).Admissible := decL.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (decL.r₅ a₁ a₂ a₃ a₄) (decL.h₅ a₁ a₂ a₃ a₄)).Admissible := decL.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have h_int5 : ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
      ((decL.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
        (subset_union_left.trans (congrArg Tower.interiorSupport (decL.eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
    have h_int4 : (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₅ a₁ a₂ a₃ a₄) ▸ ((decL.h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha5'.inside a₅))
    have h_int3 : (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (decL.h₃ a₁ a₂ a₃).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₄ a₁ a₂ a₃) ▸ ((decL.h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha4'.inside a₄))
    have h_int2 : (decL.h₃ a₁ a₂ a₃).interiorSupport ⊆ (decL.h₂ a₁ a₂).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₃ a₁ a₂) ▸ ((decL.h₃ a₁ a₂ a₃).nostrict.trans (ha3'.inside a₃))
    have h_int1 : (decL.h₂ a₁ a₂).interiorSupport ⊆ (decL.h₁ a₁).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₂ a₁) ▸ ((decL.h₂ a₁ a₂).nostrict.trans (ha2'.inside a₂))
    by_cases h1 : a₁ = i₁
    · subst h1
      by_cases h2 : a₂ = i₂
      · subst h2
        by_cases h3 : a₃ = i₃
        · subst h3
          by_cases h4 : a₄ = i₄
          · subst h4
            have h5 : a₅ ≠ i₅ := fun he => by cases he; exact hne5 (by rw [hσ])
            exact (ha₅.sibling_interior_disjoint h5).mono h_int5 hR6_sub_h5
          · exact (ha₄.sibling_interior_disjoint h4).mono (h_int5.trans h_int4) (hR6_sub_h5.trans hsub_h5)
        · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) ((hR6_sub_h5.trans hsub_h5).trans hsub_h4)
      · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) (((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3)
    · exact (ha₁.sibling_interior_disjoint h1).mono
        ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1)
        ((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2)
  -- `K_prot` disjointness from `r₆.regularInterior`, `r₅ ∪ r₄`, and `r₃.axisCircles` (using relaxed `hK_base`!)
  have hKprot_disj_r3ax : Disjoint K_prot (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles)) := by
    refine hK_base.mono_right ?_
    rintro _ ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have hz_img : r₃.surface.parametrization x ∈ r₃.surface.image :=
      mem_image_of_mem _ (r₃.surface.sites.axisCircles_subset_interior hx).1
    refine ⟨Or.inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨z', hz', hEq⟩
    obtain ⟨u, _, hu⟩ := mem_iUnion₂.mp hz'
    have hzz := T6.injective (hR3_W hz_img) (hT_sub_W (T6.tower.outlet_subset u hu)) hEq.symm
    exact disjoint_left.mp (hTerm_disj_r345 u) (hzz ▸ hu) (Or.inr hz_img)
  have hKprot_disj_r45 : Disjoint K_prot (T6.Φ '' (r₅.surface.image ∪ r₄.surface.image)) := by
    refine hK_base.mono_right ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz_h3 : z ∈ (decL.h₃ i₁ i₂ i₃).support :=
      hz.elim (fun h5 => hsub_h4 (hR5_sub_h4 h5)) (fun h4 => hR4_sub_h3 h4)
    have hz_W : z ∈ T6.W := hz.elim (fun h5 => hR5_W h5) (fun h4 => hR4_W h4)
    refine ⟨Or.inl ⟨z, hz_h3, rfl⟩, ?_⟩
    rintro ⟨z', hz', hEq⟩
    obtain ⟨u, _, hu⟩ := mem_iUnion₂.mp hz'
    have hzz := T6.injective hz_W (hT_sub_W (T6.tower.outlet_subset u hu)) hEq.symm
    exact disjoint_left.mp (hTerm_disj_r345 u) (hzz ▸ hu) (Or.inl hz)
  have hKprot_disj_r6Reg : Disjoint K_prot (T6.Φ '' (r₆.surface.parametrization '' r₆.surface.sites.regularInterior)) := by
    refine hK_base.mono_right ?_
    rintro _ ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have hz_img : r₆.surface.parametrization x ∈ r₆.surface.image := mem_image_of_mem _ hx.1.1
    refine ⟨Or.inl ⟨_, hsub_h4 (hsub_h5 (hR6_sub_h5 hz_img)), rfl⟩, ?_⟩
    rintro ⟨z', hz', hEq⟩
    obtain ⟨u, _, hu⟩ := mem_iUnion₂.mp hz'
    have hzz := T6.injective (hR6_W hz_img) (hT_sub_W (T6.tower.outlet_subset u hu)) hEq.symm
    exact disjoint_left.mp (hTerm_disj_r6Reg u) (hzz ▸ hu) ⟨x, hx, rfl⟩
  -- Define `B_excl`, `K_pt`, `K_pl6_cpt`, `K_tor6_other`, `K_bdy_avoid`, and open `O_bdy`!
  let B_excl : Set M := (T6_all k).Φ '' ((T6_all k).tower.terminalBoundary t).support
  have hBexcl_cpt : IsCompact B_excl :=
    (isCompact_attachingCircle.image_of_continuousOn ((T6_all k).tower.terminalBoundary t).diffeoOn.cont).image_of_continuousOn
      ((T6_all k).smooth.continuousOn.mono (((T6_all k).tower.outlet_subset t).trans (subset_union_left.trans (T6_all k).base_sub)))
  have hBexcl_eq_Cbdy : C.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1} = B_excl :=
    p1bStep3_outletDisk_core_bdy_eq C
  have hFree_second : ∀ {f : TorusFactor}, IsFreeFactor .partiallyCapped f → f = .second := by
    intro f hf; cases f
    · exfalso; simp [IsFreeFactor] at hf
    · rfl
  let isSameR6Handle (q : ScaledDisk) : Prop :=
    ∃ o_t : r₆.Outlet,
      (⟨k, t⟩ : Σ m, (T6_all m).tower.Terminal) =
        ⟨l, decL.terminalToSigma.symm ⟨σ_s.1, o_t⟩⟩ ∧
      o_t.1.1.1 = q
  let K_pt : Set M :=
    ⋃ q ∈ r₆.surface.sites.sites,
      if isSameR6Handle q then
        T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q '' puncturedTorus))
      else ∅
  have hTor_cpt : ∀ q ∈ r₆.surface.sites.sites,
      IsCompact (T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q '' puncturedTorus))) := fun q hq => by
    have h1 : IsCompact (r₆.surface.sites.torusInclusion q '' puncturedTorus) :=
      isCompact_puncturedTorus.image_of_continuousOn ((r₆.surface.sites.diffeoOn_torusInclusion hq).cont.mono puncturedTorus_subset_chart)
    have h2 : r₆.surface.sites.torusInclusion q '' puncturedTorus ⊆ r₆.surface.sites.surface :=
      image_subset_iff.mpr fun t_p ht => r₆.surface.sites.torus_mem_surface hq t_p ht
    have h3 : IsCompact (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q '' puncturedTorus)) :=
      h1.image_of_continuousOn (r₆.surface.embeddingOn_parametrization.cont.mono h2)
    exact h3.image_of_continuousOn (T6.smooth.continuousOn.mono ((image_mono h2).trans hR6_W))
  have hKpt_cpt : IsCompact K_pt :=
    r₆.surface.sites.finite.isCompact_biUnion fun q hq => by split_ifs; exact hTor_cpt q hq; exact isCompact_empty
  have hKpt_disj_G : Disjoint (range G.disc.disc.core) K_pt := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hK
    obtain ⟨q, hq, hqK⟩ := mem_iUnion₂.mp hK
    split_ifs at hqK with hsame
    · obtain ⟨o_t, hkt_eq, hq_eq⟩ := hsame
      have hqt_ne_qs : q ≠ o_s.1.1.1 := by
        intro heq
        have ho_eq : o_t = o_s :=
          Subtype.ext (Prod.ext (Subtype.ext (hq_eq.trans heq))
            ((hFree_second o_t.2).trans (hFree_second o_s.2).symm))
        apply hne; rw [hkt_eq, ho_eq]
        exact Sigma.ext rfl (by simp [σ_s, o_s])
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        rcases hqK with ⟨_, ⟨_, ⟨t_p, ht_p, rfl⟩, rfl⟩, hEq⟩
        exact hG_open_own u.1 hu (hcore ▸ hEq ▸
          Or.inl ⟨_, Or.inl (hR6_T (mem_image_of_mem _ (r₆.surface.sites.torus_mem_surface hq t_p ht_p))), rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (r₆.surface.outgoingBoundary o_s.1).support :=
          htb_supp_s ▸ (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rw [(r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle] at hmem
        rcases hmem with ⟨_, ⟨v, rfl⟩, hEq1⟩
        rw [r₆.surface.circle_outgoingBoundary o_s.1] at hEq1
        rcases hqK with ⟨_, ⟨_, ⟨t_p, ht_p, rfl⟩, rfl⟩, hEq2⟩
        have h1 := T6.injective
          (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 v)).1))
          (hR6_W (mem_image_of_mem _ (r₆.surface.sites.torus_mem_surface hq t_p ht_p)))
          (hEq1.trans hEq2.symm)
        have h2 := r₆.surface.embeddingOn_parametrization.injOn
          (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 v)).1
          (r₆.surface.sites.torus_mem_surface hq t_p ht_p) h1
        have h3 := (r₆.surface.sites.torusInclusion_eq o_s.1.1.2 hq
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes o_s.1.2 v)))
          (puncturedTorus_subset_chart ht_p) h2).1
        exact hqt_ne_qs h3.symm
    · exact hqK
  let K_pl6_cpt : Set M :=
    T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.planeInclusion ''
      (closedUnitDisk ∩ r₆.surface.sites.remainingPlane (ball (0 : ℂ) (3 / 4)))))
  have hPl6_cpt : IsCompact K_pl6_cpt := by
    obtain ⟨hCpt, hSub, _⟩ := p1bStep3_plBand_compact_and_sub r₆.surface.sites
    have h1 : IsCompact (r₆.surface.sites.planeInclusion '' (closedUnitDisk ∩ r₆.surface.sites.remainingPlane (ball (0 : ℂ) (3 / 4)))) :=
      hCpt.image_of_continuousOn ((r₆.surface.sites.diffeoOn_planeInclusion).cont.mono hSub)
    have h2 : r₆.surface.sites.planeInclusion '' (closedUnitDisk ∩ r₆.surface.sites.remainingPlane (ball (0 : ℂ) (3 / 4))) ⊆ r₆.surface.sites.surface :=
      image_subset_iff.mpr fun z hz => (r₆.surface.sites.planeInclusion_mem_surface_iff (hSub hz)).mpr hz.1
    exact (h1.image_of_continuousOn (r₆.surface.embeddingOn_parametrization.cont.mono h2)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono h2).trans hR6_W))
  let K_tor6_other : Set M :=
    ⋃ q ∈ r₆.surface.sites.sites,
      if isSameR6Handle q then ∅
      else T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q '' puncturedTorus))
  have hTor6_other_cpt : IsCompact K_tor6_other :=
    r₆.surface.sites.finite.isCompact_biUnion fun q hq => by split_ifs; exact isCompact_empty; exact hTor_cpt q hq
  let K_r345 : Set M := T6.Φ '' (r₅.surface.image ∪ r₄.surface.image ∪ r₃.surface.image)
  have hKr345_cpt : IsCompact K_r345 :=
    ((r₅.surface.isCompact_image.union r₄.surface.isCompact_image).union r₃.surface.isCompact_image).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((union_subset (union_subset hR5_W hR4_W) hR3_W)))
  let K_bdy_avoid : Set M := range G.disc.disc.core ∪ K_pl6_cpt ∪ K_tor6_other ∪ K_r345
  have hKbdy_cpt : IsCompact K_bdy_avoid :=
    (((isCompact_range G.disc.disc.core.continuous).union hPl6_cpt).union hTor6_other_cpt).union hKr345_cpt
  have hBexcl_disj_Kbdy : Disjoint B_excl K_bdy_avoid := by
    rw [disjoint_union_right, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [← hBexcl_eq_Cbdy, disjoint_left]; rintro _ ⟨u, hu1, rfl⟩ ⟨y, hy⟩
      have h1 : ‖u.1‖ = 1 := hu1
      have hlt := (hCG_transv u y hy.symm).1; linarith
    · by_cases hkl : k = l
      · subst hkl
        by_cases h5 : (decL.terminalToSigma t).1 = σ_s.1
        · rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hEq⟩
          have hSub_src := (p1bStep3_plBand_compact_and_sub r₆.surface.sites).2.1 hz
          rw [hTerm_in_stage6 t] at hy
          rcases hσt : decL.terminalToSigma t with ⟨j_t, o_t⟩
          rw [hσt] at h5 hy; dsimp only at h5 hy
          cases h5
          change y ∈ (r₆.surface.outgoingBoundary o_t.1).support at hy
          rw [(r₆.surface.outgoingBoundary o_t.1).image_eq_range_circle] at hy
          obtain ⟨v, rfl⟩ := hy
          rw [r₆.surface.circle_outgoingBoundary o_t.1] at hEq
          have h1 := T6.injective
            (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_t.1.1.2 o_t.1.2 v)).1))
            (hR6_W (mem_image_of_mem _ ((r₆.surface.sites.planeInclusion_mem_surface_iff hSub_src).mpr hz.1))) hEq.symm
          have h2 := r₆.surface.embeddingOn_parametrization.injOn
            (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_t.1.1.2 o_t.1.2 v)).1
            ((r₆.surface.sites.planeInclusion_mem_surface_iff hSub_src).mpr hz.1) h1
          exact r₆.surface.sites.planeInclusion_not_mem_axisCircles hSub_src
            (h2 ▸ r₆.surface.sites.generatingCircle_axisCircles o_t.1.1.2 o_t.1.2 v)
        · rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hEq⟩
          have hz_r6 : z ∈ r₆.surface.image := by
            rcases hz with ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            exact mem_image_of_mem _ ((r₆.surface.sites.planeInclusion_mem_surface_iff
              ((p1bStep3_plBand_compact_and_sub r₆.surface.sites).2.1 hw)).mpr hw.1)
          have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset t hy)) (hR6_W hz_r6) hEq.symm
          exact disjoint_left.mp (hTerm_diff5_disj_r6 t h5) hy (hyz ▸ hz_r6)
      · exact (hC_foreign l (Ne.symm hkl)).mono (hBexcl_eq_Cbdy ▸ image_subset_range _ _)
          (by rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
              have hS := (r₆.surface.sites.planeInclusion_mem_surface_iff
                ((p1bStep3_plBand_compact_and_sub r₆.surface.sites).2.1 hz)).mpr hz.1
              exact Or.inl ⟨_, Or.inl (hR6_T (mem_image_of_mem _ hS)), rfl⟩)
    · by_cases hkl : k = l
      · subst hkl
        rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hK
        obtain ⟨q, hq, hqK⟩ := mem_iUnion₂.mp hK
        split_ifs at hqK with hsame
        · exact hqK
        · rcases hqK with ⟨_, ⟨_, ⟨t_p, ht_p, rfl⟩, rfl⟩, hEq⟩
          by_cases h5 : (decL.terminalToSigma t).1 = σ_s.1
          · rw [hTerm_in_stage6 t] at hy
            rcases hσt : decL.terminalToSigma t with ⟨j_t, o_t⟩
            rw [hσt] at h5 hy; dsimp only at h5 hy
            cases h5
            have hq_ne : o_t.1.1.1 ≠ q := fun heq => hsame ⟨o_t, by
              have ht_eq : t = decL.terminalToSigma.symm ⟨σ_s.1, o_t⟩ := by
                rw [← hσt, decL.terminalToSigma.symm_apply_apply]
              exact Sigma.ext rfl (by simpa using ht_eq), heq⟩
            change y ∈ (r₆.surface.outgoingBoundary o_t.1).support at hy
            rw [(r₆.surface.outgoingBoundary o_t.1).image_eq_range_circle] at hy
            obtain ⟨v, rfl⟩ := hy
            rw [r₆.surface.circle_outgoingBoundary o_t.1] at hEq
            have h1 := T6.injective
              (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_t.1.1.2 o_t.1.2 v)).1))
              (hR6_W (mem_image_of_mem _ (r₆.surface.sites.torus_mem_surface hq t_p ht_p))) hEq.symm
            have h2 := r₆.surface.embeddingOn_parametrization.injOn
              (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_t.1.1.2 o_t.1.2 v)).1
              (r₆.surface.sites.torus_mem_surface hq t_p ht_p) h1
            exact hq_ne (r₆.surface.sites.torusInclusion_eq o_t.1.1.2 hq
              (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes o_t.1.2 v)))
              (puncturedTorus_subset_chart ht_p) h2).1
          · have hz_r6 : r₆.surface.parametrization (r₆.surface.sites.torusInclusion q t_p) ∈ r₆.surface.image :=
              mem_image_of_mem _ (r₆.surface.sites.torus_mem_surface hq t_p ht_p)
            have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset t hy)) (hR6_W hz_r6) hEq.symm
            exact disjoint_left.mp (hTerm_diff5_disj_r6 t h5) hy (hyz ▸ hz_r6)
      · refine (hC_foreign l (Ne.symm hkl)).mono (hBexcl_eq_Cbdy ▸ image_subset_range _ _) ?_
        rintro _ hK; obtain ⟨q, hq, hqK⟩ := mem_iUnion₂.mp hK
        split_ifs at hqK
        · exact hqK.elim
        · rcases hqK with ⟨_, ⟨_, ⟨t_p, ht_p, rfl⟩, rfl⟩, rfl⟩
          exact Or.inl ⟨_, Or.inl (hR6_T (mem_image_of_mem _ (r₆.surface.sites.torus_mem_surface hq t_p ht_p))), rfl⟩
    · by_cases hkl : k = l
      · subst hkl
        rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hEq⟩
        have hz_W : z ∈ T6.W := by rcases hz with (h5 | h4) | h3; exact hR5_W h5; exact hR4_W h4; exact hR3_W h3
        have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset t hy)) hz_W hEq.symm
        exact disjoint_left.mp (hTerm_disj_r345 t) hy (hyz ▸ hz)
      · refine (hC_foreign l (Ne.symm hkl)).mono (hBexcl_eq_Cbdy ▸ image_subset_range _ _) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hzT : z ∈ T6.tower.support := by
          rcases hz with (h5 | h4) | h3
          · exact (((hR5_sub_h4 h5 |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1
          · exact ((hR4_sub_h3 h4 |> hsub_h3) |> hsub_h2) |> hsub_h1
          · exact (hR3_sub_h2 h3 |> hsub_h2) |> hsub_h1
        exact Or.inl ⟨z, Or.inl hzT, rfl⟩
  -- Construct open `O_bdy ⊇ B_excl` with `Disjoint (closure O_bdy) K_bdy_avoid`!
  obtain ⟨δ_bdy, hδbdy_pos, hδbdy_sub⟩ :=
    hBexcl_cpt.exists_cthickening_subset_open hKbdy_cpt.isClosed.isOpen_compl
      (fun x hx hK => disjoint_left.mp hBexcl_disj_Kbdy hx hK)
  let O_bdy : Set M := Metric.thickening δ_bdy B_excl
  have hObdy_o : IsOpen O_bdy := Metric.isOpen_thickening
  have hBexcl_Obdy : B_excl ⊆ O_bdy := Metric.self_subset_thickening hδbdy_pos B_excl
  have hclObdy_disj : Disjoint (closure O_bdy) K_bdy_avoid :=
    disjoint_left.mpr fun _ hx hK =>
      hδbdy_sub (Metric.closure_thickening_subset_cthickening δ_bdy B_excl hx) hK
  -- **Step 0**: Boundary-targeted normal compression of `C` so `range C₀.b.map ⊆ O_bdy`!
  obtain ⟨C₀, hC0_bdy, _, hC0_cm, hC0_core⟩ :=
    p1bStep3_outletDisk_compressNormal_bdy_into_open C hObdy_o (hBexcl_eq_Cbdy ▸ hBexcl_Obdy)
  have hC0_range : range C₀.disc.disc.core = range C.disc.disc.core := by
    ext y; simp [hC0_core]
  have hC0_gen : P1BStep2GenericCap P.orient C₀.disc :=
    ⟨C₀.dp_open, C₀.transverse, C₀.no_triple, by simpa only [hC0_core] using hC_fin⟩
  -- **Step 1**: Push ALL crossings of `C₀ ∩ G` off `G` onto `r₆.surface \ (B_excl ∪ K_pt)`!
  let Ω_sub1E : Set M := Ω_room ∩ K_ptᶜ
  have hΩ1E_o : IsOpen Ω_sub1E := hΩ_open.inter hKpt_cpt.isClosed.isOpen_compl
  have hG_Ω1E : range G.disc.disc.core ⊆ Ω_sub1E := fun x hx =>
    ⟨hG_Ω hx, disjoint_left.mp hKpt_disj_G hx⟩
  let S_rest1 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ S_caps6
  have hSrest1_sub : S_rest1 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hR4_T) hS_sib4_sub) hR5_T) hS_sib5_sub) hS_caps6_sub
  have hSrest1_cpt : IsCompact S_rest1 :=
    ((((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      r₄.surface.isCompact_image).union hS_sib4_cpt).union r₅.surface.isCompact_image).union
      hS_sib5_cpt).union hS_caps6_cpt
  let K_rest1 : Set M := T6.Φ '' S_rest1
  have hKrest1_cl : IsClosed K_rest1 := (hSrest1_cpt.image_of_continuousOn (hT_cont.mono hSrest1_sub)).isClosed
  let Z_1 : Set M := OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ O_bdy ∪ K_colL ∪ K_rest1
  have hclZ1_eq : closure Z_1 = OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ closure O_bdy ∪ K_colL ∪ K_rest1 := by
    dsimp only [Z_1]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hK_cl.closure_eq,
      hKfor_cl.closure_eq, hKcolL_cl.closure_eq, hKrest1_cl.closure_eq]
  have hG_Krest1_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_rest1}.Finite := by
    let u1 : ClosedD2 := ⟨complexToEuc2CLE_A8 (1 : ℂ),
      mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, norm_one])⟩
    refine (finite_singleton u1).subset fun u hu => ?_
    rcases hu with ⟨z, hz, hEq⟩
    have hu1 : ‖(u : Euc2)‖ = 1 := by
      by_contra hne1
      have hlt : ‖(u : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hne1
      have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own u.1 hlt (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (hSrest1_sub hz), rfl⟩)
    let w : ℂ := complexToEuc2CLE_A8.symm u.1
    have hw1 : ‖w‖ = 1 := (complexToEuc2CLE_A8_symm_norm u.1).trans hu1
    have hw_att : (w, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hw1, rfl⟩
    have hcol := G_r6.collar.self_of_nhdsSet hw_att
    have h2 : complexTwoToEuc4CLE_A8 (w, 0) = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [w, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    change T6.Φ ((r₆.surface.outgoingBoundary o_s.1).chart (w, 0)) =
      G.disc.disc.extMap (complexTwoToEuc4CLE_A8 (w, 0)) at hcol
    rw [h2, G.disc.disc.extMap_eq] at hcol
    let wu : unitCircle := ⟨w, mem_unitCircleSet.mpr hw1⟩
    have hchart_eq : (r₆.surface.outgoingBoundary o_s.1).chart (w, 0) =
        r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 wu) :=
      congrFun (r₆.surface.circle_outgoingBoundary o_s.1) wu
    have hz_eq : z = r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 wu) :=
      T6.injective (hT_sub_W (hSrest1_sub hz))
        (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)).1))
        (hEq.trans (hcol.symm.trans (congrArg T6.Φ hchart_eq)))
    rcases hz with hrest5 | hcap6
    · exfalso
      have hmem_int : z ∈ (decL.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
        rw [hz_eq]
        exact hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸
          mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)))
      exact disjoint_left.mp hS5_disj_h5 hrest5 hmem_int
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap6
      have hct : z ∈ (r₆.cap p).attachingBoundary.support :=
        r₆.contact rfl hp ▸ ⟨hz_eq ▸ mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)).1, hzp⟩
      rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
        (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
      obtain ⟨v, hv⟩ := hct
      have hEq_ov : (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).circle v =
          (r₆.surface.outgoingBoundary o_s.1).circle wu := by
        rw [hv, hz_eq, r₆.surface.circle_outgoingBoundary o_s.1]; rfl
      obtain ⟨_, h2ov⟩ := FramedSurface.outlet_overlap hEq_ov
      rw [hFree_second o_s.2] at h2ov
      have hw_eq1 : w = 1 := congrArg Subtype.val (congrArg Prod.snd h2ov).symm
      rw [mem_singleton_iff]
      apply Subtype.ext
      change u.1 = complexToEuc2CLE_A8 (1 : ℂ)
      rw [← hw_eq1]; exact (complexToEuc2CLE_A8.apply_symm_apply u.1).symm
  have hGZ1_fin : {u : ClosedD2 | G_r6.disc.disc.core u ∈ closure Z_1}.Finite := by
    rw [hclZ1_eq]
    have hsub : {u : ClosedD2 | G.disc.disc.core u ∈
        OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ closure O_bdy ∪ K_colL ∪ K_rest1} ⊆
        {u : ClosedD2 | G.disc.disc.core u ∈ K_prot} ∪ {u : ClosedD2 | G.disc.disc.core u ∈ K_rest1} := by
      intro u hu
      rcases hu with (((((hO | hK) | hF) | hOb) | hCol') | hR)
      · exact (disjoint_left.mp hG_obs (mem_range_self u) hO).elim
      · exact Or.inl hK
      · exact (disjoint_left.mp hKfor_disj_G hF (mem_range_self u)).elim
      · exact (disjoint_left.mp hclObdy_disj hOb (Or.inl (Or.inl (Or.inl (mem_range_self u))))).elim
      · exact (disjoint_left.mp hKcolL_disj_G hCol' (mem_range_self u)).elim
      · exact Or.inr hR
    exact (hK_G_fin.union hG_Krest1_fin).subset hsub
  let q_seam_s : M := T6.Φ (r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI))
  have hqSeam_s_in_G : q_seam_s ∈ range G.disc.disc.core := by
    have hmem : q_seam_s ∈ T6.Φ '' (T6.tower.terminalBoundary s).support := by
      rw [htb_supp_s, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle]
      exact ⟨_, ⟨p1bStep2_unitI, (r₆.surface.circle_outgoingBoundary o_s.1).symm ▸ rfl⟩, rfl⟩
    rw [← p1bStep3_outletDisk_core_bdy_eq G] at hmem
    rcases hmem with ⟨u, _, hEq⟩; exact ⟨u, hEq⟩
  have hqSeam_s_nclZ1 : q_seam_s ∉ closure Z_1 := by
    rw [hclZ1_eq]
    have hq_img : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI) ∈ r₆.surface.image :=
      mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1
    have hq_W : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR6_W hq_img
    have hq_T : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI) ∈ T6.tower.support :=
      ((((hR6_sub_h5 hq_img |> hsub_h5) |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1
    rintro (((((hO | hK) | hF) | hOb) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · apply disjoint_left.mp hK_base hK
      refine ⟨Or.inl ⟨_, hsub_h4 (hsub_h5 (hR6_sub_h5 hq_img)), rfl⟩, ?_⟩
      rintro ⟨z', hz', hEq⟩
      obtain ⟨u, hus, hu⟩ := mem_iUnion₂.mp hz'
      have hzz := T6.injective hq_W (hT_sub_W (T6.tower.outlet_subset u hu)) hEq.symm
      have hmem_s : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI) ∈
          (T6.tower.terminalBoundary s).support := by
        rw [htb_supp_s, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle]
        exact ⟨p1bStep2_unitI, (r₆.surface.circle_outgoingBoundary o_s.1).symm ▸ rfl⟩
      exact disjoint_left.mp (p1bStep3_terminalBoundary_pw T6.admissible T6.levels T6.uncapped_nonempty hus)
        (hzz ▸ hu) hmem_s
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hq_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inl (Or.inl (Or.inl hqSeam_s_in_G)))
    · exact disjoint_left.mp hKcolL_disj_G hCol' hqSeam_s_in_G
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest1_sub hz)) hq_W hEq
      rcases hz with hrest5 | hcap6
      · exact disjoint_left.mp hS5_disj_h5 hrest5 (hzz ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸
          mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
            (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI))))
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap6
        have hct : z ∈ (r₆.cap p).attachingBoundary.support :=
          r₆.contact rfl hp ▸ ⟨hzz ▸ hq_img, hzp⟩
        rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
          (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
        obtain ⟨v, hv⟩ := hct
        have hEq_ov : (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).circle v =
            (r₆.surface.outgoingBoundary o_s.1).circle p1bStep2_unitI := by
          rw [hv, hzz, r₆.surface.circle_outgoingBoundary o_s.1]; rfl
        obtain ⟨_, h2ov⟩ := FramedSurface.outlet_overlap hEq_ov
        rw [hFree_second o_s.2] at h2ov
        have hI1 : (Complex.I : ℂ) = 1 := congrArg Subtype.val (congrArg Prod.snd h2ov).symm
        have hre := congrArg Complex.re hI1; simp at hre
  have hqSeam_s_nC0 : q_seam_s ∉ range C₀.disc.disc.core := by
    rw [hC0_range]; rintro ⟨x, hxEq⟩
    have hmem : q_seam_s ∈ T6.Φ '' (T6.tower.terminalBoundary s).support := by
      rw [htb_supp_s, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle]
      exact ⟨_, ⟨p1bStep2_unitI, (r₆.surface.circle_outgoingBoundary o_s.1).symm ▸ rfl⟩, rfl⟩
    rw [← p1bStep3_outletDisk_core_bdy_eq G] at hmem
    rcases hmem with ⟨y, hy1, hyEq⟩
    have h1 : ‖y.1‖ = 1 := hy1
    have hlt := (hCG_transv x y (hxEq.trans hyEq.symm)).2.1
    linarith
  have hCG_nclZ1 : Disjoint (range C₀.disc.disc.core ∩ range G_r6.disc.disc.core) (closure Z_1) := by
    rw [hC0_range, hclZ1_eq, disjoint_left]
    rintro y ⟨hyC, hyG⟩ hZ
    rcases hyG with ⟨u, rfl⟩
    rcases hyC with ⟨x, hxEq⟩
    have hu_lt1 := (hCG_transv x u hxEq).2.1
    have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
      (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rcases hZ with (((((hO | hK) | hF) | hOb) | hCol') | hR)
    · exact disjoint_left.mp hG_obs (mem_range_self u) hO
    · exact disjoint_left.mp hK_disj_CG ⟨⟨x, hxEq⟩, mem_range_self u⟩ hK
    · exact disjoint_left.mp hKfor_disj_G hF (mem_range_self u)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inl (Or.inl (Or.inl (mem_range_self u))))
    · exact disjoint_left.mp hKcolL_disj_G hCol' (mem_range_self u)
    · rcases hR with ⟨z, hz, hEq⟩
      exact hG_open_own u.1 hu_lt1 (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (hSrest1_sub hz), rfl⟩)
  have hC0_init_r6 : Disjoint (range C₀.disc.disc.core) (T6.Φ '' r₆.surface.image \ B_excl) := by
    rw [hC0_range, disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨⟨z, hz, hEq⟩, hnB⟩
    have hB : C.disc.disc.core u ∈ T6.baseCarrier :=
      hEq ▸ Or.inl ⟨z, Or.inl (((((hR6_sub_h5 hz |> hsub_h5) |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩
    by_cases hkl : k = l
    · subst hkl
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hC_open_own u.1 hu (hcore ▸ hB)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        exact hnB (hBexcl_eq_Cbdy ▸ ⟨u, hu1, rfl⟩)
    · exact disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u) hB
  obtain ⟨Φ₁, C₁, O_X1, hOX1_o, hX_OX1, hΦ₁_out, hΦ₁_Z1, hΦ₁_OX1,
      _, _, hCo₁, hCo₁_pt, hGen₁, hsi₁, hgerm₁, hDisj_G1, hGood_r6⟩ :=
    p1bStep3_clear_outletDisk_crossings_to_stage6 P.orient C₀.disc r₆.surface
      T6.openW T6.smooth T6.injective T6.regular hR6_W o_s.1 hrot_s G_r6 hG_fin
      (fun u hu hP => by
        rcases hP with ⟨z, hz, hEq⟩
        exact hG_open_own u hu (hEq ▸ Or.inl ⟨z, Or.inl (((((hR6_sub_h5 hz |> hsub_h5) |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩))
      (hBexcl_Obdy.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      (disjoint_left.mpr (by exact fun _ hx => hx.2)) hΩ1E_o hG_Ω1E hObdy_o hC0_bdy
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      hGZ1_fin hqSeam_s_nclZ1 hqSeam_s_nC0
      (fun hX => disjoint_left.mp hX_disj_G hX hqSeam_s_in_G)
      hX_fin hX_disj_G
      (by change {p : ClosedD2 × ClosedD2 | C₀.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite; simpa only [hC0_core] using hCG_fin)
      (fun x y hEq => by
        rw [hC0_core x] at hEq; rw [hC0_cm]; exact hCG_transv x y hEq)
      (fun x y hEq v hv => by
        rw [hC0_core x] at hEq; rw [hC0_core v, hC0_core x] at hv; exact hCG_simple_C x y hEq v hv)
      (fun x y hEq w hw => by
        rw [hC0_core x] at hEq; exact hCG_simple_G x y hEq w hw)
      hCG_nclZ1 hC0_init_r6 hC0_gen
  -- **Step 2**: Clear ALL interior crossings on `r₆.surface \ B_excl` onto `r₅.surface`!
  let S_rest2 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪ S_sib5 ∪ S_caps6
  have hSrest2_sub : S_rest2 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hR4_T) hS_sib4_sub) hS_sib5_sub) hS_caps6_sub
  have hSrest2_cpt : IsCompact S_rest2 :=
    (((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      r₄.surface.isCompact_image).union hS_sib4_cpt).union hS_sib5_cpt).union hS_caps6_cpt
  let K_rest2 : Set M := T6.Φ '' S_rest2
  have hKrest2_cl : IsClosed K_rest2 := (hSrest2_cpt.image_of_continuousOn (hT_cont.mono hSrest2_sub)).isClosed
  let Z_2 : Set M := OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest2
  have hclZ2_eq : closure Z_2 =
      OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest2 := by
    dsimp only [Z_2]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hK_cl.closure_eq,
      hKfor_cl.closure_eq, (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest2_cl.closure_eq]
  have hZ2_no_r6Reg_base : Disjoint (OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest2)
      (T6.Φ '' (r₆.surface.parametrization '' r₆.surface.sites.regularInterior)) := by
    rw [disjoint_union_left, disjoint_union_left, disjoint_union_left, disjoint_union_left, disjoint_union_left]
    have hReg_W : r₆.surface.parametrization '' r₆.surface.sites.regularInterior ⊆ T6.W :=
      (image_mono (by exact fun _ hx => hx.1.1)).trans hR6_W
    have hReg_T : r₆.surface.parametrization '' r₆.surface.sites.regularInterior ⊆ T6.tower.support :=
      (image_mono (by exact fun _ hx => hx.1.1)).trans (((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1)
    refine ⟨⟨⟨⟨⟨hW_disj_obs.symm.mono_right (image_mono hReg_W), hKprot_disj_r6Reg⟩,
      hKfor_disj_T6.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hReg_T hz), rfl⟩)⟩, ?_⟩,
      hKcolL_disj_h1.mono_right (image_mono ((image_mono (by exact fun _ hx => hx.1.1)).trans (((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2))))⟩, ?_⟩
    · rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (hReg_T hz), rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨y, hy, hyEq⟩
        have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset s hy)) (hReg_W hz) (hyEq.trans hEq.symm)
        exact disjoint_left.mp (hTerm_disj_r6Reg s) hy (hyz ▸ hz)
    · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest2_sub hz)) (hReg_W hz') hEq.symm
      rcases hz with hrest | hc6
      · have h5in : z ∈ S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪ r₅.surface.image ∪ S_sib5 := by
          rcases hrest with ((((a | b) | c) | d) | e) | f
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl a)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr b)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr c))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr d)))
          · exact Or.inl (Or.inl (Or.inr e))
          · exact Or.inr f
        rcases hz' with ⟨x, hx, rfl⟩
        exact disjoint_left.mp hS5_disj_h5 h5in (hzz ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hScaps6_disj_r6Reg hc6 (hzz ▸ hz')
  have hPl_sub_r6Reg : r₆.surface.parametrization '' (r₆.surface.sites.planeInclusion ''
      (ball (0 : ℂ) 1 ∩ r₆.surface.sites.remainingPlane (closedDisk (3 / 4)))) ⊆
      r₆.surface.parametrization '' r₆.surface.sites.regularInterior := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hSub := (p1bStep3_plBand_compact_and_sub r₆.surface.sites).2
    have hz_src := hSub.1 (hSub.2 hz)
    exact ⟨_, ⟨(r₆.surface.sites.planeInclusion_mem_interior_iff hz_src).mpr (mem_ball_zero_iff.mp hz.1),
      r₆.surface.sites.planeInclusion_not_mem_axisCircles hz_src⟩, rfl⟩
  have hBexcl_disj_pl6 : Disjoint B_excl
      (T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ r₆.surface.sites.remainingPlane (closedDisk (3 / 4)))))) :=
    hBexcl_disj_Kbdy.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact Or.inl (Or.inl (Or.inr ⟨_, ⟨_, ⟨z, (p1bStep3_plBand_compact_and_sub r₆.surface.sites).2.2 hz, rfl⟩, rfl⟩, rfl⟩)))
  have hZ2_disj_pl6 : Disjoint (closure Z_2)
      (T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ r₆.surface.sites.remainingPlane (closedDisk (3 / 4)))))) := by
    rw [hclZ2_eq, disjoint_left]; rintro y hy hpl
    have hpl_reg := image_mono hPl_sub_r6Reg hpl
    rcases hy with (((((hO | hK) | hF) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hO))))) hpl_reg
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))) hpl_reg
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inr hF)))) hpl_reg
    · rcases hpl with ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact disjoint_left.mp hclObdy_disj hOb
        (Or.inl (Or.inl (Or.inr ⟨_, ⟨_, ⟨z, (p1bStep3_plBand_compact_and_sub r₆.surface.sites).2.2 hz, rfl⟩, rfl⟩, rfl⟩)))
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inr hG))) hpl_reg
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inr hCol')) hpl_reg
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inr hR) hpl_reg
  let q_seam_r6 : M := T6.Φ (r₅.surface.parametrization (r₅.surface.sites.generatingCircle i₅.1.1.1 i₅.1.2 p1bStep2_unitI))
  have hqSeam_r6_in_r5 : q_seam_r6 ∈ T6.Φ '' r₅.surface.image :=
    ⟨_, mem_image_of_mem _ (r₅.surface.sites.axisCircles_subset_interior
      (r₅.surface.sites.generatingCircle_axisCircles i₅.1.1.2 i₅.1.2 p1bStep2_unitI)).1, rfl⟩
  have hqSeam_r6_nB : q_seam_r6 ∉ B_excl := fun hB =>
    disjoint_left.mp hBexcl_disj_Kbdy hB (Or.inr (image_mono (subset_union_left.trans subset_union_left) hqSeam_r6_in_r5))
  have hqSeam_r6_nclZ2 : q_seam_r6 ∉ closure Z_2 := by
    rw [hclZ2_eq]
    have hq_r5 := r₅.surface.sites.axisCircles_subset_interior
      (r₅.surface.sites.generatingCircle_axisCircles i₅.1.1.2 i₅.1.2 p1bStep2_unitI)
    have hq_W : r₅.surface.parametrization (r₅.surface.sites.generatingCircle i₅.1.1.1 i₅.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR5_W (mem_image_of_mem _ hq_r5.1)
    have hq_T : r₅.surface.parametrization (r₅.surface.sites.generatingCircle i₅.1.1.1 i₅.1.2 p1bStep2_unitI) ∈ T6.tower.support :=
      (((hR5_sub_h4 (mem_image_of_mem _ hq_r5.1) |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1
    rintro ((((((hO | hK) | hF) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r45 hK (image_mono subset_union_left hqSeam_r6_in_r5)
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hq_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inr (image_mono (subset_union_left.trans subset_union_left) hqSeam_r6_in_r5))
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ huEq ▸ Or.inl ⟨_, Or.inl hq_T, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨y, hy, hyEq⟩
        have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset s hy)) hq_W (hyEq.trans huEq)
        exact disjoint_left.mp (hTerm_disj_r345 s) hy (Or.inl (Or.inl (hyz ▸ mem_image_of_mem _ hq_r5.1)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, (((hR5_sub_h4 (mem_image_of_mem _ hq_r5.1) |> hsub_h4) |> hsub_h3) |> hsub_h2), rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest2_sub hz)) hq_W hEq
      rcases hz with (h4rest | hsib5) | hcaps6
      · exact disjoint_left.mp hS4_disj_h4 h4rest
          (hzz ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r5))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hsib5
        split_ifs at hj with hji
        · have hct : z ∈ (decL.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support :=
            ha₅.contact j ▸ ⟨r₅.body (hzz ▸ mem_image_of_mem _ hq_r5.1), hj⟩
          rw [(ha₅.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₅.surface (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcaps6
        have h1 : z ∈ r₆.interiorSupport := r₆.caps rfl hp hzp
        have h3 : z ∈ (decL.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
          congrArg Tower.interiorSupport (decL.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _ h1
        exact disjoint_left.mp (ha₅.interior_disjoint i₅) h3 (r₅.body (hzz ▸ mem_image_of_mem _ hq_r5.1))
  have hTor_ok_r6 : ∀ q ∈ r₆.surface.sites.sites, ∀ t_p ∈ puncturedTorus,
      T6.Φ (r₆.surface.parametrization (r₆.surface.sites.torusInclusion q t_p)) ∉ K_pt →
      Disjoint B_excl (T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) ∧
      Disjoint (closure Z_2) (T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
    intro q hq t_p ht_p hnotK
    have hnsame : ¬ isSameR6Handle q := fun hsame =>
      hnotK (mem_iUnion₂.mpr ⟨q, hq, by simp only [hsame, ↓reduceIte]; exact ⟨_, ⟨_, ⟨t_p, ht_p, rfl⟩, rfl⟩, rfl⟩⟩)
    have hSub_k : T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))) ⊆
        K_pl6_cpt ∪ K_tor6_other := by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hsrc := (p1bStep3_openUnitSquare_sub_torusChartSource hw).1
      rcases p1bStep3_torusChartSource_sub_pt_union_pl r₆.surface.sites hq ⟨torusParam w, hsrc, rfl⟩ with hpt | hpl
      · exact Or.inr (mem_iUnion₂.mpr ⟨q, hq, by simp only [hnsame, ↓reduceIte]; exact ⟨_, ⟨_, hpt, rfl⟩, rfl⟩⟩)
      · exact Or.inl ⟨_, ⟨_, hpl, rfl⟩, rfl⟩
    have hSub_reg : T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))) ⊆
        T6.Φ '' (r₆.surface.parametrization '' r₆.surface.sites.regularInterior) := by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨hsrc, hnax⟩ := p1bStep3_openUnitSquare_sub_torusChartSource hw
      exact ⟨_, ⟨_, ⟨r₆.surface.sites.torusInclusion_mem_interior hq hsrc,
        fun h => hnax ((r₆.surface.sites.torusInclusion_axisCircles hq hsrc).mp h)⟩, rfl⟩, rfl⟩
    refine ⟨hBexcl_disj_Kbdy.mono_right (hSub_k.trans fun _ hx => by rcases hx with h | h; exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inr h)), ?_⟩
    rw [hclZ2_eq, disjoint_left]; rintro y hy htor
    rcases hy with (((((hO | hK) | hF) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hO))))) (hSub_reg htor)
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))) (hSub_reg htor)
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inr hF)))) (hSub_reg htor)
    · exact disjoint_left.mp hclObdy_disj hOb (by rcases hSub_k htor with h | h; exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inr h))
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inr hG))) (hSub_reg htor)
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inr hCol')) (hSub_reg htor)
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inr hR) (hSub_reg htor)
  have hC1_disj_r5 : Disjoint (range C₁.disc.core) (T6.Φ '' r₅.surface.image) := by
    rw [hCo₁, disjoint_left]; rintro _ ⟨y, hyC0, rfl⟩ hR5
    have hfix := hΦ₁_Z1 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inr hz))) hR5))
    have hyR5 : y ∈ T6.Φ '' r₅.surface.image := Φ₁.injective hfix.symm ▸ hR5
    rw [hC0_range] at hyC0; rcases hyC0 with ⟨u, rfl⟩
    by_cases hkl : k = l
    · subst hkl
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        rcases hyR5 with ⟨z, hz, hEq⟩
        exact hC_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl ((((hR5_sub_h4 hz |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        exact disjoint_left.mp hBexcl_disj_Kbdy (hBexcl_eq_Cbdy ▸ ⟨u, hu1, rfl⟩)
          (Or.inr (image_mono (subset_union_left.trans subset_union_left) hyR5))
    · rcases hyR5 with ⟨z, hz, hEq⟩
      exact disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
        (hEq ▸ Or.inl ⟨z, Or.inl ((((hR5_sub_h4 hz |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩)
  obtain ⟨Φ₂, C_5, O_X2, hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z2, hΦ₂_OX2,
      _, _, hCo₂, hCo₂_pt, hGen₂, hsi₂, hgerm₂, hDisj_r6_sdiff, hGood_r5⟩ :=
    p1bStep3_clear_stage6_sdiff_to_stage5 P.orient C₁ r₅.surface r₆.surface
      T6.openW T6.smooth T6.injective T6.regular hR5_W hR6_W hR56_inter i₅.1 hR56_germ
      hBexcl_cpt.isClosed hBexcl_disj_pl6 hqSeam_r6_nB
      hΩ_open ((image_mono hR6_W).trans hW_Ω) hObdy_o hC0_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      hZ2_disj_pl6 hqSeam_r6_nclZ2 hTor_ok_r6 hX_fin
      (hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR6_T hz), rfl⟩))
      hGen₁ hGood_r6 (p1bStep2_goodSurfaceHits_of_disjoint P.orient hC1_disj_r5)
  -- **Step 3**: Clear `r₅ → r₄` via compiled `p1bStep2_clear_childSurface_to_parent`!
  let S_rest3 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ S_sib4 ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6
  have hSrest3_sub : S_rest3 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hS_sib4_sub) hS_sib5_sub) hR6_T) hS_caps6_sub
  have hSrest3_cpt : IsCompact S_rest3 :=
    (((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      hS_sib4_cpt).union hS_sib5_cpt).union r₆.surface.isCompact_image).union hS_caps6_cpt
  let K_rest3 : Set M := T6.Φ '' S_rest3
  have hKrest3_cl : IsClosed K_rest3 := (hSrest3_cpt.image_of_continuousOn (hT_cont.mono hSrest3_sub)).isClosed
  let Z_3 : Set M := OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest3
  have hclZ3_eq : closure Z_3 =
      OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest3 := by
    dsimp only [Z_3]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hK_cl.closure_eq,
      hKfor_cl.closure_eq, (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest3_cl.closure_eq]
  have hZ3_disj_r5Reg : Disjoint (closure Z_3)
      (T6.Φ '' (r₅.surface.parametrization '' r₅.surface.sites.regularInterior)) := by
    rw [hclZ3_eq, disjoint_left]; rintro y hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_img : r₅.surface.parametrization x ∈ r₅.surface.image := mem_image_of_mem _ hx.1.1
    have hx_T : r₅.surface.parametrization x ∈ T6.tower.support :=
      (((hR5_sub_h4 hx_img |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1
    rcases hy with (((((hO | hK) | hF) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hW_disj_obs ⟨_, hR5_W hx_img, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r45 hK ⟨_, Or.inl hx_img, rfl⟩
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hx_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inr (mem_image_of_mem T6.Φ (Or.inl (Or.inl hx_img))))
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ huEq ▸ Or.inl ⟨_, Or.inl hx_T, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨z, hz, hzEq⟩
        have hzx := T6.injective (hT_sub_W (T6.tower.outlet_subset s hz)) (hR5_W hx_img) (hzEq.trans huEq)
        exact disjoint_left.mp (hTerm_disj_r345 s) hz (Or.inl (Or.inl (hzx ▸ hx_img)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, (((hR5_sub_h4 hx_img |> hsub_h4) |> hsub_h3) |> hsub_h2), rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzx := T6.injective (hT_sub_W (hSrest3_sub hz)) (hR5_W hx_img) hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inl (Or.inl h0))))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inl (Or.inr h1))))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inr h2)))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inr h3)
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inl (Or.inl h4)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inl (Or.inr h5)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inr h6) (hzx ▸ ⟨x, hx, rfl⟩)
  let q_seam_r5 : M := T6.Φ (r₄.surface.parametrization (r₄.surface.sites.generatingCircle i₄.1.1.1 i₄.1.2 p1bStep2_unitI))
  have hqSeam_r5_nclZ3 : q_seam_r5 ∉ closure Z_3 := by
    rw [hclZ3_eq]
    have hq_r4 := r₄.surface.sites.axisCircles_subset_interior
      (r₄.surface.sites.generatingCircle_axisCircles i₄.1.1.2 i₄.1.2 p1bStep2_unitI)
    have hq_W : r₄.surface.parametrization (r₄.surface.sites.generatingCircle i₄.1.1.1 i₄.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR4_W (mem_image_of_mem _ hq_r4.1)
    have hq_T : r₄.surface.parametrization (r₄.surface.sites.generatingCircle i₄.1.1.1 i₄.1.2 p1bStep2_unitI) ∈ T6.tower.support :=
      ((hR4_sub_h3 (mem_image_of_mem _ hq_r4.1) |> hsub_h3) |> hsub_h2) |> hsub_h1
    rintro ((((((hO | hK) | hF) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r45 hK ⟨_, Or.inr (mem_image_of_mem _ hq_r4.1), rfl⟩
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hq_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inr ⟨_, Or.inl (Or.inr (mem_image_of_mem _ hq_r4.1)), rfl⟩)
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ huEq ▸ Or.inl ⟨_, Or.inl hq_T, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨y, hy, hyEq⟩
        have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset s hy)) hq_W (hyEq.trans huEq)
        exact disjoint_left.mp (hTerm_disj_r345 s) hy (Or.inl (Or.inr (hyz ▸ mem_image_of_mem _ hq_r4.1)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, ((hR4_sub_h3 (mem_image_of_mem _ hq_r4.1) |> hsub_h3) |> hsub_h2), rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest3_sub hz)) hq_W hEq
      rcases hz with (((h3rest | hsib4) | hsib5) | hr6) | hcaps6
      · exact disjoint_left.mp hS3_disj_h3 h3rest
          (hzz ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r4))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hsib4
        split_ifs at hj with hji
        · have hct : z ∈ (decL.h₄ i₁ i₂ i₃ j).attachingBoundary.support :=
            ha₄.contact j ▸ ⟨r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1), hj⟩
          rw [(ha₄.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₄.surface (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hsib5
        split_ifs at hj with hji
        · exact disjoint_left.mp (ha₄.interior_disjoint i₄)
            (congrArg Tower.interiorSupport (decL.eq₅ i₁ i₂ i₃ i₄) ▸ ha₅.inside j hj)
            (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
        · exact hj
      · exact disjoint_left.mp (ha₄.interior_disjoint i₄)
          (congrArg Tower.interiorSupport (decL.eq₅ i₁ i₂ i₃ i₄) ▸ ha₅.inside i₅ (hR6_sub_h5 hr6))
          (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
      · exact disjoint_left.mp (ha₄.interior_disjoint i₄)
          (congrArg Tower.interiorSupport (decL.eq₅ i₁ i₂ i₃ i₄) ▸ ha₅.inside i₅
            (show z ∈ (decL.h₅ i₁ i₂ i₃ i₄ i₅).support by rw [hS_h5_eq]; exact Or.inr hcaps6))
          (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
  have hC5_disj_r34 : Disjoint (range C_5.disc.core) (T6.Φ '' (r₄.surface.image ∪ r₃.surface.image)) := by
    rw [hCo₂, hCo₁, disjoint_left]; rintro _ ⟨_, ⟨y, hyC0, rfl⟩, rfl⟩ hR34
    have hZ2_mem : Φ₂ (Φ₁ y) ∈ Z_2 := Or.inr (by
      rcases hR34 with ⟨z, hz | hz, hEq⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inr hz))), hEq⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))), hEq⟩)
    have hZ1_mem : Φ₂ (Φ₁ y) ∈ Z_1 := Or.inr (by
      rcases hR34 with ⟨z, hz | hz, hEq⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))), hEq⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))), hEq⟩)
    have hy_eq : y = Φ₂ (Φ₁ y) :=
      Φ₁.injective ((Φ₂.injective (hΦ₂_Z2 _ hZ2_mem).symm).trans (hΦ₁_Z1 _ hZ1_mem).symm)
    have hyR34 : y ∈ T6.Φ '' (r₄.surface.image ∪ r₃.surface.image) := hy_eq.symm ▸ hR34
    rw [hC0_range] at hyC0; rcases hyC0 with ⟨u, rfl⟩
    by_cases hkl : k = l
    · subst hkl
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        rcases hyR34 with ⟨z, h4 | h3, hEq⟩
        · exact hC_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (((hR4_sub_h3 h4 |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩)
        · exact hC_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl ((hR3_sub_h2 h3 |> hsub_h2) |> hsub_h1), rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        rcases hyR34 with ⟨z, h4 | h3, hEq⟩
        · exact disjoint_left.mp hBexcl_disj_Kbdy (hBexcl_eq_Cbdy ▸ ⟨u, hu1, rfl⟩) (Or.inr ⟨z, Or.inl (Or.inr h4), hEq⟩)
        · exact disjoint_left.mp hBexcl_disj_Kbdy (hBexcl_eq_Cbdy ▸ ⟨u, hu1, rfl⟩) (Or.inr ⟨z, Or.inr h3, hEq⟩)
    · rcases hyR34 with ⟨z, h4 | h3, hEq⟩
      · exact disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
          (hEq ▸ Or.inl ⟨z, Or.inl (((hR4_sub_h3 h4 |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩)
      · exact disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
          (hEq ▸ Or.inl ⟨z, Or.inl ((hR3_sub_h2 h3 |> hsub_h2) |> hsub_h1), rfl⟩)
  obtain ⟨Φ₃, C_4, O_X3, _, hOX3_o, hX_OX3, hΦ₃_out, hΦ₃_Z3, hΦ₃_OX3,
      _, _, hCo₃, hCo₃_pt, hGen₃, hsi₃, hgerm₃, hDisj_r5, hGood_r4, _, _, _, _⟩ :=
    p1bStep2_clear_childSurface_to_parent P.orient C_5 r₄.surface r₅.surface
      T6.openW T6.smooth T6.injective T6.regular hR4_W hR5_W hR45_inter i₄.1 hR45_germ
      hΩ_open ((image_mono hR5_W).trans hW_Ω) hObdy_o hC0_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      hZ3_disj_r5Reg hqSeam_r5_nclZ3 hX_fin
      (hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR5_T hz), rfl⟩))
      hGen₂ hGood_r5 (p1bStep2_goodSurfaceHits_of_disjoint P.orient
        (hC5_disj_r34.mono_right (image_mono subset_union_left)))
  -- **Step 4**: Clear `r₄ → r₃` via compiled `p1bStep2_clear_childSurface_to_parent`!
  let S_rest4 : Set complexTwoSpace :=
    S_out3 ∪ S_sib3 ∪ S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6
  have hSrest4_sub : S_rest4 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hS_sib3_sub) hS_sib4_sub) hR5_T) hS_sib5_sub) hR6_T) hS_caps6_sub
  have hSrest4_cpt : IsCompact S_rest4 :=
    (((((hS_out3_cpt.union hS_sib3_cpt).union hS_sib4_cpt).union
      r₅.surface.isCompact_image).union hS_sib5_cpt).union r₆.surface.isCompact_image).union hS_caps6_cpt
  let K_rest4 : Set M := T6.Φ '' S_rest4
  have hKrest4_cl : IsClosed K_rest4 := (hSrest4_cpt.image_of_continuousOn (hT_cont.mono hSrest4_sub)).isClosed
  let Z_4 : Set M := OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest4
  have hclZ4_eq : closure Z_4 =
      OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest4 := by
    dsimp only [Z_4]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hK_cl.closure_eq,
      hKfor_cl.closure_eq, (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest4_cl.closure_eq]
  have hZ4_disj_r4Reg : Disjoint (closure Z_4)
      (T6.Φ '' (r₄.surface.parametrization '' r₄.surface.sites.regularInterior)) := by
    rw [hclZ4_eq, disjoint_left]; rintro y hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_img : r₄.surface.parametrization x ∈ r₄.surface.image := mem_image_of_mem _ hx.1.1
    have hx_T : r₄.surface.parametrization x ∈ T6.tower.support :=
      ((hR4_sub_h3 hx_img |> hsub_h3) |> hsub_h2) |> hsub_h1
    rcases hy with (((((hO | hK) | hF) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hW_disj_obs ⟨_, hR4_W hx_img, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r45 hK ⟨_, Or.inr hx_img, rfl⟩
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hx_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inr ⟨_, Or.inl (Or.inr hx_img), rfl⟩)
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ huEq ▸ Or.inl ⟨_, Or.inl hx_T, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨z, hz, hzEq⟩
        have hzx := T6.injective (hT_sub_W (T6.tower.outlet_subset s hz)) (hR4_W hx_img) (hzEq.trans huEq)
        exact disjoint_left.mp (hTerm_disj_r345 s) hz (Or.inl (Or.inr (hzx ▸ hx_img)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, ((hR4_sub_h3 hx_img |> hsub_h3) |> hsub_h2), rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzx := T6.injective (hT_sub_W (hSrest4_sub hz)) (hR4_W hx_img) hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS3_disj_h3 (Or.inl (Or.inl h0))
          (hzx ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS3_disj_h3 (Or.inr h1)
          (hzx ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inl (Or.inl h2)))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inl (Or.inr h3)))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inr h4))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inr h5)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inr h6) (hzx ▸ ⟨x, hx, rfl⟩)
  let q_seam_r4 : M := T6.Φ (r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 p1bStep2_unitI))
  have hqSeam_r4_nclZ4 : q_seam_r4 ∉ closure Z_4 := by
    rw [hclZ4_eq]
    have hq_ax := r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 p1bStep2_unitI
    have hq_r3 := r₃.surface.sites.axisCircles_subset_interior hq_ax
    have hq_W : r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR3_W (mem_image_of_mem _ hq_r3.1)
    have hq_T : r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 p1bStep2_unitI) ∈ T6.tower.support :=
      (hR3_sub_h2 (mem_image_of_mem _ hq_r3.1) |> hsub_h2) |> hsub_h1
    rintro ((((((hO | hK) | hF) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r3ax hK ⟨_, ⟨_, hq_ax, rfl⟩, rfl⟩
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hq_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inr ⟨_, Or.inr (mem_image_of_mem _ hq_r3.1), rfl⟩)
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ huEq ▸ Or.inl ⟨_, Or.inl hq_T, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨y, hy, hyEq⟩
        have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset s hy)) hq_W (hyEq.trans huEq)
        exact disjoint_left.mp (hTerm_disj_r345 s) hy (Or.inr (hyz ▸ mem_image_of_mem _ hq_r3.1))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, (hR3_sub_h2 (mem_image_of_mem _ hq_r3.1) |> hsub_h2), rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest4_sub hz)) hq_W hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hSout3_disj_h2 h0
          (hzz ▸ hR3_int_sub_h2 (r₃.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r3))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h1
        split_ifs at hj with hji
        · have hct : z ∈ (decL.h₃ i₁ i₂ j).attachingBoundary.support :=
            ha₃.contact j ▸ ⟨r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1), hj⟩
          rw [(ha₃.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₃.surface (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h2
        split_ifs at hj with hji
        · exact disjoint_left.mp (ha₃.interior_disjoint i₃)
            (congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ha₄.inside j hj)
            (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
        · exact hj
      · exact disjoint_left.mp (ha₃.interior_disjoint i₃)
          (congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄ (hR5_sub_h4 h3))
          (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h4
        split_ifs at hj with hji
        · exact disjoint_left.mp (ha₃.interior_disjoint i₃)
            (congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄
              (congrArg Tower.support (decL.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ j hj))
            (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
        · exact hj
      · exact disjoint_left.mp (ha₃.interior_disjoint i₃)
          (congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄ (hsub_h5 (hR6_sub_h5 h5)))
          (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
      · exact disjoint_left.mp (ha₃.interior_disjoint i₃)
          (congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄
            (hsub_h5 (show z ∈ (decL.h₅ i₁ i₂ i₃ i₄ i₅).support by rw [hS_h5_eq]; exact Or.inr h6)))
          (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
  have hC4_disj_r3 : Disjoint (range C_4.disc.core) (T6.Φ '' r₃.surface.image) := by
    rw [hCo₃, disjoint_left]; rintro _ ⟨y, hyC5, rfl⟩ hR3
    have hZ3_mem : Φ₃ y ∈ Z_3 := Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))) hR3)
    have hyR3 : y ∈ T6.Φ '' r₃.surface.image := Φ₃.injective (hΦ₃_Z3 _ hZ3_mem).symm ▸ hR3
    exact disjoint_left.mp (hC5_disj_r34.mono_right (image_mono subset_union_right)) hyC5 hyR3
  obtain ⟨Φ₄, C₂_cap, O_X4, _, hOX4_o, hX_OX4, hΦ₄_out, hΦ₄_Z4, hΦ₄_OX4,
      _, _, hCo₄, hCo₄_pt, hGen₄, hsi₄, hgerm₄, hDisj_r4, hGood_r3, _, _, _, _⟩ :=
    p1bStep2_clear_childSurface_to_parent P.orient C_4 r₃.surface r₄.surface
      T6.openW T6.smooth T6.injective T6.regular hR3_W hR4_W hR34_inter i₃.1 hR34_germ
      hΩ_open ((image_mono hR4_W).trans hW_Ω) hObdy_o hC0_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      hZ4_disj_r4Reg hqSeam_r4_nclZ4 hX_fin
      (hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR4_T hz), rfl⟩))
      hGen₃ hGood_r4 (p1bStep2_goodSurfaceHits_of_disjoint P.orient hC4_disj_r3)
  -- **Step 5**: Compose `Φ_all := ((Φ₁.trans Φ₂).trans Φ₃).trans Φ₄`, package `C₂`, and verify ALL 12 invariants!
  let Φ_all : SmoothDiffeo4D M := ((Φ₁.trans Φ₂).trans Φ₃).trans Φ₄
  let O_X : Set M := O_X1 ∩ O_X2 ∩ O_X3 ∩ O_X4
  have hOX_o : IsOpen O_X := ((hOX1_o.inter hOX2_o).inter hOX3_o).inter hOX4_o
  have hX_OX : X_keep ⊆ O_X :=
    subset_inter (subset_inter (subset_inter hX_OX1 (subset_union_left.trans hX_OX2))
      (subset_union_left.trans hX_OX3)) (subset_union_left.trans hX_OX4)
  have hΦ_out : ∀ x ∉ Ω_room, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_out x (fun h => hx h.1), hΦ₂_out x hx, hΦ₃_out x hx, hΦ₄_out x hx]
  have hΦ_OX : ∀ x ∈ O_X, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_OX1 x hx.1.1.1, hΦ₂_OX2 x hx.1.1.2, hΦ₃_OX3 x hx.1.2, hΦ₄_OX4 x hx.2]
  have hΦ_Kprot : ∀ x ∈ K_prot, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
      hΦ₂_Z2 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))),
      hΦ₃_Z3 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))),
      hΦ₄_Z4 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))]
  have hΦ_obs : ∀ x ∈ OG.obstacleWExt, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
      hΦ₂_Z2 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))),
      hΦ₃_Z3 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))),
      hΦ₄_Z4 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))))]
  have hΦ_for : ∀ x ∈ K_foreign_l, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inl (Or.inr hx)))),
      hΦ₂_Z2 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
      hΦ₃_Z3 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
      hΦ₄_Z4 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))]
  have hΦ_Obdy : ∀ x ∈ O_bdy, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inr hx))),
      hΦ₂_Z2 x (Or.inl (Or.inl (Or.inl (Or.inr hx)))),
      hΦ₃_Z3 x (Or.inl (Or.inl (Or.inl (Or.inr hx)))),
      hΦ₄_Z4 x (Or.inl (Or.inl (Or.inl (Or.inr hx))))]
  have hΦ_colL : ∀ x ∈ K_colL, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_Z1 x (Or.inl (Or.inr hx)),
      hΦ₂_Z2 x (Or.inl (Or.inr hx)),
      hΦ₃_Z3 x (Or.inl (Or.inr hx)),
      hΦ₄_Z4 x (Or.inl (Or.inr hx))]
  have hΦ_alwaysRest : ∀ x ∈ T6.Φ '' (S_out3 ∪ S_sib3 ∪ S_sib4 ∪ S_sib5 ∪ S_caps6), Φ_all x = x := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z ∈ S_rest1 := by
      rcases hz with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have h2 : z ∈ S_rest2 := by
      rcases hz with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have h3 : z ∈ S_rest3 := by
      rcases hz with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    have h4 : z ∈ S_rest4 := by
      rcases hz with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ (T6.Φ z)))) = T6.Φ z
    rw [hΦ₁_Z1 _ (Or.inr ⟨z, h1, rfl⟩), hΦ₂_Z2 _ (Or.inr ⟨z, h2, rfl⟩),
      hΦ₃_Z3 _ (Or.inr ⟨z, h3, rfl⟩), hΦ₄_Z4 _ (Or.inr ⟨z, h4, rfl⟩)]
  have hCo_all_pt : ∀ u : Euc2, discCoreMap4D C₂_cap.disc u = Φ_all (discCoreMap4D C.disc.disc u) := fun u => by
    change discCoreMap4D C₂_cap.disc u = Φ₄ (Φ₃ (Φ₂ (Φ₁ (discCoreMap4D C.disc.disc u))))
    rw [hCo₄_pt u, hCo₃_pt u, hCo₂_pt u, hCo₁_pt u, hC0_cm]
  have hC₂_core_pt : ∀ u : ClosedD2, C₂_cap.disc.core u = Φ_all (C.disc.disc.core u) := fun u => by
    rw [← discCoreMap4D_eq_core C₂_cap.disc u, hCo_all_pt u.1, discCoreMap4D_eq_core C.disc.disc u]
  have hC₂_range : range C₂_cap.disc.core = Φ_all '' range C.disc.disc.core := by
    ext y; constructor
    · rintro ⟨u, rfl⟩; exact ⟨C.disc.disc.core u, mem_range_self u, (hC₂_core_pt u).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, hC₂_core_pt u⟩
  let C₂ : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6_all k).tower.terminalBoundary t) (T6_all k).Φ ((T6_all k).D_o t) ((T6_all k).U_mod t) := {
    b := C₀.b
    disc := C₂_cap
    dp_open := hGen₄.dp_open
    transverse := hGen₄.transverse
    no_triple := hGen₄.no_triple
    balanced := hsi₄.trans (hsi₃.trans (hsi₂.trans (hsi₁.trans C₀.balanced)))
    collar := C₀.collar.trans (hgerm₁.symm.trans (hgerm₂.symm.trans (hgerm₃.symm.trans hgerm₄.symm)))
    D_diffeo := C₀.D_diffeo
    D_germ := C₀.D_germ
    model_open := C₀.model_open
    model_disk := C₀.model_disk
  }
  have hC₂_disj_G : Disjoint (range C₂.disc.disc.core) (range G.disc.disc.core) := by
    change Disjoint (range C₂_cap.disc.core) (range G.disc.disc.core)
    rw [hCo₄, hCo₃, hCo₂, disjoint_left]; rintro _ ⟨_, ⟨_, ⟨y, hyC1, rfl⟩, rfl⟩, rfl⟩ hG
    have hZ4 : Φ₄ (Φ₃ (Φ₂ y)) ∈ Z_4 := Or.inl (Or.inl (Or.inr hG))
    have hZ3 : Φ₄ (Φ₃ (Φ₂ y)) ∈ Z_3 := Or.inl (Or.inl (Or.inr hG))
    have hZ2 : Φ₄ (Φ₃ (Φ₂ y)) ∈ Z_2 := Or.inl (Or.inl (Or.inr hG))
    have hyG : y ∈ range G.disc.disc.core :=
      (Φ₂.injective (Φ₃.injective (Φ₄.injective (hΦ₄_Z4 _ hZ4).symm |> fun h => h.trans (hΦ₃_Z3 _ hZ3).symm) |>
        fun h => h.trans (hΦ₂_Z2 _ hZ2).symm)) ▸ hG
    exact disjoint_left.mp hDisj_G1 hyC1 hyG
  have hC₂_disj_r6_sdiff : Disjoint (range C₂.disc.disc.core) (T6.Φ '' r₆.surface.image \ B_excl) := by
    change Disjoint (range C₂_cap.disc.core) (T6.Φ '' r₆.surface.image \ B_excl)
    rw [hCo₄, hCo₃, disjoint_left]; rintro _ ⟨_, ⟨y, hyC5, rfl⟩, rfl⟩ ⟨hR6, hnB⟩
    have hZ4 : Φ₄ (Φ₃ y) ∈ Z_4 := Or.inr (image_mono (fun z hz => Or.inl (Or.inr hz)) hR6)
    have hZ3 : Φ₄ (Φ₃ y) ∈ Z_3 := Or.inr (image_mono (fun z hz => Or.inl (Or.inr hz)) hR6)
    have hy_eq : y = Φ₄ (Φ₃ y) := Φ₃.injective ((Φ₄.injective (hΦ₄_Z4 _ hZ4).symm).trans (hΦ₃_Z3 _ hZ3).symm)
    exact disjoint_left.mp hDisj_r6_sdiff hyC5 ⟨hy_eq.symm ▸ hR6, hy_eq.symm ▸ hnB⟩
  have hC₂_disj_r5 : Disjoint (range C₂.disc.disc.core) (T6.Φ '' r₅.surface.image) := by
    change Disjoint (range C₂_cap.disc.core) (T6.Φ '' r₅.surface.image)
    rw [hCo₄, disjoint_left]; rintro _ ⟨y, hyC4, rfl⟩ hR5
    have hZ4 : Φ₄ y ∈ Z_4 := Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inr hz)))) hR5)
    exact disjoint_left.mp hDisj_r5 hyC4 (Φ₄.injective (hΦ₄_Z4 _ hZ4).symm ▸ hR5)
  have hC₂_disj_obs : Disjoint (range C₂.disc.disc.core) OG.obstacleWExt := by
    change Disjoint (range C₂_cap.disc.core) OG.obstacleWExt
    rw [hC₂_range, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hO
    exact disjoint_left.mp hC_obs hyC (Φ_all.injective (hΦ_obs _ hO).symm ▸ hO)
  have hC₂_T6_diff_implies_bdy : ∀ u : ClosedD2,
      C₂.disc.disc.core u ∈ T6.baseCarrier \ T6.Φ '' r₃.surface.image →
      C₂.disc.disc.core u ∈ B_excl ∧ k = l ∧ ‖(u : Euc2)‖ = 1 := by
    intro u ⟨huB, hu_nr3⟩
    have hu_in_Bexcl : C₂.disc.disc.core u ∈ B_excl := by
      rcases huB with ⟨z, hzT | hzL, hEq⟩ | hcol
      · rw [hT_split] at hzT
        rcases hzT with (((((((h_o3 | h_r3) | h_s3) | h_r4) | h_s4) | h_r5) | h_s5) | h_r6) | h_c6
        · have hfix := hΦ_alwaysRest _ ⟨z, Or.inl (Or.inl (Or.inl (Or.inl h_o3))), rfl⟩
          have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inl (hS_out3_sub h_o3), rfl⟩)).elim
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
              rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
              exact hB
          · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
              (hCu ▸ Or.inl ⟨z, Or.inl (hS_out3_sub h_o3), rfl⟩)).elim
        · exact (hu_nr3 ⟨z, h_r3, hEq⟩).elim
        · have hfix := hΦ_alwaysRest _ ⟨z, Or.inl (Or.inl (Or.inl (Or.inr h_s3))), rfl⟩
          have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inl (hS_sib3_sub h_s3), rfl⟩)).elim
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
              rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
              exact hB
          · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
              (hCu ▸ Or.inl ⟨z, Or.inl (hS_sib3_sub h_s3), rfl⟩)).elim
        · exact (disjoint_left.mp hDisj_r4 (mem_range_self u) ⟨z, h_r4, hEq⟩).elim
        · have hfix := hΦ_alwaysRest _ ⟨z, Or.inl (Or.inl (Or.inr h_s4)), rfl⟩
          have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inl (hS_sib4_sub h_s4), rfl⟩)).elim
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
              rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
              exact hB
          · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
              (hCu ▸ Or.inl ⟨z, Or.inl (hS_sib4_sub h_s4), rfl⟩)).elim
        · exact (disjoint_left.mp hC₂_disj_r5 (mem_range_self u) ⟨z, h_r5, hEq⟩).elim
        · have hfix := hΦ_alwaysRest _ ⟨z, Or.inl (Or.inr h_s5), rfl⟩
          have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inl (hS_sib5_sub h_s5), rfl⟩)).elim
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
              rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
              exact hB
          · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
              (hCu ▸ Or.inl ⟨z, Or.inl (hS_sib5_sub h_s5), rfl⟩)).elim
        · by_contra hnB
          exact disjoint_left.mp hC₂_disj_r6_sdiff (mem_range_self u) ⟨⟨z, h_r6, hEq⟩, hnB⟩
        · have hfix := hΦ_alwaysRest _ ⟨z, Or.inr h_c6, rfl⟩
          have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inl (hS_caps6_sub h_c6), rfl⟩)).elim
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
              rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
              exact hB
          · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
              (hCu ▸ Or.inl ⟨z, Or.inl (hS_caps6_sub h_c6), rfl⟩)).elim
      · have hfix := hΦ_colL _ (Or.inr ⟨z, hzL, rfl⟩)
        have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
        by_cases hkl : k = l
        · subst hkl
          by_cases hu1 : ‖(u : Euc2)‖ < 1
          · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
              (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
            exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inr hzL, rfl⟩)).elim
          · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
            have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
            rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
            exact hB
        · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
            (hCu ▸ Or.inl ⟨z, Or.inr hzL, rfl⟩)).elim
      · have hfix := hΦ_colL _ (Or.inl hcol)
        have hCu : C.disc.disc.core u = C₂.disc.disc.core u :=
          Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)
        by_cases hkl : k = l
        · subst hkl
          by_cases hu1 : ‖(u : Euc2)‖ < 1
          · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
              (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
            exact (hC_open_own u.1 hu1 (hcore ▸ hCu.symm ▸ Or.inr hcol)).elim
          · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
            have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
            exact hCu ▸ hB
        · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u) (hCu.symm ▸ Or.inr hcol)).elim
    have hB_sub_C : B_excl ⊆ range C.disc.disc.core := hBexcl_eq_Cbdy ▸ image_subset_range _ _
    have hkl : k = l := by
      by_contra hne_kl
      exact disjoint_left.mp (hC_foreign l (Ne.symm hne_kl)) (hB_sub_C hu_in_Bexcl) huB
    have hu1 : ‖(u : Euc2)‖ = 1 := by
      by_contra hne1
      have hlt : ‖(u : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hne1
      have hfix := hΦ_Obdy _ (hBexcl_Obdy hu_in_Bexcl)
      have hCu : C.disc.disc.core u = C₂.disc.disc.core u :=
        Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)
      have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hC_open_own u.1 hlt (hcore ▸ hCu.symm ▸ hkl ▸ huB)
    exact ⟨hu_in_Bexcl, hkl, hu1⟩
  have hC₂_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
        (T6_all k).baseCarrier \ (T6_all l).Φ '' r₃.surface.image := by
    intro u hu hmem
    let ucl : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have hcore : C₂.disc.disc.core ucl = C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
      (C₂.disc.disc.extMap_eq (ucl, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    by_cases hkl : k = l
    · subst hkl
      have h1 := (hC₂_T6_diff_implies_bdy ucl (hcore.symm ▸ hmem)).2.2
      change ‖u‖ = 1 at h1; linarith
    · have hfix := hΦ_for _ (mem_iUnion.mpr ⟨⟨k, hkl⟩, hmem.1⟩)
      have hCu : C.disc.disc.core ucl = C₂.disc.disc.core ucl :=
        Φ_all.injective ((hC₂_core_pt ucl).symm.trans (hcore.symm ▸ hfix).symm)
      have hcoreC : C.disc.disc.core ucl = C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
        (C.disc.disc.extMap_eq (ucl, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hC_open_own u hu (hcoreC ▸ hCu.symm ▸ hcore.symm ▸ hmem.1)
  have hC₂_foreign : ∀ m, m ≠ k →
      Disjoint (range C₂.disc.disc.core)
        ((T6_all m).baseCarrier \ (T6_all l).Φ '' r₃.surface.image) := by
    intro m hmk; rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
    by_cases hml : m = l
    · subst hml
      exact hmk (hC₂_T6_diff_implies_bdy u hmem).2.1.symm
    · have hfix := hΦ_for _ (mem_iUnion.mpr ⟨⟨m, hml⟩, hmem.1⟩)
      have hCu : C.disc.disc.core u = C₂.disc.disc.core u :=
        Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)
      exact disjoint_left.mp (hC_foreign m hmk) (mem_range_self u) (hCu.symm ▸ hmem.1)
  refine ⟨C₂, O_X, hC₂_disj_G, hGen₄.dp_fin, hGood_r3, hC₂_open_own, hC₂_foreign, hC₂_disj_obs,
    ?_, ?_, ?_, hOX_o, hX_OX, ?_, ?_⟩
  · rintro y ⟨u, rfl⟩
    by_cases hyC : C₂.disc.disc.core u ∈ range C.disc.disc.core
    · exact Or.inl hyC
    · right
      refine ⟨?_, ?_⟩
      · by_contra hnΩ
        have hfix := hΦ_out _ hnΩ
        have hCu : C.disc.disc.core u = C₂.disc.disc.core u :=
          Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)
        exact hyC ⟨u, hCu⟩
      · rintro ((hK | ⟨hm, hnr3⟩) | hO)
        · have hfix := hΦ_Kprot _ hK
          exact hyC ⟨u, Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)⟩
        · obtain ⟨m, hBm⟩ := mem_iUnion.mp hm
          by_cases hml : m = l
          · subst hml
            have hB := (hC₂_T6_diff_implies_bdy u ⟨hBm, hnr3⟩).1
            exact hyC ((hBexcl_eq_Cbdy ▸ image_subset_range _ _ : B_excl ⊆ range C.disc.disc.core) hB)
          · have hfix := hΦ_for _ (mem_iUnion.mpr ⟨⟨m, hml⟩, hBm⟩)
            exact hyC ⟨u, Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)⟩
        · exact disjoint_left.mp hC₂_disj_obs (mem_range_self u) hO
  · change range C₂_cap.disc.core ∩ K_prot = range C.disc.disc.core ∩ K_prot
    rw [hC₂_range]; ext y; constructor
    · rintro ⟨⟨a, haC, rfl⟩, hK⟩
      exact ⟨Φ_all.injective (hΦ_Kprot _ hK).symm ▸ haC, hK⟩
    · rintro ⟨hyC, hK⟩
      exact ⟨⟨y, hyC, hΦ_Kprot y hK⟩, hK⟩
  · intro u hK
    exact (Φ_all.injective ((hC₂_core_pt u).symm.trans (hΦ_Kprot _ hK).symm)).symm
  · intro u hu
    rcases hu with hC | hC2
    · exact (hC₂_core_pt u).trans (hΦ_OX _ hC)
    · exact (Φ_all.injective ((hC₂_core_pt u).symm.trans (hΦ_OX _ hC2).symm)).symm
  · intro u hOX
    exact (Filter.EventuallyEq.of_eq (funext hCo_all_pt)).trans
      (p1bStep2_diffeo_ev_eq_at C.disc Φ_all hOX_o hΦ_OX hOX)

end P181PushDownDriver

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181_pushOff_and_pushDown_to_stage3
