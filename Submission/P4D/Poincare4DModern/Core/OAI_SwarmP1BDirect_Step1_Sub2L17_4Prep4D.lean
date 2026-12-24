import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Hop25B4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub2aExtDual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_SymPushOff_Grope4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1A — Sublemma 1A.2b: Exact Lemma 17.4 Contraction & A-off-B Push-Off
(`OAI_SwarmP1BDirect_Step1_Sub2L17_4Prep4D`)

Starting from `F : Step1ABipGropeFamily D (a + 1) 1 flipped rA rB` (`rB ≤ rA`,
`2 * (8 * rA + 3 * rB + 5) + 1 ≤ 25_000_000_000`), runs:
1. Frozen `step1A_sub2_standardize_avoidDual` (`48623`) & `step1A_sub2_prepare_exterior_avoidDual` (`51029`).
2. `step1_multiGrope_contract_and_pushOff` contracting all exterior `T_ext h` → `Δ_ext h` (`0` hops,
   inside `step1HopRoom D rA h.1`) while simultaneously pushing BOTH `C_A0` (`rA → 3*rA + 1`) and
   `C_B0` (`rB → rB1 := rB + 2*rA + 1`) completely off `⋃ h, range (Δ_ext h).disc.framing`.
3. `step1_countable_tripleFree_caps` on `C_A1 ⊕ C_B1` (0 hops, keeping `openCaps` clear of all bodies,
   `step1DualUnion D`, `D_ext`, and `Δ_ext`).
4. `step1_countable_push_A_off_B` pushing `C_A1t` off `C_B1t` (`3*rA + 1 → rA2 := 7*rA + 2*rB + 4`),
   with `V_pushB` excluding `⋃ h, bodyCarrier (G_kept h)` so open A-caps stay body-clear.
5. `step1_countable_tripleFree_caps` on `C_A2_raw` (0 hops) for `selfFin` and `pairFin`.
6. Builds `Step1AL17_4PreAlignExact D a flipped rA rB` (keeping `O_SB h ⊆ step1HopRoom D rB h.1`,
   `D_ext/Δ_ext ⊆ step1HopRoom D rA h.1`, `childB ⊆ step1HopRoom D rB1 h.1`, `C_A2 ⊆ step1HopRoom D rA2 α.1.1`,
   and full cross-index `hOpenCapsB`) directly feeding `step1_caps_align_transverse_to_SB_family`
   (`45910`) + `step1_l17_4_tube_aligned_caps_off_bases` (`48072`) in `Sub2L17_4Close4D`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section Sub2bPrep

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Exact pre-alignment bundle for BKKPR Lemma 17.4 with `C_B` pushed off `Δ_ext` into
`rB1 := rB + 2 * rA + 1`, `C_A2` in `rA2 := 7 * rA + 2 * rB + 4`, `S_B`/`O_SB` still in `rB`,
and explicit cross-index `hOpenCapsB`. -/
structure Step1AL17_4PreAlignExact (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ) where
  G_std : ∀ k : OG.κ, SmoothModelAsymGrope4D (OG.b_W k) (a + 1) 1
  stage_eq : ∀ k, (G_std k).stage = step1StageFor D flipped k
  body_pw : Pairwise fun k₁ k₂ => Disjoint (G_std k₁).bodyCarrier (G_std k₂).bodyCarrier
  hOpenCapsB : ∀ k₁ k₂ : OG.κ, Disjoint (G_std k₁).openCapsBCarrier (G_std k₂).bodyCarrier
  hZstage_cl : IsClosed (⋃ k : OG.κ, (G_std k).stage.toThickened.thickening)
  Λ_B : ∀ k, Fin (G_std k).stage.toThickened.genus → ℝ
  hΛB0 : ∀ k j, 0 < Λ_B k j
  ε_ext : (Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) → ℝ
  δ_B' : (Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) → ℝ
  hε0 : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), 0 < ε_ext h
  hδB'32 : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), δ_B' h ≤ 1 / 32
  b_ext : (Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) → FramedDiskBoundary M OG.obstacleW
  G_kept : ∀ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus,
    SmoothModelGrope4D ((G_std h.1).stage.toThickened.basisA h.2) (a + 1)
  T_ext : ∀ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus, SmoothModelGrope4D (b_ext h) (a + 1)
  D_ext : ∀ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus, SmoothCap4D (b_ext h)
  Δ_ext : ∀ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus, SmoothCap4D (b_ext h)
  hT_inter_D : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (T_ext h) ∩ Set.range (D_ext h).disc.framing = Set.range (b_ext h).map
  hD_inj : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.InjOn (D_ext h).disc.framing Set.univ
  hD_sub_W : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range (D_ext h).disc.framing ⊆ step1HopRoom D rA h.1
  hΔ_sub_W : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range (Δ_ext h).disc.framing ⊆ step1HopRoom D rA h.1
  hD_disj_otherSB : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), h₁ ≠ h₂ →
    Disjoint (Set.range (D_ext h₁).disc.framing) ((G_std h₂.1).childB h₂.2).stage.toThickened.thickening
  hD_disj_tor : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (l : Fin ((G_std h.1).childB h.2).stage.toThickened.genus),
    Disjoint (Set.range (D_ext h).disc.framing)
      (((G_std h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D)
  hD_eq : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) (p : StandardHandle),
    (D_ext h).disc.framing p =
      (G_std h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε_ext h) (gropeShiftBound (a + 1))
        (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (handleToEuc4 p)))
  hD_hits : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
    let S_B := ((G_std h.1).childB h.2).stage
    let u_h := extMeridHitPt (ε_ext h) (Λ_B h.1 h.2) (Real.sin (gropeShiftBound (a + 1)) / 8) s
    let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
    1 - δ_B' h < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
    (D_ext h).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
    (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface → (D_ext h).disc.framing (x, v_s) = y →
      x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
    IsManifoldTransverseAt 4
      (fun x : Euc2 => (G_std h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε_ext h) (gropeShiftBound (a + 1))
        (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h
  hΔ_open_disj_D : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint ((Δ_ext h).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range (D_ext h).disc.framing)
  hΔ_disj_SB : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (Δ_ext h₁).disc.framing)
      ((G_std h₂.1).childB h₂.2).stage.toThickened.thickening
  hGk_body_sub : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ SmoothModelGrope4D.bodyCarrier ((G_std h.1).childA h.2)
  hGk_sub_hop : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ step1HopRoom D rA h.1
  hChildB_sub_hop : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    SmoothModelGrope4D.carrier ((G_std h.1).childB h.2) ⊆ step1HopRoom D (rB + 2 * rA + 1) h.1
  hDual_Gk : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (step1DualUnion D) (SmoothModelGrope4D.bodyCarrier (G_kept h))
  hDual_B : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((G_std h.1).childB h.2))
  O_SB : (Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) → Set M
  Z_fix : (Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) → Set M
  Z_forb : Set M
  hZforb_cl : IsClosed Z_forb
  hZforb_dual : step1DualUnion D ⊆ Z_forb
  hZforb_Gk : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ Z_forb
  hZforb_CBcore : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (l : Fin ((G_std h.1).childB h.2).stage.toThickened.genus),
    Set.range (((G_std h.1).childB h.2).childA l).disc.core ∪
      Set.range (((G_std h.1).childB h.2).childB l).disc.core ⊆ Z_forb
  hZforb_disj_core : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint Z_forb ((G_std h.1).childB h.2).stage.toThickened.coreSurface
  hOSB_open : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), IsOpen (O_SB h)
  hOSB_th : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    ((G_std h.1).childB h.2).stage.toThickened.thickening ⊆ O_SB h
  hOSB_sub_hop : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    O_SB h ⊆ step1HopRoom D rB h.1
  hOSB_pw : Pairwise fun h₁ h₂ => Disjoint (O_SB h₁) (O_SB h₂)
  hOSB_K : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), Disjoint (O_SB h) OG.obstacleW
  hOSB_lf : LocallyFinite O_SB
  hZfix_cl : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), IsClosed (Z_fix h)
  hZfix_bSB : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range ((G_std h.1).stage.toThickened.basisB h.2).map ⊆ Z_fix h
  hZfix_torInt : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (l : Fin ((G_std h.1).childB h.2).stage.toThickened.genus),
    Disjoint (Z_fix h) (((G_std h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4DInt)
  hZfix_torCore : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (l : Fin ((G_std h.1).childB h.2).stage.toThickened.genus),
    Disjoint (((G_std h.1).childB h.2).stage.torusMap l '' modelPuncturedTorusCore) (Z_fix h)
  hZfix_forb : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), Z_forb ⊆ Z_fix h
  hZfix_stage : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) (k : OG.κ),
    (G_std k).stage.toThickened.thickening ⊆ Z_fix h
  hZfix_Dext : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range (D_ext h₂).disc.framing ⊆ Z_fix h₁
  hZfix_Δext : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range (Δ_ext h₂).disc.framing ⊆ Z_fix h₁
  hD_disj_Z : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (D_ext h).disc.framing)
      (Z_forb ∪ ⋃ k : OG.κ, (G_std k).stage.toThickened.thickening)
  hΔ_disj_Z : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (Δ_ext h).disc.framing)
      (Z_forb ∪ ⋃ k : OG.κ, (G_std k).stage.toThickened.thickening)
  C_A2 : ∀ α : Σ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus,
    SmoothModelGrope4D.LeafIdx (G_kept h),
    SmoothCap4D (SmoothModelGrope4D.leafBdy (G_kept α.1) α.2)
  hCA2_sub : ∀ α, Set.range (C_A2 α).disc.framing ⊆ step1HopRoom D (7 * rA + 2 * rB + 4) α.1.1
  hCA2_open_disj_Z : ∀ α,
    Disjoint ((C_A2 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Z_forb ∪ ⋃ k : OG.κ, (G_std k).stage.toThickened.thickening)
  hCA2_disj_Dext : ∀ α (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (C_A2 α).disc.framing) (Set.range (D_ext h).disc.framing)
  hCA2_disj_Δext : ∀ α (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (C_A2 α).disc.framing) (Set.range (Δ_ext h).disc.framing)
  hCA2_bdy_disj_SB : ∀ (α : Σ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus,
      SmoothModelGrope4D.LeafIdx (G_kept h))
    (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (SmoothModelGrope4D.leafBdy (G_kept α.1) α.2).map)
      ((G_std h.1).childB h.2).stage.toThickened.thickening
  hCA2_finH : ∀ α, {h | (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty}.Finite
  hCA2_finA : ∀ h, {α | (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty}.Finite
  hCA2_bdy_fix : ∀ (α : Σ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus,
      SmoothModelGrope4D.LeafIdx (G_kept h))
    (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range (SmoothModelGrope4D.leafBdy (G_kept α.1) α.2).map ⊆ Z_fix h ∪ (O_SB h)ᶜ
  hCA2_hits_disj_Z : ∀ α (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (C_A2 α).disc.core ∩ ((G_std h.1).childB h.2).stage.toThickened.coreSurface) (Z_fix h)
  hCA2_disj_t1 : ∀ α (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (l : Fin ((G_std h.1).childB h.2).stage.toThickened.genus) (side : Bool),
    Disjoint (Set.range (C_A2 α).disc.core)
      (basisCoreTransport ((G_std h.1).childB h.2).stage l side '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1})
  hCA2_selfFin : ∀ α, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C_A2 α).disc.core p.1 = (C_A2 α).disc.core p.2}.Finite
  hCA2_pairFin : ∀ α₁ α₂, α₁ ≠ α₂ →
    {p : ClosedD2 × ClosedD2 | (C_A2 α₁).disc.core p.1 = (C_A2 α₂).disc.core p.2}.Finite

omit [SecondCountableTopology M] in
private lemma sub2_cap_range_sub {K' : Set M} {b : FramedDiskBoundary M K'} (C : SmoothCap4D b) :
    Set.range C.disc.framing ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ Set.range b.map := by
  rintro _ ⟨p, rfl⟩
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1
  · exact Or.inl ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
  · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
    exact Or.inr ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (C.disc.agrees_boundary _).symm⟩

omit [SecondCountableTopology M] in
private lemma sub2_core_sub_th {K' : Set M} {b : FramedDiskBoundary M K'}
    (S : SmoothModelSurfaceStage4D b) :
    S.toThickened.coreSurface ⊆ S.toThickened.thickening := by
  intro y hy
  rw [S.coreSurface_eq] at hy
  rw [S.thickening_eq]
  rcases hy with ⟨_, ⟨p, ⟨hp, _⟩, rfl⟩, rfl⟩ | hT
  · exact Or.inl ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  · rcases mem_iUnion.mp hT with ⟨l, _, ⟨p, hp, rfl⟩, rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨l, _, ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩, rfl⟩)

omit [SecondCountableTopology M] in
private lemma sub2_cap_core_sub_framing {K' : Set M} {b : FramedDiskBoundary M K'} (C : SmoothCap4D b) :
    Set.range C.disc.core ⊆ Set.range C.disc.framing := by
  rintro _ ⟨x, rfl⟩; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩

omit [SecondCountableTopology M] in
private lemma sub2_leafBdy_disj_rootBdy {K' : Set M} {b : FramedDiskBoundary M K'} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) (ℓ : SmoothModelGrope4D.LeafIdx G) :
    Disjoint (Set.range (SmoothModelGrope4D.leafBdy G ℓ).map) (Set.range b.map) := by
  refine Set.disjoint_left.mpr fun y hyL hyb => ?_
  have hyS : y ∈ G.stage.toThickened.thickening := G.stage.toThickened.bdry_subset hyb
  rcases ℓ with ⟨j, l⟩ | ⟨j, l⟩
  · have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) ∩ G.stage.toThickened.thickening :=
      ⟨SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childA j) l hyL, hyS⟩
    rw [G.childA_inter_stage j] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j) (G.stage.basisA_subset_bdry j hm).1 hyb
  · have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) ∩ G.stage.toThickened.thickening :=
      ⟨SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childB j) l hyL, hyS⟩
    rw [G.childB_inter_stage j] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j) (G.stage.basisB_subset_bdry j hm).1 hyb

private lemma sub2_finite_hop_hits (D : P1BDirectPreparedData ε P OG)
    {m n : ℕ} (hm : 2 * m + 1 ≤ 25_000_000_000) (hn : 2 * n + 1 ≤ 25_000_000_000) (k : OG.κ) :
    {l : OG.κ | (step1HopRoom D m k ∩ step1HopRoom D n l).Nonempty}.Finite := by
  by_cases hne : (step1HopRoom D m k).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let δ := chainControlRadius (p1bDeltaOut ε) 16 (by omega)
    let R : ℝ := (r x₀).1 + δ (r x₀)
    have hH_cpt : IsCompact {z : HalfLine | z.1 ≤ R} := by
      have heq : {z : HalfLine | z.1 ≤ R} = Subtype.val ⁻¹' Set.Icc (0 : ℝ) R := by ext z; simp [z.2]
      rw [heq]; exact (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
    obtain ⟨C, hC_cpt, hC_sub⟩ := Filter.mem_cocompact.mp
      (P.proper_r (Filter.mem_cocompact.mpr ⟨{z : HalfLine | z.1 ≤ R}, hH_cpt, Subset.rfl⟩))
    have hK_cpt : IsCompact (r ⁻¹' {z : HalfLine | z.1 ≤ R}) :=
      hC_cpt.of_isClosed_subset (hH_cpt.isClosed.preimage P.continuous_r)
        fun y hy => by_contra fun hyC => hC_sub hyC hy
    refine (step1_locallyFinite_finite_hits (step1HopRoom_locallyFinite_25B D hn) hK_cpt).subset
      fun l ⟨y, hym, hyn⟩ => ⟨y, hyn, ?_⟩
    have hd : |(r x₀).1 - (r y).1| < δ (r x₀) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using
        step1HopRoom_hasControlDiameter_25B D hm k x₀ hx₀ y hym
    change (r y).1 ≤ (r x₀).1 + δ (r x₀); linarith [(abs_lt.mp hd).1]
  · exact Set.finite_empty.subset fun _ ⟨y, hy, _⟩ => hne ⟨y, hy⟩

/-- **Unconditional Exact Lemma 17.4 Pre-Alignment (`step1A_sub2_l17_4_prepExact`)**:
builds `Step1AL17_4PreAlignExact D a flipped rA rB` for any `rB ≤ rA` with
`2 * (8 * rA + 3 * rB + 5) + 1 ≤ 25_000_000_000`. -/
theorem step1A_sub2_l17_4_prepExact
    {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (hle : rB ≤ rA) (hbd : 2 * (8 * rA + 3 * rB + 5) + 1 ≤ 25_000_000_000)
    (F : Step1ABipGropeFamily D (a + 1) 1 flipped rA rB) :
    Nonempty (Step1AL17_4PreAlignExact D a flipped rA rB) := by
  classical
  have : Countable OG.κ := step1A_sub2_countable_kappa D
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let rA1 : ℕ := 3 * rA + 1
  let rB1 : ℕ := rB + 2 * rA + 1
  let rA2 : ℕ := 7 * rA + 2 * rB + 4
  obtain ⟨S⟩ := step1A_sub2_standardize_avoidDual hle (by omega) F
  obtain ⟨E⟩ := step1A_sub2_prepare_exterior_avoidDual hle (by omega) S
  let H := Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus
  let A_idx := Σ h : H, SmoothModelGrope4D.LeafIdx (E.G_kept h)
  let B_idx := Σ h : H, Fin ((S.G h.1).childB h.2).stage.toThickened.genus × Bool
  have (h : H) : Finite (SmoothModelGrope4D.LeafIdx (E.G_kept h)) :=
    SmoothModelGrope4D.finite_leafIdx (E.G_kept h)
  have : Countable H := inferInstance
  have : Countable A_idx := inferInstance
  have : Countable B_idx := inferInstance
  have hLF_rA := step1HopRoom_locallyFinite_25B D (n := rA) (by omega)
  have hLF_rB := step1HopRoom_locallyFinite_25B D (n := rB) (by omega)
  have hLF_rA1 := step1HopRoom_locallyFinite_25B D (n := rA1) (by omega)
  have hLF_rB1 := step1HopRoom_locallyFinite_25B D (n := rB1) (by omega)
  have hLF_rA2 := step1HopRoom_locallyFinite_25B D (n := rA2) (by omega)
  have hLF_H_rA : LocallyFinite (fun h : H => step1HopRoom D rA h.1) :=
    step1_locallyFinite_sigma_of_finite hLF_rA fun _ => inferInstance
  have hLF_H_rB : LocallyFinite (fun h : H => step1HopRoom D rB h.1) :=
    step1_locallyFinite_sigma_of_finite hLF_rB fun _ => inferInstance
  have hLF_A_rA1 : LocallyFinite (fun α : A_idx => step1HopRoom D rA1 α.1.1) :=
    step1_locallyFinite_sigma_of_finite (step1_locallyFinite_sigma_of_finite hLF_rA1 fun _ => inferInstance)
      fun _ => inferInstance
  have hLF_B_rB1 : LocallyFinite (fun β : B_idx => step1HopRoom D rB1 β.1.1) :=
    step1_locallyFinite_sigma_of_finite (step1_locallyFinite_sigma_of_finite hLF_rB1 fun _ => inferInstance)
      fun _ => inferInstance
  -- Basic closed obstacle sets
  let Z_dual : Set M := step1DualUnion D
  let Z_stage : Set M := ⋃ k : OG.κ, (S.G k).stage.toThickened.thickening
  let Z_Gk : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (E.G_kept h)
  let Z_SB : Set M := ⋃ h : H, ((S.G h.1).childB h.2).stage.toThickened.thickening
  let Z_Dext : Set M := ⋃ h : H, Set.range (E.D_ext h).disc.framing
  let Z_Text : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (E.T_ext h)
  have hZdual_cl : IsClosed Z_dual := step1A_sub2_isClosed_dualUnion D
  have hZstage_cl : IsClosed Z_stage :=
    ((step1A_sub2_hopRoom_union_bdy_lf D (n := 0) (by omega)).subset fun k y hy => by
      by_cases hb : y ∈ Set.range (OG.b_W k).map
      · exact Or.inr hb
      · exact Or.inl (step1BaseRoom_subset_hopRoom D 0 k
          (step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped k ⟨by rw [← S.stage_eq k]; exact hy, hb⟩))).isClosed_iUnion
      fun k => (S.G k).stage.toThickened.isCompact_thickening.isClosed
  have hGk_sub_rA (h : H) : SmoothModelGrope4D.bodyCarrier (E.G_kept h) ⊆ step1HopRoom D rA h.1 :=
    (E.hGk_b h).trans (fun _ hx => S.childA_sub h.1 h.2 (Or.inl hx))
  have hSB_sub_rB (h : H) : ((S.G h.1).childB h.2).stage.toThickened.thickening ⊆ step1HopRoom D rB h.1 :=
    fun _ hx => S.childB_sub h.1 h.2 (Or.inl (by rw [step1_height1_bodyCarrier_eq_thickening]; exact hx))
  have hZGk_cl : IsClosed Z_Gk :=
    (hLF_H_rA.subset hGk_sub_rA).isClosed_iUnion fun h => (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed
  have hZSB_cl : IsClosed Z_SB :=
    (hLF_H_rB.subset hSB_sub_rB).isClosed_iUnion fun h => ((S.G h.1).childB h.2).stage.toThickened.isCompact_thickening.isClosed
  have hZDext_cl : IsClosed Z_Dext :=
    (hLF_H_rA.subset E.hD_sub).isClosed_iUnion fun h => (isCompact_range (E.D_ext h).disc.framing.continuous).isClosed
  have hZText_cl : IsClosed Z_Text :=
    (hLF_H_rA.subset E.hT_sub).isClosed_iUnion fun h => (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed
  let Z_av1 : Set M := Z_dual ∪ Z_stage ∪ Z_Gk ∪ Z_SB ∪ Z_Dext
  have hZav1_cl : IsClosed Z_av1 :=
    (((hZdual_cl.union hZstage_cl).union hZGk_cl).union hZSB_cl).union hZDext_cl
  -- Pairwise disjointness among `G_kept` and `S_B` bodies
  have hChildA_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (SmoothModelGrope4D.bodyCarrier ((S.G h₁.1).childA h₁.2))
        (SmoothModelGrope4D.bodyCarrier ((S.G h₂.1).childA h₂.2)) := fun h₁ h₂ hne => by
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k, j₁⟩; rcases h₂ with ⟨_, j₂⟩; dsimp only at hk; subst hk
      exact (S.G k).child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ from
        fun h => hne (by cases h; rfl))
    · exact (S.body_pw hk).mono
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((S.G h₁.1).childA j)) h₁.2).trans
          (subset_union_right.trans subset_union_left))
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((S.G h₂.1).childA j)) h₂.2).trans
          (subset_union_right.trans subset_union_left))
  have hSB_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint ((S.G h₁.1).childB h₁.2).stage.toThickened.thickening
        ((S.G h₂.1).childB h₂.2).stage.toThickened.thickening := fun h₁ h₂ hne => by
    change Disjoint ((S.G h₁.1).childB h₁.2).stage.toThickened.thickening
      ((S.G h₂.1).childB h₂.2).stage.toThickened.thickening
    rw [← step1_height1_bodyCarrier_eq_thickening ((S.G h₁.1).childB h₁.2),
        ← step1_height1_bodyCarrier_eq_thickening ((S.G h₂.1).childB h₂.2)]
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k, j₁⟩; rcases h₂ with ⟨_, j₂⟩; dsimp only at hk; subst hk
      exact (S.G k).child_body_pw (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ from
        fun h => hne (by cases h; rfl))
    · exact (S.body_pw hk).mono
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((S.G h₁.1).childB j)) h₁.2).trans subset_union_right)
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((S.G h₂.1).childB j)) h₂.2).trans subset_union_right)
  have hGk_disj_SB (h₁ h₂ : H) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (E.G_kept h₁))
        ((S.G h₂.1).childB h₂.2).stage.toThickened.thickening := by
    refine (Disjoint.mono_left (E.hGk_b h₁) ?_)
    rw [← step1_height1_bodyCarrier_eq_thickening]
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k, j₁⟩; rcases h₂ with ⟨_, j₂⟩; dsimp only at hk; subst hk
      exact (S.G k).child_body_pw Sum.inl_ne_inr
    · exact (S.body_pw hk).mono
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((S.G h₁.1).childA j)) h₁.2).trans
          (subset_union_right.trans subset_union_left))
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((S.G h₂.1).childB j)) h₂.2).trans subset_union_right)
  have hGk_disj_ZSB (h : H) : Disjoint (SmoothModelGrope4D.bodyCarrier (E.G_kept h)) Z_SB :=
    disjoint_iUnion_right.mpr fun h₂ => hGk_disj_SB h h₂
  -- Leaf boundaries and caps on both sides
  let b_A (α : A_idx) : FramedDiskBoundary M OG.obstacleW :=
    SmoothModelGrope4D.leafBdy (E.G_kept α.1) α.2
  let C_A0 (α : A_idx) : SmoothCap4D (b_A α) :=
    SmoothModelGrope4D.leafCap (E.G_kept α.1) α.2
  let b_B (β : B_idx) : FramedDiskBoundary M OG.obstacleW :=
    match β.2.2 with
    | false => ((S.G β.1.1).childB β.1.2).stage.toThickened.basisA β.2.1
    | true => ((S.G β.1.1).childB β.1.2).stage.toThickened.basisB β.2.1
  let C_B0 (β : B_idx) : SmoothCap4D (b_B β) :=
    match β with
    | ⟨h, l, false⟩ => ((S.G h.1).childB h.2).childA l
    | ⟨h, l, true⟩ => ((S.G h.1).childB h.2).childB l
  have hbA_sub_Gk (α : A_idx) : Set.range (b_A α).map ⊆ SmoothModelGrope4D.bodyCarrier (E.G_kept α.1) :=
    SmoothModelGrope4D.leafBdy_subset_bodyCarrier (E.G_kept α.1) α.2
  have hbB_sub_tor (β : B_idx) :
      Set.range (b_B β).map ⊆ ((S.G β.1.1).childB β.1.2).stage.torusMap β.2.1 '' modelPuncturedTorus4D := by
    rcases β with ⟨h, l, s⟩; cases s
    · exact fun _ hx => (((S.G h.1).childB h.2).stage.basisA_subset_bdry l hx).1
    · exact fun _ hx => (((S.G h.1).childB h.2).stage.basisB_subset_bdry l hx).1
  have hbB_sub_SB (β : B_idx) :
      Set.range (b_B β).map ⊆ ((S.G β.1.1).childB β.1.2).stage.toThickened.thickening := by
    rcases β with ⟨h, l, s⟩; cases s
    · exact ((S.G h.1).childB h.2).stage.toThickened.basisA_subset l
    · exact ((S.G h.1).childB h.2).stage.toThickened.basisB_subset l
  have hbA_disj_stage (α : A_idx) : Disjoint (Set.range (b_A α).map) Z_stage := by
    refine disjoint_iUnion_right.mpr fun k => Set.disjoint_left.mpr fun y hyb hyS => ?_
    have hyA : y ∈ SmoothModelGrope4D.bodyCarrier ((S.G α.1.1).childA α.1.2) :=
      E.hGk_b α.1 (hbA_sub_Gk α hyb)
    by_cases hk : α.1.1 = k
    · subst hk
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((S.G α.1.1).childA α.1.2) ∩
          (S.G α.1.1).stage.toThickened.thickening := ⟨hyA, hyS⟩
      rw [(S.G α.1.1).childA_inter_stage α.1.2] at hm
      exact Set.disjoint_left.mp (sub2_leafBdy_disj_rootBdy (E.G_kept α.1) α.2) hyb hm
    · exact Set.disjoint_left.mp (S.body_pw hk)
        (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨α.1.2, hyA⟩)))
        (subset_union_left (subset_union_left hyS))
  have hbB_disj_stage (β : B_idx) : Disjoint (Set.range (b_B β).map) Z_stage := by
    refine disjoint_iUnion_right.mpr fun k => Set.disjoint_left.mpr fun y hyb hyS => ?_
    have hyB : y ∈ SmoothModelGrope4D.bodyCarrier ((S.G β.1.1).childB β.1.2) := by
      rw [step1_height1_bodyCarrier_eq_thickening]; exact hbB_sub_SB β hyb
    by_cases hk : β.1.1 = k
    · subst hk
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((S.G β.1.1).childB β.1.2) ∩
          (S.G β.1.1).stage.toThickened.thickening := ⟨hyB, hyS⟩
      rw [(S.G β.1.1).childB_inter_stage β.1.2] at hm
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy ((S.G β.1.1).childB β.1.2).stage β.2.1)
        (hbB_sub_tor β hyb) hm
    · exact Set.disjoint_left.mp (S.body_pw hk)
        (subset_union_right (mem_iUnion.mpr ⟨β.1.2, hyB⟩))
        (subset_union_left (subset_union_left hyS))
  have hbB_disj_Dext (β : B_idx) : Disjoint (Set.range (b_B β).map) Z_Dext := by
    refine disjoint_iUnion_right.mpr fun h => ?_
    by_cases heq : h = β.1
    · rw [heq]; exact (E.hD_tor β.1 β.2.1).symm.mono_left (hbB_sub_tor β)
    · exact (E.hD_otherSB h β.1 heq).symm.mono_left (hbB_sub_SB β)
  have hbA_pw : Pairwise fun α₁ α₂ : A_idx => Disjoint (Set.range (b_A α₁).map) (Set.range (b_A α₂).map) := by
    intro α₁ α₂ hne
    by_cases hh : α₁.1 = α₂.1
    · rcases α₁ with ⟨h, l₁⟩; rcases α₂ with ⟨_, l₂⟩; dsimp only at hh; subst hh
      exact SmoothModelGrope4D.leafBdy_pairwiseDisjoint (E.G_kept h) fun hl => hne (by subst hl; rfl)
    · exact (hChildA_pw hh).mono ((hbA_sub_Gk α₁).trans (E.hGk_b α₁.1))
        ((hbA_sub_Gk α₂).trans (E.hGk_b α₂.1))
  have hbB_pw : Pairwise fun β₁ β₂ : B_idx => Disjoint (Set.range (b_B β₁).map) (Set.range (b_B β₂).map) := by
    intro β₁ β₂ hne
    by_cases hh : β₁.1 = β₂.1
    · rcases β₁ with ⟨h, l₁, s₁⟩; rcases β₂ with ⟨_, l₂, s₂⟩; dsimp only at hh; subst hh
      let gB := ((S.G h.1).childB h.2).stage.toThickened.genus
      let toSum : Fin gB × Bool → Fin gB ⊕ Fin gB := fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      have hneS : toSum (l₁, s₁) ≠ toSum (l₂, s₂) := fun heq => hne (by
        cases s₁ <;> cases s₂ <;> simp [toSum] at heq; subst heq; rfl; subst heq; rfl)
      cases s₁ <;> cases s₂ <;> simpa [b_B, toSum] using
        ((S.G h.1).childB h.2).stage.toThickened.basis_pairwiseDisjoint hneS
    · exact (hSB_pw hh).mono (hbB_sub_SB β₁) (hbB_sub_SB β₂)
  have hbAB_pw : Pairwise fun i j : A_idx ⊕ B_idx =>
      Disjoint (Set.range (Sum.elim b_A b_B i).map) (Set.range (Sum.elim b_A b_B j).map) := by
    rintro (α₁ | β₁) (α₂ | β₂) hne
    · exact hbA_pw (fun h => hne (by rw [h]))
    · exact (hGk_disj_SB α₁.1 β₂.1).mono (hbA_sub_Gk α₁) (hbB_sub_SB β₂)
    · exact (hGk_disj_SB α₂.1 β₁.1).symm.mono (hbB_sub_SB β₁) (hbA_sub_Gk α₂)
    · exact hbB_pw (fun h => hne (by rw [h]))
  have hBodySub (y : M) (hy : y ∈ Z_stage ∪ Z_Gk ∪ Z_SB) : ∃ k₂ : OG.κ, y ∈ (S.G k₂).bodyCarrier := by
    rcases hy with (hS | hG) | hB
    · rcases mem_iUnion.mp hS with ⟨k, hk⟩; exact ⟨k, subset_union_left (subset_union_left hk)⟩
    · rcases mem_iUnion.mp hG with ⟨h, hh⟩
      exact ⟨h.1, subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h.2, E.hGk_b h hh⟩))⟩
    · rcases mem_iUnion.mp hB with ⟨h, hh⟩
      exact ⟨h.1, subset_union_right (mem_iUnion.mpr ⟨h.2, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hh⟩)⟩
  have hOpenA_disj_Zav1 (h : H) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier ((S.G h.1).childA h.2)) Z_av1 := by
    refine Set.disjoint_left.mpr fun y hyO hyZ => ?_
    have hyC : y ∈ SmoothModelGrope4D.capsCarrier ((S.G h.1).childA h.2) :=
      step1_grope_openCaps_sub_caps _ hyO
    rcases hyZ with (((hDu | hS) | hG) | hB) | hD
    · exact Set.disjoint_left.mp (S.dual_higherA_clear h.1 h.2) hDu (Or.inr hyC)
    · rcases hBodySub y (Or.inl (Or.inl hS)) with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (S.openCaps_disj_body h.1 k₂) (Or.inl (mem_iUnion.mpr ⟨h.2, hyO⟩)) hk₂
    · rcases hBodySub y (Or.inl (Or.inr hG)) with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (S.openCaps_disj_body h.1 k₂) (Or.inl (mem_iUnion.mpr ⟨h.2, hyO⟩)) hk₂
    · rcases hBodySub y (Or.inr hB) with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (S.openCaps_disj_body h.1 k₂) (Or.inl (mem_iUnion.mpr ⟨h.2, hyO⟩)) hk₂
    · rcases mem_iUnion.mp hD with ⟨h₂, hh₂⟩
      exact Set.disjoint_left.mp (E.hD_caps h₂ h.1) hh₂ (Or.inl (mem_iUnion.mpr ⟨h.2, hyC⟩))
  have hOpenB_disj_Zav1 (h : H) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier ((S.G h.1).childB h.2)) Z_av1 := by
    refine Set.disjoint_left.mpr fun y hyO hyZ => ?_
    have hyC : y ∈ SmoothModelGrope4D.capsCarrier ((S.G h.1).childB h.2) :=
      step1_grope_openCaps_sub_caps _ hyO
    rcases hyZ with (((hDu | hS) | hG) | hB) | hD
    · exact Set.disjoint_left.mp (S.dual_higherB_clear h.1 h.2) hDu (Or.inr hyC)
    · rcases hBodySub y (Or.inl (Or.inl hS)) with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (S.openCaps_disj_body h.1 k₂) (Or.inr (mem_iUnion.mpr ⟨h.2, hyO⟩)) hk₂
    · rcases hBodySub y (Or.inl (Or.inr hG)) with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (S.openCaps_disj_body h.1 k₂) (Or.inr (mem_iUnion.mpr ⟨h.2, hyO⟩)) hk₂
    · rcases hBodySub y (Or.inr hB) with ⟨k₂, hk₂⟩
      exact Set.disjoint_left.mp (S.openCaps_disj_body h.1 k₂) (Or.inr (mem_iUnion.mpr ⟨h.2, hyO⟩)) hk₂
    · rcases mem_iUnion.mp hD with ⟨h₂, hh₂⟩
      exact Set.disjoint_left.mp (E.hD_caps h₂ h.1) hh₂ (Or.inr (mem_iUnion.mpr ⟨h.2, hyC⟩))
  -- Step 1: Simultaneously contract `T_ext → Δ_ext` (0 hops in `rA`) and push `C_A0 ⊕ C_B0` off `Δ_ext`!
  let W_G (h : H) : Set M := step1HopRoom D rA h.1 \ Z_av1
  let V_AB : A_idx ⊕ B_idx → Set M
    | Sum.inl α => step1HopRoom D rA α.1.1 \ (Z_av1 ∪ Z_Text)
    | Sum.inr β => step1HopRoom D rB β.1.1 \ (Z_av1 ∪ Z_Text)
  have hStep1_ex : ∃ (Δ_ext : ∀ h : H, SmoothCap4D (E.b_ext h))
      (D_AB1 : ∀ i : A_idx ⊕ B_idx, SmoothCap4D (Sum.elim b_A b_B i)),
      (∀ h, (Δ_ext h).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ W_G h) ∧
      (∀ h, Set.range (Δ_ext h).disc.framing ⊆ (E.T_ext h).bodyCarrier ∪ W_G h) ∧
      (∀ i, (D_AB1 i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        V_AB i ∪ ⋃ (h : H) (_ : (V_AB i ∩ ((E.T_ext h).bodyCarrier ∪ W_G h)).Nonempty), W_G h) ∧
      (∀ i h, Disjoint (Set.range (D_AB1 i).disc.framing) (Set.range (Δ_ext h).disc.framing)) := by
    obtain ⟨Δ_ext, D_AB1, hΔo, hΔr, -, hDo, -, -, hDΔ⟩ :=
      step1_multiGrope_contract_and_pushOff P.orient a hZav1_cl E.T_ext W_G
        (fun h => (step1HopRoom_isOpen D rA h.1).sdiff hZav1_cl)
        (fun h y ⟨hyT, hynb⟩ => ⟨E.hT_sub h hyT, by
          rintro ((((hDu | hS) | hG) | hB) | hD)
          · exact Set.disjoint_left.mp (E.hT_dual h) hyT hDu
          · rcases mem_iUnion.mp hS with ⟨k, hk⟩; exact Set.disjoint_left.mp (E.hT_stage h k) hyT hk
          · rcases mem_iUnion.mp hG with ⟨h₂, hh₂⟩; exact Set.disjoint_left.mp (E.hT_Gk h h₂) hyT hh₂
          · rcases mem_iUnion.mp hB with ⟨h₂, hh₂⟩; exact Set.disjoint_left.mp (E.hT_SB h h₂) hyT hh₂
          · rcases mem_iUnion.mp hD with ⟨h₂, hh₂⟩
            by_cases heq : h = h₂
            · subst heq; exact hynb (E.hT_inter_D h ▸ ⟨hyT, hh₂⟩)
            · exact Set.disjoint_left.mp (E.hT_disj_otherD h h₂ heq) hyT hh₂⟩)
        (fun h y hyO => ⟨S.childA_sub h.1 h.2 (Or.inr (step1_grope_openCaps_sub_caps _ (E.hT_o h hyO))),
          Set.disjoint_left.mp (hOpenA_disj_Zav1 h) (E.hT_o h hyO)⟩)
        (fun h => (step1HopRoom_disj_K D rA h.1).mono_left sdiff_subset)
        (fun h => disjoint_sdiff_self_left)
        E.hT_pw
        (fun h₁ h₂ => (E.hT_openCaps h₂ h₁.1).symm.mono_left
          (fun _ hy => Or.inl (mem_iUnion.mpr ⟨h₁.2, E.hT_o h₁ hy⟩)))
        (step1_sumCap C_A0 C_B0) V_AB
        (by rintro (α | β) <;> exact (step1HopRoom_isOpen D _ _).sdiff (hZav1_cl.union hZText_cl))
        (by
          rintro (α | β) y hy
          · have hyO : y ∈ SmoothModelGrope4D.openCapsCarrier ((S.G α.1.1).childA α.1.2) :=
              E.hGk_o α.1 (by rw [SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap]; exact mem_iUnion.mpr ⟨α.2, hy⟩)
            refine ⟨S.childA_sub α.1.1 α.1.2 (Or.inr (step1_grope_openCaps_sub_caps _ hyO)), fun hbad => hbad.elim
              (Set.disjoint_left.mp (hOpenA_disj_Zav1 α.1) hyO) fun hT => ?_⟩
            rcases mem_iUnion.mp hT with ⟨h₂, hh₂⟩
            exact Set.disjoint_left.mp (E.hT_openCaps h₂ α.1.1) hh₂ (Or.inl (mem_iUnion.mpr ⟨α.1.2, hyO⟩))
          · have hyO : y ∈ SmoothModelGrope4D.openCapsCarrier ((S.G β.1.1).childB β.1.2) := by
              rcases β with ⟨h, l, s⟩; cases s
              · exact Or.inl (mem_iUnion.mpr ⟨l, hy⟩)
              · exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)
            refine ⟨S.childB_sub β.1.1 β.1.2 (Or.inr (step1_grope_openCaps_sub_caps _ hyO)), fun hbad => hbad.elim
              (Set.disjoint_left.mp (hOpenB_disj_Zav1 β.1) hyO) fun hT => ?_⟩
            rcases mem_iUnion.mp hT with ⟨h₂, hh₂⟩
            exact Set.disjoint_left.mp (E.hT_openCaps h₂ β.1.1) hh₂ (Or.inr (mem_iUnion.mpr ⟨β.1.2, hyO⟩)))
        (by rintro (α | β) <;> exact (step1HopRoom_disj_K D _ _).mono_left sdiff_subset)
        (by rintro (α | β) <;> exact disjoint_sdiff_self_left.mono_right subset_union_left)
        (by rintro (α | β) h <;> exact disjoint_sdiff_self_left.mono_right
              ((subset_iUnion (fun h' : H => SmoothModelGrope4D.bodyCarrier (E.T_ext h')) h).trans subset_union_right))
        (by
          rintro h (α | β)
          · exact disjoint_sdiff_self_left.mono_right
              (fun _ hy => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨α.1, hbA_sub_Gk α hy⟩))))
          · exact disjoint_sdiff_self_left.mono_right
              (fun _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨β.1, hbB_sub_SB β hy⟩))))
        (by
          rintro (α₁ | β₁) (α₂ | β₂) <;> refine disjoint_sdiff_self_left.mono_right ?_
          · exact fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨α₂.1, hbA_sub_Gk α₂ hy⟩))))
          · exact fun _ hy => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨β₂.1, hbB_sub_SB β₂ hy⟩)))
          · exact fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨α₂.1, hbA_sub_Gk α₂ hy⟩))))
          · exact fun _ hy => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨β₂.1, hbB_sub_SB β₂ hy⟩))))
        hbAB_pw
        (by
          rintro (α | β) h
          · exact (E.hT_Gk h α.1).symm.mono_left (hbA_sub_Gk α)
          · exact (E.hT_SB h β.1).symm.mono_left (hbB_sub_SB β))
        (hLF_H_rA.subset fun h => union_subset (E.hT_sub h) sdiff_subset)
        (by
          have hA_lf : LocallyFinite (fun α : A_idx => step1HopRoom D rA α.1.1) :=
            step1_locallyFinite_sigma_of_finite hLF_H_rA fun _ => inferInstance
          have hB_lf : LocallyFinite (fun β : B_idx => step1HopRoom D rB β.1.1) :=
            step1_locallyFinite_sigma_of_finite hLF_H_rB fun _ => inferInstance
          intro x
          obtain ⟨U₁, hU₁, hf₁⟩ := hA_lf x; obtain ⟨U₂, hU₂, hf₂⟩ := hB_lf x
          refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, ((hf₁.image Sum.inl).union (hf₂.image Sum.inr)).subset ?_⟩
          rintro (α | β) ⟨y, hy1 | hy2, hxy1, hxy2⟩
          · exact Or.inl ⟨α, ⟨y, hy1.1, hxy1⟩, rfl⟩
          · exact Or.inl ⟨α, ⟨y, hGk_sub_rA α.1 (hbA_sub_Gk α hy2), hxy1⟩, rfl⟩
          · exact Or.inr ⟨β, ⟨y, hy1.1, hxy2⟩, rfl⟩
          · exact Or.inr ⟨β, ⟨y, hSB_sub_rB β.1 (hbB_sub_SB β hy2), hxy2⟩, rfl⟩)
        (fun h => by
          have hK_fin := sub2_finite_hop_hits D (m := rA) (n := rA) (by omega) (by omega) h.1
          have hFA : (⋃ k ∈ {l | (step1HopRoom D rA h.1 ∩ step1HopRoom D rA l).Nonempty},
              ⋃ j : Fin (S.G k).stage.toThickened.genus,
                Set.image (fun ℓ : SmoothModelGrope4D.LeafIdx (E.G_kept ⟨k, j⟩) =>
                  (Sum.inl ⟨⟨k, j⟩, ℓ⟩ : A_idx ⊕ B_idx)) Set.univ).Finite :=
            hK_fin.biUnion fun k _ => Set.finite_iUnion fun j => (Set.finite_univ).image _
          have hFB : (⋃ k ∈ {l | (step1HopRoom D rA h.1 ∩ step1HopRoom D rA l).Nonempty},
              ⋃ j : Fin (S.G k).stage.toThickened.genus,
                Set.image (fun p : Fin ((S.G k).childB j).stage.toThickened.genus × Bool =>
                  (Sum.inr ⟨⟨k, j⟩, p⟩ : A_idx ⊕ B_idx)) Set.univ).Finite :=
            hK_fin.biUnion fun k _ => Set.finite_iUnion fun j => (Set.finite_univ).image _
          refine (hFA.union hFB).subset ?_
          rintro (α | β) ⟨y, hyV, hyG⟩
          · have hyh : y ∈ step1HopRoom D rA h.1 := hyG.elim (fun h1 => E.hT_sub h h1) (fun h1 => h1.1)
            exact Or.inl (mem_iUnion₂.mpr ⟨α.1.1, ⟨y, hyh, hyV.1⟩, mem_iUnion.mpr ⟨α.1.2, α.2, trivial, rfl⟩⟩)
          · have hyh : y ∈ step1HopRoom D rA h.1 := hyG.elim (fun h1 => E.hT_sub h h1) (fun h1 => h1.1)
            exact Or.inr (mem_iUnion₂.mpr ⟨β.1.1, ⟨y, hyh, step1HopRoom_mono D hle _ hyV.1⟩,
              mem_iUnion.mpr ⟨β.1.2, β.2, trivial, rfl⟩⟩))
    exact ⟨Δ_ext, D_AB1, hΔo, hΔr, hDo, hDΔ⟩
  obtain ⟨Δ_ext, D_AB1, hΔ_open, hΔ_rng, hDAB1_open, hDAB1_Δ⟩ := hStep1_ex
  have hΔ_sub_rA (h : H) : Set.range (Δ_ext h).disc.framing ⊆ step1HopRoom D rA h.1 :=
    (hΔ_rng h).trans (union_subset (E.hT_sub h) sdiff_subset)
  have hΔ_disj_dual (h : H) : Disjoint (Set.range (Δ_ext h).disc.framing) Z_dual :=
    (Disjoint.union_left (E.hT_dual h) (disjoint_sdiff_self_left.mono_right
      ((((subset_union_left.trans subset_union_left).trans subset_union_left).trans subset_union_left)))).mono_left (hΔ_rng h)
  have hΔ_disj_stage (h : H) : Disjoint (Set.range (Δ_ext h).disc.framing) Z_stage :=
    (Disjoint.union_left (disjoint_iUnion_right.mpr (E.hT_stage h)) (disjoint_sdiff_self_left.mono_right
      (((subset_union_right.trans subset_union_left).trans subset_union_left).trans subset_union_left))).mono_left (hΔ_rng h)
  have hΔ_disj_Gk (h : H) : Disjoint (Set.range (Δ_ext h).disc.framing) Z_Gk :=
    (Disjoint.union_left (disjoint_iUnion_right.mpr (E.hT_Gk h)) (disjoint_sdiff_self_left.mono_right
      ((subset_union_right.trans subset_union_left).trans subset_union_left))).mono_left (hΔ_rng h)
  have hΔ_disj_ZSB (h : H) : Disjoint (Set.range (Δ_ext h).disc.framing) Z_SB :=
    (Disjoint.union_left (disjoint_iUnion_right.mpr (E.hT_SB h)) (disjoint_sdiff_self_left.mono_right
      (subset_union_right.trans subset_union_left))).mono_left (hΔ_rng h)
  let Z_Δext : Set M := ⋃ h : H, Set.range (Δ_ext h).disc.framing
  have hZΔext_cl : IsClosed Z_Δext :=
    (hLF_H_rA.subset hΔ_sub_rA).isClosed_iUnion fun h => (isCompact_range (Δ_ext h).disc.framing.continuous).isClosed
  -- Step 2: Triple-free perturbation of `D_AB1` (0 hops!) inside `rA1` / `rB1` avoiding `Z_av1 ∪ Z_Δext`!
  let Z_av2 : Set M := Z_av1 ∪ Z_Δext
  have hZav2_cl : IsClosed Z_av2 := hZav1_cl.union hZΔext_cl
  let V_TF : A_idx ⊕ B_idx → Set M
    | Sum.inl α => step1HopRoom D rA1 α.1.1 \ Z_av2
    | Sum.inr β => step1HopRoom D rB1 β.1.1 \ Z_av2
  have hTF_ex : ∃ D_TF : ∀ i : A_idx ⊕ B_idx, SmoothCap4D (Sum.elim b_A b_B i),
      (∀ i, (D_TF i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_TF i) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D_TF i).disc.core p.1 = (D_TF i).disc.core p.2}.Finite) ∧
      (∀ i j, i ≠ j → {p : ClosedD2 × ClosedD2 | (D_TF i).disc.core p.1 = (D_TF j).disc.core p.2}.Finite) ∧
      (∀ i j k (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (k, z) → (j, y) ≠ (k, z) →
        (D_TF i).disc.core x = (D_TF j).disc.core y → (D_TF i).disc.core x ≠ (D_TF k).disc.core z) := by
    obtain ⟨D_TF, hVo, -, -, hSF, -, hPF, hNT⟩ :=
      step1_countable_tripleFree_caps P.orient (Sum.elim b_A b_B) D_AB1 V_TF
        (by rintro (α | β) <;> exact (step1HopRoom_isOpen D _ _).sdiff hZav2_cl)
        (fun i y hy => by
          have hyΔ : y ∉ Z_Δext := fun hbad => by
            rcases mem_iUnion.mp hbad with ⟨h, hh⟩
            exact Set.disjoint_left.mp (hDAB1_Δ i h) (image_subset_range _ _ hy) hh
          rcases hDAB1_open i hy with hyV | hyU
          · cases i with
            | inl α => exact ⟨step1HopRoom_mono D (by omega) _ hyV.1, fun hb => hb.elim (fun h1 => hyV.2 (Or.inl h1)) hyΔ⟩
            | inr β => exact ⟨step1HopRoom_mono D (by omega) _ hyV.1, fun hb => hb.elim (fun h1 => hyV.2 (Or.inl h1)) hyΔ⟩
          · rcases mem_iUnion₂.mp hyU with ⟨h, ⟨x, hxV, hxG⟩, hyW⟩
            have hxh : x ∈ step1HopRoom D rA h.1 := hxG.elim (fun h1 => E.hT_sub h h1) (fun h1 => h1.1)
            cases i with
            | inl α =>
              refine ⟨step1HopRoom_mono D (by omega) _ (step1HopRoom_jump D hxV.1 hxh hyW.1),
                fun hb => hb.elim hyW.2 hyΔ⟩
            | inr β =>
              refine ⟨step1HopRoom_mono D (by omega) _ (step1HopRoom_jump D hxV.1 hxh hyW.1),
                fun hb => hb.elim hyW.2 hyΔ⟩)
        (by rintro (α | β) <;> exact (step1HopRoom_disj_K D _ _).mono_left sdiff_subset)
        (by
          rintro (α₁ | β₁) (α₂ | β₂) <;> refine disjoint_sdiff_self_left.mono_right ?_
          · exact fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨α₂.1, hbA_sub_Gk α₂ hy⟩))))
          · exact fun _ hy => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨β₂.1, hbB_sub_SB β₂ hy⟩)))
          · exact fun _ hy => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨α₂.1, hbA_sub_Gk α₂ hy⟩))))
          · exact fun _ hy => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨β₂.1, hbB_sub_SB β₂ hy⟩))))
        hbAB_pw
    exact ⟨D_TF, hVo, hSF, hPF, hNT⟩
  obtain ⟨D_TF, hDTF_open, hDTF_selfFin, hDTF_pairFin, hDTF_noTriple⟩ := hTF_ex
  let C_A1t (α : A_idx) : SmoothCap4D (b_A α) := D_TF (Sum.inl α)
  let C_B1t (β : B_idx) : SmoothCap4D (b_B β) := D_TF (Sum.inr β)
  have hSum_eq : ∀ i, step1_sumCap C_A1t C_B1t i = D_TF i := by rintro (_ | _) <;> rfl
  -- Step 3: Push `C_A1t` off `C_B1t` (`rA1 → rA2 = 7*rA + 2*rB + 4`), keeping `V_pushB` clear of `Z_Gk`!
  let Z_push : Set M := Z_dual ∪ Z_stage ∪ Z_Dext ∪ Z_Δext
  have hZpush_cl : IsClosed Z_push := ((hZdual_cl.union hZstage_cl).union hZDext_cl).union hZΔext_cl
  let V_pushA (α : A_idx) : Set M := step1HopRoom D rA1 α.1.1 \ Z_push
  let V_pushB (β : B_idx) : Set M := step1HopRoom D rB1 β.1.1 \ (Z_push ∪ Z_Gk)
  have hZpush_sub_Zav2 : Z_push ⊆ Z_av2 := by
    rintro y (((hDu | hS) | hD) | hΔ)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hDu))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hS))))
    · exact Or.inl (Or.inr hD)
    · exact Or.inr hΔ
  have hCB1t_sub_VB (β : B_idx) : Set.range (C_B1t β).disc.framing ⊆ V_pushB β := by
    intro y hy
    rcases sub2_cap_range_sub (C_B1t β) hy with hO | hBd
    · have hv := hDTF_open (Sum.inr β) hO
      exact ⟨hv.1, fun hb => hb.elim (fun hp => hv.2 (hZpush_sub_Zav2 hp))
        (fun hg => hv.2 (Or.inl (Or.inl (Or.inl (Or.inr hg)))))⟩
    · refine ⟨step1HopRoom_mono D (by omega) _ (hSB_sub_rB β.1 (hbB_sub_SB β hBd)), ?_⟩
      rintro ((((hDu | hS) | hD) | hΔ) | hG)
      · exact Set.disjoint_left.mp (S.dual_higherB_clear β.1.1 β.1.2) hDu
          (Or.inl (by rw [step1_height1_bodyCarrier_eq_thickening]; exact hbB_sub_SB β hBd))
      · exact Set.disjoint_left.mp (hbB_disj_stage β) hBd hS
      · exact Set.disjoint_left.mp (hbB_disj_Dext β) hBd hD
      · rcases mem_iUnion.mp hΔ with ⟨h, hh⟩
        exact Set.disjoint_left.mp (hΔ_disj_ZSB h) hh (mem_iUnion.mpr ⟨β.1, hbB_sub_SB β hBd⟩)
      · rcases mem_iUnion.mp hG with ⟨h, hh⟩
        exact Set.disjoint_left.mp (hGk_disj_SB h β.1) hh (hbB_sub_SB β hBd)
  have hCA1t_sub_VA (α : A_idx) : Set.range (C_A1t α).disc.framing ⊆ V_pushA α := by
    intro y hy
    rcases sub2_cap_range_sub (C_A1t α) hy with hO | hBd
    · have hv := hDTF_open (Sum.inl α) hO
      exact ⟨hv.1, fun hp => hv.2 (hZpush_sub_Zav2 hp)⟩
    · refine ⟨step1HopRoom_mono D (by omega) _ (hGk_sub_rA α.1 (hbA_sub_Gk α hBd)), ?_⟩
      rintro (((hDu | hS) | hD) | hΔ)
      · exact Set.disjoint_left.mp (S.dual_higherA_clear α.1.1 α.1.2) hDu (Or.inl (E.hGk_b α.1 (hbA_sub_Gk α hBd)))
      · exact Set.disjoint_left.mp (hbA_disj_stage α) hBd hS
      · rcases mem_iUnion.mp hD with ⟨h, hh⟩
        exact Set.disjoint_left.mp (E.hD_Gk h α.1) hh (hbA_sub_Gk α hBd)
      · rcases mem_iUnion.mp hΔ with ⟨h, hh⟩
        exact Set.disjoint_left.mp (hΔ_disj_Gk h) hh (mem_iUnion.mpr ⟨α.1, hbA_sub_Gk α hBd⟩)
  have hPush_ex : ∃ C_A2r : ∀ α : A_idx, SmoothCap4D (b_A α),
      (∀ α β, Disjoint (Set.range (C_A2r α).disc.framing) (Set.range (C_B1t β).disc.core)) ∧
      (∀ α, (C_A2r α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C_A1t α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          ⋃ (β : B_idx) (_ : (Set.range (C_A1t α).disc.framing ∩ V_pushB β).Nonempty), V_pushB β) ∧
      (∀ α, Disjoint (Set.range (C_A2r α).disc.framing) Z_push) := by
    obtain ⟨C_A2r, hCB, -, -, hOp, hZ, -⟩ :=
      step1_countable_push_A_off_B b_A b_B C_A1t C_B1t V_pushA V_pushB Z_push
        (fun α => (step1HopRoom_isOpen D rA1 α.1.1).sdiff hZpush_cl)
        (fun β => (step1HopRoom_isOpen D rB1 β.1.1).sdiff (hZpush_cl.union hZGk_cl))
        hCA1t_sub_VA hCB1t_sub_VB
        (hLF_A_rA1.subset fun _ => sdiff_subset) (hLF_B_rB1.subset fun _ => sdiff_subset)
        (fun α => (step1HopRoom_disj_K D rA1 α.1.1).mono_left sdiff_subset)
        (fun β => (step1HopRoom_disj_K D rB1 β.1.1).mono_left sdiff_subset)
        (fun _ => disjoint_sdiff_self_left)
        (fun _ => disjoint_sdiff_self_left.mono_right subset_union_left)
        (fun i j hij => Set.disjoint_left.mpr fun y hyC hyb => by
          rw [hSum_eq i] at hyC
          rcases sub2_cap_range_sub (D_TF i) hyC with hO | hBd
          · have hv := hDTF_open i hO
            cases j with
            | inl α₂ =>
              have : y ∈ Z_Gk := mem_iUnion.mpr ⟨α₂.1, hbA_sub_Gk α₂ hyb⟩
              cases i <;> exact hv.2 (Or.inl (Or.inl (Or.inl (Or.inr this))))
            | inr β₂ =>
              have : y ∈ Z_SB := mem_iUnion.mpr ⟨β₂.1, hbB_sub_SB β₂ hyb⟩
              cases i <;> exact hv.2 (Or.inl (Or.inl (Or.inr this)))
          · exact Set.disjoint_left.mp (hbAB_pw hij) hBd hyb)
        (fun i => by simpa only [hSum_eq] using hDTF_selfFin i)
        (fun i j hij => by simpa only [hSum_eq] using hDTF_pairFin i j hij)
        (fun i j k x y z h1 h2 h3 heq => by
          rw [hSum_eq i, hSum_eq j] at heq
          rw [hSum_eq i, hSum_eq k]
          exact hDTF_noTriple i j k x y z h1 h2 h3 heq)
    exact ⟨C_A2r, hCB, hOp, hZ⟩
  obtain ⟨C_A2r, hCA2r_CB, hCA2r_open, hCA2r_Zpush⟩ := hPush_ex
  -- Step 4: Final 0-hop `step1_countable_tripleFree_caps` on `C_A2r` for `selfFin` & `pairFin`!
  let Z_CBcore : Set M := ⋃ β : B_idx, Set.range (C_B1t β).disc.core
  have hZCBcore_cl : IsClosed Z_CBcore :=
    (hLF_B_rB1.subset fun β => (sub2_cap_core_sub_framing (C_B1t β)).trans
      ((hCB1t_sub_VB β).trans sdiff_subset)).isClosed_iUnion
      fun β => (isCompact_range (C_B1t β).disc.core.continuous).isClosed
  let Z_forb : Set M := Z_dual ∪ Z_Gk ∪ Z_CBcore
  have hZforb_cl : IsClosed Z_forb := (hZdual_cl.union hZGk_cl).union hZCBcore_cl
  let Z_fix_all : Set M := Z_forb ∪ Z_stage ∪ Z_Dext ∪ Z_Δext
  have hZfix_cl : IsClosed Z_fix_all := ((hZforb_cl.union hZstage_cl).union hZDext_cl).union hZΔext_cl
  let V_A2 (α : A_idx) : Set M := step1HopRoom D rA2 α.1.1 \ Z_fix_all
  have hCA2_ex : ∃ C_A2 : ∀ α : A_idx, SmoothCap4D (b_A α),
      (∀ α, (C_A2 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_A2 α) ∧
      (∀ α, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C_A2 α).disc.core p.1 = (C_A2 α).disc.core p.2}.Finite) ∧
      (∀ α₁ α₂, α₁ ≠ α₂ → {p : ClosedD2 × ClosedD2 | (C_A2 α₁).disc.core p.1 = (C_A2 α₂).disc.core p.2}.Finite) := by
    obtain ⟨C_A2, hVo, -, -, hSF, -, hPF, -⟩ :=
      step1_countable_tripleFree_caps P.orient b_A C_A2r V_A2
        (fun α => (step1HopRoom_isOpen D rA2 α.1.1).sdiff hZfix_cl)
        (fun α y hy => by
          have hyCB : y ∉ Z_CBcore := fun hb => by
            rcases mem_iUnion.mp hb with ⟨β, hβ⟩
            exact Set.disjoint_left.mp (hCA2r_CB α β) (image_subset_range _ _ hy) hβ
          have hyP : y ∉ Z_push := Set.disjoint_left.mp (hCA2r_Zpush α) (image_subset_range _ _ hy)
          rcases hCA2r_open α hy with h1 | hU
          · have hv := hDTF_open (Sum.inl α) h1
            refine ⟨step1HopRoom_mono D (by omega) _ hv.1, ?_⟩
            rintro (((((hDu | hG) | hC) | hS) | hD) | hΔ)
            · exact hyP (Or.inl (Or.inl (Or.inl hDu)))
            · exact hv.2 (Or.inl (Or.inl (Or.inl (Or.inr hG))))
            · exact hyCB hC
            · exact hyP (Or.inl (Or.inl (Or.inr hS)))
            · exact hyP (Or.inl (Or.inr hD))
            · exact hyP (Or.inr hΔ)
          · rcases mem_iUnion₂.mp hU with ⟨β, ⟨x, hx1, hxB⟩, hyB⟩
            have hxA1 : x ∈ step1HopRoom D rA1 α.1.1 := (hCA1t_sub_VA α hx1).1
            refine ⟨step1HopRoom_mono D (by omega) _ (step1HopRoom_jump D hxA1 hxB.1 hyB.1), ?_⟩
            rintro (((((hDu | hG) | hC) | hS) | hD) | hΔ)
            · exact hyP (Or.inl (Or.inl (Or.inl hDu)))
            · exact hyB.2 (Or.inr hG)
            · exact hyCB hC
            · exact hyP (Or.inl (Or.inl (Or.inr hS)))
            · exact hyP (Or.inl (Or.inr hD))
            · exact hyP (Or.inr hΔ))
        (fun α => (step1HopRoom_disj_K D rA2 α.1.1).mono_left sdiff_subset)
        (fun _ α₂ => disjoint_sdiff_self_left.mono_right
          (fun _ hy => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨α₂.1, hbA_sub_Gk α₂ hy⟩)))))))
        hbA_pw
    exact ⟨C_A2, hVo, hSF, hPF⟩
  obtain ⟨C_A2, hCA2_open, hCA2_selfFin, hCA2_pairFin⟩ := hCA2_ex
  -- Step 5: Assemble `G_std'` keeping `stage` and `childB.stage` definitionally equal to `S.G`,
  -- setting `childA := E.G_kept` and replacing `childB`'s caps with `C_B1t`!
  let GB_new (h : H) : SmoothModelGrope4D ((S.G h.1).stage.toThickened.basisB h.2) 1 :=
    { stage := ((S.G h.1).childB h.2).stage
      childA := fun l => C_B1t ⟨h, l, false⟩
      childB := fun l => C_B1t ⟨h, l, true⟩
      childA_inter_stage := ((S.G h.1).childB h.2).childA_inter_stage
      childB_inter_stage := ((S.G h.1).childB h.2).childB_inter_stage
      child_body_pw := ((S.G h.1).childB h.2).child_body_pw
      child_openCaps_disj_body := fun x => by
        cases x with
        | inl l =>
          refine Set.disjoint_left.mpr fun y hyO hyB => ?_
          have hv := hDTF_open (Sum.inr ⟨h, l, false⟩) hyO
          have hth : y ∈ ((S.G h.1).childB h.2).stage.toThickened.thickening := by
            rcases hyB with (h1 | h2) | h3
            · exact h1
            · rcases mem_iUnion.mp h2 with ⟨l', hl'⟩
              exact ((S.G h.1).childB h.2).stage.toThickened.basisA_subset l' hl'
            · rcases mem_iUnion.mp h3 with ⟨l', hl'⟩
              exact ((S.G h.1).childB h.2).stage.toThickened.basisB_subset l' hl'
          exact hv.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hth⟩))))
        | inr l =>
          refine Set.disjoint_left.mpr fun y hyO hyB => ?_
          have hv := hDTF_open (Sum.inr ⟨h, l, true⟩) hyO
          have hth : y ∈ ((S.G h.1).childB h.2).stage.toThickened.thickening := by
            rcases hyB with (h1 | h2) | h3
            · exact h1
            · rcases mem_iUnion.mp h2 with ⟨l', hl'⟩
              exact ((S.G h.1).childB h.2).stage.toThickened.basisA_subset l' hl'
            · rcases mem_iUnion.mp h3 with ⟨l', hl'⟩
              exact ((S.G h.1).childB h.2).stage.toThickened.basisB_subset l' hl'
          exact hv.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hth⟩)))) }
  have hGBnew_body (h : H) :
      SmoothModelGrope4D.bodyCarrier (GB_new h) =
        ((S.G h.1).childB h.2).stage.toThickened.thickening :=
    step1_height1_bodyCarrier_eq_thickening (GB_new h)
  have hGstd_body_sub (k : OG.κ) :
      ((S.G k).stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (E.G_kept ⟨k, j⟩)) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (GB_new ⟨k, j⟩))) ⊆ (S.G k).bodyCarrier :=
    union_subset (union_subset (subset_union_left.trans subset_union_left)
      (iUnion_subset fun j => (E.hGk_b ⟨k, j⟩).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((S.G k).childA l)) j).trans
          (subset_union_right.trans subset_union_left))))
      (iUnion_subset fun j => (le_of_eq ((hGBnew_body ⟨k, j⟩).trans
        (step1_height1_bodyCarrier_eq_thickening _).symm)).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((S.G k).childB l)) j).trans subset_union_right))
  have hGstd_body_sub_Z (k : OG.κ) :
      ((S.G k).stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (E.G_kept ⟨k, j⟩)) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (GB_new ⟨k, j⟩))) ⊆ Z_stage ∪ Z_Gk ∪ Z_SB :=
    union_subset (union_subset (fun _ hy => Or.inl (Or.inl (mem_iUnion.mpr ⟨k, hy⟩)))
      (iUnion_subset fun j _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨k, j⟩, hy⟩))))
      (iUnion_subset fun j _ hy => Or.inr (mem_iUnion.mpr ⟨⟨k, j⟩, hGBnew_body ⟨k, j⟩ ▸ hy⟩))
  have hOpenBnew_disj (k₁ k₂ : OG.κ) (j : Fin (S.G k₁).stage.toThickened.genus) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (GB_new ⟨k₁, j⟩))
        ((S.G k₂).stage.toThickened.thickening ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (E.G_kept ⟨k₂, j₂⟩)) ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (GB_new ⟨k₂, j₂⟩))) := by
    refine Set.disjoint_left.mpr fun y hyO hyB => ?_
    have hyZ := hGstd_body_sub_Z k₂ hyB
    have hnot : y ∉ Z_av2 := by
      rcases hyO with hA | hB
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩; exact (hDTF_open (Sum.inr ⟨⟨k₁, j⟩, l, false⟩) hl).2
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact (hDTF_open (Sum.inr ⟨⟨k₁, j⟩, l, true⟩) hl).2
    rcases hyZ with (hS | hG) | hB
    · exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hS)))))
    · exact hnot (Or.inl (Or.inl (Or.inl (Or.inr hG))))
    · exact hnot (Or.inl (Or.inl (Or.inr hB)))
  let G_std' (k : OG.κ) : SmoothModelAsymGrope4D (OG.b_W k) (a + 1) 1 :=
    { stage := (S.G k).stage
      childA := fun j => E.G_kept ⟨k, j⟩
      childB := fun j => GB_new ⟨k, j⟩
      childA_inter_stage := fun j => Subset.antisymm
        ((inter_subset_inter_left _ (E.hGk_b ⟨k, j⟩)).trans ((S.G k).childA_inter_stage j).le)
        (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier _) ((S.G k).stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j => by
        have heq : SmoothModelGrope4D.bodyCarrier (GB_new ⟨k, j⟩) =
            SmoothModelGrope4D.bodyCarrier ((S.G k).childB j) :=
          (hGBnew_body ⟨k, j⟩).trans (step1_height1_bodyCarrier_eq_thickening _).symm
        change SmoothModelGrope4D.bodyCarrier (GB_new ⟨k, j⟩) ∩ _ = _
        rw [heq]; exact (S.G k).childB_inter_stage j
      child_body_pw := fun x y hxy => by
        have h0 := (S.G k).child_body_pw hxy
        have hsubB (j : Fin (S.G k).stage.toThickened.genus) :
            SmoothModelGrope4D.bodyCarrier (GB_new ⟨k, j⟩) ⊆
              SmoothModelGrope4D.bodyCarrier ((S.G k).childB j) :=
          le_of_eq ((hGBnew_body ⟨k, j⟩).trans (step1_height1_bodyCarrier_eq_thickening _).symm)
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0 ⊢
        · exact h0.mono (E.hGk_b ⟨k, _⟩) (E.hGk_b ⟨k, _⟩)
        · exact h0.mono (E.hGk_b ⟨k, _⟩) (hsubB _)
        · exact h0.mono (hsubB _) (E.hGk_b ⟨k, _⟩)
        · exact h0.mono (hsubB _) (hsubB _)
      child_openCaps_disj_body := fun x => by
        cases x with
        | inl j =>
          exact (S.openCaps_disj_body k k).mono
            (fun _ hx => Or.inl (mem_iUnion.mpr ⟨j, E.hGk_o ⟨k, j⟩ hx⟩))
            (hGstd_body_sub k)
        | inr j => exact hOpenBnew_disj k k j }
  -- Step 6: Pairwise-disjoint open neighborhoods `O_SB h ⊆ step1HopRoom D rB h.1`!
  obtain ⟨O_SB, hOSB_open, hOSB_th, hOSB_sub, hOSB_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds
      (fun h : H => ((S.G h.1).childB h.2).stage.toThickened.thickening)
      (fun h : H => step1HopRoom D rB h.1)
      (fun h => ((S.G h.1).childB h.2).stage.toThickened.isCompact_thickening)
      (fun h => step1HopRoom_isOpen D rB h.1)
      hSB_sub_rB hSB_pw (hLF_H_rB.subset hSB_sub_rB)
  have hOSB_lf : LocallyFinite O_SB := hLF_H_rB.subset hOSB_sub
  have hZCB_disj_SBcore (h : H) :
      Disjoint Z_CBcore ((S.G h.1).childB h.2).stage.toThickened.coreSurface := by
    refine disjoint_iUnion_left.mpr fun β => Set.disjoint_left.mpr fun y hyC hyCore => ?_
    rcases sub2_cap_range_sub (C_B1t β) (sub2_cap_core_sub_framing _ hyC) with hO | hBd
    · exact (hDTF_open (Sum.inr β) hO).2
        (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, sub2_core_sub_th ((S.G h.1).childB h.2).stage hyCore⟩))))
    · by_cases heq : β.1 = h
      · rcases β with ⟨h', l, s⟩; dsimp only at heq; subst heq
        have hsp := (step1_surface_basis_disj_torusInt_and_core ((S.G h'.1).childB h'.2).stage l s).2
        cases s <;> exact Set.disjoint_left.mp hsp hBd hyCore
      · exact Set.disjoint_left.mp (hSB_pw heq) (hbB_sub_SB β hBd)
          (sub2_core_sub_th ((S.G h.1).childB h.2).stage hyCore)
  have hZCB_disj_torInt (h : H) (l : Fin ((S.G h.1).childB h.2).stage.toThickened.genus) :
      Disjoint Z_CBcore (((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4DInt) := by
    have hInt_sub : ((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4DInt ⊆
        ((S.G h.1).childB h.2).stage.toThickened.thickening := by
      rintro _ ⟨w, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpt, _⟩, rfl⟩, rfl⟩
      rw [((S.G h.1).childB h.2).stage.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨l, _, ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hpt, trivial⟩, rfl⟩, rfl⟩)
    refine disjoint_iUnion_left.mpr fun β => Set.disjoint_left.mpr fun y hyC hyI => ?_
    rcases sub2_cap_range_sub (C_B1t β) (sub2_cap_core_sub_framing _ hyC) with hO | hBd
    · exact (hDTF_open (Sum.inr β) hO).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hInt_sub hyI⟩))))
    · by_cases heq : β.1 = h
      · rcases β with ⟨h', l', s⟩; dsimp only at heq; subst heq
        have hsp := (step1_surface_basis_disj_torusInt_and_core ((S.G h'.1).childB h'.2).stage l' s).1
        cases s <;> exact Set.disjoint_left.mp hsp hBd (mem_iUnion.mpr ⟨l, hyI⟩)
      · exact Set.disjoint_left.mp (hSB_pw heq) (hbB_sub_SB β hBd) (hInt_sub hyI)
  have hTorCore_sub_core (h : H) (l : Fin ((S.G h.1).childB h.2).stage.toThickened.genus) :
      ((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorusCore ⊆
        ((S.G h.1).childB h.2).stage.toThickened.coreSurface := by
    intro y hy; rw [((S.G h.1).childB h.2).stage.coreSurface_eq]
    exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)
  have hTor_disj_Zstage (h : H) (l : Fin ((S.G h.1).childB h.2).stage.toThickened.genus) :
      Disjoint (((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D) Z_stage := by
    refine disjoint_iUnion_right.mpr fun k => Set.disjoint_left.mpr fun y hyT hyS => ?_
    have hyB : y ∈ SmoothModelGrope4D.bodyCarrier ((S.G h.1).childB h.2) := by
      rw [step1_height1_bodyCarrier_eq_thickening, ((S.G h.1).childB h.2).stage.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨l, hyT⟩)
    by_cases hk : h.1 = k
    · subst hk
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((S.G h.1).childB h.2) ∩
          (S.G h.1).stage.toThickened.thickening := ⟨hyB, hyS⟩
      rw [(S.G h.1).childB_inter_stage h.2] at hm
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy ((S.G h.1).childB h.2).stage l) hyT hm
    · exact Set.disjoint_left.mp (S.body_pw hk)
        (subset_union_right (mem_iUnion.mpr ⟨h.2, hyB⟩)) (subset_union_left (subset_union_left hyS))
  have hCA2_sub_rA2 (α : A_idx) : Set.range (C_A2 α).disc.framing ⊆ step1HopRoom D rA2 α.1.1 := by
    intro y hy
    rcases sub2_cap_range_sub (C_A2 α) hy with hO | hBd
    · exact (hCA2_open α hO).1
    · exact step1HopRoom_mono D (by omega) _ (hGk_sub_rA α.1 (hbA_sub_Gk α hBd))
  have hCA2_finH_pf (α : A_idx) :
      {h : H | (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty}.Finite :=
    (step1_locallyFinite_finite_hits hOSB_lf
      (isCompact_range (C_A2 α).disc.framing.continuous)).subset
        fun _ ⟨y, hy1, hy2⟩ => ⟨y, hy2, hy1⟩
  have hCA2_hits_pf (α : A_idx) (h : H) :
      Disjoint (Set.range (C_A2 α).disc.core ∩
        ((S.G h.1).childB h.2).stage.toThickened.coreSurface) Z_fix_all :=
    Set.disjoint_left.mpr fun y ⟨hyC, hyCore⟩ hyZ =>
      (sub2_cap_range_sub (C_A2 α) (sub2_cap_core_sub_framing _ hyC)).elim
        (fun hO => (hCA2_open α hO).2 hyZ)
        (fun hBd => Set.disjoint_left.mp (hGk_disj_SB α.1 h) (hbA_sub_Gk α hBd)
          (sub2_core_sub_th ((S.G h.1).childB h.2).stage hyCore))
  refine ⟨{
    G_std := G_std'
    stage_eq := S.stage_eq
    body_pw := fun k₁ k₂ hne => (S.body_pw hne).mono (hGstd_body_sub k₁) (hGstd_body_sub k₂)
    hOpenCapsB := fun k₁ k₂ => disjoint_iUnion_left.mpr fun j => hOpenBnew_disj k₁ k₂ j
    hZstage_cl := hZstage_cl
    Λ_B := S.Λ_B
    hΛB0 := fun k j => (S.hB_bds k j).2.2.1
    ε_ext := E.ε_ext, δ_B' := E.δ_B', b_ext := E.b_ext
    G_kept := E.G_kept, T_ext := E.T_ext, D_ext := E.D_ext, Δ_ext := Δ_ext
    hε0 := E.hε0, hδB'32 := E.hδB'32
    hT_inter_D := E.hT_inter_D, hD_inj := E.hD_inj
    hD_sub_W := E.hD_sub, hΔ_sub_W := hΔ_sub_rA
    hD_disj_otherSB := E.hD_otherSB, hD_disj_tor := E.hD_tor
    hD_eq := E.hD_eq, hD_hits := E.hD_hits
    hΔ_open_disj_D := fun h => Set.disjoint_left.mpr fun _ hyO hyD =>
      (hΔ_open h hyO).2 (Or.inr (mem_iUnion.mpr ⟨h, hyD⟩))
    hΔ_disj_SB := fun h₁ h₂ => (hΔ_disj_ZSB h₁).mono_right (fun _ hy => mem_iUnion.mpr ⟨h₂, hy⟩)
    hGk_body_sub := fun _ => Subset.rfl
    hGk_sub_hop := hGk_sub_rA
    hChildB_sub_hop := fun h => union_subset
      ((le_of_eq (hGBnew_body h)).trans ((hSB_sub_rB h).trans (step1HopRoom_mono D (by omega) h.1)))
      (union_subset
        (iUnion_subset fun l => (hCB1t_sub_VB ⟨h, l, false⟩).trans sdiff_subset)
        (iUnion_subset fun l => (hCB1t_sub_VB ⟨h, l, true⟩).trans sdiff_subset))
    hDual_Gk := fun h => (S.dual_higherA_clear h.1 h.2).mono_right ((E.hGk_b h).trans subset_union_left)
    hDual_B := fun h => Disjoint.union_right
      ((S.dual_higherB_clear h.1 h.2).mono_right ((le_of_eq ((hGBnew_body h).trans
        (step1_height1_bodyCarrier_eq_thickening _).symm)).trans subset_union_left))
      (Disjoint.union_right
        (disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun _ hDu hyC =>
          (hCB1t_sub_VB ⟨h, l, false⟩ hyC).2 (Or.inl (Or.inl (Or.inl (Or.inl hDu)))))
        (disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun _ hDu hyC =>
          (hCB1t_sub_VB ⟨h, l, true⟩ hyC).2 (Or.inl (Or.inl (Or.inl (Or.inl hDu))))))
    O_SB := O_SB, Z_fix := fun _ => Z_fix_all, Z_forb := Z_forb
    hZforb_cl := hZforb_cl
    hZforb_dual := fun _ hy => Or.inl (Or.inl hy)
    hZforb_Gk := fun h _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hy⟩))
    hZforb_CBcore := fun h l => union_subset
      (fun _ hy => Or.inr (mem_iUnion.mpr ⟨⟨h, l, false⟩, hy⟩))
      (fun _ hy => Or.inr (mem_iUnion.mpr ⟨⟨h, l, true⟩, hy⟩))
    hZforb_disj_core := fun h => Disjoint.union_left (Disjoint.union_left
      ((S.dual_higherB_clear h.1 h.2).mono_right (((sub2_core_sub_th ((S.G h.1).childB h.2).stage).trans
        (le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm)).trans subset_union_left))
      (disjoint_iUnion_left.mpr fun h₁ => (hGk_disj_SB h₁ h).mono_right
        (sub2_core_sub_th ((S.G h.1).childB h.2).stage)))
      (hZCB_disj_SBcore h)
    hOSB_open := hOSB_open, hOSB_th := hOSB_th, hOSB_sub_hop := hOSB_sub
    hOSB_pw := hOSB_pw
    hOSB_K := fun h => (step1HopRoom_disj_K D rB h.1).mono_left (hOSB_sub h)
    hOSB_lf := hOSB_lf
    hZfix_cl := fun _ => hZfix_cl
    hZfix_bSB := fun h => (((S.G h.1).stage.toThickened.basisB_subset h.2).trans
      (subset_iUnion (fun k => (S.G k).stage.toThickened.thickening) h.1)).trans
      ((subset_union_right.trans subset_union_left).trans subset_union_left)
    hZfix_torInt := fun h l => by
      have hInt_tor : ((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4DInt ⊆
          ((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D := by
        rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpt, _⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hpt, trivial⟩, rfl⟩, rfl⟩
      have hInt_th : ((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4DInt ⊆
          ((S.G h.1).childB h.2).stage.toThickened.thickening :=
        hInt_tor.trans fun _ hx => by
          rw [((S.G h.1).childB h.2).stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hx⟩)
      refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
        (Disjoint.union_left (Disjoint.union_left ?_ ?_) (hZCB_disj_torInt h l)) ?_) ?_) ?_
      · exact (S.dual_higherB_clear h.1 h.2).mono_right ((hInt_th.trans
          (le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm)).trans subset_union_left)
      · exact disjoint_iUnion_left.mpr fun h₁ => (hGk_disj_SB h₁ h).mono_right hInt_th
      · exact (hTor_disj_Zstage h l).symm.mono_right hInt_tor
      · refine disjoint_iUnion_left.mpr fun h₁ => ?_
        by_cases heq : h₁ = h
        · subst heq; exact (E.hD_tor h₁ l).mono_right hInt_tor
        · exact (E.hD_otherSB h₁ h heq).mono_right hInt_th
      · exact disjoint_iUnion_left.mpr fun h₁ =>
          (hΔ_disj_ZSB h₁).mono_right (fun _ hy => mem_iUnion.mpr ⟨h, hInt_th hy⟩)
    hZfix_torCore := fun h l => by
      have hCore_tor : ((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorusCore ⊆
          ((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D := by
        rintro _ ⟨_, ⟨⟨θ, φ⟩, hpt, rfl⟩, rfl⟩
        exact ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpt, trivial⟩, rfl⟩, rfl⟩
      have hCore_th : ((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorusCore ⊆
          ((S.G h.1).childB h.2).stage.toThickened.thickening :=
        (hTorCore_sub_core h l).trans (sub2_core_sub_th ((S.G h.1).childB h.2).stage)
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (Disjoint.union_right (Disjoint.union_right ?_ ?_) ((hZCB_disj_SBcore h).symm.mono_left (hTorCore_sub_core h l)))
        ((hTor_disj_Zstage h l).mono_left hCore_tor)) ?_) ?_
      · exact (S.dual_higherB_clear h.1 h.2).symm.mono_left ((hCore_th.trans
          (le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm)).trans subset_union_left)
      · exact disjoint_iUnion_right.mpr fun h₁ => (hGk_disj_SB h₁ h).symm.mono_left hCore_th
      · refine disjoint_iUnion_right.mpr fun h₁ => ?_
        by_cases heq : h₁ = h
        · subst heq; exact (E.hD_tor h₁ l).symm.mono_left hCore_tor
        · exact (E.hD_otherSB h₁ h heq).symm.mono_left hCore_th
      · exact disjoint_iUnion_right.mpr fun h₁ =>
          (hΔ_disj_ZSB h₁).symm.mono_left (fun _ hy => mem_iUnion.mpr ⟨h, hCore_th hy⟩)
    hZfix_forb := fun _ _ hy => Or.inl (Or.inl (Or.inl hy))
    hZfix_stage := fun _ k _ hy => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hy⟩)))
    hZfix_Dext := fun _ h₂ _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨h₂, hy⟩))
    hZfix_Δext := fun _ h₂ _ hy => Or.inr (mem_iUnion.mpr ⟨h₂, hy⟩)
    hD_disj_Z := fun h => Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (E.hD_dual h) (disjoint_iUnion_right.mpr (E.hD_Gk h)))
      (disjoint_iUnion_right.mpr fun β => Set.disjoint_left.mpr fun y hyD hyC =>
        (hCB1t_sub_VB β (sub2_cap_core_sub_framing _ hyC)).2
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hyD⟩))))))
      (disjoint_iUnion_right.mpr (E.hD_stage h))
    hΔ_disj_Z := fun h => Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (hΔ_disj_dual h) (hΔ_disj_Gk h))
      (disjoint_iUnion_right.mpr fun β => Set.disjoint_left.mpr fun y hyΔ hyC =>
        (hCB1t_sub_VB β (sub2_cap_core_sub_framing _ hyC)).2
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hyΔ⟩)))))
      (hΔ_disj_stage h)
    C_A2 := C_A2
    hCA2_sub := hCA2_sub_rA2
    hCA2_open_disj_Z := fun α => Set.disjoint_left.mpr fun _ hyO hyZ =>
      (hCA2_open α hyO).2 (hyZ.elim (fun h1 => Or.inl (Or.inl (Or.inl h1))) (fun h2 => Or.inl (Or.inl (Or.inr h2))))
    hCA2_disj_Dext := fun α h => Set.disjoint_left.mpr fun y hyC hyD =>
      (sub2_cap_range_sub (C_A2 α) hyC).elim
        (fun hO => (hCA2_open α hO).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hyD⟩))))
        (fun hBd => Set.disjoint_left.mp (E.hD_Gk h α.1) hyD (hbA_sub_Gk α hBd))
    hCA2_disj_Δext := fun α h => Set.disjoint_left.mpr fun y hyC hyΔ =>
      (sub2_cap_range_sub (C_A2 α) hyC).elim
        (fun hO => (hCA2_open α hO).2 (Or.inr (mem_iUnion.mpr ⟨h, hyΔ⟩)))
        (fun hBd => Set.disjoint_left.mp (hΔ_disj_Gk h) hyΔ (mem_iUnion.mpr ⟨α.1, hbA_sub_Gk α hBd⟩))
    hCA2_bdy_disj_SB := fun α h => (hGk_disj_SB α.1 h).mono_left (hbA_sub_Gk α)
    hCA2_finH := hCA2_finH_pf
    hCA2_finA := fun h => by
      have hK_fin := sub2_finite_hop_hits D (m := rB) (n := rA2) (by omega) (by omega) h.1
      refine (hK_fin.biUnion fun k _ => Set.finite_iUnion fun j : Fin (S.G k).stage.toThickened.genus =>
        (Set.finite_univ (α := SmoothModelGrope4D.LeafIdx (E.G_kept ⟨k, j⟩))).image
          fun ℓ => (⟨⟨k, j⟩, ℓ⟩ : A_idx)).subset ?_
      rintro α ⟨y, hyC, hyO⟩
      exact mem_iUnion₂.mpr ⟨α.1.1, ⟨y, hOSB_sub h hyO, hCA2_sub_rA2 α hyC⟩,
        mem_iUnion.mpr ⟨α.1.2, α.2, trivial, rfl⟩⟩
    hCA2_bdy_fix := fun α _ _ hy =>
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨α.1, hbA_sub_Gk α hy⟩))))))
    hCA2_hits_disj_Z := hCA2_hits_pf
    hCA2_disj_t1 := fun α h l side => Set.disjoint_left.mpr fun y hyC hyt => by
      have hmem : y ∈ Set.range (C_B1t ⟨h, l, side⟩).disc.core := by
        cases side
        · exact step1_basisCore_t1_subset_capCore ((S.G h.1).childB h.2).stage l false (C_B1t ⟨h, l, false⟩) hyt
        · exact step1_basisCore_t1_subset_capCore ((S.G h.1).childB h.2).stage l true (C_B1t ⟨h, l, true⟩) hyt
      rcases sub2_cap_range_sub (C_A2 α) (sub2_cap_core_sub_framing _ hyC) with hO | hBd
      · exact (hCA2_open α hO).2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨h, l, side⟩, hmem⟩)))))
      · exact (hCB1t_sub_VB ⟨h, l, side⟩ (sub2_cap_core_sub_framing _ hmem)).2
          (Or.inr (mem_iUnion.mpr ⟨α.1, hbA_sub_Gk α hBd⟩))
    hCA2_selfFin := hCA2_selfFin
    hCA2_pairFin := hCA2_pairFin }⟩

end Sub2bPrep

#print axioms step1A_sub2_l17_4_prepExact

end Poincare4DModern.Core
