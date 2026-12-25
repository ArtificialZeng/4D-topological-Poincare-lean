import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub2aExtDual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Hop25B4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (L17.5d): Dual-Avoiding Standardization & Exterior Family (25B)
(`OAI_SwarmP1BDirect_Step1_L17_5_ExtStd4D`)

Produces `Step1L17_5SepStdExt` from `F : Step1ASepAsymFamily D a flipped rA rB` under any
`LocallyFinite (step1HopRoom D rA)` (including `2 * rA + 1 ≤ 25_000_000_000` via `Hop25B4D`),
preserving `capsA_disj_capsB`, exact `(rA, rB)` hop budgets, `step1DualUnion D` clearance, and
exposing pairwise-disjoint open exterior neighborhoods `V_ext h ⊇ range (D_ext h).disc.framing`,
`hD_pw`, and `hT_c : capsCarrier (T_ext h) ⊆ capsCarrier ((G h.1).childA h.2)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

lemma step1_l17_5_hopRoom_union_bdy_lf (D : P1BDirectPreparedData ε P OG)
    {n : ℕ} (hlf : LocallyFinite (step1HopRoom D n)) :
    LocallyFinite (fun k : OG.κ => step1HopRoom D n k ∪ Set.range (OG.b_W k).map) := by
  have h2 : LocallyFinite (fun k : OG.κ => Set.range (OG.b_W k).map) :=
    D.hNlf.subset fun k => ((D.G_W k).stage1.toThickened.bdry_subset.trans
      (fun _ hx => (D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl hx)))).trans
      (D.hGW_sub k)
  intro x
  obtain ⟨U₁, hU₁, hf₁⟩ := hlf x
  obtain ⟨U₂, hU₂, hf₂⟩ := h2 x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hf₁.union hf₂).subset ?_⟩
  rintro k ⟨y, hy1 | hy2, hxy1, hxy2⟩
  · exact Or.inl ⟨y, hy1, hxy1⟩
  · exact Or.inr ⟨y, hy2, hxy2⟩

/-- Standardized separated `(a + 1, 1)` family + pairwise-disjoint dual-avoiding exterior
`(G_kept, T_ext, D_ext, V_ext)` bundle for Lemma 17.5. -/
structure Step1L17_5SepStdExt (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ)
    extends Step1AStdFamily D a flipped rA rB where
  capsA_disj_capsB : ∀ k₁ k₂, Disjoint (G k₁).capsACarrier (G k₂).capsBCarrier
  ε_ext : (Σ k : OG.κ, Fin (G k).stage.toThickened.genus) → ℝ
  δ_B' : (Σ k : OG.κ, Fin (G k).stage.toThickened.genus) → ℝ
  b_ext : (Σ k : OG.κ, Fin (G k).stage.toThickened.genus) → FramedDiskBoundary M OG.obstacleW
  G_kept : ∀ h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus,
    SmoothModelGrope4D ((G h.1).stage.toThickened.basisA h.2) (a + 1)
  T_ext : ∀ h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus, SmoothModelGrope4D (b_ext h) (a + 1)
  D_ext : ∀ h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus, SmoothCap4D (b_ext h)
  V_ext : (Σ k : OG.κ, Fin (G k).stage.toThickened.genus) → Set M
  hε0 : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus), 0 < ε_ext h
  hδB'32 : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus), δ_B' h ≤ 1 / 32
  hVext_open : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus), IsOpen (V_ext h)
  hVext_sub : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus), V_ext h ⊆ step1HopRoom D rA h.1
  hVext_pw : Pairwise fun (h₁ h₂ : Σ k : OG.κ, Fin (G k).stage.toThickened.genus) =>
    Disjoint (V_ext h₁) (V_ext h₂)
  hD_sub_Vext : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    Set.range (D_ext h).disc.framing ⊆ V_ext h
  hGk_b : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2)
  hGk_c : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    SmoothModelGrope4D.capsCarrier (G_kept h) ⊆ SmoothModelGrope4D.capsCarrier ((G h.1).childA h.2)
  hGk_o : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    SmoothModelGrope4D.openCapsCarrier (G_kept h) ⊆ SmoothModelGrope4D.openCapsCarrier ((G h.1).childA h.2)
  hT_sub : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (T_ext h) ⊆ step1HopRoom D rA h.1
  hT_c : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    SmoothModelGrope4D.capsCarrier (T_ext h) ⊆ SmoothModelGrope4D.capsCarrier ((G h.1).childA h.2)
  hT_o : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    SmoothModelGrope4D.openCapsCarrier (T_ext h) ⊆ SmoothModelGrope4D.openCapsCarrier ((G h.1).childA h.2)
  hT_dual : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h)) (step1DualUnion D)
  hT_pw : Pairwise fun (h₁ h₂ : Σ k : OG.κ, Fin (G k).stage.toThickened.genus) =>
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (SmoothModelGrope4D.bodyCarrier (T_ext h₂))
  hT_Gk : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (SmoothModelGrope4D.bodyCarrier (G_kept h₂))
  hT_stage : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus) (k : OG.κ),
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h)) (G k).stage.toThickened.thickening
  hT_SB : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁))
      ((G h₂.1).childB h₂.2).stage.toThickened.thickening
  hT_inter_D : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (T_ext h) ∩ Set.range (D_ext h).disc.framing = Set.range (b_ext h).map
  hT_disj_otherD : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G k).stage.toThickened.genus), h₁ ≠ h₂ →
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (Set.range (D_ext h₂).disc.framing)
  hD_inj : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    Set.InjOn (D_ext h).disc.framing Set.univ
  hD_pw : Pairwise fun (h₁ h₂ : Σ k : OG.κ, Fin (G k).stage.toThickened.genus) =>
    Disjoint (Set.range (D_ext h₁).disc.framing) (Set.range (D_ext h₂).disc.framing)
  hD_dual : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    Disjoint (Set.range (D_ext h).disc.framing) (step1DualUnion D)
  hD_Gk : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G k).stage.toThickened.genus),
    Disjoint (Set.range (D_ext h₁).disc.framing) (SmoothModelGrope4D.bodyCarrier (G_kept h₂))
  hD_stage : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus) (k : OG.κ),
    Disjoint (Set.range (D_ext h).disc.framing) (G k).stage.toThickened.thickening
  hD_otherSB : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G k).stage.toThickened.genus), h₁ ≠ h₂ →
    Disjoint (Set.range (D_ext h₁).disc.framing) ((G h₂.1).childB h₂.2).stage.toThickened.thickening
  hD_tor : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus)
    (l : Fin ((G h.1).childB h.2).stage.toThickened.genus),
    Disjoint (Set.range (D_ext h).disc.framing)
      (((G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D)
  hD_caps : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus) (k : OG.κ),
    Disjoint (Set.range (D_ext h).disc.framing) ((G k).capsACarrier ∪ (G k).capsBCarrier)
  hT_openCaps : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus) (k : OG.κ),
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h))
      ((G k).openCapsACarrier ∪ (G k).openCapsBCarrier)
  hD_eq : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus) (p : StandardHandle),
    (D_ext h).disc.framing p =
      (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε_ext h) (gropeShiftBound (a + 1))
        (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (handleToEuc4 p)))
  hD_hits : ∀ (h : Σ k : OG.κ, Fin (G k).stage.toThickened.genus)
    (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
    let S_B := ((G h.1).childB h.2).stage
    let u_h := extMeridHitPt (ε_ext h) (Λ_B h.1 h.2) (Real.sin (gropeShiftBound (a + 1)) / 8) s
    let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
    1 - δ_B' h < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
    (D_ext h).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
      S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
    (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
      (D_ext h).disc.framing (x, v_s) = y →
      x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
    IsManifoldTransverseAt 4
      (fun x : Euc2 => (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε_ext h) (gropeShiftBound (a + 1))
        (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h

private lemma step1_l17_5_bip_caps_sub {D : P1BDirectPreparedData ε P OG}
    {a rA rB : ℕ} {flipped : Bool} (hle : rB ≤ rA)
    (F : Step1ABipGropeFamily D (a + 1) 1 flipped rA rB) (k : OG.κ) :
    (F.G k).capsACarrier ∪ (F.G k).capsBCarrier ⊆ step1HopRoom D rA k := by
  rintro y (hA | hB)
  · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact F.childA_sub k j (Or.inr hj)
  · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact step1HopRoom_mono D hle k (F.childB_sub k j (Or.inr hj))

private lemma step1_l17_5_bip_body_sub {D : P1BDirectPreparedData ε P OG}
    {a rA rB : ℕ} {flipped : Bool} (hle : rB ≤ rA)
    (F : Step1ABipGropeFamily D (a + 1) 1 flipped rA rB) (k : OG.κ) :
    (F.G k).bodyCarrier \ Set.range (OG.b_W k).map ⊆ step1HopRoom D rA k := by
  rintro y ⟨(hS | hA) | hB, hnb⟩
  · exact step1BaseRoom_subset_hopRoom D rA k
      (step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped k ⟨F.stage_eq k ▸ hS, hnb⟩)
  · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact F.childA_sub k j (Or.inl hj)
  · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact step1HopRoom_mono D hle k (F.childB_sub k j (Or.inl hj))

/-- Standardizes a separated `(a + 1, 1)` family avoiding `step1DualUnion D` (preserving
`capsA_disj_capsB` and both `(rA, rB)` hop budgets!) and constructs the dual-avoiding pairwise-disjoint
exterior family `(G_kept, T_ext, D_ext, V_ext)`. -/
theorem step1_l17_5_std_and_ext {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (hle : rB ≤ rA) (hlfA : LocallyFinite (step1HopRoom D rA))
    (F : Step1ASepAsymFamily D a flipped rA rB) :
    Nonempty (Step1L17_5SepStdExt D a flipped rA rB) := by
  classical
  let Z_dual : Set M := step1DualUnion D
  have hZdual_cl : IsClosed Z_dual := step1A_sub2_isClosed_dualUnion D
  have hW_lf : LocallyFinite (fun k : OG.κ => step1HopRoom D rA k ∪ Set.range (OG.b_W k).map) :=
    step1_l17_5_hopRoom_union_bdy_lf D hlfA
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hTor_disj_dual (k : OG.κ) (j : Fin (F.G k).stage.toThickened.genus) :
      Disjoint ((F.G k).stage.torusMap j '' modelPuncturedTorus4D) Z_dual := by
    have hs := F.stage_eq k
    have h0 := step1A_sub2_stage_torus_disj_dualUnion D flipped k (hs ▸ j)
    generalize hst : step1StageFor D flipped k = S0 at hs h0
    subst hs; exact h0
  -- Part 1: Dual-avoiding outer-collar standardization inside `step1BaseRoom D k \ Z_dual`!
  let G := F.G
  let AllCaps0 : Set M := ⋃ k : OG.κ, ((G k).capsACarrier ∪ (G k).capsBCarrier)
  have hAllCaps0_cl : IsClosed AllCaps0 :=
    (hlfA.subset (step1_l17_5_bip_caps_sub hle F.toStep1ABipGropeFamily)).isClosed_iUnion
      fun k => (step1_isCompact_asymCaps (G k)).isClosed
  have hBody0_lf : LocallyFinite (fun k : OG.κ => (G k).bodyCarrier) := hW_lf.subset fun k y hy => by
    by_cases hb : y ∈ Set.range (OG.b_W k).map
    · exact Or.inr hb
    · exact Or.inl (step1_l17_5_bip_body_sub hle F.toStep1ABipGropeFamily k ⟨hy, hb⟩)
  let Idx := Σ k : OG.κ, Fin (G k).stage.toThickened.genus × Bool
  let bdyOf (i : Idx) : Set M :=
    Set.range (if i.2.2 then (G i.1).stage.toThickened.basisB i.2.1
      else (G i.1).stage.toThickened.basisA i.2.1).map
  let childBodyOf (i : Idx) : Set M :=
    if i.2.2 then SmoothModelGrope4D.bodyCarrier ((G i.1).childB i.2.1)
    else SmoothModelGrope4D.bodyCarrier ((G i.1).childA i.2.1)
  have hbdy_sub_tor (i : Idx) : bdyOf i ⊆ (G i.1).stage.torusMap i.2.1 '' modelPuncturedTorus4D := by
    dsimp only [bdyOf]; split_ifs
    · exact fun _ hy => ((G i.1).stage.basisB_subset_bdry i.2.1 hy).1
    · exact fun _ hy => ((G i.1).stage.basisA_subset_bdry i.2.1 hy).1
  have hbdy_sub_stage (i : Idx) : bdyOf i ⊆ (G i.1).stage.toThickened.thickening := by
    dsimp only [bdyOf]; split_ifs
    · exact (G i.1).stage.toThickened.basisB_subset i.2.1
    · exact (G i.1).stage.toThickened.basisA_subset i.2.1
  have hbdy_sub_base (i : Idx) : bdyOf i ⊆ step1BaseRoom D i.1 := fun y hy =>
    step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped i.1 ⟨F.stage_eq i.1 ▸ hbdy_sub_stage i hy,
      Set.disjoint_left.mp (torusMap_disjoint_bdy (G i.1).stage i.2.1) (hbdy_sub_tor i hy)⟩
  have hChildBody_pw : Pairwise fun i₁ i₂ : Idx => Disjoint (childBodyOf i₁) (childBodyOf i₂) := by
    intro i₁ i₂ hne
    by_cases hk : i₁.1 = i₂.1
    · rcases i₁ with ⟨k₁, j₁, s₁⟩; rcases i₂ with ⟨k₂, j₂, s₂⟩; dsimp only at hk; subst hk
      let toSum : Fin (G k₁).stage.toThickened.genus × Bool →
          Fin (G k₁).stage.toThickened.genus ⊕ Fin (G k₁).stage.toThickened.genus :=
        fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      have hneS : toSum (j₁, s₁) ≠ toSum (j₂, s₂) := fun heq => hne (by
        cases s₁ <;> cases s₂ <;> simp [toSum] at heq <;> subst heq <;> rfl)
      have h := (G k₁).child_body_pw hneS
      cases s₁ <;> cases s₂ <;> simpa [childBodyOf, toSum] using h
    · refine (F.body_pw hk).mono ?_ ?_ <;> (dsimp only [childBodyOf, SmoothModelAsymGrope4D.bodyCarrier]; split_ifs)
      · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G i₁.1).childB l)) _).trans subset_union_right
      · exact ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G i₁.1).childA l)) _).trans subset_union_right).trans subset_union_left
      · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G i₂.1).childB l)) _).trans subset_union_right
      · exact ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G i₂.1).childA l)) _).trans subset_union_right).trans subset_union_left
  have hbdy_sub_child (i : Idx) : bdyOf i ⊆ childBodyOf i := by
    dsimp only [bdyOf, childBodyOf]; split_ifs
    · exact (G i.1).childB_inter_stage i.2.1 ▸ inter_subset_left
    · exact (G i.1).childA_inter_stage i.2.1 ▸ inter_subset_left
  let OthBody (i : Idx) : Set M :=
    (⋃ k' : OG.κ, if k' = i.1 then ∅ else (G k').bodyCarrier) ∪
    (⋃ p : Fin (G i.1).stage.toThickened.genus × Bool, if p = i.2 then ∅ else childBodyOf ⟨i.1, p⟩)
  have hOth_cl (i : Idx) : IsClosed (OthBody i) :=
    ((hBody0_lf.subset fun k' => by split_ifs <;> simp).isClosed_iUnion fun k' => by
      split_ifs; exact isClosed_empty; exact (step1_isCompact_asymBody (G k')).isClosed).union
      (isClosed_iUnion_of_finite fun p => by
        split_ifs; exact isClosed_empty
        dsimp only [childBodyOf]; split_ifs <;> exact (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed)
  let U_col (i : Idx) : Set M := (step1BaseRoom D i.1 \ (AllCaps0 ∪ OthBody i)) \ Z_dual
  have hbdy_sub_U (i : Idx) : bdyOf i ⊆ U_col i := fun y hy => by
    refine ⟨⟨hbdy_sub_base i hy, fun h => h.elim
      (fun hC => Set.disjoint_left.mp (disjoint_iUnion_left.mpr fun k₁ =>
        step1_asymGrope_allCaps_disj_stages G F.body_pw F.openCaps_disj_body k₁ i.1) hC (hbdy_sub_stage i hy))
      (fun hO => hO.elim
        (fun h1 => by
          rcases mem_iUnion.mp h1 with ⟨k', hk'⟩; split_ifs at hk' with hk; exact hk'
          exact Set.disjoint_left.mp (F.body_pw (Ne.symm hk))
            (subset_union_left (subset_union_left (hbdy_sub_stage i hy))) hk')
        (fun h2 => by
          rcases mem_iUnion.mp h2 with ⟨p, hp⟩; split_ifs at hp with hpe; exact hp
          rcases i with ⟨k, q⟩
          exact Set.disjoint_left.mp (hChildBody_pw (show (⟨k, q⟩ : Idx) ≠ ⟨k, p⟩ from
            fun h => hpe (eq_of_heq (Sigma.mk.inj h).2).symm)) (hbdy_sub_child ⟨k, q⟩ hy) hp))⟩,
      Set.disjoint_left.mp (hTor_disj_dual i.1 i.2.1) (hbdy_sub_tor i hy)⟩
  obtain ⟨V_col, hVcol_open, hVcol_bdy, hVcol_sub, hVcol_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds bdyOf U_col
      (fun i => by dsimp only [bdyOf]; split_ifs <;> exact isCompact_range (FramedDiskBoundary.isEmbedding _).continuous)
      (fun i => ((step1BaseRoom_isOpen D i.1).sdiff (hAllCaps0_cl.union (hOth_cl i))).sdiff hZdual_cl)
      hbdy_sub_U (fun i₁ i₂ hne => (hChildBody_pw hne).mono (hbdy_sub_child i₁) (hbdy_sub_child i₂))
      ((step1_locallyFinite_sigma_of_finite hlfA fun k => inferInstance).subset fun i =>
        (hbdy_sub_base i).trans (step1BaseRoom_subset_hopRoom D rA i.1))
  have hBase_K (k : OG.κ) : Disjoint (step1BaseRoom D k) OG.obstacleW :=
    (step1HopRoom_disj_K D rA k).mono_left (step1BaseRoom_subset_hopRoom D rA k)
  have hA_ex : ∀ k j, ∃ (GA : SmoothModelGrope4D ((G k).stage.toThickened.basisA j) (a + 1)) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        GA.stage.baseMap (handleToEuc4 p) =
          (G k).stage.torusMap j (extBasisModel4D false (collarLinMap Λ (handleToEuc4 p)))) ∧
      SmoothModelGrope4D.bodyCarrier GA ⊆
        SmoothModelGrope4D.bodyCarrier ((G k).childA j) ∪ (V_col ⟨k, j, false⟩ \ (G k).stage.toThickened.thickening) ∧
      SmoothModelGrope4D.bodyCarrier GA ∩ (G k).stage.toThickened.thickening =
        Set.range ((G k).stage.toThickened.basisA j).map ∧
      SmoothModelGrope4D.capsCarrier GA = SmoothModelGrope4D.capsCarrier ((G k).childA j) ∧
      SmoothModelGrope4D.openCapsCarrier GA = SmoothModelGrope4D.openCapsCarrier ((G k).childA j) := fun k j => by
    obtain ⟨GA, δ, Λ, h1, h2, h3, h4, -, h5, h6, h7, h8, h9, -⟩ :=
      exists_grope_standardized_extCollar (G k).stage j false ((G k).childA j)
        ((G k).stage.basisA_eq j) ((G k).childA_inter_stage j)
        (V_col ⟨k, j, false⟩) (hVcol_open _) (by simpa [bdyOf] using hVcol_bdy ⟨k, j, false⟩)
        ((hBase_K k).mono_left ((hVcol_sub _).trans (sdiff_subset.trans sdiff_subset)))
        (Set.disjoint_left.mpr fun _ hyV hyO => (hVcol_sub _ hyV).1.2 (Or.inl (mem_iUnion.mpr ⟨k,
          Or.inl (mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hyO⟩)⟩)))
        ∅ isClosed_empty (empty_disjoint _)
    exact ⟨GA, δ, Λ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hB_ex : ∀ k j, ∃ (GB : SmoothModelGrope4D ((G k).stage.toThickened.basisB j) 1) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        GB.stage.baseMap (handleToEuc4 p) =
          (G k).stage.torusMap j (extBasisModel4D true (collarLinMap Λ (handleToEuc4 p)))) ∧
      SmoothModelGrope4D.bodyCarrier GB ⊆
        SmoothModelGrope4D.bodyCarrier ((G k).childB j) ∪ (V_col ⟨k, j, true⟩ \ (G k).stage.toThickened.thickening) ∧
      SmoothModelGrope4D.bodyCarrier GB ∩ (G k).stage.toThickened.thickening =
        Set.range ((G k).stage.toThickened.basisB j).map ∧
      SmoothModelGrope4D.capsCarrier GB = SmoothModelGrope4D.capsCarrier ((G k).childB j) ∧
      SmoothModelGrope4D.openCapsCarrier GB = SmoothModelGrope4D.openCapsCarrier ((G k).childB j) := fun k j => by
    obtain ⟨GB, δ, Λ, h1, h2, h3, h4, -, h5, h6, h7, h8, h9, -⟩ :=
      exists_grope_standardized_extCollar (G k).stage j true ((G k).childB j)
        ((G k).stage.basisB_eq j) ((G k).childB_inter_stage j)
        (V_col ⟨k, j, true⟩) (hVcol_open _) (by simpa [bdyOf] using hVcol_bdy ⟨k, j, true⟩)
        ((hBase_K k).mono_left ((hVcol_sub _).trans (sdiff_subset.trans sdiff_subset)))
        (Set.disjoint_left.mpr fun _ hyV hyO => (hVcol_sub _ hyV).1.2 (Or.inl (mem_iUnion.mpr ⟨k,
          Or.inr (mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hyO⟩)⟩)))
        ∅ isClosed_empty (empty_disjoint _)
    exact ⟨GB, δ, Λ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  choose GA δ_A Λ_A hδA0 hδA8 hΛA0 hΛA2 hGA_col hGA_body hGA_inter hGA_caps hGA_ocaps using hA_ex
  choose GB δ_B Λ_B hδB0 hδB8 hΛB0 hΛB2 hGB_col hGB_body hGB_inter hGB_caps hGB_ocaps using hB_ex
  have hNewChild_pw (k : OG.κ) : Pairwise fun s₁ s₂ : Fin (G k).stage.toThickened.genus ⊕ Fin (G k).stage.toThickened.genus =>
      Disjoint (Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (GA k j))
          (fun j => SmoothModelGrope4D.bodyCarrier (GB k j)) s₁)
        (Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (GA k j))
          (fun j => SmoothModelGrope4D.bodyCarrier (GB k j)) s₂) := by
    let toP : Fin (G k).stage.toThickened.genus ⊕ Fin (G k).stage.toThickened.genus →
        Fin (G k).stage.toThickened.genus × Bool := Sum.elim (fun j => (j, false)) (fun j => (j, true))
    have hsub (s) : Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (GA k j))
          (fun j => SmoothModelGrope4D.bodyCarrier (GB k j)) s ⊆
        childBodyOf ⟨k, toP s⟩ ∪ V_col ⟨k, toP s⟩ := by
      cases s with
      | inl j => exact (hGA_body k j).trans (union_subset_union_right _ sdiff_subset)
      | inr j => exact (hGB_body k j).trans (union_subset_union_right _ sdiff_subset)
    intro s₁ s₂ hne
    have hpne : toP s₁ ≠ toP s₂ := fun h => hne (by cases s₁ <;> cases s₂ <;> simp [toP] at h <;> subst h <;> rfl)
    refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
    rcases hsub s₁ hy1 with h1 | h1 <;> rcases hsub s₂ hy2 with h2 | h2
    · exact Set.disjoint_left.mp (hChildBody_pw fun h => hpne (eq_of_heq (Sigma.mk.inj h).2)) h1 h2
    · exact (hVcol_sub ⟨k, toP s₂⟩ h2).1.2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨toP s₁, by simp [hpne, h1]⟩)))
    · exact (hVcol_sub ⟨k, toP s₁⟩ h1).1.2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨toP s₂, by simp [hpne.symm, h2]⟩)))
    · exact Set.disjoint_left.mp (hVcol_pw fun h => hpne (eq_of_heq (Sigma.mk.inj h).2)) h1 h2
  let G_std (k : OG.κ) : SmoothModelAsymGrope4D (OG.b_W k) (a + 1) 1 :=
    { stage := (G k).stage, childA := GA k, childB := GB k
      childA_inter_stage := hGA_inter k, childB_inter_stage := hGB_inter k
      child_body_pw := hNewChild_pw k
      child_openCaps_disj_body := fun s => Set.disjoint_left.mpr fun y hyO hyB => by
        have hyO' : y ∈ (G k).openCapsACarrier ∪ (G k).openCapsBCarrier := by
          cases s with
          | inl j => exact Or.inl (mem_iUnion.mpr ⟨j, by rw [← hGA_ocaps k j]; exact hyO⟩)
          | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, by rw [← hGB_ocaps k j]; exact hyO⟩)
        have hcapM : y ∈ AllCaps0 := mem_iUnion.mpr ⟨k, hyO'.elim
          (fun hA => Or.inl (by rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hj⟩))
          (fun hB => Or.inr (by rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hj⟩))⟩
        rcases hyB with (hS | hA) | hB
        · exact Set.disjoint_left.mp (F.openCaps_disj_body k k) hyO' (Or.inl (Or.inl hS))
        · rcases mem_iUnion.mp hA with ⟨j, hj⟩
          rcases hGA_body k j hj with ho | hv
          · exact Set.disjoint_left.mp (F.openCaps_disj_body k k) hyO' (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, ho⟩)))
          · exact (hVcol_sub _ hv.1).1.2 (Or.inl hcapM)
        · rcases mem_iUnion.mp hB with ⟨j, hj⟩
          rcases hGB_body k j hj with ho | hv
          · exact Set.disjoint_left.mp (F.openCaps_disj_body k k) hyO' (Or.inr (mem_iUnion.mpr ⟨j, ho⟩))
          · exact (hVcol_sub _ hv.1).1.2 (Or.inl hcapM) }
  have hNewBody_sub (k : OG.κ) : (G_std k).bodyCarrier ⊆
      (G k).bodyCarrier ∪ ⋃ (j : Fin (G k).stage.toThickened.genus) (s : Bool), V_col ⟨k, j, s⟩ := by
    rintro y ((hS | hA) | hB)
    · exact Or.inl (Or.inl (Or.inl hS))
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGA_body k j hj with ho | hv
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, ho⟩)))
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, false, hv.1⟩)
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGB_body k j hj with ho | hv
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, ho⟩))
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, true, hv.1⟩)
  have hStd_body_pw : Pairwise fun k₁ k₂ => Disjoint (G_std k₁).bodyCarrier (G_std k₂).bodyCarrier := fun k₁ k₂ hne =>
    Set.disjoint_left.mpr fun y hy1 hy2 => by
      rcases hNewBody_sub k₁ hy1 with h1 | h1 <;> rcases hNewBody_sub k₂ hy2 with h2 | h2
      · exact Set.disjoint_left.mp (F.body_pw hne) h1 h2
      · rcases mem_iUnion₂.mp h2 with ⟨j, s, hv⟩
        exact (hVcol_sub _ hv).1.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k₁, by simp [hne, h1]⟩)))
      · rcases mem_iUnion₂.mp h1 with ⟨j, s, hv⟩
        exact (hVcol_sub _ hv).1.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k₂, by simp [hne.symm, h2]⟩)))
      · rcases mem_iUnion₂.mp h1 with ⟨j₁, s₁, hv1⟩; rcases mem_iUnion₂.mp h2 with ⟨j₂, s₂, hv2⟩
        exact Set.disjoint_left.mp (hVcol_pw fun h => hne (by cases h; rfl)) hv1 hv2
  have hStd_capsA (k : OG.κ) : (G_std k).capsACarrier = (G k).capsACarrier := by
    simp [SmoothModelAsymGrope4D.capsACarrier, G_std, hGA_caps]
  have hStd_capsB (k : OG.κ) : (G_std k).capsBCarrier = (G k).capsBCarrier := by
    simp [SmoothModelAsymGrope4D.capsBCarrier, G_std, hGB_caps]
  have hStd_openA (k : OG.κ) : (G_std k).openCapsACarrier = (G k).openCapsACarrier := by
    simp [SmoothModelAsymGrope4D.openCapsACarrier, G_std, hGA_ocaps]
  have hStd_openB (k : OG.κ) : (G_std k).openCapsBCarrier = (G k).openCapsBCarrier := by
    simp [SmoothModelAsymGrope4D.openCapsBCarrier, G_std, hGB_ocaps]
  have hStd_open_disj (k₁ k₂ : OG.κ) :
      Disjoint ((G_std k₁).openCapsACarrier ∪ (G_std k₁).openCapsBCarrier) (G_std k₂).bodyCarrier := by
    rw [hStd_openA, hStd_openB]; refine Set.disjoint_left.mpr fun y hyO hyB => ?_
    rcases hNewBody_sub k₂ hyB with ho | hv
    · exact Set.disjoint_left.mp (F.openCaps_disj_body k₁ k₂) hyO ho
    · rcases mem_iUnion₂.mp hv with ⟨j, s, hvj⟩
      refine (hVcol_sub _ hvj).1.2 (Or.inl (mem_iUnion.mpr ⟨k₁, hyO.elim
        (fun hA => Or.inl (by rcases mem_iUnion.mp hA with ⟨j', hj'⟩; exact mem_iUnion.mpr ⟨j', step1_grope_openCaps_sub_caps _ hj'⟩))
        (fun hB => Or.inr (by rcases mem_iUnion.mp hB with ⟨j', hj'⟩; exact mem_iUnion.mpr ⟨j', step1_grope_openCaps_sub_caps _ hj'⟩))⟩))
  have hStd_childA_sub (k : OG.κ) (j : Fin (G_std k).stage.toThickened.genus) :
      SmoothModelGrope4D.carrier ((G_std k).childA j) ⊆ step1HopRoom D rA k :=
    union_subset ((hGA_body k j).trans (union_subset (fun _ h => F.childA_sub k j (Or.inl h))
      fun _ hv => step1BaseRoom_subset_hopRoom D rA k (hVcol_sub _ hv.1).1.1))
      (by change SmoothModelGrope4D.capsCarrier (GA k j) ⊆ _; rw [hGA_caps]; exact fun _ h => F.childA_sub k j (Or.inr h))
  have hStd_childB_sub (k : OG.κ) (j : Fin (G_std k).stage.toThickened.genus) :
      SmoothModelGrope4D.carrier ((G_std k).childB j) ⊆ step1HopRoom D rB k :=
    union_subset ((hGB_body k j).trans (union_subset (fun _ h => F.childB_sub k j (Or.inl h))
      fun _ hv => step1BaseRoom_subset_hopRoom D rB k (hVcol_sub _ hv.1).1.1))
      (by change SmoothModelGrope4D.capsCarrier (GB k j) ⊆ _; rw [hGB_caps]; exact fun _ h => F.childB_sub k j (Or.inr h))
  have hStd_dualA (k : OG.κ) (j : Fin (G_std k).stage.toThickened.genus) :
      Disjoint Z_dual (SmoothModelGrope4D.carrier ((G_std k).childA j)) :=
    Disjoint.union_right (((F.dual_higherA_clear k j).mono_right subset_union_left).union_right
      (Set.disjoint_left.mpr (by exact fun _ hD hv => (hVcol_sub _ hv.1).2 hD)) |>.mono_right (hGA_body k j))
      (by change Disjoint Z_dual (SmoothModelGrope4D.capsCarrier (GA k j)); rw [hGA_caps]
          exact (F.dual_higherA_clear k j).mono_right subset_union_right)
  have hStd_dualB (k : OG.κ) (j : Fin (G_std k).stage.toThickened.genus) :
      Disjoint Z_dual (SmoothModelGrope4D.carrier ((G_std k).childB j)) :=
    Disjoint.union_right (((F.dual_higherB_clear k j).mono_right subset_union_left).union_right
      (Set.disjoint_left.mpr (by exact fun _ hD hv => (hVcol_sub _ hv.1).2 hD)) |>.mono_right (hGB_body k j))
      (by change Disjoint Z_dual (SmoothModelGrope4D.capsCarrier (GB k j)); rw [hGB_caps]
          exact (F.dual_higherB_clear k j).mono_right subset_union_right)
  -- Part 2: Dual-avoiding simultaneous exterior `(G_kept, T_ext, D_ext, V_ext)`!
  let H := Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus
  let α_ext : ℝ := gropeShiftBound (a + 1)
  have hα0 : 0 < α_ext := by dsimp only [α_ext, gropeShiftBound]; positivity
  have hα16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 (a + 1)).trans (by norm_num)
  let ρ_ext : ℝ := Real.sin α_ext / 8
  have hρ0 : 0 < ρ_ext := div_pos (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_gt_three])) (by norm_num)
  have hBodyS_lf : LocallyFinite (fun k : OG.κ => (G_std k).bodyCarrier) := hW_lf.subset fun k y hy => by
    by_cases hb : y ∈ Set.range (OG.b_W k).map
    · exact Or.inr hb
    · rcases hy with (hS | hA) | hB
      · exact Or.inl (step1BaseRoom_subset_hopRoom D rA k
          (step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped k ⟨F.stage_eq k ▸ hS, hb⟩))
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hStd_childA_sub k j (Or.inl hj))
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (step1HopRoom_mono D hle k (hStd_childB_sub k j (Or.inl hj)))
  let Tor (h : H) : Set M := (G_std h.1).stage.torusMap h.2 '' modelPuncturedTorus4D
  have hTor_sub_stage (h : H) : Tor h ⊆ (G_std h.1).stage.toThickened.thickening := by
    rw [(G_std h.1).stage.thickening_eq]
    exact (subset_iUnion (fun j => (G_std h.1).stage.torusMap j '' modelPuncturedTorus4D) h.2).trans subset_union_right
  have hTor_sub_base (h : H) : Tor h ⊆ step1BaseRoom D h.1 := fun y hy =>
    step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped h.1 ⟨F.stage_eq h.1 ▸ hTor_sub_stage h hy,
      Set.disjoint_left.mp (torusMap_disjoint_bdy (G_std h.1).stage h.2) hy⟩
  let OthAll (h : H) : Set M :=
    (⋃ k' : OG.κ, if k' = h.1 then ∅ else (G_std k').bodyCarrier) ∪
    (⋃ j' : Fin (G_std h.1).stage.toThickened.genus, if j' = h.2 then ∅ else
      SmoothModelGrope4D.bodyCarrier ((G_std h.1).childA j') ∪ SmoothModelGrope4D.bodyCarrier ((G_std h.1).childB j'))
  have hOthA_cl (h : H) : IsClosed (OthAll h) :=
    ((hBodyS_lf.subset fun k' => by split_ifs <;> simp).isClosed_iUnion fun k' => by
      split_ifs; exact isClosed_empty; exact (step1_isCompact_asymBody (G_std k')).isClosed).union
      (isClosed_iUnion_of_finite fun j' => by
        split_ifs; exact isClosed_empty
        exact (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed.union
          (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed)
  have hTor_disj_OthA (h : H) : Disjoint (Tor h) (OthAll h) :=
    Disjoint.union_right (disjoint_iUnion_right.mpr fun k' => by
      split_ifs with hk; exact disjoint_empty _
      exact (hStd_body_pw (Ne.symm hk)).mono_left ((hTor_sub_stage h).trans (subset_union_left.trans subset_union_left)))
      (disjoint_iUnion_right.mpr fun j' => by
        split_ifs with hj; exact disjoint_empty _
        refine Disjoint.union_right (Set.disjoint_left.mpr fun y hyT hyA => ?_)
          (Set.disjoint_left.mpr fun y hyT hyB => ?_)
        · have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std h.1).childA j') ∩ (G_std h.1).stage.toThickened.thickening :=
            ⟨hyA, hTor_sub_stage h hyT⟩
          rw [(G_std h.1).childA_inter_stage j'] at hm
          exact Set.disjoint_left.mp ((G_std h.1).stage.torus_pw_disjoint (Ne.symm hj)) hyT
            ((G_std h.1).stage.basisA_subset_bdry j' hm).1
        · have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std h.1).childB j') ∩ (G_std h.1).stage.toThickened.thickening :=
            ⟨hyB, hTor_sub_stage h hyT⟩
          rw [(G_std h.1).childB_inter_stage j'] at hm
          exact Set.disjoint_left.mp ((G_std h.1).stage.torus_pw_disjoint (Ne.symm hj)) hyT
            ((G_std h.1).stage.basisB_subset_bdry j' hm).1)
  let U_ext (h : H) : Set M := (step1BaseRoom D h.1 \ (AllCaps0 ∪ OthAll h)) \ Z_dual
  obtain ⟨V_ext, hVext_open, hVext_tor, hVext_sub, hVext_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Tor U_ext
      (fun h => step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((G_std h.1).stage.contMDiffOn_torusMap h.2).continuousOn.mono ((G_std h.1).stage.torus_subset_dom h.2)))
      (fun h => ((step1BaseRoom_isOpen D h.1).sdiff (hAllCaps0_cl.union (hOthA_cl h))).sdiff hZdual_cl)
      (fun h y hy => ⟨⟨hTor_sub_base h hy, fun hb => hb.elim
        (fun hC => Set.disjoint_left.mp (disjoint_iUnion_left.mpr fun k₁ =>
          step1_asymGrope_allCaps_disj_stages G F.body_pw F.openCaps_disj_body k₁ h.1) hC (hTor_sub_stage h hy))
        (Set.disjoint_left.mp (hTor_disj_OthA h) hy)⟩,
        Set.disjoint_left.mp (hTor_disj_dual h.1 h.2) hy⟩)
      (fun h₁ h₂ hne => by
        by_cases hk : h₁.1 = h₂.1
        · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
          exact (G_std k₁).stage.torus_pw_disjoint fun hj => hne (by subst hj; rfl)
        · exact (hStd_body_pw hk).mono ((hTor_sub_stage h₁).trans (subset_union_left.trans subset_union_left))
            ((hTor_sub_stage h₂).trans (subset_union_left.trans subset_union_left)))
      ((step1_locallyFinite_sigma_of_finite hlfA fun k => inferInstance).subset fun h =>
        (hTor_sub_base h).trans (step1BaseRoom_subset_hopRoom D rA h.1))
  have hExt_ex : ∀ h : H, ∃ (ε_h δ_h : ℝ) (b_h : FramedDiskBoundary M OG.obstacleW)
      (Gk : SmoothModelGrope4D ((G_std h.1).stage.toThickened.basisA h.2) (a + 1))
      (Te : SmoothModelGrope4D b_h (a + 1)) (De : SmoothCap4D b_h),
      0 < ε_h ∧ δ_h ≤ 1 / 32 ∧
      SmoothModelGrope4D.bodyCarrier Gk ⊆ SmoothModelGrope4D.bodyCarrier ((G_std h.1).childA h.2) ∧
      SmoothModelGrope4D.capsCarrier Gk ⊆ SmoothModelGrope4D.capsCarrier ((G_std h.1).childA h.2) ∧
      SmoothModelGrope4D.openCapsCarrier Gk ⊆ SmoothModelGrope4D.openCapsCarrier ((G_std h.1).childA h.2) ∧
      SmoothModelGrope4D.bodyCarrier Te ⊆ SmoothModelGrope4D.bodyCarrier ((G_std h.1).childA h.2) ∪
        (V_ext h \ ((G_std h.1).stage.toThickened.thickening ∪ OthAll h)) ∧
      SmoothModelGrope4D.capsCarrier Te ⊆ SmoothModelGrope4D.capsCarrier ((G_std h.1).childA h.2) ∧
      SmoothModelGrope4D.openCapsCarrier Te ⊆ SmoothModelGrope4D.openCapsCarrier ((G_std h.1).childA h.2) ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier Te) (SmoothModelGrope4D.bodyCarrier Gk) ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier Te) (G_std h.1).stage.toThickened.thickening ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier Te) ((G_std h.1).childB h.2).stage.toThickened.thickening ∧
      SmoothModelGrope4D.bodyCarrier Te ∩ Set.range De.disc.framing = Set.range b_h.map ∧
      Set.InjOn De.disc.framing Set.univ ∧
      Set.range De.disc.framing ⊆ V_ext h \ ((G_std h.1).stage.toThickened.thickening ∪ OthAll h) ∧
      Disjoint (Set.range De.disc.framing) (SmoothModelGrope4D.bodyCarrier Gk) ∧
      (∀ l, Disjoint (Set.range De.disc.framing) (((G_std h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D)) ∧
      (∀ p : StandardHandle, De.disc.framing p =
        (G_std h.1).stage.torusMap h.2 (extLinkingAnnulus4D ε_h α_ext ρ_ext (extAffMerid (handleToEuc4 p)))) ∧
      (∀ (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
        let S_B := ((G_std h.1).childB h.2).stage
        let u_h := extMeridHitPt ε_h (Λ_B h.1 h.2) ρ_ext s
        let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
        1 - δ_h < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
        De.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
        (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface → De.disc.framing (x, v_s) = y →
          x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
        IsManifoldTransverseAt 4
          (fun x : Euc2 => (G_std h.1).stage.torusMap h.2 (extLinkingAnnulus4D ε_h α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h) := fun h => by
    obtain ⟨ε_h, δ_h, b_h, Gk, Te, De, hε0, -, -, -, hδ4, -, hGkb, hGkc, hGko, hTb, hTc, hTo,
        hTGk, hTS, hTSB, hTD, hDinj, hDsub, hDGk, hDSB, hDeq, hDhits⟩ :=
      step1_exterior_TMinus_with_kept_GA (G_std h.1).stage h.2 ((G_std h.1).childA h.2)
        ((G_std h.1).childB h.2).stage (hδA0 h.1 h.2) (hδA8 h.1 h.2) (hΛA0 h.1 h.2) (hΛA2 h.1 h.2)
        (hδB0 h.1 h.2) (hδB8 h.1 h.2) (hΛB0 h.1 h.2) (hΛB2 h.1 h.2)
        (hGA_col h.1 h.2) (hGB_col h.1 h.2) ((G_std h.1).childA_inter_stage h.2)
        (by rw [← step1_height1_bodyCarrier_eq_thickening]; exact (G_std h.1).childB_inter_stage h.2)
        (by rw [← step1_height1_bodyCarrier_eq_thickening]
            exact (G_std h.1).child_body_pw (show Sum.inl h.2 ≠ Sum.inr h.2 from Sum.inl_ne_inr))
        (((G_std h.1).child_openCaps_disj_body (Sum.inl h.2)).mono_right
          (union_subset (subset_union_left.trans subset_union_left)
            ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G_std h.1).childA l)) h.2).trans
              (subset_union_right.trans subset_union_left))))
        (by norm_num : (0 : ℝ) < 1 / 8) hα0 le_rfl hρ0 le_rfl
        (V_ext h) (hVext_open h) (hVext_tor h)
        ((hBase_K h.1).mono_left ((hVext_sub h).trans (sdiff_subset.trans sdiff_subset)))
        (Set.disjoint_left.mpr fun _ hyV hyO => (hVext_sub h hyV).1.2 (Or.inl (mem_iUnion.mpr ⟨h.1,
          Or.inl (by rw [← hStd_capsA]; exact mem_iUnion.mpr ⟨h.2, step1_grope_openCaps_sub_caps _ hyO⟩)⟩)))
        (OthAll h) (hOthA_cl h) (hTor_disj_OthA h).symm
    exact ⟨ε_h, δ_h, b_h, Gk, Te, De, hε0, by linarith [hδB8 h.1 h.2], hGkb, hGkc, hGko, hTb, hTc, hTo,
      hTGk, hTS, hTSB, hTD, hDinj, hDsub, hDGk,
      fun l => hDSB.mono_right ((subset_iUnion (fun l' => ((G_std h.1).childB h.2).stage.torusMap l' ''
        modelPuncturedTorus4D) l).trans subset_union_right),
      hDeq, fun s hs _ => hDhits s hs⟩
  choose ε_ext δ_B' b_ext G_kept T_ext D_ext hε0 hδB'32 hGkb hGkc hGko hTb hTc hTo
    hTGk hTS hTSB hTD hDinj hDsub hDGk hDtor hDeq hDhits using hExt_ex
  have hChildA_in_Oth (h₁ h₂ : H) (hne : h₁ ≠ h₂) :
      SmoothModelGrope4D.bodyCarrier ((G_std h₁.1).childA h₁.2) ⊆ OthAll h₂ := fun y hy => by
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      have hne_j : j₁ ≠ j₂ := fun hj => hne (by subst hj; rfl)
      exact Or.inr (mem_iUnion.mpr ⟨j₁, by simp [hne_j, hy]⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨h₁.1, by simp [hk]; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨h₁.2, hy⟩))⟩)
  have hSB_in_Oth (h₁ h₂ : H) (hne : h₁ ≠ h₂) :
      ((G_std h₁.1).childB h₁.2).stage.toThickened.thickening ⊆ OthAll h₂ := fun y hy => by
    have hyB : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std h₁.1).childB h₁.2) := by
      rw [step1_height1_bodyCarrier_eq_thickening]; exact hy
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      have hne_j : j₁ ≠ j₂ := fun hj => hne (by subst hj; rfl)
      exact Or.inr (mem_iUnion.mpr ⟨j₁, by simp [hne_j, hyB]⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨h₁.1, by simp [hk]; exact Or.inr (mem_iUnion.mpr ⟨h₁.2, hyB⟩)⟩)
  have hChildA_pw (h₁ h₂ : H) (hne : h₁ ≠ h₂) :
      Disjoint (SmoothModelGrope4D.bodyCarrier ((G_std h₁.1).childA h₁.2))
        (SmoothModelGrope4D.bodyCarrier ((G_std h₂.1).childA h₂.2)) := by
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      exact (G_std k₁).child_body_pw (show Sum.inl j₁ ≠ Sum.inl j₂ from fun h => hne (by cases h; rfl))
    · exact (hStd_body_pw hk).mono
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G_std h₁.1).childA l)) h₁.2).trans
          (subset_union_right.trans subset_union_left))
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G_std h₂.1).childA l)) h₂.2).trans
          (subset_union_right.trans subset_union_left))
  refine ⟨{
    G := G_std, stage_eq := F.stage_eq, body_pw := hStd_body_pw, openCaps_disj_body := hStd_open_disj
    dual_higherA_clear := hStd_dualA, dual_higherB_clear := hStd_dualB
    childA_sub := hStd_childA_sub, childB_sub := hStd_childB_sub
    δ_A := δ_A, Λ_A := Λ_A, δ_B := δ_B, Λ_B := Λ_B
    hA_bds := fun k j => ⟨hδA0 k j, hδA8 k j, hΛA0 k j, hΛA2 k j⟩
    hB_bds := fun k j => ⟨hδB0 k j, hδB8 k j, hΛB0 k j, hΛB2 k j⟩
    hGA_col := hGA_col, hSB_col := hGB_col
    capsA_disj_capsB := fun k₁ k₂ => by rw [hStd_capsA, hStd_capsB]; exact F.capsA_disj_capsB k₁ k₂
    ε_ext, δ_B', b_ext, G_kept, T_ext, D_ext, V_ext, hε0, hδB'32, hVext_open
    hVext_sub := fun h => ((hVext_sub h).trans (sdiff_subset.trans sdiff_subset)).trans
      (step1BaseRoom_subset_hopRoom D rA h.1)
    hVext_pw, hD_sub_Vext := fun h => (hDsub h).trans sdiff_subset
    hGk_b := hGkb, hGk_c := hGkc, hGk_o := hGko
    hT_sub := fun h => (hTb h).trans (union_subset (fun _ hy => hStd_childA_sub h.1 h.2 (Or.inl hy))
      (((sdiff_subset.trans (hVext_sub h)).trans (sdiff_subset.trans sdiff_subset)).trans
        (step1BaseRoom_subset_hopRoom D rA h.1)))
    hT_c := hTc, hT_o := hTo
    hT_dual := fun h => (hTb h |> Disjoint.mono_left) (Disjoint.union_left
      ((hStd_dualA h.1 h.2).symm.mono_left subset_union_left)
      (Set.disjoint_left.mpr fun _ hv hD => (hVext_sub h hv.1).2 hD))
    hT_pw := fun h₁ h₂ hne => Set.disjoint_left.mpr fun y hy1 hy2 => by
      rcases hTb h₁ hy1 with h1 | h1 <;> rcases hTb h₂ hy2 with h2 | h2
      · exact Set.disjoint_left.mp (hChildA_pw h₁ h₂ hne) h1 h2
      · exact h2.2 (Or.inr (hChildA_in_Oth h₁ h₂ hne h1))
      · exact h1.2 (Or.inr (hChildA_in_Oth h₂ h₁ hne.symm h2))
      · exact Set.disjoint_left.mp (hVext_pw hne) h1.1 h2.1
    hT_Gk := fun h₁ h₂ => by
      by_cases heq : h₁ = h₂
      · subst heq; exact hTGk h₁
      · refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
        rcases hTb h₁ hy1 with h1 | h1
        · exact Set.disjoint_left.mp (hChildA_pw h₁ h₂ heq) h1 (hGkb h₂ hy2)
        · exact h1.2 (Or.inr (hChildA_in_Oth h₂ h₁ (Ne.symm heq) (hGkb h₂ hy2)))
    hT_stage := fun h k => by
      by_cases hk : k = h.1
      · subst hk; exact hTS h
      · refine Set.disjoint_left.mpr fun y hyT hyS => ?_
        rcases hTb h hyT with h1 | h1
        · exact Set.disjoint_left.mp (hStd_body_pw (Ne.symm hk))
            (Or.inl (Or.inr (mem_iUnion.mpr ⟨h.2, h1⟩))) (Or.inl (Or.inl hyS))
        · exact h1.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k, by simp [hk]; exact Or.inl (Or.inl hyS)⟩)))
    hT_SB := fun h₁ h₂ => by
      by_cases heq : h₁ = h₂
      · subst heq; exact hTSB h₁
      · refine Set.disjoint_left.mpr fun y hyT hySB => ?_
        rcases hTb h₁ hyT with h1 | h1
        · by_cases hk : h₁.1 = h₂.1
          · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
            exact Set.disjoint_left.mp ((G_std k₁).child_body_pw (show Sum.inl j₁ ≠ Sum.inr j₂ from Sum.inl_ne_inr))
              h1 (show y ∈ SmoothModelGrope4D.bodyCarrier ((G_std k₁).childB j₂) by
                rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB)
          · exact Set.disjoint_left.mp (hStd_body_pw hk) (Or.inl (Or.inr (mem_iUnion.mpr ⟨h₁.2, h1⟩)))
              (Or.inr (mem_iUnion.mpr ⟨h₂.2, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB⟩))
        · exact h1.2 (Or.inr (hSB_in_Oth h₂ h₁ (Ne.symm heq) hySB))
    hT_inter_D := hTD
    hT_disj_otherD := fun h₁ h₂ hne => Set.disjoint_left.mpr fun y hyT hyD => by
      rcases hTb h₁ hyT with h1 | h1
      · exact (hDsub h₂ hyD).2 (Or.inr (hChildA_in_Oth h₁ h₂ hne h1))
      · exact Set.disjoint_left.mp (hVext_pw hne) h1.1 (hDsub h₂ hyD).1
    hD_inj := hDinj
    hD_pw := fun h₁ h₂ hne => (hVext_pw hne).mono ((hDsub h₁).trans sdiff_subset) ((hDsub h₂).trans sdiff_subset)
    hD_dual := fun h => Set.disjoint_left.mpr fun _ hyD hD => (hVext_sub h (hDsub h hyD).1).2 hD
    hD_Gk := fun h₁ h₂ => by
      by_cases heq : h₁ = h₂
      · subst heq; exact hDGk h₁
      · exact Set.disjoint_left.mpr fun _ hyD hyG =>
          (hDsub h₁ hyD).2 (Or.inr (hChildA_in_Oth h₂ h₁ (Ne.symm heq) (hGkb h₂ hyG)))
    hD_stage := fun h k => by
      by_cases hk : k = h.1
      · subst hk; exact Set.disjoint_left.mpr fun _ hyD hyS => (hDsub h hyD).2 (Or.inl hyS)
      · exact Set.disjoint_left.mpr fun _ hyD hyS =>
          (hDsub h hyD).2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k, by simp [hk]; exact Or.inl (Or.inl hyS)⟩)))
    hD_otherSB := fun h₁ h₂ hne => Set.disjoint_left.mpr fun _ hyD hyS =>
      (hDsub h₁ hyD).2 (Or.inr (hSB_in_Oth h₂ h₁ (Ne.symm hne) hyS))
    hD_tor := hDtor
    hD_caps := fun h k => Set.disjoint_left.mpr fun _ hyD hyC => by
      rw [hStd_capsA, hStd_capsB] at hyC
      exact (hVext_sub h (hDsub h hyD).1).1.2 (Or.inl (mem_iUnion.mpr ⟨k, hyC⟩))
    hT_openCaps := fun h k => Set.disjoint_left.mpr fun y hyT hyO => by
      rcases hTb h hyT with h1 | h1
      · exact Set.disjoint_left.mp (hStd_open_disj k h.1) hyO (Or.inl (Or.inr (mem_iUnion.mpr ⟨h.2, h1⟩)))
      · rw [hStd_openA, hStd_openB] at hyO
        refine (hVext_sub h h1.1).1.2 (Or.inl (mem_iUnion.mpr ⟨k, hyO.elim
          (fun hA => Or.inl (by rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hj⟩))
          (fun hB => Or.inr (by rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hj⟩))⟩))
    hD_eq := hDeq, hD_hits := hDhits }⟩

end Poincare4DModern.Core
