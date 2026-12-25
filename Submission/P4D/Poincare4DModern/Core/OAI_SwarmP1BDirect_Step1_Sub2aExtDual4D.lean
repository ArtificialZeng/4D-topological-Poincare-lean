import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1A — Sublemma 1A.2a: Dual-Avoiding Standardization & Exterior Family
(`OAI_SwarmP1BDirect_Step1_Sub2aExtDual4D`)

Provides the dual-sphere-clearing variants of `step1_standardize_asymGrope_family` (`Depth1Shared4D`)
and `step1_prepare_exterior_family` (`Depth1ExtFam4D`) needed because `D.Q.dual k` meets
`(D.G_W k).stage1.baseMap` along `D.Q.patch k` while remaining strictly disjoint from every
punctured torus handle `(step1StageFor D flipped k).torusMap j '' modelPuncturedTorus4D`.

Exports:
- `step1A_sub2_stage_torus_disj_dualUnion`
- `step1A_sub2_stage_sdiff_bdy_sub_baseRoom`
- `step1A_sub2_countable_kappa`
- `Step1AStdFamily`, `step1A_sub2_standardize_avoidDual` (preserves BOTH `rA` and `rB` hop rooms
  and `step1DualUnion D` clearance using collar neighborhoods inside `step1BaseRoom D k \ step1DualUnion D`)
- `Step1AExtDualFamily`, `step1A_sub2_prepare_exterior_avoidDual` (places all exterior necks/meridian
  discs inside `step1BaseRoom D h.1 \ step1DualUnion D` and all `T_ext` inside `step1HopRoom D rA h.1 \ step1DualUnion D`).

Zero `sorry`, zero warnings, strictly standard axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section Sub2aHelpers

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- `step1DualUnion D` is closed (re-exported via `p1bStep1B_isClosed_dualAll`). -/
lemma step1A_sub2_isClosed_dualUnion (D : P1BDirectPreparedData ε P OG) :
    IsClosed (step1DualUnion D) :=
  p1bStep1B_isClosed_dualAll D

/-- `OG.κ` is countable by `SecondCountableTopology M` + `D.hNlf`. -/
lemma step1A_sub2_countable_kappa (D : P1BDirectPreparedData ε P OG) :
    Countable OG.κ := by
  let anchor (k : OG.κ) : M :=
    (OG.b_W k).map ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  have hanc_N0 (k : OG.κ) : anchor k ∈ D.N₀ k :=
    D.hGW_sub k ((D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
      (Or.inl (Or.inl ((D.G_W k).stage1.toThickened.bdry_subset ⟨_, rfl⟩))))
  obtain ⟨ℬ, hℬ_cnt, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis M
  let ℬ' : Set (Set M) := {U ∈ ℬ | {l : OG.κ | (D.N₀ l ∩ U).Nonempty}.Finite}
  have hcov : (Set.univ : Set OG.κ) ⊆ ⋃ U ∈ ℬ', {l : OG.κ | (D.N₀ l ∩ U).Nonempty} := by
    intro k _
    obtain ⟨V, hV_nhds, hV_fin⟩ := D.hNlf (anchor k)
    obtain ⟨U, hUℬ, hxkU, hUV⟩ := hℬ_basis.mem_nhds_iff.mp hV_nhds
    exact mem_iUnion₂.mpr ⟨U, ⟨hUℬ, hV_fin.subset fun l ⟨y, hyl, hyU⟩ => ⟨y, hyl, hUV hyU⟩⟩,
      anchor k, hanc_N0 k, hxkU⟩
  have hℬ'_cnt : ℬ'.Countable := hℬ_cnt.mono fun _ h => h.1
  exact Set.countable_univ_iff.mp ((hℬ'_cnt.biUnion fun U hU => hU.2.countable).mono hcov)

/-- `step1StageFor D flipped k` minus `range (OG.b_W k).map` lies inside `step1BaseRoom D k`. -/
lemma step1A_sub2_stage_sdiff_bdy_sub_baseRoom (D : P1BDirectPreparedData ε P OG)
    (flipped : Bool) (k : OG.κ) :
    (step1StageFor D flipped k).toThickened.thickening \ Set.range (OG.b_W k).map ⊆
      step1BaseRoom D k := by
  have hth : (step1StageFor D flipped k).toThickened.thickening =
      (D.G_W k).stage1.toThickened.thickening := by cases flipped <;> rfl
  rw [hth]
  rintro y ⟨hyS, hynb⟩
  have hy_int : y ∈ interior (D.N₀ k) :=
    D.hGW_int k ⟨(D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl hyS)), hynb⟩
  refine ⟨hy_int, ?_⟩
  have hy_N : y ∈ D.N₀ k := interior_subset hy_int
  rintro (hyW | hyAnn)
  · exact Set.disjoint_left.mp (D.hN₀_disj k) hy_N hyW
  · rcases mem_iUnion.mp hyAnn with ⟨l, p, hp_ge, rfl⟩
    by_cases hlk : l = k
    · subst hlk
      rcases lt_or_eq_of_le (show (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ from hp_ge) with hp_gt | hp_eq
      · exact Set.disjoint_left.mp (D.hN₀_outer l l) hy_N ⟨p, hp_gt, rfl⟩
      · let u2 : Euc2 := (2 : ℝ) • (p.1.1 : Euc2)
        have hu2 : ‖u2‖ = 1 := by
          change ‖(2 : ℝ) • (p.1.1 : Euc2)‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), ← hp_eq]; norm_num
        let q : attachingRegion :=
          ⟨(⟨u2, mem_closedBall_zero_iff.mpr hu2.le⟩, p.1.2), mem_sphere_zero_iff_norm.mpr hu2⟩
        have hpeq : (⟨(⟨(1 / 2 : ℝ) • (q.1.1 : Euc2), by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
                mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩, q.1.2), by
              change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (q.1.1 : Euc2)‖
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
                mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩ : outerCollarAnnulus) = p := by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext
            change (1 / 2 : ℝ) • ((2 : ℝ) • (p.1.1 : Euc2)) = (p.1.1 : Euc2)
            rw [smul_smul]; norm_num
          · rfl
        exact hynb ⟨q, by rw [← (OG.outerCollar l).seam_eq q, hpeq]⟩
    · exact Set.disjoint_left.mp (D.hN₀_other k l (Ne.symm hlk)) hy_N ⟨p, rfl⟩

/-- Local finiteness of `fun k => step1HopRoom D n k ∪ range (OG.b_W k).map`. -/
lemma step1A_sub2_hopRoom_union_bdy_lf (D : P1BDirectPreparedData ε P OG)
    {n : ℕ} (hn : 2 * n + 1 ≤ 6_400_000_000) :
    LocallyFinite (fun k : OG.κ => step1HopRoom D n k ∪ Set.range (OG.b_W k).map) := by
  have h1 := step1HopRoom_locallyFinite D hn
  have h2 : LocallyFinite (fun k : OG.κ => Set.range (OG.b_W k).map) :=
    D.hNlf.subset fun k => ((D.G_W k).stage1.toThickened.bdry_subset.trans
      (fun _ hx => (D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl hx)))).trans
      (D.hGW_sub k)
  intro x
  obtain ⟨U₁, hU₁, hf₁⟩ := h1 x
  obtain ⟨U₂, hU₂, hf₂⟩ := h2 x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hf₁.union hf₂).subset ?_⟩
  rintro k ⟨y, hy1 | hy2, hxy1, hxy2⟩
  · exact Or.inl ⟨y, hy1, hxy1⟩
  · exact Or.inr ⟨y, hy2, hxy2⟩

/-- Every punctured torus handle of `step1StageFor D flipped k` is strictly disjoint from
`step1DualUnion D` (for both `flipped = false` and `flipped = true`). -/
lemma step1A_sub2_stage_torus_disj_dualUnion (D : P1BDirectPreparedData ε P OG)
    (flipped : Bool) (k : OG.κ) (j : Fin (step1StageFor D flipped k).toThickened.genus) :
    Disjoint ((step1StageFor D flipped k).torusMap j '' modelPuncturedTorus4D) (step1DualUnion D) := by
  let S := step1StageFor D flipped k
  have hth_eq : S.toThickened.thickening = (D.G_W k).stage1.toThickened.thickening := by
    cases flipped <;> rfl
  have hbase_eq : S.baseMap = (D.G_W k).stage1.baseMap := by cases flipped <;> rfl
  refine disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun y hyT hyD => ?_
  have hyS : y ∈ (D.G_W k).stage1.toThickened.thickening := by
    rw [← hth_eq, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hyT⟩)
  have hyBody : y ∈ (D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier := Or.inl (Or.inl hyS)
  by_cases hlk : l = k
  · subst hlk
    rcases hyD with ⟨⟨s, v⟩, rfl⟩
    by_cases hs : s ∈ Set.range (D.Q.patch l)
    · rcases hs with ⟨u, rfl⟩
      rw [D.Q.product_patch l u v] at hyT
      let z : Euc2 := D.Q.hitBase l + D.Q.patchRadius l • v.1
      have hrv : ‖D.Q.patchRadius l • v.1‖ ≤ D.Q.patchRadius l := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (D.Q.patchRadius_pos l)]
        nlinarith [mem_closedBall_zero_iff.mp v.2, D.Q.patchRadius_pos l]
      have hz_d2 : z ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff]
        have h1 : ‖z‖ ≤ ‖D.Q.hitBase l‖ + ‖D.Q.patchRadius l • v.1‖ := norm_add_le _ _
        linarith [D.Q.hit_room l]
      have hz_gt : ∀ j' : Fin (D.G_W l).stage1.toThickened.genus,
          punctureRadius (D.G_W l).stage1.toThickened.genus <
            ‖z - punctureCenter (D.G_W l).stage1.toThickened.genus j'‖ := by
        intro j'
        have htri : ‖D.Q.hitBase l - punctureCenter (D.G_W l).stage1.toThickened.genus j'‖ ≤
            ‖z - punctureCenter (D.G_W l).stage1.toThickened.genus j'‖ +
              ‖D.Q.patchRadius l • v.1‖ := by
          have heq : D.Q.hitBase l - punctureCenter (D.G_W l).stage1.toThickened.genus j' =
              (z - punctureCenter (D.G_W l).stage1.toThickened.genus j') -
                D.Q.patchRadius l • v.1 := by dsimp [z]; abel
          calc _ = ‖(z - punctureCenter (D.G_W l).stage1.toThickened.genus j') -
                    D.Q.patchRadius l • v.1‖ := by rw [heq]
            _ ≤ _ := norm_sub_le _ _
        linarith [D.Q.hit_avoids_punctures l j']
      have hg_eq : S.toThickened.genus = (D.G_W l).stage1.toThickened.genus := by
        cases flipped <;> rfl
      let pz : StandardHandle := (⟨z, hz_d2⟩, u)
      have hpz_pb : pz ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j' => by
        have hgt := hz_gt (hg_eq ▸ j')
        cases flipped <;> exact le_of_lt hgt
      have hmem : S.baseMap (handleToEuc4 pz) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) := by
        refine ⟨⟨handleToEuc4 pz, ⟨pz, hpz_pb, rfl⟩, rfl⟩, ?_⟩
        rw [hbase_eq]; exact hyT
      rw [S.base_inter_torus j] at hmem
      rcases hmem with ⟨_, ⟨q, hqs, rfl⟩, hEq⟩
      have hzq := S.injOn_base ⟨pz, hpz_pb, rfl⟩
        ⟨q, punctureSeam_subset_puncturedDiscBase S.genus_pos j hqs, rfl⟩ hEq.symm
      have hu_eq : z = (q.1 : Euc2) := by
        have hv := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) hzq
        simpa [pz, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hv
      have hgt_j := hz_gt (hg_eq ▸ j)
      cases flipped <;>
        exact absurd (show ‖z - punctureCenter _ _‖ = punctureRadius _ by rwa [hu_eq]) (ne_of_gt hgt_j)
    · exact Set.disjoint_left.mp (D.Q.dual_outside_patch_clear l) ⟨(s, v), hs, rfl⟩ hyBody
  · exact Set.disjoint_left.mp (D.Q.dual_foreign_body_clear l k hlk) hyD hyBody

/-! ## Section 1 — Dual-Avoiding Outer-Collar Standardization -/

/-- Standardized `(a + 1, 1)` asymmetric grope family preserving BOTH `(rA, rB)` hop budgets
and `step1DualUnion D` clearance. -/
structure Step1AStdFamily (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ)
    extends Step1ABipGropeFamily D (a + 1) 1 flipped rA rB where
  δ_A : ∀ k, Fin (G k).stage.toThickened.genus → ℝ
  Λ_A : ∀ k, Fin (G k).stage.toThickened.genus → ℝ
  δ_B : ∀ k, Fin (G k).stage.toThickened.genus → ℝ
  Λ_B : ∀ k, Fin (G k).stage.toThickened.genus → ℝ
  hA_bds : ∀ k j, 0 < δ_A k j ∧ δ_A k j ≤ 1 / 8 ∧ 0 < Λ_A k j ∧ Λ_A k j ≤ 1 / 2
  hB_bds : ∀ k j, 0 < δ_B k j ∧ δ_B k j ≤ 1 / 8 ∧ 0 < Λ_B k j ∧ Λ_B k j ≤ 1 / 2
  hGA_col : ∀ k j (p : StandardHandle), 1 - δ_A k j / 4 ≤ ‖(p.1 : Euc2)‖ →
    ((G k).childA j).stage.baseMap (handleToEuc4 p) =
      (G k).stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A k j) (handleToEuc4 p)))
  hSB_col : ∀ k j (p : StandardHandle), 1 - δ_B k j / 4 ≤ ‖(p.1 : Euc2)‖ →
    ((G k).childB j).stage.baseMap (handleToEuc4 p) =
      (G k).stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B k j) (handleToEuc4 p)))

/-- Outer-collar standardization inside `step1BaseRoom D k \ step1DualUnion D`, preserving literal
`(F.G k).stage`, every cap set, both `rA` and `rB` hop rooms, and `step1DualUnion D` clearance. -/
theorem step1A_sub2_standardize_avoidDual
    {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (hle : rB ≤ rA) (hbd : 2 * rA + 1 ≤ 6_400_000_000)
    (F : Step1ABipGropeFamily D (a + 1) 1 flipped rA rB) :
    Nonempty (Step1AStdFamily D a flipped rA rB) := by
  classical
  let G := F.G
  let W (k : OG.κ) : Set M := step1HopRoom D rA k
  have hW_lf : LocallyFinite (fun k => W k ∪ Set.range (OG.b_W k).map) :=
    step1A_sub2_hopRoom_union_bdy_lf D hbd
  have hBody_sub (k : OG.κ) : (G k).bodyCarrier \ Set.range (OG.b_W k).map ⊆ W k := by
    rintro y ⟨(hS | hA) | hB, hnb⟩
    · have hS' : y ∈ (step1StageFor D flipped k).toThickened.thickening := by
        rw [← F.stage_eq k]; exact hS
      exact step1BaseRoom_subset_hopRoom D rA k
        (step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped k ⟨hS', hnb⟩)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact F.childA_sub k j (Or.inl hj)
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact step1HopRoom_mono D hle k (F.childB_sub k j (Or.inl hj))
  have hCaps_in_W (k : OG.κ) :
      (G k).capsACarrier ∪ (G k).capsBCarrier ⊆ W k ∪ Set.range (OG.b_W k).map := by
    rintro y (hyA | hyB)
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      exact Or.inl (F.childA_sub k j (Or.inr hj))
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      exact Or.inl (step1HopRoom_mono D hle k (F.childB_sub k j (Or.inr hj)))
  let AllCaps : Set M := ⋃ k : OG.κ, ((G k).capsACarrier ∪ (G k).capsBCarrier)
  have hAllCaps_cl : IsClosed AllCaps :=
    (hW_lf.subset hCaps_in_W).isClosed_iUnion fun k => (step1_isCompact_asymCaps (G k)).isClosed
  have hAllCaps_disj_stage (k : OG.κ) : Disjoint AllCaps (G k).stage.toThickened.thickening :=
    disjoint_iUnion_left.mpr fun k₁ =>
      step1_asymGrope_allCaps_disj_stages G F.body_pw F.openCaps_disj_body k₁ k
  have hBody_lf : LocallyFinite (fun k => (G k).bodyCarrier) := hW_lf.subset fun k y hy => by
    by_cases hb : y ∈ Set.range (OG.b_W k).map
    · exact Or.inr hb
    · exact Or.inl (hBody_sub k ⟨hy, hb⟩)
  let Z_dual : Set M := step1DualUnion D
  have hZdual_cl : IsClosed Z_dual := step1A_sub2_isClosed_dualUnion D
  let Idx := Σ k : OG.κ, Fin (G k).stage.toThickened.genus × Bool
  let bdyOf (i : Idx) : Set M :=
    Set.range (if i.2.2 then (G i.1).stage.toThickened.basisB i.2.1
      else (G i.1).stage.toThickened.basisA i.2.1).map
  let childBodyOf (i : Idx) : Set M :=
    if i.2.2 then SmoothModelGrope4D.bodyCarrier ((G i.1).childB i.2.1)
    else SmoothModelGrope4D.bodyCarrier ((G i.1).childA i.2.1)
  have hbdy_sub_tor (i : Idx) :
      bdyOf i ⊆ (G i.1).stage.torusMap i.2.1 '' modelPuncturedTorus4D := by
    dsimp only [bdyOf]; split_ifs
    · exact fun _ hy => ((G i.1).stage.basisB_subset_bdry i.2.1 hy).1
    · exact fun _ hy => ((G i.1).stage.basisA_subset_bdry i.2.1 hy).1
  have hbdy_sub_stage (i : Idx) : bdyOf i ⊆ (G i.1).stage.toThickened.thickening := by
    dsimp only [bdyOf]; split_ifs
    · exact (G i.1).stage.toThickened.basisB_subset i.2.1
    · exact (G i.1).stage.toThickened.basisA_subset i.2.1
  have hbdy_disj_outer (i : Idx) : Disjoint (bdyOf i) (Set.range (OG.b_W i.1).map) :=
    (torusMap_disjoint_bdy (G i.1).stage i.2.1).mono_left (hbdy_sub_tor i)
  have hbdy_sub_base (i : Idx) : bdyOf i ⊆ step1BaseRoom D i.1 := fun y hy =>
    step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped i.1
      ⟨by rw [← F.stage_eq i.1]; exact hbdy_sub_stage i hy,
        Set.disjoint_left.mp (hbdy_disj_outer i) hy⟩
  have hbdy_disj_dual (i : Idx) : Disjoint (bdyOf i) Z_dual := by
    refine Disjoint.mono_left (hbdy_sub_tor i) ?_
    rcases i with ⟨k, j, _⟩
    have haux : ∀ {S₁ S₂ : SmoothModelSurfaceStage4D (OG.b_W k)} (h : S₁ = S₂)
        (j₁ : Fin S₁.toThickened.genus),
        (∀ j₂ : Fin S₂.toThickened.genus, Disjoint (S₂.torusMap j₂ '' modelPuncturedTorus4D) Z_dual) →
        Disjoint (S₁.torusMap j₁ '' modelPuncturedTorus4D) Z_dual := by
      rintro _ _ rfl j₁ H; exact H j₁
    exact haux (F.stage_eq k) j (step1A_sub2_stage_torus_disj_dualUnion D flipped k)
  have hbdy_cpt (i : Idx) : IsCompact (bdyOf i) := by
    let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
    dsimp only [bdyOf]; split_ifs <;> exact isCompact_range (FramedDiskBoundary.isEmbedding _).continuous
  have hChildBody_pw : Pairwise fun i₁ i₂ : Idx => Disjoint (childBodyOf i₁) (childBodyOf i₂) := by
    intro i₁ i₂ hne
    by_cases hk : i₁.1 = i₂.1
    · rcases i₁ with ⟨k₁, j₁, s₁⟩; rcases i₂ with ⟨k₂, j₂, s₂⟩
      dsimp only at hk; subst hk
      let toSum : Fin (G k₁).stage.toThickened.genus × Bool →
          Fin (G k₁).stage.toThickened.genus ⊕ Fin (G k₁).stage.toThickened.genus :=
        fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      have hneS : toSum (j₁, s₁) ≠ toSum (j₂, s₂) := fun heq => hne (by
        cases s₁ <;> cases s₂ <;> simp [toSum] at heq; subst heq; rfl; subst heq; rfl)
      cases s₁ <;> cases s₂ <;> simpa [childBodyOf, toSum] using (G k₁).child_body_pw hneS
    · refine (F.body_pw hk).mono ?_ ?_ <;>
      · dsimp only [childBodyOf, SmoothModelAsymGrope4D.bodyCarrier]; split_ifs
        · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G _).childB l)) _).trans subset_union_right
        · exact ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G _).childA l)) _).trans subset_union_right).trans subset_union_left
  have hbdy_sub_child (i : Idx) : bdyOf i ⊆ childBodyOf i := by
    dsimp only [bdyOf, childBodyOf]; split_ifs
    · exact ((G i.1).childB_inter_stage i.2.1) ▸ inter_subset_left
    · exact ((G i.1).childA_inter_stage i.2.1) ▸ inter_subset_left
  have hbdy_pw : Pairwise fun i₁ i₂ : Idx => Disjoint (bdyOf i₁) (bdyOf i₂) := fun i₁ i₂ hne =>
    (hChildBody_pw hne).mono (hbdy_sub_child i₁) (hbdy_sub_child i₂)
  let OthBody (i : Idx) : Set M :=
    (⋃ k' : OG.κ, if k' = i.1 then ∅ else (G k').bodyCarrier) ∪
    (⋃ p : Fin (G i.1).stage.toThickened.genus × Bool, if p = i.2 then ∅ else childBodyOf ⟨i.1, p⟩)
  have hOth_cl (i : Idx) : IsClosed (OthBody i) := by
    refine IsClosed.union ?_ ?_
    · refine (hBody_lf.subset fun k' => by split_ifs <;> simp).isClosed_iUnion fun k' => ?_
      split_ifs
      · exact isClosed_empty
      · exact (step1_isCompact_asymBody (G k')).isClosed
    · refine isClosed_iUnion_of_finite fun p => ?_
      split_ifs
      · exact isClosed_empty
      · dsimp only [childBodyOf]; split_ifs <;> exact (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed
  have hbdy_disj_Oth (i : Idx) : Disjoint (bdyOf i) (OthBody i) := by
    refine Disjoint.union_right (disjoint_iUnion_right.mpr fun k' => ?_)
      (disjoint_iUnion_right.mpr fun p => ?_)
    · split_ifs with hk
      · exact disjoint_empty _
      · exact (F.body_pw (Ne.symm hk)).mono_left
          ((hbdy_sub_stage i).trans (subset_union_left.trans subset_union_left))
    · split_ifs with hp
      · exact disjoint_empty _
      · rcases i with ⟨k, q⟩
        exact (hChildBody_pw (show (⟨k, q⟩ : Idx) ≠ ⟨k, p⟩ from fun h =>
          hp (eq_of_heq (Sigma.mk.inj h).2).symm)).mono_left (hbdy_sub_child ⟨k, q⟩)
  let U_col (i : Idx) : Set M := (step1BaseRoom D i.1 \ (AllCaps ∪ OthBody i)) \ Z_dual
  have hUcol_open (i : Idx) : IsOpen (U_col i) :=
    ((step1BaseRoom_isOpen D i.1).sdiff (hAllCaps_cl.union (hOth_cl i))).sdiff hZdual_cl
  have hbdy_sub_U (i : Idx) : bdyOf i ⊆ U_col i := fun y hy =>
    ⟨⟨hbdy_sub_base i hy, fun h => h.elim
      (fun hC => Set.disjoint_left.mp (hAllCaps_disj_stage i.1) hC (hbdy_sub_stage i hy))
      (fun hO => Set.disjoint_left.mp (hbdy_disj_Oth i) hy hO)⟩,
      Set.disjoint_left.mp (hbdy_disj_dual i) hy⟩
  obtain ⟨V_col, hVcol_open, hVcol_bdy, hVcol_sub, hVcol_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds bdyOf U_col hbdy_cpt hUcol_open hbdy_sub_U hbdy_pw
      ((step1_locallyFinite_sigma_of_finite (D.hNlf.subset fun k => sdiff_subset.trans interior_subset)
        fun _ => inferInstance).subset hbdy_sub_base)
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
    obtain ⟨GA, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, -, hcol, hbody, hinter, hcaps, hocaps, -⟩ :=
      exists_grope_standardized_extCollar (G k).stage j false ((G k).childA j)
        (fun p => (G k).stage.basisA_eq j p) ((G k).childA_inter_stage j)
        (V_col ⟨k, j, false⟩) (hVcol_open _) (by simpa [bdyOf] using hVcol_bdy ⟨k, j, false⟩)
        (Set.disjoint_left.mpr fun _ hyV hK => ((hVcol_sub _ hyV).1.1.2) (Or.inl hK))
        (Set.disjoint_left.mpr fun y hyV hyO => (hVcol_sub _ hyV).1.2 (Or.inl (mem_iUnion.mpr ⟨k,
          Or.inl (mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hyO⟩)⟩)))
        ∅ isClosed_empty (empty_disjoint _)
    exact ⟨GA, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, hcol, hbody, hinter, hcaps, hocaps⟩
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
    obtain ⟨GB, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, -, hcol, hbody, hinter, hcaps, hocaps, -⟩ :=
      exists_grope_standardized_extCollar (G k).stage j true ((G k).childB j)
        (fun p => (G k).stage.basisB_eq j p) ((G k).childB_inter_stage j)
        (V_col ⟨k, j, true⟩) (hVcol_open _) (by simpa [bdyOf] using hVcol_bdy ⟨k, j, true⟩)
        (Set.disjoint_left.mpr fun _ hyV hK => ((hVcol_sub _ hyV).1.1.2) (Or.inl hK))
        (Set.disjoint_left.mpr fun y hyV hyO => (hVcol_sub _ hyV).1.2 (Or.inl (mem_iUnion.mpr ⟨k,
          Or.inr (mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hyO⟩)⟩)))
        ∅ isClosed_empty (empty_disjoint _)
    exact ⟨GB, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, hcol, hbody, hinter, hcaps, hocaps⟩
  choose GA δ_A Λ_A hδA0 hδA8 hΛA0 hΛA2 hGA_col hGA_body hGA_inter hGA_caps hGA_ocaps using hA_ex
  choose GB δ_B Λ_B hδB0 hδB8 hΛB0 hΛB2 hGB_col hGB_body hGB_inter hGB_caps hGB_ocaps using hB_ex
  have hChild_disj_V (i₁ i₂ : Idx) (hne : i₁ ≠ i₂) : Disjoint (childBodyOf i₁) (V_col i₂) := by
    rw [Set.disjoint_left]; intro y hy1 hyV
    apply (hVcol_sub i₂ hyV).1.2; right
    by_cases hk : i₁.1 = i₂.1
    · rcases i₁ with ⟨k₁, p₁⟩; rcases i₂ with ⟨k₂, p₂⟩; dsimp only at hk; subst hk
      right; refine mem_iUnion.mpr ⟨p₁, ?_⟩
      rw [ite_eq_right_iff.mpr fun hp => absurd (by subst hp; rfl) hne]; exact hy1
    · left; refine mem_iUnion.mpr ⟨i₁.1, ?_⟩
      rw [ite_eq_right_iff.mpr fun h => absurd h hk]
      dsimp only [childBodyOf] at hy1; split_ifs at hy1
      · exact subset_union_right (mem_iUnion.mpr ⟨i₁.2.1, hy1⟩)
      · exact subset_union_left (subset_union_right (mem_iUnion.mpr ⟨i₁.2.1, hy1⟩))
  have hNewChild_pw (i₁ i₂ : Idx) (hne : i₁ ≠ i₂) :
      Disjoint (if i₁.2.2 then SmoothModelGrope4D.bodyCarrier (GB i₁.1 i₁.2.1)
          else SmoothModelGrope4D.bodyCarrier (GA i₁.1 i₁.2.1))
        (if i₂.2.2 then SmoothModelGrope4D.bodyCarrier (GB i₂.1 i₂.2.1)
          else SmoothModelGrope4D.bodyCarrier (GA i₂.1 i₂.2.1)) := by
    have hsub (i : Idx) : (if i.2.2 then SmoothModelGrope4D.bodyCarrier (GB i.1 i.2.1)
        else SmoothModelGrope4D.bodyCarrier (GA i.1 i.2.1)) ⊆ childBodyOf i ∪ V_col i := by
      rcases i with ⟨k, j, s⟩; cases s
      · exact (hGA_body k j).trans (union_subset_union_right _ sdiff_subset)
      · exact (hGB_body k j).trans (union_subset_union_right _ sdiff_subset)
    exact (Disjoint.union_left (Disjoint.union_right (hChildBody_pw hne) (hChild_disj_V i₁ i₂ hne))
      (Disjoint.union_right (hChild_disj_V i₂ i₁ hne.symm).symm (hVcol_pw hne))).mono (hsub i₁) (hsub i₂)
  have hNewBody_sub (k : OG.κ) :
      (G k).stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (GA k j)) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (GB k j)) ⊆
      (G k).bodyCarrier ∪ ⋃ (j : Fin (G k).stage.toThickened.genus) (s : Bool), V_col ⟨k, j, s⟩ := by
    rintro y ((hS | hA) | hB)
    · exact Or.inl (subset_union_left (subset_union_left hS))
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact (hGA_body k j hj).elim
        (fun h => Or.inl (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨j, h⟩))))
        (fun h => Or.inr (mem_iUnion₂.mpr ⟨j, false, h.1⟩))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact (hGB_body k j hj).elim
        (fun h => Or.inl (subset_union_right (mem_iUnion.mpr ⟨j, h⟩)))
        (fun h => Or.inr (mem_iUnion₂.mpr ⟨j, true, h.1⟩))
  let G_std (k : OG.κ) : SmoothModelAsymGrope4D (OG.b_W k) (a + 1) 1 :=
    { stage := (G k).stage
      childA := GA k
      childB := GB k
      childA_inter_stage := hGA_inter k
      childB_inter_stage := hGB_inter k
      child_body_pw := fun x y hxy => by
        cases x with
        | inl j₁ => cases y with
          | inl j₂ => exact hNewChild_pw ⟨k, j₁, false⟩ ⟨k, j₂, false⟩ (fun h => hxy (by cases h; rfl))
          | inr j₂ => exact hNewChild_pw ⟨k, j₁, false⟩ ⟨k, j₂, true⟩ (fun h => by cases h)
        | inr j₁ => cases y with
          | inl j₂ => exact hNewChild_pw ⟨k, j₁, true⟩ ⟨k, j₂, false⟩ (fun h => by cases h)
          | inr j₂ => exact hNewChild_pw ⟨k, j₁, true⟩ ⟨k, j₂, true⟩ (fun h => hxy (by cases h; rfl))
      child_openCaps_disj_body := fun x => Set.disjoint_left.mpr fun y hyO hyB => by
        have hyOrig : y ∈ (G k).openCapsACarrier ∪ (G k).openCapsBCarrier := by
          cases x with
          | inl j => exact Or.inl (mem_iUnion.mpr ⟨j, by simpa [hGA_ocaps k j] using hyO⟩)
          | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, by simpa [hGB_ocaps k j] using hyO⟩)
        rcases hNewBody_sub k hyB with hO | hV
        · exact Set.disjoint_left.mp (F.openCaps_disj_body k k) hyOrig hO
        · rcases mem_iUnion₂.mp hV with ⟨j, s, hyVj⟩
          apply (hVcol_sub ⟨k, j, s⟩ hyVj).1.2; left; refine mem_iUnion.mpr ⟨k, ?_⟩
          rcases hyOrig with hA | hB
          · rcases mem_iUnion.mp hA with ⟨j', hj'⟩
            exact Or.inl (mem_iUnion.mpr ⟨j', step1_grope_openCaps_sub_caps _ hj'⟩)
          · rcases mem_iUnion.mp hB with ⟨j', hj'⟩
            exact Or.inr (mem_iUnion.mpr ⟨j', step1_grope_openCaps_sub_caps _ hj'⟩) }
  refine ⟨{
    G := G_std
    stage_eq := F.stage_eq
    body_pw := fun k₁ k₂ hne => Set.disjoint_left.mpr fun y hy₁ hy₂ => by
      rcases hNewBody_sub k₁ hy₁ with hO₁ | hV₁ <;> rcases hNewBody_sub k₂ hy₂ with hO₂ | hV₂
      · exact Set.disjoint_left.mp (F.body_pw hne) hO₁ hO₂
      · rcases mem_iUnion₂.mp hV₂ with ⟨j, s, hyV⟩
        exact (hVcol_sub ⟨k₂, j, s⟩ hyV).1.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k₁, by
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact hO₁⟩)))
      · rcases mem_iUnion₂.mp hV₁ with ⟨j, s, hyV⟩
        exact (hVcol_sub ⟨k₁, j, s⟩ hyV).1.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k₂, by
          rw [ite_eq_right_iff.mpr fun h => absurd h hne.symm]; exact hO₂⟩)))
      · rcases mem_iUnion₂.mp hV₁ with ⟨j₁, s₁, hy₁V⟩
        rcases mem_iUnion₂.mp hV₂ with ⟨j₂, s₂, hy₂V⟩
        exact Set.disjoint_left.mp (hVcol_pw (show (⟨k₁, j₁, s₁⟩ : Idx) ≠ ⟨k₂, j₂, s₂⟩ from
          fun h => hne (by cases h; rfl))) hy₁V hy₂V
    openCaps_disj_body := fun k₁ k₂ => Set.disjoint_left.mpr fun y hyO hyB => by
      have hyO' : y ∈ (G k₁).openCapsACarrier ∪ (G k₁).openCapsBCarrier := by
        simpa only [SmoothModelAsymGrope4D.openCapsACarrier, SmoothModelAsymGrope4D.openCapsBCarrier,
          G_std, hGA_ocaps, hGB_ocaps] using hyO
      rcases hNewBody_sub k₂ hyB with hO | hV
      · exact Set.disjoint_left.mp (F.openCaps_disj_body k₁ k₂) hyO' hO
      · rcases mem_iUnion₂.mp hV with ⟨j, s, hyVj⟩
        apply (hVcol_sub ⟨k₂, j, s⟩ hyVj).1.2; left; refine mem_iUnion.mpr ⟨k₁, ?_⟩
        rcases hyO' with hA | hB
        · rcases mem_iUnion.mp hA with ⟨j', hj'⟩
          exact Or.inl (mem_iUnion.mpr ⟨j', step1_grope_openCaps_sub_caps _ hj'⟩)
        · rcases mem_iUnion.mp hB with ⟨j', hj'⟩
          exact Or.inr (mem_iUnion.mpr ⟨j', step1_grope_openCaps_sub_caps _ hj'⟩)
    dual_higherA_clear := fun k j => Disjoint.union_right
      ((Disjoint.union_right ((F.dual_higherA_clear k j).mono_right subset_union_left)
        (Set.disjoint_left.mpr (by exact fun _ hD hyV => (hVcol_sub ⟨k, j, false⟩ hyV.1).2 hD))).mono_right (hGA_body k j))
      (by
        change Disjoint Z_dual (SmoothModelGrope4D.capsCarrier (GA k j))
        rw [hGA_caps k j]; exact (F.dual_higherA_clear k j).mono_right subset_union_right)
    dual_higherB_clear := fun k j => Disjoint.union_right
      ((Disjoint.union_right ((F.dual_higherB_clear k j).mono_right subset_union_left)
        (Set.disjoint_left.mpr (by exact fun _ hD hyV => (hVcol_sub ⟨k, j, true⟩ hyV.1).2 hD))).mono_right (hGB_body k j))
      (by
        change Disjoint Z_dual (SmoothModelGrope4D.capsCarrier (GB k j))
        rw [hGB_caps k j]; exact (F.dual_higherB_clear k j).mono_right subset_union_right)
    childA_sub := fun k j => union_subset
      ((hGA_body k j).trans (union_subset (fun _ hy => F.childA_sub k j (Or.inl hy))
        fun _ hyV => step1BaseRoom_subset_hopRoom D rA k (hVcol_sub ⟨k, j, false⟩ hyV.1).1.1))
      (by
        change SmoothModelGrope4D.capsCarrier (GA k j) ⊆ _
        rw [hGA_caps k j]; exact fun _ hy => F.childA_sub k j (Or.inr hy))
    childB_sub := fun k j => union_subset
      ((hGB_body k j).trans (union_subset (fun _ hy => F.childB_sub k j (Or.inl hy))
        fun _ hyV => step1BaseRoom_subset_hopRoom D rB k (hVcol_sub ⟨k, j, true⟩ hyV.1).1.1))
      (by
        change SmoothModelGrope4D.capsCarrier (GB k j) ⊆ _
        rw [hGB_caps k j]; exact fun _ hy => F.childB_sub k j (Or.inr hy))
    δ_A := δ_A, Λ_A := Λ_A, δ_B := δ_B, Λ_B := Λ_B
    hA_bds := fun k j => ⟨hδA0 k j, hδA8 k j, hΛA0 k j, hΛA2 k j⟩
    hB_bds := fun k j => ⟨hδB0 k j, hδB8 k j, hΛB0 k j, hΛB2 k j⟩
    hGA_col := hGA_col, hSB_col := hGB_col }⟩

/-! ## Section 2 — Dual-Avoiding Simultaneous Exterior Family -/

/-- Dual-avoiding simultaneous exterior `(G_kept, T_ext, D_ext)` bundle for `S : Step1AStdFamily`. -/
structure Step1AExtDualFamily {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (S : Step1AStdFamily D a flipped rA rB) where
  ε_ext : (Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus) → ℝ
  δ_B' : (Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus) → ℝ
  b_ext : (Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus) → FramedDiskBoundary M OG.obstacleW
  G_kept : ∀ h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus,
    SmoothModelGrope4D ((S.G h.1).stage.toThickened.basisA h.2) (a + 1)
  T_ext : ∀ h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus, SmoothModelGrope4D (b_ext h) (a + 1)
  D_ext : ∀ h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus, SmoothCap4D (b_ext h)
  hε0 : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus), 0 < ε_ext h
  hδB'32 : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus), δ_B' h ≤ 1 / 32
  hGk_b : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ SmoothModelGrope4D.bodyCarrier ((S.G h.1).childA h.2)
  hGk_c : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    SmoothModelGrope4D.capsCarrier (G_kept h) ⊆ SmoothModelGrope4D.capsCarrier ((S.G h.1).childA h.2)
  hGk_o : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    SmoothModelGrope4D.openCapsCarrier (G_kept h) ⊆ SmoothModelGrope4D.openCapsCarrier ((S.G h.1).childA h.2)
  hT_sub : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (T_ext h) ⊆ step1HopRoom D rA h.1
  hT_o : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    SmoothModelGrope4D.openCapsCarrier (T_ext h) ⊆ SmoothModelGrope4D.openCapsCarrier ((S.G h.1).childA h.2)
  hT_dual : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h)) (step1DualUnion D)
  hT_pw : Pairwise fun h₁ h₂ : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus =>
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (SmoothModelGrope4D.bodyCarrier (T_ext h₂))
  hT_Gk : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (SmoothModelGrope4D.bodyCarrier (G_kept h₂))
  hT_stage : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus) (k : OG.κ),
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h)) (S.G k).stage.toThickened.thickening
  hT_SB : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁))
      ((S.G h₂.1).childB h₂.2).stage.toThickened.thickening
  hT_inter_D : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (T_ext h) ∩ Set.range (D_ext h).disc.framing = Set.range (b_ext h).map
  hT_disj_otherD : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus), h₁ ≠ h₂ →
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (Set.range (D_ext h₂).disc.framing)
  hD_inj : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    Set.InjOn (D_ext h).disc.framing Set.univ
  hD_sub : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    Set.range (D_ext h).disc.framing ⊆ step1HopRoom D rA h.1
  hD_dual : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    Disjoint (Set.range (D_ext h).disc.framing) (step1DualUnion D)
  hD_Gk : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus),
    Disjoint (Set.range (D_ext h₁).disc.framing) (SmoothModelGrope4D.bodyCarrier (G_kept h₂))
  hD_stage : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus) (k : OG.κ),
    Disjoint (Set.range (D_ext h).disc.framing) (S.G k).stage.toThickened.thickening
  hD_otherSB : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus), h₁ ≠ h₂ →
    Disjoint (Set.range (D_ext h₁).disc.framing) ((S.G h₂.1).childB h₂.2).stage.toThickened.thickening
  hD_tor : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus)
    (l : Fin ((S.G h.1).childB h.2).stage.toThickened.genus),
    Disjoint (Set.range (D_ext h).disc.framing)
      (((S.G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D)
  hD_caps : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus) (k : OG.κ),
    Disjoint (Set.range (D_ext h).disc.framing) ((S.G k).capsACarrier ∪ (S.G k).capsBCarrier)
  hT_openCaps : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus) (k : OG.κ),
    Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h))
      ((S.G k).openCapsACarrier ∪ (S.G k).openCapsBCarrier)
  hD_eq : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus) (p : StandardHandle),
    (D_ext h).disc.framing p =
      (S.G h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε_ext h) (gropeShiftBound (a + 1))
        (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (handleToEuc4 p)))
  hD_hits : ∀ (h : Σ k : OG.κ, Fin (S.G k).stage.toThickened.genus)
    (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
    let S_B := ((S.G h.1).childB h.2).stage
    let u_h := extMeridHitPt (ε_ext h) (S.Λ_B h.1 h.2) (Real.sin (gropeShiftBound (a + 1)) / 8) s
    let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
    1 - δ_B' h < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
    (D_ext h).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
      S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
    (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
      (D_ext h).disc.framing (x, v_s) = y →
      x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
    IsManifoldTransverseAt 4
      (fun x : Euc2 => (S.G h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε_ext h) (gropeShiftBound (a + 1))
        (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h

/-- Simultaneous exterior `(G_kept, T_ext, D_ext)` family whose exterior neighborhoods `V_ext h`
lie inside `step1BaseRoom D h.1 \ (AllCaps ∪ OthAll h ∪ step1DualUnion D)`. -/
theorem step1A_sub2_prepare_exterior_avoidDual
    {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (hle : rB ≤ rA) (hbd : 2 * rA + 1 ≤ 6_400_000_000)
    (S : Step1AStdFamily D a flipped rA rB) :
    Nonempty (Step1AExtDualFamily S) := by
  classical
  let G := S.G
  let H := Σ k : OG.κ, Fin (G k).stage.toThickened.genus
  let α_ext : ℝ := gropeShiftBound (a + 1)
  have hα0 : 0 < α_ext := by dsimp only [α_ext, gropeShiftBound]; positivity
  have hα16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 (a + 1)).trans (by norm_num)
  let ρ_ext : ℝ := Real.sin α_ext / 8
  have hρ0 : 0 < ρ_ext :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_gt_three])) (by norm_num)
  have hW_lf := step1A_sub2_hopRoom_union_bdy_lf D hbd
  have hCaps_in_W (k : OG.κ) :
      (G k).capsACarrier ∪ (G k).capsBCarrier ⊆ step1HopRoom D rA k ∪ Set.range (OG.b_W k).map := by
    rintro y (hyA | hyB)
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩; exact Or.inl (S.childA_sub k j (Or.inr hj))
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      exact Or.inl (step1HopRoom_mono D hle k (S.childB_sub k j (Or.inr hj)))
  let AllCaps : Set M := ⋃ k : OG.κ, ((G k).capsACarrier ∪ (G k).capsBCarrier)
  have hAllCaps_cl : IsClosed AllCaps :=
    (hW_lf.subset hCaps_in_W).isClosed_iUnion fun k => (step1_isCompact_asymCaps (G k)).isClosed
  have hBody_lf : LocallyFinite (fun k => (G k).bodyCarrier) := hW_lf.subset fun k y hy => by
    by_cases hb : y ∈ Set.range (OG.b_W k).map
    · exact Or.inr hb
    · rcases hy with (hS | hA) | hB
      · exact Or.inl (step1BaseRoom_subset_hopRoom D rA k
          (step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped k ⟨by rw [← S.stage_eq k]; exact hS, hb⟩))
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (S.childA_sub k j (Or.inl hj))
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        exact Or.inl (step1HopRoom_mono D hle k (S.childB_sub k j (Or.inl hj)))
  let Tor (h : H) : Set M := (G h.1).stage.torusMap h.2 '' modelPuncturedTorus4D
  have hTor_sub_stage (h : H) : Tor h ⊆ (G h.1).stage.toThickened.thickening := by
    rw [(G h.1).stage.thickening_eq]
    exact (subset_iUnion (fun j => (G h.1).stage.torusMap j '' modelPuncturedTorus4D) h.2).trans subset_union_right
  have hTor_sub_base (h : H) : Tor h ⊆ step1BaseRoom D h.1 := fun y hy =>
    step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped h.1
      ⟨by rw [← S.stage_eq h.1]; exact hTor_sub_stage h hy,
        Set.disjoint_left.mp (torusMap_disjoint_bdy (G h.1).stage h.2) hy⟩
  have hTor_disj_dual (h : H) : Disjoint (Tor h) (step1DualUnion D) := by
    rcases h with ⟨k, j⟩
    have haux : ∀ {S₁ S₂ : SmoothModelSurfaceStage4D (OG.b_W k)} (h : S₁ = S₂)
        (j₁ : Fin S₁.toThickened.genus),
        (∀ j₂ : Fin S₂.toThickened.genus,
          Disjoint (S₂.torusMap j₂ '' modelPuncturedTorus4D) (step1DualUnion D)) →
        Disjoint (S₁.torusMap j₁ '' modelPuncturedTorus4D) (step1DualUnion D) := by
      rintro _ _ rfl j₁ H; exact H j₁
    exact haux (S.stage_eq k) j (step1A_sub2_stage_torus_disj_dualUnion D flipped k)
  have hTor_cpt (h : H) : IsCompact (Tor h) :=
    step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((G h.1).stage.contMDiffOn_torusMap h.2).continuousOn.mono ((G h.1).stage.torus_subset_dom h.2))
  have hTor_pw : Pairwise fun h₁ h₂ : H => Disjoint (Tor h₁) (Tor h₂) := by
    intro h₁ h₂ hne
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      exact (G k₁).stage.torus_pw_disjoint (fun hj => hne (by subst hj; rfl))
    · exact (S.body_pw hk).mono
        ((hTor_sub_stage h₁).trans (subset_union_left.trans subset_union_left))
        ((hTor_sub_stage h₂).trans (subset_union_left.trans subset_union_left))
  let OthAll (h : H) : Set M :=
    (⋃ k' : OG.κ, if k' = h.1 then ∅ else (G k').bodyCarrier) ∪
    (⋃ j' : Fin (G h.1).stage.toThickened.genus, if j' = h.2 then ∅ else
      SmoothModelGrope4D.bodyCarrier ((G h.1).childA j') ∪ SmoothModelGrope4D.bodyCarrier ((G h.1).childB j'))
  have hOth_cl (h : H) : IsClosed (OthAll h) := by
    refine IsClosed.union ?_ ?_
    · refine (hBody_lf.subset fun k' => by split_ifs <;> simp).isClosed_iUnion fun k' => ?_
      split_ifs
      · exact isClosed_empty
      · exact (step1_isCompact_asymBody (G k')).isClosed
    · refine isClosed_iUnion_of_finite fun j' => ?_
      split_ifs
      · exact isClosed_empty
      · exact (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed.union
          (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed
  have hTor_disj_Oth (h : H) : Disjoint (Tor h) (OthAll h) := by
    refine Disjoint.union_right (disjoint_iUnion_right.mpr fun k' => ?_)
      (disjoint_iUnion_right.mpr fun j' => ?_)
    · split_ifs with hk
      · exact disjoint_empty _
      · exact (S.body_pw (Ne.symm hk)).mono_left
          ((hTor_sub_stage h).trans (subset_union_left.trans subset_union_left))
    · split_ifs with hj
      · exact disjoint_empty _
      · refine Disjoint.union_right (Set.disjoint_left.mpr fun y hyT hyA => ?_)
          (Set.disjoint_left.mpr fun y hyT hyB => ?_)
        · have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G h.1).childA j') ∩
              (G h.1).stage.toThickened.thickening := ⟨hyA, hTor_sub_stage h hyT⟩
          rw [(G h.1).childA_inter_stage j'] at hm
          exact Set.disjoint_left.mp ((G h.1).stage.torus_pw_disjoint (Ne.symm hj)) hyT
            ((G h.1).stage.basisA_subset_bdry j' hm).1
        · have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G h.1).childB j') ∩
              (G h.1).stage.toThickened.thickening := ⟨hyB, hTor_sub_stage h hyT⟩
          rw [(G h.1).childB_inter_stage j'] at hm
          exact Set.disjoint_left.mp ((G h.1).stage.torus_pw_disjoint (Ne.symm hj)) hyT
            ((G h.1).stage.basisB_subset_bdry j' hm).1
  let Z_dual : Set M := step1DualUnion D
  have hZdual_cl : IsClosed Z_dual := step1A_sub2_isClosed_dualUnion D
  let U_ext (h : H) : Set M := (step1BaseRoom D h.1 \ (AllCaps ∪ OthAll h)) \ Z_dual
  have hUext_open (h : H) : IsOpen (U_ext h) :=
    ((step1BaseRoom_isOpen D h.1).sdiff (hAllCaps_cl.union (hOth_cl h))).sdiff hZdual_cl
  have hTor_sub_U (h : H) : Tor h ⊆ U_ext h := fun y hy =>
    ⟨⟨hTor_sub_base h hy, fun hbad => hbad.elim
      (fun hC => Set.disjoint_left.mp (disjoint_iUnion_left.mpr fun k₁ =>
        step1_asymGrope_allCaps_disj_stages G S.body_pw S.openCaps_disj_body k₁ h.1) hC (hTor_sub_stage h hy))
      (fun hO => Set.disjoint_left.mp (hTor_disj_Oth h) hy hO)⟩,
      Set.disjoint_left.mp (hTor_disj_dual h) hy⟩
  obtain ⟨V_ext, hVext_open, hVext_tor, hVext_sub, hVext_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Tor U_ext hTor_cpt hUext_open hTor_sub_U hTor_pw
      ((step1_locallyFinite_sigma_of_finite (D.hNlf.subset fun k => sdiff_subset.trans interior_subset)
        fun _ => inferInstance).subset hTor_sub_base)
  have hExt_ex : ∀ h : H, ∃ (ε δ_B' : ℝ) (b_ext : FramedDiskBoundary M OG.obstacleW)
      (G_kept : SmoothModelGrope4D ((G h.1).stage.toThickened.basisA h.2) (a + 1))
      (T_ext : SmoothModelGrope4D b_ext (a + 1))
      (D_ext : SmoothCap4D b_ext),
      0 < ε ∧ δ_B' ≤ 1 / 32 ∧
      SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2) ∧
      SmoothModelGrope4D.capsCarrier G_kept ⊆ SmoothModelGrope4D.capsCarrier ((G h.1).childA h.2) ∧
      SmoothModelGrope4D.openCapsCarrier G_kept ⊆ SmoothModelGrope4D.openCapsCarrier ((G h.1).childA h.2) ∧
      SmoothModelGrope4D.bodyCarrier T_ext ⊆
        SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2) ∪
          (V_ext h \ ((G h.1).stage.toThickened.thickening ∪ OthAll h)) ∧
      SmoothModelGrope4D.openCapsCarrier T_ext ⊆ SmoothModelGrope4D.openCapsCarrier ((G h.1).childA h.2) ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (G h.1).stage.toThickened.thickening ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) ((G h.1).childB h.2).stage.toThickened.thickening ∧
      SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map ∧
      Set.InjOn D_ext.disc.framing Set.univ ∧
      Set.range D_ext.disc.framing ⊆ V_ext h \ ((G h.1).stage.toThickened.thickening ∪ OthAll h) ∧
      Disjoint (Set.range D_ext.disc.framing) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
      (∀ l : Fin ((G h.1).childB h.2).stage.toThickened.genus,
        Disjoint (Set.range D_ext.disc.framing)
          (((G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D)) ∧
      (∀ p : StandardHandle, D_ext.disc.framing p =
        (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D ε α_ext ρ_ext (extAffMerid (handleToEuc4 p)))) ∧
      (∀ (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
        let S_B := ((G h.1).childB h.2).stage
        let u_h := extMeridHitPt ε (S.Λ_B h.1 h.2) ρ_ext s
        let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
        1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
        D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
          S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
        (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
          D_ext.disc.framing (x, v_s) = y →
          x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
        IsManifoldTransverseAt 4
          (fun x : Euc2 => (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D ε α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h) := fun h => by
    have hSB_inter : ((G h.1).childB h.2).stage.toThickened.thickening ∩ (G h.1).stage.toThickened.thickening =
        Set.range ((G h.1).stage.toThickened.basisB h.2).map := by
      rw [← step1_height1_bodyCarrier_eq_thickening ((G h.1).childB h.2)]
      exact (G h.1).childB_inter_stage h.2
    have hGA_disj_SB : Disjoint (SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2))
        ((G h.1).childB h.2).stage.toThickened.thickening := by
      rw [← step1_height1_bodyCarrier_eq_thickening ((G h.1).childB h.2)]
      exact (G h.1).child_body_pw (show (Sum.inl h.2 : Fin _ ⊕ Fin _) ≠ Sum.inr h.2 from Sum.inl_ne_inr)
    have hGA_ocaps : Disjoint (SmoothModelGrope4D.openCapsCarrier ((G h.1).childA h.2))
        ((G h.1).stage.toThickened.thickening ∪ SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2)) :=
      ((G h.1).child_openCaps_disj_body (Sum.inl h.2)).mono_right
        (union_subset (subset_union_left.trans subset_union_left)
          ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((G h.1).childA j)) h.2).trans
            (subset_union_right.trans subset_union_left)))
    obtain ⟨ε, δ_B', b_ext, G_kept, T_ext, D_ext, hε0, -, -, -, hδB'4, -,
        hGk_b, hGk_c, hGk_o, hT_b, -, hT_o, hT_Gk, hT_S, hT_SB, hT_D, hD_inj, hD_sub, hD_Gk, hD_SB, hD_eq, hD_hits⟩ :=
      step1_exterior_TMinus_with_kept_GA (G h.1).stage h.2 ((G h.1).childA h.2) ((G h.1).childB h.2).stage
        (S.hA_bds h.1 h.2).1 (S.hA_bds h.1 h.2).2.1 (S.hA_bds h.1 h.2).2.2.1 (S.hA_bds h.1 h.2).2.2.2
        (S.hB_bds h.1 h.2).1 (S.hB_bds h.1 h.2).2.1 (S.hB_bds h.1 h.2).2.2.1 (S.hB_bds h.1 h.2).2.2.2
        (S.hGA_col h.1 h.2) (S.hSB_col h.1 h.2) ((G h.1).childA_inter_stage h.2) hSB_inter
        hGA_disj_SB hGA_ocaps (by norm_num : (0 : ℝ) < 1 / 8) hα0 le_rfl hρ0 le_rfl
        (V_ext h) (hVext_open h) (hVext_tor h)
        (Set.disjoint_left.mpr fun _ hyV hK => ((hVext_sub h hyV).1.1.2) (Or.inl hK))
        (Set.disjoint_left.mpr fun y hyV hyO => (hVext_sub h hyV).1.2 (Or.inl (mem_iUnion.mpr ⟨h.1,
          Or.inl (mem_iUnion.mpr ⟨h.2, step1_grope_openCaps_sub_caps _ hyO⟩)⟩)))
        (OthAll h) (hOth_cl h) (hTor_disj_Oth h).symm
    exact ⟨ε, δ_B', b_ext, G_kept, T_ext, D_ext, hε0, by linarith [(S.hB_bds h.1 h.2).2.1],
      hGk_b, hGk_c, hGk_o, hT_b, hT_o, hT_Gk, hT_S, hT_SB, hT_D, hD_inj, hD_sub, hD_Gk,
      fun l => hD_SB.mono_right ((subset_iUnion (fun l' =>
        ((G h.1).childB h.2).stage.torusMap l' '' modelPuncturedTorus4D) l).trans subset_union_right),
      hD_eq, fun s hs _ => hD_hits s hs⟩
  choose ε δ_B' b_ext G_kept T_ext D_ext hε0 hδB'32
    hGk_b hGk_c hGk_o hT_b hT_o hT_Gk hT_S hT_SB hT_D hD_inj hD_sub hD_Gk hD_tor hD_eq hD_hits using hExt_ex
  have hChildA_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (SmoothModelGrope4D.bodyCarrier ((G h₁.1).childA h₁.2))
        (SmoothModelGrope4D.bodyCarrier ((G h₂.1).childA h₂.2)) := by
    intro h₁ h₂ hne
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      exact (G k₁).child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ from
        fun h => hne (by cases h; rfl))
    · exact (S.body_pw hk).mono
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((G h₁.1).childA j)) h₁.2).trans
          (subset_union_right.trans subset_union_left))
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((G h₂.1).childA j)) h₂.2).trans
          (subset_union_right.trans subset_union_left))
  have hChildA_disj_V (h₁ h₂ : H) (hne : h₁ ≠ h₂) :
      Disjoint (SmoothModelGrope4D.bodyCarrier ((G h₁.1).childA h₁.2)) (V_ext h₂) := by
    rw [Set.disjoint_left]; intro y hyA hyV
    apply (hVext_sub h₂ hyV).1.2; right
    by_cases hk : h₁.1 = h₂.1
    · right; rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      refine mem_iUnion.mpr ⟨j₁, ?_⟩
      rw [ite_eq_right_iff.mpr fun h => absurd (by subst h; rfl) hne]; exact Or.inl hyA
    · left; refine mem_iUnion.mpr ⟨h₁.1, ?_⟩; rw [ite_eq_right_iff.mpr fun h => absurd h hk]
      exact subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h₁.2, hyA⟩))
  refine ⟨{
    ε_ext := ε, δ_B' := δ_B', b_ext := b_ext, G_kept := G_kept, T_ext := T_ext, D_ext := D_ext
    hε0 := hε0, hδB'32 := hδB'32, hGk_b := hGk_b, hGk_c := hGk_c, hGk_o := hGk_o
    hT_sub := fun h _ hy => (hT_b h hy).elim (fun hA => S.childA_sub h.1 h.2 (Or.inl hA))
      (fun hV => step1BaseRoom_subset_hopRoom D rA h.1 (hVext_sub h hV.1).1.1)
    hT_o := hT_o
    hT_dual := fun h => Set.disjoint_left.mpr fun y hyT hyD =>
      (hT_b h hyT).elim
        (fun hA => Set.disjoint_left.mp (S.dual_higherA_clear h.1 h.2) hyD (Or.inl hA))
        (fun hV => (hVext_sub h hV.1).2 hyD)
    hT_pw := fun h₁ h₂ hne =>
      (Disjoint.union_left
        (Disjoint.union_right (hChildA_pw hne) (hChildA_disj_V h₁ h₂ hne))
        (Disjoint.union_right (hChildA_disj_V h₂ h₁ hne.symm).symm (hVext_pw hne))).mono
        ((hT_b h₁).trans (union_subset_union_right _ sdiff_subset))
        ((hT_b h₂).trans (union_subset_union_right _ sdiff_subset))
    hT_Gk := fun h₁ h₂ => by
      by_cases heq : h₁ = h₂
      · subst heq; exact hT_Gk h₁
      · exact (Disjoint.union_left (hChildA_pw heq) (hChildA_disj_V h₂ h₁ (Ne.symm heq)).symm).mono
          ((hT_b h₁).trans (union_subset_union_right _ sdiff_subset)) (hGk_b h₂)
    hT_stage := fun h k => by
      by_cases hk : k = h.1
      · subst hk; exact hT_S h
      · exact Set.disjoint_left.mpr fun y hyT hyS => (hT_b h hyT).elim
          (fun hyA => Set.disjoint_left.mp (S.body_pw (Ne.symm hk))
            (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h.2, hyA⟩)))
            (subset_union_left (subset_union_left hyS)))
          (fun hyV => hyV.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k, by
            rw [ite_eq_right_iff.mpr fun h1 => absurd h1 hk]
            exact subset_union_left (subset_union_left hyS)⟩))))
    hT_SB := fun h₁ h₂ => by
      by_cases heq : h₁ = h₂
      · subst heq; exact hT_SB h₁
      · refine Set.disjoint_left.mpr fun y hyT hySB => ?_
        have hyB2 : y ∈ SmoothModelGrope4D.bodyCarrier ((G h₂.1).childB h₂.2) := by
          rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB
        rcases hT_b h₁ hyT with hyA | hyV
        · by_cases hk : h₁.1 = h₂.1
          · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
            exact Set.disjoint_left.mp ((G k₁).child_body_pw Sum.inl_ne_inr) hyA hyB2
          · exact Set.disjoint_left.mp (S.body_pw hk)
              (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h₁.2, hyA⟩)))
              (subset_union_right (mem_iUnion.mpr ⟨h₂.2, hyB2⟩))
        · apply hyV.2; right
          by_cases hk : h₂.1 = h₁.1
          · right; rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
            refine mem_iUnion.mpr ⟨j₂, ?_⟩
            rw [ite_eq_right_iff.mpr fun h => absurd (by subst h; rfl) heq]; exact Or.inr hyB2
          · left; refine mem_iUnion.mpr ⟨h₂.1, ?_⟩; rw [ite_eq_right_iff.mpr fun h => absurd h hk]
            exact subset_union_right (mem_iUnion.mpr ⟨h₂.2, hyB2⟩)
    hT_inter_D := hT_D
    hT_disj_otherD := fun h₁ h₂ hne =>
      (Disjoint.union_left (hChildA_disj_V h₁ h₂ hne) (hVext_pw hne)).mono
        ((hT_b h₁).trans (union_subset_union_right _ sdiff_subset)) ((hD_sub h₂).trans sdiff_subset)
    hD_inj := hD_inj
    hD_sub := fun h _ hy => step1BaseRoom_subset_hopRoom D rA h.1 (hVext_sub h (hD_sub h hy).1).1.1
    hD_dual := fun h => Set.disjoint_left.mpr fun _ hyD hDu => (hVext_sub h (hD_sub h hyD).1).2 hDu
    hD_Gk := fun h₁ h₂ => by
      by_cases heq : h₁ = h₂
      · subst heq; exact hD_Gk h₁
      · exact (hChildA_disj_V h₂ h₁ (Ne.symm heq)).symm.mono ((hD_sub h₁).trans sdiff_subset) (hGk_b h₂)
    hD_stage := fun h k => by
      by_cases hk : k = h.1
      · subst hk; exact Set.disjoint_left.mpr fun _ hyD hyS => (hD_sub h hyD).2 (Or.inl hyS)
      · exact Set.disjoint_left.mpr fun _ hyD hyS => (hD_sub h hyD).2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k, by
          rw [ite_eq_right_iff.mpr fun h1 => absurd h1 hk]
          exact subset_union_left (subset_union_left hyS)⟩)))
    hD_otherSB := fun h₁ h₂ hne => Set.disjoint_left.mpr fun y hyD hySB => by
      have hyB2 : y ∈ SmoothModelGrope4D.bodyCarrier ((G h₂.1).childB h₂.2) := by
        rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB
      apply (hD_sub h₁ hyD).2; right
      by_cases hk : h₂.1 = h₁.1
      · right; rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
        refine mem_iUnion.mpr ⟨j₂, ?_⟩
        rw [ite_eq_right_iff.mpr fun h => absurd (by subst h; rfl) hne]; exact Or.inr hyB2
      · left; refine mem_iUnion.mpr ⟨h₂.1, ?_⟩; rw [ite_eq_right_iff.mpr fun h => absurd h hk]
        exact subset_union_right (mem_iUnion.mpr ⟨h₂.2, hyB2⟩)
    hD_tor := hD_tor
    hD_caps := fun h k => Set.disjoint_left.mpr fun _ hyD hyC =>
      (hVext_sub h (hD_sub h hyD).1).1.2 (Or.inl (mem_iUnion.mpr ⟨k, hyC⟩))
    hT_openCaps := fun h k => Set.disjoint_left.mpr fun y hyT hyO =>
      (hT_b h hyT).elim
        (fun hyA => Set.disjoint_left.mp (S.openCaps_disj_body k h.1) hyO
          (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h.2, hyA⟩))))
        (fun hyV => by
          apply (hVext_sub h hyV.1).1.2; left; refine mem_iUnion.mpr ⟨k, ?_⟩
          rcases hyO with hA | hB
          · rcases mem_iUnion.mp hA with ⟨j, hj⟩
            exact Or.inl (mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hj⟩)
          · rcases mem_iUnion.mp hB with ⟨j, hj⟩
            exact Or.inr (mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hj⟩))
    hD_eq := hD_eq, hD_hits := hD_hits }⟩

end Sub2aHelpers

end Poincare4DModern.Core
