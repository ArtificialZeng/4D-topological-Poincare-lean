import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_SkeletonV2_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BodySector4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 1A: Arbitrary-Depth Grope Trees, Leaf Sectors & Stage Gluing (`OAI_SwarmP1BDirect_Step2_HeightDBody_Core4D`)

Provides the core arbitrary-depth infrastructure for realizing `SmoothModelGrope4D b (n + 1)`
as an `(n + 1)`-level `.uncapped` OAI tower chart:
1. `gropeGenusTree` & `allUncappedNonempty_of_matchesTree` (`AllUncappedNonempty` for any depth),
2. `gropeChild`, `gropeLeafSector`, and full disjointness/compactness/boundary lemmas,
3. `p1bStep2_glue_stage_children` (reusable smooth single-stage patchwise gluing in `complexTwoSpace`),
4. `p1bStep2_eventuallyEq_of_diffeoComp`, `p1bStep2_pullback_to_complexTwo`, `GropeLeafAtlasBundle`,
   and `GropeInductiveRealization`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

/-! ## Section 1 — Arbitrary-Depth Genus Trees, Leaf Stages, Leaf Sectors & `AllUncappedNonempty` -/

section ArbitraryDepthTreeAndSectors

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

/-- Canonical `GenusTree_ST (n + 1)` extracted from any `SmoothModelGrope4D b (n + 1)`. -/
def gropeGenusTree : ∀ {n : ℕ} {b : FramedDiskBoundary M K},
    SmoothModelGrope4D b (n + 1) → GenusTree_ST (n + 1)
  | 0, _, G => .single G.stage.toThickened.genus G.stage.genus_pos
  | _ + 1, _, G =>
      .branch G.stage.toThickened.genus G.stage.genus_pos fun j f =>
        match f with
        | .first => gropeGenusTree (G.childA j)
        | .second => gropeGenusTree (G.childB j)

/-- Any OAI `Tower` matching a `GenusTree_ST d` satisfies `AllUncappedNonempty`. -/
theorem allUncappedNonempty_of_matchesTree {d : ℕ} (tree : GenusTree_ST d) {T : Tower}
    (hM : TowerMatchesTree_ST tree T) : AllUncappedNonempty T := by
  induction tree generalizing T with
  | single g hg =>
      cases T with
      | terminal _ => exact hM.elim
      | attach r kid =>
          rename_i m
          cases m with
          | partiallyCapped => exact hM.elim
          | uncapped =>
              obtain ⟨hSites, hKid⟩ := hM
              refine ⟨?_, fun o => by rw [hKid o]; trivial⟩
              refine ⟨oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) ⟨0, hg⟩, ?_⟩
              rw [hSites]
              exact ⟨⟨0, hg⟩, rfl⟩
  | branch g hg child ih =>
      cases T with
      | terminal _ => exact hM.elim
      | attach r kid =>
          rename_i m
          cases m with
          | partiallyCapped => exact hM.elim
          | uncapped =>
              obtain ⟨hSites, hKid⟩ := hM
              refine ⟨?_, fun o => ?_⟩
              · refine ⟨oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) ⟨0, hg⟩, ?_⟩
                rw [hSites]
                exact ⟨⟨0, hg⟩, rfl⟩
              · have hp : o.1.1.1 ∈ (oaiHandleSites_scaled_A9 g hg (1 / 8) (by norm_num) (by norm_num)).sites :=
                  hSites ▸ o.1.1.2
                obtain ⟨j, hj⟩ := hp
                have hmem : oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) j ∈ r.surface.sites.sites :=
                  hj ▸ o.1.1.2
                have ho_eq : o = ⟨(⟨oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) j, hmem⟩, o.1.2), Or.inl rfl⟩ := by
                  apply Subtype.ext; apply Prod.ext
                  · exact Subtype.ext hj.symm
                  · rfl
                rw [ho_eq]
                exact ih j o.1.2 (hKid j o.1.2 hmem)

/-- Child grope at root handle `(j, f)` of `G : SmoothModelGrope4D b (n + 1)`. -/
def gropeChild {n : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (n + 1))
    (j : Fin G.stage.toThickened.genus) (f : TorusFactor) :
    SmoothModelGrope4D (match f with
      | .first => G.stage.toThickened.basisA j
      | .second => G.stage.toThickened.basisB j) n :=
  match f with
  | .first => G.childA j
  | .second => G.childB j

lemma gropeChild_inter_stage {n : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (n + 1))
    (j : Fin G.stage.toThickened.genus) (f : TorusFactor) :
    SmoothModelGrope4D.bodyCarrier (gropeChild G j f) ∩ G.stage.toThickened.thickening =
      range (match f with
        | .first => G.stage.toThickened.basisA j
        | .second => G.stage.toThickened.basisB j).map := by
  cases f
  · exact G.childA_inter_stage j
  · exact G.childB_inter_stage j

lemma gropeChild_body_sub {n : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (n + 1))
    (j : Fin G.stage.toThickened.genus) (f : TorusFactor) :
    SmoothModelGrope4D.bodyCarrier (gropeChild G j f) ⊆ SmoothModelGrope4D.bodyCarrier G := by
  cases f
  · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
      (subset_union_right.trans subset_union_left)
  · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childB l)) j).trans subset_union_right

lemma gropeChild_pw_disj {n : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (n + 1))
    {j₁ j₂ : Fin G.stage.toThickened.genus} {f₁ f₂ : TorusFactor} (hne : j₁ ≠ j₂ ∨ f₁ ≠ f₂) :
    Disjoint (SmoothModelGrope4D.bodyCarrier (gropeChild G j₁ f₁))
      (SmoothModelGrope4D.bodyCarrier (gropeChild G j₂ f₂)) := by
  let e : Fin G.stage.toThickened.genus × TorusFactor →
      Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus :=
    fun p => match p.2 with | .first => .inl p.1 | .second => .inr p.1
  have hne' : e (j₁, f₁) ≠ e (j₂, f₂) := by
    cases f₁ <;> cases f₂ <;> simp [e] at * <;> tauto
  have h := G.child_body_pw hne'
  cases f₁ <;> cases f₂ <;> exact h

lemma gropeStage_sub_body {n : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (n + 1)) :
    G.stage.toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier G :=
  subset_union_left.trans subset_union_left

lemma gropeChild_stage_inter_parent {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 2)) (j : Fin G.stage.toThickened.genus) (f : TorusFactor) :
    (gropeChild G j f).stage.toThickened.thickening ∩ G.stage.toThickened.thickening =
      range (match f with
        | .first => G.stage.toThickened.basisA j
        | .second => G.stage.toThickened.basisB j).map := by
  apply Subset.antisymm
  · exact (inter_subset_inter_left _ (gropeStage_sub_body (gropeChild G j f))).trans
      (gropeChild_inter_stage G j f).subset
  · intro x hx
    refine ⟨(gropeChild G j f).stage.toThickened.bdry_subset hx, ?_⟩
    cases f
    · exact G.stage.toThickened.basisA_subset j hx
    · exact G.stage.toThickened.basisB_subset j hx

/-- Signed torus sector of the top-level leaf `i : GropeLeafCapIndex G` (`h = n + 1 ≥ 1`). -/
def gropeLeafSector : ∀ {n : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (n + 1)),
    GropeLeafCapIndex G → Bool → Set M
  | 0, _, G, ⟨j, Sum.inl ()⟩, closed => swarmTerminalSector G.stage j .first closed
  | 0, _, G, ⟨j, Sum.inr ()⟩, closed => swarmTerminalSector G.stage j .second closed
  | _ + 1, _, G, ⟨j, Sum.inl i⟩, closed => gropeLeafSector (G.childA j) i closed
  | _ + 1, _, G, ⟨j, Sum.inr i⟩, closed => gropeLeafSector (G.childB j) i closed

lemma gropeLeafSector_strict_sub_closed {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 1)) (i : GropeLeafCapIndex G) :
    gropeLeafSector G i false ⊆ gropeLeafSector G i true := by
  induction n generalizing b with
  | zero =>
      rcases i with ⟨j, ⟨⟩ | ⟨⟩⟩
      · exact swarm_terminalSector_strict_sub_closed G.stage j .first
      · exact swarm_terminalSector_strict_sub_closed G.stage j .second
  | succ m ih =>
      rcases i with ⟨j, i | i⟩
      · exact ih (G.childA j) i
      · exact ih (G.childB j) i

lemma gropeLeafSector_closed_compact {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 1)) (i : GropeLeafCapIndex G) :
    IsCompact (gropeLeafSector G i true) := by
  induction n generalizing b with
  | zero =>
      rcases i with ⟨j, ⟨⟩ | ⟨⟩⟩
      · exact swarm_terminalSector_closed_compact G.stage j .first
      · exact swarm_terminalSector_closed_compact G.stage j .second
  | succ m ih =>
      rcases i with ⟨j, i | i⟩
      · exact ih (G.childA j) i
      · exact ih (G.childB j) i

lemma gropeLeafSector_sub_body {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 1)) (i : GropeLeafCapIndex G) (closed : Bool) :
    gropeLeafSector G i closed ⊆ SmoothModelGrope4D.bodyCarrier G := by
  induction n generalizing b with
  | zero =>
      rcases i with ⟨j, ⟨⟩ | ⟨⟩⟩
      · exact (swarm_terminalSector_sub_thickening G.stage j .first closed).trans (gropeStage_sub_body G)
      · exact (swarm_terminalSector_sub_thickening G.stage j .second closed).trans (gropeStage_sub_body G)
  | succ m ih =>
      rcases i with ⟨j, i | i⟩
      · exact (ih (G.childA j) i).trans (gropeChild_body_sub G j .first)
      · exact (ih (G.childB j) i).trans (gropeChild_body_sub G j .second)

lemma gropeLeafSector_boundary {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 1)) (i : GropeLeafCapIndex G) :
    range (gropeLeafBoundary G i).map ⊆ gropeLeafSector G i true := by
  induction n generalizing b with
  | zero =>
      rcases i with ⟨j, ⟨⟩ | ⟨⟩⟩
      · exact swarm_basis_sub_terminalSector G.stage j .first
      · exact swarm_basis_sub_terminalSector G.stage j .second
  | succ m ih =>
      rcases i with ⟨j, i | i⟩
      · exact ih (G.childA j) i
      · exact ih (G.childB j) i

lemma gropeLeafBoundary_sub_body {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 1)) (i : GropeLeafCapIndex G) :
    range (gropeLeafBoundary G i).map ⊆ SmoothModelGrope4D.bodyCarrier G :=
  (gropeLeafSector_boundary G i).trans (gropeLeafSector_sub_body G i true)

/-- Helper: `range b.map ⊆ S.baseMap '' (handleToEuc4 '' puncturedDiscBase ...)`. -/
lemma stage_bdry_sub_baseMap {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b) :
    range b.map ⊆ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) := by
  rintro _ ⟨q, rfl⟩
  rw [← S.agrees_b q]
  refine ⟨handleToEuc4 q.1, ⟨q.1, ?_, rfl⟩, rfl⟩
  exact outerAnnulus_subset_puncturedDiscBase S.toThickened.genus S.genus_pos (by
    change (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖
    rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)

/-- Any open leaf sector of a height `≥ 1` grope avoids its root attaching boundary `range b.map`. -/
lemma gropeLeafSector_disjoint_bdry {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 1)) (i : GropeLeafCapIndex G) :
    Disjoint (gropeLeafSector G i false) (range b.map) := by
  induction n generalizing b with
  | zero =>
      rcases i with ⟨j, ⟨⟩ | ⟨⟩⟩
      · exact (swarm_terminalSector_disjoint_base G.stage j .first).mono_right (stage_bdry_sub_baseMap G.stage)
      · exact (swarm_terminalSector_disjoint_base G.stage j .second).mono_right (stage_bdry_sub_baseMap G.stage)
  | succ m ih =>
      rw [disjoint_left]
      intro y hy hb
      rcases i with ⟨j, i | i⟩
      · have hyC : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) :=
          gropeLeafSector_sub_body (G.childA j) i false hy
        have hyS : y ∈ G.stage.toThickened.thickening := G.stage.toThickened.bdry_subset hb
        have hyB : y ∈ range (G.stage.toThickened.basisA j).map := G.childA_inter_stage j ▸ ⟨hyC, hyS⟩
        exact disjoint_left.mp (ih (G.childA j) i) hy hyB
      · have hyC : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) :=
          gropeLeafSector_sub_body (G.childB j) i false hy
        have hyS : y ∈ G.stage.toThickened.thickening := G.stage.toThickened.bdry_subset hb
        have hyB : y ∈ range (G.stage.toThickened.basisB j).map := G.childB_inter_stage j ▸ ⟨hyC, hyS⟩
        exact disjoint_left.mp (ih (G.childB j) i) hy hyB

lemma gropeLeafSector_disjoint_stage1 {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 2)) (i : GropeLeafCapIndex G) :
    Disjoint (gropeLeafSector G i false) G.stage.toThickened.thickening := by
  rw [disjoint_left]
  intro y hy hyS
  rcases i with ⟨j, i | i⟩
  · have hyB : y ∈ range (G.stage.toThickened.basisA j).map :=
      G.childA_inter_stage j ▸ ⟨gropeLeafSector_sub_body (G.childA j) i false hy, hyS⟩
    exact disjoint_left.mp (gropeLeafSector_disjoint_bdry (G.childA j) i) hy hyB
  · have hyB : y ∈ range (G.stage.toThickened.basisB j).map :=
      G.childB_inter_stage j ▸ ⟨gropeLeafSector_sub_body (G.childB j) i false hy, hyS⟩
    exact disjoint_left.mp (gropeLeafSector_disjoint_bdry (G.childB j) i) hy hyB

lemma gropeLeafSector_disjoint_other_closed {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 1)) {i₁ i₂ : GropeLeafCapIndex G} (hne : i₁ ≠ i₂) :
    Disjoint (gropeLeafSector G i₁ false) (gropeLeafSector G i₂ true) := by
  induction n generalizing b with
  | zero =>
      rcases i₁ with ⟨j₁, ⟨⟩ | ⟨⟩⟩ <;> rcases i₂ with ⟨j₂, ⟨⟩ | ⟨⟩⟩
      · exact swarm_terminalSector_disjoint_other_closed G.stage j₁ j₂ .first .first
          (Or.inl fun h => hne (by subst h; rfl))
      · exact swarm_terminalSector_disjoint_other_closed G.stage j₁ j₂ .first .second (Or.inr (by decide))
      · exact swarm_terminalSector_disjoint_other_closed G.stage j₁ j₂ .second .first (Or.inr (by decide))
      · exact swarm_terminalSector_disjoint_other_closed G.stage j₁ j₂ .second .second
          (Or.inl fun h => hne (by subst h; rfl))
  | succ m ih =>
      rcases i₁ with ⟨j₁, s₁ | s₁⟩ <;> rcases i₂ with ⟨j₂, s₂ | s₂⟩
      · by_cases hj : j₁ = j₂
        · subst hj; exact ih (G.childA j₁) fun h => hne (by subst h; rfl)
        · exact (gropeChild_pw_disj G (f₁ := .first) (f₂ := .first) (Or.inl hj)).mono
            (gropeLeafSector_sub_body (G.childA j₁) s₁ false)
            (gropeLeafSector_sub_body (G.childA j₂) s₂ true)
      · exact (gropeChild_pw_disj G (j₁ := j₁) (j₂ := j₂) (f₁ := .first) (f₂ := .second) (Or.inr (by decide))).mono
          (gropeLeafSector_sub_body (G.childA j₁) s₁ false)
          (gropeLeafSector_sub_body (G.childB j₂) s₂ true)
      · exact (gropeChild_pw_disj G (j₁ := j₁) (j₂ := j₂) (f₁ := .second) (f₂ := .first) (Or.inr (by decide))).mono
          (gropeLeafSector_sub_body (G.childB j₁) s₁ false)
          (gropeLeafSector_sub_body (G.childA j₂) s₂ true)
      · by_cases hj : j₁ = j₂
        · subst hj; exact ih (G.childB j₁) fun h => hne (by subst h; rfl)
        · exact (gropeChild_pw_disj G (f₁ := .second) (f₂ := .second) (Or.inl hj)).mono
            (gropeLeafSector_sub_body (G.childB j₁) s₁ false)
            (gropeLeafSector_sub_body (G.childB j₂) s₂ true)

end ArbitraryDepthTreeAndSectors

/-! ## Section 2 — Reusable Single-Stage Patchwise Gluing & Coordinate Helpers -/

section StageGluing

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Cancel a `FramedCircle` chart diffeomorphism from a germ equality on `attachingCircle`. -/
lemma p1bStep2_eventuallyEq_of_diffeoComp {f g : complexTwoSpace → M} (c : FramedCircle)
    (h : (f ∘ c.chart) =ᶠ[𝓝ˢ attachingCircle] (g ∘ c.chart)) :
    f =ᶠ[𝓝ˢ c.support] g := by
  obtain ⟨e_c, hAtt_src, _, he_eq⟩ := c.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  rw [Filter.EventuallyEq, Filter.eventually_iff, mem_nhdsSet_iff_forall]
  rintro y ⟨x, hx, rfl⟩
  have hx_src : x ∈ e_c.source := hAtt_src hx
  have hyeq : e_c x = c.chart x := congrFun he_eq x
  have hy_tgt : c.chart x ∈ e_c.target := hyeq ▸ e_c.map_source hx_src
  have h3x : (f ∘ c.chart) =ᶠ[𝓝 x] (g ∘ c.chart) := mem_nhdsSet_iff_forall.mp h x hx
  have hsym_cont : ContinuousAt e_c.symm (c.chart x) :=
    e_c.symm.continuousOn.continuousAt (e_c.open_target.mem_nhds hy_tgt)
  have hsym_val : e_c.symm (c.chart x) = x := by rw [← hyeq, e_c.left_inv hx_src]
  have hpull := h3x.comp_tendsto (hsym_val ▸ hsym_cont.tendsto)
  filter_upwards [hpull, e_c.open_target.mem_nhds hy_tgt] with z hz hz_tgt
  have hez : c.chart (e_c.symm z) = z := by rw [← congrFun he_eq (e_c.symm z), e_c.right_inv hz_tgt]
  simpa [Function.comp_apply, hez] using hz

/-- Convert `ContMDiffOn` / bijective `fderiv` from `oaiEuc4ToComplex_A9` coordinates
(returned by `pullback_by_oai_framedSurface_ST`) to `complexTwoSpace`. -/
lemma p1bStep2_pullback_to_complexTwo
    {W_raw : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hW_open : IsOpen W_raw)
    (hcd_euc : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ oaiEuc4ToComplex_A9)
      (oaiEuc4ToComplex_A9 ⁻¹' W_raw))
    (hbij_euc : ∀ z ∈ W_raw, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (Φ z) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 z))) :
    ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W_raw ∧
      ∀ z ∈ W_raw, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z) := by
  refine ⟨?_, ?_⟩
  · have hcomp := hcd_euc.comp oaiEuc4ToComplex_A9.symm.contDiff.contMDiff.contMDiffOn
      (fun x (hx : x ∈ W_raw) => show oaiEuc4ToComplex_A9 (oaiEuc4ToComplex_A9.symm x) ∈ W_raw by
        rwa [ContinuousLinearEquiv.apply_symm_apply])
    exact hcomp.congr fun x _ => (congrArg Φ (oaiEuc4ToComplex_A9.apply_symm_apply x)).symm
  · intro z hz
    have hval : (Φ ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 z) = Φ z :=
      congrArg Φ (oaiEuc4ToComplex_A9.apply_symm_apply z)
    have hcd_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (Φ z) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ z)).contMDiffAt
        ((chartAt Euc4 (Φ z)).open_source.mem_nhds (hval.symm ▸ mem_chart_source Euc4 (Φ z)))).comp
        (oaiComplexToEuc4_A9 z)
        (hcd_euc.contMDiffAt ((hW_open.preimage oaiEuc4ToComplex_A9.continuous).mem_nhds
          (show oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 z) ∈ W_raw by
            simpa [oaiComplexToEuc4_A9] using hz)))
    have hdiff := (contMDiffAt_iff_contDiffAt.mp hcd_at).differentiableAt (by simp)
    have hfn : chartAt Euc4 (Φ z) ∘ Φ =
        (chartAt Euc4 (Φ z) ∘ (Φ ∘ oaiEuc4ToComplex_A9)) ∘ ⇑oaiEuc4ToComplex_A9.symm := by
      funext x; simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hcomp := (hdiff.hasFDerivAt.comp z oaiEuc4ToComplex_A9.symm.hasFDerivAt).fderiv
    rw [hfn, hcomp]
    exact (hbij_euc z hz).comp oaiEuc4ToComplex_A9.symm.bijective

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Patchwise smooth gluing of a root `.uncapped` stage chart `(W₁, Φ₁)` with arbitrary admissible
child tower charts `(W_o, Φ_o)` matching `Φ₁` on `𝓝ˢ (r₁.outletCircle o).support` and having
disjoint interior images. Reusable at every induction level `d = 1, 2, 3, ...`. -/
theorem p1bStep2_glue_stage_children
    (r₁ : TowerStage .uncapped) (kid : r₁.Outlet → Tower)
    (hAdm : (Tower.attach r₁ kid).Admissible)
    {U_body : Set M}
    {W₁ : Set complexTwoSpace} {Φ₁ : complexTwoSpace → M}
    (hW₁_open : IsOpen W₁) (hr₁_sub : r₁.support ⊆ W₁)
    (hΦ₁_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₁ W₁)
    (hΦ₁_bij : ∀ z ∈ W₁, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₁ z) ∘ Φ₁) z))
    (hΦ₁_inj : InjOn Φ₁ r₁.support)
    (hΦ₁_U : Φ₁ '' W₁ ⊆ U_body)
    (W_c : r₁.Outlet → Set complexTwoSpace) (Φ_c : r₁.Outlet → complexTwoSpace → M)
    (hWc_open : ∀ o, IsOpen (W_c o))
    (hkid_sub : ∀ o, (kid o).support ⊆ W_c o)
    (hΦc_cd : ∀ o, ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_c o) (W_c o))
    (hΦc_bij : ∀ o, ∀ z ∈ W_c o, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_c o z) ∘ Φ_c o) z))
    (hΦc_inj : ∀ o, InjOn (Φ_c o) (kid o).support)
    (hΦc_U : ∀ o, Φ_c o '' W_c o ⊆ U_body)
    (hGerm : ∀ o, Φ_c o =ᶠ[𝓝ˢ (r₁.outletCircle o).support] Φ₁)
    (hDisj_root : ∀ o, Disjoint (Φ_c o '' (kid o).interiorSupport) (Φ₁ '' r₁.support))
    (hDisj_pw : Pairwise fun o₁ o₂ : r₁.Outlet =>
      Disjoint (Φ_c o₁ '' (kid o₁).interiorSupport) (Φ_c o₂ '' (kid o₂).interiorSupport)) :
    let T := Tower.attach r₁ kid
    ∃ (W : Set complexTwoSpace) (Φ : complexTwoSpace → M),
      IsOpen W ∧ T.support ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      InjOn Φ T.support ∧
      Φ '' W ⊆ U_body ∧
      (Φ =ᶠ[𝓝ˢ r₁.support] Φ₁) ∧
      (∀ o : r₁.Outlet, Φ =ᶠ[𝓝ˢ (kid o).support] Φ_c o) ∧
      (Φ '' T.support = Φ₁ '' r₁.support ∪ ⋃ o, Φ_c o '' (kid o).interiorSupport) ∧
      (Φ '' T.interiorSupport = Φ₁ '' r₁.interiorSupport ∪ ⋃ o, Φ_c o '' (kid o).interiorSupport) := by
  classical
  intro T
  have : Finite r₁.Outlet := inferInstance
  have hA_cl_disj : ∀ o₁ o₂ : r₁.Outlet, o₁ ≠ o₂ →
      Disjoint (closure (kid o₁).interiorSupport) (kid o₂).interiorSupport := by
    intro o₁ o₂ hne
    have hcl : closure (kid o₁).interiorSupport ⊆ (kid o₁).support :=
      closure_minimal (kid o₁).nostrict (kid o₁).compact_support.isClosed
    refine (disjoint_left.mpr ?_).mono_left hcl
    intro x hx1 hx2
    rw [(kid o₁).support_eq_union] at hx1
    rcases hx1 with h1i | h1b
    · exact disjoint_left.mp (hAdm.apart hne) h1i hx2
    · have h1r : x ∈ r₁.support :=
        (r₁.tips o₁).trans r₁.nostrict ((hAdm.entry o₁).framedCircle_image_eq ▸ h1b)
      exact disjoint_left.mp (hAdm.interior_disjoint o₂) hx2 h1r
  obtain ⟨U_mod, hU_mod_open, hU_mod_sub, hU_mod_disj_base, hU_mod_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 r₁.compact_support.isClosed
      (fun o => (kid o).interiorSupport) hAdm.interior_disjoint hA_cl_disj
  have hex_patch (o : r₁.Outlet) :
      ∃ (O_o W_oi : Set complexTwoSpace),
        IsOpen O_o ∧ IsOpen W_oi ∧
        (r₁.outletCircle o).support ⊆ O_o ∧
        O_o ⊆ W₁ ∩ W_c o ∧
        EqOn (Φ_c o) Φ₁ O_o ∧
        (kid o).support \ O_o ⊆ W_oi ∧
        W_oi ⊆ W_c o ∧
        closure W_oi ⊆ U_mod o := by
    have hEq_nhd : {x | x ∈ W₁ ∧ x ∈ W_c o ∧ Φ_c o x = Φ₁ x} ∈ 𝓝ˢ (r₁.outletCircle o).support :=
      Filter.inter_mem
        (hW₁_open.mem_nhdsSet.mpr (((r₁.tips o).trans r₁.nostrict).trans hr₁_sub))
        (Filter.inter_mem
          ((hWc_open o).mem_nhdsSet.mpr
            (((hAdm.entry o).framedCircle_image_eq.symm ▸ (kid o).inlet_subset).trans (hkid_sub o)))
          (hGerm o))
    obtain ⟨O_o, hO_open, hg_sub_O, hO_prop⟩ := _root_.mem_nhdsSet_iff_exists.mp hEq_nhd
    have hK_int_comp : IsCompact ((kid o).support \ O_o) := (kid o).compact_support.diff hO_open
    have hK_int_sub_int : (kid o).support \ O_o ⊆ (kid o).interiorSupport := by
      rintro x ⟨hx_s, hx_nO⟩
      refine ⟨hx_s, fun hx_b => hx_nO (hg_sub_O ?_)⟩
      rwa [(hAdm.entry o).framedCircle_image_eq] at hx_b
    obtain ⟨W_oi, hW_oi_open, hK_sub_Woi, hcl_Woi⟩ :=
      exists_open_closure_subset_of_compact_A8 hK_int_comp ((hWc_open o).inter (hU_mod_open o))
        (fun x hx => ⟨hkid_sub o hx.1, hU_mod_sub o (hK_int_sub_int hx)⟩)
    exact ⟨O_o, W_oi, hO_open, hW_oi_open, hg_sub_O,
      fun x hx => ⟨(hO_prop hx).1, (hO_prop hx).2.1⟩,
      fun x hx => (hO_prop hx).2.2,
      hK_sub_Woi, fun x hx => (hcl_Woi (subset_closure hx)).1,
      hcl_Woi.trans inter_subset_right⟩
  choose O_o W_oi hO_open hWoi_open hg_sub_O hO_sub hO_eq hKint_sub hWoi_sub hcl_Woi using hex_patch
  let W_body_s : Set complexTwoSpace := W₁ \ ⋃ o : r₁.Outlet, closure (W_oi o)
  have hW_body_s_open : IsOpen W_body_s :=
    hW₁_open.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hr₁_sub_Wbs : r₁.support ⊆ W_body_s := fun x hx =>
    ⟨hr₁_sub hx, fun hmem => by
      obtain ⟨o, ho⟩ := mem_iUnion.mp hmem
      exact disjoint_left.mp (hU_mod_disj_base o) (hcl_Woi o ho) hx⟩
  let O_o' : r₁.Outlet → Set complexTwoSpace := fun o =>
    O_o o \ ⋃ o' : {o' : r₁.Outlet // o' ≠ o}, closure (W_oi o'.1)
  have hO'_open : ∀ o, IsOpen (O_o' o) := fun o =>
    (hO_open o).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  let W_o_s : r₁.Outlet → Set complexTwoSpace := fun o => O_o' o ∪ W_oi o
  have hWo_s_open : ∀ o, IsOpen (W_o_s o) := fun o => (hO'_open o).union (hWoi_open o)
  have hWo_s_sub : ∀ o, W_o_s o ⊆ W_c o := fun o =>
    union_subset (sdiff_subset.trans ((hO_sub o).trans inter_subset_right)) (hWoi_sub o)
  have hkid_sub_Wos : ∀ o, (kid o).support ⊆ W_o_s o := fun o x hx => by
    by_cases hxO : x ∈ O_o o
    · refine Or.inl ⟨hxO, fun hmem => ?_⟩
      obtain ⟨⟨o', hne⟩, ho'⟩ := mem_iUnion.mp hmem
      have hxU' : x ∈ U_mod o' := hcl_Woi o' ho'
      by_cases hxb : x ∈ (kid o).attachingBoundary.support
      · rw [(hAdm.entry o).framedCircle_image_eq] at hxb
        exact disjoint_left.mp (hU_mod_disj_base o') hxU' ((r₁.tips o).trans r₁.nostrict hxb)
      · exact disjoint_left.mp (hU_mod_pw hne) hxU' (hU_mod_sub o ⟨hx, hxb⟩)
    · exact Or.inr (hKint_sub o ⟨hx, hxO⟩)
  have h_agree_body (o : r₁.Outlet) {x : complexTwoSpace} (hxo : x ∈ W_o_s o) (hxb : x ∈ W_body_s) :
      Φ_c o x = Φ₁ x := by
    rcases hxo with hxO | hxoi
    · exact hO_eq o hxO.1
    · exact (hxb.2 (mem_iUnion.mpr ⟨o, subset_closure hxoi⟩)).elim
  have h_agree_pair (o₁ o₂ : r₁.Outlet) {x : complexTwoSpace} (hx₁ : x ∈ W_o_s o₁) (hx₂ : x ∈ W_o_s o₂) :
      Φ_c o₁ x = Φ_c o₂ x := by
    by_cases heq : o₁ = o₂
    · subst heq; rfl
    · have hn₁ : x ∉ W_oi o₁ := fun h1 => by
        rcases hx₂ with hxO₂ | hxoi₂
        · exact hxO₂.2 (mem_iUnion.mpr ⟨⟨o₁, heq⟩, subset_closure h1⟩)
        · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Woi o₁ (subset_closure h1))
            (hcl_Woi o₂ (subset_closure hxoi₂))
      have hn₂ : x ∉ W_oi o₂ := fun h2 => by
        rcases hx₁ with hxO₁ | hxoi₁
        · exact hxO₁.2 (mem_iUnion.mpr ⟨⟨o₂, Ne.symm heq⟩, subset_closure h2⟩)
        · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Woi o₁ (subset_closure hxoi₁))
            (hcl_Woi o₂ (subset_closure h2))
      rw [hO_eq o₁ (hx₁.resolve_right hn₁).1, hO_eq o₂ (hx₂.resolve_right hn₂).1]
  let W_g : Set complexTwoSpace := W_body_s ∪ ⋃ o : r₁.Outlet, W_o_s o
  have hWg_open : IsOpen W_g := hW_body_s_open.union (isOpen_iUnion hWo_s_open)
  let Φ_g : complexTwoSpace → M := fun x =>
    if h : ∃ o : r₁.Outlet, x ∈ W_o_s o then Φ_c (Classical.choose h) x else Φ₁ x
  have hΦg_eq_o (o : r₁.Outlet) : EqOn Φ_g (Φ_c o) (W_o_s o) := fun x hx => by
    have hex : ∃ o' : r₁.Outlet, x ∈ W_o_s o' := ⟨o, hx⟩
    dsimp only [Φ_g]; rw [dite_eq_left hex]
    exact h_agree_pair (Classical.choose hex) o (Classical.choose_spec hex) hx
  have hΦg_eq_body : EqOn Φ_g Φ₁ W_body_s := fun x hx => by
    dsimp only [Φ_g]; split_ifs with hex
    · exact h_agree_body (Classical.choose hex) (Classical.choose_spec hex) hx
    · rfl
  have hT_supp_eq : T.support = r₁.support ∪ ⋃ o : r₁.Outlet, (kid o).interiorSupport := by
    ext x; constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · obtain ⟨o, ho⟩ := mem_iUnion.mp hx
        rw [(kid o).support_eq_union] at ho
        rcases ho with hoi | hob
        · exact Or.inr (mem_iUnion.mpr ⟨o, hoi⟩)
        · exact Or.inl ((r₁.tips o).trans r₁.nostrict ((hAdm.entry o).framedCircle_image_eq ▸ hob))
    · rintro (hx | hx)
      · exact Or.inl hx
      · obtain ⟨o, ho⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨o, (kid o).nostrict ho⟩)
  have hT_int_eq : T.interiorSupport = r₁.interiorSupport ∪ ⋃ o : r₁.Outlet, (kid o).interiorSupport := by
    have hAtt_eq : T.attachingBoundary.support = r₁.surface.attachingBoundary.support := rfl
    rw [Tower.interiorSupport, hT_supp_eq, hAtt_eq, union_sdiff_distrib]
    have hd : Disjoint (⋃ o : r₁.Outlet, (kid o).interiorSupport) r₁.surface.attachingBoundary.support :=
      disjoint_iUnion_left.mpr fun o => (hAdm.interior_disjoint o).mono_right r₁.inlet_subset
    rw [sdiff_eq_left.mpr hd, r₁.interiorSupport_eq]
  have hT_sub_Wg : T.support ⊆ W_g := by
    rw [hT_supp_eq]
    exact union_subset (hr₁_sub_Wbs.trans subset_union_left)
      (iUnion_subset fun o => ((kid o).nostrict.trans (hkid_sub_Wos o)).trans
        ((subset_iUnion W_o_s o).trans subset_union_right))
  have hΦg_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_g W_g := by
    intro x hx
    rcases hx with hxb | hxo
    · exact ((hΦ₁_cd.contMDiffAt (hW₁_open.mem_nhds hxb.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW_body_s_open.mem_nhds hxb) fun _ hy => hΦg_eq_body hy)).contMDiffWithinAt
    · obtain ⟨o, hxo⟩ := mem_iUnion.mp hxo
      exact (((hΦc_cd o).contMDiffAt ((hWc_open o).mem_nhds (hWo_s_sub o hxo))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hWo_s_open o).mem_nhds hxo) fun _ hy => hΦg_eq_o o hy)).contMDiffWithinAt
  have hΦg_bij : ∀ z ∈ W_g, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_g z) ∘ Φ_g) z) := by
    intro z hz
    rcases hz with hzb | hzo
    · have hev : Φ_g =ᶠ[𝓝 z] Φ₁ :=
        Filter.eventually_of_mem (hW_body_s_open.mem_nhds hzb) fun _ hy => hΦg_eq_body hy
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ₁ z))).fderiv_eq]
      exact hΦ₁_bij z hzb.1
    · obtain ⟨o, hzo⟩ := mem_iUnion.mp hzo
      have hev : Φ_g =ᶠ[𝓝 z] Φ_c o :=
        Filter.eventually_of_mem ((hWo_s_open o).mem_nhds hzo) fun _ hy => hΦg_eq_o o hy
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ_c o z))).fderiv_eq]
      exact hΦc_bij o z (hWo_s_sub o hzo)
  have hΦg_inj : InjOn Φ_g T.support := by
    intro x hx y hy hEq
    rw [hT_supp_eq] at hx hy
    rcases hx with hxb | hxo <;> rcases hy with hyb | hyo
    · rw [hΦg_eq_body (hr₁_sub_Wbs hxb), hΦg_eq_body (hr₁_sub_Wbs hyb)] at hEq
      exact hΦ₁_inj hxb hyb hEq
    · obtain ⟨o, hyo⟩ := mem_iUnion.mp hyo
      rw [hΦg_eq_body (hr₁_sub_Wbs hxb), hΦg_eq_o o (hkid_sub_Wos o ((kid o).nostrict hyo))] at hEq
      exact (disjoint_left.mp (hDisj_root o) (mem_image_of_mem _ hyo) (hEq ▸ mem_image_of_mem _ hxb)).elim
    · obtain ⟨o, hxo⟩ := mem_iUnion.mp hxo
      rw [hΦg_eq_o o (hkid_sub_Wos o ((kid o).nostrict hxo)), hΦg_eq_body (hr₁_sub_Wbs hyb)] at hEq
      exact (disjoint_left.mp (hDisj_root o) (mem_image_of_mem _ hxo) (hEq.symm ▸ mem_image_of_mem _ hyb)).elim
    · obtain ⟨o₁, hxo₁⟩ := mem_iUnion.mp hxo
      obtain ⟨o₂, hyo₂⟩ := mem_iUnion.mp hyo
      rw [hΦg_eq_o o₁ (hkid_sub_Wos o₁ ((kid o₁).nostrict hxo₁)),
          hΦg_eq_o o₂ (hkid_sub_Wos o₂ ((kid o₂).nostrict hyo₂))] at hEq
      by_cases hoeq : o₁ = o₂
      · subst hoeq; exact hΦc_inj o₁ ((kid o₁).nostrict hxo₁) ((kid o₁).nostrict hyo₂) hEq
      · exact (disjoint_left.mp (hDisj_pw hoeq) (mem_image_of_mem _ hxo₁) (hEq ▸ mem_image_of_mem _ hyo₂)).elim
  have hΦg_U : Φ_g '' W_g ⊆ U_body := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hxb | hxo
    · rw [hΦg_eq_body hxb]; exact hΦ₁_U (mem_image_of_mem _ hxb.1)
    · obtain ⟨o, hxo⟩ := mem_iUnion.mp hxo
      rw [hΦg_eq_o o hxo]; exact hΦc_U o (mem_image_of_mem _ (hWo_s_sub o hxo))
  have hImg_supp : Φ_g '' T.support = Φ₁ '' r₁.support ∪ ⋃ o, Φ_c o '' (kid o).interiorSupport := by
    rw [hT_supp_eq, image_union, image_iUnion]
    congr 1
    · exact image_congr fun x hx => hΦg_eq_body (hr₁_sub_Wbs hx)
    · exact iUnion_congr fun o => image_congr fun x hx => hΦg_eq_o o (hkid_sub_Wos o ((kid o).nostrict hx))
  have hImg_int : Φ_g '' T.interiorSupport = Φ₁ '' r₁.interiorSupport ∪ ⋃ o, Φ_c o '' (kid o).interiorSupport := by
    rw [hT_int_eq, image_union, image_iUnion]
    congr 1
    · exact image_congr fun x hx => hΦg_eq_body (hr₁_sub_Wbs (r₁.nostrict hx))
    · exact iUnion_congr fun o => image_congr fun x hx => hΦg_eq_o o (hkid_sub_Wos o ((kid o).nostrict hx))
  exact ⟨W_g, Φ_g, hWg_open, hT_sub_Wg, hΦg_cd, hΦg_bij, hΦg_inj, hΦg_U,
    Filter.eventually_of_mem (hW_body_s_open.mem_nhdsSet.mpr hr₁_sub_Wbs) (fun _ hx => hΦg_eq_body hx),
    fun o => Filter.eventually_of_mem ((hWo_s_open o).mem_nhdsSet.mpr (hkid_sub_Wos o)) (fun _ hx => hΦg_eq_o o hx),
    hImg_supp, hImg_int⟩

/-- Leaf data bundle attached to one terminal `t : T.Terminal` of an `(n + 1)`-level body chart. -/
structure GropeLeafAtlasBundle {K : Set M} {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 1)) (T : Tower) (Φ : complexTwoSpace → M)
    (e : T.Terminal ≃ GropeLeafCapIndex G) (t : T.Terminal) where
  b_leaf : FramedDiskBoundary M K
  S_leaf : SmoothModelSurfaceStage4D b_leaf
  j_leaf : Fin S_leaf.toThickened.genus
  f_leaf : TorusFactor
  s_im : Bool
  E_leaf : IntrinsicStageAtlas_ST S_leaf (1 / 8) (by norm_num) (by norm_num) s_im
  S_sub_body : S_leaf.toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier G
  bdy_eq : gropeLeafBoundary G (e t) =
    match f_leaf with
    | .first => S_leaf.toThickened.basisA j_leaf
    | .second => S_leaf.toThickened.basisB j_leaf
  sector_eq : ∀ closed : Bool,
    gropeLeafSector G (e t) closed = swarmTerminalSector S_leaf j_leaf f_leaf closed
  outlet_germ :
    let C := oaiHandleSites_scaled_A9 S_leaf.toThickened.genus S_leaf.genus_pos (1 / 8) (by norm_num) (by norm_num)
    let p := oaiHandleSite_scaled_A9 S_leaf.toThickened.genus S_leaf.genus_pos (1 / 8) (by norm_num) j_leaf
    (Φ ∘ (T.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle] (E_leaf.Ψ ∘ C.outletChart p f_leaf 1)

/-- Recursive output package of `p1bStep2_realize_gropeTower_of_rootAtlas`. -/
structure GropeInductiveRealization {K : Set M} {n : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (n + 1)) (T : Tower) (U_body : Set M)
    {s_im : Bool} (E : IntrinsicStageAtlas_ST G.stage (1 / 8) (by norm_num) (by norm_num) s_im) where
  W : Set complexTwoSpace
  Φ : complexTwoSpace → M
  openW : IsOpen W
  supp_sub : T.support ⊆ W
  smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W
  regular : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  inj_supp : InjOn Φ T.support
  img_U : Φ '' W ⊆ U_body
  att_germ :
    let C := oaiHandleSites_scaled_A9 G.stage.toThickened.genus G.stage.genus_pos (1 / 8) (by norm_num) (by norm_num)
    (Φ ∘ T.attachingBoundary.chart) =ᶠ[𝓝ˢ attachingCircle] (E.Ψ ∘ C.thickenedBase)
  supp_img_sub :
    let C := oaiHandleSites_scaled_A9 G.stage.toThickened.genus G.stage.genus_pos (1 / 8) (by norm_num) (by norm_num)
    Φ '' T.support ⊆ E.Ψ '' C.zeroSection ∪ SmoothModelGrope4D.bodyCarrier G
  int_img_sub :
    let C := oaiHandleSites_scaled_A9 G.stage.toThickened.genus G.stage.genus_pos (1 / 8) (by norm_num) (by norm_num)
    Φ '' T.interiorSupport ⊆ E.Ψ '' (C.interior ×ˢ ({(0 : ℂ)} : Set ℂ)) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j)) ∪
      (⋃ j, G.stage.torusMap j '' modelPuncturedTorus4D)
  sector_disj : ∀ i : GropeLeafCapIndex G, Disjoint (gropeLeafSector G i false) (Φ '' T.support)
  leafEquiv : T.Terminal ≃ GropeLeafCapIndex G
  leafAtlas : ∀ t : T.Terminal, GropeLeafAtlasBundle G T Φ leafEquiv t
  root_surface_img : ∀ (r₁ : TowerStage .uncapped) (kid : r₁.Outlet → Tower),
    T = Tower.attach r₁ kid →
    Φ '' r₁.surface.image = E.Ψ '' (oaiHandleSites_scaled_A9 G.stage.toThickened.genus G.stage.genus_pos
      (1 / 8) (by norm_num) (by norm_num)).zeroSection
  root_child_sub : ∀ {m : ℕ} (_ : n = m + 1) (r₁ : TowerStage .uncapped) (kid : r₁.Outlet → Tower),
    T = Tower.attach r₁ kid →
    ∀ o : r₁.Outlet,
      ∃ j : Fin G.stage.toThickened.genus,
        Φ '' (kid o).support ⊆
          (match o.1.2 with
            | .first => SmoothModelGrope4D.bodyCarrier (G.childA j)
            | .second => SmoothModelGrope4D.bodyCarrier (G.childB j)) ∪
          G.stage.torusMap j '' modelPuncturedTorus4D

/-- Complete `(n + 1)`-level `.uncapped` body-stage chart of `G : SmoothModelGrope4D b (n + 1)`
in ONE smooth open chart `Φ : W ↪ M`, generalizing `BodyStagesChart_ST` to arbitrary height `n + 1 ≥ 1`. -/
structure BodyStagesChartD_ST {K : Set M} {b : FramedDiskBoundary M K} {n : ℕ}
    (G : SmoothModelGrope4D b (n + 1)) (U_body : Set M) where
  tower : Tower
  admissible : tower.Admissible
  hasLevels : tower.HasLevels (List.replicate (n + 1) .uncapped)
  allUncappedNonempty : AllUncappedNonempty tower
  attaching_germ : SameBoundaryGerm tower.attachingBoundary.chart id
  W : Set complexTwoSpace
  V : Set M
  openW : IsOpen W
  openV : IsOpen V
  Φ : complexTwoSpace → M
  Φ_inv : M → complexTwoSpace
  chart : V ≃ₜ W
  Φ_eq_chart_symm : ∀ z : W, Φ z.1 = (chart.symm z).1
  Φ_inv_eq_chart : ∀ y : V, Φ_inv y.1 = (chart y).1
  Φ_smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W
  Φ_inv_smooth : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv V
  Φ_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  V_sub_U : V ⊆ U_body
  support_sub_W : tower.support ⊆ W
  body_image_sub : Φ '' tower.support ⊆ SmoothModelGrope4D.bodyCarrier G
  R_col : ℝ
  R_col_gt_one : 1 < R_col
  collar_sub_W : closedAnnularCollarSet_A8 R_col ⊆ W
  collar_disj_bodyInt : Disjoint (annularCollarSet_A8 R_col) tower.interiorSupport
  R_in : ℝ
  R_in_pos : 0 < R_in
  R_in_lt_quarter : R_in < 1 / 4
  t₀_in : ℝ
  t₀_in_lt : t₀_in < 1
  incoming_collar_eq : ∀ (u v : Euc2), t₀_in ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    let z : complexTwoSpace := (oaiEuc2Iso u, R_in • oaiEuc2Iso v)
    z ∈ W ∧ tower.attachingBoundary.chart z = z ∧
      Φ z = G.stage.baseMap (euc2ProdToEuc4 (u, (2 * R_in) • v))
  outletDisk : tower.Terminal → ambientSelfMap
  outletDisk_diffeo : ∀ t, DiffeoOn (outletDisk t) (zeroSlice closedUnitDisk)
  outletDisk_germ : ∀ t, SameBoundaryGerm (outletDisk t) (tower.terminalBoundary t).chart
  outletDisk_disj_body : ∀ t, Disjoint (outletDisk t '' zeroSlice (ball (0 : ℂ) 1)) tower.support
  outletDisk_disj_collar : ∀ t, Disjoint (outletDisk t '' zeroSlice (ball (0 : ℂ) 1)) (annularCollarSet_A8 R_col)
  outletDisk_pw_disjoint : Pairwise fun t₁ t₂ =>
    Disjoint (outletDisk t₁ '' zeroSlice (ball (0 : ℂ) 1)) (outletDisk t₂ '' zeroSlice (ball (0 : ℂ) 1))
  leafEquiv : tower.Terminal ≃ GropeLeafCapIndex G
  leafAtlas : ∀ t : tower.Terminal, GropeLeafAtlasBundle G tower Φ leafEquiv t
  sector_disj : ∀ i : GropeLeafCapIndex G, Disjoint (gropeLeafSector G i false) (Φ '' tower.support)
  root_surface_trichotomy : ∀ (r₁ : TowerStage .uncapped) (kid : r₁.Outlet → Tower),
    tower = Tower.attach r₁ kid →
    ∀ y ∈ Φ '' r₁.surface.image,
      (∃ u : Euc2, ‖u‖ ≤ 1 ∧
        (∀ j : Fin G.stage.toThickened.genus,
          punctureRadius G.stage.toThickened.genus ≤ ‖u - punctureCenter G.stage.toThickened.genus j‖) ∧
        y = G.stage.baseMap (euc2ProdToEuc4 (u, 0))) ∨
      (∃ (j : Fin G.stage.toThickened.genus) (u v : Euc2),
        ‖u‖ ≤ 1 ∧ (∀ l : Fin G.stage.toThickened.genus,
          punctureRadius G.stage.toThickened.genus ≤ ‖u - punctureCenter G.stage.toThickened.genus l‖) ∧
        ‖u - punctureCenter G.stage.toThickened.genus j‖ ≤ (15 / 8 : ℝ) * punctureRadius G.stage.toThickened.genus ∧
        ‖v‖ ≤ 1 ∧ y = G.stage.baseMap (euc2ProdToEuc4 (u, v))) ∨
      (∃ j : Fin G.stage.toThickened.genus, y ∈ G.stage.torusMap j '' modelPuncturedTorus4D)
  root_surface_contains_far_base : ∀ (r₁ : TowerStage .uncapped) (kid : r₁.Outlet → Tower),
    tower = Tower.attach r₁ kid →
    ∀ u : Euc2, ‖u‖ ≤ 1 →
      (∀ j : Fin G.stage.toThickened.genus,
        (15 / 8 : ℝ) * punctureRadius G.stage.toThickened.genus < ‖u - punctureCenter G.stage.toThickened.genus j‖) →
      G.stage.baseMap (euc2ProdToEuc4 (u, 0)) ∈ Φ '' r₁.surface.image
  root_child_sub : ∀ {m : ℕ} (_ : n = m + 1) (r₁ : TowerStage .uncapped) (kid : r₁.Outlet → Tower),
    tower = Tower.attach r₁ kid →
    ∀ o : r₁.Outlet,
      ∃ j : Fin G.stage.toThickened.genus,
        Φ '' (kid o).support ⊆
          (match o.1.2 with
            | .first => SmoothModelGrope4D.bodyCarrier (G.childA j)
            | .second => SmoothModelGrope4D.bodyCarrier (G.childB j)) ∪
          G.stage.torusMap j '' modelPuncturedTorus4D

lemma BodyStagesChartD_ST.injOn_Φ {K : Set M} {b : FramedDiskBoundary M K} {n : ℕ}
    {G : SmoothModelGrope4D b (n + 1)} {U_body : Set M} (B : BodyStagesChartD_ST G U_body) :
    InjOn B.Φ B.W := fun x hx y hy hEq => by
  have h := B.chart.symm.injective (Subtype.ext ((B.Φ_eq_chart_symm ⟨x, hx⟩).symm.trans
    (hEq.trans (B.Φ_eq_chart_symm ⟨y, hy⟩))))
  exact congrArg Subtype.val h

lemma BodyStagesChartD_ST.Φ_mapsTo_V {K : Set M} {b : FramedDiskBoundary M K} {n : ℕ}
    {G : SmoothModelGrope4D b (n + 1)} {U_body : Set M} (B : BodyStagesChartD_ST G U_body) :
    MapsTo B.Φ B.W B.V := fun z hz => by
  rw [B.Φ_eq_chart_symm ⟨z, hz⟩]; exact (B.chart.symm ⟨z, hz⟩).2

end StageGluing

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.allUncappedNonempty_of_matchesTree
#print axioms Poincare4DModern.Core.p1bStep2_glue_stage_children
