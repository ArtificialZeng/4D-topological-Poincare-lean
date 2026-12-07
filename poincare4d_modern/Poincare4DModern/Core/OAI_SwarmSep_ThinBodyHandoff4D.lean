import Poincare4DModern.Core.OAI_SwarmSep_ThinBodyModel4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Interface4D
import Poincare4DModern.Core.OAI_SwarmSep_FactoryClearance4D
import Poincare4DModern.Core.OAI_SwarmSep_ProperAssembly4D
import Poincare4DModern.Core.OAI_SwarmSep_BendBalance4D
import Poincare4DModern.Core.OAIV3LocalCoreCapSeparation4D

/-!
# Body-Thinning Handoff & Obstruction Neutralization (`OAI_SwarmSep_ThinBodyHandoff4D`)

Lifts radial normal-fiber thinning from single stages (`OAI_SwarmSep_ThinBodyModel4D`) to:
1. Full height-2 smooth gropes `SmoothModelHeight2Grope4D.exists_thinBody`, preserving the
   attaching boundary `b`, `stage1.coreSurface`, and `stage1.baseMap` on any compact
   puncture-free `K_keep ⊆ ClosedD2`, while exposing clean exterior normal shells on both
   `stage1` and `stage2` tori.
2. Full V3 handoffs `P1BGeometricHandoffV3.exists_thinBodyHandoff`, lifting any
   `(G_W, Q, Cgen, hFactory)` to a thinned family `(G_W_thin, Q_thin)` satisfying every
   hypothesis of `hP1B_v3` / `P1BSeparatedGeometricTowerAssemblyV3_v2`, AND proving:
   - `thinBody_origCapFrame_subset_surgeryOpen`: every original prepared top cap
     `((Cgen k).cap i)` — including its ENTIRE attaching boundary `‖u‖ = 1, ‖v‖ ≤ 1` —
     lies strictly inside `sepSurgeryOpen Q_thin k` (neutralizing `NormalExit4D` on the
     original boundaries);
   - `thinBody_factorySeam_subset_surgeryOpen`: every transverse-copy factory meridional
     boundary `b_par i` and open cap carrier lies strictly inside `sepSurgeryOpen Q_thin k`
     (neutralizing `FactoryClearance4D`'s `sepHeight2_factoryGuide_boundary_in_body` and
     `sepHeight2_no_retained_factorySeam`).
3. Exact reduction `hP1B_v3_of_thinBody_v2`: producing `V3BalancedCoreCaps_v2 Q_thin N_sep`
   on the thinned handoff `Q_thin` + unchanged `P1BSeparatedGeometricTowerAssemblyV3_v2`
   implies the exact unchanged frozen `Poincare4DModern.Core.hP1B_v3`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — Locally Finite Metric Separation Helper -/

section LocallyFiniteSeparation

/-- Separate a locally finite family of pairwise disjoint compact sets `K : ι → Set M`
inside open ambient sets `U : ι → Set M` (with `K i \ S i ⊆ U i` for a closed/arbitrary
collar `S i`) into pairwise disjoint open neighborhoods `W i ⊆ U i`. -/
lemma exists_pairwise_disjoint_open_nhds_of_locallyFinite
    {M : Type} [MetricSpace M] {ι : Type}
    (K : ι → Set M) (U : ι → Set M)
    (hK_cpt : ∀ i, IsCompact (K i))
    (hK_lf : LocallyFinite K)
    (hK_pw : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hU_open : ∀ i, IsOpen (U i)) :
    ∃ W : ι → Set M,
      (∀ i, IsOpen (W i)) ∧
      (∀ i, W i ⊆ U i) ∧
      (∀ i, K i ∩ U i ⊆ W i) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (K j)) ∧
      Pairwise (fun i j => Disjoint (W i) (W j)) := by
  classical
  let K_rest (i : ι) : Set M := ⋃ j : {j : ι // j ≠ i}, K j.1
  have hKrest_cl (i : ι) : IsClosed (K_rest i) :=
    (hK_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hK_cpt j.1).isClosed
  let W (i : ι) : Set M :=
    if (K i).Nonempty then
      if (K_rest i).Nonempty then
        U i ∩ {x : M | Metric.infDist x (K i) < Metric.infDist x (K_rest i)}
      else U i
    else ∅
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [W]; split_ifs
    · exact (hU_open i).inter (isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _))
    · exact hU_open i
    · exact isOpen_empty
  · intro i; dsimp only [W]; split_ifs
    · exact inter_subset_left
    · exact Subset.rfl
    · exact empty_subset _
  · intro i x ⟨hxK, hxU⟩
    have hne_i : (K i).Nonempty := ⟨x, hxK⟩
    dsimp only [W]; rw [ite_eq_left hne_i]; split_ifs with hne_r
    · refine ⟨hxU, ?_⟩
      change Metric.infDist x (K i) < Metric.infDist x (K_rest i)
      rw [Metric.infDist_zero_of_mem hxK]
      refine ((hKrest_cl i).notMem_iff_infDist_pos hne_r).mp ?_
      intro hmem
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hmem
      exact Set.disjoint_left.mp (hK_pw j.2) hxj hxK
    · exact hxU
  · intro i j hij
    rw [Set.disjoint_left]; intro x hxi hxj
    have hne_r : (K_rest i).Nonempty := ⟨x, mem_iUnion.mpr ⟨⟨j, hij.symm⟩, hxj⟩⟩
    dsimp only [W] at hxi
    by_cases hKi : (K i).Nonempty
    · rw [ite_eq_left hKi, ite_eq_left hne_r] at hxi
      have hlt : Metric.infDist x (K i) < Metric.infDist x (K_rest i) := hxi.2
      have h0 : Metric.infDist x (K_rest i) = 0 :=
        Metric.infDist_zero_of_mem (mem_iUnion.mpr ⟨⟨j, hij.symm⟩, hxj⟩)
      linarith [Metric.infDist_nonneg (x := x) (s := K i)]
    · rw [ite_eq_right hKi] at hxi; exact hxi
  · intro i j hij
    rw [Set.disjoint_left]; intro x hxi hxj
    dsimp only [W] at hxi hxj
    split_ifs at hxi with hKi hRi <;> split_ifs at hxj with hKj hRj
    · have h1 : Metric.infDist x (K_rest i) ≤ Metric.infDist x (K j) :=
        Metric.infDist_le_infDist_of_subset (subset_iUnion (fun l : {l : ι // l ≠ i} => K l.1) ⟨j, hij.symm⟩) hKj
      have h2 : Metric.infDist x (K_rest j) ≤ Metric.infDist x (K i) :=
        Metric.infDist_le_infDist_of_subset (subset_iUnion (fun l : {l : ι // l ≠ j} => K l.1) ⟨i, hij⟩) hKi
      have hi : Metric.infDist x (K i) < Metric.infDist x (K_rest i) := hxi.2
      have hj : Metric.infDist x (K j) < Metric.infDist x (K_rest j) := hxj.2
      linarith
    · exact hRj (hKi.mono (subset_iUnion (fun l : {l : ι // l ≠ j} => K l.1) ⟨i, hij⟩))
    · exact hxj
    · exact hRi (hKj.mono (subset_iUnion (fun l : {l : ι // l ≠ i} => K l.1) ⟨j, hij.symm⟩))
    · exact hRi (hKj.mono (subset_iUnion (fun l : {l : ι // l ≠ i} => K l.1) ⟨j, hij.symm⟩))
    · exact hxj
    · exact hxi
    · exact hxi
    · exact hxi

end LocallyFiniteSeparation

/-! ## Part 2 — Radial Body Thinning for `SmoothModelHeight2Grope4D` -/

section Height2ThinBody

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma isCompact_modelPuncturedTorus4D_hb : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcl : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
    unfold torusThickMap
    have hθ : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.1.1 : Euc2)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have hφ : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.1.2 : Euc2)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hv0 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hv1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul hv0)).smul hθ).prodMk
        ((continuous_const.add (continuous_const.mul hv1)).smul hφ))
  exact (hcl.isCompact.prod isCompact_univ).image hcont

private lemma isCompact_capsCarrier_hb {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) : IsCompact G.toEmbeddedCappedGrope4D.capsCarrier := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (isCompact_iUnion fun j =>
    (isCompact_iUnion fun l => isCompact_range (G.capAA j l).framing.continuous).union
      (isCompact_iUnion fun l => isCompact_range (G.capAB j l).framing.continuous)).union
    (isCompact_iUnion fun j =>
      (isCompact_iUnion fun l => isCompact_range (G.capBA j l).framing.continuous).union
        (isCompact_iUnion fun l => isCompact_range (G.capBB j l).framing.continuous))

private lemma torusMap_thinCollar_compact {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (side : Bool) :
    IsCompact (S.torusMap j '' (thinCollarModel4D ρ side '' thinCollarBand)) := by
  have h1 : IsCompact (thinCollarModel4D ρ side '' thinCollarBand) :=
    isCompact_thinCollarBand.image_of_continuousOn
      ((thinCollarModel4D_contDiffOn ρ side).continuousOn.mono fun z hz =>
        thinCollarDom_of_band hρ0 hρ1 hz.1 hz.2.1 hz.2.2)
  exact h1.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact S.torus_subset_dom j (thinCollarModel4D_mem_torus hρ0 hρ1 side hz.1 hz.2.1 hz.2.2)))

private lemma torusMap_thinCollar_subset_thickening {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (side : Bool) :
    S.torusMap j '' (thinCollarModel4D ρ side '' thinCollarBand) ⊆ S.toThickened.thickening := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [S.thickening_eq]
  exact Or.inr (mem_iUnion.mpr ⟨j, thinCollarModel4D ρ side z,
    thinCollarModel4D_mem_torus hρ0 hρ1 side hz.1 hz.2.1 hz.2.2, rfl⟩)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma framedDiskBoundary_ext_map {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : ∀ p, b₁.map p = b₂.map p) : b₁ = b₂ := by
  cases b₁; cases b₂
  simp only [FramedDiskBoundary.mk.injEq]
  exact funext h

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma range_subDisc_subset_hb {K : Set M} (b : FramedDiskBoundary M K)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    range (b.subDisc hα hρ0 hρ).map ⊆ range b.map :=
  Set.range_comp_subset_range (subDiscAttachingCoord hα hρ0 hρ) b.map

private lemma cast_cinfDisc_props {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (hb : b₁ = b₂)
    (C : CInfFramedDisc b₂) :
    let C' : CInfFramedDisc b₁ := hb ▸ C
    (C'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
    (range C'.framing = range C.framing) ∧
    ((∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C.extMap (handleToEuc4 p)) ∘ C.extMap) (handleToEuc4 p))) →
     (∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C'.extMap (handleToEuc4 p)) ∘ C'.extMap) (handleToEuc4 p)))) ∧
    ((∀ x y : ClosedD2, x ≠ y → C.core x = C.core y → (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2) →
     (∀ x y : ClosedD2, x ≠ y → C'.core x = C'.core y → (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2)) ∧
    ({p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.core p.1 = C.core p.2}.Finite →
     {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.core p.1 = C'.core p.2}.Finite) := by
  subst hb
  exact ⟨rfl, rfl, id, id, id⟩

private lemma punctureCenter_cast {g₁ g₂ : ℕ} (h : g₁ = g₂) (j : Fin g₁) :
    punctureCenter g₁ j = punctureCenter g₂ (Fin.cast h j) := by
  subst h; rfl

set_option maxHeartbeats 1600000 in
/-- **Height-2 Smooth Grope Body-Thinning Theorem (`SmoothModelHeight2Grope4D.exists_thinBody`)**:
Given ANY `G : SmoothModelHeight2Grope4D b`, radii `ρ₁ ∈ (0, 5/8)` and `ρ₂ ∈ (0, 1)`,
any compact puncture-free `K_keep ⊆ ClosedD2`, open ambient room `U_amb` containing
`G.carrier \ range b.map` (with `Disjoint U_amb K`), and any closed obstacle `Z_excl`
disjoint from `G.stage1.basis{A,B}` and `G.stage2.basis{A,B}` (and `U_body` open with
`G.bodyCarrier \ range b.map ⊆ U_body`):
constructs a radially thinned `G_thin : SmoothModelHeight2Grope4D b` such that:
1. `G_thin.stage1` has the exact same `genus`, `coreSurface`, and `baseMap` on `K_keep`
   (in fact `lam₁ = 1` on `BoundaryS1 ∪ K_keep`), and same `stage2` genera;
2. `G_thin.bodyCarrier ⊆ G.bodyCarrier ∪ U_body` and `G_thin.bodyCarrier \ range b.map ⊆ U_body`,
   `G_thin.capsCarrier ⊆ G.capsCarrier ∪ G.bodyCarrier ∪ U_body`,
   `G_thin.carrier \ range b.map ⊆ U_amb`;
3. `Disjoint G_thin.bodyCarrier (Z_excl \ G.bodyCarrier)` — in fact every seam smoothing
   neighborhood `V1` avoids `Z_excl` and `G.capsCarrier`, and every `V2` avoids `Z_excl`;
4. **Exposed Stage-2 Shell**: EVERY original top cap boundary `range (height2CapBoundary G i).map`
   is 100% DISJOINT from `G_thin.bodyCarrier`;
5. **Exposed Stage-1 Shell**: EVERY root torus linking-annulus shell
   `G.stage1.torusMap j '' modelLinkAnnShell4D` (hence every factory `linkAnnMeridBdry`)
   is 100% DISJOINT from `G_thin.bodyCarrier`! -/
theorem SmoothModelHeight2Grope4D.exists_thinBody
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b)
    {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁_lt : ρ₁ < 5 / 8)
    (hρ₂0 : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1)
    (K_keep : Set Euc2) (hK_cpt : IsCompact K_keep) (_hK_sub : K_keep ⊆ ClosedD2)
    (hK_avoid : ∀ j : Fin G.stage1.toThickened.genus, ∀ u ∈ K_keep,
      punctureRadius G.stage1.toThickened.genus < ‖u - punctureCenter G.stage1.toThickened.genus j‖)
    (U_amb : Set M) (_hUamb_open : IsOpen U_amb) (hUamb_K : Disjoint U_amb K)
    (hG_Uamb : G.toEmbeddedCappedGrope4D.carrier \ range b.map ⊆ U_amb)
    (U_body : Set M) (hUbody_open : IsOpen U_body) (hUbody_sub : U_body ⊆ U_amb)
    (hBody_Ubody : G.toEmbeddedCappedGrope4D.bodyCarrier \ range b.map ⊆ U_body)
    (Z_s1 : Set M) (hZs1_cl : IsClosed Z_s1)
    (hZs1_disj : ∀ j : Fin G.stage1.toThickened.genus,
      Disjoint (range (G.stage1.toThickened.basisA j).map) Z_s1 ∧
      Disjoint (range (G.stage1.toThickened.basisB j).map) Z_s1)
    (Z_s2 : Set M) (hZs2_cl : IsClosed Z_s2) (hZs2_sub : Z_s2 ⊆ Z_s1)
    (hZs2_disj : ∀ i : Height2CapIndex G,
      Disjoint (range (height2CapBoundary G i).map) Z_s2) :
    ∃ (G_thin : SmoothModelHeight2Grope4D b)
      (lam₁ : Euc2 → ℝ) (hlam₁_cd : ContDiff ℝ ∞ lam₁)
      (hlam₁_lo : ∀ u, ρ₁ ≤ lam₁ u) (hlam₁_hi : ∀ u, lam₁ u ≤ 1)
      (hlam₁_bdy : ∀ u ∈ BoundaryS1, lam₁ u = 1)
      (hlam₁_seam : ∀ j : Fin G.stage1.toThickened.genus, ∀ u : Euc2,
        ‖u - punctureCenter G.stage1.toThickened.genus j‖ = punctureRadius G.stage1.toThickened.genus →
          lam₁ u = ρ₁),
      (∀ u ∈ K_keep, lam₁ u = 1) ∧
      G_thin.stage1 = G.stage1.thinNormal ρ₁ hρ₁0 (by linarith) lam₁ hlam₁_cd hlam₁_lo hlam₁_hi
        hlam₁_bdy hlam₁_seam ∧
      (G_thin.toEmbeddedCappedGrope4D.bodyCarrier ⊆
        G.toEmbeddedCappedGrope4D.bodyCarrier ∪ (U_body \ (Z_s1 ∪ G.toEmbeddedCappedGrope4D.capsCarrier))) ∧
      (G_thin.toEmbeddedCappedGrope4D.capsCarrier ⊆
        G.toEmbeddedCappedGrope4D.capsCarrier ∪
          ((⋃ j : Fin G.stage1.toThickened.genus, (G.stage2A j).toThickened.thickening) ∪
            (⋃ j : Fin G.stage1.toThickened.genus, (G.stage2B j).toThickened.thickening) ∪
            (⋃ j : Fin G.stage1.toThickened.genus, G.stage1.torusMap j '' modelPuncturedTorus4D)) ∪
          (U_body \ Z_s2)) ∧
      (G_thin.toEmbeddedCappedGrope4D.carrier \ range b.map ⊆ U_amb) ∧
      (∀ i : Height2CapIndex G,
        Disjoint (range (height2CapBoundary G i).map) G_thin.toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ j : Fin G.stage1.toThickened.genus,
        Disjoint (G.stage1.torusMap j '' modelLinkAnnShell4D) G_thin.toEmbeddedCappedGrope4D.bodyCarrier) := by
  classical
  have hρ₁1 : ρ₁ < 1 := by linarith
  let g₁ := G.stage1.toThickened.genus
  have hg₁ : 1 ≤ g₁ := G.stage1.genus_pos
  -- Step 1: Thin `stage1` by `ρ₁`, keeping `BoundaryS1 ∪ K_keep` identically fixed:
  obtain ⟨lam₁, hlam₁_cd, hlam₁_rng, hlam₁_kb, hlam₁_seam⟩ :=
    exists_punctureThinScalar hg₁ hρ₁0 hρ₁1.le K_keep hK_cpt hK_avoid
  have hlam₁_lo : ∀ u, ρ₁ ≤ lam₁ u := fun u => (hlam₁_rng u).1
  have hlam₁_hi : ∀ u, lam₁ u ≤ 1 := fun u => (hlam₁_rng u).2
  have hlam₁_bdy : ∀ u ∈ BoundaryS1, lam₁ u = 1 := fun u hu => hlam₁_kb u (Or.inr hu)
  have hlam₁_keep : ∀ u ∈ K_keep, lam₁ u = 1 := fun u hu => hlam₁_kb u (Or.inl hu)
  let S1_thin := G.stage1.thinNormal ρ₁ hρ₁0 hρ₁1.le lam₁ hlam₁_cd hlam₁_lo hlam₁_hi hlam₁_bdy hlam₁_seam
  -- Step 2: Choose pairwise-disjoint open seam neighborhoods `V1` for all `stage1.basis{A,B}`:
  let Idx1 := Fin g₁ ⊕ Fin g₁
  have hS1_basis_disj_b : ∀ x : Idx1,
      Disjoint (Sum.elim (fun j => range (G.stage1.toThickened.basisA j).map)
        (fun j => range (G.stage1.toThickened.basisB j).map) x) (range b.map) := by
    intro x
    cases x with
    | inl j =>
      exact (torusMap_disjoint_bdy G.stage1 j).mono_left
        ((G.stage1.basisA_subset_bdry j).trans sdiff_subset)
    | inr j =>
      exact (torusMap_disjoint_bdy G.stage1 j).mono_left
        ((G.stage1.basisB_subset_bdry j).trans sdiff_subset)
  let K_shell1 : Set M := ⋃ l : Fin g₁, G.stage1.torusMap l '' modelLinkAnnShell4D
  have hKshell1_cl : IsClosed K_shell1 :=
    isClosed_iUnion_of_finite fun l => (isCompact_modelLinkAnnShell4D.image_of_continuousOn
      ((G.stage1.contMDiffOn_torusMap l).continuousOn.mono (fun _ hw =>
        G.stage1.torus_subset_dom l hw.1))).isClosed
  have hCaps_cl : IsClosed G.toEmbeddedCappedGrope4D.capsCarrier := (isCompact_capsCarrier_hb G).isClosed
  have hAttCpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.mp
      ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let b1_range (x : Idx1) : Set M :=
    Sum.elim (fun j => range (G.stage1.toThickened.basisA j).map)
      (fun j => range (G.stage1.toThickened.basisB j).map) x
  let stage2_orig (x : Idx1) : Set M :=
    Sum.elim (fun j => (G.stage2A j).toThickened.thickening)
      (fun j => (G.stage2B j).toThickened.thickening) x
  let collar1_img (x : Idx1) : Set M :=
    Sum.elim (fun j => G.stage1.torusMap j '' (thinCollarModel4D ρ₁ false '' thinCollarBand))
      (fun j => G.stage1.torusMap j '' (thinCollarModel4D ρ₁ true '' thinCollarBand)) x
  let K1 (x : Idx1) : Set M := b1_range x
  have hK1_cpt (x : Idx1) : IsCompact (K1 x) := by
    cases x with
    | inl j => exact isCompact_range (G.stage1.toThickened.basisA j).isEmbedding.continuous
    | inr j => exact isCompact_range (G.stage1.toThickened.basisB j).isEmbedding.continuous
  have hK1_pw : Pairwise (fun x y : Idx1 => Disjoint (K1 x) (K1 y)) :=
    G.stage1.toThickened.basis_pairwiseDisjoint
  have hK1_sub_Ubody (x : Idx1) : K1 x ⊆ U_body := by
    refine subset_trans ?_ hBody_Ubody
    intro p hp
    refine ⟨?_, fun hb => Set.disjoint_left.mp (hS1_basis_disj_b x) hp hb⟩
    cases x with
    | inl j => exact Or.inl (Or.inl (G.stage1.toThickened.basisA_subset j hp))
    | inr j => exact Or.inl (Or.inl (G.stage1.toThickened.basisB_subset j hp))
  let U1_base : Set M := U_body \ (Z_s1 ∪ G.toEmbeddedCappedGrope4D.capsCarrier ∪ K_shell1)
  have hU1base_open : IsOpen U1_base :=
    hUbody_open.sdiff ((hZs1_cl.union hCaps_cl).union hKshell1_cl)
  have hK1_sub_U1base (x : Idx1) : K1 x ⊆ U1_base := by
    intro p hp
    refine ⟨hK1_sub_Ubody x hp, ?_⟩
    rintro ((hZ | hCap) | hSh)
    · cases x with
      | inl j => exact Set.disjoint_left.mp (hZs1_disj j).1 hp hZ
      | inr j => exact Set.disjoint_left.mp (hZs1_disj j).2 hp hZ
    · have hp_s1 : p ∈ G.stage1.toThickened.thickening := by
        cases x with
        | inl j => exact G.stage1.toThickened.basisA_subset j hp
        | inr j => exact G.stage1.toThickened.basisB_subset j hp
      -- Every cap point is either in open interior (disjoint from body) or in cap boundary (disjoint from stage1):
      have hcap_disj_s1 : Disjoint G.toEmbeddedCappedGrope4D.capsCarrier G.stage1.toThickened.thickening := by
        rw [Set.disjoint_left]
        intro q hq hq1
        have hq_any : ∃ i : Height2CapIndex G, q ∈ range (height2CapDisc G i).framing := by
          rcases hq with hA | hB
          · obtain ⟨j, hj⟩ := mem_iUnion.mp hA
            rcases hj with hAA | hAB
            · obtain ⟨l, hl⟩ := mem_iUnion.mp hAA; exact ⟨⟨.inl j, .inl l⟩, hl⟩
            · obtain ⟨l, hl⟩ := mem_iUnion.mp hAB; exact ⟨⟨.inl j, .inr l⟩, hl⟩
          · obtain ⟨j, hj⟩ := mem_iUnion.mp hB
            rcases hj with hBA | hBB
            · obtain ⟨l, hl⟩ := mem_iUnion.mp hBA; exact ⟨⟨.inr j, .inl l⟩, hl⟩
            · obtain ⟨l, hl⟩ := mem_iUnion.mp hBB; exact ⟨⟨.inr j, .inr l⟩, hl⟩
        obtain ⟨i, r, rfl⟩ := hq_any
        by_cases hr : (r.1 : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp (height2CapDisc_open_avoids_body G i) ⟨r, hr, rfl⟩
            (Or.inl (Or.inl hq1))
        · have hr1 : ‖(r.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp r.1.2)
            (le_of_not_gt fun h => hr (mem_ball_zero_iff.mpr h))
          let qa : attachingRegion := ⟨r, mem_sphere_zero_iff_norm.mpr hr1⟩
          exact Set.disjoint_left.mp (height2CapBoundary_disjoint_rootThickening G i)
            ⟨qa, ((height2CapDisc G i).agrees_boundary qa).symm⟩ hq1
      exact Set.disjoint_left.mp hcap_disj_s1 hCap hp_s1
    · obtain ⟨l, w, hw, hEq⟩ := mem_iUnion.mp hSh
      have hp_col : ∃ side j, p ∈ G.stage1.torusMap j '' (thinCollarModel4D ρ₁ side '' thinCollarBand) := by
        cases x with
        | inl j =>
          rcases hp with ⟨q, rfl⟩
          refine ⟨false, j, thinCollarModel4D ρ₁ false (handleToEuc4 q.1), ⟨handleToEuc4 q.1, ?_, rfl⟩, ?_⟩
          · refine ⟨by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2],
              by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
              by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩
          · rw [thinCollarModel4D_at_one ρ₁ false q]; exact (G.stage1.basisA_eq j q).symm
        | inr j =>
          rcases hp with ⟨q, rfl⟩
          refine ⟨true, j, thinCollarModel4D ρ₁ true (handleToEuc4 q.1), ⟨handleToEuc4 q.1, ?_, rfl⟩, ?_⟩
          · refine ⟨by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2],
              by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
              by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩
          · rw [thinCollarModel4D_at_one ρ₁ true q]; exact (G.stage1.basisB_eq j q).symm
      obtain ⟨side, j, w', ⟨z', hz', rfl⟩, hEq'⟩ := hp_col
      have htor' : thinCollarModel4D ρ₁ side z' ∈ modelPuncturedTorus4D :=
        thinCollarModel4D_mem_torus hρ₁0 hρ₁1 side hz'.1 hz'.2.1 hz'.2.2
      have hlj : l = j := by
        by_contra hne
        exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hne)
          ⟨w, hw.1, hEq⟩ ⟨_, htor', hEq'⟩
      subst l
      have hwEq : w = thinCollarModel4D ρ₁ side z' :=
        G.stage1.injOn_torus j hw.1 htor' (hEq.trans hEq'.symm)
      exact Set.disjoint_left.mp (modelLinkAnnShell4D_disjoint_thinCollarModel4D hρ₁0 hρ₁1 side)
        hw ⟨z', hz', hwEq.symm⟩
  -- Enumerate `Idx1 ≃ Fin (g₁ + g₁)` and separate `K1` by pairwise disjoint open neighborhoods:
  let e1 : Fin (g₁ + g₁) ≃ Idx1 := finSumFinEquiv.symm
  obtain ⟨V1_fin, hV1_open, hK1_V1, hV1_sub, hV1_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact (fun i => K1 (e1 i)) U1_base hU1base_open
      (fun i => hK1_cpt (e1 i)) (fun i => hK1_sub_U1base (e1 i))
      (fun i j hij => hK1_pw (e1.injective.ne hij))
  -- Further shrink each `V1 (e1 i)` to avoid all other `stage2_orig y` and `collar1_img y` (`y ≠ x`):
  let Bad1 (x : Idx1) : Set M :=
    ⋃ y : {y : Idx1 // y ≠ x}, (stage2_orig y.1 ∪ collar1_img y.1)
  have hBad1_cl (x : Idx1) : IsClosed (Bad1 x) :=
    isClosed_iUnion_of_finite fun y => by
      refine IsClosed.union ?_ ?_
      · cases y.1 with
        | inl j => exact (G.stage2A j).toThickened.isCompact_thickening.isClosed
        | inr j => exact (G.stage2B j).toThickened.isCompact_thickening.isClosed
      · cases y.1 with
        | inl j => exact (torusMap_thinCollar_compact G.stage1 j hρ₁0 hρ₁1 false).isClosed
        | inr j => exact (torusMap_thinCollar_compact G.stage1 j hρ₁0 hρ₁1 true).isClosed
  have hK1_disj_Bad1 (x : Idx1) : Disjoint (K1 x) (Bad1 x) := by
    rw [Set.disjoint_left]
    intro p hp hbad
    obtain ⟨⟨y, hyx⟩, hpy⟩ := mem_iUnion.mp hbad
    rcases hpy with hpS2 | hpCol
    · have hp_s1 : p ∈ G.stage1.toThickened.thickening := by
        cases x with
        | inl j => exact G.stage1.toThickened.basisA_subset j hp
        | inr j => exact G.stage1.toThickened.basisB_subset j hp
      have hp_by : p ∈ K1 y := by
        cases y with
        | inl j => change p ∈ range (G.stage1.toThickened.basisA j).map; rw [← G.stage2A_inter_stage1 j]; exact ⟨hpS2, hp_s1⟩
        | inr j => change p ∈ range (G.stage1.toThickened.basisB j).map; rw [← G.stage2B_inter_stage1 j]; exact ⟨hpS2, hp_s1⟩
      exact Set.disjoint_left.mp (hK1_pw hyx.symm) hp hp_by
    · -- `K1 x ⊆ collar1_img x`, and `collar1_img x` is disjoint from `collar1_img y` for `x ≠ y`:
      have hcol_pw : Pairwise (fun a b : Idx1 => Disjoint (collar1_img a) (collar1_img b)) := by
        intro a b hab
        rw [Set.disjoint_left]
        cases a with
        | inl ja =>
          cases b with
          | inl jb =>
            rintro _ ⟨w₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, hEq⟩
            have hne : ja ≠ jb := fun h => hab (congrArg Sum.inl h)
            exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hne)
              ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₁.1 hz₁.2.1 hz₁.2.2, rfl⟩
              ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₂.1 hz₂.2.1 hz₂.2.2, hEq⟩
          | inr jb =>
            rintro _ ⟨w₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, hEq⟩
            by_cases hjj : ja = jb
            · subst hjj
              have hW := G.stage1.injOn_torus ja
                (thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₁.1 hz₁.2.1 hz₁.2.2)
                (thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₂.1 hz₂.2.1 hz₂.2.2) hEq.symm
              exact Set.disjoint_left.mp (thinCollarModel4D_AB_disjoint hρ₁0 hρ₁1)
                ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hW.symm⟩
            · exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hjj)
                ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₁.1 hz₁.2.1 hz₁.2.2, rfl⟩
                ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₂.1 hz₂.2.1 hz₂.2.2, hEq⟩
        | inr ja =>
          cases b with
          | inl jb =>
            rintro _ ⟨w₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, hEq⟩
            by_cases hjj : ja = jb
            · subst hjj
              have hW := G.stage1.injOn_torus ja
                (thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₁.1 hz₁.2.1 hz₁.2.2)
                (thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₂.1 hz₂.2.1 hz₂.2.2) hEq.symm
              exact Set.disjoint_left.mp (thinCollarModel4D_AB_disjoint hρ₁0 hρ₁1)
                ⟨z₂, hz₂, rfl⟩ ⟨z₁, hz₁, hW⟩
            · exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hjj)
                ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₁.1 hz₁.2.1 hz₁.2.2, rfl⟩
                ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₂.1 hz₂.2.1 hz₂.2.2, hEq⟩
          | inr jb =>
            rintro _ ⟨w₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, hEq⟩
            have hne : ja ≠ jb := fun h => hab (congrArg Sum.inr h)
            exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hne)
              ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₁.1 hz₁.2.1 hz₁.2.2, rfl⟩
              ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₂.1 hz₂.2.1 hz₂.2.2, hEq⟩
      have hp_colx : p ∈ collar1_img x := by
        cases x with
        | inl j =>
          rcases hp with ⟨q, rfl⟩
          refine ⟨thinCollarModel4D ρ₁ false (handleToEuc4 q.1), ⟨handleToEuc4 q.1, ?_, rfl⟩, ?_⟩
          · refine ⟨by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2],
              by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
              by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩
          · rw [thinCollarModel4D_at_one ρ₁ false q]; exact (G.stage1.basisA_eq j q).symm
        | inr j =>
          rcases hp with ⟨q, rfl⟩
          refine ⟨thinCollarModel4D ρ₁ true (handleToEuc4 q.1), ⟨handleToEuc4 q.1, ?_, rfl⟩, ?_⟩
          · refine ⟨by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2],
              by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
              by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩
          · rw [thinCollarModel4D_at_one ρ₁ true q]; exact (G.stage1.basisB_eq j q).symm
      exact Set.disjoint_left.mp (hcol_pw hyx.symm) hp_colx hpCol
  let V1 (x : Idx1) : Set M := V1_fin (e1.symm x) \ Bad1 x
  have hV1_open' (x : Idx1) : IsOpen (V1 x) := (hV1_open _).sdiff (hBad1_cl x)
  have hV1_sub_U1base (x : Idx1) : V1 x ⊆ U1_base := sdiff_subset.trans (hV1_sub _)
  have hV1_disjK (x : Idx1) : Disjoint (V1 x) K :=
    hUamb_K.mono_left ((hV1_sub_U1base x).trans (sdiff_subset.trans hUbody_sub))
  have hK1_sub_V1 (x : Idx1) : K1 x ⊆ V1 x := fun p hp =>
    ⟨by simpa using hK1_V1 (e1.symm x) (by simpa using hp), fun hb => Set.disjoint_left.mp (hK1_disj_Bad1 x) hp hb⟩
  have hV1_pw' : Pairwise (fun x y : Idx1 => Disjoint (V1 x) (V1 y)) := fun x y hxy =>
    (hV1_pw (e1.symm.injective.ne hxy)).mono sdiff_subset sdiff_subset
  -- Step 3: Extend every `stage2A j` and `stage2B j` across `thinCollarModel4D ρ₁ side`:
  have hExtA (j : Fin g₁) :=
    SmoothModelSurfaceStage4D.exists_extendByRadialCollar G.stage1 j false hρ₁0 hρ₁1
      lam₁ hlam₁_cd hlam₁_lo hlam₁_hi hlam₁_bdy hlam₁_seam
      (G.stage2A j) (G.stage2A_inter_stage1 j) (V1 (.inl j)) (hV1_open' (.inl j))
      (hV1_disjK (.inl j)) (hK1_sub_V1 (.inl j))
  have hExtB (j : Fin g₁) :=
    SmoothModelSurfaceStage4D.exists_extendByRadialCollar G.stage1 j true hρ₁0 hρ₁1
      lam₁ hlam₁_cd hlam₁_lo hlam₁_hi hlam₁_bdy hlam₁_seam
      (G.stage2B j) (G.stage2B_inter_stage1 j) (V1 (.inr j)) (hV1_open' (.inr j))
      (hV1_disjK (.inr j)) (hK1_sub_V1 (.inr j))
  choose S2A_ext hS2A_genus hS2A_torus hS2A_sub hS2A_inter using hExtA
  choose S2B_ext hS2B_genus hS2B_torus hS2B_sub hS2B_inter using hExtB
  -- Pairwise disjointness of `S2A_ext` and `S2B_ext`:
  have hS2ext_pw : Pairwise (fun x y : Idx1 =>
      Disjoint
        (Sum.elim (fun j => (S2A_ext j).toThickened.thickening)
          (fun j => (S2B_ext j).toThickened.thickening) x)
        (Sum.elim (fun j => (S2A_ext j).toThickened.thickening)
          (fun j => (S2B_ext j).toThickened.thickening) y)) := by
    have hsub (x : Idx1) :
        Sum.elim (fun j => (S2A_ext j).toThickened.thickening)
          (fun j => (S2B_ext j).toThickened.thickening) x ⊆
          stage2_orig x ∪ collar1_img x ∪ V1 x := by
      cases x with
      | inl j => exact hS2A_sub j
      | inr j => exact hS2B_sub j
    have hcol_pw : Pairwise (fun a b : Idx1 => Disjoint (collar1_img a) (collar1_img b)) := by
      intro a b hab
      rw [Set.disjoint_left]
      cases a with
      | inl ja =>
        cases b with
        | inl jb =>
          rintro _ ⟨w₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, hEq⟩
          have hne : ja ≠ jb := fun h => hab (congrArg Sum.inl h)
          exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hne)
            ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₁.1 hz₁.2.1 hz₁.2.2, rfl⟩
            ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₂.1 hz₂.2.1 hz₂.2.2, hEq⟩
        | inr jb =>
          rintro _ ⟨w₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, hEq⟩
          by_cases hjj : ja = jb
          · subst hjj
            have hW := G.stage1.injOn_torus ja
              (thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₁.1 hz₁.2.1 hz₁.2.2)
              (thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₂.1 hz₂.2.1 hz₂.2.2) hEq.symm
            exact Set.disjoint_left.mp (thinCollarModel4D_AB_disjoint hρ₁0 hρ₁1)
              ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hW.symm⟩
          · exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hjj)
              ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₁.1 hz₁.2.1 hz₁.2.2, rfl⟩
              ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₂.1 hz₂.2.1 hz₂.2.2, hEq⟩
      | inr ja =>
        cases b with
        | inl jb =>
          rintro _ ⟨w₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, hEq⟩
          by_cases hjj : ja = jb
          · subst hjj
            have hW := G.stage1.injOn_torus ja
              (thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₁.1 hz₁.2.1 hz₁.2.2)
              (thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₂.1 hz₂.2.1 hz₂.2.2) hEq.symm
            exact Set.disjoint_left.mp (thinCollarModel4D_AB_disjoint hρ₁0 hρ₁1)
              ⟨z₂, hz₂, rfl⟩ ⟨z₁, hz₁, hW⟩
          · exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hjj)
              ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₁.1 hz₁.2.1 hz₁.2.2, rfl⟩
              ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz₂.1 hz₂.2.1 hz₂.2.2, hEq⟩
        | inr jb =>
          rintro _ ⟨w₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, hEq⟩
          have hne : ja ≠ jb := fun h => hab (congrArg Sum.inr h)
          exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hne)
            ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₁.1 hz₁.2.1 hz₁.2.2, rfl⟩
            ⟨_, thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz₂.1 hz₂.2.1 hz₂.2.2, hEq⟩
    have hS2_disj_col (x y : Idx1) (hxy : x ≠ y) : Disjoint (stage2_orig x) (collar1_img y) := by
      rw [Set.disjoint_left]; intro p hp2 hpC
      have hp1 : p ∈ G.stage1.toThickened.thickening := by
        cases y with
        | inl j => exact torusMap_thinCollar_subset_thickening G.stage1 j hρ₁0 hρ₁1 false hpC
        | inr j => exact torusMap_thinCollar_subset_thickening G.stage1 j hρ₁0 hρ₁1 true hpC
      have hpbx : p ∈ K1 x := by
        cases x with
        | inl j => change p ∈ range (G.stage1.toThickened.basisA j).map; rw [← G.stage2A_inter_stage1 j]; exact ⟨hp2, hp1⟩
        | inr j => change p ∈ range (G.stage1.toThickened.basisB j).map; rw [← G.stage2B_inter_stage1 j]; exact ⟨hp2, hp1⟩
      have hpCx : p ∈ collar1_img x := by
        cases x with
        | inl j =>
          rcases hpbx with ⟨q, rfl⟩
          refine ⟨thinCollarModel4D ρ₁ false (handleToEuc4 q.1), ⟨handleToEuc4 q.1, ?_, rfl⟩, ?_⟩
          · refine ⟨by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2],
              by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
              by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩
          · rw [thinCollarModel4D_at_one ρ₁ false q]; exact (G.stage1.basisA_eq j q).symm
        | inr j =>
          rcases hpbx with ⟨q, rfl⟩
          refine ⟨thinCollarModel4D ρ₁ true (handleToEuc4 q.1), ⟨handleToEuc4 q.1, ?_, rfl⟩, ?_⟩
          · refine ⟨by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2],
              by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
              by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩
          · rw [thinCollarModel4D_at_one ρ₁ true q]; exact (G.stage1.basisB_eq j q).symm
      exact Set.disjoint_left.mp (hcol_pw hxy) hpCx hpC
    intro x y hxy
    refine Disjoint.mono (hsub x) (hsub y) ?_
    have hV1_bad_x : Disjoint (V1 x) (stage2_orig y ∪ collar1_img y) :=
      Set.disjoint_left.mpr fun p hp hy => hp.2 (mem_iUnion.mpr ⟨⟨y, hxy.symm⟩, hy⟩)
    have hV1_bad_y : Disjoint (V1 y) (stage2_orig x ∪ collar1_img x) :=
      Set.disjoint_left.mpr fun p hp hx => hp.2 (mem_iUnion.mpr ⟨⟨x, hxy⟩, hx⟩)
    exact ((G.stage2_pw_disjoint hxy).union_right (hS2_disj_col x y hxy)).union_left
      ((hS2_disj_col y x hxy.symm).symm.union_right (hcol_pw hxy)) |>.union_right hV1_bad_y.symm
      |>.union_left (hV1_bad_x.union_right (hV1_pw' hxy))
  -- Step 4: Thin each `S2A_ext j` and `S2B_ext j` by `ρ₂` (`K_keep = ∅`):
  have hLamA (j : Fin g₁) :=
    exists_punctureThinScalar (S2A_ext j).genus_pos hρ₂0 hρ₂_lt.le ∅
      isCompact_empty (fun _ _ h => False.elim h)
  have hLamB (j : Fin g₁) :=
    exists_punctureThinScalar (S2B_ext j).genus_pos hρ₂0 hρ₂_lt.le ∅
      isCompact_empty (fun _ _ h => False.elim h)
  choose lamA hlamA_cd hlamA_rng hlamA_kb hlamA_seam using hLamA
  choose lamB hlamB_cd hlamB_rng hlamB_kb hlamB_seam using hLamB
  have hlamA_lo (j : Fin g₁) (u : Euc2) : ρ₂ ≤ lamA j u := (hlamA_rng j u).1
  have hlamA_hi (j : Fin g₁) (u : Euc2) : lamA j u ≤ 1 := (hlamA_rng j u).2
  have hlamA_bdy (j : Fin g₁) (u : Euc2) (hu : u ∈ BoundaryS1) : lamA j u = 1 := hlamA_kb j u (Or.inr hu)
  have hlamB_lo (j : Fin g₁) (u : Euc2) : ρ₂ ≤ lamB j u := (hlamB_rng j u).1
  have hlamB_hi (j : Fin g₁) (u : Euc2) : lamB j u ≤ 1 := (hlamB_rng j u).2
  have hlamB_bdy (j : Fin g₁) (u : Euc2) (hu : u ∈ BoundaryS1) : lamB j u = 1 := hlamB_kb j u (Or.inr hu)
  let S2A_thin (j : Fin g₁) :=
    (S2A_ext j).thinNormal ρ₂ hρ₂0 hρ₂_lt.le (lamA j) (hlamA_cd j) (hlamA_lo j) (hlamA_hi j)
      (hlamA_bdy j) (hlamA_seam j)
  let S2B_thin (j : Fin g₁) :=
    (S2B_ext j).thinNormal ρ₂ hρ₂0 hρ₂_lt.le (lamB j) (hlamB_cd j) (hlamB_lo j) (hlamB_hi j)
      (hlamB_bdy j) (hlamB_seam j)
  have hS2A_thin_sub (j : Fin g₁) : (S2A_thin j).toThickened.thickening ⊆ (S2A_ext j).toThickened.thickening :=
    (S2A_ext j).thinNormal_thickening_subset ρ₂ hρ₂0 hρ₂_lt.le _ _ _ _ _ _
  have hS2B_thin_sub (j : Fin g₁) : (S2B_thin j).toThickened.thickening ⊆ (S2B_ext j).toThickened.thickening :=
    (S2B_ext j).thinNormal_thickening_subset ρ₂ hρ₂0 hρ₂_lt.le _ _ _ _ _ _
  have hS2A_thin_inter (j : Fin g₁) :
      (S2A_thin j).toThickened.thickening ∩ S1_thin.toThickened.thickening =
        range (S1_thin.toThickened.basisA j).map :=
    Subset.antisymm
      ((inter_subset_inter_left _ (hS2A_thin_sub j)).trans (hS2A_inter j).subset)
      (subset_inter (S2A_thin j).toThickened.bdry_subset (S1_thin.toThickened.basisA_subset j))
  have hS2B_thin_inter (j : Fin g₁) :
      (S2B_thin j).toThickened.thickening ∩ S1_thin.toThickened.thickening =
        range (S1_thin.toThickened.basisB j).map :=
    Subset.antisymm
      ((inter_subset_inter_left _ (hS2B_thin_sub j)).trans (hS2B_inter j).subset)
      (subset_inter (S2B_thin j).toThickened.bdry_subset (S1_thin.toThickened.basisB_subset j))
  have hS2thin_pw : Pairwise (fun x y : Idx1 =>
      Disjoint
        (Sum.elim (fun j => (S2A_thin j).toThickened.thickening)
          (fun j => (S2B_thin j).toThickened.thickening) x)
        (Sum.elim (fun j => (S2A_thin j).toThickened.thickening)
          (fun j => (S2B_thin j).toThickened.thickening) y)) := fun x y hxy =>
    (hS2ext_pw hxy).mono
      (by cases x <;> [exact hS2A_thin_sub _; exact hS2B_thin_sub _])
      (by cases y <;> [exact hS2A_thin_sub _; exact hS2B_thin_sub _])
  -- Helper: `S2A_ext j` and `G.stage2A j` have identical `basisA` and `basisB` (and `torusMap`!):
  have hS2A_basisA_eq (j : Fin g₁) (l : Fin (G.stage2A j).toThickened.genus) :
      (S2A_ext j).toThickened.basisA (Fin.cast (hS2A_genus j).symm l) =
        (G.stage2A j).toThickened.basisA l :=
    framedDiskBoundary_ext_map fun p => by
      rw [(S2A_ext j).basisA_eq, (G.stage2A j).basisA_eq, hS2A_torus j l]
  have hS2A_basisB_eq (j : Fin g₁) (l : Fin (G.stage2A j).toThickened.genus) :
      (S2A_ext j).toThickened.basisB (Fin.cast (hS2A_genus j).symm l) =
        (G.stage2A j).toThickened.basisB l :=
    framedDiskBoundary_ext_map fun p => by
      rw [(S2A_ext j).basisB_eq, (G.stage2A j).basisB_eq, hS2A_torus j l]
  have hS2B_basisA_eq (j : Fin g₁) (l : Fin (G.stage2B j).toThickened.genus) :
      (S2B_ext j).toThickened.basisA (Fin.cast (hS2B_genus j).symm l) =
        (G.stage2B j).toThickened.basisA l :=
    framedDiskBoundary_ext_map fun p => by
      rw [(S2B_ext j).basisA_eq, (G.stage2B j).basisA_eq, hS2B_torus j l]
  have hS2B_basisB_eq (j : Fin g₁) (l : Fin (G.stage2B j).toThickened.genus) :
      (S2B_ext j).toThickened.basisB (Fin.cast (hS2B_genus j).symm l) =
        (G.stage2B j).toThickened.basisB l :=
    framedDiskBoundary_ext_map fun p => by
      rw [(S2B_ext j).basisB_eq, (G.stage2B j).basisB_eq, hS2B_torus j l]
  -- Step 5: Extend every top cap `capAA, capAB, capBA, capBB` across `thinCollarModel4D ρ₂ side`:
  let BodyThin : Set M :=
    S1_thin.toThickened.thickening ∪
    (⋃ j : Fin g₁, (S2A_thin j).toThickened.thickening) ∪
    (⋃ j : Fin g₁, (S2B_thin j).toThickened.thickening)
  have hBodyThin_sub : BodyThin ⊆
      G.toEmbeddedCappedGrope4D.bodyCarrier ∪ (U_body \ (Z_s1 ∪ G.toEmbeddedCappedGrope4D.capsCarrier)) := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact ((G.stage1.thinNormal_thickening_subset ρ₁ hρ₁0 hρ₁1.le _ _ _ _ _ _).trans
        (subset_union_left.trans subset_union_left)).trans subset_union_left
    · refine iUnion_subset fun j => (hS2A_thin_sub j).trans ((hS2A_sub j).trans ?_)
      refine union_subset (union_subset ?_ ?_) ?_
      · exact ((subset_iUnion (fun i => (G.stage2A i).toThickened.thickening) j).trans
          (subset_union_right.trans subset_union_left)).trans subset_union_left
      · exact ((torusMap_thinCollar_subset_thickening G.stage1 j hρ₁0 hρ₁1 false).trans
          (subset_union_left.trans subset_union_left)).trans subset_union_left
      · exact ((hV1_sub_U1base (.inl j)).trans (sdiff_subset_sdiff Subset.rfl subset_union_left)).trans
          subset_union_right
    · refine iUnion_subset fun j => (hS2B_thin_sub j).trans ((hS2B_sub j).trans ?_)
      refine union_subset (union_subset ?_ ?_) ?_
      · exact ((subset_iUnion (fun i => (G.stage2B i).toThickened.thickening) j).trans
          subset_union_right).trans subset_union_left
      · exact ((torusMap_thinCollar_subset_thickening G.stage1 j hρ₁0 hρ₁1 true).trans
          (subset_union_left.trans subset_union_left)).trans subset_union_left
      · exact ((hV1_sub_U1base (.inr j)).trans (sdiff_subset_sdiff Subset.rfl subset_union_left)).trans
          subset_union_right
  -- Every original `stage2` torus is disjoint from `S1_thin` and all OTHER `S2_thin`:
  have hS2A_torus_disj_other (j : Fin g₁) (l : Fin (G.stage2A j).toThickened.genus) :
      Disjoint ((G.stage2A j).torusMap l '' modelPuncturedTorus4D)
        (S1_thin.toThickened.thickening ∪
          (⋃ j' : {j' : Fin g₁ // j' ≠ j}, (S2A_thin j'.1).toThickened.thickening) ∪
          (⋃ j' : Fin g₁, (S2B_thin j').toThickened.thickening)) := by
    have hT_sub : (G.stage2A j).torusMap l '' modelPuncturedTorus4D ⊆ (G.stage2A j).toThickened.thickening := by
      rw [(G.stage2A j).thickening_eq]
      exact (subset_iUnion (fun m => (G.stage2A j).torusMap m '' modelPuncturedTorus4D) l).trans subset_union_right
    have hT_sub_ext : (G.stage2A j).torusMap l '' modelPuncturedTorus4D ⊆ (S2A_ext j).toThickened.thickening := by
      rw [(S2A_ext j).thickening_eq]
      refine subset_union_of_subset_right ?_ _
      refine subset_trans ?_ (subset_iUnion (fun m => (S2A_ext j).torusMap m '' modelPuncturedTorus4D)
        (Fin.cast (hS2A_genus j).symm l))
      rw [hS2A_torus j l]
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · rw [Set.disjoint_left]; intro p hpT hp1
      have hp1_orig := G.stage1.thinNormal_thickening_subset ρ₁ hρ₁0 hρ₁1.le _ _ _ _ _ _ hp1
      have hpb : p ∈ range (G.stage1.toThickened.basisA j).map := by
        rw [← G.stage2A_inter_stage1 j]; exact ⟨hT_sub hpT, hp1_orig⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G.stage2A j) l) hpT hpb
    · exact disjoint_iUnion_right.mpr fun j' =>
        ((hS2ext_pw (show (.inl j : Idx1) ≠ .inl j'.1 from fun h => j'.2 (Sum.inl.inj h).symm)).mono
          hT_sub_ext (hS2A_thin_sub j'.1))
    · exact disjoint_iUnion_right.mpr fun j' =>
        ((hS2ext_pw (show (.inl j : Idx1) ≠ .inr j' from Sum.inl_ne_inr)).mono
          hT_sub_ext (hS2B_thin_sub j'))
  have hS2B_torus_disj_other (j : Fin g₁) (l : Fin (G.stage2B j).toThickened.genus) :
      Disjoint ((G.stage2B j).torusMap l '' modelPuncturedTorus4D)
        (S1_thin.toThickened.thickening ∪
          (⋃ j' : Fin g₁, (S2A_thin j').toThickened.thickening) ∪
          (⋃ j' : {j' : Fin g₁ // j' ≠ j}, (S2B_thin j'.1).toThickened.thickening)) := by
    have hT_sub : (G.stage2B j).torusMap l '' modelPuncturedTorus4D ⊆ (G.stage2B j).toThickened.thickening := by
      rw [(G.stage2B j).thickening_eq]
      exact (subset_iUnion (fun m => (G.stage2B j).torusMap m '' modelPuncturedTorus4D) l).trans subset_union_right
    have hT_sub_ext : (G.stage2B j).torusMap l '' modelPuncturedTorus4D ⊆ (S2B_ext j).toThickened.thickening := by
      rw [(S2B_ext j).thickening_eq]
      refine subset_union_of_subset_right ?_ _
      refine subset_trans ?_ (subset_iUnion (fun m => (S2B_ext j).torusMap m '' modelPuncturedTorus4D)
        (Fin.cast (hS2B_genus j).symm l))
      rw [hS2B_torus j l]
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · rw [Set.disjoint_left]; intro p hpT hp1
      have hp1_orig := G.stage1.thinNormal_thickening_subset ρ₁ hρ₁0 hρ₁1.le _ _ _ _ _ _ hp1
      have hpb : p ∈ range (G.stage1.toThickened.basisB j).map := by
        rw [← G.stage2B_inter_stage1 j]; exact ⟨hT_sub hpT, hp1_orig⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G.stage2B j) l) hpT hpb
    · exact disjoint_iUnion_right.mpr fun j' =>
        ((hS2ext_pw (show (.inr j : Idx1) ≠ .inl j' from Sum.inr_ne_inl)).mono
          hT_sub_ext (hS2A_thin_sub j'))
    · exact disjoint_iUnion_right.mpr fun j' =>
        ((hS2ext_pw (show (.inr j : Idx1) ≠ .inr j'.1 from fun h => j'.2 (Sum.inr.inj h).symm)).mono
          hT_sub_ext (hS2B_thin_sub j'.1))
  -- Helper: `C.open ∩ (S2_ext.thickening) = ∅` for every original cap of `G`:
  have hCap_open_disj_BodyThin_aux {b_c : FramedDiskBoundary M K} (C : CInfFramedDisc b_c)
      (hC_sub_caps : range C.framing ⊆ G.toEmbeddedCappedGrope4D.capsCarrier)
      (hC_open_body : Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.toEmbeddedCappedGrope4D.bodyCarrier) :
      Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) BodyThin := by
    refine Disjoint.mono_right hBodyThin_sub (Disjoint.union_right hC_open_body ?_)
    rw [Set.disjoint_left]; intro x hx hU
    exact hU.2 (Or.inr (hC_sub_caps (image_subset_range _ _ hx)))
  have hCap_open_disj_S2Aext (j : Fin g₁) {b_c : FramedDiskBoundary M K} (C : CInfFramedDisc b_c)
      (hC_sub_caps : range C.framing ⊆ G.toEmbeddedCappedGrope4D.capsCarrier)
      (hC_open_body : Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.toEmbeddedCappedGrope4D.bodyCarrier) :
      Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (S2A_ext j).toThickened.thickening := by
    refine Disjoint.mono_right (hS2A_sub j) (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    · exact hC_open_body.mono_right ((subset_iUnion (fun i => (G.stage2A i).toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left))
    · exact hC_open_body.mono_right ((torusMap_thinCollar_subset_thickening G.stage1 j hρ₁0 hρ₁1 false).trans
        (subset_union_left.trans subset_union_left))
    · rw [Set.disjoint_left]; intro x hx hV
      exact (hV1_sub_U1base (.inl j) hV).2 (Or.inl (Or.inr (hC_sub_caps (image_subset_range _ _ hx))))
  have hCap_open_disj_S2Bext (j : Fin g₁) {b_c : FramedDiskBoundary M K} (C : CInfFramedDisc b_c)
      (hC_sub_caps : range C.framing ⊆ G.toEmbeddedCappedGrope4D.capsCarrier)
      (hC_open_body : Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.toEmbeddedCappedGrope4D.bodyCarrier) :
      Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (S2B_ext j).toThickened.thickening := by
    refine Disjoint.mono_right (hS2B_sub j) (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    · exact hC_open_body.mono_right ((subset_iUnion (fun i => (G.stage2B i).toThickened.thickening) j).trans
        subset_union_right)
    · exact hC_open_body.mono_right ((torusMap_thinCollar_subset_thickening G.stage1 j hρ₁0 hρ₁1 true).trans
        (subset_union_left.trans subset_union_left))
    · rw [Set.disjoint_left]; intro x hx hV
      exact (hV1_sub_U1base (.inr j) hV).2 (Or.inl (Or.inr (hC_sub_caps (image_subset_range _ _ hx))))
  -- Build open seam neighborhood `V2_A` / `V2_B` for top-cap collar extensions:
  have hBodyThin_cl : IsClosed BodyThin :=
    (S1_thin.toThickened.isCompact_thickening.isClosed.union
      (isClosed_iUnion_of_finite fun j => (S2A_thin j).toThickened.isCompact_thickening.isClosed)).union
      (isClosed_iUnion_of_finite fun j => (S2B_thin j).toThickened.isCompact_thickening.isClosed)
  let V2 : Set M := U_body \ (Z_s2 ∪ BodyThin)
  have hV2_open : IsOpen V2 := hUbody_open.sdiff (hZs2_cl.union hBodyThin_cl)
  have hV2_disjK : Disjoint V2 K := hUamb_K.mono_left (sdiff_subset.trans hUbody_sub)
  have hOrigCapBdy_disj_BodyThin (i : Height2CapIndex G) :
      Disjoint (range (height2CapBoundary G i).map) BodyThin := by
    rcases i with ⟨j | j, l | l⟩
    · have hsubT : range ((G.stage2A j).toThickened.basisA l).map ⊆ (G.stage2A j).torusMap l '' modelPuncturedTorus4D :=
        ((G.stage2A j).basisA_subset_bdry l).trans sdiff_subset
      have hdisj_self : Disjoint (range ((G.stage2A j).toThickened.basisA l).map) (S2A_thin j).toThickened.thickening := by
        rw [← hS2A_basisA_eq j l]
        exact (S2A_ext j).thinNormal_origBasisA_disjoint ρ₂ hρ₂0 hρ₂_lt (lamA j) (hlamA_cd j)
          (hlamA_lo j) (hlamA_hi j) (hlamA_bdy j) (hlamA_seam j) (Fin.cast (hS2A_genus j).symm l)
      have hdisj_oth := (hS2A_torus_disj_other j l).mono_left hsubT
      rw [Set.disjoint_left]; intro p hp hB
      rcases hB with (h1 | h2A) | h2B
      · exact Set.disjoint_left.mp hdisj_oth hp (Or.inl (Or.inl h1))
      · obtain ⟨j', hj'⟩ := mem_iUnion.mp h2A
        by_cases hjj : j' = j
        · subst hjj; exact Set.disjoint_left.mp hdisj_self hp hj'
        · exact Set.disjoint_left.mp hdisj_oth hp (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩)))
      · exact Set.disjoint_left.mp hdisj_oth hp (Or.inr h2B)
    · have hsubT : range ((G.stage2A j).toThickened.basisB l).map ⊆ (G.stage2A j).torusMap l '' modelPuncturedTorus4D :=
        ((G.stage2A j).basisB_subset_bdry l).trans sdiff_subset
      have hdisj_self : Disjoint (range ((G.stage2A j).toThickened.basisB l).map) (S2A_thin j).toThickened.thickening := by
        rw [← hS2A_basisB_eq j l]
        exact (S2A_ext j).thinNormal_origBasisB_disjoint ρ₂ hρ₂0 hρ₂_lt (lamA j) (hlamA_cd j)
          (hlamA_lo j) (hlamA_hi j) (hlamA_bdy j) (hlamA_seam j) (Fin.cast (hS2A_genus j).symm l)
      have hdisj_oth := (hS2A_torus_disj_other j l).mono_left hsubT
      rw [Set.disjoint_left]; intro p hp hB
      rcases hB with (h1 | h2A) | h2B
      · exact Set.disjoint_left.mp hdisj_oth hp (Or.inl (Or.inl h1))
      · obtain ⟨j', hj'⟩ := mem_iUnion.mp h2A
        by_cases hjj : j' = j
        · subst hjj; exact Set.disjoint_left.mp hdisj_self hp hj'
        · exact Set.disjoint_left.mp hdisj_oth hp (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩)))
      · exact Set.disjoint_left.mp hdisj_oth hp (Or.inr h2B)
    · have hsubT : range ((G.stage2B j).toThickened.basisA l).map ⊆ (G.stage2B j).torusMap l '' modelPuncturedTorus4D :=
        ((G.stage2B j).basisA_subset_bdry l).trans sdiff_subset
      have hdisj_self : Disjoint (range ((G.stage2B j).toThickened.basisA l).map) (S2B_thin j).toThickened.thickening := by
        rw [← hS2B_basisA_eq j l]
        exact (S2B_ext j).thinNormal_origBasisA_disjoint ρ₂ hρ₂0 hρ₂_lt (lamB j) (hlamB_cd j)
          (hlamB_lo j) (hlamB_hi j) (hlamB_bdy j) (hlamB_seam j) (Fin.cast (hS2B_genus j).symm l)
      have hdisj_oth := (hS2B_torus_disj_other j l).mono_left hsubT
      rw [Set.disjoint_left]; intro p hp hB
      rcases hB with (h1 | h2A) | h2B
      · exact Set.disjoint_left.mp hdisj_oth hp (Or.inl (Or.inl h1))
      · exact Set.disjoint_left.mp hdisj_oth hp (Or.inl (Or.inr h2A))
      · obtain ⟨j', hj'⟩ := mem_iUnion.mp h2B
        by_cases hjj : j' = j
        · subst hjj; exact Set.disjoint_left.mp hdisj_self hp hj'
        · exact Set.disjoint_left.mp hdisj_oth hp (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))
    · have hsubT : range ((G.stage2B j).toThickened.basisB l).map ⊆ (G.stage2B j).torusMap l '' modelPuncturedTorus4D :=
        ((G.stage2B j).basisB_subset_bdry l).trans sdiff_subset
      have hdisj_self : Disjoint (range ((G.stage2B j).toThickened.basisB l).map) (S2B_thin j).toThickened.thickening := by
        rw [← hS2B_basisB_eq j l]
        exact (S2B_ext j).thinNormal_origBasisB_disjoint ρ₂ hρ₂0 hρ₂_lt (lamB j) (hlamB_cd j)
          (hlamB_lo j) (hlamB_hi j) (hlamB_bdy j) (hlamB_seam j) (Fin.cast (hS2B_genus j).symm l)
      have hdisj_oth := (hS2B_torus_disj_other j l).mono_left hsubT
      rw [Set.disjoint_left]; intro p hp hB
      rcases hB with (h1 | h2A) | h2B
      · exact Set.disjoint_left.mp hdisj_oth hp (Or.inl (Or.inl h1))
      · exact Set.disjoint_left.mp hdisj_oth hp (Or.inl (Or.inr h2A))
      · obtain ⟨j', hj'⟩ := mem_iUnion.mp h2B
        by_cases hjj : j' = j
        · subst hjj; exact Set.disjoint_left.mp hdisj_self hp hj'
        · exact Set.disjoint_left.mp hdisj_oth hp (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))
  have hOrigCapBdy_sub_V2 (i : Height2CapIndex G) : range (height2CapBoundary G i).map ⊆ V2 := by
    intro p hp
    have hp_body : p ∈ G.toEmbeddedCappedGrope4D.bodyCarrier := height2CapBoundary_subset_body G i hp
    have hp_not_b : p ∉ range b.map := fun hb =>
      Set.disjoint_left.mp (height2CapBoundary_disjoint_rootThickening G i) hp (G.stage1.toThickened.bdry_subset hb)
    exact ⟨hBody_Ubody ⟨hp_body, hp_not_b⟩, fun h => h.elim
      (Set.disjoint_left.mp (hZs2_disj i) hp)
      (Set.disjoint_left.mp (hOrigCapBdy_disj_BodyThin i) hp)⟩
  let Stage2AndTori : Set M :=
    (⋃ j : Fin g₁, (G.stage2A j).toThickened.thickening) ∪
    (⋃ j : Fin g₁, (G.stage2B j).toThickened.thickening) ∪
    (⋃ j : Fin g₁, G.stage1.torusMap j '' modelPuncturedTorus4D)
  -- Apply `CInfFramedDisc.exists_extendByRadialCollar` to all 4 cap families:
  have hCapAA_ext (j : Fin g₁) (l : Fin (S2A_thin j).toThickened.genus) :
      ∃ C : CInfFramedDisc ((S2A_thin j).toThickened.basisA l),
        (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          G.toEmbeddedCappedGrope4D.capsCarrier ∪ Stage2AndTori ∪ V2) ∧
        Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) BodyThin ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C.extMap (handleToEuc4 p)) ∘ C.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → C.core x = C.core y → (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.core p.1 = C.core p.2}.Finite := by
    let l0 : Fin (G.stage2A j).toThickened.genus := Fin.cast (hS2A_genus j) l
    have hl_eq : Fin.cast (hS2A_genus j).symm l0 = l := by ext; rfl
    have hb_eq : (S2A_ext j).toThickened.basisA l = (G.stage2A j).toThickened.basisA l0 := by
      rw [← hl_eq]; exact hS2A_basisA_eq j l0
    let C0 : CInfFramedDisc ((S2A_ext j).toThickened.basisA l) := hb_eq ▸ G.capAA j l0
    have hC0_props := cast_cinfDisc_props hb_eq (G.capAA j l0)
    have hC0_open_sub : C0.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        (G.capAA j l0).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hC0_props.1
    have hC0_range_sub : range C0.framing = range (G.capAA j l0).framing := hC0_props.2.1
    have hC0_caps : range C0.framing ⊆ G.toEmbeddedCappedGrope4D.capsCarrier := by
      rw [hC0_range_sub]; exact height2CapDisc_range_subset_caps G ⟨.inl j, .inl l0⟩
    have hC0_body : Disjoint (C0.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.toEmbeddedCappedGrope4D.bodyCarrier := by
      rw [hC0_open_sub]; exact G.cap_open_disjoint_body.1 j l0
    obtain ⟨C_ext, hOpen_sub, hDisj_self, hBij, hDpOpen, hFin⟩ :=
      CInfFramedDisc.exists_extendByRadialCollar (S2A_ext j) l false hρ₂0 hρ₂_lt
        (lamA j) (hlamA_cd j) (hlamA_lo j) (hlamA_hi j) (hlamA_bdy j) (hlamA_seam j)
        C0 (hC0_props.2.2.1 (G.cap_bij_fderiv.1 j l0))
        (hCap_open_disj_S2Aext j C0 hC0_caps hC0_body)
        (hC0_props.2.2.2.1 (G.cap_dp_open.1 j l0))
        (hC0_props.2.2.2.2 (G.cap_finite_dp.1 j l0))
        V2 hV2_open hV2_disjK (by rw [hb_eq]; exact hOrigCapBdy_sub_V2 ⟨.inl j, .inl l0⟩)
    have hTor_eq : (S2A_ext j).torusMap l = (G.stage2A j).torusMap l0 := by
      rw [← hl_eq]; exact hS2A_torus j l0
    refine ⟨C_ext, ?_, ?_, hBij, hDpOpen, hFin⟩
    · refine hOpen_sub.trans (union_subset (union_subset ?_ ?_) subset_union_right)
      · exact ((image_subset_range _ _).trans hC0_caps).trans (subset_union_left.trans subset_union_left)
      · refine (image_mono (image_mono inter_subset_left)).trans ?_
        rw [hTor_eq]
        exact ((torusMap_thinCollar_subset_thickening (G.stage2A j) l0 hρ₂0 hρ₂_lt false).trans
          ((subset_iUnion (fun i => (G.stage2A i).toThickened.thickening) j).trans
            (subset_union_left.trans subset_union_left))).trans (subset_union_right.trans subset_union_left)
    · rw [Set.disjoint_left]; intro x hx hB
      rcases hOpen_sub hx with (hxC | hxCol) | hxV
      · exact Set.disjoint_left.mp (hCap_open_disj_BodyThin_aux C0 hC0_caps hC0_body) hxC hB
      · have hCol_tor : x ∈ (G.stage2A j).torusMap l0 '' modelPuncturedTorus4D := by
          rcases hxCol with ⟨_, ⟨z, ⟨hzB, _⟩, rfl⟩, rfl⟩
          rw [hTor_eq]
          exact ⟨_, thinCollarModel4D_mem_torus hρ₂0 hρ₂_lt false hzB.1 hzB.2.1 hzB.2.2, rfl⟩
        rcases hB with (h1 | h2A) | h2B
        · exact Set.disjoint_left.mp (hS2A_torus_disj_other j l0) hCol_tor (Or.inl (Or.inl h1))
        · obtain ⟨j', hj'⟩ := mem_iUnion.mp h2A
          by_cases hjj : j' = j
          · subst hjj; exact Set.disjoint_left.mp hDisj_self hx hj'
          · exact Set.disjoint_left.mp (hS2A_torus_disj_other j l0) hCol_tor
              (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩)))
        · exact Set.disjoint_left.mp (hS2A_torus_disj_other j l0) hCol_tor (Or.inr h2B)
      · exact hxV.2 (Or.inr hB)
  have hCapAB_ext (j : Fin g₁) (l : Fin (S2A_thin j).toThickened.genus) :
      ∃ C : CInfFramedDisc ((S2A_thin j).toThickened.basisB l),
        (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          G.toEmbeddedCappedGrope4D.capsCarrier ∪ Stage2AndTori ∪ V2) ∧
        Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) BodyThin ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C.extMap (handleToEuc4 p)) ∘ C.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → C.core x = C.core y → (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.core p.1 = C.core p.2}.Finite := by
    let l0 : Fin (G.stage2A j).toThickened.genus := Fin.cast (hS2A_genus j) l
    have hl_eq : Fin.cast (hS2A_genus j).symm l0 = l := by ext; rfl
    have hb_eq : (S2A_ext j).toThickened.basisB l = (G.stage2A j).toThickened.basisB l0 := by
      rw [← hl_eq]; exact hS2A_basisB_eq j l0
    let C0 : CInfFramedDisc ((S2A_ext j).toThickened.basisB l) := hb_eq ▸ G.capAB j l0
    have hC0_props := cast_cinfDisc_props hb_eq (G.capAB j l0)
    have hC0_open_sub : C0.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        (G.capAB j l0).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hC0_props.1
    have hC0_range_sub : range C0.framing = range (G.capAB j l0).framing := hC0_props.2.1
    have hC0_caps : range C0.framing ⊆ G.toEmbeddedCappedGrope4D.capsCarrier := by
      rw [hC0_range_sub]; exact height2CapDisc_range_subset_caps G ⟨.inl j, .inr l0⟩
    have hC0_body : Disjoint (C0.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.toEmbeddedCappedGrope4D.bodyCarrier := by
      rw [hC0_open_sub]; exact G.cap_open_disjoint_body.2.1 j l0
    obtain ⟨C_ext, hOpen_sub, hDisj_self, hBij, hDpOpen, hFin⟩ :=
      CInfFramedDisc.exists_extendByRadialCollar (S2A_ext j) l true hρ₂0 hρ₂_lt
        (lamA j) (hlamA_cd j) (hlamA_lo j) (hlamA_hi j) (hlamA_bdy j) (hlamA_seam j)
        C0 (hC0_props.2.2.1 (G.cap_bij_fderiv.2.1 j l0))
        (hCap_open_disj_S2Aext j C0 hC0_caps hC0_body)
        (hC0_props.2.2.2.1 (G.cap_dp_open.2.1 j l0))
        (hC0_props.2.2.2.2 (G.cap_finite_dp.2.1 j l0))
        V2 hV2_open hV2_disjK (by rw [hb_eq]; exact hOrigCapBdy_sub_V2 ⟨.inl j, .inr l0⟩)
    have hTor_eq : (S2A_ext j).torusMap l = (G.stage2A j).torusMap l0 := by
      rw [← hl_eq]; exact hS2A_torus j l0
    refine ⟨C_ext, ?_, ?_, hBij, hDpOpen, hFin⟩
    · refine hOpen_sub.trans (union_subset (union_subset ?_ ?_) subset_union_right)
      · exact ((image_subset_range _ _).trans hC0_caps).trans (subset_union_left.trans subset_union_left)
      · refine (image_mono (image_mono inter_subset_left)).trans ?_
        rw [hTor_eq]
        exact ((torusMap_thinCollar_subset_thickening (G.stage2A j) l0 hρ₂0 hρ₂_lt true).trans
          ((subset_iUnion (fun i => (G.stage2A i).toThickened.thickening) j).trans
            (subset_union_left.trans subset_union_left))).trans (subset_union_right.trans subset_union_left)
    · rw [Set.disjoint_left]; intro x hx hB
      rcases hOpen_sub hx with (hxC | hxCol) | hxV
      · exact Set.disjoint_left.mp (hCap_open_disj_BodyThin_aux C0 hC0_caps hC0_body) hxC hB
      · have hCol_tor : x ∈ (G.stage2A j).torusMap l0 '' modelPuncturedTorus4D := by
          rcases hxCol with ⟨_, ⟨z, ⟨hzB, _⟩, rfl⟩, rfl⟩
          rw [hTor_eq]
          exact ⟨_, thinCollarModel4D_mem_torus hρ₂0 hρ₂_lt true hzB.1 hzB.2.1 hzB.2.2, rfl⟩
        rcases hB with (h1 | h2A) | h2B
        · exact Set.disjoint_left.mp (hS2A_torus_disj_other j l0) hCol_tor (Or.inl (Or.inl h1))
        · obtain ⟨j', hj'⟩ := mem_iUnion.mp h2A
          by_cases hjj : j' = j
          · subst hjj; exact Set.disjoint_left.mp hDisj_self hx hj'
          · exact Set.disjoint_left.mp (hS2A_torus_disj_other j l0) hCol_tor
              (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩)))
        · exact Set.disjoint_left.mp (hS2A_torus_disj_other j l0) hCol_tor (Or.inr h2B)
      · exact hxV.2 (Or.inr hB)
  have hCapBA_ext (j : Fin g₁) (l : Fin (S2B_thin j).toThickened.genus) :
      ∃ C : CInfFramedDisc ((S2B_thin j).toThickened.basisA l),
        (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          G.toEmbeddedCappedGrope4D.capsCarrier ∪ Stage2AndTori ∪ V2) ∧
        Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) BodyThin ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C.extMap (handleToEuc4 p)) ∘ C.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → C.core x = C.core y → (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.core p.1 = C.core p.2}.Finite := by
    let l0 : Fin (G.stage2B j).toThickened.genus := Fin.cast (hS2B_genus j) l
    have hl_eq : Fin.cast (hS2B_genus j).symm l0 = l := by ext; rfl
    have hb_eq : (S2B_ext j).toThickened.basisA l = (G.stage2B j).toThickened.basisA l0 := by
      rw [← hl_eq]; exact hS2B_basisA_eq j l0
    let C0 : CInfFramedDisc ((S2B_ext j).toThickened.basisA l) := hb_eq ▸ G.capBA j l0
    have hC0_props := cast_cinfDisc_props hb_eq (G.capBA j l0)
    have hC0_open_sub : C0.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        (G.capBA j l0).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hC0_props.1
    have hC0_range_sub : range C0.framing = range (G.capBA j l0).framing := hC0_props.2.1
    have hC0_caps : range C0.framing ⊆ G.toEmbeddedCappedGrope4D.capsCarrier := by
      rw [hC0_range_sub]; exact height2CapDisc_range_subset_caps G ⟨.inr j, .inl l0⟩
    have hC0_body : Disjoint (C0.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.toEmbeddedCappedGrope4D.bodyCarrier := by
      rw [hC0_open_sub]; exact G.cap_open_disjoint_body.2.2.1 j l0
    obtain ⟨C_ext, hOpen_sub, hDisj_self, hBij, hDpOpen, hFin⟩ :=
      CInfFramedDisc.exists_extendByRadialCollar (S2B_ext j) l false hρ₂0 hρ₂_lt
        (lamB j) (hlamB_cd j) (hlamB_lo j) (hlamB_hi j) (hlamB_bdy j) (hlamB_seam j)
        C0 (hC0_props.2.2.1 (G.cap_bij_fderiv.2.2.1 j l0))
        (hCap_open_disj_S2Bext j C0 hC0_caps hC0_body)
        (hC0_props.2.2.2.1 (G.cap_dp_open.2.2.1 j l0))
        (hC0_props.2.2.2.2 (G.cap_finite_dp.2.2.1 j l0))
        V2 hV2_open hV2_disjK (by rw [hb_eq]; exact hOrigCapBdy_sub_V2 ⟨.inr j, .inl l0⟩)
    have hTor_eq : (S2B_ext j).torusMap l = (G.stage2B j).torusMap l0 := by
      rw [← hl_eq]; exact hS2B_torus j l0
    refine ⟨C_ext, ?_, ?_, hBij, hDpOpen, hFin⟩
    · refine hOpen_sub.trans (union_subset (union_subset ?_ ?_) subset_union_right)
      · exact ((image_subset_range _ _).trans hC0_caps).trans (subset_union_left.trans subset_union_left)
      · refine (image_mono (image_mono inter_subset_left)).trans ?_
        rw [hTor_eq]
        exact ((torusMap_thinCollar_subset_thickening (G.stage2B j) l0 hρ₂0 hρ₂_lt false).trans
          ((subset_iUnion (fun i => (G.stage2B i).toThickened.thickening) j).trans
            (subset_union_right.trans subset_union_left))).trans (subset_union_right.trans subset_union_left)
    · rw [Set.disjoint_left]; intro x hx hB
      rcases hOpen_sub hx with (hxC | hxCol) | hxV
      · exact Set.disjoint_left.mp (hCap_open_disj_BodyThin_aux C0 hC0_caps hC0_body) hxC hB
      · have hCol_tor : x ∈ (G.stage2B j).torusMap l0 '' modelPuncturedTorus4D := by
          rcases hxCol with ⟨_, ⟨z, ⟨hzB, _⟩, rfl⟩, rfl⟩
          rw [hTor_eq]
          exact ⟨_, thinCollarModel4D_mem_torus hρ₂0 hρ₂_lt false hzB.1 hzB.2.1 hzB.2.2, rfl⟩
        rcases hB with (h1 | h2A) | h2B
        · exact Set.disjoint_left.mp (hS2B_torus_disj_other j l0) hCol_tor (Or.inl (Or.inl h1))
        · exact Set.disjoint_left.mp (hS2B_torus_disj_other j l0) hCol_tor (Or.inl (Or.inr h2A))
        · obtain ⟨j', hj'⟩ := mem_iUnion.mp h2B
          by_cases hjj : j' = j
          · subst hjj; exact Set.disjoint_left.mp hDisj_self hx hj'
          · exact Set.disjoint_left.mp (hS2B_torus_disj_other j l0) hCol_tor
              (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))
      · exact hxV.2 (Or.inr hB)
  have hCapBB_ext (j : Fin g₁) (l : Fin (S2B_thin j).toThickened.genus) :
      ∃ C : CInfFramedDisc ((S2B_thin j).toThickened.basisB l),
        (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          G.toEmbeddedCappedGrope4D.capsCarrier ∪ Stage2AndTori ∪ V2) ∧
        Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) BodyThin ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C.extMap (handleToEuc4 p)) ∘ C.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → C.core x = C.core y → (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.core p.1 = C.core p.2}.Finite := by
    let l0 : Fin (G.stage2B j).toThickened.genus := Fin.cast (hS2B_genus j) l
    have hl_eq : Fin.cast (hS2B_genus j).symm l0 = l := by ext; rfl
    have hb_eq : (S2B_ext j).toThickened.basisB l = (G.stage2B j).toThickened.basisB l0 := by
      rw [← hl_eq]; exact hS2B_basisB_eq j l0
    let C0 : CInfFramedDisc ((S2B_ext j).toThickened.basisB l) := hb_eq ▸ G.capBB j l0
    have hC0_props := cast_cinfDisc_props hb_eq (G.capBB j l0)
    have hC0_open_sub : C0.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        (G.capBB j l0).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hC0_props.1
    have hC0_range_sub : range C0.framing = range (G.capBB j l0).framing := hC0_props.2.1
    have hC0_caps : range C0.framing ⊆ G.toEmbeddedCappedGrope4D.capsCarrier := by
      rw [hC0_range_sub]; exact height2CapDisc_range_subset_caps G ⟨.inr j, .inr l0⟩
    have hC0_body : Disjoint (C0.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.toEmbeddedCappedGrope4D.bodyCarrier := by
      rw [hC0_open_sub]; exact G.cap_open_disjoint_body.2.2.2 j l0
    obtain ⟨C_ext, hOpen_sub, hDisj_self, hBij, hDpOpen, hFin⟩ :=
      CInfFramedDisc.exists_extendByRadialCollar (S2B_ext j) l true hρ₂0 hρ₂_lt
        (lamB j) (hlamB_cd j) (hlamB_lo j) (hlamB_hi j) (hlamB_bdy j) (hlamB_seam j)
        C0 (hC0_props.2.2.1 (G.cap_bij_fderiv.2.2.2 j l0))
        (hCap_open_disj_S2Bext j C0 hC0_caps hC0_body)
        (hC0_props.2.2.2.1 (G.cap_dp_open.2.2.2 j l0))
        (hC0_props.2.2.2.2 (G.cap_finite_dp.2.2.2 j l0))
        V2 hV2_open hV2_disjK (by rw [hb_eq]; exact hOrigCapBdy_sub_V2 ⟨.inr j, .inr l0⟩)
    have hTor_eq : (S2B_ext j).torusMap l = (G.stage2B j).torusMap l0 := by
      rw [← hl_eq]; exact hS2B_torus j l0
    refine ⟨C_ext, ?_, ?_, hBij, hDpOpen, hFin⟩
    · refine hOpen_sub.trans (union_subset (union_subset ?_ ?_) subset_union_right)
      · exact ((image_subset_range _ _).trans hC0_caps).trans (subset_union_left.trans subset_union_left)
      · refine (image_mono (image_mono inter_subset_left)).trans ?_
        rw [hTor_eq]
        exact ((torusMap_thinCollar_subset_thickening (G.stage2B j) l0 hρ₂0 hρ₂_lt true).trans
          ((subset_iUnion (fun i => (G.stage2B i).toThickened.thickening) j).trans
            (subset_union_right.trans subset_union_left))).trans (subset_union_right.trans subset_union_left)
    · rw [Set.disjoint_left]; intro x hx hB
      rcases hOpen_sub hx with (hxC | hxCol) | hxV
      · exact Set.disjoint_left.mp (hCap_open_disj_BodyThin_aux C0 hC0_caps hC0_body) hxC hB
      · have hCol_tor : x ∈ (G.stage2B j).torusMap l0 '' modelPuncturedTorus4D := by
          rcases hxCol with ⟨_, ⟨z, ⟨hzB, _⟩, rfl⟩, rfl⟩
          rw [hTor_eq]
          exact ⟨_, thinCollarModel4D_mem_torus hρ₂0 hρ₂_lt true hzB.1 hzB.2.1 hzB.2.2, rfl⟩
        rcases hB with (h1 | h2A) | h2B
        · exact Set.disjoint_left.mp (hS2B_torus_disj_other j l0) hCol_tor (Or.inl (Or.inl h1))
        · exact Set.disjoint_left.mp (hS2B_torus_disj_other j l0) hCol_tor (Or.inl (Or.inr h2A))
        · obtain ⟨j', hj'⟩ := mem_iUnion.mp h2B
          by_cases hjj : j' = j
          · subst hjj; exact Set.disjoint_left.mp hDisj_self hx hj'
          · exact Set.disjoint_left.mp (hS2B_torus_disj_other j l0) hCol_tor
              (Or.inr (mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))
      · exact hxV.2 (Or.inr hB)
  choose capAA' hAA_sub hAA_disj hAA_bij hAA_dp hAA_fin using hCapAA_ext
  choose capAB' hAB_sub hAB_disj hAB_bij hAB_dp hAB_fin using hCapAB_ext
  choose capBA' hBA_sub hBA_disj hBA_bij hBA_dp hBA_fin using hCapBA_ext
  choose capBB' hBB_sub hBB_disj hBB_bij hBB_dp hBB_fin using hCapBB_ext
  -- Package `G_thin : SmoothModelHeight2Grope4D b`:
  let G_thin : SmoothModelHeight2Grope4D b :=
    { stage1 := S1_thin
      stage2A := S2A_thin
      stage2B := S2B_thin
      stage2A_inter_stage1 := hS2A_thin_inter
      stage2B_inter_stage1 := hS2B_thin_inter
      stage2_pw_disjoint := hS2thin_pw
      capAA := capAA'
      capAB := capAB'
      capBA := capBA'
      capBB := capBB'
      cap_open_disjoint_body := ⟨hAA_disj, hAB_disj, hBA_disj, hBB_disj⟩
      cap_bij_fderiv := ⟨hAA_bij, hAB_bij, hBA_bij, hBB_bij⟩
      cap_dp_open := ⟨hAA_dp, hAB_dp, hBA_dp, hBB_dp⟩
      cap_finite_dp := ⟨hAA_fin, hAB_fin, hBA_fin, hBB_fin⟩ }
  -- Verify `capsCarrier` inclusion (never touching `G.stage1.baseMap`):
  have hStage2AndTori_sub_body : Stage2AndTori ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier :=
    union_subset (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
      (iUnion_subset fun j => sepHeight2_rootTorus_subset_body G j)
  have hS2thin_union_sub :
      (⋃ j : Fin g₁, (S2A_thin j).toThickened.thickening) ∪
      (⋃ j : Fin g₁, (S2B_thin j).toThickened.thickening) ⊆
        Stage2AndTori ∪ (U_body \ (Z_s1 ∪ G.toEmbeddedCappedGrope4D.capsCarrier)) := by
    refine union_subset (iUnion_subset fun j => (hS2A_thin_sub j).trans ((hS2A_sub j).trans ?_))
      (iUnion_subset fun j => (hS2B_thin_sub j).trans ((hS2B_sub j).trans ?_))
    · refine union_subset (union_subset ?_ ?_) ?_
      · exact ((subset_iUnion (fun i => (G.stage2A i).toThickened.thickening) j).trans
          (subset_union_left.trans subset_union_left)).trans subset_union_left
      · refine (subset_trans ?_ (subset_union_right.trans subset_union_left))
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact mem_iUnion.mpr ⟨j, thinCollarModel4D ρ₁ false z,
          thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz.1 hz.2.1 hz.2.2, rfl⟩
      · exact ((hV1_sub_U1base (.inl j)).trans (sdiff_subset_sdiff Subset.rfl subset_union_left)).trans
          subset_union_right
    · refine union_subset (union_subset ?_ ?_) ?_
      · exact ((subset_iUnion (fun i => (G.stage2B i).toThickened.thickening) j).trans
          (subset_union_right.trans subset_union_left)).trans subset_union_left
      · refine (subset_trans ?_ (subset_union_right.trans subset_union_left))
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact mem_iUnion.mpr ⟨j, thinCollarModel4D ρ₁ true z,
          thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz.1 hz.2.1 hz.2.2, rfl⟩
      · exact ((hV1_sub_U1base (.inr j)).trans (sdiff_subset_sdiff Subset.rfl subset_union_left)).trans
          subset_union_right
  have hCapsThin_sub : G_thin.toEmbeddedCappedGrope4D.capsCarrier ⊆
      G.toEmbeddedCappedGrope4D.capsCarrier ∪ Stage2AndTori ∪ (U_body \ Z_s2) := by
    have hOneCap {b_c : FramedDiskBoundary M K} (C : CInfFramedDisc b_c)
        (hO : C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          G.toEmbeddedCappedGrope4D.capsCarrier ∪ Stage2AndTori ∪ V2)
        (hB : range b_c.map ⊆
          (⋃ j : Fin g₁, (S2A_thin j).toThickened.thickening) ∪
          (⋃ j : Fin g₁, (S2B_thin j).toThickened.thickening)) :
        range C.framing ⊆ G.toEmbeddedCappedGrope4D.capsCarrier ∪ Stage2AndTori ∪ (U_body \ Z_s2) := by
      rintro _ ⟨p, rfl⟩
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · rcases hO ⟨p, hp, rfl⟩ with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h3.1, fun hZ => h3.2 (Or.inl hZ)⟩
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
        let qa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        have hmem := hS2thin_union_sub (hB ⟨qa, (C.agrees_boundary qa).symm⟩)
        rcases hmem with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨h2.1, fun hZ => h2.2 (Or.inl (hZs2_sub hZ))⟩
    refine union_subset (iUnion_subset fun j => union_subset ?_ ?_) (iUnion_subset fun j => union_subset ?_ ?_)
    · exact iUnion_subset fun l => hOneCap (capAA' j l) (hAA_sub j l)
        (((S2A_thin j).toThickened.basisA_subset l).trans
          ((subset_iUnion (fun i => (S2A_thin i).toThickened.thickening) j).trans subset_union_left))
    · exact iUnion_subset fun l => hOneCap (capAB' j l) (hAB_sub j l)
        (((S2A_thin j).toThickened.basisB_subset l).trans
          ((subset_iUnion (fun i => (S2A_thin i).toThickened.thickening) j).trans subset_union_left))
    · exact iUnion_subset fun l => hOneCap (capBA' j l) (hBA_sub j l)
        (((S2B_thin j).toThickened.basisA_subset l).trans
          ((subset_iUnion (fun i => (S2B_thin i).toThickened.thickening) j).trans subset_union_right))
    · exact iUnion_subset fun l => hOneCap (capBB' j l) (hBB_sub j l)
        (((S2B_thin j).toThickened.basisB_subset l).trans
          ((subset_iUnion (fun i => (S2B_thin i).toThickened.thickening) j).trans subset_union_right))
  -- Verify `carrier \ range b.map ⊆ U_amb`:
  have hCarThin_Uamb : G_thin.toEmbeddedCappedGrope4D.carrier \ range b.map ⊆ U_amb := by
    intro x ⟨hx, hxb⟩
    rcases G_thin.carrier_subset_body_union_caps_v2 hx with hB | hC
    · rcases hBodyThin_sub hB with hG | hU
      · exact hG_Uamb ⟨G.toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hG, hxb⟩
      · exact hUbody_sub hU.1
    · rcases hCapsThin_sub hC with (hGC | hGB) | hU
      · exact hG_Uamb ⟨G.toEmbeddedCappedGrope4D.capsCarrier_subset_carrier hGC, hxb⟩
      · exact hG_Uamb ⟨G.toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (hStage2AndTori_sub_body hGB), hxb⟩
      · exact hUbody_sub hU.1
  -- Verify `modelLinkAnnShell4D` disjointness from `BodyThin`:
  have hShell_disj_BodyThin (j : Fin g₁) :
      Disjoint (G.stage1.torusMap j '' modelLinkAnnShell4D) BodyThin := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hB
    rcases hB with (h1 | h2A) | h2B
    · have hv_gt : ρ₁ < ‖torusThickInvV w‖ := lt_of_lt_of_le hρ₁_lt hw.2.1
      rcases hw.1 with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, _⟩, rfl⟩
      have hv_le : ‖(v : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) hv_le).2.2] at hv_gt
      exact G.stage1.thinNormal_exposedShell_notMem ρ₁ hρ₁0 hρ₁1.le lam₁ hlam₁_cd hlam₁_lo
        hlam₁_hi hlam₁_bdy hlam₁_seam j hpunc hv_gt hv_le h1
    · obtain ⟨j', hj'⟩ := mem_iUnion.mp h2A
      rcases hS2A_sub j' (hS2A_thin_sub j' hj') with (hOrig | hCol) | hV
      · have hS1 : G.stage1.torusMap j w ∈ G.stage1.toThickened.thickening := by
          rw [G.stage1.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, w, hw.1, rfl⟩)
        have hpb : G.stage1.torusMap j w ∈ range (G.stage1.toThickened.basisA j').map := by
          rw [← G.stage2A_inter_stage1 j']; exact ⟨hOrig, hS1⟩
        exact (hK1_sub_U1base (.inl j') hpb).2 (Or.inr (mem_iUnion.mpr ⟨j, w, hw, rfl⟩))
      · rcases hCol with ⟨_, ⟨z, hz, rfl⟩, hEq⟩
        have htor' := thinCollarModel4D_mem_torus hρ₁0 hρ₁1 false hz.1 hz.2.1 hz.2.2
        have hjj : j' = j := by
          by_contra hne
          exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hne)
            ⟨_, htor', hEq⟩ ⟨w, hw.1, rfl⟩
        subst hjj
        have hEqW := G.stage1.injOn_torus j' htor' hw.1 hEq
        exact Set.disjoint_left.mp (modelLinkAnnShell4D_disjoint_thinCollarModel4D hρ₁0 hρ₁1 false)
          hw ⟨z, hz, hEqW⟩
      · exact (hV1_sub_U1base (.inl j') hV).2 (Or.inr (mem_iUnion.mpr ⟨j, w, hw, rfl⟩))
    · obtain ⟨j', hj'⟩ := mem_iUnion.mp h2B
      rcases hS2B_sub j' (hS2B_thin_sub j' hj') with (hOrig | hCol) | hV
      · have hS1 : G.stage1.torusMap j w ∈ G.stage1.toThickened.thickening := by
          rw [G.stage1.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, w, hw.1, rfl⟩)
        have hpb : G.stage1.torusMap j w ∈ range (G.stage1.toThickened.basisB j').map := by
          rw [← G.stage2B_inter_stage1 j']; exact ⟨hOrig, hS1⟩
        exact (hK1_sub_U1base (.inr j') hpb).2 (Or.inr (mem_iUnion.mpr ⟨j, w, hw, rfl⟩))
      · rcases hCol with ⟨_, ⟨z, hz, rfl⟩, hEq⟩
        have htor' := thinCollarModel4D_mem_torus hρ₁0 hρ₁1 true hz.1 hz.2.1 hz.2.2
        have hjj : j' = j := by
          by_contra hne
          exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hne)
            ⟨_, htor', hEq⟩ ⟨w, hw.1, rfl⟩
        subst hjj
        have hEqW := G.stage1.injOn_torus j' htor' hw.1 hEq
        exact Set.disjoint_left.mp (modelLinkAnnShell4D_disjoint_thinCollarModel4D hρ₁0 hρ₁1 true)
          hw ⟨z, hz, hEqW⟩
      · exact (hV1_sub_U1base (.inr j') hV).2 (Or.inr (mem_iUnion.mpr ⟨j, w, hw, rfl⟩))
  exact ⟨G_thin, lam₁, hlam₁_cd, hlam₁_lo, hlam₁_hi, hlam₁_bdy, hlam₁_seam,
    hlam₁_keep, rfl, hBodyThin_sub, hCapsThin_sub, hCarThin_Uamb,
    hOrigCapBdy_disj_BodyThin, hShell_disj_BodyThin⟩

end Height2ThinBody

/-! ## Part 3 — Full V3 Handoff Lifting & Obstruction Neutralization -/

section V3ThinBodyHandoff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

set_option maxHeartbeats 1600000 in
/-- **Full V3 Thin-Body Handoff Theorem (`P1BGeometricHandoffV3.exists_thinBodyHandoff`)**:
Given ANY V3 grope family `(G_W, Q)` (plus optional prepared transverse caps `Cgen`), constructs
a radially thinned grope family `G_W_thin` and lifted handoff `Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin`
satisfying ALL V3 geometric clearances AND directly neutralizing BOTH obstructions from
`NormalExit4D` and `FactoryClearance4D`:
1. Every original prepared cap `((Cgen k).cap i)` — including its FULL attaching boundary
   `‖u‖ = 1, ‖v‖ ≤ 1` — has `range ((Cgen k).cap i).disc.framing ⊆ sepSurgeryOpen Q_thin k`!
2. Every root linking-annulus shell `(G_W k).stage1.torusMap j '' modelLinkAnnShell4D` — and
   hence EVERY factory meridional attaching boundary `b_par i` — sits strictly inside
   `sepSurgeryOpen Q_thin k`! -/
theorem P1BGeometricHandoffV3.exists_thinBodyHandoff
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCapBody_cross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hNlf : LocallyFinite N₀)
    (Cgen : ∀ k, V3PreparedTransverseCaps Q k) :
    ∃ (G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin),
      (∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      Pairwise (fun k l => Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k l, k ≠ l → Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W_thin k).stage1.toThickened.intSet) ∧
      (∀ k, Q_thin.dual k = Q.dual k) ∧
      -- Neutralization of `NormalExit4D` on original boundaries:
      (∀ k (i : Height2CapIndex (G_W k)),
        range ((Cgen k).cap i).disc.framing ⊆ sepSurgeryOpen Q_thin k) ∧
      -- Neutralization of `FactoryClearance4D` on factory meridional shells:
      (∀ k (j : Fin (G_W k).stage1.toThickened.genus),
        (G_W k).stage1.torusMap j '' modelLinkAnnShell4D ⊆ sepSurgeryOpen Q_thin k) := by
  classical
  -- Step 1: Pairwise disjoint open body-neighborhoods `U_body k ⊆ interior (N₀ k) \ OG.obstacleWExt`:
  have hBody_lf : LocallyFinite (fun k : OG.κ => (G_W k).toEmbeddedCappedGrope4D.bodyCarrier) :=
    hNlf.subset fun k => (G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub k)
  let U_amb (k : OG.κ) : Set M := interior (N₀ k) ∩ OG.obstacleWExtᶜ
  have hUamb_open (k : OG.κ) : IsOpen (U_amb k) :=
    isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl
  have hUamb_K (k : OG.κ) : Disjoint (U_amb k) OG.obstacleW :=
    Set.disjoint_left.mpr fun _ hx hK => hx.2 (Or.inl hK)
  have hG_Uamb (k : OG.κ) : (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ U_amb k := by
    intro x hx
    exact ⟨hGW_int k hx, grope_nhd_sdiff_seam_subset_exterior OG N₀ hN₀_disj hN₀_outer hN₀_other k
      ⟨hGW_sub k hx.1, hx.2⟩⟩
  obtain ⟨U_body, hUbody_open, hUbody_sub, hBody_Ubody_inter, hUbody_disj_other, hUbody_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite
      (fun k => (G_W k).toEmbeddedCappedGrope4D.bodyCarrier) U_amb
      (fun k => (G_W k).isCompact_bodyCarrier_v2) hBody_lf hBody_pw hUamb_open
  have hBody_Ubody (k : OG.κ) : (G_W k).toEmbeddedCappedGrope4D.bodyCarrier \ range (OG.b_W k).map ⊆ U_body k :=
    fun x hx => hBody_Ubody_inter k ⟨hx.1, hG_Uamb k ⟨(G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hx.1, hx.2⟩⟩
  -- Step 2: Closed obstacles to exclude from `V1` and `V2`:
  let DualAll : Set M := ⋃ l : OG.κ, range (Q.dual l).framing
  have hDualAll_cl : IsClosed DualAll := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    exact (hNlf.subset fun l => (Q.dual_sub l).trans interior_subset).isClosed_iUnion
      fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed
  let ForeignCaps (k : OG.κ) : Set M :=
    ⋃ l : {l : OG.κ // l ≠ k}, (G_W l.1).toEmbeddedCappedGrope4D.capsCarrier
  have hForeignCaps_cl (k : OG.κ) : IsClosed (ForeignCaps k) :=
    ((hNlf.subset fun l => (G_W l).toEmbeddedCappedGrope4D.capsCarrier_subset_carrier.trans (hGW_sub l)).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l => (isCompact_capsCarrier_hb (G_W l.1)).isClosed
  let AllCgen : Set M :=
    ⋃ l : OG.κ, ⋃ i : Height2CapIndex (G_W l), range ((Cgen l).cap i).disc.framing
  have hAllCgen_cl : IsClosed AllCgen := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hlf_cgen : LocallyFinite (fun l : OG.κ => ⋃ i : Height2CapIndex (G_W l), range ((Cgen l).cap i).disc.framing) :=
      hNlf.subset fun l => iUnion_subset fun i => (Cgen l).cap_sub i
    exact hlf_cgen.isClosed_iUnion fun l =>
      isClosed_iUnion_of_finite fun i => (isCompact_range ((Cgen l).cap i).disc.framing.continuous).isClosed
  let Z_s1 (k : OG.κ) : Set M := DualAll ∪ ForeignCaps k ∪ AllCgen
  have hZs1_cl (k : OG.κ) : IsClosed (Z_s1 k) :=
    (hDualAll_cl.union (hForeignCaps_cl k)).union hAllCgen_cl
  have hDual_disj_s1 (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus) :
      Disjoint ((G_W k).stage1.torusMap j '' modelPuncturedTorus4D) DualAll :=
    disjoint_iUnion_right.mpr fun l => sepV3_rootTorus_disjoint_dual Q k l j
  have hZs1_disj (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus) :
      Disjoint (range ((G_W k).stage1.toThickened.basisA j).map) (Z_s1 k) ∧
      Disjoint (range ((G_W k).stage1.toThickened.basisB j).map) (Z_s1 k) := by
    have hTor_disj : Disjoint ((G_W k).stage1.torusMap j '' modelPuncturedTorus4D) (Z_s1 k) := by
      refine Disjoint.union_right (Disjoint.union_right (hDual_disj_s1 k j) ?_) ?_
      · exact disjoint_iUnion_right.mpr fun l =>
          ((hCapBody_cross l.1 k l.2).symm).mono_left (sepHeight2_rootTorus_subset_body (G_W k) j)
      · refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun i => ?_
        by_cases hlk : l = k
        · subst hlk
          rw [Set.disjoint_left]
          rintro x hxT ⟨p, rfl⟩
          have hxS1 : ((Cgen l).cap i).disc.framing p ∈ (G_W l).stage1.toThickened.thickening := by
            rw [(G_W l).stage1.thickening_eq]
            exact Or.inr (mem_iUnion.mpr ⟨j, hxT⟩)
          by_cases hp : (p.1 : Euc2) ∈ OpenD2
          · exact Set.disjoint_left.mp ((Cgen l).cap_open_body i l) ⟨p, hp, rfl⟩
              (Or.inl (Or.inl hxS1))
          · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
              (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
            let qa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
            exact Set.disjoint_left.mp (height2CapBoundary_disjoint_rootThickening (G_W l) i)
              ⟨qa, (((Cgen l).cap i).disc.agrees_boundary qa).symm⟩ hxS1
        · exact (((Cgen l).cap_foreign_body i k hlk).symm).mono_left
            (sepHeight2_rootTorus_subset_body (G_W k) j)
    exact ⟨hTor_disj.mono_left (((G_W k).stage1.basisA_subset_bdry j).trans sdiff_subset),
      hTor_disj.mono_left (((G_W k).stage1.basisB_subset_bdry j).trans sdiff_subset)⟩
  have hDual_disj_s2 (k : OG.κ) (i : Height2CapIndex (G_W k)) :
      Disjoint (range (height2CapBoundary (G_W k) i).map) DualAll := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hlk : l = k
    · subst hlk
      rcases i with ⟨j | j, _⟩
      · exact (Q.dual_higherA_clear l j).symm.mono_left (height2CapBoundary_subset_branch (G_W l) ⟨.inl j, _⟩)
      · exact (Q.dual_higherB_clear l j).symm.mono_left (height2CapBoundary_subset_branch (G_W l) ⟨.inr j, _⟩)
    · exact (Q.dual_foreign_body_clear l k hlk).symm.mono_left (height2CapBoundary_subset_body (G_W k) i)
  -- Step 3: For each `k : OG.κ`, define the compact puncture-free `K_keep k ⊆ ClosedD2`:
  let K_ann : Set Euc2 := {u : Euc2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hKann_cpt : IsCompact K_ann :=
    (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)
  let K_keep (k : OG.κ) : Set Euc2 :=
    closedBall (Q.hitBase k) (Q.patchRadius k) ∪ (Q.diskReparam k '' K_ann)
  have hKkeep_cpt (k : OG.κ) : IsCompact (K_keep k) :=
    (isCompact_closedBall _ _).union (hKann_cpt.image (Q.diskReparam k).continuous)
  have hKkeep_sub (k : OG.κ) : K_keep k ⊆ ClosedD2 := by
    refine union_subset ?_ ?_
    · intro u hu
      rw [mem_closedBall_zero_iff]
      have hd : ‖u - Q.hitBase k‖ ≤ Q.patchRadius k := by simpa [dist_eq_norm] using mem_closedBall.mp hu
      have htri := norm_add_le (u - Q.hitBase k) (Q.hitBase k)
      rw [sub_add_cancel] at htri
      linarith [Q.hit_room k]
    · rintro _ ⟨u, hu, rfl⟩
      rw [← Q.diskReparam_closed k]
      exact ⟨u, mem_closedBall_zero_iff.mpr hu.2, rfl⟩
  have hKkeep_avoid (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus) :
      ∀ u ∈ K_keep k, punctureRadius (G_W k).stage1.toThickened.genus <
        ‖u - punctureCenter (G_W k).stage1.toThickened.genus j‖ := by
    rintro u (hB | ⟨w, hw, rfl⟩)
    · have hd : ‖u - Q.hitBase k‖ ≤ Q.patchRadius k := by simpa [dist_eq_norm] using mem_closedBall.mp hB
      have htri := norm_add_le (Q.hitBase k - u) (u - punctureCenter (G_W k).stage1.toThickened.genus j)
      rw [sub_add_sub_cancel, norm_sub_rev (Q.hitBase k) u] at htri
      linarith [Q.hit_avoids_punctures k j]
    · let p : outerCollarAnnulus :=
        ⟨(⟨(1 / 2 : ℝ) • w, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith [hw.2])⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩),
          by
            change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • w‖
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith [hw.1]⟩
      have hp_le : ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 := by
        change ‖(1 / 2 : ℝ) • w‖ ≤ 1 / 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith [hw.2]
      have h2p : (2 : ℝ) • p.1.1.1 = w := by
        change (2 : ℝ) • ((1 / 2 : ℝ) • w) = w; rw [smul_smul]; norm_num
      have hc := Q.collar_inward_clear_punctures k p hp_le j
      rwa [h2p] at hc
  -- Step 4: Apply `SmoothModelHeight2Grope4D.exists_thinBody` with `ρ₁ = 1/4`, `ρ₂ = 1/4` at every `k`:
  have hThin (k : OG.κ) :=
    (G_W k).exists_thinBody (ρ₁ := 1 / 4) (ρ₂ := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (K_keep k) (hKkeep_cpt k) (hKkeep_sub k) (hKkeep_avoid k)
      (U_amb k) (hUamb_open k) (hUamb_K k) (hG_Uamb k)
      (U_body k) (hUbody_open k) (hUbody_sub k) (hBody_Ubody k)
      (Z_s1 k) (hZs1_cl k) (hZs1_disj k)
      DualAll hDualAll_cl (subset_union_left.trans subset_union_left) (hDual_disj_s2 k)
  choose G_W_thin lam₁ hlam₁_cd hlam₁_lo hlam₁_hi hlam₁_bdy hlam₁_seam hlam₁_keep
    hStage1_eq hBody_sub hCaps_sub hCar_Uamb hOrigCapBdy_disj hShell_disj using hThin
  -- Useful `stage1` baseMap agreement lemmas:
  have hBase_eq_of_keep (k : OG.κ) {u v : Euc2} (hu : u ∈ K_keep k) :
      (G_W_thin k).stage1.baseMap (euc2ProdToEuc4 (u, v)) =
        (G_W k).stage1.baseMap (euc2ProdToEuc4 (u, v)) := by
    rw [hStage1_eq k]
    change (G_W k).stage1.baseMap (baseNormalScale4D (lam₁ k) (euc2ProdToEuc4 (u, v))) = _
    simp [baseNormalScale4D, euc4ToEuc2Prod_euc2ProdToEuc4, hlam₁_keep k u hu]
  have hBase_zero_eq (k : OG.κ) (u : Euc2) :
      (G_W_thin k).stage1.baseMap (euc2ProdToEuc4 (u, 0)) =
        (G_W k).stage1.baseMap (euc2ProdToEuc4 (u, 0)) := by
    rw [hStage1_eq k]
    change (G_W k).stage1.baseMap (baseNormalScale4D (lam₁ k) (euc2ProdToEuc4 (u, 0))) = _
    simp [baseNormalScale4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hCore1_eq (k : OG.κ) :
      (G_W_thin k).stage1.toThickened.coreSurface = (G_W k).stage1.toThickened.coreSurface := by
    rw [hStage1_eq k]; rfl
  have hGenus1_eq (k : OG.κ) :
      (G_W_thin k).stage1.toThickened.genus = (G_W k).stage1.toThickened.genus := by
    rw [hStage1_eq k]; rfl
  have hPuncRad1_eq (k : OG.κ) :
      punctureRadius (G_W_thin k).stage1.toThickened.genus =
        punctureRadius (G_W k).stage1.toThickened.genus :=
    congrArg punctureRadius (hGenus1_eq k)
  -- Basic geometric properties of `G_W_thin`:
  have hThin_int (k : OG.κ) :
      (G_W_thin k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k) :=
    (hCar_Uamb k).trans inter_subset_left
  have hThin_sub (k : OG.κ) : (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k := by
    intro x hx
    by_cases hxb : x ∈ range (OG.b_W k).map
    · exact hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
        (Or.inl (Or.inl ((G_W k).stage1.toThickened.bdry_subset hxb))))
    · exact interior_subset (hThin_int k ⟨hx, hxb⟩)
  have hThin_body_pw : Pairwise (fun k l => Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) := by
    intro k l hkl
    refine Disjoint.mono (hBody_sub k) (hBody_sub l) ?_
    refine Disjoint.union_left (Disjoint.union_right (hBody_pw hkl) ?_) (Disjoint.union_right ?_ ?_)
    · exact ((hUbody_disj_other l k hkl.symm).symm).mono_right sdiff_subset
    · exact (hUbody_disj_other k l hkl).mono_left sdiff_subset
    · exact (hUbody_pw hkl).mono sdiff_subset sdiff_subset
  have hThin_capBody_cross (k l : OG.κ) (hkl : k ≠ l) :
      Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier := by
    have hS2T_sub_body :
        ((⋃ j : Fin (G_W k).stage1.toThickened.genus, ((G_W k).stage2A j).toThickened.thickening) ∪
          (⋃ j : Fin (G_W k).stage1.toThickened.genus, ((G_W k).stage2B j).toThickened.thickening) ∪
          (⋃ j : Fin (G_W k).stage1.toThickened.genus, (G_W k).stage1.torusMap j '' modelPuncturedTorus4D)) ⊆
          (G_W k).toEmbeddedCappedGrope4D.bodyCarrier :=
      union_subset (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
        (iUnion_subset fun j => sepHeight2_rootTorus_subset_body (G_W k) j)
    refine Disjoint.mono (hCaps_sub k) (hBody_sub l) ?_
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · refine Disjoint.union_right (hCapBody_cross k l hkl) ?_
      rw [Set.disjoint_left]; intro x hxC hUl
      exact hUl.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨k, hkl⟩, hxC⟩))))
    · exact (Disjoint.union_right (hBody_pw hkl)
        (((hUbody_disj_other l k hkl.symm).symm).mono_right sdiff_subset)).mono_left hS2T_sub_body
    · exact Disjoint.union_right ((hUbody_disj_other k l hkl).mono_left sdiff_subset)
        ((hUbody_pw hkl).mono sdiff_subset sdiff_subset)
  have hThin_inner (k : OG.κ) :
      (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (G_W_thin k).stage1.toThickened.intSet := by
    rintro _ ⟨p, hp, rfl⟩
    have hp_lo : 1 / 4 < ‖(p.1.1 : Euc2)‖ := hp.1
    have hp_hi : ‖(p.1.1 : Euc2)‖ < 1 / 2 := hp.2.1
    have hp_v : (p.1.2 : Euc2) ∈ OpenD2 := mem_ball_zero_iff.mpr hp.2.2
    rw [Q.collar_inward_match k p hp_hi.le]
    let w : Euc2 := (2 : ℝ) • p.1.1.1
    have hw_ann : w ∈ K_ann := by
      refine ⟨?_, ?_⟩
      · change 1 / 2 ≤ ‖(2 : ℝ) • p.1.1.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
      · change ‖(2 : ℝ) • p.1.1.1‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    have hw_lt1 : ‖w‖ < 1 := by
      change ‖(2 : ℝ) • p.1.1.1‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    let u : Euc2 := Q.diskReparam k w
    have hu_keep : u ∈ K_keep k := Or.inr ⟨w, hw_ann, rfl⟩
    have hu_cl : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp (hKkeep_sub k hu_keep)
    have hu_lt1 : ‖u‖ < 1 := lt_of_le_of_ne hu_cl fun hEq => by
      have hu_bdy : u ∈ BoundaryS1 := mem_sphere_zero_iff_norm.mpr hEq
      have hfix := Q.diskReparam_boundary k u hu_bdy
      have hEqw : w = u := (Q.diskReparam k).injective hfix.symm
      rw [← hEqw] at hEq; linarith
    rw [← hBase_eq_of_keep k hu_keep, (G_W_thin k).stage1.intSet_eq]
    left; left
    let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_cl⟩, p.1.2)
    refine ⟨handleToEuc4 q, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hu_lt1, hp_v⟩, ?_⟩, rfl⟩, rfl⟩
    intro j
    rw [punctureCenter_cast (hGenus1_eq k) j, hPuncRad1_eq k]
    exact Q.collar_inward_clear_punctures k p hp_hi.le (Fin.cast (hGenus1_eq k) j)
  -- Step 5: Lift `Q` to `Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin`:
  have hStage2A_disj_dual (k : OG.κ) (j : Fin (G_W_thin k).stage1.toThickened.genus) :
      Disjoint (range (Q.dual k).framing) ((G_W_thin k).stage2A j).toThickened.thickening := by
    have hsub : ((G_W_thin k).stage2A j).toThickened.thickening ⊆
        (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier :=
      (subset_iUnion (fun i => ((G_W_thin k).stage2A i).toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left)
    -- Any point in `stage2A_thin` lies in `G_W.bodyCarrier ∪ (U_body \ Z_s1)`.
    -- Wait: if it is in `G_W.bodyCarrier`, could it be in `G_W.stage1.baseMap`?
    -- Check: `stage2A_thin ∩ stage1_thin = range (stage1_thin.basisA j)` (on torus!),
    -- and `stage2A_thin ⊆ stage2A_orig ∪ stage1.torusMap ∪ V1` — NONE of these meet `Q.dual k`!
    -- Even simpler: `stage2A_thin` is disjoint from `Q.dual k` if `stage2A_thin ∩ stage1.baseMap = ∅`?
    -- Actually check directly: `Q.dual k` avoids `G_W.bodyCarrier` OUTSIDE `Q.patch k` (`dual_outside_patch_clear`),
    -- and INSIDE `Q.patch k`, `(Q.dual k).framing (Q.patch k u, v) = (G_W_thin k).stage1.baseMap (hitBase + patchRadius • v, u)`
    -- which is in `S1_thin.baseMap` strictly away from punctures, hence disjoint from `S1_thin.torusMap` AND from `S2A_thin`!
    rw [Set.disjoint_left]; rintro x ⟨⟨p1, p2⟩, rfl⟩ hx2
    by_cases hp : p1 ∈ range (Q.patch k)
    · obtain ⟨u, hu⟩ := hp
      have hEq : (Q.dual k).framing (p1, p2) =
          (G_W_thin k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • p2.1, u.1)) := by
        rw [← hu, Q.product_patch k u p2]
        exact (hBase_eq_of_keep k (Or.inl (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Q.patchRadius_pos k)]
          exact mul_le_of_le_one_right (Q.patchRadius_pos k).le (mem_closedBall_zero_iff.mp p2.2)))).symm
      have ha := Q.patchBase_strict k p2
      let a := Q.hitBase k + Q.patchRadius k • p2.1
      let w : StandardHandle := (⟨a, mem_closedBall_zero_iff.mpr ha.1.le⟩, u)
      have hw : w ∈ puncturedDiscBase (G_W_thin k).stage1.toThickened.genus (G_W_thin k).stage1.genus_pos := by
        intro l
        change punctureRadius (G_W_thin k).stage1.toThickened.genus ≤
          ‖a - punctureCenter (G_W_thin k).stage1.toThickened.genus l‖
        rw [punctureCenter_cast (hGenus1_eq k) l, hPuncRad1_eq k]
        exact (ha.2 (Fin.cast (hGenus1_eq k) l)).le
      have hx1 : (Q.dual k).framing (p1, p2) ∈ (G_W_thin k).stage1.toThickened.thickening := by
        rw [(G_W_thin k).stage1.thickening_eq]
        exact Or.inl ⟨handleToEuc4 w, ⟨w, hw, rfl⟩, hEq.symm⟩
      have hx_b : (Q.dual k).framing (p1, p2) ∈ range ((G_W_thin k).stage1.toThickened.basisA j).map := by
        rw [← (G_W_thin k).stage2A_inter_stage1 j]; exact ⟨hx2, hx1⟩
      have hx_tor : (Q.dual k).framing (p1, p2) ∈ (G_W_thin k).stage1.torusMap j '' modelPuncturedTorus4D :=
        ((G_W_thin k).stage1.basisA_subset_bdry j hx_b).1
      have hmem : (Q.dual k).framing (p1, p2) ∈
          ((G_W_thin k).stage1.baseMap '' (handleToEuc4 '' puncturedDiscBase (G_W_thin k).stage1.toThickened.genus
            (G_W_thin k).stage1.genus_pos)) ∩
          ((G_W_thin k).stage1.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 w, ⟨w, hw, rfl⟩, hEq.symm⟩, hx_tor⟩
      rw [(G_W_thin k).stage1.base_inter_torus j] at hmem
      obtain ⟨_, ⟨q, hqS, rfl⟩, hqEq⟩ := hmem
      have hqw := isEmbedding_handleToEuc4.injective
        ((G_W_thin k).stage1.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase _ j hqS, rfl⟩
          ⟨w, hw, rfl⟩ (hqEq.trans hEq))
      subst q
      have hstrict : punctureRadius (G_W_thin k).stage1.toThickened.genus <
          ‖(w.1 : Euc2) - punctureCenter (G_W_thin k).stage1.toThickened.genus j‖ := by
        rw [punctureCenter_cast (hGenus1_eq k) j, hPuncRad1_eq k]
        exact ha.2 (Fin.cast (hGenus1_eq k) j)
      exact (ne_of_lt hstrict) hqS.symm
    · rcases hBody_sub k (hsub hx2) with hG | hU
      · exact Set.disjoint_left.mp (Q.dual_outside_patch_clear k) ⟨(p1, p2), hp, rfl⟩ hG
      · exact hU.2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, (p1, p2), rfl⟩))))
  have hStage2B_disj_dual (k : OG.κ) (j : Fin (G_W_thin k).stage1.toThickened.genus) :
      Disjoint (range (Q.dual k).framing) ((G_W_thin k).stage2B j).toThickened.thickening := by
    have hsub : ((G_W_thin k).stage2B j).toThickened.thickening ⊆
        (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier :=
      (subset_iUnion (fun i => ((G_W_thin k).stage2B i).toThickened.thickening) j).trans subset_union_right
    rw [Set.disjoint_left]; rintro x ⟨⟨p1, p2⟩, rfl⟩ hx2
    by_cases hp : p1 ∈ range (Q.patch k)
    · obtain ⟨u, hu⟩ := hp
      have hEq : (Q.dual k).framing (p1, p2) =
          (G_W_thin k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • p2.1, u.1)) := by
        rw [← hu, Q.product_patch k u p2]
        exact (hBase_eq_of_keep k (Or.inl (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Q.patchRadius_pos k)]
          exact mul_le_of_le_one_right (Q.patchRadius_pos k).le (mem_closedBall_zero_iff.mp p2.2)))).symm
      have ha := Q.patchBase_strict k p2
      let a := Q.hitBase k + Q.patchRadius k • p2.1
      let w : StandardHandle := (⟨a, mem_closedBall_zero_iff.mpr ha.1.le⟩, u)
      have hw : w ∈ puncturedDiscBase (G_W_thin k).stage1.toThickened.genus (G_W_thin k).stage1.genus_pos := by
        intro l
        change punctureRadius (G_W_thin k).stage1.toThickened.genus ≤
          ‖a - punctureCenter (G_W_thin k).stage1.toThickened.genus l‖
        rw [punctureCenter_cast (hGenus1_eq k) l, hPuncRad1_eq k]
        exact (ha.2 (Fin.cast (hGenus1_eq k) l)).le
      have hx1 : (Q.dual k).framing (p1, p2) ∈ (G_W_thin k).stage1.toThickened.thickening := by
        rw [(G_W_thin k).stage1.thickening_eq]
        exact Or.inl ⟨handleToEuc4 w, ⟨w, hw, rfl⟩, hEq.symm⟩
      have hx_b : (Q.dual k).framing (p1, p2) ∈ range ((G_W_thin k).stage1.toThickened.basisB j).map := by
        rw [← (G_W_thin k).stage2B_inter_stage1 j]; exact ⟨hx2, hx1⟩
      have hx_tor : (Q.dual k).framing (p1, p2) ∈ (G_W_thin k).stage1.torusMap j '' modelPuncturedTorus4D :=
        ((G_W_thin k).stage1.basisB_subset_bdry j hx_b).1
      have hmem : (Q.dual k).framing (p1, p2) ∈
          ((G_W_thin k).stage1.baseMap '' (handleToEuc4 '' puncturedDiscBase (G_W_thin k).stage1.toThickened.genus
            (G_W_thin k).stage1.genus_pos)) ∩
          ((G_W_thin k).stage1.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 w, ⟨w, hw, rfl⟩, hEq.symm⟩, hx_tor⟩
      rw [(G_W_thin k).stage1.base_inter_torus j] at hmem
      obtain ⟨_, ⟨q, hqS, rfl⟩, hqEq⟩ := hmem
      have hqw := isEmbedding_handleToEuc4.injective
        ((G_W_thin k).stage1.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase _ j hqS, rfl⟩
          ⟨w, hw, rfl⟩ (hqEq.trans hEq))
      subst q
      have hstrict : punctureRadius (G_W_thin k).stage1.toThickened.genus <
          ‖(w.1 : Euc2) - punctureCenter (G_W_thin k).stage1.toThickened.genus j‖ := by
        rw [punctureCenter_cast (hGenus1_eq k) j, hPuncRad1_eq k]
        exact ha.2 (Fin.cast (hGenus1_eq k) j)
      exact (ne_of_lt hstrict) hqS.symm
    · rcases hBody_sub k (hsub hx2) with hG | hU
      · exact Set.disjoint_left.mp (Q.dual_outside_patch_clear k) ⟨(p1, p2), hp, rfl⟩ hG
      · exact hU.2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, (p1, p2), rfl⟩))))
  have hDual_caps_thin (k l : OG.κ) :
      Disjoint (range (Q.dual k).framing) (G_W_thin l).toEmbeddedCappedGrope4D.capsCarrier := by
    refine Disjoint.mono_right (hCaps_sub l) (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    · exact Q.dual_caps_clear k l
    · by_cases hkl : k = l
      · subst hkl
        refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
        · exact disjoint_iUnion_right.mpr fun j => Q.dual_higherA_clear k j
        · exact disjoint_iUnion_right.mpr fun j => Q.dual_higherB_clear k j
        · exact disjoint_iUnion_right.mpr fun j => (sepV3_rootTorus_disjoint_dual Q k k j).symm
      · have hS2T_sub_body :
            ((⋃ j : Fin (G_W l).stage1.toThickened.genus, ((G_W l).stage2A j).toThickened.thickening) ∪
              (⋃ j : Fin (G_W l).stage1.toThickened.genus, ((G_W l).stage2B j).toThickened.thickening) ∪
              (⋃ j : Fin (G_W l).stage1.toThickened.genus, (G_W l).stage1.torusMap j '' modelPuncturedTorus4D)) ⊆
              (G_W l).toEmbeddedCappedGrope4D.bodyCarrier :=
          union_subset (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
            (iUnion_subset fun j => sepHeight2_rootTorus_subset_body (G_W l) j)
        exact (Q.dual_foreign_body_clear k l hkl).mono_right hS2T_sub_body
    · rw [Set.disjoint_left]; intro x hxD hU
      exact hU.2 (mem_iUnion.mpr ⟨k, hxD⟩)
  let Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin :=
    { dual := Q.dual
      dual_regular := Q.dual_regular
      dual_sub := Q.dual_sub
      hitBase := Q.hitBase
      hitSphere := Q.hitSphere
      patchRadius := Q.patchRadius
      patchRadius_pos := Q.patchRadius_pos
      hit_room := Q.hit_room
      hit_avoids_punctures := fun k j => by
        rw [punctureCenter_cast (hGenus1_eq k) j, hPuncRad1_eq k]
        exact Q.hit_avoids_punctures k (Fin.cast (hGenus1_eq k) j)
      patch := Q.patch
      patch_embedding := Q.patch_embedding
      patch_center := Q.patch_center
      product_patch := fun k u v => by
        rw [Q.product_patch k u v]
        exact (hBase_eq_of_keep k (Or.inl (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Q.patchRadius_pos k)]
          exact mul_le_of_le_one_right (Q.patchRadius_pos k).le (mem_closedBall_zero_iff.mp v.2)))).symm
      hit_eq := fun k => by rw [hBase_zero_eq k]; exact Q.hit_eq k
      hit_unique := fun k => by rw [hCore1_eq k]; exact Q.hit_unique k
      hit_preimage_unique := fun k u hu => Q.hit_preimage_unique k u (by rwa [← hCore1_eq k])
      hit_transverse := fun k => by
        have hfun : (fun z : Euc2 => (G_W_thin k).stage1.baseMap (euc2ProdToEuc4 (z, 0))) =
            (fun z : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (z, 0))) := funext (hBase_zero_eq k)
        rw [hfun]; exact Q.hit_transverse k
      hit_sign := fun k => by
        have hfun : (fun z : Euc2 => (G_W_thin k).stage1.baseMap (euc2ProdToEuc4 (z, 0))) =
            (fun z : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (z, 0))) := funext (hBase_zero_eq k)
        rw [hfun]; exact Q.hit_sign k
      dual_outside_patch_clear := fun k => by
        refine Disjoint.mono_right (hBody_sub k) (Disjoint.union_right (Q.dual_outside_patch_clear k) ?_)
        rw [Set.disjoint_left]; rintro x ⟨p, _, rfl⟩ hU
        exact hU.2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, p, rfl⟩))))
      dual_higherA_clear := hStage2A_disj_dual
      dual_higherB_clear := hStage2B_disj_dual
      dual_foreign_body_clear := fun k l hkl => by
        refine Disjoint.mono_right (hBody_sub l) (Disjoint.union_right (Q.dual_foreign_body_clear k l hkl) ?_)
        rw [Set.disjoint_left]; intro x hxD hU
        exact hU.2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, hxD⟩))))
      dual_caps_clear := hDual_caps_thin
      dual_protected_collar_clear := Q.dual_protected_collar_clear
      collarDomain := Q.collarDomain
      collarExt := Q.collarExt
      collarDomain_open := Q.collarDomain_open
      collarDomain_contains := Q.collarDomain_contains
      collarExt_smooth := Q.collarExt_smooth
      collarExt_regular := Q.collarExt_regular
      collarExt_eq := Q.collarExt_eq
      diskReparam := Q.diskReparam
      diskReparam_cd := Q.diskReparam_cd
      diskReparam_inv_cd := Q.diskReparam_inv_cd
      diskReparam_closed := Q.diskReparam_closed
      diskReparam_boundary := Q.diskReparam_boundary
      collar_inward_match := fun k p hp => by
        rw [Q.collar_inward_match k p hp]
        refine (hBase_eq_of_keep k (Or.inr ⟨(2 : ℝ) • p.1.1.1, ⟨?_, ?_⟩, rfl⟩)).symm
        · have hp_lo : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := p.2
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
      collar_inward_clear_punctures := fun k p hp j => by
        rw [punctureCenter_cast (hGenus1_eq k) j, hPuncRad1_eq k]
        exact Q.collar_inward_clear_punctures k p hp (Fin.cast (hGenus1_eq k) j) }
  -- Step 6: Prove both obstruction neutralizations inside `sepSurgeryOpen Q_thin k`!
  have hN0_band (k : OG.κ) : N₀ k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) :=
    small_set_subset_sepShellBand (hN₀_small k) (hGW_sub k (sepGropeAnchor_mem_carrier G_W k))
  have hOrigCap_in_open (k : OG.κ) (i : Height2CapIndex (G_W k)) :
      range ((Cgen k).cap i).disc.framing ⊆ sepSurgeryOpen Q_thin k := by
    rintro x ⟨p, rfl⟩
    have hxFull : ((Cgen k).cap i).disc.framing p ∈ range ((Cgen k).cap i).disc.framing := ⟨p, rfl⟩
    have hxN : ((Cgen k).cap i).disc.framing p ∈ N₀ k := (Cgen k).cap_sub i hxFull
    have hxExt : ((Cgen k).cap i).disc.framing p ∈ OG.obstacleWExtᶜ := by
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact (Cgen k).cap_open_ext i ⟨p, hp, rfl⟩
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
        let qa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        have hb : ((Cgen k).cap i).disc.framing p ∈ range (height2CapBoundary (G_W k) i).map :=
          ⟨qa, (((Cgen k).cap i).disc.agrees_boundary qa).symm⟩
        exact grope_nhd_sdiff_seam_subset_exterior OG N₀ hN₀_disj hN₀_outer hN₀_other k
          ⟨hxN, fun h => Set.disjoint_left.mp (height2CapBoundary_disjoint_rootThickening (G_W k) i)
            hb ((G_W k).stage1.toThickened.bdry_subset h)⟩
    refine ⟨⟨hN0_band k hxN, hxExt⟩, ?_⟩
    rintro (hB | hD)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hB
      by_cases hlk : l = k
      · subst hlk
        by_cases hp : (p.1 : Euc2) ∈ OpenD2
        · rcases hBody_sub l hl with hG | hU
          · exact Set.disjoint_left.mp ((Cgen l).cap_open_body i l) ⟨p, hp, rfl⟩ hG
          · exact hU.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨i, hxFull⟩⟩)))
        · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
          let qa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
          exact Set.disjoint_left.mp (hOrigCapBdy_disj l i)
            ⟨qa, (((Cgen l).cap i).disc.agrees_boundary qa).symm⟩ hl
      · rcases hBody_sub l hl with hG | hU
        · exact Set.disjoint_left.mp ((Cgen k).cap_foreign_body i l (fun h => hlk h.symm)) hxFull hG
        · exact hU.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, hxFull⟩⟩)))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hD
      exact Set.disjoint_left.mp ((Cgen k).cap_dual i l) hxFull hl
  have hShell_in_open (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus) :
      (G_W k).stage1.torusMap j '' modelLinkAnnShell4D ⊆ sepSurgeryOpen Q_thin k := by
    rintro _ ⟨w, hw, rfl⟩
    have hxTor : (G_W k).stage1.torusMap j w ∈ (G_W k).stage1.torusMap j '' modelPuncturedTorus4D :=
      ⟨w, hw.1, rfl⟩
    have hxBody : (G_W k).stage1.torusMap j w ∈ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier :=
      sepHeight2_rootTorus_subset_body (G_W k) j hxTor
    have hxN : (G_W k).stage1.torusMap j w ∈ N₀ k :=
      hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hxBody)
    have hxExt : (G_W k).stage1.torusMap j w ∈ OG.obstacleWExtᶜ :=
      grope_nhd_sdiff_seam_subset_exterior OG N₀ hN₀_disj hN₀_outer hN₀_other k
        ⟨hxN, fun h => Set.disjoint_left.mp (torusMap_disjoint_bdy (G_W k).stage1 j) hxTor h⟩
    refine ⟨⟨hN0_band k hxN, hxExt⟩, ?_⟩
    rintro (hB | hD)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hB
      by_cases hlk : l = k
      · subst hlk
        exact Set.disjoint_left.mp (hShell_disj l j) ⟨w, hw, rfl⟩ hl
      · rcases hBody_sub l hl with hG | hU
        · exact Set.disjoint_left.mp (hBody_pw (fun h => hlk h.symm)) hxBody hG
        · exact Set.disjoint_left.mp (hUbody_disj_other l k hlk) hU.1 hxBody
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hD
      exact Set.disjoint_left.mp (sepV3_rootTorus_disjoint_dual Q k l j) hxTor hl
  exact ⟨G_W_thin, Q_thin, hThin_sub, hThin_int, hThin_body_pw, hThin_capBody_cross,
    hThin_inner, fun _ => rfl, hOrigCap_in_open, hShell_in_open⟩

/-- **Direct Neutralization of `FactoryClearance4D` (`thinBody_factorySeam_subset_surgeryOpen`)**:
For every factory parallel copy `(b_par i, T i, D i)` of the original grope `(G_W k)`,
the attaching meridional seam `range (b_par i).map` AND the open cap carrier
`openCapsCarrier (T i)` sit **100% strictly inside `sepSurgeryOpen Q_thin k`**!
This directly neutralizes `sepHeight2_factoryGuide_boundary_in_body` and
`sepHeight2_no_retained_factorySeam` from `OAI_SwarmSep_FiniteBodySurgery4D`. -/
theorem thinBody_factorySeam_subset_surgeryOpen
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hShell_in_open : ∀ k (j : Fin (G_W k).stage1.toThickened.genus),
      (G_W k).stage1.torusMap j '' modelLinkAnnShell4D ⊆ sepSurgeryOpen Q_thin k)
    (k : OG.κ) (N : Set M)
    (hFactory : HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 N)
    (j : Fin (G_W k).stage1.toThickened.genus) (m : ℕ) :
    ∃ (b_par : Fin m → FramedDiskBoundary M OG.obstacleW)
      (T : ∀ i, SmoothModelGrope4D (b_par i) 1)
      (D : ∀ i, SmoothCap4D (b_par i)),
      Pairwise (fun i l => Disjoint (SmoothModelGrope4D.bodyCarrier (h := 1) (T i))
        (SmoothModelGrope4D.bodyCarrier (h := 1) (T l))) ∧
      Pairwise (fun i l => Disjoint (range (D i).disc.framing) (range (D l).disc.framing)) ∧
      (∀ i, SmoothModelGrope4D.carrier (h := 1) (T i) ⊆ N) ∧
      (∀ i, range (D i).disc.framing ⊆ N) ∧
      (∀ i, range (b_par i).map ⊆ sepSurgeryOpen Q_thin k) := by
  let G := G_W k
  obtain ⟨α, ρ, hα0, hα, hρ0, hρ, T₀, _, _, _, _,
    β, s, hβ, hs0, hs32, T, D, _, _, _, _, hTpw, hDpw, hTN, hDN⟩ := hFactory j m
  let hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 1)).trans (by norm_num)
  let b_link := linkAnnMeridBdry G.stage1 j hα0 hα16 hρ0 hρ
  let b_par (i : Fin m) := b_link.subDisc
    (((hβ i).trans (gropeShiftBound_le_200 1)).trans (by norm_num)) hs0 hs32
  refine ⟨b_par, T, D, hTpw, hDpw, hTN, hDN, fun i => ?_⟩
  have hsub_link : range (b_par i).map ⊆ range b_link.map :=
    range_subDisc_subset_hb b_link _ hs0 hs32
  have hlink_shell : range b_link.map ⊆ G.stage1.torusMap j '' modelLinkAnnShell4D := by
    rintro _ ⟨p, rfl⟩
    exact ⟨modelLinkingAnnulus4D α ρ (mobiusPants4D (handleToEuc4 p.1)),
      modelLinkingAnnulus4D_mobius_mem_shell hα0 hα16 hρ0 hρ p, rfl⟩
  exact hsub_link.trans (hlink_shell.trans (hShell_in_open k j))

end V3ThinBodyHandoff

/-! ## Part 4 — Unconditional Bridge from Thinned `V3BalancedCoreCaps_v2` to Frozen `hP1B_v3` -/

section FrozenBridge

/-- **Body-Thinning Reduction for Frontier #4 (`hP1B_v3_of_thinBody_v2`)**:
If ANY producer constructs `∃ N_sep, Nonempty (V3BalancedCoreCaps_v2 Q_thin N_sep)` on the
radially thinned handoff `(G_W_thin, Q_thin)` (which enjoys the exposed normal shells
`range ((Cgen k).cap i).disc.framing ⊆ sepSurgeryOpen Q_thin k` and
`(G_W k).stage1.torusMap j '' modelLinkAnnShell4D ⊆ sepSurgeryOpen Q_thin k`), then
combining it with the **UNCHANGED** Frontier #5 consumer `P1BSeparatedGeometricTowerAssemblyV3_v2`
proves the **EXACT UNCHANGED FROZEN `Poincare4DModern.Core.hP1B_v3`**! -/
theorem hP1B_v3_of_thinBody_v2
    (hThinSep :
      ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
        (OG : TwoScaleProp16_1Output P δ_out η_fill)
        (N₀ : OG.κ → Set M)
        (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
        (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
        (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
        (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
        (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
        (_hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
        (_hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
        (_hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
        (_hCapBody_cross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
        (Q : P1BGeometricHandoffV3 OG N₀ G_W)
        (_hNlf : LocallyFinite N₀)
        (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
        (G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
        (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
        (_hThin_sub : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
        (_hThin_int : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
        (_hThin_body_pw : Pairwise (fun k l => Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier))
        (_hThin_capBody : ∀ k l, k ≠ l → Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.capsCarrier
          (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier)
        (_hThin_inner : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
          (G_W_thin k).stage1.toThickened.intSet)
        (_hOrigCap_open : ∀ k (i : Height2CapIndex (G_W k)),
          range ((Cgen k).cap i).disc.framing ⊆ sepSurgeryOpen Q_thin k)
        (_hShell_open : ∀ k (j : Fin (G_W k).stage1.toThickened.genus),
          (G_W k).stage1.torusMap j '' modelLinkAnnShell4D ⊆ sepSurgeryOpen Q_thin k),
        ∃ N_sep : OG.κ → Set M, Nonempty (V3BalancedCoreCaps_v2 Q_thin N_sep))
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) : hP1B_v3 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross _hInner_GW Q
  have hNlf : LocallyFinite N₀ := gropeNeighborhoods_locallyFinite OG N₀ hN₀_small G_W hGW_sub
  let Cgen k := Classical.choice (Q.exists_preparedTransverseCaps
    hN₀_disj hN₀_outer hN₀_other hGW_sub hGW_int hCapBody_cross hNlf k)
  obtain ⟨G_W_thin, Q_thin, hThin_sub, hThin_int, hThin_body_pw, hThin_capBody, hThin_inner,
    _, hOrigCap_open, hShell_open⟩ :=
    Q.exists_thinBodyHandoff hN₀_disj hN₀_small hGW_sub hGW_int hN₀_outer hN₀_other
      hBody_pw hCapBody_cross hNlf Cgen
  obtain ⟨N_sep, ⟨B⟩⟩ := hThinSep OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
    hBody_pw hCapBody_cross Q hNlf Cgen G_W_thin Q_thin hThin_sub hThin_int hThin_body_pw
    hThin_capBody hThin_inner hOrigCap_open hShell_open
  obtain ⟨E, hPair, hFrameLF, _⟩ := B.exists_separatedFrames
  choose H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol using
    fun k => Q_thin.exists_parallelMeridianExteriorFills k
  choose W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol using
    fun k => Q_thin.exists_openCollarChart k
  obtain ⟨CA, CB, hCA, hCB, hCAd, hCBd, hCAi, hCBi, hCAx, hCBx⟩ :=
    exists_controlled_upperCaps_avoiding_otherBodies OG N₀ hN₀_disj hN₀_small G_W_thin
      hThin_sub hThin_int hThin_body_pw hThin_capBody
  have hrel k := height2Grope_hasInessentialNeighborhood_exterior OG N₀ hN₀_disj hN₀_small
    G_W_thin hThin_int hN₀_outer hN₀_other k
  choose D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol using
    fun k v => Q_thin.exists_properParallelMeridians hThin_sub hNlf k v
  obtain ⟨A, hApw, hAsub, hAsmall, C, hC, hfixed⟩ :=
    hAssembly ε P OG N₀ hN₀_disj hN₀_small G_W_thin hThin_sub hThin_int hN₀_outer hN₀_other
      hThin_body_pw hThin_capBody hThin_inner Q_thin
      H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
      W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
      CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hNlf hrel
      D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol N_sep E hPair hFrameLF
  have hav k := oaiSupport_avoids OG N₀ hN₀_disj hN₀_outer (hAsub k)
  have hex k := ((Classical.choice (hfixed k)).toTowerModel (hC k)).exists_flat_framed (hav k).1
  choose W_int hW_sub hW_inner using hex
  exact flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs_v2 ε P OG W_int
    (fun i j hij => (hApw hij).mono (hW_sub i) (hW_sub j))
    (fun k => (hAsmall k).mono (hW_sub k))
    (fun k j => ((hav k).2 j).mono_right (hW_sub k))
    hW_inner

end FrozenBridge

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.exists_thinBody
#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_thinBodyHandoff
#print axioms Poincare4DModern.Core.thinBody_factorySeam_subset_surgeryOpen
#print axioms Poincare4DModern.Core.hP1B_v3_of_thinBody_v2
