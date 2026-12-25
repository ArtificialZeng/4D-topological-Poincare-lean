import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A3_UnitHandleGrope4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4SmoothGropeAndDual4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Embedded-Cap Height-1 Upgrade and Concrete Euclidean Height-2 Model Grope

1. **`GlobalOpenChart4D_A3` & `upgrade_embedded_cap_to_height1_A3`**:
   Pushes the compiled genus-1 unit-handle model grope `exists_unitHandle_height1_modelGrope_A3`
   forward through any embedded `SmoothCap4D b` (`Injective C.disc.framing`) in any smooth
   4-manifold `M` with arbitrary obstacle `K : Set M`, producing a literal
   `G : SmoothModelGrope4D b 1` inside `Set.range C.disc.framing` with injective, pairwise
   disjoint, zero-double-point smooth caps inside `C.disc.framing '' handleInterior`.

2. **Transparent Genus-1 Root Stage `genusOneModelStage_A3` and Concrete Height-2 Model Grope
   `euclideanHeight2ModelGrope_A3` / `euclideanHeight2ModelGrope_A3_height2`**:
   Directly constructs `genusOneModelStage_A3 : SmoothModelSurfaceStage4D genusOneBaseBoundaryA3`
   with definitional `genus = 1`, `baseMap = genusOneBaseMapA3` (`= torusChordMap ∘ invertBaseA3`),
   `baseOpenDom = modelBaseDomA3`, and `torusMap 0 = id` (no opaque disc-moving diffeomorphism),
   upgrades both basis caps via `upgrade_embedded_cap_to_height1_A3`, and exports public lemmas
   for:
   - exact root `baseMap`, `baseOpenDom`, `torusMap`, and `boundary` normalization,
   - the positive-positive open quadrant `euclideanPosPosQuadA3` containing the entire
     `genusOneBaseMapA3 '' modelBaseDomA3` and completely disjoint from all higher stages and caps,
   - the omitted chord hole `euclideanChordHoleA3` and outside-handle avoidance for closing
     regions in `modelBaseDomA3`,
   - concrete Decision 8 non-vacuity `euclideanHeight2ModelGrope_A3_nonvacuous`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section GlobalOpenChart_A3

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Global `C^∞` map `Euc4 → M` that is a smooth open embedding on an open set `dom ⊆ Euc4`. -/
structure GlobalOpenChart4D_A3 (M : Type) [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  map : Euc4 → M
  dom : Set Euc4
  isOpen_dom : IsOpen dom
  smooth_global : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ map
  regular : ∀ z ∈ dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (map z) ∘ map) z)
  injective : Set.InjOn map dom

private lemma GlobalOpenChart4D_A3.comp_regular (φ : GlobalOpenChart4D_A3 M) {f : Euc4 → Euc4}
    {z : Euc4} (hf : ContDiffAt ℝ ∞ f z) (hz : f z ∈ φ.dom)
    (hBij : Function.Bijective (fderiv ℝ f z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (φ.map (f z)) ∘ φ.map ∘ f) z) := by
  let e := chartAt Euc4 (φ.map (f z))
  have he := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (φ.map (f z)))
    (mem_chart_source Euc4 (φ.map (f z)))
  have hcd := contMDiffAt_iff_contDiffAt.mp (he.comp (f z) φ.smooth_global.contMDiffAt)
  rw [show e ∘ φ.map ∘ f = (e ∘ φ.map) ∘ f from rfl,
    fderiv_comp z (hcd.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
  exact (φ.regular _ hz).comp hBij

private lemma GlobalOpenChart4D_A3.image_inter (φ : GlobalOpenChart4D_A3 M) {s t : Set Euc4}
    (hs : s ⊆ φ.dom) (ht : t ⊆ φ.dom) :
    φ.map '' s ∩ φ.map '' t = φ.map '' (s ∩ t) := by
  refine subset_antisymm ?_ (image_inter_subset _ _ _)
  rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', heq⟩⟩
  exact ⟨x, ⟨hx, φ.injective (ht hx') (hs hx) heq ▸ hx'⟩, rfl⟩

private lemma GlobalOpenChart4D_A3.image_disjoint (φ : GlobalOpenChart4D_A3 M) {s t : Set Euc4}
    (hs : s ⊆ φ.dom) (ht : t ⊆ φ.dom) (h : Disjoint s t) :
    Disjoint (φ.map '' s) (φ.map '' t) := by
  rw [Set.disjoint_iff_inter_eq_empty, φ.image_inter hs ht, Set.disjoint_iff_inter_eq_empty.mp h,
    image_empty]

private lemma GlobalOpenChart4D_A3.trace (φ : GlobalOpenChart4D_A3 M) {s : Set Euc4}
    (hs : s ⊆ φ.dom) (hComp : IsCompact s) (hTrace : IsSmooth2DTrace s) :
    IsSmooth2DTrace (φ.map '' s) := by
  intro e he L _ hL
  obtain ⟨m, u, f, hd, hc⟩ := hTrace (chartAt Euc4 (0 : Euc4)) (chart_mem_atlas _ _) s hComp
    (by simp [chartAt_self_eq])
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, inter_self] at hc
  let U := fun j => u j ∩ f j ⁻¹' (φ.dom ∩ φ.map ⁻¹' e.source)
  refine ⟨m, U, fun j => e ∘ φ.map ∘ f j, fun j => ?_, ?_⟩
  · have hcd : ContDiffOn ℝ ∞ (e ∘ φ.map) (φ.dom ∩ φ.map ⁻¹' e.source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp
          (φ.smooth_global.contMDiffOn.mono inter_subset_left) inter_subset_right)
    exact (hcd.differentiableOn (by simp)).comp ((hd j).mono inter_subset_left) inter_subset_right
  · rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, hxL⟩, rfl⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp (hc ⟨x, hx, rfl⟩)
    exact mem_iUnion.mpr ⟨j, z, ⟨hz, hs hx, hL hxL⟩, rfl⟩

private def GlobalOpenChart4D_A3.boundary (φ : GlobalOpenChart4D_A3 M) {K : Set M}
    (b : FramedDiskBoundary Euc4 ∅) (hb : Set.range b.map ⊆ φ.dom)
    (hK : Disjoint (φ.map '' Set.range b.map) K) : FramedDiskBoundary M K where
  map := φ.map ∘ b.map
  isEmbedding := by
    let f : φ.dom → M := fun x => φ.map x
    have hOpen : IsOpenMap f := by
      intro V hV
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
      rw [show f '' (Subtype.val ⁻¹' W) = φ.map '' (W ∩ φ.dom) by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, ⟨hx, x.2⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hxd⟩, rfl⟩; exact ⟨⟨x, hxd⟩, hx, rfl⟩]
      exact isOpen_image_of_contMDiffOn_bijective_fderiv φ.isOpen_dom φ.smooth_global.contMDiffOn
        φ.regular (hW.inter φ.isOpen_dom) inter_subset_right
    have hf : IsEmbedding f :=
      (IsOpenEmbedding.of_continuous_injective_isOpenMap
        (φ.smooth_global.continuous.continuousOn.domRestrict)
        (fun x y h => Subtype.ext (φ.injective x.2 y.2 h)) hOpen).isEmbedding
    exact hf.comp (b.isEmbedding.codRestrict (s := φ.dom) fun x => hb ⟨x, rfl⟩)
  disjoint_obstacle := by rwa [Set.range_comp]

private def GlobalOpenChart4D_A3.stage (φ : GlobalOpenChart4D_A3 M)
    {K : Set M} {b_euc : FramedDiskBoundary Euc4 ∅} {b_out : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_euc)
    (hS : S.toThickened.thickening ⊆ φ.dom)
    (hSK : Disjoint (φ.map '' S.toThickened.thickening) K)
    (hb : ∀ p : attachingRegion, φ.map (b_euc.map p) = b_out.map p) :
    SmoothModelSurfaceStage4D b_out := by
  let T := S.toThickened
  have hBase : S.baseMap '' (handleToEuc4 '' puncturedDiscBase T.genus S.genus_pos) ⊆
      T.thickening := by rw [S.thickening_eq]; exact subset_union_left
  have hTor (j : Fin T.genus) : S.torusMap j '' modelPuncturedTorus4D ⊆ T.thickening := by
    rw [S.thickening_eq]
    exact (subset_iUnion (fun j => S.torusMap j '' modelPuncturedTorus4D) j).trans subset_union_right
  have hBdryA (j : Fin T.genus) : Set.range (T.basisA j).map ⊆ φ.dom := (T.basisA_subset j).trans hS
  have hBdryB (j : Fin T.genus) : Set.range (T.basisB j).map ⊆ φ.dom := (T.basisB_subset j).trans hS
  have hKA (j : Fin T.genus) : Disjoint (φ.map '' Set.range (T.basisA j).map) K :=
    hSK.mono_left (image_mono (T.basisA_subset j))
  have hKB (j : Fin T.genus) : Disjoint (φ.map '' Set.range (T.basisB j).map) K :=
    hSK.mono_left (image_mono (T.basisB_subset j))
  have hBasis (i : Fin T.genus ⊕ Fin T.genus) :
      Set.range (Sum.elim T.basisA T.basisB i).map ⊆ φ.dom := by
    cases i
    · apply hBdryA
    · apply hBdryB
  have hRange_b : Set.range b_out.map = φ.map '' Set.range b_euc.map := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨b_euc.map p, ⟨p, rfl⟩, hb p⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, (hb p).symm⟩
  refine {
    toThickened := {
      genus := T.genus
      thickening := φ.map '' T.thickening
      isCompact_thickening := T.isCompact_thickening.image φ.smooth_global.continuous
      disjoint_K := hSK
      bdry_subset := by rw [hRange_b]; exact image_mono T.bdry_subset
      intSet := φ.map '' T.intSet
      isOpen_intSet := isOpen_image_of_contMDiffOn_bijective_fderiv φ.isOpen_dom
        φ.smooth_global.contMDiffOn φ.regular T.isOpen_intSet (T.intSet_subset.trans hS)
      intSet_subset := image_mono T.intSet_subset
      coreSurface := φ.map '' T.coreSurface
      isCompact_coreSurface := T.isCompact_coreSurface.image φ.smooth_global.continuous
      coreSurface_subset := image_mono T.coreSurface_subset
      isSmooth2DTrace_core := φ.trace (T.coreSurface_subset.trans hS) T.isCompact_coreSurface T.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro _ ⟨z, _, rfl⟩
        let p : attachingRegion := ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
        change b_out.map p ∈ φ.map '' T.coreSurface
        rw [← hb p]
        exact ⟨b_euc.map p, T.core_bdry_subset ⟨z, mem_univ _, rfl⟩, rfl⟩
      basisA := fun j => φ.boundary (T.basisA j) (hBdryA j) (hKA j)
      basisB := fun j => φ.boundary (T.basisB j) (hBdryB j) (hKB j)
      basisA_subset := fun j => by
        rw [GlobalOpenChart4D_A3.boundary, range_comp]
        exact image_mono (T.basisA_subset j)
      basisB_subset := fun j => by
        rw [GlobalOpenChart4D_A3.boundary, range_comp]
        exact image_mono (T.basisB_subset j)
      basis_pairwiseDisjoint := by
        intro i j hij
        have hOld : Disjoint (Set.range (Sum.elim T.basisA T.basisB i).map)
            (Set.range (Sum.elim T.basisA T.basisB j).map) := by
          have h := T.basis_pairwiseDisjoint hij
          cases i <;> cases j <;> exact h
        have h := φ.image_disjoint (hBasis i) (hBasis j) hOld
        cases i <;> cases j <;>
          simpa only [GlobalOpenChart4D_A3.boundary, range_comp, Sum.elim_inl, Sum.elim_inr] using h }
    genus_pos := S.genus_pos
    baseMap := φ.map ∘ S.baseMap
    baseOpenDom := S.baseOpenDom ∩ S.baseMap ⁻¹' φ.dom
    isOpen_baseOpenDom := S.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
      S.isOpen_baseOpenDom φ.isOpen_dom
    contMDiffOn_baseMap := φ.smooth_global.comp_contMDiffOn (S.contMDiffOn_baseMap.mono inter_subset_left)
    bij_fderiv_baseMap := fun z hz => φ.comp_regular
      (contMDiffAt_iff_contDiffAt.mp (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hz.1)))
      hz.2 (by simpa [chartAt_self_eq] using S.bij_fderiv_baseMap z hz.1)
    base_subset_dom := fun z hz => ⟨S.base_subset_dom hz, hS (hBase ⟨z, hz, rfl⟩)⟩
    injOn_base := φ.injective.comp S.injOn_base (fun z hz => hS (hBase ⟨z, hz, rfl⟩))
    agrees_b := fun p => by simp only [Function.comp_apply, S.agrees_b p, hb p]
    torusMap := fun j => φ.map ∘ S.torusMap j
    torusOpenDom := fun j => S.torusOpenDom j ∩ S.torusMap j ⁻¹' φ.dom
    isOpen_torusOpenDom := fun j => (S.contMDiffOn_torusMap j).continuousOn.isOpen_inter_preimage
      (S.isOpen_torusOpenDom j) φ.isOpen_dom
    contMDiffOn_torusMap := fun j =>
      φ.smooth_global.comp_contMDiffOn ((S.contMDiffOn_torusMap j).mono inter_subset_left)
    bij_fderiv_torusMap := fun j z hz => φ.comp_regular
      (contMDiffAt_iff_contDiffAt.mp ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds hz.1))) hz.2
      (by simpa [chartAt_self_eq] using S.bij_fderiv_torusMap j z hz.1)
    torus_subset_dom := fun j z hz => ⟨S.torus_subset_dom j hz, hS (hTor j ⟨z, hz, rfl⟩)⟩
    injOn_torus := fun j => φ.injective.comp (S.injOn_torus j) (fun z hz => hS (hTor j ⟨z, hz, rfl⟩))
    torus_pw_disjoint := fun i j hij => by
      simpa only [← image_comp] using φ.image_disjoint ((hTor i).trans hS) ((hTor j).trans hS)
        (S.torus_pw_disjoint hij)
    seamParam := S.seamParam
    seam_glue := fun j p => congrArg φ.map (S.seam_glue j p)
    base_inter_torus := fun j => by
      simp only [image_comp, φ.image_inter (hBase.trans hS) ((hTor j).trans hS)]
      exact congrArg (φ.map '' ·) (S.base_inter_torus j)
    thickening_eq := by simp only [image_comp, T, S.thickening_eq, image_union, image_iUnion]
    intSet_eq := by simp only [image_comp, T, S.intSet_eq, image_union, image_iUnion]
    coreSurface_eq := by simp only [image_comp, T, S.coreSurface_eq, image_union, image_iUnion]
    basisA_subset_bdry := ?_
    basisB_subset_bdry := ?_
    basisA_eq := fun j p => congrArg φ.map (S.basisA_eq j p)
    basisB_eq := fun j p => congrArg φ.map (S.basisB_eq j p) }
  · intro j
    change Set.range (φ.map ∘ (T.basisA j).map) ⊆
      ((φ.map ∘ S.torusMap j) '' modelPuncturedTorus4D) \ (φ.map '' T.intSet)
    rw [range_comp, image_comp]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ht, hi⟩ := S.basisA_subset_bdry j hx
    exact ⟨⟨x, ht, rfl⟩, fun ⟨y, hy, heq⟩ =>
      hi (φ.injective (hS (T.intSet_subset hy)) (hBdryA j hx) heq ▸ hy)⟩
  · intro j
    change Set.range (φ.map ∘ (T.basisB j).map) ⊆
      ((φ.map ∘ S.torusMap j) '' modelPuncturedTorus4D) \ (φ.map '' T.intSet)
    rw [range_comp, image_comp]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ht, hi⟩ := S.basisB_subset_bdry j hx
    exact ⟨⟨x, ht, rfl⟩, fun ⟨y, hy, heq⟩ =>
      hi (φ.injective (hS (T.intSet_subset hy)) (hBdryB j hx) heq ▸ hy)⟩

private def GlobalOpenChart4D_A3.cap (φ : GlobalOpenChart4D_A3 M) {K : Set M}
    {b : FramedDiskBoundary Euc4 ∅} (C : SmoothCap4D b)
    (hC : Set.range C.disc.framing ⊆ φ.dom)
    (hb : Set.range b.map ⊆ φ.dom)
    (hCK : Disjoint (φ.map '' Set.range C.disc.framing) K)
    (hbK : Disjoint (φ.map '' Set.range b.map) K) :
    SmoothCap4D (φ.boundary b hb hbK) where
  disc := {
    framing := ⟨fun p => φ.map (C.disc.framing p),
      φ.smooth_global.continuous.comp C.disc.framing.continuous⟩
    agrees_boundary := fun p => congrArg φ.map (C.disc.agrees_boundary p)
    disjoint_K := by
      change Disjoint (Set.range (fun p => φ.map (C.disc.framing p))) K
      rwa [show Set.range (fun p => φ.map (C.disc.framing p)) = φ.map '' Set.range C.disc.framing from Set.range_comp _ _]
    locally_injective := fun p => by
      obtain ⟨U, hU, hInj⟩ := C.disc.locally_injective p
      exact ⟨U, hU, fun x hx y hy heq => hInj hx hy (φ.injective (hC ⟨x, rfl⟩) (hC ⟨y, rfl⟩) heq)⟩
    extMap := φ.map ∘ C.disc.extMap
    contMDiff_extMap := φ.smooth_global.comp C.disc.contMDiff_extMap
    extMap_eq := fun p => congrArg φ.map (C.disc.extMap_eq p) }
  bij_fderiv := fun p => by
    apply φ.comp_regular (contMDiffAt_iff_contDiffAt.mp C.disc.contMDiff_extMap.contMDiffAt)
    · rw [C.disc.extMap_eq p]; exact hC ⟨p, rfl⟩
    · simpa [chartAt_self_eq] using C.bij_fderiv p
  open_disj_bdy := by
    change Disjoint ((φ.map ∘ C.disc.framing) '' _) (Set.range (φ.map ∘ b.map))
    rw [image_comp, range_comp]
    exact φ.image_disjoint ((image_subset_range _ _).trans hC) hb C.open_disj_bdy

/-- **Universal Embedded-Cap to Height-1 Model Grope Upgrade (`upgrade_embedded_cap_to_height1_A3`)**:
Given ANY embedded `SmoothCap4D b` (`Injective C.disc.framing`) in ANY smooth 4-manifold `M`
with arbitrary obstacle `K : Set M`, constructs `G : SmoothModelGrope4D b 1` strictly inside
`Set.range C.disc.framing` (`genus = 1`, body interior inside `openCap C`, caps inside
`C.disc.framing '' handleInterior`, injective pairwise-disjoint `doublePoints = ∅` top caps). -/
theorem upgrade_embedded_cap_to_height1_A3
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hInj : Function.Injective C.disc.framing) :
    ∃ (G : SmoothModelGrope4D b 1),
      G.stage.toThickened.genus = 1 ∧
      G.carrier ⊆ Set.range C.disc.framing ∧
      G.bodyCarrier \ Set.range b.map ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      G.capsCarrier ⊆ C.disc.framing '' handleInterior ∧
      (∀ j, Function.Injective (G.childA j).disc.framing) ∧
      (∀ j, Function.Injective (G.childB j).disc.framing) ∧
      (∀ j, (G.childA j).disc.doublePoints = ∅) ∧
      (∀ j, (G.childB j).disc.doublePoints = ∅) ∧
      (∀ j l, Disjoint (Set.range (G.childA j).disc.framing) (Set.range (G.childB l).disc.framing)) := by
  classical
  obtain ⟨G₀, hG₀_gen, hG₀_car, hG₀_body, hG₀_caps, hG₀_injA, hG₀_injB, hG₀_dpA, hG₀_dpB, hG₀_disj⟩ :=
    exists_unitHandle_height1_modelGrope_A3
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  have hKh_cpt : IsCompact (Set.range handleToEuc4) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_range isEmbedding_handleToEuc4.continuous
  have hKh_sub : Set.range handleToEuc4 ⊆ U_bij := by
    rintro _ ⟨p, rfl⟩; exact hUbij_sub ⟨p, trivial, rfl⟩
  have hKh_inj : Set.InjOn C.disc.extMap (Set.range handleToEuc4) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ heq
    rw [C.disc.extMap_eq, C.disc.extMap_eq] at heq
    exact congrArg handleToEuc4 (hInj heq)
  obtain ⟨W, _, hW_open, hKh_W, hW_U, hW_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUbij_open hKh_cpt hKh_sub
      C.disc.contMDiff_extMap.contMDiffOn hUbij hKh_inj
  let φ : GlobalOpenChart4D_A3 M :=
    { map := C.disc.extMap
      dom := W
      isOpen_dom := hW_open
      smooth_global := C.disc.contMDiff_extMap
      regular := fun z hz => hUbij z (hW_U hz)
      injective := hW_inj }
  have hBody₀_eq : G₀.bodyCarrier = G₀.stage.toThickened.thickening :=
    subset_antisymm
      (union_subset (union_subset Subset.rfl (iUnion_subset G₀.stage.toThickened.basisA_subset))
        (iUnion_subset G₀.stage.toThickened.basisB_subset))
      (subset_union_left.trans subset_union_left)
  have hSubRange (s : Set Euc4) (hs : s ⊆ Set.range handleToEuc4) :
      φ.map '' s ⊆ Set.range C.disc.framing := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hs hz with ⟨p, rfl⟩
    exact ⟨p, (C.disc.extMap_eq p).symm⟩
  have hImgHandle (A : Set StandardHandle) :
      φ.map '' (handleToEuc4 '' A) = C.disc.framing '' A := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C.disc.extMap_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C.disc.extMap_eq p⟩
  have hS_sub_h : G₀.stage.toThickened.thickening ⊆ Set.range handleToEuc4 := by
    rw [← hBody₀_eq]; exact subset_union_left.trans hG₀_car
  have hS_sub_W : G₀.stage.toThickened.thickening ⊆ φ.dom := hS_sub_h.trans hKh_W
  have hS_K : Disjoint (φ.map '' G₀.stage.toThickened.thickening) K :=
    C.disc.disjoint_K.mono_left (hSubRange _ hS_sub_h)
  have hb_eq : ∀ p : attachingRegion, φ.map (standardUnitBoundaryA3.map p) = b.map p := fun p => by
    change C.disc.extMap (handleToEuc4 p.1) = b.map p
    rw [C.disc.extMap_eq, C.disc.agrees_boundary]
  let S := φ.stage G₀.stage hS_sub_W hS_K hb_eq
  have hCA_sub_h (j : Fin G₀.stage.toThickened.genus) :
      Set.range (G₀.childA j).disc.framing ⊆ Set.range handleToEuc4 :=
    ((subset_iUnion (fun i => Set.range (G₀.childA i).disc.framing) j).trans
      (subset_union_left.trans subset_union_right)).trans hG₀_car
  have hCB_sub_h (j : Fin G₀.stage.toThickened.genus) :
      Set.range (G₀.childB j).disc.framing ⊆ Set.range handleToEuc4 :=
    ((subset_iUnion (fun i => Set.range (G₀.childB i).disc.framing) j).trans
      (subset_union_right.trans subset_union_right)).trans hG₀_car
  let A (j : Fin G₀.stage.toThickened.genus) : SmoothCap4D (S.toThickened.basisA j) :=
    φ.cap (G₀.childA j) ((hCA_sub_h j).trans hKh_W)
      ((G₀.stage.toThickened.basisA_subset j).trans hS_sub_W)
      (C.disc.disjoint_K.mono_left (hSubRange _ (hCA_sub_h j)))
      (hS_K.mono_left (image_mono (G₀.stage.toThickened.basisA_subset j)))
  let B (j : Fin G₀.stage.toThickened.genus) : SmoothCap4D (S.toThickened.basisB j) :=
    φ.cap (G₀.childB j) ((hCB_sub_h j).trans hKh_W)
      ((G₀.stage.toThickened.basisB_subset j).trans hS_sub_W)
      (C.disc.disjoint_K.mono_left (hSubRange _ (hCB_sub_h j)))
      (hS_K.mono_left (image_mono (G₀.stage.toThickened.basisB_subset j)))
  have hA_open (j : Fin G₀.stage.toThickened.genus) :
      (A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        φ.map '' ((G₀.childA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    change (φ.map ∘ (G₀.childA j).disc.framing) '' _ = _; rw [image_comp]
  have hB_open (j : Fin G₀.stage.toThickened.genus) :
      (B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        φ.map '' ((G₀.childB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    change (φ.map ∘ (G₀.childB j).disc.framing) '' _ = _; rw [image_comp]
  have hA_disj (j : Fin G₀.stage.toThickened.genus) :
      Disjoint ((A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S.toThickened.thickening := by
    change Disjoint _ (φ.map '' G₀.stage.toThickened.thickening)
    rw [hA_open j]
    exact φ.image_disjoint ((image_subset_range _ _).trans ((hCA_sub_h j).trans hKh_W)) hS_sub_W
      ((G₀.child_openCaps_disj_body (.inl j)).mono_right (subset_union_left.trans subset_union_left))
  have hB_disj (j : Fin G₀.stage.toThickened.genus) :
      Disjoint ((B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S.toThickened.thickening := by
    change Disjoint _ (φ.map '' G₀.stage.toThickened.thickening)
    rw [hB_open j]
    exact φ.image_disjoint ((image_subset_range _ _).trans ((hCB_sub_h j).trans hKh_W)) hS_sub_W
      ((G₀.child_openCaps_disj_body (.inr j)).mono_right (subset_union_left.trans subset_union_left))
  let G : SmoothModelGrope4D b 1 := smoothModelGropeOne_of_basis_caps S A B hA_disj hB_disj
  have hG_body : G.bodyCarrier = φ.map '' G₀.bodyCarrier := by
    have h1 : G.bodyCarrier = S.toThickened.thickening :=
      subset_antisymm
        (union_subset (union_subset Subset.rfl (iUnion_subset S.toThickened.basisA_subset))
          (iUnion_subset S.toThickened.basisB_subset))
        (subset_union_left.trans subset_union_left)
    rw [h1, hBody₀_eq]; rfl
  have hG_caps : G.capsCarrier = φ.map '' G₀.capsCarrier := by
    change (⋃ j, Set.range (A j).disc.framing) ∪ (⋃ j, Set.range (B j).disc.framing) =
      φ.map '' ((⋃ j, Set.range (G₀.childA j).disc.framing) ∪ (⋃ j, Set.range (G₀.childB j).disc.framing))
    simp only [image_union, image_iUnion]
    congr 1
    · apply iUnion_congr; intro j
      change Set.range (φ.map ∘ (G₀.childA j).disc.framing) = _; exact Set.range_comp _ _
    · apply iUnion_congr; intro j
      change Set.range (φ.map ∘ (G₀.childB j).disc.framing) = _; exact Set.range_comp _ _
  have hG_car : G.carrier = φ.map '' G₀.carrier := by
    rw [SmoothModelGrope4D.carrier, SmoothModelGrope4D.carrier, hG_body, hG_caps, image_union]
  have hRange_b : Set.range b.map = φ.map '' Set.range standardUnitBoundaryA3.map := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨standardUnitBoundaryA3.map p, ⟨p, rfl⟩, hb_eq p⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, (hb_eq p).symm⟩
  refine ⟨G, hG₀_gen, ?_, ?_, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j l => ?_⟩
  · rw [hG_car]; exact hSubRange _ hG₀_car
  · rw [hG_body, hRange_b, ← hImgHandle]
    rintro y ⟨⟨z, hz, rfl⟩, hnb⟩
    have hz_nb : z ∉ Set.range standardUnitBoundaryA3.map := fun h => hnb ⟨z, h, rfl⟩
    exact ⟨z, hG₀_body ⟨hz, hz_nb⟩, rfl⟩
  · rw [hG_caps, ← hImgHandle]; exact image_mono hG₀_caps
  · intro p q hpq
    exact hG₀_injA j (φ.injective (hKh_W (hCA_sub_h j ⟨p, rfl⟩)) (hKh_W (hCA_sub_h j ⟨q, rfl⟩)) hpq)
  · intro p q hpq
    exact hG₀_injB j (φ.injective (hKh_W (hCB_sub_h j ⟨p, rfl⟩)) (hKh_W (hCB_sub_h j ⟨q, rfl⟩)) hpq)
  · apply eq_empty_iff_forall_notMem.mpr; rintro ⟨x, y⟩ ⟨hne, heq⟩
    have hinjA : Function.Injective (A j).disc.framing := fun p q hpq =>
      hG₀_injA j (φ.injective (hKh_W (hCA_sub_h j ⟨p, rfl⟩)) (hKh_W (hCA_sub_h j ⟨q, rfl⟩)) hpq)
    exact hne (congrArg Prod.fst (hinjA heq))
  · apply eq_empty_iff_forall_notMem.mpr; rintro ⟨x, y⟩ ⟨hne, heq⟩
    have hinjB : Function.Injective (B j).disc.framing := fun p q hpq =>
      hG₀_injB j (φ.injective (hKh_W (hCB_sub_h j ⟨p, rfl⟩)) (hKh_W (hCB_sub_h j ⟨q, rfl⟩)) hpq)
    exact hne (congrArg Prod.fst (hinjB heq))
  · change Disjoint (Set.range (φ.map ∘ (G₀.childA j).disc.framing))
      (Set.range (φ.map ∘ (G₀.childB l).disc.framing))
    rw [range_comp, range_comp]
    exact φ.image_disjoint ((hCA_sub_h j).trans hKh_W) ((hCB_sub_h l).trans hKh_W) (hG₀_disj j l)

end GlobalOpenChart_A3

/-! ### Section 2: Transparent Genus-1 Euclidean Root Stage `genusOneModelStage_A3` -/

section ConcreteHeight2Model_A3

lemma punctureCenter_one_zero_A3 : punctureCenter 1 0 = 0 := by
  ext i; fin_cases i
  · simp [punctureCenter]
  · simp [punctureCenter]

lemma punctureRadius_one_A3 : punctureRadius 1 = 1 / 16 := by
  unfold punctureRadius; norm_num

private lemma puncturedDiscBase_one_iff (p : StandardHandle) :
    p ∈ puncturedDiscBase 1 (by omega) ↔ (1 / 16 : ℝ) ≤ ‖(p.1 : Euc2)‖ := by
  constructor
  · intro hp; simpa [punctureCenter_one_zero_A3, punctureRadius_one_A3] using hp 0
  · intro hp j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj; simpa [punctureCenter_one_zero_A3, punctureRadius_one_A3] using hp

private lemma punctureSeam_one_iff (j : Fin 1) (p : StandardHandle) :
    p ∈ punctureSeam 1 j ↔ ‖(p.1 : Euc2)‖ = 1 / 16 := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj; simp [punctureSeam, punctureCenter_one_zero_A3, punctureRadius_one_A3]

private lemma genusOneBaseA3_base_subset_dom :
    handleToEuc4 '' puncturedDiscBase 1 (by omega) ⊆ modelBaseDomA3 := by
  rintro _ ⟨p, hp, rfl⟩
  exact genusOneBaseDomA3_of_ge p ((puncturedDiscBase_one_iff p).mp hp)

private lemma genusOneBaseA3_seam_glue (j : Fin 1) (p : attachingRegion) :
    genusOneBaseMapA3 (handleToEuc4 (punctureSeamMap 1 (by omega) j p)) =
      torusThickMap
        (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.1.1
        (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1 := by
  have hj : j = 0 := Subsingleton.elim j 0; subst hj
  have hS (a : BoundaryS1) : genusOneSeamHomeomorphA3 a = genusOneSeamA3 a := rfl
  rw [hS]
  change genusOneBaseMapA3 (euc2ProdToEuc4 (punctureCenter 1 0 + punctureRadius 1 • p.1.1.1, p.1.2.1)) =
    torusThickMap (chordS1 ((1 / 4 : ℝ) * p.1.1.1 0)) (chordS1 ((1 / 4 : ℝ) * p.1.1.1 1)) p.1.2.1
  rw [punctureCenter_one_zero_A3, punctureRadius_one_A3, zero_add]
  have hn : ‖(1 / 16 : ℝ) • p.1.1.1‖ = 1 / 16 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
      mem_sphere_zero_iff_norm.mp p.2, mul_one]
  have hInv : EuclideanGeometry.inversion (0 : Euc2) (1 / 8) ((1 / 16 : ℝ) • p.1.1.1) = (1 / 4 : ℝ) • p.1.1.1 := by
    rw [EuclideanGeometry.inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right,
      hn, smul_smul]
    congr 1; norm_num
  let z := euc2ProdToEuc4 ((1 / 16 : ℝ) • p.1.1.1, p.1.2.1)
  change torusChordMap (euc2ProdToEuc4
    (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = _
  dsimp only [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hInv]
  simp only [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]

private lemma genusOneBaseA3_inter_torus (j : Fin 1) :
    (genusOneBaseMapA3 '' (handleToEuc4 '' puncturedDiscBase 1 (by omega))) ∩
      (id '' modelPuncturedTorus4D) =
    genusOneBaseMapA3 '' (handleToEuc4 '' punctureSeam 1 j) := by
  rw [Set.image_id]; ext y; constructor
  · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ht⟩
    exact ⟨_, ⟨p, (punctureSeam_one_iff j p).mpr ((genusOneBaseA3_in_torus_iff p ((puncturedDiscBase_one_iff p).mp hp)).mp ht), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have h16 := (punctureSeam_one_iff j p).mp hp
    exact ⟨⟨_, ⟨p, (puncturedDiscBase_one_iff p).mpr h16.ge, rfl⟩, rfl⟩, (genusOneBaseA3_in_torus_iff p h16.ge).mpr h16⟩

private lemma isCompact_modelPuncturedTorus4D_A3 : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hcl : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
       (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
    unfold torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  exact (hcl.isCompact.prod isCompact_univ).image hcont

private lemma isCompact_modelPuncturedTorusCore_A3 : IsCompact modelPuncturedTorusCore := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have hcl : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
       (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) := by
    unfold torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
    exact contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  exact hcl.isCompact.image hcont

private lemma isOpen_modelPuncturedTorus4DInt_A3 : IsOpen modelPuncturedTorus4DInt := by
  let Wt : Set Euc4 := {z : Euc4 |
    (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧
    (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 ∧
    (4 * (‖(euc4ToEuc2Prod z).1‖ - 1)) ^ 2 + (4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) ^ 2 < 1 ∧
    (1 / 16 : ℝ) < ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusBaseE0‖ ^ 2 +
      ‖‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2 - torusBaseE0‖ ^ 2}
  have hWt_eq : modelPuncturedTorus4DInt = Wt := by
    ext z; constructor
    · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv_open⟩, rfl⟩
      have hvlt : ‖(v : Euc2)‖ < 1 := mem_ball_zero_iff.mp hv_open
      have hvsq : (v : Euc2) 0 ^ 2 + (v : Euc2) 1 ^ 2 < 1 := by
        rw [← euc2_norm_sq_expand]; nlinarith [norm_nonneg (v : Euc2)]
      have hv0_abs : |(v : Euc2) 0| < 1 := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg ((v : Euc2) 1)]
      have hv1_abs : |(v : Euc2) 1| < 1 := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg ((v : Euc2) 0)]
      have hr0 : 0 < 1 + (1 / 4 : ℝ) * (v : Euc2) 0 := by linarith [(abs_lt.mp hv0_abs).1]
      have hr1 : 0 < 1 + (1 / 4 : ℝ) * (v : Euc2) 1 := by linarith [(abs_lt.mp hv1_abs).1]
      have hn1 : ‖(1 + (1 / 4 : ℝ) * (v : Euc2) 0) • (θ : Euc2)‖ = 1 + (1 / 4 : ℝ) * (v : Euc2) 0 := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      have hn2 : ‖(1 + (1 / 4 : ℝ) * (v : Euc2) 1) • (φ : Euc2)‖ = 1 + (1 / 4 : ℝ) * (v : Euc2) 1 := by
        rw [norm_smul, Real.norm_of_nonneg hr1.le, mem_sphere_zero_iff_norm.mp φ.2, mul_one]
      have hu1 : (1 + (1 / 4 : ℝ) * (v : Euc2) 0)⁻¹ • ((1 + (1 / 4 : ℝ) * (v : Euc2) 0) • (θ : Euc2)) = θ.1 := by
        rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      have hu2 : (1 + (1 / 4 : ℝ) * (v : Euc2) 1)⁻¹ • ((1 + (1 / 4 : ℝ) * (v : Euc2) 1) • (φ : Euc2)) = φ.1 := by
        rw [smul_smul, inv_mul_cancel₀ hr1.ne', one_smul]
      simp only [Wt, Set.mem_ofPred_eq, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, hn1, hn2, hu1, hu2]
      refine ⟨by linarith [(abs_lt.mp hv0_abs).1], by linarith [(abs_lt.mp hv0_abs).2],
        by linarith [(abs_lt.mp hv1_abs).1], by linarith [(abs_lt.mp hv1_abs).2], ?_, hq⟩
      have hcalc : (4 * (1 + 1 / 4 * (v : Euc2) 0 - 1)) ^ 2 + (4 * (1 + 1 / 4 * (v : Euc2) 1 - 1)) ^ 2 =
          (v : Euc2) 0 ^ 2 + (v : Euc2) 1 ^ 2 := by ring
      linarith
    · rintro ⟨h1lo, h1hi, h2lo, h2hi, hvsq, hq⟩
      have h1pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have h2pos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith
      let θ : BoundaryS1 := ⟨‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1pos, inv_mul_cancel₀ h1pos.ne'])⟩
      let φ : BoundaryS1 := ⟨‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2pos, inv_mul_cancel₀ h2pos.ne'])⟩
      let v0 : Euc2 := WithLp.toLp 2 ![4 * (‖(euc4ToEuc2Prod z).1‖ - 1), 4 * (‖(euc4ToEuc2Prod z).2‖ - 1)]
      have hv0_lt : ‖v0‖ < 1 := by
        have hsq : ‖v0‖ ^ 2 < 1 := by rw [euc2_norm_sq_expand]; simpa [v0] using hvsq
        nlinarith [norm_nonneg v0]
      let v : ClosedD2 := ⟨v0, mem_closedBall_zero_iff.mpr hv0_lt.le⟩
      refine ⟨((θ, φ), v), ⟨hq, mem_ball_zero_iff.mpr hv0_lt⟩, ?_⟩
      unfold torusThickMap
      have hc1 : 1 + (1 / 4 : ℝ) * (v : Euc2) 0 = ‖(euc4ToEuc2Prod z).1‖ := by
        change 1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod z).1‖ - 1)) = ‖(euc4ToEuc2Prod z).1‖; ring
      have hc2 : 1 + (1 / 4 : ℝ) * (v : Euc2) 1 = ‖(euc4ToEuc2Prod z).2‖ := by
        change 1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) = ‖(euc4ToEuc2Prod z).2‖; ring
      dsimp only; rw [hc1, hc2]
      simp only [θ, φ, smul_smul, mul_inv_cancel₀ h1pos.ne', mul_inv_cancel₀ h2pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
  rw [hWt_eq]
  let A : Set Euc4 := {z : Euc4 | (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧
    (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  have hA_cont1 : ContinuousOn (fun z : Euc4 => ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) A :=
    (euc4FstCLM.continuous.norm.continuousOn.inv₀ fun z hz => by
      change ‖(euc4ToEuc2Prod z).1‖ ≠ 0; linarith [hz.1]).smul euc4FstCLM.continuous.continuousOn
  have hA_cont2 : ContinuousOn (fun z : Euc4 => ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z) A :=
    (euc4SndCLM.continuous.norm.continuousOn.inv₀ fun z hz => by
      change ‖(euc4ToEuc2Prod z).2‖ ≠ 0; linarith [hz.2.2.1]).smul euc4SndCLM.continuous.continuousOn
  have hV1 : IsOpen {z : Euc4 | (4 * (‖euc4FstCLM z‖ - 1)) ^ 2 + (4 * (‖euc4SndCLM z‖ - 1)) ^ 2 < 1} :=
    isOpen_lt (((continuous_const.mul (euc4FstCLM.continuous.norm.sub continuous_const)).pow 2).add
      ((continuous_const.mul (euc4SndCLM.continuous.norm.sub continuous_const)).pow 2)) continuous_const
  have hA_q : ContinuousOn (fun z : Euc4 =>
      ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z - torusBaseE0‖ ^ 2 +
      ‖‖euc4SndCLM z‖⁻¹ • euc4SndCLM z - torusBaseE0‖ ^ 2) A :=
    ((hA_cont1.sub continuousOn_const).norm.pow 2).add ((hA_cont2.sub continuousOn_const).norm.pow 2)
  have hEq : Wt = (A ∩ {z : Euc4 | (1 / 16 : ℝ) <
      ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z - torusBaseE0‖ ^ 2 +
      ‖‖euc4SndCLM z‖⁻¹ • euc4SndCLM z - torusBaseE0‖ ^ 2}) ∩
      {z : Euc4 | (4 * (‖euc4FstCLM z‖ - 1)) ^ 2 + (4 * (‖euc4SndCLM z‖ - 1)) ^ 2 < 1} := by
    ext z; simp only [Wt, A, Set.mem_inter_iff, Set.mem_ofPred_eq, euc4FstCLM, euc4SndCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]; tauto
  rw [hEq]
  exact (hA_q.isOpen_inter_preimage hA_open isOpen_Ioi).inter hV1

private lemma contDiff_rotAngle2D_base_A3 :
    ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
  have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

private lemma isSmooth2DTrace_modelPuncturedTorusCore_A3 : IsSmooth2DTrace modelPuncturedTorusCore := by
  let paramT : Euc2 → Euc4 := fun t =>
    torusThickMap (rotAngle2D (t 0) torusBaseE0) (rotAngle2D (t 1) torusBaseE0) 0
  have hparamT_cd : ContDiff ℝ ∞ paramT := by
    unfold paramT torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
    exact contDiff_euc2ProdToEuc4.comp
      ((contDiff_rotAngle2D_base_A3.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).prodMk
       (contDiff_rotAngle2D_base_A3.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
  have hAt_eq : modelPuncturedTorusCore = paramT '' (paramT ⁻¹' modelPuncturedTorusCore) := by
    ext y; constructor
    · rintro ⟨⟨θ, φ⟩, hq, rfl⟩
      have hex (x : BoundaryS1) : ∃ a : ℝ, rotAngle2D a torusBaseE0 = (x : Euc2) := by
        let z : ℂ := ⟨(x : Euc2) 0, (x : Euc2) 1⟩
        have hzn : ‖z‖ = 1 := by
          have h1 := EuclideanSpace.norm_sq_eq (x : Euc2)
          rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp x.2] at h1
          simp only [Real.norm_eq_abs, sq_abs] at h1
          have h2 : ‖z‖ ^ 2 = ((x : Euc2) 0) ^ 2 + ((x : Euc2) 1) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
          nlinarith [norm_nonneg z]
        refine ⟨z.arg, ?_⟩
        ext i; fin_cases i
        · simpa [rotAngle2D, torusBaseE0, z, hzn] using
            Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hzn; norm_num at hzn)
        · simpa [rotAngle2D, torusBaseE0, z, hzn] using Complex.sin_arg z
      obtain ⟨a, ha⟩ := hex θ; obtain ⟨c, hc⟩ := hex φ
      let t : Euc2 := WithLp.toLp 2 ![a, c]
      have htEq : paramT t = torusThickMap θ.1 φ.1 0 := by
        simp only [paramT, t, Matrix.cons_val_zero, Matrix.cons_val_one, ha, hc]
      exact ⟨t, ⟨(θ, φ), hq, htEq.symm⟩, htEq⟩
    · rintro ⟨t, ht, rfl⟩; exact ht
  rw [hAt_eq]
  exact isSmooth2DTrace_of_contMDiffOn_euc2 isOpen_univ (subset_univ _) hparamT_cd.contMDiff.contMDiffOn

private lemma torusBasis_props_A3 :
    Topology.IsEmbedding torusBasisAMap ∧
    Topology.IsEmbedding torusBasisBMap ∧
    Disjoint (Set.range torusBasisAMap) (Set.range torusBasisBMap) ∧
    (∀ p : attachingRegion, torusBasisAMap p ∈ modelPuncturedTorus4D ∧
      torusBasisAMap p ∉ modelPuncturedTorus4DInt ∧
      (euc4ToEuc2Prod (torusBasisAMap p)).2 0 < 0) ∧
    (∀ p : attachingRegion, torusBasisBMap p ∈ modelPuncturedTorus4D ∧
      torusBasisBMap p ∉ modelPuncturedTorus4DInt ∧
      (euc4ToEuc2Prod (torusBasisBMap p)).1 0 < 0) := by
  obtain ⟨S_ref, hGen, hTor, -, -, -⟩ := exists_genusOne_modelStage_radial_bound_ball_two_A3
  let j0 : Fin S_ref.toThickened.genus := (0 : Fin 1).cast hGen.symm
  have hAeq : (S_ref.toThickened.basisA j0).map = torusBasisAMap := funext fun p => by
    rw [S_ref.basisA_eq j0 p, hTor]; rfl
  have hBeq : (S_ref.toThickened.basisB j0).map = torusBasisBMap := funext fun p => by
    rw [S_ref.basisB_eq j0 p, hTor]; rfl
  have hIntSub : modelPuncturedTorus4DInt ⊆ S_ref.toThickened.intSet := by
    rw [S_ref.intSet_eq]
    intro z hz
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j0, by rwa [hTor, Set.image_id]⟩))
  have hcos_pos : ∀ w : ℝ, |w| ≤ 1 → 0 < Real.cos (w / 8) := fun w hw => by
    apply Real.cos_pos_of_mem_Ioo
    have h1 := abs_le.mp hw
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact ⟨by linarith, by linarith⟩
  refine ⟨hAeq ▸ (S_ref.toThickened.basisA j0).isEmbedding,
    hBeq ▸ (S_ref.toThickened.basisB j0).isEmbedding, ?_, fun p => ?_, fun p => ?_⟩
  · have hDisj := S_ref.toThickened.basis_pairwiseDisjoint (Sum.inl_ne_inr (a := j0) (b := j0))
    simpa only [Sum.elim_inl, Sum.elim_inr, hAeq, hBeq] using hDisj
  · have hB := S_ref.basisA_subset_bdry j0 ⟨p, by rw [hAeq]⟩
    rw [hTor, Set.image_id] at hB
    have hv0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * p.1.2.1 0) := by
      have h := hcos_pos (p.1.2.1 0) hv0
      rwa [show p.1.2.1 0 / 8 = (1 / 8 : ℝ) * p.1.2.1 0 by ring] at h
    have hsin : -1 ≤ Real.sin ((1 / 8 : ℝ) * p.1.2.1 1) := (abs_le.mp (Real.abs_sin_le_one _)).1
    have hneg : (euc4ToEuc2Prod (torusBasisAMap p)).2 0 < 0 := by
      simp only [torusBasisAMap, torusThickMap, rotAngle2D, torusAntiE0, torusBaseE0,
        euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, sub_zero, add_zero, mul_neg_one, mul_one]
      nlinarith
    exact ⟨hB.1, fun h => hB.2 (hIntSub h), hneg⟩
  · have hB := S_ref.basisB_subset_bdry j0 ⟨p, by rw [hBeq]⟩
    rw [hTor, Set.image_id] at hB
    have hv0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * p.1.2.1 0) := by
      have h := hcos_pos (p.1.2.1 0) hv0
      rwa [show p.1.2.1 0 / 8 = (1 / 8 : ℝ) * p.1.2.1 0 by ring] at h
    have hcos1 : Real.cos ((1 / 8 : ℝ) * p.1.2.1 1) ≤ 1 := (abs_le.mp (Real.abs_cos_le_one _)).2
    have hneg : (euc4ToEuc2Prod (torusBasisBMap p)).1 0 < 0 := by
      simp only [torusBasisBMap, torusThickMap, rotAngle2D, torusAntiE0,
        euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, sub_zero, add_zero, mul_neg_one]
      nlinarith
    exact ⟨hB.1, fun h => hB.2 (hIntSub h), hneg⟩

private def genusOneBasisA_A3 : FramedDiskBoundary Euc4 ∅ where
  map := torusBasisAMap
  isEmbedding := torusBasis_props_A3.1
  disjoint_obstacle := disjoint_empty _

private def genusOneBasisB_A3 : FramedDiskBoundary Euc4 ∅ where
  map := torusBasisBMap
  isEmbedding := torusBasis_props_A3.2.1
  disjoint_obstacle := disjoint_empty _

/-- Open positive-positive first-coordinate quadrant in `Euc4 = ℝ² × ℝ²`.
Contains the entire image `genusOneBaseMapA3 '' modelBaseDomA3` (both the root base AND the
omitted chord hole) and is completely disjoint from all higher stages and all top caps of
`euclideanHeight2ModelGrope_A3`. -/
def euclideanPosPosQuadA3 : Set Euc4 :=
  {z : Euc4 | 0 < (euc4ToEuc2Prod z).1 0 ∧ 0 < (euc4ToEuc2Prod z).2 0}

lemma isOpen_euclideanPosPosQuadA3 : IsOpen euclideanPosPosQuadA3 :=
  (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous)).inter
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous))

/-- The open omitted chord-hole region `torusChordMap '' {‖q‖ < 1/64 ∧ ‖v‖ < 3/2}` inside
`euclideanPosPosQuadA3`, completely disjoint from `euclideanHeight2ModelGrope_A3`. -/
def euclideanChordHoleA3 : Set Euc4 :=
  torusChordMap '' {z : Euc4 | ‖euc4FstCLM z‖ < 1 / 64 ∧ ‖euc4SndCLM z‖ < 3 / 2}

lemma torusChordMap_mem_posPos_A3 {z : Euc4} (hq : ‖euc4FstCLM z‖ < 1 / 2)
    (hv : ‖euc4SndCLM z‖ < 3 / 2) : torusChordMap z ∈ euclideanPosPosQuadA3 := by
  have hqi (i : Fin 2) : |(euc4ToEuc2Prod z).1 i| < 1 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).1 i).trans_lt hq
  have hvi (i : Fin 2) : |(euc4ToEuc2Prod z).2 i| < 3 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 i).trans_lt hv
  have hsq (i : Fin 2) : ((euc4ToEuc2Prod z).1 i) ^ 2 < 1 / 4 := by
    rw [← sq_abs]; nlinarith [hqi i, abs_nonneg ((euc4ToEuc2Prod z).1 i)]
  change 0 < (euc4ToEuc2Prod (torusChordMap z)).1 0 ∧ 0 < (euc4ToEuc2Prod (torusChordMap z)).2 0
  simp only [torusChordMap, torusThickMap, chordS1, euc4ToEuc2Prod_euc2ProdToEuc4,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  exact ⟨mul_pos (by linarith [(abs_lt.mp (hvi 0)).1]) (by linarith [hsq 0]),
    mul_pos (by linarith [(abs_lt.mp (hvi 1)).1]) (by linarith [hsq 1])⟩

/-- Every point of `modelBaseDomA3` maps into the positive-positive open quadrant `euclideanPosPosQuadA3`. -/
lemma genusOneBaseMapA3_maps_dom_posPos {z : Euc4} (hz : z ∈ modelBaseDomA3) :
    genusOneBaseMapA3 z ∈ euclideanPosPosQuadA3 := by
  have h1 : ‖euc4FstCLM (invertBaseA3 z)‖ < 1 / 2 := by
    rw [norm_invertBaseA3_first, div_lt_iff₀ (by linarith [hz.1])]; linarith [hz.1]
  have h2 : ‖euc4SndCLM (invertBaseA3 z)‖ < 3 / 2 := by
    simpa [invertBaseA3, euc4SndCLM] using hz.2
  exact torusChordMap_mem_posPos_A3 h1 h2

lemma euclideanChordHoleA3_subset_posPos : euclideanChordHoleA3 ⊆ euclideanPosPosQuadA3 := by
  rintro _ ⟨z, ⟨hq, hv⟩, rfl⟩
  exact torusChordMap_mem_posPos_A3 (by linarith) hv

/-- **Transparent Genus-1 Euclidean Model Stage (`genusOneModelStage_A3`)**:
Built directly without any opaque disc-moving diffeomorphism:
- `genus = 1` (`rfl`),
- `baseMap = genusOneBaseMapA3` (`= torusChordMap ∘ invertBaseA3`, `rfl`),
- `baseOpenDom = modelBaseDomA3` (`rfl`),
- `torusMap 0 = id` (`rfl`),
- `basisA 0.map = torusBasisAMap` (`rfl`), `basisB 0.map = torusBasisBMap` (`rfl`). -/
def genusOneModelStage_A3 : SmoothModelSurfaceStage4D genusOneBaseBoundaryA3 where
  toThickened := {
    genus := 1
    thickening :=
      genusOneBaseMapA3 '' (handleToEuc4 '' puncturedDiscBase 1 (by omega)) ∪
        ⋃ _ : Fin 1, id '' modelPuncturedTorus4D
    isCompact_thickening :=
      (((isCompact_puncturedDiscBase 1 (by omega)).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
          (genusOneBaseA3_smooth.continuousOn.mono genusOneBaseA3_base_subset_dom)).union
        (isCompact_iUnion fun _ => by rw [Set.image_id]; exact isCompact_modelPuncturedTorus4D_A3)
    disjoint_K := disjoint_empty _
    bdry_subset := by
      rintro _ ⟨p, rfl⟩
      exact Or.inl ⟨handleToEuc4 p.1, ⟨p.1, (puncturedDiscBase_one_iff p.1).mpr
        (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩, rfl⟩
    intSet :=
      genusOneBaseMapA3 '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j : Fin 1, punctureRadius 1 < ‖(p.1 : Euc2) - punctureCenter 1 j‖})) ∪
      (⋃ _ : Fin 1, id '' modelPuncturedTorus4DInt) ∪
      (⋃ j : Fin 1, genusOneBaseMapA3 '' (handleToEuc4 ''
        (punctureSeam 1 j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
    isOpen_intSet := by
      have hopen_baseInt : IsOpen (genusOneBaseMapA3 '' (handleToEuc4 '' (handleInterior ∩
          {p : StandardHandle | ∀ j : Fin 1, punctureRadius 1 < ‖(p.1 : Euc2) - punctureCenter 1 j‖}))) := by
        let W0 : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1 ∧ (1 / 16 : ℝ) < ‖euc4FstCLM z‖}
        have hW0_open : IsOpen W0 :=
          (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
              (isOpen_lt continuous_const euc4FstCLM.continuous.norm))
        have hW0_eq : handleToEuc4 '' (handleInterior ∩
            {p : StandardHandle | ∀ j : Fin 1, punctureRadius 1 < ‖(p.1 : Euc2) - punctureCenter 1 j‖}) = W0 := by
          ext z; constructor
          · rintro ⟨p, ⟨⟨hp1, hp2⟩, hpr⟩, rfl⟩
            refine ⟨by simpa [handleToEuc4, euc4FstCLM] using mem_ball_zero_iff.mp hp1,
              by simpa [handleToEuc4, euc4SndCLM] using mem_ball_zero_iff.mp hp2,
              by simpa [handleToEuc4, euc4FstCLM, punctureCenter_one_zero_A3, punctureRadius_one_A3] using hpr 0⟩
          · rintro ⟨hz1, hz2, hz16⟩
            let p : StandardHandle := (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz1.le⟩,
              ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz2.le⟩)
            refine ⟨p, ⟨⟨mem_ball_zero_iff.mpr hz1, mem_ball_zero_iff.mpr hz2⟩, fun j => ?_⟩,
              euc2ProdToEuc4_euc4ToEuc2Prod z⟩
            have hj : j = 0 := Subsingleton.elim j 0; subst hj
            simpa [p, punctureCenter_one_zero_A3, punctureRadius_one_A3] using hz16
        have hW0_sub : W0 ⊆ modelBaseDomA3 := fun z hz => ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩
        rw [hW0_eq]
        exact isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_modelBaseDomA3
          genusOneBaseA3_smooth.contMDiffOn
          (fun z hz => by simpa [chartAt_self_eq] using genusOneBaseA3_bijective_fderiv z hz) hW0_open hW0_sub
      rw [isOpen_iff_mem_nhds]
      rintro y ((hy | hy) | hy)
      · exact Filter.mem_of_superset (hopen_baseInt.mem_nhds hy) (subset_union_of_subset_left subset_union_left _)
      · rcases mem_iUnion.mp hy with ⟨j, hyj⟩
        rw [Set.image_id] at hyj
        exact Filter.mem_of_superset (isOpen_modelPuncturedTorus4DInt_A3.mem_nhds hyj)
          (subset_union_of_subset_left (subset_union_of_subset_right
            (by rw [Set.iUnion_const, Set.image_id]) _) _)
      · rcases mem_iUnion.mp hy with ⟨j, _, ⟨p, ⟨hps, hpv⟩, rfl⟩, rfl⟩
        have hp16 : ‖(p.1 : Euc2)‖ = 1 / 16 := (punctureSeam_one_iff j p).mp hps
        obtain ⟨W, hW_open, hMem, hW_sub⟩ := genusOne_seam_open_A3 p hp16 hpv
        refine Filter.mem_of_superset (hW_open.mem_nhds hMem) (hW_sub.trans ?_)
        rintro z ((⟨_, ⟨q, ⟨hq_int, hq16⟩, rfl⟩, rfl⟩ | hzT) | ⟨_, ⟨q, ⟨hq16, hqv⟩, rfl⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨handleToEuc4 q, ⟨q, ⟨hq_int, fun l => by
            have hl : l = 0 := Subsingleton.elim l 0; subst hl
            simpa [punctureCenter_one_zero_A3, punctureRadius_one_A3] using hq16⟩, rfl⟩, rfl⟩)
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨0, by rwa [Set.image_id]⟩))
        · exact Or.inr (mem_iUnion.mpr ⟨0, ⟨handleToEuc4 q, ⟨q, ⟨(punctureSeam_one_iff 0 q).mpr hq16, hqv⟩, rfl⟩, rfl⟩⟩)
    intSet_subset := by
      rintro y ((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hy) | hy)
      · exact Or.inl ⟨handleToEuc4 p, ⟨p, fun j => (hp.2 j).le, rfl⟩, rfl⟩
      · rcases mem_iUnion.mp hy with ⟨j, z, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, _, ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩, rfl⟩)
      · rcases mem_iUnion.mp hy with ⟨j, _, ⟨p, ⟨hps, -⟩, rfl⟩, rfl⟩
        exact Or.inl ⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase (by omega) j hps, rfl⟩, rfl⟩
    coreSurface :=
      genusOneBaseMapA3 '' (handleToEuc4 '' (puncturedDiscBase 1 (by omega) ∩
        {p : StandardHandle | (p.2 : Euc2) = 0})) ∪
      ⋃ _ : Fin 1, id '' modelPuncturedTorusCore
    isCompact_coreSurface := by
      have hcpt_b : IsCompact (handleToEuc4 '' (puncturedDiscBase 1 (by omega) ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) :=
        ((isCompact_puncturedDiscBase 1 (by omega)).inter_right
          (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
          isEmbedding_handleToEuc4.continuous
      exact (hcpt_b.image_of_continuousOn (genusOneBaseA3_smooth.continuousOn.mono
          ((image_mono inter_subset_left).trans genusOneBaseA3_base_subset_dom))).union
        (isCompact_iUnion fun _ => by rw [Set.image_id]; exact isCompact_modelPuncturedTorusCore_A3)
    coreSurface_subset :=
      union_subset (subset_union_of_subset_left (image_mono (image_mono inter_subset_left)) _)
        (subset_union_of_subset_right (iUnion_mono fun _ => image_mono (by
          rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩)) _)
    isSmooth2DTrace_core := by
      have hbase_trace : IsSmooth2DTrace (genusOneBaseMapA3 '' (handleToEuc4 ''
          (puncturedDiscBase 1 (by omega) ∩ {q : StandardHandle | (q.2 : Euc2) = 0}))) := by
        let emb0 : Euc2 → Euc4 := fun x => euc2ProdToEuc4 (x, 0)
        have hemb0_cd : ContDiff ℝ ∞ emb0 := contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
        let Ab : Set Euc2 := {x : Euc2 | ‖x‖ ≤ 1 ∧ (1 / 16 : ℝ) ≤ ‖x‖}
        have hAb_eq : genusOneBaseMapA3 '' (handleToEuc4 '' (puncturedDiscBase 1 (by omega) ∩
            {q : StandardHandle | (q.2 : Euc2) = 0})) = (genusOneBaseMapA3 ∘ emb0) '' Ab := by
          ext y; constructor
          · rintro ⟨_, ⟨q, ⟨hqp, hqv⟩, rfl⟩, rfl⟩
            refine ⟨q.1.1, ⟨mem_closedBall_zero_iff.mp q.1.2, (puncturedDiscBase_one_iff q).mp hqp⟩, ?_⟩
            change genusOneBaseMapA3 (euc2ProdToEuc4 (q.1.1, 0)) = genusOneBaseMapA3 (handleToEuc4 q)
            unfold handleToEuc4; rw [show (q.2 : Euc2) = 0 from hqv]
          · rintro ⟨x, ⟨hx1, hxp⟩, rfl⟩
            let q : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
            exact ⟨handleToEuc4 q, ⟨q, ⟨(puncturedDiscBase_one_iff q).mpr hxp, rfl⟩, rfl⟩, rfl⟩
        have hAb_sub : Ab ⊆ emb0 ⁻¹' modelBaseDomA3 := fun x hx =>
          genusOneBaseA3_base_subset_dom ⟨(⟨x, mem_closedBall_zero_iff.mpr hx.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
            (puncturedDiscBase_one_iff _).mpr hx.2, rfl⟩
        rw [hAb_eq]
        exact isSmooth2DTrace_of_contMDiffOn_euc2 (isOpen_modelBaseDomA3.preimage hemb0_cd.continuous) hAb_sub
          (genusOneBaseA3_smooth.contMDiffOn.comp hemb0_cd.contMDiff.contMDiffOn fun _ hz => hz)
      have htor_trace : IsSmooth2DTrace (⋃ _ : Fin 1, id '' modelPuncturedTorusCore) := by
        rw [Set.iUnion_const, Set.image_id]; exact isSmooth2DTrace_modelPuncturedTorusCore_A3
      exact hbase_trace.union htor_trace
    core_bdry_subset := by
      rintro _ ⟨z, -, rfl⟩
      let p : StandardHandle := (boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact Or.inl ⟨handleToEuc4 p, ⟨p, ⟨(puncturedDiscBase_one_iff p).mpr
        (by change (1 / 16 : ℝ) ≤ ‖(z : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp z.2]; norm_num), rfl⟩, rfl⟩, rfl⟩
    basisA := fun _ => genusOneBasisA_A3
    basisB := fun _ => genusOneBasisB_A3
    basisA_subset := fun j => by
      rintro _ ⟨p, rfl⟩; exact Or.inr (mem_iUnion.mpr ⟨j, ⟨torusBasisAMap p, (torusBasis_props_A3.2.2.2.1 p).1, rfl⟩⟩)
    basisB_subset := fun j => by
      rintro _ ⟨p, rfl⟩; exact Or.inr (mem_iUnion.mpr ⟨j, ⟨torusBasisBMap p, (torusBasis_props_A3.2.2.2.2 p).1, rfl⟩⟩)
    basis_pairwiseDisjoint := by
      intro x y hxy
      rcases x with i | i <;> rcases y with j | j
      · exact (hxy (congrArg Sum.inl (Subsingleton.elim i j))).elim
      · exact torusBasis_props_A3.2.2.1
      · exact torusBasis_props_A3.2.2.1.symm
      · exact (hxy (congrArg Sum.inr (Subsingleton.elim i j))).elim }
  genus_pos := le_rfl
  baseMap := genusOneBaseMapA3
  baseOpenDom := modelBaseDomA3
  isOpen_baseOpenDom := isOpen_modelBaseDomA3
  contMDiffOn_baseMap := genusOneBaseA3_smooth.contMDiffOn
  bij_fderiv_baseMap := fun z hz => by simpa [chartAt_self_eq] using genusOneBaseA3_bijective_fderiv z hz
  base_subset_dom := genusOneBaseA3_base_subset_dom
  injOn_base := genusOneBaseA3_injOn.mono genusOneBaseA3_base_subset_dom
  agrees_b := fun _ => rfl
  torusMap := fun _ => id
  torusOpenDom := fun _ => Set.univ
  isOpen_torusOpenDom := fun _ => isOpen_univ
  contMDiffOn_torusMap := fun _ => contMDiffOn_id
  bij_fderiv_torusMap := fun _ z _ => by simpa [chartAt_self_eq, fderiv_fun_id] using Function.bijective_id
  torus_subset_dom := fun _ => subset_univ _
  injOn_torus := fun _ => injOn_id _
  torus_pw_disjoint := fun i j h => (h (Subsingleton.elim i j)).elim
  seamParam := fun _ => genusOneSeamHomeomorphA3
  seam_glue := genusOneBaseA3_seam_glue
  base_inter_torus := genusOneBaseA3_inter_torus
  thickening_eq := rfl
  intSet_eq := rfl
  coreSurface_eq := rfl
  basisA_subset_bdry := fun _ => by
    rintro _ ⟨p, rfl⟩
    obtain ⟨hmem, hnint, hneg⟩ := torusBasis_props_A3.2.2.2.1 p
    refine ⟨⟨torusBasisAMap p, hmem, rfl⟩, ?_⟩
    rintro ((⟨_, ⟨q, hq, rfl⟩, hEq⟩ | hU) | hU)
    · have hPos := genusOneBaseMapA3_maps_dom_posPos (genusOneBaseA3_base_subset_dom ⟨q, fun j => (hq.2 j).le, rfl⟩)
      have hEq' : genusOneBaseMapA3 (handleToEuc4 q) = torusBasisAMap p := hEq
      rw [hEq'] at hPos; linarith [hPos.2]
    · rcases mem_iUnion.mp hU with ⟨_, _, ht, hEqT⟩
      have hEqT' : _ = torusBasisAMap p := hEqT
      exact hnint (hEqT' ▸ ht)
    · rcases mem_iUnion.mp hU with ⟨j, _, ⟨q, ⟨hqs, -⟩, rfl⟩, hEq⟩
      have hPos := genusOneBaseMapA3_maps_dom_posPos
        (genusOneBaseA3_base_subset_dom ⟨q, punctureSeam_subset_puncturedDiscBase (by omega) j hqs, rfl⟩)
      have hEq' : genusOneBaseMapA3 (handleToEuc4 q) = torusBasisAMap p := hEq
      rw [hEq'] at hPos; linarith [hPos.2]
  basisB_subset_bdry := fun _ => by
    rintro _ ⟨p, rfl⟩
    obtain ⟨hmem, hnint, hneg⟩ := torusBasis_props_A3.2.2.2.2 p
    refine ⟨⟨torusBasisBMap p, hmem, rfl⟩, ?_⟩
    rintro ((⟨_, ⟨q, hq, rfl⟩, hEq⟩ | hU) | hU)
    · have hPos := genusOneBaseMapA3_maps_dom_posPos (genusOneBaseA3_base_subset_dom ⟨q, fun j => (hq.2 j).le, rfl⟩)
      have hEq' : genusOneBaseMapA3 (handleToEuc4 q) = torusBasisBMap p := hEq
      rw [hEq'] at hPos; linarith [hPos.1]
    · rcases mem_iUnion.mp hU with ⟨_, _, ht, hEqT⟩
      have hEqT' : _ = torusBasisBMap p := hEqT
      exact hnint (hEqT' ▸ ht)
    · rcases mem_iUnion.mp hU with ⟨j, _, ⟨q, ⟨hqs, -⟩, rfl⟩, hEq⟩
      have hPos := genusOneBaseMapA3_maps_dom_posPos
        (genusOneBaseA3_base_subset_dom ⟨q, punctureSeam_subset_puncturedDiscBase (by omega) j hqs, rfl⟩)
      have hEq' : genusOneBaseMapA3 (handleToEuc4 q) = torusBasisBMap p := hEq
      rw [hEq'] at hPos; linarith [hPos.1]
  basisA_eq := fun _ _ => rfl
  basisB_eq := fun _ _ => rfl

@[simp] lemma genusOneModelStage_A3_genus : genusOneModelStage_A3.toThickened.genus = 1 := rfl
@[simp] lemma genusOneModelStage_A3_baseMap : genusOneModelStage_A3.baseMap = genusOneBaseMapA3 := rfl
@[simp] lemma genusOneModelStage_A3_baseOpenDom : genusOneModelStage_A3.baseOpenDom = modelBaseDomA3 := rfl
@[simp] lemma genusOneModelStage_A3_torusMap (j : Fin genusOneModelStage_A3.toThickened.genus) :
    genusOneModelStage_A3.torusMap j = id := rfl
@[simp] lemma genusOneModelStage_A3_seamParam (j : Fin genusOneModelStage_A3.toThickened.genus) :
    genusOneModelStage_A3.seamParam j = genusOneSeamHomeomorphA3 := rfl
@[simp] lemma genusOneModelStage_A3_basisA_map (j : Fin genusOneModelStage_A3.toThickened.genus) :
    (genusOneModelStage_A3.toThickened.basisA j).map = torusBasisAMap := rfl
@[simp] lemma genusOneModelStage_A3_basisB_map (j : Fin genusOneModelStage_A3.toThickened.genus) :
    (genusOneModelStage_A3.toThickened.basisB j).map = torusBasisBMap := rfl

lemma genusOneModelStage_A3_thickening_radial_bound {z : Euc4}
    (hz : z ∈ genusOneModelStage_A3.toThickened.thickening) :
    (‖(euc4ToEuc2Prod z).1‖ - 1) ^ 2 + (‖(euc4ToEuc2Prod z).2‖ - 1) ^ 2 ≤ 1 / 16 ∧
    z ∈ Metric.ball (0 : Euc4) 2 := by
  rw [genusOneModelStage_A3.thickening_eq] at hz
  rcases hz with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hU
  · have hq : ‖euc4FstCLM (invertBaseA3 (handleToEuc4 p))‖ < 1 :=
      (invertBaseA3_maps (genusOneBaseDomA3_of_ge p ((puncturedDiscBase_one_iff p).mp hp))).1
    let c := chordPairA3 (euc4FstCLM (invertBaseA3 (handleToEuc4 p))) hq
    have hEq : genusOneBaseMapA3 (handleToEuc4 p) = torusThickMap c.1.1 c.2.1 p.2.1 := by
      simp [genusOneBaseMapA3, c, chordPairA3, torusChordMap, invertBaseA3, euc4FstCLM, euc4SndCLM, handleToEuc4]
    rw [genusOneModelStage_A3_baseMap, hEq]
    exact ⟨torusThickMap_radial_sq_bound_A3 (mem_sphere_zero_iff_norm.mp c.1.2)
        (mem_sphere_zero_iff_norm.mp c.2.2) (mem_closedBall_zero_iff.mp p.2.2),
      torusThickMap_mem_ball_two_A3 (mem_sphere_zero_iff_norm.mp c.1.2)
        (mem_sphere_zero_iff_norm.mp c.2.2) (mem_closedBall_zero_iff.mp p.2.2)⟩
  · rcases mem_iUnion.mp hU with ⟨_, hT⟩
    rw [genusOneModelStage_A3_torusMap, Set.image_id] at hT
    rcases hT with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
    exact ⟨torusThickMap_radial_sq_bound_A3 (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2),
      torusThickMap_mem_ball_two_A3 (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)⟩

/-! ### Section 3: Outside-Handle Avoidance, Chord Hole, and Concrete Height-2 Model Grope -/

/-- Points of `modelBaseDomA3` with `1/16 < ‖z.1‖` stay strictly outside `modelPuncturedTorus4D`. -/
lemma genusOneBaseMapA3_avoids_torus_of_gt {z : Euc4} (hz : z ∈ modelBaseDomA3)
    (hgt : (1 / 16 : ℝ) < ‖euc4FstCLM z‖) :
    genusOneBaseMapA3 z ∉ modelPuncturedTorus4D := by
  rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, -⟩, hEq⟩
  have hq_inv : ‖euc4FstCLM (invertBaseA3 z)‖ < 1 / 4 := by
    rw [norm_invertBaseA3_first, div_lt_iff₀ (by linarith [hz.1])]; linarith
  have hmaps := invertBaseA3_maps hz
  have hc := congrArg chord4DInvA3 hEq
  rw [genusOneBaseMapA3, Function.comp_apply, chordMap_leftInverse_A3 _ hmaps] at hc
  have hv_norm : ‖euc4SndCLM (invertBaseA3 z)‖ ≤ 1 := by
    have hv_eq : euc4SndCLM (invertBaseA3 z) = euc4SndCLM (chord4DInvA3 (torusThickMap θ.1 φ.1 v.1)) :=
      congrArg euc4SndCLM hc.symm
    have hv_val : euc4SndCLM (chord4DInvA3 (torusThickMap θ.1 φ.1 v.1)) = v.1 := by
      have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2))
      have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2))
      have hn1 : ‖(1 + (1 / 4 : ℝ) * v.1 0) • θ.1‖ = 1 + (1 / 4 : ℝ) * v.1 0 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      have hn2 : ‖(1 + (1 / 4 : ℝ) * v.1 1) • φ.1‖ = 1 + (1 / 4 : ℝ) * v.1 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp φ.2, mul_one]
      ext i; fin_cases i
      · change 4 * (‖(euc4ToEuc2Prod (torusThickMap θ.1 φ.1 v.1)).1‖ - 1) = v.1 0
        rw [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, hn1]; ring
      · change 4 * (‖(euc4ToEuc2Prod (torusThickMap θ.1 φ.1 v.1)).2‖ - 1) = v.1 1
        rw [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, hn2]; ring
    rw [hv_eq, hv_val]; exact mem_closedBall_zero_iff.mp v.2
  have hmem : torusChordMap (euc2ProdToEuc4 (euc4FstCLM (invertBaseA3 z), euc4SndCLM (invertBaseA3 z))) ∈
      modelPuncturedTorus4D := by
    have he : euc2ProdToEuc4 (euc4FstCLM (invertBaseA3 z), euc4SndCLM (invertBaseA3 z)) = invertBaseA3 z :=
      euc2ProdToEuc4_euc4ToEuc2Prod _
    rw [he]; exact ⟨((θ, φ), v), ⟨hθφ, trivial⟩, hEq⟩
  have hge := (chordMap_model_iff_A3 (by linarith) ⟨euc4SndCLM (invertBaseA3 z), mem_closedBall_zero_iff.mpr hv_norm⟩).mp hmem
  linarith

/-- Any point `z ∈ modelBaseDomA3` with `1/16 < ‖z.1‖` that lies outside the closed unit handle
`{‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1}` maps under `genusOneBaseMapA3` outside the ENTIRE Stage-1 thickening! -/
lemma genusOneBaseMapA3_avoids_stage1_of_outside_handle {z : Euc4} (hz : z ∈ modelBaseDomA3)
    (hgt : (1 / 16 : ℝ) < ‖euc4FstCLM z‖)
    (hout : 1 < ‖euc4FstCLM z‖ ∨ 1 < ‖euc4SndCLM z‖) :
    genusOneBaseMapA3 z ∉ genusOneModelStage_A3.toThickened.thickening := by
  rw [genusOneModelStage_A3.thickening_eq]
  rintro (⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hU)
  · have hEq' := genusOneBaseA3_injOn (genusOneBaseA3_base_subset_dom ⟨p, hp, rfl⟩) hz hEq
    rcases hout with h1 | h2
    · have hp1 : ‖euc4FstCLM (handleToEuc4 p)‖ ≤ 1 := by
        simpa [handleToEuc4, euc4FstCLM] using mem_closedBall_zero_iff.mp p.1.2
      rw [hEq'] at hp1; linarith
    · have hp2 : ‖euc4SndCLM (handleToEuc4 p)‖ ≤ 1 := by
        simpa [handleToEuc4, euc4SndCLM] using mem_closedBall_zero_iff.mp p.2.2
      rw [hEq'] at hp2; linarith
  · rcases mem_iUnion.mp hU with ⟨_, hT⟩
    rw [genusOneModelStage_A3_torusMap, Set.image_id] at hT
    exact genusOneBaseMapA3_avoids_torus_of_gt hz hgt hT

lemma genusOneModelStage_A3_disjoint_chordHole :
    Disjoint genusOneModelStage_A3.toThickened.thickening euclideanChordHoleA3 := by
  rw [Set.disjoint_right]
  rintro _ ⟨z, ⟨hq, hv⟩, rfl⟩ hmem
  by_cases hz0 : euc4FstCLM z = 0
  · rw [genusOneModelStage_A3.thickening_eq] at hmem
    have hmaps : z ∈ chordDomA3 := ⟨by linarith, hv⟩
    rcases hmem with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hU
    · have hp16 := (puncturedDiscBase_one_iff p).mp hp
      have hc := congrArg (fun w => ‖euc4FstCLM (chord4DInvA3 w)‖) hEq
      change ‖euc4FstCLM (chord4DInvA3 (torusChordMap (invertBaseA3 (handleToEuc4 p))))‖ =
        ‖euc4FstCLM (chord4DInvA3 (torusChordMap z))‖ at hc
      rw [chordMap_leftInverse_A3 _ hmaps,
        chordMap_leftInverse_A3 _ (invertBaseA3_maps (genusOneBaseDomA3_of_ge p hp16)),
        genusOneBaseA3_norm, hz0, norm_zero] at hc
      have hpos : (0 : ℝ) < (1 / 64 : ℝ) / ‖(p.1 : Euc2)‖ := div_pos (by norm_num) (by linarith)
      linarith
    · rcases mem_iUnion.mp hU with ⟨_, hT⟩
      rw [genusOneModelStage_A3_torusMap, Set.image_id] at hT
      rcases hT with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, -⟩, hEq⟩
      have h0 := congrArg (fun w => (euc4ToEuc2Prod w).1 1) hEq
      have h1 := congrArg (fun w => (euc4ToEuc2Prod w).2 1) hEq
      have hq0 : (euc4ToEuc2Prod z).1 0 = 0 := by change euc4FstCLM z 0 = 0; rw [hz0]; rfl
      have hq1 : (euc4ToEuc2Prod z).1 1 = 0 := by change euc4FstCLM z 1 = 0; rw [hz0]; rfl
      have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2))
      have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2))
      simp only [torusChordMap, torusThickMap, chordS1, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, hq0, hq1, zero_mul, mul_zero] at h0 h1
      have hθ1 : θ.1 1 = 0 := (mul_eq_zero.mp h0).resolve_left (by linarith)
      have hφ1 : φ.1 1 = 0 := (mul_eq_zero.mp h1).resolve_left (by linarith)
      have hpos := torusChordMap_mem_posPos_A3 (by linarith) hv
      rw [← hEq] at hpos
      simp only [euclideanPosPosQuadA3, Set.mem_ofPred_eq, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4,
        PiLp.smul_apply, smul_eq_mul] at hpos
      have hθ0_pos : 0 < θ.1 0 := pos_of_mul_pos_right hpos.1 (by linarith)
      have hφ0_pos : 0 < φ.1 0 := pos_of_mul_pos_right hpos.2 (by linarith)
      have hθsq : θ.1 0 ^ 2 = 1 := by
        have := euc2_norm_sq_expand θ.1; rw [mem_sphere_zero_iff_norm.mp θ.2, hθ1] at this; linarith
      have hφsq : φ.1 0 ^ 2 = 1 := by
        have := euc2_norm_sq_expand φ.1; rw [mem_sphere_zero_iff_norm.mp φ.2, hφ1] at this; linarith
      have hθ_eq : θ.1 = torusBaseE0 := by
        ext i; fin_cases i
        · change θ.1 0 = 1; nlinarith
        · change θ.1 1 = 0; exact hθ1
      have hφ_eq : φ.1 = torusBaseE0 := by
        ext i; fin_cases i
        · change φ.1 0 = 1; nlinarith
        · change φ.1 1 = 0; exact hφ1
      change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hθφ
      rw [hθ_eq, hφ_eq, sub_self, norm_zero] at hθφ; norm_num at hθφ
  · have hpos : 0 < ‖euc4FstCLM z‖ := norm_pos_iff.mpr hz0
    let w := invertBaseA3 z
    have hw_gt : 1 < ‖euc4FstCLM w‖ := by
      dsimp only [w]; rw [norm_invertBaseA3_first, one_lt_div hpos]; exact hq
    have hw_dom : w ∈ modelBaseDomA3 := ⟨by linarith, by simpa [w, invertBaseA3, euc4SndCLM] using hv⟩
    have hw_eq : genusOneBaseMapA3 w = torusChordMap z := by
      change torusChordMap (invertBaseA3 (invertBaseA3 z)) = torusChordMap z
      rw [invertBaseA3_involutive z]
    exact genusOneBaseMapA3_avoids_stage1_of_outside_handle hw_dom (by linarith) (Or.inl hw_gt) (hw_eq.symm ▸ hmem)

private def j0_A3 : Fin genusOneModelStage_A3.toThickened.genus :=
  ⟨0, genusOneModelStage_A3.genus_pos⟩

private lemma fin_eq_j0_A3 (j : Fin genusOneModelStage_A3.toThickened.genus) : j = j0_A3 :=
  Fin.ext (by have h := j.isLt; change j.val < 1 at h; change j.val = 0; omega)

/-- Auxiliary packed construction of `euclideanHeight2ModelGrope_A3` carrying the geometric bounds
on its upgraded Stage-2 children so they can be exposed as top-level public theorems. -/
private def euclideanHeight2Pack_A3 :
    { G : SmoothModelGrope4D genusOneBaseBoundaryA3 2 //
      G.stage = genusOneModelStage_A3 ∧
      G.HasFiniteTopCapDoublePoints ∧
      (∀ j, (G.childA j).stage.toThickened.genus = 1) ∧
      (∀ j, (G.childB j).stage.toThickened.genus = 1) ∧
      (∀ j, SmoothModelGrope4D.carrier (h := 1) (G.childA j) ⊆ Metric.ball (0 : Euc4) 2) ∧
      (∀ j, SmoothModelGrope4D.carrier (h := 1) (G.childB j) ⊆ Metric.ball (0 : Euc4) 2) ∧
      (∀ j, ∀ z ∈ SmoothModelGrope4D.carrier (h := 1) (G.childA j), (euc4ToEuc2Prod z).2 0 < -(3 / 4 : ℝ)) ∧
      (∀ j, ∀ z ∈ SmoothModelGrope4D.carrier (h := 1) (G.childB j), (euc4ToEuc2Prod z).1 0 < 0) ∧
      (∀ j l, Function.Injective ((G.childA j).childA l).disc.framing) ∧
      (∀ j l, Function.Injective ((G.childA j).childB l).disc.framing) ∧
      (∀ j l, Function.Injective ((G.childB j).childA l).disc.framing) ∧
      (∀ j l, Function.Injective ((G.childB j).childB l).disc.framing) ∧
      (∀ j l, ((G.childA j).childA l).disc.doublePoints = ∅) ∧
      (∀ j l, ((G.childA j).childB l).disc.doublePoints = ∅) ∧
      (∀ j l, ((G.childB j).childA l).disc.doublePoints = ∅) ∧
      (∀ j l, ((G.childB j).childB l).disc.doublePoints = ∅) } :=
  Classical.choice (by
    obtain ⟨bA, CA, hMapA, hInjA, _, hRadA, hBallA, hSepA⟩ :=
      exists_euclidean_framed_basisA_cap_ball_two_A3
    obtain ⟨bB, CB, hMapB, hInjB, _, hRadB, hBallB, hSepB⟩ :=
      exists_euclidean_framed_basisB_cap_radial_ball_two_A3
    let CA' : SmoothCap4D (genusOneModelStage_A3.toThickened.basisA j0_A3) :=
      CA.retagBoundary (fun p => congrFun hMapA p)
    let CB' : SmoothCap4D (genusOneModelStage_A3.toThickened.basisB j0_A3) :=
      CB.retagBoundary (fun p => congrFun hMapB p)
    obtain ⟨GA0, hGA_gen, hGA_car, hGA_sdiff, hGA_caps, hGA_iA, hGA_iB, hGA_dA, hGA_dB, _⟩ :=
      upgrade_embedded_cap_to_height1_A3 CA' hInjA
    obtain ⟨GB0, hGB_gen, hGB_car, hGB_sdiff, hGB_caps, hGB_iA, hGB_iB, hGB_dA, hGB_dB, _⟩ :=
      upgrade_embedded_cap_to_height1_A3 CB' hInjB
    have hDisj_CA_CB : Disjoint (Set.range CA'.disc.framing) (Set.range CB'.disc.framing) := by
      rw [Set.disjoint_left]; intro z hzA hzB
      obtain ⟨h1 | h2, _⟩ := hSepA z hzA
      · linarith [(hSepB z hzB).1]
      · linarith [(hSepB z hzB).2.1]
    have hOpenA_disj : Disjoint (CA'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        genusOneModelStage_A3.toThickened.thickening := by
      rw [Set.disjoint_left]; intro z hzA hzS
      linarith [(genusOneModelStage_A3_thickening_radial_bound hzS).1, hRadA z hzA]
    have hOpenB_disj : Disjoint (CB'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        genusOneModelStage_A3.toThickened.thickening := by
      rw [Set.disjoint_left]; intro z hzB hzS
      linarith [(genusOneModelStage_A3_thickening_radial_bound hzS).1, hRadB z hzB]
    have hGA_body_inter : GA0.bodyCarrier ∩ genusOneModelStage_A3.toThickened.thickening =
        Set.range (genusOneModelStage_A3.toThickened.basisA j0_A3).map := by
      refine subset_antisymm ?_ (subset_inter
        ((GA0.stage.toThickened.bdry_subset.trans subset_union_left).trans subset_union_left)
        (genusOneModelStage_A3.toThickened.basisA_subset j0_A3))
      rintro z ⟨hzG, hzS⟩
      by_contra hnb
      exact Set.disjoint_left.mp hOpenA_disj (hGA_sdiff ⟨hzG, hnb⟩) hzS
    have hGB_body_inter : GB0.bodyCarrier ∩ genusOneModelStage_A3.toThickened.thickening =
        Set.range (genusOneModelStage_A3.toThickened.basisB j0_A3).map := by
      refine subset_antisymm ?_ (subset_inter
        ((GB0.stage.toThickened.bdry_subset.trans subset_union_left).trans subset_union_left)
        (genusOneModelStage_A3.toThickened.basisB_subset j0_A3))
      rintro z ⟨hzG, hzS⟩
      by_contra hnb
      exact Set.disjoint_left.mp hOpenB_disj (hGB_sdiff ⟨hzG, hnb⟩) hzS
    let G : SmoothModelGrope4D genusOneBaseBoundaryA3 2 :=
      { stage := genusOneModelStage_A3
        childA := fun j => fin_eq_j0_A3 j ▸ GA0
        childB := fun j => fin_eq_j0_A3 j ▸ GB0
        childA_inter_stage := fun j => by
          have hj := fin_eq_j0_A3 j; subst hj; exact hGA_body_inter
        childB_inter_stage := fun j => by
          have hj := fin_eq_j0_A3 j; subst hj; exact hGB_body_inter
        child_body_pw := by
          intro x y hxy
          rcases x with i | i <;> rcases y with j | j
          · exact (hxy (congrArg Sum.inl ((fin_eq_j0_A3 i).trans (fin_eq_j0_A3 j).symm))).elim
          · have hi := fin_eq_j0_A3 i; have hj := fin_eq_j0_A3 j
            subst hi; subst hj
            exact hDisj_CA_CB.mono (subset_union_left.trans hGA_car) (subset_union_left.trans hGB_car)
          · have hi := fin_eq_j0_A3 i; have hj := fin_eq_j0_A3 j
            subst hi; subst hj
            exact hDisj_CA_CB.symm.mono (subset_union_left.trans hGB_car) (subset_union_left.trans hGA_car)
          · exact (hxy (congrArg Sum.inr ((fin_eq_j0_A3 i).trans (fin_eq_j0_A3 j).symm))).elim
        child_openCaps_disj_body := by
          intro x
          have hOpenSubA : GA0.openCapsCarrier ⊆ CA'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
            (union_subset
              (iUnion_subset fun l => (image_subset_range _ _).trans
                ((subset_iUnion (fun i => Set.range (GA0.childA i).disc.framing) l).trans subset_union_left))
              (iUnion_subset fun l => (image_subset_range _ _).trans
                ((subset_iUnion (fun i => Set.range (GA0.childB i).disc.framing) l).trans subset_union_right))).trans
              (hGA_caps.trans (image_mono (by exact fun _ h => h.1)))
          have hOpenSubB : GB0.openCapsCarrier ⊆ CB'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
            (union_subset
              (iUnion_subset fun l => (image_subset_range _ _).trans
                ((subset_iUnion (fun i => Set.range (GB0.childA i).disc.framing) l).trans subset_union_left))
              (iUnion_subset fun l => (image_subset_range _ _).trans
                ((subset_iUnion (fun i => Set.range (GB0.childB i).disc.framing) l).trans subset_union_right))).trans
              (hGB_caps.trans (image_mono (by exact fun _ h => h.1)))
          have hSelfA : Disjoint GA0.openCapsCarrier GA0.bodyCarrier :=
            Disjoint.union_left
              (disjoint_iUnion_left.mpr fun l => GA0.child_openCaps_disj_body (.inl l))
              (disjoint_iUnion_left.mpr fun l => GA0.child_openCaps_disj_body (.inr l))
          have hSelfB : Disjoint GB0.openCapsCarrier GB0.bodyCarrier :=
            Disjoint.union_left
              (disjoint_iUnion_left.mpr fun l => GB0.child_openCaps_disj_body (.inl l))
              (disjoint_iUnion_left.mpr fun l => GB0.child_openCaps_disj_body (.inr l))
          rcases x with i | i
          · have hi := fin_eq_j0_A3 i; subst hi
            refine Disjoint.union_right (Disjoint.union_right (hOpenA_disj.mono_left hOpenSubA) ?_) ?_
            · exact disjoint_iUnion_right.mpr fun j => by
                have hj := fin_eq_j0_A3 j; subst hj; exact hSelfA
            · exact disjoint_iUnion_right.mpr fun j => by
                have hj := fin_eq_j0_A3 j; subst hj
                exact hDisj_CA_CB.mono (hOpenSubA.trans (image_subset_range _ _)) (subset_union_left.trans hGB_car)
          · have hi := fin_eq_j0_A3 i; subst hi
            refine Disjoint.union_right (Disjoint.union_right (hOpenB_disj.mono_left hOpenSubB) ?_) ?_
            · exact disjoint_iUnion_right.mpr fun j => by
                have hj := fin_eq_j0_A3 j; subst hj
                exact hDisj_CA_CB.symm.mono (hOpenSubB.trans (image_subset_range _ _)) (subset_union_left.trans hGA_car)
            · exact disjoint_iUnion_right.mpr fun j => by
                have hj := fin_eq_j0_A3 j; subst hj; exact hSelfB }
    have hFin : G.HasFiniteTopCapDoublePoints :=
      ⟨fun j l => by have hj := fin_eq_j0_A3 j; subst hj; rw [hGA_dA l]; exact Set.finite_empty,
       fun j l => by have hj := fin_eq_j0_A3 j; subst hj; rw [hGA_dB l]; exact Set.finite_empty,
       fun j l => by have hj := fin_eq_j0_A3 j; subst hj; rw [hGB_dA l]; exact Set.finite_empty,
       fun j l => by have hj := fin_eq_j0_A3 j; subst hj; rw [hGB_dB l]; exact Set.finite_empty⟩
    exact ⟨⟨G, rfl, hFin,
      fun j => by have hj := fin_eq_j0_A3 j; subst hj; exact hGA_gen,
      fun j => by have hj := fin_eq_j0_A3 j; subst hj; exact hGB_gen,
      fun j => by have hj := fin_eq_j0_A3 j; subst hj; exact hGA_car.trans hBallA,
      fun j => by have hj := fin_eq_j0_A3 j; subst hj; exact hGB_car.trans hBallB,
      fun j z hz => by have hj := fin_eq_j0_A3 j; subst hj; exact (hSepA z (hGA_car hz)).2,
      fun j z hz => by have hj := fin_eq_j0_A3 j; subst hj; exact (hSepB z (hGB_car hz)).2.2,
      fun j l => by have hj := fin_eq_j0_A3 j; subst hj; exact hGA_iA l,
      fun j l => by have hj := fin_eq_j0_A3 j; subst hj; exact hGA_iB l,
      fun j l => by have hj := fin_eq_j0_A3 j; subst hj; exact hGB_iA l,
      fun j l => by have hj := fin_eq_j0_A3 j; subst hj; exact hGB_iB l,
      fun j l => by have hj := fin_eq_j0_A3 j; subst hj; exact hGA_dA l,
      fun j l => by have hj := fin_eq_j0_A3 j; subst hj; exact hGA_dB l,
      fun j l => by have hj := fin_eq_j0_A3 j; subst hj; exact hGB_dA l,
      fun j l => by have hj := fin_eq_j0_A3 j; subst hj; exact hGB_dB l⟩⟩)

/-- **Concrete Euclidean Height-2 Model Grope (`SmoothModelGrope4D genusOneBaseBoundaryA3 2`)**
inside `Metric.ball (0 : Euc4) 2` with transparent root stage `genusOneModelStage_A3`. -/
def euclideanHeight2ModelGrope_A3 : SmoothModelGrope4D genusOneBaseBoundaryA3 2 :=
  euclideanHeight2Pack_A3.val

lemma euclideanHeight2ModelGrope_A3_stage_eq :
    euclideanHeight2ModelGrope_A3.stage = genusOneModelStage_A3 :=
  euclideanHeight2Pack_A3.property.1

lemma euclideanHeight2ModelGrope_A3_finiteTopDP :
    euclideanHeight2ModelGrope_A3.HasFiniteTopCapDoublePoints :=
  euclideanHeight2Pack_A3.property.2.1

/-- **Concrete Euclidean Height-2 Model Grope (`SmoothModelHeight2Grope4D genusOneBaseBoundaryA3`)**
ready for direct use in Decision 8 V3 non-vacuity constructions. -/
def euclideanHeight2ModelGrope_A3_height2 : SmoothModelHeight2Grope4D genusOneBaseBoundaryA3 :=
  euclideanHeight2ModelGrope_A3.toSmoothModelHeight2Grope4D euclideanHeight2ModelGrope_A3_finiteTopDP

lemma euclideanHeight2ModelGrope_A3_height2_stage1 :
    euclideanHeight2ModelGrope_A3_height2.stage1 = genusOneModelStage_A3 :=
  euclideanHeight2ModelGrope_A3_stage_eq

lemma euclideanHeight2ModelGrope_A3_stage2A_genus
    (j : Fin euclideanHeight2ModelGrope_A3_height2.stage1.toThickened.genus) :
    (euclideanHeight2ModelGrope_A3_height2.stage2A j).toThickened.genus = 1 :=
  euclideanHeight2Pack_A3.property.2.2.1 j

lemma euclideanHeight2ModelGrope_A3_stage2B_genus
    (j : Fin euclideanHeight2ModelGrope_A3_height2.stage1.toThickened.genus) :
    (euclideanHeight2ModelGrope_A3_height2.stage2B j).toThickened.genus = 1 :=
  euclideanHeight2Pack_A3.property.2.2.2.1 j

lemma euclideanHeight2ModelGrope_A3_height2_carrier :
    euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.carrier =
      euclideanHeight2ModelGrope_A3.carrier :=
  SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier _ _

lemma euclideanHeight2ModelGrope_A3_height2_capsCarrier :
    euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.capsCarrier =
      euclideanHeight2ModelGrope_A3.capsCarrier :=
  SmoothModelGrope4D.toSmoothModelHeight2Grope4D_capsCarrier _ _

lemma euclideanHeight2ModelGrope_A3_childA_carrier_ball_two
    (j : Fin euclideanHeight2ModelGrope_A3.stage.toThickened.genus) :
    SmoothModelGrope4D.carrier (h := 1) (euclideanHeight2ModelGrope_A3.childA j) ⊆ Metric.ball (0 : Euc4) 2 :=
  euclideanHeight2Pack_A3.property.2.2.2.2.1 j

lemma euclideanHeight2ModelGrope_A3_childB_carrier_ball_two
    (j : Fin euclideanHeight2ModelGrope_A3.stage.toThickened.genus) :
    SmoothModelGrope4D.carrier (h := 1) (euclideanHeight2ModelGrope_A3.childB j) ⊆ Metric.ball (0 : Euc4) 2 :=
  euclideanHeight2Pack_A3.property.2.2.2.2.2.1 j

lemma euclideanHeight2ModelGrope_A3_childA_carrier_neg
    (j : Fin euclideanHeight2ModelGrope_A3.stage.toThickened.genus) {z : Euc4}
    (hz : z ∈ SmoothModelGrope4D.carrier (h := 1) (euclideanHeight2ModelGrope_A3.childA j)) :
    (euc4ToEuc2Prod z).2 0 < -(3 / 4 : ℝ) :=
  euclideanHeight2Pack_A3.property.2.2.2.2.2.2.1 j z hz

lemma euclideanHeight2ModelGrope_A3_childB_carrier_neg
    (j : Fin euclideanHeight2ModelGrope_A3.stage.toThickened.genus) {z : Euc4}
    (hz : z ∈ SmoothModelGrope4D.carrier (h := 1) (euclideanHeight2ModelGrope_A3.childB j)) :
    (euc4ToEuc2Prod z).1 0 < 0 :=
  euclideanHeight2Pack_A3.property.2.2.2.2.2.2.2.1 j z hz

/-- The positive-positive open quadrant `euclideanPosPosQuadA3` is completely disjoint from ALL
Stage-2 bodies and ALL top caps of `euclideanHeight2ModelGrope_A3_height2`. -/
theorem euclideanHeight2ModelGrope_A3_posPos_disjoint_higher :
    (∀ j, Disjoint euclideanPosPosQuadA3
      (euclideanHeight2ModelGrope_A3_height2.stage2A j).toThickened.thickening) ∧
    (∀ j, Disjoint euclideanPosPosQuadA3
      (euclideanHeight2ModelGrope_A3_height2.stage2B j).toThickened.thickening) ∧
    Disjoint euclideanPosPosQuadA3
      euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.capsCarrier := by
  have hBodyA (j : Fin euclideanHeight2ModelGrope_A3.stage.toThickened.genus) :
      (euclideanHeight2ModelGrope_A3_height2.stage2A j).toThickened.thickening ⊆
        SmoothModelGrope4D.carrier (h := 1) (euclideanHeight2ModelGrope_A3.childA j) :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  have hBodyB (j : Fin euclideanHeight2ModelGrope_A3.stage.toThickened.genus) :
      (euclideanHeight2ModelGrope_A3_height2.stage2B j).toThickened.thickening ⊆
        SmoothModelGrope4D.carrier (h := 1) (euclideanHeight2ModelGrope_A3.childB j) :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  have hDisjA (j : Fin euclideanHeight2ModelGrope_A3.stage.toThickened.genus) :
      Disjoint euclideanPosPosQuadA3 (SmoothModelGrope4D.carrier (h := 1) (euclideanHeight2ModelGrope_A3.childA j)) :=
    Set.disjoint_left.mpr fun z hzP hzA =>
      by linarith [hzP.2, euclideanHeight2ModelGrope_A3_childA_carrier_neg j hzA]
  have hDisjB (j : Fin euclideanHeight2ModelGrope_A3.stage.toThickened.genus) :
      Disjoint euclideanPosPosQuadA3 (SmoothModelGrope4D.carrier (h := 1) (euclideanHeight2ModelGrope_A3.childB j)) :=
    Set.disjoint_left.mpr fun z hzP hzB =>
      by linarith [hzP.1, euclideanHeight2ModelGrope_A3_childB_carrier_neg j hzB]
  refine ⟨fun j => (hDisjA j).mono_right (hBodyA j),
    fun j => (hDisjB j).mono_right (hBodyB j), ?_⟩
  rw [euclideanHeight2ModelGrope_A3_height2_capsCarrier]
  exact Disjoint.union_right
    (disjoint_iUnion_right.mpr fun j => (hDisjA j).mono_right subset_union_right)
    (disjoint_iUnion_right.mpr fun j => (hDisjB j).mono_right subset_union_right)

/-- Coordinate-form corollary of `euclideanHeight2ModelGrope_A3_posPos_disjoint_higher`:
every point in Stage 2 or in the top caps satisfies `z 0 ≤ 0 ∨ z 2 ≤ 0`. -/
theorem euclideanHeight2ModelGrope_A3_higher_le_zero :
    (∀ j z, z ∈ (euclideanHeight2ModelGrope_A3_height2.stage2A j).toThickened.thickening →
      z 0 ≤ 0 ∨ z 2 ≤ 0) ∧
    (∀ j z, z ∈ (euclideanHeight2ModelGrope_A3_height2.stage2B j).toThickened.thickening →
      z 0 ≤ 0 ∨ z 2 ≤ 0) ∧
    (∀ z, z ∈ euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.capsCarrier →
      z 0 ≤ 0 ∨ z 2 ≤ 0) := by
  obtain ⟨hDA, hDB, hDC⟩ := euclideanHeight2ModelGrope_A3_posPos_disjoint_higher
  refine ⟨fun j z hz => ?_, fun j z hz => ?_, fun z hz => ?_⟩
  · by_contra h; push Not at h
    exact Set.disjoint_left.mp (hDA j) ⟨h.1, h.2⟩ hz
  · by_contra h; push Not at h
    exact Set.disjoint_left.mp (hDB j) ⟨h.1, h.2⟩ hz
  · by_contra h; push Not at h
    exact Set.disjoint_left.mp hDC ⟨h.1, h.2⟩ hz

private lemma heightOne_bodyCarrier_eq_A3 {K : Set Euc4} {b : FramedDiskBoundary Euc4 K}
    (G : SmoothModelGrope4D b 1) :
    SmoothModelGrope4D.bodyCarrier (h := 1) G = G.stage.toThickened.thickening := by
  refine subset_antisymm ?_ (subset_union_left.trans subset_union_left)
  exact union_subset
    (union_subset Subset.rfl (iUnion_subset G.stage.toThickened.basisA_subset))
    (iUnion_subset G.stage.toThickened.basisB_subset)

/-- Any point `z ∈ modelBaseDomA3` with `1/16 < ‖z.1‖` outside the closed unit handle maps under
`genusOneBaseMapA3` outside the ENTIRE carrier of `euclideanHeight2ModelGrope_A3_height2`
(Stage 1, Stage 2, and all top caps). -/
theorem genusOneBaseMapA3_avoids_grope_of_outside_handle {z : Euc4} (hz : z ∈ modelBaseDomA3)
    (hgt : (1 / 16 : ℝ) < ‖euc4FstCLM z‖)
    (hout : 1 < ‖euc4FstCLM z‖ ∨ 1 < ‖euc4SndCLM z‖) :
    genusOneBaseMapA3 z ∉ euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.carrier := by
  have hPos := genusOneBaseMapA3_maps_dom_posPos hz
  obtain ⟨hDA, hDB, hDC⟩ := euclideanHeight2ModelGrope_A3_posPos_disjoint_higher
  rw [euclideanHeight2ModelGrope_A3_height2_carrier, SmoothModelGrope4D.carrier]
  rintro (hBody | hCaps)
  · rcases hBody with (hS1 | hS2A) | hS2B
    · rw [euclideanHeight2ModelGrope_A3_stage_eq] at hS1
      exact genusOneBaseMapA3_avoids_stage1_of_outside_handle hz hgt hout hS1
    · rcases mem_iUnion.mp hS2A with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hDA j) hPos ((heightOne_bodyCarrier_eq_A3 _).subset hj)
    · rcases mem_iUnion.mp hS2B with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hDB j) hPos ((heightOne_bodyCarrier_eq_A3 _).subset hj)
  · exact Set.disjoint_left.mp hDC hPos hCaps

/-- The omitted chord hole `euclideanChordHoleA3` is completely disjoint from the entire height-2
model grope carrier. -/
theorem euclideanHeight2ModelGrope_A3_disjoint_chordHole :
    Disjoint euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.carrier euclideanChordHoleA3 := by
  obtain ⟨hDA, hDB, hDC⟩ := euclideanHeight2ModelGrope_A3_posPos_disjoint_higher
  rw [euclideanHeight2ModelGrope_A3_height2_carrier, SmoothModelGrope4D.carrier]
  refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_
  · rw [euclideanHeight2ModelGrope_A3_stage_eq]; exact genusOneModelStage_A3_disjoint_chordHole
  · exact disjoint_iUnion_left.mpr fun j =>
      (hDA j).symm.mono (heightOne_bodyCarrier_eq_A3 _).subset euclideanChordHoleA3_subset_posPos
  · exact disjoint_iUnion_left.mpr fun j =>
      (hDB j).symm.mono (heightOne_bodyCarrier_eq_A3 _).subset euclideanChordHoleA3_subset_posPos
  · exact hDC.symm.mono_right euclideanChordHoleA3_subset_posPos

/-- The entire height-2 model grope carrier lies inside `Metric.ball (0 : Euc4) 2`. -/
theorem euclideanHeight2ModelGrope_A3_carrier_subset_ball_two :
    euclideanHeight2ModelGrope_A3_height2.toEmbeddedCappedGrope4D.carrier ⊆ Metric.ball (0 : Euc4) 2 := by
  rw [euclideanHeight2ModelGrope_A3_height2_carrier, SmoothModelGrope4D.carrier]
  refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
  · rw [euclideanHeight2ModelGrope_A3_stage_eq]
    exact fun _ hz => (genusOneModelStage_A3_thickening_radial_bound hz).2
  · exact iUnion_subset fun j => subset_union_left.trans (euclideanHeight2ModelGrope_A3_childA_carrier_ball_two j)
  · exact iUnion_subset fun j => subset_union_left.trans (euclideanHeight2ModelGrope_A3_childB_carrier_ball_two j)
  · exact union_subset
      (iUnion_subset fun j => subset_union_right.trans (euclideanHeight2ModelGrope_A3_childA_carrier_ball_two j))
      (iUnion_subset fun j => subset_union_right.trans (euclideanHeight2ModelGrope_A3_childB_carrier_ball_two j))

/-- Decision 8 non-vacuity witness: `SmoothModelHeight2Grope4D genusOneBaseBoundaryA3` is inhabited
with positive genus (`g₁ = 1, g₂ = 1`) and embedded zero-double-point top caps inside `ball 0 2`. -/
theorem euclideanHeight2ModelGrope_A3_nonvacuous :
    Nonempty (SmoothModelHeight2Grope4D genusOneBaseBoundaryA3) :=
  ⟨euclideanHeight2ModelGrope_A3_height2⟩

end ConcreteHeight2Model_A3

#print axioms upgrade_embedded_cap_to_height1_A3
#print axioms euclideanHeight2ModelGrope_A3_posPos_disjoint_higher
#print axioms genusOneBaseMapA3_avoids_grope_of_outside_handle
#print axioms euclideanHeight2ModelGrope_A3_disjoint_chordHole
#print axioms euclideanHeight2ModelGrope_A3_carrier_subset_ball_two
#print axioms euclideanHeight2ModelGrope_A3_nonvacuous

end Poincare4DModern.Core
