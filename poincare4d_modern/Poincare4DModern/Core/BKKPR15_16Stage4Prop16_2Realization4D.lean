import Poincare4DModern.Core.BKKPR15_16Stage4Prop16_2Gropes4D
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth realization lemmas for Proposition 16.2

The constructions use the full framed attaching regions. In particular, an open cap
means the image of the open core disc times the *closed* normal disc.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Attachments

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

private theorem heightOne_body_eq (G : SmoothModelGrope4D b 1) :
    G.bodyCarrier = G.stage.toThickened.thickening :=
  subset_antisymm
    (union_subset (union_subset Subset.rfl (iUnion_subset G.stage.toThickened.basisA_subset))
      (iUnion_subset G.stage.toThickened.basisB_subset))
    (subset_union_left.trans subset_union_left)

private abbrev openCap (C : SmoothCap4D b) : Set M :=
  C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}

/-- Attach smooth framed caps to an embedded positive-genus stage. Cap-cap intersections
are allowed. Each open cap must avoid the entire stage thickening. -/
def smoothModelGropeOne_of_basis_caps (S : SmoothModelSurfaceStage4D b)
    (A : ∀ j, SmoothCap4D (S.toThickened.basisA j))
    (B : ∀ j, SmoothCap4D (S.toThickened.basisB j))
    (hA : ∀ j, Disjoint (openCap (A j)) S.toThickened.thickening)
    (hB : ∀ j, Disjoint (openCap (B j)) S.toThickened.thickening) :
    SmoothModelGrope4D b 1 where
  stage := S
  childA := A
  childB := B
  childA_inter_stage := fun j => inter_eq_left.mpr (S.toThickened.basisA_subset j)
  childB_inter_stage := fun j => inter_eq_left.mpr (S.toThickened.basisB_subset j)
  child_body_pw := S.toThickened.basis_pairwiseDisjoint
  child_openCaps_disj_body := by
    have hSub : S.toThickened.thickening ∪
        (⋃ j, Set.range (S.toThickened.basisA j).map) ∪
        (⋃ j, Set.range (S.toThickened.basisB j).map) ⊆ S.toThickened.thickening :=
      union_subset (union_subset Subset.rfl (iUnion_subset S.toThickened.basisA_subset))
        (iUnion_subset S.toThickened.basisB_subset)
    intro i
    cases i with
    | inl j => exact (hA j).mono_right hSub
    | inr j => exact (hB j).mono_right hSub

/-- The carrier of the capped stage is controlled by the stage and the full cap framings. -/
theorem smoothModelGropeOne_of_basis_caps_carrier (S : SmoothModelSurfaceStage4D b)
    (A : ∀ j, SmoothCap4D (S.toThickened.basisA j))
    (B : ∀ j, SmoothCap4D (S.toThickened.basisB j))
    (hA : ∀ j, Disjoint (openCap (A j)) S.toThickened.thickening)
    (hB : ∀ j, Disjoint (openCap (B j)) S.toThickened.thickening) :
    (smoothModelGropeOne_of_basis_caps S A B hA hB).carrier =
      S.toThickened.thickening ∪
        ((⋃ j, Set.range (A j).disc.framing) ∪ (⋃ j, Set.range (B j).disc.framing)) := by
  rw [SmoothModelGrope4D.carrier, heightOne_body_eq]
  rfl

/-- Assemble Stage 2 from embedded resolutions and smooth caps on their new basis.
The separation hypothesis is imposed on the open framed caps of the resolved stages. -/
theorem prop16_2_stage2_from_smooth_caps (S : SmoothModelSurfaceStage4D b)
    (R : ∀ i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus,
      SmoothModelSurfaceStage4D (Sum.elim S.toThickened.basisA S.toThickened.basisB i))
    (A : ∀ i j, SmoothCap4D ((R i).toThickened.basisA j))
    (B : ∀ i j, SmoothCap4D ((R i).toThickened.basisB j))
    (hSeam : ∀ i, (R i).toThickened.thickening ∩ S.toThickened.thickening =
      Set.range (Sum.elim S.toThickened.basisA S.toThickened.basisB i).map)
    (hBodies : Pairwise (Disjoint on fun i => (R i).toThickened.thickening))
    (hA : ∀ i j, Disjoint (openCap (A i j))
      (S.toThickened.thickening ∪ ⋃ l, (R l).toThickened.thickening))
    (hB : ∀ i j, Disjoint (openCap (B i j))
      (S.toThickened.thickening ∪ ⋃ l, (R l).toThickened.thickening))
    (hFinA : ∀ i j, (A i j).disc.doublePoints.Finite)
    (hFinB : ∀ i j, (B i j).disc.doublePoints.Finite) :
    Nonempty (Stage2BasisAttachments S) := by
  let H := S.toThickened.thickening ∪ ⋃ l, (R l).toThickened.thickening
  have hSub (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :
      (R i).toThickened.thickening ⊆ H :=
    (subset_iUnion (fun l => (R l).toThickened.thickening) i).trans subset_union_right
  let G := fun i => smoothModelGropeOne_of_basis_caps (R i) (A i) (B i)
    (fun j => (hA i j).mono_right (hSub i)) (fun j => (hB i j).mono_right (hSub i))
  have hBody : ∀ i, (G i).bodyCarrier = (R i).toThickened.thickening :=
    fun i => heightOne_body_eq (G i)
  have hCaps : ∀ i, Disjoint (G i).openCapsCarrier H := by
    intro i
    exact ((disjoint_iUnion_left.mpr (hA i)).union_left (disjoint_iUnion_left.mpr (hB i)))
  have hSum : ∀ i, Sum.elim (fun j => (G (.inl j)).bodyCarrier)
      (fun j => (G (.inr j)).bodyCarrier) i = (R i).toThickened.thickening := by
    intro i
    cases i <;> apply hBody
  refine ⟨{
    A := fun j => G (.inl j)
    B := fun j => G (.inr j)
    seamA := fun j => (congrArg (· ∩ S.toThickened.thickening) (hBody (.inl j))).trans (hSeam (.inl j))
    seamB := fun j => (congrArg (· ∩ S.toThickened.thickening) (hBody (.inr j))).trans (hSeam (.inr j))
    branchBodiesDisjoint := fun i l hil => by
      change Disjoint (Sum.elim (fun j => (G (.inl j)).bodyCarrier)
        (fun j => (G (.inr j)).bodyCarrier) i)
        (Sum.elim (fun j => (G (.inl j)).bodyCarrier) (fun j => (G (.inr j)).bodyCarrier) l)
      rw [hSum i, hSum l]
      exact hBodies hil
    openCapsAvoidBody := ?_
    finiteAA := fun j l => hFinA (.inl j) l
    finiteAB := fun j l => hFinB (.inl j) l
    finiteBA := fun j l => hFinA (.inr j) l
    finiteBB := fun j l => hFinB (.inr j) l }⟩
  have hUnion :
      S.toThickened.thickening ∪ (⋃ j, (G (.inl j)).bodyCarrier) ∪
        (⋃ j, (G (.inr j)).bodyCarrier) ⊆ H :=
    union_subset (union_subset subset_union_left (iUnion_subset fun j => (hBody (.inl j)).symm ▸ hSub (.inl j)))
      (iUnion_subset fun j => (hBody (.inr j)).symm ▸ hSub (.inr j))
  intro i
  cases i with
  | inl j => exact (hCaps (.inl j)).mono_right hUnion
  | inr j => exact (hCaps (.inr j)).mono_right hUnion

end Attachments

section Chart

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private abbrev modelBall : Set Euc4 := Metric.ball 0 2

private structure ModelBallChart (M : Type) [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  map : Euc4 → M
  smooth : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ map modelBall
  regular : ∀ z ∈ modelBall, Bijective (fderiv ℝ (chartAt Euc4 (map z) ∘ map) z)
  injective : InjOn map modelBall

private theorem ModelBallChart.comp_regular (φ : ModelBallChart M) {f : Euc4 → Euc4}
    {z : Euc4} (hf : ContDiffAt ℝ ∞ f z) (hz : f z ∈ modelBall)
    (hBij : Bijective (fderiv ℝ f z)) :
    Bijective (fderiv ℝ (chartAt Euc4 (φ.map (f z)) ∘ φ.map ∘ f) z) := by
  let e := chartAt Euc4 (φ.map (f z))
  have he := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (φ.map (f z)))
    (mem_chart_source Euc4 (φ.map (f z)))
  have hcd := contMDiffAt_iff_contDiffAt.mp
    (he.comp (f z) (φ.smooth.contMDiffAt (isOpen_ball.mem_nhds hz)))
  rw [show e ∘ φ.map ∘ f = (e ∘ φ.map) ∘ f from rfl,
    fderiv_comp z (hcd.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
  exact (φ.regular _ hz).comp hBij

private theorem ModelBallChart.image_inter (φ : ModelBallChart M) {s t : Set Euc4}
    (hs : s ⊆ modelBall) (ht : t ⊆ modelBall) :
    φ.map '' s ∩ φ.map '' t = φ.map '' (s ∩ t) := by
  refine subset_antisymm ?_ (image_inter_subset _ _ _)
  rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', heq⟩⟩
  exact ⟨x, ⟨hx, φ.injective (ht hx') (hs hx) heq ▸ hx'⟩, rfl⟩

private theorem ModelBallChart.image_disjoint (φ : ModelBallChart M) {s t : Set Euc4}
    (hs : s ⊆ modelBall) (ht : t ⊆ modelBall) (h : Disjoint s t) :
    Disjoint (φ.map '' s) (φ.map '' t) := by
  rw [Set.disjoint_iff_inter_eq_empty, φ.image_inter hs ht, Set.disjoint_iff_inter_eq_empty.mp h,
    image_empty]

private theorem ModelBallChart.trace (φ : ModelBallChart M) {s : Set Euc4}
    (hs : s ⊆ modelBall) (hComp : IsCompact s) (hTrace : IsSmooth2DTrace s) :
    IsSmooth2DTrace (φ.map '' s) := by
  intro e he L _ hL
  obtain ⟨m, u, f, hd, hc⟩ := hTrace (chartAt Euc4 (0 : Euc4)) (chart_mem_atlas _ _) s hComp
    (by simp [chartAt_self_eq])
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, inter_self] at hc
  let U := fun j => u j ∩ f j ⁻¹' (modelBall ∩ φ.map ⁻¹' e.source)
  refine ⟨m, U, fun j => e ∘ φ.map ∘ f j, fun j => ?_, ?_⟩
  · have hcd : ContDiffOn ℝ ∞ (e ∘ φ.map) (modelBall ∩ φ.map ⁻¹' e.source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp
          (φ.smooth.mono inter_subset_left) inter_subset_right)
    exact (hcd.differentiableOn (by simp)).comp ((hd j).mono inter_subset_left) inter_subset_right
  · rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, hxL⟩, rfl⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp (hc ⟨x, hx, rfl⟩)
    exact mem_iUnion.mpr ⟨j, z, ⟨hz, hs hx, hL hxL⟩, rfl⟩

private def ModelBallChart.boundary (φ : ModelBallChart M) (b : FramedDiskBoundary Euc4 ∅)
    (hb : Set.range b.map ⊆ modelBall) : FramedDiskBoundary M ∅ where
  map := φ.map ∘ b.map
  isEmbedding := by
    let f : modelBall → M := fun x => φ.map x
    have hOpen : IsOpenMap f := by
      intro V hV
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
      rw [show f '' (Subtype.val ⁻¹' W) = φ.map '' (W ∩ modelBall) by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.1, ⟨hx, x.2⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
          exact ⟨⟨x, hb⟩, hx, rfl⟩]
      exact isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_ball φ.smooth φ.regular
        (hW.inter isOpen_ball) inter_subset_right
    have hf : IsEmbedding f :=
      (IsOpenEmbedding.of_continuous_injective_isOpenMap (φ.smooth.continuousOn.domRestrict)
        (fun x y h => Subtype.ext (φ.injective x.2 y.2 h)) hOpen).isEmbedding
    exact hf.comp (b.isEmbedding.codRestrict (s := modelBall) fun x => hb ⟨x, rfl⟩)
  disjoint_obstacle := disjoint_empty _

private def ModelBallChart.stage (φ : ModelBallChart M) {b : FramedDiskBoundary Euc4 ∅}
    (S : SmoothModelSurfaceStage4D b) (hS : S.toThickened.thickening ⊆ modelBall) :
    SmoothModelSurfaceStage4D (φ.boundary b (S.toThickened.bdry_subset.trans hS)) := by
  let T := S.toThickened
  have hBase : S.baseMap '' (handleToEuc4 '' puncturedDiscBase T.genus S.genus_pos) ⊆
      T.thickening := by rw [S.thickening_eq]; exact subset_union_left
  have hTor (j : Fin T.genus) : S.torusMap j '' modelPuncturedTorus4D ⊆ T.thickening := by
    rw [S.thickening_eq]
    exact (subset_iUnion (fun j => S.torusMap j '' modelPuncturedTorus4D) j).trans subset_union_right
  have hBdry (j : Fin T.genus) : Set.range (T.basisA j).map ⊆ modelBall :=
    (T.basisA_subset j).trans hS
  have hBdry' (j : Fin T.genus) : Set.range (T.basisB j).map ⊆ modelBall :=
    (T.basisB_subset j).trans hS
  have hBasis (i : Fin T.genus ⊕ Fin T.genus) :
      Set.range (Sum.elim T.basisA T.basisB i).map ⊆ modelBall := by
    cases i
    · apply hBdry
    · apply hBdry'
  refine {
    toThickened := {
      genus := T.genus
      thickening := φ.map '' T.thickening
      isCompact_thickening := T.isCompact_thickening.image_of_continuousOn (φ.smooth.continuousOn.mono hS)
      disjoint_K := disjoint_empty _
      bdry_subset := by rw [ModelBallChart.boundary, range_comp]; exact image_mono T.bdry_subset
      intSet := φ.map '' T.intSet
      isOpen_intSet := isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_ball φ.smooth φ.regular
        T.isOpen_intSet (T.intSet_subset.trans hS)
      intSet_subset := image_mono T.intSet_subset
      coreSurface := φ.map '' T.coreSurface
      isCompact_coreSurface := T.isCompact_coreSurface.image_of_continuousOn
        (φ.smooth.continuousOn.mono (T.coreSurface_subset.trans hS))
      coreSurface_subset := image_mono T.coreSurface_subset
      isSmooth2DTrace_core := φ.trace (T.coreSurface_subset.trans hS) T.isCompact_coreSurface T.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro _ ⟨z, _, rfl⟩
        exact ⟨_, T.core_bdry_subset ⟨z, mem_univ _, rfl⟩, rfl⟩
      basisA := fun j => φ.boundary (T.basisA j) (hBdry j)
      basisB := fun j => φ.boundary (T.basisB j) (hBdry' j)
      basisA_subset := fun j => by
        rw [ModelBallChart.boundary, range_comp]
        exact image_mono (T.basisA_subset j)
      basisB_subset := fun j => by
        rw [ModelBallChart.boundary, range_comp]
        exact image_mono (T.basisB_subset j)
      basis_pairwiseDisjoint := by
        intro i j hij
        have hOld : Disjoint (Set.range (Sum.elim T.basisA T.basisB i).map)
            (Set.range (Sum.elim T.basisA T.basisB j).map) := by
          have h := T.basis_pairwiseDisjoint hij
          cases i <;> cases j <;> exact h
        have h := φ.image_disjoint (hBasis i) (hBasis j) hOld
        cases i <;> cases j <;>
          simpa only [ModelBallChart.boundary, range_comp, Sum.elim_inl, Sum.elim_inr] using h }
    genus_pos := S.genus_pos
    baseMap := φ.map ∘ S.baseMap
    baseOpenDom := S.baseOpenDom ∩ S.baseMap ⁻¹' modelBall
    isOpen_baseOpenDom := S.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
      S.isOpen_baseOpenDom isOpen_ball
    contMDiffOn_baseMap := φ.smooth.comp (S.contMDiffOn_baseMap.mono inter_subset_left) inter_subset_right
    bij_fderiv_baseMap := fun z hz => φ.comp_regular
      (contMDiffAt_iff_contDiffAt.mp (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hz.1)))
      hz.2 (by simpa [chartAt_self_eq] using S.bij_fderiv_baseMap z hz.1)
    base_subset_dom := fun z hz => ⟨S.base_subset_dom hz, hS (hBase ⟨z, hz, rfl⟩)⟩
    injOn_base := φ.injective.comp S.injOn_base (fun z hz => hS (hBase ⟨z, hz, rfl⟩))
    agrees_b := fun p => congrArg φ.map (S.agrees_b p)
    torusMap := fun j => φ.map ∘ S.torusMap j
    torusOpenDom := fun j => S.torusOpenDom j ∩ S.torusMap j ⁻¹' modelBall
    isOpen_torusOpenDom := fun j => (S.contMDiffOn_torusMap j).continuousOn.isOpen_inter_preimage
      (S.isOpen_torusOpenDom j) isOpen_ball
    contMDiffOn_torusMap := fun j =>
      φ.smooth.comp ((S.contMDiffOn_torusMap j).mono inter_subset_left) inter_subset_right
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
    thickening_eq := by
      simp only [image_comp, T, S.thickening_eq, image_union, image_iUnion]
    intSet_eq := by
      simp only [image_comp, T, S.intSet_eq, image_union, image_iUnion]
    coreSurface_eq := by
      simp only [image_comp, T, S.coreSurface_eq, image_union, image_iUnion]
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
      hi (φ.injective (hS (T.intSet_subset hy)) (hBdry j hx) heq ▸ hy)⟩
  · intro j
    change Set.range (φ.map ∘ (T.basisB j).map) ⊆
      ((φ.map ∘ S.torusMap j) '' modelPuncturedTorus4D) \ (φ.map '' T.intSet)
    rw [range_comp, image_comp]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ht, hi⟩ := S.basisB_subset_bdry j hx
    exact ⟨⟨x, ht, rfl⟩, fun ⟨y, hy, heq⟩ =>
      hi (φ.injective (hS (T.intSet_subset hy)) (hBdry' j hx) heq ▸ hy)⟩

private theorem ModelBallChart.extend (φ : ModelBallChart M) {s : Set Euc4}
    (hC : IsCompact s) (hs : s ⊆ modelBall) :
    ∃ (V : Set Euc4) (Φ : Euc4 → M), IsOpen V ∧ s ⊆ V ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ ∧ EqOn Φ φ.map V := by
  have hC' := hC.insert (0 : Euc4)
  obtain ⟨x, hx, hMax⟩ := hC'.exists_isMaxOn (Set.insert_nonempty _ _)
    (continuous_norm.continuousOn : ContinuousOn (fun z : Euc4 => ‖z‖) _)
  have hxBall : x ∈ modelBall := by
    rcases hx with rfl | hx
    · exact mem_ball_self (by norm_num)
    · exact hs hx
  let R := (‖x‖ + 2) / 2
  have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg x]
  have hxR : ‖x‖ < R := by dsimp [R]; linarith [mem_ball_zero_iff.mp hxBall]
  have hR2 : R < 2 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hxBall]
  let χ : ContDiffBump (0 : Euc4) := ⟨R, 2, hR, hR2⟩
  let F : Euc4 → Euc4 := fun z => χ z • z
  have hF : ContDiff ℝ ∞ F := χ.contDiff.smul contDiff_id
  have hMaps : MapsTo F univ modelBall := by
    intro z _
    by_cases hz : z ∈ modelBall
    · rw [mem_ball_zero_iff, show F z = χ z • z from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg z) χ.le_one).trans_lt (mem_ball_zero_iff.mp hz)
    · have hzero : χ z = 0 := χ.zero_of_le_dist (by simpa [χ, mem_ball] using hz)
      simp only [F, hzero, zero_smul]
      exact mem_ball_self (by norm_num)
  refine ⟨Metric.ball 0 R, φ.map ∘ F, isOpen_ball, ?_, ?_, ?_⟩
  · exact fun z hz => mem_ball_zero_iff.mpr ((hMax (mem_insert_of_mem _ hz)).trans_lt hxR)
  · exact contMDiffOn_univ.mp (φ.smooth.comp hF.contMDiff.contMDiffOn hMaps)
  · intro z hz
    simp only [Function.comp_apply, F, χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]

private theorem ModelBallChart.exists_cap (φ : ModelBallChart M) {b : FramedDiskBoundary Euc4 ∅}
    (C : SmoothCap4D b) (hC : Set.range C.disc.framing ⊆ modelBall)
    (hb : Set.range b.map ⊆ modelBall) :
    ∃ C' : SmoothCap4D (φ.boundary b hb),
      (∀ p, C'.disc.framing p = φ.map (C.disc.framing p)) ∧
      C'.disc.doublePoints = C.disc.doublePoints := by
  obtain ⟨V, Φ, hV, hRV, hΦ, hEq⟩ := φ.extend (isCompact_range C.disc.framing.continuous) hC
  have hFrame (p : StandardHandle) : (Φ ∘ C.disc.extMap) (handleToEuc4 p) =
      φ.map (C.disc.framing p) := by
    rw [comp_apply, C.disc.extMap_eq]
    exact hEq (hRV ⟨p, rfl⟩)
  let C' : SmoothCap4D (φ.boundary b hb) := {
    disc := {
      framing := ⟨fun p => φ.map (C.disc.framing p),
        φ.smooth.continuousOn.comp_continuous C.disc.framing.continuous (fun p => hC ⟨p, rfl⟩)⟩
      agrees_boundary := fun p => congrArg φ.map (C.disc.agrees_boundary p)
      disjoint_K := disjoint_empty _
      locally_injective := fun p => by
        obtain ⟨U, hU, hInj⟩ := C.disc.locally_injective p
        exact ⟨U, hU, fun x hx y hy heq =>
          hInj hx hy (φ.injective (hC ⟨x, rfl⟩) (hC ⟨y, rfl⟩) heq)⟩
      extMap := Φ ∘ C.disc.extMap
      contMDiff_extMap := hΦ.comp C.disc.contMDiff_extMap
      extMap_eq := hFrame }
    bij_fderiv := fun p => by
      let z := handleToEuc4 p
      have hz : C.disc.extMap z ∈ V := by
        rw [C.disc.extMap_eq p]
        exact hRV ⟨p, rfl⟩
      have hev : Φ ∘ C.disc.extMap =ᶠ[𝓝 z] φ.map ∘ C.disc.extMap := by
        filter_upwards [C.disc.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
          (hV.mem_nhds hz)] with x hx
        exact hEq hx
      have he := hev.eq_of_nhds
      change Bijective (fderiv ℝ (chartAt Euc4 ((Φ ∘ C.disc.extMap) z) ∘ Φ ∘ C.disc.extMap) z)
      rw [he, (hev.fun_comp (chartAt Euc4 ((φ.map ∘ C.disc.extMap) z))).fderiv_eq]
      apply φ.comp_regular (contMDiffAt_iff_contDiffAt.mp C.disc.contMDiff_extMap.contMDiffAt)
      · rw [C.disc.extMap_eq p]
        exact hC ⟨p, rfl⟩
      · simpa [chartAt_self_eq] using C.bij_fderiv p
    open_disj_bdy := by
      change Disjoint ((φ.map ∘ C.disc.framing) '' _) (Set.range (φ.map ∘ b.map))
      rw [image_comp, range_comp]
      exact φ.image_disjoint ((image_subset_range _ _).trans hC) hb C.open_disj_bdy }
  refine ⟨C', fun _ => rfl, ?_⟩
  ext p
  change (_ ∧ φ.map (C.disc.core p.1) = φ.map (C.disc.core p.2)) ↔
    (_ ∧ C.disc.core p.1 = C.disc.core p.2)
  exact and_congr_right fun _ => ⟨φ.injective
    (hC (C.disc.toFramedImmersedDisc.range_core_subset ⟨p.1, rfl⟩))
    (hC (C.disc.toFramedImmersedDisc.range_core_subset ⟨p.2, rfl⟩)), congrArg φ.map⟩

private theorem ModelBallChart.exists_heightOne (φ : ModelBallChart M)
    {b : FramedDiskBoundary Euc4 ∅} (G : SmoothModelGrope4D b 1)
    (hG : G.carrier ⊆ modelBall) (hb : Set.range b.map ⊆ modelBall)
    (hFA : ∀ j, (G.childA j).disc.doublePoints.Finite)
    (hFB : ∀ j, (G.childB j).disc.doublePoints.Finite) :
    ∃ G' : SmoothModelGrope4D (φ.boundary b hb) 1,
      G'.bodyCarrier = φ.map '' G.bodyCarrier ∧
      G'.capsCarrier = φ.map '' G.capsCarrier ∧
      G'.openCapsCarrier = φ.map '' G.openCapsCarrier ∧
      (∀ j, (G'.childA j).disc.doublePoints.Finite) ∧
      (∀ j, (G'.childB j).disc.doublePoints.Finite) := by
  have hBody : G.bodyCarrier ⊆ modelBall := subset_union_left.trans hG
  have hS : G.stage.toThickened.thickening ⊆ modelBall := heightOne_body_eq G ▸ hBody
  have hCA (j : Fin G.stage.toThickened.genus) : Set.range (G.childA j).disc.framing ⊆ modelBall :=
    (subset_iUnion (fun i => Set.range (G.childA i).disc.framing) j).trans
      (subset_union_left.trans (subset_union_right.trans hG))
  have hCB (j : Fin G.stage.toThickened.genus) : Set.range (G.childB j).disc.framing ⊆ modelBall :=
    (subset_iUnion (fun i => Set.range (G.childB i).disc.framing) j).trans
      (subset_union_right.trans (subset_union_right.trans hG))
  let S := φ.stage G.stage hS
  choose A hA hDpA using fun j => φ.exists_cap (G.childA j) (hCA j)
    ((G.stage.toThickened.basisA_subset j).trans hS)
  choose B hB hDpB using fun j => φ.exists_cap (G.childB j) (hCB j)
    ((G.stage.toThickened.basisB_subset j).trans hS)
  have hAMap (j : Fin G.stage.toThickened.genus) :
      (A j).disc.framing = (⟨φ.map ∘ (G.childA j).disc.framing,
        φ.smooth.continuousOn.comp_continuous (G.childA j).disc.framing.continuous
          (fun p => hCA j ⟨p, rfl⟩)⟩ : C(StandardHandle, M)) :=
    ContinuousMap.ext (hA j)
  have hBMap (j : Fin G.stage.toThickened.genus) :
      (B j).disc.framing = (⟨φ.map ∘ (G.childB j).disc.framing,
        φ.smooth.continuousOn.comp_continuous (G.childB j).disc.framing.continuous
          (fun p => hCB j ⟨p, rfl⟩)⟩ : C(StandardHandle, M)) :=
    ContinuousMap.ext (hB j)
  have hAOpen (j : Fin G.stage.toThickened.genus) :
      openCap (A j) = φ.map '' openCap (G.childA j) := by
    change (A j).disc.framing '' _ = _
    rw [hAMap j]
    exact image_comp _ _ _
  have hBOpen (j : Fin G.stage.toThickened.genus) :
      openCap (B j) = φ.map '' openCap (G.childB j) := by
    change (B j).disc.framing '' _ = _
    rw [hBMap j]
    exact image_comp _ _ _
  let G' := smoothModelGropeOne_of_basis_caps S A B
    (fun j => by
      show Disjoint (openCap (A j)) (φ.map '' G.stage.toThickened.thickening)
      rw [hAOpen j]
      exact φ.image_disjoint ((image_subset_range _ _).trans (hCA j)) hS
        ((G.child_openCaps_disj_body (.inl j)).mono_right (subset_union_left.trans subset_union_left)))
    (fun j => by
      show Disjoint (openCap (B j)) (φ.map '' G.stage.toThickened.thickening)
      rw [hBOpen j]
      exact φ.image_disjoint ((image_subset_range _ _).trans (hCB j)) hS
        ((G.child_openCaps_disj_body (.inr j)).mono_right (subset_union_left.trans subset_union_left)))
  refine ⟨G', (heightOne_body_eq G').trans (congrArg (φ.map '' ·) (heightOne_body_eq G).symm),
    ?_, ?_, fun j => (hDpA j).symm ▸ hFA j, fun j => (hDpB j).symm ▸ hFB j⟩
  · change (⋃ j, Set.range (A j).disc.framing) ∪ (⋃ j, Set.range (B j).disc.framing) = _
    change _ = φ.map '' ((⋃ j, Set.range (G.childA j).disc.framing) ∪
      (⋃ j, Set.range (G.childB j).disc.framing))
    simp only [hAMap, hBMap, ContinuousMap.coe_mk, range_comp, image_union, image_iUnion]
  · change (⋃ j, openCap (A j)) ∪ (⋃ j, openCap (B j)) = _
    change _ = φ.map '' ((⋃ j, openCap (G.childA j)) ∪ (⋃ j, openCap (G.childB j)))
    simp only [hAOpen, hBOpen, image_union, image_iUnion]

private theorem sphereParam_at_coord (x : SphereS2) :
    sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with hx
  · exact sphereS2HemispherePlus_uPlus (by linarith)
  · exact sphereS2HemisphereMinusOriented_uMinus (by linarith)

private def meridianFraming {M : Type} (f : Euc 3 × Euc2 → M) :
    SphereS2 × ClosedD2 → M :=
  fun p => f (p.1.1, p.2.1)

private theorem ModelBallChart.exists_closure (φ : ModelBallChart M)
    {b : FramedDiskBoundary Euc4 ∅} {S : SmoothModelSurfaceStage4D b} {body : Set Euc4}
    (C : Stage1MeridianClosure S body ∅) (hS : S.toThickened.thickening ⊆ modelBall)
    (hBody : body ⊆ modelBall) (hC : Set.range (meridianFraming C.map) ⊆ modelBall) :
    ∃ C' : Stage1MeridianClosure (φ.stage S hS) (φ.map '' body) ∅,
      Set.range (meridianFraming C'.map) = φ.map '' Set.range (meridianFraming C.map) := by
  have hIncl : Continuous (fun p : SphereS2 × ClosedD2 => (p.1.1, p.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  obtain ⟨V, Φ, hV, hVC, hΦ, hEq⟩ := φ.extend
    (isCompact_range (C.smooth.continuous.comp hIncl)) hC
  have hFrame : meridianFraming (Φ ∘ C.map) = φ.map ∘ meridianFraming C.map :=
    funext fun p => hEq (hVC ⟨p, rfl⟩)
  let C' : Stage1MeridianClosure (φ.stage S hS) (φ.map '' body) ∅ := {
    center := C.center
    radius := C.radius
    radius_pos := C.radius_pos
    center_small := C.center_small
    puncture_clearance := C.puncture_clearance
    map := Φ ∘ C.map
    smooth := hΦ.comp C.smooth
    regular := fun x v => by
      let f : Euc4 → Euc4 := fun z =>
        C.map (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      let z := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
      have hz : f z = C.map (x.1, v.1) := by
        dsimp only [f, z]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereParam_at_coord]
      have hLocal : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
        unfold sphereLocalParam4D
        split_ifs
        · exact contDiff_sphereS2HemispherePlus
        · exact contDiff_sphereS2HemisphereMinusOriented
      have hf : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp
        (C.smooth.comp ((hLocal.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff)
      have hev : Φ ∘ f =ᶠ[𝓝 z] φ.map ∘ f := by
        filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
          (hV.mem_nhds (hz ▸ hVC ⟨(x, v), rfl⟩))] with w hw
        exact hEq hw
      change Bijective (fderiv ℝ (chartAt Euc4 (Φ (C.map (x.1, v.1))) ∘ Φ ∘ f) z)
      rw [← hz, show Φ (f z) = φ.map (f z) from hev.eq_of_nhds,
        (hev.fun_comp (chartAt Euc4 (φ.map (f z)))).fderiv_eq]
      exact φ.comp_regular hf.contDiffAt (hz ▸ hC ⟨(x, v), rfl⟩)
        (by simpa [chartAt_self_eq, f, z] using C.regular x v)
    locally_injective := fun p => by
      obtain ⟨U, hU, hInj⟩ := C.locally_injective p
      refine ⟨U, hU, ?_⟩
      change InjOn (meridianFraming (Φ ∘ C.map)) U
      rw [hFrame]
      exact φ.injective.comp hInj fun q _ => hC ⟨q, rfl⟩
    avoids := disjoint_empty _
    meridian := fun u v hu => by
      have heq := C.meridian u v hu
      let p : SphereS2 × ClosedD2 :=
        (⟨sphereS2HemispherePlus (C.radius • u.1), sphereS2HemispherePlus_mem_sphere _⟩, v)
      change Φ (meridianFraming C.map p) = φ.map (S.baseMap (handleToEuc4 (_, u)))
      rw [hEq (hVC ⟨p, rfl⟩)]
      exact congrArg φ.map heq
    closing := by
      change Disjoint (meridianFraming (Φ ∘ C.map) '' _) (φ.map '' body)
      rw [hFrame, image_comp]
      exact φ.image_disjoint ((image_subset_range _ _).trans hC) hBody C.closing }
  exact ⟨C', by change Set.range (meridianFraming (Φ ∘ C.map)) = _; rw [hFrame, range_comp]⟩

/-- Transport a realized Euclidean height-two grope and its meridian closure through any smooth
regular chart on the radius-two ball. Both carriers are transported exactly. The control radius is
measured in the target using the given estimate for the image of the Euclidean pieces. -/
theorem exists_smoothModelHeight2Grope_and_meridianSphere_in_chart
    {b : FramedDiskBoundary Euc4 ∅} (G : SmoothModelGrope4D b 2)
    (hFin : G.HasFiniteTopCapDoublePoints) (C : Stage1MeridianClosure G.stage G.bodyCarrier ∅)
    (hG : G.carrier ⊆ Metric.ball 0 2)
    (hC : Set.range (fun p : SphereS2 × ClosedD2 => C.map (p.1.1, p.2.1)) ⊆ Metric.ball 0 2)
    (φ : Euc4 → M) (U : Set Euc4) (hU : IsOpen U) (hBall : Metric.ball 0 2 ⊆ U)
    (hSmooth : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ U)
    (hReg : ∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (φ z) ∘ φ) z))
    (hInj : InjOn φ U)
    (r : M → HalfLine) (ε : ControlRadius)
    (hSmall : HasControlDiameter r ε
      (φ '' (G.carrier ∪ Set.range (fun p : SphereS2 × ClosedD2 => C.map (p.1.1, p.2.1))))) :
    ∃ (b' : FramedDiskBoundary M ∅) (G' : SmoothModelGrope4D b' 2)
      (hFin' : G'.HasFiniteTopCapDoublePoints) (C' : Stage1MeridianClosure G'.stage G'.bodyCarrier ∅)
      (S' : CInfFramedSphere M ∅),
      b'.map = φ ∘ b.map ∧
      G'.carrier = φ '' G.carrier ∧
      IsTransverseFramedSphereToStage1 (G'.toSmoothModelHeight2Grope4D hFin') S' ∧
      Set.range S'.framing = φ '' Set.range (fun p : SphereS2 × ClosedD2 => C.map (p.1.1, p.2.1)) ∧
      HasControlDiameter r ε (G'.carrier ∪ Set.range S'.framing) := by
  classical
  let Ψ : ModelBallChart M := ⟨φ, hSmooth.mono hBall, fun z hz => hReg z (hBall hz), hInj.mono hBall⟩
  have hBody : G.bodyCarrier ⊆ modelBall := subset_union_left.trans hG
  have hS : G.stage.toThickened.thickening ⊆ modelBall :=
    (subset_union_left.trans subset_union_left).trans hBody
  have hBodA (j : Fin G.stage.toThickened.genus) : (G.childA j).bodyCarrier ⊆ G.bodyCarrier :=
    (subset_iUnion (fun i => (G.childA i).bodyCarrier) j).trans
      (subset_union_right.trans subset_union_left)
  have hBodB (j : Fin G.stage.toThickened.genus) : (G.childB j).bodyCarrier ⊆ G.bodyCarrier :=
    (subset_iUnion (fun i => (G.childB i).bodyCarrier) j).trans subset_union_right
  have hBranchA (j : Fin G.stage.toThickened.genus) : (G.childA j).carrier ⊆ modelBall :=
    union_subset ((hBodA j).trans hBody)
      ((subset_iUnion (fun i => (G.childA i).capsCarrier) j).trans
        (subset_union_left.trans (subset_union_right.trans hG)))
  have hBranchB (j : Fin G.stage.toThickened.genus) : (G.childB j).carrier ⊆ modelBall :=
    union_subset ((hBodB j).trans hBody)
      ((subset_iUnion (fun i => (G.childB i).capsCarrier) j).trans
        (subset_union_right.trans (subset_union_right.trans hG)))
  let S := Ψ.stage G.stage hS
  choose A hAB hAC hAO hAAA hAAB using fun j => Ψ.exists_heightOne (G.childA j) (hBranchA j)
    ((G.stage.toThickened.basisA_subset j).trans hS) (hFin.1 j) (hFin.2.1 j)
  choose B hBB hBC hBO hBBA hBBB using fun j => Ψ.exists_heightOne (G.childB j) (hBranchB j)
    ((G.stage.toThickened.basisB_subset j).trans hS) (hFin.2.2.1 j) (hFin.2.2.2 j)
  have hThick : S.toThickened.thickening = φ '' G.stage.toThickened.thickening := rfl
  have hSeamA (j : Fin G.stage.toThickened.genus) :
      Set.range (S.toThickened.basisA j).map = φ '' Set.range (G.stage.toThickened.basisA j).map :=
    range_comp
  have hSeamB (j : Fin G.stage.toThickened.genus) :
      Set.range (S.toThickened.basisB j).map = φ '' Set.range (G.stage.toThickened.basisB j).map :=
    range_comp
  let oldBody (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :=
    Sum.elim (fun j => (G.childA j).bodyCarrier) (fun j => (G.childB j).bodyCarrier) i
  let oldOpenCaps (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :=
    Sum.elim (fun j => (G.childA j).openCapsCarrier) (fun j => (G.childB j).openCapsCarrier) i
  have hOldBody (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
      oldBody i ⊆ modelBall := by
    cases i with
    | inl j => exact (hBodA j).trans hBody
    | inr j => exact (hBodB j).trans hBody
  have hOldOpen (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
      oldOpenCaps i ⊆ modelBall := by
    cases i with
    | inl j =>
      exact (union_subset (iUnion_subset fun _ => image_subset_range _ _)
        (iUnion_subset fun _ => image_subset_range _ _)).trans (subset_union_right.trans (hBranchA j))
    | inr j =>
      exact (union_subset (iUnion_subset fun _ => image_subset_range _ _)
        (iUnion_subset fun _ => image_subset_range _ _)).trans (subset_union_right.trans (hBranchB j))
  have hImageB (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
      Sum.elim (fun j => (A j).bodyCarrier) (fun j => (B j).bodyCarrier) i = φ '' oldBody i := by
    cases i with
    | inl j => exact hAB j
    | inr j => exact hBB j
  have hImageO (i : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
      Sum.elim (fun j => (A j).openCapsCarrier) (fun j => (B j).openCapsCarrier) i =
        φ '' oldOpenCaps i := by
    cases i with
    | inl j => exact hAO j
    | inr j => exact hBO j
  have hWholeBody : S.toThickened.thickening ∪ (⋃ j, (A j).bodyCarrier) ∪
      (⋃ j, (B j).bodyCarrier) = φ '' G.bodyCarrier := by
    change _ = φ '' (G.stage.toThickened.thickening ∪ (⋃ j, (G.childA j).bodyCarrier) ∪
      (⋃ j, (G.childB j).bodyCarrier))
    simp only [hThick, hAB, hBB, image_union, image_iUnion]
  let R : Stage2BasisAttachments S := {
    A := A
    B := B
    seamA := fun j => by
      rw [hAB j, hThick, hSeamA j, Ψ.image_inter ((hBodA j).trans hBody) hS,
        G.childA_inter_stage j]
    seamB := fun j => by
      rw [hBB j, hThick, hSeamB j, Ψ.image_inter ((hBodB j).trans hBody) hS,
        G.childB_inter_stage j]
    branchBodiesDisjoint := fun i j hij => by
      change Disjoint (Sum.elim (fun j => (A j).bodyCarrier) (fun j => (B j).bodyCarrier) i)
        (Sum.elim (fun j => (A j).bodyCarrier) (fun j => (B j).bodyCarrier) j)
      rw [hImageB i, hImageB j]
      exact Ψ.image_disjoint (hOldBody i) (hOldBody j) (G.child_body_pw hij)
    openCapsAvoidBody := fun i => by
      rw [hImageO i, hWholeBody]
      exact Ψ.image_disjoint (hOldOpen i) hBody (G.child_openCaps_disj_body i)
    finiteAA := hAAA
    finiteAB := hAAB
    finiteBA := hBBA
    finiteBB := hBBB }
  let G' := R.grope
  let hFin' := R.finiteTopCapDoublePoints
  have hCar : G'.carrier = φ '' G.carrier := by
    change G'.bodyCarrier ∪ ((⋃ j, (A j).capsCarrier) ∪ (⋃ j, (B j).capsCarrier)) =
      φ '' (G.bodyCarrier ∪ ((⋃ j, (G.childA j).capsCarrier) ∪ (⋃ j, (G.childB j).capsCarrier)))
    have hG'Body : G'.bodyCarrier = φ '' G.bodyCarrier := hWholeBody
    simp only [hG'Body, hAC, hBC, image_union, image_iUnion]
  obtain ⟨C', hC'⟩ := Ψ.exists_closure C hS hBody hC
  have hC'' : Stage1MeridianClosure G'.stage G'.bodyCarrier ∅ := hWholeBody.symm ▸ C'
  obtain ⟨S', hTrans, hRange⟩ := hC''.exists_sphere G' hFin'
  have hR : Set.range S'.framing =
      φ '' Set.range (fun p : SphereS2 × ClosedD2 => C.map (p.1.1, p.2.1)) := by
    refine hRange.trans ?_
    have hTransport (D : Set M) (hD : D = φ '' G.bodyCarrier) :
        Set.range (meridianFraming (hD.symm ▸ C' : Stage1MeridianClosure S D ∅).map) =
          φ '' Set.range (meridianFraming C.map) := by
      subst D
      exact hC'
    exact hTransport _ hWholeBody
  exact ⟨_, G', hFin', hC'', S', rfl, hCar, hTrans, hR,
    by rw [hCar, hR, ← image_union]; exact hSmall⟩

end Chart

section Tubing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K K₀ : Set M} {ι : Type}
variable {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Glue supplied smooth punctured-torus charts to a punctured framed disc. The punctured
disc may use a smaller obstacle than the output, so the removed regions can contain
intersections with the output obstacle. The retained disc and the charts are controlled
in a common set, which gives the diameter estimate on their actual union. -/
theorem prop16_2_stage1_from_ambient_tubing
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (k : OG.κ)
    {b₀ : FramedDiskBoundary M K₀} (D : SmoothCap4D b₀)
    (hBoundary : b₀.map = (OG.b_W k).map)
    {g : ℕ} (hg : 1 ≤ g) (u : Fin g → Euc2) (δ : Fin g → ℝ)
    (hδ : ∀ j, 0 < δ j) (hu : ∀ j, ‖u j‖ + δ j < 1)
    (hSep : Pairwise fun i j => δ i + δ j < ‖u i - u j‖)
    (t : Fin g → Euc4 → M) (V : Fin g → Set Euc4)
    (hV : ∀ j, IsOpen (V j))
    (hSmooth : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (t j) (V j))
    (hReg : ∀ j z, z ∈ V j → Bijective (fderiv ℝ (chartAt Euc4 (t j z) ∘ t j) z))
    (hDom : ∀ j, modelPuncturedTorus4D ⊆ V j)
    (hInj : ∀ j, InjOn (t j) modelPuncturedTorus4D)
    (hTori : Pairwise (Disjoint on fun j => t j '' modelPuncturedTorus4D))
    (seam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hGlue : ∀ (j : Fin g) (p : attachingRegion),
      D.disc.framing (⟨u j + δ j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc
          ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ j), mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu j).le⟩, p.1.2) =
      t j (torusThickMap (seam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1))
    (hInter : ∀ j,
      (D.disc.framing '' {p : StandardHandle | ∀ l, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∩
        (t j '' modelPuncturedTorus4D) =
          D.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j})
    (hSeamOpen : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ D.disc.framing p ∈ W ∧
        W ⊆ D.disc.framing '' (handleInterior ∩
          {q : StandardHandle | ∀ l, δ l < ‖(q.1 : Euc2) - u l‖}) ∪
          (t j '' modelPuncturedTorus4DInt) ∪
          D.disc.framing '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩
            {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}))
    (hBaseInj : InjOn D.disc.framing {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖})
    (hKeep : (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      D.disc.framing '' (handleInterior ∩
        {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc2) - u j‖}))
    (N : Set M)
    (hBaseN : D.disc.framing '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ N)
    (hTorusN : ∀ j, t j '' modelPuncturedTorus4D ⊆ N)
    (hAvoid : Disjoint N OG.obstacleW)
    (hForeign : ∀ l, k ≠ l → Disjoint N (Set.range (OG.outerCollar l).collarMap))
    (ε : ControlRadius) (hSmall : HasControlDiameter r ε N) :
    ∃ T : Stage1PuncturedTubing (OG.b_W k) ((OG.outerCollar k).collarMap '' outerCollarInnerOpen),
      T.F = D.disc.extMap ∧
      (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ T.stage.openPuncturedBase ∧
      T.stage.toThickened.thickening ⊆ N ∧
      Disjoint T.stage.toThickened.thickening OG.obstacleW ∧
      (∀ l, k ≠ l → Disjoint T.stage.toThickened.thickening (Set.range (OG.outerCollar l).collarMap)) ∧
      HasControlDiameter r ε T.stage.toThickened.thickening := by
  obtain ⟨U, hU, hHandle, hBij⟩ := D.exists_open_bij_fderiv
  have hFrame (s : Set StandardHandle) : D.disc.extMap '' (handleToEuc4 '' s) = D.disc.framing '' s := by
    rw [image_image]
    exact congrArg (· '' s) (funext D.disc.extMap_eq)
  let T : Stage1PuncturedTubing (OG.b_W k) ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) := {
    g := g
    hg := hg
    u := u
    δ := δ
    hδ0 := hδ
    hu_in := hu
    hu_disj := hSep
    F := D.disc.extMap
    UF := U
    hUF_open := hU
    hF_cd := D.disc.contMDiff_extMap.contMDiffOn
    hF_bij := hBij
    hF_dom := by
      rintro _ ⟨p, _, rfl⟩
      apply hHandle
      simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
        And.intro (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
    hF_inj := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
      exact congrArg handleToEuc4 (hBaseInj hp hq
        ((D.disc.extMap_eq p).symm.trans (heq.trans (D.disc.extMap_eq q))))
    hF_K := by rw [hFrame]; exact hAvoid.mono_left hBaseN
    hF_b := fun p => (D.disc.extMap_eq p.1).trans ((D.disc.agrees_boundary p).trans (congrFun hBoundary p))
    torusMap := t
    torusOpenDom := V
    htor_open := hV
    htor_cd := hSmooth
    htor_bij := hReg
    htor_dom := hDom
    htor_inj := hInj
    htor_pw := hTori
    htor_K := fun j => hAvoid.mono_left (hTorusN j)
    seamParam := seam
    hseam_glue := fun j p => (D.disc.extMap_eq _).trans (hGlue j p)
    hbase_inter_torus := fun j => by simpa only [hFrame] using hInter j
    hseam_open := fun j p hp hv => by
      simpa only [D.disc.extMap_eq, hFrame] using hSeamOpen j p hp hv
    preserves := by simpa only [hFrame] using hKeep }
  have hTN : T.stage.toThickened.thickening ⊆ N := by
    rw [T.stage_thickening_eq]
    change D.disc.extMap '' (handleToEuc4 '' _) ∪ (⋃ j, t j '' modelPuncturedTorus4D) ⊆ N
    rw [hFrame]
    exact union_subset hBaseN (iUnion_subset hTorusN)
  exact ⟨T, rfl, T.protected_subset_openPuncturedBase, hTN, hAvoid.mono_left hTN,
    fun l hkl => (hForeign l hkl).mono_left hTN, hSmall.mono hTN⟩

end Tubing

