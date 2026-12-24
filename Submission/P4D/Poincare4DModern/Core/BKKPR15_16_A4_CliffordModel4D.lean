import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4SmoothGropeAndDual4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PreparedReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Universal Twisted Clifford Torus Model & Shifted Disjoint Meridians (Task W2-A4)

Constructs the canonical Euclidean genus-1 smooth punctured Clifford torus model for
`P1APreparedStage3Output_piece`, together with its complementary puncture disc, disjoint
shifted flat-core meridional discs, and universal chart transport into any `SmoothChart4D`:

1. **`OpenChart4D_A4` & `a4BallClamp`**: smooth open-embedding chart transport of
   `FramedDiskBoundary`, `SmoothModelSurfaceStage4D`, and `CInfFramedDisc` (via a smooth
   radial clamp `a4BallClamp` equal to `id` on `Metric.closedBall 0 2` and mapping `Euc4`
   into `Metric.ball 0 3`).
2. **`a4CliffordTwist` (`Ψ`) on `a4TorusAnnulusDom`**: the explicit `C^∞` 45°-rotated
   antipodal radial diffeomorphism
   `(r₁, r₂) ↦ (1 + ((r₁ - 1) + (r₂ - 1)) / 16, 1 + ((r₁ - 1) - (r₂ - 1)) / 16)` with
   `(θ, φ) ↦ (-θ, -φ)`. It restricts to `z ↦ -z` on `DiffTop.CliffordTorus 1`, maps
   `a4TorusAnnulusDom` into `DiffTop.cliffordTubularNhd 1 ∩ Metric.ball 0 2`, puts the
   puncture deep in `{z 0 < 0 ∧ z 2 < 0}`, and makes BOTH `basisA` and `basisB` extend
   to globally embedded, disjoint, flat-core meridional discs.
3. **`a4ModelStage`, `a4ModelPuncture`, `a4ModelMeridianA`, `a4ModelMeridianB`**:
   - `a4ModelStage.toThickened.genus = 1` (`rfl`),
   - `coreSurface = DiffTop.CliffordTorus 1 \ (a4ModelPuncture.core '' {x | ‖(x : Euc 2)‖ < 1})`,
   - `coreSurface ∩ DiffTop.ModelWhitneyQuarter = {DiffTop.cliffordParam 1 (0, 0)}`,
   - `a4ModelMeridianA` has exact flat core `{‖z₁‖ ≤ 1 + 1/64, z₂ = (1 + 1/64, 0)}`
     and `‖z₂‖ > 1` on its entire framing,
   - `a4ModelMeridianB` has exact flat core `{z₁ = (1 - 1/64, 0), ‖z₂‖ ≤ 1 - 1/64}`
     and `‖z₂‖ < 1` on its entire framing,
   - `Disjoint (Set.range a4ModelMeridianA.framing) (Set.range a4ModelMeridianB.framing)`.
4. **`a4LiftCliffordModel`**: transports the complete Euclidean model through any
   `C : SmoothChart4D M K` (`4 * C.scale < C.radius`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Universal Smooth Open-Chart Transport & Radial Clamp -/

section OpenChartTransport

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma abs_euc2_apply_le (x : Euc 2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- A smooth map `Euc4 → M` that is a regular injective immersion on an open domain `dom ⊆ Euc4`. -/
structure OpenChart4D_A4 (M : Type) [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  map : Euc4 → M
  dom : Set Euc4
  isOpen_dom : IsOpen dom
  smooth_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ map dom
  regular : ∀ z ∈ dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (map z) ∘ map) z)
  injective : Set.InjOn map dom

lemma OpenChart4D_A4.comp_regular (φ : OpenChart4D_A4 M) {f : Euc4 → Euc4}
    {z : Euc4} (hf : ContDiffAt ℝ ∞ f z) (hz : f z ∈ φ.dom)
    (hBij : Function.Bijective (fderiv ℝ f z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (φ.map (f z)) ∘ φ.map ∘ f) z) := by
  let e := chartAt Euc4 (φ.map (f z))
  have he := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (φ.map (f z)))
    (mem_chart_source Euc4 (φ.map (f z)))
  have hφ : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ.map (f z) :=
    φ.smooth_on.contMDiffAt (φ.isOpen_dom.mem_nhds hz)
  have hcd := contMDiffAt_iff_contDiffAt.mp (he.comp (f z) hφ)
  rw [show e ∘ φ.map ∘ f = (e ∘ φ.map) ∘ f from rfl,
    fderiv_comp z (hcd.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
  exact (φ.regular _ hz).comp hBij

lemma OpenChart4D_A4.image_inter (φ : OpenChart4D_A4 M) {s t : Set Euc4}
    (hs : s ⊆ φ.dom) (ht : t ⊆ φ.dom) :
    φ.map '' s ∩ φ.map '' t = φ.map '' (s ∩ t) := by
  refine subset_antisymm ?_ (image_inter_subset _ _ _)
  rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', heq⟩⟩
  exact ⟨x, ⟨hx, φ.injective (ht hx') (hs hx) heq ▸ hx'⟩, rfl⟩

lemma OpenChart4D_A4.image_disjoint (φ : OpenChart4D_A4 M) {s t : Set Euc4}
    (hs : s ⊆ φ.dom) (ht : t ⊆ φ.dom) (h : Disjoint s t) :
    Disjoint (φ.map '' s) (φ.map '' t) := by
  rw [Set.disjoint_iff_inter_eq_empty, φ.image_inter hs ht,
    Set.disjoint_iff_inter_eq_empty.mp h, image_empty]

lemma OpenChart4D_A4.trace (φ : OpenChart4D_A4 M) {s : Set Euc4}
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
          (φ.smooth_on.mono inter_subset_left) inter_subset_right)
    exact (hcd.differentiableOn (by simp)).comp ((hd j).mono inter_subset_left) inter_subset_right
  · rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, hxL⟩, rfl⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp (hc ⟨x, hx, rfl⟩)
    exact mem_iUnion.mpr ⟨j, z, ⟨hz, hs hx, hL hxL⟩, rfl⟩

def OpenChart4D_A4.boundary (φ : OpenChart4D_A4 M) {K : Set M}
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
      exact isOpen_image_of_contMDiffOn_bijective_fderiv φ.isOpen_dom φ.smooth_on
        φ.regular (hW.inter φ.isOpen_dom) inter_subset_right
    have hf : IsEmbedding f :=
      (IsOpenEmbedding.of_continuous_injective_isOpenMap
        (φ.smooth_on.continuousOn.domRestrict)
        (fun x y h => Subtype.ext (φ.injective x.2 y.2 h)) hOpen).isEmbedding
    exact hf.comp (b.isEmbedding.codRestrict (s := φ.dom) fun x => hb ⟨x, rfl⟩)
  disjoint_obstacle := by rwa [Set.range_comp]

private def OpenChart4D_A4.toThickened (φ : OpenChart4D_A4 M)
    {K : Set M} {b_euc : FramedDiskBoundary Euc4 ∅} {b_out : FramedDiskBoundary M K}
    (T : ThickenedSurface4D b_euc)
    (hS : T.thickening ⊆ φ.dom)
    (hSK : Disjoint (φ.map '' T.thickening) K)
    (hb : ∀ p : attachingRegion, φ.map (b_euc.map p) = b_out.map p) :
    ThickenedSurface4D b_out where
  genus := T.genus
  thickening := φ.map '' T.thickening
  isCompact_thickening := T.isCompact_thickening.image_of_continuousOn
    (φ.smooth_on.continuousOn.mono hS)
  disjoint_K := hSK
  bdry_subset := by
    have hRange_b : Set.range b_out.map = φ.map '' Set.range b_euc.map := by
      ext y; constructor
      · rintro ⟨p, rfl⟩; exact ⟨b_euc.map p, ⟨p, rfl⟩, hb p⟩
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, (hb p).symm⟩
    rw [hRange_b]; exact image_mono T.bdry_subset
  intSet := φ.map '' T.intSet
  isOpen_intSet := isOpen_image_of_contMDiffOn_bijective_fderiv φ.isOpen_dom
    φ.smooth_on φ.regular T.isOpen_intSet (T.intSet_subset.trans hS)
  intSet_subset := image_mono T.intSet_subset
  coreSurface := φ.map '' T.coreSurface
  isCompact_coreSurface := T.isCompact_coreSurface.image_of_continuousOn
    (φ.smooth_on.continuousOn.mono (T.coreSurface_subset.trans hS))
  coreSurface_subset := image_mono T.coreSurface_subset
  isSmooth2DTrace_core := φ.trace (T.coreSurface_subset.trans hS) T.isCompact_coreSurface
    T.isSmooth2DTrace_core
  core_bdry_subset := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨b_euc.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩,
      T.core_bdry_subset ⟨z, mem_univ _, rfl⟩, hb _⟩
  basisA := fun j => φ.boundary (T.basisA j) ((T.basisA_subset j).trans hS)
    (hSK.mono_left (image_mono (T.basisA_subset j)))
  basisB := fun j => φ.boundary (T.basisB j) ((T.basisB_subset j).trans hS)
    (hSK.mono_left (image_mono (T.basisB_subset j)))
  basisA_subset := fun j => by
    rw [OpenChart4D_A4.boundary, range_comp]; exact image_mono (T.basisA_subset j)
  basisB_subset := fun j => by
    rw [OpenChart4D_A4.boundary, range_comp]; exact image_mono (T.basisB_subset j)
  basis_pairwiseDisjoint := by
    intro i j hij
    have hBasis : ∀ k : Fin T.genus ⊕ Fin T.genus,
        Set.range (Sum.elim T.basisA T.basisB k).map ⊆ φ.dom := by
      intro k; cases k
      · exact (T.basisA_subset _).trans hS
      · exact (T.basisB_subset _).trans hS
    have hOld : Disjoint (Set.range (Sum.elim T.basisA T.basisB i).map)
        (Set.range (Sum.elim T.basisA T.basisB j).map) := by
      have h := T.basis_pairwiseDisjoint hij
      cases i <;> cases j <;> exact h
    have h := φ.image_disjoint (hBasis i) (hBasis j) hOld
    cases i <;> cases j <;>
      simpa only [OpenChart4D_A4.boundary, range_comp, Sum.elim_inl, Sum.elim_inr] using h

def OpenChart4D_A4.stage (φ : OpenChart4D_A4 M)
    {K : Set M} {b_euc : FramedDiskBoundary Euc4 ∅} {b_out : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_euc)
    (hS : S.toThickened.thickening ⊆ φ.dom)
    (hSK : Disjoint (φ.map '' S.toThickened.thickening) K)
    (hb : ∀ p : attachingRegion, φ.map (b_euc.map p) = b_out.map p) :
    SmoothModelSurfaceStage4D b_out where
  toThickened := φ.toThickened S.toThickened hS hSK hb
  genus_pos := S.genus_pos
  baseMap := φ.map ∘ S.baseMap
  baseOpenDom := S.baseOpenDom ∩ S.baseMap ⁻¹' φ.dom
  isOpen_baseOpenDom := S.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
    S.isOpen_baseOpenDom φ.isOpen_dom
  contMDiffOn_baseMap := φ.smooth_on.comp (S.contMDiffOn_baseMap.mono inter_subset_left)
    inter_subset_right
  bij_fderiv_baseMap := fun z hz => φ.comp_regular
    (contMDiffAt_iff_contDiffAt.mp (S.contMDiffOn_baseMap.contMDiffAt
      (S.isOpen_baseOpenDom.mem_nhds hz.1)))
    hz.2 (by simpa [chartAt_self_eq] using S.bij_fderiv_baseMap z hz.1)
  base_subset_dom := fun z hz => by
    have hBase : S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ⊆
        S.toThickened.thickening := by rw [S.thickening_eq]; exact subset_union_left
    exact ⟨S.base_subset_dom hz, hS (hBase ⟨z, hz, rfl⟩)⟩
  injOn_base := by
    have hBase : S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ⊆
        S.toThickened.thickening := by rw [S.thickening_eq]; exact subset_union_left
    exact φ.injective.comp S.injOn_base (fun z hz => hS (hBase ⟨z, hz, rfl⟩))
  agrees_b := fun p => (congrArg φ.map (S.agrees_b p)).trans (hb p)
  torusMap := fun j => φ.map ∘ S.torusMap j
  torusOpenDom := fun j => S.torusOpenDom j ∩ S.torusMap j ⁻¹' φ.dom
  isOpen_torusOpenDom := fun j => (S.contMDiffOn_torusMap j).continuousOn.isOpen_inter_preimage
    (S.isOpen_torusOpenDom j) φ.isOpen_dom
  contMDiffOn_torusMap := fun j => φ.smooth_on.comp
    ((S.contMDiffOn_torusMap j).mono inter_subset_left) inter_subset_right
  bij_fderiv_torusMap := fun j z hz => φ.comp_regular
    (contMDiffAt_iff_contDiffAt.mp ((S.contMDiffOn_torusMap j).contMDiffAt
      ((S.isOpen_torusOpenDom j).mem_nhds hz.1)))
    hz.2 (by simpa [chartAt_self_eq] using S.bij_fderiv_torusMap j z hz.1)
  torus_subset_dom := fun j z hz => by
    have hTor : S.torusMap j '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
      rw [S.thickening_eq]
      exact (subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right
    exact ⟨S.torus_subset_dom j hz, hS (hTor ⟨z, hz, rfl⟩)⟩
  injOn_torus := fun j => by
    have hTor : S.torusMap j '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
      rw [S.thickening_eq]
      exact (subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right
    exact φ.injective.comp (S.injOn_torus j) (fun z hz => hS (hTor ⟨z, hz, rfl⟩))
  torus_pw_disjoint := fun i j hij => by
    have hTor (k : Fin S.toThickened.genus) : S.torusMap k '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
      rw [S.thickening_eq]
      exact (subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) k).trans subset_union_right
    dsimp only
    rw [image_comp, image_comp]
    exact φ.image_disjoint ((hTor i).trans hS) ((hTor j).trans hS) (S.torus_pw_disjoint hij)
  seamParam := S.seamParam
  seam_glue := fun j p => congrArg φ.map (S.seam_glue j p)
  base_inter_torus := fun j => by
    dsimp only [OpenChart4D_A4.toThickened]
    have hBase : S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ⊆
        S.toThickened.thickening := by rw [S.thickening_eq]; exact subset_union_left
    have hTor : S.torusMap j '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
      rw [S.thickening_eq]
      exact (subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right
    rw [image_comp, image_comp, image_comp,
      φ.image_inter (hBase.trans hS) (hTor.trans hS), S.base_inter_torus j]
  thickening_eq := by
    dsimp only [OpenChart4D_A4.toThickened]
    rw [S.thickening_eq, image_union, image_iUnion, image_comp]
    simp_rw [image_comp]
  intSet_eq := by
    dsimp only [OpenChart4D_A4.toThickened]
    rw [S.intSet_eq, image_union, image_union, image_iUnion, image_iUnion, image_comp]
    simp_rw [image_comp]
  coreSurface_eq := by
    dsimp only [OpenChart4D_A4.toThickened]
    rw [S.coreSurface_eq, image_union, image_iUnion, image_comp]
    simp_rw [image_comp]
  basisA_subset_bdry := fun j => by
    rintro _ ⟨p, rfl⟩
    obtain ⟨⟨w, hw, hwEq⟩, hi⟩ := S.basisA_subset_bdry j ⟨p, rfl⟩
    refine ⟨⟨w, hw, congrArg φ.map hwEq⟩, fun ⟨y, hy, heq⟩ => ?_⟩
    exact hi (φ.injective (hS (S.toThickened.intSet_subset hy))
      ((S.toThickened.basisA_subset j).trans hS ⟨p, rfl⟩) heq ▸ hy)
  basisB_subset_bdry := fun j => by
    rintro _ ⟨p, rfl⟩
    obtain ⟨⟨w, hw, hwEq⟩, hi⟩ := S.basisB_subset_bdry j ⟨p, rfl⟩
    refine ⟨⟨w, hw, congrArg φ.map hwEq⟩, fun ⟨y, hy, heq⟩ => ?_⟩
    exact hi (φ.injective (hS (S.toThickened.intSet_subset hy))
      ((S.toThickened.basisB_subset j).trans hS ⟨p, rfl⟩) heq ▸ hy)
  basisA_eq := fun j p => congrArg φ.map (S.basisA_eq j p)
  basisB_eq := fun j p => congrArg φ.map (S.basisB_eq j p)

/-- Any `SmoothChart4D M K` with `4 * C.scale < C.radius` gives an `OpenChart4D_A4 M` on
`Metric.ball 0 4`. -/
def OpenChart4D_A4.ofSmoothChart4D {K : Set M} (C : SmoothChart4D M K)
    (hR : 4 * C.scale < C.radius) : OpenChart4D_A4 M where
  map := C.scaledEmbed
  dom := Metric.ball (0 : Euc4) 4
  isOpen_dom := Metric.isOpen_ball
  smooth_on := (C.scaledEmbed_contMDiffOn hR.le).mono Metric.ball_subset_closedBall
  regular := fun z hz => by
    have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
    have hz_ball : z ∈ Metric.ball (0 : Euc4) (C.radius / C.scale) :=
      Metric.ball_subset_ball h4lt.le hz
    have haff_mem : C.scaledAffine z ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall (C.scaledAffine_mem_ball_of_mem_ball hz_ball))
    have hsrc : C.scaledEmbed z ∈ C.e.source := C.e.map_target haff_mem
    let ψ := chartAt Euc4 (C.scaledEmbed z)
    let f : Euc4 → Euc4 := ψ ∘ C.scaledEmbed
    let g : Euc4 → Euc4 := C.scaledAffineHomeo.symm ∘ C.e ∘ ψ.symm
    have hcb_nhds : Metric.closedBall (0 : Euc4) 4 ∈ 𝓝 z :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
    have hcd_f : ContDiffAt ℝ ∞ f z :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (C.scaledEmbed z))
          (mem_chart_source Euc4 (C.scaledEmbed z))).comp z
          ((C.scaledEmbed_contMDiffOn hR.le).contMDiffAt hcb_nhds))
    have hψz : ψ (C.scaledEmbed z) ∈ ψ.target :=
      ψ.map_source (mem_chart_source Euc4 (C.scaledEmbed z))
    have hcd_inv_aff : ContDiff ℝ ∞ (C.scaledAffineHomeo.symm : Euc4 → Euc4) := by
      have heq : (C.scaledAffineHomeo.symm : Euc4 → Euc4) =
          fun w => C.scale⁻¹ • (w - C.center) := by
        funext w
        apply C.scaledAffineHomeo.injective
        rw [Homeomorph.apply_symm_apply]
        change w = C.center + C.scale • (C.scale⁻¹ • (w - C.center))
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]
      rw [heq]
      exact (contDiff_id.sub contDiff_const).const_smul C.scale⁻¹
    have hcd_e : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (C.scaledEmbed z) :=
      contMDiffAt_of_mem_maximalAtlas C.e_mem_atlas hsrc
    have hcd_ψs : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ.symm (ψ (C.scaledEmbed z)) :=
      contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (C.scaledEmbed z)) hψz
    have hcd_g : ContDiffAt ℝ ∞ g (f z) :=
      hcd_inv_aff.contDiffAt.comp _ (contMDiffAt_iff_contDiffAt.mp
        ((hcd_e.comp_of_eq hcd_ψs (ψ.left_inv (mem_chart_source Euc4 (C.scaledEmbed z))))))
    have hOpen_nhds : ∀ᶠ w in 𝓝 z,
        w ∈ Metric.ball (0 : Euc4) 4 ∧ C.scaledEmbed w ∈ ψ.source :=
      Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hz)
        (((C.scaledEmbed_contMDiffOn hR.le).continuousOn.continuousAt hcb_nhds).preimage_mem_nhds
          (ψ.open_source.mem_nhds (mem_chart_source Euc4 (C.scaledEmbed z))))
    have hLeft : (g ∘ f) =ᶠ[𝓝 z] id := hOpen_nhds.mono fun w ⟨hw4, hwψ⟩ => by
      have hw_aff : C.scaledAffine w ∈ C.e.target :=
        C.closedBall_subset_target (Metric.ball_subset_closedBall
          (C.scaledAffine_mem_ball_of_mem_ball (Metric.ball_subset_ball h4lt.le hw4)))
      change C.scaledAffineHomeo.symm (C.e (ψ.symm (ψ (C.scaledEmbed w)))) = w
      rw [ψ.left_inv hwψ]
      change C.scaledAffineHomeo.symm (C.e (C.e.symm (C.scaledAffine w))) = w
      rw [C.e.right_inv hw_aff]
      exact C.scaledAffineHomeo.symm_apply_apply w
    have hcomp : (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hcd_g.differentiableAt (by simp)) (hcd_f.differentiableAt (by simp)),
        hLeft.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ f z) := fun u v huv => by
      have hu := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
      have hv := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      rw [huv] at hu
      exact hu.symm.trans hv
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  injective := (C.scaledEmbed_injOn hR.le).mono Metric.ball_subset_closedBall

/-- Global smooth radial clamp `Euc4 → Metric.ball 0 3` equal to `id` on `Metric.closedBall 0 2`. -/
def a4BallClamp (z : Euc4) : Euc4 :=
  Real.smoothTransition (9 - ‖z‖ ^ 2) • z

lemma contDiff_a4BallClamp : ContDiff ℝ ∞ a4BallClamp := by
  unfold a4BallClamp
  have hsq : ContDiff ℝ ∞ (fun z : Euc4 => ‖z‖ ^ 2) := by
    have heq : (fun z : Euc4 => ‖z‖ ^ 2) = fun z => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
      funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    have h (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).add ((h 3).pow 2)
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub hsq)).smul contDiff_id

lemma a4BallClamp_eq_self {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 2) :
    a4BallClamp z = z := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hge : (1 : ℝ) ≤ 9 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  simp only [a4BallClamp, Real.smoothTransition.one_of_one_le hge, one_smul]

lemma a4BallClamp_mem_ball3 (z : Euc4) : a4BallClamp z ∈ Metric.ball (0 : Euc4) 3 := by
  rw [Metric.mem_ball, dist_zero_right]
  by_cases h : ‖z‖ < 3
  · have hnn : 0 ≤ Real.smoothTransition (9 - ‖z‖ ^ 2) := Real.smoothTransition.nonneg _
    have hle : Real.smoothTransition (9 - ‖z‖ ^ 2) ≤ 1 := Real.smoothTransition.le_one _
    rw [a4BallClamp, norm_smul, Real.norm_of_nonneg hnn]
    nlinarith [norm_nonneg z]
  · push Not at h
    have hnp : 9 - ‖z‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg z]
    simp only [a4BallClamp, Real.smoothTransition.zero_of_nonpos hnp, zero_smul, norm_zero]
    norm_num

/-- Lift any Euclidean `CInfFramedDisc` with `Set.range D.framing ⊆ Metric.closedBall 0 2`
through a `SmoothChart4D M K` (`4 * C.scale < C.radius`). -/
def SmoothChart4D.liftCInfFramedDisc_A4 {K L : Set M} (C : SmoothChart4D M K)
    (hR : 4 * C.scale < C.radius)
    {b_euc : FramedDiskBoundary Euc4 ∅} {b_out : FramedDiskBoundary M L}
    (D : CInfFramedDisc b_euc)
    (hD2 : Set.range D.framing ⊆ Metric.closedBall (0 : Euc4) 2)
    (hDL : Disjoint (C.scaledEmbed '' Set.range D.framing) L)
    (hb : ∀ p : attachingRegion, C.scaledEmbed (b_euc.map p) = b_out.map p) :
    CInfFramedDisc b_out where
  framing := ⟨fun p => C.scaledEmbed (D.framing p),
    (C.scaledEmbed_continuousOn hR.le).comp_continuous D.framing.continuous fun p =>
      Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) (hD2 ⟨p, rfl⟩)⟩
  agrees_boundary := fun p => (congrArg C.scaledEmbed (D.agrees_boundary p)).trans (hb p)
  disjoint_K := by
    change Disjoint (Set.range (C.scaledEmbed ∘ D.framing)) L
    rwa [Set.range_comp]
  locally_injective := fun p => by
    obtain ⟨U, hU, hInj⟩ := D.locally_injective p
    refine ⟨U, hU, fun x hx y hy hEq => hInj hx hy ?_⟩
    exact C.scaledEmbed_injOn hR.le
      (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) (hD2 ⟨x, rfl⟩))
      (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) (hD2 ⟨y, rfl⟩))
      hEq
  extMap := C.scaledEmbed ∘ a4BallClamp ∘ D.extMap
  contMDiff_extMap := by
    have hcomp : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (a4BallClamp ∘ D.extMap) :=
      contDiff_a4BallClamp.contMDiff.comp D.contMDiff_extMap
    exact (C.scaledEmbed_contMDiffOn hR.le).comp_contMDiff hcomp fun z =>
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4)
        (a4BallClamp_mem_ball3 _))
  extMap_eq := fun p => by
    change C.scaledEmbed (a4BallClamp (D.extMap (handleToEuc4 p))) = C.scaledEmbed (D.framing p)
    rw [D.extMap_eq p, a4BallClamp_eq_self (hD2 ⟨p, rfl⟩)]

end OpenChartTransport

/-! ## Section 2: The 45°-Rotated Antipodal Clifford Twist `a4CliffordTwist` -/

section CliffordTwist

/-- Open product annulus `{z | 1/2 < ‖z₁‖ < 3/2 ∧ 1/2 < ‖z₂‖ < 3/2}` containing
`a4RawStage.toThickened.thickening` and the puncture disc. -/
def a4TorusAnnulusDom : Set Euc4 :=
  {z : Euc4 | (1 / 2 : ℝ) < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 3 / 2 ∧
    (1 / 2 : ℝ) < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < 3 / 2}

lemma isOpen_a4TorusAnnulusDom : IsOpen a4TorusAnnulusDom :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))

def a4CliffordTwistR1 (z : Euc4) : ℝ :=
  1 + (1 / 16 : ℝ) * ((‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1))

def a4CliffordTwistR2 (z : Euc4) : ℝ :=
  1 + (1 / 16 : ℝ) * ((‖euc4FstCLM z‖ - 1) - (‖euc4SndCLM z‖ - 1))

/-- Explicit `C^∞` 45°-rotated antipodal radial diffeomorphism on `a4TorusAnnulusDom`. -/
def a4CliffordTwist (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (-(a4CliffordTwistR1 z / ‖euc4FstCLM z‖) • euc4FstCLM z,
     -(a4CliffordTwistR2 z / ‖euc4SndCLM z‖) • euc4SndCLM z)

def a4CliffordTwistInvR1 (w : Euc4) : ℝ :=
  1 + 8 * ((‖euc4FstCLM w‖ - 1) + (‖euc4SndCLM w‖ - 1))

def a4CliffordTwistInvR2 (w : Euc4) : ℝ :=
  1 + 8 * ((‖euc4FstCLM w‖ - 1) - (‖euc4SndCLM w‖ - 1))

/-- Explicit `C^∞` inverse of `a4CliffordTwist` on `a4TorusAnnulusDom`. -/
def a4CliffordTwistInv (w : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (-(a4CliffordTwistInvR1 w / ‖euc4FstCLM w‖) • euc4FstCLM w,
     -(a4CliffordTwistInvR2 w / ‖euc4SndCLM w‖) • euc4SndCLM w)

lemma a4CliffordTwistR_bounds {z : Euc4} (hz : z ∈ a4TorusAnnulusDom) :
    (15 / 16 : ℝ) < a4CliffordTwistR1 z ∧ a4CliffordTwistR1 z < 17 / 16 ∧
    (15 / 16 : ℝ) < a4CliffordTwistR2 z ∧ a4CliffordTwistR2 z < 17 / 16 := by
  rcases hz with ⟨h1lo, h1hi, h2lo, h2hi⟩
  unfold a4CliffordTwistR1 a4CliffordTwistR2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma a4_euc4_norm_sq_split (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  rw [euc2_norm_sq_expand, euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma a4_cliffordTorus_norms {z : Euc4} (hz : z ∈ DiffTop.CliffordTorus 1) :
    ‖euc4FstCLM z‖ = 1 ∧ ‖euc4SndCLM z‖ = 1 := by
  have h1 : ‖euc4FstCLM z‖ ^ 2 = 1 := by
    rw [euc2_norm_sq_expand]; change z 0 ^ 2 + z 1 ^ 2 = 1; linarith [hz.1]
  have h2 : ‖euc4SndCLM z‖ ^ 2 = 1 := by
    rw [euc2_norm_sq_expand]; change z 2 ^ 2 + z 3 ^ 2 = 1; linarith [hz.2]
  exact ⟨by nlinarith [norm_nonneg (euc4FstCLM z)], by nlinarith [norm_nonneg (euc4SndCLM z)]⟩

lemma a4CliffordTwist_norms {z : Euc4} (hz : z ∈ a4TorusAnnulusDom) :
    ‖euc4FstCLM (a4CliffordTwist z)‖ = a4CliffordTwistR1 z ∧
    ‖euc4SndCLM (a4CliffordTwist z)‖ = a4CliffordTwistR2 z := by
  have h1lo : (1 / 2 : ℝ) < ‖euc4FstCLM z‖ := hz.1
  have h2lo : (1 / 2 : ℝ) < ‖euc4SndCLM z‖ := hz.2.2.1
  obtain ⟨hr1, _, hr2, _⟩ := a4CliffordTwistR_bounds hz
  have hn1 : 0 < ‖euc4FstCLM z‖ := by linarith
  have hn2 : 0 < ‖euc4SndCLM z‖ := by linarith
  have hr1p : 0 < a4CliffordTwistR1 z := by linarith
  have hr2p : 0 < a4CliffordTwistR2 z := by linarith
  constructor
  · change ‖(euc4ToEuc2Prod (a4CliffordTwist z)).1‖ = _
    unfold a4CliffordTwist
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hr1p hn1), div_mul_cancel₀ _ hn1.ne']
  · change ‖(euc4ToEuc2Prod (a4CliffordTwist z)).2‖ = _
    unfold a4CliffordTwist
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hr2p hn2), div_mul_cancel₀ _ hn2.ne']

lemma a4CliffordTwist_mem_dom {z : Euc4} (hz : z ∈ a4TorusAnnulusDom) :
    a4CliffordTwist z ∈ a4TorusAnnulusDom := by
  obtain ⟨hn1, hn2⟩ := a4CliffordTwist_norms hz
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := a4CliffordTwistR_bounds hz
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma a4CliffordTwist_mem_tubNhd {z : Euc4} (hz : z ∈ a4TorusAnnulusDom) :
    a4CliffordTwist z ∈ DiffTop.cliffordTubularNhd 1 := by
  obtain ⟨hn1, hn2⟩ := a4CliffordTwist_norms hz
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := a4CliffordTwistR_bounds hz
  let w := a4CliffordTwist z
  have hs1 : Real.sqrt (w 0 ^ 2 + w 1 ^ 2) = ‖euc4FstCLM w‖ := by
    have hsq : w 0 ^ 2 + w 1 ^ 2 = ‖euc4FstCLM w‖ ^ 2 := by
      rw [euc2_norm_sq_expand]; rfl
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  have hs2 : Real.sqrt (w 2 ^ 2 + w 3 ^ 2) = ‖euc4SndCLM w‖ := by
    have hsq : w 2 ^ 2 + w 3 ^ 2 = ‖euc4SndCLM w‖ ^ 2 := by
      rw [euc2_norm_sq_expand]; rfl
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  change (Real.sqrt (w 0 ^ 2 + w 1 ^ 2) - 1) ^ 2 +
      (Real.sqrt (w 2 ^ 2 + w 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2
  rw [hs1, hs2, hn1, hn2]
  nlinarith

lemma a4CliffordTwist_mem_ball2 {z : Euc4} (hz : z ∈ a4TorusAnnulusDom) :
    a4CliffordTwist z ∈ Metric.ball (0 : Euc4) 2 := by
  obtain ⟨hn1, hn2⟩ := a4CliffordTwist_norms hz
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := a4CliffordTwistR_bounds hz
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖a4CliffordTwist z‖ ^ 2 =
      ‖euc4FstCLM (a4CliffordTwist z)‖ ^ 2 + ‖euc4SndCLM (a4CliffordTwist z)‖ ^ 2 :=
    a4_euc4_norm_sq_split (a4CliffordTwist z)
  rw [hn1, hn2] at hsq
  nlinarith [norm_nonneg (a4CliffordTwist z)]

lemma a4CliffordTwist_left_inv {z : Euc4} (hz : z ∈ a4TorusAnnulusDom) :
    a4CliffordTwistInv (a4CliffordTwist z) = z := by
  obtain ⟨hn1, hn2⟩ := a4CliffordTwist_norms hz
  obtain ⟨hr1, _, hr2, _⟩ := a4CliffordTwistR_bounds hz
  have h1p : 0 < ‖euc4FstCLM z‖ := by linarith [hz.1]
  have h2p : 0 < ‖euc4SndCLM z‖ := by linarith [hz.2.2.1]
  have hr1p : 0 < a4CliffordTwistR1 z := by linarith
  have hr2p : 0 < a4CliffordTwistR2 z := by linarith
  have hInvR1 : a4CliffordTwistInvR1 (a4CliffordTwist z) = ‖euc4FstCLM z‖ := by
    unfold a4CliffordTwistInvR1; rw [hn1, hn2]; unfold a4CliffordTwistR1 a4CliffordTwistR2; ring
  have hInvR2 : a4CliffordTwistInvR2 (a4CliffordTwist z) = ‖euc4SndCLM z‖ := by
    unfold a4CliffordTwistInvR2; rw [hn1, hn2]; unfold a4CliffordTwistR1 a4CliffordTwistR2; ring
  unfold a4CliffordTwistInv
  rw [hInvR1, hInvR2, hn1, hn2]
  have hf1 : euc4FstCLM (a4CliffordTwist z) =
      -(a4CliffordTwistR1 z / ‖euc4FstCLM z‖) • euc4FstCLM z := by
    change (euc4ToEuc2Prod (a4CliffordTwist z)).1 = _
    simp [a4CliffordTwist]
  have hf2 : euc4SndCLM (a4CliffordTwist z) =
      -(a4CliffordTwistR2 z / ‖euc4SndCLM z‖) • euc4SndCLM z := by
    change (euc4ToEuc2Prod (a4CliffordTwist z)).2 = _
    simp [a4CliffordTwist]
  rw [hf1, hf2, smul_smul, smul_smul]
  have hc1 : -(‖euc4FstCLM z‖ / a4CliffordTwistR1 z) *
      -(a4CliffordTwistR1 z / ‖euc4FstCLM z‖) = 1 := by
    field_simp [h1p.ne', hr1p.ne']
  have hc2 : -(‖euc4SndCLM z‖ / a4CliffordTwistR2 z) *
      -(a4CliffordTwistR2 z / ‖euc4SndCLM z‖) = 1 := by
    field_simp [h2p.ne', hr2p.ne']
  rw [hc1, hc2, one_smul, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma a4CliffordTwist_injOn : Set.InjOn a4CliffordTwist a4TorusAnnulusDom := fun x hx y hy hEq => by
  rw [← a4CliffordTwist_left_inv hx, ← a4CliffordTwist_left_inv hy, hEq]

private lemma contDiffOn_norm_fst :
    ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) a4TorusAnnulusDom := by
  intro z hz
  have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
  exact ((contDiffAt_norm (𝕜 := ℝ) hne).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt

private lemma contDiffOn_norm_snd :
    ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4SndCLM z‖) a4TorusAnnulusDom := by
  intro z hz
  have hne : euc4SndCLM z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.2.2.1])
  exact ((contDiffAt_norm (𝕜 := ℝ) hne).comp z euc4SndCLM.contDiff.contDiffAt).contDiffWithinAt

lemma a4CliffordTwist_smooth : ContDiffOn ℝ ∞ a4CliffordTwist a4TorusAnnulusDom := by
  have hR1 : ContDiffOn ℝ ∞ a4CliffordTwistR1 a4TorusAnnulusDom :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((contDiffOn_norm_fst.sub contDiffOn_const).add (contDiffOn_norm_snd.sub contDiffOn_const)))
  have hR2 : ContDiffOn ℝ ∞ a4CliffordTwistR2 a4TorusAnnulusDom :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((contDiffOn_norm_fst.sub contDiffOn_const).sub (contDiffOn_norm_snd.sub contDiffOn_const)))
  have hc1 : ContDiffOn ℝ ∞ (fun z : Euc4 => -(a4CliffordTwistR1 z / ‖euc4FstCLM z‖)) a4TorusAnnulusDom :=
    (hR1.div contDiffOn_norm_fst fun z hz => by linarith [hz.1]).neg
  have hc2 : ContDiffOn ℝ ∞ (fun z : Euc4 => -(a4CliffordTwistR2 z / ‖euc4SndCLM z‖)) a4TorusAnnulusDom :=
    (hR2.div contDiffOn_norm_snd fun z hz => by linarith [hz.2.2.1]).neg
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((hc1.smul euc4FstCLM.contDiff.contDiffOn).prodMk (hc2.smul euc4SndCLM.contDiff.contDiffOn))

lemma a4CliffordTwistInv_smooth : ContDiffOn ℝ ∞ a4CliffordTwistInv a4TorusAnnulusDom := by
  have hR1 : ContDiffOn ℝ ∞ a4CliffordTwistInvR1 a4TorusAnnulusDom :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((contDiffOn_norm_fst.sub contDiffOn_const).add (contDiffOn_norm_snd.sub contDiffOn_const)))
  have hR2 : ContDiffOn ℝ ∞ a4CliffordTwistInvR2 a4TorusAnnulusDom :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((contDiffOn_norm_fst.sub contDiffOn_const).sub (contDiffOn_norm_snd.sub contDiffOn_const)))
  have hc1 : ContDiffOn ℝ ∞ (fun w : Euc4 => -(a4CliffordTwistInvR1 w / ‖euc4FstCLM w‖)) a4TorusAnnulusDom :=
    (hR1.div contDiffOn_norm_fst fun z hz => by linarith [hz.1]).neg
  have hc2 : ContDiffOn ℝ ∞ (fun w : Euc4 => -(a4CliffordTwistInvR2 w / ‖euc4SndCLM w‖)) a4TorusAnnulusDom :=
    (hR2.div contDiffOn_norm_snd fun z hz => by linarith [hz.2.2.1]).neg
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((hc1.smul euc4FstCLM.contDiff.contDiffOn).prodMk (hc2.smul euc4SndCLM.contDiff.contDiffOn))

lemma a4CliffordTwist_bijective_fderiv {z : Euc4} (hz : z ∈ a4TorusAnnulusDom) :
    Function.Bijective (fderiv ℝ a4CliffordTwist z) := by
  have hF : DifferentiableAt ℝ a4CliffordTwist z :=
    (a4CliffordTwist_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds hz)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ a4CliffordTwistInv (a4CliffordTwist z) :=
    (a4CliffordTwistInv_smooth.contDiffAt
      (isOpen_a4TorusAnnulusDom.mem_nhds (a4CliffordTwist_mem_dom hz))).differentiableAt (by simp)
  have hLeft : (a4CliffordTwistInv ∘ a4CliffordTwist) =ᶠ[𝓝 z] id :=
    Filter.Eventually.mono (isOpen_a4TorusAnnulusDom.mem_nhds hz) fun w hw =>
      a4CliffordTwist_left_inv hw
  have hcomp : (fderiv ℝ a4CliffordTwistInv (a4CliffordTwist z)).comp
      (fderiv ℝ a4CliffordTwist z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hG hF, hLeft.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ a4CliffordTwist z) := fun u v huv => by
    have hu := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
    have hv := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
    rw [huv] at hu
    exact hu.symm.trans hv
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

def a4CliffordTwistChart : OpenChart4D_A4 Euc4 where
  map := a4CliffordTwist
  dom := a4TorusAnnulusDom
  isOpen_dom := isOpen_a4TorusAnnulusDom
  smooth_on := a4CliffordTwist_smooth.contMDiffOn
  regular := fun z hz => by simpa [chartAt_self_eq] using a4CliffordTwist_bijective_fderiv hz
  injective := a4CliffordTwist_injOn

lemma a4CliffordTwist_torusThickMap {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    a4CliffordTwist (torusThickMap θ φ v) =
      euc2ProdToEuc4
        ((1 + (v 0 + v 1) / 64) • (-θ),
         (1 + (v 0 - v 1) / 64) • (-φ)) := by
  have hp0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hp1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖euc4FstCLM (torusThickMap θ φ v)‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    change ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = _
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hp0.le, hθ, mul_one]
  have hn2 : ‖euc4SndCLM (torusThickMap θ φ v)‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    change ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = _
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hp1.le, hφ, mul_one]
  have hR1 : a4CliffordTwistR1 (torusThickMap θ φ v) = 1 + (v 0 + v 1) / 64 := by
    unfold a4CliffordTwistR1; rw [hn1, hn2]; ring
  have hR2 : a4CliffordTwistR2 (torusThickMap θ φ v) = 1 + (v 0 - v 1) / 64 := by
    unfold a4CliffordTwistR2; rw [hn1, hn2]; ring
  unfold a4CliffordTwist
  rw [hR1, hR2, hn1, hn2]
  have hf1 : euc4FstCLM (torusThickMap θ φ v) = (1 + (1 / 4 : ℝ) * v 0) • θ := by
    change (euc4ToEuc2Prod (torusThickMap θ φ v)).1 = _; simp [torusThickMap]
  have hf2 : euc4SndCLM (torusThickMap θ φ v) = (1 + (1 / 4 : ℝ) * v 1) • φ := by
    change (euc4ToEuc2Prod (torusThickMap θ φ v)).2 = _; simp [torusThickMap]
  rw [hf1, hf2, smul_smul, smul_smul, neg_mul, neg_mul,
    div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp1.ne', neg_smul, neg_smul, smul_neg, smul_neg]

lemma a4CliffordTwist_on_cliffordTorus {z : Euc4} (hz : z ∈ DiffTop.CliffordTorus 1) :
    a4CliffordTwist z = -z := by
  obtain ⟨hn1, hn2⟩ := a4_cliffordTorus_norms hz
  have hR1 : a4CliffordTwistR1 z = 1 := by unfold a4CliffordTwistR1; rw [hn1, hn2]; ring
  have hR2 : a4CliffordTwistR2 z = 1 := by unfold a4CliffordTwistR2; rw [hn1, hn2]; ring
  unfold a4CliffordTwist
  rw [hR1, hR2, hn1, hn2, div_one, neg_smul, neg_smul, one_smul, one_smul]
  ext i; fin_cases i <;> rfl

lemma cliffordTorus_one_subset_a4Dom : DiffTop.CliffordTorus 1 ⊆ a4TorusAnnulusDom := by
  intro z hz
  obtain ⟨hn1, hn2⟩ := a4_cliffordTorus_norms hz
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma a4CliffordTwist_image_cliffordTorus :
    a4CliffordTwist '' DiffTop.CliffordTorus 1 = DiffTop.CliffordTorus 1 := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩
    rw [a4CliffordTwist_on_cliffordTorus hw]
    exact ⟨by change (-w 0) ^ 2 + (-w 1) ^ 2 = 1 ^ 2; linarith [hw.1],
      by change (-w 2) ^ 2 + (-w 3) ^ 2 = 1 ^ 2; linarith [hw.2]⟩
  · intro hz
    have hneg : -z ∈ DiffTop.CliffordTorus 1 :=
      ⟨by change (-z 0) ^ 2 + (-z 1) ^ 2 = 1 ^ 2; linarith [hz.1],
       by change (-z 2) ^ 2 + (-z 3) ^ 2 = 1 ^ 2; linarith [hz.2]⟩
    exact ⟨-z, hneg, by rw [a4CliffordTwist_on_cliffordTorus hneg, neg_neg]⟩

private lemma neg_rotAngle2D_antiE0 (t : ℝ) :
    -(rotAngle2D t torusAntiE0) = rotAngle2D t torusBaseE0 := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0]

lemma a4CliffordTwist_basisA (p : attachingRegion) :
    a4CliffordTwist (torusBasisAMap p) =
      euc2ProdToEuc4
        ((1 + (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64) •
            (-(p.1.1 : Euc 2)),
         (1 + (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64) •
            rotAngle2D ((p.1.2 : Euc 2) 0 / 8) torusBaseE0) := by
  unfold torusBasisAMap
  have hθ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_norm : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have hv0 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 0| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) (0 : Fin 2)).trans_lt (by linarith)
  have hv1 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 1| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) (1 : Fin 2)).trans_lt (by linarith)
  rw [a4CliffordTwist_torusThickMap hθ hφ hv0 hv1, neg_rotAngle2D_antiE0]
  have h0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 0 =
      Real.cos ((p.1.2 : Euc 2) 1 / 8) := by
    simp [rotAngle2D, torusBaseE0, div_eq_mul_inv, mul_comm]
  have h1 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 1 =
      Real.sin ((p.1.2 : Euc 2) 1 / 8) := by
    simp [rotAngle2D, torusBaseE0, div_eq_mul_inv, mul_comm]
  rw [h0, h1, show (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0 = (p.1.2 : Euc 2) 0 / 8 by ring]

lemma a4CliffordTwist_basisB (p : attachingRegion) :
    a4CliffordTwist (torusBasisBMap p) =
      euc2ProdToEuc4
        ((1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64) •
            rotAngle2D ((p.1.2 : Euc 2) 0 / 8) torusBaseE0,
         (1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64) •
            (-(p.1.1 : Euc 2))) := by
  unfold torusBasisBMap
  have hφ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_norm : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv0 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 0| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) (0 : Fin 2)).trans_lt (by linarith)
  have hv1 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 1| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) (1 : Fin 2)).trans_lt (by linarith)
  rw [a4CliffordTwist_torusThickMap hθ hφ hv0 hv1, neg_rotAngle2D_antiE0]
  have h0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 0 =
      -Real.cos ((p.1.2 : Euc 2) 1 / 8) := by
    simp [rotAngle2D, torusAntiE0, div_eq_mul_inv, mul_comm]
  have h1 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 1 =
      -Real.sin ((p.1.2 : Euc 2) 1 / 8) := by
    simp [rotAngle2D, torusAntiE0, div_eq_mul_inv, mul_comm]
  rw [h0, h1, show (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0 = (p.1.2 : Euc 2) 0 / 8 by ring]
  have ha : 1 + (-Real.cos ((p.1.2 : Euc 2) 1 / 8) + -Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 =
      1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by ring
  have hb : 1 + (-Real.cos ((p.1.2 : Euc 2) 1 / 8) - -Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 =
      1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by ring
  rw [ha, hb]

end CliffordTwist

/-! ## Section 3: Self-Contained Raw Genus-1 Stage, Twisted Stage, Puncture & Shifted Meridians -/

section RawGenusOneStage

private lemma a4_punctureCenter_one_zero : punctureCenter 1 0 = 0 := by
  ext i; fin_cases i <;> simp [punctureCenter]

private lemma a4_punctureRadius_one : punctureRadius 1 = 1 / 16 := by
  unfold punctureRadius; norm_num

private lemma a4_puncturedDiscBase_one_iff (p : StandardHandle) :
    p ∈ puncturedDiscBase 1 (by omega) ↔ (1 / 16 : ℝ) ≤ ‖(p.1 : Euc2)‖ := by
  constructor
  · intro hp; simpa [a4_punctureCenter_one_zero, a4_punctureRadius_one] using hp 0
  · intro hp j
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    simpa [a4_punctureCenter_one_zero, a4_punctureRadius_one] using hp

private lemma a4_punctureSeam_one_iff (j : Fin 1) (p : StandardHandle) :
    p ∈ punctureSeam 1 j ↔ ‖(p.1 : Euc2)‖ = 1 / 16 := by
  have hj : j = 0 := Subsingleton.elim j 0; subst hj
  simp [punctureSeam, a4_punctureCenter_one_zero, a4_punctureRadius_one]

private def a4ChordDom : Set Euc4 :=
  {z | ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 3 / 2}

private lemma isOpen_a4ChordDom : IsOpen a4ChordDom :=
  (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)

private def a4Chord4DInv (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (WithLp.toLp 2 ![chordInv (torusThickInvTheta z),
    chordInv (torusThickInvPhi z)], torusThickInvV z)

private lemma a4ChordMap_bounds {q v : Euc2} (hq : ‖q‖ < 1) (hv : ‖v‖ < 3 / 2) :
    let w := torusChordMap (euc2ProdToEuc4 (q, v))
    w ∈ torusThickOpenDom ∧ torusThickInvTheta w = chordS1 (q 0) ∧
      torusThickInvPhi w = chordS1 (q 1) ∧ torusThickInvV w = v := by
  have hq0 : |q 0| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq
  have hq1 : |q 1| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq
  have hv0 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv)
  have hv1 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv)
  have hpos0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith
  have hpos1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith
  let w := torusChordMap (euc2ProdToEuc4 (q, v))
  have hR0 : ‖(euc4ToEuc2Prod w).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [w, torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_of_pos hpos0, norm_chordS1 (by linarith : |q 0| ≤ 2), mul_one]
  have hR1 : ‖(euc4ToEuc2Prod w).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [w, torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_of_pos hpos1, norm_chordS1 (by linarith : |q 1| ≤ 2), mul_one]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · unfold torusThickInvTheta; rw [hR0]
    simp only [torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
      inv_mul_cancel₀ hpos0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hR1]
    simp only [torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
      inv_mul_cancel₀ hpos1.ne', one_smul]
  · unfold torusThickInvV; rw [hR0, hR1]; ext i; fin_cases i <;> simp

private lemma a4ChordMap_leftInverse (z : Euc4) (hz : z ∈ a4ChordDom) :
    a4Chord4DInv (torusChordMap z) = z := by
  have hzEq : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  obtain ⟨_, hθ, hφ, hv⟩ := a4ChordMap_bounds hz.1 hz.2
  rw [hzEq] at hθ hφ hv
  unfold a4Chord4DInv
  rw [hθ, hφ, hv, chordInv_chordS1, chordInv_chordS1]
  · exact hzEq
  · exact (abs_euc2_apply_le (euc4FstCLM z) 1).trans_lt (by linarith [hz.1])
  · exact (abs_euc2_apply_le (euc4FstCLM z) 0).trans_lt (by linarith [hz.1])

private lemma a4ChordMap_smooth : ContDiffOn ℝ ∞ torusChordMap a4ChordDom := by
  have h0 (i : Fin 2) : ContDiffOn ℝ ∞ (fun z => chordS1 (euc4FstCLM z i)) a4ChordDom :=
    contDiffOn_chordS1.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4FstCLM.contDiff).contDiffOn)
      (fun z hz => abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM z) i).trans_lt
        (lt_trans hz.1 (by norm_num : (1 : ℝ) < 2))))
  have h1 (i : Fin 2) : ContDiff ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * euc4SndCLM z i) :=
    contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff))
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((h1 0).contDiffOn.smul (h0 0)).prodMk ((h1 1).contDiffOn.smul (h0 1)))

private lemma a4_bij_of_local_leftInv {F G : Euc4 → Euc4} {z : Euc4}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G (F z)) (hLeft : G ∘ F =ᶠ[𝓝 z] id) :
    Function.Bijective (fderiv ℝ F z) := by
  have h := hLeft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hG hF, fderiv_id] at h
  have hinj : Function.Injective (fderiv ℝ F z) := fun u v huv => by
    have ha (w : Euc4) : fderiv ℝ G (F z) (fderiv ℝ F z w) = w :=
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) h
    rw [← ha u, ← ha v, huv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma a4ChordMap_bijective_fderiv (z : Euc4) (hz : z ∈ a4ChordDom) :
    Function.Bijective (fderiv ℝ torusChordMap z) := by
  let q := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  obtain ⟨hw, hθ, hφ, _⟩ := a4ChordMap_bounds hz.1 hz.2
  have hzEq : euc2ProdToEuc4 (q, v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  change torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusThickOpenDom at hw
  change torusThickInvTheta (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hθ
  change torusThickInvPhi (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hφ
  rw [hzEq] at hw hθ hφ
  have hchord (i : Fin 2) : -1 < chordS1 (q i) 0 := by
    have hi : |q i| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans_lt hz.1
    change -1 < 1 - (q i) ^ 2 / 2; nlinarith [(abs_lt.mp hi).1, (abs_lt.mp hi).2]
  have hInv := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hw)
  have hCdTheta : ContDiffAt ℝ ∞ (chordInv ∘ torusThickInvTheta) (torusChordMap z) :=
    (contDiffOn_chordInv.contDiffAt
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
        (show -1 < torusThickInvTheta (torusChordMap z) 0 by rw [hθ]; exact hchord 0))).comp _ hInv.fst
  have hCdPhi : ContDiffAt ℝ ∞ (chordInv ∘ torusThickInvPhi) (torusChordMap z) :=
    (contDiffOn_chordInv.contDiffAt
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
        (show -1 < torusThickInvPhi (torusChordMap z) 0 by rw [hφ]; exact hchord 1))).comp _ hInv.snd.fst
  have hCoords : ContDiffAt ℝ ∞ (fun x => WithLp.toLp 2
      ![chordInv (torusThickInvTheta x), chordInv (torusThickInvPhi x)]) (torusChordMap z) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact hCdTheta; exact hCdPhi)
  have hCdInv : ContDiffAt ℝ ∞ a4Chord4DInv (torusChordMap z) :=
    euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (hCoords.prodMk hInv.snd.snd)
  exact a4_bij_of_local_leftInv
    ((a4ChordMap_smooth.contDiffAt (isOpen_a4ChordDom.mem_nhds hz)).differentiableAt (by simp))
    (hCdInv.differentiableAt (by simp))
    (Filter.Eventually.mono (isOpen_a4ChordDom.mem_nhds hz) fun w hw => a4ChordMap_leftInverse w hw)

private def a4RawInvertBase (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (euc4FstCLM z), euc4SndCLM z)

private lemma a4RawInvertBase_involutive : Function.Involutive a4RawInvertBase := fun z => by
  unfold a4RawInvertBase
  change euc2ProdToEuc4 (EuclideanGeometry.inversion (0 : Euc2) (1 / 8)
    (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = z
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, EuclideanGeometry.inversion_inversion _ (by norm_num : (1 / 8 : ℝ) ≠ 0)]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma norm_a4RawInvertBase_first (z : Euc4) :
    ‖euc4FstCLM (a4RawInvertBase z)‖ = (1 / 64 : ℝ) / ‖euc4FstCLM z‖ := by
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have h := EuclideanGeometry.dist_inversion_center (0 : Euc2) (euc4FstCLM z) (1 / 8 : ℝ)
  rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
  exact h

private lemma a4RawInvertBase_smooth {z : Euc4} (hz : euc4FstCLM z ≠ 0) :
    ContDiffAt ℝ ∞ a4RawInvertBase z :=
  euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _
    ((contDiffAt_const.inversion contDiffAt_const euc4FstCLM.contDiff.contDiffAt hz).prodMk
      euc4SndCLM.contDiff.contDiffAt)

private def a4RawBaseDom : Set Euc4 :=
  {z | (1 / 32 : ℝ) < ‖euc4FstCLM z‖ ∧ ‖euc4SndCLM z‖ < 3 / 2}

private lemma isOpen_a4RawBaseDom : IsOpen a4RawBaseDom :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)

private lemma a4RawInvertBase_maps {z : Euc4} (hz : z ∈ a4RawBaseDom) :
    a4RawInvertBase z ∈ a4ChordDom := by
  refine ⟨?_, ?_⟩
  · rw [norm_a4RawInvertBase_first, div_lt_one (by linarith [hz.1])]; linarith [hz.1]
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ < _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2

def a4RawBaseMap : Euc4 → Euc4 := torusChordMap ∘ a4RawInvertBase

private lemma a4RawBaseMap_smooth : ContDiffOn ℝ ∞ a4RawBaseMap a4RawBaseDom :=
  a4ChordMap_smooth.comp
    (fun _ hz => (a4RawInvertBase_smooth (norm_pos_iff.mp (by linarith [hz.1]))).contDiffWithinAt)
    (fun _ => a4RawInvertBase_maps)

private lemma a4RawBaseMap_bijective_fderiv (z : Euc4) (hz : z ∈ a4RawBaseDom) :
    Function.Bijective (fderiv ℝ a4RawBaseMap z) := by
  have hinv := (a4RawInvertBase_smooth (norm_pos_iff.mp (by linarith [hz.1]))).differentiableAt (by simp)
  have hinv' := (a4RawInvertBase_smooth (z := a4RawInvertBase z) (norm_pos_iff.mp (by
    rw [norm_a4RawInvertBase_first]; exact div_pos (by norm_num) (by linarith [hz.1])))).differentiableAt (by simp)
  unfold a4RawBaseMap
  rw [fderiv_comp z
    ((a4ChordMap_smooth.contDiffAt (isOpen_a4ChordDom.mem_nhds (a4RawInvertBase_maps hz))).differentiableAt
      (by simp)) hinv]
  exact (a4ChordMap_bijective_fderiv _ (a4RawInvertBase_maps hz)).comp
    (a4_bij_of_local_leftInv hinv hinv' (Filter.Eventually.of_forall a4RawInvertBase_involutive))

private lemma a4RawBaseMap_injOn : Set.InjOn a4RawBaseMap a4RawBaseDom := by
  intro x hx y hy heq
  apply a4RawInvertBase_involutive.injective
  have hw := congrArg a4Chord4DInv heq
  exact (a4ChordMap_leftInverse _ (a4RawInvertBase_maps hx)).symm.trans
    (hw.trans (a4ChordMap_leftInverse _ (a4RawInvertBase_maps hy)))

private def a4ChordCircle (a : BoundaryS1) (i : Fin 2) : BoundaryS1 :=
  ⟨chordS1 ((1 / 4 : ℝ) * (a : Euc2) i),
    mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by
      have hi : |(a : Euc2) i| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le a.1 i).trans_eq (mem_sphere_zero_iff_norm.mp a.2)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith))⟩

private def a4RawSeam (a : BoundaryS1) : torusPuncturedBdry :=
  ⟨(a4ChordCircle a 0, a4ChordCircle a 1), by
    have hi (i : Fin 2) : |(1 / 4 : ℝ) * a.1 i| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le a.1 i).trans_eq (mem_sphere_zero_iff_norm.mp a.2)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith
    change ‖chordS1 ((1 / 4 : ℝ) * a.1 0) - torusBaseE0‖ ^ 2 +
      ‖chordS1 ((1 / 4 : ℝ) * a.1 1) - torusBaseE0‖ ^ 2 = _
    rw [norm_sq_chordS1_sub_e0 (hi 0), norm_sq_chordS1_sub_e0 (hi 1)]
    have h := euc2_norm_sq_expand a.1
    rw [mem_sphere_zero_iff_norm.mp a.2] at h; nlinarith only [h]⟩

private lemma a4_chordInv_sq {a : Euc2} (ha : ‖a‖ = 1) (h : -1 < a 0) :
    chordInv a ^ 2 = ‖a - torusBaseE0‖ ^ 2 := by
  have hunit := euc2_norm_sq_expand a; rw [ha] at hunit
  have hPos : 0 < (1 + a 0) / 2 := by linarith
  have h0 : a 1 ^ 2 = (1 - a 0) * (1 + a 0) := by nlinarith
  rw [chordInv, div_pow, Real.sq_sqrt hPos.le, h0, euc2_norm_sq_expand]
  simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  have hDiv : (1 - a 0) * (1 + a 0) / ((1 + a 0) / 2) = 2 * (1 - a 0) := by
    field_simp [show 1 + a 0 ≠ 0 by linarith]
  rw [hDiv]; nlinarith

private def a4RawSeamHomeomorph : BoundaryS1 ≃ₜ torusPuncturedBdry := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcont (i : Fin 2) : Continuous (a4ChordCircle · i) := by
    apply Continuous.subtype_mk
    have hp : Continuous (fun x : BoundaryS1 => (1 / 4 : ℝ) * x.1 i) :=
      continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)
    refine contDiffOn_chordS1.continuousOn.comp_continuous hp fun x => ?_
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 i).trans_eq (mem_sphere_zero_iff_norm.mp x.2)
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  have hbij : Function.Bijective a4RawSeam := by
    constructor
    · intro a b heq
      have hBound (x : BoundaryS1) (i : Fin 2) : |(1 / 4 : ℝ) * x.1 i| < 2 := by
        have hi := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 i).trans_eq (mem_sphere_zero_iff_norm.mp x.2)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith
      have hθ := congrArg (fun x : torusPuncturedBdry => chordInv x.1.1.1) heq
      have hφ := congrArg (fun x : torusPuncturedBdry => chordInv x.1.2.1) heq
      change chordInv (chordS1 ((1 / 4 : ℝ) * a.1 0)) = chordInv (chordS1 ((1 / 4 : ℝ) * b.1 0)) at hθ
      change chordInv (chordS1 ((1 / 4 : ℝ) * a.1 1)) = chordInv (chordS1 ((1 / 4 : ℝ) * b.1 1)) at hφ
      rw [chordInv_chordS1 (hBound a 0), chordInv_chordS1 (hBound b 0)] at hθ
      rw [chordInv_chordS1 (hBound a 1), chordInv_chordS1 (hBound b 1)] at hφ
      apply Subtype.ext; ext i; fin_cases i
      · change a.1 0 = b.1 0; linarith
      · change a.1 1 = b.1 1; linarith
    · intro a
      have h (u : BoundaryS1) (hu : ‖u.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16) : -1 < u.1 0 := by
        have hcoord : |(u.1 - torusBaseE0) 0| ≤ ‖u.1 - torusBaseE0‖ :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ _)
        have hnorm : ‖u.1 - torusBaseE0‖ ≤ 1 / 4 := by nlinarith [norm_nonneg (u.1 - torusBaseE0)]
        have hl := (abs_le.mp (hcoord.trans hnorm)).1
        change -(1 / 4 : ℝ) ≤ u.1 0 - 1 at hl; linarith
      have ha : ‖a.1.1.1 - torusBaseE0‖ ^ 2 + ‖a.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := a.2
      have hθ := h a.1.1 (by nlinarith)
      have hφ := h a.1.2 (by nlinarith)
      let u : Euc2 := WithLp.toLp 2 ![4 * chordInv a.1.1.1, 4 * chordInv a.1.2.1]
      have hu : ‖u‖ = 1 := by
        have hsq := euc2_norm_sq_expand u
        change ‖u‖ ^ 2 = (4 * chordInv a.1.1.1) ^ 2 + (4 * chordInv a.1.2.1) ^ 2 at hsq
        have haθ := a4_chordInv_sq (mem_sphere_zero_iff_norm.mp a.1.1.2) hθ
        have haφ := a4_chordInv_sq (mem_sphere_zero_iff_norm.mp a.1.2.2) hφ
        nlinarith only [norm_nonneg u, hsq, haθ, haφ, ha]
      refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
      · change chordS1 ((1 / 4 : ℝ) * (4 * chordInv a.1.1.1)) = _
        rw [show (1 / 4 : ℝ) * (4 * chordInv a.1.1.1) = chordInv a.1.1.1 by ring]
        exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp a.1.1.2) hθ
      · change chordS1 ((1 / 4 : ℝ) * (4 * chordInv a.1.2.1)) = _
        rw [show (1 / 4 : ℝ) * (4 * chordInv a.1.2.1) = chordInv a.1.2.1 by ring]
        exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp a.1.2.2) hφ
  exact (isHomeomorph_iff_continuous_bijective.mpr
    ⟨((hcont 0).prodMk (hcont 1)).subtype_mk _, hbij⟩).homeomorph

private def a4RawBoundary : FramedDiskBoundary Euc4 ∅ := by
  have hdom (p : attachingRegion) : handleToEuc4 p.1 ∈ a4RawBaseDom :=
    ⟨by simpa [handleToEuc4, euc4FstCLM, mem_sphere_zero_iff_norm.mp p.2] using
      (show (1 / 32 : ℝ) < 1 by norm_num),
     by change ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ < 3 / 2
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        linarith [mem_closedBall_zero_iff.mp p.1.2.2]⟩
  refine ⟨fun p => a4RawBaseMap (handleToEuc4 p.1), ?_, disjoint_empty _⟩
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact :
      IsCompact {p : StandardHandle | (p.1 : Euc2) ∈ Metric.sphere 0 1})
  have hcont : Continuous (fun p : attachingRegion => a4RawBaseMap (handleToEuc4 p.1)) :=
    a4RawBaseMap_smooth.continuousOn.comp_continuous
      (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) hdom
  exact (hcont.isClosedEmbedding fun p q heq =>
    Subtype.ext (isEmbedding_handleToEuc4.injective (a4RawBaseMap_injOn (hdom p) (hdom q) heq))).isEmbedding

private lemma a4RawBaseDom_of_ge (p : StandardHandle) (hp : 1 / 16 ≤ ‖(p.1 : Euc2)‖) :
    handleToEuc4 p ∈ a4RawBaseDom :=
  ⟨by change (1 / 32 : ℝ) < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
   by change ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 3 / 2
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩

private lemma a4RawBaseMap_in_torus_iff (p : StandardHandle) (hp : 1 / 16 ≤ ‖(p.1 : Euc2)‖) :
    a4RawBaseMap (handleToEuc4 p) ∈ modelPuncturedTorus4D ↔ ‖(p.1 : Euc2)‖ = 1 / 16 := by
  let q := euc4FstCLM (a4RawInvertBase (handleToEuc4 p))
  have hq : ‖q‖ < 1 := (a4RawInvertBase_maps (a4RawBaseDom_of_ge p hp)).1
  have hq_norm : ‖q‖ = (1 / 64 : ℝ) / ‖(p.1 : Euc2)‖ := by
    rw [norm_a4RawInvertBase_first]; simp [euc4FstCLM, handleToEuc4]
  have hq0 : |q 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans (by linarith)
  have hq1 : |q 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans (by linarith)
  let c : BoundaryS1 × BoundaryS1 :=
    (⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
     ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩)
  have hval : a4RawBaseMap (handleToEuc4 p) = torusThickMap c.1.1 c.2.1 p.2.1 := by
    simp [a4RawBaseMap, q, c, torusChordMap, a4RawInvertBase, euc4FstCLM, euc4SndCLM, handleToEuc4]
  have hcdist : ‖c.1.1 - torusBaseE0‖ ^ 2 + ‖c.2.1 - torusBaseE0‖ ^ 2 = ‖q‖ ^ 2 := by
    change ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 = _
    rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1, euc2_norm_sq_expand]
  rw [hval]
  constructor
  · rintro ⟨x, hx, heq⟩
    have hx_eq : x = (c, p.2) := torusThickMap_injOn heq
    subst hx_eq
    have hge : (1 / 16 : ℝ) ≤ ‖c.1.1 - torusBaseE0‖ ^ 2 + ‖c.2.1 - torusBaseE0‖ ^ 2 := hx.1
    rw [hcdist] at hge
    have hq4 : (1 / 4 : ℝ) ≤ ‖q‖ := by nlinarith [norm_nonneg q]
    rw [hq_norm, le_div_iff₀ (by linarith)] at hq4; linarith
  · intro heq
    have hq4 : ‖q‖ = 1 / 4 := by rw [hq_norm, heq]; norm_num
    refine ⟨(c, p.2), ⟨?_, mem_univ _⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖c.1.1 - torusBaseE0‖ ^ 2 + ‖c.2.1 - torusBaseE0‖ ^ 2
    rw [hcdist, hq4]; norm_num

private lemma a4Raw_seam_open (p : StandardHandle)
    (hp : ‖(p.1 : Euc2)‖ = 1 / 16) (hv : (p.2 : Euc2) ∈ OpenD2) :
    ∃ W : Set Euc4, IsOpen W ∧ a4RawBaseMap (handleToEuc4 p) ∈ W ∧
      W ⊆ a4RawBaseMap '' (handleToEuc4 '' (handleInterior ∩ {q | 1 / 16 < ‖(q.1 : Euc2)‖})) ∪
        modelPuncturedTorus4DInt ∪
        a4RawBaseMap '' (handleToEuc4 '' ({q | ‖(q.1 : Euc2)‖ = 1 / 16} ∩ {q | (q.2 : Euc2) ∈ OpenD2})) := by
  let V : Set Euc4 := {x | (1 / 64 : ℝ) < ‖euc4FstCLM x‖ ∧ ‖euc4FstCLM x‖ < 1 / 2 ∧ ‖euc4SndCLM x‖ < 1}
  have hV : IsOpen V := (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  refine ⟨torusChordMap '' V, ?_, ?_, ?_⟩
  · exact isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_a4ChordDom a4ChordMap_smooth.contMDiffOn
      (fun z hz => by simpa [chartAt_self_eq] using a4ChordMap_bijective_fderiv z hz)
      hV (fun z hz => ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
  · refine ⟨a4RawInvertBase (handleToEuc4 p), ?_, rfl⟩
    have h : ‖euc4FstCLM (a4RawInvertBase (handleToEuc4 p))‖ = 1 / 4 := by
      rw [norm_a4RawInvertBase_first]; simp [euc4FstCLM, handleToEuc4, hp]; norm_num
    exact ⟨by linarith, by linarith, by simpa [a4RawInvertBase, euc4SndCLM, handleToEuc4] using mem_ball_zero_iff.mp hv⟩
  · rintro _ ⟨x, hx, rfl⟩
    let v : ClosedD2 := ⟨euc4SndCLM x, mem_closedBall_zero_iff.mpr hx.2.2.le⟩
    by_cases hout : 1 / 4 < ‖euc4FstCLM x‖
    · refine Or.inl (Or.inr ?_)
      have hq0 : |euc4FstCLM x 0| ≤ 2 :=
        (abs_euc2_apply_le (euc4FstCLM x) 0).trans (by linarith [hx.2.1])
      have hq1 : |euc4FstCLM x 1| ≤ 2 :=
        (abs_euc2_apply_le (euc4FstCLM x) 1).trans (by linarith [hx.2.1])
      let c : BoundaryS1 × BoundaryS1 :=
        (⟨chordS1 (euc4FstCLM x 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
         ⟨chordS1 (euc4FstCLM x 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩)
      refine ⟨(c, v), ⟨?_, mem_ball_zero_iff.mpr hx.2.2⟩, rfl⟩
      change (1 / 16 : ℝ) < ‖chordS1 (euc4FstCLM x 0) - torusBaseE0‖ ^ 2 +
        ‖chordS1 (euc4FstCLM x 1) - torusBaseE0‖ ^ 2
      rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1, ← euc2_norm_sq_expand]
      nlinarith [norm_nonneg (euc4FstCLM x)]
    have hnorm : ‖euc4FstCLM (a4RawInvertBase x)‖ < 1 := by
      rw [norm_a4RawInvertBase_first, div_lt_one (by linarith [hx.1])]; exact hx.1
    have hge : 1 / 16 ≤ ‖euc4FstCLM (a4RawInvertBase x)‖ := by
      rw [norm_a4RawInvertBase_first, le_div_iff₀ (by linarith [hx.1])]; linarith
    let q : StandardHandle := (⟨euc4FstCLM (a4RawInvertBase x), mem_closedBall_zero_iff.mpr hnorm.le⟩, v)
    have hqeq : handleToEuc4 q = a4RawInvertBase x := by
      simp [q, v, a4RawInvertBase, euc4FstCLM, euc4SndCLM, handleToEuc4]
    have heq : a4RawBaseMap (handleToEuc4 q) = torusChordMap x := by
      rw [hqeq, a4RawBaseMap, Function.comp_apply, a4RawInvertBase_involutive]
    rcases lt_or_eq_of_le hge with hlt | he
    · exact Or.inl (Or.inl ⟨_, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hnorm, mem_ball_zero_iff.mpr hx.2.2⟩, hlt⟩, rfl⟩, heq⟩)
    · exact Or.inr ⟨_, ⟨q, ⟨he.symm, mem_ball_zero_iff.mpr hx.2.2⟩, rfl⟩, heq⟩

private lemma a4_torusBasis_props :
    IsEmbedding torusBasisAMap ∧ IsEmbedding torusBasisBMap ∧
    Disjoint (Set.range torusBasisAMap) (Set.range torusBasisBMap) ∧
    (∀ p : attachingRegion, torusBasisAMap p ∈ modelPuncturedTorus4D ∧
      torusBasisAMap p ∉ modelPuncturedTorus4DInt ∧
      (euc4ToEuc2Prod (torusBasisAMap p)).2 0 < 0) ∧
    (∀ p : attachingRegion, torusBasisBMap p ∈ modelPuncturedTorus4D ∧
      torusBasisBMap p ∉ modelPuncturedTorus4DInt ∧
      (euc4ToEuc2Prod (torusBasisBMap p)).1 0 < 0) := by
  obtain ⟨_, S_ref, hGen, hTor, _⟩ := exists_genusOne_modelStage_ball_two
  let j0 : Fin S_ref.toThickened.genus := (0 : Fin 1).cast hGen.symm
  have hAeq : (S_ref.toThickened.basisA j0).map = torusBasisAMap := funext fun p => by
    rw [S_ref.basisA_eq j0 p, hTor]; rfl
  have hBeq : (S_ref.toThickened.basisB j0).map = torusBasisBMap := funext fun p => by
    rw [S_ref.basisB_eq j0 p, hTor]; rfl
  have hIntSub : modelPuncturedTorus4DInt ⊆ S_ref.toThickened.intSet := by
    rw [S_ref.intSet_eq]
    intro z hz; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j0, by rwa [hTor, Set.image_id]⟩))
  have hcos_pos : ∀ w : ℝ, |w| ≤ 1 → 0 < Real.cos (w / 8) := fun w hw => by
    apply Real.cos_pos_of_mem_Ioo
    have h1 := abs_le.mp hw; have hpi := Real.two_le_pi; exact ⟨by linarith, by linarith⟩
  refine ⟨hAeq ▸ (S_ref.toThickened.basisA j0).isEmbedding,
    hBeq ▸ (S_ref.toThickened.basisB j0).isEmbedding, ?_, fun p => ?_, fun p => ?_⟩
  · have hDisj := S_ref.toThickened.basis_pairwiseDisjoint (Sum.inl_ne_inr (a := j0) (b := j0))
    simpa only [Sum.elim_inl, Sum.elim_inr, hAeq, hBeq] using hDisj
  · have hB := S_ref.basisA_subset_bdry j0 ⟨p, by rw [hAeq]⟩
    rw [hTor, Set.image_id] at hB
    have hv0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * p.1.2.1 0) := by
      have h := hcos_pos (p.1.2.1 0) hv0; rwa [show p.1.2.1 0 / 8 = (1 / 8 : ℝ) * p.1.2.1 0 by ring] at h
    have hsin : -1 ≤ Real.sin ((1 / 8 : ℝ) * p.1.2.1 1) := (abs_le.mp (Real.abs_sin_le_one _)).1
    have hneg : (euc4ToEuc2Prod (torusBasisAMap p)).2 0 < 0 := by
      simp only [torusBasisAMap, torusThickMap, rotAngle2D, torusAntiE0, torusBaseE0,
        euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, sub_zero, add_zero, mul_neg_one, mul_one]; nlinarith
    exact ⟨hB.1, fun h => hB.2 (hIntSub h), hneg⟩
  · have hB := S_ref.basisB_subset_bdry j0 ⟨p, by rw [hBeq]⟩
    rw [hTor, Set.image_id] at hB
    have hv0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * p.1.2.1 0) := by
      have h := hcos_pos (p.1.2.1 0) hv0; rwa [show p.1.2.1 0 / 8 = (1 / 8 : ℝ) * p.1.2.1 0 by ring] at h
    have hcos1 : Real.cos ((1 / 8 : ℝ) * p.1.2.1 1) ≤ 1 := (abs_le.mp (Real.abs_cos_le_one _)).2
    have hneg : (euc4ToEuc2Prod (torusBasisBMap p)).1 0 < 0 := by
      simp only [torusBasisBMap, torusThickMap, rotAngle2D, torusAntiE0,
        euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, sub_zero, add_zero, mul_neg_one]; nlinarith
    exact ⟨hB.1, fun h => hB.2 (hIntSub h), hneg⟩

private lemma a4_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hcl : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
       (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
    unfold torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  exact (hcl.isCompact.prod isCompact_univ).image hcont

private lemma a4_isCompact_modelPuncturedTorusCore : IsCompact modelPuncturedTorusCore := by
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

private lemma a4_isOpen_modelPuncturedTorus4DInt : IsOpen modelPuncturedTorus4DInt := by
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

private lemma a4_isSmooth2DTrace_modelPuncturedTorusCore : IsSmooth2DTrace modelPuncturedTorusCore := by
  let paramT : Euc2 → Euc4 := fun t =>
    torusThickMap (rotAngle2D (t 0) torusBaseE0) (rotAngle2D (t 1) torusBaseE0) 0
  have hrot : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact Real.contDiff_cos; exact Real.contDiff_sin
  have hparamT_cd : ContDiff ℝ ∞ paramT := by
    unfold paramT torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
    exact contDiff_euc2ProdToEuc4.comp
      ((hrot.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).prodMk
       (hrot.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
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

private lemma a4RawBaseMap_posPos {z : Euc4} (hz : z ∈ a4RawBaseDom) :
    0 < (euc4ToEuc2Prod (a4RawBaseMap z)).1 0 ∧ 0 < (euc4ToEuc2Prod (a4RawBaseMap z)).2 0 := by
  have h1 : ‖euc4FstCLM (a4RawInvertBase z)‖ < 1 / 2 := by
    rw [norm_a4RawInvertBase_first, div_lt_iff₀ (by linarith [hz.1])]; linarith [hz.1]
  have h2 : ‖euc4SndCLM (a4RawInvertBase z)‖ < 3 / 2 := by
    simpa [a4RawInvertBase, euc4SndCLM] using hz.2
  have hqi (i : Fin 2) : |(euc4ToEuc2Prod (a4RawInvertBase z)).1 i| < 1 / 2 :=
    (abs_euc2_apply_le (euc4ToEuc2Prod (a4RawInvertBase z)).1 i).trans_lt h1
  have hvi (i : Fin 2) : |(euc4ToEuc2Prod (a4RawInvertBase z)).2 i| < 3 / 2 :=
    (abs_euc2_apply_le (euc4ToEuc2Prod (a4RawInvertBase z)).2 i).trans_lt h2
  have hsq (i : Fin 2) : ((euc4ToEuc2Prod (a4RawInvertBase z)).1 i) ^ 2 < 1 / 4 := by
    rw [← sq_abs]; nlinarith [hqi i, abs_nonneg ((euc4ToEuc2Prod (a4RawInvertBase z)).1 i)]
  change 0 < (euc4ToEuc2Prod (torusChordMap (a4RawInvertBase z))).1 0 ∧
    0 < (euc4ToEuc2Prod (torusChordMap (a4RawInvertBase z))).2 0
  simp only [torusChordMap, torusThickMap, chordS1, euc4ToEuc2Prod_euc2ProdToEuc4,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  exact ⟨mul_pos (by linarith [(abs_lt.mp (hvi 0)).1]) (by linarith [hsq 0]),
    mul_pos (by linarith [(abs_lt.mp (hvi 1)).1]) (by linarith [hsq 1])⟩

private lemma a4RawBase_subset_dom :
    handleToEuc4 '' puncturedDiscBase 1 (by omega) ⊆ a4RawBaseDom := by
  rintro _ ⟨p, hp, rfl⟩; exact a4RawBaseDom_of_ge p ((a4_puncturedDiscBase_one_iff p).mp hp)

private def a4RawBasisA : FramedDiskBoundary Euc4 ∅ where
  map := torusBasisAMap
  isEmbedding := a4_torusBasis_props.1
  disjoint_obstacle := disjoint_empty _

private def a4RawBasisB : FramedDiskBoundary Euc4 ∅ where
  map := torusBasisBMap
  isEmbedding := a4_torusBasis_props.2.1
  disjoint_obstacle := disjoint_empty _

private def a4RawThickened : ThickenedSurface4D a4RawBoundary where
  genus := 1
  thickening :=
    a4RawBaseMap '' (handleToEuc4 '' puncturedDiscBase 1 (by omega)) ∪
      ⋃ _ : Fin 1, id '' modelPuncturedTorus4D
  isCompact_thickening :=
    (((isCompact_puncturedDiscBase 1 (by omega)).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (a4RawBaseMap_smooth.continuousOn.mono a4RawBase_subset_dom)).union
      (isCompact_iUnion fun _ => by rw [Set.image_id]; exact a4_isCompact_modelPuncturedTorus4D)
  disjoint_K := disjoint_empty _
  bdry_subset := by
    rintro _ ⟨p, rfl⟩
    exact Or.inl ⟨handleToEuc4 p.1, ⟨p.1, (a4_puncturedDiscBase_one_iff p.1).mpr
      (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩, rfl⟩
  intSet :=
    a4RawBaseMap '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin 1, punctureRadius 1 < ‖(p.1 : Euc2) - punctureCenter 1 j‖})) ∪
    (⋃ _ : Fin 1, id '' modelPuncturedTorus4DInt) ∪
    (⋃ j : Fin 1, a4RawBaseMap '' (handleToEuc4 ''
      (punctureSeam 1 j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
  isOpen_intSet := by
    have hopen_baseInt : IsOpen (a4RawBaseMap '' (handleToEuc4 '' (handleInterior ∩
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
            by simpa [handleToEuc4, euc4FstCLM, a4_punctureCenter_one_zero, a4_punctureRadius_one] using hpr 0⟩
        · rintro ⟨hz1, hz2, hz16⟩
          let p : StandardHandle := (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz1.le⟩,
            ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz2.le⟩)
          refine ⟨p, ⟨⟨mem_ball_zero_iff.mpr hz1, mem_ball_zero_iff.mpr hz2⟩, fun j => ?_⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z⟩
          have hj : j = 0 := Subsingleton.elim j 0; subst hj
          simpa [p, a4_punctureCenter_one_zero, a4_punctureRadius_one] using hz16
      rw [hW0_eq]
      exact isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_a4RawBaseDom
        a4RawBaseMap_smooth.contMDiffOn
        (fun z hz => by simpa [chartAt_self_eq] using a4RawBaseMap_bijective_fderiv z hz)
        hW0_open (fun z hz => ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩)
    rw [isOpen_iff_mem_nhds]
    rintro y ((hy | hy) | hy)
    · exact Filter.mem_of_superset (hopen_baseInt.mem_nhds hy) (subset_union_of_subset_left subset_union_left _)
    · rcases mem_iUnion.mp hy with ⟨j, hyj⟩
      rw [Set.image_id] at hyj
      exact Filter.mem_of_superset (a4_isOpen_modelPuncturedTorus4DInt.mem_nhds hyj)
        (subset_union_of_subset_left (subset_union_of_subset_right
          (by rw [Set.iUnion_const, Set.image_id]) _) _)
    · rcases mem_iUnion.mp hy with ⟨j, _, ⟨p, ⟨hps, hpv⟩, rfl⟩, rfl⟩
      have hp16 : ‖(p.1 : Euc2)‖ = 1 / 16 := (a4_punctureSeam_one_iff j p).mp hps
      obtain ⟨W, hW_open, hMem, hW_sub⟩ := a4Raw_seam_open p hp16 hpv
      refine Filter.mem_of_superset (hW_open.mem_nhds hMem) (hW_sub.trans ?_)
      rintro z ((⟨_, ⟨q, ⟨hq_int, hq16⟩, rfl⟩, rfl⟩ | hzT) | ⟨_, ⟨q, ⟨hq16, hqv⟩, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨handleToEuc4 q, ⟨q, ⟨hq_int, fun l => by
          have hl : l = 0 := Subsingleton.elim l 0; subst hl
          simpa [a4_punctureCenter_one_zero, a4_punctureRadius_one] using hq16⟩, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨0, by rwa [Set.image_id]⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨0, ⟨handleToEuc4 q, ⟨q, ⟨(a4_punctureSeam_one_iff 0 q).mpr hq16, hqv⟩, rfl⟩, rfl⟩⟩)
  intSet_subset := by
    rintro y ((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hy) | hy)
    · exact Or.inl ⟨handleToEuc4 p, ⟨p, fun j => (hp.2 j).le, rfl⟩, rfl⟩
    · rcases mem_iUnion.mp hy with ⟨j, z, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, _, ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩, rfl⟩)
    · rcases mem_iUnion.mp hy with ⟨j, _, ⟨p, ⟨hps, -⟩, rfl⟩, rfl⟩
      exact Or.inl ⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase (by omega) j hps, rfl⟩, rfl⟩
  coreSurface :=
    a4RawBaseMap '' (handleToEuc4 '' (puncturedDiscBase 1 (by omega) ∩
      {p : StandardHandle | (p.2 : Euc2) = 0})) ∪
    ⋃ _ : Fin 1, id '' modelPuncturedTorusCore
  isCompact_coreSurface := by
    have hcpt_b : IsCompact (handleToEuc4 '' (puncturedDiscBase 1 (by omega) ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) :=
      ((isCompact_puncturedDiscBase 1 (by omega)).inter_right
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
        isEmbedding_handleToEuc4.continuous
    exact (hcpt_b.image_of_continuousOn (a4RawBaseMap_smooth.continuousOn.mono
        ((image_mono inter_subset_left).trans a4RawBase_subset_dom))).union
      (isCompact_iUnion fun _ => by rw [Set.image_id]; exact a4_isCompact_modelPuncturedTorusCore)
  coreSurface_subset :=
    union_subset (subset_union_of_subset_left (image_mono (image_mono inter_subset_left)) _)
      (subset_union_of_subset_right (iUnion_mono fun _ => image_mono (by
        rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩)) _)
  isSmooth2DTrace_core := by
    have hbase_trace : IsSmooth2DTrace (a4RawBaseMap '' (handleToEuc4 ''
        (puncturedDiscBase 1 (by omega) ∩ {q : StandardHandle | (q.2 : Euc2) = 0}))) := by
      let emb0 : Euc2 → Euc4 := fun x => euc2ProdToEuc4 (x, 0)
      have hemb0_cd : ContDiff ℝ ∞ emb0 := contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
      let Ab : Set Euc2 := {x : Euc2 | ‖x‖ ≤ 1 ∧ (1 / 16 : ℝ) ≤ ‖x‖}
      have hAb_eq : a4RawBaseMap '' (handleToEuc4 '' (puncturedDiscBase 1 (by omega) ∩
          {q : StandardHandle | (q.2 : Euc2) = 0})) = (a4RawBaseMap ∘ emb0) '' Ab := by
        ext y; constructor
        · rintro ⟨_, ⟨q, ⟨hqp, hqv⟩, rfl⟩, rfl⟩
          refine ⟨q.1.1, ⟨mem_closedBall_zero_iff.mp q.1.2, (a4_puncturedDiscBase_one_iff q).mp hqp⟩, ?_⟩
          change a4RawBaseMap (euc2ProdToEuc4 (q.1.1, 0)) = a4RawBaseMap (handleToEuc4 q)
          unfold handleToEuc4; rw [show (q.2 : Euc2) = 0 from hqv]
        · rintro ⟨x, ⟨hx1, hxp⟩, rfl⟩
          let q : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          exact ⟨handleToEuc4 q, ⟨q, ⟨(a4_puncturedDiscBase_one_iff q).mpr hxp, rfl⟩, rfl⟩, rfl⟩
      have hAb_sub : Ab ⊆ emb0 ⁻¹' a4RawBaseDom := fun x hx =>
        a4RawBase_subset_dom ⟨(⟨x, mem_closedBall_zero_iff.mpr hx.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          (a4_puncturedDiscBase_one_iff _).mpr hx.2, rfl⟩
      rw [hAb_eq]
      exact isSmooth2DTrace_of_contMDiffOn_euc2 (isOpen_a4RawBaseDom.preimage hemb0_cd.continuous) hAb_sub
        (a4RawBaseMap_smooth.contMDiffOn.comp hemb0_cd.contMDiff.contMDiffOn fun _ hz => hz)
    have htor_trace : IsSmooth2DTrace (⋃ _ : Fin 1, id '' modelPuncturedTorusCore) := by
      rw [Set.iUnion_const, Set.image_id]; exact a4_isSmooth2DTrace_modelPuncturedTorusCore
    exact hbase_trace.union htor_trace
  core_bdry_subset := by
    rintro _ ⟨z, -, rfl⟩
    let p : StandardHandle := (boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact Or.inl ⟨handleToEuc4 p, ⟨p, ⟨(a4_puncturedDiscBase_one_iff p).mpr
      (by change (1 / 16 : ℝ) ≤ ‖(z : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp z.2]; norm_num), rfl⟩, rfl⟩, rfl⟩
  basisA := fun _ => a4RawBasisA
  basisB := fun _ => a4RawBasisB
  basisA_subset := fun j => by
    rintro _ ⟨p, rfl⟩; exact Or.inr (mem_iUnion.mpr ⟨j, ⟨torusBasisAMap p, (a4_torusBasis_props.2.2.2.1 p).1, rfl⟩⟩)
  basisB_subset := fun j => by
    rintro _ ⟨p, rfl⟩; exact Or.inr (mem_iUnion.mpr ⟨j, ⟨torusBasisBMap p, (a4_torusBasis_props.2.2.2.2 p).1, rfl⟩⟩)
  basis_pairwiseDisjoint := by
    intro x y hxy
    rcases x with i | i <;> rcases y with j | j
    · exact (hxy (congrArg Sum.inl (Subsingleton.elim i j))).elim
    · exact a4_torusBasis_props.2.2.1
    · exact a4_torusBasis_props.2.2.1.symm
    · exact (hxy (congrArg Sum.inr (Subsingleton.elim i j))).elim

private def a4RawStage : SmoothModelSurfaceStage4D a4RawBoundary where
  toThickened := a4RawThickened
  genus_pos := le_rfl
  baseMap := a4RawBaseMap
  baseOpenDom := a4RawBaseDom
  isOpen_baseOpenDom := isOpen_a4RawBaseDom
  contMDiffOn_baseMap := a4RawBaseMap_smooth.contMDiffOn
  bij_fderiv_baseMap := fun z hz => by simpa [chartAt_self_eq] using a4RawBaseMap_bijective_fderiv z hz
  base_subset_dom := a4RawBase_subset_dom
  injOn_base := a4RawBaseMap_injOn.mono a4RawBase_subset_dom
  agrees_b := fun _ => rfl
  torusMap := fun _ => id
  torusOpenDom := fun _ => Set.univ
  isOpen_torusOpenDom := fun _ => isOpen_univ
  contMDiffOn_torusMap := fun _ => contMDiffOn_id
  bij_fderiv_torusMap := fun _ z _ => by simpa [chartAt_self_eq, fderiv_fun_id] using Function.bijective_id
  torus_subset_dom := fun _ => subset_univ _
  injOn_torus := fun _ => injOn_id _
  torus_pw_disjoint := fun i j h => by
    have hi : i.val < 1 := i.isLt
    have hj : j.val < 1 := j.isLt
    exact (h (Fin.ext (by omega))).elim
  seamParam := fun _ => a4RawSeamHomeomorph
  seam_glue := fun j p => by
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have hlt : j.val < 1 := j.isLt; change j.val = 0; omega)
    subst hj
    have hS (a : BoundaryS1) : a4RawSeamHomeomorph a = a4RawSeam a := rfl
    rw [hS]
    change a4RawBaseMap (euc2ProdToEuc4 (punctureCenter 1 0 + punctureRadius 1 • p.1.1.1, p.1.2.1)) =
      torusThickMap (chordS1 ((1 / 4 : ℝ) * p.1.1.1 0)) (chordS1 ((1 / 4 : ℝ) * p.1.1.1 1)) p.1.2.1
    rw [a4_punctureCenter_one_zero, a4_punctureRadius_one, zero_add]
    have hn : ‖(1 / 16 : ℝ) • p.1.1.1‖ = 1 / 16 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp p.2, mul_one]
    have hInv : EuclideanGeometry.inversion (0 : Euc2) (1 / 8) ((1 / 16 : ℝ) • p.1.1.1) = (1 / 4 : ℝ) • p.1.1.1 := by
      rw [EuclideanGeometry.inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right, hn, smul_smul]
      congr 1; norm_num
    let z := euc2ProdToEuc4 ((1 / 16 : ℝ) • p.1.1.1, p.1.2.1)
    change torusChordMap (euc2ProdToEuc4
      (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = _
    dsimp only [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hInv]
    simp only [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
  base_inter_torus := fun j => by
    rw [Set.image_id]; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ht⟩
      exact ⟨_, ⟨p, (a4_punctureSeam_one_iff j p).mpr ((a4RawBaseMap_in_torus_iff p ((a4_puncturedDiscBase_one_iff p).mp hp)).mp ht), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have h16 := (a4_punctureSeam_one_iff j p).mp hp
      exact ⟨⟨_, ⟨p, (a4_puncturedDiscBase_one_iff p).mpr h16.ge, rfl⟩, rfl⟩, (a4RawBaseMap_in_torus_iff p h16.ge).mpr h16⟩
  thickening_eq := rfl
  intSet_eq := rfl
  coreSurface_eq := rfl
  basisA_subset_bdry := fun _ => by
    rintro _ ⟨p, rfl⟩
    obtain ⟨hmem, hnint, hneg⟩ := a4_torusBasis_props.2.2.2.1 p
    refine ⟨⟨torusBasisAMap p, hmem, rfl⟩, ?_⟩
    rintro ((⟨_, ⟨q, hq, rfl⟩, hEq⟩ | hU) | hU)
    · have hPos := a4RawBaseMap_posPos (a4RawBase_subset_dom ⟨q, fun j => (hq.2 j).le, rfl⟩)
      have hEq' : a4RawBaseMap (handleToEuc4 q) = torusBasisAMap p := hEq
      rw [hEq'] at hPos; linarith [hPos.2]
    · rcases mem_iUnion.mp hU with ⟨_, _, ht, hEqT⟩
      have hEqT' : _ = torusBasisAMap p := hEqT; exact hnint (hEqT' ▸ ht)
    · rcases mem_iUnion.mp hU with ⟨j, _, ⟨q, ⟨hqs, -⟩, rfl⟩, hEq⟩
      have hPos := a4RawBaseMap_posPos (a4RawBase_subset_dom ⟨q, punctureSeam_subset_puncturedDiscBase (by omega) j hqs, rfl⟩)
      have hEq' : a4RawBaseMap (handleToEuc4 q) = torusBasisAMap p := hEq
      rw [hEq'] at hPos; linarith [hPos.2]
  basisB_subset_bdry := fun _ => by
    rintro _ ⟨p, rfl⟩
    obtain ⟨hmem, hnint, hneg⟩ := a4_torusBasis_props.2.2.2.2 p
    refine ⟨⟨torusBasisBMap p, hmem, rfl⟩, ?_⟩
    rintro ((⟨_, ⟨q, hq, rfl⟩, hEq⟩ | hU) | hU)
    · have hPos := a4RawBaseMap_posPos (a4RawBase_subset_dom ⟨q, fun j => (hq.2 j).le, rfl⟩)
      have hEq' : a4RawBaseMap (handleToEuc4 q) = torusBasisBMap p := hEq
      rw [hEq'] at hPos; linarith [hPos.1]
    · rcases mem_iUnion.mp hU with ⟨_, _, ht, hEqT⟩
      have hEqT' : _ = torusBasisBMap p := hEqT; exact hnint (hEqT' ▸ ht)
    · rcases mem_iUnion.mp hU with ⟨j, _, ⟨q, ⟨hqs, -⟩, rfl⟩, hEq⟩
      have hPos := a4RawBaseMap_posPos (a4RawBase_subset_dom ⟨q, punctureSeam_subset_puncturedDiscBase (by omega) j hqs, rfl⟩)
      have hEq' : a4RawBaseMap (handleToEuc4 q) = torusBasisBMap p := hEq
      rw [hEq'] at hPos; linarith [hPos.1]
  basisA_eq := fun _ _ => rfl
  basisB_eq := fun _ _ => rfl

private lemma a4RawStage_thickening_subset_a4Dom :
    a4RawStage.toThickened.thickening ⊆ a4TorusAnnulusDom := by
  rintro z (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hU)
  · have hq : ‖euc4FstCLM (a4RawInvertBase (handleToEuc4 p))‖ < 1 :=
      (a4RawInvertBase_maps (a4RawBaseDom_of_ge p ((a4_puncturedDiscBase_one_iff p).mp hp))).1
    have hv := mem_closedBall_zero_iff.mp p.2.2
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hv)
    have hq0 : |euc4FstCLM (a4RawInvertBase (handleToEuc4 p)) 0| ≤ 2 :=
      (abs_euc2_apply_le (euc4FstCLM (a4RawInvertBase (handleToEuc4 p))) 0).trans (by linarith)
    have hq1 : |euc4FstCLM (a4RawInvertBase (handleToEuc4 p)) 1| ≤ 2 :=
      (abs_euc2_apply_le (euc4FstCLM (a4RawInvertBase (handleToEuc4 p))) 1).trans (by linarith)
    have hn1 : ‖euc4FstCLM (a4RawBaseMap (handleToEuc4 p))‖ = 1 + (1 / 4 : ℝ) * (p.2 : Euc 2) 0 := by
      change ‖(euc4ToEuc2Prod (torusChordMap (a4RawInvertBase (handleToEuc4 p)))).1‖ = _
      unfold torusChordMap torusThickMap
      simp only [a4RawInvertBase, handleToEuc4, euc4SndCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hv0.1]), norm_chordS1 (by simpa [a4RawInvertBase, handleToEuc4, euc4FstCLM] using hq0), mul_one]
    have hn2 : ‖euc4SndCLM (a4RawBaseMap (handleToEuc4 p))‖ = 1 + (1 / 4 : ℝ) * (p.2 : Euc 2) 1 := by
      change ‖(euc4ToEuc2Prod (torusChordMap (a4RawInvertBase (handleToEuc4 p)))).2‖ = _
      unfold torusChordMap torusThickMap
      simp only [a4RawInvertBase, handleToEuc4, euc4SndCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hv1.1]), norm_chordS1 (by simpa [a4RawInvertBase, handleToEuc4, euc4FstCLM] using hq1), mul_one]
    exact ⟨by linarith [hv0.1], by linarith [hv0.2], by linarith [hv1.1], by linarith [hv1.2]⟩
  · rcases mem_iUnion.mp hU with ⟨_, _, ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩, rfl⟩
    change torusThickMap θ.1 φ.1 v.1 ∈ a4TorusAnnulusDom
    have hv := mem_closedBall_zero_iff.mp v.2
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 1).trans hv)
    have hn1 : ‖euc4FstCLM (torusThickMap θ.1 φ.1 v.1)‖ = 1 + (1 / 4 : ℝ) * (v : Euc 2) 0 := by
      change ‖(euc4ToEuc2Prod (torusThickMap θ.1 φ.1 v.1)).1‖ = _
      unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (by linarith [hv0.1]), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    have hn2 : ‖euc4SndCLM (torusThickMap θ.1 φ.1 v.1)‖ = 1 + (1 / 4 : ℝ) * (v : Euc 2) 1 := by
      change ‖(euc4ToEuc2Prod (torusThickMap θ.1 φ.1 v.1)).2‖ = _
      unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (by linarith [hv1.1]), mem_sphere_zero_iff_norm.mp φ.2, mul_one]
    exact ⟨by linarith [hv0.1], by linarith [hv0.2], by linarith [hv1.1], by linarith [hv1.2]⟩

end RawGenusOneStage

section EuclideanModel

/-- Framed boundary of the Euclidean twisted Clifford model stage. -/
def a4ModelBoundary : FramedDiskBoundary Euc4 ∅ :=
  a4CliffordTwistChart.boundary a4RawBoundary
    (a4RawStage.toThickened.bdry_subset.trans a4RawStage_thickening_subset_a4Dom)
    (disjoint_empty _)

/-- Canonical Euclidean genus-1 smooth punctured Clifford torus model stage (`genus = 1`). -/
def a4ModelStage : SmoothModelSurfaceStage4D a4ModelBoundary :=
  a4CliffordTwistChart.stage a4RawStage
    a4RawStage_thickening_subset_a4Dom (disjoint_empty _) (fun _ => rfl)

@[simp] lemma a4ModelStage_genus : a4ModelStage.toThickened.genus = 1 := rfl

/-- The unique genus index `0 : Fin a4ModelStage.toThickened.genus`. -/
abbrev a4ModelIdx0 : Fin a4ModelStage.toThickened.genus := (0 : Fin 1).cast a4ModelStage_genus.symm

lemma a4ModelStage_thickening_subset_tubNhd :
    a4ModelStage.toThickened.thickening ⊆ DiffTop.cliffordTubularNhd 1 := by
  rintro _ ⟨z, hz, rfl⟩
  exact a4CliffordTwist_mem_tubNhd (a4RawStage_thickening_subset_a4Dom hz)

lemma a4ModelStage_thickening_subset_ball2 :
    a4ModelStage.toThickened.thickening ⊆ Metric.ball (0 : Euc4) 2 := by
  rintro _ ⟨z, hz, rfl⟩
  exact a4CliffordTwist_mem_ball2 (a4RawStage_thickening_subset_a4Dom hz)

lemma a4ModelStage_basisA_map (p : attachingRegion) :
    (a4ModelStage.toThickened.basisA a4ModelIdx0).map p = a4CliffordTwist (torusBasisAMap p) := rfl

lemma a4ModelStage_basisB_map (p : attachingRegion) :
    (a4ModelStage.toThickened.basisB a4ModelIdx0).map p = a4CliffordTwist (torusBasisBMap p) := rfl

/-- Smooth radial clamp on `Euc 2` equal to `id` on `ClosedD2` and bounded by `√2` everywhere. -/
private def a4PunctureClamp2D (u : Euc 2) : Euc 2 :=
  Real.smoothTransition (2 - ‖u‖ ^ 2) • u

private lemma contDiff_a4PunctureClamp2D : ContDiff ℝ ∞ a4PunctureClamp2D := by
  unfold a4PunctureClamp2D
  have hsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    have heq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
      funext u; rw [euc2_norm_sq_expand]
    rw [heq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2)
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub hsq)).smul contDiff_id

private lemma a4PunctureClamp2D_eq_self {u : Euc 2} (hu : ‖u‖ ≤ 1) :
    a4PunctureClamp2D u = u := by
  have hge : (1 : ℝ) ≤ 2 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  simp only [a4PunctureClamp2D, Real.smoothTransition.one_of_one_le hge, one_smul]

private lemma a4PunctureClamp2D_norm_lt (u : Euc 2) : ‖a4PunctureClamp2D u‖ < 2 := by
  by_cases h : ‖u‖ < 2
  · rw [a4PunctureClamp2D, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    have hle := Real.smoothTransition.le_one (2 - ‖u‖ ^ 2)
    nlinarith [norm_nonneg u]
  · push Not at h
    have hnp : 2 - ‖u‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg u]
    simp only [a4PunctureClamp2D, Real.smoothTransition.zero_of_nonpos hnp, zero_smul, norm_zero]
    norm_num

/-- Global `C^∞` extension map for the complementary Clifford torus puncture disc. -/
def a4ModelPunctureExt (z : Euc4) : Euc4 :=
  let q := (1 / 64 : ℝ) • a4PunctureClamp2D (euc4FstCLM z)
  let v := euc4SndCLM z
  euc2ProdToEuc4
    ((1 + (v 0 + v 1) / 64) • (-(chordS1 (q 0))),
     (1 + (v 0 - v 1) / 64) • (-(chordS1 (q 1))))

private lemma contDiff_a4ModelPunctureExt : ContDiff ℝ ∞ a4ModelPunctureExt := by
  have hq : ContDiff ℝ ∞ (fun z : Euc4 => (1 / 64 : ℝ) • a4PunctureClamp2D (euc4FstCLM z)) :=
    (contDiff_a4PunctureClamp2D.comp euc4FstCLM.contDiff).const_smul (1 / 64 : ℝ)
  have hchord (i : Fin 2) : ContDiff ℝ ∞
      (fun z : Euc4 => chordS1 (((1 / 64 : ℝ) • a4PunctureClamp2D (euc4FstCLM z)) i)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have hlt : |((1 / 64 : ℝ) • a4PunctureClamp2D (euc4FstCLM z)) i| < 2 := by
      have h1 := PiLp.norm_apply_le ((1 / 64 : ℝ) • a4PunctureClamp2D (euc4FstCLM z)) i
      rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
      linarith [a4PunctureClamp2D_norm_lt (euc4FstCLM z)]
    have hc1 : ContDiffAt ℝ ∞ chordS1 (((1 / 64 : ℝ) • a4PunctureClamp2D (euc4FstCLM z)) i) :=
      contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hlt))
    have hc2 : ContDiffAt ℝ ∞ (fun w : Euc4 => ((1 / 64 : ℝ) • a4PunctureClamp2D (euc4FstCLM w)) i) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hq).contDiffAt
    exact ContDiffAt.comp (g := chordS1)
      (f := fun w : Euc4 => ((1 / 64 : ℝ) • a4PunctureClamp2D (euc4FstCLM w)) i) z hc1 hc2
  have hv0 : ContDiff ℝ ∞ (fun z : Euc4 => euc4SndCLM z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hv1 : ContDiff ℝ ∞ (fun z : Euc4 => euc4SndCLM z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hr1 : ContDiff ℝ ∞ (fun z : Euc4 => 1 + (euc4SndCLM z 0 + euc4SndCLM z 1) / 64) :=
    contDiff_const.add ((hv0.add hv1).div_const 64)
  have hr2 : ContDiff ℝ ∞ (fun z : Euc4 => 1 + (euc4SndCLM z 0 - euc4SndCLM z 1) / 64) :=
    contDiff_const.add ((hv0.sub hv1).div_const 64)
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((hr1.smul (hchord 0).neg).prodMk (hr2.smul (hchord 1).neg))

lemma a4ModelPunctureExt_eq_twist (p : StandardHandle) :
    a4ModelPunctureExt (handleToEuc4 p) =
      a4CliffordTwist (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2)))) := by
  have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hv : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  have hq0 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 0| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hu
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hq1 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 1| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hu
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hv0 : |(p.2 : Euc 2) 0| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans_lt (by linarith)
  have hv1 : |(p.2 : Euc 2) 1| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans_lt (by linarith)
  unfold a4ModelPunctureExt torusChordMap
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, a4PunctureClamp2D_eq_self hu, PiLp.smul_apply,
    smul_eq_mul]
  rw [a4CliffordTwist_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1) hv0 hv1]

private lemma a4ModelPuncture_handle_injective :
    Function.Injective (fun p : StandardHandle => a4ModelPunctureExt (handleToEuc4 p)) := by
  intro p q hEq
  dsimp only at hEq
  rw [a4ModelPunctureExt_eq_twist, a4ModelPunctureExt_eq_twist] at hEq
  have hdom (x : StandardHandle) :
      torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (x.1 : Euc 2), (x.2 : Euc 2))) ∈
        a4TorusAnnulusDom := by
    have hx := mem_closedBall_zero_iff.mp x.1.2
    have hv := mem_closedBall_zero_iff.mp x.2.2
    have hq0 : |(1 / 64 : ℝ) * (x.1 : Euc 2) 0| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.1 : Euc 2) 0).trans hx
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hq1 : |(1 / 64 : ℝ) * (x.1 : Euc 2) 1| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.1 : Euc 2) 1).trans hx
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) 1).trans hv)
    have hn1 : ‖euc4FstCLM (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (x.1 : Euc 2), (x.2 : Euc 2))))‖ =
        1 + (1 / 4 : ℝ) * (x.2 : Euc 2) 0 := by
      change ‖(euc4ToEuc2Prod (torusChordMap _)).1‖ = _
      unfold torusChordMap torusThickMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hv0.1]), norm_chordS1 hq0, mul_one]
    have hn2 : ‖euc4SndCLM (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (x.1 : Euc 2), (x.2 : Euc 2))))‖ =
        1 + (1 / 4 : ℝ) * (x.2 : Euc 2) 1 := by
      change ‖(euc4ToEuc2Prod (torusChordMap _)).2‖ = _
      unfold torusChordMap torusThickMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hv1.1]), norm_chordS1 hq1, mul_one]
    exact ⟨by linarith [hv0.1], by linarith [hv0.2], by linarith [hv1.1], by linarith [hv1.2]⟩
  have hCh := a4CliffordTwist_injOn (hdom p) (hdom q) hEq
  have hnorm_eq (x : StandardHandle) :
      ‖(euc4ToEuc2Prod (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (x.1 : Euc 2), (x.2 : Euc 2))))).1‖ =
        1 + (1 / 4 : ℝ) * (x.2 : Euc 2) 0 ∧
      ‖(euc4ToEuc2Prod (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (x.1 : Euc 2), (x.2 : Euc 2))))).2‖ =
        1 + (1 / 4 : ℝ) * (x.2 : Euc 2) 1 := by
    have hx := mem_closedBall_zero_iff.mp x.1.2
    have hv := mem_closedBall_zero_iff.mp x.2.2
    have hq0 : |(1 / 64 : ℝ) * (x.1 : Euc 2) 0| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.1 : Euc 2) 0).trans hx
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hq1 : |(1 / 64 : ℝ) * (x.1 : Euc 2) 1| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.1 : Euc 2) 1).trans hx
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) 1).trans hv)
    unfold torusChordMap torusThickMap
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by rw [norm_smul, Real.norm_of_nonneg (by linarith [hv0.1]), norm_chordS1 hq0, mul_one],
      by rw [norm_smul, Real.norm_of_nonneg (by linarith [hv1.1]), norm_chordS1 hq1, mul_one]⟩
  have hv0_eq : (p.2 : Euc 2) 0 = (q.2 : Euc 2) 0 := by
    have h := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hCh
    rw [(hnorm_eq p).1, (hnorm_eq q).1] at h; linarith
  have hv1_eq : (p.2 : Euc 2) 1 = (q.2 : Euc 2) 1 := by
    have h := congrArg (fun z => ‖(euc4ToEuc2Prod z).2‖) hCh
    rw [(hnorm_eq p).2, (hnorm_eq q).2] at h; linarith
  have hv_eq : p.2 = q.2 := Subtype.ext (by ext i; fin_cases i <;> assumption)
  have hp0 : 0 < 1 + (1 / 4 : ℝ) * (p.2 : Euc 2) 0 := by
    have h := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans
      (mem_closedBall_zero_iff.mp p.2.2))
    linarith [h.1]
  have hp1 : 0 < 1 + (1 / 4 : ℝ) * (p.2 : Euc 2) 1 := by
    have h := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2))
    linarith [h.1]
  have hc0 : chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 0) = chordS1 ((1 / 64 : ℝ) * (q.1 : Euc 2) 0) := by
    have h := congrArg (fun z => (euc4ToEuc2Prod z).1) hCh
    unfold torusChordMap torusThickMap at h
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, ← hv0_eq] at h
    exact smul_right_injective Euc2 hp0.ne' h
  have hc1 : chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 1) = chordS1 ((1 / 64 : ℝ) * (q.1 : Euc 2) 1) := by
    have h := congrArg (fun z => (euc4ToEuc2Prod z).2) hCh
    unfold torusChordMap torusThickMap at h
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, ← hv1_eq] at h
    exact smul_right_injective Euc2 hp1.ne' h
  have hlt (x : ClosedD2) (i : Fin 2) : |(1 / 64 : ℝ) * (x : Euc 2) i| < 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 2) i).trans
      (mem_closedBall_zero_iff.mp x.2)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hu0 : (p.1 : Euc 2) 0 = (q.1 : Euc 2) 0 := by
    have h := congrArg chordInv hc0
    rw [chordInv_chordS1 (hlt p.1 0), chordInv_chordS1 (hlt q.1 0)] at h; linarith
  have hu1 : (p.1 : Euc 2) 1 = (q.1 : Euc 2) 1 := by
    have h := congrArg chordInv hc1
    rw [chordInv_chordS1 (hlt p.1 1), chordInv_chordS1 (hlt q.1 1)] at h; linarith
  exact Prod.ext (Subtype.ext (by ext i; fin_cases i <;> assumption)) hv_eq

/-- Complementary smooth framed puncture disc closing `a4ModelStage` into `DiffTop.CliffordTorus 1`. -/
def a4ModelPuncture : CInfFramedDisc a4ModelBoundary where
  framing := ⟨fun p => a4ModelPunctureExt (handleToEuc4 p),
    contDiff_a4ModelPunctureExt.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary := fun p => by
    change a4ModelPunctureExt (handleToEuc4 p.1) = a4CliffordTwist (a4RawBaseMap (handleToEuc4 p.1))
    rw [a4ModelPunctureExt_eq_twist]
    congr 1
    have hnorm : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hInv : EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (p.1.1 : Euc 2) =
        (1 / 64 : ℝ) • (p.1.1 : Euc 2) := by
      rw [EuclideanGeometry.inversion, dist_zero_right, hnorm]
      simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
      norm_num
    unfold a4RawBaseMap a4RawInvertBase
    simp only [Function.comp_apply, handleToEuc4, euc4FstCLM, euc4SndCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, hInv]
  disjoint_K := disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    a4ModelPuncture_handle_injective h⟩
  extMap := a4ModelPunctureExt
  contMDiff_extMap := contDiff_a4ModelPunctureExt.contMDiff
  extMap_eq := fun _ => rfl

lemma a4ModelPuncture_core_embedding : IsEmbedding a4ModelPuncture.core := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine (a4ModelPuncture.core.continuous.isClosedEmbedding fun x y hEq => ?_).isEmbedding
  exact congrArg Prod.fst (a4ModelPuncture_handle_injective hEq)

lemma a4ModelPuncture_core_apply (x : ClosedD2) :
    a4ModelPuncture.core x =
      euc2ProdToEuc4 (-(chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0)),
        -(chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1))) := by
  change a4ModelPunctureExt (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
  unfold a4ModelPunctureExt
  simp [handleToEuc4, euc4FstCLM, euc4SndCLM, a4PunctureClamp2D_eq_self (mem_closedBall_zero_iff.mp x.2)]

lemma a4ModelPuncture_core_subset_torus :
    Set.range a4ModelPuncture.core ⊆ DiffTop.CliffordTorus 1 := by
  rintro _ ⟨x, rfl⟩
  rw [a4ModelPuncture_core_apply]
  have hx := mem_closedBall_zero_iff.mp x.2
  have h0 : |(1 / 64 : ℝ) * (x : Euc 2) 0| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 2) 0).trans hx
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have h1 : |(1 / 64 : ℝ) * (x : Euc 2) 1| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 2) 1).trans hx
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hn0 := norm_chordS1 h0
  have hn1 := norm_chordS1 h1
  have hsq0 : (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) 0) ^ 2 +
      (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) 1) ^ 2 = 1 := by
    rw [← euc2_norm_sq_expand, hn0]; norm_num
  have hsq1 : (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) 0) ^ 2 +
      (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) 1) ^ 2 = 1 := by
    rw [← euc2_norm_sq_expand, hn1]; norm_num
  constructor
  · change (-(chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) 0)) ^ 2 +
        (-(chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) 1)) ^ 2 = 1 ^ 2
    linarith
  · change (-(chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) 0)) ^ 2 +
        (-(chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) 1)) ^ 2 = 1 ^ 2
    linarith

lemma a4ModelPuncture_framing_neg (p : StandardHandle) :
    (a4ModelPuncture.framing p) 0 < 0 ∧ (a4ModelPuncture.framing p) 2 < 0 := by
  change (a4ModelPunctureExt (handleToEuc4 p)) 0 < 0 ∧
    (a4ModelPunctureExt (handleToEuc4 p)) 2 < 0
  have hx := mem_closedBall_zero_iff.mp p.1.2
  have hv := mem_closedBall_zero_iff.mp p.2.2
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hv)
  have hq0 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 0| ≤ 1 / 64 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hx
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hq1 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 1| ≤ 1 / 64 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hx
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  unfold a4ModelPunctureExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, a4PunctureClamp2D_eq_self hx]
  have hsq0 : ((1 / 64 : ℝ) * (p.1 : Euc 2) 0) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [hq0, abs_nonneg ((1 / 64 : ℝ) * (p.1 : Euc 2) 0)]
  have hsq1 : ((1 / 64 : ℝ) * (p.1 : Euc 2) 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [hq1, abs_nonneg ((1 / 64 : ℝ) * (p.1 : Euc 2) 1)]
  constructor
  · change (1 + ((p.2 : Euc 2) 0 + (p.2 : Euc 2) 1) / 64) *
        -(1 - ((1 / 64 : ℝ) * (p.1 : Euc 2) 0) ^ 2 / 2) < 0
    nlinarith
  · change (1 + ((p.2 : Euc 2) 0 - (p.2 : Euc 2) 1) / 64) *
        -(1 - ((1 / 64 : ℝ) * (p.1 : Euc 2) 1) ^ 2 / 2) < 0
    nlinarith

private lemma a4ModelPuncture_raw_mem_dom (p : StandardHandle) :
    torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) ∈
      a4TorusAnnulusDom := by
  have hx := mem_closedBall_zero_iff.mp p.1.2
  have hv := mem_closedBall_zero_iff.mp p.2.2
  have hq0 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 0| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hx
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hq1 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 1| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hx
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hv)
  have hn1 : ‖euc4FstCLM (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))))‖ =
      1 + (1 / 4 : ℝ) * (p.2 : Euc 2) 0 := by
    change ‖(euc4ToEuc2Prod (torusChordMap _)).1‖ = _
    unfold torusChordMap torusThickMap
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hv0.1]), norm_chordS1 hq0, mul_one]
  have hn2 : ‖euc4SndCLM (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))))‖ =
      1 + (1 / 4 : ℝ) * (p.2 : Euc 2) 1 := by
    change ‖(euc4ToEuc2Prod (torusChordMap _)).2‖ = _
    unfold torusChordMap torusThickMap
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hv1.1]), norm_chordS1 hq1, mul_one]
  exact ⟨by linarith [hv0.1], by linarith [hv0.2], by linarith [hv1.1], by linarith [hv1.2]⟩

lemma a4ModelPuncture_framing_subset_tubNhd :
    Set.range a4ModelPuncture.framing ⊆ DiffTop.cliffordTubularNhd 1 := by
  rintro _ ⟨p, rfl⟩
  change a4ModelPunctureExt (handleToEuc4 p) ∈ _
  rw [a4ModelPunctureExt_eq_twist]
  exact a4CliffordTwist_mem_tubNhd (a4ModelPuncture_raw_mem_dom p)

lemma a4ModelPuncture_framing_subset_ball2 :
    Set.range a4ModelPuncture.framing ⊆ Metric.ball (0 : Euc4) 2 := by
  rintro _ ⟨p, rfl⟩
  change a4ModelPunctureExt (handleToEuc4 p) ∈ _
  rw [a4ModelPunctureExt_eq_twist]
  exact a4CliffordTwist_mem_ball2 (a4ModelPuncture_raw_mem_dom p)

/-- Exact punctured Clifford torus identity: `a4ModelStage` core equals `CliffordTorus 1` minus
the open puncture disc `a4ModelPuncture.core '' OpenD2`. -/
lemma a4ModelStage_coreSurface_eq :
    a4ModelStage.toThickened.coreSurface =
      DiffTop.CliffordTorus 1 \
        (a4ModelPuncture.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) := by
  have hRawCore : a4RawStage.toThickened.coreSurface =
      DiffTop.CliffordTorus 1 \
        ((fun x : ClosedD2 => torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (x : Euc 2), 0))) ''
          {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) := by
    ext z; constructor
    · rintro (⟨_, ⟨p, ⟨hp, hv0⟩, rfl⟩, rfl⟩ | hU)
      · have hp_ge : (1 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := (a4_puncturedDiscBase_one_iff p).mp hp
        have hp_le : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
        have hpos : 0 < ‖(p.1 : Euc 2)‖ := by linarith
        let q : Euc 2 := EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (p.1 : Euc 2)
        have hq_norm : ‖q‖ = (1 / 64 : ℝ) / ‖(p.1 : Euc 2)‖ := by
          dsimp only [q]
          rw [EuclideanGeometry.inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
            dist_zero_right, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
          field_simp [hpos.ne']; ring
        have hq_ge : (1 / 64 : ℝ) ≤ ‖q‖ := by
          rw [hq_norm, le_div_iff₀ hpos]; linarith
        have hq_le : ‖q‖ ≤ 1 / 4 := by
          rw [hq_norm, div_le_iff₀ hpos]; linarith
        have hq0 : |q 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans (by linarith)
        have hq1 : |q 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans (by linarith)
        have hval : a4RawBaseMap (handleToEuc4 p) =
            euc2ProdToEuc4 (chordS1 (q 0), chordS1 (q 1)) := by
          have hv : (p.2 : Euc 2) = 0 := hv0
          unfold a4RawBaseMap a4RawInvertBase
          simp only [Function.comp_apply, handleToEuc4, euc4FstCLM, euc4SndCLM,
            ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            euc4ToEuc2Prod_euc2ProdToEuc4, hv]
          unfold torusChordMap torusThickMap
          simp [euc4ToEuc2Prod_euc2ProdToEuc4, q]
        rw [hval]
        constructor
        · have hs0 : (chordS1 (q 0) 0) ^ 2 + (chordS1 (q 0) 1) ^ 2 = 1 := by
            rw [← euc2_norm_sq_expand, norm_chordS1 hq0]; norm_num
          have hs1 : (chordS1 (q 1) 0) ^ 2 + (chordS1 (q 1) 1) ^ 2 = 1 := by
            rw [← euc2_norm_sq_expand, norm_chordS1 hq1]; norm_num
          exact ⟨by change (chordS1 (q 0) 0) ^ 2 + (chordS1 (q 0) 1) ^ 2 = 1 ^ 2; linarith,
            by change (chordS1 (q 1) 0) ^ 2 + (chordS1 (q 1) 1) ^ 2 = 1 ^ 2; linarith⟩
        · rintro ⟨x, hx_lt, hEq⟩
          have hx0 : |(1 / 64 : ℝ) * (x : Euc 2) 0| ≤ 2 := by
            have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 2) 0).trans hx_lt.le
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
          have hx1 : |(1 / 64 : ℝ) * (x : Euc 2) 1| ≤ 2 := by
            have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 2) 1).trans hx_lt.le
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
          have hEq' : euc2ProdToEuc4 (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0),
              chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1)) =
              euc2ProdToEuc4 (chordS1 (q 0), chordS1 (q 1)) := by
            simpa [torusChordMap, torusThickMap] using hEq
          have hc0 : chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) = chordS1 (q 0) := by
            simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hEq'
          have hc1 : chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) = chordS1 (q 1) := by
            simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hEq'
          have hd : ‖q‖ ^ 2 = ((1 / 64 : ℝ) * ‖(x : Euc 2)‖) ^ 2 := by
            have hdist_q : ‖q‖ ^ 2 =
                ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 := by
              rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1, euc2_norm_sq_expand]
            have hdist_x : ((1 / 64 : ℝ) * ‖(x : Euc 2)‖) ^ 2 =
                ‖chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) - torusBaseE0‖ ^ 2 +
                  ‖chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) - torusBaseE0‖ ^ 2 := by
              rw [norm_sq_chordS1_sub_e0 hx0, norm_sq_chordS1_sub_e0 hx1,
                mul_pow, euc2_norm_sq_expand]; ring
            rw [hdist_q, hdist_x, hc0, hc1]
          have hxl : (1 / 64 : ℝ) * ‖(x : Euc 2)‖ < 1 / 64 := by
            have hxlt' : ‖(x : Euc 2)‖ < 1 := hx_lt
            linarith
          nlinarith [norm_nonneg (x : Euc 2), norm_nonneg q]
      · rcases mem_iUnion.mp hU with ⟨_, _, ⟨⟨θ, φ⟩, hq, rfl⟩, rfl⟩
        have hval : torusThickMap θ.1 φ.1 0 = euc2ProdToEuc4 (θ.1, φ.1) := by
          unfold torusThickMap; simp
        change torusThickMap θ.1 φ.1 0 ∈ _
        rw [hval]
        constructor
        · have hs0 : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
            rw [← euc2_norm_sq_expand, mem_sphere_zero_iff_norm.mp θ.2]; norm_num
          have hs1 : (φ.1 0) ^ 2 + (φ.1 1) ^ 2 = 1 := by
            rw [← euc2_norm_sq_expand, mem_sphere_zero_iff_norm.mp φ.2]; norm_num
          exact ⟨by change (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 ^ 2; linarith,
            by change (φ.1 0) ^ 2 + (φ.1 1) ^ 2 = 1 ^ 2; linarith⟩
        · rintro ⟨x, hx_lt, hEq⟩
          have hx0 : |(1 / 64 : ℝ) * (x : Euc 2) 0| ≤ 2 := by
            have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 2) 0).trans hx_lt.le
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
          have hx1 : |(1 / 64 : ℝ) * (x : Euc 2) 1| ≤ 2 := by
            have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 2) 1).trans hx_lt.le
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
          have hEq' : euc2ProdToEuc4 (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0),
              chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1)) = euc2ProdToEuc4 (θ.1, φ.1) := by
            simpa [torusChordMap, torusThickMap] using hEq
          have hc0 : chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) = θ.1 := by
            simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hEq'
          have hc1 : chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) = φ.1 := by
            simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hEq'
          have hdist : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 =
              ((1 / 64 : ℝ) * ‖(x : Euc 2)‖) ^ 2 := by
            rw [← hc0, ← hc1, norm_sq_chordS1_sub_e0 hx0, norm_sq_chordS1_sub_e0 hx1,
              mul_pow, mul_pow, mul_pow, euc2_norm_sq_expand]; ring
          have hge : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hq
          have hxlt' : ‖(x : Euc 2)‖ < 1 := hx_lt
          nlinarith [norm_nonneg (x : Euc 2)]
    · rintro ⟨hzT, hzNot⟩
      obtain ⟨hn1, hn2⟩ := a4_cliffordTorus_norms hzT
      let θ : BoundaryS1 := ⟨euc4FstCLM z, mem_sphere_zero_iff_norm.mpr hn1⟩
      let φ : BoundaryS1 := ⟨euc4SndCLM z, mem_sphere_zero_iff_norm.mpr hn2⟩
      by_cases hbig : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      · right
        refine mem_iUnion.mpr ⟨0, z, ⟨(θ, φ), hbig, ?_⟩, rfl⟩
        unfold torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      · push Not at hbig
        left
        have hθ0 : -1 < θ.1 0 := by
          have h1 : ‖θ.1 - torusBaseE0‖ ^ 2 < 1 / 16 := by nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
          rw [euc2_norm_sq_expand] at h1
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h1
          nlinarith [sq_nonneg (θ.1 1)]
        have hφ0 : -1 < φ.1 0 := by
          have h1 : ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 := by nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
          rw [euc2_norm_sq_expand] at h1
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h1
          nlinarith [sq_nonneg (φ.1 1)]
        let q : Euc 2 := WithLp.toLp 2 ![chordInv θ.1, chordInv φ.1]
        have hq_sq : ‖q‖ ^ 2 = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
          have hq0_le : |q 0| ≤ 2 := by
            have h1 : ‖θ.1 - torusBaseE0‖ ^ 2 < 1 / 16 := by nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
            have h2 : (1 - θ.1 0) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 := by
              rw [euc2_norm_sq_expand]
              simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
              nlinarith [sq_nonneg (θ.1 1)]
            have hq0_sq : (chordInv θ.1) ^ 2 = 2 * (1 - θ.1 0) := by
              unfold chordInv; rw [div_pow, Real.sq_sqrt (by linarith)]
              have hsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hn1]; norm_num
              have h1' : θ.1 1 ^ 2 = (1 - θ.1 0) * (1 + θ.1 0) := by nlinarith
              rw [h1']; field_simp [show (1 : ℝ) + θ.1 0 ≠ 0 by linarith]
            change |chordInv θ.1| ≤ 2
            rw [abs_le]; constructor <;> nlinarith
          have hq1_le : |q 1| ≤ 2 := by
            have h1 : ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 := by nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
            have h2 : (1 - φ.1 0) ^ 2 ≤ ‖φ.1 - torusBaseE0‖ ^ 2 := by
              rw [euc2_norm_sq_expand]
              simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
              nlinarith [sq_nonneg (φ.1 1)]
            have hq1_sq : (chordInv φ.1) ^ 2 = 2 * (1 - φ.1 0) := by
              unfold chordInv; rw [div_pow, Real.sq_sqrt (by linarith)]
              have hsq : φ.1 0 ^ 2 + φ.1 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hn2]; norm_num
              have h1' : φ.1 1 ^ 2 = (1 - φ.1 0) * (1 + φ.1 0) := by nlinarith
              rw [h1']; field_simp [show (1 : ℝ) + φ.1 0 ≠ 0 by linarith]
            change |chordInv φ.1| ≤ 2
            rw [abs_le]; constructor <;> nlinarith
          rw [euc2_norm_sq_expand, ← norm_sq_chordS1_sub_e0 hq0_le, ← norm_sq_chordS1_sub_e0 hq1_le]
          change ‖chordS1 (chordInv θ.1) - torusBaseE0‖ ^ 2 +
              ‖chordS1 (chordInv φ.1) - torusBaseE0‖ ^ 2 = _
          rw [chordS1_chordInv hn1 hθ0, chordS1_chordInv hn2 hφ0]
        have hq_lt : ‖q‖ < 1 / 4 := by nlinarith [norm_nonneg q]
        have hq_ge : (1 / 64 : ℝ) ≤ ‖q‖ := by
          by_contra! hlt
          let x : ClosedD2 := ⟨(64 : ℝ) • q, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩
          have hx_lt : ‖(x : Euc 2)‖ < 1 := by
            change ‖(64 : ℝ) • q‖ < 1
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
          apply hzNot
          refine ⟨x, hx_lt, ?_⟩
          have h64 : (1 / 64 : ℝ) • (x : Euc 2) = q := by
            change (1 / 64 : ℝ) • ((64 : ℝ) • q) = q; rw [smul_smul]; norm_num
          dsimp only; rw [h64]
          unfold torusChordMap torusThickMap
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, add_zero, one_smul,
            q, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hcθ : chordS1 (chordInv θ.1) = θ.1 := chordS1_chordInv hn1 hθ0
          have hcφ : chordS1 (chordInv φ.1) = φ.1 := chordS1_chordInv hn2 hφ0
          rw [hcθ, hcφ]
          exact euc2ProdToEuc4_euc4ToEuc2Prod z
        have hq_pos : 0 < ‖q‖ := by linarith
        let u : Euc 2 := EuclideanGeometry.inversion (0 : Euc2) (1 / 8) q
        have hu_norm : ‖u‖ = (1 / 64 : ℝ) / ‖q‖ := by
          dsimp only [u]
          rw [EuclideanGeometry.inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
            dist_zero_right, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
          field_simp [hq_pos.ne']; ring
        have hu_le : ‖u‖ ≤ 1 := by rw [hu_norm, div_le_iff₀ hq_pos]; linarith
        have hu_ge : (1 / 16 : ℝ) ≤ ‖u‖ := by rw [hu_norm, le_div_iff₀ hq_pos]; linarith
        let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩)
        refine ⟨handleToEuc4 p, ⟨p, ⟨fun j => ?_, rfl⟩, rfl⟩, ?_⟩
        · have hj : j = 0 := Subsingleton.elim j 0; subst hj
          simpa [p, a4_punctureCenter_one_zero, a4_punctureRadius_one] using hu_ge
        · have hinv : EuclideanGeometry.inversion (0 : Euc2) (1 / 8) u = q :=
            EuclideanGeometry.inversion_inversion (0 : Euc2) (by norm_num : (1 / 8 : ℝ) ≠ 0) q
          unfold a4RawBaseMap a4RawInvertBase
          simp only [Function.comp_apply, handleToEuc4, euc4FstCLM, euc4SndCLM,
            ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            euc4ToEuc2Prod_euc2ProdToEuc4, p, hinv]
          unfold torusChordMap torusThickMap
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, add_zero, one_smul,
            q, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hcθ : chordS1 (chordInv θ.1) = θ.1 := chordS1_chordInv hn1 hθ0
          have hcφ : chordS1 (chordInv φ.1) = φ.1 := chordS1_chordInv hn2 hφ0
          rw [hcθ, hcφ]
          exact euc2ProdToEuc4_euc4ToEuc2Prod z
  change a4CliffordTwist '' a4RawStage.toThickened.coreSurface = _
  rw [hRawCore]
  have hSub : ((fun x : ClosedD2 =>
      torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (x : Euc 2), 0))) ''
        {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) ⊆ DiffTop.CliffordTorus 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have h0 : |(1 / 64 : ℝ) * (x : Euc 2) 0| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 2) 0).trans hx.le
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have h1 : |(1 / 64 : ℝ) * (x : Euc 2) 1| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 2) 1).trans hx.le
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hs0 : (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) 0) ^ 2 +
        (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) 1) ^ 2 = 1 := by
      rw [← euc2_norm_sq_expand, norm_chordS1 h0]; norm_num
    have hs1 : (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) 0) ^ 2 +
        (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) 1) ^ 2 = 1 := by
      rw [← euc2_norm_sq_expand, norm_chordS1 h1]; norm_num
    unfold torusChordMap torusThickMap
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      mul_zero, add_zero, one_smul]
    exact ⟨by change (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) 0) ^ 2 +
        (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 0) 1) ^ 2 = 1 ^ 2; linarith,
      by change (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) 0) ^ 2 +
        (chordS1 ((1 / 64 : ℝ) * (x : Euc 2) 1) 1) ^ 2 = 1 ^ 2; linarith⟩
  have hDiff : a4CliffordTwist '' (DiffTop.CliffordTorus 1 \
      ((fun x : ClosedD2 => torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (x : Euc 2), 0))) ''
        {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})) =
      a4CliffordTwist '' DiffTop.CliffordTorus 1 \
      a4CliffordTwist '' ((fun x : ClosedD2 =>
        torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (x : Euc 2), 0))) ''
          {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) := by
    rw [(a4CliffordTwist_injOn.mono cliffordTorus_one_subset_a4Dom).image_sdiff,
      Set.inter_eq_right.mpr hSub]
  rw [hDiff, a4CliffordTwist_image_cliffordTorus, ← Set.image_comp]
  congr 1; ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    change a4ModelPunctureExt (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [a4ModelPunctureExt_eq_twist]; rfl
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    change _ = a4ModelPunctureExt (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))
    rw [a4ModelPunctureExt_eq_twist]; rfl

lemma a4ModelPuncture_disjoint_whitneyQuarter :
    Disjoint (Set.range a4ModelPuncture.framing) DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hW
  linarith [(a4ModelPuncture_framing_neg p).1, hW.1]

lemma a4ModelStage_coreSurface_inter_whitneyQuarter :
    a4ModelStage.toThickened.coreSurface ∩ DiffTop.ModelWhitneyQuarter =
      {DiffTop.cliffordParam 1 (0, 0)} := by
  rw [a4ModelStage_coreSurface_eq]
  have hT := DiffTop.cliffordTorus_inter_whitney_eq_singleton (r := 1) zero_lt_one
  ext z; constructor
  · rintro ⟨⟨hzT, _⟩, hzW⟩
    have hz : z ∈ DiffTop.CliffordTorus 1 ∩ DiffTop.ModelWhitneyQuarter := ⟨hzT, hzW⟩
    rw [hT] at hz
    simpa [DiffTop.cliffordParam] using hz
  · rintro rfl
    have hz : DiffTop.cliffordParam 1 (0, 0) ∈ DiffTop.CliffordTorus 1 ∩ DiffTop.ModelWhitneyQuarter := by
      rw [hT]; simp [DiffTop.cliffordParam]
    refine ⟨⟨hz.1, ?_⟩, hz.2⟩
    rintro ⟨x, _, hEq⟩
    have hneg := (a4ModelPuncture_framing_neg (x, ⟨0, mem_closedBall_self zero_le_one⟩)).1
    have hpos : (0 : ℝ) ≤ (DiffTop.cliffordParam 1 (0, 0)) 0 := hz.2.1
    change (a4ModelPuncture.core x) 0 < 0 at hneg
    rw [hEq] at hneg
    linarith

lemma a4ModelPuncture_disjoint_basisA :
    Disjoint (Set.range a4ModelPuncture.framing) (Set.range (a4ModelStage.toThickened.basisA a4ModelIdx0).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
  have hneg := (a4ModelPuncture_framing_neg p).2
  rw [← hEq, a4ModelStage_basisA_map, a4CliffordTwist_basisA] at hneg
  have hq0 : |(q.1.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) 0).trans
      (mem_closedBall_zero_iff.mp q.1.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcos : 0 < Real.cos ((q.1.2 : Euc 2) 0 / 8) := by
    apply Real.cos_pos_of_mem_Ioo
    have hpi := Real.two_le_pi; rcases abs_le.mp hq0 with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hrad : 0 < 1 + (Real.cos ((q.1.2 : Euc 2) 1 / 8) - Real.sin ((q.1.2 : Euc 2) 1 / 8)) / 64 := by
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((q.1.2 : Euc 2) 1 / 8))).1
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((q.1.2 : Euc 2) 1 / 8))).2
    linarith
  have hpos : 0 < (euc2ProdToEuc4
      ((1 + (Real.cos ((q.1.2 : Euc 2) 1 / 8) + Real.sin ((q.1.2 : Euc 2) 1 / 8)) / 64) •
          (-(q.1.1 : Euc 2)),
       (1 + (Real.cos ((q.1.2 : Euc 2) 1 / 8) - Real.sin ((q.1.2 : Euc 2) 1 / 8)) / 64) •
          rotAngle2D ((q.1.2 : Euc 2) 0 / 8) torusBaseE0)) 2 := by
    simp only [euc2ProdToEuc4, rotAngle2D, torusBaseE0, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero]
    exact mul_pos hrad hcos
  linarith

lemma a4ModelPuncture_disjoint_basisB :
    Disjoint (Set.range a4ModelPuncture.framing) (Set.range (a4ModelStage.toThickened.basisB a4ModelIdx0).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
  have hneg := (a4ModelPuncture_framing_neg p).1
  rw [← hEq, a4ModelStage_basisB_map, a4CliffordTwist_basisB] at hneg
  have hq0 : |(q.1.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) 0).trans
      (mem_closedBall_zero_iff.mp q.1.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcos : 0 < Real.cos ((q.1.2 : Euc 2) 0 / 8) := by
    apply Real.cos_pos_of_mem_Ioo
    have hpi := Real.two_le_pi; rcases abs_le.mp hq0 with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hrad : 0 < 1 - (Real.cos ((q.1.2 : Euc 2) 1 / 8) + Real.sin ((q.1.2 : Euc 2) 1 / 8)) / 64 := by
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((q.1.2 : Euc 2) 1 / 8))).2
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((q.1.2 : Euc 2) 1 / 8))).2
    linarith
  have hpos : 0 < (euc2ProdToEuc4
      ((1 - (Real.cos ((q.1.2 : Euc 2) 1 / 8) + Real.sin ((q.1.2 : Euc 2) 1 / 8)) / 64) •
          rotAngle2D ((q.1.2 : Euc 2) 0 / 8) torusBaseE0,
       (1 - (Real.cos ((q.1.2 : Euc 2) 1 / 8) - Real.sin ((q.1.2 : Euc 2) 1 / 8)) / 64) •
          (-(q.1.1 : Euc 2)))) 0 := by
    simp only [euc2ProdToEuc4, rotAngle2D, torusBaseE0, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
    exact mul_pos hrad hcos
  linarith

/-! ### Shifted Disjoint Flat-Core Meridians `a4ModelMeridianA` and `a4ModelMeridianB` -/

/-- Global `C^∞` map for the shifted `A`-meridian disc (`r_A = 1 + 1/64`, `v_A = (1 + 1/64, 0)`). -/
def a4MeridianAExt (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  let r1 := 1 + (Real.cos (w 1 / 8) + Real.sin (w 1 / 8)) / 64
  let r2 := 1 + (Real.cos (w 1 / 8) - Real.sin (w 1 / 8)) / 64
  euc2ProdToEuc4 (r1 • (-u), r2 • rotAngle2D (w 0 / 8) torusBaseE0)

/-- Global `C^∞` map for the shifted `B`-meridian disc (`r_B = 1 - 1/64`, `v_B = (1 - 1/64, 0)`). -/
def a4MeridianBExt (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  let r1 := 1 - (Real.cos (w 1 / 8) + Real.sin (w 1 / 8)) / 64
  let r2 := 1 - (Real.cos (w 1 / 8) - Real.sin (w 1 / 8)) / 64
  euc2ProdToEuc4 (r1 • rotAngle2D (w 0 / 8) torusBaseE0, r2 • (-u))

private lemma contDiff_rotAngle2D_base_A4 :
    ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
  have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

private lemma contDiff_a4MeridianAExt : ContDiff ℝ ∞ a4MeridianAExt := by
  have hw0 : ContDiff ℝ ∞ (fun z : Euc4 => euc4SndCLM z 0 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  have hw1 : ContDiff ℝ ∞ (fun z : Euc4 => euc4SndCLM z 1 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  have hr1 : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 + (Real.cos (euc4SndCLM z 1 / 8) + Real.sin (euc4SndCLM z 1 / 8)) / 64) :=
    contDiff_const.add (((Real.contDiff_cos.comp hw1).add (Real.contDiff_sin.comp hw1)).div_const 64)
  have hr2 : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 + (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64) :=
    contDiff_const.add (((Real.contDiff_cos.comp hw1).sub (Real.contDiff_sin.comp hw1)).div_const 64)
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((hr1.smul euc4FstCLM.contDiff.neg).prodMk (hr2.smul (contDiff_rotAngle2D_base_A4.comp hw0)))

private lemma contDiff_a4MeridianBExt : ContDiff ℝ ∞ a4MeridianBExt := by
  have hw0 : ContDiff ℝ ∞ (fun z : Euc4 => euc4SndCLM z 0 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  have hw1 : ContDiff ℝ ∞ (fun z : Euc4 => euc4SndCLM z 1 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  have hr1 : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 - (Real.cos (euc4SndCLM z 1 / 8) + Real.sin (euc4SndCLM z 1 / 8)) / 64) :=
    contDiff_const.sub (((Real.contDiff_cos.comp hw1).add (Real.contDiff_sin.comp hw1)).div_const 64)
  have hr2 : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 - (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64) :=
    contDiff_const.sub (((Real.contDiff_cos.comp hw1).sub (Real.contDiff_sin.comp hw1)).div_const 64)
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((hr1.smul (contDiff_rotAngle2D_base_A4.comp hw0)).prodMk (hr2.smul euc4FstCLM.contDiff.neg))

private lemma cos_sub_sin_pos_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (1 / 2 : ℝ) < Real.cos t - Real.sin t := by
  have hsin : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  have hsin_le : Real.sin t ≤ 1 / 8 := (abs_le.mp (hsin.trans ht)).2
  linarith

private lemma cos_add_sin_pos_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (1 / 2 : ℝ) < Real.cos t + Real.sin t := by
  have hsin : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  have hsin_ge : -(1 / 8 : ℝ) ≤ Real.sin t := (abs_le.mp (hsin.trans ht)).1
  linarith

private lemma strictAntiOn_cos_sub_sin :
    StrictAntiOn (fun t : ℝ => Real.cos t - Real.sin t) (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (Real.continuous_cos.sub Real.continuous_sin).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  have hderiv : deriv (fun s : ℝ => Real.cos s - Real.sin s) t = -Real.sin t - Real.cos t :=
    ((Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)).deriv
  rw [hderiv]
  have habs : |t| ≤ 1 / 8 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  linarith [cos_add_sin_pos_of_abs_le habs]

private lemma strictMonoOn_cos_add_sin :
    StrictMonoOn (fun t : ℝ => Real.cos t + Real.sin t) (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (Real.continuous_cos.add Real.continuous_sin).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  have hderiv : deriv (fun s : ℝ => Real.cos s + Real.sin s) t = -Real.sin t + Real.cos t :=
    ((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)).deriv
  rw [hderiv]
  have habs : |t| ≤ 1 / 8 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  linarith [cos_sub_sin_pos_of_abs_le habs]

private lemma rotAngle2D_baseE0_injOn {s t : ℝ} (hs : |s| ≤ 1 / 8) (ht : |t| ≤ 1 / 8)
    (hEq : rotAngle2D s torusBaseE0 = rotAngle2D t torusBaseE0) : s = t := by
  have hsin : Real.sin s = Real.sin t := by
    have h := congrArg (fun u : Euc 2 => u 1) hEq
    simpa [rotAngle2D, torusBaseE0] using h
  have hpi := Real.two_le_pi
  have hmem (x : ℝ) (hx : |x| ≤ 1 / 8) : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rcases abs_le.mp hx with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  exact Real.strictMonoOn_sin.injOn (hmem s hs) (hmem t ht) hsin

private lemma a4MeridianA_handle_injective :
    Function.Injective (fun p : StandardHandle => a4MeridianAExt (handleToEuc4 p)) := by
  intro p q hEq
  have hw (x : StandardHandle) (i : Fin 2) : |(x.2 : Euc 2) i / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) i).trans
      (mem_closedBall_zero_iff.mp x.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hr2p (x : StandardHandle) :
      0 < 1 + (Real.cos ((x.2 : Euc 2) 1 / 8) - Real.sin ((x.2 : Euc 2) 1 / 8)) / 64 := by
    linarith [cos_sub_sin_pos_of_abs_le (hw x 1)]
  have hr1p (x : StandardHandle) :
      0 < 1 + (Real.cos ((x.2 : Euc 2) 1 / 8) + Real.sin ((x.2 : Euc 2) 1 / 8)) / 64 := by
    linarith [cos_add_sin_pos_of_abs_le (hw x 1)]
  have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
  simp only [a4MeridianAExt, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
  have hn2 := congrArg norm h2
  have hrot1 (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hr2p p).le, Real.norm_of_nonneg (hr2p q).le,
    hrot1, hrot1, mul_one, mul_one] at hn2
  have hcs_eq : Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8) =
      Real.cos ((q.2 : Euc 2) 1 / 8) - Real.sin ((q.2 : Euc 2) 1 / 8) := by linarith
  have hw1_div : (p.2 : Euc 2) 1 / 8 = (q.2 : Euc 2) 1 / 8 :=
    strictAntiOn_cos_sub_sin.injOn (abs_le.mp (hw p 1)) (abs_le.mp (hw q 1)) hcs_eq
  have hw1 : (p.2 : Euc 2) 1 = (q.2 : Euc 2) 1 := by linarith
  rw [hw1] at h2
  have hrot_eq : rotAngle2D ((p.2 : Euc 2) 0 / 8) torusBaseE0 =
      rotAngle2D ((q.2 : Euc 2) 0 / 8) torusBaseE0 :=
    smul_right_injective Euc2 (hr2p q).ne' h2
  have hw0_div := rotAngle2D_baseE0_injOn (hw p 0) (hw q 0) hrot_eq
  have hw0 : (p.2 : Euc 2) 0 = (q.2 : Euc 2) 0 := by linarith
  have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
  simp only [a4MeridianAExt, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hw1] at h1
  have hu_neg : -(p.1 : Euc 2) = -(q.1 : Euc 2) := smul_right_injective Euc2 (hr1p q).ne' h1
  exact Prod.ext (Subtype.ext (neg_inj.mp hu_neg))
    (Subtype.ext (by ext i; fin_cases i <;> assumption))

private lemma a4MeridianB_handle_injective :
    Function.Injective (fun p : StandardHandle => a4MeridianBExt (handleToEuc4 p)) := by
  intro p q hEq
  have hw (x : StandardHandle) (i : Fin 2) : |(x.2 : Euc 2) i / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) i).trans
      (mem_closedBall_zero_iff.mp x.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hr1p (x : StandardHandle) :
      0 < 1 - (Real.cos ((x.2 : Euc 2) 1 / 8) + Real.sin ((x.2 : Euc 2) 1 / 8)) / 64 := by
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((x.2 : Euc 2) 1 / 8))).2
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((x.2 : Euc 2) 1 / 8))).2
    linarith
  have hr2p (x : StandardHandle) :
      0 < 1 - (Real.cos ((x.2 : Euc 2) 1 / 8) - Real.sin ((x.2 : Euc 2) 1 / 8)) / 64 := by
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((x.2 : Euc 2) 1 / 8))).2
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((x.2 : Euc 2) 1 / 8))).1
    linarith
  have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
  simp only [a4MeridianBExt, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  have hn1 := congrArg norm h1
  have hrot1 (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hr1p p).le, Real.norm_of_nonneg (hr1p q).le,
    hrot1, hrot1, mul_one, mul_one] at hn1
  have hcs_eq : Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8) =
      Real.cos ((q.2 : Euc 2) 1 / 8) + Real.sin ((q.2 : Euc 2) 1 / 8) := by linarith
  have hw1_div : (p.2 : Euc 2) 1 / 8 = (q.2 : Euc 2) 1 / 8 :=
    strictMonoOn_cos_add_sin.injOn (abs_le.mp (hw p 1)) (abs_le.mp (hw q 1)) hcs_eq
  have hw1 : (p.2 : Euc 2) 1 = (q.2 : Euc 2) 1 := by linarith
  rw [hw1] at h1
  have hrot_eq : rotAngle2D ((p.2 : Euc 2) 0 / 8) torusBaseE0 =
      rotAngle2D ((q.2 : Euc 2) 0 / 8) torusBaseE0 :=
    smul_right_injective Euc2 (hr1p q).ne' h1
  have hw0_div := rotAngle2D_baseE0_injOn (hw p 0) (hw q 0) hrot_eq
  have hw0 : (p.2 : Euc 2) 0 = (q.2 : Euc 2) 0 := by linarith
  have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
  simp only [a4MeridianBExt, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hw1] at h2
  have hu_neg : -(p.1 : Euc 2) = -(q.1 : Euc 2) := smul_right_injective Euc2 (hr2p q).ne' h2
  exact Prod.ext (Subtype.ext (neg_inj.mp hu_neg))
    (Subtype.ext (by ext i; fin_cases i <;> assumption))

/-- Shifted flat-core `A`-meridian disc for `a4ModelStage` (`r_A = 1 + 1/64`, `v_A = (1 + 1/64, 0)`). -/
def a4ModelMeridianA : CInfFramedDisc (a4ModelStage.toThickened.basisA a4ModelIdx0) where
  framing := ⟨fun p => a4MeridianAExt (handleToEuc4 p),
    contDiff_a4MeridianAExt.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary := fun p => by
    change a4MeridianAExt (handleToEuc4 p.1) = a4CliffordTwist (torusBasisAMap p)
    rw [a4CliffordTwist_basisA]
    simp [a4MeridianAExt, handleToEuc4, euc4FstCLM, euc4SndCLM]
  disjoint_K := disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    a4MeridianA_handle_injective h⟩
  extMap := a4MeridianAExt
  contMDiff_extMap := contDiff_a4MeridianAExt.contMDiff
  extMap_eq := fun _ => rfl

/-- Shifted flat-core `B`-meridian disc for `a4ModelStage` (`r_B = 1 - 1/64`, `v_B = (1 - 1/64, 0)`). -/
def a4ModelMeridianB : CInfFramedDisc (a4ModelStage.toThickened.basisB a4ModelIdx0) where
  framing := ⟨fun p => a4MeridianBExt (handleToEuc4 p),
    contDiff_a4MeridianBExt.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary := fun p => by
    change a4MeridianBExt (handleToEuc4 p.1) = a4CliffordTwist (torusBasisBMap p)
    rw [a4CliffordTwist_basisB]
    simp [a4MeridianBExt, handleToEuc4, euc4FstCLM, euc4SndCLM]
  disjoint_K := disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    a4MeridianB_handle_injective h⟩
  extMap := a4MeridianBExt
  contMDiff_extMap := contDiff_a4MeridianBExt.contMDiff
  extMap_eq := fun _ => rfl

def a4MeridianRadiusA : ℝ := 1 + 1 / 64
def a4MeridianRadiusB : ℝ := 1 - 1 / 64
def a4MeridianNormalA : Euc 2 := WithLp.toLp 2 ![1 + 1 / 64, (0 : ℝ)]
def a4MeridianNormalB : Euc 2 := WithLp.toLp 2 ![1 - 1 / 64, (0 : ℝ)]

lemma a4MeridianRadiusA_near : |a4MeridianRadiusA - 1| < 1 / 8 := by
  unfold a4MeridianRadiusA; norm_num

lemma a4MeridianRadiusB_near : |a4MeridianRadiusB - 1| < 1 / 8 := by
  unfold a4MeridianRadiusB; norm_num

lemma a4MeridianNormalA_near :
    ‖a4MeridianNormalA - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ < 1 / 8 := by
  have hsq : ‖a4MeridianNormalA - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 64 : ℝ) ^ 2 := by
    rw [euc2_norm_sq_expand]
    simp [a4MeridianNormalA]
  nlinarith [norm_nonneg (a4MeridianNormalA - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2))]

lemma a4MeridianNormalB_near :
    ‖a4MeridianNormalB - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ < 1 / 8 := by
  have hsq : ‖a4MeridianNormalB - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 64 : ℝ) ^ 2 := by
    rw [euc2_norm_sq_expand]
    simp [a4MeridianNormalB]
  nlinarith [norm_nonneg (a4MeridianNormalB - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2))]

lemma a4ModelMeridianA_core_apply (x : ClosedD2) :
    a4ModelMeridianA.core x =
      euc2ProdToEuc4 (a4MeridianRadiusA • (-(x : Euc 2)), a4MeridianNormalA) := by
  change a4MeridianAExt (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
  unfold a4MeridianAExt a4MeridianRadiusA a4MeridianNormalA
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, zero_div, Real.cos_zero,
    Real.sin_zero, add_zero, sub_zero]
  congr 1; apply Prod.ext
  · rfl
  · ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]

lemma a4ModelMeridianB_core_apply (x : ClosedD2) :
    a4ModelMeridianB.core x =
      euc2ProdToEuc4 (a4MeridianNormalB, a4MeridianRadiusB • (-(x : Euc 2))) := by
  change a4MeridianBExt (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
  unfold a4MeridianBExt a4MeridianRadiusB a4MeridianNormalB
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, zero_div, Real.cos_zero,
    Real.sin_zero, add_zero, sub_zero]
  congr 1; apply Prod.ext
  · ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
  · rfl

lemma a4ModelMeridianA_core_range :
    Set.range a4ModelMeridianA.core =
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ a4MeridianRadiusA ∧
        (euc4ToEuc2Prod z).2 = a4MeridianNormalA} := by
  ext z; constructor
  · rintro ⟨x, rfl⟩
    rw [a4ModelMeridianA_core_apply, Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨?_, rfl⟩
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num [a4MeridianRadiusA])]
    have hx := mem_closedBall_zero_iff.mp x.2
    nlinarith [show (0 : ℝ) < a4MeridianRadiusA by norm_num [a4MeridianRadiusA]]
  · rintro ⟨h1, h2⟩
    have hr : 0 < a4MeridianRadiusA := by norm_num [a4MeridianRadiusA]
    let x : ClosedD2 := ⟨-(a4MeridianRadiusA⁻¹ • (euc4ToEuc2Prod z).1),
      mem_closedBall_zero_iff.mpr (by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_le_iff₀ hr]; linarith)⟩
    refine ⟨x, ?_⟩
    rw [a4ModelMeridianA_core_apply]
    change euc2ProdToEuc4 (a4MeridianRadiusA • -(-(a4MeridianRadiusA⁻¹ • (euc4ToEuc2Prod z).1)),
      a4MeridianNormalA) = z
    rw [neg_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← h2]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma a4ModelMeridianB_core_range :
    Set.range a4ModelMeridianB.core =
      {z : Euc4 | (euc4ToEuc2Prod z).1 = a4MeridianNormalB ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ a4MeridianRadiusB} := by
  ext z; constructor
  · rintro ⟨x, rfl⟩
    rw [a4ModelMeridianB_core_apply, Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨rfl, ?_⟩
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num [a4MeridianRadiusB])]
    have hx := mem_closedBall_zero_iff.mp x.2
    nlinarith [show (0 : ℝ) < a4MeridianRadiusB by norm_num [a4MeridianRadiusB]]
  · rintro ⟨h1, h2⟩
    have hr : 0 < a4MeridianRadiusB := by norm_num [a4MeridianRadiusB]
    let x : ClosedD2 := ⟨-(a4MeridianRadiusB⁻¹ • (euc4ToEuc2Prod z).2),
      mem_closedBall_zero_iff.mpr (by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_le_iff₀ hr]; linarith)⟩
    refine ⟨x, ?_⟩
    rw [a4ModelMeridianB_core_apply]
    change euc2ProdToEuc4 (a4MeridianNormalB,
      a4MeridianRadiusB • -(-(a4MeridianRadiusB⁻¹ • (euc4ToEuc2Prod z).2))) = z
    rw [neg_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← h1]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma a4ModelMeridianA_snd_norm_gt_one (p : StandardHandle) :
    1 < ‖(euc4ToEuc2Prod (a4ModelMeridianA.framing p)).2‖ := by
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcs := cos_sub_sin_pos_of_abs_le hw1
  have hrot : ‖rotAngle2D ((p.2 : Euc 2) 0 / 8) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  change 1 < ‖(euc4ToEuc2Prod (a4MeridianAExt (handleToEuc4 p))).2‖
  unfold a4MeridianAExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [norm_smul, hrot, mul_one, Real.norm_of_nonneg (by linarith)]
  linarith

lemma a4ModelMeridianB_snd_norm_lt_one (p : StandardHandle) :
    ‖(euc4ToEuc2Prod (a4ModelMeridianB.framing p)).2‖ < 1 := by
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcs := cos_sub_sin_pos_of_abs_le hw1
  have hrad_pos : 0 < 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))).2
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))).1
    linarith
  have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  change ‖(euc4ToEuc2Prod (a4MeridianBExt (handleToEuc4 p))).2‖ < 1
  unfold a4MeridianBExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [norm_smul, norm_neg, Real.norm_of_nonneg hrad_pos.le]
  nlinarith

lemma a4ModelMeridians_disjoint :
    Disjoint (Set.range a4ModelMeridianA.framing) (Set.range a4ModelMeridianB.framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
  have h1 := a4ModelMeridianA_snd_norm_gt_one p
  have h2 := a4ModelMeridianB_snd_norm_lt_one q
  rw [hEq] at h2
  linarith

lemma a4ModelMeridianA_framing_subset_ball2 :
    Set.range a4ModelMeridianA.framing ⊆ Metric.ball (0 : Euc4) 2 := by
  rintro _ ⟨p, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h1_le : ‖(euc4ToEuc2Prod (a4ModelMeridianA.framing p)).1‖ ≤ 33 / 32 := by
    change ‖(euc4ToEuc2Prod (a4MeridianAExt (handleToEuc4 p))).1‖ ≤ _
    unfold a4MeridianAExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
    have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
    have hrp : 0 ≤ 1 + (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by linarith
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hrp]
    have hu := mem_closedBall_zero_iff.mp p.1.2
    nlinarith
  have h2_le : ‖(euc4ToEuc2Prod (a4ModelMeridianA.framing p)).2‖ ≤ 33 / 32 := by
    change ‖(euc4ToEuc2Prod (a4MeridianAExt (handleToEuc4 p))).2‖ ≤ _
    unfold a4MeridianAExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
    have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
    have hrp : 0 ≤ 1 + (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by linarith
    have hrot : ‖rotAngle2D ((p.2 : Euc 2) 0 / 8) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
    rw [norm_smul, hrot, mul_one, Real.norm_of_nonneg hrp]
    linarith
  have hsq : ‖a4ModelMeridianA.framing p‖ ^ 2 =
      ‖(euc4ToEuc2Prod (a4ModelMeridianA.framing p)).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod (a4ModelMeridianA.framing p)).2‖ ^ 2 :=
    a4_euc4_norm_sq_split (a4ModelMeridianA.framing p)
  nlinarith [norm_nonneg (a4ModelMeridianA.framing p),
    norm_nonneg (euc4ToEuc2Prod (a4ModelMeridianA.framing p)).1,
    norm_nonneg (euc4ToEuc2Prod (a4ModelMeridianA.framing p)).2]

lemma a4ModelMeridianB_framing_subset_ball2 :
    Set.range a4ModelMeridianB.framing ⊆ Metric.ball (0 : Euc4) 2 := by
  rintro _ ⟨p, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h1_le : ‖(euc4ToEuc2Prod (a4ModelMeridianB.framing p)).1‖ ≤ 33 / 32 := by
    change ‖(euc4ToEuc2Prod (a4MeridianBExt (handleToEuc4 p))).1‖ ≤ _
    unfold a4MeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
    have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
    have hrp : 0 ≤ 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by linarith
    have hrot : ‖rotAngle2D ((p.2 : Euc 2) 0 / 8) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
    rw [norm_smul, hrot, mul_one, Real.norm_of_nonneg hrp]
    linarith
  have h2_le : ‖(euc4ToEuc2Prod (a4ModelMeridianB.framing p)).2‖ < 1 :=
    a4ModelMeridianB_snd_norm_lt_one p
  have hsq : ‖a4ModelMeridianB.framing p‖ ^ 2 =
      ‖(euc4ToEuc2Prod (a4ModelMeridianB.framing p)).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod (a4ModelMeridianB.framing p)).2‖ ^ 2 :=
    a4_euc4_norm_sq_split (a4ModelMeridianB.framing p)
  nlinarith [norm_nonneg (a4ModelMeridianB.framing p),
    norm_nonneg (euc4ToEuc2Prod (a4ModelMeridianB.framing p)).1,
    norm_nonneg (euc4ToEuc2Prod (a4ModelMeridianB.framing p)).2]

lemma a4ModelMeridianA_disjoint_planeA :
    Disjoint (Set.range a4ModelMeridianA.core) DiffTop.PlaneA := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hPA
  rw [a4ModelMeridianA_core_apply] at hPA
  have h2 : (euc2ProdToEuc4 (a4MeridianRadiusA • (-(x : Euc 2)), a4MeridianNormalA)) 2 = 0 := hPA.1
  simp [euc2ProdToEuc4, a4MeridianNormalA] at h2
  norm_num at h2

lemma a4ModelMeridianB_disjoint_planeB :
    Disjoint (Set.range a4ModelMeridianB.core) DiffTop.PlaneB := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hPB
  rw [a4ModelMeridianB_core_apply] at hPB
  have h0 : (euc2ProdToEuc4 (a4MeridianNormalB, a4MeridianRadiusB • (-(x : Euc 2)))) 0 = 0 := hPB.1
  simp [euc2ProdToEuc4, a4MeridianNormalB] at h0
  norm_num at h0

lemma a4ModelMeridianA_inter_planeB_eq :
    Set.range a4ModelMeridianA.core ∩ DiffTop.PlaneB =
      {euc2ProdToEuc4 (0, a4MeridianNormalA)} := by
  ext z; constructor
  · rintro ⟨⟨x, rfl⟩, hPB⟩
    rw [a4ModelMeridianA_core_apply] at hPB ⊢
    have h0 : a4MeridianRadiusA * (-(x : Euc 2) 0) = 0 := by simpa [euc2ProdToEuc4] using hPB.1
    have h1 : a4MeridianRadiusA * (-(x : Euc 2) 1) = 0 := by simpa [euc2ProdToEuc4] using hPB.2
    have hr : a4MeridianRadiusA ≠ 0 := by norm_num [a4MeridianRadiusA]
    have hx : (x : Euc 2) = 0 := by
      ext i; fin_cases i
      · change (x : Euc 2) 0 = 0; linarith [(mul_eq_zero.mp h0).resolve_left hr]
      · change (x : Euc 2) 1 = 0; linarith [(mul_eq_zero.mp h1).resolve_left hr]
    simp [hx]
  · rintro rfl
    refine ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩, ⟨rfl, rfl⟩⟩
    rw [a4ModelMeridianA_core_apply]; simp

lemma a4ModelMeridianB_inter_planeA_eq :
    Set.range a4ModelMeridianB.core ∩ DiffTop.PlaneA =
      {euc2ProdToEuc4 (a4MeridianNormalB, 0)} := by
  ext z; constructor
  · rintro ⟨⟨x, rfl⟩, hPA⟩
    rw [a4ModelMeridianB_core_apply] at hPA ⊢
    have h2 : a4MeridianRadiusB * (-(x : Euc 2) 0) = 0 := by simpa [euc2ProdToEuc4] using hPA.1
    have h3 : a4MeridianRadiusB * (-(x : Euc 2) 1) = 0 := by simpa [euc2ProdToEuc4] using hPA.2
    have hr : a4MeridianRadiusB ≠ 0 := by norm_num [a4MeridianRadiusB]
    have hx : (x : Euc 2) = 0 := by
      ext i; fin_cases i
      · change (x : Euc 2) 0 = 0; linarith [(mul_eq_zero.mp h2).resolve_left hr]
      · change (x : Euc 2) 1 = 0; linarith [(mul_eq_zero.mp h3).resolve_left hr]
    simp [hx]
  · rintro rfl
    refine ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩, ⟨rfl, rfl⟩⟩
    rw [a4ModelMeridianB_core_apply]; simp

end EuclideanModel

/-! ## Section 4: Universal Lift into Any `SmoothChart4D M K` -/

section ChartLift

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Complete lifted genus-1 Clifford torus model inside any `SmoothChart4D M K`
with `4 * C.scale < C.radius`. -/
structure LiftedCliffordModel_A4 {K Obs : Set M} (C : SmoothChart4D M K) (hKObs : K ⊆ Obs) where
  b_Sigma : FramedDiskBoundary M Obs
  model : SmoothModelSurfaceStage4D b_Sigma
  genus_one : model.toThickened.genus = 1
  puncture : CInfFramedDisc b_Sigma
  meridianA : CInfFramedDisc (preparedWeakenBoundary (model.toThickened.basisA
    ((0 : Fin 1).cast genus_one.symm)) hKObs)
  meridianB : CInfFramedDisc (preparedWeakenBoundary (model.toThickened.basisB
    ((0 : Fin 1).cast genus_one.symm)) hKObs)
  puncture_core_embedding : IsEmbedding puncture.core
  puncture_core_in_torus : Set.range puncture.core ⊆ C.scaledEmbed '' DiffTop.CliffordTorus 1
  body_eq : model.toThickened.coreSurface =
    (C.scaledEmbed '' DiffTop.CliffordTorus 1) \
      (puncture.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
  puncture_avoids_basisA : Disjoint (Set.range puncture.framing)
    (Set.range (model.toThickened.basisA ((0 : Fin 1).cast genus_one.symm)).map)
  puncture_avoids_basisB : Disjoint (Set.range puncture.framing)
    (Set.range (model.toThickened.basisB ((0 : Fin 1).cast genus_one.symm)).map)
  body_in_tubNhd : model.toThickened.thickening ⊆ C.scaledEmbed '' DiffTop.cliffordTubularNhd 1
  puncture_in_tubNhd : Set.range puncture.framing ⊆ C.scaledEmbed '' DiffTop.cliffordTubularNhd 1
  meridianA_core_eq : Set.range meridianA.core =
    C.scaledEmbed '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ a4MeridianRadiusA ∧
      (euc4ToEuc2Prod z).2 = a4MeridianNormalA}
  meridianB_core_eq : Set.range meridianB.core =
    C.scaledEmbed '' {z : Euc4 | (euc4ToEuc2Prod z).1 = a4MeridianNormalB ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ a4MeridianRadiusB}
  meridians_disjoint : Disjoint (Set.range meridianA.framing) (Set.range meridianB.framing)
  body_core_inter_whitney :
    model.toThickened.coreSurface ∩
      (C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) =
      {C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))}
  puncture_disjoint_whitney :
    Disjoint (Set.range puncture.framing)
      (C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4))

/-- Universal lift of the Euclidean twisted Clifford model into any `SmoothChart4D M K`
with `4 * C.scale < C.radius`, provided the chart-lifted torus thickening and puncture avoid `Obs`. -/
def a4LiftCliffordModel {K Obs : Set M} (C : SmoothChart4D M K)
    (hR : 4 * C.scale < C.radius) (hKObs : K ⊆ Obs)
    (hObsBody : Disjoint (C.scaledEmbed '' a4ModelStage.toThickened.thickening) Obs)
    (hObsPunc : Disjoint (C.scaledEmbed '' Set.range a4ModelPuncture.framing) Obs) :
    LiftedCliffordModel_A4 C hKObs := by
  let φ := OpenChart4D_A4.ofSmoothChart4D C hR
  have hS4 : a4ModelStage.toThickened.thickening ⊆ Metric.ball (0 : Euc4) 4 :=
    a4ModelStage_thickening_subset_ball2.trans (Metric.ball_subset_ball (by norm_num))
  have hb4 : Set.range a4ModelBoundary.map ⊆ Metric.ball (0 : Euc4) 4 :=
    a4ModelStage.toThickened.bdry_subset.trans hS4
  have hbObs : Disjoint (C.scaledEmbed '' Set.range a4ModelBoundary.map) Obs :=
    hObsBody.mono_left (Set.image_mono a4ModelStage.toThickened.bdry_subset)
  let b_Sigma : FramedDiskBoundary M Obs := φ.boundary a4ModelBoundary hb4 hbObs
  let model : SmoothModelSurfaceStage4D b_Sigma :=
    φ.stage a4ModelStage hS4 hObsBody (fun _ => rfl)
  have hP2 : Set.range a4ModelPuncture.framing ⊆ Metric.closedBall (0 : Euc4) 2 :=
    a4ModelPuncture_framing_subset_ball2.trans Metric.ball_subset_closedBall
  let puncture : CInfFramedDisc b_Sigma :=
    C.liftCInfFramedDisc_A4 hR a4ModelPuncture hP2 hObsPunc (fun _ => rfl)
  have hMA2 : Set.range a4ModelMeridianA.framing ⊆ Metric.closedBall (0 : Euc4) 2 :=
    a4ModelMeridianA_framing_subset_ball2.trans Metric.ball_subset_closedBall
  have hMB2 : Set.range a4ModelMeridianB.framing ⊆ Metric.closedBall (0 : Euc4) 2 :=
    a4ModelMeridianB_framing_subset_ball2.trans Metric.ball_subset_closedBall
  have hMAK : Disjoint (C.scaledEmbed '' Set.range a4ModelMeridianA.framing) K :=
    C.disjoint_K.mono_left ((Set.image_mono (hMA2.trans (Metric.closedBall_subset_closedBall
      (by norm_num : (2 : ℝ) ≤ 4)))).trans (C.scaledEmbed_subset_imgBall hR.le))
  have hMBK : Disjoint (C.scaledEmbed '' Set.range a4ModelMeridianB.framing) K :=
    C.disjoint_K.mono_left ((Set.image_mono (hMB2.trans (Metric.closedBall_subset_closedBall
      (by norm_num : (2 : ℝ) ≤ 4)))).trans (C.scaledEmbed_subset_imgBall hR.le))
  let meridianA : CInfFramedDisc (preparedWeakenBoundary
      (model.toThickened.basisA ((0 : Fin 1).cast rfl)) hKObs) :=
    C.liftCInfFramedDisc_A4 hR a4ModelMeridianA hMA2 hMAK (fun _ => rfl)
  let meridianB : CInfFramedDisc (preparedWeakenBoundary
      (model.toThickened.basisB ((0 : Fin 1).cast rfl)) hKObs) :=
    C.liftCInfFramedDisc_A4 hR a4ModelMeridianB hMB2 hMBK (fun _ => rfl)
  have hInj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) := C.scaledEmbed_injOn hR.le
  have hT4 : DiffTop.CliffordTorus 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]; linarith [hz.1, hz.2]
    nlinarith [norm_nonneg z]
  refine {
    b_Sigma := b_Sigma
    model := model
    genus_one := rfl
    puncture := puncture
    meridianA := meridianA
    meridianB := meridianB
    puncture_core_embedding := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      refine (puncture.core.continuous.isClosedEmbedding fun x y hEq => ?_).isEmbedding
      have hx := hP2 ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      have hy := hP2 ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      exact a4ModelPuncture_core_embedding.injective
        (hInj4 (Metric.closedBall_subset_closedBall (by norm_num) hx)
          (Metric.closedBall_subset_closedBall (by norm_num) hy) hEq)
    puncture_core_in_torus := by
      change Set.range (C.scaledEmbed ∘ a4ModelPuncture.core) ⊆ _
      rw [Set.range_comp]; exact Set.image_mono a4ModelPuncture_core_subset_torus
    body_eq := by
      change C.scaledEmbed '' a4ModelStage.toThickened.coreSurface = _
      rw [a4ModelStage_coreSurface_eq]
      have hsub : a4ModelPuncture.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} ⊆ DiffTop.CliffordTorus 1 :=
        (Set.image_subset_range _ _).trans a4ModelPuncture_core_subset_torus
      rw [(hInj4.mono hT4).image_sdiff, Set.inter_eq_right.mpr hsub]
      congr 1; exact (Set.image_comp C.scaledEmbed a4ModelPuncture.core _).symm
    puncture_avoids_basisA := by
      change Disjoint (Set.range (C.scaledEmbed ∘ a4ModelPuncture.framing))
        (Set.range (C.scaledEmbed ∘ (a4ModelStage.toThickened.basisA a4ModelIdx0).map))
      rw [Set.range_comp, Set.range_comp]
      exact φ.image_disjoint (a4ModelPuncture_framing_subset_ball2.trans
        (Metric.ball_subset_ball (by norm_num)))
        ((a4ModelStage.toThickened.basisA_subset a4ModelIdx0).trans hS4)
        a4ModelPuncture_disjoint_basisA
    puncture_avoids_basisB := by
      change Disjoint (Set.range (C.scaledEmbed ∘ a4ModelPuncture.framing))
        (Set.range (C.scaledEmbed ∘ (a4ModelStage.toThickened.basisB a4ModelIdx0).map))
      rw [Set.range_comp, Set.range_comp]
      exact φ.image_disjoint (a4ModelPuncture_framing_subset_ball2.trans
        (Metric.ball_subset_ball (by norm_num)))
        ((a4ModelStage.toThickened.basisB_subset a4ModelIdx0).trans hS4)
        a4ModelPuncture_disjoint_basisB
    body_in_tubNhd := Set.image_mono a4ModelStage_thickening_subset_tubNhd
    puncture_in_tubNhd := by
      change Set.range (C.scaledEmbed ∘ a4ModelPuncture.framing) ⊆ _
      rw [Set.range_comp]; exact Set.image_mono a4ModelPuncture_framing_subset_tubNhd
    meridianA_core_eq := by
      change Set.range (C.scaledEmbed ∘ a4ModelMeridianA.core) = _
      rw [Set.range_comp, a4ModelMeridianA_core_range]
    meridianB_core_eq := by
      change Set.range (C.scaledEmbed ∘ a4ModelMeridianB.core) = _
      rw [Set.range_comp, a4ModelMeridianB_core_range]
    meridians_disjoint := by
      change Disjoint (Set.range (C.scaledEmbed ∘ a4ModelMeridianA.framing))
        (Set.range (C.scaledEmbed ∘ a4ModelMeridianB.framing))
      rw [Set.range_comp, Set.range_comp]
      exact φ.image_disjoint
        (a4ModelMeridianA_framing_subset_ball2.trans (Metric.ball_subset_ball (by norm_num)))
        (a4ModelMeridianB_framing_subset_ball2.trans (Metric.ball_subset_ball (by norm_num)))
        a4ModelMeridians_disjoint
    body_core_inter_whitney := by
      have hCore_sub : a4ModelStage.toThickened.coreSurface ⊆ Metric.closedBall (0 : Euc4) 4 :=
        (a4ModelStage.toThickened.coreSurface_subset.trans hS4).trans Metric.ball_subset_closedBall
      change (C.scaledEmbed '' a4ModelStage.toThickened.coreSurface) ∩
          (C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) = _
      ext y; constructor
      · rintro ⟨⟨z, hz, rfl⟩, ⟨w, ⟨hwQ, hw4⟩, hEq⟩⟩
        have hEq_zw : z = w := hInj4 (hCore_sub hz) hw4 hEq.symm
        rw [← hEq_zw] at hwQ
        have hmem : z ∈ a4ModelStage.toThickened.coreSurface ∩ DiffTop.ModelWhitneyQuarter := ⟨hz, hwQ⟩
        rw [a4ModelStage_coreSurface_inter_whitneyQuarter] at hmem
        simp [Set.mem_singleton_iff.mp hmem]
      · rintro rfl
        have hmem : DiffTop.cliffordParam 1 (0, 0) ∈
            a4ModelStage.toThickened.coreSurface ∩ DiffTop.ModelWhitneyQuarter := by
          rw [a4ModelStage_coreSurface_inter_whitneyQuarter]; rfl
        exact ⟨⟨_, hmem.1, rfl⟩, ⟨_, ⟨hmem.2, hCore_sub hmem.1⟩, rfl⟩⟩
    puncture_disjoint_whitney := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨w, ⟨hwQ, hw4⟩, hEq⟩
      have hp4 : a4ModelPuncture.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) (hP2 ⟨p, rfl⟩)
      have heq_pw : a4ModelPuncture.framing p = w := hInj4 hp4 hw4 hEq.symm
      rw [← heq_pw] at hwQ
      exact Set.disjoint_left.mp a4ModelPuncture_disjoint_whitneyQuarter ⟨p, rfl⟩ hwQ }

end ChartLift

#print axioms OpenChart4D_A4.stage
#print axioms a4CliffordTwist_bijective_fderiv
#print axioms a4ModelStage_coreSurface_eq
#print axioms a4ModelStage_coreSurface_inter_whitneyQuarter
#print axioms a4ModelMeridianA_core_range
#print axioms a4ModelMeridianB_core_range
#print axioms a4ModelMeridians_disjoint
#print axioms a4LiftCliffordModel

end Poincare4DModern.Core
